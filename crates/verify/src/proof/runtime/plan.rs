//! Reify an untrusted suggestion from EcmaSearch.lean. Only canonical
//! decimal tokens enter the generated syntax. Names stay lists of Unicode
//! scalars and strings stay lists of UTF-16 code units, including lone
//! surrogates. No size from the suggestion is used to reserve memory.
use crate::Result;
use std::str::Split;

const UNARY: [&str; 8] = [
    "neg", "not", "typeOf", "bitNot", "pos", "inc", "dec", "numeric",
];
const BINARY: [&str; 23] = [
    "orOp", "andOp", "eq", "ne", "lt", "gt", "le", "ge", "add", "sub", "mul", "div", "rem",
    "looseEq", "looseNe", "coalesce", "bitAnd", "bitOr", "bitXor", "shl", "shr", "ushr", "power",
];
const INTRINSIC: [&str; 32] = [
    "objectIs",
    "boolean",
    "isNaN",
    "isFinite",
    "isInteger",
    "isSafeInteger",
    "abs",
    "floor",
    "ceil",
    "trunc",
    "round",
    "max",
    "min",
    "number",
    "bigInt",
    "length",
    "sign",
    "textReceiver",
    "charAt",
    "textAt",
    "charCodeAt",
    "codePointAt",
    "includes",
    "startsWith",
    "endsWith",
    "indexOf",
    "lastIndexOf",
    "slice",
    "substring",
    "concat",
    "textIndex",
    "sequence",
];

// Keep a forbidden operation even if a later read may be discharged by
// the typed text proof. The strict proof still rejects both kinds of read.
pub(super) fn text_read(op: &str) -> bool {
    matches!(op, "length" | "textIndex")
}

pub(in crate::proof) struct Reader<'a> {
    tokens: Split<'a, char>,
    ambient: Option<&'static str>,
    pub(in crate::proof) out: String,
}

impl<'a> Reader<'a> {
    pub(in crate::proof) fn record(raw: &'a str) -> Self {
        Self {
            tokens: raw.split(' '),
            ambient: None,
            out: String::from("⟨"),
        }
    }

    pub(in crate::proof) fn finish(mut self) -> Result<String> {
        if self.tokens.next().is_some() {
            return Err("extra JavaScript syntax data".into());
        }
        self.out.push('⟩');
        Ok(self.out)
    }

    fn digits(&mut self) -> Result<&'a str> {
        let token = self.tokens.next().ok_or("truncated JavaScript syntax")?;
        if token.is_empty()
            || (token.len() > 1 && token.starts_with('0'))
            || !token.bytes().all(|b| b.is_ascii_digit())
        {
            return Err("expected a decimal natural number in JavaScript syntax".into());
        }
        Ok(token)
    }

    pub(in crate::proof) fn index(&mut self) -> Result<usize> {
        Ok(self.digits()?.parse()?)
    }

    pub(in crate::proof) fn bit(&mut self) -> Result<bool> {
        match self.digits()? {
            "0" => Ok(false),
            "1" => Ok(true),
            _ => Err("invalid JavaScript syntax flag".into()),
        }
    }

    pub(in crate::proof) fn list(
        &mut self,
        len: usize,
        mut item: impl FnMut(&mut Self) -> Result<()>,
    ) -> Result<()> {
        self.out.push('[');
        for i in 0..len {
            if i != 0 {
                self.out.push_str(", ");
            }
            item(self)?;
        }
        self.out.push(']');
        Ok(())
    }

    pub(in crate::proof) fn ident(&mut self, allow_empty: bool) -> Result<()> {
        self.read_ident(allow_empty, |_| {})
    }

    pub(in crate::proof) fn display_name(&mut self) -> Result<String> {
        let mut name = String::new();
        self.read_ident(false, |c| name.push(c))?;
        Ok(name)
    }

    fn read_ident(&mut self, allow_empty: bool, mut emit: impl FnMut(char)) -> Result<()> {
        let len = self.index()?;
        if !allow_empty && len == 0 {
            return Err("empty JavaScript identifier".into());
        }
        self.list(len, |r| {
            let n = r.digits()?;
            emit(char::from_u32(n.parse()?).ok_or("invalid Unicode scalar in identifier")?);
            r.out.push_str(n);
            Ok(())
        })
    }

    pub(in crate::proof) fn integer(&mut self, rank: bool) -> Result<()> {
        let negative = self.bit()?;
        let magnitude = self.digits()?;
        if negative && magnitude == "0" {
            return Err("noncanonical integer sign".into());
        }
        if rank && magnitude.parse::<u64>()? > 0x7ff0_0000_0000_0000 {
            return Err("invalid binary64 rank".into());
        }
        if negative {
            self.out.push_str("(-");
        }
        self.out.push_str(magnitude);
        if negative {
            self.out.push(')');
        }
        Ok(())
    }

    fn literal(&mut self) -> Result<()> {
        match self.index()? {
            0 => self.out.push_str(".undef"),
            1 => self.out.push_str(".null"),
            2 => {
                let b = self.bit()?;
                self.out
                    .push_str(if b { "(.bool true)" } else { "(.bool false)" });
            }
            3 => {
                self.out.push_str("(.big ");
                self.integer(false)?;
                self.out.push(')');
            }
            4 => self.out.push_str("(.num .nan)"),
            5 => self.out.push_str("(.num .negZero)"),
            6 => {
                self.out.push_str("(.num (.ord ");
                self.integer(true)?;
                self.out.push_str("))");
            }
            7 => {
                self.out.push_str("(.str ");
                let len = self.index()?;
                self.list(len, |r| {
                    let n = r.digits()?;
                    n.parse::<u16>()?;
                    r.out.push_str(n);
                    Ok(())
                })?;
                self.out.push(')');
            }
            8 => {
                let id = self.digits()?;
                self.out.push_str("(.sym ");
                self.out.push_str(id);
                self.out.push(')');
            }
            _ => return Err("invalid JavaScript literal tag".into()),
        }
        Ok(())
    }

    pub(in crate::proof) fn expr(&mut self, depth: usize) -> Result<()> {
        let next = depth
            .checked_sub(1)
            .ok_or("JavaScript expression too deep")?;
        match self.index()? {
            0 => {
                self.out.push_str("(.lit ");
                self.literal()?;
            }
            1 => {
                self.out.push_str("(.var ");
                self.ident(false)?;
            }
            2 => {
                let op = UNARY.get(self.index()?).ok_or("invalid unary operator")?;
                self.out.push_str("(.una .");
                self.out.push_str(op);
                self.out.push(' ');
                self.expr(next)?;
            }
            3 => {
                let op = BINARY.get(self.index()?).ok_or("invalid binary operator")?;
                self.out.push_str("(.bin .");
                self.out.push_str(op);
                self.out.push(' ');
                self.expr(next)?;
                self.out.push(' ');
                self.expr(next)?;
            }
            4 => {
                self.out.push_str("(.cond ");
                self.expr(next)?;
                self.out.push(' ');
                self.expr(next)?;
                self.out.push(' ');
                self.expr(next)?;
            }
            5 => {
                self.out.push_str("(.bind ");
                self.ident(false)?;
                self.out.push(' ');
                self.expr(next)?;
                self.out.push(' ');
                self.expr(next)?;
            }
            6 => {
                self.out.push_str("(.call ");
                self.ident(false)?;
                self.out.push(' ');
                let len = self.index()?;
                self.list(len, |r| r.expr(next))?;
            }
            7 => {
                let op = *INTRINSIC
                    .get(self.index()?)
                    .ok_or("invalid JavaScript intrinsic")?;
                let len = self.index()?;
                // Keep the whole evaluation list for calls, even for unused
                // arguments. The receiver is evaluated before method arguments.
                let valid = match op {
                    "length" | "textReceiver" => len == 1,
                    "textIndex" => len == 2,
                    "sequence" => len >= 2,
                    "charAt" | "textAt" | "charCodeAt" | "codePointAt" | "includes"
                    | "startsWith" | "endsWith" | "indexOf" | "lastIndexOf" | "slice"
                    | "substring" | "concat" => len >= 1,
                    _ => true,
                };
                if !valid {
                    return Err("invalid JavaScript intrinsic arity".into());
                }
                if op != "sequence" && self.ambient.is_none_or(text_read) {
                    self.ambient = Some(op);
                }
                self.out.push_str("(.prim .");
                self.out.push_str(op);
                self.out.push(' ');
                self.list(len, |r| r.expr(next))?;
            }
            _ => return Err("invalid JavaScript expression tag".into()),
        }
        self.out.push(')');
        Ok(())
    }
}

// This flag provides an early diagnostic only. Lean must prove
// Isolated for the independently read program in every pure certificate.
pub(super) fn procedure(raw: &str) -> Result<(String, Option<&'static str>)> {
    let mut r = Reader::record(raw);
    r.ident(true)?;
    r.out.push_str(", ");
    let imports = r.index()?;
    r.list(imports, |r| {
        r.out.push('(');
        r.ident(false)?;
        r.out.push_str(", ");
        r.ident(false)?;
        r.out.push(')');
        Ok(())
    })?;
    let exported = r.bit()?;
    r.out
        .push_str(if exported { ", true, " } else { ", false, " });
    r.ident(false)?;
    r.out.push_str(", ");
    let params = r.index()?;
    r.list(params, |r| r.ident(false))?;
    r.out.push_str(", ");
    r.expr(128)?;
    let ambient = r.ambient;
    Ok((r.finish()?, ambient))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(raw: &str) -> Result<String> {
        procedure(raw).map(|p| p.0)
    }

    #[test]
    fn isolation_includes_nested_and_discarded_arguments() -> Result<()> {
        let prefix = "0 0 1 1 102 0 7 31 2 ";
        assert_eq!(procedure(&format!("{prefix}0 1 0 0"))?.1, None);
        for (suffix, op) in [
            ("7 30 2 0 7 0 0 1 0 1", "textIndex"),
            ("7 30 2 0 7 0 7 13 0 0 1", "number"),
            ("7 13 0 7 30 2 0 7 0 0 1", "number"),
        ] {
            assert_eq!(procedure(&format!("{prefix}{suffix}"))?.1, Some(op));
        }
        assert_eq!(
            procedure(&format!("{prefix}7 15 1 0 7 0 0 0"))?.1,
            Some("length")
        );
        assert_eq!(
            procedure(&format!("{prefix}7 15 1 0 7 0 7 13 0"))?.1,
            Some("number")
        );
        assert_eq!(
            procedure(&format!("{prefix}0 1 6 1 103 1 7 13 0"))?.1,
            Some("number")
        );
        Ok(())
    }

    #[test]
    fn nested_calls_reify_identifiers_as_data() -> Result<()> {
        let plan = parse(concat!(
            "1 97 1 1 98 1 99 1 1 100 1 1 101 ",
            "5 1 102 2 0 1 1 101 6 1 98 2 1 1 102 0 7 2 55296 65535"
        ))?;
        assert_eq!(
            plan,
            concat!(
                "⟨[97], [([98], [99])], true, [100], [[101]], ",
                "(.bind [102] (.una .neg (.var [101])) ",
                "(.call [98] [(.var [102]), (.lit (.str [55296, 65535]))]))⟩"
            )
        );
        Ok(())
    }

    #[test]
    fn bigints_have_no_machine_word_limit() -> Result<()> {
        let huge = "9".repeat(120);
        let plan = parse(&format!("0 0 0 1 120 0 0 3 1 {huge}"))?;
        assert!(plan.contains(&format!("(.big (-{huge}))")));
        Ok(())
    }

    #[test]
    fn intrinsic_calls_retain_all_arguments_and_the_length_receiver() -> Result<()> {
        let plan = parse("0 0 1 1 102 1 1 120 7 11 3 7 15 1 1 1 120 7 16 1 7 13 0 6 1 103 0")?;
        assert_eq!(
            plan,
            concat!(
                "⟨[], [], true, [102], [[120]], (.prim .max [(.prim .length [(.var [120])]), ",
                "(.prim .sign [(.prim .number [])]), (.call [103] [])])⟩"
            )
        );
        Ok(())
    }

    #[test]
    fn text_methods_evaluate_receivers_and_extra_arguments_in_order() -> Result<()> {
        let plan = parse(concat!(
            "0 0 1 1 102 1 1 120 7 31 2 7 30 2 1 1 120 0 0 ",
            "7 21 3 7 17 1 1 1 120 0 1 0 3 0 42"
        ))?;
        assert_eq!(
            plan,
            concat!(
                "⟨[], [], true, [102], [[120]], (.prim .sequence [",
                "(.prim .textIndex [(.var [120]), (.lit .undef)]), ",
                "(.prim .codePointAt [(.prim .textReceiver [(.var [120])]), ",
                "(.lit .null), (.lit (.big 42))])])⟩"
            )
        );
        for tag in 18..=29 {
            let body = format!("0 0 0 1 120 0 7 {tag}");
            assert!(parse(&format!("{body} 0")).is_err());
            assert!(parse(&format!("{body} 1 7 17 1 0 7 0")).is_ok());
        }
        Ok(())
    }

    #[test]
    fn reject_malformed_tags_lengths_scalars_and_lean_syntax() {
        for bad in [
            "",
            "unsupported",
            "0 0 0 1 120 0",
            "0 0 1 0 0 0 0",
            "0 2 0 0 0 0",
            "0 0 2 1 120 0 0 0",
            "0 0 0 1 55296 0 0 1",
            "0 0 0 1 1114112 0 0 0",
            "18446744073709551615 1",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
        for bad in [
            "7",
            "7 17 0",
            "7 17 2 0 0 0 0",
            "7 30 1 0 0",
            "7 31 1 0 0",
            "7 32 1 0 0",
            "7 15 0",
            "7 15 2 0 0 0 0",
            "7 1 1",
            "7 0) 0",
            "8",
            "2 8 0 0",
            "3 23 0 1 0 1",
            "6 1 120 1",
            "0 9",
            "0 2 2",
            "0 3 1 0",
            "0 3 2 1",
            "0 6 0 9218868437227405313",
            "0 7 1 65536",
            "0 3 0 00",
            "0 3 0 +1",
            "0 3 0 1)",
            "0 8 1\n#eval",
            "0 1 0",
            "0 1 ",
            "0  1",
            "0 8 ١",
        ] {
            assert!(parse(&format!("0 0 0 1 120 0 {bad}")).is_err(), "{bad}");
        }
    }

    #[test]
    fn numeric_operator_tags_are_append_only() {
        for code in [
            "2 3 0 0",
            "2 4 0 0",
            "2 5 0 0",
            "2 6 0 0",
            "3 16 0 1 0 1",
            "3 22 0 1 0 1",
        ] {
            assert!(parse(&format!("0 0 0 1 120 0 {code}")).is_ok(), "{code}");
        }
    }

    #[test]
    fn deeply_nested_calls_fail_without_a_stack_overflow() {
        let calls = "6 1 120 1 ".repeat(10000);
        let err = parse(&format!("0 0 0 1 120 0 {calls}0 0")).unwrap_err();
        assert!(err.to_string().contains("too deep"), "{err}");
    }
}
