//! Decode the proposed Script from EffectSearch.lean. Display names are
//! separate from the Lean term, which uses only validated decimal numerals
//! and fixed syntax. The certificate checks the term against both readers.
use crate::proof::runtime::plan::Reader;
use crate::Result;

pub(super) struct Plan {
    pub script: String,
    pub names: Vec<String>,
    pub arities: Vec<usize>,
    pub globals: Vec<String>,
}

fn stmt(r: &mut Reader<'_>, depth: usize) -> Result<()> {
    let next = depth.checked_sub(1).ok_or("stateful statement too deep")?;
    match r.index()? {
        0 => {
            r.out.push_str("(.ret ");
            r.expr(next)?;
        }
        tag @ (1 | 2) => {
            r.out
                .push_str(if tag == 1 { "(.write " } else { "(.bind " });
            r.ident(false)?;
            r.out.push(' ');
            r.expr(next)?;
            r.out.push(' ');
            stmt(r, next)?;
        }
        3 => {
            r.out.push_str("(.branch ");
            r.expr(next)?;
            r.out.push(' ');
            stmt(r, next)?;
            r.out.push(' ');
            stmt(r, next)?;
        }
        _ => return Err("invalid stateful statement tag".into()),
    }
    r.out.push(')');
    Ok(())
}

pub(super) fn parse(raw: &str) -> Result<Plan> {
    let mut lines = raw.lines();
    let data = lines
        .next()
        .and_then(|line| line.strip_prefix("effects "))
        .ok_or("missing stateful script")?;
    if lines.next().is_some() {
        return Err("extra stateful script data".into());
    }
    if data == "unsupported" {
        return Err("source is outside the stateful bigint fragment".into());
    }
    let mut r = Reader::record(data);
    let mut globals = Vec::new();
    let cells = r.index()?;
    r.list(cells, |r| {
        r.out.push('(');
        globals.push(r.display_name()?);
        r.out.push_str(", ");
        r.integer(false)?;
        r.out.push(')');
        Ok(())
    })?;
    r.out.push_str(", ");
    let mut names = Vec::new();
    let mut arities = Vec::new();
    let count = r.index()?;
    if count == 0 {
        return Err("stateful script has no declarations".into());
    }
    r.list(count, |r| {
        let exported = r.bit()?;
        r.out
            .push_str(if exported { "⟨true, " } else { "⟨false, " });
        names.push(r.display_name()?);
        r.out.push_str(", ");
        let arity = r.index()?;
        arities.push(arity);
        r.list(arity, |r| r.ident(false))?;
        r.out.push_str(", ");
        stmt(r, 128)?;
        r.out.push('⟩');
        Ok(())
    })?;
    Ok(Plan {
        script: r.finish()?,
        names,
        arities,
        globals,
    })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Witness {
    pub before: Vec<i64>,
    pub args: Vec<i64>,
}

/// Rows are indexed by Script.tasks (only implementations), in source
/// order. An absent row is not evidence of correctness.
pub(super) fn witnesses(
    raw: &str,
    arities: &[usize],
    globals: usize,
) -> Result<Vec<Option<Witness>>> {
    let mut result = vec![None; arities.len()];
    for line in raw.lines() {
        let mut fields = line.split(' ');
        if fields.next() != Some("witness") {
            return Err("unexpected stateful witness output".into());
        }
        let index = fields.next().ok_or("missing stateful witness index")?;
        let i = index.parse::<usize>()?;
        if index != i.to_string() || i >= arities.len() || result[i].is_some() {
            return Err("invalid or duplicate stateful witness index".into());
        }
        if fields.clone().count().checked_sub(globals) != Some(arities[i]) {
            return Err("incorrect stateful witness length".into());
        }
        let mut row = Vec::new();
        for field in fields {
            let value = field.parse::<i64>()?;
            if field != value.to_string() {
                return Err("noncanonical stateful witness integer".into());
            }
            row.push(value);
        }
        let args = row.split_off(globals);
        result[i] = Some(Witness { before: row, args });
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reify_initializers_and_all_statements_in_source_order() -> Result<()> {
        let plan = parse(concat!(
            "effects 2 1 29366 1 123456789012345678901234567890 2 20516 66560 0 0 ",
            "2 1 2 26356 26032 1 1 120 ",
            "2 1 121 1 1 120 3 0 2 1 1 1 29366 1 1 121 0 1 1 29366 0 0 3 0 0 ",
            "0 1 102 0 0 0 2 0\n"
        ))?;
        assert_eq!(plan.globals, ["状", "値𐐀"]);
        assert_eq!(plan.names, ["更新", "f"]);
        assert_eq!(plan.arities, [1, 0]);
        assert_eq!(
            plan.script,
            concat!(
                "⟨[([29366], (-123456789012345678901234567890)), ([20516, 66560], 0)], ",
                "[⟨true, [26356, 26032], [[120]], (.bind [121] (.var [120]) ",
                "(.branch (.lit (.bool true)) (.write [29366] (.var [121]) (.ret (.var [29366]))) ",
                "(.ret (.lit (.big 0)))))⟩, ⟨false, [102], [], (.ret (.lit (.bool false)))⟩]⟩"
            )
        );
        Ok(())
    }

    #[test]
    fn names_never_enter_the_term_as_text() -> Result<()> {
        let plan = parse("effects 0 1 0 6 10 35 101 118 97 108 0 0 0 3 0 0\r\n")?;
        assert_eq!(plan.names, ["\n#eval"]);
        assert!(plan.globals.is_empty());
        assert_eq!(
            plan.script,
            "⟨[], [⟨false, [10, 35, 101, 118, 97, 108], [], (.ret (.lit (.big 0)))⟩]⟩"
        );
        Ok(())
    }

    #[test]
    fn reject_bad_records_flags_counts_and_statements() {
        for bad in [
            "",
            "effects unsupported",
            "ecma 0 1 0 1 102 0 0 0 0",
            "effects 0 0",
            "effects 1 1 97 1 0 1 0 1 102 0 0 0 0",
            "effects 1 1 97 0 1) 1 0 1 102 0 0 0 0",
            "effects 1 1 55296 0 0 1 0 1 102 0 0 0 0",
            "effects 0 1 2 1 102 0 0 0 0",
            "effects 0 1 1 0 0 0 0 0",
            "effects 0 1 1 1 102 1 0 0 0 0",
            "effects 0 1 1 1 102 0 4 0 0",
            "effects 0 1 1 1 102 0 1 0 0 0 0 0 0",
            "effects 0 1 1 1 102 0 3 0 2 1 0 0 0",
            "effects 0 1 1 1 102 0 0 0 0 0",
            "effects 0 1 1 1 102 0 0 0 0\neffects 0 1 1 1 102 0 0 0 0",
            "effects 18446744073709551615 1",
            "effects 0 18446744073709551615",
            "effects 0 1 0 1 102 18446744073709551615",
        ] {
            assert!(parse(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn deep_statements_are_bounded() {
        let nested = "1 1 97 0 3 0 1 ".repeat(10_000);
        let raw = format!("effects 1 1 97 0 0 1 1 1 102 0 {nested}0 0 0");
        assert!(parse(&raw).is_err());
    }

    #[test]
    fn witness_rows_separate_old_state_from_arguments() -> Result<()> {
        let found = witnesses("witness 0 0 -2\nwitness 2 -1 0 1 2\n", &[0, 1, 2], 2)?;
        assert_eq!(
            found,
            [
                Some(Witness {
                    before: vec![0, -2],
                    args: vec![]
                }),
                None,
                Some(Witness {
                    before: vec![-1, 0],
                    args: vec![1, 2]
                }),
            ]
        );
        assert_eq!(witnesses("", &[1, 2], 0)?, [None, None]);
        assert_eq!(
            witnesses("witness 0\n", &[0], 0)?,
            [Some(Witness {
                before: vec![],
                args: vec![]
            })]
        );
        Ok(())
    }

    #[test]
    fn reject_forged_witness_rows() {
        for bad in [
            "\n",
            "witness",
            "effects 0 0 1",
            "witness 1 0 1",
            "witness 00 0 1",
            "witness 0 0 1\nwitness 0 0 1",
            "witness 0 0",
            "witness 0 0 1 2",
            "witness 0 0 -0",
            "witness 0 -01 1",
            "witness 0 +1 1",
            "witness 0 0 9223372036854775808",
            "witness 0 0 1)",
            "witness 0 0 1\n#eval",
        ] {
            assert!(witnesses(bad, &[1], 1).is_err(), "{bad}");
        }
        assert!(witnesses("witness 0 0", &[2], usize::MAX).is_err());
    }
}
