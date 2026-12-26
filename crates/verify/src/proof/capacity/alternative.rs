//! Prove that a well-typed contract allows two distinct answers.
use super::{
    arguments::{inhabitant, Argument},
    theorem, Post, Scope, Witness,
};
use crate::proof::{Program, Result, Sort};
use std::fmt::Write;

// If the boundary is on an input alone, try two small output values.
fn second_value(program: &Program, result: Sort) -> Result<Option<(String, String)>> {
    Ok(Some(match result {
        Sort::Bool => ("true".to_owned(), "true".to_owned()),
        Sort::Big => ("(1 : Int)".to_owned(), "1n".to_owned()),
        Sort::Number => ("JSNumber.negZero".to_owned(), "-0".to_owned()),
        Sort::Text => ("([97] : List UInt16)".to_owned(), "\"a\"".to_owned()),
        Sort::Array(item) => {
            let (term, shown) = inhabitant(program, item.sort())?;
            (format!("[{term}]"), format!("[{shown}]"))
        }
        Sort::Labels(_) | Sort::Record(_) | Sort::Union(_) => return Ok(None),
    }))
}

impl Post {
    pub(super) fn alternative(self, program: &Program, scope: Scope) -> Result<Option<Witness>> {
        let Post {
            i,
            implementation,
            contract,
            source,
            mut body,
            mut values,
        } = self;
        let mut second = values.0.pop().ok_or("missing result candidate")?;
        let result = second.sort;
        if matches!(scope, Scope::Inputs) {
            let Some(pair) = second_value(program, result)? else {
                return Ok(None);
            };
            second = Argument::concrete(result, pair);
        }
        let first = Argument::concrete(result, inhabitant(program, result)?);
        let args = values.args();
        let pair = [("one", &first), ("two", &second)];
        for (name, arg) in pair {
            let call = format!("(f{contract}{args} {})", arg.term);
            writeln!(
                body,
                "have {name} : {call}.ok = true ∧ {call}.value = true := by
  simp [*] <;> grind"
            )?;
        }
        writeln!(
            body,
            "have apart : ({}) ≠ ({}) := by
  first
  | intro h; cases h <;> contradiction
  | simp [*] <;> grind",
            first.boxed(),
            second.boxed()
        )?;
        if source {
            let data = values.data();
            writeln!(
                body,
                "refine ⟨[{data}], ({}), ({}), _, _, signature{i}.1, signature{i}.2,
  {}, {} .nil, {} .nil, ?_, ?_, apart⟩",
                first.boxed(),
                second.boxed(),
                values.proof(),
                first.domain(),
                second.domain()
            )?;
            for (name, arg) in pair {
                writeln!(
                    body,
                    "· exact (Source.Scalar.allows_iff (args := [{data}]) (x := {})
    (interpret{contract}{args} {})).mpr {name}",
                    arg.boxed(),
                    arg.term
                )?;
            }
            body = theorem(&format!("ambiguous{i} : Source.Scalar.Alternative sourceText declarations {implementation} {contract}"),&body);
        }
        Ok(Some(Witness {
            body,
            message: format!(
                "ambiguous specification ({}) accepts both {} and {}",
                values.display(),
                first.shown,
                second.shown
            ),
        }))
    }
}
