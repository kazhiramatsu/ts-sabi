//! Generate an induction proof over a domain of well-formed states and
//! elements. A second theorem exposes each prefix of the same run.
use super::numerals::{abstract_large, Goal};
use super::{input_condition, Obligation, Program, Result, Sort};
use std::fmt::Write;

pub(super) struct Fold {
    body: usize,
    contract: usize,
    initialized: bool,
    state: Sort,
    item: Sort,
    state_ok: Option<String>,
    item_ok: Option<String>,
}

impl Fold {
    pub fn from(program: &Program, claim: &Obligation) -> Option<Self> {
        let Obligation::Function {
            implementation,
            contract,
            params,
            ..
        } = claim
        else {
            return None;
        };
        if !program.folds.contains_key(implementation) {
            return None;
        }
        let state = program.folds[implementation];
        let Some(&Sort::Array(element)) = params.last() else {
            unreachable!("checked fold signature")
        };
        let item = element.sort();
        Some(Self {
            body: *implementation,
            contract: *contract,
            initialized: params.len() == 1,
            state,
            item,
            state_ok: input_condition(program, state, "s"),
            item_ok: input_condition(program, item, "e"),
        })
    }

    pub fn header(&self, code: &mut String, i: usize) -> Result<()> {
        let state = self.state_ok.as_deref().unwrap_or("True");
        let item = self.item_ok.as_deref().unwrap_or("True");
        let (rule, seed) = if self.initialized {
            ("Initialized", format!(" seed{}", self.body))
        } else {
            ("VerifiedFold", String::new())
        };
        writeln!(code, "theorem folded{i} : Outcome.{rule} (fun s => {state}) (fun e => {item}){seed} step{} f{} := by", self.body, self.contract)?;
        Ok(())
    }

    fn cases(&self, code: &mut String, variable: &str, sort: Sort) -> Result<()> {
        if let Sort::Record(id) = sort {
            writeln!(
                code,
                "    all_goals cases {variable} using Record{id}.split"
            )?;
        }
        Ok(())
    }

    pub fn induction(&self, code: &mut String, i: usize, program: &Program) -> Result<()> {
        let step = self.body;
        let post = self.contract;
        if program.folds.contains_key(&post) {
            if self.initialized {
                writeln!(code, "  apply Outcome.start_contract _ _ seed{step} seed{post} step{step} step{post} same{post}
  · simp [Outcome.Agree] <;> decide +kernel")?;
            } else {
                writeln!(
                    code,
                    "  apply Outcome.fold_contract _ _ step{step} step{post} same{post}"
                )?;
            }
            writeln!(
                code,
                "  · intro s hs
    simp
  · intro acc item ha hi"
            )?;
            self.cases(code, "acc", self.state)?;
            self.cases(code, "item", self.item)?;
            abstract_large(code, program, Goal::Step(step, post))?;
            writeln!(code, "    all_goals simp_all (config := {{contextual := true}}) [Outcome.Agree] <;> grind")?;
        } else {
            if self.initialized {
                writeln!(
                    code,
                    "  apply Outcome.start_invariant _ _ seed{step} step{step} f{post}
  · simp [Outcome.run] <;> decide +kernel
  · intro xs acc item hx ha hi ih"
                )?;
            } else {
                writeln!(
                    code,
                    "  apply Outcome.fold_invariant _ _ step{step} f{post}
  · intro initial hs"
                )?;
                self.cases(code, "initial", self.state)?;
                writeln!(code, "    all_goals simp_all (config := {{contextual := true}}) [Outcome.run] <;> grind
  · intro initial xs acc item hs hx ha hi ih"
                )?;
                self.cases(code, "initial", self.state)?;
            }
            self.cases(code, "acc", self.state)?;
            self.cases(code, "item", self.item)?;
            writeln!(
                code,
                "    all_goals simp [Outcome.run, Outcome.meets_iff, Outcome.check] at * <;> grind"
            )?;
        }
        let mut conditions = String::new();
        let mut variables = String::new();
        let hs = if let Some(p) = self.state_ok.as_ref().filter(|_| !self.initialized) {
            write!(conditions, "{p} → ")?;
            variables.push_str(" hs");
            "hs"
        } else {
            "trivial"
        };
        // The induction also holds on mathematical lists beyond the
        // native array bound. The public claim uses the native domain.
        let native_variables = format!("{variables} native");
        let (hx, native_items) = if let Some(p) = &self.item_ok {
            write!(conditions, "(∀ e ∈ xs, {p}) → ")?;
            variables.push_str(" hx");
            ("hx", "native.2")
        } else {
            ("(by simp)", "(by simp)")
        };
        let state = self.state.lean();
        let item = self.item.lean();
        if self.initialized {
            writeln!(
                code,
                "theorem checked{i} : claim{i} := by
  intro xs{native_variables}
  exact Outcome.start_meets folded{i} xs {native_items}
theorem prefixes{i} : ∀ (xs : List ({item})) (k : Nat),
    {conditions}Outcome.RunsThrough step{step} (fun _ => f{post}) seed{step}.value xs k := by
  intro xs k{variables}
  exact Outcome.from_prefixes folded{i}.2 xs k {hx}"
            )?;
            return Ok(());
        }
        writeln!(
            code,
            "theorem checked{i} : claim{i} := by
  intro s xs{native_variables}
  exact (folded{i} s xs {hs} {native_items}).1
theorem prefixes{i} : ∀ (s : {state}) (xs : List ({item})) (k : Nat),
    {conditions}Outcome.RunsThrough step{step} f{post} s xs k := by
  intro s xs k{variables}
  exact Outcome.fold_prefixes folded{i} s xs k {hs} {hx}"
        )?;
        Ok(())
    }
}
