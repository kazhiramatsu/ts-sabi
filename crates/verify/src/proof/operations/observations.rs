//! Replay observations computed by complete Lean decision procedures. Only
//! checked numeric literals, flags and known event names enter the certificate.
use super::{integer, natural, Feature, Proposal, Result};
use std::fmt::Write;

fn observation(answer: &str) -> Result<Option<[&str; 5]>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    match fields.as_slice() {
        ["none"] => Ok(None),
        [x, result, base, child, calls]
            if fields[..4].iter().all(|s| integer(s))
                && calls
                    .split(',')
                    .all(|c| matches!(c, "base.get" | "base.set" | "child.get" | "child.set")) =>
        {
            Ok(Some([x, result, base, child, calls]))
        }
        _ => Err("invalid class witness".into()),
    }
}

fn proxy(answer: &str) -> Result<Option<[&str; 9]>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    match fields.as_slice() {
        ["none"] => Ok(None),
        [x, y, v, frozen, writable, a, b, result, calls]
            if [x, y, v, a, b].iter().all(|s| integer(s))
                && [frozen, writable]
                    .iter()
                    .all(|s| matches!(**s, "true" | "false"))
                && (*result == "throw" || integer(result))
                && matches!(*calls, "set" | "set,get") =>
        {
            Ok(Some([x, y, v, frozen, writable, a, b, result, calls]))
        }
        _ => Err("invalid proxy witness".into()),
    }
}

fn class_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let Some([x, result, base, child, calls]) = observation(answer)? else {
        return Ok(None);
    };
    writeln!(
        code,
        r#"
def class_observation : Observation := ⟨{x}, {result}, {base}, {child}, "{calls}"⟩

theorem class_spec_witness : class_spec_file.counterexample = some class_observation := by rfl'

theorem class_spec_output (s : ECMA.Objects.Heap) :
    let out := finish class_spec_file.program s ({x})
    runFile (readTS sourceText) class_spec_file.name ({x}) s = some out ∧
    runFile (readJS emittedText) class_spec_file.name ({x}) s = some out ∧
    extract ({x}) out = some class_observation ∧ class_spec_file.holds class_observation = false :=
  class_spec_pair.counterexample class_spec_witness s"#
    )?;
    Ok(Some(format!(
        "({x}n), returned {result}n, base {base}n, child {child}n, calls {calls}"
    )))
}

fn proxy_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let Some([x, y, input, frozen, writable, a, b, result, calls]) = proxy(answer)? else {
        return Ok(None);
    };
    let (lean, status) = if result == "throw" {
        ("none".to_owned(), "threw TypeError".to_owned())
    } else {
        (format!("some ({result})"), format!("returned {result}n"))
    };
    writeln!(
        code,
        r#"
def proxy_observation : Observation := ⟨{x}, {y}, {input}, {frozen}, {writable}, {a}, {b}, {lean}, "{calls}"⟩

theorem proxy_spec_witness : proxy_spec_file.counterexample = some proxy_observation := by rfl'

theorem proxy_spec_output : Counterexample sourceText emittedText proxy_spec_file proxy_observation :=
  proxy_spec_pair.exposes proxy_spec_witness"#
    )?;
    Ok(Some(format!("({{x: {x}n, y: {y}n}}, {input}n), frozenX {frozen}, writableY {writable}, {status}, after {{x: {a}n, y: {b}n}}, calls {calls}")))
}

fn static_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [seed, initial, base, before, input, after, result, base_brand, own_brand] =
        fields.as_slice()
    else {
        return Err("missing static observation".into());
    };
    if !fields[..7].iter().all(|s| integer(s))
        || !fields[7..].iter().all(|b| matches!(*b, "true" | "false"))
    {
        return Err("invalid static witness".into());
    }
    writeln!(code, "
def static_observation : Observation :=
  ⟨{initial}, {base}, {before}, {input}, {after}, {result}, {base_brand}, {own_brand}⟩

theorem static_spec_seed : static_spec_file.program.seed static_observation.before = ({seed}) := by rfl'

theorem static_spec_witness : static_spec_file.counterexample = some static_observation := by rfl'

theorem static_spec_output : Counterexample sourceText emittedText static_spec_file static_observation :=
  static_spec_pair.exposes static_spec_witness")?;
    Ok(Some(format!("({seed}n) then ({input}n), initial {initial}n, base {base}n, before {before}n, after {after}n, returned {result}n, baseBrand {base_brand}, ownBrand {own_brand}")))
}

fn prototype_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [position, extensible, own, inherited, branded, accepted, repeated, matched, result] =
        fields.as_slice()
    else {
        return Err("missing prototype observation".into());
    };
    if !matches!(*position, "same" | "separate" | "cycle")
        || !fields[1..].iter().all(|b| matches!(*b, "true" | "false"))
    {
        return Err("invalid prototype witness".into());
    }
    writeln!(code, "
def prototype_observation : Observation :=
  ⟨⟨.{position}, {extensible}, {own}, {inherited}, {branded}⟩, ⟨{accepted}, {repeated}, {matched}, {result}⟩⟩

theorem prototype_spec_witness : prototype_spec_file.counterexample = some prototype_observation := by rfl'

theorem prototype_spec_output : Counterexample sourceText emittedText prototype_spec_file prototype_observation :=
  prototype_spec_pair.exposes prototype_spec_witness")?;
    Ok(Some(format!("(parent {position}, extensible {extensible}, own {own}, inherited {inherited}, branded {branded}), accepted {accepted}, repeated {repeated}, matched {matched}, returned {result}")))
}

fn assign_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [count, dst, src, other, result, x, y, a, b, c, d, u, v] = fields.as_slice() else {
        return Err("missing assign observation".into());
    };
    if !matches!(*count, "2" | "3")
        || !fields[1..5].iter().all(|n| natural(n))
        || !fields[5..].iter().all(|n| integer(n))
        || (*count == "2" && other != dst)
    {
        return Err("invalid assign witness".into());
    }
    let third = *count == "3";
    let extra = if third {
        format!(", #{other} {{x: {c}n, y: {d}n}}")
    } else {
        String::new()
    };
    writeln!(code, "
def assign_observation : Observation :=
  ⟨{dst}, {src}, {other}, {result}, ({x}, {y}), ({a}, {b}), ({c}, {d}), ({u}, {v})⟩

theorem assign_spec_arity : assign_spec_file.third.isSome = {third} := by rfl'

theorem assign_spec_witness : assign_spec_file.counterexample = some assign_observation := by rfl'

theorem assign_spec_output : Counterexample sourceText emittedText assign_spec_file assign_observation :=
  assign_spec_pair.exposes assign_spec_witness")?;
    Ok(Some(format!("(#{dst} {{x: {x}n, y: {y}n}}, #{src} {{x: {a}n, y: {b}n}}{extra}), returned #{result} {{x: {u}n, y: {v}n}}")))
}

fn computed_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [x, result, total, left, right, calls] = fields.as_slice() else {
        return Err("missing computed property observation".into());
    };
    if ![x, result, total, right].into_iter().all(|x| integer(x))
        || !calls
            .split(',')
            .all(|c| matches!(c, "2" | "get" | "value" | "left" | "right"))
    {
        return Err("invalid computed property observation".into());
    }
    let (stored, value) = match *left {
        "_" => ("none".into(), "absent".into()),
        n if integer(n) => (format!("some ({n})"), format!("{n}n")),
        _ => return Err("invalid left symbol".into()),
    };
    writeln!(
        code,
        r#"
def computed_observation : Observation := ⟨{x}, {result}, {total}, {stored}, {right}, "{calls}"⟩

theorem computed_witness : computed_file.counterexample = some computed_observation := by rfl'

theorem computed_output : Counterexample sourceText emittedText computed_file computed_observation :=
  computed_pair.exposes computed_witness"#
    )?;
    Ok(Some(format!(
        "({x}n), returned {result}n, total {total}n, left {value}, right {right}n, calls [{calls}]"
    )))
}

fn constructor_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [x, result, seed, base, step, delta] = fields.as_slice() else {
        return Err("missing constructor observation".into());
    };
    if ![x, seed, base].into_iter().all(|n| integer(n)) {
        return Err("invalid constructor input or state".into());
    }
    let optional = |v: &str| -> Result<(String, String)> {
        match v {
            "_" => Ok(("none".into(), "absent".into())),
            n if integer(n) => Ok((format!("some ({n})"), format!("{n}n"))),
            _ => Err("invalid optional constructor field".into()),
        }
    };
    let (out, display) = optional(result)?;
    let (s, s_value) = optional(step)?;
    let (d, d_value) = optional(delta)?;
    let result = if *result == "_" {
        "threw TypeError".into()
    } else {
        format!("returned {display}")
    };
    writeln!(code,"
def constructor_observation : Observation := ⟨{x}, {out}, {seed}, {base}, {s}, {d}⟩

theorem constructor_witness : constructor_file.counterexample = some constructor_observation := by rfl'

theorem constructor_output : Counterexample sourceText emittedText constructor_file constructor_observation :=
  constructor_pair.exposes constructor_witness")?;
    Ok(Some(format!(
        "({x}n), {result}, seed {seed}n, base {base}n, step {s_value}, delta {d_value}"
    )))
}

fn script_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [x, result, threw, reason, watched @ ..] = fields.as_slice() else {
        return Err("missing object script completion".into());
    };
    if !integer(x) {
        return Err("invalid object script input".into());
    }
    let (ret, error, completion) = match (*result, *threw, *reason) {
        ("_", "true", "_") => (
            "none".to_owned(),
            "none".to_owned(),
            "threw TypeError".to_owned(),
        ),
        ("_", "true", n) if integer(n) => (
            "none".to_owned(),
            format!("some ({n})"),
            format!("threw {n}n"),
        ),
        ("_", "false", "_") => (
            "none".to_owned(),
            "none".to_owned(),
            "returned undefined".to_owned(),
        ),
        (n, "false", "_") if integer(n) => (
            format!("some ({n})"),
            "none".to_owned(),
            format!("returned {n}n"),
        ),
        _ => return Err("inconsistent object script completion".into()),
    };
    let mut names = Vec::new();
    let mut cells = Vec::new();
    let mut shown = Vec::new();
    for field in watched {
        let (units, value) = field.split_once('=').ok_or("invalid watched cell")?;
        if !integer(value) {
            return Err("invalid watched bigint".into());
        }
        let mut name = String::new();
        let mut points = Vec::new();
        for raw in units.split(',') {
            if !natural(raw) {
                return Err("invalid watched name".into());
            }
            let point = raw.parse::<u32>()?;
            let ch = char::from_u32(point)
                .filter(|c| c.is_alphanumeric() || *c == '_' || *c == '$')
                .ok_or("invalid watched name character")?;
            name.push(ch);
            points.push(point);
        }
        if names.contains(&points) {
            return Err("duplicate watched cell".into());
        }
        names.push(points);
        cells.push(value);
        shown.push(format!("{name} = {value}n"));
    }
    let values = cells.join(", ");
    writeln!(code,"
def object_script_observation : Observation := ⟨{x}, {ret}, {threw}, {error}, [{values}]⟩

theorem object_script_cells : object_script_file.watched.map Prod.fst = {names:?} := by rfl'

theorem object_script_witness : object_script_file.counterexample = some object_script_observation := by rfl'

theorem object_script_output : Counterexample sourceText emittedText object_script_file object_script_observation :=
  object_script_pair.exposes object_script_witness")?;
    if shown.is_empty() {
        Ok(Some(format!("({x}n), {completion}")))
    } else {
        Ok(Some(format!("({x}n), {completion}, {}", shown.join(", "))))
    }
}

fn visibility_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [x, close, strict, stop, before, removed, after, own, extensible, value] =
        fields.as_slice()
    else {
        return Err("missing proxy visibility observation".into());
    };
    if !integer(x)
        || ![close, strict, own, extensible]
            .into_iter()
            .all(|b| matches!(*b, "true" | "false"))
    {
        return Err("invalid proxy visibility inputs or flags".into());
    }
    let optional = |s: &str| -> Result<(String, String)> {
        match s {
            "_" => Ok(("none".into(), "undefined".into())),
            "true" | "false" => Ok((format!("some {s}"), s.to_owned())),
            _ => Err("invalid optional boolean in proxy visibility observation".into()),
        }
    };
    let (stopped, s) = optional(stop)?;
    let (initial, b) = optional(before)?;
    let (deleted, d) = optional(removed)?;
    let (final_has, a) = optional(after)?;
    let (result, v) = match *value {
        "_" => ("none".to_owned(), "undefined".to_owned()),
        n if integer(n) => (format!("some ({n})"), format!("{n}n")),
        _ => return Err("invalid final proxy value".into()),
    };
    writeln!(code,"
def visibility_observation : Observation := ⟨{x}, {close}, {strict}, {stopped}, {initial}, {deleted}, {final_has}, {own}, {extensible}, {result}⟩

theorem visibility_witness : visibility_file.counterexample = some visibility_observation := by rfl'

theorem visibility_output : Counterexample sourceText emittedText visibility_file visibility_observation :=
  visibility_pair.exposes visibility_witness")?;
    Ok(Some(format!("({x}n, {close}, {strict}), stopped {s}, before {b}, removed {d}, after {a}, own {own}, extensible {extensible}, value {v}")))
}

fn setter_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [x, through, strict, assigned, accepted, threw, value, attempts] = fields.as_slice() else {
        return Err("missing setter observation".into());
    };
    if ![x, value, attempts].into_iter().all(|n| integer(n))
        || ![through, strict, threw]
            .into_iter()
            .all(|b| matches!(*b, "true" | "false"))
    {
        return Err("invalid setter observation".into());
    }
    let (assignment, a) = match *assigned {
        "_" => ("none".to_owned(), "undefined".to_owned()),
        n if integer(n) && *strict == "true" && *threw == "false" => {
            (format!("some ({n})"), format!("{n}n"))
        }
        _ => return Err("invalid strict assignment".into()),
    };
    let (acceptance, b) = match *accepted {
        "_" => ("none".to_owned(), "undefined"),
        b @ ("true" | "false") if *strict == "false" && *threw == "false" => {
            (format!("some {b}"), b)
        }
        _ => return Err("invalid Reflect.set result".into()),
    };
    if (*assigned == "_" && *accepted == "_") != (*threw == "true") {
        return Err("setter completion does not match the observation".into());
    }
    writeln!(code,"
def setter_observation : Observation := ⟨{x}, {through}, {strict}, {assignment}, {acceptance}, {threw}, {value}, {attempts}⟩

theorem setter_witness : setter_file.counterexample = some setter_observation := by rfl'

theorem setter_output : Counterexample sourceText emittedText setter_file setter_observation :=
  setter_pair.exposes setter_witness")?;
    Ok(Some(format!("({x}n, {through}, {strict}), assigned {a}, accepted {b}, threw {threw}, value {value}n, attempts {attempts}n")))
}

fn receiver_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [x, through, value, target, same, owns] = fields.as_slice() else {
        return Err("missing receiver observation".into());
    };
    if !integer(x)
        || !integer(target)
        || [through, same, owns]
            .into_iter()
            .any(|s| !matches!(*s, "true" | "false"))
    {
        return Err("invalid receiver observation".into());
    }
    let (option, display) = match *value {
        "_" => ("none".to_owned(), "undefined".to_owned()),
        n if integer(n) => (format!("some ({n})"), format!("{n}n")),
        _ => return Err("invalid private accessor result".into()),
    };
    writeln!(code,"
def receiver_observation : Observation := ⟨{x}, {through}, {option}, {target}, {same}, {owns}⟩

theorem receiver_witness : receiver_file.counterexample = some receiver_observation := by rfl'

theorem receiver_output : Counterexample sourceText emittedText receiver_file receiver_observation :=
  receiver_pair.exposes receiver_witness")?;
    Ok(Some(format!(
        "({x}n, {through}), value {display}, target {target}n, same {same}, owns {owns}"
    )))
}

fn factory_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [x, value, earlier, same, owns, reverse_same, reverse_owns] = fields.as_slice() else {
        return Err("missing factory observation".into());
    };
    if !integer(x) || !integer(value) || fields[2..].iter().any(|s| !matches!(*s, "true" | "false"))
    {
        return Err("invalid factory observation".into());
    }
    writeln!(code,"
def factory_observation : Observation := ⟨{x}, {value}, {earlier}, {same}, {owns}, {reverse_same}, {reverse_owns}⟩

theorem factory_witness : factory_file.counterexample = some factory_observation := by rfl'

theorem factory_output : Counterexample sourceText emittedText factory_file factory_observation :=
  factory_pair.exposes factory_witness")?;
    let display = if *earlier == "true" {
        format!("(0n) then ({x}n), value {value}n, same {same}, owns {owns}, reverseSame {reverse_same}, reverseOwns {reverse_owns}")
    } else {
        format!("({x}n), value {value}n")
    };
    Ok(Some(display))
}

fn graph_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [x, result] = fields.as_slice() else {
        return Err("missing object graph observation".into());
    };
    if !integer(x) || !integer(result) {
        return Err("invalid object graph observation".into());
    }
    writeln!(code,"
def object_graph_observation : Observation := ⟨{x}, {result}⟩

theorem object_graph_witness : object_graph_file.counterexample = some object_graph_observation := by rfl'

theorem object_graph_output : Counterexample sourceText emittedText object_graph_file object_graph_observation :=
  object_graph_pair.exposes object_graph_witness")?;
    Ok(Some(format!("({x}n), returned {result}n")))
}

fn local_evidence(code: &mut String, answer: &str) -> Result<Option<String>> {
    let fields = answer.split_ascii_whitespace().collect::<Vec<_>>();
    if fields == ["none"] {
        return Ok(None);
    }
    let [kind, x, result] = fields.as_slice() else {
        return Err("missing local object observation".into());
    };
    let has_input = match *kind {
        "arg" if integer(x) => true,
        "empty" if *x == "0" => false,
        _ => return Err("invalid local object input".into()),
    };
    if !integer(result) {
        return Err("invalid local object result".into());
    }
    writeln!(code, "
def local_observation : Observation := ⟨{x}, {result}⟩

theorem local_object_arity : local_object_file.input.isSome = {has_input} := by rfl'

theorem local_object_witness : local_object_file.counterexample = some local_observation := by rfl'

theorem local_object_output : Counterexample sourceText emittedText local_object_file local_observation :=
  local_object_pair.exposes local_object_witness")?;
    let args = if has_input {
        format!("{x}n")
    } else {
        String::new()
    };
    Ok(Some(format!("({args}), returned {result}n")))
}

pub(super) fn verify(
    feature: Feature,
    proposal: &Proposal<'_>,
    name: &str,
    code: &mut String,
    audits: &mut Vec<String>,
) -> Result<(String, usize)> {
    let prefix = feature.label();
    let fields = match feature {
        Feature::Script => r#"([toString o.input,(o.result.map toString).getD "_",
         toString o.threw,(o.reason.map toString).getD "_"] ++
       (object_script_file.watched.zip o.cells).map fun (cell : (List Nat × Nat) × Int) =>
         String.intercalate "," (cell.1.1.map toString) ++ "=" ++ toString cell.2)"#,
        Feature::Visibility => r#"[toString o.input, toString o.close, toString o.strict,
       (o.stopped.map toString).getD "_", (o.before.map toString).getD "_",
       (o.removed.map toString).getD "_", (o.after.map toString).getD "_",
       toString o.own, toString o.extensible, (o.value.map toString).getD "_"]"#,
        Feature::Setter => r#"[toString o.input, toString o.through, toString o.strict, (o.assigned.map toString).getD "_",
       (o.accepted.map toString).getD "_", toString o.threw, toString o.value, toString o.attempts]"#,
        Feature::Receiver => r#"[toString o.input, toString o.through, (o.value.map toString).getD "_",
       toString o.target, toString o.same, toString o.owns]"#,
        Feature::Factory => "[toString o.input, toString o.value, toString o.earlier, toString o.same,
       toString o.owns, toString o.reverseSame, toString o.reverseOwns]",
        Feature::Computed => r#"[toString o.input, toString o.result, toString o.total,
       (o.left.map toString).getD "_", toString o.right, o.calls]"#,
        Feature::Constructor => r#"[toString o.input, (o.result.map toString).getD "_",
       toString o.seed, toString o.base, (o.step.map toString).getD "_", (o.delta.map toString).getD "_"]"#,
        Feature::Graph => "[toString o.input, toString o.result]",
        Feature::Local => r#"[if local_object_file.input.isSome then "arg" else "empty", toString o.input, toString o.result]"#,
        Feature::ClassSpec => "[toString o.input, toString o.result, toString o.baseValue, toString o.childValue, o.calls]",
        Feature::AssignSpec => r#"[if assign_spec_file.third.isSome then "3" else "2",
       toString o.dst, toString o.src, toString o.other, toString o.result,
       toString o.before.1, toString o.before.2, toString o.source.1, toString o.source.2,
       toString o.extra.1, toString o.extra.2, toString o.after.1, toString o.after.2]"#,
        Feature::StaticSpec => r#"[toString (static_spec_file.program.seed o.before),
       toString o.initial, toString o.base, toString o.before, toString o.input,
       toString o.after, toString o.result, toString o.baseBrand, toString o.ownBrand]"#,
        Feature::PrototypeSpec => r#"[(match o.profile.position with
          | .same => "same" | .separate => "separate" | .cycle => "cycle"),
       toString o.profile.extensible, toString o.profile.own, toString o.profile.inherited,
       toString o.profile.branded, toString o.reply.accepted, toString o.reply.repeated,
       toString o.reply.matched, toString o.reply.result]"#,
        Feature::ProxySpec => r#"[toString o.beforeX, toString o.beforeY, toString o.input,
       toString o.frozenX, toString o.writableY, toString o.afterX, toString o.afterY,
       (o.result.map toString).getD "throw", o.calls]"#,
        _ => return Err("missing observation format".into()),
    };
    let answer = proposal.run(&format!(
        r#"  match {prefix}_file.counterexample with
  | none => IO.println "none"
  | some o => IO.println (String.intercalate " " {fields})"#
    ))?;
    writeln!(code, "\nopen {}", feature.scope())?;
    if feature == Feature::Script {
        writeln!(code, "
theorem object_script_replay (x : Int) :
    ∃ out, runFile (readTS sourceText) object_script_file.name x = some out ∧
      runFile (readJS emittedText) object_script_file.name x = some out ∧
      observe x object_script_file.indices out = some (object_script_file.observation x) ∧
      ECMA.Objects.Replay.replay (object_script_file.program.allocate x) out.events = some out.heap :=
  object_script_pair.replayed x")?;
        audits.push("object_script_replay".into());
    }
    let witness = match feature {
        Feature::Script => script_evidence(code, &answer)?,
        Feature::Visibility => visibility_evidence(code, &answer)?,
        Feature::Setter => setter_evidence(code, &answer)?,
        Feature::Receiver => receiver_evidence(code, &answer)?,
        Feature::Factory => factory_evidence(code, &answer)?,
        Feature::Computed => computed_evidence(code, &answer)?,
        Feature::Constructor => constructor_evidence(code, &answer)?,
        Feature::Graph => graph_evidence(code, &answer)?,
        Feature::Local => local_evidence(code, &answer)?,
        Feature::ClassSpec => class_evidence(code, &answer)?,
        Feature::ProxySpec => proxy_evidence(code, &answer)?,
        Feature::StaticSpec => static_evidence(code, &answer)?,
        Feature::PrototypeSpec => prototype_evidence(code, &answer)?,
        Feature::AssignSpec => assign_evidence(code, &answer)?,
        _ => unreachable!(),
    };
    if let Some(display) = witness {
        writeln!(
            code,
            "
theorem {prefix}_program : ¬ ProgramCorrect sourceText emittedText :=
  {}",
            match feature {
                Feature::Script => "object_script_pair.refuted object_script_witness",
                Feature::Visibility => "visibility_pair.refuted visibility_witness",
                Feature::Setter => "setter_pair.refuted setter_witness",
                Feature::Receiver => "receiver_pair.refuted receiver_witness",
                Feature::Factory => "factory_pair.refuted factory_witness",
                Feature::Computed => "computed_pair.refuted computed_witness",
                Feature::Constructor => "constructor_pair.refuted constructor_witness",
                Feature::Graph => "object_graph_pair.refuted object_graph_witness",
                Feature::Local => "local_object_pair.refuted local_object_witness",
                Feature::StaticSpec => "static_spec_pair.refuted static_spec_witness",
                Feature::PrototypeSpec => "prototype_spec_pair.refuted prototype_spec_witness",
                Feature::ProxySpec => "proxy_spec_pair.refuted proxy_spec_witness",
                Feature::AssignSpec => "assign_spec_pair.refuted assign_spec_witness",
                _ => "by\n    intro ok\n    have accepted := program_iff.mpr ok\n    exact Bool.noConfusion (show false = true from accepted)",
            }
        )?;
        if feature == Feature::Script {
            audits.push("object_script_cells".into());
        }
        if feature == Feature::StaticSpec {
            audits.push("static_spec_seed".into());
        }
        if matches!(feature, Feature::AssignSpec | Feature::Local) {
            audits.push(format!("{prefix}_arity"));
        }
        audits.extend([format!("{prefix}_witness"), format!("{prefix}_output")]);
        return Ok((
            format!("{name}: counterexample {display}, postcondition false"),
            1,
        ));
    }
    writeln!(
        code,
        "
theorem {prefix}_program : ProgramCorrect sourceText emittedText :=
  {prefix}_pair.correct (by rfl')"
    )?;
    Ok((format!("{name}: {}", feature.note()), 0))
}

#[test]
fn object_script_observations_keep_caught_and_uncaught_completions_separate() -> Result<()> {
    let mut code = String::new();
    for broken in [
        "0 1 true _",
        "0 _ false 2",
        "0 _ true 1 97=1 97=2",
        "0 1 false _ 93=2",
        "1 0 false _ 97=2]",
        "0 0 true 1",
    ] {
        assert!(script_evidence(&mut code, broken).is_err());
    }
    assert!(code.is_empty());
    assert_eq!(
        script_evidence(&mut code, "0 _ true _ 97=3 98=-2")?.as_deref(),
        Some("(0n), threw TypeError, a = 3n, b = -2n")
    );
    assert!(code.contains("[[97], [98]]"));
    assert_eq!(
        script_evidence(&mut code, "1 _ false _")?.as_deref(),
        Some("(1n), returned undefined")
    );
    Ok(())
}

#[test]
fn proxy_visibility_witness_requires_complete_typed_flags() -> Result<()> {
    let mut code = String::new();
    let fields = "0 false false _ false false false false true _";
    let shown = visibility_evidence(&mut code, fields)?.unwrap();
    assert!(shown.ends_with("extensible true, value undefined"));
    assert!(code.contains("none, some false, some false, some false, false, true, none"));
    for bad in [
        fields.replace('_', "throw"),
        fields.replace("true", "_"),
        format!("{fields} 0"),
        fields.replace("0 ", "x "),
    ] {
        assert!(visibility_evidence(&mut code, &bad).is_err());
    }
    Ok(())
}

#[test]
fn setter_completion_and_partial_state_are_distinct() -> Result<()> {
    let mut code = String::new();
    for accepted in [
        "0 false false _ false false 2 1",
        "1 true true _ _ true 2 1",
        "0 false true 2 _ false 2 1",
    ] {
        assert!(setter_evidence(&mut code, accepted)?.is_some());
    }
    for malformed in [
        "1 false true 2 true false 2 1",
        "1 true false _ _ false 2 1",
        "0 true true -1 _ true 2 1",
        "0 false true 2 _ false 2] 1",
    ] {
        assert!(setter_evidence(&mut code, malformed).is_err());
    }
    Ok(())
}

#[test]
fn private_receiver_distinguishes_undefined_and_bigint() -> Result<()> {
    let mut code = String::new();
    assert!(receiver_evidence(&mut code, "0 true _ 0 true false")?
        .unwrap()
        .contains("value undefined"));
    assert!(receiver_evidence(&mut code, "0 false 0 0 true false")?
        .unwrap()
        .contains("value 0n"));
    for bad in [
        "1 false false 0 true false",
        "0 2 _ 0 true true",
        "-1 true -0 0 true false",
        "0 false _ 0 false false]",
    ] {
        assert!(receiver_evidence(&mut code, bad).is_err());
    }
    Ok(())
}

#[test]
fn factory_witness_preserves_history_and_validates_brands() -> Result<()> {
    let mut code = String::new();
    assert!(
        factory_evidence(&mut code, "5 -2 true true true false false")?
            .unwrap()
            .starts_with("(0n) then (5n)")
    );
    assert_eq!(
        factory_evidence(&mut code, "7 0 false false false false false")?.as_deref(),
        Some("(7n), value 0n")
    );
    for bad in [
        "1 false false true true true true",
        "0 1 true false true",
        "-0 1 true true true false false",
        "1 0 false true true true false]",
    ] {
        assert!(factory_evidence(&mut code, bad).is_err());
    }
    Ok(())
}

#[test]
fn computed_calls_cannot_inject_lean_tokens() -> Result<()> {
    let mut code = String::new();
    assert!(computed_evidence(&mut code, "0 1033 1025 6 2 2,get,value,right,left,get")?.is_some());
    for bad in [
        "0 1 2 _ 0 get,property",
        "1 2 3 _ 1 a,b",
        r#"0 0 0 -1 1 get""#,
    ] {
        assert!(computed_evidence(&mut code, bad).is_err());
    }
    Ok(())
}

#[test]
fn constructor_witness_captures_partial_state() -> Result<()> {
    let mut code = String::new();
    assert_eq!(
        constructor_evidence(&mut code, "0 _ 0 1 _ _")?.as_deref(),
        Some("(0n), threw TypeError, seed 0n, base 1n, step absent, delta absent")
    );
    assert!(constructor_evidence(&mut code, "1 6 1 2 2 4")?
        .unwrap()
        .contains("returned 6n"));
    for bad in [
        "-0 _ 0 1 _ _",
        "0 none 0 1 _ _",
        "1 6 1 _ 2 4",
        "1 6 1 2 2 4+2",
    ] {
        assert!(constructor_evidence(&mut code, bad).is_err());
    }
    Ok(())
}

#[test]
fn local_inputs_replay_with_the_declared_arity() -> Result<()> {
    let mut code = String::new();
    assert_eq!(
        local_evidence(&mut code, "arg -2 3")?.as_deref(),
        Some("(-2n), returned 3n")
    );
    assert_eq!(
        local_evidence(&mut code, "empty 0 -3")?.as_deref(),
        Some("(), returned -3n")
    );
    for bad in [
        "empty 1 4",
        "empty 0 x",
        "arg 01 3",
        "arg 0 -0",
        "arg 0 3 extra",
    ] {
        assert!(local_evidence(&mut code, bad).is_err());
    }
    Ok(())
}

#[test]
fn witnesses_preserve_repeated_calls_and_aliases() -> Result<()> {
    let sample = "1 9 5 10 0 10 15 false true";
    let mut code = String::new();
    assert!(static_evidence(&mut code, sample)?
        .unwrap()
        .starts_with("(1n) then (0n)"));
    assert!(code.contains("static_spec_seed"));
    assert!(static_evidence(&mut code, "1 9 5 10 0 10 15 false 1").is_err());
    assert!(prototype_evidence(
        &mut code,
        "different false false true true true true false false"
    )
    .is_err());
    assert!(prototype_evidence(
        &mut code,
        "cycle true true true true false false true false"
    )?
    .is_some());
    Ok(())
}

#[test]
fn assign_witness_checks_arity_and_reference_identity() -> Result<()> {
    let example = "3 0 1 0 0 0 1 2 3 0 1 2 3";
    let msg = assign_evidence(&mut String::new(), example)?.unwrap();
    assert_eq!(msg.matches("#0").count(), 3);
    for input in [
        "1 0 1 0 0 0 1 2 3 0 1 2 3",
        "2 0 1 2 0 0 1 2 3 0 1 2 3",
        "3 -1 1 0 0 0 1 2 3 0 1 2 3",
        "3 0 1 0 0 0 1 2 3 0 1 2 3]",
    ] {
        assert!(assign_evidence(&mut String::new(), input).is_err());
    }
    Ok(())
}

#[test]
fn proxy_witness_preserves_flags_and_abrupt_completion() -> Result<()> {
    let case = "2 2 1 true true 2 3 throw set";
    assert!(proxy(case)?.is_some());
    assert!(proxy("-3 2 1 false true -3 3 3 set,get")?.is_some());
    assert!(proxy("none")?.is_none());
    for (token, bad) in [
        ("throw", "none"),
        ("true", "1"),
        ("set", "get,set"),
        ("3", "03"),
    ] {
        assert!(proxy(&case.replace(token, bad)).is_err());
    }
    Ok(())
}

#[test]
fn class_witness_checks_all_four_numbers_and_every_event() -> Result<()> {
    assert_eq!(
        observation("-33 0 78 -2 child.get,base.get")?,
        Some(["-33", "0", "78", "-2", "child.get,base.get"])
    );
    assert!(observation("none\n")?.is_none());
    for s in [
        "none 42",
        "1 2 3 child.set",
        "1 2 3 4 child.get,",
        "00 0 0 0 base.set",
        "0 0 -0 0 base.set",
        "0 0 1 0 \"base.get\"",
        "0 0 0 0 child.delete",
    ] {
        assert!(observation(s).is_err(), "{s}");
    }
    Ok(())
}
