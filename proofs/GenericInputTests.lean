import GenericCallRead

-- Keep vacuous proofs separate from proofs for callable functions. The
-- bound alone is not a decision procedure for the argument type.
namespace ECMA.GenericInputs
open Source (letters)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def mixed := letters r#"export function impossible<T extends never>(x: T): T {
    return 1n as unknown as T;
}

export function disjoint<T extends number & string>(x: T): T {
    return x;
}

export function optional<T extends never>(x: T | undefined): T | undefined {
    return x;
}

export function absentRight<T, U extends never>(x: T, y: U): T {
    return x;
}

export function present<T extends object, U extends never>(x: T, y: U | null): T {
    return x;
}
"#

def forwarding := letters r#"export function through<T extends never>(x: T): T {
    return forced(x);
}

export function forced<T extends never>(x: T): T {
    return 1n as unknown as T;
}

export function reachable<T extends never>(x: T | null): T | null {
    return x;
}
"#

theorem mixed_results :
    (GenericModules.readTS mixed).map (fun file =>
      (file.verify, file.functions.map fun fn => fn.hasInput)) =
      some (true, [false, false, true, false, true]) := by rfl'

theorem forwarding_results :
    (GenericCalls.readTS forwarding).map (fun file =>
      (file.verify, file.functions.map fun fn => fn.hasInput)) =
      some (true, [false, false, true]) := by rfl'

end ECMA.GenericInputs
