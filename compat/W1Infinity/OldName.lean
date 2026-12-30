module

public meta import Lean.Elab.Command

/-!
# The command `old_name`

`old_name A.b := C.d` makes `A.b` another name of the declaration `C.d`, for users of the package who still write the
old name. The files of this directory use it if the last part of a name has changed. Otherwise the command `export` of
Lean does the same.
-/

public meta section

open Lean Elab Command

/-- `old_name A.b := C.d` makes `A.b` another name of the declaration `C.d`. -/
elab "old_name " old:ident " := " new:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload new
  modifyEnv fun env => addAlias env old.getId name
