-- Inserted by tools/check.sh right after the imports of a submission that answers a value question
-- (data/placeholders.json); the command itself runs at the end of the file.
-- Same report as `#print axioms`, except that the value of the listed placeholders (defined as `sorry` upstream)
-- is not looked at; their type is. Any other sorry, axiom or use of the upstream theorem still shows up.
-- It is elaborated before the submission, and its report is built from `Name.toString` as a plain string, so
-- nothing the submission declares later (instances included) changes how the report is computed or printed.
open Lean Elab Command in
/-- Axioms a constant depends on, like `#print axioms`, except that the value of each constant after `skipping`
(a problem's answer placeholder, defined as `sorry` upstream) is not looked at; its type still is. -/
private partial def omaCollect (skip : NameSet) (c : Name) : StateT (NameSet × Array Name) CoreM Unit := do
  if (← get).1.contains c then return
  modify fun (v, a) => (v.insert c, a)
  let env ← getEnv
  let go (e : Expr) : StateT (NameSet × Array Name) CoreM Unit := e.getUsedConstants.forM (omaCollect skip)
  match env.find? c with
  | some (.axiomInfo _) => modify fun (v, a) => (v, a.push c)
  | some (.defnInfo d) => go d.type; unless skip.contains c do go d.value
  | some (.thmInfo t) => go t.type; unless skip.contains c do go t.value
  | some (.opaqueInfo o) => go o.type; unless skip.contains c do go o.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo ct) => go ct.type
  | some (.recInfo r) => go r.type
  | some (.inductInfo i) => go i.type; i.ctors.forM (omaCollect skip)
  | none => pure ()

open Lean in
/-- The report line, in the format of `#print axioms`, as a plain string. -/
private def omaReport (c : Name) (axs : Array Name) : String :=
  let q := String.append (String.append "'" (Name.toString c)) "'"
  if axs.isEmpty then String.append q " does not depend on any axioms"
  else String.append (String.append (String.append q " depends on axioms: [")
    (String.intercalate ", " (axs.toList.map Name.toString))) "]"

open Lean Elab Command in
elab "#oma_axioms " c:ident &" skipping " ss:ident* : command => do
  let cn ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo c
  let mut skip : NameSet := {}
  for s in ss do skip := skip.insert (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo s)
  let ((), (_, axs)) ← liftCoreM <| (omaCollect skip cn).run ({}, #[])
  logInfo (MessageData.ofFormat (Std.Format.text (omaReport cn (axs.qsort Name.lt))))
