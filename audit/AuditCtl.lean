/- codex: the control for the axiom audit. A theorem proved with `sorry`, an axiom, and a theorem that uses the axiom,
audited by the same procedure as the release (audit/Audit.lean). The audit must report declarations=3,
axiom_declarations=1, sorryAx_dependents=1 and nonallowlisted=3, and Lean must warn that a declaration uses `sorry`. -/
import Lean

open Lean Elab Command

-- BEGIN AUDIT PROCEDURE (identical in audit/Audit.lean and audit/AuditCtl.lean; scripts/check_audit.py compares them)
/-- The audit of the declarations `names`, printed under `tag`: how many there are and how many are theorems; how many
are `axiom` declarations; how many depend on `sorryAx`; how many depend on an axiom other than `propext`,
`Classical.choice` and `Quot.sound` (by `collectAxioms`, as `#print axioms` reports them), each such one named; and
every axiom used. -/
def lexAudit (tag : String) (names : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let penv := env.setExporting false
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut nThm : Nat := 0
  let mut nAxDecl : Nat := 0
  let mut nSorry : Nat := 0
  let mut nBad : Nat := 0
  let mut used : Array Name := #[]
  for c in names do
    let some ci := penv.find? c
      | throwError "LEXAUDIT {tag}: {c} is not in the environment"
    if ci matches .thmInfo _ then
      nThm := nThm + 1
    if ci matches .axiomInfo _ then
      nAxDecl := nAxDecl + 1
      logInfo m!"LEXAUDIT {tag} AXIOM {c}"
    let axs ← collectAxioms c
    for a in axs do
      if !used.contains a then
        used := used.push a
    if axs.contains ``sorryAx then
      nSorry := nSorry + 1
    let bad := axs.filter (fun a => !allowed.contains a)
    if !bad.isEmpty then
      nBad := nBad + 1
      logInfo m!"LEXAUDIT {tag} BAD {c} uses {bad}"
  let usedS := ",".intercalate ((used.qsort Name.lt).toList.map toString)
  logInfo m!"LEXAUDIT {tag} declarations={names.size}"
  logInfo m!"LEXAUDIT {tag} theorems={nThm}"
  logInfo m!"LEXAUDIT {tag} axiom_declarations={nAxDecl}"
  logInfo m!"LEXAUDIT {tag} sorryAx_dependents={nSorry}"
  logInfo m!"LEXAUDIT {tag} nonallowlisted={nBad}"
  logInfo m!"LEXAUDIT {tag} USED {usedS}"
-- END AUDIT PROCEDURE

namespace LexCtl
theorem ctl_sorry : (1 : Nat) + 1 = 3 := by sorry
axiom ctl_ax : (1 : Nat) = 2
theorem ctl_uses_ax : (2 : Nat) = 1 := ctl_ax.symm
end LexCtl

#eval lexAudit "control" #[``LexCtl.ctl_sorry, ``LexCtl.ctl_ax, ``LexCtl.ctl_uses_ax]
