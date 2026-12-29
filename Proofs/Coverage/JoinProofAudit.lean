import Lean

open Lean Elab Command

namespace JoinProofAudit

/-- Inspect proof dependencies without reducing the stored matrices. -/
def inventory (root : Name) : CommandElabM (Array String × Array String) := do
  let env ← getEnv
  let mut pending := #[root]
  let mut seen : NameSet := {}
  let mut scaled := #[]
  let mut frozen := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then
      continue
    seen := seen.insert name
    let label := name.toString
    if label.startsWith "LongReplay.real_" then
      scaled := scaled.push (label.drop "LongReplay.real_".length).toString
    if label.startsWith "LongReplay.leaf_" then
      frozen := frozen.push (label.drop "LongReplay.leaf_".length).toString
      continue
    if label.startsWith "LongReplay.m_" ∨ label.startsWith "LongReplay.p_" then
      continue
    if label.startsWith "Frankl.Literature.LongAudit." ∨ label.startsWith "LongReplay." then
      let some info := env.find? name | throwError "Missing declaration {name}"
      if let some proof := info.value? (allowOpaque := true) then
        pending := pending ++ proof.getUsedConstants
  return (scaled, frozen)

/-- Compare both verified leaf dependency sets with the source inventory. -/
def check (root : Name) (expected : Array String) : CommandElabM Unit := do
  let (scaled, frozen) ← inventory root
  let list := expected.qsort (· < ·)
  if scaled.qsort (· < ·) != list then
    throwError "Scaled leaf dependencies differ, found {scaled.size} of {expected.size}"
  if frozen.qsort (· < ·) != list then
    throwError "Frozen leaf dependencies differ, found {frozen.size} of {expected.size}"
  logInfo m!"{root} uses exactly {expected.size} scaled and frozen certificate leaves"

end JoinProofAudit
