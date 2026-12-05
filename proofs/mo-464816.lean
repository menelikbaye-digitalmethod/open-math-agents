import OMAStatements.S_mo_464816
import Mathlib

open OMA.S_mo_464816

theorem OMA.solution : type_of% @OMA.S_mo_464816.main := by
  intro H _ X A
  let P : Coalg H (Set X) := {
    run := fun s h => {x | A.run x h⁻¹ ∈ s}
    counit := by intro s; ext x; simp [A.counit]
    comult := by intro s a b; ext x; simp [A.comult] }
  refine ⟨P, ?_, ?_, ?_⟩
  · intro s x h hx
    change A.run (A.run x h) h⁻¹ ∈ s
    simpa [A.comult, A.counit] using hx
  · intro Z B R hR
    refine ⟨fun z => {x | R z x}, ⟨?_, fun _ _ => Iff.rfl⟩, ?_⟩
    · intro z h
      ext x
      change R (B.run z h) x ↔ R z (A.run x h⁻¹)
      constructor
      · intro hx
        simpa [B.comult, B.counit] using hR _ _ h⁻¹ hx
      · intro hx
        simpa [A.comult, A.counit] using hR _ _ h hx
    · intro g hg
      funext z
      exact Set.ext (fun x => (hg.2 z x).symm)
  · rintro rfl
    rfl
