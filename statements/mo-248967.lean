import Mathlib
/-! # Sum zero problems on the poset of structures of a combinatorial species
https://mathoverflow.net/questions/248967
-/
namespace OMA.S_mo_248967
open scoped Classical
abbrev TopIdx (P : Type*) [PartialOrder P] := {z : P // IsMax z}
abbrev RowIdx (P : Type*) [PartialOrder P] := {w : P // ¬ IsMax w}
noncomputable def incidence (P K : Type*) [PartialOrder P] [Field K] : Matrix (RowIdx P) (TopIdx P) K :=
  fun w z => if w.val ≤ z.val then 1 else 0
noncomputable def solutions (P K : Type*) [PartialOrder P] [Fintype P] [Field K] : Submodule K (TopIdx P → K) :=
  LinearMap.ker (incidence P K).mulVecLin
theorem main : ∀ (P K : Type*) [PartialOrder P] [Fintype P] [Field K],
    ∃ s : Finset (TopIdx P), ∃ b : Module.Basis {z : TopIdx P // z ∉ s} K (solutions P K),
      (incidence P K).rank = s.card ∧
      LinearIndependent K (fun z : s => (incidence P K).col z.val) ∧
      ∀ i j : {z : TopIdx P // z ∉ s}, (b i).val j.val = if j = i then (1 : K) else 0 := by sorry
end OMA.S_mo_248967
