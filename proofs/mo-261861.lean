import OMAStatements.S_mo_261861
import Mathlib
open OMA.S_mo_261861
private instance sphereLC (n : ℕ) : LocallyCompactSpace (S n) := by
  haveI : CompactSpace (S n) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V n) 1)
  infer_instance
theorem OMA.solution : type_of% @OMA.S_mo_261861.main := by
  intro n hn
  have hf (x : S n) : MulAction.stabilizer ℤˣ x = ⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    rcases Int.units_eq_one_or g with rfl | rfl
    · simp
    have he := congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hg)
    change (-1 : ℤˣ) • (x.val : V n) = x.val at he
    simp [Units.smul_def] at he
    have hx := x.property
    change dist x.val 0 = 1 at hx
    have hz : x.val = 0 := by linear_combination (norm := module) (- (1/2 : ℝ)) • he
    simp [hz] at hx
  have h := isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul (G := ℤˣ) (E := S n)
  have hu : IsCoveringMapOn (Quotient.mk (MulAction.orbitRel ℤˣ (S n))) Set.univ := by
    simpa [hf] using h
  exact isCoveringMap_iff_isCoveringMapOn_univ.mpr hu
