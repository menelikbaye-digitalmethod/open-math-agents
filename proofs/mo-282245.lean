import OMAStatements.S_mo_282245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282245.main := by
  intro g Λ b r _full E R _extends _alt _invariant _positive d pos _div leftBlock rightBlock
  constructor
  · intro hbij i
    obtain ⟨x, hx⟩ := hbij.2 (b.coord (Sum.inr i))
    have h1 : E x (b (Sum.inr i)) = 1 := by
      rw [hx]
      simp [Module.Basis.coord_apply]
    rw [rightBlock x i] at h1
    have hd_pos : 0 < d i := pos i
    have hd_dvd : d i ∣ 1 := ⟨b.equivFun x (Sum.inl i), h1.symm⟩
    have hle : d i ≤ 1 := Int.le_of_dvd (by norm_num) hd_dvd
    omega
  · intro hd
    constructor
    · intro x y hxy
      apply b.equivFun.injective
      ext k
      cases k with
      | inl i =>
        have h := congrArg (fun φ : Module.Dual ℤ Λ => φ (b (Sum.inr i))) hxy
        rw [rightBlock x i, rightBlock y i, hd i, one_mul, one_mul] at h
        exact h
      | inr i =>
        have h := congrArg (fun φ : Module.Dual ℤ Λ => φ (b (Sum.inl i))) hxy
        rw [leftBlock x i, leftBlock y i, hd i, one_mul, one_mul] at h
        linarith
    · intro φ
      let c : (Fin g ⊕ Fin g) → ℤ :=
        Sum.elim (fun i => φ (b (Sum.inr i))) (fun i => -φ (b (Sum.inl i)))
      refine ⟨b.equivFun.symm c, ?_⟩
      apply b.ext
      intro k
      cases k with
      | inl i =>
        rw [leftBlock, b.equivFun.apply_symm_apply]
        simp [c, hd i]
      | inr i =>
        rw [rightBlock, b.equivFun.apply_symm_apply]
        simp [c, hd i]
