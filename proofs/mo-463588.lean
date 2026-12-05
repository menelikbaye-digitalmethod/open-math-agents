import OMAStatements.S_mo_463588
import Mathlib

namespace OMA.P_mo_463588

private lemma abs_det_eq_one_of_mem_glZ {n : ℕ}
    {g : Matrix.GeneralLinearGroup (Fin n) ℝ} (hg : g ∈ OMA.S_mo_463588.glZ n) :
    |(g : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  rcases hg with ⟨A, rfl⟩
  have hdet : ((Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) A :
      Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det =
      ((A : Matrix (Fin n) (Fin n) ℤ).det : ℝ) := by
    change ((Int.castRingHom ℝ).mapMatrix (A : Matrix (Fin n) (Fin n) ℤ)).det = _
    rw [← RingHom.map_det]
    rfl
  rw [hdet]
  have hu : IsUnit (A : Matrix (Fin n) (Fin n) ℤ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]

private lemma abs_det_eq_one_of_finite_relIndex {n : ℕ}
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)}
    (hfin : (OMA.S_mo_463588.glZ n).relIndex Γ ≠ 0) :
    ∀ γ ∈ Γ, |(γ : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
  intro γ hγ
  have hcard : Nat.card (Γ ⧸ (OMA.S_mo_463588.glZ n).subgroupOf Γ) ≠ 0 := hfin
  have : Finite (Γ ⧸ (OMA.S_mo_463588.glZ n).subgroupOf Γ) :=
    Nat.finite_of_card_ne_zero hcard
  let x : Γ := ⟨γ, hγ⟩
  let q : ℕ → Γ ⧸ (OMA.S_mo_463588.glZ n).subgroupOf Γ := fun k => (x ^ k : Γ)
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite q
  have hex : ∃ k : ℕ, 0 < k ∧ γ ^ k ∈ OMA.S_mo_463588.glZ n := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
      have hmem : (x ^ i)⁻¹ * x ^ j ∈ (OMA.S_mo_463588.glZ n).subgroupOf Γ :=
        QuotientGroup.eq.mp heq
      have hpow : (x ^ i)⁻¹ * x ^ j = x ^ (j - i) := by
        rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le hlt.le]
      rw [hpow] at hmem
      simpa [Subgroup.mem_subgroupOf, x] using hmem
    · refine ⟨i - j, Nat.sub_pos_of_lt hgt, ?_⟩
      have hmem : (x ^ j)⁻¹ * x ^ i ∈ (OMA.S_mo_463588.glZ n).subgroupOf Γ :=
        QuotientGroup.eq.mp heq.symm
      have hpow : (x ^ j)⁻¹ * x ^ i = x ^ (i - j) := by
        rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_of_le hgt.le]
      rw [hpow] at hmem
      simpa [Subgroup.mem_subgroupOf, x] using hmem
  rcases hex with ⟨k, hk, hmem⟩
  have h1 : |((γ ^ k : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ).det| = 1 :=
    abs_det_eq_one_of_mem_glZ hmem
  have hpow_det : |(γ : Matrix (Fin n) (Fin n) ℝ).det| ^ k = 1 := by
    rw [← abs_pow, ← Matrix.det_pow]
    simpa [Units.val_pow_eq_pow_val] using h1
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hk.ne').mp hpow_det

private lemma not_compact_quotient_of_abs_det_eq_one {n : ℕ} (hn : 0 < n)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ))
    (hcomp : CompactSpace (Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ Γ))
    (hdet : ∀ γ ∈ Γ, |(γ : Matrix (Fin n) (Fin n) ℝ).det| = 1) : False := by
  let φ : Matrix.GeneralLinearGroup (Fin n) ℝ → ℝ :=
    fun g => |(g : Matrix (Fin n) (Fin n) ℝ).det|
  have hφ_cont : Continuous φ :=
    continuous_abs.comp ((continuous_id.matrix_det).comp Units.continuous_val)
  have hφ_inv : ∀ a b, QuotientGroup.leftRel Γ a b → φ a = φ b := by
    intro a b hab
    have hmem : a⁻¹ * b ∈ Γ := QuotientGroup.leftRel_apply.mp hab
    have hb : b = a * (a⁻¹ * b) := by group
    dsimp only [φ]
    rw [hb, Units.val_mul, Matrix.det_mul, abs_mul, hdet _ hmem, mul_one]
  let f : (Matrix.GeneralLinearGroup (Fin n) ℝ ⧸ Γ) → ℝ := Quotient.lift φ hφ_inv
  have hf_cont : Continuous f := hφ_cont.quotient_lift hφ_inv
  have hbdd : BddAbove (Set.range f) := (isCompact_range hf_cont).bddAbove
  rcases hbdd with ⟨M, hM⟩
  let r : ℝ := max M 0 + 1
  have hr_pos : 0 < r := by
    dsimp [r]
    linarith [le_max_right M 0]
  have hM_lt : M < r := by
    dsimp [r]
    linarith [le_max_left M 0]
  let i₀ : Fin n := ⟨0, hn⟩
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => if i = i₀ then r else 1)
  have hD_det : D.det = r := by
    simp [D, Matrix.det_diagonal]
  have hD_unit : IsUnit D.det := hD_det ▸ hr_pos.ne'.isUnit
  let g : Matrix.GeneralLinearGroup (Fin n) ℝ := Matrix.nonsingInvUnit D hD_unit
  have hfg : f (QuotientGroup.mk g) = r := by
    change |(g : Matrix (Fin n) (Fin n) ℝ).det| = r
    change |D.det| = r
    rw [hD_det, abs_of_pos hr_pos]
  have hle : r ≤ M := hM ⟨QuotientGroup.mk g, hfg⟩
  linarith

end OMA.P_mo_463588

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463588.main) := by
  rintro ⟨n, hn, h1 | h2⟩
  · rcases h1 with ⟨Γ, ⟨_, hcomp⟩, _, hfin⟩
    exact OMA.P_mo_463588.not_compact_quotient_of_abs_det_eq_one (by omega) Γ hcomp
      (OMA.P_mo_463588.abs_det_eq_one_of_finite_relIndex hfin)
  · rcases h2 with ⟨H, ⟨_, hcomp⟩, hsub, _⟩
    exact OMA.P_mo_463588.not_compact_quotient_of_abs_det_eq_one (by omega) H hcomp
      (fun h hh => OMA.P_mo_463588.abs_det_eq_one_of_mem_glZ (hsub hh))
