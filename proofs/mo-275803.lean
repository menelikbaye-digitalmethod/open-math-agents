import OMAStatements.S_mo_275803
import Mathlib

namespace MO275803

/-- `ℝ²` with the `ℓ¹` norm and the coordinatewise order -/
def L1 : Type := Fin 2 → ℝ

instance : AddCommGroup L1 := inferInstanceAs (AddCommGroup (Fin 2 → ℝ))
instance : Lattice L1 := inferInstanceAs (Lattice (Fin 2 → ℝ))
instance : IsOrderedAddMonoid L1 := inferInstanceAs (IsOrderedAddMonoid (Fin 2 → ℝ))
instance : Module ℝ L1 := inferInstanceAs (Module ℝ (Fin 2 → ℝ))
instance : PosSMulMono ℝ L1 := inferInstanceAs (PosSMulMono ℝ (Fin 2 → ℝ))

noncomputable instance : NormedAddCommGroup L1 :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x : Fin 2 → ℝ => |x 0| + |x 1|
      map_zero' := by
        show |(0 : Fin 2 → ℝ) 0| + |(0 : Fin 2 → ℝ) 1| = 0
        simp
      add_le' := fun x y => by
        show |x 0 + y 0| + |x 1 + y 1| ≤ (|x 0| + |x 1|) + (|y 0| + |y 1|)
        linarith [abs_add_le (x 0) (y 0), abs_add_le (x 1) (y 1)]
      neg' := fun x => by
        show |-(x 0)| + |-(x 1)| = |x 0| + |x 1|
        simp
      eq_zero_of_map_eq_zero' := fun x hx => by
        have h0 : x 0 = 0 := by
          have := abs_nonneg (x 0); have := abs_nonneg (x 1)
          exact abs_eq_zero.mp (by linarith)
        have h1 : x 1 = 0 := by
          have := abs_nonneg (x 0); have := abs_nonneg (x 1)
          exact abs_eq_zero.mp (by linarith)
        funext i
        fin_cases i
        · exact h0
        · exact h1 }

lemma norm_L1 (x : L1) : ‖x‖ = |(x : Fin 2 → ℝ) 0| + |(x : Fin 2 → ℝ) 1| := rfl

noncomputable instance : NormedSpace ℝ L1 where
  norm_smul_le c x := by
    rw [norm_L1, norm_L1]
    show |c * (x : Fin 2 → ℝ) 0| + |c * (x : Fin 2 → ℝ) 1| ≤ ‖c‖ * _
    rw [abs_mul, abs_mul, Real.norm_eq_abs]
    linarith

instance : HasSolidNorm L1 where
  solid x y h := by
    rw [norm_L1, norm_L1]
    have h0 : |(x : Fin 2 → ℝ) 0| ≤ |(y : Fin 2 → ℝ) 0| := h 0
    have h1 : |(x : Fin 2 → ℝ) 1| ≤ |(y : Fin 2 → ℝ) 1| := h 1
    exact add_le_add h0 h1

instance : FiniteDimensional ℝ L1 := inferInstanceAs (FiniteDimensional ℝ (Fin 2 → ℝ))
instance : CompleteSpace L1 := FiniteDimensional.complete ℝ L1

lemma max_abs (a b : ℝ) : max |a + b| |a - b| = |a| + |b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
  simp only [abs_of_nonneg, abs_of_nonpos, ha, hb] <;>
  rcases le_total 0 (a + b) with h1 | h1 <;> rcases le_total 0 (a - b) with h2 | h2 <;>
  simp only [abs_of_nonneg, abs_of_nonpos, h1, h2] <;>
  (apply le_antisymm <;> [apply max_le; skip]) <;>
  first | linarith | (apply le_max_of_le_left; linarith) | (apply le_max_of_le_right; linarith)

lemma pi_norm_two (v : Fin 2 → ℝ) : ‖v‖ = max |v 0| |v 1| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))).mpr
    intro i
    fin_cases i
    · simpa [Real.norm_eq_abs] using le_max_left _ _
    · simpa [Real.norm_eq_abs] using le_max_right _ _
  · apply max_le
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1

/-- the isometry `(a, b) ↦ (a + b, a - b)` from `ℓ¹(2)` onto `ℓ^∞(2)` -/
noncomputable def iso : L1 ≃ₗᵢ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![(x : Fin 2 → ℝ) 0 + (x : Fin 2 → ℝ) 1, (x : Fin 2 → ℝ) 0 - (x : Fin 2 → ℝ) 1]
  invFun v := (![(v 0 + v 1) / 2, (v 0 - v 1) / 2] : Fin 2 → ℝ)
  map_add' x y := by
    have h0 : (x + y : L1) 0 = (x : Fin 2 → ℝ) 0 + (y : Fin 2 → ℝ) 0 := rfl
    have h1 : (x + y : L1) 1 = (x : Fin 2 → ℝ) 1 + (y : Fin 2 → ℝ) 1 := rfl
    funext i; fin_cases i <;> simp [h0, h1] <;> ring
  map_smul' c x := by
    have h0 : (c • x : L1) 0 = c * (x : Fin 2 → ℝ) 0 := rfl
    have h1 : (c • x : L1) 1 = c * (x : Fin 2 → ℝ) 1 := rfl
    funext i; fin_cases i <;> simp [h0, h1] <;> ring
  left_inv x := by
    funext i; fin_cases i <;> simp <;> ring
  right_inv v := by
    funext i; fin_cases i <;> simp <;> ring
  norm_map' x := by
    show ‖(![_, _] : Fin 2 → ℝ)‖ = ‖x‖
    rw [pi_norm_two, norm_L1]
    simpa using max_abs ((x : Fin 2 → ℝ) 0) ((x : Fin 2 → ℝ) 1)

theorem solution : type_of% @OMA.S_mo_275803.main := by
  refine ⟨L1, Fin 2 → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun x y h => (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun i =>
      (show ‖x i‖ ≤ ‖y i‖ from by
        simpa [Real.norm_eq_abs] using (show |x i| ≤ |y i| from h i)).trans (norm_le_pi_norm y i)⟩,
    inferInstance, inferInstance, inferInstance, ⟨iso⟩, ?_⟩
  rintro ⟨e, he⟩
  -- `u = (1,0)`, `v = (0,1)` are positive and disjoint in `L1`, of norm 1, with `‖u + v‖ = 2`
  let u : L1 := (![1, 0] : Fin 2 → ℝ)
  let v : L1 := (![0, 1] : Fin 2 → ℝ)
  have hu0 : (0 : L1) ≤ u := by
    show ∀ i : Fin 2, (0 : ℝ) ≤ (![1, 0] : Fin 2 → ℝ) i
    intro i; fin_cases i <;> simp
  have hv0 : (0 : L1) ≤ v := by
    show ∀ i : Fin 2, (0 : ℝ) ≤ (![0, 1] : Fin 2 → ℝ) i
    intro i; fin_cases i <;> simp
  let w : L1 := (![1, 1] : Fin 2 → ℝ)
  have hadd : ∀ (x y : L1) (i : Fin 2), (x + y : L1) i = (x : Fin 2 → ℝ) i + (y : Fin 2 → ℝ) i :=
    fun _ _ _ => rfl
  have hsup : ∀ (x y : L1) (i : Fin 2), (x ⊔ y : L1) i = max ((x : Fin 2 → ℝ) i) ((y : Fin 2 → ℝ) i) :=
    fun _ _ _ => rfl
  have huw : u + v = w := by
    funext i; rw [hadd]; fin_cases i <;> simp [u, v, w]
  have huv : u + v = u ⊔ v := by
    rw [huw]; funext i; rw [hsup]; fin_cases i <;> simp [u, v, w]
  -- `e` preserves positivity
  have hpos : ∀ x : L1, 0 ≤ x → 0 ≤ e x := by
    intro x hx
    have := he x 0
    rw [sup_eq_left.mpr hx, map_zero] at this
    exact le_sup_right.trans_eq this.symm
  have hnu : ‖e u‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_L1]; simp [u]
  have hnv : ‖e v‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, norm_L1]; simp [v]
  have hnuv : ‖e (u + v)‖ = 2 := by
    rw [huw, LinearIsometryEquiv.norm_map, norm_L1]; simp [w]; norm_num
  have hsum : e (u + v) = e u ⊔ e v := by rw [huv, he]
  have hle : ‖e (u + v)‖ ≤ 1 := by
    rw [hsum]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have a0 := hpos u hu0 i
    have b0 := hpos v hv0 i
    have a1 : ‖e u i‖ ≤ 1 := hnu ▸ norm_le_pi_norm (e u) i
    have b1 : ‖e v i‖ ≤ 1 := hnv ▸ norm_le_pi_norm (e v) i
    simp only [Pi.sup_apply, Real.norm_eq_abs, Pi.zero_apply] at a0 b0 a1 b1 ⊢
    rw [abs_of_nonneg (le_sup_of_le_left a0)]
    rw [abs_of_nonneg a0] at a1
    rw [abs_of_nonneg b0] at b1
    exact sup_le a1 b1
  linarith

end MO275803

theorem OMA.solution : type_of% @OMA.S_mo_275803.main := MO275803.solution
