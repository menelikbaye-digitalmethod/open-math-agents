import OMAReductions.R_opg_waring_rank_of_determinant_R1

/-!
Reduction of `OMA.R_opg_waring_rank_of_determinant_R1.H2` (`∀ x, HasPowerSum x → 18 ≤ x`)
to two lower-bound statements:
1. `H1`: `¬ HasPowerSum 16` (no 16-term power-sum decomposition of `det₃`).
2. `H2`: no nondegenerate, pairwise-nonproportional 17-term power-sum decomposition of `det₃`.

Monotonicity of `HasPowerSum` reduces `∀ x, HasPowerSum x → 18 ≤ x` to `¬ HasPowerSum 17`,
and zero-form / proportional-form elimination over `ℂ` reduces any degenerate 17-term
power sum to a 16-term power sum.
-/

namespace OMA.R_opg_waring_rank_of_determinant_R1_H2_R1

open OMA.S_opg_waring_rank_of_determinant

private lemma linearForm_zero : linearForm (0 : Entry → ℂ) = 0 := by
  simp [linearForm]

private lemma linearForm_smul (c : ℂ) (f : Entry → ℂ) :
    linearForm (fun e => c * f e) = MvPolynomial.C c * linearForm f := by
  simp only [linearForm, map_mul, Finset.mul_sum, mul_assoc]

private lemma exists_cube_root (z : ℂ) : ∃ w : ℂ, w ^ 3 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 3), ?_⟩
    rw [← Complex.exp_nat_mul]
    have hmul : (3 : ℕ) * (Complex.log z / 3) = Complex.log z := by push_cast; ring
    rw [hmul, Complex.exp_log hz]

private lemma hasPowerSum_mono {r s : ℕ} (hrs : r ≤ s) (hr : HasPowerSum r) : HasPowerSum s := by
  rcases hr with ⟨coeff, hcoeff⟩
  refine ⟨fun k => if hk : (k : ℕ) < r then coeff ⟨k, hk⟩ else 0, ?_⟩
  rw [hcoeff]
  have hinj : Function.Injective (Fin.castLE hrs) :=
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)
  have himg : (∑ a : Fin r, linearForm (coeff a) ^ 3) =
      ∑ k ∈ Finset.univ.image (Fin.castLE hrs),
        linearForm (if hk : (k : ℕ) < r then coeff ⟨k, hk⟩ else 0) ^ 3 := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [a.isLt]
  rw [himg]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro k _ hk
  rw [Finset.mem_image] at hk
  have hnot : ¬ (k : ℕ) < r := fun h => hk ⟨⟨k, h⟩, Finset.mem_univ _, rfl⟩
  simp [hnot, linearForm_zero]

private lemma hasPowerSum_pred_of_zero {n : ℕ} (coeff : Fin (n + 1) → Entry → ℂ)
    (hsum : genericDeterminant = ∑ k : Fin (n + 1), linearForm (coeff k) ^ 3)
    (i : Fin (n + 1)) (hi : coeff i = 0) : HasPowerSum n := by
  refine ⟨fun k => coeff (i.succAbove k), ?_⟩
  rw [hsum, Fin.sum_univ_succAbove _ i, hi, linearForm_zero, zero_pow (by norm_num), zero_add]

private lemma hasPowerSum_pred_of_proportional {n : ℕ} (coeff : Fin (n + 1) → Entry → ℂ)
    (hsum : genericDeterminant = ∑ k : Fin (n + 1), linearForm (coeff k) ^ 3)
    (i j : Fin (n + 1)) (hij : i ≠ j) (c : ℂ) (hprop : coeff j = fun e => c * coeff i e) :
    HasPowerSum n := by
  obtain ⟨w, hw⟩ := exists_cube_root (1 + c ^ 3)
  let coeff' : Fin (n + 1) → Entry → ℂ :=
    fun k => if k = i then (fun e => w * coeff i e) else if k = j then 0 else coeff k
  have hj_ne : j ≠ i := hij.symm
  have hj0 : coeff' j = 0 := by simp [coeff', hj_ne]
  refine hasPowerSum_pred_of_zero coeff' ?_ j hj0
  rw [hsum]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem]
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem]
  have hrest :
      (∑ k ∈ (Finset.univ.erase i).erase j, linearForm (coeff' k) ^ 3) =
      ∑ k ∈ (Finset.univ.erase i).erase j, linearForm (coeff k) ^ 3 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [coeff', hki, hkj]
  rw [hrest]
  have hpair :
      linearForm (coeff' i) ^ 3 + linearForm (coeff' j) ^ 3 =
      linearForm (coeff i) ^ 3 + linearForm (coeff j) ^ 3 := by
    have hci : coeff' i = fun e => w * coeff i e := by simp [coeff']
    rw [hci, hj0, linearForm_zero, zero_pow (by norm_num), add_zero]
    rw [hprop, linearForm_smul w, linearForm_smul c]
    have hpoly : (MvPolynomial.C w * linearForm (coeff i)) ^ 3 =
        linearForm (coeff i) ^ 3 + (MvPolynomial.C c * linearForm (coeff i)) ^ 3 := by
      calc (MvPolynomial.C w * linearForm (coeff i)) ^ 3
          = MvPolynomial.C (w ^ 3) * linearForm (coeff i) ^ 3 := by
            rw [mul_pow, ← map_pow]
        _ = MvPolynomial.C (1 + c ^ 3) * linearForm (coeff i) ^ 3 := by rw [hw]
        _ = (1 + MvPolynomial.C (c ^ 3)) * linearForm (coeff i) ^ 3 := by
            rw [map_add, map_one, map_pow]
        _ = linearForm (coeff i) ^ 3 + (MvPolynomial.C c * linearForm (coeff i)) ^ 3 := by
            rw [add_mul, one_mul, mul_pow, map_pow]
    exact hpoly
  rw [← add_assoc, hpair]
  ac_rfl

/-- No 16-term complex power-sum decomposition of the generic 3x3 determinant exists. -/
def H1 : Prop := ¬ HasPowerSum 16

/-- No nondegenerate, pairwise-nonproportional 17-term complex power-sum decomposition of the generic 3x3 determinant exists. -/
def H2 : Prop :=
  ¬ ∃ coeff : Fin 17 → Entry → ℂ,
    (∀ k : Fin 17, coeff k ≠ 0) ∧
    (∀ i j : Fin 17, i ≠ j → ∀ c : ℂ, coeff j ≠ fun e => c * coeff i e) ∧
    genericDeterminant = ∑ k : Fin 17, linearForm (coeff k) ^ 3

theorem main : H1 → H2 → OMA.R_opg_waring_rank_of_determinant_R1.H2 := by
  intro h1 h2 x hx
  by_contra hlt
  have hx17 : x ≤ 17 := by omega
  obtain ⟨coeff, hsum⟩ := hasPowerSum_mono hx17 hx
  by_cases hnz : ∃ k : Fin 17, coeff k = 0
  · obtain ⟨k, hk⟩ := hnz
    exact h1 (hasPowerSum_pred_of_zero coeff hsum k hk)
  · push Not at hnz
    by_cases hprop : ∃ i j : Fin 17, i ≠ j ∧ ∃ c : ℂ, coeff j = fun e => c * coeff i e
    · obtain ⟨i, j, hij, c, hc⟩ := hprop
      exact h1 (hasPowerSum_pred_of_proportional coeff hsum i j hij c hc)
    · push Not at hprop
      exact h2 ⟨coeff, hnz, hprop, hsum⟩

end OMA.R_opg_waring_rank_of_determinant_R1_H2_R1
