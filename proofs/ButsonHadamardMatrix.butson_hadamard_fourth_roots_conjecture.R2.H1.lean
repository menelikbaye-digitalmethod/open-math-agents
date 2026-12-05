import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2
import Mathlib

/-! The doubly bordered construction of Kotsireas and Winterhof (arXiv:2212.10953).
The two sequences have complementary autocorrelations, and a reflection of the cyclic
index cancels the mixed products between the interior row blocks. -/

namespace ButsonLegendreBorder

open ButsonHadamardMatrix
open Complex (I)

private abbrev Index (l : ℕ) := Bool ⊕ (Fin l ⊕ Fin l)

private def corner : Bool → Bool → ℂ
  | false, false => I
  | false, true => -1
  | true, false => 1
  | true, true => -I

private def sign : Bool → ℂ
  | false => 1
  | true => -1

/-- Two borders and two cyclic blocks, with the column index reversed in the lower blocks. -/
private def bordered {l : ℕ} (a b : Fin l → ℂ) : Matrix (Index l) (Index l) ℂ
  | .inl r, .inl s => corner r s
  | .inl _, .inr (.inl _) => 1
  | .inl r, .inr (.inr _) => sign r
  | .inr (.inl _), .inl _ => 1
  | .inr (.inr _), .inl s => sign s
  | .inr (.inl i), .inr (.inl j) => a (j + i)
  | .inr (.inl i), .inr (.inr j) => b (j + i)
  | .inr (.inr i), .inr (.inl j) => -star (b (i - j))
  | .inr (.inr i), .inr (.inr j) => star (a (i - j))

private lemma mul_star_of_fourth_power {z : ℂ} (hz : z ^ 4 = 1) : z * star z = 1 := by
  have h : Complex.normSq z ^ 4 = (1 : ℝ) ^ 4 := by
    simpa only [map_pow, map_one, one_pow] using congrArg Complex.normSq hz
  have hn := (pow_left_inj₀ (Complex.normSq_nonneg z) zero_le_one (by decide : 4 ≠ 0)).mp h
  rw [Complex.star_def, Complex.mul_conj, hn, Complex.ofReal_one]

private lemma mixed_sum {l : ℕ} [NeZero l] (a b : Fin l → ℂ) (i k : Fin l) :
    (∑ j, a (j + i) * b (k - j)) = ∑ j, b (j + i) * a (k - j) := by
  let e : Fin l ≃ Fin l := Equiv.subLeft (k - i)
  calc
    _ = ∑ j, a (e j + i) * b (k - e j) :=
      (e.sum_comp fun j => a (j + i) * b (k - j)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have h₁ : e j + i = k - j := by
        change (k - i - j) + i = k - j
        abel
      have h₂ : k - e j = j + i := by
        change k - (k - i - j) = j + i
        abel
      rw [h₁, h₂, mul_comm]

private def rowProduct {S : Type*} [Fintype S] (M : Matrix S S ℂ) (i k : S) : ℂ :=
  ∑ j, M i j * star (M k j)

private lemma rowProduct_swap {S : Type*} [Fintype S] (M : Matrix S S ℂ) (i k : S) :
    star (rowProduct M i k) = rowProduct M k i := by
  simp only [rowProduct, star_sum, star_mul, star_star]

private theorem construct (l : ℕ) (hl : 0 < l) (a b : Fin l → ℂ)
    (roots : ∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1)
    (sumA : ∑ j, a j = 0) (sumB : ∑ j, b j = 1 + I)
    (correlation : ∀ i k : Fin l, i ≠ k →
      (∑ j, (a (j + i) * star (a (j + k)) + b (j + i) * star (b (j + k)))) = -2) :
    ∃ M, IsButsonHadamard (n := 2 * (l + 1)) 4 M := by
  classical
  let : NeZero l := ⟨hl.ne'⟩
  let H := bordered a b
  have fourth (i k : Index l) : H i k ^ 4 = 1 := by
    have ra (j : Fin l) := (roots j).1
    have rb (j : Fin l) := (roots j).2
    rcases i with r | (i | i) <;> rcases k with s | (k | k)
    all_goals
      (try cases r) <;> (try cases s) <;>
        simp only [H, bordered, corner, sign, ra, rb, Complex.I_pow_four, one_pow,
          Even.neg_pow (by decide : Even (4 : ℕ)), ← star_pow, star_one]

  have shiftSum (f : Fin l → ℂ) (i : Fin l) : (∑ j, f (j + i)) = ∑ j, f j :=
    Equiv.sum_comp (Equiv.addRight i) f
  have reflectSum (f : Fin l → ℂ) (i : Fin l) : (∑ j, f (i - j)) = ∑ j, f j :=
    (Equiv.subLeft i).sum_comp f
  have shiftA (i : Fin l) : (∑ j, a (j + i)) = 0 := (shiftSum a i).trans sumA
  have shiftB (i : Fin l) : (∑ j, b (j + i)) = 1 + I := (shiftSum b i).trans sumB
  have reflectA (i : Fin l) : (∑ j, a (i - j)) = 0 := (reflectSum a i).trans sumA
  have reflectB (i : Fin l) : (∑ j, b (i - j)) = 1 + I := (reflectSum b i).trans sumB
  have topCorrelation (i k : Fin l) (h : i ≠ k) :
      (∑ j, a (j + i) * star (a (j + k))) + (∑ j, b (j + i) * star (b (j + k))) = -2 := by
    simpa only [Finset.sum_add_distrib] using correlation i k h
  have bottomCorrelation (i k : Fin l) (h : i ≠ k) :
      (∑ j, star (b (i - j)) * b (k - j)) + (∑ j, star (a (i - j)) * a (k - j)) = -2 := by
    have reindex (f : Fin l → ℂ) :
        (∑ j, star (f (i - j)) * f (k - j)) =
          ∑ j, star (f (j + i)) * f (j + k) := by
      simpa only [Equiv.neg_apply, sub_eq_add_neg, add_comm] using
        Equiv.sum_comp (Equiv.neg (Fin l)) (fun j => star (f (j + i)) * f (j + k))
    rw [reindex b, reindex a, add_comm]
    simpa only [star_add, star_sum, star_mul, star_star, star_neg, star_ofNat, mul_comm] using
      congrArg (star : ℂ → ℂ) (topCorrelation i k h)

  have borderTop (r : Bool) (k : Fin l) : rowProduct H (.inl r) (.inr (.inl k)) = 0 := by
    cases r <;>
      simp [rowProduct, H, bordered, corner, sign, Fintype.sum_sum_type,
        ← map_sum (starRingEnd ℂ), shiftA, shiftB] <;> ring
  have borderBottom (r : Bool) (k : Fin l) :
      rowProduct H (.inl r) (.inr (.inr k)) = 0 := by
    cases r <;>
      simp [rowProduct, H, bordered, corner, sign, Fintype.sum_sum_type,
        reflectA, reflectB]
    all_goals ring
  have topBottom (i k : Fin l) : rowProduct H (.inr (.inl i)) (.inr (.inr k)) = 0 := by
    simp [rowProduct, H, bordered, sign, Fintype.sum_sum_type]
    rw [mixed_sum a b i k, neg_add_cancel]

  have ortho (i k : Index l) (h : i ≠ k) : rowProduct H i k = 0 := by
    rcases i with r | (i | i) <;> rcases k with s | (k | k)
    · cases r <;> cases s
      · exact (h rfl).elim
      · simp [rowProduct, H, bordered, corner, sign, Fintype.sum_sum_type]
      · simp [rowProduct, H, bordered, corner, sign, Fintype.sum_sum_type]
      · exact (h rfl).elim
    · exact borderTop r k
    · exact borderBottom r k
    · rw [← rowProduct_swap, borderTop, star_zero]
    · have h' : i ≠ k := fun he => h (by rw [he])
      simp only [rowProduct, H, bordered, Fintype.sum_sum_type, Fintype.sum_bool, star_one, mul_one]
      linear_combination topCorrelation i k h'
    · exact topBottom i k
    · rw [← rowProduct_swap, borderBottom, star_zero]
    · rw [← rowProduct_swap, topBottom, star_zero]
    · have h' : i ≠ k := fun he => h (by rw [he])
      simp only [rowProduct, H, bordered, sign, Fintype.sum_sum_type, Fintype.sum_bool,
        star_one, star_neg, star_star, neg_mul_neg, mul_one]
      linear_combination bottomCorrelation i k h'

  have card : Fintype.card (Index l) = 2 * (l + 1) := by
    simp [Index]
    omega
  let e : Fin (2 * (l + 1)) ≃ Index l :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card])
  refine ⟨H.submatrix e e, by decide, fun i k => fourth (e i) (e k), ?_⟩
  ext i k
  change (∑ j, H (e i) (e j) * star (H (e k) (e j))) = _
  rw [e.sum_comp (fun j => H (e i) j * star (H (e k) j))]
  change rowProduct H (e i) (e k) = _
  by_cases hik : i = k
  · subst k
    have unit (j : Index l) := mul_star_of_fourth_power (fourth (e i) j)
    simp only [rowProduct, unit, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul,
      Matrix.smul_apply, Matrix.one_apply, if_true, smul_eq_mul, mul_one]
  · rw [ortho _ _ (fun he => hik (e.injective he))]
    simp [Matrix.smul_apply, hik]

end ButsonLegendreBorder

theorem OMA.solution : OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2.H1 :=
  ButsonLegendreBorder.construct
