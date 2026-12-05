import OMAStatements.S_mo_173259
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Positivity

/-!
The two samples at each x determine the intercept and slope of a polynomial
linear in y. For the square chain, each fixed offset from x-degree 2k−1 in
any fixed positive y-degree has a coefficient growing at least linearly in k.
This leaves room for any fixed polynomial perturbation at those offsets.
-/

namespace OMA.TutteChainInterpolation

open Polynomial OMA.S_mo_173259

private theorem eq_of_eval_away_one (p q : ℤ[X])
    (he : ∀ x : ℚ, x ≠ 1 → p.eval₂ (Int.castRingHom ℚ) x = q.eval₂ (Int.castRingHom ℚ) x) :
    p = q := by
  let r : ℚ[X] := p.map (Int.castRingHom ℚ) - q.map (Int.castRingHom ℚ)
  have hr : r * (X - C 1) = 0 := by
    apply Polynomial.funext
    intro x
    by_cases hx : x = 1
    · simp [hx]
    · simp [r, eval_map, he x hx]
  have hz : r = 0 := (mul_eq_zero.mp hr).resolve_right (X_sub_C_ne_zero 1)
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  exact sub_eq_zero.mp hz

private theorem linear_unique (P Q : Bivariate) (hP : LinearY P) (hQ : LinearY Q)
    (h : ∀ x : ℚ, x ≠ 1 →
      specializeX P x (1 + 1 / (x - 1)) = specializeX Q x (1 + 1 / (x - 1)) ∧
      specializeX P x (1 + 2 / (x - 1)) = specializeX Q x (1 + 2 / (x - 1))) : P = Q := by
  obtain ⟨p₀, p₁, rfl⟩ := hP
  obtain ⟨q₀, q₁, rfl⟩ := hQ
  have hpoint (x : ℚ) (hx : x ≠ 1) :
      p₀.eval₂ (Int.castRingHom ℚ) x = q₀.eval₂ (Int.castRingHom ℚ) x ∧
      p₁.eval₂ (Int.castRingHom ℚ) x = q₁.eval₂ (Int.castRingHom ℚ) x := by
    obtain ⟨h1,h2⟩ := h x hx
    simp only [specializeX, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, coe_eval₂RingHom] at h1 h2
    have hx' : x - 1 ≠ 0 := sub_ne_zero.mpr hx
    field_simp [hx'] at h1 h2
    have hslope : p₁.eval₂ (Int.castRingHom ℚ) x = q₁.eval₂ (Int.castRingHom ℚ) x := by
      linear_combination h2 - h1
    refine ⟨?_, hslope⟩
    rw [hslope] at h1
    have hzero : (x - 1) * (p₀.eval₂ (Int.castRingHom ℚ) x -
        q₀.eval₂ (Int.castRingHom ℚ) x) = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hx')
  rw [eq_of_eval_away_one p₀ q₀ (fun x hx => (hpoint x hx).1),
      eq_of_eval_away_one p₁ q₁ (fun x hx => (hpoint x hx).2)]

private noncomputable def block : ℤ[X] := X + X ^ 2 + X ^ 3

private theorem block_coeff_nonneg (i : ℕ) : 0 ≤ block.coeff i := by
  simp only [block, coeff_add, coeff_X_pow, coeff_X]
  split_ifs <;> norm_num

private theorem block_pow_nonneg (m i : ℕ) : 0 ≤ (block ^ m).coeff i := by
  induction m generalizing i with
  | zero => simp only [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ m ih =>
      rw [pow_succ, coeff_mul]
      exact Finset.sum_nonneg (fun z _ => mul_nonneg (ih z.1) (block_coeff_nonneg z.2))

private theorem block_pow_pos (m r : ℕ) (hr : r ≤ m) : 0 < (block ^ m).coeff (m + r) := by
  induction m generalizing r with
  | zero =>
      have hr0 : r = 0 := by omega
      subst r
      simp
  | succ m ih =>
      rw [pow_succ, coeff_mul]
      let f (ij : ℕ × ℕ) := (block ^ m).coeff ij.1 * block.coeff ij.2
      change 0 < ∑ ij ∈ Finset.antidiagonal (m + 1 + r), f ij
      have hf (ij : ℕ × ℕ) : 0 ≤ f ij :=
        mul_nonneg (block_pow_nonneg _ _) (block_coeff_nonneg _)
      by_cases h : r = 0
      · subst r
        have hm : (m, 1) ∈ Finset.antidiagonal (m + 1 + 0) := by simp
        refine (show 0 < f (m,1) from ?_).trans_le
          (Finset.single_le_sum (fun ij _ => hf ij) hm)
        simpa [f, block, coeff_add, coeff_X_pow, coeff_X] using ih 0 (by omega)
      · have hm : (m + (r - 1), 2) ∈ Finset.antidiagonal (m + 1 + r) := by simp; omega
        refine (show 0 < f (m + (r-1),2) from ?_).trans_le
          (Finset.single_le_sum (fun ij _ => hf ij) hm)
        simpa [f, block, coeff_add, coeff_X_pow, coeff_X] using ih (r - 1) (by omega)

private theorem choose_linear_lower (m j : ℕ) (hj : 0 < j) : m + 1 ≤ (j + m).choose j := by
  induction m with
  | zero => simp
  | succ m ih =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      rw [show j.succ + m.succ = (j.succ + m).succ by omega, Nat.choose_succ_succ]
      have h := Nat.choose_pos (show j ≤ j.succ + m by omega)
      omega

private theorem square_coeff (k i j : ℕ) : xyCoeff (squareChain k) i j =
    (k.choose j : ℤ) * (((X : ℤ[X]) ^ (k - 1)) * block ^ (k - j)).coeff i := by
  rw [xyCoeff, squareChain, coeff_C_mul, ← block, coeff_X_add_C_pow]
  rw [← mul_assoc, coeff_mul_natCast, mul_comm]

private theorem square_coeff_nonneg (k i j : ℕ) : 0 ≤ xyCoeff (squareChain k) i j := by
  rw [square_coeff, coeff_X_pow_mul']
  split_ifs
  · exact mul_nonneg (by positivity) (block_pow_nonneg _ _)
  · simp

private theorem square_coeff_grows (k i j : ℕ) (hk : 0 < k) (hj : j + 1 ≤ k)
    (hij : i + 2 * (j + 1) ≤ k) :
    (↑(k - (j + 1) + 1) : ℤ) ≤ xyCoeff (squareChain k) (2 * k - 1 + i) (j + 1) := by
  rw [square_coeff, show 2 * k - 1 + i = ((k - (j + 1)) + (i + j + 1)) + (k - 1) by omega,
    coeff_X_pow_mul]
  have hp := block_pow_pos (k - (j + 1)) (i + j + 1) (by omega)
  have hc : k - (j + 1) + 1 ≤ k.choose (j + 1) := by
    conv_rhs => rw [show k = (j + 1) + (k - (j + 1)) by omega]
    exact choose_linear_lower _ _ (by omega)
  have hci : (↑(k - (j + 1) + 1) : ℤ) ≤ (↑(k.choose (j + 1)) : ℤ) := by exact_mod_cast hc
  exact hci.trans (le_mul_of_one_le_right (by positivity) (by omega))

private noncomputable def perturb (k : ℕ) (D : Bivariate) : Bivariate :=
  C ((X : ℤ[X]) ^ (2 * k - 1)) * (X * D)

private theorem perturb_coeff (k i j : ℕ) (D : Bivariate) :
    xyCoeff (perturb k D) i j =
      if 2 * k - 1 ≤ i ∧ 0 < j then xyCoeff D (i - (2 * k - 1)) (j - 1) else 0 := by
  rw [xyCoeff, perturb, coeff_C_mul, coeff_X_pow_mul']
  by_cases hi : 2 * k - 1 ≤ i
  · cases j with
    | zero => simp [hi]
    | succ j => simp [hi, xyCoeff]
  · simp [hi]

private theorem support_perturbation (D : Bivariate) (hD : D ≠ 0) :
    ∃ bound : ℕ, ∀ k ≥ bound,
      ∃ Q : Bivariate, Q ≠ squareChain k ∧
        (∀ i j, 0 ≤ xyCoeff Q i j) ∧
        (∀ i j, xyCoeff Q i j = 0 ↔ xyCoeff (squareChain k) i j = 0) ∧
        Q - squareChain k = C ((X : ℤ[X]) ^ (2 * k - 1)) * (X * D) := by
  let M := D.natDegree
  let L := (Finset.range (M + 1)).sup fun j => (D.coeff j).natDegree
  let B := ∑ j ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (L + 1),
    (xyCoeff D i j).natAbs
  have hsize (i j : ℕ) (h : xyCoeff D i j ≠ 0) :
      i ≤ L ∧ j ≤ M ∧ (xyCoeff D i j).natAbs ≤ B := by
    have hj : j ≤ M := le_natDegree_of_ne_zero (by
      intro hz; apply h; simp [xyCoeff, hz])
    have hi : i ≤ L := (le_natDegree_of_ne_zero h).trans
      (Finset.le_sup (f := fun v => (D.coeff v).natDegree)
        (Finset.mem_range.mpr (by omega : j < M + 1)))
    have hirange : i ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
    have hjrange : j ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
    have hinner : (xyCoeff D i j).natAbs ≤
        ∑ a ∈ Finset.range (L + 1), (xyCoeff D a j).natAbs :=
      Finset.single_le_sum (f := fun a => (xyCoeff D a j).natAbs)
        (fun _ _ => Nat.zero_le _) hirange
    have houter : (∑ a ∈ Finset.range (L + 1), (xyCoeff D a j).natAbs) ≤ B :=
      Finset.single_le_sum (f := fun b =>
        ∑ a ∈ Finset.range (L + 1), (xyCoeff D a b).natAbs)
        (fun _ _ => Nat.zero_le _) hjrange
    exact ⟨hi, hj, hinner.trans houter⟩
  refine ⟨B + L + 2 * M + 4, ?_⟩
  intro k hk
  let Q := squareChain k + perturb k D
  have hQ (i j : ℕ) : xyCoeff Q i j =
      xyCoeff (squareChain k) i j + xyCoeff (perturb k D) i j := by simp [Q, xyCoeff]
  have hproperties (i j : ℕ) : 0 ≤ xyCoeff Q i j ∧
      (xyCoeff Q i j = 0 ↔ xyCoeff (squareChain k) i j = 0) := by
    by_cases hp : xyCoeff (perturb k D) i j = 0
    · rw [hQ, hp, add_zero]
      exact ⟨square_coeff_nonneg _ _ _, Iff.rfl⟩
    · have hcond : 2 * k - 1 ≤ i ∧ 0 < j := by
        by_contra hbad
        exact hp (by rw [perturb_coeff, if_neg hbad])
      let a := i - (2 * k - 1)
      let b := j - 1
      have ha : 2 * k - 1 + a = i := by dsimp [a]; omega
      have hb : b + 1 = j := by dsimp [b]; omega
      have hcoeff : xyCoeff (perturb k D) i j = xyCoeff D a b := by
        rw [perturb_coeff, if_pos hcond]
      have ⟨hi, hj, habs⟩ := hsize a b (hcoeff ▸ hp)
      have hg := square_coeff_grows k a b (by omega) (by omega) (by omega)
      rw [ha, hb] at hg
      have hgt : (B : ℤ) < xyCoeff (squareChain k) i j := by omega
      have hB : ((xyCoeff D a b).natAbs : ℤ) ≤ (B : ℤ) := by exact_mod_cast habs
      have hlower : -(B : ℤ) ≤ xyCoeff D a b := by
        apply (neg_le_neg hB).trans
        rw [← Int.abs_eq_natAbs]
        exact neg_abs_le _
      have hposQ : 0 < xyCoeff Q i j := by rw [hQ, hcoeff]; omega
      have hposChain : 0 < xyCoeff (squareChain k) i j := by omega
      exact ⟨hposQ.le, iff_of_false hposQ.ne' hposChain.ne'⟩
  refine ⟨Q, ?_, fun i j => (hproperties i j).1, fun i j => (hproperties i j).2, ?_⟩
  · intro he
    have hzero : perturb k D = 0 := by
      apply add_left_cancel (a := squareChain k)
      simpa [Q] using he
    exact (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) (mul_ne_zero X_ne_zero hD)) hzero
  · simp [Q, perturb]

end OMA.TutteChainInterpolation

theorem OMA.solution : type_of% @OMA.S_mo_173259.main :=
  ⟨OMA.TutteChainInterpolation.linear_unique, OMA.TutteChainInterpolation.support_perturbation⟩
