import OMAStatements.S_mo_354118
import Mathlib

namespace Codex354118

noncomputable section

open scoped Classical ENNReal

private abbrev Space := lp (fun _ : ℕ => ℂ) 2
private abbrev Block := Space × Space

/-- A sparse diagonal for the off-diagonal entry of the Foguel operator. -/
private def Sparse (r : ℕ) : Prop :=
  ∃ n : ℕ, r = 5 ^ n

private theorem sparse_gap {r s : ℕ} (hr : Sparse r) (hs : Sparse s) (hlt : r < s) :
    2 * r < s := by
  obtain ⟨a, rfl⟩ := hr
  obtain ⟨b, rfl⟩ := hs
  have hab : a < b := (pow_lt_pow_iff_right₀ (by decide : 1 < (5 : ℕ))).mp hlt
  have hle : (5 : ℕ) ^ (a + 1) ≤ 5 ^ b := pow_le_pow_right₀ (by decide) hab
  rw [pow_succ] at hle
  have hp : 0 < (5 : ℕ) ^ a := by positivity
  omega

/-- The nonzero off-diagonal entries in the m-th power. -/
private def Entry (m i j : ℕ) : Prop :=
  ∃ r : ℕ, Sparse r ∧ i ≤ r ∧ j ≤ r ∧ i + j + m = 2 * r + 1

private theorem entry_comm (m i j : ℕ) : Entry m i j ↔ Entry m j i := by
  simp only [Entry, add_comm i j, and_comm, and_left_comm]

private theorem entry_functional {m : ℕ} ⦃i j k : ℕ⦄ (hj : Entry m i j) (hk : Entry m i k) :
    j = k := by
  obtain ⟨r, hr, hir, hjr, heq⟩ := hj
  obtain ⟨s, hs, his, hks, heq'⟩ := hk
  rcases lt_trichotomy r s with hlt | he | hgt
  · have h := sparse_gap hr hs hlt
    omega
  · omega
  · have h := sparse_gap hs hr hgt
    omega

private theorem entry_injective {m : ℕ} ⦃i j k : ℕ⦄ (hj : Entry m j i) (hk : Entry m k i) :
    j = k :=
  entry_functional ((entry_comm _ _ _).mp hj) ((entry_comm _ _ _).mp hk)

private theorem entry_zero (i j : ℕ) : ¬ Entry 0 i j := by
  rintro ⟨r, _, hi, hj, h⟩
  omega

private theorem entry_succ (m i j : ℕ) :
    Entry (m + 1) i j ↔ (Sparse i ∧ i = j + m) ∨ Entry m (i + 1) j := by
  constructor
  · rintro ⟨r, hr, hi, hj, h⟩
    by_cases he : r = i
    · subst r
      exact Or.inl ⟨hr, by omega⟩
    · exact Or.inr ⟨r, hr, by omega, hj, by omega⟩
  · rintro (⟨hi, h⟩ | ⟨r, hr, hi, hj, h⟩)
    · exact ⟨i, hi, le_rfl, by omega, by omega⟩
    · exact ⟨r, hr, by omega, hj, by omega⟩

private theorem entry_at_origin (m : ℕ) : Entry m 0 0 ↔ ∃ n : ℕ, m = 2 * 5 ^ n + 1 := by
  constructor
  · rintro ⟨r, ⟨n, rfl⟩, _, _, h⟩
    exact ⟨n, by omega⟩
  · rintro ⟨n, rfl⟩
    exact ⟨5 ^ n, ⟨n, rfl⟩, Nat.zero_le _, Nat.zero_le _, by omega⟩

private theorem square_summable (x : Space) : Summable (fun i : ℕ => ‖x i‖ ^ 2) := by
  have h := (memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)).mp (lp.memℓp x)
  convert h using 2
  norm_num

private theorem norm_sq (x : Space) : ‖x‖ ^ 2 = ∑' i : ℕ, ‖x i‖ ^ 2 := by
  have hf := lp.norm_eq_tsum_rpow (E := fun _ : ℕ => ℂ) (p := 2)
    (show 0 < (2 : ℝ≥0∞).toReal by norm_num) x
  have hsum :
      (∑' i : ℕ, ‖x i‖ ^ (2 : ℝ≥0∞).toReal) = ∑' i : ℕ, ‖x i‖ ^ 2 := by
    apply tsum_congr
    intro i
    norm_num
  rw [hsum, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at hf
  rw [hf, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact tsum_nonneg fun _ => sq_nonneg _

private def selectIndex (rel : ℕ → ℕ → Prop) (i : ℕ) : ℕ :=
  if h : ∃ j, rel i j then Classical.choose h else 0

private theorem selectIndex_spec {rel : ℕ → ℕ → Prop} {i : ℕ} (h : ∃ j, rel i j) :
    rel i (selectIndex rel i) := by
  rw [selectIndex, dif_pos h]
  exact Classical.choose_spec h

private def pulled (rel : ℕ → ℕ → Prop) (x : Space) (i : ℕ) : ℂ :=
  if ∃ j, rel i j then x (selectIndex rel i) else 0

private theorem pulled_eq {rel : ℕ → ℕ → Prop}
    (hfun : ∀ ⦃i j k : ℕ⦄, rel i j → rel i k → j = k)
    {i j : ℕ} (h : rel i j) (x : Space) :
    pulled rel x i = x j := by
  rw [pulled, if_pos ⟨j, h⟩, hfun (selectIndex_spec ⟨j, h⟩) h]

private theorem pulled_of_empty {rel : ℕ → ℕ → Prop} {i : ℕ}
    (h : ¬ ∃ j, rel i j) (x : Space) : pulled rel x i = 0 := if_neg h

private theorem pulled_sum_le {rel : ℕ → ℕ → Prop}
    (hinj : ∀ ⦃i j k : ℕ⦄, rel j i → rel k i → j = k)
    (x : Space) (s : Finset ℕ) :
    ∑ i ∈ s, ‖pulled rel x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  let t := s.filter fun i => ∃ j, rel i j
  have ht : Set.InjOn (selectIndex rel) (t : Set ℕ) := by
    intro i hi k hk he
    have hi' := (Finset.mem_filter.mp hi).2
    have hk' := (Finset.mem_filter.mp hk).2
    exact hinj (selectIndex_spec hi') (he ▸ selectIndex_spec hk')
  calc
    ∑ i ∈ s, ‖pulled rel x i‖ ^ 2 = ∑ i ∈ t, ‖x (selectIndex rel i)‖ ^ 2 := by
      simp only [t, Finset.sum_filter, pulled]
      apply Finset.sum_congr rfl
      intro i hi
      split <;> simp_all
    _ = ∑ j ∈ t.image (selectIndex rel), ‖x j‖ ^ 2 := (Finset.sum_image (f := fun j : ℕ => ‖x j‖ ^ 2) ht).symm
    _ ≤ ‖x‖ ^ 2 := by
      rw [norm_sq]
      exact (square_summable x).sum_le_tsum _ (fun i _ => sq_nonneg ‖x i‖)

private def pull {rel : ℕ → ℕ → Prop}
    (hinj : ∀ ⦃i j k : ℕ⦄, rel j i → rel k i → j = k) : Space →L[ℂ] Space :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨pulled rel x, by
        apply memℓp_gen' (C := ‖x‖ ^ 2)
        intro s
        simpa only [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast] using pulled_sum_le hinj x s⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        change pulled rel (x + y) i = pulled rel x i + pulled rel y i
        classical
        unfold pulled
        split <;> simp
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        change pulled rel (c • x) i = c • pulled rel x i
        classical
        unfold pulled
        split <;> simp }
    1 (by
      intro x
      simp only [one_mul]
      apply le_of_sq_le_sq _ (norm_nonneg x)
      rw [norm_sq]
      apply (square_summable _).tsum_le_of_sum_le
      exact pulled_sum_le hinj x)

private theorem pull_bound {rel : ℕ → ℕ → Prop}
    (hinj : ∀ ⦃i j k : ℕ⦄, rel j i → rel k i → j = k) (x : Space) :
    ‖pull hinj x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg x)
  rw [norm_sq]
  apply (square_summable _).tsum_le_of_sum_le
  exact pulled_sum_le hinj x

private def forward (m : ℕ) : Space →L[ℂ] Space :=
  pull (rel := fun i j => j = i + m) (by omega)

private def backward (m : ℕ) : Space →L[ℂ] Space :=
  pull (rel := fun i j => i = j + m) (by omega)

private def diagonal : Space →L[ℂ] Space :=
  pull (rel := fun i j => Sparse i ∧ j = i) (by
    intro i j k hj hk
    exact hj.2.symm.trans hk.2)

private def cross (m : ℕ) : Space →L[ℂ] Space :=
  pull (rel := Entry m) entry_injective

private theorem forward_apply (m i : ℕ) (x : Space) : forward m x i = x (i + m) := by
  exact pulled_eq (rel := fun i j => j = i + m)
    (fun _ _ _ h h' => h.trans h'.symm) rfl x

private theorem backward_apply (m i : ℕ) (x : Space) :
    backward m x i = if m ≤ i then x (i - m) else 0 := by
  by_cases h : m ≤ i
  · rw [if_pos h]
    exact pulled_eq (rel := fun i j => i = j + m) (by omega)
      (show i = i - m + m by omega) x
  · rw [if_neg h]
    exact pulled_of_empty (rel := fun i j => i = j + m) (i := i) (by
      rintro ⟨j, hj⟩
      omega) x

private theorem diagonal_apply (i : ℕ) (x : Space) :
    diagonal x i = if Sparse i then x i else 0 := by
  by_cases h : Sparse i
  · rw [if_pos h]
    exact pulled_eq (rel := fun i j => Sparse i ∧ j = i)
      (fun _ _ _ hj hk => hj.2.trans hk.2.symm) ⟨h, rfl⟩ x
  · rw [if_neg h]
    exact pulled_of_empty (rel := fun i j => Sparse i ∧ j = i)
      (i := i) (by simpa) x

private theorem cross_apply_succ (m i : ℕ) (x : Space) :
    cross (m + 1) x i = diagonal (backward m x) i + cross m x (i + 1) := by
  rw [diagonal_apply, backward_apply]
  by_cases h : Sparse i ∧ m ≤ i
  · have he : Entry (m + 1) i (i - m) :=
      (entry_succ _ _ _).mpr (Or.inl ⟨h.1, by omega⟩)
    have hh : ¬ ∃ j, Entry m (i + 1) j := by
      rintro ⟨j, hj⟩
      have hm := (entry_succ m i j).mpr (Or.inr hj)
      have hj' := entry_functional hm he
      subst j
      obtain ⟨r, _, hr, _, hr'⟩ := hj
      omega
    rw [if_pos h.1, if_pos h.2]
    change pulled (Entry (m + 1)) x i = x (i - m) + pulled (Entry m) x (i + 1)
    rw [pulled_eq entry_functional he, pulled_of_empty hh, add_zero]
  · have hz : (if Sparse i then if m ≤ i then x (i - m) else 0 else 0) = 0 := by
      by_cases hs : Sparse i
      · simp [hs, show ¬ m ≤ i from fun hm => h ⟨hs, hm⟩]
      · simp [hs]
    rw [hz, zero_add]
    change pulled (Entry (m + 1)) x i = pulled (Entry m) x (i + 1)
    by_cases he : ∃ j, Entry m (i + 1) j
    · obtain ⟨j, hj⟩ := he
      rw [pulled_eq entry_functional hj,
        pulled_eq entry_functional ((entry_succ _ _ _).mpr (Or.inr hj))]
    · refine (pulled_of_empty ?_ x).trans (pulled_of_empty he x).symm
      rintro ⟨j, hj⟩
      rcases (entry_succ _ _ _).mp hj with ⟨hs, heq⟩ | hh
      · exact h ⟨hs, by omega⟩
      · exact he ⟨j, hh⟩

private def foguel : Block →L[ℂ] Block :=
  ((forward 1).comp (ContinuousLinearMap.fst ℂ Space Space) +
    diagonal.comp (ContinuousLinearMap.snd ℂ Space Space)).prod
      ((backward 1).comp (ContinuousLinearMap.snd ℂ Space Space))

private theorem foguel_pow (m : ℕ) (x : Block) :
    (foguel ^ m) x = (forward m x.1 + cross m x.2, backward m x.2) := by
  induction m with
  | zero =>
    rw [pow_zero]
    apply Prod.ext <;> apply lp.ext <;> funext i
    · change x.1 i = forward 0 x.1 i + pulled (Entry 0) x.2 i
      rw [forward_apply, pulled_of_empty (not_exists.mpr (entry_zero i)), add_zero, add_zero]
    · change x.2 i = backward 0 x.2 i
      simp [backward_apply]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    apply Prod.ext <;> apply lp.ext <;> funext i
    · change forward 1 (forward m x.1 + cross m x.2) i + diagonal (backward m x.2) i =
        forward (m + 1) x.1 i + cross (m + 1) x.2 i
      rw [forward_apply, lp.coeFn_add, Pi.add_apply, forward_apply, forward_apply,
        cross_apply_succ, show i + 1 + m = i + (m + 1) by omega]
      ring
    · change backward 1 (backward m x.2) i = backward (m + 1) x.2 i
      rw [backward_apply (m + 1), backward_apply 1]
      by_cases hi : 1 ≤ i
      · rw [if_pos hi, backward_apply]
        simp only [show m ≤ i - 1 ↔ m + 1 ≤ i by omega,
          show i - 1 - m = i - (m + 1) by omega]
      · rw [if_neg hi, if_neg (by omega)]

private theorem foguel_power_bound (m : ℕ) (x : Block) : ‖(foguel ^ m) x‖ ≤ 2 * ‖x‖ := by
  rw [foguel_pow, Prod.norm_def]
  refine max_le ?_ ?_
  · calc
      ‖forward m x.1 + cross m x.2‖ ≤ ‖forward m x.1‖ + ‖cross m x.2‖ := norm_add_le _ _
      _ ≤ ‖x.1‖ + ‖x.2‖ := add_le_add (pull_bound _ _) (pull_bound _ _)
      _ ≤ 2 * ‖x‖ := by
        have h₁ : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
        have h₂ : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
        linarith
  · calc
      ‖backward m x.2‖ ≤ ‖x.2‖ := pull_bound _ _
      _ ≤ ‖x‖ := le_max_right _ _
      _ ≤ 2 * ‖x‖ := by linarith [norm_nonneg x]

private def testVector : Block :=
  (0, lp.single (E := fun _ : ℕ => ℂ) 2 0 1)

private theorem testVector_norm : ‖testVector‖ = 1 := by
  simp [testVector, Prod.norm_def, lp.norm_single]

private theorem foguel_test (m : ℕ) :
    ((foguel ^ m) testVector).1 0 = if Entry m 0 0 then 1 else 0 := by
  rw [foguel_pow]
  change (forward m 0 + cross m testVector.2) 0 = _
  rw [map_zero, zero_add]
  by_cases h : Entry m 0 0
  · rw [if_pos h]
    change pulled (Entry m) testVector.2 0 = 1
    rw [pulled_eq entry_functional h]
    exact lp.single_apply_self _ _ _
  · rw [if_neg h]
    change pulled (Entry m) testVector.2 0 = 0
    by_cases he : ∃ j, Entry m 0 j
    · obtain ⟨j, hj⟩ := he
      rw [pulled_eq entry_functional hj]
      exact lp.single_apply_ne _ _ _ (fun h' => h (h' ▸ hj))
    · exact pulled_of_empty he _

end
end Codex354118

namespace Codex354118

noncomputable section

open Polynomial

private def frequency (j : ℕ) : ℕ := 2 * 5 ^ j + 1

private def degreeLimit : ℕ → ℕ
  | 0 => 0
  | n + 1 => frequency n

private theorem limit_gap (n : ℕ) : 2 * degreeLimit n < frequency n := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [degreeLimit, frequency, pow_succ]
    have hp : 0 < (5 : ℕ) ^ n := by positivity
    omega

private theorem limit_le (n : ℕ) : degreeLimit n ≤ frequency n :=
  by have h := limit_gap n; omega

private theorem frequency_mono : StrictMono frequency := by
  intro i j hij
  unfold frequency
  have h := pow_lt_pow_right₀ (by decide : 1 < (5 : ℕ)) hij
  omega

private theorem frequency_le_limit {i n : ℕ} (h : i < n) :
    frequency i ≤ degreeLimit n := by
  cases n with
  | zero => omega
  | succ n => exact frequency_mono.monotone (by omega)

/-- Each step is a unitary rotation on the circle after phase multiplication. The second
polynomial is evaluated at the inverse point, so both polynomials have nonnegative exponents. -/
private def rotations (a b : ℝ) : ℕ → ℂ[X] × ℂ[X]
  | 0 => (0, 1)
  | n + 1 =>
      let (P, Q) := rotations a b n
      (C (a : ℂ) * P + C (b : ℂ) * Q.reflect (frequency n),
       C (a : ℂ) * Q - C (b : ℂ) * P.reflect (frequency n))

private theorem rotations_degree (a b : ℝ) (n : ℕ) :
    (rotations a b n).1.natDegree ≤ degreeLimit n ∧
      (rotations a b n).2.natDegree ≤ degreeLimit n := by
  induction n with
  | zero => simp [rotations, degreeLimit]
  | succ n ih =>
    have hp := ih.1.trans (limit_le n)
    have hq := ih.2.trans (limit_le n)
    have hP : ((rotations a b n).1.reflect (frequency n)).natDegree ≤ frequency n :=
      natDegree_reflect_le.trans (max_eq_left hp).le
    have hQ : ((rotations a b n).2.reflect (frequency n)).natDegree ≤ frequency n :=
      natDegree_reflect_le.trans (max_eq_left hq).le
    change
      (C (a : ℂ) * (rotations a b n).1 +
        C (b : ℂ) * (rotations a b n).2.reflect (frequency n)).natDegree ≤ frequency n ∧
      (C (a : ℂ) * (rotations a b n).2 -
        C (b : ℂ) * (rotations a b n).1.reflect (frequency n)).natDegree ≤ frequency n
    constructor
    · simpa only [max_self] using natDegree_add_le_of_le
        ((natDegree_C_mul_le _ _).trans hp) ((natDegree_C_mul_le _ _).trans hQ)
    · simpa only [max_self] using natDegree_sub_le_of_le
        ((natDegree_C_mul_le _ _).trans hq) ((natDegree_C_mul_le _ _).trans hP)

private theorem rotations_constant (a b : ℝ) (n : ℕ) :
    (rotations a b n).2.coeff 0 = (a : ℂ) ^ n := by
  induction n with
  | zero => simp [rotations]
  | succ n ih =>
    have hp : (rotations a b n).1.natDegree < frequency n :=
      by have h := (rotations_degree a b n).1; have hg := limit_gap n; omega
    change (C (a : ℂ) * (rotations a b n).2 -
      C (b : ℂ) * (rotations a b n).1.reflect (frequency n)).coeff 0 = _
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_reflect, revAt_zero,
      coeff_eq_zero_of_natDegree_lt hp, mul_zero, sub_zero, ih, pow_succ']

private theorem rotations_coeff (a b : ℝ) (n i : ℕ) (h : i < n) :
    (rotations a b n).1.coeff (frequency i) = (b : ℂ) * (a : ℂ) ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (C (a : ℂ) * (rotations a b n).1 +
      C (b : ℂ) * (rotations a b n).2.reflect (frequency n)).coeff (frequency i) = _
    rw [coeff_add, coeff_C_mul, coeff_C_mul]
    by_cases hi : i = n
    · subst i
      have hp : (rotations a b n).1.natDegree < frequency n :=
        by have h := (rotations_degree a b n).1; have hg := limit_gap n; omega
      rw [coeff_eq_zero_of_natDegree_lt hp, coeff_reflect, revAt_le le_rfl, Nat.sub_self,
        rotations_constant, mul_zero, zero_add, Nat.add_sub_cancel]
    · have hin : i < n := by omega
      have hl := frequency_le_limit hin
      have hg := limit_gap n
      have hq : (rotations a b n).2.natDegree < frequency n - frequency i :=
        by have h := (rotations_degree a b n).2; omega
      rw [ih hin, coeff_reflect, revAt_le (by omega), coeff_eq_zero_of_natDegree_lt hq,
        mul_zero, add_zero, Nat.add_sub_cancel]
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring

private theorem eval_reflect_inv (p : ℂ[X]) (z : ℂ) (hz : z ≠ 0) (m : ℕ)
    (hp : p.natDegree ≤ m) : (p.reflect m).eval z⁻¹ * z ^ m = p.eval z := by
  let := invertibleOfNonzero hz
  simpa only [eval₂_id, invOf_eq_inv] using
    (eval₂_reflect_mul_pow (RingHom.id ℂ) z m p hp)

private theorem eval_reflect (p : ℂ[X]) (z : ℂ) (hz : z ≠ 0) (m : ℕ)
    (hp : p.natDegree ≤ m) : (p.reflect m).eval z = z ^ m * p.eval z⁻¹ := by
  have h := eval_reflect_inv p z⁻¹ (inv_ne_zero hz) m hp
  rw [inv_inv, inv_pow] at h
  calc
    (p.reflect m).eval z =
        z ^ m * ((p.reflect m).eval z * (z ^ m)⁻¹) := by
      field_simp
    _ = _ := by rw [h]

private theorem rotation_identity (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (x y : ℂ) :
    ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 + ‖(a : ℂ) * y - (b : ℂ) * x‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (x.re ^ 2 + x.im ^ 2 + y.re ^ 2 + y.im ^ 2) * hab

private theorem rotations_circle (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (n : ℕ)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(rotations a b n).1.eval z‖ ^ 2 + ‖(rotations a b n).2.eval z⁻¹‖ ^ 2 = 1 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  induction n with
  | zero => simp [rotations]
  | succ n ih =>
    let P := (rotations a b n).1
    let Q := (rotations a b n).2
    let m := frequency n
    have hp : P.natDegree ≤ m := (rotations_degree a b n).1.trans (limit_le n)
    have hq : Q.natDegree ≤ m := (rotations_degree a b n).2.trans (limit_le n)
    have hnorm : ‖z ^ m‖ = 1 := by simp [norm_pow, hz]
    change ‖(C (a : ℂ) * P + C (b : ℂ) * Q.reflect m).eval z‖ ^ 2 +
      ‖(C (a : ℂ) * Q - C (b : ℂ) * P.reflect m).eval z⁻¹‖ ^ 2 = 1
    simp only [eval_add, eval_sub, eval_mul, eval_C]
    rw [eval_reflect Q z hz0 m hq]
    have hsecond :
        z ^ m * ((a : ℂ) * Q.eval z⁻¹ - (b : ℂ) * (P.reflect m).eval z⁻¹) =
          (a : ℂ) * (z ^ m * Q.eval z⁻¹) - (b : ℂ) * P.eval z := by
      rw [← eval_reflect_inv P z hz0 m hp]
      ring
    have hnorm_second := congrArg (fun w : ℂ => ‖w‖) hsecond
    rw [norm_mul, hnorm, one_mul] at hnorm_second
    rw [hnorm_second, rotation_identity a b hab, norm_mul, hnorm, one_mul]
    exact ih

private theorem rotations_disk (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) : ‖(rotations a b n).1.eval z‖ ≤ 1 := by
  let P := (rotations a b n).1
  have hd : DiffContOnCl ℂ (fun w : ℂ => P.eval w) (Metric.ball 0 1) :=
    P.differentiable.diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd ?_ ?_
  · intro w hw
    rw [frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_sphere, dist_zero_right] at hw
    have h := rotations_circle a b hab n w hw
    nlinarith [sq_nonneg ‖(rotations a b n).2.eval w⁻¹‖, norm_nonneg (P.eval w)]
  · exact subset_closure (by simpa [Metric.mem_ball, dist_zero_right] using hz)

end
end Codex354118

namespace Codex354118

noncomputable section

open Polynomial
open scoped Classical ENNReal

private def orbitMap : Block →L[ℂ] (BoundedContinuousFunction ℕ Block) :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun n => (foguel ^ n) x) (2 * ‖x‖) (fun n => foguel_power_bound n x)
      map_add' := by
        intro x y
        apply BoundedContinuousFunction.ext
        intro n
        exact (foguel ^ n).map_add x y
      map_smul' := by
        intro c x
        apply BoundedContinuousFunction.ext
        intro n
        exact (foguel ^ n).map_smul c x }
    2 (by
      intro x
      exact (BoundedContinuousFunction.norm_le (by positivity)).2
        (fun n => foguel_power_bound n x))

private theorem orbit_apply (x : Block) (n : ℕ) : orbitMap x n = (foguel ^ n) x := rfl

private theorem orbit_injective : Function.Injective orbitMap := by
  intro x y h
  have hh := DFunLike.congr_fun h 0
  simpa only [orbit_apply, pow_zero, one_apply_eq_self] using hh

private def OrbitSpace : Type := Block

private instance : AddCommGroup OrbitSpace := inferInstanceAs (AddCommGroup Block)

private instance : Module ℂ OrbitSpace := inferInstanceAs (Module ℂ Block)

private def orbitPull : OrbitSpace →ₗ[ℂ] BoundedContinuousFunction ℕ Block :=
  orbitMap.toLinearMap

private instance : NormedAddCommGroup OrbitSpace :=
  NormedAddCommGroup.induced _ _ orbitPull.toAddMonoidHom orbit_injective

private instance : NormedSpace ℂ OrbitSpace :=
  NormedSpace.induced ℂ OrbitSpace _ orbitPull

private def orbitLinearEquiv : Block ≃ₗ[ℂ] OrbitSpace :=
  LinearEquiv.refl ℂ Block

private def orbitEquiv : Block ≃L[ℂ] OrbitSpace :=
  LinearEquiv.toContinuousLinearEquivOfBounds orbitLinearEquiv
    2 1 (by
      intro x
      change ‖orbitMap x‖ ≤ 2 * ‖x‖
      exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun n => foguel_power_bound n x)
    (by
      intro y
      rw [one_mul]
      change ‖orbitLinearEquiv.symm y‖ ≤ ‖orbitMap (orbitLinearEquiv.symm y)‖
      have h := (orbitMap (orbitLinearEquiv.symm y)).norm_coe_le_norm 0
      simpa only [orbit_apply, pow_zero, one_apply_eq_self] using h)

private theorem orbit_equiv_norm (x : Block) :
    ‖orbitEquiv x‖ = ‖orbitMap x‖ := rfl

private theorem orbit_norm_ge (x : Block) : ‖x‖ ≤ ‖orbitEquiv x‖ := by
  rw [orbit_equiv_norm]
  have h := (orbitMap x).norm_coe_le_norm 0
  simpa only [orbit_apply, pow_zero, one_apply_eq_self] using h

private theorem orbit_norm_le (x : Block) : ‖orbitEquiv x‖ ≤ 2 * ‖x‖ := by
  rw [orbit_equiv_norm]
  exact (BoundedContinuousFunction.norm_le (by positivity)).2 fun n => foguel_power_bound n x

private theorem orbit_complete : CompleteSpace OrbitSpace :=
  (completeSpace_congr (e := orbitEquiv.toEquiv) orbitEquiv.isUniformEmbedding).mp inferInstance

private def contraction : OrbitSpace →L[ℂ] OrbitSpace :=
  orbitEquiv.conjContinuousAlgEquiv foguel

private theorem contraction_norm : ‖contraction‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro y
  obtain ⟨x, rfl⟩ := orbitEquiv.surjective y
  rw [contraction, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
    orbitEquiv.symm_apply_apply, one_mul, orbit_equiv_norm, orbit_equiv_norm]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
  intro n
  rw [orbit_apply, ← mul_apply_eq_comp, ← pow_succ]
  simpa only [orbit_apply] using (orbitMap x).norm_coe_le_norm (n + 1)

private def originEval : Block →L[ℂ] ℂ :=
  (lp.evalCLM (𝕜 := ℂ) (E := fun _ : ℕ => ℂ) (p := 2) 0).comp
    (ContinuousLinearMap.fst ℂ Space Space)

private theorem origin_eval_le (x : Block) : ‖originEval x‖ ≤ ‖x‖ :=
  (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x.1 0).trans (le_max_left _ _)

private def evalAtTest : (Block →L[ℂ] Block) →ₗ[ℂ] ℂ :=
  originEval.toLinearMap.comp (ContinuousLinearMap.apply ℂ Block testVector).toLinearMap

private theorem polynomial_test_sum (p : ℂ[X]) {m : ℕ} (hm : p.natDegree < m) :
    evalAtTest (aeval foguel p) =
      ∑ k ∈ Finset.range m, if Entry k 0 0 then p.coeff k else 0 := by
  rw [aeval_eq_sum_range' hm, map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul]
  change p.coeff k * ((foguel ^ k) testVector).1 0 = _
  rw [foguel_test]
  split <;> simp_all

private theorem polynomial_test (a b : ℝ) (n : ℕ) :
    evalAtTest (aeval foguel (rotations a b n).1) =
      (n : ℂ) * ((b : ℂ) * (a : ℂ) ^ (n - 1)) := by
  have hdeg : (rotations a b n).1.natDegree < frequency n :=
    by have h := (rotations_degree a b n).1; have hg := limit_gap n; omega
  have hfilter :
      ((Finset.range (frequency n)).filter (fun k => Entry k 0 0)) =
        (Finset.range n).image frequency := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, entry_at_origin]
    constructor
    · rintro ⟨hk, i, rfl⟩
      exact ⟨i, frequency_mono.lt_iff_lt.mp hk, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨frequency_mono hi, i, rfl⟩
  rw [polynomial_test_sum _ hdeg, ← Finset.sum_filter, hfilter,
    Finset.sum_image (fun _ _ _ _ h => frequency_mono.injective h)]
  calc
    _ = ∑ i ∈ Finset.range n, (b : ℂ) * (a : ℂ) ^ (n - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact rotations_coeff a b n i (Finset.mem_range.mp hi)
    _ = _ := by simp

private theorem test_bound (p : ℂ[X]) :
    ‖evalAtTest (aeval foguel p)‖ ≤ 2 * ‖aeval contraction p‖ := by
  have ha := Polynomial.aeval_algHom_apply orbitEquiv.conjContinuousAlgEquiv foguel p
  have ht : aeval contraction p (orbitEquiv testVector) =
      orbitEquiv (aeval foguel p testVector) := by
    rw [contraction, ha, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply,
      orbitEquiv.symm_apply_apply]
  calc
    ‖evalAtTest (aeval foguel p)‖ ≤ ‖aeval foguel p testVector‖ := origin_eval_le _
    _ ≤ ‖orbitEquiv (aeval foguel p testVector)‖ := orbit_norm_ge _
    _ = ‖aeval contraction p (orbitEquiv testVector)‖ := congrArg norm ht.symm
    _ ≤ ‖aeval contraction p‖ * ‖orbitEquiv testVector‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * ‖aeval contraction p‖ := by
      rw [mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [testVector_norm, mul_one] using orbit_norm_le testVector

private theorem power_ge_one_sub (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    1 - (n : ℝ) * (1 - a) ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih ha
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hdiff : 0 ≤ (n : ℝ) * (1 - a) ^ 2 := mul_nonneg hn (sq_nonneg _)
    rw [Nat.cast_succ, pow_succ]
    nlinarith

private theorem polynomial_witness (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ p : ℂ[X], C₀ * OMA.S_mo_354118.diskSup p < ‖aeval contraction p‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * C₀ + 1)
  have hm' : 1 ≤ (m : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  let n := m ^ 2
  let b : ℝ := 1 / (2 * (m : ℝ))
  have hb : 0 ≤ b := by positivity
  have hb_half : b ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))).2
    linarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  let a := Real.sqrt (1 - b ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by linarith)
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg (a - 1)]
  have hab : a ^ 2 + b ^ 2 = 1 := by linarith
  have hdef : 1 - a ≤ b ^ 2 := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
  have hn_b2 : (n : ℝ) * b ^ 2 = 1 / 4 := by
    dsimp [n, b]
    rw [Nat.cast_pow]
    field_simp
    norm_num
  have hn_b : (n : ℝ) * b = (m : ℝ) / 2 := by
    dsimp [n, b]
    rw [Nat.cast_pow]
    field_simp
  have hpow : 1 / 2 ≤ a ^ (n - 1) := by
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hstep := mul_le_mul_of_nonneg_left hdef (Nat.cast_nonneg (n - 1))
    have hstep' := mul_le_mul_of_nonneg_right hcast (sq_nonneg b)
    have hp := power_ge_one_sub a ha0 (n - 1)
    linarith
  let p := (rotations a b n).1
  refine ⟨p, ?_⟩
  have hsup : OMA.S_mo_354118.diskSup p ≤ 1 := by
    apply csSup_le
    · exact ⟨‖p.eval 0‖, 0, by simp, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact rotations_disk a b hab n hz
  have hnorm := test_bound p
  have htest : ‖evalAtTest (aeval foguel p)‖ = (n : ℝ) * (b * a ^ (n - 1)) := by
    change ‖evalAtTest (aeval foguel (rotations a b n).1)‖ = _
    rw [polynomial_test, norm_mul, norm_mul, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb, Real.norm_of_nonneg ha0]
  have hgain : (m : ℝ) / 4 ≤ ‖evalAtTest (aeval foguel p)‖ := by
    rw [htest, ← mul_assoc, hn_b]
    have h := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (m : ℝ) / 2)
    linarith
  have hC := mul_le_mul_of_nonneg_left hsup hC₀.le
  linarith

private theorem conj_norm {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (e : U ≃ₗᵢ[ℂ] V) (f : U →L[ℂ] U) :
    ‖e.toContinuousLinearEquiv.conjContinuousAlgEquiv f‖ = ‖f‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
    change ‖e (f (e.symm v))‖ ≤ ‖f‖ * ‖v‖
    rw [e.norm_map, ← e.symm.norm_map v]
    exact f.le_opNorm _
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    have h := (e.toContinuousLinearEquiv.conjContinuousAlgEquiv f).le_opNorm (e u)
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply] at h
    change ‖e (f (e.symm (e u)))‖ ≤ _ at h
    simpa only [e.symm_apply_apply, e.norm_map] using h

private abbrev liftInnerProduct {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] :
    InnerProductSpace ℂ (ULift U) where
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner (𝕜 := ℂ) x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y c := inner_smul_left x.down y.down c

end
end Codex354118

open Codex354118 in
theorem OMA.solution : type_of% @OMA.S_mo_354118.main := by
  let H₀ := WithLp 2 (Space × Space)
  let E := ULift OrbitSpace
  let H := ULift H₀
  let eE : E ≃ₗᵢ[ℂ] OrbitSpace := LinearIsometryEquiv.ulift ℂ OrbitSpace
  let eH : H ≃ₗᵢ[ℂ] H₀ := LinearIsometryEquiv.ulift ℂ H₀
  let : InnerProductSpace ℂ H := liftInnerProduct
  have hE : CompleteSpace E :=
    eE.isometry.isUniformEmbedding.completeSpace_congr eE.surjective |>.mpr orbit_complete
  have hH : CompleteSpace H :=
    eH.isometry.isUniformEmbedding.completeSpace_congr eH.surjective |>.mpr inferInstance
  refine ⟨E, H, inferInstance, inferInstance, hE, inferInstance, inferInstance, hH, ?_, ?_⟩
  · exact ⟨eE.toContinuousLinearEquiv.trans (orbitEquiv.symm.trans
      ((WithLp.prodContinuousLinearEquiv 2 ℂ Space Space).symm.trans
        eH.symm.toContinuousLinearEquiv))⟩
  · intro C₀ hC₀
    obtain ⟨p, hp⟩ := polynomial_witness C₀ hC₀
    let f := eE.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
    refine ⟨f contraction, p, ?_, ?_⟩
    · change ‖eE.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv contraction‖ ≤ 1
      rw [conj_norm]
      exact contraction_norm
    · rw [Polynomial.aeval_algHom_apply f]
      change C₀ * _ < ‖eE.symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
        (Polynomial.aeval contraction p)‖
      rw [conj_norm]
      exact hp
