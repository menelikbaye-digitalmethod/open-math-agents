import OMAStatements.S_oeis_a274377
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Data.ZMod.Basic

namespace A274377

open PowerSeries
open scoped PowerSeries

/-- The EGF coefficients of a divided power, expressed using only sums and
products. The input has zero constant coefficient. -/
def dividedWeight {R : Type*} [Semiring R] (a : ℕ → R) : ℕ → ℕ → R
  | 0, n => if n = 0 then 1 else 0
  | _ + 1, 0 => 0
  | k + 1, n + 1 =>
      ∑ i ∈ Finset.range (n + 1), (n.choose i : R) * dividedWeight a k i * a (n + 1 - i)

theorem dividedWeight_one {R : Type*} [Semiring R] (a : ℕ → R) {n : ℕ} (hn : 0 < n) :
    dividedWeight a 1 n = a n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [dividedWeight]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem dividedWeight_congr_prefix {R : Type*} [Semiring R] {a b : ℕ → R} (k n : ℕ)
    (h : ∀ i ≤ n, a i = b i) : dividedWeight a k n = dividedWeight b k n := by
  induction k generalizing n with
  | zero => simp [dividedWeight]
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [dividedWeight]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range_succ_iff.1 hi
      rw [ih i (fun j hj => h j (by omega)), h _ (Nat.sub_le _ _)]

theorem dividedWeight_congr_prior {R : Type*} [Semiring R] {a b : ℕ → R} (k n : ℕ)
    (hk : 2 ≤ k) (h : ∀ i < n, a i = b i) :
    dividedWeight a k n = dividedWeight b k n := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => omega
    | succ k =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [dividedWeight]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range_succ_iff.1 hi
        rcases eq_or_ne i 0 with rfl | hi₀
        · simp [dividedWeight]
        · rw [dividedWeight_congr_prefix _ i (fun j hj => h j (by omega)),
            h _ (by omega)]

theorem dividedWeight_map {R S : Type*} [Semiring R] [Semiring S] (g : R →+* S)
    (a : ℕ → R) (k n : ℕ) :
    g (dividedWeight a k n) = dividedWeight (fun i => g (a i)) k n := by
  induction k generalizing n with
  | zero => by_cases h : n = 0 <;> simp [dividedWeight, h]
  | succ k ih =>
    cases n <;> simp [dividedWeight, map_sum, ih]

/-- The factorial-weighted coefficient of an exponential generating function. -/
noncomputable def weight (A : ℚ⟦X⟧) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n A

theorem weight_derivative (A : ℚ⟦X⟧) (n : ℕ) :
    weight (derivative ℚ A) n = weight A (n + 1) := by
  unfold weight
  rw [coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem weight_mul (A B : ℚ⟦X⟧) (n : ℕ) :
    weight (A * B) n =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * weight A i * weight B (n - i) := by
  unfold weight
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun ij =>
      PowerSeries.coeff ij.1 A * PowerSeries.coeff ij.2 B) n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hf : (n.choose i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.1 hi)
  rw [← hf]
  ring

/-- The kth divided power over the rationals. -/
noncomputable def dividedPower (A : ℚ⟦X⟧) (k : ℕ) : ℚ⟦X⟧ :=
  C ((k.factorial : ℚ)⁻¹) * A ^ k

private theorem derivative_dividedPower (A : ℚ⟦X⟧) (k : ℕ) :
    derivative ℚ (dividedPower A (k + 1)) = dividedPower A k * derivative ℚ A := by
  unfold dividedPower
  rw [(derivative ℚ).leibniz, derivative_C, derivative_pow]
  have hcast : (((k + 1 : ℕ) : ℚ⟦X⟧)) = C ((k + 1 : ℕ) : ℚ) :=
    (map_natCast C _).symm
  simp only [smul_eq_mul, mul_zero, add_zero, Nat.add_sub_cancel, hcast]
  calc
    _ = C (((k + 1).factorial : ℚ)⁻¹ * ((k + 1 : ℕ) : ℚ)) *
          A ^ k * derivative ℚ A := by
      rw [map_mul]
      ring
    _ = _ := by
      have h : ((k + 1).factorial : ℚ)⁻¹ * ((k + 1 : ℕ) : ℚ) =
          (k.factorial : ℚ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        field_simp
      rw [h]

theorem weight_dividedPower (A : ℚ⟦X⟧) (hA : constantCoeff A = 0) (k n : ℕ) :
    weight (dividedPower A k) n = dividedWeight (weight A) k n := by
  induction k generalizing n with
  | zero =>
    cases n <;> simp [dividedPower, dividedWeight, weight, PowerSeries.coeff_one]
  | succ k ih =>
    cases n with
    | zero =>
      simp [weight, dividedPower, dividedWeight, PowerSeries.coeff_zero_eq_constantCoeff_apply, hA]
    | succ n =>
      rw [← weight_derivative, derivative_dividedPower, weight_mul, dividedWeight]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range_succ_iff.1 hi
      rw [ih, weight_derivative, show n - i + 1 = n + 1 - i by omega]

theorem coeff_subst_range (F A : ℚ⟦X⟧) (hA : constantCoeff A = 0) (n : ℕ) :
    PowerSeries.coeff n (F.subst A) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k F * PowerSeries.coeff n (A ^ k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hA)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  apply Finset.mem_range.2
  by_contra! hn
  obtain ⟨B,hB⟩ := PowerSeries.X_dvd_iff.2 hA
  have hz : PowerSeries.coeff n (A ^ k) = 0 := by
    simp only [hB, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega : ¬ k ≤ n)]
  exact hk (by simp [hz])

/-- Composition of EGFs uses their integer-valued divided-power recurrence. -/
theorem weight_subst (F A : ℚ⟦X⟧) (hA : constantCoeff A = 0) (n : ℕ) :
    weight (F.subst A) n =
      ∑ k ∈ Finset.range (n + 1), weight F k * dividedWeight (weight A) k n := by
  conv_lhs => rw [weight, coeff_subst_range F A hA n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← weight_dividedPower A hA]
  unfold weight dividedPower
  rw [PowerSeries.coeff_C_mul]
  field_simp

end A274377

namespace A274377

open scoped PowerSeries

/-- Composition weights, independent of any division in the coefficient ring. -/
def compositionWeight {R : Type*} [Semiring R] (b a : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), b k * dividedWeight a k n

theorem compositionWeight_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (b a : ℕ → R) (n : ℕ) :
    f (compositionWeight b a n) =
      compositionWeight (fun k => f (b k)) (fun k => f (a k)) n := by
  simp [compositionWeight, map_sum, dividedWeight_map]

theorem compositionWeight_positive {R : Type*} [Semiring R] (b a : ℕ → R) {n : ℕ}
    (hn : 0 < n) :
    compositionWeight b a n =
      b 1 * a n + ∑ k ∈ Finset.Icc 2 n, b k * dividedWeight a k n := by
  have hs : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold compositionWeight
  rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp), dividedWeight_one a hn]
  simp [dividedWeight, hn.ne']

theorem weight_X (n : ℕ) : weight (PowerSeries.X : ℚ⟦X⟧) n = if n = 1 then 1 else 0 := by
  rw [weight, PowerSeries.coeff_X]
  by_cases h : n = 1 <;> simp [h]

/-- An inverse of a normalized integer EGF again has integer EGF coefficients. -/
theorem inverse_weights_integral {F A : ℚ⟦X⟧} (hA : PowerSeries.constantCoeff A = 0)
    (hcomp : F.subst A = PowerSeries.X) (b : ℕ → ℤ) (hb : ∀ i, weight F i = b i)
    (hb₁ : b 1 = 1) : ∀ n, ∃ z : ℤ, weight A n = z := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0, by simp [weight, PowerSeries.coeff_zero_eq_constantCoeff_apply, hA]⟩
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    let a : ℕ → ℤ := fun i => if hi : i < n then Classical.choose (ih i hi) else 0
    have ha : ∀ i < n, weight A i = a i := by
      intro i hi
      simpa [a, hi] using (Classical.choose_spec (ih i hi))
    have hF₁ : weight F 1 = 1 := by simp [hb, hb₁]
    have hc : weight (PowerSeries.X : ℚ⟦X⟧) n =
        weight A n + ∑ k ∈ Finset.Icc 2 n, weight F k * dividedWeight (weight A) k n := by
      rw [← hcomp]
      rw [show weight (F.subst A) n = compositionWeight (weight F) (weight A) n from
        weight_subst F A hA n, compositionWeight_positive _ _ hn', hF₁, one_mul]
    have hs : (∑ k ∈ Finset.Icc 2 n, weight F k * dividedWeight (weight A) k n) =
        ((∑ k ∈ Finset.Icc 2 n, b k * dividedWeight a k n : ℤ) : ℚ) := by
      push_cast
      apply Finset.sum_congr rfl
      intro k hk
      rw [hb]
      change (b k : ℚ) * dividedWeight (weight A) k n =
        (b k : ℚ) * (Int.castRingHom ℚ) (dividedWeight a k n)
      rw [dividedWeight_map (Int.castRingHom ℚ)]
      congr 1
      exact dividedWeight_congr_prior k n (Finset.mem_Icc.1 hk).1 ha
    rw [hs, weight_X] at hc
    let z : ℤ := (if n = 1 then 1 else 0) - ∑ k ∈ Finset.Icc 2 n, b k * dividedWeight a k n
    use z
    dsimp only [z]
    rw [Int.cast_sub]
    split_ifs at hc ⊢ <;> simp only [Int.cast_one, Int.cast_zero] <;> linarith

theorem compositionWeight_from_series {F A : ℚ⟦X⟧} (hA : PowerSeries.constantCoeff A = 0)
    (b a : ℕ → ℤ) (hb : ∀ i, weight F i = b i) (ha : ∀ i, weight A i = a i) (n : ℕ) :
    ((compositionWeight b a n : ℤ) : ℚ) = weight (F.subst A) n := by
  change (Int.castRingHom ℚ) (compositionWeight b a n) = _
  have hb' : (fun k => (Int.castRingHom ℚ) (b k)) = weight F := funext (fun k => (hb k).symm)
  have ha' : (fun k => (Int.castRingHom ℚ) (a k)) = weight A := funext (fun k => (ha k).symm)
  rw [compositionWeight_map, hb', ha']
  exact (weight_subst F A hA n).symm

/-- The normalized formal composition is triangular in its second series. -/
theorem inverse_weight_unique {R : Type*} [Ring R] (b a a' : ℕ → R)
    (hb : b 1 = 1) (ha : a 0 = 0) (ha' : a' 0 = 0)
    (h : ∀ n, compositionWeight b a n = compositionWeight b a' n) : a = a' := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, ha, ha']
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hs : (∑ k ∈ Finset.Icc 2 n, b k * dividedWeight a k n) =
        ∑ k ∈ Finset.Icc 2 n, b k * dividedWeight a' k n := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [dividedWeight_congr_prior k n (Finset.mem_Icc.1 hk).1 ih]
    have he := h n
    rw [compositionWeight_positive _ _ hn', compositionWeight_positive _ _ hn',
      hb, one_mul, one_mul, hs] at he
    exact add_right_cancel he

end A274377

namespace A274377

open PowerSeries OMA.S_oeis_a274377
open scoped PowerSeries

private abbrev KernelSeries := ℚ⟦X⟧

noncomputable def J : KernelSeries := (1 + X) * logOnePlus

/-- The odd part of (1+x) log(1+x). -/
noncomputable def kernel : KernelSeries := C (1 / 2 : ℚ) * (J - rescale (-1 : ℚ) J)

private noncomputable def expOf (E : KernelSeries) : KernelSeries := (PowerSeries.exp ℚ).subst E

private theorem const_expOf {E : KernelSeries} (hE : constantCoeff E = 0) :
    constantCoeff (expOf E) = 1 := by
  unfold expOf
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_range _ _ hE]
  simp [coeff_zero_eq_constantCoeff_apply]

private theorem derivative_expOf {E : KernelSeries} (hE : constantCoeff E = 0) :
    derivative ℚ (expOf E) = expOf E * derivative ℚ E := by
  unfold expOf
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hE), derivative_exp]

private theorem rescale_post_subst (q : ℚ) (F U : KernelSeries) (hU : constantCoeff U = 0) :
    rescale q (F.subst U) = F.subst (rescale q U) := by
  rw [rescale_eq_subst q (F.subst U),
    subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hU) (HasSubst.smul_X' q) F,
    rescale_eq_subst q U]

private theorem rescale_pre_subst (q : ℚ) (F U : KernelSeries) (hU : constantCoeff U = 0) :
    (rescale q F).subst U = F.subst (q • U) := by
  have hs := HasSubst.of_constantCoeff_zero' hU
  rw [rescale_eq_subst q F, subst_comp_subst_apply (HasSubst.smul_X' q) hs F,
    subst_smul hs q (PowerSeries.X : KernelSeries), subst_X hs]

private theorem constant_rescale (q : ℚ) (F : KernelSeries) :
    constantCoeff (rescale q F) = constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul]

private theorem exp_eq_exponent {E D : KernelSeries} (hE : constantCoeff E = 0) (hD : constantCoeff D = 0)
    (h : expOf E = rescale (2 : ℚ) (PowerSeries.exp ℚ) * expOf D) :
    E - D = C (2 : ℚ) * X := by
  have h₂ : constantCoeff (C (2 : ℚ) * (X : KernelSeries)) = 0 := by simp
  have hD₂ : derivative ℚ (C (2 : ℚ) * (X : KernelSeries)) = C (2 : ℚ) := by
    rw [(derivative ℚ).leibniz, derivative_C, derivative_X]
    simp [smul_eq_mul]
  have hExp : rescale (2 : ℚ) (PowerSeries.exp ℚ) = expOf (C (2 : ℚ) * X) := by
    rw [rescale_eq_subst, smul_eq_C_mul]
    rfl
  rw [hExp] at h
  have hderiv := congrArg (derivative ℚ) h
  rw [derivative_expOf hE, (derivative ℚ).leibniz, derivative_expOf h₂,
    derivative_expOf hD, hD₂] at hderiv
  have hn : expOf E ≠ 0 := by
    intro hzero
    have hz := congrArg (constantCoeff (R := ℚ)) hzero
    simp [const_expOf hE] at hz
  have hd : derivative ℚ E = C (2 : ℚ) + derivative ℚ D := by
    apply mul_left_cancel₀ hn
    calc
      _ = expOf D * (expOf (C (2 : ℚ) * X) * C (2 : ℚ)) +
          expOf (C (2 : ℚ) * X) * (expOf D * derivative ℚ D) := by
        simpa only [smul_eq_mul, add_comm] using hderiv
      _ = _ := by rw [h]; ring
  apply PowerSeries.derivative.ext
  · rw [map_sub, hd, hD₂, add_sub_cancel_right]
  · simp [hE, hD]

private theorem subtract_one_odd (A : KernelSeries) (hA : IsEGF A) :
    rescale (-1 : ℚ) (A - 1) = -(A - 1) := by
  have hU : constantCoeff (A - 1) = 0 := by simp [hA.1]
  apply PowerSeries.ext
  intro n
  rw [coeff_rescale, map_neg]
  obtain ⟨m, hm | hm⟩ : ∃ m : ℕ, n = 2 * m ∨ n = 2 * m + 1 :=
    ⟨n / 2, by omega⟩
  · subst n
    by_cases h₀ : m = 0
    · subst m
      simp [coeff_zero_eq_constantCoeff_apply, hU]
    · have hm₁ : 1 ≤ m := by omega
      rw [map_sub, hA.2.1 m hm₁, PowerSeries.coeff_one]
      have hne : 2 * m ≠ 0 := by omega
      simp [hne]
  · subst n
    simp [pow_add, pow_mul]

/-- The exact hypothesis determines the inverse of the odd logarithmic kernel. -/
theorem kernel_subst (A : KernelSeries) (hA : IsEGF A) : kernel.subst (A - 1) = X := by
  let U := A - 1
  let E := A * logOnePlus.subst U
  let D := rescale (-1 : ℚ) E
  have hU : constantCoeff U = 0 := by simp [U, hA.1]
  have hUs := HasSubst.of_constantCoeff_zero' hU
  have hlog₀ : constantCoeff logOnePlus = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [logOnePlus]
  have hlogU : constantCoeff (logOnePlus.subst U) = 0 :=
    constantCoeff_subst_eq_zero hU _ hlog₀
  have hE : constantCoeff E = 0 := by
    dsimp only [E]
    rw [map_mul, hlogU, mul_zero]
  have hD : constantCoeff D = 0 := by
    dsimp only [D]
    rw [constant_rescale, hE]
  have hexp : expOf E = rescale (2 : ℚ) (PowerSeries.exp ℚ) * expOf D := by
    have h := hA.2.2
    change expOf E = _ * rescale (-1 : ℚ) ((PowerSeries.exp ℚ).subst E) at h
    rw [rescale_post_subst (-1 : ℚ) _ _ hE] at h
    exact h
  have hsub : E - D = C (2 : ℚ) * X := exp_eq_exponent hE hD hexp
  have hJ : J.subst U = E := by
    unfold J
    rw [subst_mul hUs, ← coe_substAlgHom hUs, map_add, map_one, coe_substAlgHom,
      subst_X hUs]
    have hAE : 1 + U = A := by dsimp [U]; ring
    rw [hAE]
  have hodd : rescale (-1 : ℚ) U = -U := subtract_one_odd A hA
  have hJR : (rescale (-1 : ℚ) J).subst U = D := by
    dsimp only [D]
    rw [← hJ, rescale_post_subst (-1 : ℚ) J U hU, hodd, rescale_pre_subst (-1 : ℚ) J U hU]
    simp
  change kernel.subst U = X
  rw [kernel, subst_mul hUs, subst_C, subst_sub hUs, hJ, hJR, hsub]
  change C (1 / 2 : ℚ) * (C (2 : ℚ) * X) = X
  rw [← mul_assoc, ← map_mul]
  norm_num

/-- The integer EGF coefficients of the logarithmic odd kernel. -/
def kernelWeight (n : ℕ) : ℤ :=
  if n = 1 then 1 else if n % 2 = 1 then -((n - 2).factorial : ℤ) else 0

theorem weight_kernel (n : ℕ) : weight kernel n = kernelWeight n := by
  unfold weight kernel kernelWeight
  rw [coeff_C_mul, map_sub, coeff_rescale]
  obtain ⟨m, hm | hm⟩ : ∃ m : ℕ, n = 2 * m ∨ n = 2 * m + 1 :=
    ⟨n / 2, by omega⟩
  · subst n
    have hn : 2 * m ≠ 1 := by omega
    simp [pow_mul, hn]
  · subst n
    have hodd : (2 * m + 1) % 2 = 1 := by omega
    have hpow : (-1 : ℚ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hpow]
    by_cases hm₀ : m = 0
    · subst m
      norm_num [J, add_mul, PowerSeries.coeff_succ_X_mul, logOnePlus]
    have hmpos : 0 < 2 * m := by omega
    have hneq : 2 * m + 1 ≠ 1 := by omega
    have hJ : PowerSeries.coeff (2 * m + 1) J =
        1 / ((2 * m + 1 : ℕ) : ℚ) - 1 / ((2 * m : ℕ) : ℚ) := by
      rw [J, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul]
      simp [logOnePlus, pow_add, pow_mul, hmpos.ne', sub_eq_add_neg, div_eq_mul_inv, mul_inv_rev]
    have hs : 2 * m - 1 + 1 = 2 * m := by omega
    have hf₀ := Nat.factorial_succ (2 * m - 1)
    rw [hs] at hf₀
    have hf : ((2 * m + 1).factorial : ℚ) =
        ((2 * m + 1 : ℕ) : ℚ) * ((2 * m : ℕ) : ℚ) * ((2 * m - 1).factorial : ℚ) := by
      rw [Nat.factorial_succ (2 * m), hf₀, Nat.cast_mul, Nat.cast_mul]
      ring
    rw [hJ, if_neg hneq, if_pos hodd, Int.cast_neg, Int.cast_natCast, hf,
      show 2 * m + 1 - 2 = 2 * m - 1 by omega]
    field_simp
    push_cast
    ring

end A274377

namespace A274377

open PowerSeries
open scoped PowerSeries

private abbrev ModelSeries := ℚ⟦X⟧

private theorem weight_add (P Q : ModelSeries) (n : ℕ) : weight (P + Q) n = weight P n + weight Q n := by
  simp [weight, mul_add]

private theorem weight_sub (P Q : ModelSeries) (n : ℕ) : weight (P - Q) n = weight P n - weight Q n := by
  simp [weight, mul_sub]

private theorem weight_const_mul (q : ℚ) (P : ModelSeries) (n : ℕ) : weight (C q * P) n = q * weight P n := by
  rw [weight, coeff_C_mul, weight]
  ring

private theorem weight_ofNat_mul (m : ℕ) [m.AtLeastTwo] (P : ModelSeries) (n : ℕ) :
    weight ((ofNat(m) : ModelSeries) * P) n = (ofNat(m) : ℚ) * weight P n := by
  rw [← map_ofNat C m]
  exact weight_const_mul _ _ _

private theorem dividedPower_subst (U : ModelSeries) (hu : constantCoeff U = 0) (k : ℕ) :
    (dividedPower (X : ModelSeries) k).subst U = dividedPower U k := by
  have hs := HasSubst.of_constantCoeff_zero' hu
  unfold dividedPower
  rw [subst_mul hs, subst_C, subst_pow hs, subst_X hs]
  rfl

noncomputable def shortKernel₂ : ModelSeries := X - dividedPower X 3

noncomputable def shortKernel₅ : ModelSeries := shortKernel₂ - dividedPower X 5

def shortWeight₂ (n : ℕ) : ℤ := if n = 1 then 1 else if n = 3 then -1 else 0

def shortWeight₅ (n : ℕ) : ℤ := shortWeight₂ n - if n = 5 then 1 else 0

def modelWeight₂ (n : ℕ) : ℤ := if n = 1 ∨ n = 3 then 1 else 0

def modelWeight₅ (n : ℕ) : ℤ := if n % 2 = 1 then 1 else 0

def identityWeight (n : ℕ) : ℤ := if n = 1 then 1 else 0

private theorem identityWeight_cast (n : ℕ) :
    weight (X : ModelSeries) n = identityWeight n := by
  rw [weight_X, identityWeight]
  split_ifs <;> norm_num

private theorem weight_dividedPower_X (k n : ℕ) :
    weight (dividedPower (X : ModelSeries) k) n = if n = k then 1 else 0 := by
  rw [dividedPower, weight_const_mul]
  by_cases h : n = k
  · subst n
    simp [weight, PowerSeries.coeff_X_pow, Nat.factorial_ne_zero]
  · simp [weight, PowerSeries.coeff_X_pow, h]

private theorem weight_shortKernel₂ (n : ℕ) : weight shortKernel₂ n = shortWeight₂ n := by
  rw [shortKernel₂, weight_sub, weight_X, weight_dividedPower_X]
  by_cases h₁ : n = 1
  · subst n
    norm_num [shortWeight₂]
  · simp [h₁, shortWeight₂]
    split_ifs <;> norm_num

private theorem weight_shortKernel₅ (n : ℕ) : weight shortKernel₅ n = shortWeight₅ n := by
  rw [shortKernel₅, weight_sub, weight_shortKernel₂, weight_dividedPower_X, shortWeight₅, Int.cast_sub]
  split_ifs <;> norm_num

private noncomputable def model₂ : ModelSeries := X + C (1 / 6 : ℚ) * X ^ 3

private theorem const_model₂ : constantCoeff model₂ = 0 := by simp [model₂]

private theorem weight_model₂ (n : ℕ) : weight model₂ n = modelWeight₂ n := by
  rw [model₂, weight_add, weight_const_mul, weight_X]
  by_cases h₁ : n = 1
  · subst n
    norm_num [weight, PowerSeries.coeff_X_pow, modelWeight₂]
  by_cases h₃ : n = 3
  · subst n
    norm_num [weight, PowerSeries.coeff_X_pow, modelWeight₂]
  · simp [weight, PowerSeries.coeff_X_pow, modelWeight₂, h₁, h₃]

private theorem model₂_scaled :
    (1296 : ModelSeries) * shortKernel₂.subst model₂ =
      (1296 : ModelSeries) * X - 108 * X ^ 5 - 18 * X ^ 7 - X ^ 9 := by
  have hu := HasSubst.of_constantCoeff_zero' const_model₂
  rw [shortKernel₂, subst_sub hu, subst_X hu, dividedPower_subst _ const_model₂]
  have hscale : (6 : ModelSeries) * model₂ = 6 * X + X ^ 3 := by
    rw [model₂, mul_add, ← mul_assoc, ← map_ofNat C 6, ← map_mul]
    norm_num
  have hlarge : (1296 : ModelSeries) * model₂ = 1296 * X + 216 * X ^ 3 := by
    calc
      _ = 216 * ((6 : ModelSeries) * model₂) := by ring
      _ = _ := by rw [hscale]; ring
  have hC : (1296 : ModelSeries) * C ((Nat.factorial 3 : ℚ)⁻¹) = (216 : ModelSeries) := by
    rw [← map_ofNat C 1296, ← map_mul]
    norm_num [Nat.factorial_succ]
    exact map_ofNat C 216
  have hdiv : (1296 : ModelSeries) * dividedPower model₂ 3 = ((6 : ModelSeries) * model₂) ^ 3 := by
    rw [dividedPower, ← mul_assoc, hC, mul_pow]
    norm_num
  rw [mul_sub, hlarge, hdiv, hscale]
  ring

theorem mod₂_model (n : ℕ) :
    ((compositionWeight shortWeight₂ modelWeight₂ n : ℤ) : ZMod 2) = identityWeight n := by
  let z := compositionWeight shortWeight₂ modelWeight₂ n
  have hz : (z : ℚ) = weight (shortKernel₂.subst model₂) n :=
    compositionWeight_from_series const_model₂ _ _ weight_shortKernel₂ weight_model₂ n
  have h := congrArg (fun P : ModelSeries => weight P n) model₂_scaled
  simp only [weight_ofNat_mul, weight_sub, weight_X, ← hz] at h
  simp only [weight, PowerSeries.coeff_X_pow] at h
  have hz' : z = (if n = 1 then 1 else if n = 5 then -10 else if n = 7 then -70 else
      if n = 9 then -280 else 0 : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    by_cases h₁ : n = 1
    · subst n
      norm_num at h ⊢
      linarith
    by_cases h₅ : n = 5
    · subst n
      norm_num [Nat.factorial_succ] at h ⊢
      linarith
    by_cases h₇ : n = 7
    · subst n
      norm_num [Nat.factorial_succ] at h ⊢
      linarith
    by_cases h₉ : n = 9
    · subst n
      norm_num [Nat.factorial_succ] at h ⊢
      linarith
    · simp [h₁,h₅,h₇,h₉] at h ⊢
      linarith
  change (z : ZMod 2) = _
  rw [hz', identityWeight]
  split_ifs <;> decide

private noncomputable def scaledExp (a : ℚ) : ModelSeries := rescale a (PowerSeries.exp ℚ)

private noncomputable def hyperbolicSin (a : ℚ) : ModelSeries :=
  C (1 / 2 : ℚ) * (scaledExp a - scaledExp (-a))

private theorem scaledExp_mul (a b : ℚ) : scaledExp a * scaledExp b = scaledExp (a + b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b

private theorem scaledExp_pow (a : ℚ) (n : ℕ) : scaledExp a ^ n = scaledExp ((n : ℚ) * a) := by
  induction n with
  | zero => simp [scaledExp, PowerSeries.rescale_zero]
  | succ n ih =>
    rw [pow_succ, ih, scaledExp_mul]
    congr 1
    push_cast
    ring

private theorem const_hyperbolicSin (a : ℚ) : constantCoeff (hyperbolicSin a) = 0 := by
  have h (r : ℚ) : constantCoeff (scaledExp r) = 1 := by
    rw [scaledExp, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero,
      one_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_exp]
  simp [hyperbolicSin, h]

private theorem sin_weight (a : ℚ) (n : ℕ) :
    weight (hyperbolicSin a) n = if n % 2 = 1 then a ^ n else 0 := by
  rw [hyperbolicSin, weight_const_mul, weight_sub]
  have h (r : ℚ) : weight (scaledExp r) n = r ^ n := by
    rw [weight, scaledExp, coeff_rescale, coeff_exp]
    simp [mul_left_comm, Nat.factorial_ne_zero]
  rw [h,h]
  obtain ⟨m, hm | hm⟩ : ∃ m : ℕ, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
  · subst n
    simp [pow_mul]
  · subst n
    rw [if_pos (by omega)]
    rw [pow_add,pow_add,pow_mul,pow_mul]
    simp
    ring

private theorem weight_model₅ (n : ℕ) : weight (hyperbolicSin 1) n = modelWeight₅ n := by
  rw [sin_weight, modelWeight₅, one_pow]
  split_ifs <;> norm_num

private theorem twice_hyperbolicSin (a : ℚ) :
    (2 : ModelSeries) * hyperbolicSin a = scaledExp a - scaledExp (-a) := by
  rw [hyperbolicSin, ← mul_assoc, ← map_ofNat C 2, ← map_mul]
  norm_num

private theorem scaledExp_one_mul_neg : scaledExp 1 * scaledExp (-1) = 1 := by
  rw [scaledExp_mul]
  norm_num [scaledExp, PowerSeries.rescale_zero]

private theorem sin_cubed :
    (8 : ModelSeries) * hyperbolicSin 1 ^ 3 = 2 * hyperbolicSin 3 - 6 * hyperbolicSin 1 := by
  calc
    _ = (scaledExp 1 - scaledExp (-1)) ^ 3 := by
      rw [← twice_hyperbolicSin 1, mul_pow]
      norm_num
    _ = scaledExp 1 ^ 3 - scaledExp (-1) ^ 3 -
        3 * (scaledExp 1 - scaledExp (-1)) * (scaledExp 1 * scaledExp (-1)) := by ring
    _ = _ := by
      rw [scaledExp_one_mul_neg, mul_one, scaledExp_pow, scaledExp_pow]
      norm_num
      rw [← twice_hyperbolicSin 3, ← twice_hyperbolicSin 1]
      ring

private theorem sin_fifth :
    (32 : ModelSeries) * hyperbolicSin 1 ^ 5 =
      2 * hyperbolicSin 5 - 10 * hyperbolicSin 3 + 20 * hyperbolicSin 1 := by
  calc
    _ = (scaledExp 1 - scaledExp (-1)) ^ 5 := by
      rw [← twice_hyperbolicSin 1, mul_pow]
      norm_num
    _ = (scaledExp 1 ^ 5 - scaledExp (-1) ^ 5) -
          5 * (scaledExp 1 ^ 3 - scaledExp (-1) ^ 3) * (scaledExp 1 * scaledExp (-1)) +
          10 * (scaledExp 1 - scaledExp (-1)) * (scaledExp 1 * scaledExp (-1)) ^ 2 := by ring
    _ = _ := by
      rw [scaledExp_one_mul_neg]
      simp only [one_pow, mul_one, scaledExp_pow]
      norm_num
      rw [← twice_hyperbolicSin 5, ← twice_hyperbolicSin 3, ← twice_hyperbolicSin 1]
      ring

private theorem model₅_scaled :
    (1920 : ModelSeries) * shortKernel₅.subst (hyperbolicSin 1) =
      2150 * hyperbolicSin 1 - 75 * hyperbolicSin 3 - hyperbolicSin 5 := by
  let V := hyperbolicSin 1
  have hV : constantCoeff V = 0 := const_hyperbolicSin 1
  have hVs := HasSubst.of_constantCoeff_zero' hV
  have hdiv : shortKernel₅.subst V = V - dividedPower V 3 - dividedPower V 5 := by
    rw [shortKernel₅, shortKernel₂, subst_sub hVs, subst_sub hVs, subst_X hVs,
      dividedPower_subst _ hV, dividedPower_subst _ hV]
  have h₃ : (3840 : ModelSeries) * C ((Nat.factorial 3 : ℚ)⁻¹) = 640 := by
    rw [← map_ofNat C 3840, ← map_mul]
    norm_num [Nat.factorial_succ]
    exact map_ofNat C 640
  have h₅ : (3840 : ModelSeries) * C ((Nat.factorial 5 : ℚ)⁻¹) = 32 := by
    rw [← map_ofNat C 3840, ← map_mul]
    norm_num [Nat.factorial_succ]
    exact map_ofNat C 32
  change (1920 : ModelSeries) * shortKernel₅.subst V =
      2150 * V - 75 * hyperbolicSin 3 - hyperbolicSin 5
  have h₂ : (2 : ModelSeries) ≠ 0 := by
    rw [← map_ofNat C 2, ← map_zero C]
    exact fun h => (by norm_num : (2 : ℚ) ≠ 0) (C_injective h)
  apply mul_left_cancel₀ h₂
  rw [← mul_assoc, show (2 : ModelSeries) * 1920 = 3840 by norm_num, hdiv]
  calc
    _ = 3840 * V - 80 * (8 * V ^ 3) - 32 * V ^ 5 := by
      unfold dividedPower
      simp only [mul_sub]
      rw [← mul_assoc (3840 : ModelSeries) _ (V ^ 3), h₃, ← mul_assoc (3840 : ModelSeries) _ (V ^ 5), h₅]
      ring
    _ = _ := by
      dsimp only [V]
      rw [sin_cubed, sin_fifth]
      ring

theorem mod₅_model (n : ℕ) :
    ((compositionWeight shortWeight₅ modelWeight₅ n : ℤ) : ZMod 5) = identityWeight n := by
  let z := compositionWeight shortWeight₅ modelWeight₅ n
  have hz : (z : ℚ) = weight (shortKernel₅.subst (hyperbolicSin 1)) n :=
    compositionWeight_from_series (const_hyperbolicSin 1) _ _
      weight_shortKernel₅ weight_model₅ n
  have h := congrArg (fun P : ModelSeries => weight P n) model₅_scaled
  simp only [weight_ofNat_mul, weight_sub, ← hz, sin_weight] at h
  change (z : ZMod 5) = _
  by_cases hn₁ : n = 1
  · subst n
    norm_num at h ⊢
    rw [h]
    norm_num [identityWeight]
  by_cases hn : n % 2 = 1
  · simp only [if_pos hn, one_pow] at h
    have hi : (1920 : ℤ) * z = 2150 - 75 * (3 : ℤ) ^ n - (5 : ℤ) ^ n := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      simpa only [mul_one] using h
    have hn₂ : 2 ≤ n := by omega
    have hdiv : (25 : ℤ) ∣ (5 : ℤ) ^ n := by
      simpa using (pow_dvd_pow (5 : ℤ) hn₂)
    obtain ⟨a,ha⟩ := hdiv
    have hzdiv : (5 : ℤ) ∣ z := by omega
    simpa [identityWeight, hn₁] using (ZMod.intCast_zmod_eq_zero_iff_dvd z 5).2 hzdiv
  · simp only [if_neg hn, mul_zero, sub_zero] at h
    have hz₀ : z = 0 := by
      have hz₀ : (z : ℚ) = 0 := by linarith
      exact_mod_cast hz₀
    simp [hz₀, identityWeight, hn₁]

end A274377

namespace A274377

open PowerSeries OMA.S_oeis_a274377
open scoped PowerSeries

private lemma kernel_weight_zero_mod (p n : ℕ) (hp : 0 < p) (hn : p ≤ n - 2) (h₁ : n ≠ 1) :
    (kernelWeight n : ZMod p) = 0 := by
  unfold kernelWeight
  rw [if_neg h₁]
  by_cases hodd : n % 2 = 1
  · rw [if_pos hodd, Int.cast_neg]
    have hf : (p : ℤ) ∣ ((n - 2).factorial : ℤ) := by
      exact_mod_cast Nat.dvd_factorial hp hn
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hf, neg_zero]
  · simp [hodd]

private lemma kernel_mod₂ (n : ℕ) : (kernelWeight n : ZMod 2) = shortWeight₂ n := by
  by_cases hn : 4 ≤ n
  · rw [kernel_weight_zero_mod 2 n (by decide) (by omega) (by omega)]
    simp [shortWeight₂, show n ≠ 1 by omega, show n ≠ 3 by omega]
  interval_cases n <;> decide

private lemma kernel_mod₅ (n : ℕ) : (kernelWeight n : ZMod 5) = shortWeight₅ n := by
  by_cases hn : 7 ≤ n
  · rw [kernel_weight_zero_mod 5 n (by decide) (by omega) (by omega)]
    simp [shortWeight₅, shortWeight₂, show n ≠ 1 by omega, show n ≠ 3 by omega,
      show n ≠ 5 by omega]
  interval_cases n <;> decide

private lemma inverse_model (p : ℕ) (a bModel aModel : ℕ → ℤ)
    (ha₀ : a 0 = 0) (hm₀ : (aModel 0 : ZMod p) = 0) (hb₁ : (bModel 1 : ZMod p) = 1)
    (hb : ∀ n, (kernelWeight n : ZMod p) = bModel n)
    (ha : ∀ n, compositionWeight kernelWeight a n = identityWeight n)
    (hm : ∀ n, ((compositionWeight bModel aModel n : ℤ) : ZMod p) = identityWeight n) :
    ∀ n, (a n : ZMod p) = aModel n := by
  have hb' : (fun n => (kernelWeight n : ZMod p)) = fun n => (bModel n : ZMod p) := funext hb
  have heq := inverse_weight_unique (R := ZMod p) (fun n => (bModel n : ZMod p))
    (fun n => (a n : ZMod p)) (fun n => (aModel n : ZMod p)) hb₁ (by simp [ha₀]) hm₀ (by
      intro n
      have h₁ := congrArg (Int.castRingHom (ZMod p)) (ha n)
      have h₂ := hm n
      change (Int.castRingHom (ZMod p)) (compositionWeight bModel aModel n) =
        (identityWeight n : ZMod p) at h₂
      rw [compositionWeight_map] at h₁ h₂
      simp only [Int.coe_castRingHom] at h₁ h₂
      rw [hb'] at h₁
      exact h₁.trans h₂.symm)
  exact congrFun heq

theorem exact_result (A : PowerSeries ℚ) (hA : IsEGF A) :
    ∀ n : ℕ, 1 < n → ∃ z : ℤ,
      ((2 * n + 1).factorial : ℚ) * PowerSeries.coeff (2 * n + 1) A = z ∧ z % 10 = 6 := by
  let U := A - 1
  have hU : constantCoeff U = 0 := by simp [U, hA.1]
  have hk : kernel.subst U = X := kernel_subst A hA
  have hI := inverse_weights_integral hU hk kernelWeight weight_kernel (by decide)
  choose a ha using hI
  have ha₀ : a 0 = 0 := by
    have hh := ha 0
    simp [weight, coeff_zero_eq_constantCoeff_apply, hU] at hh
    exact_mod_cast hh.symm
  have hcomp : ∀ n, compositionWeight kernelWeight a n = identityWeight n := by
    intro n
    have h := compositionWeight_from_series hU kernelWeight a weight_kernel ha n
    rw [hk, weight_X] at h
    apply Int.cast_injective (α := ℚ)
    unfold identityWeight
    by_cases hn : n = 1 <;> simpa [hn] using h
  have hm₂ := inverse_model 2 a shortWeight₂ modelWeight₂ ha₀
    (by decide) (by decide) kernel_mod₂ hcomp mod₂_model
  have hm₅ := inverse_model 5 a shortWeight₅ modelWeight₅ ha₀
    (by decide) (by decide) kernel_mod₅ hcomp mod₅_model
  intro n hn
  let m := 2 * n + 1
  have hmge : 5 ≤ m := by dsimp [m]; omega
  have hmod : m % 2 = 1 := by dsimp [m]; omega
  have hz₂ : (a m : ZMod 2) = 0 := by
    simpa [modelWeight₂, show m ≠ 1 by omega, show m ≠ 3 by omega] using hm₂ m
  have hz₅ : (a m : ZMod 5) = 1 := by
    simpa [modelWeight₅, hmod] using hm₅ m
  refine ⟨a m, ?_, ?_⟩
  · change weight A m = a m
    have he : weight A m = weight U m := by
      unfold weight U
      simp [PowerSeries.coeff_one, show m ≠ 0 by omega]
    rw [he, ha m]
  · have hd₂ : (2 : ℤ) ∣ a m := (ZMod.intCast_zmod_eq_zero_iff_dvd (a m) 2).1 hz₂
    have hd₅ : (5 : ℤ) ∣ 1 - a m :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (a m) 1 5).1 (by simpa using hz₅)
    omega

end A274377

theorem OMA.solution : type_of% @OMA.S_oeis_a274377.main := A274377.exact_result
