import OMAStatements.S_oeis_a263190
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NthRewrite
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# A263190: inversion of the factorial convolution

Normalize the coefficients by $(n!)^2$ and multiply the resulting series by
the formal exponential. If the new coefficients approach one, convolution
with the absolutely summable coefficients of $\exp(-x)$ recovers the
original limit $1/e$. Existence, parity, and the forward estimate with
nonnegativity are separate hypotheses.
-/

namespace OMA.R_oeis_a263190_R1

open OMA.S_oeis_a263190 PowerSeries Filter Topology

/-- The defining factorial diagonal has an integral solution. -/
def H1 : Prop := ∃ A : PowerSeries ℤ, IsGF A

/-- The positive odd-coefficient indices are twice a fibbinary number plus one. -/
def H2 : Prop := ∀ A : PowerSeries ℤ, IsGF A →
  ∀ k : ℕ, 0 < k → (Odd (coeff k A) ↔ ∃ m : ℕ, Fibbinary m ∧ k = 2 * m + 1)

/-- Nonnegativity and the forward estimate for the factorial convolution. -/
def H3 : Prop := ∀ A : PowerSeries ℤ, IsGF A →
  let B := PowerSeries.mk fun n : ℕ => ((coeff n A : ℤ) : ℝ) / (n.factorial : ℝ)^2
  (∀ n : ℕ, 0 ≤ coeff n A) ∧
    Tendsto (fun n => coeff n (B * PowerSeries.exp ℝ)) atTop (𝓝 1)

theorem inverse_factorial_convolution (B : PowerSeries ℝ) (n : ℕ) :
    coeff n B = ∑ j ∈ Finset.range (n+1),
      coeff j (evalNegHom (exp ℝ)) * coeff (n-j) (B * exp ℝ) := by
  have h : evalNegHom (exp ℝ) * (B * exp ℝ) = B := by
    calc
      _ = B * (exp ℝ * evalNegHom (exp ℝ)) := by ring
      _ = _ := by rw [exp_mul_exp_neg_eq_one, mul_one]
  rw [← congrArg (coeff n) h, coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _

/-- An absolutely summable kernel preserves limits under one-sided convolution. -/
theorem convolution_limit (f w : ℕ → ℝ) (L C : ℝ)
    (hf : Tendsto f atTop (𝓝 L)) (hb : ∀ n, ‖f n‖ ≤ C)
    (hw : Summable fun j => ‖w j‖) :
    Tendsto (fun n => ∑ j ∈ Finset.range (n+1), w j * f (n-j)) atTop
      (𝓝 ((∑' j, w j) * L)) := by
  let term (n j : ℕ) := if j ≤ n then w j * f (n-j) else 0
  have hdom (n j : ℕ) : ‖term n j‖ ≤ ‖w j‖ * C := by
    have hc : 0 ≤ C := (norm_nonneg (f 0)).trans (hb 0)
    dsimp [term]
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) hc
  have hlim (j : ℕ) : Tendsto (fun n => term n j) atTop (𝓝 (w j * L)) := by
    apply Tendsto.congr' _ (tendsto_const_nhds.mul (hf.comp (tendsto_sub_atTop_nat j)))
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [term, hn]
  have t := tendsto_tsum_of_dominated_convergence (hw.mul_right C) hlim
    (Eventually.of_forall hdom)
  rw [tsum_mul_right] at t
  apply t.congr
  intro n
  rw [tsum_eq_sum (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    simp [term, show j ≤ n by omega]
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp [term, show ¬ j ≤ n by omega]

/-- If the coefficients after multiplication by the formal exponential
converge to one, the original coefficients converge to the reciprocal of `e`. -/
theorem inverse_factorial_limit (B : PowerSeries ℝ)
    (h : Tendsto (fun n => coeff n (B * exp ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => coeff n B) atTop (𝓝 (1 / Real.exp 1)) := by
  let F := fun n => coeff n (B * exp ℝ)
  have bounded := Metric.isBounded_range_of_tendsto F h
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le.mp bounded)
  let w := fun j => coeff j (evalNegHom (exp ℝ))
  have weight (j : ℕ) : w j = (-1 : ℝ)^j / j.factorial := by
    simp [w, evalNegHom, coeff_rescale, coeff_exp, div_eq_mul_inv]
  have hs : Summable fun j => ‖w j‖ := by
    simpa [weight, norm_div, norm_pow] using
      (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).summable
  have hsum : ∑' j, w j = Real.exp (-1) := by
    simp_rw [weight]
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)).tsum_eq
  have t := convolution_limit F w 1 C h (fun n => hC _ ⟨n, rfl⟩) hs
  rw [hsum, mul_one, Real.exp_neg, one_div] at *
  apply t.congr
  intro n
  exact (inverse_factorial_convolution B n).symm


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a263190.main := by
  intro h1 h2 h3
  refine ⟨h1, fun A hA => ?_⟩
  obtain ⟨hnonneg, hlim⟩ := h3 A hA
  exact ⟨by simpa only [coeff_mk] using inverse_factorial_limit _ hlim, hnonneg, h2 A hA⟩

end OMA.R_oeis_a263190_R1

namespace ChildH1
namespace A263190Exist

open Polynomial

noncomputable def step (m : ℕ) (P : ℤ[X]) : ℤ[X] :=
  P + C ((((m + 2).factorial : ℤ) ^ 2 - (P ^ ((m + 2) ^ 2)).coeff (m + 1)) /
    (((m + 2 : ℕ) : ℤ) ^ 2)) * X ^ (m + 1)

noncomputable def seq : ℕ → ℤ[X]
  | 0 => 1
  | m + 1 => step m (seq m)

noncomputable def A : PowerSeries ℤ := PowerSeries.mk fun k => (seq k).coeff k

lemma coeff_seq_gt : ∀ m i, m < i → (seq m).coeff i = 0 := by
  intro m
  induction m with
  | zero =>
    intro i hi
    simp [seq, coeff_one, show i ≠ 0 by omega]
  | succ m ih =>
    intro i hi
    simp only [seq, step, coeff_add, coeff_C_mul_X_pow, ih i (by omega),
      show i ≠ m + 1 by omega, if_false, add_zero]

lemma coeff_seq_stable (i : ℕ) : ∀ k, (seq (i + k)).coeff i = (seq i).coeff i := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, show i + (k + 1) = (i + k) + 1 by omega]
    simp only [seq, step, coeff_add, coeff_C_mul_X_pow, show i ≠ i + k + 1 by omega,
      if_false, add_zero]

lemma trunc_A (m : ℕ) : PowerSeries.trunc (m + 1) A = seq m := by
  ext i
  rw [PowerSeries.coeff_trunc]
  split_ifs with h
  · simp only [A, PowerSeries.coeff_mk]
    obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    exact (coeff_seq_stable i k).symm
  · exact (coeff_seq_gt m i (by omega)).symm

lemma coeff_A_pow (j N : ℕ) : PowerSeries.coeff j (A ^ N) = ((seq j) ^ N).coeff j := by
  have h := PowerSeries.trunc_trunc_pow A (j + 1) N
  rw [trunc_A] at h
  have h2 := congrArg (fun p : ℤ[X] => p.coeff j) h
  simp only [PowerSeries.coeff_trunc, show j < j + 1 by omega, if_true] at h2
  rw [← h2, ← Polynomial.coeff_coe]
  simp

lemma eval_seq (m : ℕ) : (seq m).eval 0 = 1 := by
  induction m with
  | zero => simp [seq]
  | succ m ih => simp [seq, step, ih]

lemma coeff_pow_add (P : ℤ[X]) (hP : P.eval 0 = 1) (c : ℤ) (j N : ℕ) (hj : 1 ≤ j) :
    ((P + C c * X ^ j) ^ N).coeff j = (P ^ N).coeff j + N * c := by
  have hQ : (P + C c * X ^ j).eval 0 = 1 := by
    simp [hP, show j ≠ 0 by omega]
  have hg := geom_sum₂_mul (P + C c * X ^ j) P N
  have hsub : (P + C c * X ^ j) - P = C c * X ^ j := by ring
  rw [hsub] at hg
  have h1 : (P + C c * X ^ j) ^ N = P ^ N +
      C c * (X ^ j * ∑ i ∈ Finset.range N, (P + C c * X ^ j) ^ i * P ^ (N - 1 - i)) := by
    rw [sub_eq_iff_eq_add'.mp hg.symm]; ring
  rw [h1, coeff_add, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_eval_zero, eval_finsetSum]
  simp [eval_mul, eval_pow, hP, zero_pow (show j ≠ 0 by omega)]
  ring

lemma dvd_coeff (P : ℤ[X]) (m : ℕ) :
    (((m + 2 : ℕ) : ℤ) ^ 2) ∣ (P ^ ((m + 2) ^ 2)).coeff (m + 1) := by
  have hd := coeff_derivative (P ^ ((m + 2) ^ 2)) m
  rw [derivative_pow, mul_assoc, coeff_C_mul] at hd
  have hdv : (((m + 2 : ℕ) : ℤ) ^ 2) ∣ (P ^ ((m + 2) ^ 2)).coeff (m + 1) * ((m : ℤ) + 1) := by
    rw [← hd]; push_cast; exact Dvd.intro _ rfl
  refine IsCoprime.dvd_of_dvd_mul_right ?_ hdv
  apply IsCoprime.pow_left
  refine ⟨1, -1, ?_⟩
  push_cast; ring

lemma dvd_fact (m : ℕ) : (((m + 2 : ℕ) : ℤ) ^ 2) ∣ (((m + 2).factorial : ℕ) : ℤ) ^ 2 := by
  apply pow_dvd_pow_of_dvd
  exact_mod_cast Nat.dvd_factorial (by omega) le_rfl

end A263190Exist

open A263190Exist in
theorem solution : OMA.R_oeis_a263190_R1.H1 := by
  refine ⟨A, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ | rfl : (∃ m, n = m + 2) ∨ n = 1 := by
    rcases n with _ | _ | m
    · omega
    · right; rfl
    · left; exact ⟨m, rfl⟩
  · rw [show m + 2 - 1 = m + 1 by omega, coeff_A_pow]
    show ((step m (seq m)) ^ ((m + 2) ^ 2)).coeff (m + 1) = _
    unfold step
    rw [coeff_pow_add _ (eval_seq m) _ _ _ (by omega)]
    have h := dvd_sub (dvd_fact m) (dvd_coeff (seq m) m)
    push_cast at h ⊢
    rw [Int.mul_ediv_cancel' h]
    ring
  · simp [seq, A]
end ChildH1

namespace ChildH2
open PowerSeries OMA.S_oeis_a263190

namespace FactorialParity

private abbrev K := ZMod 2

private theorem field_square (x : K) : x ^ 2 = x := by
  fin_cases x
  · change (0 : K) ^ 2 = 0
    decide
  · change (1 : K) ^ 2 = 1
    decide

private theorem expand_two_power (G : PowerSeries K) (s : ℕ) :
    G ^ (2 ^ s) = expand (2 ^ s) (by positivity) G := by
  have hf : iterateFrobenius K 2 s = RingHom.id K := by
    ext x
    rw [iterateFrobenius_def]
    induction s with
    | zero => simp
    | succ s ih => rw [_root_.pow_succ 2 s, pow_mul, ih, field_square]
  have h := MvPowerSeries.map_iterateFrobenius_expand
    (R := K) (σ := Unit) 2 (by decide : (2 : ℕ) ≠ 0) G s
  simpa [hf, PowerSeries.expand] using h.symm

private theorem coefficient_two_power (G : PowerSeries K) (s i : ℕ) :
    coeff i (G ^ (2 ^ s)) = if 2 ^ s ∣ i then coeff (i / 2 ^ s) G else 0 := by
  rw [expand_two_power, coeff_expand]

private theorem fibbinary_bit (b : Bool) (m : ℕ) :
    Fibbinary (Nat.bit b m) ↔ (¬ (b = true ∧ m.testBit 0 = true)) ∧ Fibbinary m := by
  constructor
  · intro h
    exact ⟨by simpa [Nat.testBit_bit_zero, Nat.testBit_bit_succ] using h 0, fun i => by
      simpa [Nat.testBit_bit_succ] using h (i + 1)⟩
  · rintro ⟨h0, hm⟩ i
    cases i with
    | zero => simpa [Nat.testBit_bit_zero, Nat.testBit_bit_succ] using h0
    | succ i => simpa [Nat.testBit_bit_succ] using hm i

private theorem fibbinary_even (m : ℕ) : Fibbinary (2 * m) ↔ Fibbinary m := by
  simpa [Nat.bit_false] using fibbinary_bit false m

private theorem fibbinary_one (m : ℕ) : Fibbinary (4 * m + 1) ↔ Fibbinary m := by
  have h : 4 * m + 1 = Nat.bit true (Nat.bit false m) := by simp; omega
  rw [h, fibbinary_bit, fibbinary_bit, Nat.testBit_bit_zero]
  simp

private theorem fibbinary_three (m : ℕ) : ¬ Fibbinary (4 * m + 3) := by
  have h : 4 * m + 3 = Nat.bit true (Nat.bit true m) := by simp; omega
  rw [h, fibbinary_bit, Nat.testBit_bit_zero]
  simp

private noncomputable def B : PowerSeries K := by
  classical
  exact PowerSeries.mk fun m => if Fibbinary m then 1 else 0

open Classical in
private theorem coeff_B (m : ℕ) : coeff m B = if Fibbinary m then 1 else 0 := by
  classical
  simp [B]

private theorem B_constant : constantCoeff B = 1 := by
  classical
  rw [← coeff_zero_eq_constantCoeff, coeff_B, if_pos]
  simp [Fibbinary]

private theorem coeff_sq (G : PowerSeries K) (i : ℕ) :
    coeff i (G ^ 2) = if 2 ∣ i then coeff (i / 2) G else 0 := by
  simpa using coefficient_two_power G 1 i

private theorem coeff_four (G : PowerSeries K) (i : ℕ) :
    coeff i (G ^ 4) = if 4 ∣ i then coeff (i / 4) G else 0 := by
  simpa using coefficient_two_power G 2 i

private theorem quad_identity : B = B ^ 2 + X * B ^ 4 := by
  classical
  ext i
  rw [map_add, coeff_sq]
  by_cases h0 : i = 0
  · subst i
    simp [coeff_zero_eq_constantCoeff, B_constant]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [coeff_succ_X_mul, coeff_four]
    by_cases heven : 2 ∣ j + 1
    · have h4 : ¬ 4 ∣ j := by omega
      rw [if_pos heven, if_neg h4, add_zero]
      have h : j + 1 = 2 * ((j + 1) / 2) := by omega
      rw [coeff_B, coeff_B, ← fibbinary_even ((j + 1) / 2), ← h]
    · rw [if_neg heven, zero_add]
      by_cases h4 : 4 ∣ j
      · rw [if_pos h4]
        have h : j + 1 = 4 * (j / 4) + 1 := by omega
        rw [coeff_B, coeff_B, ← fibbinary_one (j / 4), ← h]
      · rw [if_neg h4, coeff_B, if_neg]
        have h : j + 1 = 4 * (j / 4) + 3 := by omega
        rw [h]
        exact fibbinary_three _

private noncomputable def F : PowerSeries K := 1 + X * B ^ 2

theorem inverse_identity : F * B = 1 := by
  have hB : B ≠ 0 := by
    intro h
    simpa [h] using B_constant
  apply mul_right_cancel₀ hB
  calc
    (F * B) * B = B ^ 2 + X * B ^ 4 := by unfold F; ring
    _ = 1 * B := by rw [← quad_identity, one_mul]

private theorem F_constant : constantCoeff F = 1 := by
  simp [F]

private theorem coeff_F_even {d : ℕ} (hd : 0 < d) (he : 2 ∣ d) : coeff d F = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  have hj : ¬ 2 ∣ j := by omega
  simp [F, coeff_succ_X_mul, coeff_sq, hj]

private theorem coeff_F_odd (m : ℕ) : coeff (2 * m + 1) F = coeff m B := by
  simp [F, coeff_succ_X_mul, coeff_sq]

private theorem F_derivative : PowerSeries.derivative K F = B ^ 2 := by
  have htwo : ((2 : ℕ) : K) = 0 := by decide
  have ht : ((2 : ℕ) : PowerSeries K) = 0 := by
    simpa only [map_natCast, map_zero] using
      congrArg (fun z : K => (C z : PowerSeries K)) htwo
  rw [F, map_add, derivative_one, zero_add, Derivation.leibniz, derivative_X,
    derivative_pow, ht]
  simp

/-- The even diagonal cannot meet a nonconstant Frobenius term at full degree. -/
private theorem F_even_diagonal {d t : ℕ} (hd : 0 < d) (he : 2 ∣ d) (ht : 2 ∣ t) :
    coeff d (F ^ (1 + d * t)) = 0 := by
  obtain ⟨s, u, hu, hdu⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  obtain ⟨v, rfl⟩ := ht
  have hn : ¬ 2 ^ (s + 1) ∣ d := by
    rw [hdu, _root_.pow_succ, mul_dvd_mul_iff_left (by positivity : (2 : ℕ) ^ s ≠ 0)]
    exact fun h => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h)
  have hh : d * (2 * v) = (u * v) * 2 ^ (s + 1) := by
    rw [hdu, _root_.pow_succ]
    ring
  rw [pow_add, _root_.pow_one, hh, pow_mul, coeff_mul]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
  have hs : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [coefficient_two_power]
  by_cases h : 2 ^ (s + 1) ∣ b
  · have ha : 0 < a := by
      by_contra! ha
      have : b = d := by omega
      exact hn (this ▸ h)
    have hb : 2 ∣ b := dvd_trans (by rw [pow_succ']; exact dvd_mul_right _ _) h
    rw [coeff_F_even ha (by omega), zero_mul]
  · rw [if_neg h, mul_zero]

private theorem normalized_diagonal (A : PowerSeries ℤ) (hA : IsGF A) (d : ℕ) :
    coeff d (A ^ ((d + 2) ^ 2 - 1) * PowerSeries.derivative ℤ A) =
      ((d + 1 : ℕ) : ℤ) * ((d + 1).factorial : ℤ) ^ 2 := by
  let n := d + 2
  let e := n ^ 2
  have hcast : (e : PowerSeries ℤ) = C (e : ℤ) := by simp
  have h := congrArg (fun P : PowerSeries ℤ => coeff d P) (derivative_pow A e)
  change coeff d (PowerSeries.derivative ℤ (A ^ e)) =
    coeff d ((e : PowerSeries ℤ) * A ^ (e - 1) * PowerSeries.derivative ℤ A) at h
  rw [coeff_derivative, hcast, mul_assoc, coeff_C_mul] at h
  have hdiag := hA n (by dsimp [n]; omega)
  change coeff (d + 1) (A ^ e) = ((d + 2).factorial : ℤ) ^ 2 at hdiag
  rw [hdiag, show d + 2 = (d + 1) + 1 by omega, Nat.factorial_succ] at h
  have he : (e : ℤ) ≠ 0 := by dsimp [e, n]; positivity
  have hh : (e : ℤ) *
      (coeff d (A ^ (e - 1) * PowerSeries.derivative ℤ A) -
        ((d + 1 : ℕ) : ℤ) * ((d + 1).factorial : ℤ) ^ 2) = 0 := by
    push_cast at h ⊢
    dsimp [e, n] at h ⊢
    linarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left he)

private abbrev reduceInt : ℤ →+* K := Int.castRingHom K

private noncomputable def reduced (A : PowerSeries ℤ) : PowerSeries K := PowerSeries.map reduceInt A

private theorem reduced_derivative (A : PowerSeries ℤ) :
    reduced (PowerSeries.derivative ℤ A) = PowerSeries.derivative K (reduced A) := by
  ext i
  simp [reduced, coeff_map, coeff_derivative]

private theorem reduced_constant (A : PowerSeries ℤ) (hA : IsGF A) :
    constantCoeff (reduced A) = 1 := by
  have h := hA 1 (by decide)
  have ha : coeff 0 A = 1 := by simpa using h
  rw [← coeff_zero_eq_constantCoeff, reduced, coeff_map, ha, map_one]

private theorem factorial_even_cast {n : ℕ} (hn : 2 ≤ n) : (n.factorial : K) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial (by decide) hn)

private theorem reduced_even_diagonal (A : PowerSeries ℤ) (hA : IsGF A)
    {k : ℕ} (hk : 0 < k) :
    coeff k (reduced A ^ ((k + 1) ^ 2)) = 0 := by
  have h := hA (k + 1) (by omega)
  change coeff k (A ^ ((k + 1) ^ 2)) = ((k + 1).factorial : ℤ) ^ 2 at h
  rw [reduced, ← map_pow, coeff_map, h, map_pow, map_natCast,
    factorial_even_cast (by omega), zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem reduced_normalized (A : PowerSeries ℤ) (hA : IsGF A) (d : ℕ) :
    coeff d (reduced A ^ ((d + 2) ^ 2 - 1) * PowerSeries.derivative K (reduced A)) =
      if d = 0 then 1 else 0 := by
  rw [← reduced_derivative]
  change coeff d (PowerSeries.map reduceInt A ^ ((d + 2) ^ 2 - 1) *
      PowerSeries.map reduceInt (PowerSeries.derivative ℤ A)) = _
  rw [← map_pow, ← map_mul, coeff_map, normalized_diagonal A hA d]
  simp only [map_mul, map_pow, map_natCast]
  split_ifs with h
  · subst d
    decide
  · rw [factorial_even_cast (n := d + 1) (by omega),
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]

private theorem F_power_candidate {k : ℕ} (hk : 0 < k) (he : 2 ∣ k) :
    coeff k (F ^ ((k + 1) ^ 2)) = 0 := by
  rw [show (k + 1) ^ 2 = 1 + k * (k + 2) by ring]
  exact F_even_diagonal hk he (by omega)

private theorem F_normalized_candidate (d : ℕ) (he : 2 ∣ d) :
    coeff d (F ^ ((d + 2) ^ 2 - 1) * PowerSeries.derivative K F) =
      if d = 0 then 1 else 0 := by
  have hexp : (d + 2) ^ 2 - 1 = (1 + d * (d + 4)) + 2 := by
    have h : (d + 2) ^ 2 = d * (d + 4) + 4 := by ring
    omega
  rw [F_derivative, hexp, pow_add, mul_assoc, ← mul_pow, inverse_identity, one_pow, mul_one]
  split_ifs with h
  · subst d
    simp [coeff_zero_eq_constantCoeff, F_constant]
  · exact F_even_diagonal (by omega) he (by omega)

private theorem coeff_power_prefix (G H : PowerSeries K) (i e : ℕ)
    (h : ∀ j ≤ i, coeff j G = coeff j H) :
    coeff i (G ^ e) = coeff i (H ^ e) := by
  have ht : trunc (i + 1) G = trunc (i + 1) H := by
    ext j
    by_cases hj : j < i + 1
    · simp [coeff_trunc, hj, h j (by omega)]
    · simp [coeff_trunc, hj]
  have hp : trunc (i + 1) (G ^ e) = trunc (i + 1) (H ^ e) := by
    rw [← trunc_trunc_pow G, ← trunc_trunc_pow H, ht]
  simpa [coeff_trunc] using congrArg (fun P : Polynomial K => P.coeff i) hp

private theorem lowest_coefficient (G H : PowerSeries K) (n : ℕ)
    (h : ∀ j < n, coeff j G = 0) :
    coeff n (G * H) = coeff n G * coeff 0 H := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · intro ⟨i, j⟩ hm hne
    have hij : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
    have hi : i < n := by
      by_contra! hn
      have heq : (i, j) = (n, 0) := Prod.ext (by omega) (by omega)
      exact hne heq
    rw [h i hi, zero_mul]
  · intro hn
    exact False.elim (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)))

private theorem power_difference (G H : PowerSeries K) (d e : ℕ)
    (hg : constantCoeff G = 1) (hh : constantCoeff H = 1)
    (h : ∀ i < d, coeff i G = coeff i H) :
    coeff d (G ^ e - H ^ e) = (e : K) * coeff d (G - H) := by
  have hlow : ∀ i < d, coeff i (G - H) = 0 := by
    intro i hi
    rw [map_sub, h i hi, sub_self]
  induction e with
  | zero => simp
  | succ e ih =>
    have hp : ∀ i < d, coeff i (G ^ e - H ^ e) = 0 := by
      intro i hi
      rw [map_sub, coeff_power_prefix G H i e (fun j hj => h j (by omega)), sub_self]
    rw [show G ^ (e + 1) - H ^ (e + 1) =
      (G ^ e - H ^ e) * G + (G - H) * H ^ e by
        rw [_root_.pow_succ G, _root_.pow_succ H]
        ring,
      map_add, lowest_coefficient _ _ _ hp, lowest_coefficient _ _ _ hlow,
      ih, coeff_zero_eq_constantCoeff, hg, map_pow, hh, one_pow, mul_one, mul_one]
    push_cast
    ring

private theorem derivative_difference (G H : PowerSeries K) (d e : ℕ)
    (hh : constantCoeff H = 1) (h : ∀ i < d + 1, coeff i G = coeff i H) :
    coeff d (G ^ e * PowerSeries.derivative K G - H ^ e * PowerSeries.derivative K H) =
      coeff (d + 1) (G - H) * ((d + 1 : ℕ) : K) := by
  have hpow : ∀ i ≤ d, coeff i (G ^ e - H ^ e) = 0 := by
    intro i hi
    rw [map_sub, coeff_power_prefix G H i e (fun j hj => h j (by omega)), sub_self]
  have hder : ∀ i < d, coeff i (PowerSeries.derivative K G - PowerSeries.derivative K H) = 0 := by
    intro i hi
    rw [map_sub, coeff_derivative, coeff_derivative, h (i + 1) (by omega), sub_self]
  rw [show G ^ e * PowerSeries.derivative K G - H ^ e * PowerSeries.derivative K H =
    (G ^ e - H ^ e) * PowerSeries.derivative K G +
      (PowerSeries.derivative K G - PowerSeries.derivative K H) * H ^ e by ring,
    map_add, lowest_coefficient _ _ _ (fun i hi => hpow i hi.le), hpow d le_rfl,
    zero_mul, zero_add, lowest_coefficient _ _ _ hder, coeff_zero_eq_constantCoeff,
    map_pow, hh, one_pow, mul_one, map_sub, coeff_derivative, coeff_derivative, map_sub, sub_mul]
  push_cast
  rfl

private theorem reduced_eq_pattern (A : PowerSeries ℤ) (hA : IsGF A) (k : ℕ) :
    coeff k (reduced A) = coeff k F := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · subst k
      simp [coeff_zero_eq_constantCoeff, reduced_constant A hA, F_constant]
    · by_cases he : 2 ∣ k
      · have h := power_difference (reduced A) F k ((k + 1) ^ 2)
          (reduced_constant A hA) F_constant ih
        have hx : (((k + 1) ^ 2 : ℕ) : K) = 1 := by
          apply ZMod.natCast_eq_one_iff_odd.mpr
          have ho : Odd (k + 1) := by rw [Nat.odd_iff]; omega
          exact ho.pow
        apply sub_eq_zero.mp
        simpa [map_sub, reduced_even_diagonal A hA (Nat.pos_of_ne_zero hz),
          F_power_candidate (Nat.pos_of_ne_zero hz) he, hx] using h.symm
      · obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
        have h := derivative_difference (reduced A) F d ((d + 2) ^ 2 - 1) F_constant ih
        have hcast : ((d + 1 : ℕ) : K) = 1 := by
          apply ZMod.natCast_eq_one_iff_odd.mpr
          rw [Nat.odd_iff]
          omega
        apply sub_eq_zero.mp
        simpa [map_sub, reduced_normalized A hA d, F_normalized_candidate d (by omega),
          hcast] using h.symm

theorem parity (A : PowerSeries ℤ) (hA : IsGF A) (k : ℕ) (hk : 0 < k) :
    Odd (coeff k A) ↔ ∃ m : ℕ, Fibbinary m ∧ k = 2 * m + 1 := by
  classical
  rw [← ZMod.intCast_eq_one_iff_odd]
  change reduceInt (coeff k A) = 1 ↔ _
  rw [← coeff_map, ← show reduced A = PowerSeries.map reduceInt A by rfl, reduced_eq_pattern A hA]
  by_cases he : 2 ∣ k
  · have hn : ¬ ∃ m : ℕ, Fibbinary m ∧ k = 2 * m + 1 := by
      rintro ⟨m, _, h⟩
      omega
    simp [coeff_F_even hk he, hn]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have h : (∃ j : ℕ, Fibbinary j ∧ 2 * m + 1 = 2 * j + 1) ↔ Fibbinary m := by
      constructor
      · rintro ⟨j, hj, he⟩
        have : j = m := by omega
        simpa [this] using hj
      · exact fun hm => ⟨m, hm, rfl⟩
    rw [h, coeff_F_odd, coeff_B]
    split_ifs <;> simp_all

end FactorialParity

theorem solution : OMA.R_oeis_a263190_R1.H2 :=
  FactorialParity.parity
end ChildH2

namespace ChildH3
/-!
# Positivity and the forward limit for OEIS A263190

Normalize coefficient n by (n!)². The binomial diagonal gives a factorial
convolution whose effective error is small once all earlier normalized
coefficients lie in [0,1]. A finite inversion closes strong induction. The
base through index 205 is checked against the original integer diagonal by
extracting digits of a polynomial power. Dominated convergence gives H3.

The original conjectures appear in Paul D. Hanna's OEIS entry A263190.
The registered parent supplies the inverse-factorial convolution identity.
-/

section

open Finset Filter Topology

namespace OMA.Factorial263190

noncomputable def binomialFactor (n i : ℕ) : ℝ :=
  (((n+1)^2 - 1 - i : ℕ) : ℝ) / ((n-i : ℕ) : ℝ)^2

noncomputable def binomialWeight (n j : ℕ) : ℝ :=
  (∏ i ∈ range j, binomialFactor n i) / ((j+1).factorial : ℝ)

theorem binomialFactor_nonneg (n i : ℕ) : 0 ≤ binomialFactor n i := by
  unfold binomialFactor
  positivity

theorem binomialWeight_nonneg (n j : ℕ) : 0 ≤ binomialWeight n j := by
  exact div_nonneg (prod_nonneg fun i _ => binomialFactor_nonneg n i) (by positivity)

theorem binomialWeight_normalize {n j : ℕ} (hj : j ≤ n) :
    binomialWeight n j / ((n-j).factorial : ℝ)^2 =
      ((((n+1)^2).choose (j+1) : ℕ) : ℝ) / (((n+1).factorial : ℝ)^2) := by
  let q := (n+1)^2
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by dsimp [q]; nlinarith)
  have hc : q * (q-1).descFactorial j = (j+1).factorial * q.choose (j+1) := by
    calc
      _ = ((q-1)+1).descFactorial (j+1) := by rw [Nat.succ_descFactorial_succ, hq1]
      _ = _ := by rw [hq1, Nat.descFactorial_eq_factorial_mul_choose]
  have hd := Nat.factorial_mul_descFactorial hj
  have hcn : (q : ℝ) * ((q-1).descFactorial j : ℝ) =
      ((j+1).factorial : ℝ) * (q.choose (j+1) : ℝ) := by exact_mod_cast hc
  have hdn : ((n-j).factorial : ℝ) * (n.descFactorial j : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast hd
  have hprod (a : ℕ) : (∏ i ∈ range j, ((a-i : ℕ) : ℝ)) = (a.descFactorial j : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hpos : (0 : ℝ) < (n.descFactorial j : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hj
  change ((∏ i ∈ range j, (((q-1-i : ℕ) : ℝ) / ((n-i : ℕ) : ℝ)^2)) / _) / _ = _
  rw [prod_div_distrib, prod_pow, hprod, hprod, Nat.factorial_succ n, Nat.cast_mul,
      ← hdn]
  change _ = (q.choose (j+1) : ℝ) / (((n+1 : ℕ) : ℝ) * _) ^ 2
  have hq : (q : ℝ) = ((n+1 : ℕ) : ℝ)^2 := by simp [q]
  rw [hq] at hcn
  field_simp
  nlinarith [hcn]

theorem binomialFactor_limit (i : ℕ) :
    Tendsto (fun n => binomialFactor n i) atTop (𝓝 1) := by
  have hr : Tendsto (fun n : ℕ => (1 : ℝ) / ((n-i : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_sub_atTop_nat i)
  have hlim := ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := 2*((i:ℝ)+1))).mul hr)).add
    ((tendsto_const_nhds (x := ((i:ℝ)+1)^2-1-(i:ℝ))).mul (hr.pow 2))
  apply (show Tendsto _ atTop (𝓝 (1:ℝ)) from by simpa using hlim).congr'
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  have hin : i < n := by omega
  have hs : 1 ≤ (n+1)^2 := by nlinarith
  have hiq : i ≤ (n+1)^2 - 1 := by
    have ht : i+1 ≤ (n+1)^2 := by nlinarith
    omega
  have hden : (n:ℝ)-(i:ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hin))
  simp only [binomialFactor, Nat.cast_sub hiq, Nat.cast_sub hs, Nat.cast_sub hin.le,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem binomialWeight_limit (j : ℕ) :
    Tendsto (fun n => binomialWeight n j) atTop (𝓝 (1 / ((j+1).factorial : ℝ))) := by
  have hp : Tendsto (fun n => ∏ i ∈ range j, binomialFactor n i) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (range j) (fun i _ => binomialFactor_limit i)
  exact hp.div_const _

theorem binomialWeight_le {n j : ℕ} (hj : j ≤ n) :
    binomialWeight n j ≤ (16:ℝ)^j / ((j+1).factorial : ℝ) := by
  have hratio (i : ℕ) (hi : i ∈ range j) :
      binomialFactor n i ≤ (((j:ℝ)+1) / ((j-i : ℕ) : ℝ))^2 := by
    have hij : i < j := mem_range.mp hi
    have hin := lt_of_lt_of_le hij hj
    have hn : 0 < ((n-i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hin
    have hji : 0 < ((j-i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hij
    have hnum : (((n+1)^2-1-i : ℕ) : ℝ) ≤ ((n:ℝ)+1)^2 := by
      have h : (n+1)^2-1-i ≤ (n+1)^2 := by omega
      exact_mod_cast h
    have hfrac : ((n:ℝ)+1) / ((n-i : ℕ) : ℝ) ≤ ((j:ℝ)+1) / ((j-i : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hn hji, Nat.cast_sub hij.le, Nat.cast_sub hin.le]
      have pos : 0 ≤ ((n:ℝ)-(j:ℝ))*((i:ℝ)+1) := by
        exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj)) (by positivity)
      nlinarith
    calc
      binomialFactor n i ≤ ((n:ℝ)+1)^2 / ((n-i : ℕ) : ℝ)^2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = (((n:ℝ)+1) / ((n-i : ℕ) : ℝ))^2 := (div_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hfrac _
  have hprod : (∏ i ∈ range j, binomialFactor n i) ≤
      (((j:ℝ)+1)^j / (j.factorial : ℝ))^2 := by
    calc
      _ ≤ ∏ i ∈ range j, (((j:ℝ)+1) / ((j-i : ℕ) : ℝ))^2 :=
        prod_le_prod (fun i _ => binomialFactor_nonneg n i) hratio
      _ = _ := by
        rw [prod_pow, prod_div_distrib, prod_const, card_range]
        rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hnat : (j+1)^j ≤ j.factorial * 2^(j+j) := by
    calc
      _ = ∏ _i ∈ range j, (j+1) := by simp
      _ ≤ ∏ i ∈ range j, (j+1+i) := prod_le_prod' (fun _ _ => by omega)
      _ = j.factorial * (j+j).choose j := by
        rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
  have hfour : ((j:ℝ)+1)^j / (j.factorial : ℝ) ≤ 4^j := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hreal : ((j:ℝ)+1)^j ≤ (j.factorial : ℝ)*(2:ℝ)^(j+j) := by exact_mod_cast hnat
    simpa only [pow_add, ← mul_pow, mul_comm (j.factorial : ℝ), show (2:ℝ)*2=4 by norm_num] using hreal
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ _ := hprod
    _ ≤ ((4:ℝ)^j)^2 := pow_le_pow_left₀ (by positivity) hfour _
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

end OMA.Factorial263190

end

section

open Finset PowerSeries
open scoped PowerSeries

namespace OMA.Factorial263190

theorem coefficient_one_add_X_mul_pow (U : PowerSeries ℝ) (n q : ℕ) (hn : 0 < n) (hnq : n ≤ q) :
    coeff n ((1 + X * U)^q) = ∑ j ∈ range n,
      (q.choose (j+1) : ℝ) * coeff (n-(j+1)) (U^(j+1)) := by
  rw [add_comm (1 : PowerSeries ℝ), add_pow, map_sum]
  have term (j : ℕ) : coeff n ((X * U)^j * 1^(q-j) * (q.choose j : PowerSeries ℝ)) =
      if j ≤ n then (q.choose j : ℝ) * coeff (n-j) (U^j) else 0 := by
    rw [one_pow, mul_one, mul_pow]
    rw [← map_natCast (C : ℝ →+* PowerSeries ℝ) (q.choose j), coeff_mul_C, coeff_X_pow_mul']
    split_ifs <;> ring
  simp_rw [term]
  rw [← sum_subset (range_mono (Nat.succ_le_succ hnq)) (fun j hj hbad => by
    have hnj : ¬ j ≤ n := by simpa using hbad
    simp [hnj])]
  rw [sum_range_succ']
  simp only [tsub_zero, pow_zero, Nat.zero_le, if_true, Nat.choose_zero_right, Nat.cast_one,
    one_mul, coeff_one, if_neg hn.ne', add_zero]
  apply sum_congr rfl
  intro j hj
  simp [show j+1 ≤ n by simpa using hj]

theorem real_diagonal_summands (P : PowerSeries ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → coeff (n-1) (P^(n^2)) = (n.factorial : ℝ)^2) :
    let U := PowerSeries.mk (fun d => coeff (d+1) P)
    coeff 0 P = 1 ∧ coeff 0 U = 1 ∧
    ∀ n : ℕ, 0 < n → ((n+1).factorial : ℝ)^2 = ∑ j ∈ range n,
      (((n+1)^2).choose (j+1) : ℝ) * coeff (n-(j+1)) (U^(j+1)) := by
  dsimp only
  let U := PowerSeries.mk (fun d => coeff (d+1) P)
  have h0 : coeff 0 P = 1 := by simpa using h 1 (by decide)
  have hp : P = 1 + X * U := by
    have hc : constantCoeff P = 1 := (coeff_zero_eq_constantCoeff_apply P).symm.trans h0
    simpa only [U, hc, map_one, add_comm] using P.eq_X_mul_shift_add_const
  have hd (n : ℕ) (hn : 0 < n) : ((n+1).factorial : ℝ)^2 = ∑ j ∈ range n,
      (((n+1)^2).choose (j+1) : ℝ) * coeff (n-(j+1)) (U^(j+1)) := by
    calc
      _ = coeff n (P^((n+1)^2)) := by simpa using (h (n+1) (by omega)).symm
      _ = _ := by
        nth_rewrite 1 [hp]
        apply coefficient_one_add_X_mul_pow _ _ _ hn
        nlinarith
  have h1 := hd 1 (by decide)
  norm_num [Nat.choose, Nat.factorial] at h1
  exact ⟨h0, (coeff_zero_eq_constantCoeff_apply U).trans h1, hd⟩

end OMA.Factorial263190

end

section

namespace OMA.Factorial263190

open Finset PowerSeries Filter Topology


private theorem factorial_interior (a b : ℕ) :
    (a+2).factorial * (b+2).factorial ≤ 2 * (a+b+2).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+2 = (a+2)+1 by omega, Nat.factorial_succ (a+2),
      show a+1+b+2 = (a+b+2)+1 by omega, Nat.factorial_succ (a+b+2)]
    calc
      _ = (a+3) * ((a+2).factorial * (b+2).factorial) := by ac_rfl
      _ ≤ (a+b+3) * (2 * (a+b+2).factorial) := Nat.mul_le_mul (by omega) ih
      _ = _ := by ac_rfl

private theorem interior_weight {d i : ℕ} (hi : i ∈ range d) :
    ((Nat.factorial ((i+1) + 1) : ℝ) ^ 2) * ((Nat.factorial ((d-i) + 1) : ℝ) ^ 2) ≤ 4 * ((Nat.factorial ((d+1) + 1) : ℝ) ^ 2) / ((d:ℝ)+2)^2 := by
  have hi' := mem_range.mp hi
  have h₁ := factorial_interior i (d-i-1)
  rw [show d-i-1+2=d-i+1 by omega, show i+(d-i-1)+2=d+1 by omega] at h₁
  have h₂ : ((i+2).factorial:ℝ) * ((d-i+1).factorial:ℝ) ≤ 2*((d+1).factorial:ℝ) := by
    exact_mod_cast h₁
  have heq : ((Nat.factorial ((d+1) + 1) : ℝ) ^ 2) = ((d:ℝ)+2)^2 * ((Nat.factorial ((d) + 1) : ℝ) ^ 2) := by
    simp only [Nat.factorial_succ (d+1), Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
    ring
  calc
    _ = (((i+2).factorial:ℝ) * ((d-i+1).factorial:ℝ))^2 := by ring
    _ ≤ (2*((d+1).factorial:ℝ))^2 := pow_le_pow_left₀ (by positivity) h₂ 2
    _ = _ := by rw [heq]; field_simp; ring

private theorem split_coeff_mul (S U : PowerSeries ℝ) (d : ℕ) :
    coeff (d+1) (S*U) = coeff (d+1) S * coeff 0 U + coeff 0 S * coeff (d+1) U +
      ∑ i ∈ range d, coeff (i+1) S * coeff (d-i) U := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, Nat.add_sub_add_right]
  ring

private theorem interior_sum {S U : PowerSeries ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ i, 0 ≤ coeff i S ∧ coeff i S ≤ C * ((Nat.factorial ((i) + 1) : ℝ) ^ 2))
    (hu : ∀ i, 0 ≤ coeff i U ∧ coeff i U ≤ ((Nat.factorial ((i) + 1) : ℝ) ^ 2)) (d : ℕ) :
    let z := ∑ i ∈ range d, coeff (i+1) S * coeff (d-i) U
    0 ≤ z ∧ z ≤ C * ((d:ℝ)*4 / ((d:ℝ)+2)^2) * ((Nat.factorial ((d+1) + 1) : ℝ) ^ 2) := by
  dsimp only
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (hs _).1 (hu _).1
  · calc
      _ ≤ ∑ _i ∈ range d, C*(4 * ((Nat.factorial ((d+1) + 1) : ℝ) ^ 2) / ((d:ℝ)+2)^2) := by
        apply sum_le_sum
        intro i hi
        calc
          _ ≤ (C * ((Nat.factorial ((i+1) + 1) : ℝ) ^ 2))*((Nat.factorial ((d-i) + 1) : ℝ) ^ 2) := mul_le_mul (hs _).2 (hu _).2 (hu _).1 (by positivity)
          _ = C*(((Nat.factorial ((i+1) + 1) : ℝ) ^ 2)*((Nat.factorial ((d-i) + 1) : ℝ) ^ 2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (interior_weight hi) hC
      _ = _ := by simp; ring

theorem factorial_pow_bounds (U : PowerSeries ℝ) (h0 : coeff 0 U = 1)
    (hpos : ∀ d, 0 ≤ coeff d U) (hle : ∀ d, coeff d U ≤ ((Nat.factorial ((d) + 1) : ℝ) ^ 2))
    (k d : ℕ) : 0 ≤ coeff d (U^(k+1)) ∧ coeff d (U^(k+1)) ≤ (3:ℝ)^k * ((Nat.factorial ((d) + 1) : ℝ) ^ 2) := by
  induction k generalizing d with
  | zero => simpa using And.intro (hpos d) (hle d)
  | succ k ih =>
    have hzero (t : ℕ) : coeff 0 (U^t) = 1 := by
      rw [coeff_zero_eq_constantCoeff] at h0 ⊢
      simp [h0]
    cases d with
    | zero => rw [hzero]; simp [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)]
    | succ d =>
      rw [pow_succ U (k+1), split_coeff_mul, h0, hzero, mul_one, one_mul]
      have hI := interior_sum (S:=U^(k+1)) (U:=U) (C:=(3:ℝ)^k) (by positivity)
        ih (fun i => ⟨hpos i, hle i⟩) d
      have hlo : 0 ≤ coeff (d+1) (U^(k+1)) + coeff (d+1) U := add_nonneg (ih _).1 (hpos _)
      refine ⟨add_nonneg hlo hI.1, ?_⟩
      have hf : (d:ℝ)*4 / ((d:ℝ)+2)^2 ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [sq_nonneg (d:ℝ)]
      have hI' := hI.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity))
      have h1 : 1 ≤ (3:ℝ)^k := one_le_pow₀ (by norm_num)
      have hU := (hle (d+1)).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (show 0 ≤ ((Nat.factorial ((d+1) + 1) : ℝ) ^ 2) by positivity))
      rw [pow_succ (3:ℝ) k]
      linarith [(ih (d+1)).2]

theorem factorial_pow_error (U : PowerSeries ℝ) (h0 : coeff 0 U = 1)
    (hpos : ∀ d, 0 ≤ coeff d U) (hle : ∀ d, coeff d U ≤ ((Nat.factorial ((d) + 1) : ℝ) ^ 2))
    (k d : ℕ) (hd : 0 < d) :
    0 ≤ coeff d (U^(k+1)) - ((k:ℝ)+1)*coeff d U ∧
      (coeff d (U^(k+1)) - ((k:ℝ)+1)*coeff d U) / ((Nat.factorial ((d) + 1) : ℝ) ^ 2) ≤ 2*((3:ℝ)^k-1)/((d:ℝ)+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hw : 0 < ((Nat.factorial ((d+1) + 1) : ℝ) ^ 2) := by positivity
  have hd' : 0 < (d:ℝ)+2 := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have hzero : coeff 0 (U^(k+1)) = 1 := by
      rw [coeff_zero_eq_constantCoeff] at h0 ⊢
      simp [h0]
    rw [pow_succ U (k+1), split_coeff_mul, h0, hzero, mul_one, one_mul]
    have hI := interior_sum (S:=U^(k+1)) (U:=U) (C:=(3:ℝ)^k) (by positivity)
      (factorial_pow_bounds U h0 hpos hle k) (fun i => ⟨hpos i, hle i⟩) d
    norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] at ih ⊢
    have hm : (d:ℝ)*4 / ((d:ℝ)+2)^2 ≤ 4/((d:ℝ)+2) := by
      rw [div_le_div_iff₀ (by positivity) hd']
      nlinarith [show 0 ≤ (d:ℝ) by positivity]
    have hI' := hI.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hw.le)
    constructor
    · linarith [ih.1, hI.1]
    · apply (div_le_iff₀ hw).mpr
      have hprev := (div_le_iff₀ hw).mp ih.2
      rw [show (d:ℝ)+1+1 = d+2 by ring] at hprev ⊢
      rw [pow_succ (3:ℝ) k]
      calc
        _ = (coeff (d+1) (U^(k+1)) - ((k:ℝ)+1)*coeff (d+1) U) +
          ∑ i ∈ range d, coeff (i+1) (U^(k+1)) * coeff (d-i) U := by
            change _ + _ + _ - _ * coeff (d+1) U = _
            ring
        _ ≤ _ := add_le_add hprev hI'
        _ = _ := by ring

theorem factorial_pow_asymptotic (U : PowerSeries ℝ) (h0 : coeff 0 U = 1)
    (hpos : ∀ d, 0 ≤ coeff d U) (hle : ∀ d, coeff d U ≤ ((Nat.factorial ((d) + 1) : ℝ) ^ 2)) (k : ℕ) :
    Tendsto (fun d => (coeff d (U^(k+1)) - ((k:ℝ)+1)*coeff d U)/((Nat.factorial ((d) + 1) : ℝ) ^ 2)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun d : ℕ => 2*((3:ℝ)^k-1)/((d:ℝ)+1))
  · simpa only [mul_zero, mul_one_div] using
      (tendsto_const_nhds (x:=2*((3:ℝ)^k-1))).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact div_nonneg (factorial_pow_error U h0 hpos hle k d hd).1 (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact (factorial_pow_error U h0 hpos hle k d hd).2

private theorem bounded_prefix (U : PowerSeries ℝ) (h0 : coeff 0 U = 1) (d : ℕ)
    (hpos : ∀ i ≤ d, 0 ≤ coeff i U) (hle : ∀ i ≤ d, coeff i U ≤ ((Nat.factorial ((i) + 1) : ℝ) ^ 2)) :
    ∃ V : PowerSeries ℝ, coeff 0 V = 1 ∧ (∀ i, 0 ≤ coeff i V) ∧ (∀ i, coeff i V ≤ ((Nat.factorial ((i) + 1) : ℝ) ^ 2)) ∧
      coeff d V = coeff d U ∧ ∀ k, coeff d (V^k) = coeff d (U^k) := by
  let V : PowerSeries ℝ := PowerSeries.mk fun i => if i ≤ d then coeff i U else 0
  have same : ∀ i ≤ d, coeff i V = coeff i U := by
    intro i hi
    simp [V, hi]
  refine ⟨V, (same 0 (by omega)).trans h0, ?_, ?_, same d le_rfl, ?_⟩
  · intro i
    by_cases hi : i ≤ d
    · simpa only [same _ hi] using hpos i hi
    · simp [V,hi]
  · intro i
    by_cases hi : i ≤ d
    · simpa only [same _ hi] using hle i hi
    · simp [V,hi]
  · have agree (k m : ℕ) (hm : m ≤ d) : coeff m (V^k) = coeff m (U^k) := by
      induction k generalizing m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
        apply sum_congr rfl
        intro p hp
        have he : p.1 + p.2 = m := mem_antidiagonal.mp hp
        rw [ih p.1 (by omega), same p.2 (by omega)]
    exact fun k => agree k d le_rfl

theorem factorial_pow_bounds_upto (U : PowerSeries ℝ) (h0 : coeff 0 U = 1) (k d : ℕ)
    (hpos : ∀ i ≤ d, 0 ≤ coeff i U) (hle : ∀ i ≤ d, coeff i U ≤ ((Nat.factorial ((i) + 1) : ℝ) ^ 2)) :
    0 ≤ coeff d (U^(k+1)) ∧ coeff d (U^(k+1)) ≤ (3:ℝ)^k * ((Nat.factorial ((d) + 1) : ℝ) ^ 2) := by
  obtain ⟨V,hV0,hVp,hVm,_,same⟩ := bounded_prefix U h0 d hpos hle
  simpa only [same] using factorial_pow_bounds V hV0 hVp hVm k d

theorem factorial_pow_error_upto (U : PowerSeries ℝ) (h0 : coeff 0 U = 1) (k d : ℕ) (hd : 0 < d)
    (hpos : ∀ i ≤ d, 0 ≤ coeff i U) (hle : ∀ i ≤ d, coeff i U ≤ ((Nat.factorial ((i) + 1) : ℝ) ^ 2)) :
    0 ≤ coeff d (U^(k+1)) - ((k:ℝ)+1)*coeff d U ∧
      (coeff d (U^(k+1)) - ((k:ℝ)+1)*coeff d U) / ((Nat.factorial ((d) + 1) : ℝ) ^ 2) ≤ 2*((3:ℝ)^k-1)/((d:ℝ)+1) := by
  obtain ⟨V,hV0,hVp,hVm,eq,same⟩ := bounded_prefix U h0 d hpos hle
  simpa only [same,eq] using factorial_pow_error V hV0 hVp hVm k d hd

end OMA.Factorial263190

end

section

open Filter Topology Finset PowerSeries

namespace OMA.Factorial263190

theorem factorial_convolution_transfer (b : ℕ → ℝ) (w c : ℕ → ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n ∧ b n ≤ 1)
    (hsum : ∀ n, 0 < n → (∑ k ∈ range n, w n k * c n k) = 1)
    (hw : ∀ n k, k < n → 0 ≤ w n k ∧ w n k ≤ 16^k / ((k+1).factorial : ℝ))
    (hc : ∀ n k, k < n → 0 ≤ c n k ∧ c n k ≤ 3^k)
    (hwlim : ∀ k, Tendsto (fun n => w n k) atTop (𝓝 (1/((k+1).factorial : ℝ))))
    (hclim : ∀ k, Tendsto (fun n => c n k - ((k:ℝ)+1)*b (n-k)) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ range (n+1), b (n-k)/(k.factorial : ℝ)) atTop (𝓝 1) := by
  classical
  let V (n k : ℕ) : ℝ := if k ≤ n then b (n-k)/(k.factorial : ℝ) else 0
  let T (n k : ℕ) : ℝ := if k < n then w n k*c n k else 0
  let D (n k : ℕ) : ℝ := T n k - V n k
  have termlimit (k : ℕ) : Tendsto (fun n => D n k) atTop (𝓝 0) := by
    have hfac : ((k:ℝ)+1) * (1/((k+1).factorial : ℝ)) = 1/(k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    have hdelta : Tendsto (fun n => ((k:ℝ)+1)*w n k - 1/(k.factorial : ℝ)) atTop (𝓝 0) := by
      simpa only [hfac, sub_self] using
        (((tendsto_const_nhds (x := (k:ℝ)+1)).mul (hwlim k)).sub
          (tendsto_const_nhds (x := 1/(k.factorial : ℝ))))
    have hdb : Tendsto (fun n => (((k:ℝ)+1)*w n k - 1/(k.factorial : ℝ))*b (n-k))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at hdelta ⊢
      apply squeeze_zero (fun _ => norm_nonneg _) _ hdelta
      intro n
      rw [norm_mul, Real.norm_eq_abs (b _), abs_of_nonneg (hb _).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _).2
    have htotal := ((hwlim k).mul (hclim k)).add hdb
    have hz : (1 / ((k+1).factorial : ℝ))*0+0=0 := by ring
    rw [hz] at htotal
    apply htotal.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    dsimp only [D, T, V]
    rw [if_pos hn, if_pos hn.le]
    ring
  let bound (k : ℕ) : ℝ := 48^k/(k.factorial : ℝ) + 1/(k.factorial : ℝ)
  have bound_sum : Summable bound := by
    simpa [bound] using (Real.summable_pow_div_factorial 48).add (Real.summable_pow_div_factorial 1)
  have hbound (n k : ℕ) : ‖D n k‖ ≤ bound k := by
    have hT : ‖T n k‖ ≤ (48:ℝ)^k/(k.factorial : ℝ) := by
      by_cases h : k < n
      · simp only [T, if_pos h, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw n k h).1 (hc n k h).1)]
        calc
          _ ≤ ((16:ℝ)^k / ((k+1).factorial : ℝ))*3^k :=
            mul_le_mul (hw n k h).2 (hc n k h).2 (hc n k h).1 (by positivity)
          _ = (48:ℝ)^k / ((k+1).factorial : ℝ) := by
            rw [div_mul_eq_mul_div, ← mul_pow]
            norm_num
          _ ≤ _ := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      · simp [T, h] <;> positivity
    have hV : ‖V n k‖ ≤ 1/(k.factorial : ℝ) := by
      by_cases h : k ≤ n
      · simp only [V, if_pos h, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hb (n-k)).1 (by positivity : 0 ≤ (k.factorial:ℝ)))]
        exact div_le_div_of_nonneg_right (hb _).2 (by positivity)
      · simp [V, h] <;> positivity
    exact (norm_sub_le _ _).trans (add_le_add hT hV)
  have hlim : Tendsto (fun n => ∑' k, D n k) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0:ℝ))
      bound_sum termlimit (Eventually.of_forall hbound)
  have hsumD (n : ℕ) (hn : 0 < n) : (∑' k, D n k) =
      1 - ∑ k ∈ range (n+1), b (n-k)/(k.factorial : ℝ) := by
    have hout (k : ℕ) (hk : k ∉ range (n+1)) : D n k = 0 := by
      have h : n < k := by simpa using hk
      simp [D, T, V, not_lt.mpr h.le, not_le.mpr h]
    rw [(hasSum_sum_of_ne_finset_zero hout).tsum_eq]
    simp only [D, sum_sub_distrib]
    have hTsum := hsum n hn
    have hTsmall : (∑ k ∈ range n, T n k) = ∑ k ∈ range n, w n k*c n k := by
      apply sum_congr rfl
      intro k hk
      simp [T, mem_range.mp hk]
    rw [sum_range_succ (f := T n), hTsmall, hTsum]
    simp only [T, lt_self_iff_false, if_false, add_zero]
    congr 1
    apply sum_congr rfl
    intro k hk
    simp [V, show k ≤ n by simpa using hk]
  have hfinal := (tendsto_const_nhds (x := (1:ℝ))).sub hlim
  rw [sub_zero] at hfinal
  apply hfinal.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hsumD n hn]
  ring

theorem factorial_exponential_coefficient (b : ℕ → ℝ) (n : ℕ) :
    coeff n ((PowerSeries.mk b) * PowerSeries.exp ℝ) =
      ∑ k ∈ range (n+1), b (n-k)/(k.factorial : ℝ) := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro k _
  simp only [coeff_mk, coeff_exp, map_div₀, map_one, map_natCast]
  ring

end OMA.Factorial263190

end

section

open Filter Topology Finset PowerSeries

namespace OMA.Factorial263190

noncomputable def normalizedCoefficient (P : PowerSeries ℝ) (n : ℕ) : ℝ :=
  coeff n P / (n.factorial : ℝ)^2

noncomputable def shiftedSeries (P : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun d => coeff (d+1) P)

noncomputable def normalizedPower (P : PowerSeries ℝ) (n k : ℕ) : ℝ :=
  coeff (n-(k+1)) ((shiftedSeries P)^(k+1)) /
    ((n-(k+1)+1).factorial : ℝ)^2

theorem normalizedPower_zero {P : PowerSeries ℝ} {n : ℕ} (hn : 0 < n) :
    normalizedPower P n 0 = normalizedCoefficient P n := by
  simp [normalizedPower, normalizedCoefficient, shiftedSeries,
    show n-1+1 = n by omega]

theorem normalized_diagonal (P : PowerSeries ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → coeff (n-1) (P^(n^2)) = (n.factorial : ℝ)^2)
    (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ range n, binomialWeight n k * normalizedPower P n k) = 1 := by
  have hd := (real_diagonal_summands P h).2.2 n hn
  calc
    _ = ∑ k ∈ range n, ((((n+1)^2).choose (k+1) : ℝ) *
        coeff (n-(k+1)) ((shiftedSeries P)^(k+1))) / ((n+1).factorial : ℝ)^2 := by
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [normalizedPower, show n-(k+1)+1=n-k by omega]
      have he := binomialWeight_normalize hk'.le
      calc
        _ = (binomialWeight n k / ((n-k).factorial:ℝ)^2) *
              coeff (n-(k+1)) ((shiftedSeries P)^(k+1)) := by ring
        _ = _ := by rw [he]; ring
    _ = _ := by
      change ((n+1).factorial:ℝ)^2 = ∑ k ∈ range n, (((n+1)^2).choose (k+1):ℝ) *
        coeff (n-(k+1)) ((shiftedSeries P)^(k+1)) at hd
      simp only [div_eq_mul_inv, ← sum_mul, ← hd, mul_inv_cancel₀ (by positivity : ((n+1).factorial:ℝ)^2 ≠ 0)]

theorem earlier_power_bounds (P : PowerSeries ℝ) (hu : coeff 0 (shiftedSeries P) = 1)
    {n : ℕ}
    (hb : ∀ i < n, 0 ≤ normalizedCoefficient P i ∧ normalizedCoefficient P i ≤ 1) :
    (∀ k, 1 ≤ k → k < n →
      0 ≤ normalizedPower P n k ∧ normalizedPower P n k ≤ 3^k) ∧
    (∀ k, 1 ≤ k → k+1 < n →
      0 ≤ normalizedPower P n k - ((k:ℝ)+1)*normalizedCoefficient P (n-k) ∧
      normalizedPower P n k - ((k:ℝ)+1)*normalizedCoefficient P (n-k) ≤
        2*((3:ℝ)^k-1) / ((n-k : ℕ) : ℝ)) := by
  have hU (i : ℕ) (hi : i+1<n) :
      0 ≤ coeff i (shiftedSeries P) ∧ coeff i (shiftedSeries P) ≤ ((i+1).factorial : ℝ)^2 := by
    simp only [shiftedSeries, coeff_mk]
    obtain ⟨hp,hl⟩ := hb (i+1) hi
    have hx : (0:ℝ) < ((i+1).factorial:ℝ)^2 := by positivity
    exact ⟨by simpa using (le_div_iff₀ hx).mp hp, by simpa using (div_le_iff₀ hx).mp hl⟩
  constructor
  · intro k hk hk'
    let d := n-(k+1)
    have hd : d+1<n := by dsimp [d]; omega
    have hh := factorial_pow_bounds_upto (shiftedSeries P) hu k d
      (fun i hi => (hU i (by omega)).1) (fun i hi => (hU i (by omega)).2)
    exact ⟨div_nonneg hh.1 (by positivity), (div_le_iff₀ (by positivity)).mpr hh.2⟩
  · intro k hk hk'
    let d := n-(k+1)
    have hd : d+1<n := by dsimp [d]; omega
    have hdpos : 0 < d := by dsimp [d]; omega
    have hdk : n-k = d+1 := by dsimp [d]; omega
    have hh := factorial_pow_error_upto (shiftedSeries P) hu k d hdpos
      (fun i hi => (hU i (by omega)).1) (fun i hi => (hU i (by omega)).2)
    have he : normalizedPower P n k - ((k:ℝ)+1)*normalizedCoefficient P (n-k) =
        (coeff d ((shiftedSeries P)^(k+1))-((k:ℝ)+1)*coeff d (shiftedSeries P))/((d+1).factorial:ℝ)^2 := by
      unfold normalizedPower normalizedCoefficient
      change coeff d ((shiftedSeries P)^(k+1))/_ - ((k:ℝ)+1)*(coeff (n-k) P/_) = _
      rw [hdk]
      simp only [shiftedSeries, coeff_mk]
      ring
    rw [he, hdk, Nat.cast_succ]
    exact ⟨div_nonneg hh.1 (by positivity), hh.2⟩

theorem diagonal_implies_forward_limit (P : PowerSeries ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → coeff (n-1) (P^(n^2)) = (n.factorial : ℝ)^2)
    (hb : ∀ n, 0 ≤ normalizedCoefficient P n ∧ normalizedCoefficient P n ≤ 1) :
    Tendsto (fun n => coeff n ((PowerSeries.mk (normalizedCoefficient P)) * PowerSeries.exp ℝ))
      atTop (𝓝 1) := by
  simp only [factorial_exponential_coefficient]
  have hU := (real_diagonal_summands P h).2.1
  have hB (d : ℕ) : 0 ≤ coeff d (shiftedSeries P) ∧
      coeff d (shiftedSeries P) ≤ ((d+1).factorial:ℝ)^2 := by
    simp only [shiftedSeries, coeff_mk]
    have hpos : (0:ℝ) < ((d+1).factorial:ℝ)^2 := by positivity
    exact ⟨by simpa using (le_div_iff₀ hpos).mp (hb (d+1)).1,
      by simpa using (div_le_iff₀ hpos).mp (hb (d+1)).2⟩
  apply factorial_convolution_transfer (normalizedCoefficient P) binomialWeight (normalizedPower P)
    hb (normalized_diagonal P h) (fun n k hk => ⟨binomialWeight_nonneg n k, binomialWeight_le hk.le⟩)
  · intro n k _
    have hpow := factorial_pow_bounds (shiftedSeries P) hU (fun i => (hB i).1)
      (fun i => (hB i).2) k (n-(k+1))
    exact ⟨div_nonneg hpow.1 (by positivity), (div_le_iff₀ (by positivity)).mpr hpow.2⟩
  · exact binomialWeight_limit
  · intro k
    have helim := (factorial_pow_asymptotic (shiftedSeries P) hU (fun i => (hB i).1)
      (fun i => (hB i).2) k).comp (tendsto_sub_atTop_nat (k+1))
    apply helim.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    have hdk : n-k = n-(k+1)+1 := by omega
    simp only [Function.comp_apply, normalizedPower, normalizedCoefficient, hdk,
      shiftedSeries, coeff_mk]
    ring

theorem int_to_real_diagonal (A : PowerSeries ℤ)
    (h : ∀ n : ℕ, 1 ≤ n → coeff (n-1) (A^(n^2)) = (n.factorial : ℤ)^2) :
    ∀ n : ℕ, 1 ≤ n →
      coeff (n-1) ((PowerSeries.map (Int.castRingHom ℝ) A)^(n^2)) = (n.factorial : ℝ)^2 := by
  intro n hn
  rw [← map_pow, PowerSeries.coeff_map, h n hn]
  simp

theorem nonnegative_diagonal_forward (P : PowerSeries ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → coeff (n-1) (P^(n^2)) = (n.factorial : ℝ)^2)
    (hpos : ∀ n, 0 ≤ coeff n P) :
    Tendsto (fun n => coeff n ((PowerSeries.mk (normalizedCoefficient P)) * PowerSeries.exp ℝ))
      atTop (𝓝 1) := by
  apply diagonal_implies_forward_limit P h
  have hd := real_diagonal_summands P h
  let U := shiftedSeries P
  have hu (k i : ℕ) : 0 ≤ coeff i (U^k) := by
    induction k generalizing i with
    | zero => rw [pow_zero, coeff_one]; split <;> norm_num
    | succ k ih =>
      rw [pow_succ, coeff_mul]
      apply sum_nonneg
      intro p _
      exact mul_nonneg (ih _) (by simpa [U, shiftedSeries] using hpos (p.2+1))
  intro n
  refine ⟨div_nonneg (hpos n) (by positivity), ?_⟩
  cases n with
  | zero => simp [normalizedCoefficient, hd.1]
  | succ m =>
    let n := m+1
    have hn : 0 < n := Nat.succ_pos _
    have hsingle := single_le_sum (f := fun j : ℕ =>
      (((n+1)^2).choose (j+1):ℝ) * coeff (n-(j+1)) (U^(j+1)))
      (fun j _ => mul_nonneg (by positivity) (hu _ _)) (mem_range.mpr hn)
    have hsum := hd.2.2 n hn
    change ((n+1).factorial:ℝ)^2 = ∑ j ∈ range n,
      (((n+1)^2).choose (j+1):ℝ) * coeff (n-(j+1)) (U^(j+1)) at hsum
    change _ ≤ ∑ j ∈ range n, (((n+1)^2).choose (j+1):ℝ) * coeff (n-(j+1)) (U^(j+1)) at hsingle
    have hs : (((n:ℝ)+1)^2) * coeff n P ≤ (((n:ℝ)+1) * (n.factorial:ℝ))^2 := by
      rw [← hsum] at hsingle
      simpa [U, shiftedSeries, Nat.factorial_succ n, show n-1+1=n by omega] using hsingle
    apply (div_le_iff₀ (by positivity)).mpr
    change coeff n P ≤ 1*(n.factorial:ℝ)^2
    rw [one_mul]
    apply le_of_mul_le_mul_left (a:=((n:ℝ)+1)^2) _ (by positivity)
    simpa only [mul_pow] using hs

end OMA.Factorial263190

end

section

namespace OMA.Factorial263190

open Finset

private theorem factor_formula {i n : ℕ} (hi : i < n) :
    binomialFactor n i = 1 + (2*((i:ℝ)+1))/((n-i:ℕ):ℝ) +
      ((i:ℝ)*((i:ℝ)+1))/((n-i:ℕ):ℝ)^2 := by
  have hs : 1 ≤ (n+1)^2 := by nlinarith
  have hiq : i ≤ (n+1)^2-1 := by
    have h : i+1 ≤ (n+1)^2 := by nlinarith
    omega
  have hden : (n:ℝ)-(i:ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hi))
  simp only [binomialFactor, Nat.cast_sub hiq, Nat.cast_sub hs,
    Nat.cast_sub hi.le, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem binomialFactor_ge_one {i n : ℕ} (hi : i < n) : 1 ≤ binomialFactor n i := by
  rw [factor_formula hi]
  have h₁ : 0 ≤ (2*((i:ℝ)+1))/((n-i:ℕ):ℝ) := by positivity
  have h₂ : 0 ≤ ((i:ℝ)*((i:ℝ)+1))/((n-i:ℕ):ℝ)^2 := by positivity
  linarith

theorem binomialFactor_antitone {i a n : ℕ} (hi : i < a) (ha : a ≤ n) :
    binomialFactor n i ≤ binomialFactor a i := by
  have hpos : 0 < ((a-i:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  have hle : ((a-i:ℕ):ℝ) ≤ ((n-i:ℕ):ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right ha i
  rw [factor_formula (hi.trans_le ha), factor_formula hi]
  gcongr

theorem binomialWeight_antitone {a n k : ℕ} (hk : k ≤ a) (ha : a ≤ n) :
    binomialWeight n k ≤ binomialWeight a k := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply prod_le_prod (fun i _ => binomialFactor_nonneg n i)
  intro i hi
  exact binomialFactor_antitone ((mem_range.mp hi).trans_le hk) ha

theorem comparisonWeight_le {n k : ℕ} (hk : k ≤ n) :
    1/(k.factorial:ℝ) ≤ ((k:ℝ)+1)*binomialWeight n k := by
  have hprod : (1:ℝ) ≤ ∏ i ∈ range k, binomialFactor n i :=
    one_le_prod (fun i hi => binomialFactor_ge_one ((mem_range.mp hi).trans_le hk))
  have hcancel : ((k:ℝ)+1)*binomialWeight n k =
      (∏ i ∈ range k, binomialFactor n i) / (k.factorial:ℝ) := by
    rw [binomialWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [hcancel]
  exact div_le_div_of_nonneg_right hprod (by positivity)

theorem binomialWeight_succ (n k : ℕ) :
    binomialWeight n (k+1) =
      binomialWeight n k * binomialFactor n k / ((k:ℝ)+2) := by
  rw [binomialWeight, binomialWeight, prod_range_succ, Nat.factorial_succ (k+1), Nat.cast_mul]
  push_cast
  field_simp
  ring

noncomputable def shortMajorant (k : ℕ) : ℝ :=
  ((k:ℝ)+1)*binomialWeight 200 k - 1/(k.factorial:ℝ) +
    binomialWeight 200 k * (2*((3:ℝ)^k-1)/((200-k:ℕ):ℝ))

noncomputable def tailMajorant (k : ℕ) : ℝ :=
  (48:ℝ)^k/((k+1).factorial:ℝ) + 1/(k.factorial:ℝ)

private theorem tailMajorant_nonneg (k : ℕ) : 0 ≤ tailMajorant k := by
  unfold tailMajorant
  positivity

private theorem tailMajorant_half {k : ℕ} (hk : 136 ≤ k) :
    2*tailMajorant (k+1) ≤ tailMajorant k := by
  have h1 : (96:ℝ) ≤ ((k:ℝ)+2) := by exact_mod_cast (show 96 ≤ k+2 by omega)
  have h2 : (2:ℝ) ≤ ((k:ℝ)+1) := by exact_mod_cast (show 2 ≤ k+1 by omega)
  have hfa : (0:ℝ) < (k.factorial:ℝ) := by positivity
  have hfb : (0:ℝ) < ((k+1).factorial:ℝ) := by positivity
  have ha : 2*((48:ℝ)^(k+1)/((k+1+1).factorial:ℝ)) ≤ (48:ℝ)^k/((k+1).factorial:ℝ) := by
    rw [Nat.factorial_succ (k+1), Nat.cast_mul, pow_succ, ← mul_div_assoc]
    push_cast
    rw [div_le_div_iff₀ (by positivity) hfb]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (show 0≤(48:ℝ)^k by positivity) hfb.le)]
  have hb : 2*(1/((k+1).factorial:ℝ)) ≤ 1/(k.factorial:ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, ← mul_div_assoc]
    push_cast
    rw [div_le_div_iff₀ (by positivity) hfa]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) hfa.le]
  simpa only [tailMajorant,mul_add] using add_le_add ha hb

theorem tailMajorant_sum_lt (r : ℕ) :
    (∑ j ∈ range r, tailMajorant (136+j)) < 2/1000000 := by
  have bound (s : ℕ) : (∑ j ∈ range s, tailMajorant (136+j)) +
      2*tailMajorant (136+s) ≤ 2*tailMajorant 136 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ]
      have ht := tailMajorant_half (k := 136+s) (by omega)
      rw [show 136+s.succ = (136+s)+1 by omega]
      linarith only [ih,ht]
  have h := bound r
  have small : 2*tailMajorant 136 < 2/1000000 := by
    norm_num [tailMajorant, Nat.factorial]
  linarith only [h, small, tailMajorant_nonneg (136+r)]

end OMA.Factorial263190

end

section

namespace OMA.Factorial263190

def precision : ℕ := 10^100

def roundedWeight (k w : ℕ) : ℕ :=
  w * (40400-k) / ((200-k)^2*(k+2)) + 1

def roundedPositive (k w : ℕ) : ℕ :=
  (k+1)*w + (w * (2*(3^k-1)) / (200-k) + 1)

def certificate : ℕ → ℕ × ℕ
  | 0 => (precision,0)
  | k+1 =>
    match certificate k with
    | (w,s) =>
      let v := roundedWeight k w
      (v, s + (roundedPositive (k+1) v - precision/(k+1).factorial))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem certificate_lt : (certificate 135).2 * 1000000 < 91812*precision := by
  decide +kernel

end OMA.Factorial263190

end

section

namespace OMA.Factorial263190

open Finset

private theorem round_upper (a b : ℕ) (hb : 0 < b) :
    (a:ℝ)/(b:ℝ) ≤ ((a/b+1:ℕ):ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast (show a ≤ (a/b+1)*b by
    simpa only [Nat.mul_comm b] using (Nat.lt_mul_div_succ a hb).le)

private theorem round_lower (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/(b:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Nat.div_mul_le_self a b

private theorem cast_diff_le (a b : ℕ) : (a:ℝ)-(b:ℝ) ≤ ((a-b:ℕ):ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega : a≤b), Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast (show a≤b by omega))

private theorem certificate_succ (k : ℕ) :
    certificate (k+1) =
      (roundedWeight k (certificate k).1, (certificate k).2 +
        (roundedPositive (k+1) (roundedWeight k (certificate k).1) -
          precision/(k+1).factorial)) := by
  rw [certificate]

private theorem weight_rounded {k : ℕ} (hk : k ≤ 135) :
    binomialWeight 200 k * (precision:ℝ) ≤ ((certificate k).1:ℝ) := by
  induction k with
  | zero => simp [certificate,binomialWeight]
  | succ k ih =>
    have hw := ih (by omega)
    have hden : 0 < (200-k)^2*(k+2) := by
      have h : 0 < 200-k := by omega
      positivity
    have hn : (0:ℝ) ≤ ((40400-k:ℕ):ℝ) := by positivity
    have hdenR : 0 < ((200-k:ℕ):ℝ) := by exact_mod_cast (show 0<200-k by omega)
    let w := (certificate k).1
    rw [certificate_succ]
    change binomialWeight 200 (k+1) * (precision:ℝ) ≤ (roundedWeight k w:ℝ)
    calc
      _ = ((binomialWeight 200 k * (precision:ℝ)) * ((40400-k:ℕ):ℝ)) /
          (((200-k:ℕ):ℝ)^2*((k:ℝ)+2)) := by
        rw [binomialWeight_succ,binomialFactor]
        change binomialWeight 200 k * (((40400-k:ℕ):ℝ)/((200-k:ℕ):ℝ)^2) / _ * _ = _
        field_simp
      _ ≤ ((w:ℝ) * ((40400-k:ℕ):ℝ)) / (((200-k:ℕ):ℝ)^2*((k:ℝ)+2)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hn) (by positivity)
      _ ≤ _ := by
        unfold roundedWeight
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using
          round_upper (w*(40400-k)) ((200-k)^2*(k+2)) hden

private theorem short_rounded {k : ℕ} (hk : k ≤ 135) :
    shortMajorant k * (precision:ℝ) ≤
      ((roundedPositive k (certificate k).1 - precision/k.factorial:ℕ):ℝ) := by
  let w := (certificate k).1
  have hw : binomialWeight 200 k * (precision:ℝ) ≤ (w:ℝ) := weight_rounded hk
  have hp : 1 ≤ (3:ℕ)^k := Nat.one_le_pow k 3 (by decide)
  have hp' : 0 ≤ (2:ℝ)*((3:ℝ)^k-1) := by
    have h : (1:ℝ) ≤ 3^k := by exact_mod_cast hp
    linarith
  have hd : 0 < 200-k := by omega
  have hu := round_upper (w*(2*(3^k-1))) (200-k) hd
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp,
    Nat.cast_pow, Nat.cast_one] at hu
  have hl := round_lower precision k.factorial (Nat.factorial_pos k)
  have hprod := mul_le_mul_of_nonneg_left hw (show 0 ≤ (k:ℝ)+1 by positivity)
  have hquot := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hp')
      (show (0:ℝ) ≤ ((200-k:ℕ):ℝ) by positivity)
  calc
    _ = ((k:ℝ)+1) * (binomialWeight 200 k*(precision:ℝ)) +
        (binomialWeight 200 k*(precision:ℝ))*(2*((3:ℝ)^k-1))/((200-k:ℕ):ℝ) -
        (precision:ℝ)/(k.factorial:ℝ) := by unfold shortMajorant; ring
    _ ≤ (roundedPositive k w:ℝ) - ((precision/k.factorial:ℕ):ℝ) := by
      simp only [roundedPositive,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      exact sub_le_sub (add_le_add hprod (hquot.trans hu)) hl
    _ ≤ _ := cast_diff_le .. 

private theorem certificate_sum {t : ℕ} (ht : t ≤ 135) :
    (∑ i ∈ range t, shortMajorant (i+1)) * (precision:ℝ) ≤ ((certificate t).2:ℝ) := by
  induction t with
  | zero => simp [certificate]
  | succ t ih =>
    have hs := short_rounded ht
    rw [certificate_succ] at hs
    rw [certificate_succ, sum_range_succ, add_mul]
    simp only [Nat.cast_add]
    exact add_le_add (ih (by omega)) hs

theorem shortMajorant_sum_lt : (∑ i ∈ range 135, shortMajorant (i+1)) < 91812/1000000 := by
  have hs := certificate_sum (t := 135) le_rfl
  have h : ((certificate 135).2:ℝ) * 1000000 < 91812*(precision:ℝ) := by
    exact_mod_cast certificate_lt
  have hp : (0:ℝ) < (precision:ℝ) := by norm_num [precision]
  apply (lt_div_iff₀ (by norm_num : (0:ℝ)<1000000)).2
  apply (mul_lt_mul_iff_left₀ hp).mp
  nlinarith only [h, mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 1000000)]

end OMA.Factorial263190

namespace OMA.Factorial263190

open Finset

theorem effective_factorial_error {n : ℕ} (hn : 200 ≤ n) (b c : ℕ → ℝ)
    (hb : ∀ i < n, 0 ≤ b i ∧ b i ≤ 1)
    (hc0 : c 0 = b n)
    (diag : ∑ k ∈ range n, binomialWeight n k * c k = 1)
    (hc : ∀ k, 1 ≤ k → k < n → 0 ≤ c k ∧ c k ≤ (3:ℝ)^k)
    (herr : ∀ k, 1 ≤ k → k ≤ 135 →
      0 ≤ c k - ((k:ℝ)+1)*b (n-k) ∧
      c k - ((k:ℝ)+1)*b (n-k) ≤ 2*((3:ℝ)^k-1)/((n-k:ℕ):ℝ)) :
    |(∑ k ∈ range (n+1), b (n-k) / (k.factorial:ℝ)) - 1| < 1/10 := by
  let ideal (k : ℕ) := b (n-k)/(k.factorial:ℝ)
  let actual (k : ℕ) := if k<n then binomialWeight n k*c k else 0
  let δ (k : ℕ) := ideal k - actual k
  have actual_sum : (∑ k ∈ range (n+1), actual k) = 1 := by
    rw [sum_range_succ]
    simp only [actual, lt_irrefl, if_false, add_zero]
    refine Eq.trans (sum_congr rfl ?_) diag
    intro k hk
    exact if_pos (mem_range.mp hk)
  have zero : δ 0 = 0 := by
    simp [δ, ideal, actual, show 0<n by omega, hc0, binomialWeight]
  have habs : |(∑ k ∈ range (n+1), ideal k)-1| ≤
      ∑ i ∈ range n, |δ (i+1)| := by
    calc
      _ = |∑ k ∈ range (n+1), δ k| := by
        rw [← actual_sum, ← sum_sub_distrib]
      _ ≤ ∑ k ∈ range (n+1), |δ k| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by rw [sum_range_succ', zero, abs_zero, add_zero]
  have short {k : ℕ} (hk : 1 ≤ k) (hK : k ≤ 135) : |δ k| ≤ shortMajorant k := by
    have hkn : k<n := by omega
    have hB := hb (n-k) (by omega)
    have hW := binomialWeight_antitone (k := k) (by omega : k≤200) hn
    have hW0 := binomialWeight_nonneg n k
    have hW200 := binomialWeight_nonneg 200 k
    have hΔ := herr k hk hK
    have hnum : 0 ≤ 2*((3:ℝ)^k-1) := by
      have h := one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n := k)
      linarith
    have hden : ((200-k:ℕ):ℝ) ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_le_sub_right hn k
    have hpos : 0 < ((200-k:ℕ):ℝ) := by exact_mod_cast (show 0 < 200-k by omega)
    have hΔ' := hΔ.2.trans (div_le_div_of_nonneg_left hnum hpos hden)
    let gap := ((k:ℝ)+1)*binomialWeight n k - 1/(k.factorial:ℝ)
    let err := c k - ((k:ℝ)+1)*b (n-k)
    have hgap : 0 ≤ gap := sub_nonneg.mpr (comparisonWeight_le hkn.le)
    have hid : binomialWeight n k*c k-ideal k =
        gap*b (n-k) + binomialWeight n k*err := by
      dsimp only [gap,err,ideal]
      ring
    have hLo : 0 ≤ binomialWeight n k*c k-ideal k := by
      rw [hid]
      exact add_nonneg (mul_nonneg hgap hB.1) (mul_nonneg hW0 hΔ.1)
    have h1 : gap*b (n-k) ≤ ((k:ℝ)+1)*binomialWeight 200 k - 1/(k.factorial:ℝ) := by
      calc
        _ ≤ gap*1 := mul_le_mul_of_nonneg_left hB.2 hgap
        _ ≤ _ := by
          rw [mul_one]
          exact sub_le_sub_right (mul_le_mul_of_nonneg_left hW (by positivity)) _
    have h2 := mul_le_mul hW hΔ' hΔ.1 hW200
    dsimp only [δ,actual]
    rw [if_pos hkn, abs_sub_comm, abs_of_nonneg hLo, hid]
    exact add_le_add h1 h2
  have tail {k : ℕ} (hk : 136 ≤ k) (hkn : k≤n) : |δ k| ≤ tailMajorant k := by
    have hB := hb (n-k) (by omega)
    have hI0 : 0 ≤ ideal k := div_nonneg hB.1 (by positivity)
    have hI1 : ideal k ≤ 1/(k.factorial:ℝ) := div_le_div_of_nonneg_right hB.2 (by positivity)
    have hA : 0 ≤ actual k ∧ actual k ≤ (48:ℝ)^k/((k+1).factorial:ℝ) := by
      by_cases hlt : k<n
      · have hC := hc k (by omega) hlt
        simp only [actual,if_pos hlt]
        refine ⟨mul_nonneg (binomialWeight_nonneg ..) hC.1, ?_⟩
        calc
          _ ≤ ((16:ℝ)^k / ((k+1).factorial:ℝ))*3^k :=
            mul_le_mul (binomialWeight_le hkn) hC.2 hC.1 (by positivity)
          _ = _ := by rw [div_mul_eq_mul_div, ← mul_pow]; norm_num
      · simp only [actual, if_neg hlt, le_refl, true_and]
        positivity
    have hF : (0:ℝ) ≤ 1/(k.factorial:ℝ) := by positivity
    have hT : 0 ≤ (48:ℝ)^k/((k+1).factorial:ℝ) := by positivity
    dsimp only [δ, tailMajorant]
    exact abs_le.mpr ⟨by linarith only [hI0,hA.2,hF], by linarith only [hI1,hA.1,hT]⟩
  have split : (∑ i ∈ range n, |δ (i+1)|) = (∑ i ∈ range 135, |δ (i+1)|) +
      ∑ i ∈ range (n-135), |δ ((135+i)+1)| := by
    simpa only [show 135+(n-135)=n by omega] using
      (sum_range_add (fun i => |δ (i+1)|) 135 (n-135))
  calc
    _ ≤ _ := habs
    _ = _ := split
    _ ≤ (∑ i ∈ range 135, shortMajorant (i+1)) +
        ∑ i ∈ range (n-135), tailMajorant (136+i) := by
      apply add_le_add
      · exact sum_le_sum fun i hi => short (by omega) (by have := mem_range.mp hi; omega)
      · apply sum_le_sum
        intro i hi
        have him := mem_range.mp hi
        rw [show 135+i+1=136+i by omega]
        exact tail (by omega) (by omega)
    _ < _ := by linarith only [shortMajorant_sum_lt, tailMajorant_sum_lt (n-135)]

end OMA.Factorial263190

end

section

namespace OMA.Factorial263190

open Finset

private theorem reciprocal_factorial_tail (m s : ℕ) (hs : 1 ≤ s) :
    ∑ j ∈ range m, (1:ℝ)/((s+j).factorial:ℝ) ≤ 2/(s.factorial:ℝ) := by
  induction m generalizing s with
  | zero => simp; positivity
  | succ m ih =>
    rw [sum_range_succ']
    simp only [Nat.add_zero]
    have shift : (∑ j ∈ range m, (1:ℝ)/((s+(j+1)).factorial:ℝ)) =
        ∑ j ∈ range m, (1:ℝ)/(((s+1)+j).factorial:ℝ) := by
      apply sum_congr rfl
      intro j _
      rw [show s+(j+1)=(s+1)+j by omega]
    rw [shift]
    have h := ih (s+1) (by omega)
    have hdiv : (2:ℝ)/((s+1).factorial:ℝ) ≤ 1/(s.factorial:ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ (s.factorial:ℝ) by positivity)]
    calc
      _ ≤ 1/(s.factorial:ℝ) + 1/(s.factorial:ℝ) := add_le_add (h.trans hdiv) le_rfl
      _ = _ := by ring

private theorem reciprocal_factorial_sum (m : ℕ) :
    ∑ j ∈ range m, (1:ℝ)/(j.factorial:ℝ) ≤ 3 := by
  cases m with
  | zero => norm_num
  | succ m =>
    rw [sum_range_succ']
    have h := reciprocal_factorial_tail m 1 (by decide)
    simp only [Nat.add_comm 1, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, div_one] at h ⊢
    linarith

private theorem alternating_factorial_near (n : ℕ) (hn : 4 ≤ n) :
    |(∑ j ∈ range (n+1), (-1:ℝ)^j/(j.factorial:ℝ)) - 3/8| ≤ 1/60 := by
  obtain ⟨m,hm⟩ : ∃ m, n+1=5+m := ⟨n-4,by omega⟩
  rw [hm, sum_range_add]
  have hsmall : (∑ j ∈ range 5, (-1:ℝ)^j/(j.factorial:ℝ)) = 3/8 := by
    norm_num [sum_range_succ, Nat.factorial]
  rw [hsmall, add_sub_cancel_left]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ range m, (1:ℝ)/((5+j).factorial:ℝ) := by
      apply sum_congr rfl
      intro j _
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity : 0 ≤ ((5+j).factorial:ℝ))]
    _ ≤ 2/((5:ℕ).factorial:ℝ) := reciprocal_factorial_tail m 5 (by decide)
    _ = _ := by norm_num [Nat.factorial]

/-- Convolution by the exponential propagates both signs from the finite prefix
and the uniform estimate at each index having bounded predecessors. -/
theorem factorial_positivity_bootstrap (b c : ℕ → ℝ)
    (hc : ∀ n, c n = ∑ j ∈ range (n+1), b (n-j)/(j.factorial:ℝ))
    (hinv : ∀ n, b n = ∑ j ∈ range (n+1), ((-1:ℝ)^j/(j.factorial:ℝ))*c (n-j))
    (hbase : ∀ n, n ≤ 205 → 0 ≤ b n ∧ b n ≤ 1)
    (herror : ∀ n, 200 ≤ n → (∀ i<n, 0 ≤ b i ∧ b i ≤ 1) → |c n-1| ≤ 1/10) :
    ∀ n, 0 ≤ b n ∧ b n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 205
    · exact hbase n hsmall
    have hold (t : ℕ) (ht : t<n) : |c t-1| ≤ 2 := by
      rw [hc, abs_le]
      have lo : 0 ≤ ∑ j ∈ range (t+1), b (t-j)/(j.factorial:ℝ) :=
        sum_nonneg fun j _ => div_nonneg (ih _ (by omega)).1 (by positivity)
      have hi : (∑ j ∈ range (t+1), b (t-j)/(j.factorial:ℝ)) ≤ 3 := by
        calc
          _ ≤ ∑ j ∈ range (t+1), (1:ℝ)/(j.factorial:ℝ) := by
            apply sum_le_sum
            intro j _
            exact div_le_div_of_nonneg_right (ih (t-j) (by omega)).2 (by positivity)
          _ ≤ _ := reciprocal_factorial_sum (t+1)
      constructor <;> linarith
    let a (j : ℕ) : ℝ := (-1:ℝ)^j/(j.factorial:ℝ)
    let e (j : ℕ) : ℝ := a j*(c (n-j)-1)
    have heq : b n - (∑ j ∈ range (n+1), a j) = ∑ j ∈ range (n+1), e j := by
      rw [hinv, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by dsimp [a,e]; ring
    have heabs (j : ℕ) : |e j| = (1/(j.factorial:ℝ))*|c (n-j)-1| := by
      dsimp [e,a]
      rw [abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ))]
    have hnew (j : ℕ) (hj : j ∈ range 6) : |c (n-j)-1| ≤ 1/10 := by
      have := mem_range.mp hj
      exact herror (n-j) (by omega) (fun i hi => ih i (by omega))
    have hhead : ∑ j ∈ range 6, |e j| ≤ 3/10 := by
      calc
        _ ≤ ∑ j ∈ range 6, (1/(j.factorial:ℝ))*(1/10) := by
          apply sum_le_sum
          intro j hj
          rw [heabs]
          exact mul_le_mul_of_nonneg_left (hnew j hj) (by positivity)
        _ = (∑ j ∈ range 6, (1:ℝ)/(j.factorial:ℝ))*(1/10) := (sum_mul ..).symm
        _ ≤ _ := by linarith [reciprocal_factorial_sum 6]
    obtain ⟨m,hm⟩ : ∃ m, n+1=6+m := ⟨n-5,by omega⟩
    have htail : ∑ j ∈ range m, |e (6+j)| ≤ 1/100 := by
      calc
        _ ≤ ∑ j ∈ range m, (1/((6+j).factorial:ℝ))*2 := by
          apply sum_le_sum
          intro j _
          rw [heabs]
          exact mul_le_mul_of_nonneg_left (hold _ (by omega)) (by positivity)
        _ = (∑ j ∈ range m, (1:ℝ)/((6+j).factorial:ℝ))*2 := (sum_mul ..).symm
        _ ≤ (2/((6:ℕ).factorial:ℝ))*2 := mul_le_mul_of_nonneg_right
          (reciprocal_factorial_tail m 6 (by decide)) (by norm_num)
        _ ≤ _ := by norm_num [Nat.factorial]
    have htotal : |b n - (∑ j ∈ range (n+1), a j)| ≤ 31/100 := by
      rw [heq]
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      rw [hm,sum_range_add]
      linarith
    have hcent := alternating_factorial_near n (by omega)
    change |(∑ j ∈ range (n+1), a j)-3/8| ≤ 1/60 at hcent
    rw [abs_le] at hcent htotal
    constructor <;> linarith

end OMA.Factorial263190

end

section

namespace OMA.Factorial263190

open PowerSeries Finset

/-- The factorial series convolved with its inverse, expressed as real finite sums. -/
theorem invert_forward (b : ℕ → ℝ) (n : ℕ) :
    b n = ∑ j ∈ range (n + 1), ((-1 : ℝ)^j / (j.factorial : ℝ)) *
      (∑ k ∈ range (n-j+1), b (n-j-k) / (k.factorial : ℝ)) := by
  let B : PowerSeries ℝ := PowerSeries.mk b
  have forward (m : ℕ) : coeff m (B * exp ℝ) =
      ∑ k ∈ range (m+1), b (m-k) / (k.factorial : ℝ) := by
    rw [mul_comm B, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [B, coeff_exp, div_eq_mul_inv, mul_comm]
  have weight (j : ℕ) : coeff j (evalNegHom (exp ℝ)) =
      (-1 : ℝ)^j / (j.factorial : ℝ) := by
    simp [evalNegHom, coeff_rescale, coeff_exp, div_eq_mul_inv]
  have recovery := OMA.R_oeis_a263190_R1.inverse_factorial_convolution B n
  rw [show coeff n B = b n from coeff_mk _ _] at recovery
  simpa only [weight, forward] using recovery

end OMA.Factorial263190

end

section

open Filter Topology Finset PowerSeries

namespace OMA.Factorial263190

/-- The integer prefix gives the base of strong induction. Each later diagonal controls
the forward convolution before the sign of the new coefficient is known. -/
theorem registered_analytic_step_of_prefix
    (initialBounds : ∀ A : PowerSeries ℤ, OMA.S_oeis_a263190.IsGF A →
      ∀ n : ℕ, n ≤ 205 → 0 ≤ coeff n A ∧ coeff n A ≤ (n.factorial : ℤ)^2) :
    OMA.R_oeis_a263190_R1.H3 := by
  intro A hA
  let P := PowerSeries.map (Int.castRingHom ℝ) A
  let b := normalizedCoefficient P
  let c (n : ℕ) := ∑ j ∈ range (n+1), b (n-j) / (j.factorial : ℝ)
  have hb (i : ℕ) : b i = ((coeff i A : ℤ) : ℝ) / (i.factorial : ℝ)^2 := by
    simp [b, normalizedCoefficient, P, coeff_map]
  have hbase (i : ℕ) (hi : i ≤ 205) : 0 ≤ b i ∧ b i ≤ 1 := by
    obtain ⟨lo, hi'⟩ := initialBounds A hA i hi
    rw [hb]
    have hden : (0 : ℝ) < (i.factorial : ℝ)^2 := by positivity
    refine ⟨div_nonneg (by exact_mod_cast lo) hden.le, (div_le_iff₀ hden).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast hi'
  have hP := int_to_real_diagonal A hA
  have hU : coeff 0 (shiftedSeries P) = 1 := (real_diagonal_summands P hP).2.1
  have hclose (n : ℕ) (hn : 200 ≤ n) (prev : ∀ i < n, 0 ≤ b i ∧ b i ≤ 1) :
      |c n - 1| ≤ 1/10 := by
    obtain ⟨bounds, err⟩ := earlier_power_bounds P hU prev
    have hnpos : 0 < n := by omega
    exact (effective_factorial_error hn b (normalizedPower P n) prev
      (normalizedPower_zero hnpos) (normalized_diagonal P hP n hnpos) bounds
      (fun k hk hcut => err k hk (by omega))).le
  have bounded := factorial_positivity_bootstrap b c (fun _ => rfl) (invert_forward b) hbase hclose
  constructor
  · intro n
    have h := (bounded n).1
    rw [hb] at h
    have hn := (le_div_iff₀ (by positivity : (0:ℝ) < (n.factorial:ℝ)^2)).mp h
    rw [zero_mul] at hn
    exact_mod_cast hn
  · have conv := diagonal_implies_forward_limit P hP bounded
    have hfun : normalizedCoefficient P = fun i => ((coeff i A : ℤ) : ℝ) / (i.factorial : ℝ)^2 :=
      funext hb
    rw [hfun] at conv
    exact conv

end OMA.Factorial263190

end

section

open Finset Polynomial

namespace OMA.FactorialPrefix

theorem pack_prefix_mod (x b n : ℕ) :
    (∑ i ∈ range (n+1), monomial i (x/b^i % b)).eval b = x % b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,eval_add,ih,eval_monomial,Nat.mod_pow_succ (k:=n+1)]
    rw [Nat.mul_comm (x / b ^ (n+1) % b)]

end OMA.FactorialPrefix

end

section

namespace OMA.FactorialPrefix

def pack (as : Array Nat) (width : Nat) : Nat → Nat
  | 0 => as[0]!
  | k+1 => pack as width k + (as[k+1]! <<< (width*(k+1)))

def reducePower (modulus : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % modulus
  | j+1, base, exponent =>
    let endbit := exponent % 2
    let residue := reducePower modulus j (base*base%modulus) (exponent/2)
    if endbit = 0 then residue else residue*base%modulus

def rhs (n : Nat) := (List.range n).foldl (fun v j => v*(j+1)) 1

def packedValid (as : Array Nat) (n : Nat) : Bool :=
  let width := 32*n+1
  let x := pack as width n
  let modulus := 1 <<< (width*(n+1))
  let v := reducePower modulus 16 x ((n+1)^2)
  (v >>> (width*n) == rhs (n+1)^2) && decide (as[n]! ≤ rhs n^2)

end OMA.FactorialPrefix

end

section

namespace OMA.FactorialPrefix

theorem reducePower_correct (M j b e : ℕ) (h : e < 2^j) :
    reducePower M j b e = b^e % M := by
  induction j generalizing b e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, reducePower]
  | succ j ih =>
    have hlt : e/2 < 2^j := by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using h
    have he : e = 2*(e/2) + e%2 := by omega
    rw [reducePower, ih _ _ hlt, ← Nat.pow_mod]
    by_cases hbit : e%2=0
    · rw [if_pos hbit, ← pow_two, ← pow_mul, show 2*(e/2)=e by omega]
    · rw [if_neg hbit, Nat.mod_mul_mod, ← pow_two, ← pow_mul, ← pow_succ,
        show 2*(e/2)+1=e by omega]

theorem rhs_factorial (n : ℕ) : rhs n = n.factorial := by
  have pow (n c : ℕ) :
      (List.range n).foldl (fun v j => v*(j+1)) c = c*n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp [ih, Nat.factorial_succ, Nat.mul_comm, Nat.mul_assoc]
  exact (pow n 1).trans (Nat.one_mul _)

end OMA.FactorialPrefix

end

section

open Finset Polynomial
namespace OMA.FactorialPrefix

noncomputable def modelPoly (as : Array ℕ) (n : ℕ) : ℕ[X] :=
  ∑ i ∈ range (n+1), monomial i as[i]!

theorem model_coeff (as : Array ℕ) (n i : ℕ) (hi : i ≤ n) :
    (modelPoly as n).coeff i = as[i]! := by
  classical
  simp [modelPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    mem_range.mpr (Nat.lt_succ_of_le hi)]

theorem model_eval (as : Array ℕ) (n w : ℕ) :
    (modelPoly as n).eval (2^w) = pack as w n := by
  induction n with
  | zero => simp [modelPoly, pack]
  | succ n ih =>
    have step : modelPoly as (n+1) = modelPoly as n + monomial (n+1) as[n+1]! := by
      simp only [modelPoly, sum_range_succ]
    rw [step, eval_add, ih, eval_monomial, pack, Nat.shiftLeft_eq, pow_mul]

private theorem eval_split (P : ℕ[X]) (b : ℕ) : P.eval b = P.coeff 0 + b*(P.divX.eval b) := by
  conv_lhs => rw [← divX_mul_X_add P, eval_add, eval_mul, eval_X, eval_C]
  ac_rfl

theorem polynomial_digit (P : ℕ[X]) (b d : ℕ) (hb : 0 < b)
    (hs : ∀ j ≤ d, P.coeff j < b) : (P.eval b / b^d) % b = P.coeff d := by
  induction d generalizing P with
  | zero =>
    rw [pow_zero, Nat.div_one, eval_split, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hs 0 (Nat.zero_le _))]
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hh : P.eval b / b = P.divX.eval b := by
      rw [eval_split, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hs 0 (Nat.zero_le _)), Nat.zero_add]
    rw [hh]
    exact (ih P.divX (fun j hj => by rw [coeff_divX]; exact hs _ (by omega))).trans coeff_divX

private theorem geom_le (z d : ℕ) :
    (∑ j ∈ range (d+1), z^j) ≤ (z+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ', pow_succ]
    simp_rw [pow_succ z]
    rw [← sum_mul]
    have := Nat.mul_le_mul_right z ih
    have hp : 1 ≤ (z+1)^d := Nat.one_le_pow _ _ (by omega)
    simp only [pow_zero]
    simpa only [Nat.mul_add, Nat.mul_one] using Nat.add_le_add this hp

theorem coefficient_bound (P : ℕ[X]) (e M n : ℕ)
    (hP : ∀ j ≤ n, P.coeff j ≤ M^j) :
    ∀ d ≤ n, (P^e).coeff d ≤ (e*M)^d := by
  induction e with
  | zero =>
    intro d _
    cases d <;> simp [Polynomial.coeff_one]
  | succ e ih =>
    intro d hd
    rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc
      _ ≤ ∑ j ∈ range (d+1), (e^j * M^d) := by
        apply sum_le_sum
        intro j hj
        have h := Nat.le_of_lt_succ (mem_range.mp hj)
        calc
          _ ≤ (e*M)^j * M^(d-j) :=
            Nat.mul_le_mul (ih j (h.trans hd)) (hP _ ((Nat.sub_le _ _).trans hd))
          _ = _ := by rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le h]
      _ = (∑ j ∈ range (d+1), e^j)*M^d := (sum_mul ..).symm
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (geom_le _ _)

end OMA.FactorialPrefix

end

section

open Finset PowerSeries

namespace OMA.FactorialPrefix

/-- Comparing the first possibly differing coefficient in a difference of equal powers.
The geometric-sum argument follows `diagonal_unique` in the project's reduction
`oeis-a113424.R1`, here over the integers and allowing a separate model per index. -/
private theorem coefficient_of_equal_power (A V : PowerSeries ℤ) (n r : ℕ)
    (hr : 0 < r) (hA : constantCoeff A = 1) (hV : constantCoeff V = 1)
    (he : coeff n (A^r) = coeff n (V^r))
    (prev : ∀ i < n, coeff i A = coeff i V) : coeff n A = coeff n V := by
  let U : PowerSeries ℤ := ∑ i ∈ range r, A^i * V^(r-1-i)
  have hU : constantCoeff U = r := by simp [U,hA,hV]
  have identity : (A-V)*U = A^r-V^r := (Commute.all A V).mul_geom_sum₂ r
  have hz : coeff n ((A-V)*U) = 0 := by rw [identity,map_sub,he,sub_self]
  rw [coeff_mul,sum_eq_single_of_mem (n,0) (by simp)] at hz
  · rw [map_sub,coeff_zero_eq_constantCoeff,hU] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hr.ne'))
  · rintro ⟨i,j⟩ hij hne
    have hsum : i+j=n := by simpa using hij
    have hi : i<n := by
      by_contra! h
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp [prev i hi]

theorem diagonal_prefix_agrees (A : PowerSeries ℤ) (t : ℕ → ℕ) (P : ℕ → Polynomial ℕ) (N : ℕ)
    (hA : ∀ j : ℕ, 1 ≤ j → coeff (j-1) (A^(j^2)) = (j.factorial:ℤ)^2)
    (ht0 : t 0 = 1)
    (hP : ∀ n ≤ N, ∀ i ≤ n, (P n).coeff i = t i)
    (hdiag : ∀ n ≤ N, ((P n)^((n+1)^2)).coeff n = (n+1).factorial^2) :
    ∀ n ≤ N, coeff n A = (t n:ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    let V : PowerSeries ℤ := ((P n).map (Nat.castRingHom ℤ) : Polynomial ℤ)
    have hcoef (i : ℕ) (hi : i≤n) : coeff i V = (t i:ℤ) := by
      simp only [V,Polynomial.coeff_coe,Polynomial.coeff_map,hP n hn i hi]
      rfl
    have hA0 : constantCoeff A = 1 := by
      simpa [coeff_zero_eq_constantCoeff] using hA 1 (by decide)
    have hV0 : constantCoeff V = 1 := by
      simpa [coeff_zero_eq_constantCoeff,ht0] using hcoef 0 (by omega)
    have hd : coeff n (V^((n+1)^2)) = ((n+1).factorial:ℤ)^2 := by
      dsimp only [V]; rw [← Polynomial.coe_pow,Polynomial.coeff_coe,← Polynomial.map_pow,
        Polynomial.coeff_map,hdiag n hn]; simp
    refine (coefficient_of_equal_power A V n ((n+1)^2) (by positivity) hA0 hV0
      ((by simpa using hA (n+1) (by omega) : coeff n (A^((n+1)^2)) = ((n+1).factorial:ℤ)^2).trans hd.symm) ?_).trans (hcoef n le_rfl)
    exact fun i hi => (ih i hi (by omega)).trans (hcoef i hi.le).symm

end OMA.FactorialPrefix

end

section

namespace OMA.FactorialPrefix

def wordValid (x n : Nat) : Bool :=
  let width := 6561
  let modulus := 1 <<< (width*(n+1))
  let v := reducePower modulus 16 (x % modulus) ((n+1)^2)
  (v >>> (width*n) == rhs (n+1)^2) &&
    decide ((x >>> (width*n)) % (1 <<< width) ≤ rhs n^2)

end OMA.FactorialPrefix

end

section

open Finset Polynomial PowerSeries

namespace OMA.FactorialPrefix

private theorem word_bound (x n : ℕ) (h : wordValid x n = true) :
    (x / (2^6561)^n) % (2^6561) ≤ n.factorial^2 := by
  have h' := (Bool.and_eq_true_iff.mp h).2
  simpa only [decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
    pow_mul, rhs_factorial] using h'

theorem factorial_prefix_of_word (x : ℕ) (hz : x % (2^6561) = 1)
    (valid : ∀ j ≤ 205, wordValid x j = true)
    (A : PowerSeries ℤ)
    (hA : ∀ j : ℕ, 1 ≤ j → PowerSeries.coeff (j-1) (A^(j^2)) = (j.factorial:ℤ)^2)
    (n : ℕ) (hn : n ≤ 205) :
    0 ≤ PowerSeries.coeff n A ∧ PowerSeries.coeff n A ≤ (n.factorial:ℤ)^2 := by
  let w : ℕ := 6561
  let b : ℕ := 2^w
  let t (i : ℕ) := (x / b^i) % b
  let P (m : ℕ) : ℕ[X] := ∑ i ∈ range (m+1), monomial i (t i)
  have ht : t 0 = 1 := by simpa [t,b,w] using hz
  have hc (m i : ℕ) (hi : i ≤ m) : (P m).coeff i = t i := by
    classical
    simp [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      mem_range.mpr (Nat.lt_succ_of_le hi)]
  have hb : 0 < b := Nat.two_pow_pos _
  have diag (m : ℕ) (hm : m ≤ 205) : ((P m)^((m+1)^2)).coeff m = (m+1).factorial^2 := by
    let e := (m+1)^2
    have hp : ∀ i ≤ m, (P m).coeff i ≤ (m^2)^i := by
      intro i hi
      calc
        _ = t i := hc _ _ hi
        _ ≤ i.factorial^2 := word_bound x i (valid i (hi.trans hm))
        _ ≤ (i^i)^2 := Nat.pow_le_pow_left i.factorial_le_pow _
        _ ≤ (m^i)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hi _) _
        _ = (m^2)^i := by rw [← pow_mul, Nat.mul_comm i, pow_mul]
    have limit : e*m^2 ≤ 2^32 := by
      calc
        e*m^2 ≤ (206^2)*(205^2) := Nat.mul_le_mul
          (Nat.pow_le_pow_left (by omega : m+1≤206) _) (Nat.pow_le_pow_left hm _)
        _ ≤ _ := by decide
    have sm : ∀ i ≤ m, ((P m)^e).coeff i < b := by
      intro i hi
      calc
        _ ≤ (e*m^2)^i := coefficient_bound _ _ _ _ hp _ hi
        _ ≤ (2^32)^i := Nat.pow_le_pow_left limit _
        _ = 2^(32*i) := (pow_mul ..).symm
        _ < b := Nat.pow_lt_pow_right (by decide : 1<2) (by dsimp [w]; omega)
    have expr := (Bool.and_eq_true_iff.mp (valid m hm)).1
    change (reducePower (1 <<< (w*(m+1))) 16 (x % (1 <<< (w*(m+1)))) e >>> (w*m) == rhs (m+1)^2) = true at expr
    rw [beq_iff_eq, reducePower_correct _ _ _ _ (by
      calc
        e ≤ 206^2 := Nat.pow_le_pow_left (by omega : m+1≤206) _
        _ < 2^16 := by decide), Nat.shiftLeft_eq, Nat.one_mul,
      Nat.shiftRight_eq_div_pow, rhs_factorial, pow_mul (2:ℕ) w (m+1), pow_mul (2:ℕ) w m] at expr
    change ((x % b^(m+1))^e % b^(m+1)) / b^m = _ at expr
    have heval : (P m).eval b = x % b^(m+1) := pack_prefix_mod x b m
    rw [← heval, pow_succ, Nat.mod_mul_right_div_self] at expr
    have dg := polynomial_digit ((P m)^e) b m hb sm
    rw [eval_pow] at dg
    exact dg.symm.trans expr
  have ident := diagonal_prefix_agrees A t P 205 hA ht (fun m _ i hi => hc m i hi) diag n hn
  rw [ident]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast word_bound x n (valid n hn)⟩

end OMA.FactorialPrefix

end

section

namespace OMA.FactorialPrefix

-- Little-endian base-2^6561 digits, built in balanced blocks.
def prefixWord : Nat :=
  (((((((0x1 + ((0x1 + (0x0 <<< 6561)) <<< 6561)) + ((0x1 + ((0x2e + (0x6bb <<< 6561)) <<< 6561)) <<< 19683)) + (((0x13cd0 + ((0x4923d8 + (0x14da9412 <<< 6561)) <<< 6561)) + ((0x73c8aae57 + ((0x304b2faaf48 + (0x17f133a8fd0d1 <<< 6561)) <<< 6561)) <<< 19683)) <<< 39366)) + ((((0xdf5d461facbff8 + ((0x97a7c719ceeba1cc + (0x76c72e79d7bf3a2220 <<< 6561)) <<< 6561)) + ((0x6a625039e4e79becd65c + ((0x6c1a389e07724eb66b1d1a + (0x7bbc548bde8212c2f85d968f <<< 6561)) <<< 6561)) <<< 19683)) + (((0x9e80eda807edbd9b4b1487c6b0 + ((0xe1e79166e7914e1c8a0ca22518e3 + (0x16453e4e7ca59ee0179768e6d061f3e <<< 6561)) <<< 6561)) + (((0x26b0b40a56eaf594e857dbbe53cf4f64b + (0x49b53bafc3520e2fff8e54652683f045240 <<< 6561)) + ((0x995d3eded2902053b7a02d76e24016f8f9ec0 + (0x15b3d8f90527e7a52e81a79966d17903ed7f9538 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) <<< 78732)) + (((((0x354a0794a36bfd8686af65a9e4cbfac4193b22f334 + ((0x8d755795c5dbf899012dae0e1f91ef2017bc171f4c60 + (0x194c76ea8ce3a42927bd8f7ed8fd7e19e1eef429c43104c <<< 6561)) <<< 6561)) + ((0x4dd30a93e4b608b5239b0f0634e6192c735df6096ea381d80 + ((0x100b9fd247729cea234e43426174867d0256f1ef59446a7c6b10 + (0x38a08f806d044d509fa468a09084cbc1bfba02e279aa63e435e640 <<< 6561)) <<< 6561)) <<< 19683)) + (((0xd5563d990cefadc30e07dba6ec62f676ba4ad58378d3ced7a3906274 + ((0x35835e69144d2b15d7c1785314755e7701a37eb6350249e52e4d0c160ea + (0xe45ad5f32199eb361df762e3a09aacf0dde81dc2e1a2f8a9c725c50bf1d2f <<< 6561)) <<< 6561)) + (((0x40a33c365de37c175703bfe148412beef7ad48c1df10fbe6e0a27a227a5a9ae0 + (0x1362852d11917cd3a543f3027747d645febe996849233cce1aa24eb237c4352d317 <<< 6561)) + ((0x6264412274a95995a7fbc9a93db7c954cc7f5bfabf604dea51774b104953abe35d0ca + (0x20f7562edcfa30f5844d761189cc7baec25becd02d81a27aa93e66c5eb98eed6cff03941 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) + ((((0xba61c08d118dbd84e5ef7e848d2e484e8e086dd14723689877625c192cee7d87dc684ab490 + ((0x455ce3a303fda9a1337926ce813b348c1deefcf5b26032ee7c664ec4ef537670f386c02272988 + (0x1b26be272e5a6abb2778bf173613ea471093cdc5b81f7bc68db4398cfbea8bff02b12b7629508ce2 <<< 6561)) <<< 6561)) + ((0xb2a3b24f8e62356d775a781eb4ec57106026b6b0c51fad156b3827871e7a9ebd0863a5407986b561ef + ((0x4d1407a409e8e961dcdb02340257e3860540241e14ae7fc118aec9006f3cd41c9dfa159d48135c72662a8 + (0x22db4ac14341973fd3bbc31119cc6bcff85c44cfb47bd8256a1721697aac20703adf10d8e179ee51f3ced351 <<< 6561)) <<< 6561)) <<< 19683)) + (((0x1080d6fd5ed4de02487bfdcd62fa9fe87dc616c9ac671fed0dde0d54849d172263cb18fc9cdb8d81a57d9b12060 + ((0x82c17c591315885520d33c580e5c60e8d2a20c279e1f1cab603f17f7625b0fd5dae28f509d9772a7041de95ea1ef0 + (0x43a74e62d56f5f9a0ca8965d20ab293f38914734e5986c718135995e4f6bae0ba2c3eb687a7874a2db7f9f79fbe2ca80 <<< 6561)) <<< 6561)) + (((0x248a47e22b1c9f4ca97923b51c902612525292ec8dedadcc8de964ceaf9a90e247bd95c08f6c0f27bf1d767c8431c4316d0 + (0x1495418dc8edab94c6d52fef7119094c4fc303e3f2b0eb776b381bfae7cafbd5b5774772ecc80d313f9c9f721fb3b394a4f398 <<< 6561)) + ((0xc14f158e58109326dafc55818b30b638208864ac91b33a3479a80c6ad07316fb18c0840689a33af0e07ff51edc3911211ac0c084 + (0x7623e8453e244d51113b3b7a46cd8c23e3229cc555de76ee36034db12400b107c1acee7923187b2c2f0385dbcd2ad9cb1a93ac911c0 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) <<< 85293)) <<< 164025)) + ((((((0x4b1d34dbbaca0bdc9893e1cf1349448f4a5bb3efefb4c2cb337ffc9124200290eef0dc9a147c45e5ce8747d63f8cfab03324f73a69f994 + ((0x31a5889e3972e37b454e6a15806090d54f4b8570dec9f39cfaea7d8b2163881448e985cf9f83a8dae6fc593defbd5e60c9580a049b4995b28 + (0x221626301be99dc4c55e7d5268629a91a7dd0ef0eccdf7eb2d2be926a1dcc164e1c1790fcbdc48f50d43bce0d868e0ea01c4bccf63500835f2a4 <<< 6561)) <<< 6561)) + ((0x184b2b115176752ad54336a924d167065275450cb1b61c4a3186d352e078d7907940607d2aac0f923b0fba3247a889b6fdd17c453f69f388e9b0180 + ((0x11f5ec899f6454c9d467526aecf8055b84ed92188635491366730e612fd562ce5183b31b0d902a81c554dc86a467142fff385882bdce0f155d89e5aa80 + (0xdc3e9203c98b0aebc14952f18e555ea0ae5d0680fcf6559f825817cdfb4eddd78fe3e63a6a7213782cfc30e5fe068447f1fb8b29b0196b2f520b89282990 <<< 6561)) <<< 6561)) <<< 19683)) + (((0xaedfc61f021caf9e4107e15878c1445d140f3a0cfc1ac903a5017bcaba00ed77037b5f349640235dbe88f77ff93f2c5de5e1cf08b098892090f8024b6fecbe8 + ((0x8fc27be59caaada6ce26c71f9e59c560c4a61e2f9e1dbb6646988d854b66b305b6c11364a4f40617e232d3a274fe413287243a1a241c836229a123b2adb5eb6900 + (0x7a499f0ee562581206eda005721292aee857b4f90fd97bdc1e94dad0bc6c4561a7d621d64069bd1ae9f0eeebb4404617cf435a54e938d836fa83581790ac61065cb28 <<< 6561)) <<< 6561)) + (((0x6b9342a1e05b1e1ad3e6888be837dd566585c8056f26169aab073683d741bbbaef701587b4010273eb30e2fa0629b194be2bea5f02d4d00ea146ab39175ad5d9f111f470 + (0x61cf8a3ff2f1ba4f5af8ccc79ca9fd493f0cc532d279966d03b4c3f08cd71f560f757b933405817a9aa464627c6ef34e5b671ba5bdd94c7cf2e16b235dcd6b9a4eb7926dec8 <<< 6561)) + ((0x5bde9d72eb232ce34971e5161ae7f8470fd0ea0011fdcb64a824ee9a60638002e800126ac06a579972d305cac2e02bdd242b0545847c73b621b211f8189672dc2696573eaa6480 + (0x5917c88181e9722b49798321b098b439332a0acdd1e84cf3f87c2e613c6b8e4dc81153da55bc2e0200489c92676b50c099e9bff35b1281bb22e8624ad226c4660d0588fa7a3f57a64 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) + ((((0x592997720b7446ba407118a9fdd94dcbdceca4a80d6eda37c965d040a3ce128383550ad820200b6cee40709eeb00a56069d463f53dd62fcd0eb661ed65fb7e8752bddf6cde7dc3e46e8a + ((0x5c0a448cb9270e0aee20fbea315276b80fec0e3f874e171e625fe9796334cf33f7de6591c9c25ab1895d1edfd3a5bc0b361266d0b70cbe37b48b135d3005ef922d2e707bb231fa62a3a816f + (0x61f4478d5be33d45171f5ab176e1d31759d17d9846bf184f0c41b3b92b09dba6f8312157b53ccc694d4e5986ec69f2d04c9d60888faccd4e064f56235be7a0c9fe0ce9c41a0f40bf8d9cb60bc0 <<< 6561)) <<< 6561)) + ((0x6b6dccf88ceabe2083805a9b4270af24d1fa0be87c5d8a21f330a940c3adcb7fa7031473100ae0c6dd238511a8651e53b6212625b1b9e3acabf48a9b769fe49bb0ee14e338570d9718959d231323f + ((0x795c57e78c6169bde2f25c5a37ea66107c4720301ae8d16d096ce6ce207e82df9af5064835ce3f2779c7c0658852b27c3af03a080d83d840e9e41e49209737cbbc8f25276ebe8033b911b2fe39f63ba2 + (0x8d2889e0b643271291cca3db41f0085109497ab5a9da6c2feadd21f03f88a441f8b43a490c7c7522744d2a8e1a18845c04a9537df857877a85b43efbec8fb7452d03aec13da4ee52fc6bf1b29f1e9ea1fed <<< 6561)) <<< 6561)) <<< 19683)) + (((0xa8f9ccab0428a426a1174a313a472fa33d90aca24f3582296b38c944745162297661f557a67d27efac47d3a51561365aa62940c8427f4c45887981010d8e025f703ef5e4461ba58f6aae6f1db11ccc27272ff0 + ((0xd0177c0f40b7f9ac0b7bc44973c86d4e244f62c1ef78f7936b9b5d555ae3baf715c02a2cb79a00f5b65cf5d85dee78d330b63c8471f41d973537f4c20db06f7a9bdb0c5614821286d73638419017c10fb4d74d228 + (0x107870231da77a86f7f28d54016c3c8234edd9eeb4827e3c4df76b71c2bae4fef579279fc59373dc8b3331b96863b188b23a585d6ede9cb2a2a1fc3610470a2e0f8eb059e75e8ac209b7c5a2361bc7796c332a6454276 <<< 6561)) <<< 6561)) + (((0x1570f54429a2656646911dfd833a6d0dade89f4ac3d3ac68d737cf99b682b23959f514cccda25b881669e180c0abdc496cb7c148c284e7eec757fc345ef7da5dff60f4ad837929810451e3eb4e07e1471af4fb65aa4c15a5 + (0x1cae832eb4ae4e2671e33bd0ea9cafbdb36398955455b654d24ec2d23ff03825dfaa92301dd362aeafa01d3faff462c5be2455ea832752ccb4069bbd7b4bac840c3f73f2ec058d15739908ab24b7169ed3fe54ab5ebf2f75498 <<< 6561)) + ((0x2769155bb071fe65dbeb96690f978d181d7fb3460685cdb2685d57e61e4a24f3cd436f7327e6d4411db6a3f97d0d7eaa6a657a8e688291ea461963ecc7147588f2d9fec965ac5f8bb13182699e00bbe89e2f588ff71aa137f4a323 + (0x379afa9a52e47ee10f910694a6985a0fb5687c343f0a951e3f02ee3384f527c278d714242a21751cb9ed3180f83798d285b6abead7d18eea54d649ddc7d765ee415b6cfe42ddcfe8cf7c3ce5507b88326491fe62c278695bb6aeae298 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) <<< 85293)) + (((((0x508842d2b5698bfab10423dec09e49f8a35bc98f8490a79862dd0f8c86e52add88b5d370966bbc6ef2f4839771c03d33c10685d648a85000ea3803c26c6ec048fe67faddf8e8cf1f386204c4b9f13808d9efa8d2fa45962d208804952b1c + ((0x77ae4d0cd1c18488ffc756ceb621f21d685b7914422ca80ae973f9d4a9eff4323cfea8b0154f2f0d81a24c35ea458db227d05837435048c0b7623ea7f24177375ec0bba0d8b4d6bdc779b1d157dcd8369e3342fdccb990685b4fee223b495a0 + (0xb672a34f8ef3c582a428cca10d1124400129a53ecb3cb2175a6113e5d94d83017a51f74b4979c8b734255e785a8835224b6d78f673f65a61e1646409bf0ef7f79b7a90fb4eb010cdb02d4f9c1e257dfadde9676eb829bfbc9c36fc1d6da663ee5c <<< 6561)) <<< 6561)) + ((0x11d371b6ef976391232701233e1b2101adbd66c687312f55259b3ac1587a9c600b779730dac1c5a087995c0f9c9d79cb7456f2ab5954e9d0d7678e2c2ef9b4f73087bf81d045831c7c07f2f9ff7a32c8f7ba09adab9948168f2786033d0f5c21a4d30a + ((0x1c9144d42b0d2abda6de326db6a9edb8a5faf75f2d2e7ab87ad44c8607c364945b8c0afb8def088b7e4139218626145df3a66b7ba36aa9781f3996a3f26cea9414ae4f939a85c3e6662d1f4a67f6b2ef21de49207c6528207a5f1b1b6a5d2d42aaa68d6d7 + (0x2eeb19d49dbf8e79bbca73508500edbba0d5a8fb32ce8cab8c564cab81545c201702361cdd4cafe25b82a3c1451685805a051a36c61193aa592cdca7b1b9dec5d11fabf9a07d054eede2c0ece3e10b1ec3d6395ccad96143850fd3f20f3c3946d74b273488f0 <<< 6561)) <<< 6561)) <<< 19683)) + (((0x4ef28627383ba071b5c4ea7155eb36bfe4c3de012c742abef02f7f8aee52970e110cb253d0d8f861bcc27a8a045009ae8bd43b5821816cc4c01652a820b80257d92f83b8291a0a2278aa6b246a92f53b6ad3d71231ecf7f77bd8edf5c9ad011093b9fb9db88f3db + ((0x880f515f13cc9baa9c231223c7bdff338b389b4c0393fddccccd691399f7dad0452c4c4c05801b812afe0709494ed2f41037a6c9cef8055bcbb72aff9713370dd61f9ccf87664591656c7f339323f97f0e4312899191a7e73346b766d48c2b0fe1b4d08c45316205fe + (0xf01a45be133ec521925d3508670ecf2189b38f9e10bef7c7b926a9e2560b9c67d9c875a9e40f4aa6867dcbf9c8480d6df4b9e05c721b97e70490e1fe7d5bb73568629fb6fa55101fc08dfd6959b0b2250de2015ab90c69404ca414f8d62188650b13733ccbb9a0f30c28b <<< 6561)) <<< 6561)) + (((0x1b1ba9f6986f5a60c198d5f2af364deedf31310ec9c2b524dcb729796ee73bf12aec710417407753fe1f9489601ac73b4b10c555e4dd42fdb06f7848968a57a983c6de563c03dfd217eb35b6f3b0d46b1f8a5e98064c0a7c007cdeaeb8d035bb896c1a45ad6d6f86404fb4900 + (0x321d21bd3d1fdc464f1520910f8b1974f674203b81dc8e49b7e0239b87738cad9d854efb23286d220e246b40fbffd1a6a85728a14e9951c8458c5106030adce65b8f9dc1929199c901865e72d66ca6d2c47b23abc3206e2a22f649bf799dfc136fd3802ebd51dc79b4e3a018a900 <<< 6561)) + ((0x5ec8ea1993b60a3a99ac07432e9c5b0aaa492863c743c62342d572353c3a35cc91a2658d803ac8c10507f277fca968bc646a66483370c437a9507c9d3afcf213150e4a769535cbbdf806337412a3c21a77f928a7e36fbd3d3891992a3d8280c80f7b5b207c37e4f647566f01ed963e0 + (0xb75f01c7989a6c21c90b39114dceb848c6fe2d020bca96eb0dea9328c1d08fb7fc5ac4825973c133eda6795ac33a6260d4fd6e9452b3e0e6d60c9ebd75def7add473a3e7cbc6b543786ecc6fc41787d54c3436f29f7716d90cc7e2b1ef0c0cb552338b2d9a70c73285a0abab202e437fd0 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) + ((((0x16ac39646cd3ed14338ec11eee83397cb81f05710e74d40b2680e73a3618c81de9085141d2d8b6c342bccb69310a47f0db0acbd5afea721dfcc62fddc3261f25db7732e1ebee7a30f635ebc7c7c929f5adb85cdd7f7a02ffb3561f6a50c2a7b6e1bbf100c39c384997ba512a426f4190ed2780 + ((0x2ddb02586d34f8d1133e620c5c11da9d43e85d2f60e74b0e4c9e32f3dc32587f4fcaabd2b0d00e3679c1780feb5ea04e603f332abac8613938eab2fda174bf45ea7523205a6ebfd94fbe56f8266c29514b99bd7fb143c2d266170e23e50cd1d788ffea0e56fceb07da89abebbc2a5d3e70a0ccbb0 + (0x5eca8b6a4c49da9f8db804d362e7d2f88a7be6ca960713a5afd62394e6f173f66190abc1c396d00cc51088a454ac5f4649b6838a447d59e335de66231d94299d6ab575b138cbc8f03e254fbfd8041aea3e33acb72acbb232f076d6210cad5b129c2914fdcc2742de77d1f6742aca07dc8a2d4a6dd480 <<< 6561)) <<< 6561)) + ((0xc83b1f4b8b01db94dfac13f9608eaa9e04991dad5c67d238160cdcea951107c65d60c47d1b85371c20becaac17eb1e8c8beb5ef25bf07e973411266f572f940e2977a1ec569dca1b70549ebbb498810e332109be2e7c265ac355e020cdded33efd74471ad96d0f533c6df47b96edff6b5aa6e8c98f86700 + ((0x1b018b9ca2de794e8662f2ea7ed65f8fb2fcba2921866fc1bd67fa0b53123ad1b10ef870741e9844db680a4c2712079b2db38646af741fbd5838f78094226b490abe2815ff96fe1d57a7e193d835c39a51fd730e95eeb245ebe0d8c1856cf07cfbada2bc032c54d8cd9ffce03f1e740bd5007e17dcc22a54500 + (0x3b86600b727e1689e3f7044d3a40a373fbc0b16f81c15a91e6425c39a9d24d6fbf5d14430f4c58d6e9f13e3baf0d85aebb9bb56fb17622cc5fae95550378a26e96e97407c732d17affa056c2a801d54748635f6053a34e59941f0f4e81eaea3a9cd33ec6ec120d121047f7e84a25e7731a5b21faf1e04880d3efb0 <<< 6561)) <<< 6561)) <<< 19683)) + (((0x85f9fb88d4b5695cb77f08babc0c586e97e7a0318a1f8dd9a06b89491052e94f73a96e1b46d24d5fd67c970c0aa35b46dfac6a65c027b9d2818c3dcf61303f9baa1df07ef86e9f3a856111117079afdc67942e39f217c0af9f783dfc6ba82a12cf11322a805d892fe859b8c3eaa7f79879cc1ac029e009f938c3fd5d8 + ((0x133dcbc5fab89c862a266ceec5122ba34baf4489b12febf3560495301c185020f76524c97627b160680fda191406f036c7838d0683f4e556b1b18884d2a485072c4f6db2ca6067265cf1f8fd0591bbfe04bf649b2dee31f92c54eee860dbfb85e4f693a6b784f112c540d8196751b397d65fc39aba937a6d8bbe29e141f04 + (0x2d21674ac0b84d3a8b9065cfe68cd2c4d52e5720c3fefcd873ae1e7d6c24c369b4dcd9e559e88bd35616b12383ea8ffaed29e2825e808525ea71c948564f4e633f89a79a202b18b01fa0df86713266e33cdd815dc5991edb54d0ea5cc4304b54d1b6942f721acad42df2583ed1b569b8ad7c0c5ce4fc1879ef3b172a3bd81d80 <<< 6561)) <<< 6561)) + (((0x6c060db38553a69e5cf6efeeae779f0db3b82cf7e0a05155fb1c6e96da8fcc4ba6e0aee60d38b8a37bd38de8b9481437bd437df024dbea5f2d5411fa0f6bb71614985cbfbc384634e65e2e2e9ac3b23273b2b35f352b22cf6db59643d81b297c964b3d6247e7201cb7f34d1e8dcc56ee9a5cdb1267244991eb5931da1ee2fed0a24 + (0x107cfdd1098f38f35a7a6f4491ebc16a175c93b1ccbcb70946ff55ca00630d35569a4784884aa8476cfe0c45104c505f29a1f8151e7dbc4d51eb8acdb15ff0184802f3d716dad1b69861325bec685f89ee3d0ebd48be5aaac37842702f48fa04a2d5207f2ce164fc2369f63cc4534294fbc754e0a4dce1cf32547909e3a771ed40f2c98 <<< 6561)) + ((0x2913816776d56769efa441458ea7e39abe0422a0d16172f28953831c467aa7516079dae47d6d8adfdeddd459d15a2a5b7aac4cd35d956c9e322d09192e129ab4aee218d1b7eb9f5ea0065cc28ded756e571d7dc22588a0dea8aa451c3754eda0420d1283febe8dd7b7cce8f33aaaef287c1db6a47ab2028f121408ebce2e27cd3a2ef121dc + (0x685dce39ed7e88e32636e1132b2f84b87958cbc809c4f34754037c2c62c7982ac73f81a36422577ddd95762be55b5f7ec18cfd782b50c1cf1ab80d82c9b4245a2d495c0cc333df1187b953a0203754b5760646b136f5768ca2efa46c3e146af49dd45f9993019e3b61b743fee57df7e9f3430a74a912d766e3314f80b66aadcbf5a56aec8f2c0 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) <<< 85293)) <<< 170586)) <<< 334611)) + (((((((0x10e65cf89a8b49cd702691e9185c8f51c55f4f38e6e57e92de5ea626595edb93388ff7503c94ec3cb391897efb7d65ad1ab43f39a3fb67f17c9ac27faaf7832a664b360795ffc9c99337585ec8ae0bb2c6ab081fb95b144845a9ca15c6538edaeceb1d5f442a0c3b7f63305c2c1416acb4c1b34fe80c5c6ac0973765e83c71cdeeb43b5a52da0efe0 + ((0x2ca398976a0cca3b0c05a7e9e116d57308a2f9acc5d2484540fce9ebc64be4bdb39aeaa25ee5ec1df09fa0848772577f8d730ad18e14d9656d025292bd958e12a9e11359dc024f767a045ab4dd3b7faa5da6275b7b76772a785a7baab05461658ddf9b9767e53852ca7765532749309c0ae3ad73a7f9ec7bc6831b2c48534354f1a4a2e39530862ff458 + (0x782fc9fdf4e69b5186c606dca7378e2a9589646afa89670a22e1a96d9324171c3631fa7fc7a7cd8362b2d730e57146f52bc7a98076fc06fb96c4e6f18cb469718f17d0dff26547a486fea012fdb004697371c3486752fee2c8b61d45a61ee63c7ed643a4ba84e9b01c1692141a26e091ad66d524ccc03615a512137860a02856b335e9d30987affe90cee54 <<< 6561)) <<< 6561)) + ((0x149c87f25f1422185d8429110716a21d138e8f96f2db68d0d0835a090f93d686eff610323ab9472bbb4a179ec39ffddd1376f951cf0c42803a6532fc80a614324042d623896080a15d098680ad9318764a9fa11b8a4ce100e91ff9daa05f439ea0ea0ae561365f9a49b10ebec9410f9e03756543d8d883c28754baafbe1d05c0f71f1ca09053367a0e756b5f1e0 + ((0x39a0cad9701d2b7d689b438cc74d9da8c5e44c07903374937b0d528a7b371aec039d7311d385c770796b7a83586d6dfe711d178146c5f08c292e860889b2d16f2f8279b4c3beed01fa8ee54f1fe041d80ced7bc112a39619bd14d3e94d4ba7ab6c431d7c47161dd127b95bf0871dfc4f9bcce4e30e46b101dc43f8c56ed28439a1330cbe4521fab01e0a7788d6a0ec + (0xa4261854a63c017c71a8e8d7cc4bf370ed0205808e348820faeff86408f0d98890e08f61d4734b66cfb26d2b04ced1f607eafb2cd5c5be97ac67f25fc1a0f96d3877d85c237bbb969a71938a8104a1ce240e79b9988cff0eba217d15a04e7d7193cf33b7e58a18628ac8572d183f35fe2af419bb44d39d9c41c90947abe3a8bff91b1cc082501b86f6a3fa015782f6b40 <<< 6561)) <<< 6561)) <<< 19683)) + (((0x1dc42adfd5eadefac5982d183d68598c4931cbfccf28207587100ff2b064e54d20c6c319a65314607c5d877f8c8c9ac668aa91de8120a055074d18180460b664c3bd5ef44d291b082bef45139fe732a2e125ca6d6a527fa450555bfdaddf62a9f6abeab99acbbf4dbe31742331c59e57b6193a40a846c0c8a0beb55e09eb858b79956c42ad352526c7ca5e6bcaf240f1ab720 + ((0x57f489670d3670016f9773c90f3460ac1e113627466a9549f3ac3ecd7da49d7f98e969860a28d003d740687bdd43295a307aaa3964358be15cab09d3901db1d2607f91389efbe1589a10d422ab7d48f4a22192483a25fe8aec7cf78abf2094071573a6d9248267930f3e980f92453e86a5541914aa76dca80b047e584eb41f10163a4b00edc93d4fb9c97fdede8d178821a61700 + (0x108a41d71a43c3ee6270ee7610de132c3ca26ad83276460242e3c5b16be74ab54499947464e74a5e0c157e4754847f96ca7e154a256ceeb024d9cac7153b9deae393417611a25331b108db9cf57c19477f1cbe8a9cebffaa52901353cdb6baac02119ac17186c3d7b616c51f2040b92f6b81b366910cd352725f66ff93965edd1d90ab639238ed0b01f45c775b074e7909c9193847e0 <<< 6561)) <<< 6561)) + ((0x32aaa070808968d557e58c7f87d0e966df7c4bcd67b377d5d3fdb179c58c5a1253fac70f760927aa8f482236465ce5c46aa65fd52a2fc63c14a146019c86d79e126ec3ae73a3d33a93f237d90024ea103a8d8d297cd699b59c6e4a78ab24fc5e9e63ea9c20b868f36a7c922d0a4634780121393a50ef15dcc6a58154263bffff063aa1b51a2961f136716868bbc06f078328b812e052410 + ((0x9dfce26cc16f860854b970af6072f5b3525683495fc37c069f5e55aac6f77f7f76c81cb8823051fe4f640256199104d3e449c166f97646df8a58622ecefb177045cebcfea85c6d4fc704122c015b86067b7fea69ac3becef0ef16f707bc80e6cf0fea3ceba1f59ead71d3eb142e4794ff6e6cecdeac76c7f8c4c99bd2c5af1dc58f9eb8b7b962f19d6526436342beab612d35a536840645bd8 + (0x1f5644b9f2ca674b51c8996f8e3b421417fd2eefdc4b0e9293252e84317da8ecd091c3c10aaba6e2101948055799543f973d8fd544faea99b301d7391f3f362edde94746551a874323af4562937b8c8f1ef44b58d2461dd595fe0d4637f3347cf360503b042047e7122dc9514a63223eda721c7d7449b545fc8a1c9e4d1f261f2a295cc29c326dcba35eda24297d438dcedf316a84c0a293f8a480 <<< 6561)) <<< 6561)) <<< 19683)) <<< 39366)) + ((((0x65340faca8a7846ff3f017b1ae874dc802e7e7b8e22786649661112bad75d3c1a5d55c10a2540b61e909135c346bea534fbbf67cb00ba9682ecc077416db7c165dfe43543ecde0ac1f293a116df6d1fde10a69b2d026186670534a0c7b68adc8c4e7db5c121bd366bf4a6a21460ed2b8f2afb85be7b8badf148e69cfe411365977b7f7896f34b7105a41f1110571ed9a64a4d06ee4ef7c8484565f0b8 + ((0x14c8bab96e665b7d4c921c5f88c4488eb690f8a878ea31c473e278ba4b8db99ec09642278487676e2d83fe0793fd4d1470aeb0380a0f92a75c766533ae379c911d6c5e6a9d542fc6866347427715f4a1e58e3b8f35405cc293e4ea4863eb1039950e5cc9739cfedabc39df524a887530493c0ce5d7a4cb0f4c7a8554b33fa31a304fb6aa7a825d7e27a7ed775f6981018a1dcca976d9e45d5bd9663f499f0 + (0x457a20d899f874fdfffe441c441d5980eb233fbfe0c28d0a4be8748b95fac69a77734e52ebab8ea283861c305b4d762dd3cd61d86d33c3e04d2116e0284f4c095ec7640eb12ac8d98066cfb86d001986705340379c4b435a53108df203cdc3de5e05e20417d6815288dd79ff12b9523e7d1dff18b0e7272c61949d0002149acdb64ce692b51b5d7bd82eae9ded8fbaa40fdfb500876d6c673bfe6e8536239698 <<< 6561)) <<< 6561)) + ((0xec3be3ebcaa7f1851e4953e11d9136b3ca462cfd96588d942bfd4f376e08053332e19c6b4086dcb25c6a848df2364382d21e904121ec04a04a1c2f66d9f9316e2aca93e710a5feedd79f461825dec528b229d49abfc8e64447d1fd2526cc6d1ce8c82d9fcb9211e1ca2a6161fad5deea361cb3f67c30abf3e7983b2b0a97eb0a0eb84aa10022289bfbbfff80a2813ed15a8841ad223c0fd65841b0340a5274ded00 + ((0x330e79d0834c3f4f04a4af63444516d0a44826e7512284884f4fc3aa560a5d3d1d62579559e8c5450b7e24b7aef302e8601c656f47509639b923f8c1a3938c27aa47f2f9d4212e36d536bbf8a7fa4d52e4901b9ee51deccfb0890df1e6323f6d4e0b34321298199f661b02e69e432fe8fcd5e1cf214016c2d8c505defbbaeb78d2ee10357368d6eb8d51bc8db233e77e9df7b3cd0baade9c0ccddd5ff24e7e0236d8180 + (0xb388c9e8b8c4cba315115bb44351ea741f34807fa2921253c50a628f0f70e17b5f163eeb66499e1b37f7b92a5d9ebf80ca40cc407e0e537293424ead131fc010d5d5c81da2476c16ac505deccf41eac171746c835eadb1b740ee636e4373c03793c76d747b4d26f2f03f2bdd260bc9cd903268ad4c17060266f1f6e3a42850ead25b7399793f96d64b16a0d28864856431adfc6c6038d8584532fbf2919498a090d4ec6360 <<< 6561)) <<< 6561)) <<< 19683)) + (((0x281dfecffaa6ee845a79a27f3b1745e8c1cf4966400cb581143ce986de4fe78f060d3c7b364ad604c9551923967c556460d0568e2adc7ec495361f015f3a00aaee8fd76c205bddce20171bb44fac670624379c4a1c44da0cf6afa2f8e9c9509e6d8c560ddf03ad7c7dc187443730a787172dadb40c982338f790c9bf18a9a70c9c81ec4b0adc08ac097cfa5cd91e458d255be0c7f9af1280e8ead26f417c43246af39cd5971fc0 + ((0x91cec4dd03bc15f42c85797ed7831dd426be353ebe14483870dd62ecb6aa7e17437144bc9c2a435905a20d78d7c5fb14d45054203a411365d14c9570a29aaad47c205472c49424c5e27056abe6e64a92775b9ac5591c474cd5a8424f8d08e966685db5fdbbebf126c7c73702ce07935cc34e55d2040d39ab53a55d115cc3656ac519021c8b3266d0988520f538691b7d6353c970f84df38bca1fa345e2a2c046c593a73c2ed12c6c0 + (0x21aaa869d1cf84d2af77cf90727c07840f38370769ef1403f16fa0b24a4613cf961c6fe2a871e1b45153342927fa623c33d73ea3f107a520f563f81b42337680a3dfc51adf03fcde367c40a82eff0fcd404a096fb4ffde90e2ad6e7be2de78f5f4d13503f98e04ee01b8075fdd14cd085b3678657de23f81cb5b143248c5aa56d5dfd300c839fba113331937b166c0226cd3d392675b1430b79e503fa853038c5207ad25d9fccf705b1f0 <<< 6561)) <<< 6561)) + (((0x7e68270e99c23e71c160d9d6d28c872fa62b631bc2766823a8619928e3edb780a7e2b99dfcd520c927dc254c1e93ef87a4820f707acb901c9ec1df4f17af30e7ddedbe8469a7d137bc039db95066404a9f57eb265d41aeed1a45f244e4c816278dbc8bf6837b77efbe2057797dad5808d0d3abbd855bdb77895409da48e8eebafdafa286524849f451bbd428da12661ed46fac82c97ad64e60801a9e8c74b15cea5fb3c86826afccc6e8a8d0 + (0x1e24ca7ccf812f566a7bb1be6948534f670e6847a344daf68625292b84fdc71b3eeb61ec104bb9552584106ca6a13b3303ecc78a116e7b737cdc25481c2598d88d6457b18fa00c05386d338e6fa17b5b2e6a08739662516c19e17aa68a7617fc80948eba765905e09d3d67e40970cb20ffc45e36691921ff2191a47a3645076fc211847434df0598ae8e23d2375fffda594d8f0b034f16166f49a1a3da13ecffb1485286838adfc85c58a6d24078 <<< 6561)) + ((0x74dbef45cdf707a609e97a2458d7a3ab4b807272af3313ee33f5041f40bf4cb8666bc4d04554840096481a0d9f4cfe0f634ee15cd3e62895582876f0b5d4b9cb47f6f99d0c0bb64a3282bc7ff21b0041d79f6667ab61f8f14bbdc97137ad4b27d2bed589b755f31f3d05f46bef80c67fb78a0b3135115af8406f3634e203f603b24b84794ab0d14f4b5275fcd8207a3a4e5d8149428ce6c839c4735b012da9642686a9e2831f5d1c3425ce5e5e52900 + (0x1cc3fe80d769b06f82b222d02bf15ddcab4beed9df69186e6a11a7b3bb4771f8add0316b17d9186d7f0de09150a15ec548aa03546e3944cc6836a6cfc6df023f5de10166231d73d0a72057d254766ed5d2a13018308f86e7dccdecd969157a8d209221e2d8c05daf09d14bfe078277018d4cdd6df82cc7f495b19853e494da8e38d024034795bdcac8e1fcd68fea5580daa981ed053bf7fdb256ec3d50c461bee75316b3a03a8eb9d2ac9cba77d52bf8144 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) <<< 78732)) + (((((0x73158a72f2f50fac0d22e8516e992d8cdf97f17ff87d73088a2b90af57e454cf6bcc63d155f563bd7ca25024b88028766a44ba6e9f7b310a872572960fae33d6cb03f05aa9e4cee2af1f299583b0c73c5566c3c3be7281414a94001089900cbe614bbfaf73aded1b85c5166f98980c0bafa41b77acd07144688133d459a5ce3fef905673574646dcb2c1925d959e0140017c0c27620fd603f97a715de501bb2dd8034dcfcaed415c8a1e6730951bebc9a8f1ca + ((0x1d3a4f5344ddb87afa62bf0c9d8698a0691b9e5f9ba71b461bd322a674c718a16e036723d49dab2373251f313b9f2e22dbdd9db3d57f7f7792b0d3300eafabf53ddc85c33192a29e09d804841ee64d76e6659dc57b67da12b4c91f88092f31ac408b64c7ac033da2adbd1632cccd36674f345e233342e725c726140d6d152dcfd1289ff8756dd93cc276f0e6de02ed96d712102612f71916b7f746deedd49a8620f377e9a522f5f494ef98eb0ccd2261fcc8f451ef + (0x789d7c67bf52c014e4c79b43c907ef8620a776215532203e3864481521a7eaf004beffe2d1adf537bc99cc3324a9ecf7415060aa26da17affe3340ac623910b01d9ad5487bd43d1ad51323425d79179e39eb134ed2ac1f05b9dd0f69e57eb84a943ea8c8240fae534e8cd1a901386d27a4d2117d1ca1d809a989a8b32c4a3dd7a89edd0734d41aab69c924ff60a2907233de93443b2fa7cdb755b9b1c356214c5fb578440cab68ed8e350f731191e7cf44b8e3e1b6f80 <<< 6561)) <<< 6561)) + ((0x1f96ea1e0777a9e97a1e913ee079f962eb98a23ef6e1ff5e7665ff3f88e1d5afaf36d287f00efd5eb3664dd9ff2ffec870bed6b22d8038ecb24acacb87f0370e5944af1bf1b0c861ef598b1c1fccb846d1a90fce2c328c1b75ca8d5a222da461dfe826926b6692c5a10f4a1c8e99104c973a781ca4cc893ac458cf8e25fdffd9788b57f645d89c0eebfcf1c09e8eb0bd5d4a9eb46a64ae4638823004921220f1d72d9e4b7b4c0ad52dc54a6197530f17c2b0f84c0699f278f + ((0x866714ac3811af37328d327706c1a90ba438cd62f4a48dc1c53f84ae8fe00884711b47affddfe2df70c0a7b2aad037623720430c3b0dbfc293f0cfeef9dece396c2295dea71c29d20706e704340aa4772069618ba0ac37453781f110f62346bcfd2ae1d79c5bb4a5b4fee9371e1e739d06fdb9792f85c2421c98e5b8f152d2be6e6a312590255eff4b335dbe73f1ced359d234c044f19ef41b52f293f7c878ecc350d6312f866302451a1fc9fe505c600d8095decaf44f2e0052 + (0x2448881ae8a221e41f787a7a9a2cb7a46bac43045a0bfb0db26a8a7d8bee62557c66ca0af38d71a60325d5da40966411158a305c05dd33cad6ceace118b44d1bbd94f70105806ded44263d8130fdeeeed050db2948812dd1509209e94700375a8f17cfe5ebb8fca63894932070fc6c1a68533a32d8f06a6e5d979cdc8e922a7455b32316ec306839678576dde5f62a346c3b5679a9c7cf0a7243267924ef04f9081f291ede5660bd66364edeb4b57030469ffe13bedabee6d52d8f45 <<< 6561)) <<< 6561)) <<< 19683)) + (((0x9f15f8cb711a24899c093d42d529e5819d1921fc51d96b2cf0e669511f8d774d0bb2c2edc65812ad358b40e9d6530e9ee071cd79d6db2a7b26f0d110f1ba827c588b226d26ea46c6697133811c54c29f506be97023328097c9e99f0c4a8c3f649768e03002f15a6fe869e0d069d2a59a31e4fa65b2fd29028b0b76e8eeefff961fad7fb44d2318c41ffb70949aaf9e5c8a5321e762dd9ded0c0a289d325566b60b0789305fcf016dfa2dc1acbdc57fd66f981b1099b2027871dc82a2db0 + ((0x2c3f76c053e7fbc22bb968d76dad59ed1b3d1d1a21baa160a9117c494705a2b6553b95a11e7f61a8c3e53935e6880721cbbaccab1f2abfa5bd56db2890fa42784e4c52e0945d2d8499434839b4e9d3ffe1b338a8f9b21957f2d832de4401160fa5c404fc10202794ea99a8a0e7235ad5e70261770789f3e04e5803bbafe558bf3c70a90755232a8e5d30161000258f5aad21e3ee5ed93d9497c4a81bf70f22d21569988473a79a2fc711c4ae4400ec156e746a74a40056b8809820d3eedbca8 + (0xc7d71f3a786bcbe2b3c0f2a938f3726d654d11376df54b82e7be0a8fab8f2fd5501ca24a3e99f345218fbfe19c1f7c97cfa7a89ad91efe15d10b237b1e274f8fbd7c26f3de502d186c269556f2fa7d3afa59ddc30ea46b188952fa9470ce8383082e8a86655a8a2821d3feae451418dbe2b68c0df9294e3f956faa9e346ef16ccb194c28a10c39e4f29d2518d6a22f81e6bff83a0f36f091704a9c7e131fc7a7873b3c9961d5934e9317e37a2ae54620518332f23339ef0f7dd727f5bef588121e <<< 6561)) <<< 6561)) + (((0x393dfc2a8e7c407080e797e97bf2b0702a481d208aaae5bee91b54b36c0a0a110eb91d87a87eae2f6b09bd67d54f7109474986d9f9e2fdccaa785d689c84893f8b05f496ae0f51a9a88c617f0f25469b40b55ccb84e813d2efdc54798683eebfaa57d1a173095f845837d69658a1f46925025b936cb2a10cedfec7194d8853d078be972dfb73730ff95139c00f06b85a6788fc52c72a3d5be7643f0d426100d21ba0b87bc59d1add3cb4c9ba3349180b4d42b12d54b0b6edc8ad62ba00bf7710520211 + (0x10a2f7db0a274a24eddee01694d7febff9f433a645591b165d344b5df94663588b5239b0411a96d44e1dbb6762216de54fad55894227b45c5ae83bb43a0d2378440bcd067fbd32c25b09bae48348f895339f9a2df10673be37120e365c3cd3b73f2b7d31fcf02d72cf3c9e36bbe887d9085958cd21048c10409e555bb69d7f722858d9aa35077faf2220d5a76dd7b9676894bfc7fbb727b54f54e285a4e40629137c5069795964168492d5f64d81e0b1bf9efdcba906d65de8ad46e2ea928d4025dee7c2f8 <<< 6561)) + ((0x4e7cf0045fb3ec51f6aa26c31bdd402309256b8b87d05eac12a13f1bbcd1412152897fd2e673f990d447ff951cf49e236e73afec64ebd051e34e2feba0a2d961c980dfc0f6ec573f0e3191453ad5b7c77463e64105f4b89c2f75b931c79ef8cdeb4836f24faca01ce1d5fb5f961098c15a9cdc8762457ef6fb2f56332e76f61f86f2ee0ef6ae73cf0c96ea19975dcbab6b9d941db3c862548b7fd63a3696fa46aeb6f9620f6058d8f09c19a1d7421cab511936922d139d755d3f5e8d9fb5aa4aa40b960af7ba7 + (0x177a2fc8a9fe6f7937e580b505cd51f4fb6b4117d5082d06af621eed60fe707e2dadd6766e5fe896042983c81dd732e823212930af613c1d60759c8753911106d1ae88d267fe51345641be83a204229146e511751f458f10116259a8dca976fce6932617fa3de8e49e2a68fa8618529a4a81e947fe2fbec17a2bc03e0535ab257bdbfb1b8804f42f71bdc9e4095508b5e9f86322949884f8c239fe6e5bf417c8a9f20937f19a3b75dd5bf33718b2d17eab425c922a4e4871276d40f6147d2a4e32dc75995f99e2a28 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) + ((((0x71f887b5e656039837953a62b4ddb01d30ddddf57be451ab1c31e0321b4ec312270ccde32165173c6b6be331a22ada78fc2710d77f95ce7437ea2d8a269fd2efd21e6bdbbaec3db8c3acd7be9d46da2864445fcceeae816b1ae7e6180b0690359e67a474c6afdc0a7b34af4c4eba33d3ea53c9acc10c2d64f1a6618cbc5c7506e40021abe38f20f2f97a8d38c3ac2434d610a20e8a2b87a9734b2bce4ce205f810844fcea9b60c8587ea96d13b66ef9d7976ba922bbd10ab1a710dd15fff599a759505b24d287af1a184 + ((0x23125b411a1dff2f3ea195e224f97e8f502835cba1b645966e4e9c377dcac7d0f0b95865c93d014c852f8f760037e4a9ba161f1b5712f987a8f6e3072d8836033adb343aecccc0eab9c94a46ce51bd2e4871000394a1145ef4e3e9bf99b06ccea9aad60a6d4c6c5583cf10f668706770807bc4317952f9d47666948ae6743d1f480652a00e653edf95fcb61413da385d387a519da52033a6ab48a1d70b3a6828547533989cf9cb6b6f7bf998ae5707eca2005c197f326a919dd9538b08bc3aa30d1f0cfde84fa1e5bbf9b960 + (0xaf1e979e089a0882cbe33449d5fb32461eaa78dd82dc6eea1551451cd64a0dde3cd43b5bcf22e09692802c5a880f6e25927d3f981ea56d6821a2d05b67302ce85558f43cfc980a780a6961fcecff83638152cdcaa7bafe4fcbc5c916616fc0e7c85d6ee7a29336267f3d15d420139798dc2ea97d4da62ec499fce6131ded6efd8e385de5524205955d14780f796c0fa7ef0f128cae81b98f83863a6361f96ad79f0c4d0085fed3915fbf28d45540bba07f2195607e858494af61567de174c5e83b8803f12c4953d16b3b3177854 <<< 6561)) <<< 6561)) + ((0x376aca09dd9467d8d63021b8d63bb3dba2f07d12bb5eedde573812bccc6e86177f3ff3c677f5375fba49b1a63314643e76123159e3bd0902481444b792d785ae7fd8010c44fa122ab97b7b4d3c180e82ade262a7dc5db0d810d67b993fb52ec189e4bee7e581c1ff365d71b7af576d916521569152625fbbac1691e5b28033c10d7b896c7c4ec8f72c8a3893b89ce1875aa17fd0cfea750b16aa365c2e4fc07cd422e4f0b50aff00a702dd0aec86dc7a022d4982879b1c9f6155f7293513041d011392e75321a02a2a328675f86c6ce + ((0x11c8045a873308beb9fc4a8381a8b915038f72599e4e0d45fe66d199cc53c95ec2a06a83eee22babd505410a4c4f2c7292e040157a1ebe7231bf4462112439b7d42638075f91b7e69eb73c7acce34022302ddf9fe341206b2c0b5cec84663ecbb8dd694a275a3f764a3803e168b4702925632d06337e17b6b866b4f94eaab27441fa8d174fa488578ec47710e619ee3d0c2f10b3f72148ef621424beb4f6d768bc76c6901bfefdc0a3389f509256386360b7784d2a0189861159e0b27f6a82a504a896e9a5f13fbadf4d17e0f94320cccad + (0x5c8c95b6e66f2912cdfb4ab2a66ec0983ba4595cda49c45ebf6cf1dca01318afe6ee88eacd8f47d6142cb6862b66797cf7277c3c4a8ec30299576eb26e2b57268dd296e036ad0c3067ad67f3cb0815fe228ff311bfac23a47aa0f83ead055240e44a8f5b0b0e196bc705a48a06aa669e0adab45dedd9c30129f6423fbc942f91eae65c7918c93bc298cde84efad6048fc45263e988b0f0ad98e52af4cba8d59dd5f4a6dba083f257a4348d887d886be18a87b59ea24e98ba2a92ae97192227a4dde34fd271e6b75bafc39cc4f0dbe709d10690 <<< 6561)) <<< 6561)) <<< 19683)) + (((0x1e85340aeb1bca61f8ecee1124c988db822565ea314bf31440aeb989ad522995c837aeb50d4047133382ec93b5ee3f0d95a5b20a9e320d9bbb13f2e791cc52b4d947341b7fe63a1770dd9f9306645c1914d70223855807ca262a1b31dc088ea4a1ab0182e047e40de1ff2c803ac994f6ab2aedf2703cd9e600b1298d8f2550da236921c3140db9b3792c7e5d58584615fad2fadd1a34afdb0c867dae9bc4d3615884d6df999975c2b52a16311c00f83be521986ee7e75f5d6ba85a6f570f9c56e508789bb9d1cf7a337423867b319dc8dea8c2e889 + ((0xa33c3425452cc2a6e0273c7fa1cd126aa56d6d9a71c8c5b49d4637ed1d541fd6fb43085d378dba6737f671bec00b2c10908aa06ebabe3af019eff26ca67772d66697159984ea11484af9787c9c1debb2ca3ef6499211f7cc402924103241de85c2d2fbd2922e988ed2c707f668199540f104985faae4941b9dff578af0e1b196731cc57f634494fccd828949b31637991f9132e6ec70fb6a72eae359060e279628283d75c33f91623c2a85027eb8937c80a4ef61c5c0952afc0a00b89ceeec8ff3d89f417afc1cefbf192c49c0b29c29b30f5216c9fda + (0x374e26f66e113a1814cd05db0170f3f725c97c8e34ae71235814d975b0f7c6f641b2c3b143736aacfb76deb2a5c508bd6af9cb5d8cff0b4b2576b30dc74d0bef0e6d3d760dbae2a69b5283b16d2731f92a2c8ba077c8498d7af6c36034cfcdbc24c0ec7e46186ad743172d326facf830a62d1c20d21a5b7ffd724b6ee845f0d64a03f1552a2980b7d0b623dd02c68f28d1a95c1edb97c34c0c75979c2f58698a3cc274eca8b36c426a2d00fae952fc906067fd531c80e0e757082c2c3508b8741117acf7dfeb93b5cacb47385d6cdb02c0ca169e739fed871 <<< 6561)) <<< 6561)) + (((0x12fd7b36bb9246c9900d20c4dbd4d9767897e97b19ebe7d9b69f4a6f3bce81f26e22a143634c149f7cf81458e54095e3964fcaf21144af9206c10dcd9d16ed87562836b86041dcfaf0a1c6fe5adef31e5263d9225fed451c2ed1bc71a104141bb84c5f5c12eadd9ed0440a1a35e05bd8bb1749ebcfa20f822330d0c39ad88eef7977a59fd33aeaf2269aec8c5b7394569f1a77c8a1c8c9f34b63961565eaada1c7969903e85ddf496a95d9f5ae5179339635b6d3b189f04b64c0c10485433968738247d6d74a48d8c61c94b65578af03adf14fa7f755f5f57c340 + (0x69b9d285a8d68b1c140c00f3d46925ea74c17aadb0813431e7ba1b5422d29be6b727268e0bbad614ba0f9b40673a5a70431e135a507c10c2462509fd88eb41235056fb7e7034914da9aea09ab804d2fbc421b060d707666391fd39cc5879f8bbc526a283f15afc8ea4e547fc815ffbf4b7234685a3d44cd6b8607b10df68f0f3b1e3c22674cc026b2e601bde05f51a39b6b7260ba9329ecaa4b4df2ad5cf3c8fb3fa3007d193e61866b3403c94ba601f6112d06bc74358e59c6e426fa0bac2c776321b870638ccbc62fc6f9cf312b1c80bee835309ad5a877c54c8c0 <<< 6561)) + ((0x2547080a66a84d3d9661e625f27f7fac7c9764d9b100318ee91a5815a28c2fc428dd9014d412359d726c583011942d15413ac95a1d9472635be44af796f47e8bf4f1d4ce252f730c817bc9a581d44e13e3992b6a7cd1bae723448c47543bf1f30e77e4425d2cf2fc0a1736994d66574fa635f392561f2e2f2b759678f52ce6920f6cc8a61d419bb5a050fd3ef1222f469603726c4b223b12acb4cbb6030c4c44ef7ed787b7450893ca8e32c7fd107469db3c89ec38ec10fcccfb112e0d171bcec17c35581b83ba61acdf8bd879e26b7c7196a1e7e7cfe92926dfc4363a98 + (0xd5126fc08d082ebc90bd2b416ba28939938d0d632eb2343dc692f24976033fb11889810a5c05b625bf8c9523a4de9fe704f0d0173d1a7386d04cba628c9f6243bb650b28bdb0bedd8a39d9a610ea8b2a57f0c9412d75894878abd2b35d9591d16f6f580be524267aa5f14272e60286c48f5be950b36e4496cc5b01adfc7bb61291d7105cdbf3c207eda37991e16f7fa12c7415f2151285857d703c051e466f7d6ca92a792f8aa1fc2c12ca1bce4410acff3060918cffe1ed8e1d27f425299659533adf7235da8a6a820cdd3d6ac3ddf16b40abd05b83096327c445910ca2384 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) <<< 85293)) <<< 164025)) + ((((((0x4d1dafe17ad63793c78c78cf8a315e7fd604ab4d4f1045e280354b64de95ffa32d59227fe5a37dc3aa91dc9117f8d16a08ab17cbbe57fd4f3e91ea00ff934ae49f1e9158d830f020612e79e343da08a8951bcb91048b73024a08cfe8c16fbda392951a79d58b9f7f6a7991a73f62fe3ffefb6bc9607858929e2c83ab20c18b85cc2542b2fff73bb9a22b6bb1c2f9b3aeef7ef3c9618512766df697b4434b123a8db7b17f75291340fe95ea4b2fed21fb91e1a257af1d49497b49f0b8eea2e506713dfa741d0ddd2860b3d119a4d9e370a3c118867aad1434f77c2080c258a14a2e0 + ((0x1c46146861eb5cf58eaed4279d4786fe2549abcc55862da6dda68d5e635e33326b20a1aa4e243e890b8a4165743c7d4f739c7ffeeba65c3436f305d823f1d9ae6edb678cc26c98d8dfa7466e43a7c2d5bc35024a3770037f33878eac4d0c2ac0697550fc6f37318184d4677c30e873192d64f81ae41f9758ea5b254f7a480d750f1c8332542b2912cd230150a458be86c892a59376f9da59036fd19deae866446e8c4a7e1aa29e30765fc40229a51a27fa13e8db28a8681827f6c74a5985096a93dc84c21ffceac55b39e7ae407710ea5a0ff5258bc69d384e1617c717fd4f723084b3c + (0xa801cf5cb26616e4e003a421f7bdaf90d38a8ecf19cc5bad23b33aa7f5848b6c41b749be2f168b83c869d2536afaf80317d4a74f1f5eba3d7f86efb79da3a892571282caf04c6e8878fb3583132df04291a5fcbf6f247ffc396cdbab0fd24b29b93dc82bc1889db914b767e89ffd49335963738f1a7140e6bedf76aa9b679b6917c54af97cd1731d7ba44d549d51788d546bd2143873c7c4e80c0eb3817c24b959891b612b7fdd3bde3edb6c5b5a12ad4c585d5008b60ae15c426d7f53ef97f20ee40dac0fb90be1278ed5a9d694f05d1ae8b7f3f6983c4872e47fc29cc3666a1157b16040 <<< 6561)) <<< 6561)) + ((0x3f329b3353664de207b5b49206f8be9c53e99de5a87a197f58e7ea9ddd935f0fb3b4498d7205e2ea744a691d06cab0635b39ff6ff8cb306114650150b4da7f995f9254fbe3dd9ea5372fc89cae9b74b2c2d1a20edbf532d91d7241ea4aa67ce63d29b46a31f13be95a50aceec0bb61e332f5dba59d99a94a134985a635505ccd646cdab27144f898a1bc6dcde5c2b9944f52c79f113fe0360e5ebdec9fdf8b71af74fc5382d2aee5dec4f691f19ee9a3a2336aed8b9a331161b0fce7c4a93a50512044fde626fcda5ea00d4cf6ac62b5a9f4021e5f7bceccbd5f7c8adfb4860a95b3fdb91b04f0 + ((0x18138550a0394176d3dff0301d7849f25fe0a16a71c7ef6485eff773566a3938dfe05bb148e154284e2dbd9609fa7e952faa85bd22b3f8e3925bfc2639409f3eec23168b922166ac70e4e6e1e0af3d26a026e00be24b58ad74c35cfa8228556b14072c642234da8417f83e8cc61fab0d0abe733db22a19b6f9470aed5b19e54d03354d11bd6b0a9b433599bdb73114db4083755e8223441fee91ba022cd7c2618c5eef1c60b2bf45a7bdd609313d625567306bbe9f56d4b501011737281f97af8fd2dda526413062615f902c1c82a25ece357304a3a7f33a5f705a4e096e2d202e4bf91d310e322540 + (0x949e9ce1e838954f3425a6133191786bfa19cedc99d42f77cbc211762190e4612c79eba3831bada8a641bfa8d58d25fb521fc8c68ec12bd438b30130078834334545c9008059a68c3b5806e7ee3b3620992aa6667f769fba7e9b500048f8f27656870e152d1cadc642806a5ac7b3d0d332067d7ab74ee7fbb0cfb431a88803796f46233d9da6618b73e843b3961ff5a0930ee208cf93d8cd22c4e6e75ad14b6a52c2dc320517d77d22c7995c19cfea6a347fba18aeafdb4c24d98fe781a86c47d2f1b60d46b91beb8fe4b39d41ab18215b1a0c7830838012db43c56deea65233b8dbf25329aa244471194 <<< 6561)) <<< 6561)) <<< 19683)) + (((0x3a0fbe5556d1a1dc51f964f9f946d4ef8c216690e00d66c90b20215a5b1124ed1c16d6cdd331a0cba4484295efb2f7cd535912555fb2e0e1fbd8b7c48ef920fd0260034371ab4d58ab4d759fab5bd7052f4ecf561065feffb079f8812b092063b65fc4c53db4ab6046a2c325ec2a2d76f041f8f8d48eb54db2c0e9206798cdff13b2257652a648dd7d379c48f5c09d67d8f2eac44f0c727701634027c8944130634af00174cde9e45fbf4ff921fb5ca4c73f108004f35bab75b955215970d2d3d823c3b23d2f0fa9a4d25730f2047fa452f5a973a412e25f8220f54b09e26b4206b4070e8ab291fd701b1b19a + ((0x16f7a69e6bb500e8a62ca0d7353db2344680d1d0a3eeb7bbf0dc7f3e134ab51fe8bbf56197c3edb21fbb96aa77b4e806ba379e7633c3e1dd5b40443dfcd8edf007a5266595cf2bc241bfec5cba213e16cf46ce5033098b5458ae4f03e9b147e8afd084cea6f98771f0a486577e7191406c36210ad80ef6e439f74754826a901bc31e0b8f7e95b5928b102063029da760cad2c53f079eb042d6abcca91cc5e37258e7fcf17680a6f98ae1865c0a3fda2cc0df1e2701b9061d7d768dc24880c470e6fc95b7526784011d40edc735d9b807c7b020a3db15d914cbcda942f69d47ce89f862806e559d20d2844268060f7 + (0x932cab121fba4743ac5c97d3d4e4e693b6e6f179783158967f68cb2f7cb4ab79387ab3d95a5bea9db7536f91f831cf444ca359b463ec8d508e2aba85379e051841b5baa781097a1adce7060fc70261901c113a85a8fa8a53af8e1302ab0e35f2e272d6a3d0bc806f246f7c9b578fba9c496ffc3ea0390ebf9535af3a3209d52b709a3e703d35fd03fe3ab28088e72a70a57f9941fd94d1a734b81843c55dfdb5f8380aec50402fe9745049c039399ee6423d43a3a836b5ecf164f10588c1272422196c22f84903e6038d0c573ee25d0a4d124e70c9fb0557a882e7f7a6d2cfa35dc56ceb48c77558b598d750e2dfb760 <<< 6561)) <<< 6561)) + (((0x3bac4b4c1917b1bf8f0c4ffa92e57f3dbb578c2b06897e0054c135569273936f5d007e5196604e63c746f57687b76d38222023decdec461063e025abf41fd8433782b8fc6ad8e6c758f6ff3b3db2b8315a2166658b2c85f1ad5b2950b5e1555e2b62b924f38af510d87fc86ef46b090939722ee01b4f1e1ff72c6fe9e7d0a2872ae38f22c2f4c66e254149ddea681ee2e5f327dbcfa0686e9b201f6813cddc49e5b4232d2e54dc4ba03bbea887b3c3051903e96409e1c38fba730ebcdb729ae4974d6a22946db8f897264556f5c8d71b1b95feefbccfd2dcc174889c9d7b9b340f8880c05e60efa54270103c7d7b2f4b223f + (0x187e1d0d4859df4af68234cf29ab73a1a57192ca54199eabaa0f91d6caa73bbf2d7073663ed05fe27228a5c553e64cbf4da8e9cd44ec54f05450fef92d079b2686a1233e345e47f66b253d63c1c795aa29cb61c1648f5df7d68430075dd3b8d16ffd78338e8d107d6db82e58905629a9b55df20fcd261d3e09b632a1d92b885421c9d0acf702f11532511b3cca04041b0c244f00d4dfa0e5d9d13f9059cfd9a4674b54c77886dce0481f126a5ebb01900143fb2df0a88098a59651f6eabf13c3fb948a0cb52f93d4a84b4a899118e3b2d3a79100cdf4579af2dd3291912031de18033e0ebefbaeace80932c8ca74fd11f33d3e5a <<< 6561)) + ((0xa2d07235eea8859be10389feb2a204dd727cea6c67a0a49526448b074b62d2ce551230ab12d7596d962c7194345ce80a8668c355ac41dcf82005003f2fa98f5875ca90ce15dc5e9265a1e52b400f0202ebf1931e7780921ff9f3e04609d18bf9aa5713191c75ba97ffdea47b6d76aeb6546d32b9e7a44b0d95ce1d09fd9dddd1d094ace2a0386c2c2ec2bcea1a3844bb1000b7ac8eb2ecc165099890f65859a8de0a0ad2c1a256ce8eac1a9d0a1016a2470335273ca0227500d766d59b7878d3edad1af1a06ea94ab1d656fad12c91dd933273793c239b52d17dbf66ddd528fc2c736a78915e08a0a41a30815bf04d893f171094c29 + (0x44776184e8013e66d885d693433e299e5c10787d889a10fe209330501487a7934664c52aeec1db70bd0960a233621e27419f2b3879344599b173d20eb2ec36712747371696a60d76ab824418496b7e4d644fd5ed41a3b18821b59a2f551233c6e6b53aaa7e792fb4bfc8e5079808184ed2d9b6dd235a922854813eae99aebe4c4785f8796d0b2d5dce9deb118d38a7f6d7c00f6025b1501b25903289698262464ec5ac62d28593b77a2cee53399676e907a0abc11d89fd23067ba479c80afe70368ba66837de0e659b20635143a4236beebbd29a34893f930e6d9cfa644841052734e7d4168e21cc4ea659b0690ed0a057cd2061dd21b90 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) + ((((0x1d23a3dbea43d9a952d58232675e1e3999ff9b5d969718718cbe63956e91fe949284ae670dd8560ac6a7a753e5dcfd9ca0cb281db10e8a9fce88ce06d01d1bfc46b1bd7ab75bcc76fa3ad506907dccce9fe3596629b04ace559db769af6ee5a76009e804c5ca3514c2fb1a9e9e0438bd34d5c4c9f57fee5fc40cb269ea9623e7d3151741f491cb91233534b154dda088e46d931354388a44546bc8051559f48ffbdf7fdb55d058e39a912233524b3c1c008555fe5272b9e5a76b399dccf815fe84844700c806584e14f8eb4a837cdf59a21aac4d72ea80772a5a616435df71916bbd9de713f0038f6ba2fcb687130442a29438e192d72b47c48 + ((0xc8cf2d29179cafbad17c5a35d48c29f5cbf6bf09503a1701c90d3b2180a5832273e51b57181dcc5cc6688946b72cab143be275a707793544a98d6baad2fedc0f046df02644826cb83fbc7b31567072da209f904e1b483fb2892df114aec564e84b70ae0931924663b89b4fba501826285dd138471adb2461eda1934330e10c6dbaab01748ba537490bbf6c461b7ee1180a88f5907a1f03f59af0a012b9e0fb34aa1dca3f6311f9326e79d018a02a25b6cb067e9deff7d7e1838cafbe6b16a6976dd12a1dc1398e108c9a73539962920804c061ede66b37cafadb913dda9da6473bf111da4cd3ec4c4b9cd2831f1aa1dc51951df015265a5d767022 + (0x5785faa5c1f2f8b2dadb78c9680182cbeedf007d1cd1f89ca8b977e519cc0807a77cdaf065c88b1ae4c89deec9a82c8fd3a82ee445dd818b39590c7429108e7a7ca596c374b5cdae8872755cd93e300eb9fb270b0daffb45763f77f0cca3f7844f14c3cdab12241efe6dbf367f500c701fb3fabd1f615c4532b9079248e49d07fc908db634355cd0e6c3722235291b18fd687ebd9998cdff945086170a06d45c399f476bf0bc407ee639e108a15b0c1682cce0d73b1f93ee0ba5256b164fb689d1b10f31d7a2d8144fa53386bc4d6936101ee44a9b38830d82d3d6b0ec7922368a322ca87db51243b4ba2406a9699b2582442bbbbb3cad4c1bab6c90cf <<< 6561)) <<< 6561)) + ((0x26999dbebb3a4bacdc51e5e44706bdbeef30322b1bc9c81bba3a88aeefb29583a6caf348203cfaed7d9e31546c10c8c21cb586d0300f52740dc11ff410b4023e3256c957c2badd310b6e28fe60c0e6be6987a85b3ec8332d96545d27f0c8fc3dcf232bdf48f44464aaf831a84d6a008d22983c75a908c13403faf9b762ad8fbaaa3e6e9f30e65e0e0cfe542ab1bfff6c5883839f2956389eb42b21b2b0ab439289457d483b06bdfbbe20404c5116314d0e2142bcfa6ff3433eaa775cf1f3db3060c2cb296756962b907da449a4b0aa92e1b710f1bca71655e60420c23ca09c009d87f065aaae8ef3b760e5f73ef50302742e446ce61794de1092bd2759da28 + ((0x113976f6bcc3c3e1112191b24c7975bf6ff3b09924b14c72849386fcc1cb0445b2892a42f50fed096d4569cb870a31819dc4e9eb8935536b99865f1eb7d7a5905c3689241572d83e0f6179dcbfeb3a62744865a3efae2e8120363648cc19f39de6d79135f4bdd3c7778cc399978d6befe1aa22f0017808d5932e6bc2c9cab4abe9948617cec0d6580270d55ea38fc654653b4a29f331f01bc3112c71099018bd443a08d746cdff7ee398a6720864033e5971182c0d202fd138d53b4344261da3deb228d6dd051d2278019e3496cc8cd157e36a5fe3725edce4304087a46c8afdca7d843b0c08477220c319fd9b3364f834480db29e05ed9dad5f39e8b17a548251 + (0x7c6b5a458a3e3b39407ccdf14732491c616eaf2c127cbaa3e41515689e0af79da42e06b3f667b91b00d2307101b6b842afe337613b977f5de6dfb247c0a43f432f8861397372419df1eaba08ebc3b7407e44635a848b7dfd005e20731096e41f2336b3b2f530fda5dad7ba1844038d3eaf977bf639547ddb5afb2933e3c02f9dbaff6591d7495862b9aade26a6a74f5e0b4393ca83ec83edf01ba2e4f3bdc1f4b9a0df453f03643019d68ef6fff04d21fb10708df3b40b0e62eb2feb32b21aa8e2a0fa78ef82ab956fbac24463a33371525f2110b375ae7541174715c89354014d242ec028139b3cce5e500232a6b08eac5658f29ca0a3ef635d091a5b268d5e2b980 <<< 6561)) <<< 6561)) <<< 19683)) + (((0x38d36083b1b945be91695654404db02c4dbbde76d15a0013b254f348ca459e154df7bf23b330cd3ee5b8c43c7ee2b71ef1103b58a81be9a2c47a040fd64e8b3377af1e0c04a68f0c250d2d12eb7b072dce564d56aee6ccadede48295e23fcb01602c759cc072cd5bab1348be7e99bbd9b08d17a1ff509f7c8bf976198be83e7506745a06a9754a293f5a214577290c029b7d9fcd5defbc7569d013b0d0f2387f680efeaa652772dd63d6c03f8a4813139f268a214ba643195e5c9944f54512dfbe1b9308512580bdc79661414e88b8d0d3c28e76ad2bc9868d0bb0814e103cb11214dfcb45088b12671cc11c1a2b372d22887672de32a4f7ff44485b4151b57243b4477c0 + ((0x1a413509350ccd7d381afcef6f245116130083c69c10e3c5337d318f72d249e7c7ef6242fbfeb99ccaaae9a7ec69e874c2642fd5c50cf03511741a1e1c6d227a4258e6d1685962d3f12932d182b87f4146cac7f54c49141d35425cbc0d56fd664f03ba2510e8dc3cffd413ab5faccac2cc966f867b27bbf956263f8051b56133381fa89a9155b4590bd9911eab8f12c6a01fecf7d11b72ccef0a422ad0029371e1385846d15be5767af7249a3fc5833fc4a5c612a5a7d5c457237043643b7894dd8f7ed3ee202eb9af206169d38b4ba71de066dc128759c6dd5686b2cbfa9c10f6512b2a08489a5f2dab4d5b89e38fdd9f9881cced3f9dea1bbd69c69352d9c38f15d5214ea00 + (0xc45233abbf24fcb232ef257aaf63fa7ea01a36e8cb9e715b7994b023c2bbf61c399e24e9fcd27981796699f3387889d4c68ca79d555761fd36701a17e3c2aa59a1650d0224f9f9353a6e870f971c930dd953741a738f4da73fc87f72f86059da85786fa3bb7e6b96d063bca27338ccfc3f9faedbcb40db21f6ba6ab24b3dc5ddfa5eb85b49e100a64c30c759ac4a7e47e4d5dcceaba5c22b21cca28b1a6a59e417d3ad36f083c3b81fc57fd64b545759f16bdb1e2008f2fca751245a931f6eace803e3a1771529ab003523ac40993e77b9cf7f57a8b86eef59d39c606b733e3fa6613bdd1d936e643f7a69bc9232ef229d0ad0f1787325e018fe943a9d2769f643edd82f9f4b2540 <<< 6561)) <<< 6561)) + (((0x5ccd34c95199d6f6fcd0d2836e07e2a90833bcd8824a524026ad1f2879909708d3dc6f4771d05008f65204ec087746a3cdc5a1e0258fbffb9528664d92a339ae7d24b452556b746d795eab3f38c85c220f48ca194a14e289b4829d828cc9494e5c0fa26fd5bb77fc5f57b54bc8cecb3cdb9332a876dab1e5bc2ac911b156f3c5dd38a459856dd057125ed8e77f12ba64fc465ed79d3af52b460cab346e5969610bfe2f9b5815bda5359af96f55f4f7a78aa7e3f3eb3dcb4ecdfea99bca7f6cc43bd66d3a5d1e58427b5b4c80e3092b5e4187c63c12eeb931f0a29183aab7fa05862581a32e184c2b9aff6f2e02bac811c73f315bfe0dee193329a48e35686219b1eb482686d59af5a760 + (0x2c5e119cc07934b02a834574f039ed56e5ce5947df452f34f0f17cf749a21ae58b0862b036e64eed172499d13768cb9de50625719de7eaf244e402f7748a596a7ed4c05e4dd9fac3f410abf293f3729ba00fcc3d533f4988144731669e5bcc975c0e5274f52068bfe6933c8fa6692b3069d43ae44283929684a630c0d1f8dbb83bd9bd6d1d82cd4e081a1b277ec2df6a197eec3ce6295ec957a548671ca5db381fae37d27e27269010c60644c1240613589faf411520398f53bd7477b5e437039779c624f73edda2251ac3d68017dd9aa0dcddddcdd703a763cd41eb4b48937441de1c380ec7bc6997ff892fa39d95bcb1fc09b58bf528eccdeeb1d1e1d66783151bb6c4c9715f77fb3e5f90 <<< 6561)) + ((0x1573b29451987e13f160e6333291ca84683d567cdaf26e021d80f633de983125003cef8140549894c63c3a00dbc78d3bfddf0cf46b73e391f749ec8989f6b68efa2a80456d97a30eca47fc6d7b979229b1d8e70308000a591c6078e463e06c9bbd7e22a58912f87fe3ed72b41ab9867f4febdb57fefd0054f054ac2d3994aa368ceda81723d44d11bf0f144da3c2cf23868d4fa997257ca0bc8e793f4df77cd0348a75d59d75bfdca71fcc341a8acee7cf25bfb4dbab851449c1ae5b0f1e26c38bf90511c6cd030a99f01582414fc0637e7595ead7338d6695431d55d5585a88e2f2aaeb1901b55b5b5e988b8084ea18d6160c071ebb5981db01352565ec3f5edb2fb84b8e195415c45de2573700 + (0xa7d2f8580569d91768ae85109606afc3f1cb218bc15b9ac08744db63df20a2287907a73a1e9ca02f38d3b516cea8000e5e4e8e1b85defa5dcce9e7dd0d461fea082f7a15b70a6aa8a05bed14ac90fa7f9df0249ca79b991f5d43e7a9d17a360dfff61a1e9cc277e9e2148284edeac7c1d0c5feac7eddb8088a27665dac2dc6b92a2e29458db5f23dcf82ace534ef799594be8ddfb21be955ecc4f63767f709915eb73e83668a09040e1bbfdef53943f459cc2d48442957c5de01c1d09637edf010e4b9598b82c4bd52db3a16f0902662db005cfc297828117958ddba320b1e80d0ad15ff729f3b65b9b6aec182ef4fd09837a82e4d76dbbba1c34828e4a1b34272dc198a153ddb5c2c2efdda1bde7d0 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) <<< 85293)) + (((((0x52fa3f916edf4b3c47fa4b429f69fec364881c48542b4fd6f4bcd4850161e0a34654493f2e54df61412c2a0e39d772648c93fe08ba4865bc89e1e26facaf9a3cec4b0ec7ce2bd8475115a528b4d903e553d6f62d83258a8ffdebab6ec0e34eaeccbf9fba0b6b8846bf1d781a2d0ba231c0cd69424e1b9677ba1c75889b924cd0e5388bf2f7df035887615900128f8e305ac923bf68198bd5ec9ffa0dc39b3f5c268bfa5c5bcba8e1c4e594f779836c9da9576de1933f65da15f5d02864fc7c19ebb812dec53a68f9250fb222ea1937cfe68d99d3ad5b7878475e77094212c6386d764b92a660b94b4fe122f74ca3461003d9440f33732b95a8a915c8f9f0fdc9ad6f479eb059b6c08232d272e4e690b6da0 + ((0x297bd9607728567dcdbb1cb2ffda7200427c61b18533b0511588e8953ab2e77e46291fb0c84532c3548b4a159ed88e855c74a46975f5d63e127dc5595b991e1e1255c2a6f1fc64df69e0a9515d468bcd7ef8e844f4c6f9a19de24026f2a60464b32bedb02b77f5698c52adb289931de67b2d2eb9aa9b9034db69d61c1773728404ac8cbfd935daaa57ec60eb08f391c9e78ec9fe68b3cdb8b930c6fb14d3ed1c87b7602a982c3eee7b1ace98db91dabe2eb396fb581cba47c41fb40637e57b11af0fb3bcccdb629e53519a9cf06a17aa839489306482401773263bb0987a36f484b0cc9615f29c9598896bbefbaa3b29c6a8e9c9d5a3e66095a85af49e42fa92cdf8c269c58793844f896d0e8868913fd6f2310 + (0x14f81c1a5ffcc6866223faa0592a1e1e846f2beb83febd5b570f6be4b208f45f649a38de0a8b21ce7d2464a353f5fd6b7dc76d3fdc6f0a471858fe75e69ef80a6a06be0746139a1da6e77b5d59aa5b516b368ee018ca4ad8473feb993e63c08a366a2d64be55bddbedcbdb2a64e2e117eaa9a93b5ad79bd812f689b507a71802d387dc42215b3cb8f0ffd649690dfb90e7fadb8cb6062aa0efc1500da958d48005ec9be444377e286eb611d6f3025bfc2074eecff3b929ecb2a869a4f516e41ca4267b01ea41d14abca0796522777a77e7cffe06cd5bffe7527e2e54be01a6df8e693ee2f169ab57dc577df323fddaab5d091ec7744c4261071c92285d17facad62e844e802a3b7d3edffcb966fefb01aaa7bd02e00 <<< 6561)) <<< 6561)) + ((0xab75d1caa7fa9cbef43cb7b5bde9b62281b5d88c845745bd8584d23b2b80b667a6e717d81e30effd8ce03eeecbe47b4b73ccb5aced4b4414eca4e076255f1ad010dbfd96b20b0ba793309b47261257a2f9abcc0f3d31ade4908217ae4a3354655ba8447773a79d84d460ede7bf4db1fd2f44a1871401639c47807721d0f578d5275bebed66af4707b78f068b245f1c930b5e28fbf1738f60ac577623c636c8096926300bf3f8b8785403ac670a87da4a6292c9e7a07a7496c0bd1cec993debe0a20feea9e5bcfb431a7cbcc8a027c62a700a8dd22b0bff9076b29aca170b179e862a0b04cca83d2f50d1c922e230340b92167ed3c3af7f554dbab050a8641cace66264a62c80ba2c8140d1e060b4142e59b1e0de918600 + ((0x5895ab3088b3696909a9aaccfa6c0eba07d294201406e47bf9f334cbaa0305533829b98a9c0dd7ce30c17c1df63d1a36a1046816c5dbaac182f425264d40918034562603dfa0e15295128ffcb3e45a36b7d96562455b43ee483b3f4b5411a37beb2393a42b54a367603a3119dcd9cc03e0d5f2e11a0437a63e087658c14dbb7eb13cb6df089c4037e2cfaa647e1ed8ec9c1c7868cd412f34f2f86c835a76b9ca77aea6ed2f4d7f6f62311e1f79488df443e3e30dd6b1fca2a9647d5ad10a6b4b2ff8944fdbe07bc1a7c784eefb824cbb64d01be3a5b9f024b25861cd05feae76ddeeb4ee8776bfb6d2d6daa9f95c002b13ccde80d444c75b6a318e4311618837cd81c5d7422fa0877953450a1bcdc1da34a544e769a57a1d40 + (0x2e4410eb144089a62eda191cf8fe61483910a128df6a53ab8f5bb9c62d2cb8f1f960e0af0191ca3f472051c3ae68cd991e30b658c3e8d398675179578deab0bb3d31b3a96d353d41c8b8f7d60aa8a7b8c54e2568f82d86caa5c3bbe293cbd88a67517fa41ee96bfee5b2ae2dc3f3cf6a2e8b1c21584d91b821ccfb66b21b87de2ac80be573cefe69622a0a506eac2213fd787de0e2560ffd27dd321cc6c4c2b21ed3c0c72681cf94038529f68356b6d954a5df62890603e9413c850c2a3f37bbbacec6a20fb2a16aac0a5e14b8b542fc26ca2028955805615fa83ffe8be57c9f840d332ee6188a81365871cc78b4f4d228bdc29283f21aefa1adb1384c4d089cad05509e06986232d22946f04acffe5d0cbac49e624b4c624904a0 <<< 6561)) <<< 6561)) <<< 19683)) + (((0x186cf4464efd3d8fd5318351d9f98567eb69351f4dd26d0612485d3b5fe513a8fef6b59d1978a76bbe8c5a870ae8b55b10d068cca6eedfff6ecaa73abfb5b1c770f6e20df6416ffd292cd16bf8c4ca333195bd7b1fd0d9c4ebb8278df8d6b258532cfb8aa37446c9e3df02693105d939d6ce6f20c61c0c8f547970070ba4acc10da3ccb4e76dfcaf8379c0f9463c0f31bcd4be1cd38947b30c9559a14782bcd1eac693dcadd23fba1bb1573f3e2cff53abc0f8784d496e461cc7440734ccb0e31bd8d5d7eafde3f20cc9bf41835d9cc43052a893398276e7d044b7675e041ca846d2a7b6fa6181d4985d0b4d0f25137c6102393ced0f3826d3e8cf05f92ee1b5011baabe419bb0ceb9c891522c3dd2c5e89eb956aa3fc3df1b384c6600 + ((0xd08c5bb35f6d3b4e3dca80db1d1b576cc8f58553aee078da1a44adff65058323aed5e3d739174f04df5f3ab4a06b6f772a870eb0b90809a2ba52ea6fc381b060681d9e845c51c350ed3628f87c420dcc32505d0ad10b5138b49eddecc5a72083e6d19e07641623130017c91764c32bfe1c68f32d7253eb59867c4116b50bb1127e0b7db46e7a0ffac08af1b70b3e8acd5a12d04084e64413abcf89cf631c4525236d58019c40d913a5796289d44867efc470d3ddee28c148ea7422e1d9bc02b763231bc7d86e8774a555733315c8ec8dea5272f0cbd650aa264da9c1fb40687ba0bbd006105edf0a4ca96d9b5d05a76939585bcfee0a59b921c53d1bac31ae4e3a5eaca8ea1d24981459401590b5f0c5e5cd7c4bb2e976f3db5c00d293620 + (0x707b312698bdc95c6cb9c45a637468b0315e4a72637170fd5d83465c6473677fd6380a80d2516adebdddc00e7a6e535b4008e85e214b7a263de76e5eceeebeb184188321594491a9146ca236222a7999d337618b4037fb4747cf02cada578603e14ca8137d6db2598ff9c3657da6c1640797976227858ebb8effdeffd566aac04899214fbee57adc9f8cda690c215086bccf9430a5ef81a92fbd26a3a3bb801278196ed6e95f0b99d8228945483e3c2587076933d2b4f69344452dedcb58cb28356ad71177ea08e499fd968bc6422a4e73fc6099e83816072af20b076c6c5bde191146ef6ca2e74de3e107c712bf18a802138dbaaeb6301303a1e8e469be9f3b8e86eaf2f09112ebd35d9c67751e95150c668365c0a33aa6962f0e8b4ece55f40 <<< 6561)) <<< 6561)) + (((0x3d506e31667afb512924f3948c487c01877d812690cfc1eae9ae01b4751d8fce1947adaad83e4a87b8fcd4ac52f776c80bcba134e5b2c59b75714dbe1908e506f6e23ab578f9cabcec253662e8505f86a20601f7e54bf7b69b99f6bbffdb968e826c0e896c0dbea776779bd78cf80395803ddf083e9e30893c5a5bfa32f9e550d3a76690744874bd1542f1c1e568ec3da96737f80e8e04bc482f8510e2482431b667a102ee047f5f129a26b15507f166ee86bf69c6e79105ed42116976851df0905db2104ec6b68896a685751f62c6105a1b121434caca038bd9238ede19bcd29b35070f1eeac4fa28293ecacd46bf818bcae5b2bfa4e24b0daed81ef9fb5b43c7f425d1b1e1c57dfdf4c6846b1ab81bdc13254fb908301ffc99d9fd1d43950d91560 + (0x21c6fdc28208925565ea062d5357d8769a6ea3973cf7834740d98404b4759963429f248cba59b550d9caef8307e1d654dc04db24a810f07ac2672bfd587359972368713f2597aa51db1c5863fecc737cf002622befb1735ded7e62d8fe9ac13952f9ed0025944df6cfa2f73d2bfeb1e0d17bf63a72d6c1dde91079af491d7b17baa9900b04e2a95c701eb1cccc26077be81b7d56d7246888065088466639bb13ed516ce14ec3f5a370ab47873b142ecb415abbbb953afec9192f5c0d6645dcd9e648f685f76dd0e5c587d0025543316d45a6d627440c02907821a8af60d9d836b22a5d289a8e3b478d4ee1bdb50463a3e3d09b555f381f5b6308e61b05469e1d0dc179822c89e2e07768152b995153fa391bcb5be8cd007380534337f1b6b68c2787b2a00 <<< 6561)) + ((0x12cdcd7b56d438558c4cc55d4938582440e799590a50e35971ee4a5b503b3ff89fc921b8854dd78e75f5f2940900c2e9706adeb77123d348b69d2508a00b69d14cfa67d55cd58e2677afa5c6ec1bb687b7c158b17b374708f15f36f6aa699a10093e9b60a828acb266d27fa413edb4e9ac468216420c05b456390bb0cac839399815ce5e002497cc2a6b1c72577179f96b48296ba5b75a2252bbfe21f11377f2cb92a8035ae66ee3eb67c14886bcacdaa2416f01d0932b9d8a16a31c5d47af262c8b31a9c1a91f1ad416f93e41934f163b229e810635e90cafa820939057fbc03bd878c0e4b37b47c0ee616117c31ceefce8d7357ba7a4e7d05fbc18e41e89b87708cac2ac311e0697a2b2db08f7024e3ab5de4c8a3a8d8b1caafa7f2a440bb4ecd78a7c1b070 + (0xa93fd2b3d1961d3736453a0075861242a1a0041f21308c867b8ada1bb18ab09e8e86b6d37ba2128acfae84bbd4bde2983fb04b6f3c7d995ddd0a2a9abb44bfcee8108bcc96d53c2382c5911e6e58f36beaff8e6780325a1a3b8423bf095aaac7cfc98d73ef1ad959fcc72d0b363dd41d5f2fe43743fffee3731c42b9bcdb1d0e12f58932d46fb6b9c182addd143e8029d919b2c64370b66698dd96868e000d8c3daa398f9dc0c1c22b9bec73c95e06fed1c3acd4c5173982eb3126e9156f20473481b62ffa7b7b53814bd3d5c8c5e555a95907ea58eb9e25c040ff91f5a02672019d319c4d34509ae3cbb4325d3eb3812526f4c504705a4052535d8e20732233d46e1d25e1750685e66e76b3866d2f2925442ead215c35aeedc45aea55cff33a9af82268c73dca58 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) + ((((0x603475c265d8e22b58d8b1f020c90e3c8fc0b2081f42ad1ee87308436fcd07c7de82c86fc3e70a96601cb162fd661b190be4cc5d6c5fa5101c79fe736448b1c15729491f68f56301cc0bcc29cbfc7860dc3d79fc11f029aba2a2d656a728f7ca92dc45579325637593d55f93158f85b4bb761e5c3d15e5a04a512aeb8791140ae5e569f6ce4a42e5bc835c5db0ac16e0689627debadcd653540941510c15144a4f07fddc1618fdba63869f797d48fade2200ae141aaa5c1f2e0238a470bea446e841828bca4b2f10dfb971d422a7e7dd426e3d536cb48d41bd2c087aa73e04ccd51dbadd3508f7ad975a175b0846f08ecb3ffc356f4d720c8bd21a3f7cfeb7e06caeb6d6df8e7ad19b76def06f65177de624c2636643eb9e7d1ea06bcba24a828aa74fa31749006b1c04 + ((0x3740c6fec064435b91b8a380fa5ea6452b759f821c2c160e719a667936bd56bb0a8d9331748c99d74f0ce2c2667a7d32b8e3d740ec964cbe1ad1663f3e43902fecd82610745cc74d78e5bc25b5a78174d59d0d6976f71f6595b4bab5d546b673555479db5e6a4def7867ffe3f68e064ce4e6fbf203d74d5ca7037459feeda9a765e8ba20bced4ee29978b0583d6934b25116ee4df47011b2e1337b73e93ea4849cb41a12fd4d1382535c89b21b2e72e20a5e8b038a0144cbadac10ff186528c025349ee2f12198f24147b41b20f047eadbdb6983e6f9dc497f94c3d2e92d52fc5f7921204bdd9bbefe3a00927226f225f426316f764dc3efad69a357457a67822f0a818fa9b738a5d0c91c0d16eee4997ff6b3e0c080f6dde138968da3e5e8aaebfea55e3c008db132f1a300 + (0x200faddcfff2578c3e1f8f96799b35ce8e21d0615ac660447824a279f8d9f1de879cf7087095a933475c65a98a139533b7186575e5572f4dff001e14f573f30cd550ae988d98d069b4d249c4dab210a8973f9cea0f01b10274ce42da2eae772aaf3f4e38e7e41052a80a877d73314b82019d180e20f2db7e5f27424316d33da1af279b987f3b4ca24886c276acf05147ec9540f7c25eac9c608d299a82ca5501c941442449f616d1733e403e9e703ac06a7664e316659764778b7e90151bb51360852dfc4366981d96c49dd1b799f9b6927d441ff55b5536c083c2c4f5a6832c52e90a51823ec18145046ba28ab7848df270130b8f2bb7df14b66e1a27ffddf75c4bf7340a06cad20db1ea465fe56385c40a419fb3e59985bea17971d361e864bfaa6fac056e82903425a3e99e44 <<< 6561)) <<< 6561)) + ((0x12cb92fef14298335504ae4a352ffd019cf4555c548bb2c766aba94d2f2d3ca23fe3cd0fae535879eda82a86db74cf080dc869ddfaf782b0bc2431cb5c9cb9abae3299eee15b028e7a8ed28aeb6d3ee68ec475cc1657d0c4027c83990563a9cf4ade75c879e591dc1b4ece3ee77e702ae54815d042f57ead0b0fac37e6729533e2851c0c09e1f5b9a310174a15bce383f9ade1e4c0edc7c0ece17328e825330064ddd5e24393c359b1f3c9fe19d3be319b702a57efbe42a4c61f3957d11b11083d5106975301619ad52ee273588c994b882d52c58b18c3ee3965ea1ad129aa0a746060c8730f5ef53731b9ad9a4eb8e0797677e9ba07c1799983e8d50cc3e7a9084f63fda8660708ff164129fd5a8ac132ca1f2ad800ec9ae663ab6da647400c55286ca894de4a9505659eec4f690878 + ((0xb2188e670bde241f87054c97127febf3312f1a41a69c3845d557acf861b2f0c7bb976a1f182c804dc6551fa727dea4fcd4b90d8727f28a58c74fce1c138ee1c2cabc2519cdd93b8a0341730f330442d7632b4af077060fd5d8c6ed2ff80c27fe1e0e41553fb269a3263e8827490cd8c3ec1ac7bd505c88940c11147752510349d3c129e0f6039e5374df4f105fbdd502dce4e6a87fc7fd9d1d313463c2828b8d898eff6bef5c7bc8d6fca729e4690d7527e352f230455829b46d4aac84bde333f65bfbc60154cad8ce6761c67a0514faf9674ed0724ac8dedc51b7d12af9e1fca41b63d0cbe5ff4169135a06391948337507817c425168223935eb8d7c12b7922a85d4820413fc9de69973afac4789b9851fb3754489fba86327ca5669dba129910e53ecbae53cf51a1933a18f8d66c8acc + (0x6a8bd99e6b09e728e152a269d47937cce82115ff78763f67230ffaf777c9cfa6df8b88a6e5f57a1e6ea936577203c2091a4b14d2a1ad092d8848e9eaf843a01f93b2141aa11a38ea4d4cf590abdb3db1a50943e2a8f8ab7db6c0125f3ad6a75edb30bd75fa581b064c8486cdd91e8b6831342c8fcf92bcd1947efd92006cbc20e34d4283a5b10f9fc321f85b73e0d5ac0dd1936e306359ed807c72a0e313a3412c19e7d67f14c0c1e83f4db934554b5cde04b11316725e09f9f3849c5331d6c2f2f702871e1cbdb5ca1c4514a97cb8aaa8ab62d7dcec0bd20f338376921e4e86d6a426e3aee443fedfc2f492b6805f8b76dea16724592f6a8ed6bad221142ce136d0af01b654d6cd3a2978e12c469ace37e4a20d3534220ac9da7f660fd092f8b85589615dc131439ff6a3ed90d4e2841a97e40 <<< 6561)) <<< 6561)) <<< 19683)) + (((0x406311a744cf81aa825dabed16e3d00f30e17cd7486fe97707f3d072add5d955a1fb081beaad676a3a1035594058f47f2385e66d6eabff2bb5d698b325b13f82e39c6c0a71dfa2725d8f00c0d5377d5e85817bc118894367ac582a69e603ad6a88d2fae7e76326cf8dfe6196d31ea8dce1a3414f00ec24f06b0f6f99fe4f421f523419e0eb12c3100e8db200100c8e27631f5fe1a1b9230fa63266e97b80cffa05304f6740e011e3044c8504ef8f9f1622d35530a38c0216b0f96cd520e933c227312cc755bb27da22736b58d67b775621b5441bc9b0f5ff2272e5e14a34c18212d3c3ae41370e9fa8b512c318af156a177d3954c18079018b4909403257e0d201faa82f65710cacaca3c0248b2be61ef73b856b24112cf2d6de0e95294a287495eb79f8763346f89f41e5b6b924a542f1d52b26160 + ((0x274d3c8a1bc8c00172e3f9fdfe16fe525e54268652c4b3ad2e786741cbc1d6af9939fffb2e022ea27c47484aaaa473c1381ea0b1c8e24e28ba69681f809a235b38e376c326101d7c119f477535caad617f9219907f362b0cfc47ec7bc75ecff8c28d103ba332768bc576680a24f4281e71d229665df62dee4e3fff108223a8691a0b1898b5e84a90fca295afd20efbb0d168d78f422437397890f71f09f83131300a90abc956237acf24f3441230132904b7ee54c5439335ff121e6631317e4c968f3d6ae2d2ec89e44eb033a142858e33b2431f6894014be672cd8c7a628cbaff9220e8670e54681fe88455a017d0d262d4231d06321447a40629b7db435572ce6829975aae9b307346be406a2254704aa09fe27acb72397f0179c3e145cdc0e1d952567efef7850ef290f813ff628770fe418f25da668 + (0x183aec6df418a841c8f56413833df2577994b7bf1efb544ce569afc8269525622489abee74bd3ee2f14132433bd9bc49d8b99ddc132c72d1f60de07a38d60ef39a824aac96d2fc24af2176dd3636003842f0605b739aea8a0b6f5e1f889d762d5a0b3bf3c6f05249df1936eb0a1d0fe30336718c597b67b5d1a78f089f0cac80ad5cb80e5dd54064b765dc4cf24c2cb0b37a2de1c910724b53c6d7dc4943f654b986d6493d522ef17042c1ce20979565d6532fbd7175812cdc3d669fc49fee81bbb524dbe7625f01f5b9164a6b0c9a66ad16428cd5a4dd05850337aadb142c7b14961e5e9913fd7d3ca787d7a154749cd283522bb327e5bb26bc851fd97546cc1fb969c30a9271c4e22d409cd9769da45fd0b472d95fe2f335e2e48e149b300c3d8eee79c877bfa94e11cd2957e1225a2d771d366283123eb4c <<< 6561)) <<< 6561)) + (((0xf1659fce8b8ad3f352ef2c754d2e61b4f4fd60633688544af69323e2fd65c0c75842b752a085217fd8e01c3e8111bb3b858ff3b9015ec42056ddba5d9f3adea69e5c93c78f56e55e6d7ef77f0659f2c3a7469a0772598206b90ec2c7a262cc9725c13800291565fd166b616aa9abbfb917cd4cf11dcfb843d60fb82f5aea7ec91fc919a346bc1384d5fc3079d31965e4a161ef7c613eaae9a04b8d34d93919c13222ae143688a9fe7d707225a45e0a0c13d4867268ec289ac5061694e0ff6b0efcc0ccbed0679d70d982412de47ca361efc292fe0847e6b7a8d832a402d6fd1c46c4cd0b6a96ff4e49a26f06fdf81f22ad871ba573123889a76207850f46f6732b7936fd47fb834542f6d18492a0628e5b834855acc62a498cacf84d84b3c0ecaf8f74992780d4ae562342a2d2ac03767ba958ddbe6494395228a0 + (0x97cd32251881ec7ec7a72887e58278c0f4abd57defec1d8604a85d912ade0029c07cb5d8c9b3383c9ecf5fde896cf522cf0755a5f83b1f54e2aea50a6165f9d66e030f017eb3f43d95518cdf5094301690c36420c9bf6bb280303f7ce76adf286f45c0d243074a9ee9070376e4af1fc5adb65d2c20fcbae268c003ab8076f09cd5e99efc532774fe771a577f61291f013bbcea0f20a23b8d9e8acc6abaa6a5daea2d94c46f4cbe2c13a52485bc9022bcc5d952f9faa46e759e43a12d88da05fb01ded523e35f9d2831866746b35e1240a6ea3d7daa735db318291b75a38814bbe42eb87b6bada1550da51b019646ee830244cf51d14cc5f96f49a222fcad8b3e53e2090bd38dcc15cf715072dbd42688b19bb210769c8033d0d4ab9daf0c0317e07e436e55ee8729105f9da56bd057c91150ee627fe1fadbc8b7e15a14 <<< 6561)) + ((0x60670d767265154bcd53ef5906fb3aec7395ac4382702b9db6d35ddc78d4758d3f5aa3bfe94ec566c335ef97265fcdd9699982cb5382981fa8b0ca8cfa48cf42f5063266b81b77dd2756d3e16805aa72b4d5499dbc29680dac5d3a421b61b7732a0539ce799a03ed3bc6730faa28cae1422fa69c9c96076d3b725bd57dfec60fa784ed5720a75af9fa1ac800359c7b17d27af77ee4cbddfa83644e6a78d1c9d7e751c1b8a388f23d14c510eb77be2145cc3b8478a265efc106207589f3179fccec6f9bfb77ae35bc02b3a58370d89cab4806aa9b54c54dcab467ed0c98e7cace719cb2110208d459027e95d0f7f8ff990f34e60336398b2c98136859b593effabade71100af75cba5141ee4749bcfe14d46d04b8ef518a3c78519a2d003d9a659392a4aabd427fa745ced4fc1580aa11c7c43cb83770c4aa46aa76de210120 + (0x3dd29bf65c2d31fac2489d1657de0a0ff398f468e6da920d6c7c4e3fbf9018d9d69b04f23f16109ba1a7acbc30ecfe1140560ec91922354938189800c6a20c3aff8815f2cd5794677fca17834256979fe498f4fece9941c781c0083c4a76a75f3966e3ffae8d9566ed4340030c361d7eac01aa088488e7b040a0e9287676574f485da73037fb5d62e0dfd5932aa191110b08d0768ecca2f566ed74ec22eeea8b2681df83d439978da4f5d73b07c254811598b5775b593f9e4e4ec830c48350c99f5713ba351e6fbd4f6028bd2e949f29800191c4726b2796c43d19d758d060947f5f1eaef545b745851fca98e191cf6d42ef90dd39f15c95566c1b0884738a4d41c17bfabef0f928282c670564c9fbf1b3160fe5ff056a1443f2fec283f8fbb9bcda40f85e443fb136fc910330eceff0d0855c658aeaa683c756c177ebca7e0050 <<< 6561)) <<< 13122)) <<< 19683)) <<< 39366)) <<< 85293)) <<< 170586)) <<< 334611)) <<< 675783))

theorem word_zero : prefixWord % (2^6561) = 1 := by decide +kernel

private theorem wordCells0 : (List.range' 0 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells6 : (List.range' 6 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells12 : (List.range' 12 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells18 : (List.range' 18 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells24 : (List.range' 24 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells30 : (List.range' 30 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells36 : (List.range' 36 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells42 : (List.range' 42 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells48 : (List.range' 48 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells54 : (List.range' 54 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells60 : (List.range' 60 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells66 : (List.range' 66 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells72 : (List.range' 72 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells78 : (List.range' 78 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells84 : (List.range' 84 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells90 : (List.range' 90 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells96 : (List.range' 96 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells102 : (List.range' 102 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells108 : (List.range' 108 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells114 : (List.range' 114 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells120 : (List.range' 120 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells126 : (List.range' 126 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells132 : (List.range' 132 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells138 : (List.range' 138 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells144 : (List.range' 144 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells150 : (List.range' 150 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells156 : (List.range' 156 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells162 : (List.range' 162 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells168 : (List.range' 168 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells174 : (List.range' 174 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells180 : (List.range' 180 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells186 : (List.range' 186 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells192 : (List.range' 192 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells198 : (List.range' 198 6).all (wordValid prefixWord) = true := by decide +kernel
private theorem wordCells204 : (List.range' 204 2).all (wordValid prefixWord) = true := by decide +kernel

theorem word_valid (n : Nat) (hn : n ≤ 205) : wordValid prefixWord n = true := by
  by_cases h0 : n < 6
  · exact List.all_eq_true.mp wordCells0 n (List.mem_range'.mpr ⟨n-0, by omega, by omega⟩)
  by_cases h6 : n < 12
  · exact List.all_eq_true.mp wordCells6 n (List.mem_range'.mpr ⟨n-6, by omega, by omega⟩)
  by_cases h12 : n < 18
  · exact List.all_eq_true.mp wordCells12 n (List.mem_range'.mpr ⟨n-12, by omega, by omega⟩)
  by_cases h18 : n < 24
  · exact List.all_eq_true.mp wordCells18 n (List.mem_range'.mpr ⟨n-18, by omega, by omega⟩)
  by_cases h24 : n < 30
  · exact List.all_eq_true.mp wordCells24 n (List.mem_range'.mpr ⟨n-24, by omega, by omega⟩)
  by_cases h30 : n < 36
  · exact List.all_eq_true.mp wordCells30 n (List.mem_range'.mpr ⟨n-30, by omega, by omega⟩)
  by_cases h36 : n < 42
  · exact List.all_eq_true.mp wordCells36 n (List.mem_range'.mpr ⟨n-36, by omega, by omega⟩)
  by_cases h42 : n < 48
  · exact List.all_eq_true.mp wordCells42 n (List.mem_range'.mpr ⟨n-42, by omega, by omega⟩)
  by_cases h48 : n < 54
  · exact List.all_eq_true.mp wordCells48 n (List.mem_range'.mpr ⟨n-48, by omega, by omega⟩)
  by_cases h54 : n < 60
  · exact List.all_eq_true.mp wordCells54 n (List.mem_range'.mpr ⟨n-54, by omega, by omega⟩)
  by_cases h60 : n < 66
  · exact List.all_eq_true.mp wordCells60 n (List.mem_range'.mpr ⟨n-60, by omega, by omega⟩)
  by_cases h66 : n < 72
  · exact List.all_eq_true.mp wordCells66 n (List.mem_range'.mpr ⟨n-66, by omega, by omega⟩)
  by_cases h72 : n < 78
  · exact List.all_eq_true.mp wordCells72 n (List.mem_range'.mpr ⟨n-72, by omega, by omega⟩)
  by_cases h78 : n < 84
  · exact List.all_eq_true.mp wordCells78 n (List.mem_range'.mpr ⟨n-78, by omega, by omega⟩)
  by_cases h84 : n < 90
  · exact List.all_eq_true.mp wordCells84 n (List.mem_range'.mpr ⟨n-84, by omega, by omega⟩)
  by_cases h90 : n < 96
  · exact List.all_eq_true.mp wordCells90 n (List.mem_range'.mpr ⟨n-90, by omega, by omega⟩)
  by_cases h96 : n < 102
  · exact List.all_eq_true.mp wordCells96 n (List.mem_range'.mpr ⟨n-96, by omega, by omega⟩)
  by_cases h102 : n < 108
  · exact List.all_eq_true.mp wordCells102 n (List.mem_range'.mpr ⟨n-102, by omega, by omega⟩)
  by_cases h108 : n < 114
  · exact List.all_eq_true.mp wordCells108 n (List.mem_range'.mpr ⟨n-108, by omega, by omega⟩)
  by_cases h114 : n < 120
  · exact List.all_eq_true.mp wordCells114 n (List.mem_range'.mpr ⟨n-114, by omega, by omega⟩)
  by_cases h120 : n < 126
  · exact List.all_eq_true.mp wordCells120 n (List.mem_range'.mpr ⟨n-120, by omega, by omega⟩)
  by_cases h126 : n < 132
  · exact List.all_eq_true.mp wordCells126 n (List.mem_range'.mpr ⟨n-126, by omega, by omega⟩)
  by_cases h132 : n < 138
  · exact List.all_eq_true.mp wordCells132 n (List.mem_range'.mpr ⟨n-132, by omega, by omega⟩)
  by_cases h138 : n < 144
  · exact List.all_eq_true.mp wordCells138 n (List.mem_range'.mpr ⟨n-138, by omega, by omega⟩)
  by_cases h144 : n < 150
  · exact List.all_eq_true.mp wordCells144 n (List.mem_range'.mpr ⟨n-144, by omega, by omega⟩)
  by_cases h150 : n < 156
  · exact List.all_eq_true.mp wordCells150 n (List.mem_range'.mpr ⟨n-150, by omega, by omega⟩)
  by_cases h156 : n < 162
  · exact List.all_eq_true.mp wordCells156 n (List.mem_range'.mpr ⟨n-156, by omega, by omega⟩)
  by_cases h162 : n < 168
  · exact List.all_eq_true.mp wordCells162 n (List.mem_range'.mpr ⟨n-162, by omega, by omega⟩)
  by_cases h168 : n < 174
  · exact List.all_eq_true.mp wordCells168 n (List.mem_range'.mpr ⟨n-168, by omega, by omega⟩)
  by_cases h174 : n < 180
  · exact List.all_eq_true.mp wordCells174 n (List.mem_range'.mpr ⟨n-174, by omega, by omega⟩)
  by_cases h180 : n < 186
  · exact List.all_eq_true.mp wordCells180 n (List.mem_range'.mpr ⟨n-180, by omega, by omega⟩)
  by_cases h186 : n < 192
  · exact List.all_eq_true.mp wordCells186 n (List.mem_range'.mpr ⟨n-186, by omega, by omega⟩)
  by_cases h192 : n < 198
  · exact List.all_eq_true.mp wordCells192 n (List.mem_range'.mpr ⟨n-192, by omega, by omega⟩)
  by_cases h198 : n < 204
  · exact List.all_eq_true.mp wordCells198 n (List.mem_range'.mpr ⟨n-198, by omega, by omega⟩)
  by_cases h204 : n < 206
  · exact List.all_eq_true.mp wordCells204 n (List.mem_range'.mpr ⟨n-204, by omega, by omega⟩)
  omega

end OMA.FactorialPrefix

end

section

/-- Positivity and convergence of the forward factorial convolution for OEIS A263190. -/
theorem solution : OMA.R_oeis_a263190_R1.H3 :=
  OMA.Factorial263190.registered_analytic_step_of_prefix
    (OMA.FactorialPrefix.factorial_prefix_of_word OMA.FactorialPrefix.prefixWord
      OMA.FactorialPrefix.word_zero OMA.FactorialPrefix.word_valid)

end
end ChildH3

theorem OMA.solution : type_of% @OMA.S_oeis_a263190.main :=
  OMA.R_oeis_a263190_R1.main ChildH1.solution ChildH2.solution ChildH3.solution
