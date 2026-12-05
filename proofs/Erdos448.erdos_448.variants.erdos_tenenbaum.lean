import FormalConjectures.ErdosProblems.«448»
import Mathlib

/-!
# Combined proof for Erdos448.erdos_448.variants.erdos_tenenbaum

Solves Erdős Problem 448 (quantitative form of Erdős–Tenenbaum limit).
Assembled by combining reduction `Erdos448.erdos_448.variants.erdos_tenenbaum.R1` with:
- Child 1: Lower bound on density (`Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H1`)
- Child 2: Hall–Tenenbaum upper bound (`Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2`)
-/


/- # Lower and upper density estimates for the Erdős–Tenenbaum limit -/

-- Credit: @deepqntm

namespace OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1

open Erdos448 Filter Real Set Topology

/-- The lower power bound for the density of integers with unusually few occupied dyadic blocks. -/
def H1 : Prop :=
  ∀ p : ℝ, 1 < p → ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ε ^ p ≤ {n : ℕ | (tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}.upperDensity

/-- The upper power bound from Erdős and Tenenbaum's Theorem 1. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    {n : ℕ | (tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}.upperDensity ≤ C * ε ^ (1 - η)

theorem main : H1 → H2 → type_of% @Erdos448.erdos_448.variants.erdos_tenenbaum := by
  intro lower upper
  let smallRatio (ε : ℝ) : Set ℕ := {n | (tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}
  change Tendsto (fun ε : ℝ => log (smallRatio ε).upperDensity / log ε) (𝓝[>] 0) (𝓝 1)
  have h01 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 := by
    have hlo : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    have hhi : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    exact hlo.and hhi
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let η := (1 - a) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨C, hC, hupper⟩ := upper η hη
    have hlog := ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_mul_const hη).eventually
      (eventually_gt_atTop (log C))
    filter_upwards [h01, hupper, hlog, lower 2 (by norm_num)] with ε hε hU hCε hL
    have hD := lt_of_lt_of_le (Real.rpow_pos_of_pos hε.1 2) hL
    have hbound := Real.log_le_log hD hU
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hε.1 _).ne', Real.log_rpow hε.1] at hbound
    have hneg := Real.log_neg hε.1 hε.2
    apply (lt_div_iff_of_neg hneg).mpr
    change log C < -log ε * η at hCε
    dsimp [η] at hCε hbound
    linarith
  · intro b hb
    let p := (1 + b) / 2
    have hp : 1 < p := by dsimp [p]; linarith
    filter_upwards [h01, lower p hp] with ε hε hL
    have hbound := Real.log_le_log (Real.rpow_pos_of_pos hε.1 p) hL
    rw [Real.log_rpow hε.1] at hbound
    have hneg := Real.log_neg hε.1 hε.2
    apply (div_lt_iff_of_neg hneg).mpr
    exact lt_of_lt_of_le (mul_lt_mul_of_neg_right (by dsimp [p]; linarith : p < b) hneg) hbound

end OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1
section Child1


/-
# The lower bound in the Erdős–Tenenbaum density estimate

Credit: @deepqntm. The prime cutoff and its large-deviation exponent follow the earlier
desk analysis by @MechaNuggan. The Mertens estimates are from the checked repository
proof of Romanoff's theorem (`Erdos16.erdos_16.variant.romanoff`). Periodic counting
follows the checked `Erdos470` positive-density reduction.

`density_power_lower` proves the lower bound at every sufficiently small positive threshold.
-/

open scoped Classical
namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

/-- **Mertens' first theorem.** For real `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ log 4 + log 2 + 1 + primePowerConst`. -/
theorem abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ mertens1Const + Real.log 2 := by
  have h := abs_sum_log_div_sub_log_le_nat ⌊x⌋₊
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x hx
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' first theorem**, existential form. -/
theorem mertens1 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C :=
  ⟨mertens1Const + Real.log 2, fun x hx => abs_sum_log_div_sub_log_le x (by linarith)⟩

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / Real.log 2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      mertens1Const / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      (mertens1Const + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        (mertens1Const + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / Real.log 2 + mertens1Const / Real.log 2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem log_log_floor_le (x : ℝ) (hx : 2 ≤ x) :
    Real.log (Real.log ⌊x⌋₊) ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ≤ Real.log (Real.log ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : Real.log 2 ≤ Real.log ⌊x⌋₊ := Real.log_le_log (by norm_num) hN2r
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN0 : 0 < Real.log ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x (by linarith)
  have hlx : 0 < Real.log x := by linarith
  constructor
  · exact Real.log_le_log hlN0 h1
  · have hq := Real.log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [Real.log_div hlx.ne' hlN0.ne'] at hq
    have : Real.log x / Real.log ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

/-- The constant in Mertens' second theorem over the reals. -/
noncomputable def mertens2Const : ℝ := mertens2NatConst + 1

/-- **Mertens' second theorem.** For real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x| ≤ mertens2Const`. -/
theorem abs_sum_inv_sub_log_log_le (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ mertens2Const := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := abs_sum_inv_sub_log_log_le_nat ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := log_log_floor_le x hx
  unfold mertens2Const
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' second theorem**, existential form. -/
theorem mertens2 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ C :=
  ⟨mertens2Const, abs_sum_inv_sub_log_log_le⟩

theorem log_one_sub_inv_bounds {p : ℕ} (hp : p.Prime) :
    -(1 / (p : ℝ)) - Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 ≤
        Real.log (1 - 1 / (p : ℝ)) ∧
      Real.log (1 - 1 / (p : ℝ)) ≤ -(1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 - 1 / (p : ℝ))⁻¹ = -(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [e] at h
    have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
    have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 := by
      rw [div_div, div_le_div_iff₀ hden (by positivity)]
      nlinarith
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith

/-- **Mertens' third theorem**, explicit form. For real `z ≥ 2`,
`exp (-c) / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ exp (mertens2Const) / log z`
with `c = mertens2Const + primePowerConst / log 2`. -/
theorem prod_one_sub_inv_bounds (z : ℝ) (hz : 2 ≤ z) :
    Real.exp (-(mertens2Const + primePowerConst / Real.log 2)) / Real.log z ≤
        ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ Real.exp mertens2Const / Real.log z := by
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hne : ∀ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    intro h; linarith
  have hPpos : 0 < ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hlogP := Real.log_prod (s := Nat.primesLE ⌊z⌋₊) (f := fun p => (1 - 1 / (p : ℝ))) hne
  have hup : Real.log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) ≤
      -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p := by
    rw [hlogP, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun p hp => (log_one_sub_inv_bounds (Nat.mem_primesLE.mp hp).2).2
  have hlo : -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p - primePowerConst / Real.log 2 ≤
      Real.log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) := by
    rw [hlogP]
    have hK := sum_log_div_mul_sub_one_le (Nat.primesLE ⌊z⌋₊)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK' : ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 ≤
        primePowerConst / Real.log 2 := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hK hl2.le
    have hs := Finset.sum_le_sum (s := Nat.primesLE ⌊z⌋₊) fun p hp =>
      (log_one_sub_inv_bounds (Nat.mem_primesLE.mp hp).2).1
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hs
    linarith
  have hM := abs_sum_inv_sub_log_log_le z hz
  rw [abs_le] at hM
  have hexp : ∀ t : ℝ, Real.exp t / Real.log z = Real.exp (t - Real.log (Real.log z)) := by
    intro t
    rw [Real.exp_sub, Real.exp_log hlz]
  rw [hexp, hexp, ← Real.exp_log hPpos]
  constructor
  · apply Real.exp_le_exp.mpr; linarith [hM.1, hM.2]
  · apply Real.exp_le_exp.mpr; linarith [hM.1, hM.2]

/-- **Mertens' third theorem**, existential form: there are constants `0 < c₁` and `c₂` with
`c₁ / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ c₂ / log z` for all real `z ≥ 2`. -/
theorem mertens3 : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ z : ℝ, 2 ≤ z →
    c₁ / Real.log z ≤ ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ c₂ / Real.log z :=
  ⟨_, _, Real.exp_pos _, Real.exp_pos _, prod_one_sub_inv_bounds⟩


end OMALib.Mertens

open Filter Finset Topology Erdos448

namespace OMA.Erdos448Bound

-- Periodic counting adapted from the checked Erdos470 weird_pos_density reduction.
private lemma periodic_hasDensity {p : ℕ → Prop} {d : ℕ}
    [DecidablePred p] (hd : 0 < d) (hp : Function.Periodic p d) :
    {n : ℕ | p n}.HasDensity ((Nat.count p d : ℝ) / d) := by
  classical
  let count := Nat.count p
  let density : ℝ := (count d : ℝ) / (d : ℝ)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdensity : 0 ≤ density := div_nonneg (Nat.cast_nonneg _) hd'.le
  have hdensity_le : density ≤ 1 := by
    apply (div_le_one hd').mpr
    exact_mod_cast Nat.count_le (p := p) (n := d)
  have hshift (n : ℕ) : Nat.count (fun i ↦ p (i + d)) n = count n := by
    change Nat.count (fun i ↦ p (i + d)) n = Nat.count p n
    simp only [Nat.count_eq_card_filter_range]
    congr 1
    ext i
    simp only [Finset.mem_filter, hp i]
  have hblocks (q r : ℕ) : count (q * d + r) = q * count d + count r := by
    induction q with
    | zero => simp
    | succ q ih =>
      change Nat.count p ((q + 1) * d + r) = (q + 1) * count d + count r
      rw [Nat.succ_mul, add_right_comm (q * d) d r, Nat.count_add', hshift]
      change count (q * d + r) + count d = (q + 1) * count d + count r
      rw [ih, Nat.succ_mul, add_right_comm]
  have hncard (n : ℕ) : ({m : ℕ | p m} ∩ Set.Iio n).ncard = count n := by
    rw [show {m : ℕ | p m} ∩ Set.Iio n =
        (↑((Finset.range n).filter p) : Set ℕ) by ext m; simp [and_comm],
      Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
  have herr : ∀ᶠ n : ℕ in atTop, |(count n : ℝ) / (n : ℝ) - density| ≤ (d : ℝ) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    let r := n % d
    let q := n / d
    have hsplit : q * d + r = n := by simpa [q, r, mul_comm] using Nat.div_add_mod n d
    have hcount : q * count d + count r = count n := (hblocks q r).symm.trans (congrArg count hsplit)
    have hsplit' : (q : ℝ) * (d : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hsplit
    have hcount' : (q : ℝ) * (count d : ℝ) + (count r : ℝ) = (count n : ℝ) := by
      exact_mod_cast hcount
    have hd_mul : (d : ℝ) * density = (count d : ℝ) :=
      mul_div_cancel₀ _ hd'.ne'
    have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn).bot_lt
    have hr : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.mod_lt n hd).le
    have hcount_r : (count r : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.count_le (p := p)
    have herror : (count n : ℝ) / (n : ℝ) - density =
        ((count r : ℝ) - (r : ℝ) * density) / (n : ℝ) := by
      apply (eq_div_iff hn'.ne').mpr
      calc
        _ = (count n : ℝ) - (n : ℝ) * density := by field_simp
        _ = _ := by rw [← hcount', ← hsplit', add_mul, mul_assoc, hd_mul]; ring
    rw [herror, abs_div, abs_of_pos hn']
    apply div_le_div_of_nonneg_right _ hn'.le
    apply abs_le.mpr
    constructor
    · have h := mul_le_mul_of_nonneg_left hdensity_le (Nat.cast_nonneg r)
      linarith [Nat.cast_nonneg (α := ℝ) (count r)]
    · have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hdensity
      linarith
  have ht : Tendsto (fun n : ℕ ↦ (count n : ℝ) / (n : ℝ) - density) atTop (𝓝 0) := by
    have hu := tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)
    have hl : Tendsto (fun n : ℕ ↦ -((d : ℝ) / n)) atTop (𝓝 0) := by
      simpa only [neg_zero] using hu.neg
    refine hl.squeeze' hu ?_ ?_
    · exact herr.mono fun n hn ↦ (abs_le.mp hn).1
    · exact herr.mono fun n hn ↦ (abs_le.mp hn).2
  simpa [Set.HasDensity, Set.partialDensity, hncard] using ht.add_const density

/-- Each divisor of the second factor contributes at most `log₂ a + 2` dyadic blocks. -/
theorem tauPlus_mul_le (a b : ℕ) :
    tauPlus (a * b) ≤ b.divisors.card * (Nat.log 2 a + 2) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [tauPlus]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [tauPlus]
  let bins := fun x : ℕ × ℕ => Nat.log 2 x.1 + x.2
  change ((a * b).divisors.image (Nat.log 2)).card ≤ _
  calc
    _ ≤ ((b.divisors ×ˢ range (Nat.log 2 a + 2)).image bins).card := by
      apply Finset.card_le_card
      intro j hj
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hj
      obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
      have hu0 := Nat.pos_of_dvd_of_pos hu (Nat.pos_of_ne_zero ha)
      have hv0 := Nat.pos_of_dvd_of_pos hv (Nat.pos_of_ne_zero hb)
      have hlow : Nat.log 2 v ≤ Nat.log 2 (u * v) :=
        Nat.log_mono_right (Nat.le_mul_of_pos_left _ hu0)
      have hhigh : Nat.log 2 (u * v) < Nat.log 2 v + (Nat.log 2 a + 2) := by
        apply Nat.log_lt_of_lt_pow (Nat.mul_pos hu0 hv0).ne'
        calc
          u * v < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 v + 1) :=
            Nat.mul_lt_mul_of_lt_of_lt
              ((Nat.le_of_dvd (Nat.pos_of_ne_zero ha) hu).trans_lt (Nat.lt_pow_succ_log_self (by decide) a))
              (Nat.lt_pow_succ_log_self (by decide) v)
          _ = _ := by rw [← pow_add]; congr 1; omega
      apply mem_image.mpr
      refine ⟨(v, Nat.log 2 (u * v) - Nat.log 2 v),
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hv, hb⟩, mem_range.mpr (by omega)⟩, ?_⟩
      dsimp [bins]
      omega
    _ ≤ _ := Finset.card_image_le.trans_eq (by simp)

/-- The integers with selected factor `a` and remaining factor coprime to `M`. -/
def exactFactor (M a : ℕ) : Set ℕ := {n | (a * M).gcd n = a}

theorem exactFactor_hasDensity {M a : ℕ} (hM : 0 < M) (ha : 0 < a) :
    (exactFactor M a).HasDensity ((M.totient : ℝ) / M * (a : ℝ)⁻¹) := by
  let P := fun n => (a * M).gcd n = a
  have hper : Function.Periodic P (a * M) := fun n => by
    simp only [P, Nat.gcd_add_self_right]
  have h := periodic_hasDensity (Nat.mul_pos ha hM) hper
  have hc : (Nat.count P (a * M)) = M.totient := by
    rw [Nat.count_eq_card_filter_range]
    have hφ := Nat.totient_div_of_dvd (dvd_mul_right a M)
    simpa [P, ha] using hφ.symm
  rw [hc] at h
  simpa [exactFactor, P, Nat.cast_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h

theorem exactFactor_iff {M a n : ℕ} (ha : 0 < a) :
    n ∈ exactFactor M a ↔ ∃ b, n = a * b ∧ M.Coprime b := by
  change (a * M).gcd n = a ↔ _
  constructor
  · intro h
    have had : a ∣ n := h ▸ Nat.gcd_dvd_right (a * M) n
    obtain ⟨b, rfl⟩ := had
    refine ⟨b, rfl, ?_⟩
    simpa [Nat.gcd_mul_left, ha.ne', Nat.Coprime] using h
  · rintro ⟨b, rfl, hb⟩
    rw [Nat.gcd_mul_left, hb.gcd_eq_one, mul_one]

theorem le_upperDensity_of_subset {S T : Set ℕ} {d : ℝ} (hS : S.HasDensity d) (hST : S ⊆ T) :
    d ≤ T.upperDensity := by
  rw [← hS.limsup_eq]
  refine Filter.limsup_le_limsup (.of_forall fun n => ?_)
    (isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun n => by positivity)
    (isBoundedUnder_of_eventually_le (.of_forall fun n => Set.partialDensity_le_one T Set.univ n))
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ hST)

theorem hasDensity_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) (Y : ι → Set ℕ) (d : ι → ℝ)
    (hY : ∀ i ∈ s, (Y i).HasDensity (d i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (Y i) (Y j)) :
    (⋃ i ∈ s, Y i).HasDensity (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
    have hD : Disjoint (Y k) (⋃ j ∈ s, Y j) := by
      rw [Set.disjoint_iUnion₂_right]
      exact fun j hj => hdisj k (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; exact hk hj)
    have hsum := (hY k (mem_insert_self k s)).add
      (ih (fun i hi => hY i (mem_insert_of_mem hi))
        (fun i hi j hj => hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)))
    refine hsum.congr fun n => ?_
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, ← add_div,
      Set.union_inter_distrib_right, Set.ncard_union_eq (hD.mono Set.inter_subset_left Set.inter_subset_left)
        ((Set.finite_Iio n).inter_of_right _) ((Set.finite_Iio n).inter_of_right _), Nat.cast_add]

def smallRatio (ε : ℝ) : Set ℕ := {n | (tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}

theorem exactFactor_subset_smallRatio {M a : ℕ} {ε : ℝ} (hM : 1 < M) (ha : a ∣ M)
    (hsmall : (Nat.log 2 a : ℝ) + 2 < ε * (a.divisors.card : ℝ)) :
    exactFactor M a ⊆ smallRatio ε := by
  have ha0 := Nat.pos_of_dvd_of_pos ha (by omega : 0 < M)
  intro n hn
  obtain ⟨b, rfl, hMb⟩ := (exactFactor_iff ha0).mp hn
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hMb
    omega
  have hτ : (0 : ℝ) < b.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hb0⟩
  change (tauPlus (a * b) : ℝ) < _
  rw [(hMb.of_dvd_left ha).card_divisors_mul, Nat.cast_mul]
  calc
    (tauPlus (a * b) : ℝ) ≤ ((Nat.log 2 a : ℝ) + 2) * b.divisors.card := by
      exact_mod_cast (tauPlus_mul_le a b).trans_eq (Nat.mul_comm _ _)
    _ < (ε * a.divisors.card) * b.divisors.card := mul_lt_mul_of_pos_right hsmall hτ
    _ = _ := mul_assoc _ _ _

/-- Sum the exact densities for any collection of suitable divisors of a modulus. -/
theorem density_lower_from_divisors {M : ℕ} (hM : 1 < M) (A : Finset ℕ) {ε : ℝ}
    (hA : ∀ a ∈ A, a ∣ M)
    (hε : ∀ a ∈ A, (Nat.log 2 a : ℝ) + 2 < ε * (a.divisors.card : ℝ)) :
    (M.totient : ℝ) / M * (∑ a ∈ A, (a : ℝ)⁻¹) ≤ (smallRatio ε).upperDensity := by
  rw [mul_sum]
  have hpos : ∀ a ∈ A, 0 < a := fun a ha => Nat.pos_of_dvd_of_pos (hA a ha) (by omega)
  apply le_upperDensity_of_subset (hasDensity_biUnion A (exactFactor M) _
    (fun a ha => exactFactor_hasDensity (by omega) (hpos a ha)) ?_)
  · exact Set.iUnion₂_subset fun a ha => exactFactor_subset_smallRatio hM (hA a ha) (hε a ha)
  · intro a ha c hc hac
    rw [Set.disjoint_left]
    intro n hn hn'
    have hg {v : ℕ} (hv : v ∈ A) (hnv : n ∈ exactFactor M v) : M.gcd n = v := by
      obtain ⟨b, rfl, hb⟩ := (exactFactor_iff (hpos v hv)).mp hnv
      rw [hb.symm.gcd_mul_right_cancel_right, Nat.gcd_eq_right (hA v hv)]
    exact hac ((hg ha hn).symm.trans (hg hc hn'))

end OMA.Erdos448Bound

open Filter Finset Real Topology
namespace OMA.Erdos448Bound

/-- Total reciprocal weight of the products of `k` distinct primes of `Q`. -/
noncomputable def symWeight (Q : Finset ℕ) (k : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ A ∈ Q.powersetCard k, ∏ p ∈ A, w p

/-- Count the ways to add one new prime to a product. -/
theorem symWeight_step (Q : Finset ℕ) (k : ℕ) (w : ℕ → ℝ) :
    (k + 1 : ℝ) * symWeight Q (k + 1) w =
      ∑ A ∈ Q.powersetCard k, (∏ p ∈ A, w p) * ∑ p ∈ Q \ A, w p := by
  classical
  calc
    _ = ∑ A ∈ Q.powersetCard (k+1), ∑ _p ∈ A, ∏ q ∈ A, w q := by
      unfold symWeight
      rw [mul_sum]
      refine sum_congr rfl fun A hA => ?_
      simp [(mem_powersetCard.mp hA).2]
    _ = ∑ A ∈ Q.powersetCard k, ∑ p ∈ Q \ A, (∏ q ∈ A, w q) * w p := by
      rw [sum_sigma', sum_sigma']
      apply sum_nbij' (fun u : (Σ _A : Finset ℕ, ℕ) => ⟨u.1.erase u.2, u.2⟩)
        (fun u => ⟨insert u.2 u.1, u.2⟩)
      · rintro ⟨A, p⟩ h
        simp only [mem_sigma, mem_powersetCard, Finset.mem_sdiff] at h ⊢
        exact ⟨⟨(erase_subset _ _).trans h.1.1, by rw [card_erase_of_mem h.2, h.1.2]; omega⟩,
          h.1.1 h.2, notMem_erase _ _⟩
      · rintro ⟨A, p⟩ h
        simp only [mem_sigma, mem_powersetCard, Finset.mem_sdiff] at h ⊢
        exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2, h.1.2]⟩,
          mem_insert_self _ _⟩
      · rintro ⟨A,p⟩ h
        simp only [mem_sigma] at h
        simp [insert_erase h.2]
      · rintro ⟨A,p⟩ h
        simp only [mem_sigma, Finset.mem_sdiff] at h
        simp [erase_insert h.2.2]
      · rintro ⟨A,p⟩ h
        simp only [mem_sigma] at h
        exact (prod_erase_mul _ _ h.2).symm
    _ = _ := by simp only [mul_sum]

/-- Lower bound an elementary symmetric sum by selecting the primes successively. -/
theorem pow_le_factorial_mul_symWeight (Q : Finset ℕ) (w : ℕ → ℝ) (k : ℕ)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hw : ∀ p ∈ Q, 0 ≤ w p ∧ w p ≤ B) (hroom : L + k * B ≤ ∑ p ∈ Q, w p) :
    L ^ k ≤ (k.factorial : ℝ) * symWeight Q k w := by
  induction k with
  | zero => simp [symWeight]
  | succ k ih =>
    have hstep : L + k * B ≤ ∑ p ∈ Q, w p := by push_cast at hroom; nlinarith
    have hrec : symWeight Q k w * L ≤ (k + 1 : ℝ) * symWeight Q (k+1) w := by
      rw [symWeight_step]
      unfold symWeight
      rw [sum_mul]
      refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_
        (prod_nonneg fun p hp => (hw _ ((mem_powersetCard.mp hA).1 hp)).1)
      rw [sum_sdiff_eq_sub (mem_powersetCard.mp hA).1]
      have hA' : ∑ p ∈ A, w p ≤ k * B := calc
        _ ≤ ∑ _p ∈ A, B := sum_le_sum fun p hp => (hw _ ((mem_powersetCard.mp hA).1 hp)).2
        _ = _ := by simp [(mem_powersetCard.mp hA).2]
      linarith
    calc
      L ^ (k+1) = L^k * L := pow_succ _ _
      _ ≤ (k.factorial : ℝ) * (symWeight Q k w * L) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ih hstep) hL
      _ ≤ k.factorial * ((k + 1 : ℝ) * symWeight Q (k+1) w) :=
        mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg _)
      _ = _ := by rw [Nat.factorial_succ]; push_cast; ring

def primeProduct (D : Finset ℕ) : ℕ := ∏ p ∈ D, p

theorem primeProduct_divisors (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    (primeProduct D).divisors.card = 2^D.card := by
  induction D using Finset.induction_on with
  | empty => simp [primeProduct]
  | insert p D hp ih =>
    have hp' := hD p (mem_insert_self _ _)
    have hD' : ∀ q ∈ D, q.Prime := fun q hq => hD q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (primeProduct D) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp' (hD' q hq)).mpr (fun e => hp (e ▸ hq))
    rw [show primeProduct (insert p D) = p * primeProduct D from prod_insert hp,
      hcop.card_divisors_mul, ih hD', hp'.divisors, card_insert_of_notMem hp, pow_succ]
    simp [Ne.symm hp'.ne_one, mul_comm]

/-- A quantitative lower bound for the upper density, using `k` primes up to `y`. -/
theorem prime_subset_density {M : ℕ} (hM : 1 < M) (Q : Finset ℕ) (k : ℕ) {y ε : ℝ}
    (_hy : 0 < y) (hQ : ∀ p ∈ Q, p.Prime ∧ (p : ℝ) ≤ y) (hMQ : primeProduct Q ∣ M)
    (hsmall : k * Real.log y / Real.log 2 + 2 < ε * (2 : ℝ)^k) :
    (M.totient : ℝ) / M * symWeight Q k (fun p => (p : ℝ)⁻¹) ≤ (smallRatio ε).upperDensity := by
  let A := (Q.powersetCard k).image primeProduct
  have hpD {D : Finset ℕ} (hD : D ∈ Q.powersetCard k) : ∀ p ∈ D, p.Prime :=
    fun p hp => (hQ p ((mem_powersetCard.mp hD).1 hp)).1
  have heq : symWeight Q k (fun p => (p : ℝ)⁻¹) = ∑ a ∈ A, (a : ℝ)⁻¹ := by
    dsimp [A, symWeight]
    rw [sum_image]
    · simp [primeProduct, prod_inv_distrib]
    · intro D hD E hE h
      simpa [primeProduct, Nat.primeFactors_prod (hpD hD), Nat.primeFactors_prod (hpD hE)] using
        congrArg Nat.primeFactors h
  rw [heq]
  apply density_lower_from_divisors hM A
  · intro a ha
    obtain ⟨D,hD,rfl⟩ := mem_image.mp ha
    exact (prod_dvd_prod_of_subset D Q id (mem_powersetCard.mp hD).1).trans hMQ
  · intro a ha
    obtain ⟨D,hD,rfl⟩ := mem_image.mp ha
    have hpos : 0 < primeProduct D := prod_pos fun p hp => (hpD hD p hp).pos
    have hle : (primeProduct D : ℝ) ≤ y ^ k := by
      unfold primeProduct
      push_cast
      rw [← (mem_powersetCard.mp hD).2]
      exact (prod_le_prod (fun p _ => Nat.cast_nonneg (α := ℝ) p)
        (fun p hp => (hQ p ((mem_powersetCard.mp hD).1 hp)).2)).trans_eq (by simp)
    have hlog := Real.log_le_log (by exact_mod_cast hpos) hle
    rw [Real.log_pow] at hlog
    have hnat := Real.natLog_le_logb (primeProduct D) 2
    simp only [Real.logb, Nat.cast_ofNat] at hnat
    rw [primeProduct_divisors D (hpD hD), (mem_powersetCard.mp hD).2, Nat.cast_pow, Nat.cast_ofNat]
    exact lt_of_le_of_lt (add_le_add (hnat.trans
      (div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num)).le)) le_rfl) hsmall

end OMA.Erdos448Bound

open Filter Finset Real Topology
namespace OMA.Erdos448Bound

private theorem totient_ratio (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    ((primeProduct Q).totient : ℝ) / primeProduct Q = ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (primeProduct Q))
  push_cast at h
  have hpos : 0 < primeProduct Q := prod_pos fun p hp => (hQ p hp).pos
  rw [div_eq_iff (by exact_mod_cast hpos.ne')]
  simpa only [primeProduct, Nat.primeFactors_prod hQ, one_div, mul_comm] using h

/-- Mertens' bounds at the cutoff `exp (exp (k/2))`. Discarding finitely many
small primes changes the reciprocal sum by a bounded amount. -/
private theorem primes_for_grid (α : ℝ) (hα : 0 < α) (hα' : α < 1/2) :
    ∃ c > 0, ∀ᶠ k : ℕ in atTop, ∀ ε : ℝ,
      k * exp (k/2) / log 2 + 2 < ε * (2:ℝ)^k →
      c / exp (k/2) * ((α*k)^k / (k.factorial : ℝ)) ≤ (smallRatio ε).upperDensity := by
  obtain ⟨B, hB⟩ := exists_nat_gt ((1/2 - α)⁻¹)
  have hB0 : (0 : ℝ) < B := lt_trans (inv_pos.mpr (sub_pos.mpr hα')) hB
  have hBinv : (B:ℝ)⁻¹ < 1/2 - α := (inv_lt_comm₀ hB0 (sub_pos.mpr hα')).mpr hB
  obtain ⟨C, hC⟩ := OMALib.Mertens.mertens2
  obtain ⟨c, c₂, hc, _hc₂, hprod⟩ := OMALib.Mertens.mertens3
  refine ⟨c, hc, ?_⟩
  let boundary := ∑ p ∈ range B, (p:ℝ)⁻¹
  have hgap : 0 < (1/2 - α - (B : ℝ)⁻¹) := by linarith
  have hlarge := ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hgap).eventually
    (eventually_ge_atTop (C + boundary))
  filter_upwards [hlarge] with k hk
  intro ε hε
  let y : ℝ := exp (exp (k/2))
  have hly : log y = exp (k/2) := Real.log_exp _
  have hy : 2 ≤ y := by
    have hone : 1 ≤ exp ((k : ℝ)/2) := Real.one_le_exp (by positivity)
    dsimp [y]
    linarith [Real.add_one_le_exp (exp ((k : ℝ)/2))]
  let P := Nat.primesLE ⌊y⌋₊
  let Q := P.filter (B ≤ ·)
  let w := fun p : ℕ => (p : ℝ)⁻¹
  have hPQ : Q ⊆ P := filter_subset _ _
  have hpP : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE hp
  have hM : 1 < primeProduct P := by
    have h2 : 2 ∈ P := Nat.mem_primesLE.mpr ⟨Nat.le_floor hy, Nat.prime_two⟩
    exact lt_of_lt_of_le (by decide : 1 < 2) (Finset.single_le_prod' (f := id)
      (fun p hp => (hpP p hp).one_le) h2)
  have hQ : ∀ p ∈ Q, p.Prime ∧ (p : ℝ) ≤ y := by
    intro p hp
    exact ⟨hpP _ (hPQ hp), (Nat.cast_le.mpr (Nat.le_of_mem_primesLE (hPQ hp))).trans
      (Nat.floor_le (by linarith))⟩
  have hw : ∀ p ∈ Q, 0 ≤ w p ∧ w p ≤ (B : ℝ)⁻¹ := by
    intro p hp
    exact ⟨by dsimp [w]; positivity, inv_anti₀ hB0 (by exact_mod_cast (mem_filter.mp hp).2)⟩
  have hdiscard : ∑ p ∈ P \ Q, w p ≤ boundary := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => by dsimp [w]; positivity)
    intro p hp
    have h := mem_sdiff.mp hp
    exact mem_range.mpr (lt_of_not_ge fun hh => h.2 (mem_filter.mpr ⟨h.1, hh⟩))
  have hS : (k:ℝ)/2 - C ≤ ∑ p ∈ P, w p := by
    have h := (abs_le.mp (hC y hy)).1
    rw [hly, Real.log_exp] at h
    simpa only [w, P, one_div] using (by linarith :
      (k:ℝ)/2 - C ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1:ℝ) / p)
  have hadd := sum_sdiff (f := w) hPQ
  have hroom : α*k + k*(B:ℝ)⁻¹ ≤ ∑ p ∈ Q, w p := by
    change C + boundary ≤ (k : ℝ) * (1/2 - α - (B:ℝ)⁻¹) at hk
    linarith
  have hsym : (α*k)^k / (k.factorial : ℝ) ≤ symWeight Q k w := by
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)]
    simpa only [mul_comm] using pow_le_factorial_mul_symWeight Q w k (by positivity) (by positivity) hw hroom
  have hcoef : c / exp (k/2) ≤ ((primeProduct P).totient : ℝ) / primeProduct P := by
    rw [totient_ratio P hpP]
    simpa only [P, hly] using (hprod y hy).1
  refine (mul_le_mul hcoef hsym (by positivity) (by positivity)).trans ?_
  apply prime_subset_density hM Q k (y := y) (by linarith) hQ
    (prod_dvd_prod_of_subset Q P id hPQ)
  simpa only [hly] using hε

private theorem eventually_linear_lt_exp (A B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, A * k + B < exp (δ * k) := by
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) * exp (-(δ*k))) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ hδ).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h0 : Tendsto (fun k : ℕ => exp (-(δ*k))) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 δ hδ).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun k : ℕ => (A*k+B) / exp (δ*k)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, ← Real.exp_neg, add_mul, mul_assoc] using (h1.const_mul A).add (h0.const_mul B)
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1)] with k hk
  exact (div_lt_one (Real.exp_pos _)).mp hk

private theorem factorial_upper : ∃ C > 0, ∀ k : ℕ, 0 < k →
    (k.factorial : ℝ) ≤ C*k * ((k:ℝ) / exp 1)^k := by
  refine ⟨2 * Stirling.stirlingSeq 1, mul_pos (by norm_num) (Stirling.stirlingSeq'_pos 0), ?_⟩
  rintro (_ | n) h
  · omega
  let k := n+1
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.succ_pos n
  have hst : Stirling.stirlingSeq k ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  have hd : 0 < sqrt (2 * k : ℝ) * ((k:ℝ) / exp 1)^k := by positivity
  have hh := (div_le_iff₀ hd).mp hst
  have hsqrt : sqrt (2*k : ℝ) ≤ 2*k := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  change (k.factorial : ℝ) ≤ _
  calc
    _ ≤ Stirling.stirlingSeq 1 * (sqrt (2*k : ℝ) * ((k:ℝ) / exp 1)^k) := hh
    _ ≤ Stirling.stirlingSeq 1 * (2*k * ((k:ℝ) / exp 1)^k) := by
      gcongr
      exact (Stirling.stirlingSeq'_pos 0).le
    _ = _ := by change _ = 2 * Stirling.stirlingSeq 1 * (k : ℝ) * _; ring

noncomputable def rate : ℝ := log 2 - 1/2

theorem rate_pos : 0 < rate := by unfold rate; linarith [Real.log_two_gt_d9]

/-- At threshold `exp (-s k)` the exceptional set has upper density at least
`exp (-u k)`, for every `s < log 2 - 1/2 < u`. -/
theorem grid_lower {s u : ℝ} (hs : s < rate) (hu : rate < u) :
    ∀ᶠ k : ℕ in atTop, exp (-u * k) ≤ (smallRatio (exp (-s*k))).upperDensity := by
  let δ := (u - rate)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let α := exp (-log 2 - δ)
  have hα' : α < 1/2 := by
    have h : α < exp (-log 2) := Real.exp_lt_exp.mpr (by linarith)
    simpa [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ)<2), one_div] using h
  obtain ⟨c, hc, hpacket⟩ := primes_for_grid α (Real.exp_pos _) hα'
  obtain ⟨C, hC, hfac⟩ := factorial_upper
  filter_upwards [hpacket, eventually_gt_atTop 0,
    eventually_linear_lt_exp (1/log 2) 2 (sub_pos.mpr hs),
    eventually_linear_lt_exp (C/c) 0 hδ] with k hpack hk hthreshold hloss
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hth : (k:ℝ) * exp (k/2) / log 2 + 2 < exp (-s*k) * 2^k := by
    have h1 : 1 ≤ exp ((k:ℝ)/2) := Real.one_le_exp (by positivity)
    calc
      _ ≤ ((1/log 2)*k+2) * exp (k/2) := by
        rw [add_mul, show 1/log 2 * (k:ℝ) * exp (k/2) = k * exp (k/2) / log 2 by ring]
        linarith
      _ < exp ((rate-s)*k) * exp (k/2) := mul_lt_mul_of_pos_right hthreshold (exp_pos _)
      _ = _ := by
        have htwo : (2:ℝ)^k = exp (k * log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
        rw [htwo, ← Real.exp_add, ← Real.exp_add]
        congr 1; unfold rate; ring
  refine le_trans ?_ (hpack _ hth)
  have hfacpos : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hexp : (α * exp 1)^k = exp ((1 - log 2 - δ)*k) := by
    dsimp [α]
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1; ring
  have hratio : (α * exp 1)^k / (C*k) ≤ (α*k)^k / (k.factorial : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hC hk') hfacpos]
    calc
      _ ≤ (α * exp 1)^k * (C*k * ((k:ℝ) / exp 1)^k) :=
        mul_le_mul_of_nonneg_left (hfac k hk) (by positivity)
      _ = _ := by rw [mul_left_comm, ← mul_pow, show α * exp 1 * (↑k / exp 1) = α*k by field_simp, mul_comm (C*k)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hratio (by positivity))
  rw [hexp]
  have he : exp ((1-log 2-δ)*k) = exp (-u*k) * exp (k/2) * exp (δ*k) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [δ, rate]; ring
  rw [he]
  have hck : C*k ≤ c * exp (δ*k) := by
    have : (C*k)/c < exp (δ*k) := by convert hloss using 1; ring
    exact le_of_lt (by simpa [mul_comm] using (div_lt_iff₀ hc).mp this)
  calc
    exp (-u*k) ≤ exp (-u*k) * (c * exp (δ*k) / (C*k)) := by
      apply le_mul_of_one_le_right (exp_pos _).le
      exact (one_le_div (mul_pos hC hk')).mpr hck
    _ = _ := by field_simp

end OMA.Erdos448Bound

open Filter Finset Real Topology Erdos448
namespace OMA.Erdos448Bound

private theorem smallRatio_upperDensity_mono : Monotone fun ε => (smallRatio ε).upperDensity := by
  intro a b hab
  have hsub : smallRatio a ⊆ smallRatio b := fun n hn =>
    lt_of_lt_of_le hn (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))
  refine Filter.limsup_le_limsup (.of_forall fun n => ?_)
    (isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) fun n => by positivity)
    (isBoundedUnder_of_eventually_le (.of_forall fun n => Set.partialDensity_le_one _ Set.univ n))
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub)

/-- The full lower half of the Erdős–Tenenbaum exponent, for every sufficiently small
positive real threshold. -/
theorem density_power_lower {p : ℝ} (hp : 1 < p) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε^p ≤ (smallRatio ε).upperDensity := by
  have hp0 : 0 < p := by linarith
  have hdiv : rate/p < rate := (div_lt_iff₀ hp0).mpr (by nlinarith [rate_pos])
  obtain ⟨s, hs₁, hs₂⟩ := exists_between hdiv
  have hs : 0 < s := lt_trans (div_pos rate_pos hp0) hs₁
  obtain ⟨u, hu₁, hu₂⟩ := exists_between ((div_lt_iff₀ hp0).mp hs₁)
  have hu : 0 < u := rate_pos.trans hu₁
  let t := fun ε : ℝ => -log ε / s
  have ht : Tendsto t (𝓝[>] 0) atTop :=
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hs
  have hg := (tendsto_nat_ceil_atTop.comp ht).eventually (grid_lower hs₂ hu₁)
  have hlarge := (ht.atTop_mul_const (sub_pos.mpr hu₂)).eventually (eventually_ge_atTop u)
  filter_upwards [self_mem_nhdsWithin, hg, hlarge, ht.eventually (eventually_ge_atTop 0)]
    with ε hε hgrid hbig ht0
  change 0 < ε at hε
  let k := ⌈t ε⌉₊
  have hk₁ : t ε ≤ k := Nat.le_ceil _
  have hk₂ : (k:ℝ) < t ε + 1 := Nat.ceil_lt_add_one ht0
  have hts : t ε * s = -log ε := div_mul_cancel₀ _ hs.ne'
  have hexp : exp (-s*k) ≤ ε := by
    rw [← Real.le_log_iff_exp_le hε]
    nlinarith [mul_le_mul_of_nonneg_right hk₁ hs.le]
  calc
    ε^p = exp (log ε * p) := Real.rpow_def_of_pos hε _
    _ ≤ exp (-u*k) := by
      apply Real.exp_le_exp.mpr
      change u ≤ t ε * (s*p-u) at hbig
      nlinarith [mul_lt_mul_of_pos_right hk₂ hu, congrArg (· * p) hts]
    _ ≤ (smallRatio (exp (-s*k))).upperDensity := hgrid
    _ ≤ _ := smallRatio_upperDensity_mono hexp

end OMA.Erdos448Bound

theorem sol_h1 : OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1.H1 := by
  intro p hp
  exact OMA.Erdos448Bound.density_power_lower hp

end Child1

section Child2


/-
# The Hall–Tenenbaum upper bound for dyadic divisor occupancy

We bound the number of squarefree inputs with sparse divisor occupancy at every
finite cutoff. The energy of close divisor pairs is grouped by the largest
prime in their reduced support. Small supports use a fractional prime weight,
and large supports use a Rankin estimate. Summing over powerful factors
extends the finite bound to all inputs before taking the upper density.

The powerful decomposition is adapted from the Apache-2.0 open-math-agents proof
`Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.H3.lean`. The density
monotonicity and the coprime factor argument are adapted from its Apache-2.0
reduction `Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H2.R1.lean`
(credited there to @marcusbuffett). The Mertens estimates in this file are from
the staged Apache-2.0 proof `Erdos448.erdos_448.variants.erdos_tenenbaum.R1.H1.lean`
(credit @deepqntm, with the estimates taken there from the Romanoff proof).
-/

namespace OMA.HT448

open Erdos448 Filter Set
open scoped Topology

def Powerful (d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → p ^ 2 ∣ d

theorem powerful_split (n : ℕ) : 0 < n →
    ∃ d m : ℕ, 0 < d ∧ n = d * m ∧ d.Coprime m ∧ Squarefree m ∧ Powerful d := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    by_cases hk1 : k = 1
    · subst hk1
      refine ⟨1, p, one_pos, by simp, Nat.coprime_one_left p, hp.squarefree, ?_⟩
      intro q hq hqd
      have := Nat.le_of_dvd one_pos hqd
      have := hq.two_le
      omega
    · refine ⟨p ^ k, 1, pow_pos hp.pos k, by simp, Nat.coprime_one_right _, squarefree_one, ?_⟩
      intro q hq hqd
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqd)
      subst hqp
      exact pow_dvd_pow q (by omega)
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one =>
    intro _
    refine ⟨1, 1, one_pos, by simp, Nat.coprime_one_left 1, squarefree_one, ?_⟩
    intro q hq hqd
    have := Nat.le_of_dvd one_pos hqd
    have := hq.two_le
    omega
  | coprime a b ha hb hab iha ihb =>
    intro _
    obtain ⟨d₁, m₁, hd₁, rfl, hc₁, hs₁, hp₁⟩ := iha (by omega)
    obtain ⟨d₂, m₂, hd₂, rfl, hc₂, hs₂, hp₂⟩ := ihb (by omega)
    have h12 : Nat.Coprime d₁ m₂ :=
      (hab.coprime_dvd_right (dvd_mul_left m₂ d₂)).coprime_dvd_left (dvd_mul_right d₁ m₁)
    have h21 : Nat.Coprime d₂ m₁ :=
      (hab.symm.coprime_dvd_right (dvd_mul_left m₁ d₁)).coprime_dvd_left (dvd_mul_right d₂ m₂)
    have hmm : Nat.Coprime m₁ m₂ :=
      (hab.coprime_dvd_right (dvd_mul_left m₂ d₂)).coprime_dvd_left (dvd_mul_left m₁ d₁)
    refine ⟨d₁ * d₂, m₁ * m₂, Nat.mul_pos hd₁ hd₂, by ring, ?_, ?_, ?_⟩
    · exact Nat.Coprime.mul_left (Nat.Coprime.mul_right hc₁ h12) (Nat.Coprime.mul_right h21 hc₂)
    · exact (Nat.squarefree_mul hmm).mpr ⟨hs₁, hs₂⟩
    · intro q hq hqd
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
      · exact Dvd.dvd.mul_right (hp₁ q hq h) d₂
      · exact Dvd.dvd.mul_left (hp₂ q hq h) d₁

private theorem upperMono {S T : Set ℕ} (h : S ⊆ T) : S.upperDensity ≤ T.upperDensity := by
  apply Filter.limsup_le_limsup
  · apply Filter.Eventually.of_forall
    intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Set.ncard_le_ncard
      (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left Set.univ h))
      ((Set.finite_Iio n).subset Set.inter_subset_right)
  · exact isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun _ => by unfold Set.partialDensity; positivity)
  · exact isBoundedUnder_of_eventually_le (a := (1:ℝ))
      (Filter.Eventually.of_forall (fun _ => Set.partialDensity_le_one _ _ _))


def bad (t : ℝ) : Set ℕ := {m | (tauPlus m : ℝ) < t * m.divisors.card}

def squareBad (t : ℝ) : Set ℕ := {m | Squarefree m ∧ m ∈ bad t}

theorem bad_subset (t : ℝ) : bad t ⊆
    {n | ∃ d m : ℕ, 0 < d ∧ Powerful d ∧ n = d * m ∧ m ∈ squareBad (t * d.divisors.card)} := by
  intro n hn
  change (tauPlus n : ℝ) < t * n.divisors.card at hn
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp [tauPlus] at hn
  obtain ⟨d,m,hd,rfl,hdm,hm,hdf⟩ := powerful_split n (Nat.pos_of_ne_zero hn0)
  refine ⟨d,m,hd,hdf,rfl,hm,?_⟩
  have hdiv : m.divisors ⊆ (d*m).divisors := by
    intro a ha
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ha).1.trans (dvd_mul_left _ _),hn0⟩
  have hτ : tauPlus m ≤ tauPlus (d*m) := Finset.card_le_card (Finset.image_subset_image hdiv)
  rw [hdm.card_divisors_mul, Nat.cast_mul, ← mul_assoc] at hn
  exact lt_of_le_of_lt (by exact_mod_cast hτ) hn

def dilationBound : Prop := ∃ K > (0:ℝ), ∀ c : ℝ, 0 ≤ c → ∀ B : ℕ → Set ℕ,
    (∀ d, 0 < d → Powerful d → (B d).upperDensity ≤ c * d.divisors.card) →
    {n | ∃ d m : ℕ, 0 < d ∧ Powerful d ∧ n = d*m ∧ m ∈ B d}.upperDensity ≤ K*c

private theorem density_le_one (A : Set ℕ) : A.upperDensity ≤ 1 := by
  apply Filter.limsup_le_of_le
  · exact isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun _ => by unfold Set.partialDensity; positivity)
  · exact .of_forall (fun n => Set.partialDensity_le_one _ _ n)

private theorem density_nonneg (A : Set ℕ) : 0 ≤ A.upperDensity := by
  apply Filter.le_limsup_of_le
  · exact isBoundedUnder_of_eventually_le (a := (1:ℝ))
      (Filter.Eventually.of_forall (fun _ => Set.partialDensity_le_one _ _ _))
  · intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    exact le_trans (by unfold Set.partialDensity; positivity) hn

theorem of_squarefree (dilate : dilationBound)
    (square : ∃ C > (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      (squareBad t).upperDensity ≤ C * (t * Real.log (2/t))) :
    type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_upper_bound := by
  obtain ⟨C,hC,hs⟩ := square
  obtain ⟨K,hK,hD⟩ := dilate
  let M := max C 4
  have hM : 0 < M := hC.trans_le (le_max_left ..)
  apply Asymptotics.IsBigO.of_bound (K*M)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [pos, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht ht'
  change t < 1/2 at ht'
  have hlog : 1/2 ≤ Real.log (2/t) := by
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ 2/t by rw [le_div_iff₀ ht]; linarith)
    linarith [Real.log_two_gt_d9]
  let B (d : ℕ) := squareBad (t*d.divisors.card)
  have bound := hD (M*(t*Real.log (2/t))) (by positivity) B (by
    intro d hd _
    let D : ℝ := d.divisors.card
    have h1 : 1 ≤ D := by
      dsimp [D]
      exact_mod_cast (show 1 ≤ d.divisors.card from Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hd.ne'⟩)
    change (squareBad (t*D)).upperDensity ≤ M*(t*Real.log (2/t))*D
    have htD : 0 < t * D := by positivity
    by_cases h : t*D ≤ 1/2
    · refine (hs _ htD h).trans ?_
      have hr : Real.log (2/(t*D)) ≤ Real.log (2/t) := by
        apply Real.log_le_log (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) ht (by nlinarith)
      calc
        _ ≤ C * ((t*D) * Real.log (2/t)) := by gcongr
        _ ≤ M * ((t*D) * Real.log (2/t)) := by
          apply mul_le_mul_of_nonneg_right (le_max_left ..)
          positivity
        _ = _ := by ring
    · refine (density_le_one _).trans ?_
      have h4 : 4 ≤ M := le_max_right ..
      have h2 : 2 ≤ M * Real.log (2/t) := by nlinarith [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ Real.log (2/t) by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) htD.le])
  change ‖(bad t).upperDensity‖ ≤ K*M*‖t*Real.log (2/t)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa [mul_assoc] using (upperMono (bad_subset t)).trans bound

def energy (n : ℕ) : ℕ :=
  ∑ k ∈ n.divisors.image (Nat.log 2), ((n.divisors.filter (fun d => Nat.log 2 d = k)).card)^2

theorem energy_bound (n : ℕ) : n.divisors.card ^ 2 ≤ tauPlus n * energy n := by
  simpa only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_eq_sum_card_image, tauPlus, energy] using Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) (n.divisors.image (Nat.log 2))
    (fun _ => 1) (fun k => (n.divisors.filter (fun d => Nat.log 2 d = k)).card)

/-- Prime harmonic mass in an interval whose upper endpoint is at most four
times its lower endpoint. The lower endpoint can be larger than the scale y. -/
theorem short_prime_mass (S : Finset ℕ) {y v : ℝ} (hy : 1 < y) (hyv : y ≤ v)
    (hS : ∀ p ∈ S, p.Prime ∧ v ≤ (p:ℝ) ∧ (p:ℝ) ≤ 4*v) :
    ∑ p ∈ S, (1:ℝ)/p ≤ 4 * Real.log 4 / Real.log y := by
  have hv : 0 < v := by linarith
  have hlog := Real.log_pos hy
  have hsum : (∑ p ∈ S, (1:ℝ)/p) * (v * Real.log y) ≤ Chebyshev.theta (4*v) := by
    rw [Finset.sum_mul, Chebyshev.theta_eq_sum_primesLE]
    apply le_trans (b := ∑ p ∈ S, Real.log p)
    · apply Finset.sum_le_sum
      intro p hp
      obtain ⟨_,hvp,_⟩ := hS p hp
      have hp0 : 0 < (p:ℝ) := hv.trans_le hvp
      calc
        _ = (v / p) * Real.log y := by ring
        _ ≤ 1 * Real.log y := mul_le_mul_of_nonneg_right ((div_le_one hp0).2 hvp) hlog.le
        _ ≤ _ := by simpa using Real.log_le_log (by linarith : 0 < y) (hyv.trans hvp)
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hS p hp).2.2,(hS p hp).1⟩
      · intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
  have h := hsum.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  apply (le_div_iff₀ hlog).2
  apply (mul_le_mul_iff_left₀ hv).mp
  nlinarith only [h]

/-- Squarefree logarithmic mean estimate obtained by deleting one prime at a time. -/
theorem log_mean_le (X : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ n, ¬Squarefree n → f n = 0)
    (hdel : ∀ n, Squarefree n → ∀ p ∈ n.primeFactors, f n ≤ f (n/p)) :
    (∑ n ∈ Finset.Icc 1 X, f n * Real.log n) ≤
      Real.log 4 * X * ∑ m ∈ Finset.Icc 1 X, f m / m := by
  classical
  let I := Finset.Icc 1 X
  let S := I.sigma (fun n => n.primeFactors)
  let T := I.sigma (fun m => Nat.primesLE (X/m))
  let g (i : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨i.1/i.2, i.2⟩
  let F (i : Σ _ : ℕ, ℕ) := f i.1 * Real.log i.2
  have memS {n p : ℕ} (h : (⟨n,p⟩ : Σ _ : ℕ, ℕ) ∈ S) :
      (1 ≤ n ∧ n ≤ X) ∧ p ∈ n.primeFactors := by simpa [S,I] using h
  have hinj : Set.InjOn g S := by
    rintro ⟨n,p⟩ hn ⟨m,q⟩ hm he
    obtain hpq : p = q := congrArg Sigma.snd he
    subst q
    have hd : n/p = m/p := congrArg Sigma.fst he
    have hn' := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (memS hn).2)
    have hm' := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (memS hm).2)
    have : n = m := by rw [← hn',hd,hm']
    subst m
    rfl
  have hsub : S.image g ⊆ T := by
    intro i hi
    obtain ⟨⟨n,p⟩,hn,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨hn1,hnX⟩,hp⟩ := memS hn
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hm : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn1 hd) hpr.pos
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hm,(Nat.div_le_self ..).trans hnX⟩,
      Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le hm).2 (by change p * (n/p) ≤ X; rwa [Nat.mul_div_cancel' hd]),hpr⟩⟩
  calc
    _ ≤ ∑ n ∈ I, ∑ p ∈ n.primeFactors, f (n/p) * Real.log p := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : Squarefree n
      · have he : Real.log n = ∑ p ∈ n.primeFactors, Real.log p := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn, Nat.cast_prod]
          exact Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
        rw [he, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_right (hdel n hn p hp)
        exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      · rw [hs n hn, zero_mul]
        exact Finset.sum_nonneg fun p hp => mul_nonneg (hf _) (Real.log_nonneg
          (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
    _ = ∑ i ∈ S.image g, F i := by rw [Finset.sum_image hinj]; exact Finset.sum_sigma' ..
    _ ≤ ∑ i ∈ T, F i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro i hi _
      exact mul_nonneg (hf _) (Real.log_nonneg (by exact_mod_cast
        (Nat.mem_primesLE.mp (Finset.mem_sigma.mp hi).2).2.one_le))
    _ = ∑ m ∈ I, f m * Chebyshev.theta (X/m : ℕ) := by
      simp only [T,F,Finset.sum_sigma,Chebyshev.theta_eq_sum_primesLE_log,Finset.mul_sum]
    _ ≤ ∑ m ∈ I, Real.log 4 * X * (f m / m) := by
      apply Finset.sum_le_sum
      intro m hm
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm1
      have hc : ((X/m : ℕ):ℝ) ≤ X / (m:ℝ) := Nat.cast_div_le
      calc
        _ ≤ f m * (Real.log 4 * ((X/m : ℕ):ℝ)) :=
          mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (by positivity)) (hf _)
        _ ≤ f m * (Real.log 4 * (X/(m:ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) (hf _)
        _ = _ := by ring
    _ = _ := (Finset.mul_sum ..).symm

noncomputable def squareWeight (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  if Squarefree n then ∏ p ∈ n.primeFactors, a p else 0

theorem squareWeight_harmonic (X : ℕ) (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) :
    (∑ n ∈ Finset.Icc 1 X, squareWeight a n / n) ≤
      ∏ p ∈ Nat.primesLE X, (1 + a p / p) := by
  classical
  let S := (Finset.Icc 1 X).filter Squarefree
  let w (s : Finset ℕ) := ∏ p ∈ s, a p / (p:ℝ)
  have hinj : Set.InjOn Nat.primeFactors S := by
    intro m hm n hn h
    have hm' : Squarefree m := (Finset.mem_filter.mp hm).2
    have hn' : Squarefree n := (Finset.mem_filter.mp hn).2
    exact (Nat.prod_primeFactors_of_squarefree hm').symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) h).trans (Nat.prod_primeFactors_of_squarefree hn'))
  have hsub : S.image Nat.primeFactors ⊆ (Nat.primesLE X).powerset := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ht
    apply Finset.mem_powerset.mpr
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2, Nat.prime_of_mem_primeFactors hp⟩
  calc
    _ = ∑ n ∈ S, w n.primeFactors := by
      dsimp only [S]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      by_cases hn : Squarefree n
      · simp only [w, squareWeight, if_pos hn, Finset.prod_div_distrib]
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
      · simp [squareWeight, hn]
    _ = ∑ t ∈ S.image Nat.primeFactors, w t := (Finset.sum_image hinj).symm
    _ ≤ ∑ t ∈ (Nat.primesLE X).powerset, w t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
        Finset.prod_nonneg (fun p _ => div_nonneg (ha p) (Nat.cast_nonneg _)))
    _ = _ := (Finset.prod_one_add _).symm

theorem weighted_log_sum (X : ℕ) (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) :
    (∑ n ∈ Finset.Icc 1 X, squareWeight a n * Real.log n) ≤
      Real.log 4 * X * ∏ p ∈ Nat.primesLE X, (1 + a p / p) := by
  refine (log_mean_le X (squareWeight a) ?_ ?_ ?_).trans ?_
  · intro n
    unfold squareWeight
    split
    · exact Finset.prod_nonneg (fun p _ => ha p)
    · rfl
  · intro n hn
    simp [squareWeight, hn]
  · intro n hn p hp
    have hd := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    simp only [squareWeight, if_pos hn, if_pos (hn.squarefree_of_dvd hd)]
    exact Finset.prod_le_prod_of_subset_of_le_one (Nat.primeFactors_mono hd hn.ne_zero)
      (fun i _ => ha i) (fun i _ _ => ha' i)

  · exact mul_le_mul_of_nonneg_left (squareWeight_harmonic X a ha) (by positivity)

/-- A uniform finite exponential-moment bound for divisibility by distinct
primes. Taking constant local weight z−1 gives the upper tail of the number
of small prime factors. -/
theorem prime_moment (X : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p) :
    (∑ i ∈ Finset.range X, ∏ p ∈ P, (1 + if p ∣ i+1 then a p else 0)) ≤
      X * ∏ p ∈ P, (1 + a p / p) := by
  classical
  have hlocal (D : Finset ℕ) (hD : D ∈ P.powerset) (i : ℕ) :
      (∏ p ∈ D, (if p ∣ i+1 then a p else 0)) =
        if (∏ p ∈ D, p) ∣ i+1 then ∏ p ∈ D, a p else 0 := by
    by_cases h : ∀ p ∈ D, p ∣ i+1
    · have hsub : D ⊆ (i+1).primeFactors :=
        fun p hp => Nat.mem_primeFactors.mpr ⟨hP p (Finset.mem_powerset.mp hD hp),h p hp,by omega⟩
      have hdiv := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub).trans
        (Nat.prod_primeFactors_dvd _)
      rw [if_pos hdiv]
      exact Finset.prod_congr rfl fun p hp => if_pos (h p hp)
    · push Not at h
      obtain ⟨p,hp,hnd⟩ := h
      have hnot : ¬(∏ p ∈ D, p) ∣ i+1 := fun hd =>
        hnd ((Finset.dvd_prod_of_mem (fun k : ℕ => k) hp).trans hd)
      rw [if_neg hnot]
      exact Finset.prod_eq_zero hp (if_neg hnd)
  simp_rw [Finset.prod_one_add]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D hD
  simp_rw [hlocal D hD, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_multiples, Finset.prod_div_distrib, ← Nat.cast_prod]
  calc
    _ ≤ ((X:ℝ) / (∏ p ∈ D, p : ℕ)) * ∏ p ∈ D, a p :=
      mul_le_mul_of_nonneg_right Nat.cast_div_le (Finset.prod_nonneg fun p _ => ha p)
    _ = _ := by ring

end OMA.HT448

namespace OMA.HT448.Mertens

open scoped Classical
open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / Real.log 2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      mertens1Const / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      (mertens1Const + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        (mertens1Const + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / Real.log 2 + mertens1Const / Real.log 2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith


end OMA.HT448.Mertens

namespace OMA.HT448

/-- Euler-product saving from downweighting primes up to Y. The exponential
form keeps both prime cutoffs visible. -/
theorem cutoff_product {X Y : ℕ} (hY : 2 ≤ Y) (hYX : Y ≤ X) {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∏ p ∈ Nat.primesLE X, (1 + (if p ≤ Y then q else 1) / p)) ≤
      Real.exp (Real.log (Real.log X) - (1-q) * Real.log (Real.log Y) +
        (2-q)*Mertens.mertens2NatConst) := by
  apply (Real.prod_one_add_le_exp_sum _ (fun p : ℕ =>
    div_nonneg (show 0 ≤ (if p ≤ Y then q else 1) by split <;> positivity) (Nat.cast_nonneg _))).trans
  apply Real.exp_le_exp.mpr
  have heq : (Nat.primesLE X).filter (fun p => p ≤ Y) = Nat.primesLE Y := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hYX, h.2⟩,h.1⟩⟩
  have hsplit : (∑ p ∈ Nat.primesLE X, (if p ≤ Y then q else 1) / p) =
      (∑ p ∈ Nat.primesLE X, (1:ℝ)/p) - (1-q) * ∑ p ∈ Nat.primesLE Y, (1:ℝ)/p := by
    rw [← heq, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    split <;> ring
  rw [hsplit]
  have hx := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat X (hY.trans hYX))).2
  have hy := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).1
  nlinarith [mul_nonneg (sub_nonneg.mpr hq1)
    (sub_nonneg.mpr hy)]

/-- Remove the logarithm in the weighted mean by splitting at the square root.
All cutoffs and constants here are finite. -/
theorem weighted_count {X : ℕ} (hX : 2 ≤ X) (a : ℕ → ℝ)
    (ha : ∀ p, 0 ≤ a p) (ha' : ∀ p, a p ≤ 1) :
    (∑ n ∈ Finset.Icc 1 X, squareWeight a n) ≤
      Real.sqrt X + (2 / Real.log X) * (Real.log 4 * X *
        ∏ p ∈ Nat.primesLE X, (1 + a p / p)) := by
  classical
  let I := Finset.Icc 1 X
  let M := ⌊Real.sqrt X⌋₊
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hsmall : (∑ n ∈ I, (if n ≤ M then (1:ℝ) else 0)) ≤ Real.sqrt X := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    apply le_trans (b := (M:ℝ)) _ (Nat.floor_le (Real.sqrt_nonneg _))
    exact_mod_cast (show (I.filter (fun n => n ≤ M)).card ≤ M by
      have hsub : I.filter (fun n => n ≤ M) ⊆ Finset.Icc 1 M :=
        fun n hn => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1,
          (Finset.mem_filter.mp hn).2⟩
      simpa using Finset.card_le_card hsub)
  have hmajor (n : ℕ) (hn : n ∈ I) : squareWeight a n ≤
      (if n ≤ M then (1:ℝ) else 0) + (2 / Real.log X) * (squareWeight a n * Real.log n) := by
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hwn : 0 ≤ squareWeight a n := by
      unfold squareWeight
      split
      · exact Finset.prod_nonneg (fun p _ => ha p)
      · rfl
    by_cases h : n ≤ M
    · rw [if_pos h]
      have hw1 : squareWeight a n ≤ 1 := by
        unfold squareWeight
        split
        · exact Finset.prod_le_one (fun p _ => ha p) (fun p _ => ha' p)
        · norm_num
      have hl := Real.log_nonneg (by exact_mod_cast hn1 : (1:ℝ) ≤ n)
      exact hw1.trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg h, zero_add]
      have hn' : Real.sqrt X < n := (Nat.floor_lt' (by omega)).mp (lt_of_not_ge h)
      have hl := Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hn'.le
      rw [Real.log_sqrt (Nat.cast_nonneg _)] at hl
      have hc : 1 ≤ 2/Real.log X * Real.log n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) hwn]
  have h := Finset.sum_le_sum hmajor
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  exact h.trans (add_le_add hsmall
    (mul_le_mul_of_nonneg_left (weighted_log_sum X a ha ha') (by positivity)))

/-- The Rankin tilt used for large divisor supports costs only an absolute
constant in the Euler product, uniformly for h log Y at most two. -/
theorem rankin_product {Y : ℕ} (hY : 2 ≤ Y) {h : ℝ} (hh : 0 ≤ h)
    (ht : h * Real.log Y ≤ 2) :
    (∏ p ∈ Nat.primesLE Y, (1 + (p:ℝ)^h / p)) ≤
      Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2) * Real.log Y := by
  have hy : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  apply (Real.prod_one_add_le_exp_sum _ (fun p : ℕ =>
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _))).trans
  rw [← Real.exp_log hlog, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl (p : ℕ) (hp : p ∈ Nat.primesLE Y) :
      (p:ℝ)^h / p ≤ 1/p + Real.exp 2 * h * (Real.log p / p) := by
    obtain ⟨hpY,hpr⟩ := Nat.mem_primesLE.mp hp
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    have hz : 0 ≤ Real.log p * h :=
      mul_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_le)) hh
    have hz2 : Real.log p * h ≤ 2 := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 (by exact_mod_cast hpY)) hh).trans ht
    let z := Real.log p * h
    have he : Real.exp z ≤ 1 + Real.exp 2 * z := by
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-z)) (Real.exp_nonneg z)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
      nlinarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz2) hz]
    rw [Real.rpow_def_of_pos hp0]
    calc
      _ ≤ (1 + Real.exp 2 * z) / p := div_le_div_of_nonneg_right he hp0.le
      _ = _ := by dsimp [z]; ring
  have hs := Finset.sum_le_sum hl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hM := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).2
  have h4 : Real.log 4 ≤ 2 * Real.log Y := by
    have hl2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hy
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num at *
    linarith
  have hweighted : Real.exp 2 * h * (∑ p ∈ Nat.primesLE Y, Real.log p / p) ≤ 6 * Real.exp 2 := by
    have hp := (Mertens.sum_log_div_le_nat Y).trans (show Real.log Y + Real.log 4 ≤ 3 * Real.log Y by linarith)
    have h3 : h * (∑ p ∈ Nat.primesLE Y, Real.log p / p) ≤ 6 := by
      nlinarith [mul_le_mul_of_nonneg_left hp hh]
    nlinarith [mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg 2)]
  linarith

/-- The number of distinct prime divisors of n at most Y. -/
def omegaLE (Y n : ℕ) : ℕ := ((Nat.primesLE Y).filter (fun p => p ∣ n)).card

/-- Uniform finite tail estimate for the exceptional set, in exponential
form. Its exponent is strictly negative when z = b = 5/4. -/
theorem exceptional_count (X Y : ℕ) (hY : 2 ≤ Y) {z : ℝ} (hz : 1 < z) (b : ℝ) :
    (((Finset.range X).filter (fun i =>
      b * Real.log (Real.log Y) < omegaLE Y (i+1))).card : ℝ) ≤
      X * Real.exp ((z-1) * Mertens.mertens2NatConst +
        (z-1-b*Real.log z) * Real.log (Real.log Y)) := by
  classical
  let P := Nat.primesLE Y
  let I := (Finset.range X).filter (fun i => b * Real.log (Real.log Y) < omegaLE Y (i+1))
  let u := b * Real.log (Real.log Y) * Real.log z
  have hz0 : 0 < z := by linarith
  have hzlog := Real.log_pos hz
  have hmoment := prime_moment X P (fun _ hp => (Nat.mem_primesLE.mp hp).2)
    (fun _ => z-1) (fun _ => by linarith)
  have he (i : ℕ) : (∏ p ∈ P, (1 + if p ∣ i+1 then z-1 else 0)) =
      z^(omegaLE Y (i+1)) := by
    unfold omegaLE
    rw [← Finset.prod_const]
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    split <;> ring
  simp_rw [he] at hmoment
  have hmark : (I.card:ℝ) * Real.exp u ≤ ∑ i ∈ Finset.range X, z^(omegaLE Y (i+1)) := by
    calc
      _ = ∑ _i ∈ I, Real.exp u := by simp
      _ ≤ ∑ i ∈ I, z^(omegaLE Y (i+1)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hz0]
        apply Real.exp_le_exp.mpr
        dsimp [u]
        simpa [mul_comm (Real.log z)] using
          (mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2.le hzlog.le)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun i _ _ => pow_nonneg hz0.le _)
  have hp := Real.prod_one_add_le_exp_sum P (f := fun p => (z-1)/p)
    (fun p => div_nonneg (by linarith) (Nat.cast_nonneg _))
  have hsum : (∑ p ∈ P, (z-1)/(p:ℝ)) ≤ (z-1)*(Mertens.mertens2NatConst + Real.log (Real.log Y)) := by
    have hm := (abs_le.mp (Mertens.abs_sum_inv_sub_log_log_le_nat Y hY)).2
    calc
      _ = (z-1)*∑ p ∈ P, (1:ℝ)/p := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [P]; linarith) (by linarith)
  have hall := (hmark.trans hmoment).trans
    (mul_le_mul_of_nonneg_left (hp.trans (Real.exp_le_exp.mpr hsum)) (Nat.cast_nonneg X))
  change (I.card:ℝ) ≤ _
  apply (mul_le_mul_iff_left₀ (Real.exp_pos u)).mp
  calc
    _ ≤ (X:ℝ) * Real.exp ((z-1)*(Mertens.mertens2NatConst + Real.log (Real.log Y))) := hall
    _ = ((X:ℝ) * Real.exp ((z-1)*Mertens.mertens2NatConst +
        (z-1-b*Real.log z)*Real.log (Real.log Y))) * Real.exp u := by
      rw [mul_assoc (X:ℝ) _ (Real.exp u), ← Real.exp_add]
      congr 2
      dsimp [u]
      ring

/-- Choose a support D and then the primes of D placed on the first side of
an ordered coprime pair. The number of orientations cancels the pair weight. -/
theorem sum_orientations (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ D ∈ P.powerset, ∑ _A ∈ D.powerset, (1/2 : ℝ)^D.card * ∏ p ∈ D, w p) =
      ∏ p ∈ P, (1+w p) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro D _
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_assoc, ← mul_pow]
  norm_num

theorem decay_exponents :
    0 < (5/4 : ℝ) * Real.log (5/4) - 1/4 ∧
    1/12 < (1/2 : ℝ) + (5/4) * Real.log (3/4) := by
  constructor
  · have h := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (5/4 : ℝ)⁻¹) (by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  · have h := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (3/4 : ℝ)⁻¹) (by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith

end OMA.HT448

namespace OMA.HT448

private noncomputable def localMass (p k : ℕ) : ℝ :=
  if k = 1 then 0 else ((k : ℝ) + 1) / (p : ℝ)^k

private theorem localMass_nonneg (p k : ℕ) : 0 ≤ localMass p k := by
  unfold localMass
  split <;> positivity

private theorem localMass_sum (p D : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.range (D+2), localMass p k ≤ 1 + 8 / (p:ℝ)^2 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpos : (0:ℝ) < p := by linarith
  let F (k : ℕ) := (2*(k:ℝ)+4)/(p:ℝ)^k
  have step (k : ℕ) (hk : 2 ≤ k) : localMass p k + F (k+1) ≤ F k := by
    simp only [localMass, if_neg (show k ≠ 1 by omega), F, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)+3 by positivity) (sub_nonneg.mpr h)]
  have aux (d : ℕ) : (∑ k ∈ Finset.range (d+2), localMass p k) + F (d+2) ≤ 1 + F 2 := by
    induction d with
    | zero => simp [Finset.sum_range_succ, localMass]
    | succ d ih =>
      rw [show d+1+2 = (d+2)+1 by omega, Finset.sum_range_succ, add_assoc]
      exact (add_le_add_right (step _ (by omega)) _).trans ih
  have hF : 0 ≤ F (D+2) := by dsimp [F]; positivity
  have := aux D
  norm_num [F] at this hF ⊢
  linarith

noncomputable def powerfulCut (D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 D).filter Powerful

theorem powerful_mass (D : ℕ) :
    (∑ n ∈ powerfulCut D, (n.divisors.card : ℝ)/n) ≤
       Real.exp (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹) := by
  classical
  let S := powerfulCut D
  let P := Nat.primesLE D
  let code (n : ℕ) (p : ℕ) (_ : p ∈ P) := n.factorization p
  let W (f : ∀ p ∈ P, ℕ) := ∏ p ∈ P.attach, localMass p.1 (f p.1 p.2)
  have info {n : ℕ} (hn : n ∈ S) : 1 ≤ n ∧ n ≤ D ∧ Powerful n := by
    simpa [S, powerfulCut, and_assoc] using hn
  have support {n : ℕ} (hn : n ∈ S) : n.primeFactors ⊆ P := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (info hn).2.1,
      Nat.prime_of_mem_primeFactors hp⟩
  have outside {n p : ℕ} (h : p ∉ n.primeFactors) : n.factorization p = 0 := by
    exact Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using h)
  have valid {n : ℕ} (hn : n ∈ S) : code n ∈ P.pi (fun _ => Finset.range (D+2)) := by
    apply Finset.mem_pi.mpr
    intro p hp
    apply Finset.mem_range.mpr
    change n.factorization p < D+2
    rw [n.factorization_def (Nat.mem_primesLE.mp hp).2]
    exact lt_of_le_of_lt (Nat.padicValNat_le_self n) (by have := (info hn).2.1; omega)
  have inject : Set.InjOn code S := by
    intro a ha b hb e
    apply Nat.factorization_inj (show a ≠ 0 by have := (info ha).1; omega)
      (show b ≠ 0 by have := (info hb).1; omega)
    ext p
    by_cases hp : p ∈ P
    · exact congrArg (fun f : ∀ i ∈ P, ℕ => f p hp) e
    · rw [outside (fun h => hp (support ha h)), outside (fun h => hp (support hb h))]
  have mass {n : ℕ} (hn : n ∈ S) : W (code n) = (n.divisors.card:ℝ)/n := by
    have hn0 : n ≠ 0 := by have := (info hn).1; omega
    simp only [W, code]
    rw [Finset.prod_attach P (fun p => localMass p (n.factorization p))]
    rw [← Finset.prod_subset (f := fun p => localMass p (n.factorization p)) (support hn) (fun p _ h => by simp [outside h, localMass])]
    calc
      _ = ∏ p ∈ n.primeFactors, (((n.factorization p:ℕ):ℝ)+1)/(p:ℝ)^(n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have h2 := (hpr.pow_dvd_iff_le_factorization hn0).mp
          ((info hn).2.2 p hpr (Nat.dvd_of_mem_primeFactors hp))
        simp [localMass, show n.factorization p ≠ 1 by omega]
      _ = _ := by
        rw [Finset.prod_div_distrib, Nat.card_divisors hn0, Nat.cast_prod]
        simp only [Nat.cast_add, Nat.cast_one]
        congr 1
        exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  calc
    _ = ∑ f ∈ S.image code, W f := by
      rw [Finset.sum_image inject]
      exact Finset.sum_congr rfl (fun n hn => (mass hn).symm)
    _ ≤ ∑ f ∈ P.pi (fun _ => Finset.range (D+2)), W f :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr (fun _ => valid))
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => localMass_nonneg ..))
    _ = ∏ p ∈ P, ∑ k ∈ Finset.range (D+2), localMass p k := (Finset.prod_sum ..).symm
    _ ≤ ∏ p ∈ P, (1 + 8 / (p:ℝ)^2) := Finset.prod_le_prod
      (fun _ _ => Finset.sum_nonneg (fun _ _ => localMass_nonneg ..))
      (fun p hp => localMass_sum p D (Nat.mem_primesLE.mp hp).2.two_le)
    _ ≤ Real.exp (∑ p ∈ P, 8 / (p:ℝ)^2) :=
      Real.prod_one_add_le_exp_sum _ (fun p => by positivity)
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
      gcongr
      apply Summable.sum_le_tsum _ (fun _ _ => by positivity)
      simpa only [Real.rpow_two] using
        (Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (2:ℝ)))
end OMA.HT448
namespace OMA.HT448
open Erdos448 Filter Set
open scoped Topology

noncomputable def initialSegment (A : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (· ∈ A)

private theorem initialSegment_card_le (A : Set ℕ) (X : ℕ) :
    (initialSegment A X).card ≤ X := by
  classical
  simpa [initialSegment] using
    (Finset.card_filter_le (Finset.Icc 1 X) (fun n => n ∈ A))

/-- Extend a bound on positive squarefree inputs to all positive inputs at the same
finite cutoff, summing over the powerful factor before taking any limits. -/
theorem finite_transfer {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hs : ∀ (u : ℝ), 0 < u → u ≤ 1/2 → ∀ X : ℕ,
      ((initialSegment (squareBad u) X).card:ℝ) ≤ X * (C * (u * Real.log (2/u)))) (X : ℕ) :
    ((initialSegment (bad t) X).card:ℝ) ≤ X *
      ((Real.exp (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹) * max C 4) * (t * Real.log (2/t))) := by
  classical
  let M := max C 4
  let L := Real.log (2/t)
  have hL : 1/2 ≤ L := by
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show 2 ≤ 2/t by rw [le_div_iff₀ ht]; linarith)
    dsimp [L]
    linarith [Real.log_two_gt_d9]
  have hL0 : 0 ≤ L := by linarith
  have hM : 4 ≤ M := le_max_right ..
  have hM0 : 0 ≤ M := by linarith
  let F (d : ℕ) := initialSegment (squareBad (t * d.divisors.card)) (X/d)
  have sub : initialSegment (bad t) X ⊆
      (powerfulCut X).biUnion (fun d => (F d).image (d * ·)) := by
    intro n hn
    obtain ⟨⟨hn1, hnX⟩, hbad⟩ := (show (1 ≤ n ∧ n ≤ X) ∧ n ∈ bad t by
      simpa [initialSegment] using hn)
    obtain ⟨d,m,hd,hp,rfl,hm⟩ := bad_subset t hbad
    have hm1 : m ≠ 0 := by rintro rfl; simp at hn1
    apply Finset.mem_biUnion.mpr
    refine ⟨d, ?_, Finset.mem_image.mpr ⟨m, ?_, rfl⟩⟩
    · have hdX := (Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hm1)).trans hnX
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hdX⟩,hp⟩
    · have hmX : m ≤ X/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hnX)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hm1,hmX⟩,hm⟩
  have count := (Finset.card_le_card sub).trans
    ((Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)))
  have per (d : ℕ) (hd : d ∈ powerfulCut X) : ((F d).card:ℝ) ≤
      ((X:ℝ) * (M * (t * L))) * ((d.divisors.card:ℝ)/d) := by
    have hd0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    let T : ℝ := d.divisors.card
    have hT : 1 ≤ T := by
      dsimp [T]
      exact_mod_cast (show 1 ≤ d.divisors.card from Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega : d ≠ 0)⟩)
    have hT0 : 0 ≤ T := by linarith
    have htu : 0 < t*T := by positivity
    have scale : ((F d).card:ℝ) ≤ ((X/d:ℕ):ℝ) * (M * ((t*T)*L)) := by
      by_cases h : t*T ≤ 1/2
      · apply (hs _ htu h _).trans
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have hlog : Real.log (2/(t*T)) ≤ L :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) ht (by nlinarith))
        calc
          _ ≤ C * ((t*T)*L) := by gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)
      · apply le_trans (b := ((X/d:ℕ):ℝ)) (by exact_mod_cast initialSegment_card_le _ _)
        have hML : 2 ≤ M * L := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) hL0]
        have h1 : 1 ≤ M * ((t*T)*L) := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hML) htu.le]
        simpa using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (X/d))
    apply scale.trans
    calc
      _ ≤ (X/d:ℝ) * (M * ((t*T)*L)) :=
        mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
      _ = _ := by dsimp [T]; ring
  calc
    _ ≤ ∑ d ∈ powerfulCut X, ((F d).card:ℝ) := by exact_mod_cast count
    _ ≤ _ := Finset.sum_le_sum per
    _ = ((X:ℝ) * (M * (t * L))) * ∑ d ∈ powerfulCut X, ((d.divisors.card:ℝ)/d) := by
      rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (powerful_mass X) (by positivity)).trans_eq (by ring)

theorem of_squarefree_finite (square : ∃ C ≥ (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ 1/2 →
    ∀ X : ℕ, ((initialSegment (squareBad t) X).card:ℝ) ≤ X * (C * (t * Real.log (2/t)))) :
    type_of% @Erdos448.erdos_448.variants.hall_tenenbaum_upper_bound := by
  classical
  obtain ⟨C,hC,hs⟩ := square
  let K := Real.exp (8 * ∑' k : ℕ, ((k:ℝ)^2)⁻¹) * max C 4
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht ht'
  change 0 < t at ht
  change t < 1/2 at ht'
  have hlog : 0 ≤ Real.log (2/t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  change ‖(bad t).upperDensity‖ ≤ K * ‖t * Real.log (2/t)‖
  rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _), Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply Filter.limsup_le_of_le
  · exact isCoboundedUnder_le_of_le atTop (x := (0:ℝ)) (fun _ => by unfold Set.partialDensity; positivity)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have e : ((bad t ∩ Set.univ) ∩ Set.Iio N) = (initialSegment (bad t) (N-1) : Set ℕ) := by
    ext n
    have hz : 0 ∉ bad t := by simp [bad, tauPlus]
    simp only [Set.inter_univ, Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe,
      initialSegment, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro ⟨hn,hlt⟩
      exact ⟨⟨by by_contra! h; exact hz (by simpa [show n = 0 by omega] using hn), by omega⟩,hn⟩
    · intro ⟨⟨_,h⟩,hn⟩
      exact ⟨hn,by omega⟩
  simp only [Set.partialDensity, e, Set.ncard_coe_finset, Set.univ_inter, Set.ncard_Iio_nat]
  apply (div_le_iff₀ (by exact_mod_cast (show 0 < N by omega))).mpr
  apply (finite_transfer hC ht ht'.le hs (N-1)).trans
  rw [mul_comm (K * _)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1)
    (by positivity)
end OMA.HT448
namespace OMA.HT448

def collisionPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun z => Nat.log 2 z.1 = Nat.log 2 z.2

def reducedPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun z =>
    z.1.Coprime z.2 ∧ z.1*z.2 ∣ n ∧ z.1 < 2*z.2 ∧ z.2 < 2*z.1

theorem energy_eq_collisionPairs (n : ℕ) : energy n = (collisionPairs n).card := by
  classical
  let B (k : ℕ) := n.divisors.filter (fun d => Nat.log 2 d = k)
  have hf {z : ℕ × ℕ} (hz : z ∈ collisionPairs n) :
      Nat.log 2 z.1 ∈ n.divisors.image (Nat.log 2) :=
    Finset.mem_image_of_mem _ (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ℕ × ℕ => Nat.log 2 z.1) (fun _ => hf)]
  apply Finset.sum_congr rfl
  intro k _
  have e : (collisionPairs n).filter (fun z => Nat.log 2 z.1 = k) = B k ×ˢ B k := by
    ext z
    simp only [collisionPairs, B, Finset.mem_filter, Finset.mem_product]
    grind
  rw [e, Finset.card_product, sq]

private theorem lt_twice_of_log_eq {x y : ℕ} (hy : y ≠ 0) (e : Nat.log 2 x = Nat.log 2 y) :
    x < 2*y := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  rw [e, pow_succ] at h
  linarith [Nat.pow_log_le_self 2 hy]

theorem energy_le_lifts (n : ℕ) :
    energy n ≤ ∑ z ∈ reducedPairs n, (n/(z.1*z.2)).divisors.card := by
  classical
  let lifts (z : ℕ × ℕ) := (n/(z.1*z.2)).divisors.image (fun g => (z.1*g,z.2*g))
  have sub : collisionPairs n ⊆ (reducedPairs n).biUnion lifts := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hxy,e⟩ := Finset.mem_filter.mp hz
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have hx' := (Nat.mem_divisors.mp hx).1
    have hy' := (Nat.mem_divisors.mp hy).1
    have hn := (Nat.mem_divisors.mp hx).2
    have hx0 := (Nat.pos_of_mem_divisors hx).ne'
    have hy0 := (Nat.pos_of_mem_divisors hy).ne'
    let g := x.gcd y
    let a := x/g
    let b := y/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hx0)
    have hgx : g ∣ x := Nat.gcd_dvd_left .. 
    have hgy : g ∣ y := Nat.gcd_dvd_right ..
    have hgn := hgx.trans hx'
    have hax : a*g = x := Nat.div_mul_cancel hgx
    have hby : b*g = y := Nat.div_mul_cancel hgy
    have hc : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
    have ha : a ∣ n/g := (Nat.dvd_div_iff_mul_dvd hgn).mpr (by simpa [Nat.mul_comm, hax, Nat.mul_comm g a] using hx')
    have hb : b ∣ n/g := (Nat.dvd_div_iff_mul_dvd hgn).mpr (by simpa [Nat.mul_comm, hby, Nat.mul_comm g b] using hy')
    have hd : g*(a*b) ∣ n := (Nat.dvd_div_iff_mul_dvd hgn).mp (hc.mul_dvd_of_dvd_of_dvd ha hb)
    have hab : a*b ∣ n := (dvd_mul_left ..).trans hd
    have hgne : n/(a*b) ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hab)
      (Nat.pos_of_dvd_of_pos hab (Nat.pos_of_ne_zero hn))).ne'
    have hclose (x y a b : ℕ) (hy0 : y ≠ 0) (e : Nat.log 2 x = Nat.log 2 y)
        (hax : a*g = x) (hby : b*g = y) : a < 2*b := by
      apply (Nat.mul_lt_mul_right hg).mp
      simpa [hax, Nat.mul_assoc, hby] using lt_twice_of_log_eq hy0 e
    refine Finset.mem_biUnion.mpr ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right ..).trans hab,hn⟩,
       Nat.mem_divisors.mpr ⟨(dvd_mul_left ..).trans hab,hn⟩⟩,
      hc,hab,hclose _ _ _ _ hy0 e hax hby,hclose _ _ _ _ hx0 e.symm hby hax⟩, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨g,Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hab).mpr (by simpa [Nat.mul_comm] using hd),hgne⟩,
      Prod.ext hax hby⟩
  rw [energy_eq_collisionPairs]
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)))

noncomputable def reducedSum (n : ℕ) : ℝ :=
  ∑ z ∈ reducedPairs n, 1 / ((z.1*z.2).divisors.card : ℝ)

theorem energy_div_le_reducedSum {n : ℕ} (hn : Squarefree n) :
    (energy n:ℝ)/n.divisors.card ≤ reducedSum n := by
  have hpos (v : ℕ) (hv : v ≠ 0) : 0 < (v.divisors.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hv⟩
  apply (div_le_iff₀ (hpos n hn.ne_zero)).mpr
  rw [reducedSum, Finset.sum_mul]
  apply le_trans (b := ∑ z ∈ reducedPairs n, ((n/(z.1*z.2)).divisors.card:ℝ)) (by exact_mod_cast energy_le_lifts n)
  apply Finset.sum_le_sum
  intro z hz
  let s := z.1*z.2
  have hd : s ∣ n := (Finset.mem_filter.mp hz).2.2.1
  have hsn : s*(n/s) = n := Nat.mul_div_cancel' hd
  have hc : s.Coprime (n/s) := Nat.coprime_of_squarefree_mul (by rwa [hsn])
  have hτ : (n.divisors.card:ℝ) = s.divisors.card * ((n/s).divisors.card:ℝ) := by
    exact_mod_cast (congrArg (fun v : ℕ => v.divisors.card) hsn.symm).trans hc.card_divisors_mul
  change ((n/s).divisors.card:ℝ) ≤ 1/(s.divisors.card:ℝ)*n.divisors.card
  rw [hτ, ← mul_assoc, one_div_mul_cancel (hpos s ((Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn.ne_zero)).ne')).ne', one_mul]

end OMA.HT448
namespace OMA.HT448

theorem squareWeight_mul {a : ℕ → ℝ} {s r : ℕ} (h : Squarefree (s*r)) :
    squareWeight a (s*r) = squareWeight a s * squareWeight a r := by
  classical
  have hc := Nat.coprime_of_squarefree_mul h
  obtain ⟨hs,hr⟩ := (Nat.squarefree_mul hc).mp h
  rw [squareWeight, if_pos h, Nat.primeFactors_mul hs.ne_zero hr.ne_zero,
    Finset.prod_union hc.disjoint_primeFactors, squareWeight, if_pos hs, squareWeight, if_pos hr]

/-- An integer residual cutoff above the distinguished prime is already above Y. -/
theorem residual_range {X s p Y : ℕ} (hs : 0 < s) (h : s*s ≤ X)
    (hp : p ∣ s) (hy : Y ≤ p) : Y ≤ X/s :=
  (hy.trans (Nat.le_of_dvd hs hp)).trans ((Nat.le_div_iff_mul_le hs).mpr h)

theorem residual_weighted_count {R Y : ℕ} (hY : 2 ≤ Y) (hR : Y ≤ R)
    {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    (∑ n ∈ Finset.Icc 1 R, squareWeight (fun p => if p ≤ Y then q else 1) n) ≤
      (2 + 2 * Real.log 4 * Real.exp ((2-q)*Mertens.mertens2NatConst)) *
        R * Real.exp (-(1-q)*Real.log (Real.log Y)) := by
  let v := (1-q)*Real.log (Real.log Y)
  have hR2 : (2:ℝ) ≤ R := by exact_mod_cast hY.trans hR
  have hY2 : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hRpos : 0 < (R:ℝ) := by linarith
  have hlogR := Real.log_pos (show (1:ℝ) < R by linarith)
  have hlogY := Real.log_pos (show (1:ℝ) < Y by linarith)
  have hroot : 1 ≤ Real.sqrt R := (Real.one_le_sqrt).mpr (by linarith)
  have hLY : Real.log Y ≤ 2 * Real.sqrt R := by
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hRpos)
    rw [Real.log_sqrt hRpos.le] at h
    linarith [Real.log_le_log (by linarith : 0 < (Y:ℝ)) (by exact_mod_cast hR : (Y:ℝ) ≤ R)]
  have hv : Real.exp v ≤ 2 * Real.sqrt R := by
    by_cases h : 0 ≤ Real.log (Real.log Y)
    · apply le_trans _ hLY
      rw [← Real.exp_log hlogY]
      exact Real.exp_le_exp.mpr (show v ≤ Real.log (Real.log Y) by dsimp [v]; nlinarith)
    · have hn : v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge h)
      linarith [Real.exp_le_one_iff.mpr hn]
  have hsqrt : Real.sqrt R ≤ 2 * R * Real.exp (-v) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg R), Real.sq_sqrt hRpos.le]
  have he := cutoff_product hY hR hq hq1
  have he' : (∏ p ∈ Nat.primesLE R, (1+(if p ≤ Y then q else 1)/p)) ≤
      Real.log R * Real.exp (-v) * Real.exp ((2-q)*Mertens.mertens2NatConst) := by
    simpa only [v, sub_eq_add_neg, Real.exp_add, Real.exp_log hlogR] using he
  have hw := weighted_count (hY.trans hR) (fun p => if p ≤ Y then q else 1)
    (fun _ => by split <;> linarith) (fun _ => by split <;> linarith)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  apply hw.trans
  change _ ≤ _ * R * Real.exp (-(1-q)*Real.log (Real.log Y))
  rw [neg_mul]
  calc
    _ ≤ 2 * R * Real.exp (-v) + (2 / Real.log R) * (Real.log 4 * R *
        (Real.log R * Real.exp (-v) * Real.exp ((2-q)*Mertens.mertens2NatConst))) := by gcongr
    _ = _ := by dsimp [v]; field_simp

end OMA.HT448
namespace OMA.HT448

def supportValue (D : Finset ℕ) := ∏ p ∈ D, p

noncomputable def eligible (y : ℝ) (Y : ℕ) (D A : Finset ℕ) : Finset ℕ :=
  (Nat.primesLE Y).filter fun p => y < p ∧ p * supportValue A < 2 * supportValue (D \ A)
    ∧ supportValue (D \ A) < 2 * (p * supportValue A)

private theorem supportValue_pos {D P : Finset ℕ} (h : D ⊆ P) (hp : ∀ p ∈ P, Nat.Prime p) :
    0 < supportValue D := Finset.prod_pos (fun p hi => (hp p (h hi)).pos)

theorem eligible_mass {y : ℝ} (hy : 1 < y) {Y : ℕ} {D A : Finset ℕ}
    (hD : D ⊆ Nat.primesLE Y) (hA : A ⊆ D) :
    ∑ p ∈ eligible y Y D A, (1:ℝ)/p ≤ 4 * Real.log 4 / Real.log y := by
  let a : ℝ := supportValue A
  let b : ℝ := supportValue (D \ A)
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast supportValue_pos (hA.trans hD) (fun _ h => (Nat.mem_primesLE.mp h).2)
  apply short_prime_mass _ hy (le_max_left y (b/(2*a)))
  intro p hp
  obtain ⟨hpr,h1,h2,h3⟩ := Finset.mem_filter.mp hp
  have hl : b < 2*((p:ℝ)*a) := by dsimp [b,a]; exact_mod_cast h3
  have hu : (p:ℝ)*a < 2*b := by dsimp [b,a]; exact_mod_cast h2
  have lo : b/(2*a) ≤ p := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨(Nat.mem_primesLE.mp hpr).2,max_le h1.le lo,?_⟩
  calc
    (p:ℝ) ≤ 4*(b/(2*a)) := by
      field_simp
      linarith
    _ ≤ _ := by gcongr; exact le_max_right .. 

/-- The support of the reduced pair is a set of primes, one of which is distinguished.
Every subset A of the other primes specifies one orientation. -/
noncomputable def scaleContribution (y : ℝ) (Y n : ℕ) : ℝ :=
  ∑ D ∈ (Nat.primesLE Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A,
    if p * supportValue D ∣ n then (1/2:ℝ)^D.card else 0

theorem scale_sum_bound (X Y : ℕ) {y : ℝ} (hy : 1 < y) :
    (∑ i ∈ Finset.range X, scaleContribution y Y (i+1)) ≤
      X * (4 * Real.log 4 / Real.log y) *
        ∏ p ∈ Nat.primesLE Y, (1 + (1:ℝ)/p) := by
  classical
  let c := 4 * Real.log 4 / Real.log y
  let P := Nat.primesLE Y
  unfold scaleContribution
  rw [Finset.sum_comm, ← sum_orientations P (fun p => (1:ℝ)/p), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D hD
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A hA
  rw [Finset.sum_comm]
  let w := (1/2:ℝ)^D.card
  let u : ℝ := supportValue D
  have hu : 0 ≤ u := Nat.cast_nonneg _
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have term (p : ℕ) : (∑ i ∈ Finset.range X,
      if p * supportValue D ∣ i+1 then w else 0) ≤ ((X:ℝ)*w/u)*(1/p) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]
    calc
      _ ≤ ((X:ℝ)/(p * supportValue D : ℕ))*w :=
        mul_le_mul_of_nonneg_right Nat.cast_div_le hw
      _ = _ := by dsimp [u]; push_cast; ring
  have prodrec : (∏ p ∈ D, (1:ℝ)/p) = 1/u := by
    simp [u, supportValue]
  calc
    _ ≤ ∑ p ∈ eligible y Y D A, ((X:ℝ)*w/u)*(1/p) := Finset.sum_le_sum (fun p _ => term p)
    _ = ((X:ℝ)*w/u) * ∑ p ∈ eligible y Y D A, (1:ℝ)/p := (Finset.mul_sum ..).symm
    _ ≤ ((X:ℝ)*w/u)*c := mul_le_mul_of_nonneg_left
      (eligible_mass hy (Finset.mem_powerset.mp hD) (Finset.mem_powerset.mp hA)) (by positivity)
    _ = _ := by rw [prodrec]; dsimp [w,c]; ring

theorem scale_mean_uniform (X Y : ℕ) {y : ℝ} (hy : 1 < y) (hY : 2 ≤ Y)
    (hlog : Real.log Y ≤ 2*Real.log y) :
    (∑ i ∈ Finset.range X, scaleContribution y Y (i+1)) ≤
      X * (8 * Real.log 4 * Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2)) := by
  apply (scale_sum_bound X Y hy).trans
  have hp := rankin_product hY (show 0 ≤ (0:ℝ) by rfl) (by simp)
  simp only [Real.rpow_zero] at hp
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hy' := Real.log_pos hy
  calc
    _ ≤ X * (4 * Real.log 4 / Real.log y) *
        (Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2) * (2 * Real.log y)) := by
        gcongr
        exact hp.trans (mul_le_mul_of_nonneg_left hlog (Real.exp_nonneg _))
    _ = _ := by field_simp; ring

end OMA.HT448
namespace OMA.HT448

def largestFactor (z : ℕ × ℕ) := (z.1*z.2).primeFactors.sup id

private theorem largest_mem {z : ℕ × ℕ} (h : 0 < largestFactor z) :
    largestFactor z ∈ (z.1*z.2).primeFactors := by
  have hne : (z.1*z.2).primeFactors.Nonempty := by
    by_contra! he
    simp only [largestFactor, he, Finset.sup_empty, Nat.bot_eq_zero, lt_self_iff_false] at h
  simpa only [Set.image_id, Finset.mem_coe, largestFactor] using
    (Finset.sup_mem_of_nonempty (f := id) hne)

private theorem squarefree_tau {s : ℕ} (hs : Squarefree s) :
    s.divisors.card = 2^s.primeFactors.card := by
  rw [Nat.card_divisors hs.ne_zero, ← Finset.prod_const]
  exact Finset.prod_congr rfl (fun p hp => by
    rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)])

private abbrev Label := Sigma (fun _ : Finset ℕ => Sigma (fun _ : Finset ℕ => ℕ))

private def label (z : ℕ × ℕ) : Label :=
  ⟨(z.1*z.2).primeFactors.erase (largestFactor z),z.1.primeFactors.erase (largestFactor z),largestFactor z⟩

private def decode (e : Label) : ℕ × ℕ :=
  (e.2.2 * supportValue e.2.1, supportValue (e.1 \ e.2.1))

private theorem label_properties {n : ℕ} (hs : Squarefree n) {z : ℕ × ℕ}
    (hz : z ∈ reducedPairs n) (hpos : 0 < largestFactor z) (hleft : largestFactor z ∣ z.1) :
    decode (label z) = z ∧ largestFactor z * supportValue (label z).1 = z.1*z.2 ∧
      (z.1*z.2).divisors.card = 2^((label z).1.card+1) := by
  have hs' := hs.squarefree_of_dvd (Finset.mem_filter.mp hz).2.2.1
  have hc := (Finset.mem_filter.mp hz).2.1
  obtain ⟨ha,hb⟩ := (Nat.squarefree_mul hc).mp hs'
  let p := largestFactor z
  have hp : p ∈ (z.1*z.2).primeFactors := largest_mem hpos
  have hpa : p ∈ z.1.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp,hleft,ha.ne_zero⟩
  have hdiff : (label z).1 \ (label z).2.1 = z.2.primeFactors := by
    change ((z.1*z.2).primeFactors.erase p) \ (z.1.primeFactors.erase p) = _
    rw [Nat.primeFactors_mul ha.ne_zero hb.ne_zero]
    have hdis := Finset.disjoint_left.mp hc.disjoint_primeFactors
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union]
    grind
  have prodErase {v : ℕ} (hv : Squarefree v) (hpv : p ∈ v.primeFactors) :
      p * supportValue (v.primeFactors.erase p) = v :=
    (Finset.mul_prod_erase _ (fun i : ℕ => i) hpv).trans (Nat.prod_primeFactors_of_squarefree hv)
  refine ⟨Prod.ext (prodErase ha hpa) ?_,prodErase hs' hp,?_⟩
  · change supportValue ((label z).1 \ (label z).2.1) = _
    rw [hdiff]
    exact Nat.prod_primeFactors_of_squarefree hb
  · rw [squarefree_tau hs']
    congr 1
    exact (Finset.card_erase_add_one hp).symm

noncomputable def orientedPairs (n Y : ℕ) (y : ℝ) :=
  (reducedPairs n).filter fun z => y < largestFactor z ∧ largestFactor z ≤ Y ∧ largestFactor z ∣ z.1

theorem oriented_bound {n Y : ℕ} {y : ℝ} (hy : 1 < y) (hs : Squarefree n) :
    (∑ z ∈ orientedPairs n Y y, (2:ℝ)/(z.1*z.2).divisors.card) ≤ scaleContribution y Y n := by
  classical
  let S := orientedPairs n Y y
  let T : Finset Label := (Nat.primesLE Y).powerset.sigma fun D =>
    D.powerset.sigma fun A => eligible y Y D A
  let w (e : Label) : ℝ := if e.2.2 * supportValue e.1 ∣ n then (1/2:ℝ)^e.1.card else 0
  have data {z : ℕ × ℕ} (hz : z ∈ S) := (Finset.mem_filter.mp hz)
  have pos {z : ℕ × ℕ} (hz : z ∈ S) : 0 < largestFactor z := by
    have h := (data hz).2.1
    exact_mod_cast (show (0:ℝ) < largestFactor z by linarith)
  have key {z : ℕ × ℕ} (hz : z ∈ S) := label_properties hs (data hz).1 (pos hz) (data hz).2.2.2
  have sub : S.image label ⊆ T := by
    intro e he
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp he
    have h := data hz
    have hr := (Finset.mem_filter.mp h.1).2
    have hp := largest_mem (pos hz)
    have hdec := (key hz).1
    have h1 := congrArg Prod.fst hdec
    have h2 := congrArg Prod.snd hdec
    change (label z).2.2 * supportValue (label z).2.1 = z.1 at h1
    change supportValue ((label z).1 \ (label z).2.1) = z.2 at h2
    apply Finset.mem_sigma.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro p hmem
      have hi := Finset.mem_of_mem_erase hmem
      exact Nat.mem_primesLE.mpr ⟨(Finset.le_sup (f := id) hi).trans h.2.2.1,
        Nat.prime_of_mem_primeFactors hi⟩
    · apply Finset.mem_sigma.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro p hmem
        obtain ⟨hne,ha⟩ := Finset.mem_erase.mp hmem
        exact Finset.mem_erase.mpr ⟨hne,Nat.primeFactors_mono (dvd_mul_right ..)
          (hs.squarefree_of_dvd hr.2.1).ne_zero ha⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Nat.mem_primesLE.mpr ⟨h.2.2.1,Nat.prime_of_mem_primeFactors hp⟩,h.2.1,?_,?_⟩
        · simpa only [h1,h2] using hr.2.2.1
        · simpa only [h1,h2] using hr.2.2.2
  have inj : Set.InjOn label S := fun a ha b hb hab =>
    (key ha).1.symm.trans ((congrArg decode hab).trans (key hb).1)
  calc
    _ = ∑ e ∈ S.image label, w e := by
      rw [Finset.sum_image inj]
      apply Finset.sum_congr rfl
      intro z hz
      have h := key hz
      have hd : (label z).2.2 * supportValue (label z).1 ∣ n :=
        h.2.1 ▸ (Finset.mem_filter.mp (data hz).1).2.2.1
      dsimp only [w]
      rw [if_pos hd, h.2.2, pow_succ, Nat.cast_mul, Nat.cast_pow]
      norm_num only [Nat.cast_ofNat, div_pow, one_pow]
      field_simp
    _ ≤ ∑ e ∈ T, w e := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by
      dsimp [w]; split <;> positivity)
    _ = _ := by simp [T, w, Finset.sum_sigma, scaleContribution]

end OMA.HT448
namespace OMA.HT448

noncomputable def scaleEdge (j : ℕ) : ℝ := Real.exp (2^j)
noncomputable def scaleEnd (j : ℕ) : ℕ := ⌊scaleEdge (j+1)⌋₊

theorem edge_gt_one (j : ℕ) : 1 < scaleEdge j := Real.one_lt_exp_iff.mpr (by positivity)

private theorem interval_cover {p M : ℕ} (hp : 3 ≤ p) (hm : (p:ℝ) ≤ scaleEdge M) :
    ∃ j ∈ Finset.range M, scaleEdge j < p ∧ p ≤ scaleEnd j := by
  induction M with
  | zero =>
    have h : (3:ℝ) ≤ p := by exact_mod_cast hp
    simp only [scaleEdge, pow_zero] at hm
    linarith [Real.exp_one_lt_three]
  | succ M ih =>
    by_cases h : (p:ℝ) ≤ scaleEdge M
    · obtain ⟨j,hj,hl,hr⟩ := ih h
      exact ⟨j,Finset.range_mono (by omega) hj,hl,hr⟩
    · exact ⟨M,Finset.mem_range.mpr (by omega),lt_of_not_ge h,Nat.le_floor hm⟩

private noncomputable def pairMass (z : ℕ × ℕ) := (1:ℝ)/((z.1*z.2).divisors.card:ℝ)

private theorem swap_reduced {n : ℕ} {z : ℕ × ℕ} (hz : z ∈ reducedPairs n) :
    z.swap ∈ reducedPairs n := by
  obtain ⟨hab,hcop,hd,h1,h2⟩ := Finset.mem_filter.mp hz
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb,ha⟩,
    hcop.symm,by simpa [Nat.mul_comm] using hd,h2,h1⟩

private theorem small_largest {n : ℕ} (hn : Squarefree n) {z : ℕ × ℕ}
    (hz : z ∈ reducedPairs n) (ht : largestFactor z ≤ 2) : z = (1,1) := by
  let s := z.1*z.2
  have hd := (Finset.mem_filter.mp hz).2
  have hs : Squarefree s := hn.squarefree_of_dvd hd.2.1
  have sub : s.primeFactors ⊆ {2} := by
    intro p hp
    have h : p ≤ 2 := (Finset.le_sup (f := id) hp).trans ht
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    simp [show p = 2 by omega]
  have hv : s ∣ 2 := by
    have := Finset.prod_dvd_prod_of_subset s.primeFactors {2} (fun i : ℕ => i) sub
    simpa [Nat.prod_primeFactors_of_squarefree hs] using this
  have hdv := Nat.le_of_dvd (by decide : 0 < 2) hv
  have hz1 : 0 < z.1 := Nat.pos_of_mem_divisors (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
  have hz2 : 0 < z.2 := Nat.pos_of_mem_divisors (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
  have ha : z.1 ≤ 2 := (Nat.le_mul_of_pos_right _ hz2).trans hdv
  have hb : z.2 ≤ 2 := (Nat.le_mul_of_pos_left _ hz1).trans hdv
  have h1 := hd.2.2.1
  have h2 := hd.2.2.2
  change z.1 * z.2 ≤ 2 at hdv
  apply Prod.ext <;> simp only <;> grind

private theorem scale_pair_bound {n Y : ℕ} {y : ℝ} (hs : Squarefree n) (hy : 1 < y) :
    (∑ z ∈ (reducedPairs n).filter (fun z => y < largestFactor z ∧ largestFactor z ≤ Y),
      pairMass z) ≤ scaleContribution y Y n := by
  classical
  let T := orientedPairs n Y y
  let S := (reducedPairs n).filter (fun z => y < largestFactor z ∧ largestFactor z ≤ Y)
  have sub : S ⊆ T ∪ T.image Prod.swap := by
    intro z hz
    obtain ⟨hr,hl,hu⟩ := Finset.mem_filter.mp hz
    have hpos : 0 < largestFactor z := by exact_mod_cast (show (0:ℝ) < largestFactor z by linarith)
    have hm := largest_mem hpos
    have hp := Nat.prime_of_mem_primeFactors hm
    rcases hp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hm) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,hl,hu,h⟩)
    · have he : largestFactor z.swap = largestFactor z := by simp [largestFactor,Nat.mul_comm]
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨z.swap,Finset.mem_filter.mpr
        ⟨swap_reduced hr,he ▸ hl, he ▸ hu, he ▸ h⟩,z.swap_swap⟩
  have hw (z : ℕ × ℕ) : 0 ≤ pairMass z := by dsimp [pairMass]; positivity
  calc
    _ ≤ ∑ z ∈ T ∪ T.image Prod.swap, pairMass z :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => hw z)
    _ ≤ (∑ z ∈ T, pairMass z) + ∑ z ∈ T.image Prod.swap, pairMass z := by
      have h := Finset.sum_union_inter (s₁ := T) (s₂ := T.image Prod.swap) (f := pairMass)
      linarith [Finset.sum_nonneg (s := T ∩ T.image Prod.swap) (fun z _ => hw z)]
    _ = ∑ z ∈ T, (2:ℝ)/(z.1*z.2).divisors.card := by
      rw [Finset.sum_image (fun _ _ _ _ e => Prod.swap_injective e), ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      simp only [pairMass, Prod.fst_swap, Prod.snd_swap, Nat.mul_comm z.2 z.1]
      ring
    _ ≤ _ := oriented_bound hy hs

theorem reducedSum_scales {n M : ℕ} (hs : Squarefree n) (hM : (n:ℝ) ≤ scaleEdge M) :
    reducedSum n ≤ 1 + ∑ j ∈ Finset.range M, scaleContribution (scaleEdge j) (scaleEnd j) n := by
  classical
  let R := reducedPairs n
  let f (j : ℕ) (z : ℕ × ℕ) := if scaleEdge j < largestFactor z ∧ largestFactor z ≤ scaleEnd j
    then pairMass z else 0
  have hpos (j z) : 0 ≤ f j z := by dsimp [f,pairMass]; split <;> positivity
  have main (z : ℕ × ℕ) (hz : z ∈ R) : pairMass z ≤ (if z = (1,1) then 1 else 0) +
      ∑ j ∈ Finset.range M, f j z := by
    by_cases ht : largestFactor z ≤ 2
    · obtain rfl := small_largest hs hz ht
      simp [pairMass,Finset.sum_nonneg (fun j _ => hpos j (1,1))]
    · have hp := largest_mem (show 0 < largestFactor z by omega)
      have hpn := (Nat.dvd_of_mem_primeFactors hp).trans (Finset.mem_filter.mp hz).2.2.1
      have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hpn
      obtain ⟨j,hj,hl,hu⟩ := interval_cover (show 3 ≤ largestFactor z by omega)
        ((show (largestFactor z:ℝ) ≤ n by exact_mod_cast h).trans hM)
      have hsingle := Finset.single_le_sum (fun j _ => hpos j z) hj
      rw [show f j z = pairMass z from if_pos ⟨hl,hu⟩] at hsingle
      exact hsingle.trans (le_add_of_nonneg_left (by split <;> norm_num))
  have hdiag : (∑ z ∈ R, (if z = (1,1) then (1:ℝ) else 0)) ≤ 1 := by
    simp only [Finset.sum_ite_eq']
    split <;> norm_num
  apply (Finset.sum_le_sum main).trans
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := R)]
  refine add_le_add hdiag (Finset.sum_le_sum fun j _ => ?_)
  simpa only [f, Finset.sum_filter] using scale_pair_bound (Y := scaleEnd j) hs (edge_gt_one j)

end OMA.HT448
namespace OMA.HT448

/-- Summing a local estimate over the largest prime, the two disjoint factors,
and the prime support gives a single Euler product. -/
theorem scale_assembly {Y : ℕ} {y C : ℝ} (hy : 1 < y) (hC : 0 ≤ C)
    (a : ℕ → ℝ) (ha : ∀ p, 0 ≤ a p)
    (K : Finset ℕ → Finset ℕ → ℕ → ℝ)
    (hk : ∀ D ⊆ Nat.primesLE Y, ∀ A ⊆ D, ∀ p ∈ eligible y Y D A,
      K D A p ≤ (C * ((1/2:ℝ)^D.card * ∏ l ∈ D, a l / l)) * (1/p)) :
    (∑ D ∈ (Nat.primesLE Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A, K D A p) ≤
      (C * (4 * Real.log 4 / Real.log y)) * ∏ l ∈ Nat.primesLE Y, (1 + a l / l) := by
  rw [← sum_orientations, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D hD
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A hA
  have h := Finset.sum_le_sum (hk D (Finset.mem_powerset.mp hD) A (Finset.mem_powerset.mp hA))
  rw [← Finset.mul_sum] at h
  apply h.trans
  rw [mul_right_comm C]
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (eligible_mass hy (Finset.mem_powerset.mp hD) (Finset.mem_powerset.mp hA)) hC)
  exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun p _ => div_nonneg (ha p) (Nat.cast_nonneg _)))

noncomputable def largeScale (X : ℕ) (y : ℝ) (Y n : ℕ) : ℝ :=
  ∑ D ∈ (Nat.primesLE Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A,
    if X < (p * supportValue D)^2 ∧ p * supportValue D ∣ n then (1/2:ℝ)^D.card else 0

theorem large_scale_mean {X Y : ℕ} {y h : ℝ} (hX : 0 < X) (hY : 2 ≤ Y) (hy : 1 < y)
    (hh : 0 ≤ h) (ht : h * Real.log Y ≤ 2) (hlog : Real.log Y ≤ 2 * Real.log y) :
    (∑ i ∈ Finset.range X, largeScale X y Y (i+1)) ≤
      X * Real.exp (-(h * Real.log X / 2)) *
        (8 * Real.exp 2 * Real.log 4 * Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2)) := by
  classical
  let B := Real.exp (-(h * Real.log X / 2))
  let C := (X:ℝ)*B*Real.exp 2
  let K (D : Finset ℕ) (_ : Finset ℕ) (p : ℕ) := ∑ i ∈ Finset.range X,
    if X < (p * supportValue D)^2 ∧ p * supportValue D ∣ i+1 then (1/2:ℝ)^D.card else 0
  have hk (D : Finset ℕ) (hD : D ⊆ Nat.primesLE Y) (A : Finset ℕ) (_hA : A ⊆ D)
      (p : ℕ) (hp : p ∈ eligible y Y D A) : K D A p ≤
      (C * ((1/2:ℝ)^D.card * ∏ l ∈ D, (l:ℝ)^h / l)) * (1/p) := by
    let u := supportValue D
    let s := p*u
    have hu0 : 0 < u := supportValue_pos hD (fun _ h => (Nat.mem_primesLE.mp h).2)
    have hpY := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpY.2.pos
    have hs0 : 0 < (s:ℝ) := by exact_mod_cast Nat.mul_pos hpY.2.pos hu0
    have hB := Real.exp_pos (-(h * Real.log X / 2))
    have hu : (∏ l ∈ D, (l:ℝ)^h / l) = (u:ℝ)^h/u := by
      rw [Finset.prod_div_distrib, Real.finsetProd_rpow _ (fun l : ℕ => (l:ℝ)) (fun _ _ => Nat.cast_nonneg _) h]
      simp only [u,supportValue,Nat.cast_prod]
    rw [hu]
    have htilt : (p:ℝ)^h ≤ Real.exp 2 := by
      rw [Real.rpow_def_of_pos hp0]
      apply Real.exp_le_exp.mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 (by exact_mod_cast hpY.1)) hh).trans ht
    by_cases he : X < s^2
    · have hxs : (X:ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast he.le
      have hxx := Real.log_le_log (by exact_mod_cast hX) hxs
      rw [Real.log_pow, Nat.cast_ofNat] at hxx
      have hfactor : 1 ≤ B * (s:ℝ)^h := by
        rw [Real.rpow_def_of_pos hs0]
        dsimp [B]
        rw [← Real.exp_add]
        apply Real.one_le_exp_iff.mpr
        nlinarith [mul_le_mul_of_nonneg_left hxx hh]
      have hfactor' : 1 ≤ B * Real.exp 2 * (u:ℝ)^h := by
        apply hfactor.trans
        dsimp [s]
        rw [Nat.cast_mul,Real.mul_rpow hp0.le (Nat.cast_nonneg _)]
        calc
          _ ≤ B * (Real.exp 2 * (u:ℝ)^h) := by gcongr
          _ = _ := by ring
      have hk' : K D A p = ((X/s:ℕ):ℝ) * (1/2:ℝ)^D.card := by
        dsimp only [K]
        change (∑ i ∈ Finset.range X, if X < s^2 ∧ s ∣ i+1 then _ else _) = _
        simp only [he,true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples]
      rw [hk']
      calc
        _ ≤ ((X:ℝ)/s) * (1/2:ℝ)^D.card := mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
        _ ≤ (((X:ℝ)/s) * (1/2:ℝ)^D.card) * (B * Real.exp 2 * (u:ℝ)^h) := by
          simpa using mul_le_mul_of_nonneg_left hfactor' (show 0 ≤ ((X:ℝ)/s) * (1/2:ℝ)^D.card by positivity)
        _ = _ := by dsimp [s,C]; push_cast; ring
    · have ht0 : K D A p = 0 := by simp [K,show ¬X < (p*supportValue D)^2 from he]
      rw [ht0]
      dsimp [C,B]
      positivity
  have ha := scale_assembly hy (show 0 ≤ C by dsimp [C,B]; positivity) _ (fun p => Real.rpow_nonneg (Nat.cast_nonneg p) _) K hk
  have eq : (∑ i ∈ Finset.range X, largeScale X y Y (i+1)) =
      ∑ D ∈ (Nat.primesLE Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A, K D A p := by
    unfold largeScale K
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro D _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [eq]
  apply ha.trans
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hy0 := Real.log_pos hy
  have hc : 0 ≤ C := by dsimp [C,B]; positivity
  calc
    _ ≤ (C * (4 * Real.log 4 / Real.log y)) *
      (Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2) * (2 * Real.log y)) :=
      mul_le_mul_of_nonneg_left ((rankin_product hY hh ht).trans
        (mul_le_mul_of_nonneg_left hlog (Real.exp_nonneg _))) (by positivity)
    _ = _ := by dsimp [C,B]; field_simp; ring

end OMA.HT448
namespace OMA.HT448

noncomputable def scaleStart (j : ℕ) := ⌊scaleEdge j⌋₊
private theorem scale_floor_ge_two (j : ℕ) : 2 ≤ scaleStart j := by
  apply Nat.le_floor
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  exact Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr h)

private theorem scale_log (j : ℕ) : Real.log (scaleEdge j) = 2^j := Real.log_exp _

private theorem scale_logs (j : ℕ) :
    Real.log (scaleEnd j) ≤ 2 * Real.log (scaleEdge j) ∧
    j * Real.log 2 - Real.log 2 ≤ Real.log (Real.log (scaleStart j)) := by
  let y := scaleEdge j
  let Y := scaleStart j
  have hy := edge_gt_one j
  have hY : (2:ℝ) ≤ Y := by exact_mod_cast scale_floor_ge_two j
  have hYl : 0 < Real.log Y := Real.log_pos (by linarith)
  constructor
  · have h2 : 2 ≤ scaleEnd j := scale_floor_ge_two (j+1)
    calc
      _ ≤ Real.log (scaleEdge (j+1)) := Real.log_le_log (by exact_mod_cast (show 0 < scaleEnd j by omega))
        (Nat.floor_le (Real.exp_nonneg _))
      _ = _ := by rw [scale_log,scale_log,pow_succ]; ring
  · have hbound : y ≤ (Y:ℝ)^2 := by
      have := Nat.lt_floor_add_one y
      change y < (Y:ℝ)+1 at this
      nlinarith
    have hl := Real.log_le_log (show 0 < y from (Real.exp_pos _)) hbound
    rw [Real.log_pow] at hl
    have h := Real.log_le_log (Real.log_pos hy) hl
    rw [Real.log_mul (by norm_num) hYl.ne',scale_log,Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    exact sub_le_iff_le_add.mpr (by simpa [add_comm] using h)

private theorem scale_decay (j : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    Real.exp (-d * Real.log (Real.log (scaleStart j))) ≤
      Real.exp (d*Real.log 2) * Real.exp (-(d*Real.log 2))^j := by
  rw [← Real.exp_nat_mul,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (scale_logs j).2 hd]

theorem active_scales (X : ℕ) :
    ∃ M : ℕ, (X:ℝ) ≤ scaleEdge M ∧ (∀ m, M = m+1 → (2:ℝ)^m ≤ Real.log X) := by
  have h : ∃ M : ℕ, (X:ℝ) ≤ scaleEdge M := by
    refine ⟨X,?_⟩
    have hX : X ≤ 2^X := by
      induction X with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; have h := Nat.one_le_two_pow (n := k); omega
    have hR : (X:ℝ) ≤ 2^X := by exact_mod_cast hX
    exact hR.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  intro m hm
  have hn := Nat.find_min h (show m < Nat.find h by omega)
  apply (Real.le_log_iff_exp_le (by
    have := lt_of_not_ge hn
    exact (Real.exp_pos _).trans this)).mpr
  exact (lt_of_not_ge hn).le

private noncomputable def delta : ℝ := (5/4)*Real.log (5/4) - 1/4
private noncomputable def eta : ℝ := (1/2)+(5/4)*Real.log (3/4)

noncomputable def exceptionalSet (X j : ℕ) := (Finset.range X).filter fun i =>
  (5/4:ℝ)*Real.log (Real.log (scaleStart j)) < omegaLE (scaleStart j) (i+1)

theorem exceptional_scale_decay (X j : ℕ) :
    ((exceptionalSet X j).card:ℝ) ≤
      X * (Real.exp ((1/4)*Mertens.mertens2NatConst) * Real.exp (delta*Real.log 2)) *
        Real.exp (-(delta*Real.log 2))^j := by
  have h := exceptional_count X (scaleStart j) (scale_floor_ge_two j)
    (z := (5/4:ℝ)) (by norm_num) (5/4)
  apply h.trans
  have he : (5/4:ℝ)-1-(5/4)*Real.log (5/4) = -delta := by dsimp [delta]; ring
  rw [he,show (5/4:ℝ)-1=1/4 by norm_num,Real.exp_add]
  have := scale_decay j (d := delta) decay_exponents.1.le
  calc
    _ ≤ X * (Real.exp ((1/4)*Mertens.mertens2NatConst) *
      (Real.exp (delta*Real.log 2) * Real.exp (-(delta*Real.log 2))^j)) := by gcongr
    _ = _ := by ring

end OMA.HT448
namespace OMA.HT448

private theorem prime_weight {n Y : ℕ} (hn : Squarefree n) (q : ℝ) :
    squareWeight (fun p => if p ≤ Y then q else 1) n = q^(omegaLE Y n) := by
  classical
  have sets : n.primeFactors.filter (· ≤ Y) = (Nat.primesLE Y).filter (· ∣ n) := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primeFactors_of_ne_zero hn.ne_zero,Nat.mem_primesLE]
    tauto
  rw [squareWeight, if_pos hn, omegaLE, ← sets, ← Finset.prod_const, Finset.prod_filter]

private theorem ordinary_multiplier {n Y : ℕ} {q b : ℝ} (hn : Squarefree n)
    (hq : 0 < q) (hq1 : q ≤ 1) (ho : (omegaLE Y n:ℝ) ≤ b*Real.log (Real.log Y)) :
    1 ≤ Real.exp (-(b*Real.log (Real.log Y)*Real.log q)) *
      squareWeight (fun p => if p ≤ Y then q else 1) n := by
  rw [prime_weight hn, ← Real.rpow_natCast, Real.rpow_def_of_pos hq, ← Real.exp_add]
  apply Real.one_le_exp_iff.mpr
  nlinarith [mul_le_mul_of_nonpos_right ho (Real.log_nonpos hq.le hq1)]

/-- Count ordinary squarefree multiples of one fixed small support. All prime weights
on the support are retained and the residual factor is counted at the integer cutoff. -/
theorem ordinary_multiples {X Y s : ℕ} {q b : ℝ} (hY : 2 ≤ Y) (hR : Y ≤ X/s)
    (_hs : 0 < s) (hq : 0 < q) (hq1 : q ≤ 1) :
    (((Finset.range X).filter (fun i => s ∣ i+1 ∧ Squarefree (i+1) ∧
      (omegaLE Y (i+1):ℝ) ≤ b * Real.log (Real.log Y))).card:ℝ) ≤
      ((Real.exp (-(b*Real.log (Real.log Y)*Real.log q)) *
       (2 + 2 * Real.log 4 * Real.exp ((2-q)*Mertens.mertens2NatConst))) *
        Real.exp (-(1-q)*Real.log (Real.log Y))) *
      ((X:ℝ)/s * squareWeight (fun p => if p ≤ Y then q else 1) s) := by
  classical
  let a (p : ℕ) := if p ≤ Y then q else 1
  let L := Real.exp (-(b*Real.log (Real.log Y)*Real.log q))
  let S := (Finset.range X).filter (fun i => s ∣ i+1 ∧ Squarefree (i+1) ∧
    (omegaLE Y (i+1):ℝ) ≤ b * Real.log (Real.log Y))
  let r (i : ℕ) := (i+1)/s
  have fac {i} (hi : i ∈ S) : s*r i = i+1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hi).2.1
  have nonneg (v : ℕ) : 0 ≤ squareWeight a v := by
    unfold squareWeight
    split
    · apply Finset.prod_nonneg
      intro p _
      dsimp [a]
      split <;> positivity
    · rfl
  have range : S.image r ⊆ Finset.Icc 1 (X/s) := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra! h
      have h0 : r i = 0 := by omega
      have := fac hi
      simp [h0] at this
    · exact Nat.div_le_div_right (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
  have inj : Set.InjOn r S := by
    intro i hi j hj e
    have h := (fac hi).symm.trans ((congrArg (s*·) e).trans (fac hj))
    omega
  have per {i} (hi : i ∈ S) : 1 ≤ (L*squareWeight a s)*squareWeight a (r i) := by
    obtain ⟨_,_,hf,ho⟩ := Finset.mem_filter.mp hi
    have h := ordinary_multiplier hf hq hq1 ho
    have hsf : Squarefree (s*r i) := (fac hi).symm ▸ hf
    change 1 ≤ L*squareWeight a (i+1) at h
    rw [← fac hi, squareWeight_mul hsf, ← mul_assoc] at h
    exact h
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ L := Real.exp_nonneg _
  let C := 2 + 2 * Real.log 4 * Real.exp ((2-q)*Mertens.mertens2NatConst)
  let V := Real.exp (-(1-q)*Real.log (Real.log Y))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hV : 0 ≤ V := Real.exp_nonneg _
  calc
    (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ S, (L*squareWeight a s)*squareWeight a (r i) :=
      Finset.sum_le_sum (fun _ hi => per hi)
    _ = (L*squareWeight a s) * ∑ m ∈ S.image r, squareWeight a m := by
      rw [Finset.sum_image inj, Finset.mul_sum]
    _ ≤ (L*squareWeight a s) * (C * ((X/s:ℕ):ℝ) * V) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL (nonneg _))
      exact (Finset.sum_le_sum_of_subset_of_nonneg range (fun m _ _ => nonneg m)).trans
        (residual_weighted_count hY hR hq.le hq1)
    _ ≤ (L*squareWeight a s) * (C * ((X:ℝ)/s) * V) := by
      gcongr
      · exact mul_nonneg hL (nonneg _)
      · exact Nat.cast_div_le
    _ = _ := by dsimp [C,L,V,a]; ring

end OMA.HT448
namespace OMA.HT448

private noncomputable def residualCoeff (Y : ℕ) (b q : ℝ) :=
  (Real.exp (-(b*Real.log (Real.log Y)*Real.log q)) *
    (2+2*Real.log 4*Real.exp ((2-q)*Mertens.mertens2NatConst))) *
      Real.exp (-(1-q)*Real.log (Real.log Y))

noncomputable def smallScale (X Y₀ : ℕ) (y : ℝ) (Y : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  ∑ D ∈ (Nat.primesLE Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A,
    if (p*supportValue D)^2 ≤ X ∧ p*supportValue D ∣ n ∧ Squarefree n ∧
      (omegaLE Y₀ n:ℝ) ≤ b * Real.log (Real.log Y₀) then (1/2:ℝ)^D.card else 0

theorem small_scale_sum (X Y₀ Y : ℕ) (y b q : ℝ) (hy : 1 < y) (hY : 2 ≤ Y₀)
    (hlow : (Y₀:ℝ) ≤ y) (hq : 0 < q) (hq1 : q ≤ 1) :
    (∑ i ∈ Finset.range X, smallScale X Y₀ y Y b (i+1)) ≤
      ((X * residualCoeff Y₀ b q) * (4 * Real.log 4 / Real.log y)) *
        ∏ l ∈ Nat.primesLE Y, (1 + (if l ≤ Y₀ then q else 1) / l) := by
  classical
  let a (p : ℕ) := if p ≤ Y₀ then q else 1
  have ha (p : ℕ) : 0 ≤ a p := by dsimp [a]; split <;> linarith
  let C := residualCoeff Y₀ b q
  have hC : 0 ≤ C := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    dsimp [C,residualCoeff]
    positivity
  let K (D A : Finset ℕ) (p : ℕ) := ∑ i ∈ Finset.range X, if
    (p*supportValue D)^2 ≤ X ∧ p*supportValue D ∣ i+1 ∧ Squarefree (i+1) ∧
      (omegaLE Y₀ (i+1):ℝ) ≤ b * Real.log (Real.log Y₀) then (1/2:ℝ)^D.card else 0
  have hk (D : Finset ℕ) (hD : D ⊆ Nat.primesLE Y) (A : Finset ℕ) (_hA : A ⊆ D)
      (p : ℕ) (hp : p ∈ eligible y Y D A) :
      K D A p ≤ (X * C * ((1/2:ℝ)^D.card * ∏ l ∈ D, a l / l)) * (1/p) := by
    let u := supportValue D
    let s := p*u
    have hDP (l : ℕ) (hl : l ∈ D) : l.Prime := (Nat.mem_primesLE.mp (hD hl)).2
    have hu : 0 < u := Finset.prod_pos (fun l hl => (hDP l hl).pos)
    have hpr := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hs : 0 < s := Nat.mul_pos hpr.pos hu
    have hpY : Y₀ < p := by exact_mod_cast hlow.trans_lt (Finset.mem_filter.mp hp).2.1
    have hprod : 0 ≤ ∏ l ∈ D, a l / l :=
      Finset.prod_nonneg (fun l _ => div_nonneg (ha l) (Nat.cast_nonneg _))
    by_cases hsize : s^2 ≤ X
    · have hR := residual_range hs (show s*s ≤ X by simpa [sq] using hsize)
          (dvd_mul_right p u) hpY.le
      have hmass := ordinary_multiples (X := X) (s := s) (b := b) hY hR hs hq hq1
      have hfit : squareWeight a s ≤ ∏ l ∈ D, a l := by
        by_cases hf : Squarefree s
        · have hc := Nat.coprime_of_squarefree_mul hf
          have hsf := (Nat.squarefree_mul hc).mp hf
          rw [show s = p*u by rfl, squareWeight_mul hf, squareWeight, if_pos hsf.1,
            squareWeight, if_pos hsf.2, hpr.primeFactors, Finset.prod_singleton,
            show u.primeFactors = D from Nat.primeFactors_prod hDP]
          simp [a, hpY.not_ge]
        · simpa only [squareWeight,if_neg hf] using Finset.prod_nonneg (s := D) (fun l _ => ha l)
      dsimp only [K]
      change (∑ i ∈ Finset.range X, if s^2 ≤ X ∧ _ then _ else _) ≤ _
      simp only [hsize,true_and,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right hmass (show 0 ≤ (1/2:ℝ)^D.card by positivity)).trans
      change (C * ((X:ℝ)/s * squareWeight a s)) * _ ≤ _
      calc
        _ ≤ (C*((X:ℝ)/s * (∏ l ∈ D, a l)))*(1/2:ℝ)^D.card := by gcongr
        _ = _ := by
          rw [Finset.prod_div_distrib]
          dsimp [s,u,supportValue]
          push_cast
          ring
    · have h0 : K D A p = 0 := by simp [K,show ¬(p*supportValue D)^2 ≤ X from hsize]
      rw [h0]
      positivity
  have eq : (∑ i ∈ Finset.range X, smallScale X Y₀ y Y b (i+1)) =
      ∑ D ∈ (Nat.primesLE Y).powerset, ∑ A ∈ D.powerset, ∑ p ∈ eligible y Y D A, K D A p := by
    unfold smallScale K
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro D _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [eq]
  exact scale_assembly hy (mul_nonneg (Nat.cast_nonneg X) hC) a ha K hk

end OMA.HT448
namespace OMA.HT448

/-- Choice of the first scale with exceptional proportion at most t. -/
theorem choose_cutoff {t d : ℝ} (ht : 0 < t) (ht1 : t ≤ 1/2) (hd : 0 < d) :
    ∃ J : ℕ, Real.exp (-d)^J ≤ t ∧ (J:ℝ) ≤ Real.log (1/t)/d + 1 := by
  let v := Real.log (1/t)/d
  refine ⟨⌈v⌉₊,?_,?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_log ht]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hd).mp (Nat.le_ceil v)
    rw [one_div,Real.log_inv] at h
    linarith
  · apply (Nat.ceil_lt_add_one _).le
    exact div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)) hd.le

private theorem finite_geom {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, r^j ≤ (1-r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr hr1]
  exact (summable_geometric_of_lt_one hr hr1).sum_le_tsum _ (fun i _ => pow_nonneg hr i)

theorem finite_geom_tail {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (J M : ℕ) :
    ∑ j ∈ Finset.Ico J M, r^j ≤ r^J * (1-r)⁻¹ := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp_rw [pow_add, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (finite_geom hr hr1 _) (pow_nonneg hr _)

/-- All active Rankin remainders together cost a bounded constant.
The last index m satisfies 2^m ≤ log X. -/
theorem finite_rankin_sum {X : ℕ} {m : ℕ} (hm : (2:ℝ)^m ≤ Real.log X) :
    (∑ j ∈ Finset.range (m+1), Real.exp (-(Real.log X / (2 * 2^j)))) ≤
      (1 - Real.exp (-(1/2:ℝ)))⁻¹ := by
  let r := Real.exp (-(1/2:ℝ))
  calc
    _ ≤ ∑ j ∈ Finset.range (m+1), r^(m+1-1-j) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjm : j ≤ m := by simpa using Finset.mem_range.mp hj
      rw [Nat.add_sub_cancel, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h : (m-j:ℕ) ≤ (2:ℕ)^(m-j) := by
        induction (m-j) with
        | zero => norm_num
        | succ k ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      have h' : ((m-j:ℕ):ℝ) ≤ (2:ℝ)^(m-j) := by exact_mod_cast h
      have hh : ((m-j:ℕ):ℝ) * (2:ℝ)^j ≤ Real.log X := by
        calc
          _ ≤ (2:ℝ)^(m-j)*2^j := by gcongr
          _ = 2^m := by rw [← pow_add,Nat.sub_add_cancel hjm]
          _ ≤ _ := hm
      have : ((m-j:ℕ):ℝ)/2 ≤ Real.log X / (2*2^j) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    _ = ∑ j ∈ Finset.range (m+1), r^j := Finset.sum_range_reflect _ _
    _ ≤ _ := finite_geom (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by norm_num)) _

/-- Finite Markov with a late-scale exceptional set. The exceptional terms are
counted once for each scale where they occur. -/
theorem finite_markov {α : Type*} [DecidableEq α] (U B : Finset α)
    (sub : B ⊆ U) (E : ℕ → α → ℝ) (A : ℕ → Finset α) (J M : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hn : ∀ j x, 0 ≤ E j x)
    (hb : ∀ x ∈ B, 1 ≤ t * (1 + ∑ j ∈ Finset.range M, E j x)) :
    (B.card:ℝ) ≤ (∑ j ∈ Finset.Ico J M, ((A j).card:ℝ)) +
      t * (U.card + (∑ j ∈ Finset.range (min J M), ∑ x ∈ U, E j x) +
        ∑ j ∈ Finset.Ico J M, ∑ x ∈ U \ A j, E j x) := by
  classical
  let I := Finset.Ico J M
  let V := B \ I.biUnion A
  have cover : B ⊆ I.biUnion A ∪ V := by
    intro x hx
    by_cases h : x ∈ I.biUnion A
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  have hc : B.card ≤ (∑ j ∈ I, (A j).card) + V.card :=
    (Finset.card_le_card cover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _))
  have hV : V ⊆ U := fun x hx => sub (Finset.mem_sdiff.mp hx).1
  have hI : Finset.Ico (min J M) M = I := by
    by_cases h : J ≤ M
    · simp [I,min_eq_left h]
    · simp [I,min_eq_right (le_of_not_ge h),Finset.Ico_eq_empty_of_le (le_of_not_ge h)]
  have hv : (V.card:ℝ) ≤ t * (U.card + (∑ j ∈ Finset.range (min J M), ∑ x ∈ U, E j x) +
      ∑ j ∈ I, ∑ x ∈ U \ A j, E j x) := by
    calc
      _ = ∑ _ ∈ V, (1:ℝ) := by simp
      _ ≤ ∑ x ∈ V, t * (1 + ∑ j ∈ Finset.range M, E j x) :=
        Finset.sum_le_sum (fun x hx => hb x (Finset.mem_sdiff.mp hx).1)
      _ = t * (V.card + (∑ j ∈ Finset.range (min J M), ∑ x ∈ V, E j x) +
          ∑ j ∈ I, ∑ x ∈ V, E j x) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm (s := V),
          ← Finset.sum_range_add_sum_Ico _ (min_le_right J M), hI]
        simp [add_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ ht
        refine add_le_add (add_le_add (by exact_mod_cast Finset.card_le_card hV) ?_) ?_
        · exact Finset.sum_le_sum (fun j _ => Finset.sum_le_sum_of_subset_of_nonneg hV (fun x _ _ => hn j x))
        · apply Finset.sum_le_sum
          intro j hj
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hn j x)
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨hV hx, fun h =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨j,hj,h⟩)⟩
  exact (show (B.card:ℝ) ≤ (∑ j ∈ I, ((A j).card:ℝ)) + V.card by exact_mod_cast hc).trans
    (add_le_add_right hv _)

end OMA.HT448
namespace OMA.HT448

private noncomputable def meanConst :=
  8 * Real.log 4 * Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2)
private noncomputable def rankinConst :=
  8 * Real.exp 2 * Real.log 4 * Real.exp (Mertens.mertens2NatConst + 6 * Real.exp 2)
private noncomputable def smallConst :=
  8 * Real.log 4 * (2+2*Real.log 4*Real.exp ((2-(3/4:ℝ))*Mertens.mertens2NatConst)) *
    Real.exp ((2-(3/4:ℝ))*Mertens.mertens2NatConst) * Real.exp (eta*Real.log 2)
private noncomputable def excConst :=
  Real.exp ((1/4)*Mertens.mertens2NatConst) * Real.exp (delta*Real.log 2)

theorem small_scale_decay (X j : ℕ) :
    (∑ i ∈ Finset.range X, smallScale X (scaleStart j) (scaleEdge j) (scaleEnd j) (5/4) (i+1)) ≤
      X * smallConst * Real.exp (-(eta*Real.log 2))^j := by
  let Y := scaleStart j
  let Z := scaleEnd j
  let q := (3/4:ℝ)
  let b := (5/4:ℝ)
  let L := Real.log (Real.log Y)
  let H := (2-q)*Mertens.mertens2NatConst
  let R := 2+2*Real.log 4*Real.exp H
  let G := Real.log (scaleEdge j)
  have hG : 0 < G := Real.log_pos (edge_gt_one j)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hY := scale_floor_ge_two j
  have hZ : 2 ≤ Z := scale_floor_ge_two (j+1)
  have hlogZ : 0 < Real.log Z := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hYZ : Y ≤ Z := Nat.floor_le_floor (Real.exp_le_exp.mpr (by
    rw [pow_succ]; have h := pow_pos (by norm_num : (0:ℝ) < 2) j; linarith))
  apply (small_scale_sum X Y Z (scaleEdge j) b q (edge_gt_one j) hY
    (Nat.floor_le (Real.exp_nonneg _)) (by norm_num [q]) (by norm_num [q])).trans
  have prodB := cutoff_product hY hYZ (q := q) (by norm_num [q]) (by norm_num [q])
  have hp' : (∏ l ∈ Nat.primesLE Z, (1 + (if l ≤ Y then q else 1)/l)) ≤
      (2 * G) * Real.exp (-(1-q)*L) * Real.exp H := by
    have he : Real.exp (Real.log (Real.log Z) - (1-q)*Real.log (Real.log Y) + H) =
        Real.log Z * Real.exp (-(1-q)*L) * Real.exp H := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,Real.exp_log hlogZ,neg_mul]
    apply prodB.trans
    rw [he]
    gcongr
    exact (scale_logs j).1
  have hcoeff : 0 ≤ residualCoeff Y b q := by dsimp [residualCoeff]; positivity
  have hident : (Real.exp (-(b*L*Real.log q)) * Real.exp (-(1-q)*L)) *
      Real.exp (-(1-q)*L) = Real.exp (-eta*L) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    dsimp [eta,q,b]
    ring
  calc
    _ ≤ (((X:ℝ) * residualCoeff Y b q) * (4*Real.log 4/G)) *
        ((2*G) * Real.exp (-(1-q)*L) * Real.exp H) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = (X * (8*Real.log 4*R*Real.exp H)) * Real.exp (-eta*L) := by
      rw [← hident]
      change (((X:ℝ) * ((Real.exp (-(b*L*Real.log q)) * R) * Real.exp (-(1-q)*L))) * _) * _ = _
      field_simp
      ring
    _ ≤ (X * (8*Real.log 4*R*Real.exp H)) * (Real.exp (eta*Real.log 2) * Real.exp (-(eta*Real.log 2))^j) :=
      mul_le_mul_of_nonneg_left (scale_decay j (by have h := decay_exponents.2; change 0 ≤ (1/2:ℝ)+5/4*Real.log (3/4); linarith)) (by positivity)
    _ = _ := by dsimp [smallConst,R,H,q]; ring

private noncomputable def actualScale (j n : ℕ) : ℝ :=
  if Squarefree n then scaleContribution (scaleEdge j) (scaleEnd j) n else 0

private theorem contribution_nonneg (y : ℝ) (Y n : ℕ) : 0 ≤ scaleContribution y Y n := by
  unfold scaleContribution
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => by split <;> positivity)))

private theorem actual_nonneg (j n : ℕ) : 0 ≤ actualScale j n := by
  unfold actualScale
  split
  · exact contribution_nonneg .. 
  · rfl

private theorem actual_mean (X j : ℕ) :
    (∑ i ∈ Finset.range X, actualScale j (i+1)) ≤ X * meanConst := by
  apply le_trans _ (scale_mean_uniform X _ (edge_gt_one j) (scale_floor_ge_two (j+1)) (scale_logs j).1)
  exact Finset.sum_le_sum (fun i _ => by unfold actualScale; split <;> first | rfl | exact contribution_nonneg ..)

private theorem ordinary_mean (X j : ℕ) (hX : 0 < X) :
    (∑ i ∈ Finset.range X \ exceptionalSet X j, actualScale j (i+1)) ≤
      X * smallConst * Real.exp (-(eta*Real.log 2))^j +
      X * Real.exp (-(Real.log X / (2*2^j))) * rankinConst := by
  let y := scaleEdge j
  let Y := scaleEnd j
  let Y₀ := scaleStart j
  let S (i : ℕ) := smallScale X Y₀ y Y (5/4) (i+1)
  let T (i : ℕ) := largeScale X y Y (i+1)
  have hST (i : ℕ) : 0 ≤ S i + T i := by
    dsimp [S,T,smallScale,largeScale]
    apply add_nonneg <;> exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by split <;> positivity)))
  have hin (i : ℕ) (hi : i ∈ Finset.range X \ exceptionalSet X j) :
      actualScale j (i+1) ≤ S i + T i := by
    by_cases hs : Squarefree (i+1)
    · obtain ⟨hiX,hno⟩ := Finset.mem_sdiff.mp hi
      have ho : (omegaLE Y₀ (i+1):ℝ) ≤ (5/4:ℝ)*Real.log (Real.log Y₀) :=
        le_of_not_gt (fun he => hno (Finset.mem_filter.mpr ⟨hiX,he⟩))
      simp only [actualScale,if_pos hs,scaleContribution,S,T,smallScale,largeScale,← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro D _
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro p _
      simp only [hs, ho, and_self, and_true]
      by_cases h : (p*supportValue D)^2 ≤ X <;> simp [h,not_lt.mpr,lt_of_not_ge]
    · simpa only [actualScale,if_neg hs] using hST i
  have hsum := (Finset.sum_le_sum hin).trans (Finset.sum_le_sum_of_subset_of_nonneg
    Finset.sdiff_subset (fun i _ _ => hST i))
  rw [Finset.sum_add_distrib] at hsum
  apply hsum.trans
  apply add_le_add (small_scale_decay X j)
  let h : ℝ := (2^j)⁻¹
  have hp : 0 < (2:ℝ)^j := by positivity
  have ht : h * Real.log Y ≤ 2 := by
    have hlog := (scale_logs j).1
    rw [scale_log] at hlog
    dsimp [h]
    rw [inv_mul_eq_div,div_le_iff₀ hp]
    exact hlog
  have hbig := large_scale_mean hX (scale_floor_ge_two (j+1)) (edge_gt_one j)
    (show 0 ≤ h by dsimp [h]; positivity) ht (scale_logs j).1
  have eq : Real.log X / (2*2^j) = h*Real.log X/2 := by dsimp [h]; ring
  rw [eq]
  exact hbig

end OMA.HT448
namespace OMA.HT448

private theorem bad_energy {n : ℕ} {t : ℝ} (hb : n ∈ squareBad t) {M : ℕ}
    (hM : (n:ℝ) ≤ scaleEdge M) :
    1 ≤ t * (1 + ∑ j ∈ Finset.range M, actualScale j n) := by
  obtain ⟨hs,ht⟩ := hb
  change (Erdos448.tauPlus n:ℝ) < t*n.divisors.card at ht
  have hT : 0 < (n.divisors.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hs.ne_zero⟩
  have hcol : (n.divisors.card:ℝ)^2 ≤ Erdos448.tauPlus n * (energy n:ℝ) := by
    exact_mod_cast energy_bound n
  have he := (energy_div_le_reducedSum hs).trans (reducedSum_scales hs hM)
  simp only [actualScale, if_pos hs]
  have ht0 : 0 < t := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hT.le,Nat.cast_nonneg (α := ℝ) (Erdos448.tauPlus n)]
  apply le_trans _ (mul_le_mul_of_nonneg_left he ht0.le)
  rw [← mul_div_assoc,le_div_iff₀ hT,one_mul]
  apply (mul_le_mul_iff_left₀ hT).mp
  have h := mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg (α := ℝ) (energy n))
  nlinarith only [hcol,h]

open scoped Classical in
private theorem squareBad_count_eq (t : ℝ) (X : ℕ) :
    (initialSegment (squareBad t) X).card =
      ((Finset.range X).filter (fun i => i+1 ∈ squareBad t)).card := by
  classical
  let S := (Finset.range X).filter (fun i => i+1 ∈ squareBad t)
  have e : initialSegment (squareBad t) X = S.image (·+1) := by
    ext n
    simp only [initialSegment,Finset.mem_filter,Finset.mem_Icc,Finset.mem_image,S,Finset.mem_range]
    constructor
    · rintro ⟨⟨hn,hX⟩,h⟩
      refine ⟨n-1,⟨by omega,?_⟩,by omega⟩
      simpa [Nat.sub_add_cancel hn] using h
    · rintro ⟨i,⟨hi,h⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,h⟩
  rw [e,Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]

theorem squarefree_finite : ∃ C ≥ (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ 1/2 →
    ∀ X : ℕ, ((initialSegment (squareBad t) X).card:ℝ) ≤ X * (C * (t * Real.log (2/t))) := by
  classical
  let d := delta * Real.log 2
  let a := Real.exp (-d)
  let b := Real.exp (-(eta * Real.log 2))
  let r := Real.exp (-(1/2:ℝ))
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hd : 0 < d := mul_pos decay_exponents.1 h2
  have heta : 0 < eta := by change 0 < (1/2:ℝ)+5/4*Real.log (3/4); linarith [decay_exponents.2]
  have ha : a < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  have hb : b < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos heta h2))
  have hr : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have ha0 : 0 ≤ a := Real.exp_nonneg _
  have hb0 : 0 ≤ b := Real.exp_nonneg _
  have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have hu : 0 ≤ meanConst := by dsimp [meanConst]; positivity
  have hv : 0 ≤ smallConst := by dsimp [smallConst]; positivity
  have hw : 0 ≤ rankinConst := by dsimp [rankinConst]; positivity
  have hx : 0 ≤ excConst := by dsimp [excConst]; positivity
  have ha' : 0 < 1-a := sub_pos.mpr ha
  have hb' : 0 < 1-b := sub_pos.mpr hb
  have hr' : 0 < 1-r := sub_pos.mpr hr
  let F := excConst * (1-a)⁻¹ + 1 + meanConst + smallConst * (1-b)⁻¹ + rankinConst * (1-r)⁻¹
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨2*F+meanConst/d,by positivity,?_⟩
  intro t ht ht1 X
  rw [squareBad_count_eq]
  by_cases hX : X = 0
  · subst X; simp
  have hX0 : 0 < X := Nat.pos_of_ne_zero hX
  obtain ⟨M,hM,hactive⟩ := active_scales X
  obtain ⟨J,hJ,hJ'⟩ := choose_cutoff ht ht1 hd
  let I := Finset.Ico J M
  let E (j i : ℕ) := actualScale j (i+1)
  let B := (Finset.range X).filter (fun i => i+1 ∈ squareBad t)
  have point (i : ℕ) (hi : i ∈ B) : 1 ≤ t * (1 + ∑ j ∈ Finset.range M, E j i) :=
    bad_energy (Finset.mem_filter.mp hi).2 ((show ((i+1:ℕ):ℝ) ≤ X by exact_mod_cast
      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).trans hM)
  have hmark := finite_markov (Finset.range X) B (Finset.filter_subset ..) E
    (exceptionalSet X) J M ht.le (fun j i => actual_nonneg j (i+1)) point
  have hexc : (∑ j ∈ I, ((exceptionalSet X j).card:ℝ)) ≤
      X * excConst * (t * (1-a)⁻¹) := by
    apply (Finset.sum_le_sum (fun j (_ : j ∈ I) => exceptional_scale_decay X j)).trans
    change (∑ j ∈ I, ((X:ℝ)*excConst)*a^j) ≤ _
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (finite_geom_tail ha0 ha J M).trans (mul_le_mul_of_nonneg_right hJ (by positivity))
  have hearly : (∑ j ∈ Finset.range (min J M), ∑ i ∈ Finset.range X, E j i) ≤ J*(X*meanConst) := by
    apply (Finset.sum_le_sum (fun j (_ : j ∈ Finset.range (min J M)) => actual_mean X j)).trans
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left J M) (by positivity)
  let err (j : ℕ) := Real.exp (-(Real.log X / (2*2^j)))
  have herr : (∑ j ∈ I, err j) ≤ (1-r)⁻¹ := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (show I ⊆ Finset.range M from fun j hj =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) (fun j _ _ => Real.exp_nonneg _)).trans
    cases M with
    | zero => simpa using (inv_nonneg.mpr hr'.le)
    | succ m => exact finite_rankin_sum (hactive m rfl)
  have hlate : (∑ j ∈ I, ∑ i ∈ Finset.range X \ exceptionalSet X j, E j i) ≤
      X*smallConst*(1-b)⁻¹ + (X*rankinConst)*(1-r)⁻¹ := by
    apply (Finset.sum_le_sum (fun j (_ : j ∈ I) => ordinary_mean X j hX0)).trans
    change (∑ j ∈ I, (X*smallConst*b^j + X*err j*rankinConst)) ≤ _
    simp_rw [mul_right_comm (X:ℝ) (err _) rankinConst]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_left herr (by positivity))
    exact (Finset.sum_le_sum_of_subset_of_nonneg (show I ⊆ Finset.range M from
      fun _ h => Finset.mem_range.mpr (Finset.mem_Ico.mp h).2) (fun j _ _ => pow_nonneg hb0 j)).trans (finite_geom hb0 hb M)
  rw [Finset.card_range] at hmark
  apply hmark.trans
  apply (add_le_add hexc (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hearly (X:ℝ)) hlate) ht.le)).trans
  have hlog := Real.log_div (by norm_num : (2:ℝ) ≠ 0) ht.ne'
  have hL : 1/2 ≤ Real.log (2/t) := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ 2/t by rw [le_div_iff₀ ht]; linarith)
    linarith [Real.log_two_gt_d9]
  have hL' : Real.log (1/t) ≤ Real.log (2/t) := by rw [one_div,Real.log_inv,hlog]; linarith
  calc
    _ ≤ X*t*(F + meanConst/d*Real.log (1/t)) := by
      apply le_trans (b := X*excConst*(t*(1-a)⁻¹) + t*
        (X+(Real.log (1/t)/d+1)*(X*meanConst)+(X*smallConst*(1-b)⁻¹+(X*rankinConst)*(1-r)⁻¹))) _ ?_
      · gcongr
      · apply le_of_eq
        dsimp [F]
        ring
    _ ≤ X*t*((2*F+meanConst/d)*Real.log (2/t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left hL hF, mul_le_mul_of_nonneg_left hL' (div_nonneg hu hd.le)]
    _ = _ := by ring

end OMA.HT448

theorem sol_h2 : OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1.H2 := by
  intro η hη
  have hO := OMA.HT448.of_squarefree_finite OMA.HT448.squarefree_finite
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨K, hK⟩ := hO
  set K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_le : K ≤ K' := le_max_left _ _
  refine ⟨K' * ((2 : ℝ) ^ η / η), by positivity, ?_⟩
  have hpos : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have hlt1 : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hK, hpos, hlt1] with ε hbound hε0 hε1
  have h2ε : (1 : ℝ) ≤ 2 / ε := by
    rw [one_le_div hε0]
    linarith
  have hlog_nn : 0 ≤ Real.log (2 / ε) := Real.log_nonneg h2ε
  have hrhs_nn : 0 ≤ ε * Real.log (2 / ε) := mul_nonneg hε0.le hlog_nn
  have hd_le : ({n : ℕ | (Erdos448.tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}).upperDensity
      ≤ K' * (ε * Real.log (2 / ε)) := by
    have h1 := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs, abs_of_nonneg hε0.le, abs_of_nonneg hlog_nn] using hbound)
    exact h1.trans (mul_le_mul_of_nonneg_right hK_le hrhs_nn)
  have hlog_rpow : Real.log (2 / ε) ≤ (2 / ε) ^ η / η :=
    Real.log_le_rpow_div (by positivity) hη
  have hpow : ε * ((2 / ε) ^ η / η) = ((2 : ℝ) ^ η / η) * ε ^ (1 - η) := by
    rw [Real.div_rpow (by norm_num) hε0.le, Real.rpow_sub hε0, Real.rpow_one]
    have hεη : (ε ^ η) ≠ 0 := (Real.rpow_pos_of_pos hε0 η).ne'
    field_simp [hεη]
  calc ({n : ℕ | (Erdos448.tauPlus n : ℝ) < ε * (n.divisors.card : ℝ)}).upperDensity
      ≤ K' * (ε * Real.log (2 / ε)) := hd_le
    _ ≤ K' * (ε * ((2 / ε) ^ η / η)) := by
        gcongr
    _ = K' * ((2 : ℝ) ^ η / η) * ε ^ (1 - η) := by
        rw [hpow]; ring

end Child2


theorem OMA.solution : type_of% @Erdos448.erdos_448.variants.erdos_tenenbaum :=
  OMA.R_Erdos448_erdos_448_variants_erdos_tenenbaum_R1.main sol_h1 sol_h2
