import OMAStatements.S_oeis_a306036
import Mathlib

/-!
# Proof of OEIS A306036

For every `n ≥ 1`, let `D = 100^n - 10^n - 1`. Using `Nat.fib (k + 3) = Nat.fib (k + 1) +
Nat.fib (k + 2)` and comparison with `(1/5)^k`, the diagonal sum `fibDiagSum n` evaluates to
`10^n / D`. Because `10 ∣ D + 1`, we have `Nat.Coprime 10 D`, so Euler's totient theorem
gives `10 ^ D.totient ≡ 1 [MOD D]`, making the decimal expansion of `1 / D` purely periodic
with positive period `D.totient`. Shifting by `n` digits preserves the set of positive pure
periods of a purely periodic decimal sequence, so `fibDiagSum n` has the same positive minimal
period `a306036 n` as `1 / D`.
-/

namespace OMA.A306036Proof

open OMA.S_oeis_a306036

private lemma fib_pair_le_two_pow (k : ℕ) : Nat.fib k ≤ 2 ^ k ∧ Nat.fib (k + 1) ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp [Nat.fib_zero, Nat.fib_one]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [Nat.fib_add_two]
    have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    have hpow2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

private lemma denom_ge_89 {n : ℕ} (hn : 1 ≤ n) : 89 ≤ 100 ^ n - 10 ^ n - 1 := by
  have h10 : 10 ≤ 10 ^ n := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h100 : 100 ^ n = 10 ^ n * 10 ^ n := by
    rw [show (100 : ℕ) = 10 * 10 from rfl, mul_pow]
  have hmul : 10 * 10 ^ n ≤ 100 ^ n := by
    rw [h100]
    exact Nat.mul_le_mul_right (10 ^ n) h10
  omega

private lemma denom_cast {n : ℕ} (hn : 1 ≤ n) :
    ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ) = (100 : ℝ) ^ n - (10 : ℝ) ^ n - 1 := by
  have h10 : 10 ≤ 10 ^ n := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h100 : 100 ^ n = 10 ^ n * 10 ^ n := by
    rw [show (100 : ℕ) = 10 * 10 from rfl, mul_pow]
  have hmul : 10 * 10 ^ n ≤ 100 ^ n := by
    rw [h100]
    exact Nat.mul_le_mul_right (10 ^ n) h10
  have hle1 : 10 ^ n ≤ 100 ^ n := by omega
  have hle2 : 1 ≤ 100 ^ n - 10 ^ n := by omega
  rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
  push_cast
  ring

private lemma fibDiagSum_eq {n : ℕ} (hn : 1 ≤ n) :
    fibDiagSum n = (10 : ℝ) ^ n / ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ) := by
  let r : ℝ := 1 / (10 : ℝ) ^ n
  let f : ℕ → ℝ := fun k => (Nat.fib (k + 1) : ℝ) / ((10 : ℝ) ^ (n * (k + 1)))
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
  have hrpos : 0 < r := by positivity
  have h10ge : (10 : ℝ) ≤ (10 : ℝ) ^ n := by
    exact_mod_cast (by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn : 10 ≤ 10 ^ n)
  have hf_eq : ∀ k : ℕ, f k = (Nat.fib (k + 1) : ℝ) * r ^ (k + 1) := by
    intro k
    dsimp only [f, r]
    rw [one_div, inv_pow, ← pow_mul, div_eq_mul_inv]
  have hle : ∀ k : ℕ, f k ≤ (1 / 5 : ℝ) ^ (k + 1) := by
    intro k
    rw [hf_eq k]
    have hfib : (Nat.fib (k + 1) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast (fib_pair_le_two_pow k).2
    have hrle : r ≤ 1 / 10 := by
      dsimp only [r]
      exact one_div_le_one_div_of_le (by norm_num) h10ge
    have hrpow : r ^ (k + 1) ≤ (1 / 10 : ℝ) ^ (k + 1) := by
      gcongr
    calc (Nat.fib (k + 1) : ℝ) * r ^ (k + 1)
        ≤ (2 : ℝ) ^ (k + 1) * (1 / 10 : ℝ) ^ (k + 1) := by gcongr
      _ = (2 * (1 / 10 : ℝ)) ^ (k + 1) := by rw [← mul_pow]
      _ = (1 / 5 : ℝ) ^ (k + 1) := by norm_num
  have hgeom : Summable (fun k : ℕ => (1 / 5 : ℝ) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by positivity) (by norm_num))
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun k => by dsimp only [f]; positivity) hle hgeom
  have hf1_sum : Summable (fun k : ℕ => f (k + 1)) :=
    (summable_nat_add_iff 1).mpr hf_sum
  have hS1 : fibDiagSum n = f 0 + ∑' k : ℕ, f (k + 1) := by
    simpa [fibDiagSum, f] using hf_sum.tsum_eq_zero_add
  have hS2 : ∑' k : ℕ, f (k + 1) = f 1 + ∑' k : ℕ, f (k + 2) :=
    hf1_sum.tsum_eq_zero_add
  have hf0 : f 0 = r := by
    rw [hf_eq 0]
    simp [Nat.fib_one]
  have hf1 : f 1 = r ^ 2 := by
    rw [hf_eq 1]
    simp [Nat.fib_two]
  have hrec : ∀ k : ℕ, f (k + 2) = r ^ 2 * f k + r * f (k + 1) := by
    intro k
    rw [hf_eq (k + 2), hf_eq k, hf_eq (k + 1)]
    have hfib : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two
    rw [show k + 2 + 1 = k + 3 by ring, hfib]
    ring
  have htail : ∑' k : ℕ, f (k + 2) = r ^ 2 * fibDiagSum n + r * ∑' k : ℕ, f (k + 1) := by
    calc ∑' k : ℕ, f (k + 2)
        = ∑' k : ℕ, (r ^ 2 * f k + r * f (k + 1)) := tsum_congr hrec
      _ = (∑' k : ℕ, r ^ 2 * f k) + (∑' k : ℕ, r * f (k + 1)) :=
          (hf_sum.mul_left (r ^ 2)).tsum_add (hf1_sum.mul_left r)
      _ = r ^ 2 * fibDiagSum n + r * ∑' k : ℕ, f (k + 1) := by
          rw [tsum_mul_left, tsum_mul_left]; rfl
  have hlin : (1 - r - r ^ 2) * fibDiagSum n = r := by
    let S := fibDiagSum n
    let S1 := ∑' k : ℕ, f (k + 1)
    have h1 : S = r + S1 := by rw [← hf0]; exact hS1
    have h2 : S1 = r ^ 2 + (r ^ 2 * S + r * S1) := by
      calc S1 = f 1 + ∑' k : ℕ, f (k + 2) := hS2
        _ = r ^ 2 + (r ^ 2 * S + r * S1) := by rw [hf1, htail]
    calc (1 - r - r ^ 2) * S
        = S - r * S - r ^ 2 * S := by ring
      _ = (r + S1) - r * (r + S1) - r ^ 2 * S := by rw [← h1]
      _ = r + (S1 - r ^ 2 - (r ^ 2 * S + r * S1)) := by ring
      _ = r := by linarith [h2]
  have hD_pos : (0 : ℝ) < ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 0 < 89) (denom_ge_89 hn)
  have hden : 1 - r - r ^ 2 = ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ) / ((10 : ℝ) ^ n) ^ 2 := by
    rw [denom_cast hn]
    dsimp only [r]
    rw [show (100 : ℝ) ^ n = ((10 : ℝ) ^ n) ^ 2 by
      rw [show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]]
    field_simp
  have hden_ne : 1 - r - r ^ 2 ≠ 0 := by
    rw [hden]
    exact div_ne_zero (ne_of_gt hD_pos) (pow_ne_zero 2 (ne_of_gt h10pos))
  calc fibDiagSum n
      = r / (1 - r - r ^ 2) := eq_div_of_mul_eq hden_ne (by rw [mul_comm]; exact hlin)
    _ = (10 : ℝ) ^ n / ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ) := by
        rw [hden]
        dsimp only [r]
        field_simp

private lemma coprime_ten_denom {n : ℕ} (hn : 1 ≤ n) :
    Nat.Coprime 10 (100 ^ n - 10 ^ n - 1) := by
  let D := 100 ^ n - 10 ^ n - 1
  have h10 : 10 ≤ 10 ^ n := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h100 : 100 ^ n = 10 ^ n * 10 ^ n := by
    rw [show (100 : ℕ) = 10 * 10 from rfl, mul_pow]
  have hmul : 10 * 10 ^ n ≤ 100 ^ n := by
    rw [h100]
    exact Nat.mul_le_mul_right (10 ^ n) h10
  have hle2 : 1 ≤ 100 ^ n - 10 ^ n := by omega
  have hD1 : D + 1 = 10 ^ n * (10 ^ n - 1) := by
    calc D + 1
        = (100 ^ n - 10 ^ n - 1) + 1 := rfl
      _ = 100 ^ n - 10 ^ n := Nat.sub_add_cancel hle2
      _ = 10 ^ n * 10 ^ n - 10 ^ n * 1 := by rw [h100, mul_one]
      _ = 10 ^ n * (10 ^ n - 1) := (Nat.mul_sub_left_distrib (10 ^ n) (10 ^ n) 1).symm
  have hdvd10 : 10 ∣ D + 1 := by
    rw [hD1]
    exact dvd_mul_of_dvd_left (dvd_pow_self 10 (by omega)) _
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have hg10 : Nat.gcd 10 D ∣ 10 := Nat.gcd_dvd_left 10 D
  have hgD : Nat.gcd 10 D ∣ D := Nat.gcd_dvd_right 10 D
  exact (Nat.dvd_add_right hgD).mp (dvd_trans hg10 hdvd10)

private lemma inv_denom_periodic {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : ℕ, 0 < P ∧ ∀ j : ℕ,
      decDigit ((1 : ℝ) / ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ)) (j + P) =
      decDigit ((1 : ℝ) / ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ)) j := by
  let D := 100 ^ n - 10 ^ n - 1
  have h89 : 89 ≤ D := denom_ge_89 hn
  let P := D.totient
  have hP_pos : 0 < P := Nat.totient_pos.mpr (by omega)
  refine ⟨P, hP_pos, ?_⟩
  have hcop : Nat.Coprime 10 D := coprime_ten_denom hn
  have hmod : 10 ^ P ≡ 1 [MOD D] := Nat.ModEq.pow_totient hcop
  have hrem : 10 ^ P % D = 1 := by
    have h := hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < D)] at h
    exact h
  let K : ℕ := 10 ^ P / D
  have hdiv : D * K + 1 = 10 ^ P := by
    dsimp only [K]
    rw [← hrem]
    exact Nat.div_add_mod (10 ^ P) D
  have hD_ne : ((D : ℕ) : ℝ) ≠ 0 := by positivity
  intro j
  simp only [decDigit]
  show ⌊(10 : ℝ) ^ (j + P + 1) * ((1 : ℝ) / (D : ℝ))⌋₊ % 10 =
      ⌊(10 : ℝ) ^ (j + 1) * ((1 : ℝ) / (D : ℝ))⌋₊ % 10
  have h10eq : (10 : ℝ) ^ (j + P + 1) * ((1 : ℝ) / (D : ℝ)) =
      ((10 ^ (j + 1) * K : ℕ) : ℝ) + (10 : ℝ) ^ (j + 1) * ((1 : ℝ) / (D : ℝ)) := by
    have hnat : 10 ^ (j + P + 1) = (10 ^ (j + 1) * K) * D + 10 ^ (j + 1) := by
      calc 10 ^ (j + P + 1)
          = 10 ^ (j + 1) * 10 ^ P := by rw [show j + P + 1 = (j + 1) + P by omega, pow_add]
        _ = 10 ^ (j + 1) * (D * K + 1) := by rw [hdiv]
        _ = (10 ^ (j + 1) * K) * D + 10 ^ (j + 1) := by ring
    have hreal : (10 : ℝ) ^ (j + P + 1) =
        ((10 ^ (j + 1) * K : ℕ) : ℝ) * (D : ℝ) + (10 : ℝ) ^ (j + 1) := by
      exact_mod_cast hnat
    rw [hreal]
    field_simp
  have hfl : ⌊((10 ^ (j + 1) * K : ℕ) : ℝ) + (10 : ℝ) ^ (j + 1) * ((1 : ℝ) / (D : ℝ))⌋₊ =
      10 ^ (j + 1) * K + ⌊(10 : ℝ) ^ (j + 1) * ((1 : ℝ) / (D : ℝ))⌋₊ := by
    let z : ℝ := (10 : ℝ) ^ (j + 1) * ((1 : ℝ) / (D : ℝ))
    have hz : 0 ≤ z := by positivity
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · push_cast
      linarith [Nat.floor_le hz]
    · push_cast
      linarith [Nat.lt_floor_add_one z]
  rw [h10eq, hfl]
  have hmul10 : 10 ^ (j + 1) * K = 10 * (10 ^ j * K) := by
    rw [pow_succ']
    ring
  rw [hmul10, Nat.mul_add_mod]

private lemma fibDiagSum_decDigit {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    decDigit (fibDiagSum n) j =
    decDigit ((1 : ℝ) / ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ)) (j + n) := by
  rw [fibDiagSum_eq hn]
  simp only [decDigit]
  have hmul : (10 : ℝ) ^ (j + 1) * ((10 : ℝ) ^ n / ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ)) =
      (10 : ℝ) ^ (j + n + 1) * ((1 : ℝ) / ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ)) := by
    rw [show j + n + 1 = (j + 1) + n by omega, pow_add]
    ring
  rw [hmul]

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      0 < a306036 n ∧
      decPeriod (fibDiagSum n) = a306036 n ∧
      (∀ j : ℕ, decDigit (fibDiagSum n) (j + a306036 n) = decDigit (fibDiagSum n) j) := by
  intro n hn
  let x : ℝ := (1 : ℝ) / ((100 ^ n - 10 ^ n - 1 : ℕ) : ℝ)
  let Sx : Set ℕ := {p : ℕ | 0 < p ∧ ∀ j : ℕ, decDigit x (j + p) = decDigit x j}
  let Sy : Set ℕ :=
    {p : ℕ | 0 < p ∧ ∀ j : ℕ, decDigit (fibDiagSum n) (j + p) = decDigit (fibDiagSum n) j}
  obtain ⟨P, hP_pos, hP_per⟩ := inv_denom_periodic hn
  have hP_mul : ∀ m k : ℕ, decDigit x (k + m * P) = decDigit x k := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [show k + (m + 1) * P = (k + m * P) + P by ring, hP_per, ih]
  have hSx_Sy : Sx ⊆ Sy := by
    intro p ⟨hp_pos, hp_per⟩
    refine ⟨hp_pos, ?_⟩
    intro j
    rw [fibDiagSum_decDigit hn (j + p), fibDiagSum_decDigit hn j]
    rw [show j + p + n = (j + n) + p by omega]
    exact hp_per (j + n)
  have hSy_Sx : Sy ⊆ Sx := by
    intro q ⟨hq_pos, hq_per⟩
    refine ⟨hq_pos, ?_⟩
    intro j
    have hn_le : n ≤ n * P := Nat.le_mul_of_pos_right n hP_pos
    let k := j + (n * P - n)
    have h1 : decDigit x (k + n + q) = decDigit x (k + n) := by
      have hq := hq_per k
      rw [fibDiagSum_decDigit hn (k + q), fibDiagSum_decDigit hn k] at hq
      rwa [show k + q + n = k + n + q by omega] at hq
    have hk1 : k + n = j + n * P := by dsimp only [k]; omega
    have hk2 : k + n + q = (j + q) + n * P := by dsimp only [k]; omega
    rw [hk2, hk1, hP_mul n (j + q), hP_mul n j] at h1
    exact h1
  have hSet : Sy = Sx := Set.Subset.antisymm hSy_Sx hSx_Sy
  have hne : Sx.Nonempty := ⟨P, hP_pos, hP_per⟩
  have ha_mem : a306036 n ∈ Sx := Nat.sInf_mem hne
  refine ⟨ha_mem.1, ?_, (hSx_Sy ha_mem).2⟩
  exact congrArg sInf hSet

end OMA.A306036Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a306036.main :=
  OMA.A306036Proof.main
