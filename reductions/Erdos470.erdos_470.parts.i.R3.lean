import FormalConjectures.ErdosProblems.«470»

/-!
# Weisenberg high-abundancy reduction for Erdős Problem 470 — i

Credit: @Fd44fdg.

Desmond Weisenberg observed that any weird number `n` with abundancy index at least `4`
(i.e. `σ(n) ≥ 4n`) must have an odd weird divisor: writing `n = 2^k * m` with `m` odd,
multiplicativity of `σ` and `σ(2^k) = 2^(k+1) - 1 < 2^(k+1)` force `σ(m) > 2m`, so `m` is
abundant; since multiples of pseudoperfect numbers are pseudoperfect (`H1`), `m` cannot be
pseudoperfect either, hence `m` is an odd weird number.

- `H1` (provable lemma): every positive multiple of a pseudoperfect number is pseudoperfect.
- `H2` (open): there exists a (not necessarily odd) weird number with abundancy index at least `4`.
-/

namespace OMA.R_Erdos470_erdos_470_parts_i_R3

open Finset

/-- Every positive multiple of a pseudoperfect number is pseudoperfect. -/
def H1 : Prop :=
  ∀ d n : ℕ, 0 < n → d ∣ n → d.Pseudoperfect → n.Pseudoperfect

/-- Existence of a (possibly even) weird number with abundancy index at least `4`. -/
def H2 : Prop :=
  ∃ n : ℕ, n.Weird ∧ (4 : ℚ) ≤ Erdos470.AbundancyIndex n

lemma sum_divisors_two_pow (k : ℕ) :
    (∑ d ∈ (2 ^ k).divisors, d) + 1 = 2 ^ (k + 1) := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

theorem main : H1 → H2 → type_of% @Erdos470.erdos_470.parts.i := by
  rintro hmult ⟨n, hn_weird, h4⟩
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have ha := hn_weird.1
    simp [Nat.Abundant] at ha
  have hn0 : n ≠ 0 := hn_pos.ne'
  have h4_nat : 4 * n ≤ ∑ d ∈ n.divisors, d := by
    unfold Erdos470.AbundancyIndex at h4
    have hnq : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn_pos
    have hq : (4 : ℚ) * (n : ℚ) ≤ ((∑ d ∈ n.divisors, d : ℕ) : ℚ) := by
      have := (le_div_iff₀ hnq).mp h4
      linarith
    exact_mod_cast hq
  let k := n.factorization 2
  let m := n / 2 ^ k
  have hpow_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : n = 2 ^ k * m := (Nat.mul_div_cancel' hpow_dvd).symm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, mul_zero] at hn_eq
    exact hn0 hn_eq
  have hm_ndvd2 : ¬ 2 ∣ m := by
    intro h2m
    have hpow1 : 2 ^ (k + 1) ∣ n := by
      obtain ⟨r, hr⟩ := h2m
      refine ⟨r, ?_⟩
      calc
        n = 2 ^ k * m := hn_eq
        _ = 2 ^ k * (2 * r) := by rw [hr]
        _ = 2 ^ (k + 1) * r := by ring
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hpow1
    dsimp only [k] at hle
    omega
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm_ndvd2 |>.pow_left k
  have hsig_mul :
      ∑ d ∈ n.divisors, d = (∑ d ∈ (2 ^ k).divisors, d) * (∑ d ∈ m.divisors, d) := by
    rw [hn_eq]
    exact Nat.Coprime.sum_divisors_mul hcop
  have hsig_2k : (∑ d ∈ (2 ^ k).divisors, d) < 2 ^ (k + 1) := by
    have h := sum_divisors_two_pow k
    omega
  have hsig_m_pos : 0 < ∑ d ∈ m.divisors, d := by
    have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm_pos.ne'
    have hle := Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) h1
    omega
  have hlt_prod :
      (∑ d ∈ (2 ^ k).divisors, d) * (∑ d ∈ m.divisors, d) <
        2 ^ (k + 1) * (∑ d ∈ m.divisors, d) :=
    Nat.mul_lt_mul_of_pos_right hsig_2k hsig_m_pos
  have h4n_eq : 4 * n = 2 ^ (k + 1) * (2 * m) := by
    rw [hn_eq]
    ring
  have hm_abundant_sum : 2 * m < ∑ d ∈ m.divisors, d := by
    have hlt2 : 2 ^ (k + 1) * (2 * m) < 2 ^ (k + 1) * (∑ d ∈ m.divisors, d) := by
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt2
  have hm_abundant : m.Abundant := by
    rw [Nat.abundant_iff_sum_divisors]
    exact hm_abundant_sum
  have hm_not_pp : ¬ m.Pseudoperfect := by
    intro hpp
    have hm_dvd_n : m ∣ n := ⟨2 ^ k, by rw [hn_eq, mul_comm]⟩
    exact hn_weird.2 (hmult m n hn_pos hm_dvd_n hpp)
  exact ⟨m, ⟨hm_abundant, hm_not_pp⟩, hm_odd⟩

end OMA.R_Erdos470_erdos_470_parts_i_R3
