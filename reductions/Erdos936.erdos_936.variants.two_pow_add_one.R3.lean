import FormalConjectures.ErdosProblems.«936»

-- Reduction Erdos936.erdos_936.variants.two_pow_add_one.R3 of Erdős Problem 936 — two pow add one
-- Credit: @tox5tox5

/-!
# `2^n + 1` is powerful only finitely often, from the abc conjecture

Apply abc to the coprime triple `(1, 2^n, c)` with `c = 2^n + 1`, `n ≥ 1`. As `c` is odd,
`rad (2^n · c) = 2 · rad c`. If `c` is powerful then `rad c ^ 2 ∣ c`, so `rad c ≤ √c` and the radical
of the triple is at most `2 √c`. abc at `ε = 1/2` gives `c < K (2 √c)^(3/2) = 2^(3/2) K c^(3/4)`, so
`c < 64 K^4`: only finitely many `n` remain.

* `H1` (the hard part): the abc conjecture in its constant form. This is the statement of
  `ABC.abc.variants.lt_constant_mul`, with the radical written out as the product of the prime
  factors.
* `H2` (elementary): the radical of a powerful number squared divides it (word for word the step
  `Erdos936.erdos_936.variants.factorial_add_one.R1.H1`).

Remarks.
* `R1` of this problem shows the target is equivalent to "for large `n`, `2^n + 1` has a
  non-Wieferich prime factor not dividing `n`". Silverman (1988) proved infinitely many
  non-Wieferich primes under abc; this reduction gives the stronger statement for `2^n + 1`
  under abc directly.
* So every step of this tree except the abc step is elementary.
-/

open Filter

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3

/-- The abc conjecture, constant form (the statement of `ABC.abc.variants.lt_constant_mul`, with
the radical written out). -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

/-- The square of the radical of a powerful number divides it. -/
def H2 : Prop :=
  ∀ c : ℕ, 0 < c → c.Powerful → (∏ p ∈ c.primeFactors, p) ^ 2 ∣ c

lemma pairwise_of_sum (A B : ℕ) (hAB : A.Coprime B) :
    ({A, B, A + B} : Set ℕ).Pairwise Nat.Coprime := by
  have h1 : A.Coprime (A + B) := Nat.coprime_self_add_right.mpr hAB
  have h2 : B.Coprime (A + B) := Nat.coprime_add_self_right.mpr hAB.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption
    | exact Nat.Coprime.symm (by assumption)

lemma rad_one_two_pow_mul {n c : ℕ} (hn : n ≠ 0) (hc0 : c ≠ 0) (hc : Odd c) :
    ∏ p ∈ (1 * 2 ^ n * c).primeFactors, p = 2 * ∏ p ∈ c.primeFactors, p := by
  have h2 : 2 ∉ c.primeFactors := fun h =>
    (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))
  rw [one_mul, Nat.primeFactors_mul (pow_ne_zero _ two_ne_zero) hc0,
    Nat.primeFactors_pow _ hn, Nat.Prime.primeFactors Nat.prime_two, ← Finset.insert_eq,
    Finset.prod_insert h2]

theorem main : H1 → H2 → type_of% @Erdos936.erdos_936.variants.two_pow_add_one := by
  intro habc hrad
  obtain ⟨K, hK⟩ := habc (1 / 2) (by norm_num)
  change ∀ᶠ n : ℕ in atTop, ¬ (2 ^ n + 1).Powerful
  filter_upwards [eventually_ge_atTop (⌈64 * K ^ 4⌉₊ + 1)] with n hn hpow
  have hn0 : n ≠ 0 := by omega
  have hnlt : n < 2 ^ n := Nat.lt_two_pow_self
  set c : ℕ := 2 ^ n + 1 with hc
  have hc0 : 0 < c := by omega
  have hodd : Odd c := by
    rw [hc]; exact Even.add_one ((Nat.even_pow' hn0).mpr even_two)
  set R : ℕ := ∏ p ∈ c.primeFactors, p with hR
  have hR2 : R ^ 2 ≤ c := Nat.le_of_dvd hc0 (hrad c hc0 hpow)
  have hcop : ({1, 2 ^ n, c} : Set ℕ).Pairwise Nat.Coprime := by
    have := pairwise_of_sum 1 (2 ^ n) (Nat.coprime_one_left _)
    rwa [Nat.add_comm 1 (2 ^ n)] at this
  have hCK := hK 1 (2 ^ n) c one_pos (by positivity) hc0 hcop (by omega)
  rw [rad_one_two_pow_mul hn0 hc0.ne' hodd] at hCK
  set r : ℝ := ((2 * R : ℕ) : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc0
  have hr4 : (r ^ (1 + 1 / 2 : ℝ)) ^ 4 = r ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0, ← Real.rpow_natCast]
    norm_num
  have hr2 : r ^ 2 ≤ 4 * (c : ℝ) := by
    have hR2' : (R : ℝ) ^ 2 ≤ c := by exact_mod_cast hR2
    rw [hr]; push_cast; nlinarith
  have hc4 : (c : ℝ) ^ 4 < K ^ 4 * r ^ 6 := by
    have := pow_lt_pow_left₀ hCK hcR.le (by norm_num : (4 : ℕ) ≠ 0)
    rwa [mul_pow, hr4] at this
  have hr6 : r ^ 6 ≤ 64 * (c : ℝ) ^ 3 := by
    calc r ^ 6 = (r ^ 2) ^ 3 := by ring
      _ ≤ (4 * (c : ℝ)) ^ 3 := by gcongr
      _ = 64 * c ^ 3 := by ring
  have hK4 : 0 ≤ K ^ 4 := by positivity
  have hc3 : (0 : ℝ) < c ^ 3 := by positivity
  have hlt : (c : ℝ) < 64 * K ^ 4 := by
    by_contra hge
    push Not at hge
    have h1 : 64 * K ^ 4 * (c : ℝ) ^ 3 ≤ c * c ^ 3 := mul_le_mul_of_nonneg_right hge hc3.le
    have h2 : K ^ 4 * r ^ 6 ≤ K ^ 4 * (64 * (c : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hr6 hK4
    have e : (c : ℝ) ^ 4 = c * c ^ 3 := by ring
    linarith
  have hnc : (n : ℝ) < c := by exact_mod_cast (by omega : n < c)
  have hceil : 64 * K ^ 4 ≤ (⌈64 * K ^ 4⌉₊ : ℝ) := Nat.le_ceil _
  have hn' : (⌈64 * K ^ 4⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
  linarith

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3
