import FormalConjectures.OEIS.«182126»

-- Reduction OeisA182126.conjecture3.R2 of Product of two consecutive primes modulo the next prime — conjecture3
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Short-interval Chebyshev reduction for OEIS A182126 conjecture 3

For `n = k + 1 ≥ 1`, let `p = p_k`, `q = p_(k+1)`, `r = p_(k+2)` (0-indexed primes), so
`a(n) = (p * q) % r`. Writing `g_1 = q - p` and `g_2 = r - q`, we have
`p * q ≡ (g_1 + g_2) * g_2 (mod r)`. Whenever both gaps satisfy `g_1 ≤ ⌊√(p / 2)⌋` and
`g_2 ≤ ⌊√(q / 2)⌋`, we get `2 * g_1 ^ 2 < r` and `2 * g_2 ^ 2 < r`, hence
`g_2 * (g_1 + g_2) < r`, so `a(n) = (r - p) * (r - q)` is a product of two even integers `≥ 2`
and therefore composite.

Whereas `OeisA182126.conjecture3.R1` stops at the two-gap product inequality
`(p_(k+2) - p_k) * (p_(k+2) - p_(k+1)) < p_(k+2)`, this reduction reduces the conjecture all the
way to a single-interval analytic number theory statement on the Chebyshev sum
`ψ(x + h) - ψ(x) = ∑_{x < k ≤ x + h} Λ(k)` at scale `h = ⌊√(x / 2)⌋`:

* `H1` (open analytic core): for all `x ≥ 10000`,
  `∑_{k ∈ Ioc x (x + ⌊√(x / 2)⌋)} Λ(k) > log(2x) * (1 + log(log(2x)))`.
  This is a weak explicit form of the Prime Number Theorem in short intervals of length `√(x / 2)`
  (asymptotically the left-hand side is `~ √(x / 2)` while the right-hand side is
  `O(log x * log log x)`; compare Cramér 1936, Granville 1995, Baker-Harman-Pintz 2001).
* `H2` (known, elementary): for all `x ≥ 10000`, the contribution of higher prime powers
  (`p ^ m`, `m ≥ 2`) to `∑_{k ∈ Ioc x (x + ⌊√(x / 2)⌋)} Λ(k)` is at most
  `log(2x) * (1 + log(log(2x)))` (at most one `m`-th power can lie in `(x, x + ⌊√(x / 2)⌋]`
  for each `2 ≤ m ≤ ⌊log_2(2x)⌋`).
* `H3` (known, finite computation): for `0 < n` with `prime n < 10000` (1229 terms, primes up to
  10009), the only prime values of `a(n)` are `2, 7, 11, 13, 29`.
-/

namespace OMA.R_OeisA182126_conjecture3_R2

/-- Open analytic core: short-interval Chebyshev lower bound on `(x, x + ⌊√(x / 2)⌋]` for
`x ≥ 10000`. -/
def H1 : Prop :=
  ∀ x : ℕ, 10000 ≤ x →
    Real.log (2 * (x : ℝ)) * (1 + Real.log (Real.log (2 * (x : ℝ)))) <
      ∑ k ∈ Finset.Ioc x (x + Nat.sqrt (x / 2)), (ArithmeticFunction.vonMangoldt k : ℝ)

/-- Known elementary bound: higher prime powers in `(x, x + ⌊√(x / 2)⌋]` contribute at most
`log(2x) * (1 + log(log(2x)))` for `x ≥ 10000`. -/
def H2 : Prop :=
  ∀ x : ℕ, 10000 ≤ x →
    ∑ k ∈ (Finset.Ioc x (x + Nat.sqrt (x / 2))).filter (fun k => ¬ k.Prime),
        (ArithmeticFunction.vonMangoldt k : ℝ) ≤
      Real.log (2 * (x : ℝ)) * (1 + Real.log (Real.log (2 * (x : ℝ))))

/-- Known finite check: among all `n > 0` with `prime n < 10000`, the only prime values of
`a(n)` are `2, 7, 11, 13, 29`. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → OeisA182126.prime n < 10000 → (OeisA182126.a n).Prime →
    OeisA182126.a n ∈ ([2, 7, 11, 13, 29] : List ℕ)

/-- Any prime strictly larger than `p_k` is at least `p_(k+1)`. -/
lemma nth_succ_le_of_prime (k q : ℕ) (hq : q.Prime) (hlt : Nat.nth Nat.Prime k < q) :
    Nat.nth Nat.Prime (k + 1) ≤ q := by
  have hinf := Nat.infinite_setOfPred_prime
  have hc : Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1 := by
    rw [Nat.count_succ, Nat.count_nth_of_infinite hinf, if_pos (Nat.prime_nth_prime k)]
  have hle : k + 1 ≤ Nat.count Nat.Prime q := hc ▸ Nat.count_monotone _ hlt
  calc Nat.nth Nat.Prime (k + 1)
      ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) := Nat.nth_monotone hinf hle
    _ = q := Nat.nth_count hq

/-- Combining `H1` and `H2` produces a prime in `(x, x + ⌊√(x / 2)⌋]` for every `x ≥ 10000`. -/
lemma exists_prime_in_short_interval (h1 : H1) (h2 : H2) (x : ℕ) (hx : 10000 ≤ x) :
    ∃ p ∈ Finset.Ioc x (x + Nat.sqrt (x / 2)), p.Prime := by
  have hlt :
      ∑ k ∈ (Finset.Ioc x (x + Nat.sqrt (x / 2))).filter (fun k => ¬ k.Prime),
          (ArithmeticFunction.vonMangoldt k : ℝ) <
        ∑ k ∈ Finset.Ioc x (x + Nat.sqrt (x / 2)), (ArithmeticFunction.vonMangoldt k : ℝ) :=
    lt_of_le_of_lt (h2 x hx) (h1 x hx)
  by_contra hno
  push Not at hno
  have hfilt :
      (Finset.Ioc x (x + Nat.sqrt (x / 2))).filter (fun k => ¬ k.Prime) =
        Finset.Ioc x (x + Nat.sqrt (x / 2)) :=
    Finset.filter_eq_self.mpr hno
  rw [hfilt] at hlt
  exact lt_irrefl _ hlt

/-- If two consecutive prime gaps satisfy `2 * g1 ^ 2 < r` and `2 * g2 ^ 2 < r`, then
`g2 * (g1 + g2) < r`. -/
lemma gap_prod_lt_of_sq_bounds {g1 g2 r : ℕ} (h1 : 2 * g1 ^ 2 < r) (h2 : 2 * g2 ^ 2 < r) :
    g2 * (g1 + g2) < r := by
  have hcross : 2 * g1 * g2 < r := by
    by_contra hge
    have hr : r ≤ 2 * g1 * g2 := Nat.le_of_not_gt hge
    have hsq1 : r * r ≤ (2 * g1 * g2) * (2 * g1 * g2) := Nat.mul_le_mul hr hr
    have hsq2 : (2 * g1 * g2) * (2 * g1 * g2) = (2 * g1 ^ 2) * (2 * g2 ^ 2) := by ring
    have hsq3 : (2 * g1 ^ 2) * (2 * g2 ^ 2) < r * r := Nat.mul_lt_mul'' h1 h2
    omega
  have h2sum : 2 * (g2 * (g1 + g2)) = 2 * g1 * g2 + 2 * g2 ^ 2 := by ring
  omega

theorem main : H1 → H2 → H3 → type_of% @OeisA182126.conjecture3 := by
  intro h1 h2 h3 n hn
  constructor
  · intro hp
    by_cases hsmall : OeisA182126.prime n < 10000
    · exact h3 n hn hsmall hp
    · exfalso
      have hlarge : 10000 ≤ OeisA182126.prime n := Nat.le_of_not_lt hsmall
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have ha : OeisA182126.a (k + 1) =
          (Nat.nth Nat.Prime k * Nat.nth Nat.Prime (k + 1)) % Nat.nth Nat.Prime (k + 2) := by
        unfold OeisA182126.a OeisA182126.prime
        simp
      have hp_eq : OeisA182126.prime (k + 1) = Nat.nth Nat.Prime k := rfl
      rw [hp_eq] at hlarge
      rw [ha] at hp
      have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      have hpq : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) := hmono (by omega)
      have hqr : Nat.nth Nat.Prime (k + 1) < Nat.nth Nat.Prime (k + 2) := hmono (by omega)
      have hqlarge : 10000 ≤ Nat.nth Nat.Prime (k + 1) := le_trans hlarge hpq.le
      obtain ⟨m1, hm1_mem, hm1_prime⟩ :=
        exists_prime_in_short_interval h1 h2 (Nat.nth Nat.Prime k) hlarge
      obtain ⟨m2, hm2_mem, hm2_prime⟩ :=
        exists_prime_in_short_interval h1 h2 (Nat.nth Nat.Prime (k + 1)) hqlarge
      rw [Finset.mem_Ioc] at hm1_mem hm2_mem
      have hq_le : Nat.nth Nat.Prime (k + 1) ≤ m1 := nth_succ_le_of_prime k m1 hm1_prime hm1_mem.1
      have hr_le : Nat.nth Nat.Prime (k + 2) ≤ m2 :=
        nth_succ_le_of_prime (k + 1) m2 hm2_prime hm2_mem.1
      have hqo : Odd (Nat.nth Nat.Prime (k + 1)) :=
        (Nat.prime_nth_prime (k + 1)).odd_of_ne_two (by omega)
      have hro : Odd (Nat.nth Nat.Prime (k + 2)) :=
        (Nat.prime_nth_prime (k + 2)).odd_of_ne_two (by omega)
      set p := Nat.nth Nat.Prime k
      set q := Nat.nth Nat.Prime (k + 1)
      set r := Nat.nth Nat.Prime (k + 2)
      have hg1_le : q - p ≤ Nat.sqrt (p / 2) := by omega
      have hg2_le : r - q ≤ Nat.sqrt (q / 2) := by omega
      have hsq1 : (q - p) ^ 2 ≤ p / 2 :=
        (Nat.pow_le_pow_left hg1_le 2).trans (Nat.sqrt_le' (p / 2))
      have hsq2 : (r - q) ^ 2 ≤ q / 2 :=
        (Nat.pow_le_pow_left hg2_le 2).trans (Nat.sqrt_le' (q / 2))
      have h2g1 : 2 * (q - p) ^ 2 < r := by omega
      have h2g2 : 2 * (r - q) ^ 2 < r := by omega
      have hlt_raw : (r - q) * ((q - p) + (r - q)) < r := gap_prod_lt_of_sq_bounds h2g1 h2g2
      have hsum_gap : (q - p) + (r - q) = r - p := by omega
      rw [hsum_gap, mul_comm] at hlt_raw
      have hpr : p ≤ r := by omega
      have hqr' : q ≤ r := by omega
      have hid : p * q + r * ((r - p) + (r - q)) = (r - p) * (r - q) + r * r := by
        zify [hpr, hqr']
        ring
      have hmod : (p * q) % r = (r - p) * (r - q) := by
        rw [← Nat.add_mul_mod_self_left (p * q) r ((r - p) + (r - q)), hid,
          Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt hlt_raw
      rw [hmod] at hp
      obtain ⟨j, hj⟩ := hqo
      obtain ⟨i, hi⟩ := hro
      exact Nat.not_prime_mul (by omega) (by omega) hp
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h <;> rw [h] <;> norm_num

end OMA.R_OeisA182126_conjecture3_R2
