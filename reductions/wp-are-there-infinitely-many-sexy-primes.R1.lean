import OMAStatements.S_wp_are_there_infinitely_many_sexy_primes

/-!
# Sexy primes via a divisor split of the von Mangoldt function

For a squarefree `m` one has `Λ(m) = - ∑_{d ∣ m} μ(d) log d`, and `Λ(m) ≠ 0` only when `m` is
prime. Weight each prime `n` by `log n` (keeping only `n` with `n + 6` squarefree) and split the
divisor sum at the level `D(N) = ⌊√N / (log N)^20⌋`:

* the small part collects the divisors `d ≤ D(N)` of `n + 6`,
* the large part collects the divisors `d > D(N)`.

Their sum is exactly `∑_{n ≤ N, n and n + 6 prime} log n · log (n + 6)`.

* `H1` (the level-one-half part): the small part is at least `2 N` for all large `N`.
  Interchanging the sums, the small part equals
  `- ∑_{d ≤ D(N)} μ(d) log d · ∑_{p ≤ N, p ≡ -6 mod d, p + 6 squarefree} log p`.
  The Bombieri–Vinogradov theorem (with the squarefree condition sieved out in the usual way)
  gives `(L + o(1)) N`, where `L = - ∑_d μ(d) log d · g(d)` and `g(d)` is the local density.
  By the prime number theorem the series converges, and numerically `L = 2.640…`, the
  Hardy–Littlewood constant `𝔖(6)`. Its partial sums are `2.509, 2.633, 2.641, 2.639, 2.640` at
  `d ≤ 10^3, …, 2·10^6`. So `H1` is expected to follow from known theorems; it is not formalised.
* `H2` (the parity-sensitive part): the large part is at least `- N` for all large `N`. Under the
  Hardy–Littlewood conjecture the large part is `o(N)`; at `N = 2·10^6` with `D = √N` it is about
  `0.10 N`. Writing a large divisor as `d = (n + 6)/e` with `e < √N (log N)^20` turns it into an
  average of `μ(e) ∑_{n ≡ -6 mod e} Λ(n) μ(n + 6) log((n + 6)/e)`, so `H2` is a Murty–Vatwani-type
  statement on the equidistribution of `μ(p + 6)` over primes in progressions just beyond level
  one half. It is open. If there were only finitely many sexy primes, the large part would equal
  minus the small part, about `- 2.64 N`, so `H2` is exactly the input that sieve methods
  (the parity barrier) cannot supply.

`main` proves `H1 → H2 →` the sexy-prime statement. The two parts add up to at least `N`, which
grows without bound, while only sexy pairs contribute to their sum; so there are infinitely
many sexy pairs.
-/

namespace OMA.R_wp_are_there_infinitely_many_sexy_primes_R1

open Filter Finset

/-- The small-divisor part is at least `2 N` for large `N` (level one half: Bombieri–Vinogradov
and the prime number theorem). -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, 2 * (N : ℝ) ≤
    ∑ n ∈ range (N + 1), (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) *
      (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊),
        (ArithmeticFunction.moebius d : ℝ) * Real.log d)

/-- The large-divisor part is at least `- N` for large `N` (the parity-sensitive part). -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, -(N : ℝ) ≤
    ∑ n ∈ range (N + 1), (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) *
      (-∑ d ∈ (n + 6).divisors.filter (fun d => ¬ d ≤ ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊),
        (ArithmeticFunction.moebius d : ℝ) * Real.log d)

lemma split (N c : ℕ) :
    (∑ n ∈ range (N + 1), (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) *
      (-∑ d ∈ (n + 6).divisors.filter (fun d => d ≤ c),
        (ArithmeticFunction.moebius d : ℝ) * Real.log d)) +
    (∑ n ∈ range (N + 1), (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) *
      (-∑ d ∈ (n + 6).divisors.filter (fun d => ¬ d ≤ c),
        (ArithmeticFunction.moebius d : ℝ) * Real.log d)) =
    ∑ n ∈ range (N + 1), (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) *
      ArithmeticFunction.vonMangoldt (n + 6) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_add, ← neg_add, sum_filter_add_sum_filter_not]
  congr 1
  have h := ArithmeticFunction.sum_moebius_mul_log_eq (n := n + 6)
  simp only [ArithmeticFunction.log_apply] at h
  rw [h, neg_neg]

lemma term_ne_zero {n : ℕ}
    (h : (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) *
      ArithmeticFunction.vonMangoldt (n + 6) ≠ 0) : n.Prime ∧ (n + 6).Prime := by
  by_cases hc : n.Prime ∧ Squarefree (n + 6)
  · refine ⟨hc.1, ?_⟩
    rw [if_pos hc] at h
    have hpp : IsPrimePow (n + 6) := by
      by_contra hn
      apply h
      rw [ArithmeticFunction.vonMangoldt_apply, if_neg hn, mul_zero]
    exact Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hc.2, hpp⟩
  · rw [if_neg hc, zero_mul] at h
    exact absurd rfl h

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_sexy_primes.main := by
  intro h1 h2
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨M, hM⟩ := hfin.bddAbove
  -- beyond `M` no summand contributes
  have hconst : ∀ N, M ≤ N →
      ∑ n ∈ range (N + 1), (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) *
        ArithmeticFunction.vonMangoldt (n + 6) =
      ∑ n ∈ range (M + 1), (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) *
        ArithmeticFunction.vonMangoldt (n + 6) := by
    intro N hN
    symm
    have hsub : range (M + 1) ⊆ range (N + 1) := fun x hx => by
      simp only [mem_range] at hx ⊢
      omega
    refine sum_subset hsub fun n hn hnM => ?_
    by_contra hne
    have hs := term_ne_zero hne
    have hle : n ≤ M := hM ⟨hs.1, hs.2⟩
    rw [mem_range] at hnM
    omega
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (h1.and h2)
  set T := ∑ n ∈ range (M + 1), (if n.Prime ∧ Squarefree (n + 6) then Real.log n else 0) *
    ArithmeticFunction.vonMangoldt (n + 6) with hT
  set N := max (max N0 M) (⌈T⌉₊ + 1) with hN
  have hN0le : N0 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMle : M ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hTle : ⌈T⌉₊ + 1 ≤ N := le_max_right _ _
  obtain ⟨hs, hl⟩ := hN0 N hN0le
  have hsum : (N : ℝ) ≤ T := by
    have := split N ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊
    rw [hconst N hMle] at this
    linarith
  have hT1 : T < (N : ℝ) := by
    have h3 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
    have h4 : ((⌈T⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hTle
    push_cast at h4
    linarith
  linarith

end OMA.R_wp_are_there_infinitely_many_sexy_primes_R1
