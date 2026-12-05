import OMAStatements.S_oeis_a290844
import Mathlib

-- Reduction oeis-a290844.R2 of oeis-a290844
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The Erdős–Moser equation: Moser's congruence conditions

The target says that `1^k + 2^k + ... + n^k = (n + 1)^k` with `n, k ≥ 1` holds only for
`(n, k) = (2, 1)`.

`H1` is the classical power-sum congruence, stated unconditionally (it is a lemma about all power
sums, not about the equation, and it is easy to test numerically): for a prime `p ∣ N` and
`k ≥ 1`, `∑_{i=1}^{N} i^k ≡ -(N/p)` modulo `p` if `(p - 1) ∣ k`, and `≡ 0` otherwise. (The range
consists of `N/p` complete residue systems, and `∑_{x ∈ 𝔽_p} x^k = -[(p - 1) ∣ k]`.)

Proved here from `H1`, for a solution `(n, k)`:
* odd `k`, including `k = 1`: at an odd prime `p ∣ n` the congruence would need `(p - 1) ∣ k`,
  which is impossible, so `n` is a power of `2`; at `p = 2` it makes `n / 2` odd, so `n = 2`,
  and `1 + 2^k = 3^k` forces `k = 1`;
* even `k`: `n ≥ 3`, and Moser's conditions (L. Moser, 1953), each read off from `H1` applied to
  a suitable range modulo one prime:
  - `p ∣ n` (range `1..n`, the sum is `(n + 1)^k ≡ 1`): `(p - 1) ∣ k` and `p ∣ n/p + 1`;
    hence `n` is squarefree and `n ∣ 1 + ∑_{p ∣ n} n/p`, i.e. `∑_{p ∣ n} 1/p + 1/n` is an
    integer (`n` is a primary pseudoperfect number);
  - `p ∣ n + 1` (range `1..n+1`, the sum is `2 (n + 1)^k ≡ 0`): if `(p - 1) ∣ k` then
    `p ∣ (n + 1)/p`;
  - odd `p ∣ n + 2` (range `1..n+2`, the sum is `2 (n + 1)^k + (n + 2)^k ≡ 2`): `(p - 1) ∣ k`
    and `p ∣ (n + 2)/p + 2`;
  - `p ∣ 2n + 1` (range `1..2n+1`; `i` and `2n + 1 - i` have equal `k`-th powers, so the sum is
    `≡ 2 (n + 1)^k ≡ 2 · 2^(-k)`): `(p - 1) ∣ k` and `p ∣ (2n + 1)/p + 2`;
  - `p ∣ 2n + 3` (range `1..2n+3`, pairing `i` with `2n + 3 - i`, the sum is `≡ 4 · 2^(-k)`):
    `(p - 1) ∣ k` and `p ∣ (2n + 3)/p + 4`.

`H2` is what remains, with no reference to `H1`: the even-exponent equation has no solution with
`n ≥ 3` meeting all of these conditions. It is the Erdős–Moser conjecture restricted to the `n`
that pass Moser's congruences, and it is open. Moser deduced from the same congruences that a
solution would need `n > 10^(10^6)`. The known primary pseudoperfect numbers `n ≥ 3`, namely
`6, 42, 1806, 47058, 2214502422, 52495396602, 8490421583559688410706771261086`, each fail the
condition at `n + 2` or at `2n + 1` (checked with PARI/GP); an exhaustive scan of `n < 2·10^6`
found only `6, 42, 1806, 47058` passing the condition at `n`, and only `6` also passing the one
at `n + 2`.
-/

namespace OMA.R_oeis_a290844_R2

open Finset

/-- Power sums modulo a prime: for a prime `p` dividing `N` and `k ≥ 1`,
`1^k + ... + N^k ≡ -(N/p)` modulo `p` when `(p - 1) ∣ k`, and `≡ 0` otherwise. -/
def H1 : Prop := ∀ p N k : ℕ, p.Prime → p ∣ N → 1 ≤ k →
    ((∑ i ∈ Finset.Icc 1 N, i ^ k : ℕ) : ZMod p) =
      if (p - 1) ∣ k then -((N / p : ℕ) : ZMod p) else 0

/-- The open core: no solution of `1^k + ... + n^k = (n + 1)^k` with `k ≥ 2` even and `n ≥ 3`
satisfies Moser's conditions at the primes dividing `n`, `n + 1`, `n + 2`, `2n + 1`, `2n + 3`. -/
def H2 : Prop := ∀ n k : ℕ, 3 ≤ n → 2 ≤ k → Even k → Squarefree n →
    n ∣ 1 + ∑ p ∈ n.primeFactors, n / p →
    (∀ p ∈ n.primeFactors, (p - 1) ∣ k) →
    (∀ p ∈ (n + 1).primeFactors, (p - 1) ∣ k → p ∣ (n + 1) / p) →
    (∀ p ∈ (n + 2).primeFactors, p ≠ 2 → (p - 1) ∣ k ∧ p ∣ (n + 2) / p + 2) →
    (∀ p ∈ (2 * n + 1).primeFactors, (p - 1) ∣ k ∧ p ∣ (2 * n + 1) / p + 2) →
    (∀ p ∈ (2 * n + 3).primeFactors, (p - 1) ∣ k ∧ p ∣ (2 * n + 3) / p + 4) →
    ∑ i ∈ Finset.Icc 1 n, i ^ k ≠ (n + 1) ^ k

-- Helper theorems: `1 + 2^k < 3^k`, the five local conditions, then `main`.

theorem one_add_two_pow_lt (k : ℕ) (hk : 2 ≤ k) : 1 + 2 ^ k < 3 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k <;> simp_all
    · have := ih h
      rw [pow_succ, pow_succ]
      omega

/-- Moser's condition at a prime dividing `n`, from the power-sum congruence. -/
theorem local_n (h1 : H1) {n k p : ℕ} (hk : 1 ≤ k)
    (heq : ∑ i ∈ Finset.Icc 1 n, i ^ k = (n + 1) ^ k) (hp : p.Prime) (hpn : p ∣ n) :
    (p - 1) ∣ k ∧ p ∣ n / p + 1 := by
  have := Fact.mk hp
  have hc := h1 p n k hp hpn hk
  rw [heq] at hc
  have hn0 : ((n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
  have hl : (((n + 1) ^ k : ℕ) : ZMod p) = 1 := by
    push_cast; rw [hn0]; simp
  rw [hl] at hc
  by_cases hd : (p - 1) ∣ k
  · rw [if_pos hd] at hc
    refine ⟨hd, (ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
    push_cast
    rw [hc]
    ring_nf
  · rw [if_neg hd] at hc
    exact absurd hc one_ne_zero

/-- Moser's condition at an odd prime dividing `n + 2`, for even `k`. -/
theorem local_n2 (h1 : H1) {n k p : ℕ} (hk : 1 ≤ k) (hke : Even k)
    (heq : ∑ i ∈ Finset.Icc 1 n, i ^ k = (n + 1) ^ k) (hp : p.Prime) (hpn : p ∣ n + 2)
    (hp2 : p ≠ 2) : (p - 1) ∣ k ∧ p ∣ (n + 2) / p + 2 := by
  have := Fact.mk hp
  have hc := h1 p (n + 2) k hp hpn hk
  have hsplit : ∑ i ∈ Finset.Icc 1 (n + 2), i ^ k =
      ∑ i ∈ Finset.Icc 1 n, i ^ k + (n + 1) ^ k + (n + 2) ^ k := by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  rw [hsplit, heq] at hc
  have hn0 : ((n + 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpn
  have hn1 : ((n + 1 : ℕ) : ZMod p) = -1 := by
    have : ((n + 1 : ℕ) : ZMod p) = ((n + 2 : ℕ) : ZMod p) - 1 := by push_cast; ring
    rw [this, hn0]; ring
  have hl : (((n + 1) ^ k + (n + 1) ^ k + (n + 2) ^ k : ℕ) : ZMod p) = 2 := by
    have e : (((n + 1) ^ k + (n + 1) ^ k + (n + 2) ^ k : ℕ) : ZMod p) =
        ((n + 1 : ℕ) : ZMod p) ^ k + ((n + 1 : ℕ) : ZMod p) ^ k + ((n + 2 : ℕ) : ZMod p) ^ k := by
      push_cast; ring
    rw [e, hn1, hn0, hke.neg_one_pow, zero_pow (by omega)]; ring
  rw [hl] at hc
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := by
      have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
      exact this
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    exact hp2 this
  by_cases hd : (p - 1) ∣ k
  · rw [if_pos hd] at hc
    refine ⟨hd, (ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
    push_cast
    rw [hc]
    ring_nf
  · rw [if_neg hd] at hc
    exact absurd hc h2ne


/-- `(a : ZMod p) ≠ 0` for `0 < a < p`. -/
theorem cast_ne_zero_of_lt {p a : ℕ} (ha : 0 < a) (hap : a < p) : ((a : ℕ) : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff a p).mp h
  exact absurd (Nat.le_of_dvd ha this) (by omega)

/-- Reading off Moser's condition from the power-sum congruence once the sum is `a ≠ 0` mod `p`. -/
theorem conclude {p N k a : ℕ} (ha : ((a : ℕ) : ZMod p) ≠ 0)
    (hc : ((a : ℕ) : ZMod p) = if (p - 1) ∣ k then -((N / p : ℕ) : ZMod p) else 0) :
    (p - 1) ∣ k ∧ p ∣ N / p + a := by
  by_cases hd : (p - 1) ∣ k
  · rw [if_pos hd] at hc
    refine ⟨hd, (ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
    push_cast
    rw [hc]
    ring
  · rw [if_neg hd] at hc
    exact absurd hc ha

/-- For even `k`, the terms `i` and `2M + 1 - i` of a power sum agree modulo any `p ∣ 2M + 1`. -/
theorem reflect_sum {p M k : ℕ} (hke : Even k) (h0 : ((2 * M + 1 : ℕ) : ZMod p) = 0) :
    ∑ i ∈ Finset.Icc 1 (2 * M), ((i : ℕ) : ZMod p) ^ k =
      2 * ∑ i ∈ Finset.Icc 1 M, ((i : ℕ) : ZMod p) ^ k := by
  have e1 : Finset.Icc 1 (2 * M) = Finset.Ioc 0 (2 * M) := rfl
  have e2 : Finset.Icc 1 M = Finset.Ioc 0 M := rfl
  rw [e1, e2, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le M) (by omega : M ≤ 2 * M)]
  suffices hr : ∑ i ∈ Finset.Ioc M (2 * M), ((i : ℕ) : ZMod p) ^ k =
      ∑ i ∈ Finset.Ioc 0 M, ((i : ℕ) : ZMod p) ^ k by
    rw [hr]; ring
  apply Finset.sum_nbij' (fun i : ℕ => 2 * M + 1 - i) (fun i : ℕ => 2 * M + 1 - i)
  · intro a ha
    simp only [Finset.mem_Ioc] at ha ⊢
    omega
  · intro a ha
    simp only [Finset.mem_Ioc] at ha ⊢
    omega
  · intro a ha
    simp only [Finset.mem_Ioc] at ha
    omega
  · intro a ha
    simp only [Finset.mem_Ioc] at ha
    omega
  · intro a ha
    simp only [Finset.mem_Ioc] at ha
    have hle : a ≤ 2 * M + 1 := by omega
    rw [Nat.cast_sub hle, h0, zero_sub, hke.neg_pow]

/-- Moser's condition at a prime dividing `n + 1`. -/
theorem local_n1 (h1 : H1) {n k p : ℕ} (hk : 1 ≤ k)
    (heq : ∑ i ∈ Finset.Icc 1 n, i ^ k = (n + 1) ^ k) (hp : p.Prime) (hpn : p ∣ n + 1)
    (hd : (p - 1) ∣ k) : p ∣ (n + 1) / p := by
  have hc := h1 p (n + 1) k hp hpn hk
  rw [Finset.sum_Icc_succ_top (by omega), heq, if_pos hd] at hc
  have hn0 : ((n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpn
  have hl : (((n + 1) ^ k + (n + 1) ^ k : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [show ((n : ZMod p) + 1) = ((n + 1 : ℕ) : ZMod p) by push_cast; ring, hn0,
      zero_pow (by omega)]
    ring
  rw [hl] at hc
  refine (ZMod.natCast_eq_zero_iff _ p).mp ?_
  have := congrArg Neg.neg hc
  simpa using this.symm

/-- Moser's condition at a prime dividing `2 n + 1`, for even `k`. -/
theorem local_2n1 (h1 : H1) {n k p : ℕ} (hk : 1 ≤ k) (hke : Even k)
    (heq : ∑ i ∈ Finset.Icc 1 n, i ^ k = (n + 1) ^ k) (hp : p.Prime) (hpn : p ∣ 2 * n + 1) :
    (p - 1) ∣ k ∧ p ∣ (2 * n + 1) / p + 2 := by
  have hfact := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hc := h1 p (2 * n + 1) k hp hpn hk
  have h0 : ((2 * n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpn
  set u : ZMod p := ((n + 1 : ℕ) : ZMod p) ^ k with hu
  have hS : ((∑ i ∈ Finset.Icc 1 (2 * n + 1), i ^ k : ℕ) : ZMod p) = 2 * u := by
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have r := reflect_sum (p := p) (M := n) (k := k) hke h0
    push_cast at r h0
    rw [r, h0, zero_pow (by omega), add_zero]
    have hsum : ∑ i ∈ Finset.Icc 1 n, ((i : ℕ) : ZMod p) ^ k = u := by
      rw [hu]
      have := congrArg (fun x : ℕ => (x : ZMod p)) heq
      push_cast at this ⊢
      exact this
    rw [hsum]
  have hu1 : (2 : ZMod p) ^ k * u = 1 := by
    rw [hu, ← mul_pow]
    have : (2 : ZMod p) * ((n + 1 : ℕ) : ZMod p) = 1 := by
      have e : (2 : ZMod p) * ((n + 1 : ℕ) : ZMod p) = ((2 * n + 1 : ℕ) : ZMod p) + 1 := by
        push_cast; ring
      rw [e, h0]; ring
    rw [this, one_pow]
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := cast_ne_zero_of_lt (p := p) (a := 2) (by norm_num) (by omega)
    exact_mod_cast this
  by_cases hd : (p - 1) ∣ k
  · have h2k : (2 : ZMod p) ^ k = 1 := by
      obtain ⟨c, hc'⟩ := hd
      rw [hc', pow_mul, ZMod.pow_card_sub_one_eq_one h2, one_pow]
    have hu' : u = 1 := by rw [h2k, one_mul] at hu1; exact hu1
    rw [hS, hu', mul_one] at hc
    exact conclude (a := 2) (by exact_mod_cast h2) (by exact_mod_cast hc)
  · rw [hS, if_neg hd] at hc
    exfalso
    rcases mul_eq_zero.mp hc with h | h
    · exact h2 h
    · rw [h, mul_zero] at hu1
      exact zero_ne_one hu1

/-- Moser's condition at a prime dividing `2 n + 3`, for even `k`. -/
theorem local_2n3 (h1 : H1) {n k p : ℕ} (hk : 1 ≤ k) (hke : Even k)
    (heq : ∑ i ∈ Finset.Icc 1 n, i ^ k = (n + 1) ^ k) (hp : p.Prime) (hpn : p ∣ 2 * n + 3) :
    (p - 1) ∣ k ∧ p ∣ (2 * n + 3) / p + 4 := by
  have hfact := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hc := h1 p (2 * n + 3) k hp hpn hk
  have h0 : ((2 * (n + 1) + 1 : ℕ) : ZMod p) = 0 := by
    rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
    exact (ZMod.natCast_eq_zero_iff _ p).mpr hpn
  set u : ZMod p := ((n + 1 : ℕ) : ZMod p) ^ k with hu
  have hS : ((∑ i ∈ Finset.Icc 1 (2 * n + 3), i ^ k : ℕ) : ZMod p) = 4 * u := by
    rw [show 2 * n + 3 = 2 * (n + 1) + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have r := reflect_sum (p := p) (M := n + 1) (k := k) hke h0
    push_cast at r h0
    rw [r, h0, zero_pow (by omega), add_zero, Finset.sum_Icc_succ_top (by omega)]
    have hsum : ∑ i ∈ Finset.Icc 1 n, ((i : ℕ) : ZMod p) ^ k = u := by
      rw [hu]
      have := congrArg (fun x : ℕ => (x : ZMod p)) heq
      push_cast at this ⊢
      exact this
    rw [hsum, hu]
    push_cast
    ring
  have hu1 : (2 : ZMod p) ^ k * u = 1 := by
    rw [hu, ← mul_pow]
    have : (2 : ZMod p) * ((n + 1 : ℕ) : ZMod p) = -1 := by
      have e : (2 : ZMod p) * ((n + 1 : ℕ) : ZMod p) = ((2 * (n + 1) + 1 : ℕ) : ZMod p) - 1 := by
        push_cast; ring
      rw [e, h0]; ring
    rw [this, hke.neg_one_pow]
  have h2 : (2 : ZMod p) ≠ 0 := by
    have := cast_ne_zero_of_lt (p := p) (a := 2) (by norm_num) (by omega)
    exact_mod_cast this
  have h4 : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  by_cases hd : (p - 1) ∣ k
  · have h2k : (2 : ZMod p) ^ k = 1 := by
      obtain ⟨c, hc'⟩ := hd
      rw [hc', pow_mul, ZMod.pow_card_sub_one_eq_one h2, one_pow]
    have hu' : u = 1 := by rw [h2k, one_mul] at hu1; exact hu1
    rw [hS, hu', mul_one] at hc
    exact conclude (a := 4) (by exact_mod_cast h4) (by exact_mod_cast hc)
  · rw [hS, if_neg hd] at hc
    exfalso
    rcases mul_eq_zero.mp hc with h | h
    · exact h4 h
    · rw [h, mul_zero] at hu1
      exact zero_ne_one hu1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290844.main := by
  intro h1 h2 n k hn hk heq
  have loc := fun p (hp : p.Prime) (hpn : p ∣ n) => local_n h1 hk heq hp hpn
  -- n = 1 is impossible
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at heq
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  -- n = 2 forces k = 1
  have hn2 : n = 2 → k = 1 := by
    rintro rfl
    by_contra hk1
    have h3 : 1 + 2 ^ k = 3 ^ k := by
      have : ∑ i ∈ Finset.Icc 1 2, i ^ k = 1 + 2 ^ k := by
        rw [show Finset.Icc 1 2 = {1, 2} by rfl]; simp
      rw [← this, heq]
    have := one_add_two_pow_lt k (by omega)
    omega
  rcases Nat.even_or_odd k with hke | hko
  · -- even exponent
    exfalso
    have hk2 : 2 ≤ k := by obtain ⟨r, hr⟩ := hke; omega
    have hn3 : 3 ≤ n := by
      rcases Nat.lt_or_ge n 3 with h | h
      · interval_cases n
        · exact absurd rfl hn1
        · have := hn2 rfl; omega
      · exact h
    have hsq : Squarefree n := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hpn : p ∣ n := Dvd.dvd.trans (Dvd.intro p rfl) hpp
      have h1' := (loc p hp hpn).2
      have h2' : p ∣ n / p := by
        obtain ⟨c, hc⟩ := hpp
        have hp0 : 0 < p := hp.pos
        rw [hc, show p * p * c = p * (p * c) by ring, Nat.mul_div_cancel_left _ hp0]
        exact Dvd.intro c rfl
      have : p ∣ 1 := (Nat.dvd_add_right h2').mp h1'
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    have hint : n ∣ 1 + ∑ p ∈ n.primeFactors, n / p := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      apply Finset.prod_primes_dvd
      · intro a ha
        exact (Nat.prime_of_mem_primeFactors ha).prime
      · intro a ha
        have hap := Nat.prime_of_mem_primeFactors ha
        have han := Nat.dvd_of_mem_primeFactors ha
        rw [← Finset.add_sum_erase _ _ ha, ← add_assoc, add_comm 1]
        apply dvd_add
        · exact (loc a hap han).2
        · apply Finset.dvd_sum
          intro q hq
          have hqa : q ≠ a := Finset.ne_of_mem_erase hq
          have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
          have hqn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
          obtain ⟨c, hc⟩ := hqn
          have hq0 : 0 < q := hqp.pos
          rw [hc, Nat.mul_div_cancel_left _ hq0]
          have : a ∣ q * c := hc ▸ han
          rcases (Nat.Prime.dvd_mul hap).mp this with h | h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hap hqp).mp h).symm hqa
          · exact h
    have hdiv : ∀ p ∈ n.primeFactors, (p - 1) ∣ k := fun p hp =>
      (loc p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).1
    have hdiv2 : ∀ p ∈ (n + 2).primeFactors, p ≠ 2 → (p - 1) ∣ k ∧ p ∣ (n + 2) / p + 2 :=
      fun p hp hp2 => local_n2 h1 hk hke heq (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp) hp2
    have hdiv1 : ∀ p ∈ (n + 1).primeFactors, (p - 1) ∣ k → p ∣ (n + 1) / p :=
      fun p hp hd => local_n1 h1 hk heq (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp) hd
    have hdiv3 : ∀ p ∈ (2 * n + 1).primeFactors, (p - 1) ∣ k ∧ p ∣ (2 * n + 1) / p + 2 :=
      fun p hp => local_2n1 h1 hk hke heq (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
    have hdiv4 : ∀ p ∈ (2 * n + 3).primeFactors, (p - 1) ∣ k ∧ p ∣ (2 * n + 3) / p + 4 :=
      fun p hp => local_2n3 h1 hk hke heq (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)
    exact h2 n k hn3 hk2 hke hsq hint hdiv hdiv1 hdiv2 hdiv3 hdiv4 heq
  · -- odd exponent: every prime factor of n is 2, and n / 2 is odd, so n = 2
    have hall : ∀ p, p.Prime → p ∣ n → p = 2 := by
      intro p hp hpn
      have hd := (loc p hp hpn).1
      by_contra hp2
      have hodd : Odd p := hp.odd_of_ne_two hp2
      have hev : Even (p - 1) := by
        obtain ⟨r, hr⟩ := hodd; exact ⟨r, by omega⟩
      exact (Nat.not_even_iff_odd.mpr hko) (hev.two_dvd.trans hd |> fun h => even_iff_two_dvd.mpr h)
    have hn_eq : n = 2 := by
      by_cases h2n : 2 ∣ n
      · have hodd := (loc 2 Nat.prime_two h2n).2
        by_contra hne
        have hq : n / 2 ≠ 1 := by
          intro h; apply hne; obtain ⟨c, hc⟩ := h2n; rw [hc] at h ⊢; omega
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hq
        have hqn : q ∣ n := hqd.trans (Nat.div_dvd_of_dvd h2n)
        have := hall q hq hqn
        subst this
        have : 2 ∣ 1 := (Nat.dvd_add_right hqd).mp hodd
        omega
      · exfalso
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hn1
        have := hall q hq hqd
        subst this
        exact h2n hqd
    exact ⟨hn_eq, hn2 hn_eq⟩

end OMA.R_oeis_a290844_R2

