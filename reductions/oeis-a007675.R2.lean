import OMAStatements.S_oeis_a007675
import Mathlib

-- Reduction oeis-a007675.R2 of A007675: Numbers m such that m, m+1 and m+2 are squarefree.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A007675: splitting the primorial conjecture at `q = 500`

The conjecture: for every prime `p`, the numbers `p# - 1`, `p#`, `p# + 1` are squarefree,
where `p# = primorial p` is the product of the primes at most `p`.

`p#` is squarefree (a product of distinct primes). For `p# ± 1`: if a prime `q` satisfies
`q * q ∣ p# ± 1`, then `q ∣ p# ± 1`, so `q ∤ p#`, hence `q > p` (if `q ≤ p` then `q ∣ p#`).
So every square prime divisor of `p# ± 1` is larger than `p`.

This file splits the problem at `q = 500`:

* `H1`: no prime `q ≤ 500` satisfies `q * q ∣ primorial p ± 1` for a prime `p < q`. This is a
  finite computation over the 95 primes below 500 and is proved here.
* `H2`: the same statement for every prime `q > 500`. This is the residual conjecture.

`main` assembles the two with the squarefree criterion `Nat.squarefree_iff_prime_squarefree`
and the fact that `primorial p` is squarefree.
-/

namespace OMA.R_oeis_a007675_R2

open OMA.S_oeis_a007675

set_option maxHeartbeats 0 in
lemma finite_check :
    ∀ q ∈ (Finset.range 501).filter Nat.Prime, ∀ p ∈ (Finset.range q).filter Nat.Prime,
      ¬ (q * q ∣ OMA.S_oeis_a007675.primorial p - 1) ∧ ¬ (q * q ∣ OMA.S_oeis_a007675.primorial p + 1) := by
  decide +kernel

-- Every square prime divisor `q ≤ 500` of `p# - 1` or `p# + 1`, with `p < q`, is ruled out.
def H1 : Prop := ∀ q : ℕ, Nat.Prime q → q ≤ 500 → ∀ p : ℕ, Nat.Prime p → p < q →
    ¬ (q * q ∣ OMA.S_oeis_a007675.primorial p - 1) ∧ ¬ (q * q ∣ OMA.S_oeis_a007675.primorial p + 1)

-- The residual: no square prime divisor `q > 500` of `p# - 1` or `p# + 1`, with `p < q`.
def H2 : Prop := ∀ q : ℕ, Nat.Prime q → 500 < q → ∀ p : ℕ, Nat.Prime p → p < q →
    ¬ (q * q ∣ OMA.S_oeis_a007675.primorial p - 1) ∧ ¬ (q * q ∣ OMA.S_oeis_a007675.primorial p + 1)

lemma H1_proof : H1 := by
  intro q hq hq500 p hp hplt
  exact finite_check q (by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hq⟩)
    p (by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hplt, hp⟩)

-- The primorial is squarefree: it is a product of distinct primes, pairwise coprime.
lemma sqf_primorial (p : ℕ) : Squarefree (OMA.S_oeis_a007675.primorial p) := by
  unfold OMA.S_oeis_a007675.primorial
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    simp only [Function.onFun, id]
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes ha.2 hb.2).mpr hab)
  · intro a ha
    simp only [Finset.mem_filter] at ha
    exact ha.2.prime.squarefree

-- A prime dividing `primorial p + 1` is larger than `p`.
lemma lt_of_prime_dvd_primorial_add {q p : ℕ} (hq : Nat.Prime q)
    (h : q ∣ OMA.S_oeis_a007675.primorial p + 1) : p < q := by
  by_contra hle
  rw [not_lt] at hle
  have hmem : q ∈ Finset.filter (fun x => Nat.Prime x) (Finset.range (p + 1)) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hq⟩
  have hqdvd : q ∣ OMA.S_oeis_a007675.primorial p := by
    unfold OMA.S_oeis_a007675.primorial
    exact Finset.dvd_prod_of_mem id hmem
  have h1' : q ∣ 1 := by
    have h' := Nat.dvd_sub h hqdvd
    have he : OMA.S_oeis_a007675.primorial p + 1 - OMA.S_oeis_a007675.primorial p = 1 := by omega
    rwa [he] at h'
  exact hq.one_lt.ne' (Nat.dvd_one.mp h1')

-- A prime dividing `primorial p - 1` is larger than `p`.
lemma lt_of_prime_dvd_primorial_sub {q p : ℕ} (hq : Nat.Prime q)
    (h : q ∣ OMA.S_oeis_a007675.primorial p - 1) : p < q := by
  by_contra hle
  rw [not_lt] at hle
  have hmem : q ∈ Finset.filter (fun x => Nat.Prime x) (Finset.range (p + 1)) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hq⟩
  have hqdvd : q ∣ OMA.S_oeis_a007675.primorial p := by
    unfold OMA.S_oeis_a007675.primorial
    exact Finset.dvd_prod_of_mem id hmem
  have hpos : 0 < OMA.S_oeis_a007675.primorial p := by
    unfold OMA.S_oeis_a007675.primorial
    exact Finset.prod_pos (fun a ha => by
      simp only [Finset.mem_filter] at ha
      exact ha.2.pos)
  have h1' : q ∣ 1 := by
    have h' := Nat.dvd_sub hqdvd h
    rwa [Nat.sub_sub_self (Nat.succ_le_of_lt hpos)] at h'
  exact hq.one_lt.ne' (Nat.dvd_one.mp h1')

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007675.main := by
  intro h1 h2 p hp
  refine ⟨?_, sqf_primorial p, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hdiv
    have hqp : p < q := lt_of_prime_dvd_primorial_sub hq (dvd_trans (dvd_mul_right q q) hdiv)
    by_cases hq500 : q ≤ 500
    · exact (h1 q hq hq500 p hp hqp).1 hdiv
    · push Not at hq500
      exact (h2 q hq hq500 p hp hqp).1 hdiv
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hdiv
    have hqp : p < q := lt_of_prime_dvd_primorial_add hq (dvd_trans (dvd_mul_right q q) hdiv)
    by_cases hq500 : q ≤ 500
    · exact (h1 q hq hq500 p hp hqp).2 hdiv
    · push Not at hq500
      exact (h2 q hq hq500 p hp hqp).2 hdiv

end OMA.R_oeis_a007675_R2
