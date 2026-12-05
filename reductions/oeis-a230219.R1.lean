import OMAStatements.S_oeis_a230219

/-!
# A binary exceptional set for Sun's restricted Goldbach conjecture

For a proposed final summand r=2u+1 the other two must add to s=2(n−u).
The upper halves of the intervals for s contain genuine binary exceptions,
even among s for which s+9 is prime. The map u ↦ n−u is injective, so more
outer candidates than binary exceptions forces one successful representation.
The two estimates use only one- and two-prime indices respectively. Finite
sumsets express the initial check independently of the estimates.
-/
-- Credit: @perturbedmuffin
namespace OMA.R_oeis_a230219_R1

open Finset OMA.S_oeis_a230219
open scoped Classical Pointwise

private theorem complement_avoids_exceptions (T : ℕ) (S B : Finset ℕ)
    (hS : ∀ r ∈ S, r ≤ T) (hcard : B.card < S.card) : ∃ r ∈ S, T - r ∉ B := by
  by_contra! h
  apply hcard.not_ge
  apply Finset.card_le_card_of_injOn (fun r => T - r)
  · exact h
  · intro r hr s hs heq
    have hr' := hS r hr
    have hs' := hS s hs
    change T - r = T - s at heq
    omega

private theorem ordered_triple_of_sumset {T : ℕ} {A : Finset ℕ} {K : ℕ → Prop}
    (hA : ∀ p ∈ A, K p)
    (hT : T ∈ ((A + A).filter (fun s : ℕ => (s + 9).Prime)) + A) :
    ∃ p q r : ℕ, p ≤ q ∧ K p ∧ K q ∧ K r ∧ (p + q + 9).Prime ∧ p + q + r = T := by
  obtain ⟨s, hs, r, hr, rfl⟩ := Finset.mem_add.mp hT
  obtain ⟨hs, hprime⟩ := Finset.mem_filter.mp hs
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp hs
  rcases le_total p q with h | h
  · exact ⟨p, q, r, h, hA p hp, hA q hq, hA r hr, hprime, rfl⟩
  · exact ⟨q, p, r, h, hA q hq, hA p hp, hA r hr, by rwa [add_comm q p], by rw [add_comm q p]⟩

/-- The bounded initial range is a finite convolution of two sumsets. -/
def H1 : Prop :=
  ∃ A : Finset ℕ, (∀ p ∈ A, p < 2 ^ 21 ∧ InA230217 p) ∧
    ∀ n : ℕ, 6 < n → n < 2 ^ 20 → 2 * n + 1 ∈ ((A + A).filter (fun s => (s + 9).Prime)) + A

/-- Few even binary sums in the upper half of the interval fail to be a sum
of two sequence primes once the separate primality test at s+9 succeeds. -/
def H2 : Prop := ∀ n : ℕ, 2 ^ 20 ≤ n →
  ((Icc (n - n / 2) n).filter (fun j => (2 * j + 9).Prime ∧
    ¬ ∃ p q : ℕ, InA230217 p ∧ InA230217 q ∧ p + q = 2 * j)).card ≤
    (2 * n + 1).sqrt / 8

/-- Enough sequence primes r=2u+1 pass the complementary primality test. -/
def H3 : Prop := ∀ n : ℕ, 2 ^ 20 ≤ n →
  (2 * n + 1).sqrt / 8 < ((range (n / 2 + 1)).filter (fun u =>
    InA230217 (2 * u + 1) ∧ (2 * (n - u) + 9).Prime)).card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a230219.main := by
  intro initial bound candidates n hn
  by_cases hcut : n < 2 ^ 20
  · obtain ⟨A, hA, hprefix⟩ := initial
    exact ordered_triple_of_sumset (A := A) (fun p hp => (hA p hp).2) (hprefix n hn hcut)
  have hn' : 2 ^ 20 ≤ n := by omega
  let S := (range (n / 2 + 1)).filter (fun u =>
    InA230217 (2 * u + 1) ∧ (2 * (n - u) + 9).Prime)
  let B := (Icc (n - n / 2) n).filter (fun j => (2 * j + 9).Prime ∧
    ¬ ∃ p q : ℕ, InA230217 p ∧ InA230217 q ∧ p + q = 2 * j)
  have hcard : B.card < S.card := (bound n hn').trans_lt (candidates n hn')
  have hS (u) (hu : u ∈ S) : u ≤ n := by
    have h := mem_range.mp (mem_filter.mp hu).1
    omega
  obtain ⟨u, hu, hgood⟩ := complement_avoids_exceptions n S B hS hcard
  obtain ⟨hurange, hr, hprime⟩ := mem_filter.mp hu
  have hhalf := mem_range.mp hurange
  have hrepr : ∃ p q : ℕ, InA230217 p ∧ InA230217 q ∧ p + q = 2 * (n - u) := by
    by_contra hnone
    exact hgood (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hprime, hnone⟩)
  obtain ⟨p, q, hp, hq, hsum⟩ := hrepr
  rcases le_total p q with hpq | hqp
  · exact ⟨p, q, 2 * u + 1, hpq, hp, hq, hr, by rwa [hsum], by omega⟩
  · exact ⟨q, p, 2 * u + 1, hqp, hq, hp, hr, by rwa [Nat.add_comm q p, hsum], by omega⟩

end OMA.R_oeis_a230219_R1
