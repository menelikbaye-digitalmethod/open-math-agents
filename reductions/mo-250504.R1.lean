import OMAStatements.S_mo_250504

-- Reduction mo-250504.R1: palindrome residue estimates and finite inclusion-exclusion.
-- Credit: @julianibarz

namespace OMA.R_mo_250504_R1

open Finset

-- The hard step: a quantitative lower-bound sieve estimate, restricted to composite
-- inputs having no representation with a prime at most sqrt n. Here A consists of
-- palindromes q <= n - 2, and S consists of primes at most sqrt n. The signed sum
-- measures discrepancies from the local densities 1 / p; the estimate retains
-- at least one percent of the independent-density prediction. This is conjectural.
def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → ¬n.Prime →
    (∀ p : ℕ, p.Prime → p ≤ n.sqrt → ¬OMA.S_mo_250504.IsPalindrome (n - p)) →
    let A := (Finset.range (n - 1)).filter
      (fun q => (Nat.digits 10 q).reverse = Nat.digits 10 q);
    let S := (Finset.range (n.sqrt + 1)).filter Nat.Prime;
    -(99 / 100 : ℝ) * (A.card : ℝ) * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ≤
      ∑ J ∈ S.powerset, (-1 : ℝ)^J.card *
        (((A.filter fun q => ∀ p ∈ J, p ∣ n - q).card : ℝ) -
          (A.card : ℝ) * ∏ p ∈ J, (p : ℝ)⁻¹)

-- Known finite inclusion-exclusion, with an arbitrary reference density w.
-- Sources: Mathlib Finset.prod_sub in Algebra/BigOperators/Ring/Finset.lean,
-- Finset.prod_boole in Algebra/BigOperators/GroupWithZero/Finset.lean.
-- A complete independent proof is supplied in the scratch file Identity.lean.
def H2 : Prop :=
  ∀ (A S : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ),
    (∑ J ∈ S.powerset, (-1 : ℝ)^J.card *
      (((A.filter fun a => ∀ p ∈ J, p ∣ f a).card : ℝ) -
        (A.card : ℝ) * ∏ p ∈ J, w p)) =
      ((A.filter fun a => ∀ p ∈ S, ¬p ∣ f a).card : ℝ) -
        (A.card : ℝ) * ∏ p ∈ S, (1 - w p)

lemma one_digit_palindrome (q : ℕ) (hq : q < 10) :
    OMA.S_mo_250504.IsPalindrome q := by
  by_cases hz : q = 0
  · subst q
    simp [OMA.S_mo_250504.IsPalindrome]
  · simp [OMA.S_mo_250504.IsPalindrome, Nat.digits_of_lt 10 q hz hq]

theorem main : H1 → H2 → type_of% @OMA.S_mo_250504.main := by
  intro h1 h2 n hn
  classical
  by_cases hnprime : n.Prime
  · exact ⟨n, 0, hnprime, one_digit_palindrome 0 (by omega), by omega⟩
  by_cases hsmall : ∃ p : ℕ, p.Prime ∧ p ≤ n.sqrt ∧
      OMA.S_mo_250504.IsPalindrome (n - p)
  · obtain ⟨p, hp, hple, hpal⟩ := hsmall
    have := Nat.sqrt_le_self n
    exact ⟨p, n - p, hp, hpal, by omega⟩
  by_cases hnsmall : n < 12
  · exact ⟨2, n - 2, Nat.prime_two, one_digit_palindrome (n - 2) (by omega), by omega⟩
  let A := (Finset.range (n - 1)).filter
    (fun q => (Nat.digits 10 q).reverse = Nat.digits 10 q)
  let S := (Finset.range (n.sqrt + 1)).filter Nat.Prime
  have herror := h1 n (by omega) hnprime (by
    intro p hp hple hpal
    exact hsmall ⟨p, hp, hple, hpal⟩)
  change -(99 / 100 : ℝ) * (A.card : ℝ) * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ≤
    ∑ J ∈ S.powerset, (-1 : ℝ)^J.card *
      (((A.filter fun q => ∀ p ∈ J, p ∣ n - q).card : ℝ) -
        (A.card : ℝ) * ∏ p ∈ J, (p : ℝ)⁻¹) at herror
  rw [h2 A S (fun q => n - q) (fun p => (p : ℝ)⁻¹)] at herror
  have hA : 0 < (A.card : ℝ) := by
    have hz : 0 ∈ A := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        one_digit_palindrome 0 (by omega)⟩
    exact_mod_cast Finset.card_pos.mpr ⟨0, hz⟩
  have hprod : 0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    apply Finset.prod_pos
    intro p hp
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2
    have hpone : 1 < (p : ℝ) := by exact_mod_cast hprime.one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hpone)
  have hcount : 0 < ((A.filter fun q => ∀ p ∈ S, ¬p ∣ n - q).card : ℝ) := by
    have hmass := mul_pos hA hprod
    nlinarith
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (show
    0 < (A.filter fun q => ∀ p ∈ S, ¬p ∣ n - q).card by exact_mod_cast hcount)
  obtain ⟨hqA, hsieve⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqlt, hpal⟩ := Finset.mem_filter.mp hqA
  have hqbound : q < n - 1 := Finset.mem_range.mp hqlt
  have hprime : (n - q).Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m hm hmsqrt hmdiv
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hpm : p ≤ m := Nat.le_of_dvd (by omega) hpd
    have hpsqrt : p ≤ n.sqrt :=
      hpm.trans (hmsqrt.trans (Nat.sqrt_le_sqrt (Nat.sub_le n q)))
    have hpS : p ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hp⟩
    exact hsieve p hpS (hpd.trans hmdiv)
  exact ⟨n - q, q, hprime, hpal, by omega⟩

end OMA.R_mo_250504_R1
