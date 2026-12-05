import OMAStatements.S_oeis_a033502

-- Reduction oeis-a033502.R1 of A033502: Carmichael numbers of the form (6*k+1)*(12*k+1)*(18*k+1), where 6*k+1, 12*k+1 and 18*k+1 are all primes.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a033502_R1

open scoped Classical

private lemma noSmallPow (n p e : ℕ) (he : 1 < e) (hle : e < 5)
    (h : p^e = 6*(14*n+13)+1 ∨ p^e = 12*(14*n+13)+1 ∨ p^e = 18*(14*n+13)+1) : False := by
  have squareResidue (a : ℕ) : a^2 % 8 = 0 ∨ a^2 % 8 = 1 ∨ a^2 % 8 = 4 := by
    have hm := Nat.pow_mod a 2 8
    have hl := Nat.mod_lt a (by decide : 0 < 8)
    interval_cases hh : a % 8 <;> norm_num [hh] at hm <;> omega
  have cubeResidue (a : ℕ) : a^3 % 7 = 0 ∨ a^3 % 7 = 1 ∨ a^3 % 7 = 6 := by
    have hm := Nat.pow_mod a 3 7
    have hl := Nat.mod_lt a (by decide : 0 < 7)
    interval_cases hh : a % 7 <;> norm_num [hh] at hm <;> omega
  interval_cases e
  · have hm := squareResidue p
    rcases h with h | h | h <;> rw [h] at hm <;> omega
  · have hm := cubeResidue p
    rcases h with h | h | h <;> rw [h] at hm <;> omega
  · have hm := squareResidue (p^2)
    rw [show (p^2)^2 = p^4 by rw [← pow_mul]] at hm
    rcases h with h | h | h <;> rw [h] at hm <;> omega

private lemma properPrimePower (x : ℕ) (hx : IsPrimePow x) (hnp : ¬ x.Prime) :
    ∃ p e : ℕ, 2 ≤ p ∧ 1 < e ∧ p ^ e = x := by
  obtain ⟨p, e, hp, he, hpow⟩ := (isPrimePow_def x).mp hx
  have hpn := Nat.prime_iff.mpr hp
  have he' : 1 < e := by
    by_contra! hs
    have h1 : e = 1 := by omega
    rw [h1, pow_one] at hpow
    exact hnp (hpow ▸ hpn)
  exact ⟨p, e, hpn.two_le, he', hpow⟩

/-- Along the progression 14n+13, sufficiently many triples of prime
powers occur on arbitrarily large scales. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ T ≥ B, T ^ 2 ≤ ((Finset.range (T ^ 5)).filter fun n =>
    IsPrimePow (6 * (14*n+13) + 1) ∧ IsPrimePow (12 * (14*n+13) + 1) ∧
    IsPrimePow (18 * (14*n+13) + 1)).card

/-- The union of the three higher-power exceptions is sparse. Only powers
with exponent at least five need to be counted, and primality of the
base can be ignored in this estimate. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ T ≥ B, 2 * ((Finset.range (T ^ 5)).filter fun n =>
    ∃ p e : ℕ, 2 ≤ p ∧ 5 ≤ e ∧
      (p^e = 6 * (14*n+13) + 1 ∨ p^e = 12 * (14*n+13) + 1 ∨
        p^e = 18 * (14*n+13) + 1)).card ≤ T ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a033502.main := by
  intro hsparse hpower
  obtain ⟨B, hB⟩ := hpower
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨T, hT, hc⟩ := hsparse (max B (2 * N + 2))
  let candidates := (Finset.range (T ^ 5)).filter fun n =>
    IsPrimePow (6 * (14*n+13) + 1) ∧ IsPrimePow (12 * (14*n+13) + 1) ∧
    IsPrimePow (18 * (14*n+13) + 1)
  let exceptions := (Finset.range (T ^ 5)).filter fun n =>
    ∃ p e : ℕ, 2 ≤ p ∧ 5 ≤ e ∧
      (p^e = 6 * (14*n+13) + 1 ∨ p^e = 12 * (14*n+13) + 1 ∨
        p^e = 18 * (14*n+13) + 1)
  change T ^ 2 ≤ candidates.card at hc
  have hb : 2 * exceptions.card ≤ T ^ 2 := hB T ((le_max_left _ _).trans hT)
  have hn : 2 * N + 2 ≤ T := (le_max_right _ _).trans hT
  have hsmall : ((Finset.range (N + 1)) ∪ exceptions).card < candidates.card := by
    have hu := Finset.card_union_le (Finset.range (N + 1)) exceptions
    rw [Finset.card_range] at hu
    have hstrict : 2 * (N + 1) < T ^ 2 := by
      calc
        2 * (N + 1) ≤ T := by omega
        _ < 2 * T := by omega
        _ ≤ T ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right T (by omega : 2 ≤ T)
    omega
  obtain ⟨n, hnmem, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hlarge : N < n := by
    contrapose! hout
    exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  have hnot : n ∉ exceptions := fun h => hout (Finset.mem_union_right _ h)
  obtain ⟨hrange, h6, h12, h18⟩ := Finset.mem_filter.mp hnmem
  have hf {x : ℕ} (hx : IsPrimePow x)
      (hv : x = 6 * (14*n+13) + 1 ∨ x = 12 * (14*n+13) + 1 ∨
        x = 18 * (14*n+13) + 1) : x.Prime := by
    by_contra hp
    obtain ⟨p, e, hp, he, hpowe⟩ := properPrimePower x hx hp
    have heq : p^e = 6 * (14*n+13) + 1 ∨ p^e = 12 * (14*n+13) + 1 ∨
        p^e = 18 * (14*n+13) + 1 :=
      hv.imp (hpowe.trans ·) (Or.imp (hpowe.trans ·) (hpowe.trans ·))
    have he5 : 5 ≤ e := by
      by_contra! hlt
      exact noSmallPow n p e he hlt heq
    exact hnot (Finset.mem_filter.mpr ⟨hrange, p, e, hp, he5, heq⟩)
  exact ⟨14*n+13, ⟨by omega, hf h6 (Or.inl rfl), hf h12 (Or.inr (Or.inl rfl)),
    hf h18 (Or.inr (Or.inr rfl))⟩, by omega⟩

end OMA.R_oeis_a033502_R1
