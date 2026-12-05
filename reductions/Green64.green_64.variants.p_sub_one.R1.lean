import FormalConjectures.GreensOpenProblems.«64»

-- Reduction Green64.green_64.variants.p_sub_one.R1 of problem Green64.green_64.variants.p_sub_one
-- Credit: @Jakeybakeypants
-- Chen dichotomy at 2-adic level one. Write p = 2 * m + 1 with m odd, so that
-- Ω (p - 1) = 1 + Ω m. H1 is a sieve theorem of Chen type: there are infinitely many primes
-- p = 2 * m + 1 with m odd and Ω m at most 2 (compare the lemma on primes p for which
-- (p - 1) / 2 is a prime or a product of two primes in Heath-Brown, Artin's conjecture for
-- primitive roots, 1986). It is in the literature but not in Mathlib. If Ω m = 2 for
-- infinitely many of these m, then Ω (p - 1) = 3 and the target follows; that case, the
-- bookkeeping Ω (2 * m) = 1 + Ω m and the case split are proved here. Otherwise all but
-- finitely many of these m are prime, so there are infinitely many Sophie Germain primes,
-- and H2 is the target under that extra assumption. H2 is the single case the sieve cannot
-- decide, and it carries the whole parity obstruction.

namespace OMA.R_Green64_green_64_variants_p_sub_one_R1

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

def H1 : Prop :=
  {m : ℕ | Odd m ∧ (2 * m + 1).Prime ∧ Ω m ≤ 2}.Infinite

def H2 : Prop :=
  {q : ℕ | q.Prime ∧ (2 * q + 1).Prime}.Infinite →
    {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))}.Infinite

theorem main : H1 → H2 → type_of% @Green64.green_64.variants.p_sub_one := by
  intro h1 h2
  have h1' : {m : ℕ | Odd m ∧ (2 * m + 1).Prime ∧ Ω m ≤ 2}.Infinite := h1
  have h2' : {q : ℕ | q.Prime ∧ (2 * q + 1).Prime}.Infinite →
      {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))}.Infinite := h2
  show {p : ℕ | p.Prime ∧ Odd (Ω (p - 1))}.Infinite
  by_cases hA : {m : ℕ | Odd m ∧ (2 * m + 1).Prime ∧ Ω m = 2}.Infinite
  · have hinj : Set.InjOn (fun m : ℕ => 2 * m + 1)
        {m : ℕ | Odd m ∧ (2 * m + 1).Prime ∧ Ω m = 2} := by
      intro a _ b _ h
      have h' : 2 * a + 1 = 2 * b + 1 := h
      omega
    refine (hA.image hinj).mono ?_
    rintro p ⟨m, ⟨hodd, hp, hΩ⟩, rfl⟩
    have hm0 : m ≠ 0 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    show (2 * m + 1).Prime ∧ Odd (Ω (2 * m + 1 - 1))
    refine ⟨hp, ?_⟩
    rw [Nat.add_sub_cancel, cardFactors_mul (by norm_num : (2 : ℕ) ≠ 0) hm0,
      cardFactors_apply_prime Nat.prime_two, hΩ]
    exact ⟨1, by norm_num⟩
  · apply h2'
    by_contra hB
    rw [Set.not_infinite] at hA hB
    refine h1' (((hA.union hB).union (Set.finite_singleton 1)).subset ?_)
    rintro m ⟨hodd, hp, hΩ⟩
    have hm0 : m ≠ 0 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    by_cases e2 : Ω m = 2
    · exact Or.inl (Or.inl ⟨hodd, hp, e2⟩)
    · by_cases e1 : Ω m = 1
      · exact Or.inl (Or.inr ⟨cardFactors_eq_one_iff_prime.mp e1, hp⟩)
      · have e0 : Ω m = 0 := by omega
        rcases cardFactors_eq_zero_iff_eq_zero_or_one.mp e0 with h | h
        · exact absurd h hm0
        · exact Or.inr h

end OMA.R_Green64_green_64_variants_p_sub_one_R1
