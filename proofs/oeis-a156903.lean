import OMAStatements.S_oeis_a156903

-- Giovanni Resta's parity argument, adapted from @Heart-galaxy's proof in #8338.

open Finset OMA.S_oeis_a156903
open scoped ArithmeticFunction.sigma

private lemma primeTerm (p e : ℕ) (hp : p.Prime) :
    (∑ j ∈ range (e + 1), (p : ZMod 2) ^ j) ≠ 0 ↔ p = 2 ∨ Even e := by
  by_cases h : p = 2
  · subst p
    have hzero : ((2 : ℕ) : ZMod 2) = 0 := by decide +kernel
    rw [hzero, sum_range_succ']
    simp [pow_succ]
  · have hodd := hp.odd_of_ne_two h
    rw [hodd.natCast_zmod_two]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, h, false_or,
      ZMod.natCast_ne_zero_iff_odd, Nat.odd_add_one, Nat.not_odd_iff_even]

private lemma sigmaOdd (n : ℕ) (hn : n ≠ 0) :
    Odd (σ 1 n) ↔ ∀ p : ℕ, p.Prime → p ≠ 2 → Even (n.factorization p) := by
  rw [← ZMod.natCast_ne_zero_iff_odd, ArithmeticFunction.sigma_one_apply,
    Nat.sum_divisors hn]
  push_cast
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h p hp h₂
    by_cases hmem : p ∈ n.primeFactors
    · exact ((primeTerm p (n.factorization p) hp).mp (h p hmem)).resolve_left h₂
    · have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa using hmem)
      simp [hz]
  · intro h p hp
    apply (primeTerm p (n.factorization p) (Nat.prime_of_mem_primeFactors hp)).mpr
    by_cases h₂ : p = 2
    · exact Or.inl h₂
    · exact Or.inr (h p (Nat.prime_of_mem_primeFactors hp) h₂)

private lemma preserves (m n : ℕ) (hm : m ≠ 0)
    (hmEven : ∀ p : ℕ, p.Prime → p ≠ 2 → Even (m.factorization p))
    (hn : InSequence n) : InSequence (m * n) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simpa using hn.2
  refine ⟨hn.1.mul_left hm, (sigmaOdd _ (mul_ne_zero hm hn0)).mpr ?_⟩
  intro p hp h₂
  rw [Nat.factorization_mul hm hn0, Finsupp.add_apply]
  exact (hmEven p hp h₂).add ((sigmaOdd n hn0).mp hn.2 p hp h₂)

private lemma squareEven (t p : ℕ) : Even ((t ^ 2).factorization p) := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  exact (by decide : Even (2 : ℕ)).mul_right _

private lemma both (n : ℕ) (hn : InSequence n) (t : ℕ) (ht : 0 < t) :
    InSequence (t ^ 2 * n) ∧ InSequence (2 * t ^ 2 * n) := by
  have ht0 := pow_ne_zero 2 ht.ne'
  refine ⟨preserves _ n ht0 (fun p _ _ => squareEven t p) hn, ?_⟩
  apply preserves _ n (mul_ne_zero (by decide) ht0) _ hn
  intro p _ hp₂
  have hz : (2 : ℕ).factorization p = 0 := by
    rw [Nat.prime_two.factorization]
    exact Finsupp.single_eq_of_ne hp₂
  rw [Nat.factorization_mul (by decide) ht0, Finsupp.add_apply, hz, zero_add]
  exact squareEven t p

theorem OMA.solution : type_of% @OMA.S_oeis_a156903.main := by
  refine ⟨?_, both⟩
  intro n hn
  simpa only [show (10 : ℕ) ^ 2 = 100 by decide] using (both n hn 10 (by decide)).1
