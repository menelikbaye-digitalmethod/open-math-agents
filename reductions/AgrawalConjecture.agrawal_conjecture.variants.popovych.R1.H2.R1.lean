import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1

-- Reduction AgrawalConjecture.agrawal_conjecture.variants.popovych.R1.H2.R1
-- of step AgrawalConjecture.agrawal_conjecture.variants.popovych.R1.H2
-- Credit: @galkatz373

/-!
# Base-3 Fermat congruence, `4 ∤ n`, and squarefree / Mirimanoff-prime split for `AgrawalConjecture.agrawal_conjecture.variants.popovych.R1.H2`

We unconditionally prove the following structural obstructions for any counterexample `(n, r)`
(`n > 1`, `r > 0`, `n.gcd r = 1`, `¬ n.Prime`, `(n ^ 2 : ZMod r) ≠ 1`) satisfying both Popovych
congruences `(X - 1) ^ n ≡ X ^ n - 1` and `(X + 2) ^ n ≡ X ^ n + 2` in `(ZMod n)[X] / (X ^ r - 1)`:
1. **Base-3 Fermat congruence (`three_pow_eq_three`):** evaluating `(X + 2) ^ n - (X ^ n + 2)` at
   `X = 1` kills `X ^ r - 1`, forcing `(3 : ZMod n) ^ n = 3`.
2. **Mod-4 obstruction (`not_four_dvd`):** if `4 ∣ n` then `n` is even, so `(3 : ZMod 4) ^ n = 1 ≠ 3`,
   contradicting `(3 : ZMod n) ^ n = 3`; hence `¬ 4 ∣ n`.
3. **Non-trivial modulus (`two_le_r`):** if `r = 1` then `(n ^ 2 : ZMod 1) = 1` trivially, so `2 ≤ r`.
4. **Two-way arithmetic split:**
   - `H1`: squarefree composite `n > 1` with `2 ≤ r` and `(3 : ZMod n) ^ n = 3`;
   - `H2`: non-squarefree composite `n > 1` with `¬ 4 ∣ n`, `2 ≤ r`, `(3 : ZMod n) ^ n = 3`, and a
     base-3 Mirimanoff prime `p ≠ 3` satisfying `p ^ 2 ∣ n` and `(3 : ZMod (p ^ 2)) ^ (p - 1) = 1`.
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1_H2_R1

private theorem three_pow_eq_three {n r : ℕ}
    (hcong : Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod n)) ^ r - 1} :
        Set (Polynomial (ZMod n)))) ((Polynomial.X + 2) ^ n) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod n)) ^ r - 1} :
        Set (Polynomial (ZMod n)))) (Polynomial.X ^ n + 2)) :
    (3 : ZMod n) ^ n = 3 := by
  have hmem : (Polynomial.X + 2 : Polynomial (ZMod n)) ^ n - (Polynomial.X ^ n + 2) ∈
      Ideal.span ({(Polynomial.X : Polynomial (ZMod n)) ^ r - 1} : Set (Polynomial (ZMod n))) :=
    Ideal.Quotient.eq.mp hcong
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hev := congrArg (Polynomial.eval (1 : ZMod n)) hq
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_mul, Polynomial.eval_one, one_pow, sub_self,
    zero_mul] at hev
  have h12 : (1 : ZMod n) + 2 = 3 := by norm_num
  rw [h12] at hev
  exact sub_eq_zero.mp hev

private theorem not_four_dvd {n : ℕ} (h3 : (3 : ZMod n) ^ n = 3) : ¬ 4 ∣ n := by
  intro h4
  have h4' := congrArg (ZMod.castHom h4 (ZMod 4)) h3
  simp only [map_pow, map_ofNat] at h4'
  obtain ⟨k, rfl⟩ := h4
  have heven : 4 * k = 2 * (2 * k) := by ring
  rw [heven, pow_mul] at h4'
  have hsq : (3 : ZMod 4) ^ 2 = 1 := by decide
  rw [hsq, one_pow] at h4'
  exact absurd h4' (by decide)

private theorem two_le_r {n r : ℕ} (hr : 0 < r) (hne : (n ^ 2 : ZMod r) ≠ 1) : 2 ≤ r := by
  by_contra hlt
  have hr1 : r = 1 := by omega
  subst hr1
  exact hne (Subsingleton.elim _ _)

/-- Squarefree composite Popovych counterexamples (`2 ≤ r`, `(3 : ZMod n) ^ n = 3`). -/
def H1 : Prop :=
  ∀ (n r : ℕ), n > 1 → 2 ≤ r → n.gcd r = 1 → ¬ n.Prime → Squarefree n →
    (3 : ZMod n) ^ n = 3 →
    let R := Polynomial (ZMod n)
    let X : R := Polynomial.X
    let I : Ideal R := Ideal.span ({X ^ r - 1} : Set R)
    Ideal.Quotient.mk I ((X - 1) ^ n) = Ideal.Quotient.mk I (X ^ n - 1) →
    Ideal.Quotient.mk I ((X + 2) ^ n) = Ideal.Quotient.mk I (X ^ n + 2) →
    (n ^ 2 : ZMod r) = 1

/-- Non-squarefree composite Popovych counterexamples (`¬ 4 ∣ n`, `2 ≤ r`, `(3 : ZMod n) ^ n = 3`,
with a base-3 Mirimanoff prime `p ≠ 3` satisfying `p ^ 2 ∣ n`). -/
def H2 : Prop :=
  ∀ (n r p : ℕ), n > 1 → 2 ≤ r → n.gcd r = 1 → ¬ n.Prime → ¬ 4 ∣ n →
    (3 : ZMod n) ^ n = 3 → p.Prime → p ≠ 3 → p ^ 2 ∣ n →
    (3 : ZMod (p ^ 2)) ^ (p - 1) = 1 →
    let R := Polynomial (ZMod n)
    let X : R := Polynomial.X
    let I : Ideal R := Ideal.span ({X ^ r - 1} : Set R)
    Ideal.Quotient.mk I ((X - 1) ^ n) = Ideal.Quotient.mk I (X ^ n - 1) →
    Ideal.Quotient.mk I ((X + 2) ^ n) = Ideal.Quotient.mk I (X ^ n + 2) →
    (∀ q : ℕ, q.Prime → q ^ 2 ∣ n → q ≠ 3 ∧ (3 : ZMod (q ^ 2)) ^ (q - 1) = 1) →
    (n ^ 2 : ZMod r) = 1

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1.H2 := by
  intro hsf_case hns_case n r hn hr hgcd
  dsimp only
  intro hc1 hc2 hmir
  by_cases hp : n.Prime
  · exact Or.inl hp
  · right
    by_contra hne
    have hr2 : 2 ≤ r := two_le_r hr hne
    have h3 : (3 : ZMod n) ^ n = 3 := three_pow_eq_three hc2
    have hnot4 : ¬ 4 ∣ n := not_four_dvd h3
    by_cases hsf : Squarefree n
    · exact hne (hsf_case n r hn hr2 hgcd hp hsf h3 hc1 hc2)
    · have hexp : ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n := by
        rw [Nat.squarefree_iff_prime_squarefree] at hsf
        push Not at hsf
        obtain ⟨p, hp', hp2⟩ := hsf
        exact ⟨p, hp', by simpa [sq] using hp2⟩
      obtain ⟨p, hp', hp2⟩ := hexp
      obtain ⟨hp3, hpw⟩ := hmir p hp' hp2
      exact hne (hns_case n r p hn hr2 hgcd hp hnot4 h3 hp' hp3 hp2 hpw hc1 hc2 hmir)

end OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R1_H2_R1
