import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

/-!
# External squares close whole cores and whole residue classes of the exponent

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R2.H1`: bound, uniformly in `a`,
antichains of high marked edges above the core `c`.

Write `K(c) = ∏_{p ∣ c} (1 + p^{v_p(c)})`, so that `σ*(2^a c) = (2^a + 1) K(c)`.
If an odd prime `q ∤ c` has `q² ∣ (2^a + 1) K(c)`, the balance
`σ*(2^a c) ∏ (1+p) = 2^{a+1} c ∏ p` is impossible: `q` is coprime to `2^{a+1} c`, and the
product of the distinct primes of `S` has `q`-adic valuation at most one (`H1`).

This closes, with bound `0`, two infinite families of cases of the parent step:

* whole cores: every `c` with an external square in `K(c)`, e.g. `c = 7² m`
  (`1 + 7² = 2·5²`, `gcd(m, 35) = 1`) or `c = 41² m` (`1 + 41² = 2·29²`), for all `a`;
* whole residue classes of `a` for each remaining core: if `3 ∤ c`, every `a ≡ 3 (mod 6)`
  (`9 ∣ 2^a + 1`); if `3 ∣ c`, `5 ∤ c`, every `a ≡ 10 (mod 20)`; and if an external prime
  `q ∣ K(c)` has even order of `2`, the class `a ≡ ord_q(2)/2` (e.g. `c = 9`: `a ≡ 2 (mod 4)`;
  `c = 25`: `a ≡ 6 (mod 12)`).

The remaining bound `H2` is the parent statement restricted to the other cores and, for each,
to the other exponents. No constant is added to the bound.
The pattern follows the external-square closure of PR 57311; the valuation count is the demand
budget of the ancestor reduction R2.H2.R3.

Credit: @m-miyawaki-m
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R1

open scoped Classical

/-- An external odd prime cannot divide `(2^a+1) K(c)` twice when the balance holds. -/
def H1 : Prop :=
  ∀ (a c : ℕ) (S : Finset ℕ), Odd c → 0 < a → (∀ p ∈ S, p.Prime) →
    (∏ p ∈ (2^a*c).primeFactors, (1 + p^(2^a*c).factorization p)) * (∏ p ∈ S, (1 + p))
      = (2*(2^a*c)) * (∏ p ∈ S, p) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
      ¬ q*q ∣ (2^a+1) * ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)

/-- Remaining bound: cores without external square, exponents without external square. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
      ¬ q*q ∣ ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)) →
    ∃ B : ℕ, ∀ a : ℕ, (∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
      ¬ q*q ∣ (2^a+1) * ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)) →
    ∀ S : Finset ℕ,
      let b := 2^a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1+q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ A : Finset (ℕ × ℕ), A ⊆ high →
        (∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬ Relation.ReflTransGen edge e.2 f.1) → A.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2.H1 := by
  intro h1 h2 c hc pw
  by_cases core : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
      ¬ q*q ∣ ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
  · obtain ⟨B, hB⟩ := h2 c hc pw core
    refine ⟨B, ?_⟩
    intro a S b u children smaller marked high edge ha hS sub prime bal A hA anti
    by_cases seed : ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ c →
        ¬ q*q ∣ (2^a+1) * ∏ p ∈ c.primeFactors, (1 + p^c.factorization p)
    · exact hB a seed S ha hS sub prime bal A hA anti
    · exfalso
      simp only [not_forall, not_not] at seed
      obtain ⟨q, hq, h2q, hqc, hd⟩ := seed
      exact h1 a c S hc (by omega) (fun p hp => (prime p hp).1) bal q hq h2q hqc hd
  · refine ⟨0, ?_⟩
    intro a S b u children smaller marked high edge ha hS sub prime bal A hA anti
    exfalso
    simp only [not_forall, not_not] at core
    obtain ⟨q, hq, h2q, hqc, hd⟩ := core
    exact h1 a c S hc (by omega) (fun p hp => (prime p hp).1) bal q hq h2q hqc
      (Dvd.dvd.mul_left hd _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H1_R1
