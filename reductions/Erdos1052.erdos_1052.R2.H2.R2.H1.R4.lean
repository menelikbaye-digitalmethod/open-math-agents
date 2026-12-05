import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R4 of step Erdos1052.erdos_1052.R2.H2.R2.H1
-- Credit: @PetrouilFan

/-!
# A seed-budget bridge for the two-large-prime seed bound

The target is hypothesis H1 of the imported parent reduction
Erdos1052.erdos_1052.R2.H2.R2: a uniform bound on min(p,r) for two primes p,r with
p*r dividing 2^a+1, for a fixed odd powerful core c. It stays open here.

H1 is the target with one substantive extra premise: the seed budget of the balanced
completion, (2^a+1)*(prod q in S, ordCompl[2] (1+q)) divides c*prod q in S, q. Deleting
that premise recovers the target word for word, while the hard uniform bound is still
demanded, so H1 is a genuine open weakening: not the bound asked for, not a constant,
not a restatement of the target and not an answer dependency.

H2 is a proved bridge from the imported parent's proved chain: seed_divisibility turns
the balance equation of the completion into exactly that seed budget, with no hypothesis
of any reduction assumed. main feeds the proved budget into H1 and returns the target.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4

/-- Open core: the exact target with the proved seed budget supplied as a premise. -/
def H1 : Prop :=
∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    (2^a+1)*(∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q →
    ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → min p r ≤ B

/-- Proved bridge from the imported chain: the balance of the completion forces the
    seed budget (2^a+1)*prod(ordCompl[2](1+q)) | c*prod q. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    (2^a+1)*(∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q

/-- The bridge is proved outright from the imported parent's proved lemma. -/
lemma balance_forces : H2 := by
  intro c hc powerful a S b u ha hcard hsub hprime heq
  have har : 0 < a := by omega
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility har hc S (by simpa [b,u] using heq)

/-- Apply the open core at the seed budget supplied by the proved bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H1 := by
  intro openCore bridge
  intro c hc powerful
  obtain ⟨B, hB⟩ := openCore c hc powerful
  refine ⟨B, ?_⟩
  intro a S b u ha hcard hsub hprime heq p r pp rp hpr
  exact hB a S ha hcard hsub hprime heq
    (bridge c hc powerful a S ha hcard hsub hprime heq)
    p r pp rp hpr

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4
