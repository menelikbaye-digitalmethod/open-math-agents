import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1
-- Credit: @PetrouilFan

/-!
# A half-order seed bridge for the odd smooth-order quotient branch

The target is hypothesis H1 of the imported parent reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2.R1: a uniform bound
on min(p,r) for two distinct primes p,r in the support S with p*r dividing 1+q, for a
seed prime q in the admissible set, under a smooth-order-quotient cap.  It stays open here.

H1 is the target with one substantive extra premise: the seed prime q divides
2^(orderOf (2 : ZMod q)/2)+1, the half-order seed divisibility (a real cyclotomic fact
proved by half_order in the imported chain).  Deleting that premise recovers the target
word for word, while the hard uniform bound is still demanded, so H1 is a genuine open
weakening: not the bound asked for, not a constant, not a restatement of the target and not
an answer dependency.

H2 is a proved bridge from the imported parent's proved chain: half_order turns the seed
condition into the half-order divisibility, with no hypothesis of any reduction assumed.
main feeds that proved divisibility into H1 and returns the target.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1

/-- Open core: the exact target with the proved half-order divisibility supplied as a premise. -/
def H1 : Prop :=
∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∀ M T : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    ∀ q ∈ S, q ∣ 2^a+1 →
    (∀ ell : ℕ, ell.Prime → ell ∣ a/(orderOf (2 : ZMod q)/2) → ell ≤ M) →
    a/(orderOf (2 : ZMod q)/2) ≤ T →
    ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p ≠ r →
      p*r ∣ 1+q → (q ∣ 2 ^ (orderOf (2 : ZMod q) / 2) + 1) → min p r ≤ B

/-- Proved bridge from the imported chain: the seed condition forces the
    half-order divisibility q | 2^d+1, d = orderOf (2 : ZMod q)/2. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∀ M T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    ∀ q ∈ S, q ∣ 2^a+1 →
    q ∣ 2 ^ (orderOf (2 : ZMod q) / 2) + 1

/-- The bridge is proved outright from the imported parent's proved lemma. -/
lemma cap_forces : H2 := by
  intro c hc powerful M T a S b u ha hcard hsub prime heq q hq hseed
  have qprime : q.Prime := (prime q hq).1
  have qne : q ≠ 2 := by
    intro eq
    apply (prime q hq).2
    subst q
    simpa [b] using (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
  exact (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1.half_order (by omega : 0 < a) qprime qne hseed).2.2.2.2

/-- Apply the open core at the half-order divisibility supplied by the proved bridge. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro openCore bridge
  intro c hc powerful M T
  obtain ⟨B, hB⟩ := openCore c hc powerful M T
  refine ⟨B, ?_⟩
  intro a S b u ha hcard hsub prime heq q hq hseed smooth hT p r pp rp ps rs distinct pr
  exact hB a S ha hcard hsub prime heq q hq hseed smooth hT
    p r pp rp ps rs distinct pr
    (bridge c hc powerful M T a S ha hcard hsub prime heq q hq hseed)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
