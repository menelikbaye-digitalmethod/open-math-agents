import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2
-- Credit: @PetrouilFan

/-!
# Injectivity and the residue budget on the high set

The target is H2 of the merged reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2: for a fixed odd powerful `c`
there is a bound `K`, uniform in the exponent `a` and the finite prime support
`S`, on the internal high jumps `E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2)`.

H1 is the exact open target with one additional substantive premise: the downward
demand map `d` is injective on the high set `E`, and the residue budget
`E.card ≤ 30 * (E.filter (fun q => d q ∉ E ∨ d q % 31 ≠ (1+q) % 31)).card` holds.
Both are genuine structural properties of a balanced completion, not an answer,
not a bound value for the open count, and not a restatement of the target.
Dropping the premise recovers the open target verbatim, so H1 is a genuine open
weakening of it.

H2 supplies exactly that premise and is PROVED from the imported parent:
`balanced_injective` derives the injectivity of `d` on `E` from the completion
identity, and `residue_budget` (with `valid` from the support and interval
hypotheses) derives the residue-budget inequality.  Both H1 and H2 are
load-bearing in `main`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2

/-- Open core: the exact target with the two upstream-proved structural facts added. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (Set.InjOn d (E : Set ℕ) ∧
        E.card ≤ 30 * (E.filter (fun q => d q ∉ E ∨ d q % 31 ≠ (1+q) % 31)).card) →
      (E.filter (fun q => d q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2)).card ≤ K

/-- Proved bridge: the structural facts hold in every balanced completion. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (Set.InjOn d (E : Set ℕ) ∧
        E.card ≤ 30 * (E.filter (fun q => d q ∉ E ∨ d q % 31 ≠ (1+q) % 31)).card)

lemma bridge : H2 := by
  intro c hc powerful a S b u d E ha hsize interval support balance
  have valid : ∀ p ∈ S, p.Prime ∧ 3 ≤ p := by
    intro p hp
    exact ⟨(support p hp).1, (Finset.mem_Icc.mp (interval hp)).1⟩
  have inj : Set.InjOn d (E : Set ℕ) := by
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.balanced_injective hc support balance
  have budget : E.card ≤ 30 * (E.filter (fun q => d q ∉ E ∨ d q % 31 ≠ (1+q) % 31)).card := by
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.residue_budget S valid inj
  exact ⟨inj, budget⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.H2 := by
  intro h1 h2 c hc powerful
  obtain ⟨K, hK⟩ := h1 c hc powerful
  refine ⟨K, ?_⟩
  intro a S b u d E ha hsize interval support balance
  exact hK a S ha hsize interval support balance
    (h2 c hc powerful a S ha hsize interval support balance)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R2
