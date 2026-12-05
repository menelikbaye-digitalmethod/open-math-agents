import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2

open Finset
open scoped BigOperators

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1
open Erdos142 Finset

/-! On the actual high-density residual of #52726, retain a physical block coordinate
in each residue support. A legal lag only crosses a single block boundary. The
original global support is a constant-block special case, but it can fail from
long physical pairs wholly outside the legal lag interval. -/

/-- Finite transfer of a block-screened chart to an actual legal shift. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (Q : ℕ) (Z : ℝ),
    let T := fun s : ℕ => A.filter fun x => x+s∈A ∧ x+2*s∈A
    (∃ (P q : ℕ) (G S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ),
    0 < q ∧ q ≤ Q ∧ Q ≤ P ∧ G⊆range q ∧ G.Nonempty ∧ 1 ≤ Z ∧
    (∀ s∈S, (1+(2*((T s).filter fun x => x%q∉R s (x/P)).card : ℕ) : ℝ) ≤ Z) ∧
    (∀ d ∈ (Icc 1 Q).filter (fun d => (d-1)%q∈G), ∀ s∈S, ∀ b, ∀ a∈R s b,
      (a+d)%q ∉ R s b ∧ (a+d)%q ∉ R s (b+1)) ∧
    (∑ s ∈ Icc 1 4 \ S, ((((T s).card)^2 : ℕ):ℝ)) ≤
      2 * (((Q/q)*G.card : ℕ):ℝ) * (Z-1)) →
    ∃ d : ℕ, 0 < d ∧ d ≤ Q ∧ ∀ s : ℕ, 0 < s → s ≤ 4 →
      1+(A.filter (fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧
        x+d+s∈A ∧ x+d+2*s∈A)).card ≤ Z

/-- The remaining exact first-crossing inputs have no block-screened chart. -/
def H2 : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ m n : ℕ, 2000000 ≤ n →
    2 ^ m * r 3 n = n → (∀ j, 0 < j → j < n → j < 2 ^ m * r 3 j) →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 →
      n ^ 2 ≤ 4 * A.card ^ 3 →
      4 * ((n / 1000000 : ℕ) : ℝ) * ((n : ℝ) * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)) <
        ((n / 1000000 + ∑ i ∈ Icc 1 4,
          ((A.filter fun x => x + i ∈ A ∧ x + 2 * i ∈ A).card) ^ 2 : ℕ) : ℝ) →
      let Q := n / 1000000
      let Z := D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)
      let T := fun s : ℕ => A.filter fun x => x+s∈A ∧ x+2*s∈A
      ¬ (∃ (P q : ℕ) (G S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ),
    0 < q ∧ q ≤ Q ∧ Q ≤ P ∧ G⊆range q ∧ G.Nonempty ∧ 1 ≤ Z ∧
    (∀ s∈S, (1+(2*((T s).filter fun x => x%q∉R s (x/P)).card : ℕ) : ℝ) ≤ Z) ∧
    (∀ d ∈ (Icc 1 Q).filter (fun d => (d-1)%q∈G), ∀ s∈S, ∀ b, ∀ a∈R s b,
      (a+d)%q ∉ R s b ∧ (a+d)%q ∉ R s (b+1)) ∧
    (∑ s ∈ Icc 1 4 \ S, ((((T s).card)^2 : ℕ):ℝ)) ≤
      2 * (((Q/q)*G.card : ℕ):ℝ) * (Z-1)) →
      ∃ d : ℕ, 0 < d ∧ d ≤ n / 1000000 ∧
        ∀ s : ℕ, 0 < s → s ≤ 4 →
        (1 + ((A.filter fun x => x + s ∈ A ∧ x + 2 * s ∈ A ∧ x + d ∈ A ∧
          x + d + s ∈ A ∧ x + d + 2 * s ∈ A).card : ℝ)) ≤ D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2.H2 := by
  classical
  rintro hfinite ⟨δ,D,hδ,hD,hresidual⟩
  refine ⟨δ,D,hδ,hD,?_⟩
  intro m n hlarge hcross hfirst A hA hfree hdense hrich
  dsimp only
  intro _hglobal
  let Q := n / 1000000
  let Z := D * n * ((1 : ℝ) / 2 ^ m) ^ (1 + δ)
  let T := fun s : ℕ => A.filter fun x => x+s∈A ∧ x+2*s∈A
  by_cases hscreen : ∃ (P q : ℕ) (G S : Finset ℕ) (R : ℕ → ℕ → Finset ℕ),
    0 < q ∧ q ≤ Q ∧ Q ≤ P ∧ G⊆range q ∧ G.Nonempty ∧ 1 ≤ Z ∧
    (∀ s∈S, (1+(2*((T s).filter fun x => x%q∉R s (x/P)).card : ℕ) : ℝ) ≤ Z) ∧
    (∀ d ∈ (Icc 1 Q).filter (fun d => (d-1)%q∈G), ∀ s∈S, ∀ b, ∀ a∈R s b,
      (a+d)%q ∉ R s b ∧ (a+d)%q ∉ R s (b+1)) ∧
    (∑ s ∈ Icc 1 4 \ S, ((((T s).card)^2 : ℕ):ℝ)) ≤
      2 * (((Q/q)*G.card : ℕ):ℝ) * (Z-1)
  · exact hfinite A (n / 1000000) _ hscreen
  · exact hresidual m n hlarge hcross hfirst A hA hfree hdense hrich hscreen

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1
