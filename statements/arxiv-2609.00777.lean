import Mathlib

/-!
# Information and affine spans of Hecke-augmented prime panels

Shenghao Hua and Chung Pang Mok, *Universal murmuration and Hecke
augmentation*, Proposition 3.1.
https://arxiv.org/abs/2609.00777

The raw panels generate the same sigma-field and share the missing masks.
After mean imputation, replacing each Hecke block by the corresponding powers
preserves the augmented affine span, as does columnwise standardization.
-/

namespace OMA.S_arxiv_2609_00777

abbrev Cell := ℝ ⊕ Unit
def numericMap (f : ℝ → ℝ) : Cell → Cell :=
  Sum.elim (Sum.inl ∘ f) Sum.inr

def observed {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) : Finset Ω :=
  T.filter fun ω => (c ω).isLeft

noncomputable def impute {Ω : Type*} (T : Finset Ω) (c : Ω → Cell) (ω : Ω) : ℝ :=
  (c ω).elim id fun _ =>
    (∑ s ∈ observed T c, (c s).elim id (fun _ => 0)) / (observed T c).card

noncomputable def H₂ (x : ℝ) : ℝ := x ^ 2 - 1
noncomputable def H₃ (x : ℝ) : ℝ := x ^ 3 - 2 * x

def affineSpan {Ω : Type*} (C : Set (Ω → ℝ)) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ (insert 1 C)

theorem main : ∀ {Ω ι J₂ J₃ : Type*} (T : Finset Ω) (X : Ω → ι → Cell)
    (p₂ : J₂ → ι) (p₃ : J₃ → ι),
    (∀ i, (observed T (fun ω => X ω i)).Nonempty) →
    let Z₂ ω j := numericMap H₂ (X ω (p₂ j))
    let Z₃ ω j := numericMap H₃ (X ω (p₃ j))
    let base i := impute T fun ω => X ω i
    let h₂ j := impute T fun ω => Z₂ ω j
    let h₃ j := impute T fun ω => Z₃ ω j
    (MeasurableSpace.comap (fun ω => (X ω, Z₂ ω, Z₃ ω)) inferInstance =
      MeasurableSpace.comap X inferInstance) ∧
    affineSpan (Set.range base ∪ Set.range h₂) =
      affineSpan (Set.range base ∪ Set.range (fun j =>
        impute T fun ω => numericMap (fun x => x ^ 2) (X ω (p₂ j)))) ∧
    affineSpan (Set.range base ∪ Set.range h₃) =
      affineSpan (Set.range base ∪ Set.range (fun j =>
        impute T fun ω => numericMap (fun x => x ^ 3) (X ω (p₃ j)))) ∧
    (∀ (C : ι ⊕ J₂ ⊕ J₃ → Ω → ℝ) (m s : ι ⊕ J₂ ⊕ J₃ → ℝ),
      (∀ j, s j ≠ 0) →
      affineSpan (Set.range (fun j ω => (C j ω - m j) / s j)) = affineSpan (Set.range C)) := by
  sorry

end OMA.S_arxiv_2609_00777
