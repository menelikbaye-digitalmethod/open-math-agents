import OMAStatements.S_arxiv_2003_10499
import Mathlib

open OMA.S_arxiv_2003_10499 CategoryTheory CategoryTheory.Limits

private lemma isSplitMor_iff_vN {C : Type*} [Category* C] [IsIdempotentComplete C]
    {X Y : C} (f : X ⟶ Y) :
    IsSplitMor f ↔ ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  constructor
  · rintro ⟨Z, π, ι, hπ, hι, rfl⟩
    refine ⟨retraction ι ≫ section_ π, ?_⟩
    calc (π ≫ ι) ≫ (retraction ι ≫ section_ π) ≫ (π ≫ ι)
        = π ≫ (ι ≫ retraction ι) ≫ (section_ π ≫ π) ≫ ι := by simp [Category.assoc]
      _ = π ≫ ι := by simp
  · rintro ⟨g, hg⟩
    have hidem : (f ≫ g) ≫ (f ≫ g) = f ≫ g := by
      calc (f ≫ g) ≫ (f ≫ g) = (f ≫ g ≫ f) ≫ g := by simp [Category.assoc]
        _ = f ≫ g := by rw [hg]
    obtain ⟨Z, s, π, hsπ, hπs⟩ := IsIdempotentComplete.idempotents_split X (f ≫ g) hidem
    refine ⟨Z, π, s ≫ f, ⟨⟨s, hsπ⟩⟩, ⟨⟨g ≫ π, ?_⟩⟩, ?_⟩
    · calc (s ≫ f) ≫ (g ≫ π) = s ≫ (f ≫ g) ≫ π := by simp [Category.assoc]
        _ = s ≫ (π ≫ s) ≫ π := by rw [← hπs]
        _ = (s ≫ π) ≫ (s ≫ π) := by simp [Category.assoc]
        _ = 𝟙 Z := by rw [hsπ, Category.id_comp]
    · calc f = f ≫ g ≫ f := hg.symm
        _ = (f ≫ g) ≫ f := by simp [Category.assoc]
        _ = (π ≫ s) ≫ f := by rw [← hπs]
        _ = π ≫ (s ≫ f) := by simp [Category.assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10499.main := by
  intro C _ _ _ _ X₁ X₂ Y₁ Y₂ f₁ f₂
  rw [isSplitMor_iff_vN, isSplitMor_iff_vN, isSplitMor_iff_vN]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨⟨biprod.inl ≫ g ≫ biprod.fst, ?_⟩, ⟨biprod.inr ≫ g ≫ biprod.snd, ?_⟩⟩
    · have h := congrArg (fun m => biprod.inl ≫ m ≫ biprod.fst) hg
      simpa [Category.assoc] using h
    · have h := congrArg (fun m => biprod.inr ≫ m ≫ biprod.snd) hg
      simpa [Category.assoc] using h
  · rintro ⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩
    refine ⟨biprod.map g₁ g₂, ?_⟩
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hg₁, hg₂]
