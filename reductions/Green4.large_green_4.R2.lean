import FormalConjectures.GreensOpenProblems.«4»

-- Reduction Green4.large_green_4.R2 of Ben Green's Open Problem 4 — large green 4
-- Credit: @max-otc
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Keevash, Lifshitz and Minzer, On the largest product-free subsets of the alternating groups,
arXiv:2205.15191, Theorem 1.1.

* H1: every model family `{π | π x ∈ I, π(I) ∩ I = ∅}` is product-free. For `a, b` in the family,
  `b x ∈ I` and `a(I) ∩ I = ∅` give `(a b) x ∉ I`.
* H2: for large `n`, every product-free subset of `A_n` of maximum size lies inside a model family
  or inside the image of one under inversion (the stability and exactness part of Theorem 1.1).
* `main`: inversion keeps product-freeness, so the model family that contains `S` is product-free
  and at most as large as `S`; a finite set contained in a set of at most its size is that set.
-/

namespace OMA.R_Green4_large_green_4_R2

open Filter Green4

/-- The model families are product-free. -/
def H1 : Prop :=
  ∀ (n : ℕ) (x : Fin n) (I : Set (Fin n)), ProdFree (extremalFamily x I)

/-- Keevash-Lifshitz-Minzer: a product-free subset of `A_n` of maximum size lies in a model
family or in its image under inversion. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ S : Set (alternatingGroup (Fin n)),
    MaximalFor (ProdFree (M := alternatingGroup (Fin n))) Set.ncard S →
    ∃ (x : Fin n) (I : Set (Fin n)),
      S ⊆ extremalFamily x I ∨ S ⊆ (extremalFamily x I).image (·⁻¹)

lemma prodFree_image_inv {G : Type*} [Group G] {S : Set G} (h : ProdFree S) :
    ProdFree (S.image (·⁻¹)) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ⟨c, hc, hcab⟩
  have hc' : c = b * a := by simpa using congrArg (·⁻¹) hcab
  exact h b hb a ha (hc' ▸ hc)

theorem main : H1 → H2 → type_of% @Green4.large_green_4 := by
  intro h1 h2
  filter_upwards [h2] with n hn
  intro S hS
  have hle : ∀ T : Set (alternatingGroup (Fin n)), ProdFree T → T.ncard ≤ S.ncard := fun T hT =>
    (le_total S.ncard T.ncard).elim (hS.2 hT) id
  obtain ⟨x, I, h⟩ := hn S hS
  refine ⟨x, I, ?_⟩
  rcases h with h | h
  · exact Or.inl (Set.eq_of_subset_of_ncard_le h (hle _ (h1 n x I)))
  · exact Or.inr (Set.eq_of_subset_of_ncard_le h (hle _ (prodFree_image_inv (h1 n x I))))

end OMA.R_Green4_large_green_4_R2
