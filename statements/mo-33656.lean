import Mathlib.Order.Basic

/-!
# Does the category of pro-pointed sets have a generator?

Source: https://mathoverflow.net/questions/33656
Credit: @yhay81

In a pointed category, an object `G` is called a generator if for every nonzero object `X`
there is a nonzero morphism `G → X`. The question asks whether the category `Pro-Set_*` of
pro-objects in pointed sets (cofiltered diagrams of pointed sets, equivalently contravariant
diagrams indexed by nonempty directed preorders, with `Hom(G, X) = lim_j colim_i Hom_*(G_i, X_j)`)
has a generator.

Stated here directly in terms of nonempty directed preorders `(I, ≤)` and diagrams of pointed
sets `(G_i, pt_i)` with basepoint-preserving transition maps `tr : i ≤ i' → G i' → G i`
satisfying functoriality (`tr le_rfl = id` and `tr h₁ ∘ tr h₂ = tr (le_trans h₁ h₂)`).
An object `X` is nonzero when it is not pro-isomorphic to the one-point diagram, i.e., there
is an index `j` such that for every `j' ≥ j` the transition map `X j' → X j` is not constant
at the basepoint. A pro-morphism `G → X` (given by `idx : J → I` and pointed maps
`f j : G (idx j) → X j` compatible up to further transition maps in `G`) is nonzero when for
some `j` no further transition map in `G` kills `f j`.

Not stated here: the follow-up question for general pointed categories `Pro-C` (which is
already answered negatively by the `C = Set_*` case, since `Set_*` has a two-point generator).
-/

namespace OMA.S_mo_33656

theorem main :
    ∃ (I : Type) (_ : Preorder I),
      Nonempty I ∧
      (∀ i₁ i₂ : I, ∃ i₃ : I, i₁ ≤ i₃ ∧ i₂ ≤ i₃) ∧
      ∃ (G : I → Type) (ptG : ∀ i, G i) (trG : ∀ {i₁ i₂ : I}, i₁ ≤ i₂ → G i₂ → G i₁),
        (∀ i x, trG (le_refl i) x = x) ∧
        (∀ {i₁ i₂ i₃} (h₁ : i₁ ≤ i₂) (h₂ : i₂ ≤ i₃) x,
          trG h₁ (trG h₂ x) = trG (le_trans h₁ h₂) x) ∧
        (∀ {i₁ i₂} (h : i₁ ≤ i₂), trG h (ptG i₂) = ptG i₁) ∧
        ∀ (J : Type) (_ : Preorder J),
          Nonempty J →
          (∀ j₁ j₂ : J, ∃ j₃ : J, j₁ ≤ j₃ ∧ j₂ ≤ j₃) →
          ∀ (X : J → Type) (ptX : ∀ j, X j) (trX : ∀ {j₁ j₂ : J}, j₁ ≤ j₂ → X j₂ → X j₁),
            (∀ j x, trX (le_refl j) x = x) →
            (∀ {j₁ j₂ j₃} (h₁ : j₁ ≤ j₂) (h₂ : j₂ ≤ j₃) x,
              trX h₁ (trX h₂ x) = trX (le_trans h₁ h₂) x) →
            (∀ {j₁ j₂} (h : j₁ ≤ j₂), trX h (ptX j₂) = ptX j₁) →
            (∃ j : J, ∀ j' (h : j ≤ j'), ∃ x : X j', trX h x ≠ ptX j) →
            ∃ (idx : J → I) (f : ∀ j, G (idx j) → X j),
              (∀ j, f j (ptG (idx j)) = ptX j) ∧
              (∀ {j₁ j₂} (hj : j₁ ≤ j₂),
                ∃ (i : I) (h₁ : idx j₁ ≤ i) (h₂ : idx j₂ ≤ i),
                  ∀ z : G i, trX hj (f j₂ (trG h₂ z)) = f j₁ (trG h₁ z)) ∧
              (∃ j : J, ∀ i (h : idx j ≤ i), ∃ z : G i, f j (trG h z) ≠ ptX j) := by
  sorry

end OMA.S_mo_33656
