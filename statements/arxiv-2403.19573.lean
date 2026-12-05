import Mathlib

/-!
# Stable principal specialization of tree colorings

Source: https://arxiv.org/html/2403.19573, Conjecture 1 and Corollary 18.
The corollary identifies the distinguishing information in the leading
coefficient with the stable principal specialization. The coefficient
at degree d counts proper colorings by positive integers whose sum is d.
All such colors fit in the finite palette from 1 through d + 1.
-/

namespace OMA.S_arxiv_2403_19573

open SimpleGraph

noncomputable def principalCoeff {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : ℕ :=
  Nat.card {c : G.Coloring (Fin (d + 1)) // (∑ v, (c v).val + 1) = d}

theorem main :
    ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      G.IsTree → H.IsTree →
      (∀ d : ℕ, principalCoeff G d = principalCoeff H d) →
      Nonempty (G ≃g H) := by
  sorry

end OMA.S_arxiv_2403_19573
