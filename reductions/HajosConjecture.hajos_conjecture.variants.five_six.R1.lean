import FormalConjectures.Wikipedia.HajosConjecture

/-!
Credit: @LordMike

Hajós' conjecture for k = 5 and k = 6: every graph with chromatic number at least k contains a
subdivision of K_k. Split on whether G contains a k-clique. If it does, the clique itself is a
subdivision of K_k (every edge of K_k maps to one edge of G, with no internal vertices). The
remaining case, a K_k-free graph with chromatic number at least k, is the open problem.
-/

namespace OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R1

open SimpleGraph HajosConjecture

/-- The clique case: G contains a k-clique. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ), k = 5 ∨ k = 6 →
    (k : ℕ∞) ≤ G.chromaticNumber → ¬ G.CliqueFree k →
      ContainsSubdivision (completeGraph (Fin k)) G

/-- The open case: G is K_k-free. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ), k = 5 ∨ k = 6 →
    (k : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree k →
      ContainsSubdivision (completeGraph (Fin k)) G

theorem main : H1 → H2 → type_of% @HajosConjecture.hajos_conjecture.variants.five_six := by
  intro h1 h2 V _ G k hk hχ
  by_cases hc : G.CliqueFree k
  · exact h2 G k hk hχ hc
  · exact h1 G k hk hχ hc

end OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R1
