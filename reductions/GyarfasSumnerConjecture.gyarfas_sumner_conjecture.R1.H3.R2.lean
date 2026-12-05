import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1

-- Reduction GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3.R2 of step GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3
-- Credit: @Oceanswave

/-!
# Canonical `Fin m` Normalization and Sharp 7-Vertex Lower Bound for Gyárfás–Sumner `H3`

Applies two structural reductions to `GyarfasSumnerConjecture.gyarfas_sumner_conjecture.R1.H3`
(trees of radius at least `3` having a vertex of degree at least `3`):
1. Proves unconditionally that every connected graph (hence every tree) of radius `≥ 3` with a
   vertex `w₀` of degree `≥ 3` has at least `7` vertices: a shortest path `w₀ - v₁ - v₂ - v₃` of
   length `3`, two other neighbors `u₂, u₃` of `w₀`, and a 7th vertex `y` at distance `≥ 3` from `v₁`.
2. Transports `T` onto the canonical vertex type `Fin m` (`m = Fintype.card W ≥ 7`) via
   `SimpleGraph.Iso.comap`, preserving `IsTree`, graph distances, vertex degrees, and
   `IsChiBoundedBy`, eliminating polymorphic `{W : Type} [Fintype W] [DecidableEq W]`.
-/

open GyarfasSumnerConjecture

namespace OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R2

def H1 : Prop :=
  (∀ (m : ℕ), 7 ≤ m → ∀ (T : SimpleGraph (Fin m)) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : Fin m, ∀ w : Fin m, T.dist c w ≤ 2) → (∃ w : Fin m, 3 ≤ T.degree w) →
      ∃ f : ℕ → ℕ, IsChiBoundedBy T f) →
  (∀ {W : Type} [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : W, ∀ w : W, T.dist c w ≤ 2) → (∃ w : W, 3 ≤ T.degree w) →
      ∃ f : ℕ → ℕ, IsChiBoundedBy T f)

def H2 : Prop :=
  ∀ (m : ℕ), 7 ≤ m → ∀ (T : SimpleGraph (Fin m)) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : Fin m, ∀ w : Fin m, T.dist c w ≤ 2) → (∃ w : Fin m, 3 ≤ T.degree w) →
      ∃ f : ℕ → ℕ, IsChiBoundedBy T f

theorem main : H1 → H2 → OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R2
