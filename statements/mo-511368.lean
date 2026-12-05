import Mathlib
/-! # Electrical circuit analysis for non-zero sum games
https://mathoverflow.net/questions/511368

A positive connection: compose selected Nash equilibria of finite bimatrix games
with positive equilibrium payoffs. Each payoff coordinate obeys the resistor laws.
-/
namespace OMA.S_mo_511368
open scoped BigOperators
structure Law (A : Type*) [Fintype A] where
  p : A → ℝ
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1
structure Game (A B : Type*) where
  u : A → B → ℝ
  v : A → B → ℝ
def NE {A B} [Fintype A] [Fintype B] (g : Game A B) (a b : ℝ) : Prop :=
  ∃ (x : Law A) (y : Law B),
    (∀ i, (∑ j, y.p j * g.u i j) ≤ a) ∧
    (∀ i, 0 < x.p i → (∑ j, y.p j * g.u i j) = a) ∧
    (∀ j, (∑ i, x.p i * g.v i j) ≤ b) ∧
    (∀ j, 0 < y.p j → (∑ i, x.p i * g.v i j) = b)
def series {A B C D} (g : Game A B) (h : Game C D) : Game (A × C) (B × D) :=
  ⟨fun i j => g.u i.1 j.1 + h.u i.2 j.2, fun i j => g.v i.1 j.1 + h.v i.2 j.2⟩
def block {A B C D} (f : A → B → ℝ) (k : C → D → ℝ) : A ⊕ C → B ⊕ D → ℝ
  | .inl i, .inl j => f i j
  | .inr i, .inr j => k i j
  | _, _ => 0
def parallel {A B C D} (g : Game A B) (h : Game C D) : Game (A ⊕ C) (B ⊕ D) := ⟨block g.u h.u, block g.v h.v⟩
theorem main : ∀ {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (g : Game A B) (h : Game C D) {a b c d : ℝ}, 0 < a → 0 < b → 0 < c → 0 < d →
    NE g a b → NE h c d → NE (series g h) (a+c) (b+d) ∧
    NE (parallel g h) (a*c/(a+c)) (b*d/(b+d)) := by sorry
end OMA.S_mo_511368
