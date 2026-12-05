import Mathlib

/-! Core for Neumann Laplacians. https://mathoverflow.net/questions/412756 -/
namespace OMA.S_mo_412756
open Filter Topology

def Czero (f : ℝ → ℝ) : Prop := ContinuousOn f (Set.Ici 0) ∧ Tendsto f atTop (𝓝 0)
noncomputable def lap (f : ℝ → ℝ) (x : ℝ) := deriv (deriv f) x / 2

def regular (f : ℝ → ℝ) : Prop := ContDiff ℝ 2 f ∧ deriv f 0 = 0 ∧ Czero f ∧ Czero (lap f)
def graphClosure (P : (ℝ → ℝ) → Prop) (u v : ℝ → ℝ) : Prop :=
  Czero u ∧ Czero v ∧ ∀ ε : ℝ, 0 < ε → ∃ f, P f ∧ ∀ x : ℝ, 0 ≤ x →
    |u x - f x| + |v x - lap f x| < ε

abbrev E (n : ℕ) := Fin (n+1) → ℝ

def half (n : ℕ) : Set (E n) := {x | 0 ≤ x (Fin.last n)}
def cz (n : ℕ) (f : E n → ℝ) : Prop := ContinuousOn f (half n) ∧ ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ half n, R ≤ ‖x‖ → |f x| < ε
noncomputable def coord (n : ℕ) (i : Fin (n+1)) (f : E n → ℝ) (x : E n) := fderiv ℝ f x (Pi.single i 1)
noncomputable def lapN (n : ℕ) (f : E n → ℝ) (x : E n) := (∑ i, coord n i (coord n i f) x) / 2

def regN (n : ℕ) (f : E n → ℝ) : Prop := ContDiff ℝ 2 f ∧ cz n f ∧ cz n (lapN n f) ∧ ∀ x : E n, x (Fin.last n) = 0 → coord n (Fin.last n) f x = 0

def graphN (n : ℕ) (P : (E n → ℝ) → Prop) (u v : E n → ℝ) : Prop := cz n u ∧ cz n v ∧ ∀ ε : ℝ, 0 < ε → ∃ f, P f ∧ ∀ x ∈ half n, |u x - f x| + |v x - lapN n f x| < ε

/-- The graph-density question in dimension n+1. In one dimension use the scalar coordinate. The known regular core specifies the generator graph. -/
def coreQuestion : ℕ → Prop
  | 0 => ∀ u v, graphClosure regular u v → graphClosure (fun f => regular f ∧ deriv (deriv f) 0 = 0) u v
  | n+1 => ∀ u v, graphN (n+1) (regN (n+1)) u v → graphN (n+1) (fun f => regN (n+1) f ∧ ∀ x : E (n+1), x (Fin.last (n+1)) = 0 → coord (n+1) (Fin.last (n+1)) (coord (n+1) (Fin.last (n+1)) f) x = 0) u v

theorem main : ∀ n : ℕ, coreQuestion n := by sorry

end OMA.S_mo_412756
