import Mathlib
/-! # Minimal graded projective resolution
https://mathoverflow.net/questions/145812

Counterexample in the representation model of the one-arrow path algebra over ℚ.
The algebra has basis the two trivial paths and the arrow; place all three in degree zero.
Modules are pairs of spaces with one linear map (arrow action between the two idempotent summands).
Since A₊ = 0, the degree-zero strand of a proposed resolution would be exact with zero first differential. Taking this strand preserves projectivity (test lifts against modules concentrated in degree zero).
-/
namespace OMA.S_mo_145812
structure Rep where
  X : ModuleCat.{0} ℚ
  Y : ModuleCat.{0} ℚ
  d : X →ₗ[ℚ] Y
structure Mor (A B : Rep) where
  x : A.X →ₗ[ℚ] B.X
  y : A.Y →ₗ[ℚ] B.Y
  comm : y.comp A.d = B.d.comp x
def Onto {A B : Rep} (f : Mor A B) := Function.Surjective f.x ∧ Function.Surjective f.y
def Proj (P : Rep) := ∀ (A B : Rep) (e : Mor A B), Onto e → ∀ f : Mor P B, ∃ g : Mor P A, e.x.comp g.x = f.x ∧ e.y.comp g.y = f.y
def S : Rep := ⟨ModuleCat.of ℚ ℚ, ModuleCat.of ℚ (Fin 0 → ℚ), 0⟩
/-- All modules have projective dimension at most one, but the finite vertex simple admits no exact projective presentation with image in A₊P. -/
theorem main : (∀ M : Rep, ∃ (K P : Rep) (i : Mor K P) (p : Mor P M), Proj K ∧ Proj P ∧ Onto p ∧ Function.Injective i.x ∧ Function.Injective i.y ∧ LinearMap.range i.x = LinearMap.ker p.x ∧ LinearMap.range i.y = LinearMap.ker p.y) ∧ ¬ ∃ (Q P : Rep) (i : Mor Q P) (p : Mor P S), Proj P ∧ Onto p ∧ i.x = 0 ∧ i.y = 0 ∧ LinearMap.range i.x = LinearMap.ker p.x ∧ LinearMap.range i.y = LinearMap.ker p.y := by sorry
end OMA.S_mo_145812
