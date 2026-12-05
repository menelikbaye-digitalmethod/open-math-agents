import Mathlib

/-! # Does There Exist a Planar, Linear, Triodic Tree-Like Continuum?
Source: https://mathoverflow.net/questions/302993
-/
namespace OMA.S_mo_302993
abbrev I := Set.Icc (0 : ℝ) 1
abbrev J := Set.Ico (0 : ℝ) 1
def zeroI : I := ⟨0, by norm_num⟩
def oneI : I := ⟨1, by norm_num⟩
def Arc {Y : Type*} [TopologicalSpace Y] (e : I → Y) : Prop := Continuous e ∧ Function.Injective e
/-- Intrinsic characterization of a finite topological tree: a singleton or a
connected finite union of arcs which is hereditarily unicoherent. -/
def FiniteTree (Y : Type*) [MetricSpace Y] : Prop :=
  Nonempty Y ∧ IsConnected (Set.univ : Set Y) ∧
  ((∃ y : Y, Set.univ = {y}) ∨
    ∃ (n : ℕ) (e : Fin n → I → Y), (∀ i, Arc (e i)) ∧
      (⋃ i, Set.range (e i)) = Set.univ) ∧
  ∀ A B : Set Y, IsCompact A → IsCompact B → IsConnected A → IsConnected B →
    IsPreconnected (A ∩ B)
def Linear (X : Type*) [TopologicalSpace X] : Prop := ∃ f : J → X, Continuous f ∧ Function.Bijective f
def Triodic (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ (p : X) (a : Fin 3 → I → X),
    (∀ i, Arc (a i) ∧ a i zeroI = p) ∧
    ∀ i j, i ≠ j → Set.range (a i) ∩ Set.range (a j) = {p}
/-- Arbitrarily small fibers, equivalently a sequence of surjections with
maximum fiber diameter tending to zero. -/
def TreeLike (X : Type) [MetricSpace X] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (Y : Type) (m : MetricSpace Y) (f : X → Y),
    @FiniteTree Y m ∧ Continuous f ∧ Function.Surjective f ∧
    ∀ x y, f x = f y → dist x y < ε
theorem main : ¬ ∃ X : Set (ℝ × ℝ), IsCompact X ∧ IsConnected X ∧
    Linear X ∧ Triodic X ∧ TreeLike X := by sorry
end OMA.S_mo_302993
