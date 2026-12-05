import Mathlib

/-! # Diffeological spaces and Sikorski differential spaces
Source: https://mathoverflow.net/questions/323044 -/

namespace OMA.S_mo_323044
open scoped ContDiff
abbrev E (n : ℕ) := Fin n → ℝ
abbrev Family (X : Type) := (X → ℝ) → Prop
abbrev Plots (X : Type) := (n : ℕ) → Set (E n) → (E n → X) → Prop

def IsDiffeology {X : Type} (P : Plots X) : Prop :=
  (∀ n U, IsOpen U → ∀ x : X, P n U (fun _ => x)) ∧
  (∀ n U, IsOpen U → ∀ p q, Set.EqOn p q U → P n U p → P n U q) ∧
  (∀ n m U V, IsOpen U → IsOpen V → ∀ p f,
    Set.MapsTo f V U → ContDiffOn ℝ ∞ f V → P n U p → P m V (p ∘ f)) ∧
  (∀ n U, IsOpen U → ∀ p, (∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ P n V p) → P n U p)

def functions {X : Type} (P : Plots X) : Family X :=
  fun g => ∀ n U, IsOpen U → ∀ p, P n U p → ContDiffOn ℝ ∞ (g ∘ p) U

def plots {X : Type} (F : Family X) : Plots X :=
  fun _ U p => ∀ g, F g → ContDiffOn ℝ ∞ (g ∘ p) U

def functionTopology {X : Type} (F : Family X) : TopologicalSpace X :=
  TopologicalSpace.generateFrom {s | ∃ g, F g ∧ ∃ V : Set ℝ, IsOpen V ∧ s = g ⁻¹' V}

def plotOpen {X : Type} (P : Plots X) (s : Set X) : Prop :=
  ∀ n U, IsOpen U → ∀ p, P n U p → IsOpen (U ∩ p ⁻¹' s)

def IsSikorski {X : Type} (F : Family X) : Prop :=
  (∀ n (f : Fin n → X → ℝ) (h : E n → ℝ), (∀ i, F (f i)) → ContDiff ℝ ∞ h →
    F (fun x => h (fun i => f i x))) ∧
  (∀ g : X → ℝ, (∀ x : X, ∃ V : Set X, (functionTopology F).IsOpen V ∧ x ∈ V ∧
    ∃ f, F f ∧ Set.EqOn g f V) → F g)

theorem main :
    (∀ (X : Type) (P : Plots X), IsDiffeology P → IsSikorski (functions P) ∧
      ∀ s, (functionTopology (functions P)).IsOpen s → plotOpen P s) ∧
    (∀ (X : Type) (F : Family X), IsSikorski F → IsDiffeology (plots F)) ∧
    (∀ (X : Type) (P : Plots X) (F : Family X),
      (∀ g, F g → functions P g) ↔ ∀ n U, IsOpen U → ∀ p, P n U p → plots F n U p) ∧
    (∃ P Q : Plots Bool, IsDiffeology P ∧ IsDiffeology Q ∧ functions P = functions Q ∧
      plotOpen Q {true} ∧ ¬ plotOpen P {true} ∧ ¬ (functionTopology (functions Q)).IsOpen {true}) := by
  sorry

end OMA.S_mo_323044
