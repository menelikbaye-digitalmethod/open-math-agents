import Mathlib
/-! # Is there an analog of Gleason's slice theorem in the diffeological setting?
https://mathoverflow.net/questions/499935

A concrete counterexample is given below.  The predicates Plot and QPlot are the
(plot-generated) diffeology on X and the quotient diffeology on Bool; the
remaining definitions explicitly record the compact discrete group action,
its freeness, and the subduction property of the orbit map.
-/
namespace OMA.S_mo_499935
abbrev X := Bool × Bool
def next (x : X) : X := (!x.1, if x.1 then !x.2 else x.2)
noncomputable def jump (x : X) (t : ℝ) : X := if t = 0 then x else next x
abbrev E (n : ℕ) := Fin n → ℝ
def Plot {n : ℕ} (U : Set (E n)) (p : E n → X) : Prop := ∀ a ∈ U, ∃ V : Set (E n), IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ ((∃ x, ∀ t ∈ V, p t = x) ∨ ∃ x f, ContDiffOn ℝ (⊤ : ℕ∞) f V ∧ ∀ t ∈ V, p t = jump x (f t))
def act (g : Bool) (x : X) : X := (x.1, Bool.xor x.2 g)
def q (x : X) : Bool := x.1
def QPlot {n : ℕ} (U : Set (E n)) (p : E n → Bool) : Prop := ∀ a ∈ U, ∃ V : Set (E n), IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ ∃ r, Plot V r ∧ ∀ t ∈ V, q (r t) = p t
def SmoothAction : Prop := ∀ g n (U : Set (E n)) p, Plot U p → Plot U (fun t => act g (p t))
def FreeAction : Prop := ∀ g x, act g x = x → g = false
def OrbitQuotient : Prop := (∀ g x, q (act g x) = q x) ∧ (∀ x y, q x = q y → ∃ g, act g x = y)
def Subduction : Prop := ∀ n (U : Set (E n)) p, QPlot U p → ∀ a ∈ U, ∃ V : Set (E n), IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ ∃ r, Plot V r ∧ ∀ t ∈ V, q (r t) = p t
def LocalSection : Prop := ∃ W : Set Bool, false ∈ W ∧ (∀ n (U : Set (E n)), IsOpen U → ∀ p, QPlot U p → IsOpen (U ∩ p ⁻¹' W)) ∧ ∃ s : Bool → X, (∀ b ∈ W, q (s b) = b) ∧ ∀ n (U : Set (E n)), IsOpen U → ∀ p, QPlot U p → (∀ t ∈ U, p t ∈ W) → Plot U (s ∘ p)
theorem main : SmoothAction ∧ FreeAction ∧ OrbitQuotient ∧ Subduction ∧ ¬ LocalSection := by sorry
end OMA.S_mo_499935
