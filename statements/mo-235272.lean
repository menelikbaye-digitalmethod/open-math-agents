import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Algebra.Group.AddTorsor

/-! yada, “Properties of convergence at points of continuity”, MathOverflow
235272, https://mathoverflow.net/questions/235272 (2016). The first question
asks about vector-space compatibility of the convergence on the larger space
J of càdlàg real functions on [0,∞), extending the definition first given on
distribution functions. Addition fails to preserve this sequential
convergence. We also characterize exactly the pairs at which it does preserve
convergence. This does not assert that the
relation is topological, or address the separate locally uniform variant.
Formalization by AndrewG179. -/
namespace OMA.S_mo_235272
open Set Filter Topology

abbrev Path := NNReal → ℝ

def InJ (f : Path) : Prop :=
  (∀ t, ContinuousWithinAt f (Ici t) t) ∧
    ∀ t > 0, ∃ l : ℝ, Tendsto f (𝓝[<] t) (𝓝 l)

def Converges (u : ℕ → Path) (f : Path) : Prop :=
  ∀ t, ContinuousAt f t → Tendsto (fun n => u n t) atTop (𝓝 (f t))

def AdditionPreservesAt (f g : Path) : Prop :=
  ∀ (u v : ℕ → Path), (∀ n, InJ (u n)) → (∀ n, InJ (v n)) →
    Converges u f → Converges v g → Converges (fun n => u n + v n) (f + g)

theorem main : (¬ ∀ (f g : Path), InJ f → InJ g → AdditionPreservesAt f g) ∧
    ∀ (f g : Path), InJ f → InJ g → (AdditionPreservesAt f g ↔
      ∀ t, ContinuousAt (f + g) t → ContinuousAt f t ∧ ContinuousAt g t) := by
  sorry

end OMA.S_mo_235272
