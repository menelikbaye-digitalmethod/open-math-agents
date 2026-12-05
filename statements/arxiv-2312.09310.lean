import Mathlib

/-! Source: Betti et al., arXiv:2312.09310, Section 4, equations (15)–(16)
and Remark 3. We read stability of the state in the ordinary Lyapunov sense
at a closed-loop equilibrium, with the randomly initialized parameter fixed
at its chosen value. The time variable starts at zero. -/
namespace OMA.S_arxiv_2312_09310

open RealInnerProductSpace
open scoped ContDiff

variable {E P U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [FiniteDimensional ℝ P]

/-- A scalar output of a finite feed-forward computation with affine layers,
trainable scalar weights and smooth scalar activations. -/
inductive Neuron : (E → P → ℝ) → Prop where
  | input (l : E →L[ℝ] ℝ) : Neuron (fun x _ => l x)
  | const (c : ℝ) : Neuron (fun _ _ => c)
  | add {f g} : Neuron f → Neuron g → Neuron (fun x w => f x w + g x w)
  | scale {f} (c : ℝ) : Neuron f → Neuron (fun x w => c * f x w)
  | weight {f} (l : P →L[ℝ] ℝ) : Neuron f → Neuron (fun x w => l w * f x w)
  | activation {f} (σ : ℝ → ℝ) : ContDiff ℝ ∞ σ → Neuron f → Neuron (fun x w => σ (f x w))

def Run (H : ℝ → E → E → ℝ) (μ : E → P → E) (ε : ℝ) (x : ℝ → E) (θ : ℝ → P) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    let p := μ (x t) (θ t)
    let v := gradient (H t (x t)) p
    let loss := fun φ : P =>
      ‖fderiv ℝ (fun y => μ y (θ t)) (x t) v +
        fderiv ℝ (μ (x t)) (θ t) φ + gradient (fun y => H t y p) (x t)‖ ^ 2 / 2 +
        ε * ‖φ‖ ^ 2 / 2
    HasDerivAt x v t ∧ ∃ d : P, HasDerivAt θ (-d) t ∧ ∀ φ, loss d ≤ loss φ

theorem main : ∀ (E P U : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [FiniteDimensional ℝ P] (f : ℝ → E → U → E) (cost : ℝ → E → U → ℝ)
    (H : ℝ → E → E → ℝ) (μ : E → P → E) (ε : ℝ), 0 ≤ ε →
    (∀ t x p, IsLeast (Set.range (fun u => inner ℝ p (f t x u) + cost t x u)) (H t x p)) →
    (∀ t, ContDiff ℝ ∞ (fun z : E × E => H t z.1 z.2)) →
    (∀ l : E →L[ℝ] ℝ, Neuron (fun x w => l (μ x w))) →
    ∀ z : E, ∀ w : P, Run H μ ε (fun _ => z) (fun _ => w) →
    ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧ ∀ x θ, Run H μ ε x θ →
      ‖x 0 - z‖ < b → θ 0 = w → ∀ t : ℝ, 0 ≤ t → ‖x t - z‖ < a := by sorry

end OMA.S_arxiv_2312_09310
