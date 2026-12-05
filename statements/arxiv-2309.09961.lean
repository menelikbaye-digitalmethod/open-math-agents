import Mathlib

/-!
# Tight bounds on straightforward stepsize patterns (arXiv 2309.09961)

Grimmer, Shu, Wang, *Accelerated Gradient Descent via Long Steps*, Section 3.3,
two proven results of the paper:

* Theorem: “For $t=1$, no straightforward pattern has $\sum_{i=0}^{t-1}\mathfrak{h}_i\geq 2$.”
* Theorem: “For $t=3$, no symmetric straightforward pattern has
  $\sum_{i=0}^{t-1}\mathfrak{h}_i\geq 8$.”

Definition (Section 2.2): “Grimmer proposed considering stepsize patterns where this
worst-case function is bounded above by
$p_{L,D}(\delta) \leq \delta - \frac{\sum_{i=0}^{t-1} \mathfrak{h}_i}{LD^2}\delta^2$
for all $\delta \in [0, LD^2\Delta]$ for some $\Delta>0$. Any stepsize pattern
$\mathfrak{h}\in\mathbb{R}^t$ where this holds is called straightforward with parameter
$\Delta$.”  Here $p_{L,D}(\delta)$ is the maximum of $f(x_t)-f(x_\star)$ over convex
$L$-smooth $f$ on $\mathbb{R}^n$ with $\|x_0-x_\star\|_2\le D$,
$f(x_0)-f(x_\star)\le\delta$, $\nabla f(x_\star)=0$ and
$x_{i+1}=x_i-\frac{\mathfrak{h}_i}{L}\nabla f(x_i)$; the maximum is unfolded below
into a bound on every instance.  Stepsize entries are arbitrary reals; a symmetric
pattern for $t=3$ is $(a,b,a)$.
-/

namespace OMA.S_arxiv_2309_09961

/-- The Euclidean space `ℝ^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `f` is convex and `L`-smooth: differentiable with `L`-Lipschitz gradient. -/
def IsSmoothConvex {n : ℕ} (L : ℝ) (f : E n → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
    ∀ x y : E n, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

/-- Gradient descent with stepsize pattern `h ∈ ℝ^t`: `x_{i+1} = x_i - (h_i / L) ∇f(x_i)`. -/
noncomputable def gdIter {n t : ℕ} (f : E n → ℝ) (L : ℝ) (h : Fin t → ℝ) (x₀ : E n) : ℕ → E n
  | 0 => x₀
  | k + 1 =>
    if hk : k < t then gdIter f L h x₀ k - (h ⟨k, hk⟩ / L) • gradient f (gdIter f L h x₀ k)
    else gdIter f L h x₀ k

/-- `h` is straightforward with parameter `Δ`. -/
def StraightforwardWith {t : ℕ} (h : Fin t → ℝ) (Δ : ℝ) : Prop :=
  ∀ L D : ℝ, 0 < L → 0 < D → ∀ δ ∈ Set.Icc (0 : ℝ) (L * D ^ 2 * Δ),
    ∀ (n : ℕ) (f : E n → ℝ) (x₀ xs : E n), IsSmoothConvex L f → ‖x₀ - xs‖ ≤ D →
      f x₀ - f xs ≤ δ → gradient f xs = 0 →
        f (gdIter f L h x₀ t) - f xs ≤ δ - (∑ i, h i) / (L * D ^ 2) * δ ^ 2

/-- `h` is straightforward. -/
def Straightforward {t : ℕ} (h : Fin t → ℝ) : Prop :=
  ∃ Δ > 0, StraightforwardWith h Δ

theorem main :
    (∀ h : Fin 1 → ℝ, Straightforward h → ∑ i, h i < 2) ∧
    (∀ a b : ℝ, Straightforward ![a, b, a] → 2 * a + b < 8) := by
  sorry

end OMA.S_arxiv_2309_09961
