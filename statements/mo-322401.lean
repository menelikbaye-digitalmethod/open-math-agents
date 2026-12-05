import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Data.EReal.Basic

/-!
# Moreau's Characterization of the Image of the Proximal Operator on a Hilbert Space

Source: https://mathoverflow.net/questions/322401

The question asks:
  Let $\Gamma_0$ denote the set of lower-semi-continuous convex functionals on a Hilbert space $H$.
  What exactly is the image of $\Gamma_0$ under the proximal operator
  $$f \mapsto \left[\operatorname{argmin}_{h \in H} \|x - h\|_H^2 + \frac{1}{2} f(h)\right]?$$

This is answered completely by Moreau's 1965 characterization theorem (*Proximité et dualité dans
un espace hilbertien*, Bull. Soc. Math. France 93 (1965), 273–299): a map $P : H \to H$ lies in
the image of $\Gamma_0(H)$ under the proximal operator if and only if $P$ is firmly nonexpansive
and is the gradient of a convex potential $\psi : H \to \mathbb{R}$, equivalently if and only if
$P$ is firmly nonexpansive and cyclically monotone.

Reading choices:
* $H$ is a real Hilbert space (`[NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`).
* $\Gamma_0(H)$ (`IsProperLscConvex`) is the class of proper, lower semicontinuous, convex
  extended-real functionals $f : H \to \mathrm{EReal}$: $f$ never takes $-\infty$, takes at least
  one finite value, is lower semicontinuous, and has a convex epigraph
  $\{(x, r) \in H \times \mathbb{R} \mid f(x) \le r\}$.
* The proximal operator is formalized with the standard Moreau normalization
  $h \mapsto f(h) + \frac{1}{2} \|x - h\|^2$ (`IsProxOf f P`). The MO post's scaling
  $\|x - h\|^2 + \frac{1}{2} f(h) = 2\bigl(\frac{1}{4} f(h) + \frac{1}{2} \|x - h\|^2\bigr)$
  has the exact same image on $\Gamma_0(H)$, since $\Gamma_0(H)$ is closed under multiplication
  by $1/4$.
* `main` states:
  1. Well-definedness and uniqueness: every $f \in \Gamma_0(H)$ admits a unique proximal operator.
  2. Moreau's 3-way equivalence characterizing the image of $\Gamma_0(H)$ under `prox`.
  3. Strict necessity of cyclical monotonicity: on $\mathbb{R}^2$, the linear map
     $R(x_0, x_1) = ((x_0 - x_1)/2, (x_0 + x_1)/2)$ is firmly nonexpansive yet not cyclically
     monotone, hence not in the image of $\Gamma_0(\mathbb{R}^2)$.
-/

namespace OMA.S_mo_322401

/-- The class `Γ₀(H)` of proper, lower semicontinuous, convex extended-real functionals on a real
inner product space `H`, using epigraph convexity. -/
def IsProperLscConvex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ (∃ x₀, f x₀ ≠ ⊤) ∧ LowerSemicontinuous f ∧
    Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- `P` is the proximal operator of `f`: for every `x`, `P x` is a finite-valued minimizer of
`h ↦ f h + (1 / 2) * ‖x - h‖ ^ 2`. -/
def IsProxOf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (P : H → H) : Prop :=
  ∀ x : H, f (P x) ≠ ⊤ ∧
    ∀ h : H, f (P x) + (((1 / 2 : ℝ) * ‖x - P x‖ ^ 2 : ℝ) : EReal) ≤
      f h + (((1 / 2 : ℝ) * ‖x - h‖ ^ 2 : ℝ) : EReal)

/-- `P` is firmly nonexpansive: `‖P x - P y‖ ^ 2 ≤ ⟨x - y, P x - P y⟩` for all `x, y`. -/
def IsFirmlyNonexpansive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H) : Prop :=
  ∀ x y : H, ‖P x - P y‖ ^ 2 ≤ @inner ℝ H _ (x - y) (P x - P y)

/-- `P` is cyclically monotone: for every finite cycle `x₀, …, xₘ`,
`∑ i, ⟨P (xᵢ), xᵢ - xᵢ₊₁⟩ ≥ 0` (indices modulo `m + 1`). -/
def IsCyclicallyMonotone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H) : Prop :=
  ∀ (m : ℕ) (x : Fin (m + 1) → H),
    0 ≤ ∑ i : Fin (m + 1),
      @inner ℝ H _ (P (x i)) (x i - x ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩)

/-- `P` is the Fréchet gradient of a convex potential `ψ : H → ℝ`. -/
def IsConvexGrad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H → H) : Prop :=
  ∃ ψ : H → ℝ, ConvexOn ℝ Set.univ ψ ∧ ∀ x : H, HasFDerivAt ψ (innerSL ℝ (P x)) x

/-- The 2D linear map `R(x₀, x₁) = ((x₀ - x₁) / 2, (x₀ + x₁) / 2)` demonstrating that firm
nonexpansiveness alone does not imply cyclical monotonicity or membership in the image of `prox`. -/
noncomputable def rotHalf (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(x 0 - x 1) / 2, (x 0 + x 1) / 2]

theorem main :
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (f : H → EReal), IsProperLscConvex f → ∃! P : H → H, IsProxOf f P) ∧
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (P : H → H),
      ((∃ f : H → EReal, IsProperLscConvex f ∧ IsProxOf f P) ↔
        (IsFirmlyNonexpansive P ∧ IsConvexGrad P)) ∧
      ((IsFirmlyNonexpansive P ∧ IsConvexGrad P) ↔
        (IsFirmlyNonexpansive P ∧ IsCyclicallyMonotone P))) ∧
    (IsFirmlyNonexpansive rotHalf ∧ ¬ IsCyclicallyMonotone rotHalf ∧
      ¬ ∃ f : EuclideanSpace ℝ (Fin 2) → EReal, IsProperLscConvex f ∧ IsProxOf f rotHalf) := by
  sorry

end OMA.S_mo_322401
