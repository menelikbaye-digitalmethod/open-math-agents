import Mathlib

/-!
# Allocation of $\mathbb R^2$

Source: https://mathoverflow.net/questions/448829
Credit: @isaiahadams7

The post asks:
'Let $z_1,\ldots,z_n$ be $n\ge 1$ distinct points of $\mathbb R^2$. Define the potential function
$U: \mathbb R^2 \to\mathbb R$ by $$U(x):=\sum_{1\le i\le n} \log(|x-z_i|),$$ where $|\cdot|$ denotes the
Euclidean norm. Denote by $F$ be the negative gradient of $U$, i.e.
$$F(x):=-\nabla U(x)=-\sum_{1\le i\le n} \frac{x-z_i}{|x-z_i|^2}.$$
For any $x\in\mathbb R^2$ that is different from $z_1,\ldots,z_n$, define the integral curve
$Y\equiv Y_x$ by $Y(0)=x$ and $$\frac{dY(t)}{dt}=F(Y(t)),\quad \forall t\ge 0.$$
By standard results about flows on vector fields, the curve $Y$ can be defined over some maximal domain
$[0,\tau\equiv \tau_x)$ with $0<\tau\le \infty$. Can we prove for almost every $x\in\mathbb R^2$
$$\lim_{t\uparrow\tau} Y(t) \mbox{ exists and belongs to } \{z_1,\ldots,z_n\}?$$'

`main` states: for every `n ≥ 1` and every injective family `z : Fin n → ℝ²`, for Lebesgue almost every
`x`, every maximal integral curve `Y` of `F` on `[0, τ)` starting at `x` converges, as `t ↑ τ`, to one
of the points `z i`. The closing remark of the post about the partition `V_1, ..., V_n` and the
worked case `n = 1` are not separate questions and are not stated.

Reading choices:
* `ℝ²` is `EuclideanSpace ℝ (Fin 2)` with its Euclidean norm and its Lebesgue measure `volume`;
  `almost every` is with respect to `volume`.
* `F` is given by the explicit formula of the post (the potential `U` is not needed to state the
  question). At a point `z i` the Lean formula has a junk term `0`, so an integral curve is required to
  stay in the domain `ℝ² \ {z_1, ..., z_n}` of the vector field at all times of `[0, τ)`.
* The end time `τ` is an `EReal` with `0 < τ`, so `τ = ⊤` is allowed, as in `0 < τ ≤ ∞`. The curve is
  a function `Y : ℝ → ℝ²` of which only the values on `[0, τ)` matter. The equation `dY/dt = F(Y(t))`
  is `HasDerivWithinAt Y (F (Y t)) (Set.Ici 0) t`: the usual derivative at `t > 0` and the right
  derivative at `t = 0`.
* `maximal domain`: an integral curve from `x` on `[0, τ)` is maximal when no integral curve from `x`
  is defined on a longer interval `[0, τ')`, `τ < τ'`. By uniqueness of solutions (the field is locally
  Lipschitz on its domain) this is the usual maximal solution.
* The points `x` among the `z i` (a null set) carry no integral curve, so the claim is vacuous there,
  matching `for any x different from z_1, ..., z_n`.
* `lim_{t ↑ τ} Y(t)` is the limit along `Filter.comap ((↑) : ℝ → EReal) (𝓝[<] τ)`, that is along real
  `t` tending to `τ` from below (for `τ = ⊤` this is `t → ∞`).
* The answer is read as yes: `main` is the claim that for almost every `x` the limit exists and is one
  of the `z i`.

Disclosure: the only answer on the page (by the asker, Fawen90, score 0) claims the opposite for
`n = 2`, asserting that the midpoint equilibrium is asymptotically stable; Iosif Pinelis objects in the
comments (the equilibrium cannot be stable) and says he thinks the conjecture is true but has no proof.
Christian Remling's comments point out the equilibria, which is why the post asks only for almost every
`x`. So the page contains no proof of the statement, and its answer contradicts it.
-/

open MeasureTheory Topology

namespace OMA.S_mo_448829

/-- The vector field `F(x) = - ∑ i, (x - z i) / |x - z i|^2` on the plane, for points `z i`. -/
noncomputable def F {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  -∑ i, (‖x - z i‖ ^ 2)⁻¹ • (x - z i)

/-- `Y` is an integral curve of `F` on `[0, τ)` starting at `x`: `0 < τ`, `Y 0 = x`, and at every real
time `t` with `0 ≤ t < τ` the point `Y t` is none of the `z i` and `Y` has derivative `F (Y t)` at `t`
(right derivative at `t = 0`). -/
def IsIntegralCurve {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (τ : EReal) (Y : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < τ ∧ Y 0 = x ∧ ∀ t : ℝ, 0 ≤ t → (t : EReal) < τ →
    Y t ∉ Set.range z ∧ HasDerivWithinAt Y (F z (Y t)) (Set.Ici 0) t

/-- `Y` on `[0, τ)` is a maximal integral curve of `F` starting at `x`: it is an integral curve and no
integral curve starting at `x` is defined on a longer interval. -/
def IsMaximalIntegralCurve {n : ℕ} (z : Fin n → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (τ : EReal) (Y : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsIntegralCurve z x τ Y ∧
    ∀ (τ' : EReal) (Y' : ℝ → EuclideanSpace ℝ (Fin 2)), IsIntegralCurve z x τ' Y' → τ' ≤ τ

/-- For `n ≥ 1` distinct points `z i` of the plane and almost every starting point `x`, the maximal
integral curve `Y` of `F` from `x`, defined on `[0, τ)`, has a limit as `t ↑ τ`, and this limit is one
of the points `z i`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ z : Fin n → EuclideanSpace ℝ (Fin 2), Function.Injective z →
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      ∀ (τ : EReal) (Y : ℝ → EuclideanSpace ℝ (Fin 2)), IsMaximalIntegralCurve z x τ Y →
        ∃ i, Filter.Tendsto Y (Filter.comap (fun t : ℝ => (t : EReal)) (𝓝[<] τ)) (𝓝 (z i)) := by
  sorry

end OMA.S_mo_448829
