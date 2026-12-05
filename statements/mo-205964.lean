import Mathlib

/-!
# Morse index in variational calculus

Source: https://mathoverflow.net/questions/205964
Credit: @xor2k

The question (MathOverflow 205964) reads:
  Let $f(t,x,v)$ be a smooth function on $\mathbb{R}\times \mathbb{R}^n\times \mathbb{R}^n$,
  $\mathcal{C}_{x,y}$ be the set of smooth paths $c:[0,1]\to \mathbb{R}^n$ with $c(0)=x,c(1)=y$,
  $E(c)$ be a functional on $\mathcal{C}_{x,y}$ given by $E(c)=\int_0^1 f(t,c(t),\dot c(t)) dt$.
  A path $c$ is critical, if the derivative of $E$ at $c$ is zero: $D_cE(\delta c)=0$ for all
  variations $\delta c\in T_c \mathcal{C}_{x,y}$ fixing the two endpoints. We consider the second
  derivative of $E$ at critical paths: $D^2_cE$, which is a symmetric bilinear form on
  $T_c \mathcal{C}_{x,y}$.
  The Morse index $i(c)$ of $c$ is defined as the supremum of $\dim L$, where $L$ is a linear
  subspace of $T_c \mathcal{C}_{x,y}$ on which $D^2_cE$ is negative definite.
  The index $i(c)$ may not be finite, since $\mathcal{C}_{x,y}$ is infinite dimensional. There is
  a sufficient condition. That is, let $H=\partial_v^2 f$ be the Hessian matrix of $f$ with
  respect to the second variable $v$.
  - If $H(t,c(t),\dot c(t))$ is positive definite for all $t\in[0,1]$, then $i(c)$ is finite.
  This proposition can be found in Professor Duistermaat's paper [...]. I am not familiar with
  this and couldn't follow his argument.
  How would you prove this property? I also want to know if there are some standard references
  for this proposition.

What is stated: the proposition of the bullet, whose proof the asker requests: for a critical
path `c`, if `H(t, c(t), c'(t))` is positive definite for all `t` in `[0,1]`, then `i(c)` is
finite. The request for standard references is not a mathematical claim and is not stated. The
page had no answers in the public data dump of April 2024 (later answers and edits were not seen).

Reading choices:
* `ℝ^n` is `Fin n → ℝ`, every `n : ℕ` (also `n = 0`); `f` is a function on the product
  `ℝ × (Fin n → ℝ) × (Fin n → ℝ)`; smooth is `ContDiff ℝ ∞` (infinitely differentiable). These
  notions and all derivatives used below do not depend on the choice of the norm.
* Paths and variations are smooth functions defined on all of `ℝ`, of which only the restriction
  to `[0,1]` enters `E`. A smooth path on `[0,1]` is the restriction of such a function. The
  values outside `[0,1]` do not change the index: a variation that vanishes on `[0,1]` has second
  variation `0`, so a subspace on which the form is negative definite contains no such variation
  except `0`, and restriction to `[0,1]` is injective on it.
* The endpoints are `x = c 0` and `y = c 1` (no condition). The tangent space `T_c C_{x,y}` is
  the space of variations fixing the two endpoints: smooth `h` with `h 0 = 0` and `h 1 = 0`
  (`IsVariation`), and `c + s • h` is again a path from `x` to `y`.
* The derivative and the second derivative of `E` at `c` are taken literally as derivatives along
  lines, not by an explicit integral formula: `D_cE(h)` is the derivative of `s ↦ E(c + s h)` at
  `s = 0` and `D²_cE(h, h)` is the second derivative of `s ↦ E(c + s h)` at `s = 0`
  (`secondVariation`). Negative definite on `L` means `D²_cE(h, h) < 0` for every nonzero `h` in
  `L`; only the values of the symmetric bilinear form on the diagonal enter this.
* `c` is critical (`IsCritical`): `D_cE(h) = 0` for all variations `h`. The hypothesis is kept
  because the question defines the index at critical paths; the proof filed with this statement
  does not use it.
* The Hessian matrix `H = ∂_v² f` at `(t, x, v)` has the entries `∂_{v_i} ∂_{v_j} f (t, x, v)`,
  written with the Frechet derivative of the Frechet derivative of `u ↦ f (t, x, u)` applied to
  the standard basis vectors (`hessV`); positive definite is `Matrix.PosDef` (symmetric, and
  `xᵀ H x > 0` for all nonzero `x`), required for all `t` in `Set.Icc 0 1`.
* `i(c)` is finite: the supremum of `dim L` is finite, that is, there is a natural number `N`
  such that every linear subspace `L` of the function space that lies in `T_c C_{x,y}` and on
  which the second derivative is negative definite has dimension (`Module.rank`, a cardinal) at
  most `N`.
-/

namespace OMA.S_mo_205964

open scoped ContDiff

/-- The functional `E(c) = ∫_0^1 f(t, c(t), c'(t)) dt`. -/
noncomputable def E {n : ℕ} (f : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (c : ℝ → Fin n → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (t, c t, deriv c t)

/-- A variation fixing the two endpoints: a smooth `h` with `h(0) = 0 = h(1)`. -/
def IsVariation {n : ℕ} (h : ℝ → Fin n → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ h 1 = 0

/-- `c` is critical: the derivative of `E` at `c` vanishes on every variation. -/
def IsCritical {n : ℕ} (f : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (c : ℝ → Fin n → ℝ) : Prop :=
  ∀ h : ℝ → Fin n → ℝ, IsVariation h → deriv (fun s : ℝ => E f (c + s • h)) 0 = 0

/-- The second derivative of `E` at `c` on the diagonal: `D²_cE(h, h) = d²/ds² E(c + s h)` at
`s = 0`. -/
noncomputable def secondVariation {n : ℕ} (f : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (c h : ℝ → Fin n → ℝ) : ℝ :=
  iteratedDeriv 2 (fun s : ℝ => E f (c + s • h)) 0

/-- The Hessian matrix `H = ∂_v² f` of `f` with respect to the variable `v`, at `(t, x, v)`. -/
noncomputable def hessV {n : ℕ} (f : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (t : ℝ)
    (x v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    fderiv ℝ (fderiv ℝ (fun u : Fin n → ℝ => f (t, x, u))) v (Pi.single i 1) (Pi.single j 1)

/-- For a critical path `c` along which the Hessian `H(t, c(t), c'(t))` is positive definite for
all `t` in `[0,1]`, the Morse index is finite: the dimensions of the linear subspaces of
variations on which the second derivative of `E` at `c` is negative definite are bounded by a
natural number. -/
theorem main :
    ∀ (n : ℕ) (f : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (c : ℝ → Fin n → ℝ),
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ c → IsCritical f c →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (hessV f t (c t) (deriv c t)).PosDef) →
      ∃ N : ℕ, ∀ L : Submodule ℝ (ℝ → Fin n → ℝ),
        (∀ h ∈ L, IsVariation h) →
        (∀ h ∈ L, h ≠ 0 → secondVariation f c h < 0) →
        Module.rank ℝ L ≤ (N : Cardinal) := by
  sorry

end OMA.S_mo_205964
