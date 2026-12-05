import Mathlib

/-!
# Using $H^2$ to find a cyclic vector in $\ell^2$

Source: https://mathoverflow.net/questions/231170 (Michael, 15 February 2016).

Consider the Hilbert space $\ell^2(\mathbb{Z}, \mathbb{C})$ and the bilateral right shift
operator $S : \ell^2(\mathbb{Z}, \mathbb{C}) \to \ell^2(\mathbb{Z}, \mathbb{C})$ defined by
$(Sx)_k = x_{k-1}$. While the standard basis vector $e_1$ is bilateral-cyclic
($\overline{\operatorname{span}\{S^n e_1 : n \in \mathbb{Z}\}} = \ell^2(\mathbb{Z})$), its
forward orbit $\{S^n e_1 : n \in \mathbb{N}\}$ does not have dense linear span.

The question asks whether there exists a vector $c \in \ell^2(\mathbb{Z}, \mathbb{C})$ whose
forward shift orbit has dense linear span,
$$\overline{\operatorname{span}_{\mathbb{C}}\{S^n c : n \in \mathbb{N}\}} = \ell^2(\mathbb{Z}, \mathbb{C}),$$
how Hardy space $H^2(\mathbb{T})$ yields such vectors, and asks for an explicit example.

We formalize three parts:
1. $e_1$ is not forward-cyclic ($e_0$ lies outside the closed linear span of
   $\{S^n e_1 : n \in \mathbb{N}\}$);
2. Szegő / $H^2(\mathbb{T})$ criterion: for any $f \in L^2(\mathbb{T})$ (normalized Haar measure
   on $\mathbb{R} / 2\pi\mathbb{Z}$) with $f \neq 0$ a.e. and $\log \|f\| \notin L^1(\mathbb{T})$,
   the sequence of Fourier coefficients $c = \widehat{f} \in \ell^2(\mathbb{Z}, \mathbb{C})$ is
   forward-cyclic for $S$;
3. Explicit example: the Fourier coefficients of
   $f(\theta) = \exp(-1/\theta^2)$ on $(0, 2\pi)$ (and $0$ at $0$) form a concrete forward-cyclic
   vector $c \in \ell^2(\mathbb{Z}, \mathbb{C})$.
-/

namespace OMA.S_mo_231170

/-- The Hilbert space $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
abbrev l2Z : Type := lp (fun _ : ℤ => ℂ) 2

/-- The standard basis vector $e_k \in \ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def stdBasis (k : ℤ) : l2Z := lp.single 2 k (1 : ℂ)

/-- The bilateral right shift operator $(S x)_k = x_{k - 1}$ on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def rightShift (x : l2Z) : l2Z :=
  ⟨fun k => x (k - 1),
    memℓp_gen ((x.2.summable (by norm_num)).comp_injective (Equiv.subRight (1 : ℤ)).injective)⟩

/-- The real function $\theta \mapsto e^{-1/\theta^2}$ for $\theta \neq 0$ and $0$ at $\theta = 0$. -/
noncomputable def expInvSqReal (θ : ℝ) : ℂ :=
  if θ = 0 then 0 else ((Real.exp (-(1 / θ ^ 2)) : ℝ) : ℂ)

/-- The $2\pi$-periodic witness function on $\mathbb{T} = \mathbb{R} / 2\pi\mathbb{Z}$
agreeing with $\theta \mapsto e^{-1/\theta^2}$ on $(0, 2\pi)$ and $0$ at $0$. -/
noncomputable def expInvSqCircle : AddCircle (2 * Real.pi) → ℂ :=
  haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  AddCircle.liftIco (2 * Real.pi) 0 expInvSqReal

/-- A vector $c \in \ell^2(\mathbb{Z}, \mathbb{C})$ is forward-cyclic for the right shift if the
closed $\mathbb{C}$-linear span of $\{S^n c : n \in \mathbb{N}\}$ is all of $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
def IsForwardCyclic (c : l2Z) : Prop :=
  (Submodule.span ℂ (Set.range fun n : ℕ => rightShift^[n] c)).topologicalClosure = ⊤

/-- Main theorem for MathOverflow 231170:
1. $e_1$ is not forward-cyclic (specifically, $e_0$ lies outside the closed linear span of
   $\{S^n e_1 : n \in \mathbb{N}\}$);
2. Any $f \in L^2(\mathrm{AddCircle}\,(2\pi), \mathbb{C})$ that is nonzero a.e. with
   $\log \|f\| \notin L^1$ has a forward-cyclic Fourier coefficient sequence in $\ell^2(\mathbb{Z}, \mathbb{C})$;
3. The Fourier coefficients of `expInvSqCircle` form an explicit forward-cyclic vector in
   $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
theorem main :
    haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    (stdBasis 0 ∉
      (Submodule.span ℂ (Set.range fun n : ℕ => rightShift^[n] (stdBasis 1))).topologicalClosure) ∧
    (∀ f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)),
      (∀ᵐ t ∂AddCircle.haarAddCircle, f t ≠ 0) →
      ¬ MeasureTheory.Integrable (fun t => Real.log ‖f t‖) AddCircle.haarAddCircle →
      IsForwardCyclic ((fourierBasis (T := 2 * Real.pi)).repr f)) ∧
    (∃ c : l2Z,
      (∀ k : ℤ, c k = fourierCoeff (T := 2 * Real.pi) expInvSqCircle k) ∧
      IsForwardCyclic c) := by
  sorry

end OMA.S_mo_231170
