import Mathlib

/-!
# Line and rational curve arrangements, and Walther's inequality

Source: https://arxiv.org/abs/1803.05386
Credit: @myonlinecode1988

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Conjecture 1.4 of A. Dimca and G. Sticlaru (arXiv v4):
Let `C : f = 0` be an essential arrangement of `d ≥ 3` lines in `ℙ²`, and let `m(C)` be the
maximal multiplicity of an intersection point on `C`. Then `ν(C) = ν'(C)` if and only if either
`m(C) = d - 1`, or `m(C) ≤ 3`.

Conventions (all from the paper):
* `S = ℂ[x,y,z]`, the arrangement is given by `d` pairwise non-proportional nonzero linear forms
  `ℓᵢ = aᵢ₀ x + aᵢ₁ y + aᵢ₂ z`, and `f = ∏ ℓᵢ` (a reduced equation of `C`).
* Essential: not all lines pass through one point.
* `J_f = (f_x, f_y, f_z)`, `I_f` its saturation with respect to `m = (x,y,z)`,
  `N(f) = I_f / J_f`, `n(f)_k = dim N(f)_k`, and `ν(C) = max_j n(f)_j` (the freeness defect).
  Since `J_f ⊆ I_f`, `dim N(f)_k = dim (I_f)_k - dim (J_f)_k`; `N(f)` is finite dimensional
  (`f` reduced), so the supremum below is the maximum.
* `ν'(C) = dim Gr_F^1 H^2(F, ℂ)_{λ₀}` (Theorem 2.2), where `F : f = 1` is the Milnor fiber.
  This Hodge theoretic invariant is not available in Mathlib, so we use the formulas the paper
  derives for it in Section 2 for line arrangements:
  (2.10) for `d` even: `ν'(C) = (1/2) dim H^1(F,ℂ)_{-1} + (1/4)((d-2)^2 - τ(C) + Σ_{j even} ν_j)`,
  (2.13) for `d` odd:  `ν'(C) = (1/4)((d-1)(d-3) - τ(C) + Σ_{j even} ν_j)`.
  Here `τ(C) = Σ_p (m_p - 1)^2` over the intersection points `p` (formula (2.6)), and
  `Σ_{j even} ν_j` is the number of intersection points of even multiplicity. Although the paper
  introduces `ν_j` for `j ≥ 3`, the derivation of (2.9) sums (2.7) over all multiple points
  including the double points (otherwise e.g. three general lines would give `ν'(C) = -3/4`),
  so double points are counted here.
* `H^1(F,ℂ)_{-1}` is the eigenspace for the eigenvalue `-1` of the monodromy
  `h(x,y,z) = exp(2πi/d)·(x,y,z)` acting on `H^1(F,ℂ)`. We use singular homology `H_1(F;ℂ)`
  with the induced action `h_*`: by the universal coefficient theorem over the field `ℂ`,
  `H^1(F;ℂ)` is the dual of `H_1(F;ℂ)` and `h^*` is the transpose of `h_*`, so the `-1`
  eigenspaces have the same dimension (`h^d = id`, so eigenspaces and generalized eigenspaces
  agree).
* Points of `ℙ²` are elements of `Projectivization ℂ (Fin 3 → ℂ)`; the multiplicity of a point
  is the number of lines through it, and `m(C) = d - 1` (resp. `m(C) ≤ 3`) is expressed as the
  existence of a point of multiplicity `d - 1` (resp. all points have multiplicity `≤ 3`); for an
  essential arrangement no point has multiplicity `d`.
-/

namespace OMA.S_arxiv_1803_05386

open MvPolynomial

variable {d : ℕ}

/-- The linear form `v₀ x + v₁ y + v₂ z` in `S = ℂ[x,y,z]`. -/
noncomputable def lineForm (v : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ k, C (v k) * X k

/-- The defining equation `f = ∏ ℓᵢ` of the arrangement with coefficient vectors `a i`. -/
noncomputable def defEq (a : Fin d → (Fin 3 → ℂ)) : MvPolynomial (Fin 3) ℂ :=
  ∏ i, lineForm (a i)

/-- The Jacobian ideal `J_f = (f_x, f_y, f_z)`. -/
noncomputable def jacobianIdeal (a : Fin d → (Fin 3 → ℂ)) : Ideal (MvPolynomial (Fin 3) ℂ) :=
  Ideal.span (Set.range fun k : Fin 3 => pderiv k (defEq a))

/-- The maximal ideal `m = (x, y, z)`. -/
noncomputable def irrelevantIdeal : Ideal (MvPolynomial (Fin 3) ℂ) :=
  Ideal.span (Set.range fun k : Fin 3 => (X k : MvPolynomial (Fin 3) ℂ))

/-- The saturation `I_f = ⋃ₙ (J_f : mⁿ)` of `J_f` with respect to `m`. -/
noncomputable def saturatedJacobianIdeal (a : Fin d → (Fin 3 → ℂ)) :
    Ideal (MvPolynomial (Fin 3) ℂ) :=
  ⨆ n : ℕ, (jacobianIdeal a).colon ((irrelevantIdeal ^ n : Ideal (MvPolynomial (Fin 3) ℂ)) :
    Set (MvPolynomial (Fin 3) ℂ))

/-- The degree `k` homogeneous part `I_k` of an ideal `I` of `S`, as a `ℂ`-subspace. -/
noncomputable def gradedPiece (I : Ideal (MvPolynomial (Fin 3) ℂ)) (k : ℕ) :
    Submodule ℂ (MvPolynomial (Fin 3) ℂ) :=
  I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin 3) ℂ k

/-- `n(f)_k = dim N(f)_k = dim (I_f)_k - dim (J_f)_k`, where `N(f) = I_f / J_f`. -/
noncomputable def nf (a : Fin d → (Fin 3 → ℂ)) (k : ℕ) : ℕ :=
  Module.finrank ℂ (gradedPiece (saturatedJacobianIdeal a) k) -
    Module.finrank ℂ (gradedPiece (jacobianIdeal a) k)

/-- The freeness defect `ν(C) = max_j n(f)_j`. -/
noncomputable def freenessDefect (a : Fin d → (Fin 3 → ℂ)) : ℕ :=
  sSup (Set.range (nf a))

/-- The multiplicity of the point `p ∈ ℙ²`: the number of lines of the arrangement through `p`. -/
noncomputable def mult (a : Fin d → (Fin 3 → ℂ)) (p : Projectivization ℂ (Fin 3 → ℂ)) : ℕ :=
  (Finset.univ.filter fun i => a i ⬝ᵥ p.rep = 0).card

/-- The global Tjurina number `τ(C) = Σ_p (m_p - 1)^2` over the intersection points `p`. -/
noncomputable def totalTjurina (a : Fin d → (Fin 3 → ℂ)) : ℤ :=
  ∑ᶠ p : Projectivization ℂ (Fin 3 → ℂ),
    if 2 ≤ mult a p then ((mult a p : ℤ) - 1) ^ 2 else 0

/-- `Σ_{j even} ν_j`: the number of intersection points of even multiplicity. -/
noncomputable def evenPoints (a : Fin d → (Fin 3 → ℂ)) : ℕ :=
  {p : Projectivization ℂ (Fin 3 → ℂ) | 2 ≤ mult a p ∧ Even (mult a p)}.ncard

/-- The Milnor fiber `F : f = 1` in `ℂ³` (note `eval x (lineForm v) = v ⬝ᵥ x`). -/
def milnorFiber (a : Fin d → (Fin 3 → ℂ)) : Set (Fin 3 → ℂ) :=
  {x | ∏ i, (a i ⬝ᵥ x) = 1}

/-- `exp(2πi/d)`. -/
noncomputable def zeta (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- The monodromy `h(x,y,z) = exp(2πi/d)·(x,y,z)` of the Milnor fiber (it preserves `F`
since `f` is homogeneous of degree `d` and `exp(2πi/d)^d = 1`). -/
noncomputable def monodromy (a : Fin d → (Fin 3 → ℂ)) (hd : d ≠ 0) :
    C(milnorFiber a, milnorFiber a) where
  toFun x := ⟨zeta d • x.1, by
    have hx := x.2
    have hz : zeta d ^ d = 1 := (Complex.isPrimitiveRoot_exp d hd).pow_eq_one
    simp only [milnorFiber, Set.mem_ofPred_eq] at hx ⊢
    simp only [dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hz, hx, one_mul]⟩
  continuous_toFun := by fun_prop

/-- Singular homology `H_1(F; ℂ)` of the Milnor fiber. -/
noncomputable def H1 (a : Fin d → (Fin 3 → ℂ)) : ModuleCat.{0} ℂ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) 1).obj
    (ModuleCat.of ℂ ℂ)).obj (TopCat.of (milnorFiber a))

/-- The monodromy action `h_*` on `H_1(F; ℂ)`. -/
noncomputable def monodromyH1 (a : Fin d → (Fin 3 → ℂ)) (hd : d ≠ 0) :
    Module.End ℂ (H1 a) :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) 1).obj
    (ModuleCat.of ℂ ℂ)).map (TopCat.ofHom (monodromy a hd))).hom

/-- `dim H^1(F, ℂ)_{-1}`, the multiplicity of the eigenvalue `-1` of the monodromy on the first
(co)homology of the Milnor fiber. -/
noncomputable def dimH1Neg (a : Fin d → (Fin 3 → ℂ)) : ℕ :=
  if hd : d = 0 then 0 else
    Module.finrank ℂ (Module.End.eigenspace (monodromyH1 a hd) (-1))

/-- Walther's bound `ν'(C)`, via formulas (2.10) (`d` even) and (2.13) (`d` odd) of the paper. -/
noncomputable def waltherBound (a : Fin d → (Fin 3 → ℂ)) : ℚ :=
  if Even d then
    (1 / 2 : ℚ) * dimH1Neg a +
      (1 / 4 : ℚ) * (((d : ℚ) - 2) ^ 2 - totalTjurina a + evenPoints a)
  else
    (1 / 4 : ℚ) * (((d : ℚ) - 1) * ((d : ℚ) - 3) - totalTjurina a + evenPoints a)

/-- Conjecture 1.4 of Dimca–Sticlaru: for an essential arrangement `C` of `d ≥ 3` lines in `ℙ²`
(lines `aᵢ ⬝ᵥ (x,y,z) = 0`, pairwise distinct), `ν(C) = ν'(C)` if and only if either
`m(C) = d - 1` or `m(C) ≤ 3`. -/
theorem main :
    ∀ (d : ℕ), 3 ≤ d → ∀ (a : Fin d → (Fin 3 → ℂ)),
      (∀ i, a i ≠ 0) →
      (∀ i j, i ≠ j → ∀ c : ℂ, a i ≠ c • a j) →
      (∀ p : Projectivization ℂ (Fin 3 → ℂ), mult a p < d) →
      ((freenessDefect a : ℚ) = waltherBound a ↔
        (∃ p : Projectivization ℂ (Fin 3 → ℂ), mult a p = d - 1) ∨
          (∀ p : Projectivization ℂ (Fin 3 → ℂ), mult a p ≤ 3)) := by
  sorry

end OMA.S_arxiv_1803_05386
