import Mathlib

/-!
# Transitive Lie group actions with uniformly bounded derivatives

Source: https://mathoverflow.net/questions/407314
Credit: @xor2k

The question (MathOverflow 407314, 29 October 2021) reads:
  Let $\phi:G\times M\rightarrow M$ be a smooth and transitive action of a real Lie group $G$ on
  a smooth real manifold $M$. Both $G$ and $M$ are assumed to be finite-dimensional but neither
  are assumed to be compact or connected.
  For $g\in G$, the derivative $D\phi_g(x)$ of the partial map $\phi_g:M\rightarrow M,
  \phi_g(x):=\phi(g,x)$ at a point $x\in M$ is then a vector space isomorphism between the
  tangent spaces $T_x M$ and $T_{\phi_g(x)}M$.
  The question is when does there exist a family $(|.|_x)_{x\in M}$ with each $|.|_x$ a norm on
  $T_x M$ such that
  $$\exists_{C>0}\ \forall_{g\in G,\ x\in M}\ \forall_{\eta\in T_{x}M}\quad
  |D\phi_g(x) [\eta]|_{\phi_g(x)} \leq C\cdot|\eta|_x\ ?$$
  [...]
  But is the above condition (for arbitrary $C>0$) strictly weaker than the existence of an
  invariant norm or is it equivalent? Does such a family of norms maybe always exist? If not,
  what is a simple counter-example?

What is stated: the sentences 'Does such a family of norms maybe always exist? If not, what is a
simple counter-example?'. The claim that such a family always exists is stated for ONE smooth
transitive action, chosen by the formalizer (the question names no example): the general linear
group G = GL_2(R) acting linearly on the punctured plane M = R^2 minus the origin. `main` says
that for this action a family of norms with a uniform constant C exists. It is FALSE, so the
proof file is a disproof, and this action is a counterexample to 'always'.

Reading choices:
* The example. G = GL_2(R) is a real Lie group of dimension 4, M is an open subset of the plane,
  the action (g, x) -> g x is the restriction of a bilinear map, hence smooth, and it is
  transitive on M (every nonzero vector is the first column of an invertible matrix). Smoothness
  and transitivity are facts about the example and are not part of `main`.
* M is the subtype of the nonzero vectors of `Fin 2 → ℝ`. Since M is open in the plane, every
  tangent space T_x M is identified with the plane `Fin 2 → ℝ`, and the derivative of phi_g at x
  is the Frechet derivative at x of the map z -> g z of the plane; it is written as
  `fderiv ℝ (fun z => g *ᵥ z) x` (which is the linear map g itself).
* A family of norms is a function N from M to the seminorms of the plane such that every N x is
  definite (N x eta = 0 only for eta = 0). No continuity or smoothness of x -> N x is asked, as
  in the question; this is the weakest reading of 'family', so the disproof also excludes
  continuous and smooth families (Finsler and Riemannian structures).
* The point phi_g(x) is written as a point y of M with y = g x, so that no proof term is needed
  inside the statement.
* C is any positive real, as in the question.

Not stated: the first question of that paragraph (whether the condition with arbitrary C is
equivalent to the existence of an invariant family of norms, the case C = 1). It needs general
Lie group actions; the example of `main` does not decide it.
-/

namespace OMA.S_mo_407314

/-- For the linear action of GL_2(R) on the punctured plane there is a family of norms `N x` on
the tangent spaces (all identified with the plane) and a constant `C > 0` such that
`N (g x) (D phi_g (x) eta) ≤ C * N x eta` for all `g`, `x`, `eta`. (This is false.) -/
theorem main :
    ∃ N : {x : Fin 2 → ℝ // x ≠ 0} → Seminorm ℝ (Fin 2 → ℝ),
      (∀ (x : {x : Fin 2 → ℝ // x ≠ 0}) (η : Fin 2 → ℝ), N x η = 0 → η = 0) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) (x y : {x : Fin 2 → ℝ // x ≠ 0}),
          y.1 = Matrix.mulVec g.1 x.1 →
          ∀ η : Fin 2 → ℝ,
            N y (fderiv ℝ (fun z : Fin 2 → ℝ => Matrix.mulVec g.1 z) x.1 η) ≤ C * N x η := by
  sorry

end OMA.S_mo_407314
