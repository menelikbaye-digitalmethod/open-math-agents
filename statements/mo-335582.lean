import Mathlib

/-!
# The quotient integral (Weil) formula for continuous integrable functions with convergent
# fibre integrals

Source: https://mathoverflow.net/questions/335582
Credit: @xor2k

Title of the post: 'Invariant measure on coset space and integrable functions'

The post, quoted (formulas transcribed to plain text):

'Let G be a locally compact abelian group, and H a closed subgroup. Let C_c(G) be the space of
continuous, compactly supported complex valued functions on G. General theory of Haar measure
says that the linear functional
Phi: C_c(G) -> C_c(G/H),
Phi(f)(gH) = int_H f(gh) dh   (1)
is surjective and its kernel contains the kernel of the functional f |-> int_G f(g) dg on C_c(G).
Therefore, there is a unique linear functional Psi on C_c(G/H) such that
Psi o Phi(f) = int_G f(g) dg. By the Riesz representation theorem, Psi must be given by a measure
on G/H, and this measure satisfies
int_G f(g) dg = int_{G/H} int_H f(gh) dh dg   (2)
for all f in C_c(G).
My question is, what can be said about (2) holding for more general functions, not necessarily
compactly supported? Say, f continuous and in L^1(G). It isn't obvious that (1) even converges in
this case.
If f is continuous and integrable, and (1) converges for all g in G, does (2) hold?'

The April 2024 data dump contains no answer to this question; later answers were not available.

`main` is the last sentence of the post, answered positively: for a continuous integrable
`f : G -> C` whose fibre integrals (1) converge for every `g`, the function `gH |-> int_H f(gh) dh`
is integrable on `G/H` and formula (2) holds.

Reading choices.
* `G` is a commutative Hausdorff locally compact topological group with its Borel sigma-algebra,
  `H` a closed subgroup. No countability assumption (second countable, sigma-compact) is made.
* 'dg' on `G` and 'dh' on `H` are Haar measures in the sense of Mathlib (`IsHaarMeasure`: invariant
  under translations, finite on compact sets, positive on nonempty open sets). No regularity is
  assumed, so both the outer regular and the inner regular textbook Haar measures are covered.
  `H` carries the subspace topology and the subspace (Borel) sigma-algebra.
* The measure on `G/H`: the post takes the measure which the Riesz representation theorem
  attaches to `Psi`, and which is characterised by (2) on `C_c(G)`. Here `lam` is ANY measure on
  the Borel sigma-algebra of `G/H` (quotient topology) for which (2) holds for all continuous
  compactly supported `phi : G -> C`; this is the hypothesis `hlam`. The measure of the post is
  such a measure, whichever convention of the Riesz theorem is used. (The Borel sigma-algebra is
  written explicitly as `borel (G ⧸ H)` because the sigma-algebra which Mathlib puts on a quotient
  group by default is the quotient sigma-algebra.)
* The function (1) on `G/H` is `fiberIntegral nu f`, the Bochner integral over `H` of
  `h |-> f (x.out * h)`, where `x.out` is a representative of the coset `x`. By the invariance of
  `nu` the value does not depend on the representative.
* '(1) converges for all g in G' is read as: `h |-> f (g * h)` is integrable on `H` for every `g`
  (absolute convergence, the only notion of convergence available on a general group).
* 'f in L^1(G)' is `Integrable f mu`.
* '(2) holds' is read as: the outer integrand is integrable for `lam`, and the two sides are
  equal. All integrals are Bochner integrals. In the hypothesis `hlam` only the equality is
  required (a Bochner integral of a non-integrable function is `0` in Mathlib).
-/

namespace OMA.S_mo_335582

open MeasureTheory

/-- The function (1) of the post on the coset space: `x = gH |-> int_H f(gh) dh`, computed with
the representative `x.out` of the coset `x`. -/
noncomputable def fiberIntegral {G : Type*} [Group G] [MeasurableSpace G] {H : Subgroup G}
    (nu : Measure H) (f : G → ℂ) : G ⧸ H → ℂ :=
  fun x => ∫ h : H, f (Quotient.out x * (h : G)) ∂nu

theorem main :
    ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (H : Subgroup G), IsClosed (H : Set G) →
      ∀ (mu : Measure G) [mu.IsHaarMeasure] (nu : Measure H) [nu.IsHaarMeasure]
        (lam : @Measure (G ⧸ H) (borel (G ⧸ H))),
        (∀ phi : G → ℂ, Continuous phi → HasCompactSupport phi →
          ∫ g, phi g ∂mu = ∫ x, fiberIntegral nu phi x ∂lam) →
        ∀ f : G → ℂ, Continuous f → Integrable f mu →
          (∀ g : G, Integrable (fun h : H => f (g * (h : G))) nu) →
          Integrable (fiberIntegral nu f) lam ∧
            ∫ g, f g ∂mu = ∫ x, fiberIntegral nu f x ∂lam := by
  sorry

end OMA.S_mo_335582
