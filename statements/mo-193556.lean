import Mathlib

/-!
# Valuation of an ideal in a two-dimensional regular local ring

Source: https://mathoverflow.net/questions/193556

The question, quoted:

  Let $f,g$ be two coprime elements in the ring $K[[x,y]]$, with $K$ a field.
  What is the smallest integer $n$ such that the inclusion of ideals $(x^n)\subset (f,g)$ holds in
  $K[[x,y]]$? Can we compute easily that integer?
  It's well known that $n$ is smaller or equal to the $x$-adic valuation of the $y$-resultant of the
  Weierstrass polynomials associated to $f$ and $g$. But can we do better in general? If yes, what
  is the geometrical interpretation of this integer in terms of the singularities of $f$ and $g$?

Answer stated here:
Modeling $K[[x,y]]$ as `PowerSeries (PowerSeries K)` (`A := PowerSeries K`, with $x = \text{C } X$
and $y = X$), for any coprime $f, g \in K[[x,y]]$ at least one of $f, g$ is $y$-regular (maps to a
nonzero series modulo $(x)$). Without loss of generality (since $(f, g) = (g, f)$), suppose $f$ is
$y$-regular with Weierstrass distinguished polynomial $P_f \in A[y]$ of degree $d$. Via the
Weierstrass isomorphism $A[y] / (P_f) \cong A[[y]] / (f)$, let $M_g \in \mathrm{Mat}_{d \times d}(A)$
be the matrix of left-multiplication by $g$ in the power basis $1, \bar{y}, \dots, \bar{y}^{d-1}$.
Then:
1. $\det(M_g) \neq 0$, and when $g$ is also $y$-regular with Weierstrass polynomial $P_g$,
   $\mathrm{ord}_x(\det M_g) = \mathrm{ord}_x(\mathrm{Res}_y(P_f, P_g))$.
2. The exact smallest integer $n_0$ with $(x^n) \subseteq (f, g) \iff n_0 \le n$ is given by the
   computable Cramer formula
   $$n_0 = \mathrm{ord}_x(\det M_g) - \min_{i,j} \mathrm{ord}_x(\mathrm{adj}(M_g)_{i,j}) \le \mathrm{ord}_x(\det M_g).$$
   (When $d = 0$, $f$ is a unit and the empty infimum in `ℕ∞` has `.toNat = 0`, giving $n_0 = 0$.)
3. One can do strictly better than the resultant bound in general: for every field $K$, there exist
   coprime $y$-regular $f, g \in K[[x,y]]$ (such as $f = y^3 - x$, $g = y^2 - x$) with
   $n_0 < \mathrm{ord}_x(\mathrm{Res}_y(P_f, P_g))$.

Formalization notes:
* `PowerSeries (PowerSeries K)` models $K[[x,y]]$, with $x$ represented by
  `PowerSeries.C PowerSeries.X`.
* `IsRelPrime f g` expresses coprimality in `PowerSeries (PowerSeries K)` (which is a UFD since
  `PowerSeries K` is a DVR).
* `PowerSeries.order` gives the $x$-adic valuation in `ℕ∞` on `PowerSeries K`.
-/

namespace OMA.S_mo_193556

open Polynomial PowerSeries

instance instIsAdicCompleteMaximalIdealPowerSeries (K : Type) [Field K] :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries K)) (PowerSeries K) := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

noncomputable def weierstrassMulMatrix {K : Type} [Field K]
    (f g : PowerSeries (PowerSeries K))
    (hf : f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0) :
    Matrix (Fin (f.weierstrassDistinguished hf).natDegree)
      (Fin (f.weierstrassDistinguished hf).natDegree) (PowerSeries K) :=
  let b := (AdjoinRoot.powerBasis' (f.isDistinguishedAt_weierstrassDistinguished hf).monic).basis
  LinearMap.toMatrix b b
    (Algebra.lmul (PowerSeries K) _ (AdjoinRoot.mk (f.weierstrassDistinguished hf) (g %ʷ f)))

noncomputable def idealXOrder {K : Type} [Field K]
    (f g : PowerSeries (PowerSeries K))
    (hf : f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0) : ℕ :=
  (weierstrassMulMatrix f g hf).det.order.toNat -
    (Finset.univ.inf fun p : Fin (f.weierstrassDistinguished hf).natDegree ×
      Fin (f.weierstrassDistinguished hf).natDegree =>
      ((weierstrassMulMatrix f g hf).adjugate p.1 p.2).order).toNat

theorem main :
    (∀ (K : Type) [Field K] (f g : PowerSeries (PowerSeries K)),
      IsRelPrime f g →
        f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0 ∨
        g.map (IsLocalRing.residue (PowerSeries K)) ≠ 0) ∧
    (∀ (K : Type) [Field K] (f g : PowerSeries (PowerSeries K))
      (hf : f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0),
      IsRelPrime f g →
        (weierstrassMulMatrix f g hf).det ≠ 0 ∧
        idealXOrder f g hf ≤ (weierstrassMulMatrix f g hf).det.order.toNat ∧
        (∀ n : ℕ, (PowerSeries.C PowerSeries.X) ^ n ∈ Ideal.span {f, g} ↔
          idealXOrder f g hf ≤ n) ∧
        (∀ hg : g.map (IsLocalRing.residue (PowerSeries K)) ≠ 0,
          (weierstrassMulMatrix f g hf).det.order =
            (Polynomial.resultant (f.weierstrassDistinguished hf)
              (g.weierstrassDistinguished hg)).order)) ∧
    (∀ (K : Type) [Field K],
      ∃ (f g : PowerSeries (PowerSeries K))
        (hf : f.map (IsLocalRing.residue (PowerSeries K)) ≠ 0)
        (hg : g.map (IsLocalRing.residue (PowerSeries K)) ≠ 0),
        IsRelPrime f g ∧
        idealXOrder f g hf <
          (Polynomial.resultant (f.weierstrassDistinguished hf)
            (g.weierstrassDistinguished hg)).order.toNat) := by
  sorry

end OMA.S_mo_193556
