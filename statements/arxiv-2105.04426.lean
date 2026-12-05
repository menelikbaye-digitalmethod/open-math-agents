import Mathlib

/-!
# Exponential growth in the rational homology of free loop spaces and in torsion homotopy groups

Source: https://arxiv.org/abs/2105.04426
Credit: @myonlinecode1988

R. Huang and S. Theriault, *Exponential growth in the rational homology of free loop spaces and
in torsion homotopy groups*.  The abstract says: we conjecture that there should be a strong
connection between exponential growth in the rational homotopy groups and the p-torsion homotopy
groups for any prime p.  The paper makes this precise in its Section 1 as an explicitly stated
conjecture of the authors (Conjecture 1.6, introduced by: We therefore propose an amplification
of part of Moore's conjecture), quoted verbatim:

  Let X be a finite simply-connected CW-complex. If X is rationally hyperbolic then it is
  Z/p^r-hyperbolic for all primes p and positive integers r.

This is a conjecture asserted by the authors (not a question with unspecified answer); `main`
states it with the same polarity, the same hypotheses and the same quantifiers.

Definitions used by the paper (Section 1):
* A space is rationally elliptic if the dimension of pi_*(X) tensor Q is finite and rationally
  hyperbolic otherwise, where pi_*(X) means pi_m(X), m at least 2 (the paper writes
  log index(pi_*(X)) = log index(pi_(m at least 2)(X) tensor Q)).  This is
  `IsRationallyHyperbolic`: the Q-dimension of the direct sum over m at least 2 of
  Q tensor pi_m(X) is not finite.
* Definition 1.4: a p-local space X is Z/p^r-hyperbolic if liminf_n (log t_n)/n > 0, where t_n is
  the number of Z/p^r summands in the direct sum of the pi_m(X), m at most n.  The conjecture
  applies this to finite simply-connected CW-complexes, which are not p-local; as usual this
  means the p-localization X_(p), whose homotopy groups are pi_m(X) tensor Z_(p) (Mathlib has
  no localization of spaces).  The Ulm invariants used below are the same for any abelian
  group A and for A tensor Z_(p): the p-torsion A[p] maps isomorphically onto that of A_(p),
  and if a in A[p] equals p^j b/s in A_(p) with s prime to p, then t s a = p^j t b in A for
  some t prime to p, so a = p^j (u t b) where u t s = 1 mod p.  So we count the
  Z/p^r summands directly in pi_m(X).  Degrees m = 0, 1 contribute nothing (X is simply
  connected), so the direct sum runs over 2 at most m at most n.
* Each pi_m(X) of a finite simply-connected CW-complex is finitely generated (Serre), so these
  direct sums are finitely generated and the Ulm invariant below is exactly the multiplicity
  of Z/p^r in any cyclic decomposition.
* The number of Z/p^r summands (r at least 1) of a finitely generated abelian group A is its
  Ulm invariant: the k with p^k = [S_(r-1) : S_r], where S_j = (p^j A) intersected with A[p].
  This is `numCyclicSummands` below, written multiplicatively because Mathlib's homotopy
  groups are multiplicative groups.
* The liminf is taken in the extended reals, with natural logarithm (`Real.log`).  For
  t_n = 0 the paper's log 0 = -infinity is replaced by Lean's `Real.log 0 = 0`; this does
  not change whether the liminf is positive (t_n is nondecreasing in n, so either t_n = 0 for
  all n and both liminfs are at most 0, or t_n = 0 only for finitely many n).
* Finite CW-complex: `CWComplex (Set.univ : Set X)` with `RelCWComplex.Finite`
  (finitely many cells), in a Hausdorff space; simply connected: `SimplyConnectedSpace X`.
  The homotopy groups are taken at an arbitrary base point x (X is path connected).
-/

namespace OMA.S_arxiv_2105_04426

open Topology Filter

/-- The subgroup `(G^(p^j)) ∩ G[p]` of a commutative group `G`. -/
def ulmLayer (G : Type*) [CommGroup G] (p j : ℕ) : Subgroup G :=
  (powMonoidHom (p ^ j) : G →* G).range ⊓ (powMonoidHom p : G →* G).ker

/-- The number of `ℤ/p^r` summands of a finitely generated abelian group `G` (for `r ≥ 1`):
the integer `k` with `p ^ k = [ulmLayer G p (r-1) : ulmLayer G p r]`. -/
noncomputable def numCyclicSummands (G : Type*) [CommGroup G] (p r : ℕ) : ℕ :=
  Nat.log p ((ulmLayer G p r).relIndex (ulmLayer G p (r - 1)))

/-- `t_n`: the number of `ℤ/p^r` summands in the direct sum `⊕_{2 ≤ m ≤ n} π_m(X)`, i.e. in the
finite product `∏_{k < n - 1} π_{k+2}(X)` (`m = k + 2` runs over `2, …, n`; the groups `π_0`,
`π_1` of a simply-connected space are trivial and contribute no summands). -/
noncomputable def summandCount (X : Type*) [TopologicalSpace X] (x : X) (p r n : ℕ) : ℕ :=
  numCyclicSummands ((k : Fin (n - 1)) → π_ (k.val + 2) X x) p r

/-- Definition 1.4 of the paper: `liminf_n (log t_n) / n > 0` (liminf in `EReal`). -/
def IsZModPowHyperbolic (X : Type*) [TopologicalSpace X] (x : X) (p r : ℕ) : Prop :=
  0 < Filter.liminf (fun n : ℕ => ((Real.log (summandCount X x p r n) / n : ℝ) : EReal)) atTop

/-- Rationally hyperbolic: `π_*(X) ⊗ ℚ = ⊕_{m ≥ 2} π_m(X) ⊗ ℚ` is not finite dimensional
over `ℚ`. -/
def IsRationallyHyperbolic (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  ¬ Module.rank ℚ (DirectSum ℕ fun n => TensorProduct ℤ ℚ (Additive (π_ (n + 2) X x)))
      < Cardinal.aleph0

/-- Conjecture 1.6 of Huang–Theriault (arXiv:2105.04426): a finite simply-connected
CW-complex that is rationally hyperbolic is `ℤ/p^r`-hyperbolic for all primes `p` and all
positive integers `r`. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
      [RelCWComplex.Finite (Set.univ : Set X)] [SimplyConnectedSpace X] (x : X),
      IsRationallyHyperbolic X x →
        ∀ p : ℕ, p.Prime → ∀ r : ℕ, 0 < r → IsZModPowHyperbolic X x p r := by
  sorry

end OMA.S_arxiv_2105_04426
