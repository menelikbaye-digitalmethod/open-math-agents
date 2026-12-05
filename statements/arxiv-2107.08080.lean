import Mathlib

/-!
# Linear subspaces of minimal codimension in hypersurfaces

Source: https://arxiv.org/abs/2107.08080

Credit: Sudharsan Rajendiran

Conjecture (abstract of arXiv:2107.08080): let k be a perfect field and let X ⊂ ℙ^N be a
hypersurface of degree d defined over k. Let r be the minimal codimension (in ℙ^N) of a
linear subspace defined over an algebraic closure of k and contained in X. Then the
intersection of all linear subspaces (over the algebraic closure) of minimal codimension r
contained in X has codimension bounded above only in terms of r and d.
The authors prove this when d ≤ 3 or r ≤ 2.

Formalization conventions:
* X is the zero set of a nonzero homogeneous polynomial f of degree d ≥ 1 in N + 1 variables
  over k. Projective linear subspaces of ℙ^N over the algebraic closure K of k are nonzero
  K-subspaces W of K^(N+1); W is contained in X iff f (base changed to K) vanishes on W.
* The codimension of (the projectivisation of) a subspace W in ℙ^N is N + 1 - dim W.
  The intersection is the infimum of the subspaces; if it is the zero subspace (empty
  projective set) its codimension is N + 1.
* The bound C(r, d) is uniform in k, N and f.
-/

namespace OMA.S_arxiv_2107_08080

open MvPolynomial

/-- The algebraic closure of `k`. -/
abbrev K (k : Type) [Field k] : Type := AlgebraicClosure k

/-- The hypersurface `f = 0` (over the algebraic closure) contains the projectivisation of `W`. -/
def Contained {k : Type} [Field k] {N : ℕ} (f : MvPolynomial (Fin (N + 1)) k)
    (W : Submodule (K k) (Fin (N + 1) → K k)) : Prop :=
  ∀ v ∈ W, eval v (map (algebraMap k (K k)) f) = 0

/-- Codimension in `ℙ^N` of the projectivisation of a subspace `W` of `K^(N+1)`. -/
noncomputable def pcodim {k : Type} [Field k] {N : ℕ}
    (W : Submodule (K k) (Fin (N + 1) → K k)) : ℕ :=
  N + 1 - Module.finrank (K k) W

/-- Projective linear subspaces of codimension `r` contained in the hypersurface `f = 0`. -/
def Subspaces {k : Type} [Field k] {N : ℕ} (f : MvPolynomial (Fin (N + 1)) k) (r : ℕ) :
    Set (Submodule (K k) (Fin (N + 1) → K k)) :=
  {W | W ≠ ⊥ ∧ Contained f W ∧ pcodim W = r}

theorem main :
    ∃ C : ℕ → ℕ → ℕ, ∀ (k : Type) [Field k] [PerfectField k] (N d r : ℕ)
      (f : MvPolynomial (Fin (N + 1)) k),
      f ≠ 0 → f.IsHomogeneous d → 1 ≤ d →
      IsLeast {c : ℕ | (Subspaces f c).Nonempty} r →
      pcodim (sInf (Subspaces f r)) ≤ C r d := by
  sorry

end OMA.S_arxiv_2107_08080
