import Mathlib

/-!
# Hard Lefschetz for nilCoxeter algebras

Source: https://mathoverflow.net/questions/260020

Credit: @max-otc

Claim: for every finite Coxeter group W, there is an element θ in degree 1 of the nilCoxeter algebra (over ℝ) such that for all 0 ≤ i < N/2, left multiplication by θ^(N-2i) is a bijection from degree i to degree N-i. Here N is the maximal length of an element of W.
Conventions: the algebra is modelled as W →₀ ℝ with basis u_w. Left multiplication by u_s sends u_w to u_(s w) if ℓ(s w) = ℓ(w)+1, and to 0 otherwise. θ = ∑ c_s u_s, and θ^k is the k-th iterate of the linear map. The statement is quantified over all finite Coxeter systems with finite generating index set.
Not stated here: the remark about generic θ and the Sperner property consequence.
-/

namespace OMA.S_mo_260020

/-- Left multiplication by the generator `u_s` in the nilCoxeter algebra, on the basis `u_w`. -/
noncomputable def leftMulGen {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (s : B) : (W →₀ ℝ) →ₗ[ℝ] (W →₀ ℝ) :=
  Finsupp.lsum ℝ (fun w : W =>
    if cs.length (cs.simple s * w) = cs.length w + 1
    then Finsupp.lsingle (R := ℝ) (cs.simple s * w) else 0)

/-- Left multiplication by `θ = ∑ c_s u_s`. -/
noncomputable def theta {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (c : B → ℝ) : (W →₀ ℝ) →ₗ[ℝ] (W →₀ ℝ) :=
  ∑ s, c s • leftMulGen cs s

/-- Degree `i` part: elements supported on `w` with `ℓ(w) = i`. -/
def deg {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : ℕ) : Set (W →₀ ℝ) :=
  {v | ∀ w ∈ v.support, cs.length w = i}

theorem main : ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W),
    ∃ c : B → ℝ, ∀ i : ℕ, 2 * i < Finset.univ.sup cs.length →
      Set.BijOn ⇑((theta cs c) ^ (Finset.univ.sup cs.length - 2 * i))
        (deg cs i) (deg cs (Finset.univ.sup cs.length - i)) := by
  sorry

end OMA.S_mo_260020
