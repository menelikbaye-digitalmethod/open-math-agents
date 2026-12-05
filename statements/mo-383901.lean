import Mathlib

/-!
# Fixed point set of diffeomorphism is a submanifold

Source: https://mathoverflow.net/questions/383901
Credit: @pankajarm

What is stated: the answer to the general form of the question (More generally, we may ask if the
fixed point set of a diffeomorphism is a submanifold) is no. There is a smooth diffeomorphism phi
of the plane R x R (a bijection, smooth with smooth inverse) and a fixed point p of phi such that
near p the fixed point set {q | phi q = q} is not an embedded C^1 submanifold of any dimension.
Reading choices: a subset S of the plane is an embedded C^1 submanifold of codimension c near p
exactly when it is locally a regular level set: there are an open U containing p and a C^1 map
F : U -> R^c whose derivative at p is surjective with S cap U = {q in U | F q = 0} (the standard
local characterisation of embedded submanifolds; c = 0 means S contains a neighbourhood of p,
c = 2 means p is an isolated point of S, and c > 2 is impossible). This is the predicate
IsRegularLevelSetAt below, and the statement denies it for every c, so components of different
dimensions are covered too. C^1 is the weakest regularity, so the fixed point set is in
particular not a smooth embedded submanifold. Smooth means C-infinity.
Asks left out: the special setting of a symplectomorphism preserving a compact energy surface of
restricted contact type, and the open-ended last question about the geometry of the fixed set.
How it is settled: refuted by phi(x, y) = (x * exp y, y), with inverse (x * exp (-y), y); its
fixed point set is the union of the two coordinate axes, which is not a submanifold near the
origin; in the proof file.
-/

namespace OMA.S_mo_383901

/-- Near the point `p`, the set `S` is the zero set of a `C^1` map into `ℝ^c` defined on an open
neighbourhood of `p` whose derivative at `p` is surjective, i.e. `S` is an embedded `C^1`
submanifold of codimension `c` near `p`. -/
def IsRegularLevelSetAt (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) (c : ℕ) : Prop :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧ ∃ F : ℝ × ℝ → (Fin c → ℝ),
    ContDiffOn ℝ 1 F U ∧ Function.Surjective (fderiv ℝ F p) ∧ S ∩ U = {q ∈ U | F q = 0}

theorem main : ∃ φ : (ℝ × ℝ) ≃ (ℝ × ℝ),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ.symm ∧
    ∃ p : ℝ × ℝ, φ p = p ∧ ∀ c : ℕ, ¬ IsRegularLevelSetAt {q | φ q = q} p c := by sorry

end OMA.S_mo_383901
