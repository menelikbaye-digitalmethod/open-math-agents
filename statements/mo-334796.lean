import Mathlib
/-! # Interpretation of stable Hom in Nakayama algebras
https://mathoverflow.net/questions/334796

Use generator-image path coordinates for ordinary Hom. `viaProj` spans the composites of ordinary Hom basis elements through the indecomposable projectives; by bilinearity and projective decomposition this is the subspace divided out in stable Hom. Composition adds lengths, with a zero result if truncated. -/
namespace OMA.S_mo_334796
noncomputable section
abbrev PathIx {n : ℕ} (i s : ZMod n) (k t : ℕ) := {l : ℕ // s + l = i ∧ l < t ∧ t ≤ l+k}

def viaProj (F : Type*) [Field F] {n : ℕ} (c : ZMod n → ℕ) (i s : ZMod n) (k t : ℕ) : Submodule F (PathIx i s k t →₀ F) :=
  Submodule.span F {v | ∃ (j : ZMod n) (a : PathIx i j k (c j)) (b : PathIx j s (c j) t) (l : PathIx i s k t), l.val = b.val+a.val ∧ v = Finsupp.single l 1}

/-- Thus stable Hom is the ordinary path space modulo precisely the indicated coordinate subspace: retain the paths of length strictly less than `c s - k`. -/
theorem main : ∀ (F : Type*) [Field F] (n : ℕ) [NeZero n] (c : ZMod n → ℕ) (hc : ∀ x, 0 < c x ∧ c x ≤ c (x+1)+1) (i s : ZMod n) (k t : ℕ) (hk : 1 ≤ k ∧ k ≤ c i) (ht : 1 ≤ t ∧ t ≤ c s),
  viaProj F c i s k t = Submodule.span F (Set.range (fun l : {l : PathIx i s k t // c s ≤ l.val+k} => Finsupp.single l.val (1:F))) := by sorry
end
end OMA.S_mo_334796
