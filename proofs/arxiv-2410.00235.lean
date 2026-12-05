import OMAStatements.S_arxiv_2410_00235
import Mathlib

-- Lemma 3.4 of arXiv:2410.00235. Self-adjointness passes to powers, which gives the inclusion
-- of the image in the perpendicular of the kernel; the dimensions agree by rank-nullity and
-- the dimension formula for the perpendicular of a subspace under a nondegenerate form.

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_00235.main := by
  intro n V _ _ _ hV B hB halt x hx j
  have hpow : ∀ k : ℕ, ∀ v w : V, B ((x ^ k) v) w = B v ((x ^ k) w) := by
    intro k
    induction k with
    | zero => intro v w; simp
    | succ k ih =>
      intro v w
      have e1 : (x ^ (k + 1)) v = (x ^ k) (x v) := by rw [pow_succ]; rfl
      have e2 : (x ^ (k + 1)) w = x ((x ^ k) w) := by rw [pow_succ']; rfl
      rw [e1, e2, ih, hx]
  have hle : LinearMap.range (x ^ j) ≤ B.orthogonal (LinearMap.ker (x ^ j)) := by
    rintro w ⟨u, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    change B z ((x ^ j) u) = 0
    rw [← hpow, hz]
    simp
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h1 := LinearMap.BilinForm.finrank_orthogonal hB (LinearMap.ker (x ^ j))
  have h2 := LinearMap.finrank_range_add_finrank_ker (x ^ j)
  omega
