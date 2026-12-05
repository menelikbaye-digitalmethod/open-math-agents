import FormalConjectures.ErdosProblems.«1082»
import Mathlib

-- Algebraic specialization of the distance pattern and a finite matrix
-- feasibility problem. All off-diagonal values below are squared distances.

namespace OMA.R_Erdos1082_erdos_1082_parts_i_R2

open EuclideanGeometry

/-- Preserve a finite set's distinct points, its strict triangle conditions,
and its distance equalities while specializing its squared distances to real
algebraic numbers. This is an instance of real-closed-field transfer. -/
def H1 : Prop :=
  ∀ A : Finset ℝ², NonTrilinear (A : Set ℝ²) →
    ∃ (φ : ℝ² → ℝ²) (f : ℝ → ℝ),
      Set.InjOn φ (A : Set ℝ²) ∧ NonTrilinear (φ '' (A : Set ℝ²)) ∧
      (∀ r ∈ distanceSet A, IsAlgebraic ℚ (f r)) ∧
      ∀ x ∈ A, ∀ y ∈ A, dist (φ x) (φ y) ^ 2 = f (dist x y)

/-- Finite algebraic feasibility test. The strictly positive triangle
polynomials exclude degenerate triples. A rank at most two would make all
three-by-three minors of the anchored Gram matrix vanish. -/
def H2 : Prop :=
  ∀ (d : ℕ) (S : Finset ℝ), S.card ≤ d → (∀ t ∈ S, IsAlgebraic ℚ t) →
    ∀ D : Matrix (Fin (2*d+2)) (Fin (2*d+2)) ℝ,
      (∀ i, D i i = 0) → (∀ i j, D i j = D j i) →
      (∀ i j, i ≠ j → D i j ∈ S ∧ 0 < D i j) →
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        0 < 4 * D i j * D i k - (D i j + D i k - D j k)^2) →
      2 < (Matrix.of fun i j ↦ D 0 i + D 0 j - D i j).rank

theorem triangle_gram_positive (p q r : EuclideanSpace ℝ (Fin 2))
    (hn : ¬ Collinear ℝ ({p,q,r} : Set _)) :
    0 < 4 * dist p q ^ 2 * dist p r ^ 2 -
      (dist p q ^ 2 + dist p r ^ 2 - dist q r ^ 2)^2 := by
  have htri (a b c : EuclideanSpace ℝ (Fin 2))
      (h : ({a,b,c} : Set _) = {p,q,r}) : dist a c < dist a b + dist b c :=
    dist_lt_dist_add_dist_iff.mpr (fun hb => hn (h ▸ hb.collinear))
  have h₁ := htri q p r (by ext; simp; tauto)
  have h₂ := htri p q r rfl
  have h₃ := htri p r q (by ext; simp; tauto)
  rw [dist_comm q p] at h₁
  rw [dist_comm r q] at h₃
  rw [show 4 * dist p q ^ 2 * dist p r ^ 2 -
        (dist p q ^ 2 + dist p r ^ 2 - dist q r ^ 2)^2 =
      (dist p q + dist p r + dist q r) * (dist p q + dist p r - dist q r) *
      (dist p q + dist q r - dist p r) * (dist p r + dist q r - dist p q) by ring]
  have hsum : 0 < dist p q + dist p r + dist q r := by linarith [dist_nonneg (x := q) (y := r)]
  exact mul_pos (mul_pos (mul_pos hsum (by linarith)) (by linarith)) (by linarith)

theorem anchored_gram_rank {ι : Type*} [Fintype ι]
    (s : ι → EuclideanSpace ℝ (Fin 2)) (o : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.of (fun i j => dist o (s i)^2 + dist o (s j)^2 - dist (s i) (s j)^2)).rank ≤ 2 := by
  classical
  let L : Matrix ι (Fin 2) ℝ := Matrix.of fun i j => 2 * (s i j - o j)
  let R : Matrix (Fin 2) ι ℝ := Matrix.of fun j i => s i j - o j
  have h : Matrix.of (fun i j => dist o (s i)^2 + dist o (s j)^2 - dist (s i) (s j)^2) = L*R := by
    ext i j
    simp [L, R, Matrix.mul_apply, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ, Real.dist_eq]
    ring
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

theorem main : H1 → H2 → type_of% @Erdos1082.erdos_1082.parts.i := by
  classical
  intro hspec hmatrix A hA
  by_contra! hbad
  let d := distinctDistances A
  have hsize : 2*d + 2 ≤ A.card := by dsimp [d]; omega
  obtain ⟨B,hBA,hB⟩ := Finset.exists_subset_card_eq hsize
  let e : B ≃ Fin (2*d+2) := Fintype.equivFinOfCardEq (by simpa using hB)
  let x : Fin (2*d+2) → ℝ² := fun i ↦ (e.symm i).val
  have hx (i) : x i ∈ A := hBA (e.symm i).property
  have hinj : Function.Injective x := Subtype.val_injective.comp e.symm.injective
  obtain ⟨φ,f,hφ,hN,halg,hf⟩ := hspec A hA
  let y := φ ∘ x
  have hy (i) : y i ∈ φ '' (A : Set ℝ²) := ⟨x i, hx i, rfl⟩
  have hyinj : Function.Injective y := fun i j hij => hinj (hφ (hx i) (hx j) hij)
  let D := Matrix.of fun i j ↦ dist (y i) (y j) ^ 2
  let S := (distanceSet A).image f
  have hc : S.card ≤ d := Finset.card_image_le
  have ha : ∀ r ∈ S, IsAlgebraic ℚ r := by
    intro r hr
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    exact halg t ht
  have hdiag (i) : D i i = 0 := by simp [D]
  have hsym (i j) : D i j = D j i := by simp [D, dist_comm (y i) (y j)]
  have hentry (i j) (hne : i ≠ j) : D i j ∈ S ∧ 0 < D i j := by
    change dist (φ (x i)) (φ (x j)) ^ 2 ∈ S ∧ 0 < dist (y i) (y j) ^ 2
    refine ⟨?_, sq_pos_of_pos (dist_pos.mpr (hyinj.ne hne))⟩
    rw [hf _ (hx i) _ (hx j)]
    apply Finset.mem_image.mpr
    refine ⟨dist (x i) (x j), ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨(x i,x j), Finset.mem_offDiag.mpr ⟨hx i,hx j,hinj.ne hne⟩,rfl⟩
  have hpos (i j k) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      0 < 4 * D i j * D i k - (D i j + D i k - D j k)^2 :=
    triangle_gram_positive _ _ _ (hN (hy i) (hy j) (hy k)
      (hyinj.ne hij) (hyinj.ne hjk) (hyinj.ne hik))
  exact (hmatrix d S hc ha D hdiag hsym hentry hpos).not_ge (anchored_gram_rank y (y 0))

end OMA.R_Erdos1082_erdos_1082_parts_i_R2
