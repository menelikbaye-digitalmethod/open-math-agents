import OMAReductions.R_riemannZeta_distinct_prop_lt_R1_H1_R1
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Stability rank-trace inequality with disjoint 3×3 pinching

Proves `riemannZeta.distinct_prop_lt.R1.H1.R1.H1`: for real matrices `V : Matrix (Fin d) (Fin r) ℝ`
with column norms at most 1 and symmetric `Q : Matrix (Fin d) (Fin d) ℝ` with at most `b` positive
eigenvalues, and any `n` disjoint 3-element subsets of columns of `V`,

  `2 tr(V Vᵀ) + 4 tr(Q) - 4 b - r + ∑ i, ((Vᵀ V)_{a₀,a₁}² + (Vᵀ V)_{a₁,a₂}² + (Vᵀ V)_{a₀,a₂}²) ≤ ‖V Vᵀ + Q‖_F²`.

Adapts the real-matrix stability rank-trace and Jensen pinching arguments from
`anthropics/formal-math` (`Zeta23/LinAlg`, Apache-2.0) and `Oliverds321/simple-zeros`
(`ZetaS/LinAlg`, Apache-2.0) into a self-contained single-file proof.
-/

noncomputable section

open Matrix Finset
open scoped BigOperators ComplexOrder

namespace OMA.H1LinAlg

/-- Convex stability function `Ψ(p) = (p - 1)²` for `p ≤ 2`, and `2p - 3` for `p > 2`. -/
def Psi (p : ℝ) : ℝ := if p ≤ 2 then (p - 1) ^ 2 else 2 * p - 3

lemma psi_nonneg (p : ℝ) : 0 ≤ Psi p := by
  unfold Psi
  split_ifs with h
  · positivity
  · linarith

lemma psi_zero : Psi 0 = 1 := by
  unfold Psi
  norm_num

lemma psi_le_min (p m : ℝ) (hm : 0 ≤ m) : Psi p ≤ (p - m - 1) ^ 2 + 2 * m := by
  unfold Psi
  split_ifs with h
  · nlinarith [mul_nonneg hm (show 0 ≤ m - 2 * p + 4 by linarith)]
  · nlinarith [sq_nonneg (p - m - 2)]

lemma psi_step (p m : ℝ) (hm : 0 ≤ m) : (Psi p - 1) + 2 * p - 4 * m ≤ (p - m) ^ 2 := by
  have := psi_le_min p m hm
  nlinarith

lemma psi_ge_half_sq {p : ℝ} (hp : p ≤ 3) : (p - 1) ^ 2 / 2 ≤ Psi p := by
  unfold Psi
  split_ifs with h
  · nlinarith [sq_nonneg (p - 1)]
  · nlinarith [sq_nonneg (p - 3)]

lemma psi_supporting_line (z t : ℝ) :
    (if z ≤ 2 then (z - 1) ^ 2 + 2 * (z - 1) * (t - z) else 2 * t - 3) ≤ Psi t := by
  unfold Psi
  split_ifs with hz ht ht
  · nlinarith [sq_nonneg (t - z)]
  · nlinarith [mul_nonneg (show 0 ≤ 2 - z by linarith) (show 0 ≤ t - 2 by linarith),
      sq_nonneg (z - 2)]
  · nlinarith [sq_nonneg (t - 2)]
  · linarith

lemma psi_convex : ConvexOn ℝ (Set.Ici (0 : ℝ)) Psi := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x _ y _ a b ha hb hab
  set z := a * x + b * y
  have hx := psi_supporting_line z x
  have hy := psi_supporting_line z y
  have hcomb :
      a * (if z ≤ 2 then (z - 1) ^ 2 + 2 * (z - 1) * (x - z) else 2 * x - 3) +
      b * (if z ≤ 2 then (z - 1) ^ 2 + 2 * (z - 1) * (y - z) else 2 * y - 3) = Psi z := by
    unfold Psi
    split_ifs with hz
    · have : a * (x - z) + b * (y - z) = 0 := by
        calc a * (x - z) + b * (y - z) = (a * x + b * y) - (a + b) * z := by ring
          _ = z - 1 * z := by rw [hab]
          _ = 0 := by ring
      calc a * ((z - 1) ^ 2 + 2 * (z - 1) * (x - z)) +
            b * ((z - 1) ^ 2 + 2 * (z - 1) * (y - z))
          = (a + b) * (z - 1) ^ 2 + 2 * (z - 1) * (a * (x - z) + b * (y - z)) := by ring
        _ = (z - 1) ^ 2 := by rw [hab, this]; ring
    · calc a * (2 * x - 3) + b * (2 * y - 3) = 2 * (a * x + b * y) - 3 * (a + b) := by ring
        _ = 2 * z - 3 := by rw [hab]; ring
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

/- ### Real symmetric spectral helpers -/

section RealSym

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma frobSq_eq_trace_mul_self {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∑ i, ∑ j, A i j ^ 2 = (A * A).trace := by
  have hsym : ∀ i j, A j i = A i j := fun i j => by
    have := congrFun (congrFun hA.eq i) j
    simpa [conjTranspose_apply] using this
  unfold Matrix.trace
  simp only [diag_apply, mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hsym i j, sq]

lemma trace_eq_sum_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A.trace = ∑ i, hA.eigenvalues i := by
  simpa using hA.trace_eq_sum_eigenvalues

lemma trace_mul_self_eq_sum_sq_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, hA.eigenvalues i ^ 2 := by
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  set D : Matrix n n ℝ := diagonal hA.eigenvalues
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hspec : A = U * D * star U := by
    have h := hA.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply] using h
  calc (A * A).trace = ((U * D * star U) * (U * D * star U)).trace := by rw [hspec]
    _ = (U * (D * (star U * U) * D) * star U).trace := by simp [mul_assoc]
    _ = (U * (D * D) * star U).trace := by rw [hU, mul_one]
    _ = (star U * U * (D * D)).trace := by rw [trace_mul_comm, mul_assoc]
    _ = (D * D).trace := by rw [hU, one_mul]
    _ = ∑ i, hA.eigenvalues i ^ 2 := by
        simp [D, Matrix.trace, diag_apply, diagonal_mul_diagonal, sq]

/-- Spectral functional calculus `U * diag(f ∘ λ) * Uᵀ`. -/
def specMap {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n ℝ :=
  (hA.eigenvectorUnitary : Matrix n n ℝ) * diagonal (fun i => f (hA.eigenvalues i)) *
    star (hA.eigenvectorUnitary : Matrix n n ℝ)

lemma specMap_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (specMap hA f).IsHermitian := by
  unfold specMap
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  set D : Matrix n n ℝ := diagonal (fun i => f (hA.eigenvalues i))
  have hD : D.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (funext fun i => by simp)
  change (U * D * star U)ᴴ = U * D * star U
  rw [conjTranspose_mul, conjTranspose_mul, Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose,
    hD.eq, mul_assoc]

lemma specMap_posSemidef {A : Matrix n n ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (specMap hA f).PosSemidef := by
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  set D : Matrix n n ℝ := diagonal (fun i => f (hA.eigenvalues i))
  have hD : D.PosSemidef := PosSemidef.diagonal hf
  simpa [specMap, U, D, Matrix.star_eq_conjTranspose] using hD.mul_mul_conjTranspose_same U

lemma specMap_mul {A : Matrix n n ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    specMap hA f * specMap hA g = specMap hA (fun x => f x * g x) := by
  unfold specMap
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  calc U * diagonal (fun i => f (hA.eigenvalues i)) * star U *
        (U * diagonal (fun i => g (hA.eigenvalues i)) * star U)
      = U * (diagonal (fun i => f (hA.eigenvalues i)) * (star U * U) *
          diagonal (fun i => g (hA.eigenvalues i))) * star U := by simp [mul_assoc]
    _ = U * diagonal (fun i => f (hA.eigenvalues i) * g (hA.eigenvalues i)) * star U := by
        rw [hU, mul_one, diagonal_mul_diagonal]

lemma specMap_sub {A : Matrix n n ℝ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    specMap hA (fun x => f x - g x) = specMap hA f - specMap hA g := by
  unfold specMap
  have hd : diagonal (fun i => f (hA.eigenvalues i) - g (hA.eigenvalues i)) =
      diagonal (fun i => f (hA.eigenvalues i)) - diagonal (fun i => g (hA.eigenvalues i)) := by
    ext i j; simp [diagonal_apply]; split_ifs <;> ring
  rw [hd, mul_sub, sub_mul]

lemma specMap_id {A : Matrix n n ℝ} (hA : A.IsHermitian) : specMap hA id = A := by
  have h := hA.spectral_theorem
  simpa [specMap, Unitary.conjStarAlgAut_apply] using h.symm

lemma specMap_trace {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (specMap hA f).trace = ∑ i, f (hA.eigenvalues i) := by
  unfold specMap
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  rw [trace_mul_comm, ← mul_assoc, hU, one_mul]
  simp [Matrix.trace, diag_apply]

lemma trace_mul_nonneg_of_posSemidef {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  set U : Matrix n n ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  have hspec : A = U * diagonal hA.isHermitian.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.isHermitian.spectral_theorem
  have h1 : (A * B).trace = (diagonal hA.isHermitian.eigenvalues * (star U * B * U)).trace := by
    conv_lhs => rw [hspec]
    rw [mul_assoc U, mul_assoc U, trace_mul_comm U]
    simp [mul_assoc]
  rw [h1]
  unfold Matrix.trace
  simp only [diag_apply, diagonal_mul]
  refine sum_nonneg fun i _ => mul_nonneg (hA.eigenvalues_nonneg i) ?_
  have hU' : (star U * B * U).PosSemidef := by
    simpa [Matrix.star_eq_conjTranspose] using hB.conjTranspose_mul_mul_same U
  exact hU'.diag_nonneg

/- ### Von Neumann trace inequality for real symmetric matrices -/

lemma trace_mul_eq_eigenvalue_bilinear {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = ∑ k, ∑ l, hA.eigenvalues k *
      ((star (hA.eigenvectorUnitary : Matrix n n ℝ) *
        (hB.eigenvectorUnitary : Matrix n n ℝ)) k l) ^ 2 * hB.eigenvalues l := by
  set Ua : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
  set Ub : Matrix n n ℝ := (hB.eigenvectorUnitary : Matrix n n ℝ)
  set Da : Matrix n n ℝ := diagonal hA.eigenvalues
  set Db : Matrix n n ℝ := diagonal hB.eigenvalues
  set W : Matrix n n ℝ := star Ua * Ub
  have hUa : star Ua * Ua = 1 := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have hspecA : A = Ua * Da * star Ua := by
    simpa [Ua, Da, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hspecB : B = Ub * Db * star Ub := by
    simpa [Ub, Db, Unitary.conjStarAlgAut_apply] using hB.spectral_theorem
  have hAB : (A * B).trace = (Da * W * Db * star W).trace := by
    have hWstar : star W = star Ub * Ua := by simp [W]
    calc (A * B).trace = (Ua * Da * star Ua * (Ub * Db * star Ub)).trace := by rw [hspecA, hspecB]
      _ = (Ua * (Da * (star Ua * Ub) * Db * star Ub)).trace := by simp [mul_assoc]
      _ = (Da * W * Db * star Ub * Ua).trace := by
          rw [trace_mul_comm]
      _ = (Da * W * Db * star W).trace := by
          rw [hWstar]; simp only [mul_assoc]
  rw [hAB]
  unfold Matrix.trace
  simp only [diag_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_diagonal, diagonal_mul, star_apply, star_trivial]
  ring

lemma sqMatrix_mem_doublyStochastic {W : Matrix n n ℝ} (hW : W ∈ Matrix.unitaryGroup n ℝ) :
    (Matrix.of fun i j => W i j ^ 2) ∈ doublyStochastic ℝ n := by
  rw [mem_doublyStochastic]
  refine ⟨fun i j => sq_nonneg _, ?_, ?_⟩
  · ext i
    have h1 : (W * star W) i i = (1 : Matrix n n ℝ) i i :=
      congrArg (fun M : Matrix n n ℝ => M i i) (Unitary.mul_star_self_of_mem hW)
    simp only [Matrix.mul_apply, star_apply, star_trivial, Matrix.one_apply_eq] at h1
    simpa [mulVec, dotProduct, sq] using h1
  · ext j
    have h2 : (star W * W) j j = (1 : Matrix n n ℝ) j j :=
      congrArg (fun M : Matrix n n ℝ => M j j) (Unitary.star_mul_self_of_mem hW)
    simp only [Matrix.mul_apply, star_apply, star_trivial, Matrix.one_apply_eq] at h2
    simpa [vecMul, dotProduct, sq] using h2

lemma bilinear_doublyStochastic_le {a b : n → ℝ} (hab : Monovary a b)
    {S : Matrix n n ℝ} (hS : S ∈ doublyStochastic ℝ n) :
    ∑ k, ∑ l, a k * S k l * b l ≤ ∑ k, a k * b k := by
  have hlhs : ∑ k, ∑ l, a k * S k l * b l = ∑ k, a k * (S *ᵥ b) k := by
    simp only [mulVec, dotProduct, mul_sum, mul_assoc]
  rw [hlhs]
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hS
  rw [← hw_eq]
  simp only [sum_mulVec, smul_mulVec, permMatrix_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply, mul_sum]
  rw [sum_comm]
  calc ∑ σ : Equiv.Perm n, ∑ k, a k * (w σ * b (σ k))
      = ∑ σ, w σ * ∑ k, a k * b (σ k) := by
        refine sum_congr rfl fun σ _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ ∑ σ, w σ * ∑ k, a k * b k :=
        sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hab.sum_mul_comp_perm_le_sum_mul (σ := σ)) (hw_nonneg σ)
    _ = ∑ k, a k * b k := by rw [← sum_mul, hw_sum, one_mul]

lemma antitone_monovary {ι : Type*} [LinearOrder ι] {f g : ι → ℝ}
    (hf : Antitone f) (hg : Antitone g) : Monovary f g :=
  fun _ _ hgij => hf (not_lt.mp fun hij => hgij.not_ge (hg hij.le))

theorem vonNeumann_real {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace ≤ ∑ i, hA.eigenvalues₀ i * hB.eigenvalues₀ i := by
  rw [trace_mul_eq_eigenvalue_bilinear hA hB]
  set W : Matrix n n ℝ := star (hA.eigenvectorUnitary : Matrix n n ℝ) *
    (hB.eigenvectorUnitary : Matrix n n ℝ)
  have hW : W ∈ Matrix.unitaryGroup n ℝ :=
    mul_mem (Unitary.star_mem hA.eigenvectorUnitary.2) hB.eigenvectorUnitary.2
  have hDS := sqMatrix_mem_doublyStochastic hW
  set e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _) with he_def
  have hevA : ∀ k, hA.eigenvalues (e k) = hA.eigenvalues₀ k := fun k => by
    simp [Matrix.IsHermitian.eigenvalues, he_def]
  have hevB : ∀ k, hB.eigenvalues (e k) = hB.eigenvalues₀ k := fun k => by
    simp [Matrix.IsHermitian.eigenvalues, he_def]
  have hre : ∑ k, ∑ l, hA.eigenvalues k * W k l ^ 2 * hB.eigenvalues l =
      ∑ k, ∑ l, hA.eigenvalues₀ k * W (e k) (e l) ^ 2 * hB.eigenvalues₀ l := by
    rw [← e.sum_comp]
    refine sum_congr rfl fun k _ => ?_
    rw [← e.sum_comp]
    simp only [hevA, hevB]
  rw [hre]
  have hS : (Matrix.of fun k l => W (e k) (e l) ^ 2) ∈ doublyStochastic ℝ (Fin (Fintype.card n)) := by
    rw [mem_doublyStochastic] at hDS ⊢
    refine ⟨fun k l => sq_nonneg _, ?_, ?_⟩
    · ext k
      have h1 := congrFun hDS.2.1 (e k)
      simp only [mulVec, dotProduct, Matrix.of_apply, Pi.one_apply, mul_one] at h1 ⊢
      rw [e.sum_comp (fun x => W (e k) x ^ 2)]
      exact h1
    · ext l
      have h2 := congrFun hDS.2.2 (e l)
      simp only [vecMul, dotProduct, Matrix.of_apply, Pi.one_apply, one_mul] at h2 ⊢
      rw [e.sum_comp (fun x => W x (e l) ^ 2)]
      exact h2
  exact bilinear_doublyStochastic_le
    (antitone_monovary hA.eigenvalues₀_antitone hB.eigenvalues₀_antitone) hS

open Polynomial in
/-- Eigenvalue sum transfer between `Vᵀ * V` and `V * Vᵀ` for `f 0 = 0`. -/
lemma sum_eig_transfer {r : Type*} [Fintype r] [DecidableEq r]
    (V : Matrix n r ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f ((isHermitian_conjTranspose_mul_self V).eigenvalues i) =
    ∑ j, f ((isHermitian_mul_conjTranspose_self V).eigenvalues j) := by
  set hM := isHermitian_conjTranspose_mul_self V
  set hP := isHermitian_mul_conjTranspose_self V
  have key := charpoly_mul_comm' Vᴴ V
  have hne1 : (X ^ Fintype.card n * (Vᴴ * V).charpoly : ℝ[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero
  have hne2 : (X ^ Fintype.card r * (V * Vᴴ).charpoly : ℝ[X]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero
  have hroots := congrArg Polynomial.roots key
  rw [roots_mul hne1, roots_mul hne2, roots_X_pow, roots_X_pow,
    hM.roots_charpoly_eq_eigenvalues, hP.roots_charpoly_eq_eigenvalues] at hroots
  have hsum := congrArg (fun s : Multiset ℝ => (s.map f).sum) hroots
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, hf, smul_zero, zero_add,
    Multiset.map_map, Function.comp_apply] at hsum
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  exact hsum

/-- Stability rank-trace inequality on real symmetric matrices:
`2 tr(V Vᵀ) + 4 tr(Q) - 4 b - |r| + ∑_c Ψ(λ_c(Vᵀ V)) ≤ ‖V Vᵀ + Q‖_F²`. -/
theorem stab_rank_trace {r : Type*} [Fintype r] [DecidableEq r]
    (V : Matrix n r ℝ) {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) {b : ℕ}
    (hb : (Finset.univ.filter fun j => 0 < hQ.eigenvalues j).card ≤ b) :
    2 * (V * Vᵀ).trace + 4 * Q.trace - 4 * (b : ℝ) - (Fintype.card r : ℝ) +
      ∑ c, Psi ((isHermitian_conjTranspose_mul_self V).eigenvalues c) ≤
      ∑ j, ∑ k, ((V * Vᵀ + Q) j k) ^ 2 := by
  set P : Matrix n n ℝ := V * Vᵀ
  have hP_psd : P.PosSemidef := by simpa [P, Matrix.conjTranspose_eq_transpose_of_trivial] using
    posSemidef_self_mul_conjTranspose V
  have hP : P.IsHermitian := hP_psd.isHermitian
  set Qp : Matrix n n ℝ := specMap hQ (fun x => max x 0)
  set Qm : Matrix n n ℝ := specMap hQ (fun x => max (-x) 0)
  have hQp_psd : Qp.PosSemidef := specMap_posSemidef hQ (fun _ => le_max_right _ _)
  have hQm_psd : Qm.PosSemidef := specMap_posSemidef hQ (fun _ => le_max_right _ _)
  have hQp_herm : Qp.IsHermitian := hQp_psd.isHermitian
  have hQm_herm : Qm.IsHermitian := hQm_psd.isHermitian
  have hQ_eq : Q = Qp - Qm := by
    rw [← specMap_sub]
    have hf : (fun x : ℝ => max x 0 - max (-x) 0) = id := by
      funext x; dsimp [id]; rcases le_total 0 x with hx | hx <;> simp [hx]
    rw [hf, specMap_id]
  have hQpQm : Qp * Qm = 0 := by
    rw [specMap_mul]
    have hf : (fun x : ℝ => max x 0 * max (-x) 0) = fun _ => 0 := by
      funext x; rcases le_total 0 x with hx | hx
      · rw [max_eq_right (neg_nonpos.mpr hx), mul_zero]
      · rw [max_eq_right hx, zero_mul]
    rw [hf]
    simp [specMap]
  have hQmQp : Qm * Qp = 0 := by
    rw [specMap_mul]
    have hf : (fun x : ℝ => max (-x) 0 * max x 0) = fun _ => 0 := by
      funext x; rcases le_total 0 x with hx | hx
      · rw [max_eq_right (neg_nonpos.mpr hx), zero_mul]
      · rw [max_eq_right hx, mul_zero]
    rw [hf]
    simp [specMap]
  -- Expand Frobenius norm squared
  have hFrob : ∑ j, ∑ k, ((P + Q) j k) ^ 2 =
      (P * P).trace + 2 * (P * Qp).trace - 2 * (P * Qm).trace +
      (Qp * Qp).trace + (Qm * Qm).trace := by
    rw [frobSq_eq_trace_mul_self (hP.add hQ), hQ_eq]
    have hexp : (P + (Qp - Qm)) * (P + (Qp - Qm)) =
        P * P + P * Qp - P * Qm + Qp * P - Qm * P + Qp * Qp + Qm * Qm := by
      calc (P + (Qp - Qm)) * (P + (Qp - Qm))
          = P * P + P * Qp - P * Qm + Qp * P - Qm * P +
            Qp * Qp - Qp * Qm - Qm * Qp + Qm * Qm := by noncomm_ring
        _ = P * P + P * Qp - P * Qm + Qp * P - Qm * P + Qp * Qp + Qm * Qm := by
            rw [hQpQm, hQmQp]; abel
    rw [hexp]
    simp only [trace_add, trace_sub]
    rw [trace_mul_comm Qp P, trace_mul_comm Qm P]
    ring
  have hPQp : 0 ≤ (P * Qp).trace := trace_mul_nonneg_of_posSemidef hP_psd hQp_psd
  -- Bound `(Qp * Qp).trace ≥ 4 * Qp.trace - 4 * b`
  have hQp_sq : 4 * Qp.trace - 4 * (b : ℝ) ≤ (Qp * Qp).trace := by
    have htr : Qp.trace = ∑ j, max (hQ.eigenvalues j) 0 := specMap_trace hQ _
    have hsq : (Qp * Qp).trace = ∑ j, max (hQ.eigenvalues j) 0 ^ 2 := by
      rw [specMap_mul, specMap_trace]
      exact sum_congr rfl fun j _ => (sq _).symm
    rw [htr, hsq]
    have hpt : ∀ j, 4 * max (hQ.eigenvalues j) 0 -
        (if 0 < hQ.eigenvalues j then (4 : ℝ) else 0) ≤ max (hQ.eigenvalues j) 0 ^ 2 := by
      intro j
      split_ifs with hj
      · rw [max_eq_left hj.le]; nlinarith [sq_nonneg (hQ.eigenvalues j - 2)]
      · rw [max_eq_right (not_lt.mp hj)]; norm_num
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => hpt j
    rw [sum_sub_distrib, ← mul_sum, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul] at hsum
    have hb' : ((Finset.univ.filter fun j => 0 < hQ.eigenvalues j).card : ℝ) ≤ (b : ℝ) :=
      Nat.cast_le.mpr hb
    linarith
  -- Von Neumann on `(P, Qm)`
  have hVN : (P * Qm).trace ≤ ∑ i, hP.eigenvalues₀ i * hQm_herm.eigenvalues₀ i :=
    vonNeumann_real hP hQm_herm
  set e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _) with he_def
  have hP_tr : P.trace = ∑ i, hP.eigenvalues₀ i := by
    rw [trace_eq_sum_eigenvalues hP, ← e.sum_comp]
    exact sum_congr rfl fun i _ => by simp [Matrix.IsHermitian.eigenvalues, he_def]
  have hP_sq : (P * P).trace = ∑ i, hP.eigenvalues₀ i ^ 2 := by
    rw [trace_mul_self_eq_sum_sq_eigenvalues hP, ← e.sum_comp]
    exact sum_congr rfl fun i _ => by simp [Matrix.IsHermitian.eigenvalues, he_def]
  have hQm_tr : Qm.trace = ∑ i, hQm_herm.eigenvalues₀ i := by
    rw [trace_eq_sum_eigenvalues hQm_herm, ← e.sum_comp]
    exact sum_congr rfl fun i _ => by simp [Matrix.IsHermitian.eigenvalues, he_def]
  have hQm_sq : (Qm * Qm).trace = ∑ i, hQm_herm.eigenvalues₀ i ^ 2 := by
    rw [trace_mul_self_eq_sum_sq_eigenvalues hQm_herm, ← e.sum_comp]
    exact sum_congr rfl fun i _ => by simp [Matrix.IsHermitian.eigenvalues, he_def]
  have hdiff : ∑ i, (Psi (hP.eigenvalues₀ i) - 1) + 2 * P.trace - 4 * Qm.trace ≤
      (P * P).trace - 2 * (P * Qm).trace + (Qm * Qm).trace := by
    have h1 : ∑ i, ((Psi (hP.eigenvalues₀ i) - 1) + 2 * hP.eigenvalues₀ i -
        4 * hQm_herm.eigenvalues₀ i) ≤
        ∑ i, (hP.eigenvalues₀ i - hQm_herm.eigenvalues₀ i) ^ 2 :=
      sum_le_sum fun i _ => psi_step (hP.eigenvalues₀ i) (hQm_herm.eigenvalues₀ i)
        (by
          have := hQm_psd.eigenvalues_nonneg (e i)
          simpa [Matrix.IsHermitian.eigenvalues, he_def] using this)
    have h2 : ∑ i, (hP.eigenvalues₀ i - hQm_herm.eigenvalues₀ i) ^ 2 =
        ∑ i, hP.eigenvalues₀ i ^ 2 - 2 * ∑ i, hP.eigenvalues₀ i * hQm_herm.eigenvalues₀ i +
        ∑ i, hQm_herm.eigenvalues₀ i ^ 2 := by
      have he : ∀ i, (hP.eigenvalues₀ i - hQm_herm.eigenvalues₀ i) ^ 2 =
          hP.eigenvalues₀ i ^ 2 - 2 * (hP.eigenvalues₀ i * hQm_herm.eigenvalues₀ i) +
          hQm_herm.eigenvalues₀ i ^ 2 := fun i => by ring
      simp_rw [he, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have h3 : ∑ i, ((Psi (hP.eigenvalues₀ i) - 1) + 2 * hP.eigenvalues₀ i -
        4 * hQm_herm.eigenvalues₀ i) =
        ∑ i, (Psi (hP.eigenvalues₀ i) - 1) + 2 * P.trace - 4 * Qm.trace := by
      rw [hP_tr, hQm_tr]
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [h3] at h1
    rw [hP_sq, hQm_sq]
    linarith
  have hQ_tr : Q.trace = Qp.trace - Qm.trace := by rw [hQ_eq, trace_sub]
  -- Transfer `∑ (Psi - 1)` from `V * Vᵀ` to `Vᵀ * V`
  have htrans : ∑ c, Psi ((isHermitian_conjTranspose_mul_self V).eigenvalues c) -
      (Fintype.card r : ℝ) = ∑ i, (Psi (hP.eigenvalues₀ i) - 1) := by
    have h0 : Psi 0 - 1 = 0 := by rw [psi_zero]; ring
    have htr := sum_eig_transfer V (fun x => Psi x - 1) h0
    have hlhs : ∑ c, (Psi ((isHermitian_conjTranspose_mul_self V).eigenvalues c) - 1) =
        ∑ c, Psi ((isHermitian_conjTranspose_mul_self V).eigenvalues c) - (Fintype.card r : ℝ) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hrhs : ∑ j, (Psi ((isHermitian_mul_conjTranspose_self V).eigenvalues j) - 1) =
        ∑ i, (Psi (hP.eigenvalues₀ i) - 1) := by
      rw [← e.sum_comp]
      refine sum_congr rfl fun i _ => ?_
      have hPe : (isHermitian_mul_conjTranspose_self V).eigenvalues (e i) = hP.eigenvalues₀ i := by
        simp [Matrix.IsHermitian.eigenvalues, he_def]
      rw [hPe]
    linarith
  linarith

/- ### Jensen trace pinching for real PSD matrices -/

lemma hermForm_eigen {X : Matrix n n ℝ} (hX : X.IsHermitian) (x : n → ℝ) :
    x ⬝ᵥ (X *ᵥ x) = ∑ k, hX.eigenvalues k *
      ((star (hX.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) k) ^ 2 := by
  set U : Matrix n n ℝ := (hX.eigenvectorUnitary : Matrix n n ℝ)
  set D : Matrix n n ℝ := diagonal hX.eigenvalues
  have hspec : X = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hX.spectral_theorem
  have hU_T : Uᵀ = star U := by rfl
  conv_lhs => rw [hspec]
  calc x ⬝ᵥ ((U * D * star U) *ᵥ x)
      = x ⬝ᵥ (U *ᵥ (D *ᵥ (star U *ᵥ x))) := by rw [mul_assoc U D (star U), ← mulVec_mulVec, ← mulVec_mulVec]
    _ = (Uᵀ *ᵥ x) ⬝ᵥ (D *ᵥ (star U *ᵥ x)) := by rw [dotProduct_mulVec, ← mulVec_transpose]
    _ = (star U *ᵥ x) ⬝ᵥ (D *ᵥ (star U *ᵥ x)) := by rw [hU_T]
    _ = ∑ k, hX.eigenvalues k * ((star U *ᵥ x) k) ^ 2 := by
        simp [D, dotProduct, mulVec_diagonal]; refine sum_congr rfl fun k _ => by ring

lemma parseval_U {X : Matrix n n ℝ} (hX : X.IsHermitian) (x : n → ℝ) :
    ∑ k, ((star (hX.eigenvectorUnitary : Matrix n n ℝ) *ᵥ x) k) ^ 2 = ∑ i, x i ^ 2 := by
  set U : Matrix n n ℝ := (hX.eigenvectorUnitary : Matrix n n ℝ)
  have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.2
  have hU_T : (star U)ᵀ = U := by
    ext i j; simp [star_apply]
  calc ∑ k, ((star U *ᵥ x) k) ^ 2
      = (star U *ᵥ x) ⬝ᵥ (star U *ᵥ x) := by simp [dotProduct, sq]
    _ = ((star U *ᵥ x) ᵥ* star U) ⬝ᵥ x := by rw [dotProduct_mulVec]
    _ = ((star U)ᵀ *ᵥ (star U *ᵥ x)) ⬝ᵥ x := by rw [← mulVec_transpose]
    _ = ((U * star U) *ᵥ x) ⬝ᵥ x := by rw [hU_T, mulVec_mulVec]
    _ = x ⬝ᵥ x := by rw [hU, one_mulVec]
    _ = ∑ i, x i ^ 2 := by simp [dotProduct, sq]

lemma unitary_col_inner {X : Matrix n n ℝ} (hX : X.IsHermitian) (k j : n) :
    ∑ s, (hX.eigenvectorUnitary : Matrix n n ℝ) s k *
      (hX.eigenvectorUnitary : Matrix n n ℝ) s j = if k = j then 1 else 0 := by
  have hU : star (hX.eigenvectorUnitary : Matrix n n ℝ) *
      (hX.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.2
  have := congrFun (congrFun hU k) j
  simpa [mul_apply, star_apply, one_apply] using this

lemma jensen_trace {P : Type*} [Fintype P] {X : Matrix n n ℝ} (hX : X.PosSemidef)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (w : P → n → ℝ)
    (hunit : ∀ p, ∑ i, w p i ^ 2 = 1)
    (hpars : ∀ y : n → ℝ, ∑ p, (y ⬝ᵥ w p) ^ 2 = ∑ i, y i ^ 2) :
    ∑ p, f (w p ⬝ᵥ (X *ᵥ w p)) ≤ ∑ k, f (hX.isHermitian.eigenvalues k) := by
  set hXh := hX.isHermitian
  set U : Matrix n n ℝ := (hXh.eigenvectorUnitary : Matrix n n ℝ)
  set c : P → n → ℝ := fun p k => (star U *ᵥ w p) k
  have hsum1 : ∀ p, ∑ k, c p k ^ 2 = 1 := fun p => by
    rw [← hunit p]; exact parseval_U hXh (w p)
  have hjen : ∀ p, f (w p ⬝ᵥ (X *ᵥ w p)) ≤ ∑ k, c p k ^ 2 * f (hXh.eigenvalues k) := by
    intro p
    have h := hf.map_sum_le (t := univ) (w := fun k => c p k ^ 2) (p := hXh.eigenvalues)
      (fun k _ => sq_nonneg _) (hsum1 p) (fun k _ => Set.mem_Ici.mpr (hX.eigenvalues_nonneg k))
    simp only [smul_eq_mul] at h
    rw [hermForm_eigen hXh]
    have e : ∑ k, hXh.eigenvalues k * c p k ^ 2 = ∑ k, c p k ^ 2 * hXh.eigenvalues k :=
      sum_congr rfl fun k _ => mul_comm _ _
    rw [e]; exact h
  have hcol : ∀ k, ∑ p, c p k ^ 2 = 1 := by
    intro k
    have h1 := hpars (fun i => U i k)
    have h2 : ∀ p, c p k = (fun i => U i k) ⬝ᵥ w p := fun p => by
      simp [c, mulVec, dotProduct, star_apply]
    simp only [h2]
    rw [h1]
    have := unitary_col_inner hXh k k
    simpa [U, sq] using this
  calc ∑ p, f (w p ⬝ᵥ (X *ᵥ w p))
      ≤ ∑ p, ∑ k, c p k ^ 2 * f (hXh.eigenvalues k) := sum_le_sum fun p _ => hjen p
    _ = ∑ k, (∑ p, c p k ^ 2) * f (hXh.eigenvalues k) := by
        rw [Finset.sum_comm]; simp [Finset.sum_mul]
    _ = ∑ k, f (hXh.eigenvalues k) := by simp [hcol]

/-- Disjoint 3×3 block pinching for `Ψ` on a real PSD matrix `G` with diagonal entries `≤ 1`. -/
theorem pinch_3x3 {G : Matrix n n ℝ} (hG : G.PosSemidef)
    (hdiag : ∀ c, G c c ≤ 1) {m : ℕ} (idx : Fin m → Fin 3 → n)
    (hidx : Function.Injective (fun p : Fin m × Fin 3 => idx p.1 p.2)) :
    ∑ i : Fin m, (G (idx i 0) (idx i 1) ^ 2 + G (idx i 1) (idx i 2) ^ 2 +
      G (idx i 0) (idx i 2) ^ 2) ≤ ∑ c, Psi (hG.isHermitian.eigenvalues c) := by
  classical
  -- Principal 3×3 blocks `B i`
  set B : Fin m → Matrix (Fin 3) (Fin 3) ℝ := fun i => G.submatrix (idx i) (idx i)
  have hB_psd : ∀ i, (B i).PosSemidef := fun i => hG.submatrix (idx i)
  have hB : ∀ i, (B i).IsHermitian := fun i => (hB_psd i).isHermitian
  -- Build an orthonormal basis `w` of `ℝ^n` indexed by `(Fin m × Fin 3) ⊕ {c : n // c ∉ range idx}`
  set S : Finset n := Finset.univ.image (fun p : Fin m × Fin 3 => idx p.1 p.2)
  set w : (Fin m × Fin 3) ⊕ {c : n // c ∉ S} → n → ℝ := fun p c =>
    match p with
    | Sum.inl (i, a) =>
        if h : ∃ b : Fin 3, idx i b = c then
          ((hB i).eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) (Classical.choose h) a
        else 0
    | Sum.inr ⟨c₀, _⟩ => if c = c₀ then 1 else 0
  have hidx_uniq : ∀ i (b a : Fin 3),
      (if h : ∃ b' : Fin 3, idx i b' = idx i b then
        ((hB i).eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) (Classical.choose h) a
       else 0) = ((hB i).eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) b a := by
    intro i b a
    have hex : ∃ b' : Fin 3, idx i b' = idx i b := ⟨b, rfl⟩
    rw [dif_pos hex]
    have hch : Classical.choose hex = b := by
      have hEq : (i, Classical.choose hex) = (i, b) := hidx (Classical.choose_spec hex)
      exact congrArg Prod.snd hEq
    rw [hch]
  -- Support sum lemma for a single block `i`
  have hsum_blk : ∀ (i : Fin m) (g : n → ℝ),
      (∀ c, (¬ ∃ b : Fin 3, idx i b = c) → g c = 0) →
      ∑ c : n, g c = ∑ b : Fin 3, g (idx i b) := by
    intro i g hg
    have hinj_i : Function.Injective (idx i) := fun b₁ b₂ h =>
      congrArg Prod.snd (hidx (show (fun p : Fin m × Fin 3 => idx p.1 p.2) (i, b₁) =
        (fun p : Fin m × Fin 3 => idx p.1 p.2) (i, b₂) from h))
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (idx i)))]
    · rw [Finset.sum_image (fun b₁ _ b₂ _ h => hinj_i h)]
    · intro c _ hc
      apply hg
      rintro ⟨b, rfl⟩
      exact hc (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  have hunit : ∀ p, ∑ c, w p c ^ 2 = 1 := by
    rintro (⟨i, a⟩ | ⟨c₀, hc₀⟩)
    · rw [hsum_blk i _ (fun c hc => by simp [w, dif_neg hc])]
      have e : ∀ b : Fin 3, w (Sum.inl (i, a)) (idx i b) ^ 2 =
          (((hB i).eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) b a) ^ 2 := fun b => by
        dsimp only [w]; rw [hidx_uniq i b a]
      simp_rw [e]
      have := unitary_col_inner (hB i) a a
      simpa [sq] using this
    · simp [w]
  have hpars : ∀ y : n → ℝ, ∑ p, (y ⬝ᵥ w p) ^ 2 = ∑ c, y c ^ 2 := by
    intro y
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hleft : ∀ i : Fin m, ∑ a : Fin 3, (y ⬝ᵥ w (Sum.inl (i, a))) ^ 2 =
        ∑ b : Fin 3, y (idx i b) ^ 2 := by
      intro i
      have hdot : ∀ a : Fin 3, y ⬝ᵥ w (Sum.inl (i, a)) =
          (star ((hB i).eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            (fun b => y (idx i b))) a := by
        intro a
        simp only [dotProduct, mulVec, star_apply]
        rw [hsum_blk i _ (fun c hc => by simp [w, dif_neg hc])]
        refine sum_congr rfl fun b _ => ?_
        dsimp only [w]; rw [hidx_uniq i b a]; simp only [star_trivial]; ring
      simp_rw [hdot]
      exact parseval_U (hB i) (fun b => y (idx i b))
    have hright : ∑ q : {c : n // c ∉ S}, (y ⬝ᵥ w (Sum.inr q)) ^ 2 =
        ∑ c ∈ Sᶜ, y c ^ 2 := by
      have e : ∀ q : {c : n // c ∉ S}, (y ⬝ᵥ w (Sum.inr q)) ^ 2 = y q.1 ^ 2 := by
        rintro ⟨c₀, _⟩; simp [w, dotProduct]
      simp_rw [e]
      exact (Finset.sum_subtype Sᶜ (fun c => by simp) (fun c => y c ^ 2)).symm
    simp_rw [hleft, hright]
    have hSsum : ∑ i : Fin m, ∑ b : Fin 3, y (idx i b) ^ 2 = ∑ c ∈ S, y c ^ 2 := by
      rw [← Fintype.sum_prod_type (f := fun p : Fin m × Fin 3 => y (idx p.1 p.2) ^ 2)]
      exact (Finset.sum_image (f := fun c : n => y c ^ 2)
        (g := fun p : Fin m × Fin 3 => idx p.1 p.2) (fun p₁ _ p₂ _ h => hidx h)).symm
    rw [hSsum, Finset.sum_add_sum_compl S]
  have hform : ∀ (i : Fin m) (a : Fin 3),
      w (Sum.inl (i, a)) ⬝ᵥ (G *ᵥ w (Sum.inl (i, a))) = (hB i).eigenvalues a := by
    intro i a
    set v : Fin 3 → ℝ := fun b => ((hB i).eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) b a
    have hGw : ∀ c, (G *ᵥ w (Sum.inl (i, a))) c = ∑ b : Fin 3, G c (idx i b) * v b := by
      intro c
      simp only [mulVec, dotProduct]
      rw [hsum_blk i _ (fun c' hc' => by simp [w, dif_neg hc'])]
      refine sum_congr rfl fun b _ => ?_
      dsimp only [w]; rw [hidx_uniq i b a]
    have h1 : w (Sum.inl (i, a)) ⬝ᵥ (G *ᵥ w (Sum.inl (i, a))) = v ⬝ᵥ (B i *ᵥ v) := by
      simp only [dotProduct]
      rw [hsum_blk i _ (fun c hc => by simp [w, dif_neg hc])]
      refine sum_congr rfl fun b _ => ?_
      dsimp only [w]; rw [hidx_uniq i b a, hGw]; simp [B, mulVec, dotProduct, v]
    rw [h1, hermForm_eigen (hB i)]
    have h2 : ∀ k : Fin 3,
        (star ((hB i).eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) k =
        if k = a then 1 else 0 := by
      intro k
      have := unitary_col_inner (hB i) k a
      simpa [mulVec, dotProduct, star_apply, v] using this
    simp [h2]
  have hJen := jensen_trace hG psi_convex w hunit hpars
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hJen
  have hrem : 0 ≤ ∑ q : {c : n // c ∉ S}, Psi (w (Sum.inr q) ⬝ᵥ (G *ᵥ w (Sum.inr q))) :=
    sum_nonneg fun _ _ => psi_nonneg _
  have hblk_le : ∑ i : Fin m, ∑ a : Fin 3, Psi ((hB i).eigenvalues a) ≤
      ∑ c, Psi (hG.isHermitian.eigenvalues c) := by
    have : ∑ i : Fin m, ∑ a : Fin 3, Psi (w (Sum.inl (i, a)) ⬝ᵥ (G *ᵥ w (Sum.inl (i, a)))) =
        ∑ i : Fin m, ∑ a : Fin 3, Psi ((hB i).eigenvalues a) :=
      sum_congr rfl fun i _ => sum_congr rfl fun a _ => by rw [hform i a]
    linarith
  -- Bound each 3×3 block `∑ a, Psi (eig_a (B i)) ≥ B_{01}² + B_{12}² + B_{02}²`
  have h3x3 : ∀ i : Fin m,
      G (idx i 0) (idx i 1) ^ 2 + G (idx i 1) (idx i 2) ^ 2 + G (idx i 0) (idx i 2) ^ 2 ≤
      ∑ a : Fin 3, Psi ((hB i).eigenvalues a) := by
    intro i
    have htr_le : ∑ a : Fin 3, (hB i).eigenvalues a ≤ 3 := by
      rw [← trace_eq_sum_eigenvalues (hB i)]
      unfold Matrix.trace
      simp only [diag_apply, B, submatrix_apply]
      calc ∑ a : Fin 3, G (idx i a) (idx i a) ≤ ∑ _a : Fin 3, (1 : ℝ) :=
            sum_le_sum fun a _ => hdiag (idx i a)
        _ = 3 := by norm_num
    have heig_le : ∀ a : Fin 3, (hB i).eigenvalues a ≤ 3 := by
      intro a
      have h0 : ∀ b : Fin 3, 0 ≤ (hB i).eigenvalues b := fun b => (hB_psd i).eigenvalues_nonneg b
      have hmem : a ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ a
      have := Finset.single_le_sum (fun b _ => h0 b) hmem
      linarith
    have hpsi_sum : (∑ a : Fin 3, ((hB i).eigenvalues a - 1) ^ 2) / 2 ≤
        ∑ a : Fin 3, Psi ((hB i).eigenvalues a) := by
      rw [Finset.sum_div]
      exact sum_le_sum fun a _ => psi_ge_half_sq (heig_le a)
    -- `∑ a, (λ_a - 1)² = ∑_{a,b} (B i - 1)_{a,b}²`
    have hB1_herm : (B i - 1).IsHermitian := (hB i).sub isHermitian_one
    have hsq_id : ∑ a : Fin 3, ((hB i).eigenvalues a - 1) ^ 2 =
        ∑ a : Fin 3, ∑ b : Fin 3, ((B i - 1) a b) ^ 2 := by
      rw [frobSq_eq_trace_mul_self hB1_herm]
      have hexp : ((B i - 1) * (B i - 1)).trace =
          (B i * B i).trace - 2 * (B i).trace + (1 : Matrix (Fin 3) (Fin 3) ℝ).trace := by
        have : (B i - 1) * (B i - 1) = B i * B i - B i - B i + 1 := by noncomm_ring
        rw [this, trace_add, trace_sub, trace_sub]; ring
      rw [hexp, trace_mul_self_eq_sum_sq_eigenvalues (hB i), trace_eq_sum_eigenvalues (hB i)]
      have h1tr : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by
        simp [Matrix.trace, diag_apply]
      rw [h1tr, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      ring
    rw [hsq_id] at hpsi_sum
    have hsymB : ∀ a b : Fin 3, B i b a = B i a b := fun a b => by
      have := congrFun (congrFun (hB i).eq a) b
      simpa [conjTranspose_apply] using this
    have hexpand : ∑ a : Fin 3, ∑ b : Fin 3, ((B i - 1) a b) ^ 2 =
        (B i 0 0 - 1) ^ 2 + (B i 1 1 - 1) ^ 2 + (B i 2 2 - 1) ^ 2 +
        2 * (B i 0 1 ^ 2 + B i 1 2 ^ 2 + B i 0 2 ^ 2) := by
      simp only [Fin.sum_univ_three, Matrix.sub_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      rw [hsymB 0 1, hsymB 1 2, hsymB 0 2]
      ring
    rw [hexpand] at hpsi_sum
    have hnonneg : 0 ≤ (B i 0 0 - 1) ^ 2 + (B i 1 1 - 1) ^ 2 + (B i 2 2 - 1) ^ 2 := by positivity
    simpa [B, submatrix_apply] using (by linarith : B i 0 1 ^ 2 + B i 1 2 ^ 2 + B i 0 2 ^ 2 ≤
      ∑ a : Fin 3, Psi ((hB i).eigenvalues a))
  exact (sum_le_sum fun i _ => h3x3 i).trans hblk_le

end RealSym

end OMA.H1LinAlg

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_lt_R1_H1_R1.H1 := by
  intro d r b V Q hQ hb hcol n idx hidx
  have h1 := OMA.H1LinAlg.stab_rank_trace V hQ hb
  have hG_psd : (Vᵀ * V).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self V
  have hdiag : ∀ c : Fin r, (Vᵀ * V) c c ≤ 1 := by
    intro c
    simpa [Matrix.mul_apply, sq] using hcol c
  have h2 := OMA.H1LinAlg.pinch_3x3 hG_psd hdiag idx hidx
  have heig : ∑ c : Fin r, OMA.H1LinAlg.Psi ((Matrix.isHermitian_conjTranspose_mul_self V).eigenvalues c) =
      ∑ c : Fin r, OMA.H1LinAlg.Psi (hG_psd.isHermitian.eigenvalues c) := by
    congr 1
  simp only [Fintype.card_fin] at h1
  linarith
