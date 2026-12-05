import OMAStatements.S_mo_465882
import Mathlib

open scoped InnerProductSpace

namespace OMA.P_mo_465882

private theorem compress {k n : ℕ} (L : Matrix (Fin k) (Fin k) ℝ)
    (hL : L.transpose = L)
    (kernelBasis : Module.Basis (Fin n) ℝ (LinearMap.ker L.toEuclideanLin)) :
    ∃ U : OrthonormalBasis (Fin (k - n)) ℝ (LinearMap.ker L.toEuclideanLin)ᗮ,
      let C : Matrix (Fin (k - n)) (Fin (k - n)) ℝ :=
        fun i j => ⟪(U i : EuclideanSpace ℝ (Fin k)), L.toEuclideanLin (U j)⟫_ℝ
      C.det ≠ 0 ∧ L.charpoly = Polynomial.X ^ n * C.charpoly := by
  classical
  let E := EuclideanSpace ℝ (Fin k)
  let T : E →ₗ[ℝ] E := L.toEuclideanLin
  let K := LinearMap.ker T
  let W := Kᗮ
  have hT : T.adjoint = T := by
    change L.toEuclideanLin.adjoint = L.toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hL]
  have hW : W = LinearMap.range T := by
    change T.kerᗮ = LinearMap.range T
    rw [T.orthogonal_ker, hT]
  have hmem (x : E) (_ : x ∈ W) : T x ∈ W := by
    rw [hW]
    exact ⟨x, rfl⟩
  let R : W →ₗ[ℝ] W := T.restrict hmem
  have hR_ker : LinearMap.ker R = ⊥ := by
    apply LinearMap.ker_eq_bot'.2
    intro x hx
    apply Subtype.ext
    have hxK : (x : E) ∈ K := congrArg Subtype.val hx
    have hxKW : (x : E) ∈ K ⊓ W := ⟨hxK, x.property⟩
    change (x : E) = 0
    simpa only [W, Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] using hxKW
  have hn : Module.finrank ℝ K = n := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis kernelBasis
  have hk : Module.finrank ℝ E = k := by simp [E]
  have hw : Module.finrank ℝ W = k - n := by
    have h := K.finrank_add_finrank_orthogonal
    change Module.finrank ℝ K + Module.finrank ℝ W = Module.finrank ℝ E at h
    omega
  let U : OrthonormalBasis (Fin (k - n)) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr hw)
  let C := LinearMap.toMatrix U.toBasis U.toBasis R
  have hC (i j : Fin (k - n)) :
      C i j = ⟪(U i : E), T (U j)⟫_ℝ := by
    change (LinearMap.toMatrix U.toBasis U.toBasis R) i j = _
    rw [LinearMap.toMatrix_apply, U.coe_toBasis_repr_apply, U.coe_toBasis, U.repr_apply_apply]
    rfl
  have hC_det : C.det ≠ 0 := by
    change (LinearMap.toMatrix U.toBasis U.toBasis R).det ≠ 0
    rw [LinearMap.det_toMatrix, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot]
    simp [hR_ker]
  let e : (K × W) ≃ₗ[ℝ] E := K.prodEquivOfIsCompl W K.isCompl_orthogonal
  have hconj : e.conj ((0 : K →ₗ[ℝ] K).prodMap R) = T := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    have hu : T (u : E) = 0 := u.property
    change (0 : E) + T (v : E) = T ((u : E) + (v : E))
    rw [map_add, hu]
  have hT_poly : T.charpoly = L.charpoly := by
    change (L.toEuclideanLin : E →ₗ[ℝ] E).charpoly = _
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
  have hpoly : L.charpoly = Polynomial.X ^ n * C.charpoly := by
    rw [← hT_poly, ← hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap,
      LinearMap.charpoly_zero, hn, LinearMap.charpoly_toMatrix R U.toBasis]
  have hmatrix : C = (fun i j => ⟪(U i : E), T (U j)⟫_ℝ) := Matrix.ext hC
  exact ⟨U, by rw [← hmatrix]; exact ⟨hC_det, hpoly⟩⟩

end OMA.P_mo_465882

theorem OMA.solution : type_of% @OMA.S_mo_465882.main := by
  intro k n a b A B L T kernelBasis
  have hL : L.transpose = L := by
    simp [L, Matrix.transpose_mul]
  exact OMA.P_mo_465882.compress L hL kernelBasis
