import OMAStatements.S_arxiv_2608_07768

open Matrix OMA.S_arxiv_2608_07768

private theorem fullRank_det {h : ℕ} (M : Matrix (Fin h) (Fin h) ℝ) (hM : M.rank = h) :
    IsUnit M.det := by
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  change Function.Surjective M.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  simpa [Matrix.rank, Module.finrank_pi] using hM

private theorem frobenius_sum {a b : ℕ} (K : Matrix (Fin a) (Fin b) ℝ) :
    frobeniusSq K = ∑ j, ∑ i, K i j ^ 2 := by
  simp [frobeniusSq, trace, diag, Matrix.mul_apply, pow_two]

private theorem frobenius_nonneg {a b : ℕ} (K : Matrix (Fin a) (Fin b) ℝ) :
    0 ≤ frobeniusSq K := by
  rw [frobenius_sum]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg (K i j)

private theorem frobenius_eq_zero {a b : ℕ} (K : Matrix (Fin a) (Fin b) ℝ)
    (hz : frobeniusSq K = 0) : K = 0 := by
  rw [frobenius_sum] at hz
  ext i j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    Finset.sum_nonneg fun i _ => sq_nonneg (K i j))).mp hz j (Finset.mem_univ j)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    sq_nonneg (K i j))).mp hj i (Finset.mem_univ i)
  simpa using hi

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_07768.main := by
  intro e h a b H C S κ A B hA hB _ T Q Kmin
  have hdA : IsUnit (A * Aᵀ).det :=
    fullRank_det _ ((rank_self_mul_transpose A).trans hA)
  have hdB : IsUnit (Bᵀ * B).det :=
    fullRank_det _ ((rank_transpose_mul_self B).trans hB)
  let R := Aᵀ * (A * Aᵀ)⁻¹
  let L := (Bᵀ * B)⁻¹ * Bᵀ
  have hR : A * R = 1 := by
    dsimp [R]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdA]
  have hL : L * B = 1 := by
    dsimp [L]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdB]
  have hcomp (R : Matrix (Fin a) (Fin h) ℝ) (L : Matrix (Fin h) (Fin b) ℝ)
      (hR : A * R = 1) (hL : L * B = 1) (P : Matrix (Fin h) (Fin h) ℝ) :
      T (R * P * L) = P := by
    change A * (R * P * L) * B = P
    calc
      _ = (A * R) * P * (L * B) := by simp only [Matrix.mul_assoc]
      _ = P := by rw [hR, hL, one_mul, mul_one]
  have hmin : T Kmin = Q := by
    convert hcomp R L hR hL Q using 1
    simp only [Kmin, R, L, Matrix.mul_assoc]
  refine ⟨hmin, ?_, ?_, ?_⟩
  · intro R L hR hL K
    have hbase := hcomp R L hR hL Q
    constructor
    · intro hk
      refine ⟨K - R * Q * L, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hk, hbase, sub_self]
    · rintro ⟨Z, hZ, rfl⟩
      rw [map_add, hbase, LinearMap.mem_ker.mp hZ, add_zero]
  · have hsurj : Function.Surjective T := fun P => ⟨R * P * L, hcomp R L hR hL P⟩
    have hd := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hd
    simp [Module.finrank_matrix] at hd
    omega
  · intro K hK
    let Z := K - Kmin
    have hZ : A * Z * B = 0 := by
      change T (K - Kmin) = 0
      rw [map_sub, hK, hmin, sub_self]
    let D := (A * Aᵀ)⁻¹ * Q * (Bᵀ * B)⁻¹
    have hform : Kmin = Aᵀ * D * Bᵀ := by simp only [Kmin, D, Matrix.mul_assoc]
    have cross : trace (Kminᵀ * Z) = 0 := by
      rw [hform]
      calc
        _ = trace (B * (Dᵀ * (A * Z))) := by
          simp only [Matrix.transpose_mul, transpose_transpose, Matrix.mul_assoc]
        _ = trace (Dᵀ * (A * Z * B)) := by
          rw [trace_mul_comm B]
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hZ, mul_zero, trace_zero]
    have cross' : trace (Zᵀ * Kmin) = 0 := by
      rw [← trace_transpose (Zᵀ * Kmin), transpose_mul, transpose_transpose, cross]
    have hsum : Kmin + Z = K := by dsimp [Z]; abel
    have hpyth : frobeniusSq K = frobeniusSq Kmin + frobeniusSq Z := by
      rw [← hsum]
      simp only [frobeniusSq, transpose_add, Matrix.add_mul, Matrix.mul_add, trace_add, cross, cross', add_zero,
        zero_add]
    constructor
    · linarith [frobenius_nonneg Z]
    · intro he
      have hzero := frobenius_eq_zero Z (by linarith)
      simpa [hzero] using hsum.symm
