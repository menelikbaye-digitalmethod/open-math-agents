import OMAStatements.S_mo_85126

namespace OMA.S_mo_85126.Proof

open scoped BigOperators
open Matrix

private def frobSq {V : Type} [Fintype V] (M : Matrix V V ℝ) : ℝ :=
  ∑ u : V, ∑ v : V, M u v ^ 2

private lemma frobSq_nonneg {V : Type} [Fintype V] (M : Matrix V V ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private lemma frobSq_eq_trace {V : Type} [Fintype V] (M : Matrix V V ℝ) :
    frobSq M = (M * Mᵀ).trace := by
  simp [frobSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]

private lemma gram_sum_sq {V : Type} [Fintype V] (X : Matrix V V ℝ) (S : Finset V) :
    ∑ i : V, ∑ j : V, (∑ u ∈ S, X u i * X u j) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, ((X * Xᵀ) u v) ^ 2 := by
  have h1 : ∀ i j : V, (∑ u ∈ S, X u i * X u j) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, (X u i * X v i) * (X u j * X v j) := by
    intro i j
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => by ring)
  simp_rw [h1]
  trans (∑ i : V, ∑ u ∈ S, ∑ v ∈ S, ∑ j : V, (X u i * X v i) * (X u j * X v j))
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [Matrix.mul_apply, sq]
  simp [Matrix.transpose_apply]

private lemma main_proof : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hA : (G.adjMatrix ℝ).IsHermitian) (n : ℕ),
    G.Colorable n →
    1 + posSq (G.adjMatrix ℝ) hA / negSq (G.adjMatrix ℝ) hA ≤ (n : ℝ) := by
  intro V _ _ _ G _ hA n hcol
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  let U : Matrix V V ℝ := hA.eigenvectorUnitary.1
  have hUstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU'U : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    rwa [hUstar] at h
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    simpa [A, U, hUstar, RCLike.ofReal_real_eq_id] using h
  let lamP : V → ℝ := fun i => if 0 < hA.eigenvalues i then hA.eigenvalues i else 0
  let lamN : V → ℝ := fun i => if hA.eigenvalues i < 0 then -hA.eigenvalues i else 0
  have hlamP_nonneg : ∀ i, 0 ≤ lamP i := fun i => by
    dsimp [lamP]; split_ifs with h <;> linarith
  let B : Matrix V V ℝ := U * Matrix.diagonal lamP * Uᵀ
  let C : Matrix V V ℝ := U * Matrix.diagonal lamN * Uᵀ
  have hBT : Bᵀ = B := by
    simp [B, Matrix.transpose_mul, Matrix.mul_assoc]
  have hCT : Cᵀ = C := by
    simp [C, Matrix.transpose_mul, Matrix.mul_assoc]
  have hA_eq : A = B - C := by
    have hlam : hA.eigenvalues = fun i => lamP i - lamN i := by
      ext i
      dsimp [lamP, lamN]
      split_ifs <;> linarith
    have hdiag : Matrix.diagonal hA.eigenvalues = Matrix.diagonal lamP - Matrix.diagonal lamN := by
      rw [hlam, ← Matrix.diagonal_sub]
    rw [hspec, hdiag]
    simp only [B, C, Matrix.mul_sub, Matrix.sub_mul]
  have hBC_zero : B * C = 0 := by
    have hprod : (fun i => lamP i * lamN i) = fun _ => (0 : ℝ) := by
      ext i
      dsimp [lamP, lamN]
      split_ifs <;> linarith
    calc B * C
        = U * Matrix.diagonal lamP * (Uᵀ * U) * Matrix.diagonal lamN * Uᵀ := by
            simp [B, C, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lamP * Matrix.diagonal lamN) * Uᵀ := by
            rw [hU'U, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => lamP i * lamN i) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
      _ = 0 := by rw [hprod, Matrix.diagonal_zero]; simp
  have hB_frob : frobSq B = posSq A hA := by
    rw [frobSq_eq_trace, hBT]
    have hsq : (fun i => lamP i * lamP i) = fun i => lamP i ^ 2 := by ext i; ring
    have hBB : B * B = U * Matrix.diagonal (fun i => lamP i ^ 2) * Uᵀ := by
      calc B * B
          = U * Matrix.diagonal lamP * (Uᵀ * U) * Matrix.diagonal lamP * Uᵀ := by
              simp [B, Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lamP * Matrix.diagonal lamP) * Uᵀ := by
              rw [hU'U, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lamP i ^ 2) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal, hsq]
    rw [hBB, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal]
    unfold posSq
    refine Finset.sum_congr rfl (fun i _ => by dsimp [lamP]; split_ifs <;> ring)
  have hC_frob : frobSq C = negSq A hA := by
    rw [frobSq_eq_trace, hCT]
    have hsq : (fun i => lamN i * lamN i) = fun i => lamN i ^ 2 := by ext i; ring
    have hCC : C * C = U * Matrix.diagonal (fun i => lamN i ^ 2) * Uᵀ := by
      calc C * C
          = U * Matrix.diagonal lamN * (Uᵀ * U) * Matrix.diagonal lamN * Uᵀ := by
              simp [C, Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lamN * Matrix.diagonal lamN) * Uᵀ := by
              rw [hU'U, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lamN i ^ 2) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal, hsq]
    rw [hCC, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, Matrix.trace_diagonal]
    unfold negSq
    refine Finset.sum_congr rfl (fun i _ => by dsimp [lamN]; split_ifs <;> ring)
  have hBC_inner : ∑ u : V, ∑ v : V, B u v * C u v = 0 := by
    have htr : ∑ u : V, ∑ v : V, B u v * C u v = (B * Cᵀ).trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [htr, hCT, hBC_zero, Matrix.trace_zero]
  let col : G.Coloring (Fin n) := Classical.choice hcol
  have hn_pos : 0 < n := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Fin.pos (col v₀)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
  have hBC_same : ∀ u v : V, col u = col v → B u v = C u v := by
    intro u v huv
    have hnot : ¬ G.Adj u v := fun hadj => col.valid hadj huv
    have hAuv : A u v = 0 := by
      simp [A, SimpleGraph.adjMatrix_apply, hnot]
    have hsub : A u v = B u v - C u v := by
      have h := congr_fun (congr_fun hA_eq u) v
      simpa [Matrix.sub_apply] using h
    linarith
  let DB : Matrix V V ℝ := Matrix.of fun u v => if col u = col v then B u v else 0
  let DC : Matrix V V ℝ := Matrix.of fun u v => if col u = col v then C u v else 0
  let EB : Matrix V V ℝ := Matrix.of fun u v => if col u = col v then 0 else B u v
  let EC : Matrix V V ℝ := Matrix.of fun u v => if col u = col v then 0 else C u v
  have hDB_eq_DC : DB = DC := by
    ext u v
    simp only [DB, DC, Matrix.of_apply]
    split_ifs with h
    · exact hBC_same u v h
    · rfl
  have hB_split : frobSq B = frobSq DB + frobSq EB := by
    simp only [frobSq, DB, EB, Matrix.of_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    split_ifs <;> ring
  have hC_split : frobSq C = frobSq DC + frobSq EC := by
    simp only [frobSq, DC, EC, Matrix.of_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    split_ifs <;> ring
  have hDC_neg_inner : frobSq DC = - ∑ u : V, ∑ v : V, EB u v * EC u v := by
    have hsum : frobSq DC + ∑ u : V, ∑ v : V, EB u v * EC u v =
        ∑ u : V, ∑ v : V, B u v * C u v := by
      simp only [frobSq, DC, EB, EC, Matrix.of_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
      split_ifs with h
      · rw [hBC_same u v h]; ring
      · ring
    linarith
  let X : Matrix V V ℝ := U * Matrix.diagonal (fun i => Real.sqrt (lamP i))
  have hB_XXT : B = X * Xᵀ := by
    have hsq : (fun i => Real.sqrt (lamP i) * Real.sqrt (lamP i)) = lamP := by
      ext i; exact Real.mul_self_sqrt (hlamP_nonneg i)
    calc B = U * Matrix.diagonal lamP * Uᵀ := rfl
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (lamP i)) *
            Matrix.diagonal (fun i => Real.sqrt (lamP i))) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal, hsq]
      _ = X * Xᵀ := by
          simp only [X, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hB_le : frobSq B ≤ (n : ℝ) * frobSq DB := by
    let S : Fin n → Finset V := fun k => Finset.univ.filter (fun u => col u = k)
    let Gmat : Fin n → V → V → ℝ := fun k i j => ∑ u ∈ S k, X u i * X u j
    have hGsum : ∀ i j : V, ∑ k : Fin n, Gmat k i j = ∑ u : V, X u i * X u j := by
      intro i j
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hB_eq_G : frobSq B = ∑ i : V, ∑ j : V, (∑ k : Fin n, Gmat k i j) ^ 2 := by
      simp_rw [hGsum]
      rw [gram_sum_sq X Finset.univ, ← hB_XXT]
      rfl
    have hDB_eq_G : frobSq DB = ∑ i : V, ∑ j : V, ∑ k : Fin n, Gmat k i j ^ 2 := by
      have h1 : frobSq DB = ∑ k : Fin n, ∑ u ∈ S k, ∑ v ∈ S k, B u v ^ 2 := by
        have hfib : frobSq DB = ∑ k : Fin n, ∑ u ∈ S k, ∑ v : V, DB u v ^ 2 :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
        rw [hfib]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun u hu => ?_))
        have hcolu : col u = k := (Finset.mem_filter.mp hu).2
        simp only [DB, Matrix.of_apply, hcolu, S, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        by_cases hv : col v = k
        · simp [hv]
        · have hv' : k ≠ col v := fun h => hv h.symm
          simp [hv, hv']
      rw [h1]
      trans (∑ k : Fin n, ∑ i : V, ∑ j : V, Gmat k i j ^ 2)
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [gram_sum_sq X (S k), ← hB_XXT]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    rw [hB_eq_G, hDB_eq_G, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun k => Gmat k i j)
    simpa using hcs
  have hDC_sq_le : frobSq DC ^ 2 ≤ frobSq EB * frobSq EC := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V))
      (fun p => EB p.1 p.2) (fun p => EC p.1 p.2)
    have h1 : ∑ p : V × V, EB p.1 p.2 * EC p.1 p.2 = ∑ u : V, ∑ v : V, EB u v * EC u v :=
      Fintype.sum_prod_type _
    have h2 : ∑ p : V × V, EB p.1 p.2 ^ 2 = frobSq EB := Fintype.sum_prod_type _
    have h3 : ∑ p : V × V, EC p.1 p.2 ^ 2 = frobSq EC := Fintype.sum_prod_type _
    rw [h1, h2, h3] at hcs
    rw [hDC_neg_inner, neg_sq]
    exact hcs
  have hB_le_C : frobSq B ≤ ((n : ℝ) - 1) * frobSq C := by
    rw [hDB_eq_DC] at hB_le hB_split
    have hDC_nn : 0 ≤ frobSq DC := frobSq_nonneg DC
    have hEC_nn : 0 ≤ frobSq EC := frobSq_nonneg EC
    have hC_nn : 0 ≤ frobSq C := frobSq_nonneg C
    by_cases hDC0 : frobSq DC = 0
    · have hB0 : frobSq B ≤ 0 := by nlinarith
      have hR : 0 ≤ ((n : ℝ) - 1) * frobSq C := mul_nonneg (by linarith) hC_nn
      linarith
    · have hDC_pos : 0 < frobSq DC := lt_of_le_of_ne hDC_nn (Ne.symm hDC0)
      have hEB_le : frobSq EB ≤ ((n : ℝ) - 1) * frobSq DC := by linarith
      have hDC_quad : frobSq DC ^ 2 ≤ ((n : ℝ) - 1) * frobSq DC * frobSq EC :=
        le_trans hDC_sq_le (mul_le_mul_of_nonneg_right hEB_le hEC_nn)
      have hDC_le : frobSq DC ≤ ((n : ℝ) - 1) * frobSq EC := by
        have h : frobSq DC * frobSq DC ≤ frobSq DC * (((n : ℝ) - 1) * frobSq EC) := by linarith
        exact le_of_mul_le_mul_left h hDC_pos
      have hnd : (n : ℝ) * frobSq DC ≤ ((n : ℝ) - 1) * frobSq C := by
        rw [hC_split, mul_add]
        linarith
      linarith
  rw [← hB_frob, ← hC_frob]
  by_cases hC0 : frobSq C = 0
  · rw [hC0, div_zero, add_zero]
    exact hn_ge
  · have hCpos : 0 < frobSq C := lt_of_le_of_ne (frobSq_nonneg C) (Ne.symm hC0)
    have hdiv : frobSq B / frobSq C ≤ (n : ℝ) - 1 := (div_le_iff₀ hCpos).mpr hB_le_C
    linarith

end OMA.S_mo_85126.Proof

theorem OMA.solution : type_of% @OMA.S_mo_85126.main :=
  OMA.S_mo_85126.Proof.main_proof
