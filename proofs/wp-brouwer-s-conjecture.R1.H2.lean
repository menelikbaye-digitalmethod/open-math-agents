import OMAReductions.R_wp_brouwer_s_conjecture_R1

-- Credit: @RiverMint78

open scoped BigOperators Matrix

section SpectralHelpers

variable {V : Type} [Fintype V] [DecidableEq V]

lemma lap_quadForm (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    dotProduct x ((G.lapMatrix ℝ).mulVec x) =
      (∑ i : V, ∑ j : V, if G.Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
  have h := SimpleGraph.lapMatrix_toLinearMap₂' ℝ G x
  simpa [Matrix.toLinearMap₂'_apply'] using h

lemma lap_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (v : V) :
    (G.lapMatrix ℝ).mulVec x v = ∑ w ∈ G.neighborFinset v, (x v - x w) := by
  rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply]
  have hdeg : ((G.degMatrix ℝ).mulVec x) v = (G.degree v : ℝ) * x v := by
    simp [SimpleGraph.degMatrix, Matrix.mulVec_diagonal]
  have hadj : ((G.adjMatrix ℝ).mulVec x) v = ∑ w ∈ G.neighborFinset v, x w := by
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, boole_mul]
    rw [← Finset.sum_filter]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg, hadj, Finset.sum_sub_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]

lemma dotProduct_mulVec_eq_sum_eig {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ V) :
    dotProduct x.ofLp (A.mulVec x.ofLp) =
      ∑ i : V, (inner ℝ (hA.eigenvectorBasis i) x) ^ 2 * hA.eigenvalues i := by
  let b := hA.eigenvectorBasis
  have hrepr : x = ∑ i : V, inner ℝ (b i) x • b i := (b.sum_repr' x).symm
  have hmul : A.mulVec x.ofLp = ∑ i : V, (inner ℝ (b i) x * hA.eigenvalues i) • (b i).ofLp := by
    have hx' : x.ofLp = ∑ i : V, inner ℝ (b i) x • (b i).ofLp := by
      ext v
      simpa using congrArg (fun y : EuclideanSpace ℝ V => y.ofLp v) hrepr
    rw [hx', Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul]
  have hinner : dotProduct x.ofLp (A.mulVec x.ofLp) =
      inner ℝ x (WithLp.toLp 2 (A.mulVec x.ofLp)) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hinner]
  have htoLp : (WithLp.toLp 2 (A.mulVec x.ofLp) : EuclideanSpace ℝ V) =
      ∑ i : V, (inner ℝ (b i) x * hA.eigenvalues i) • b i := by
    ext v
    simpa using congrArg (fun f => f v) hmul
  rw [htoLp, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, real_inner_comm x (b i)]
  ring

lemma dotProduct_sq_mulVec_eq_sum_eig_sq {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ V) :
    dotProduct x.ofLp ((A * A).mulVec x.ofLp) =
      ∑ i : V, (inner ℝ (hA.eigenvectorBasis i) x) ^ 2 * (hA.eigenvalues i) ^ 2 := by
  let b := hA.eigenvectorBasis
  have hrepr : x = ∑ i : V, inner ℝ (b i) x • b i := (b.sum_repr' x).symm
  have hmul : (A * A).mulVec x.ofLp =
      ∑ i : V, (inner ℝ (b i) x * (hA.eigenvalues i) ^ 2) • (b i).ofLp := by
    have hx' : x.ofLp = ∑ i : V, inner ℝ (b i) x • (b i).ofLp := by
      ext v
      simpa using congrArg (fun y : EuclideanSpace ℝ V => y.ofLp v) hrepr
    rw [hx', Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hA.mulVec_eigenvectorBasis i,
      Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis i, smul_smul, smul_smul]
    congr 1
    ring
  have hinner : dotProduct x.ofLp ((A * A).mulVec x.ofLp) =
      inner ℝ x (WithLp.toLp 2 ((A * A).mulVec x.ofLp)) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hinner]
  have htoLp : (WithLp.toLp 2 ((A * A).mulVec x.ofLp) : EuclideanSpace ℝ V) =
      ∑ i : V, (inner ℝ (b i) x * (hA.eigenvalues i) ^ 2) • b i := by
    ext v
    simpa using congrArg (fun f => f v) hmul
  rw [htoLp, inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, real_inner_comm x (b i)]
  ring

lemma eigvec_quadForm {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    dotProduct (hA.eigenvectorBasis i).ofLp (A.mulVec (hA.eigenvectorBasis i).ofLp) =
      hA.eigenvalues i := by
  rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
  have h1 : dotProduct (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp = 1 := by
    have hn := hA.eigenvectorBasis.orthonormal.1 i
    have hsq : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hn]; ring
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [dotProduct, Real.norm_eq_abs, sq_abs, pow_two] using hsq
  rw [h1, mul_one]

lemma sum_eigvec_apply_sq {A : Matrix V V ℝ} (hA : A.IsHermitian) (v : V) :
    ∑ i : V, ((hA.eigenvectorBasis i).ofLp v) ^ 2 = 1 := by
  let b := hA.eigenvectorBasis
  let ev : EuclideanSpace ℝ V := EuclideanSpace.single v 1
  have hev_norm : ‖ev‖ ^ 2 = 1 := by simp [ev]
  have hp := b.sum_sq_norm_inner_right ev
  have hinner : ∀ i : V, inner ℝ (b i) ev = (b i).ofLp v := by
    intro i
    simp [ev, EuclideanSpace.inner_single_right]
  simpa [hinner, Real.norm_eq_abs, sq_abs, hev_norm] using hp

lemma sum_eigenvalues_sq_eq_trace_sq {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ∑ i : V, (hA.eigenvalues i) ^ 2 = (A * A).trace := by
  have hdiag : ∀ v : V, (A * A) v v =
      ∑ i : V, ((hA.eigenvectorBasis i).ofLp v) ^ 2 * (hA.eigenvalues i) ^ 2 := by
    intro v
    let ev : EuclideanSpace ℝ V := EuclideanSpace.single v 1
    have hq := dotProduct_sq_mulVec_eq_sum_eig_sq hA ev
    have hlhs : dotProduct ev.ofLp ((A * A).mulVec ev.ofLp) = (A * A) v v := by
      have hev : ev.ofLp = Pi.single v (1 : ℝ) := by
        ext u; simp [ev, Pi.single_apply]
      rw [hev, Matrix.mulVec_single_one, single_dotProduct, one_mul]
      rfl
    have hinner : ∀ i : V, inner ℝ (hA.eigenvectorBasis i) ev = (hA.eigenvectorBasis i).ofLp v := by
      intro i; simp [ev, EuclideanSpace.inner_single_right]
    rw [hlhs] at hq
    simpa [hinner] using hq
  calc
    ∑ i : V, (hA.eigenvalues i) ^ 2
        = ∑ i : V, (∑ v : V, ((hA.eigenvectorBasis i).ofLp v) ^ 2) * (hA.eigenvalues i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : ∑ v : V, ((hA.eigenvectorBasis i).ofLp v) ^ 2 = 1 := by
            -- Wait: sum_eigvec_apply_sq sums over i, whereas here we sum over v (which is norm^2 of b i = 1)!
            have hn := hA.eigenvectorBasis.orthonormal.1 i
            have hsq : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hn]; ring
            rw [EuclideanSpace.norm_sq_eq] at hsq
            simpa [Real.norm_eq_abs, sq_abs] using hsq
          rw [h1, one_mul]
    _ = ∑ i : V, ∑ v : V, ((hA.eigenvectorBasis i).ofLp v) ^ 2 * (hA.eigenvalues i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    _ = ∑ v : V, ∑ i : V, ((hA.eigenvectorBasis i).ofLp v) ^ 2 * (hA.eigenvalues i) ^ 2 := Finset.sum_comm
    _ = ∑ v : V, (A * A) v v := Finset.sum_congr rfl fun v _ => (hdiag v).symm
    _ = (A * A).trace := rfl

lemma lap_sum_eigenvalues_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : V, ((G.isHermitian_lapMatrix (R := ℝ)).eigenvalues i) ^ 2 =
      (∑ v : V, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) := by
  rw [sum_eigenvalues_sq_eq_trace_sq (G.isHermitian_lapMatrix (R := ℝ))]
  let L := G.lapMatrix ℝ
  have hvv : ∀ v : V, (L * L) v v = (G.degree v : ℝ) ^ 2 + (G.degree v : ℝ) := by
    intro v
    have hsymm : ∀ w : V, L w v = L v w := by
      intro w
      have := congrFun (congrFun (G.isHermitian_lapMatrix (R := ℝ)).eq v) w
      simpa [L] using this
    calc
      (L * L) v v = ∑ w : V, L v w * L w v := rfl
      _ = ∑ w : V, (L v w) ^ 2 := Finset.sum_congr rfl fun w _ => by rw [hsymm w, pow_two]
      _ = (L v v) ^ 2 + ∑ w ∈ Finset.univ.erase v, (L v w) ^ 2 :=
            (Finset.add_sum_erase Finset.univ (fun w => (L v w) ^ 2) (Finset.mem_univ v)).symm
      _ = (G.degree v : ℝ) ^ 2 + (G.degree v : ℝ) := by
            have hdiag : L v v = (G.degree v : ℝ) := by
              simp [L, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
            have hoff : ∑ w ∈ Finset.univ.erase v, (L v w) ^ 2 = (G.degree v : ℝ) := by
              have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
                Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ w⟩
              rw [← Finset.sum_subset hsub]
              · trans ∑ _w ∈ G.neighborFinset v, (1 : ℝ)
                · refine Finset.sum_congr rfl fun w hw => ?_
                  have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
                  have hne : v ≠ w := hadj.ne
                  simp [L, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
                    SimpleGraph.adjMatrix_apply, hne, hadj]
                · simp [G.card_neighborFinset_eq_degree]
              · intro w hw hwn
                have hne : v ≠ w := (Finset.mem_erase.mp hw).1.symm
                have hna : ¬ G.Adj v w := fun ha => hwn ((G.mem_neighborFinset v w).mpr ha)
                simp [L, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
                  SimpleGraph.adjMatrix_apply, hne, hna]
            rw [hdiag, hoff]
  calc
    (L * L).trace = ∑ v : V, (L * L) v v := rfl
    _ = ∑ v : V, ((G.degree v : ℝ) ^ 2 + (G.degree v : ℝ)) := Finset.sum_congr rfl fun v _ => hvv v
    _ = (∑ v : V, (G.degree v : ℝ) ^ 2) + ∑ v : V, (G.degree v : ℝ) := Finset.sum_add_distrib
    _ = (∑ v : V, (G.degree v : ℝ) ^ 2) + ((∑ v : V, G.degree v : ℕ) : ℝ) := by push_cast; rfl
    _ = (∑ v : V, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) := by
          rw [G.sum_degrees_eq_twice_card_edges]; push_cast; ring

lemma rayleigh_le_eigenvalues₀_zero {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hpos : 0 < Fintype.card V) (x : EuclideanSpace ℝ V) (hx : ‖x‖ = 1) :
    dotProduct x.ofLp (A.mulVec x.ofLp) ≤ hA.eigenvalues₀ ⟨0, hpos⟩ := by
  let b := hA.eigenvectorBasis
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heig_le : ∀ i : V, hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨0, hpos⟩ := by
    intro i
    change hA.eigenvalues₀ (e.symm i) ≤ hA.eigenvalues₀ ⟨0, hpos⟩
    exact hA.eigenvalues₀_antitone (show (⟨0, hpos⟩ : Fin (Fintype.card V)) ≤ e.symm i from Nat.zero_le _)
  have hnorm : ∑ i : V, (inner ℝ (b i) x) ^ 2 = 1 := by
    have hp := b.sum_sq_norm_inner_right x
    have hx2 : ‖x‖ ^ 2 = 1 := by rw [hx]; ring
    simpa [Real.norm_eq_abs, sq_abs, hx2] using hp
  rw [dotProduct_mulVec_eq_sum_eig hA x]
  calc
    ∑ i : V, (inner ℝ (b i) x) ^ 2 * hA.eigenvalues i
        ≤ ∑ i : V, (inner ℝ (b i) x) ^ 2 * hA.eigenvalues₀ ⟨0, hpos⟩ := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (heig_le i) (sq_nonneg _)
    _ = (∑ i : V, (inner ℝ (b i) x) ^ 2) * hA.eigenvalues₀ ⟨0, hpos⟩ := by rw [← Finset.sum_mul]
    _ = hA.eigenvalues₀ ⟨0, hpos⟩ := by rw [hnorm, one_mul]

lemma quadForm_le_lam0_mul_norm_sq {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hpos : 0 < Fintype.card V) (x : V → ℝ) :
    dotProduct x (A.mulVec x) ≤ hA.eigenvalues₀ ⟨0, hpos⟩ * (∑ v : V, x v ^ 2) := by
  let y : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hy_norm_sq : ‖y‖ ^ 2 = ∑ v : V, x v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [y, Real.norm_eq_abs, sq_abs]
  by_cases hz : ‖y‖ = 0
  · have hy0 : y = 0 := norm_eq_zero.mp hz
    have hx0 : x = 0 := by ext v; exact congrArg (fun z : EuclideanSpace ℝ V => z.ofLp v) hy0
    subst hx0
    simp
  · let u : EuclideanSpace ℝ V := (‖y‖⁻¹) • y
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hz]
    have hray := rayleigh_le_eigenvalues₀_zero hA hpos u hu
    have hscale : dotProduct u.ofLp (A.mulVec u.ofLp) = (‖y‖ ^ 2)⁻¹ * dotProduct x (A.mulVec x) := by
      have hu_lp : u.ofLp = (‖y‖⁻¹) • x := rfl
      rw [hu_lp, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hscale] at hray
    have hmul := mul_le_mul_of_nonneg_right hray (sq_nonneg ‖y‖)
    have hne2 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hz
    have hcancel : (‖y‖ ^ 2)⁻¹ * dotProduct x (A.mulVec x) * ‖y‖ ^ 2 = dotProduct x (A.mulVec x) := by
      field_simp [hne2]
    rw [hcancel, hy_norm_sq] at hmul
    exact hmul

lemma ky_fan_two {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hcard : 2 ≤ Fintype.card V) (u w : EuclideanSpace ℝ V)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : inner ℝ u w = 0) :
    dotProduct u.ofLp (A.mulVec u.ofLp) + dotProduct w.ofLp (A.mulVec w.ofLp) ≤
      hA.eigenvalues₀ ⟨0, by omega⟩ + hA.eigenvalues₀ ⟨1, by omega⟩ := by
  let b := hA.eigenvectorBasis
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let s : Fin (Fintype.card V) → ℝ := fun j =>
    (inner ℝ (b (e j)) u) ^ 2 + (inner ℝ (b (e j)) w) ^ 2
  have hs_nonneg : ∀ j, 0 ≤ s j := fun j => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs_le_one : ∀ j, s j ≤ 1 := by
    intro j
    let xj := b (e j)
    let c := inner ℝ xj u
    let d := inner ℝ xj w
    have hb1 : inner ℝ xj xj = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 (e j), one_pow]
    have hu1 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hw1 : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    have hwu : inner ℝ w u = 0 := by rwa [real_inner_comm]
    have hux : inner ℝ u xj = c := real_inner_comm _ _
    have hwx : inner ℝ w xj = d := real_inner_comm _ _
    have hnn : 0 ≤ inner ℝ (xj - (c • u + d • w)) (xj - (c • u + d • w)) :=
      real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, hb1, hu1, hw1, huw, hwu, hux, hwx] at hnn
    change c ^ 2 + d ^ 2 ≤ 1
    nlinarith
  have hs_sum : ∑ j : Fin (Fintype.card V), s j = 2 := by
    have hu_sum : ∑ i : V, (inner ℝ (b i) u) ^ 2 = 1 := by
      have hp := b.sum_sq_norm_inner_right u
      have hu2 : ‖u‖ ^ 2 = 1 := by rw [hu]; ring
      simpa [Real.norm_eq_abs, sq_abs, hu2] using hp
    have hw_sum : ∑ i : V, (inner ℝ (b i) w) ^ 2 = 1 := by
      have hp := b.sum_sq_norm_inner_right w
      have hw2 : ‖w‖ ^ 2 = 1 := by rw [hw]; ring
      simpa [Real.norm_eq_abs, sq_abs, hw2] using hp
    have h1 : ∑ j : Fin (Fintype.card V), (inner ℝ (b (e j)) u) ^ 2 = 1 := by
      rw [← hu_sum]; exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have h2 : ∑ j : Fin (Fintype.card V), (inner ℝ (b (e j)) w) ^ 2 = 1 := by
      rw [← hw_sum]; exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    simp only [s, Finset.sum_add_distrib, h1, h2]
    norm_num
  have hqf : dotProduct u.ofLp (A.mulVec u.ofLp) + dotProduct w.ofLp (A.mulVec w.ofLp) =
      ∑ j : Fin (Fintype.card V), s j * hA.eigenvalues₀ j := by
    rw [dotProduct_mulVec_eq_sum_eig hA u, dotProduct_mulVec_eq_sum_eig hA w, ← Finset.sum_add_distrib]
    refine Fintype.sum_equiv e.symm _ _ ?_
    intro i
    have he : e (e.symm i) = i := e.apply_symm_apply i
    have hval : hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) := rfl
    simp only [s, he, hval, add_mul]
    rfl
  rw [hqf]
  let j0 : Fin (Fintype.card V) := ⟨0, by omega⟩
  let j1 : Fin (Fintype.card V) := ⟨1, by omega⟩
  have hbound_rest : ∀ j : Fin (Fintype.card V), j ≠ j0 → hA.eigenvalues₀ j ≤ hA.eigenvalues₀ j1 := by
    intro j hj
    exact hA.eigenvalues₀_antitone (show j1 ≤ j by
      change 1 ≤ j.val
      have : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
      omega)
  have hle : ∑ j : Fin (Fintype.card V), s j * hA.eigenvalues₀ j ≤
      s j0 * hA.eigenvalues₀ j0 + (∑ j ∈ Finset.univ.erase j0, s j) * hA.eigenvalues₀ j1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), Finset.sum_mul]
    gcongr with j hj
    exact hbound_rest j (Finset.ne_of_mem_erase hj)
  have herase : ∑ j ∈ Finset.univ.erase j0, s j = 2 - s j0 := by
    have := Finset.add_sum_erase Finset.univ s (Finset.mem_univ j0)
    linarith
  rw [herase] at hle
  have h0_ge_1 : hA.eigenvalues₀ j1 ≤ hA.eigenvalues₀ j0 :=
    hA.eigenvalues₀_antitone (show j0 ≤ j1 from Nat.zero_le 1)
  have hs0_le : s j0 ≤ 1 := hs_le_one j0
  nlinarith

lemma s2_add_le {A B : Matrix V V ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hcard : 2 ≤ Fintype.card V) :
    (hA.add hB).eigenvalues₀ ⟨0, by omega⟩ + (hA.add hB).eigenvalues₀ ⟨1, by omega⟩ ≤
      (hA.eigenvalues₀ ⟨0, by omega⟩ + hA.eigenvalues₀ ⟨1, by omega⟩) +
        (hB.eigenvalues₀ ⟨0, by omega⟩ + hB.eigenvalues₀ ⟨1, by omega⟩) := by
  let hAB := hA.add hB
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let j0 : Fin (Fintype.card V) := ⟨0, by omega⟩
  let j1 : Fin (Fintype.card V) := ⟨1, by omega⟩
  let i0 := e j0
  let i1 := e j1
  have hj01 : j0 ≠ j1 := by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have hi01 : i0 ≠ i1 := fun h => hj01 (e.injective h)
  let u := hAB.eigenvectorBasis i0
  let w := hAB.eigenvectorBasis i1
  have hu : ‖u‖ = 1 := hAB.eigenvectorBasis.orthonormal.1 i0
  have hw : ‖w‖ = 1 := hAB.eigenvectorBasis.orthonormal.1 i1
  have huw : inner ℝ u w = 0 := hAB.eigenvectorBasis.orthonormal.2 hi01
  have h0 : hAB.eigenvalues₀ j0 = dotProduct u.ofLp ((A + B).mulVec u.ofLp) := by
    rw [eigvec_quadForm hAB i0]
    change hAB.eigenvalues₀ j0 = hAB.eigenvalues₀ (e.symm (e j0))
    rw [e.symm_apply_apply]
  have h1 : hAB.eigenvalues₀ j1 = dotProduct w.ofLp ((A + B).mulVec w.ofLp) := by
    rw [eigvec_quadForm hAB i1]
    change hAB.eigenvalues₀ j1 = hAB.eigenvalues₀ (e.symm (e j1))
    rw [e.symm_apply_apply]
  change hAB.eigenvalues₀ j0 + hAB.eigenvalues₀ j1 ≤ _
  rw [h0, h1]
  simp only [Matrix.add_mulVec, dotProduct_add]
  have hkA := ky_fan_two hA hcard u w hu hw huw
  have hkB := ky_fan_two hB hcard u w hu hw huw
  linarith

lemma lap_eig_le_card_nonisolated (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues i ≤
      ((Finset.univ.filter fun v : V => 0 < G.degree v).card : ℝ) := by
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  let S := Finset.univ.filter fun v : V => 0 < G.degree v
  let x := (hL.eigenvectorBasis i).ofLp
  rw [← eigvec_quadForm hL i, lap_quadForm G x]
  have hadj_mem : ∀ u w : V, G.Adj u w → u ∈ S ∧ w ∈ S := by
    intro u w hadj
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.degree_pos_iff_exists_adj u).mpr ⟨w, hadj⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.degree_pos_iff_exists_adj w).mpr ⟨u, hadj.symm⟩⟩⟩
  have hsum_le : (∑ u : V, ∑ w : V, if G.Adj u w then (x u - x w) ^ 2 else 0) ≤
      ∑ u ∈ S, ∑ w ∈ S, (x u - x w) ^ 2 := by
    have h1 : (∑ u : V, ∑ w : V, if G.Adj u w then (x u - x w) ^ 2 else 0) =
        ∑ u ∈ S, ∑ w ∈ S, if G.Adj u w then (x u - x w) ^ 2 else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        intro w _ hwS
        have hna : ¬ G.Adj u w := fun ha => hwS (hadj_mem u w ha).2
        simp [hna]
      · intro u _ huS
        refine Finset.sum_eq_zero fun w _ => ?_
        have hna : ¬ G.Adj u w := fun ha => huS (hadj_mem u w ha).1
        simp [hna]
    rw [h1]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hid : ∑ u ∈ S, ∑ w ∈ S, (x u - x w) ^ 2 =
      2 * (S.card : ℝ) * (∑ u ∈ S, x u ^ 2) - 2 * (∑ u ∈ S, x u) ^ 2 := by
    have h1 : ∀ u ∈ S, ∑ w ∈ S, (x u - x w) ^ 2 =
        (S.card : ℝ) * x u ^ 2 - 2 * x u * (∑ w ∈ S, x w) + ∑ w ∈ S, x w ^ 2 := by
      intro u _
      calc
        ∑ w ∈ S, (x u - x w) ^ 2 = ∑ w ∈ S, (x u ^ 2 - 2 * x u * x w + x w ^ 2) :=
          Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ _w ∈ S, x u ^ 2) - (∑ w ∈ S, 2 * x u * x w) + ∑ w ∈ S, x w ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (S.card : ℝ) * x u ^ 2 - 2 * x u * (∑ w ∈ S, x w) + ∑ w ∈ S, x w ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ u ∈ S, 2 * x u * (∑ w ∈ S, x w) = 2 * (∑ u ∈ S, x u) ^ 2 := by
      calc
        ∑ u ∈ S, 2 * x u * (∑ w ∈ S, x w) = ∑ u ∈ S, (2 * ∑ w ∈ S, x w) * x u :=
          Finset.sum_congr rfl fun _ _ => by ring
        _ = (2 * ∑ w ∈ S, x w) * ∑ u ∈ S, x u := by rw [← Finset.mul_sum]
        _ = 2 * (∑ u ∈ S, x u) ^ 2 := by ring
    rw [hmid]
    ring
  have hnorm_le : ∑ u ∈ S, x u ^ 2 ≤ 1 := by
    calc
      ∑ u ∈ S, x u ^ 2 ≤ ∑ u : V, x u ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun u => sq_nonneg (x u)
      _ = 1 := by
        have hn := hL.eigenvectorBasis.orthonormal.1 i
        have hsq : ‖hL.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hn]; ring
        rw [EuclideanSpace.norm_sq_eq] at hsq
        simpa [x, Real.norm_eq_abs, sq_abs] using hsq
  have hsq_nonneg : 0 ≤ (∑ u ∈ S, x u) ^ 2 := sq_nonneg _
  nlinarith

lemma anderson_morley (G : SimpleGraph V) [DecidableRel G.Adj] (hpos : 0 < Fintype.card V) :
    (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, hpos⟩ ≤ (G.edgeFinset.card : ℝ) + 1 := by
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i0 := e ⟨0, hpos⟩
  let x := (hL.eigenvectorBasis i0).ofLp
  have hlam_eq : hL.eigenvalues₀ ⟨0, hpos⟩ = hL.eigenvalues i0 := by
    change hL.eigenvalues₀ ⟨0, hpos⟩ = hL.eigenvalues₀ (e.symm (e ⟨0, hpos⟩))
    rw [e.symm_apply_apply]
  rcases le_or_gt (hL.eigenvalues₀ ⟨0, hpos⟩) 0 with hle0 | hgt0
  · linarith [show (0 : ℝ) ≤ G.edgeFinset.card from Nat.cast_nonneg _]
  · have hqf : (∑ u : V, ∑ w : V, if G.Adj u w then (x u - x w) ^ 2 else 0) / 2 =
        hL.eigenvalues₀ ⟨0, hpos⟩ := by
      rw [← lap_quadForm G x, eigvec_quadForm hL i0, ← hlam_eq]
    have hex_adj : ∃ u w : V, G.Adj u w ∧ 0 < x u - x w := by
      by_contra hall
      have hall' : ∀ u w : V, G.Adj u w → x u - x w ≤ 0 := fun u w ha =>
        le_of_not_gt fun h => hall ⟨u, w, ha, h⟩
      have hzero : ∑ u : V, ∑ w : V, (if G.Adj u w then (x u - x w) ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
        split_ifs with ha
        · have h1 := hall' u w ha
          have h2 := hall' w u ha.symm
          have heq : x u - x w = 0 := by linarith
          rw [heq]; ring
        · rfl
      linarith
    rcases hex_adj with ⟨u0, w0, hadj0, hdiff0⟩
    let F := (Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2
    have hmem0 : (u0, w0) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj0⟩
    obtain ⟨pm, hpmF, hmax⟩ := F.exists_max_image (fun p => x p.1 - x p.2) ⟨(u0, w0), hmem0⟩
    rcases pm with ⟨um, wm⟩
    have hadjm : G.Adj um wm := (Finset.mem_filter.mp hpmF).2
    have hpos_diff : 0 < x um - x wm := lt_of_lt_of_le hdiff0 (hmax (u0, w0) hmem0)
    have hmul_um : (G.lapMatrix ℝ).mulVec x um = hL.eigenvalues₀ ⟨0, hpos⟩ * x um := by
      have := congrArg (fun f => f um) (hL.mulVec_eigenvectorBasis i0)
      simpa [x, ← hlam_eq] using this
    have hmul_wm : (G.lapMatrix ℝ).mulVec x wm = hL.eigenvalues₀ ⟨0, hpos⟩ * x wm := by
      have := congrArg (fun f => f wm) (hL.mulVec_eigenvectorBasis i0)
      simpa [x, ← hlam_eq] using this
    have hsub_eq : hL.eigenvalues₀ ⟨0, hpos⟩ * (x um - x wm) =
        (∑ z ∈ G.neighborFinset um, (x um - x z)) + ∑ z ∈ G.neighborFinset wm, (x z - x wm) := by
      have h1 := lap_mulVec_apply G x um
      have h2 := lap_mulVec_apply G x wm
      have hneg : -(∑ z ∈ G.neighborFinset wm, (x wm - x z)) =
          ∑ z ∈ G.neighborFinset wm, (x z - x wm) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hsum1 : ∑ z ∈ G.neighborFinset um, (x um - x z) ≤ (G.degree um : ℝ) * (x um - x wm) := by
      calc
        ∑ z ∈ G.neighborFinset um, (x um - x z) ≤ ∑ _z ∈ G.neighborFinset um, (x um - x wm) := by
          refine Finset.sum_le_sum fun z hz => ?_
          exact hmax (um, z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset um z).mp hz⟩)
        _ = (G.degree um : ℝ) * (x um - x wm) := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hsum2 : ∑ z ∈ G.neighborFinset wm, (x z - x wm) ≤ (G.degree wm : ℝ) * (x um - x wm) := by
      calc
        ∑ z ∈ G.neighborFinset wm, (x z - x wm) ≤ ∑ _z ∈ G.neighborFinset wm, (x um - x wm) := by
          refine Finset.sum_le_sum fun z hz => ?_
          exact hmax (z, wm) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((G.mem_neighborFinset wm z).mp hz).symm⟩)
        _ = (G.degree wm : ℝ) * (x um - x wm) := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hlam_deg : hL.eigenvalues₀ ⟨0, hpos⟩ ≤ (G.degree um : ℝ) + (G.degree wm : ℝ) := by
      have : hL.eigenvalues₀ ⟨0, hpos⟩ * (x um - x wm) ≤
          ((G.degree um : ℝ) + (G.degree wm : ℝ)) * (x um - x wm) := by linarith
      exact le_of_mul_le_mul_right this hpos_diff
    let E1 := (G.neighborFinset um).image (fun z => s(um, z))
    let E2 := (G.neighborFinset wm).image (fun z => s(wm, z))
    have hE1_card : E1.card = G.degree um := by
      rw [Finset.card_image_of_injective _ (fun a b hab => by
        rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl), G.card_neighborFinset_eq_degree]
    have hE2_card : E2.card = G.degree wm := by
      rw [Finset.card_image_of_injective _ (fun a b hab => by
        rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl), G.card_neighborFinset_eq_degree]
    have hE_union : E1 ∪ E2 ⊆ G.edgeFinset := by
      intro e' he'
      rcases Finset.mem_union.mp he' with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨z, hz, rfl⟩
        exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset um z).mp hz)
      · rcases Finset.mem_image.mp h2 with ⟨z, hz, rfl⟩
        exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset wm z).mp hz)
    have hE_inter : E1 ∩ E2 ⊆ {s(um, wm)} := by
      intro e' he'
      rcases Finset.mem_inter.mp he' with ⟨h1, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨z1, hz1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨z2, _, heq⟩
      have hne_uw : um ≠ wm := hadjm.ne
      have hne_uz1 : um ≠ z1 := ((G.mem_neighborFinset um z1).mp hz1).ne
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h_uw, rfl⟩
      · exact absurd rfl hne_uw
      · simp [h_uw]
    have hcard_le : G.degree um + G.degree wm ≤ G.edgeFinset.card + 1 := by
      have hu_le : (E1 ∪ E2).card ≤ G.edgeFinset.card := Finset.card_le_card hE_union
      have hi_le : (E1 ∩ E2).card ≤ 1 := (Finset.card_le_card hE_inter).trans (by simp)
      have hci := Finset.card_union_add_card_inter E1 E2
      omega
    have hreal : (G.degree um : ℝ) + (G.degree wm : ℝ) ≤ (G.edgeFinset.card : ℝ) + 1 := by
      exact_mod_cast hcard_le
    linarith

lemma deg_add_one_le_lam0 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : 0 < Fintype.card V) (v : V) (hd : 1 ≤ G.degree v) :
    (G.degree v : ℝ) + 1 ≤ (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, hpos⟩ := by
  let d : ℝ := G.degree v
  let x : V → ℝ := fun w => if w = v then d else if G.Adj v w then -1 else 0
  have hnorm : ∑ w : V, x w ^ 2 = d * (d + 1) := by
    have hsplit : ∑ w : V, x w ^ 2 = x v ^ 2 + ∑ w ∈ Finset.univ.erase v, x w ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun w => x w ^ 2) (Finset.mem_univ v)).symm
    rw [hsplit]
    have hxv : x v ^ 2 = d ^ 2 := by simp [x]
    have herase : ∑ w ∈ Finset.univ.erase v, x w ^ 2 = d := by
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ w⟩
      rw [← Finset.sum_subset hsub]
      · trans ∑ _w ∈ G.neighborFinset v, (1 : ℝ)
        · refine Finset.sum_congr rfl fun w hw => ?_
          have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
          have hne : w ≠ v := hadj.ne.symm
          simp [x, hne, hadj]
        · simp [d, G.card_neighborFinset_eq_degree]
      · intro w hw hwn
        have hne : w ≠ v := (Finset.mem_erase.mp hw).1
        have hna : ¬ G.Adj v w := fun ha => hwn ((G.mem_neighborFinset v w).mpr ha)
        simp [x, hne, hna]
    rw [hxv, herase]
    ring
  have hqf_ge : d * (d + 1) ^ 2 ≤ dotProduct x ((G.lapMatrix ℝ).mulVec x) := by
    rw [lap_quadForm G x]
    have hrow_v : ∑ w : V, (if G.Adj v w then (x v - x w) ^ 2 else 0) = d * (d + 1) ^ 2 := by
      have hsub : G.neighborFinset v ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · trans ∑ _w ∈ G.neighborFinset v, (d + 1) ^ 2
        · refine Finset.sum_congr rfl fun w hw => ?_
          have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
          have hne : w ≠ v := hadj.ne.symm
          have hxv : x v = d := if_pos rfl
          have hxw : x w = -1 := by simp [x, hne, hadj]
          rw [if_pos hadj, hxv, hxw]
          ring
        · simp [d, G.card_neighborFinset_eq_degree]
      · intro w _ hwn
        have hna : ¬ G.Adj v w := fun ha => hwn ((G.mem_neighborFinset v w).mpr ha)
        simp [hna]
    have hrest : d * (d + 1) ^ 2 ≤
        ∑ u ∈ Finset.univ.erase v, ∑ w : V, (if G.Adj u w then (x u - x w) ^ 2 else 0) := by
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v u).mp hu).ne.symm, Finset.mem_univ u⟩
      calc
        d * (d + 1) ^ 2 = ∑ _u ∈ G.neighborFinset v, (d + 1) ^ 2 := by
          simp [d, G.card_neighborFinset_eq_degree]
        _ ≤ ∑ u ∈ G.neighborFinset v, ∑ w : V, (if G.Adj u w then (x u - x w) ^ 2 else 0) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hadj : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
          have hne : u ≠ v := hadj.ne
          have hxv : x v = d := if_pos rfl
          have hxu : x u = -1 := by simp [x, hne, hadj.symm]
          let term : V → ℝ := fun w => if G.Adj u w then (x u - x w) ^ 2 else 0
          have hsingle : (d + 1) ^ 2 = term v := by
            dsimp [term]; rw [if_pos hadj, hxu, hxv]; ring
          rw [hsingle]
          exact Finset.single_le_sum (f := term)
            (fun w _ => by dsimp [term]; split_ifs; exact sq_nonneg _; exact le_rfl)
            (Finset.mem_univ v)
        _ ≤ ∑ u ∈ Finset.univ.erase v, ∑ w : V, (if G.Adj u w then (x u - x w) ^ 2 else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => ?_
          exact Finset.sum_nonneg fun w _ => by split_ifs; exact sq_nonneg _; exact le_rfl
    have hall := (Finset.add_sum_erase Finset.univ
      (fun u => ∑ w : V, (if G.Adj u w then (x u - x w) ^ 2 else 0)) (Finset.mem_univ v)).symm
    linarith
  have hray := quadForm_le_lam0_mul_norm_sq (G.isHermitian_lapMatrix (R := ℝ)) hpos x
  rw [hnorm] at hray
  have hd1 : (1 : ℝ) ≤ d := by change (1 : ℝ) ≤ (G.degree v : ℝ); exact_mod_cast hd
  have hd_pos : 0 < d * (d + 1) := by positivity
  have hcomb : (d + 1) * (d * (d + 1)) ≤
      (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, hpos⟩ * (d * (d + 1)) := by nlinarith
  exact le_of_mul_le_mul_right hcomb hd_pos

omit [Fintype V] [DecidableEq V] in
/-- Given two vectors `u, w` and any `v₀ : V`, there is a unit-coefficient combination `y = α • u + β • w`
with `y.ofLp v₀ = 0`. -/
lemma exists_unit_comb_apply_zero (u w : EuclideanSpace ℝ V) (v₀ : V) :
    ∃ α β : ℝ, α ^ 2 + β ^ 2 = 1 ∧ (α • u + β • w).ofLp v₀ = 0 := by
  by_cases h0 : u.ofLp v₀ = 0 ∧ w.ofLp v₀ = 0
  · refine ⟨1, 0, by norm_num, ?_⟩
    simp [h0.1]
  · have hpos_sq : 0 < (u.ofLp v₀) ^ 2 + (w.ofLp v₀) ^ 2 := by
      by_contra hle
      have hle' : (u.ofLp v₀) ^ 2 + (w.ofLp v₀) ^ 2 ≤ 0 := le_of_not_gt hle
      have hu0 : u.ofLp v₀ = 0 := by nlinarith [sq_nonneg (u.ofLp v₀), sq_nonneg (w.ofLp v₀)]
      have hw0 : w.ofLp v₀ = 0 := by nlinarith [sq_nonneg (u.ofLp v₀), sq_nonneg (w.ofLp v₀)]
      exact h0 ⟨hu0, hw0⟩
    let r := Real.sqrt ((u.ofLp v₀) ^ 2 + (w.ofLp v₀) ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos_sq
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hr_sq : r ^ 2 = (u.ofLp v₀) ^ 2 + (w.ofLp v₀) ^ 2 := Real.sq_sqrt (le_of_lt hpos_sq)
    refine ⟨w.ofLp v₀ / r, -(u.ofLp v₀) / r, ?_, ?_⟩
    · field_simp [hr_ne]
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hr_ne]
      ring

/-- A unit linear combination `y = α • b i0 + β • b i1` (`α² + β² = 1`) has `λ₁ ≤ yᵀ A y` and `‖y‖ = 1`. -/
lemma unit_comb_top_two_ge_lam1 {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hcard : 2 ≤ Fintype.card V) (α β : ℝ) (hab : α ^ 2 + β ^ 2 = 1) :
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let y : EuclideanSpace ℝ V :=
      α • hA.eigenvectorBasis (e ⟨0, by omega⟩) + β • hA.eigenvectorBasis (e ⟨1, by omega⟩)
    ‖y‖ = 1 ∧ hA.eigenvalues₀ ⟨1, by omega⟩ ≤ dotProduct y.ofLp (A.mulVec y.ofLp) := by
  intro e y
  let j0 : Fin (Fintype.card V) := ⟨0, by omega⟩
  let j1 : Fin (Fintype.card V) := ⟨1, by omega⟩
  let u := hA.eigenvectorBasis (e j0)
  let w := hA.eigenvectorBasis (e j1)
  have hj01 : j0 ≠ j1 := by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have hi01 : e j0 ≠ e j1 := fun h => hj01 (e.injective h)
  have hu1 : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 (e j0), one_pow]
  have hw1 : inner ℝ w w = 1 := by
    rw [real_inner_self_eq_norm_sq, hA.eigenvectorBasis.orthonormal.1 (e j1), one_pow]
  have huw : inner ℝ u w = 0 := hA.eigenvectorBasis.orthonormal.2 hi01
  have hwu : inner ℝ w u = 0 := by rwa [real_inner_comm]
  have hy_norm : ‖y‖ = 1 := by
    have hsq : ‖y‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (α • u + β • w) (α • u + β • w) = 1
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hu1, hw1, huw, hwu]
      linarith
    nlinarith [norm_nonneg y]
  refine ⟨hy_norm, ?_⟩
  have hmul : A.mulVec y.ofLp =
      (α * hA.eigenvalues (e j0)) • u.ofLp + (β * hA.eigenvalues (e j1)) • w.ofLp := by
    change A.mulVec (α • u.ofLp + β • w.ofLp) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hA.mulVec_eigenvectorBasis (e j0), hA.mulVec_eigenvectorBasis (e j1), smul_smul, smul_smul]
  have hdot_uu : dotProduct u.ofLp u.ofLp = 1 := by
    have h := hu1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    exact h
  have hdot_ww : dotProduct w.ofLp w.ofLp = 1 := by
    have h := hw1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    exact h
  have hdot_uw : dotProduct u.ofLp w.ofLp = 0 := by
    have h := huw
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
    exact h
  have hdot_wu : dotProduct w.ofLp u.ofLp = 0 := by rw [dotProduct_comm, hdot_uw]
  have hqf : dotProduct y.ofLp (A.mulVec y.ofLp) =
      α ^ 2 * hA.eigenvalues₀ j0 + β ^ 2 * hA.eigenvalues₀ j1 := by
    rw [hmul]
    change dotProduct (α • u.ofLp + β • w.ofLp)
      ((α * hA.eigenvalues (e j0)) • u.ofLp + (β * hA.eigenvalues (e j1)) • w.ofLp) = _
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hdot_uu, hdot_ww, hdot_uw, hdot_wu]
    have hv0 : hA.eigenvalues (e j0) = hA.eigenvalues₀ j0 := by
      change hA.eigenvalues₀ (e.symm (e j0)) = _; rw [e.symm_apply_apply]
    have hv1 : hA.eigenvalues (e j1) = hA.eigenvalues₀ j1 := by
      change hA.eigenvalues₀ (e.symm (e j1)) = _; rw [e.symm_apply_apply]
    rw [hv0, hv1]
    ring
  change hA.eigenvalues₀ j1 ≤ dotProduct y.ofLp (A.mulVec y.ofLp)
  rw [hqf]
  have h01 : hA.eigenvalues₀ j1 ≤ hA.eigenvalues₀ j0 :=
    hA.eigenvalues₀_antitone (show j0 ≤ j1 from Nat.zero_le 1)
  have hrew : α ^ 2 * hA.eigenvalues₀ j0 + β ^ 2 * hA.eigenvalues₀ j1 - hA.eigenvalues₀ j1 =
      α ^ 2 * (hA.eigenvalues₀ j0 - hA.eigenvalues₀ j1) := by
    linear_combination (hA.eigenvalues₀ j1) * hab
  nlinarith [sq_nonneg α]

/-- Cone / Star+1 helper: deleting all edges incident to `v₀` yields a graph `H` with
`H.edgeFinset.card + G.degree v₀ = G.edgeFinset.card` and `λ₁(G) ≤ 1 + λ₀(H)`. -/
lemma lam1_le_one_add_lam0_erase_vertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 2 ≤ Fintype.card V) (v₀ : V) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H.edgeFinset.card + G.degree v₀ = G.edgeFinset.card ∧
      (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨1, by omega⟩ ≤
        1 + (H.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, by omega⟩ := by
  let H : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ a ≠ v₀ ∧ b ≠ v₀
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h => (G.ne_of_adj h.1) rfl⟩ }
  let _instH : DecidableRel H.Adj := fun a b => inferInstanceAs (Decidable (G.Adj a b ∧ a ≠ v₀ ∧ b ≠ v₀))
  refine ⟨H, _instH, ?_, ?_⟩
  · -- Partition `G.edgeFinset` into `H.edgeFinset` and edges incident to `v₀`
    let Ev : Finset (Sym2 V) := (G.neighborFinset v₀).image (fun w => s(v₀, w))
    have hEv_card : Ev.card = G.degree v₀ := by
      rw [Finset.card_image_of_injective _ (fun a b hab => by
        rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl), G.card_neighborFinset_eq_degree]
    have hdisj : Disjoint H.edgeFinset Ev := by
      rw [Finset.disjoint_left]
      intro edge hh hev
      rcases Finset.mem_image.mp hev with ⟨w, _, rfl⟩
      have hadjH : H.Adj v₀ w := H.mem_edgeFinset.mp hh
      exact hadjH.2.1 rfl
    have hunion : H.edgeFinset ∪ Ev = G.edgeFinset := by
      ext edge
      induction edge using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, Ev, Finset.mem_image,
          SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (hh | ⟨w, hw, heq⟩)
          · exact hh.1
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hw
            · exact hw.symm
        · intro hG
          by_cases ha : a = v₀
          · subst ha; exact Or.inr ⟨b, hG, rfl⟩
          · by_cases hb : b = v₀
            · subst hb; exact Or.inr ⟨a, hG.symm, Sym2.eq_swap⟩
            · exact Or.inl ⟨hG, ha, hb⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hEv_card]
  · let hL := G.isHermitian_lapMatrix (R := ℝ)
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let j0 : Fin (Fintype.card V) := ⟨0, by omega⟩
    let j1 : Fin (Fintype.card V) := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hi01 : e j0 ≠ e j1 := fun h => hj01 (e.injective h)
    obtain ⟨α, β, hab, hyv0⟩ := exists_unit_comb_apply_zero
      (hL.eigenvectorBasis (e j0)) (hL.eigenvectorBasis (e j1)) v₀
    obtain ⟨hy_norm, hlam1_le⟩ := unit_comb_top_two_ge_lam1 hL hcard α β hab
    let y : EuclideanSpace ℝ V :=
      α • hL.eigenvectorBasis (e j0) + β • hL.eigenvectorBasis (e j1)
    have hyv0' : y.ofLp v₀ = 0 := hyv0
    have hnorm_sq : ∑ w : V, (y.ofLp w) ^ 2 = 1 := by
      have hsq : ‖y‖ ^ 2 = 1 := by rw [hy_norm]; ring
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hpt : ∀ a b : V,
        (if G.Adj a b then (y.ofLp a - y.ofLp b) ^ 2 else 0) ≤
          (if H.Adj a b then (y.ofLp a - y.ofLp b) ^ 2 else 0) +
            (if a = v₀ ∧ G.Adj v₀ b then (y.ofLp b) ^ 2 else 0) +
            (if b = v₀ ∧ G.Adj a v₀ then (y.ofLp a) ^ 2 else 0) := by
      intro a b
      by_cases hG : G.Adj a b
      · by_cases ha : a = v₀
        · have hb : b ≠ v₀ := by rw [← ha]; exact hG.ne.symm
          have hH : ¬ H.Adj a b := fun hh => hh.2.1 ha
          have hGvb : G.Adj v₀ b := ha ▸ hG
          have hya : y.ofLp a = 0 := ha ▸ hyv0'
          simp only [if_pos hG, if_neg hH, if_pos (And.intro ha hGvb),
            if_neg (fun h : b = v₀ ∧ G.Adj a v₀ => hb h.1), hya]
          linarith
        · by_cases hb : b = v₀
          · have hH : ¬ H.Adj a b := fun hh => hh.2.2 hb
            have hGav : G.Adj a v₀ := hb ▸ hG
            have hyb : y.ofLp b = 0 := hb ▸ hyv0'
            simp only [if_pos hG, if_neg hH, if_neg (fun h : a = v₀ ∧ G.Adj v₀ b => ha h.1),
              if_pos (And.intro hb hGav), hyb]
            linarith
          · have hH : H.Adj a b := ⟨hG, ha, hb⟩
            simp only [if_pos hG, if_pos hH, if_neg (fun h : a = v₀ ∧ G.Adj v₀ b => ha h.1),
              if_neg (fun h : b = v₀ ∧ G.Adj a v₀ => hb h.1)]
            linarith
      · have hH : ¬ H.Adj a b := fun hh => hG hh.1
        have h1 : ¬ (a = v₀ ∧ G.Adj v₀ b) := by rintro ⟨rfl, hh⟩; exact hG hh
        have h2 : ¬ (b = v₀ ∧ G.Adj a v₀) := by rintro ⟨rfl, hh⟩; exact hG hh
        simp [hG, hH, h1, h2]
    have hsum_s1 : ∑ a : V, ∑ b : V, (if a = v₀ ∧ G.Adj v₀ b then (y.ofLp b) ^ 2 else 0) ≤ 1 := by
      have h1 : ∑ a : V, ∑ b : V, (if a = v₀ ∧ G.Adj v₀ b then (y.ofLp b) ^ 2 else 0) =
          ∑ b : V, (if G.Adj v₀ b then (y.ofLp b) ^ 2 else 0) := by
        rw [Finset.sum_eq_single v₀]
        · simp
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
        · intro hv; exact absurd (Finset.mem_univ v₀) hv
      rw [h1, ← hnorm_sq]
      refine Finset.sum_le_sum fun b _ => ?_
      split_ifs; exact le_rfl; exact sq_nonneg _
    have hsum_s2 : ∑ a : V, ∑ b : V, (if b = v₀ ∧ G.Adj a v₀ then (y.ofLp a) ^ 2 else 0) ≤ 1 := by
      rw [Finset.sum_comm]
      have h1 : ∑ b : V, ∑ a : V, (if b = v₀ ∧ G.Adj a v₀ then (y.ofLp a) ^ 2 else 0) =
          ∑ a : V, (if G.Adj a v₀ then (y.ofLp a) ^ 2 else 0) := by
        rw [Finset.sum_eq_single v₀]
        · simp
        · intro b _ hb; exact Finset.sum_eq_zero fun a _ => by simp [hb]
        · intro hv; exact absurd (Finset.mem_univ v₀) hv
      rw [h1, ← hnorm_sq]
      refine Finset.sum_le_sum fun a _ => ?_
      split_ifs; exact le_rfl; exact sq_nonneg _
    have hqf_le : dotProduct y.ofLp ((G.lapMatrix ℝ).mulVec y.ofLp) ≤
        dotProduct y.ofLp ((H.lapMatrix ℝ).mulVec y.ofLp) + 1 := by
      rw [lap_quadForm G y.ofLp, lap_quadForm H y.ofLp]
      have hsum_pt : (∑ a : V, ∑ b : V, if G.Adj a b then (y.ofLp a - y.ofLp b) ^ 2 else 0) ≤
          (∑ a : V, ∑ b : V, if H.Adj a b then (y.ofLp a - y.ofLp b) ^ 2 else 0) +
          (∑ a : V, ∑ b : V, if a = v₀ ∧ G.Adj v₀ b then (y.ofLp b) ^ 2 else 0) +
          (∑ a : V, ∑ b : V, if b = v₀ ∧ G.Adj a v₀ then (y.ofLp a) ^ 2 else 0) := by
        calc
          _ ≤ ∑ a : V, ∑ b : V, ((if H.Adj a b then (y.ofLp a - y.ofLp b) ^ 2 else 0) +
                (if a = v₀ ∧ G.Adj v₀ b then (y.ofLp b) ^ 2 else 0) +
                (if b = v₀ ∧ G.Adj a v₀ then (y.ofLp a) ^ 2 else 0)) :=
              Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt a b
          _ = _ := by simp only [Finset.sum_add_distrib]
      linarith
    have hrayH := rayleigh_le_eigenvalues₀_zero (H.isHermitian_lapMatrix (R := ℝ)) (by omega) y hy_norm
    linarith

/-- For any subset `T : Finset V`, `∑ u ∈ T, G.degree u ≤ G.edgeFinset.card + T.card.choose 2`. -/
lemma sum_deg_subset_le_edges_add_choose_two (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    ∑ u ∈ T, G.degree u ≤ G.edgeFinset.card + T.card.choose 2 := by
  -- Double count incidences `(u, e) ∈ T ×ˢ G.edgeFinset` with `u ∈ e`:
  let inc : Sym2 V → ℕ := fun e => (T.filter fun u => u ∈ e).card
  have hsum_T : ∑ u ∈ T, G.degree u = ∑ e ∈ G.edgeFinset, inc e := by
    have h1 : ∀ u ∈ T, G.degree u = (G.edgeFinset.filter fun e => u ∈ e).card := by
      intro u _
      rw [← G.card_incidenceFinset_eq_degree u]
      congr 1
      ext e
      rw [G.mem_incidenceFinset, Finset.mem_filter, G.mem_edgeFinset]
      exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [Finset.sum_congr rfl h1]
    simp only [inc, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hsum_T]
  let E2 := G.edgeFinset.filter fun e => 2 ≤ inc e
  have hinc_le_two : ∀ e ∈ G.edgeFinset, inc e ≤ 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hsub : (T.filter fun u => u ∈ s(a, b)) ⊆ ({a, b} : Finset V) := by
        intro u hu
        have hm := (Finset.mem_filter.mp hu).2
        simp only [Sym2.mem_iff] at hm
        rcases hm with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le a {b})
  have hE2_card : E2.card ≤ T.card.choose 2 := by
    let f : Sym2 V → Finset V := fun e => T.filter fun u => u ∈ e
    have hf_maps : ∀ e ∈ E2, f e ∈ T.powersetCard 2 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, h2⟩
      have hle2 := hinc_le_two e heG
      have hcard : (f e).card = 2 := by change inc e = 2; omega
      exact Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, hcard⟩
    have hf_inj : Set.InjOn f E2 := by
      intro e1 he1 e2 he2 hfeq
      rcases Finset.mem_filter.mp he1 with ⟨he1G, h1_2⟩
      rcases Finset.mem_filter.mp he2 with ⟨he2G, _⟩
      have hc1 : (f e1).card = 2 := by have := hinc_le_two e1 he1G; change inc e1 = 2; omega
      obtain ⟨x, y, hxy, hfe1⟩ := Finset.card_eq_two.mp hc1
      have hx1_f : x ∈ f e1 := by rw [hfe1]; simp
      have hy1_f : y ∈ f e1 := by rw [hfe1]; simp
      have hx1 : x ∈ e1 := (Finset.mem_filter.mp hx1_f).2
      have hy1 : y ∈ e1 := (Finset.mem_filter.mp hy1_f).2
      have hfe2 : f e2 = {x, y} := hfeq.symm.trans hfe1
      have hx2_f : x ∈ f e2 := by rw [hfe2]; simp
      have hy2_f : y ∈ f e2 := by rw [hfe2]; simp
      have hx2 : x ∈ e2 := (Finset.mem_filter.mp hx2_f).2
      have hy2 : y ∈ e2 := (Finset.mem_filter.mp hy2_f).2
      have he1_eq : e1 = s(x, y) := by
        induction e1 using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hx1 hy1
          rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
          · exact absurd rfl hxy
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hxy
      have he2_eq : e2 = s(x, y) := by
        induction e2 using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hx2 hy2
          rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
          · exact absurd rfl hxy
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hxy
      exact he1_eq.trans he2_eq.symm
    calc
      E2.card ≤ (T.powersetCard 2).card := Finset.card_le_card_of_injOn f hf_maps hf_inj
      _ = T.card.choose 2 := Finset.card_powersetCard 2 T
  have hpt : ∀ e ∈ G.edgeFinset, inc e ≤ 1 + (if e ∈ E2 then 1 else 0) := by
    intro e he
    have hle2 := hinc_le_two e he
    by_cases h2 : 2 ≤ inc e
    · have hm : e ∈ E2 := Finset.mem_filter.mpr ⟨he, h2⟩
      simp [hm]; omega
    · have hm : e ∉ E2 := fun h => h2 (Finset.mem_filter.mp h).2
      simp [hm]; omega
  calc
    ∑ e ∈ G.edgeFinset, inc e ≤ ∑ e ∈ G.edgeFinset, (1 + if e ∈ E2 then 1 else 0) :=
      Finset.sum_le_sum hpt
    _ = G.edgeFinset.card + ∑ e ∈ G.edgeFinset, (if e ∈ E2 then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    _ = G.edgeFinset.card + E2.card := by
      rw [← Finset.sum_filter]
      have hfilter : G.edgeFinset.filter (fun e => e ∈ E2) = E2 := by
        ext e; simp [E2]
      rw [hfilter]
      simp
    _ ≤ G.edgeFinset.card + T.card.choose 2 := Nat.add_le_add_left hE2_card _

/-- If `{u, v}` (`u ≠ v`) is NOT a vertex cover of `G` (there is an edge disjoint from `{u, v}`),
then `G.degree u + G.degree v ≤ G.edgeFinset.card`. -/
lemma deg_add_deg_le_edges_of_not_vc2 (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v a b : V} (huv : u ≠ v) (hab : G.Adj a b)
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    G.degree u + G.degree v ≤ G.edgeFinset.card := by
  let E1 := (G.neighborFinset u).image (fun z => s(u, z))
  let E2 := (G.neighborFinset v).image (fun z => s(v, z))
  have hE1_card : E1.card = G.degree u := by
    rw [Finset.card_image_of_injective _ (fun x y hxy => by
      rcases Sym2.eq_iff.mp hxy with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl), G.card_neighborFinset_eq_degree]
  have hE2_card : E2.card = G.degree v := by
    rw [Finset.card_image_of_injective _ (fun x y hxy => by
      rcases Sym2.eq_iff.mp hxy with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl), G.card_neighborFinset_eq_degree]
  have hE_union : Insert.insert s(a, b) (E1 ∪ E2) ⊆ G.edgeFinset := by
    intro e' he'
    rcases Finset.mem_insert.mp he' with rfl | hu
    · exact G.mem_edgeFinset.mpr hab
    · rcases Finset.mem_union.mp hu with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨z, hz, rfl⟩
        exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset u z).mp hz)
      · rcases Finset.mem_image.mp h2 with ⟨z, hz, rfl⟩
        exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset v z).mp hz)
  have hnot_mem : s(a, b) ∉ E1 ∪ E2 := by
    intro hm
    rcases Finset.mem_union.mp hm with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨z, _, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨hu_a, _⟩ | ⟨hu_b, _⟩
      · exact hau hu_a.symm
      · exact hbu hu_b.symm
    · rcases Finset.mem_image.mp h2 with ⟨z, _, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨hv_a, _⟩ | ⟨hv_b, _⟩
      · exact hav hv_a.symm
      · exact hbv hv_b.symm
  have hE_inter : (E1 ∩ E2).card ≤ 1 := by
    have hsub : E1 ∩ E2 ⊆ {s(u, v)} := by
      intro e' he'
      rcases Finset.mem_inter.mp he' with ⟨h1, h2⟩
      rcases Finset.mem_image.mp h1 with ⟨z1, hz1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨z2, _, heq⟩
      have hne_uz1 : u ≠ z1 := ((G.mem_neighborFinset u z1).mp hz1).ne
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨h_uv, rfl⟩
      · exact absurd rfl huv
      · simp [h_uv]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hins_card : (E1 ∪ E2).card + 1 ≤ G.edgeFinset.card := by
    have := Finset.card_le_card hE_union
    rwa [Finset.card_insert_of_notMem hnot_mem] at this
  have hci := Finset.card_union_add_card_inter E1 E2
  omega

/-- Bessel + Cauchy-Schwarz inequality on the `S.card - 3` remaining dimensions of non-isolated vertices `S`. -/
lemma bessel_cs_nonisolated (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV4 : 4 ≤ Fintype.card V)
    (hk4 : 4 ≤ (Finset.univ.filter fun v : V => 0 < G.degree v).card)
    (hlam1_pos : 0 < (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨1, by omega⟩) :
    let hL := G.isHermitian_lapMatrix (R := ℝ)
    let S := Finset.univ.filter fun v : V => 0 < G.degree v
    let lam0 := hL.eigenvalues₀ ⟨0, by omega⟩
    let lam1 := hL.eigenvalues₀ ⟨1, by omega⟩
    (2 * (G.edgeFinset.card : ℝ) - lam0 - lam1) ^ 2 ≤
      ((∑ v : V, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) - lam0 ^ 2 - lam1 ^ 2) *
        ((S.card : ℝ) - 3) := by
  intro hL S lam0 lam1
  let b := hL.eigenvectorBasis
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let j0 : Fin (Fintype.card V) := ⟨0, by omega⟩
  let j1 : Fin (Fintype.card V) := ⟨1, by omega⟩
  let i0 := e j0
  let i1 := e j1
  have hj01 : j0 ≠ j1 := by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have hi01 : i0 ≠ i1 := fun h => hj01 (e.injective h)
  have hlam0_eq : hL.eigenvalues i0 = lam0 := by
    change hL.eigenvalues₀ (e.symm (e j0)) = lam0; rw [e.symm_apply_apply]
  have hlam1_eq : hL.eigenvalues i1 = lam1 := by
    change hL.eigenvalues₀ (e.symm (e j1)) = lam1; rw [e.symm_apply_apply]
  have h01 : lam1 ≤ lam0 := hL.eigenvalues₀_antitone (show j0 ≤ j1 from Nat.zero_le 1)
  have hlam0_ne : hL.eigenvalues i0 ≠ 0 := by rw [hlam0_eq]; linarith
  have hlam1_ne : hL.eigenvalues i1 ≠ 0 := by rw [hlam1_eq]; linarith

  have hk4' : 4 ≤ S.card := hk4
  have hk_pos : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  let inv_s : ℝ := (Real.sqrt (S.card : ℝ))⁻¹
  have hinv_sq : inv_s ^ 2 * (S.card : ℝ) = 1 := by
    have hs_ne : Real.sqrt (S.card : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
    dsimp [inv_s]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hk_pos), inv_mul_cancel₀ (ne_of_gt hk_pos)]
  let cS : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v => if v ∈ S then inv_s else 0)
  have hcS_inner_self : inner ℝ cS cS = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change ∑ v : V, (if v ∈ S then inv_s else 0) * (if v ∈ S then inv_s else 0) = 1
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · trans ∑ _v ∈ S, inv_s ^ 2
      · refine Finset.sum_congr rfl fun v hv => by simp [hv, pow_two]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hinv_sq]
    · intro v _ hvS; simp [hvS]
  have hcS_mul : (G.lapMatrix ℝ).mulVec cS.ofLp = 0 := by
    ext u
    rw [Pi.zero_apply, lap_mulVec_apply]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.degree_pos_iff_exists_adj u).mpr ⟨w, hadj⟩⟩
    have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.degree_pos_iff_exists_adj w).mpr ⟨u, hadj.symm⟩⟩
    change (if u ∈ S then inv_s else 0) - (if w ∈ S then inv_s else 0) = 0
    simp [huS, hwS]

  -- Any eigenvector with nonzero eigenvalue vanishes outside `S` and is orthogonal to `cS`:
  have heig_supp : ∀ i : V, hL.eigenvalues i ≠ 0 → ∀ v : V, v ∉ S → (b i).ofLp v = 0 := by
    intro i hne v hvS
    have hdeg0 : G.degree v = 0 := by
      by_contra hd0
      exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hd0⟩)
    have hempty : G.neighborFinset v = ∅ :=
      Finset.card_eq_zero.mp (by rw [G.card_neighborFinset_eq_degree, hdeg0])
    have hm1 : (G.lapMatrix ℝ).mulVec (b i).ofLp v = 0 := by
      rw [lap_mulVec_apply, hempty, Finset.sum_empty]
    have hm2 : (G.lapMatrix ℝ).mulVec (b i).ofLp v = hL.eigenvalues i * (b i).ofLp v := by
      have := congrArg (fun f => f v) (hL.mulVec_eigenvectorBasis i)
      simpa using this
    rw [hm1] at hm2
    exact (mul_eq_zero.mp hm2.symm).resolve_left hne

  have heig_orth_cS : ∀ i : V, hL.eigenvalues i ≠ 0 → inner ℝ (b i) cS = 0 := by
    intro i hne
    have hsymm : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := by
      simpa using (G.isHermitian_lapMatrix (R := ℝ)).eq
    have hd1 : dotProduct cS.ofLp ((G.lapMatrix ℝ).mulVec (b i).ofLp) =
        hL.eigenvalues i * inner ℝ (b i) cS := by
      rw [hL.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hd2 : dotProduct cS.ofLp ((G.lapMatrix ℝ).mulVec (b i).ofLp) = 0 := by
      have hcomm : dotProduct cS.ofLp ((G.lapMatrix ℝ).mulVec (b i).ofLp) =
          dotProduct ((G.lapMatrix ℝ).mulVec cS.ofLp) (b i).ofLp := by
        simp only [dotProduct, Matrix.mulVec]
        trans ∑ v : V, ∑ w : V, cS.ofLp v * ((G.lapMatrix ℝ) v w * (b i).ofLp w)
        · refine Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hvw : (G.lapMatrix ℝ) v w = (G.lapMatrix ℝ) w v := by
            simpa using congrFun (congrFun hsymm w) v
          rw [hvw]; ring
      rw [hcomm, hcS_mul, zero_dotProduct]
    rw [hd2] at hd1
    exact (mul_eq_zero.mp hd1.symm).resolve_left hne

  let q : V → ℝ := fun i =>
    (∑ v ∈ S, ((b i).ofLp v) ^ 2) - (inner ℝ (b i) cS) ^ 2 -
      (inner ℝ (b i) (b i0)) ^ 2 - (inner ℝ (b i) (b i1)) ^ 2

  -- Show `0 ≤ q i` by Bessel inside `S`:
  have hq_nonneg : ∀ i : V, 0 ≤ q i := by
    intro i
    let pS : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v => if v ∈ S then (b i).ofLp v else 0)
    have hpS_self : inner ℝ pS pS = ∑ v ∈ S, ((b i).ofLp v) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change ∑ v : V, (if v ∈ S then (b i).ofLp v else 0) * (if v ∈ S then (b i).ofLp v else 0) = _
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun v hv => by simp [hv, pow_two]
      · intro v _ hvS; simp [hvS]
    have hpS_inner : ∀ u : EuclideanSpace ℝ V, (∀ v : V, v ∉ S → u.ofLp v = 0) →
        inner ℝ pS u = inner ℝ (b i) u := by
      intro u hu_supp
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun v _ => ?_
      change u.ofLp v * (if v ∈ S then (b i).ofLp v else 0) = u.ofLp v * (b i).ofLp v
      by_cases hv : v ∈ S
      · simp [hv]
      · simp [hv, hu_supp v hv]
    have hcS_supp : ∀ v : V, v ∉ S → cS.ofLp v = 0 := fun v hv => by
      change (if v ∈ S then inv_s else 0) = 0; simp [hv]
    have hi0_supp : ∀ v : V, v ∉ S → (b i0).ofLp v = 0 := heig_supp i0 hlam0_ne
    have hi1_supp : ∀ v : V, v ∉ S → (b i1).ofLp v = 0 := heig_supp i1 hlam1_ne
    let aC := inner ℝ (b i) cS
    let a0 := inner ℝ (b i) (b i0)
    let a1 := inner ℝ (b i) (b i1)
    have hpC : inner ℝ pS cS = aC := hpS_inner cS hcS_supp
    have hp0 : inner ℝ pS (b i0) = a0 := hpS_inner (b i0) hi0_supp
    have hp1 : inner ℝ pS (b i1) = a1 := hpS_inner (b i1) hi1_supp
    have hb00 : inner ℝ (b i0) (b i0) = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i0, one_pow]
    have hb11 : inner ℝ (b i1) (b i1) = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i1, one_pow]
    have hb01 : inner ℝ (b i0) (b i1) = 0 := b.orthonormal.2 hi01
    have hb10 : inner ℝ (b i1) (b i0) = 0 := by rwa [real_inner_comm]
    have hb0C : inner ℝ (b i0) cS = 0 := heig_orth_cS i0 hlam0_ne
    have hbC0 : inner ℝ cS (b i0) = 0 := by rwa [real_inner_comm]
    have hb1C : inner ℝ (b i1) cS = 0 := heig_orth_cS i1 hlam1_ne
    have hbC1 : inner ℝ cS (b i1) = 0 := by rwa [real_inner_comm]
    have hCp : inner ℝ cS pS = aC := by rw [real_inner_comm, hpC]
    have h0p : inner ℝ (b i0) pS = a0 := by rw [real_inner_comm, hp0]
    have h1p : inner ℝ (b i1) pS = a1 := by rw [real_inner_comm, hp1]
    have hnn : 0 ≤ inner ℝ (pS - (aC • cS + a0 • b i0 + a1 • b i1))
        (pS - (aC • cS + a0 • b i0 + a1 • b i1)) := real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      hpS_self, hpC, hp0, hp1, hCp, h0p, h1p, hcS_inner_self, hb00, hb11,
      hb01, hb10, hb0C, hbC0, hb1C, hbC1] at hnn
    change 0 ≤ (∑ v ∈ S, ((b i).ofLp v) ^ 2) - aC ^ 2 - a0 ^ 2 - a1 ^ 2
    linarith

  have hq_le_one : ∀ i : V, q i ≤ 1 := by
    intro i
    have hle : ∑ v ∈ S, ((b i).ofLp v) ^ 2 ≤ 1 := by
      calc
        ∑ v ∈ S, ((b i).ofLp v) ^ 2 ≤ ∑ v : V, ((b i).ofLp v) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun v => sq_nonneg _
        _ = 1 := by
          have hn := b.orthonormal.1 i
          have hsq : ‖b i‖ ^ 2 = 1 := by rw [hn]; ring
          rw [EuclideanSpace.norm_sq_eq] at hsq
          simpa [Real.norm_eq_abs, sq_abs] using hsq
    dsimp [q]
    nlinarith [sq_nonneg (inner ℝ (b i) cS), sq_nonneg (inner ℝ (b i) (b i0)),
      sq_nonneg (inner ℝ (b i) (b i1))]

  have hnorm_S_of_ne : ∀ i : V, hL.eigenvalues i ≠ 0 → ∑ v ∈ S, ((b i).ofLp v) ^ 2 = 1 := by
    intro i hne
    have hall : ∑ v : V, ((b i).ofLp v) ^ 2 = 1 := by
      have hn := b.orthonormal.1 i
      have hsq : ‖b i‖ ^ 2 = 1 := by rw [hn]; ring
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    rw [← hall, Finset.sum_subset (Finset.subset_univ S)]
    intro v _ hvS
    rw [heig_supp i hne v hvS]; ring

  have hq_i0 : q i0 = 0 := by
    have h1 := hnorm_S_of_ne i0 hlam0_ne
    have h2 := heig_orth_cS i0 hlam0_ne
    have h3 : inner ℝ (b i0) (b i0) = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i0, one_pow]
    have h4 : inner ℝ (b i0) (b i1) = 0 := b.orthonormal.2 hi01
    dsimp [q]; rw [h1, h2, h3, h4]; ring

  have hq_i1 : q i1 = 0 := by
    have h1 := hnorm_S_of_ne i1 hlam1_ne
    have h2 := heig_orth_cS i1 hlam1_ne
    have h3 : inner ℝ (b i1) (b i0) = 0 := b.orthonormal.2 hi01.symm
    have h4 : inner ℝ (b i1) (b i1) = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i1, one_pow]
    dsimp [q]; rw [h1, h2, h3, h4]; ring

  let R_idx : Finset V := (Finset.univ.erase i0).erase i1
  have hq_rest_mul : ∀ i ∈ R_idx, hL.eigenvalues i * q i = hL.eigenvalues i := by
    intro i hi
    have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    by_cases hne : hL.eigenvalues i = 0
    · simp [hne]
    · have h1 := hnorm_S_of_ne i hne
      have h2 := heig_orth_cS i hne
      have h3 : inner ℝ (b i) (b i0) = 0 := b.orthonormal.2 hi0
      have h4 : inner ℝ (b i) (b i1) = 0 := b.orthonormal.2 hi1
      have hqi : q i = 1 := by dsimp [q]; rw [h1, h2, h3, h4]; ring
      rw [hqi, mul_one]

  have hsum_q_all : ∑ i : V, q i = (S.card : ℝ) - 3 := by
    have hs1 : ∑ i : V, ∑ v ∈ S, ((b i).ofLp v) ^ 2 = (S.card : ℝ) := by
      rw [Finset.sum_comm]
      trans ∑ _v ∈ S, (1 : ℝ)
      · refine Finset.sum_congr rfl fun v _ => sum_eigvec_apply_sq hL v
      · simp
    have hsC : ∑ i : V, (inner ℝ (b i) cS) ^ 2 = 1 := by
      have hp := b.sum_sq_norm_inner_right cS
      have hn : ‖cS‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hcS_inner_self]
      simpa [Real.norm_eq_abs, sq_abs, hn] using hp
    have hs0 : ∑ i : V, (inner ℝ (b i) (b i0)) ^ 2 = 1 := by
      have hp := b.sum_sq_norm_inner_right (b i0)
      have hn : ‖b i0‖ ^ 2 = 1 := by rw [b.orthonormal.1 i0]; ring
      simpa [Real.norm_eq_abs, sq_abs, hn] using hp
    have hs1' : ∑ i : V, (inner ℝ (b i) (b i1)) ^ 2 = 1 := by
      have hp := b.sum_sq_norm_inner_right (b i1)
      have hn : ‖b i1‖ ^ 2 = 1 := by rw [b.orthonormal.1 i1]; ring
      simpa [Real.norm_eq_abs, sq_abs, hn] using hp
    dsimp [q]
    simp only [Finset.sum_sub_distrib, hs1, hsC, hs0, hs1']
    ring

  have hi1_mem_er0 : i1 ∈ Finset.univ.erase i0 :=
    Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
  have hsum_q_R : ∑ i ∈ R_idx, q i = (S.card : ℝ) - 3 := by
    have h1 := Finset.add_sum_erase (Finset.univ.erase i0) q hi1_mem_er0
    have h2 := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i0)
    change q i1 + ∑ i ∈ R_idx, q i = _ at h1
    linarith

  have hsum_eig_all : ∑ i : V, hL.eigenvalues i = 2 * (G.edgeFinset.card : ℝ) := by
    have h0 := OMA.R_wp_brouwer_s_conjecture_R1.brouwer_sum_eigenvalues₀_eq_twice_edges G
    rw [← h0]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

  have hsum_eig_R : ∑ i ∈ R_idx, hL.eigenvalues i * q i =
      2 * (G.edgeFinset.card : ℝ) - lam0 - lam1 := by
    rw [Finset.sum_congr rfl hq_rest_mul]
    have h1 := Finset.add_sum_erase (Finset.univ.erase i0) (fun i => hL.eigenvalues i) hi1_mem_er0
    have h2 := Finset.add_sum_erase Finset.univ (fun i => hL.eigenvalues i) (Finset.mem_univ i0)
    change hL.eigenvalues i1 + ∑ i ∈ R_idx, hL.eigenvalues i = _ at h1
    linarith

  have hsum_sq_R : ∑ i ∈ R_idx, (hL.eigenvalues i) ^ 2 * q i ≤
      (∑ v : V, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) - lam0 ^ 2 - lam1 ^ 2 := by
    have hle : ∑ i ∈ R_idx, (hL.eigenvalues i) ^ 2 * q i ≤ ∑ i ∈ R_idx, (hL.eigenvalues i) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [hq_le_one i, sq_nonneg (hL.eigenvalues i)]
    have hall := lap_sum_eigenvalues_sq G
    have h1 := Finset.add_sum_erase (Finset.univ.erase i0) (fun i => (hL.eigenvalues i) ^ 2) hi1_mem_er0
    have h2 := Finset.add_sum_erase Finset.univ (fun i => (hL.eigenvalues i) ^ 2) (Finset.mem_univ i0)
    change (hL.eigenvalues i1) ^ 2 + ∑ i ∈ R_idx, (hL.eigenvalues i) ^ 2 = _ at h1
    rw [hlam0_eq] at h2
    rw [hlam1_eq] at h1
    linarith

  have hcs := Finset.sum_mul_sq_le_sq_mul_sq R_idx
    (fun i => hL.eigenvalues i * Real.sqrt (q i)) (fun i => Real.sqrt (q i))
  have hlhs_cs : (∑ i ∈ R_idx, (hL.eigenvalues i * Real.sqrt (q i)) * Real.sqrt (q i)) =
      2 * (G.edgeFinset.card : ℝ) - lam0 - lam1 := by
    rw [← hsum_eig_R]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Real.mul_self_sqrt (hq_nonneg i)]
  have hrhs1 : ∑ i ∈ R_idx, (hL.eigenvalues i * Real.sqrt (q i)) ^ 2 =
      ∑ i ∈ R_idx, (hL.eigenvalues i) ^ 2 * q i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hq_nonneg i)]
  have hrhs2 : ∑ i ∈ R_idx, (Real.sqrt (q i)) ^ 2 = (S.card : ℝ) - 3 := by
    rw [← hsum_q_R]
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hq_nonneg i)
  rw [hlhs_cs, hrhs1, hrhs2] at hcs
  have hk3_nn : (0 : ℝ) ≤ (S.card : ℝ) - 3 := by
    have : (4 : ℝ) ≤ S.card := by exact_mod_cast hk4
    linarith
  exact hcs.trans (mul_le_mul_of_nonneg_right hsum_sq_R hk3_nn)


lemma s2_le_of_eq {A B C : Matrix V V ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) (heq : C = A + B) (hcard : 2 ≤ Fintype.card V) :
    hC.eigenvalues₀ ⟨0, by omega⟩ + hC.eigenvalues₀ ⟨1, by omega⟩ ≤
      (hA.eigenvalues₀ ⟨0, by omega⟩ + hA.eigenvalues₀ ⟨1, by omega⟩) +
        (hB.eigenvalues₀ ⟨0, by omega⟩ + hB.eigenvalues₀ ⟨1, by omega⟩) := by
  subst heq
  exact s2_add_le hA hB hcard

lemma lap_eigenvalues_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    0 ≤ (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues i := by
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  rw [← eigvec_quadForm hL i, lap_quadForm G (hL.eigenvectorBasis i).ofLp]
  refine div_nonneg (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => ?_) (by norm_num)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

lemma lap_eigenvalues₀_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : Fin (Fintype.card V)) :
    0 ≤ (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have h : (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j =
      (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues (e j) := by
    change _ = (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ (e.symm (e j))
    rw [e.symm_apply_apply]
  rw [h]
  exact lap_eigenvalues_nonneg G (e j)

lemma cone_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV4 : 4 ≤ Fintype.card V) (v₀ : V)
    (hcone : (Finset.univ.filter fun v : V => 0 < G.degree v).card ≤ G.degree v₀ + 1) :
    (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, by omega⟩ +
      (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨1, by omega⟩ ≤
        (G.edgeFinset.card : ℝ) + 3 := by
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hlam0_eq : hL.eigenvalues₀ ⟨0, by omega⟩ = hL.eigenvalues (e ⟨0, by omega⟩) := by
    change _ = hL.eigenvalues₀ (e.symm (e ⟨0, by omega⟩)); rw [e.symm_apply_apply]
  have hlam0_le : hL.eigenvalues₀ ⟨0, by omega⟩ ≤ (G.degree v₀ : ℝ) + 1 := by
    rw [hlam0_eq]
    have h1 := lap_eig_le_card_nonisolated G (e ⟨0, by omega⟩)
    have h2 : ((Finset.univ.filter fun v : V => 0 < G.degree v).card : ℝ) ≤ (G.degree v₀ : ℝ) + 1 := by
      exact_mod_cast hcone
    linarith
  obtain ⟨H, instH, hcard_edges, hlam1_le⟩ := lam1_le_one_add_lam0_erase_vertex G (by omega) v₀
  let _ : DecidableRel H.Adj := instH
  have hamH := anderson_morley H (by omega)
  have hedges_real : (H.edgeFinset.card : ℝ) + (G.degree v₀ : ℝ) = (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hcard_edges
  linarith

lemma star_plus_one_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV4 : 4 ≤ Fintype.card V) (v₀ : V)
    (hstar : G.edgeFinset.card ≤ G.degree v₀ + 1) :
    (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, by omega⟩ +
      (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨1, by omega⟩ ≤
        (G.edgeFinset.card : ℝ) + 3 := by
  let Gs : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ (a = v₀ ∨ b = v₀)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun a h => (G.ne_of_adj h.1) rfl⟩ }
  let _ : DecidableRel Gs.Adj := fun a b =>
    inferInstanceAs (Decidable (G.Adj a b ∧ (a = v₀ ∨ b = v₀)))
  let H : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ a ≠ v₀ ∧ b ≠ v₀
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h => (G.ne_of_adj h.1) rfl⟩ }
  let _ : DecidableRel H.Adj := fun a b =>
    inferInstanceAs (Decidable (G.Adj a b ∧ a ≠ v₀ ∧ b ≠ v₀))
  have hdeg_split : ∀ u : V, G.degree u = Gs.degree u + H.degree u := by
    intro u
    rw [← G.card_neighborFinset_eq_degree, ← Gs.card_neighborFinset_eq_degree,
      ← H.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (Gs.neighborFinset u) (H.neighborFinset u) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      have ha1 : Gs.Adj u w := (Gs.mem_neighborFinset u w).mp h1
      have ha2 : H.Adj u w := (H.mem_neighborFinset u w).mp h2
      rcases ha1.2 with heq | heq
      · exact ha2.2.1 heq
      · exact ha2.2.2 heq
    have hunion : Gs.neighborFinset u ∪ H.neighborFinset u = G.neighborFinset u := by
      ext w
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro (h1 | h2)
        · exact h1.1
        · exact h2.1
      · intro hG
        by_cases hu : u = v₀
        · exact Or.inl ⟨hG, Or.inl hu⟩
        · by_cases hw : w = v₀
          · exact Or.inl ⟨hG, Or.inr hw⟩
          · exact Or.inr ⟨hG, hu, hw⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hlap_eq : G.lapMatrix ℝ = Gs.lapMatrix ℝ + H.lapMatrix ℝ := by
    ext a b
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
    by_cases hab : a = b
    · subst hab
      simp [hdeg_split a]
    · by_cases hG : G.Adj a b
      · by_cases hv : a = v₀ ∨ b = v₀
        · have hGs : Gs.Adj a b := ⟨hG, hv⟩
          have hH : ¬ H.Adj a b := by
            intro hh; rcases hv with heq | heq
            · exact hh.2.1 heq
            · exact hh.2.2 heq
          simp [hab, hG, hGs, hH]
        · have hva : a ≠ v₀ := fun h => hv (Or.inl h)
          have hvb : b ≠ v₀ := fun h => hv (Or.inr h)
          have hGs : ¬ Gs.Adj a b := by
            intro hgs; exact hv hgs.2
          have hH : H.Adj a b := ⟨hG, hva, hvb⟩
          simp [hab, hG, hGs, hH]
      · have hGs : ¬ Gs.Adj a b := fun h => hG h.1
        have hH : ¬ H.Adj a b := fun h => hG h.1
        simp [hab, hG, hGs, hH]
  have hs2 := s2_le_of_eq (Gs.isHermitian_lapMatrix (R := ℝ)) (H.isHermitian_lapMatrix (R := ℝ))
    (G.isHermitian_lapMatrix (R := ℝ)) hlap_eq (by omega)
  have hGs_lam0 : (Gs.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, by omega⟩ ≤
      (G.degree v₀ : ℝ) + 1 := by
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have heq : (Gs.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, by omega⟩ =
        (Gs.isHermitian_lapMatrix (R := ℝ)).eigenvalues (e ⟨0, by omega⟩) := by
      change _ = (Gs.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ (e.symm (e ⟨0, by omega⟩))
      rw [e.symm_apply_apply]
    rw [heq]
    have h1 := lap_eig_le_card_nonisolated Gs (e ⟨0, by omega⟩)
    have hsub : (Finset.univ.filter fun u : V => 0 < Gs.degree u) ⊆
        Insert.insert v₀ (G.neighborFinset v₀) := by
      intro u hu
      have hpos : 0 < Gs.degree u := (Finset.mem_filter.mp hu).2
      obtain ⟨w, hadj⟩ := (Gs.degree_pos_iff_exists_adj u).mp hpos
      rcases hadj.2 with heq1 | heq2
      · rw [heq1]; exact Finset.mem_insert_self v₀ _
      · have hadj' : G.Adj v₀ u := by rw [← heq2]; exact hadj.1.symm
        exact Finset.mem_insert_of_mem ((G.mem_neighborFinset v₀ u).mpr hadj')
    have hcard_le : (Finset.univ.filter fun u : V => 0 < Gs.degree u).card ≤ G.degree v₀ + 1 := by
      calc
        _ ≤ (Insert.insert v₀ (G.neighborFinset v₀)).card := Finset.card_le_card hsub
        _ ≤ (G.neighborFinset v₀).card + 1 := by
          have := Finset.card_insert_le v₀ (G.neighborFinset v₀); omega
        _ = G.degree v₀ + 1 := by rw [G.card_neighborFinset_eq_degree]
    have hcard_real : ((Finset.univ.filter fun u : V => 0 < Gs.degree u).card : ℝ) ≤
        (G.degree v₀ : ℝ) + 1 := by exact_mod_cast hcard_le
    linarith
  have hGs_lam1 : (Gs.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨1, by omega⟩ ≤ 1 := by
    obtain ⟨Hs, instHs, hcard_Hs, hle_Hs⟩ := lam1_le_one_add_lam0_erase_vertex Gs (by omega) v₀
    let _ : DecidableRel Hs.Adj := instHs
    have hdeg_Gs_v0 : Gs.degree v₀ = G.degree v₀ := by
      have hH0 : H.degree v₀ = 0 := by
        rw [← H.card_neighborFinset_eq_degree]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
        exact ((H.mem_neighborFinset v₀ w).mp hw).2.1 rfl
      have := hdeg_split v₀; omega
    have hHs_no_adj : ∀ a b : V, ¬ Hs.Adj a b := by
      intro a b hab
      have hpos : 0 < Hs.edgeFinset.card :=
        Finset.card_pos.mpr ⟨s(a, b), Hs.mem_edgeFinset.mpr hab⟩
      have hsub_e : Gs.edgeFinset ⊆ (G.neighborFinset v₀).image (fun w => s(v₀, w)) := by
        intro edge hedge
        induction edge using Sym2.ind with
        | _ x y =>
          have hgs : Gs.Adj x y := Gs.mem_edgeFinset.mp hedge
          rcases hgs.2 with hx | hy
          · subst hx
            exact Finset.mem_image.mpr ⟨y, (G.mem_neighborFinset x y).mpr hgs.1, rfl⟩
          · subst hy
            rw [Sym2.eq_swap]
            exact Finset.mem_image.mpr ⟨x, (G.mem_neighborFinset y x).mpr hgs.1.symm, rfl⟩
      have hle_e : Gs.edgeFinset.card ≤ G.degree v₀ :=
        (Finset.card_le_card hsub_e).trans (Finset.card_image_le.trans (by rw [G.card_neighborFinset_eq_degree]))
      omega
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    have hHs0 : (Hs.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, by omega⟩ = 0 := by
      have heq : (Hs.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, by omega⟩ =
          (Hs.isHermitian_lapMatrix (R := ℝ)).eigenvalues (e ⟨0, by omega⟩) := by
        change _ = (Hs.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ (e.symm (e ⟨0, by omega⟩))
        rw [e.symm_apply_apply]
      rw [heq, ← eigvec_quadForm (Hs.isHermitian_lapMatrix (R := ℝ)) (e ⟨0, by omega⟩),
        lap_quadForm Hs]
      have hz : (∑ i : V, ∑ j : V, if Hs.Adj i j then
          (((Hs.isHermitian_lapMatrix (R := ℝ)).eigenvectorBasis (e ⟨0, by omega⟩)).ofLp i -
           ((Hs.isHermitian_lapMatrix (R := ℝ)).eigenvectorBasis (e ⟨0, by omega⟩)).ofLp j) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hHs_no_adj i j]
      rw [hz]; norm_num
    linarith
  have hH_edges : H.edgeFinset.card + G.degree v₀ = G.edgeFinset.card := by
    have h2G := G.sum_degrees_eq_twice_card_edges
    have h2Gs := Gs.sum_degrees_eq_twice_card_edges
    have h2H := H.sum_degrees_eq_twice_card_edges
    have hsum_split : ∑ u : V, G.degree u = (∑ u : V, Gs.degree u) + ∑ u : V, H.degree u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => hdeg_split u
    have hGs_v0 : Gs.degree v₀ = G.degree v₀ := by
      have hH0 : H.degree v₀ = 0 := by
        rw [← H.card_neighborFinset_eq_degree]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
        exact ((H.mem_neighborFinset v₀ w).mp hw).2.1 rfl
      have := hdeg_split v₀; omega
    have hGs_other : ∑ u ∈ Finset.univ.erase v₀, Gs.degree u = G.degree v₀ := by
      have hsub : G.neighborFinset v₀ ⊆ Finset.univ.erase v₀ := fun u hu =>
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v₀ u).mp hu).ne.symm, Finset.mem_univ u⟩
      rw [← Finset.sum_subset hsub]
      · trans ∑ _u ∈ G.neighborFinset v₀, 1
        · refine Finset.sum_congr rfl fun u hu => ?_
          have hadj : G.Adj v₀ u := (G.mem_neighborFinset v₀ u).mp hu
          have hne : u ≠ v₀ := hadj.ne.symm
          rw [← Gs.card_neighborFinset_eq_degree]
          have hnb : Gs.neighborFinset u = {v₀} := by
            ext w
            simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro h; exact h.2.resolve_left hne
            · intro hw; rw [hw]; exact ⟨hadj.symm, Or.inr rfl⟩
          rw [hnb, Finset.card_singleton]
        · simp [G.card_neighborFinset_eq_degree]
      · intro u hu hnu
        have hne : u ≠ v₀ := (Finset.mem_erase.mp hu).1
        rw [← Gs.card_neighborFinset_eq_degree]
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
        have hgs : Gs.Adj u w := (Gs.mem_neighborFinset u w).mp hw
        have hwv : w = v₀ := hgs.2.resolve_left hne
        have hadj_vu : G.Adj v₀ u := by rw [← hwv]; exact hgs.1.symm
        exact hnu ((G.mem_neighborFinset v₀ u).mpr hadj_vu)
    have hGs_tot := (Finset.add_sum_erase Finset.univ (fun u => Gs.degree u) (Finset.mem_univ v₀)).symm
    omega
  have hH_s2 : (H.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, by omega⟩ +
      (H.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨1, by omega⟩ ≤
        2 * (H.edgeFinset.card : ℝ) := by
    let j0 : Fin (Fintype.card V) := ⟨0, by omega⟩
    let j1 : Fin (Fintype.card V) := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hle_tot : ∑ j ∈ ({j0, j1} : Finset (Fin (Fintype.card V))),
        (H.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j ≤
          ∑ j : Fin (Fintype.card V), (H.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ j :=
      Finset.sum_le_univ_sum_of_nonneg fun j => lap_eigenvalues₀_nonneg H j
    rw [Finset.sum_pair hj01, OMA.R_wp_brouwer_s_conjecture_R1.brouwer_sum_eigenvalues₀_eq_twice_edges H] at hle_tot
    exact hle_tot
  have hH_le1 : H.edgeFinset.card ≤ 1 := by omega
  have hH_real : (H.edgeFinset.card : ℝ) ≤ 1 := by exact_mod_cast hH_le1
  have hedges_real : (H.edgeFinset.card : ℝ) + (G.degree v₀ : ℝ) = (G.edgeFinset.card : ℝ) := by
    exact_mod_cast hH_edges
  linarith

lemma add_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := add_nonneg ha hb
lemma nn2_nat (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ ((n : ℕ) : ℝ) * (a * b) :=
  mul_nonneg (Nat.cast_nonneg n) (mul_nonneg ha hb)
lemma nn3_nat (n : ℕ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ ((n : ℕ) : ℝ) * (a * b * c) :=
  mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (mul_nonneg ha hb) hc)

lemma cert_nv_00 (k m d1 d2 d3 : ℝ)
    (hlk5 : 0 ≤ k - 5) (hlm4 : 0 ≤ m - 4) (hl2k4m : 0 ≤ 2 * k - 4 - m)
    (hl2mk : 0 ≤ 2 * m - k) (hlk2d1 : 0 ≤ k - 2 - d1) (hlmd12 : 0 ≤ m - d1 - 2)
    (hld12 : 0 ≤ d1 - d2) (hlmd12_sum : 0 ≤ m - d1 - d2) (hld23 : 0 ≤ d2 - d3)
    (hlm3d123 : 0 ≤ m + 3 - d1 - d2 - d3) (hld31 : 0 ≤ d3 - 1)
    (hlremr : 0 ≤ (2 * m - d1 - d2 - d3) - (k - 3))
    (hqkd1 : 0 ≤ k * d1 - 2 * m)
    (hqrB : 0 ≤ (k - 3) * (d3) - (2 * m - d1 - d2 - d3))
    (hlB : 0 ≤ (m + 6 - d1 - d2 - d3) - d3) (hllo : 0 ≤ (m + 3) - 2 * (d1 + 1)) :
    0 ≤ 75817763840 * ((m + 3) ^ 2 * (k - 3) + 2 * (m - 3) ^ 2 - 2 * (k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (d3 + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * d3 + 2 * m)) := by
  have hv_one : (0 : ℝ) ≤ 1 := zero_le_one
  let v_one : ℝ := 1
  let lk5 : ℝ := k - 5
  let lm4 : ℝ := m - 4
  let l2k4m : ℝ := 2 * k - 4 - m
  let l2mk : ℝ := 2 * m - k
  let lk2d1 : ℝ := k - 2 - d1
  let lmd12 : ℝ := m - d1 - 2
  let ld12 : ℝ := d1 - d2
  let lmd12_sum : ℝ := m - d1 - d2
  let ld23 : ℝ := d2 - d3
  let lm3d123 : ℝ := m + 3 - d1 - d2 - d3
  let ld31 : ℝ := d3 - 1
  let lremr : ℝ := (2 * m - d1 - d2 - d3) - (k - 3)
  let qkd1 : ℝ := k * d1 - 2 * m
  let qrB : ℝ := (k - 3) * (d3) - (2 * m - d1 - d2 - d3)
  let lB : ℝ := (m + 6 - d1 - d2 - d3) - d3
  let llo : ℝ := (m + 3) - 2 * (d1 + 1)
  have hid : 75817763840 * ((m + 3) ^ 2 * (k - 3) + 2 * (m - 3) ^ 2 - 2 * (k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (d3 + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * d3 + 2 * m)) =
      ((25651859744 : ℕ) : ℝ) * (v_one * v_one * l2k4m) +
      ((16283450624 : ℕ) : ℝ) * (v_one * lk5 * lremr) +
      ((44502556700 : ℕ) : ℝ) * (v_one * l2k4m * l2k4m) +
      ((28222563264 : ℕ) : ℝ) * (v_one * l2k4m * lB) +
      ((36502912096 : ℕ) : ℝ) * (v_one * l2k4m * llo) +
      ((4528623232 : ℕ) : ℝ) * (v_one * l2mk * lk2d1) +
      ((6051116400 : ℕ) : ℝ) * (v_one * l2mk * lB) +
      ((29955526272 : ℕ) : ℝ) * (v_one * lmd12_sum * lremr) +
      ((2579791984 : ℕ) : ℝ) * (v_one * lB * lB) +
      ((3525527264 : ℕ) : ℝ) * (v_one * lB * llo) +
      ((346758440 : ℕ) : ℝ) * (lk5 * l2k4m * lmd12_sum) +
      ((11954162816 : ℕ) : ℝ) * (lk5 * ld12 * llo) +
      ((7870399488 : ℕ) : ℝ) * (lk5 * ld23 * lB) +
      ((7747288129 : ℕ) : ℝ) * (lm4 * lm4 * lB) +
      ((43314237925 : ℕ) : ℝ) * (lm4 * l2k4m * lmd12_sum) +
      ((5361225254 : ℕ) : ℝ) * (lm4 * l2mk * lmd12_sum) +
      ((6785234456 : ℕ) : ℝ) * (lm4 * lmd12_sum * ld23) +
      ((16686805520 : ℕ) : ℝ) * (lm4 * ld23 * ld31) +
      ((1965343968 : ℕ) : ℝ) * (lm4 * ld23 * llo) +
      ((32271272978 : ℕ) : ℝ) * (l2k4m * l2k4m * ld31) +
      ((4476412892 : ℕ) : ℝ) * (l2k4m * l2mk * lB) +
      ((655114656 : ℕ) : ℝ) * (l2k4m * lmd12 * ld12) +
      ((42575734016 : ℕ) : ℝ) * (l2k4m * ld12 * llo) +
      ((96294022888 : ℕ) : ℝ) * (l2k4m * lmd12_sum * ld23) +
      ((1242642800 : ℕ) : ℝ) * (l2k4m * ld23 * lm3d123) +
      ((3954991712 : ℕ) : ℝ) * (l2k4m * lB * lB) +
      ((7983986584 : ℕ) : ℝ) * (l2mk * l2mk * lm3d123) +
      ((275322320 : ℕ) : ℝ) * (l2mk * l2mk * lB) +
      ((735424872 : ℕ) : ℝ) * (l2mk * ld12 * lmd12_sum) +
      ((1310229312 : ℕ) : ℝ) * (l2mk * ld12 * ld23) +
      ((21287867008 : ℕ) : ℝ) * (l2mk * ld12 * llo) +
      ((24214654016 : ℕ) : ℝ) * (l2mk * lmd12_sum * ld23) +
      ((20938479072 : ℕ) : ℝ) * (l2mk * ld23 * lm3d123) +
      ((9477220480 : ℕ) : ℝ) * (l2mk * ld23 * ld31) +
      ((2329717768 : ℕ) : ℝ) * (l2mk * lB * lB) +
      ((27822816 : ℕ) : ℝ) * (l2mk * lB * llo) +
      ((3905422080 : ℕ) : ℝ) * (lk2d1 * ld31 * ld31) +
      ((1952711040 : ℕ) : ℝ) * (ld12 * lmd12_sum * ld31) +
      ((1952711040 : ℕ) : ℝ) * (lmd12_sum * ld31 * lremr) +
      ((3905422080 : ℕ) : ℝ) * (ld23 * ld31 * lremr) +
      ((1952711040 : ℕ) : ℝ) * (ld31 * ld31 * lB) +
      ((4949815584 : ℕ) : ℝ) * (qkd1 * lmd12_sum) +
      ((13179415424 : ℕ) : ℝ) * (qrB * lk2d1) +
      ((18448366384 : ℕ) : ℝ) * (qrB * lB) := by
    dsimp [v_one, lk5, lm4, l2k4m, l2mk, lk2d1, lmd12, ld12, lmd12_sum, ld23,
      lm3d123, ld31, lremr, qkd1, qrB, lB, llo]
    ring
  rw [hid]
  exact add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (nn3_nat 25651859744 hv_one hv_one hl2k4m) (nn3_nat 16283450624 hv_one hlk5 hlremr)) (nn3_nat 44502556700 hv_one hl2k4m hl2k4m)) (nn3_nat 28222563264 hv_one hl2k4m hlB)) (nn3_nat 36502912096 hv_one hl2k4m hllo)) (nn3_nat 4528623232 hv_one hl2mk hlk2d1)) (nn3_nat 6051116400 hv_one hl2mk hlB)) (nn3_nat 29955526272 hv_one hlmd12_sum hlremr)) (nn3_nat 2579791984 hv_one hlB hlB)) (nn3_nat 3525527264 hv_one hlB hllo)) (nn3_nat 346758440 hlk5 hl2k4m hlmd12_sum)) (nn3_nat 11954162816 hlk5 hld12 hllo)) (nn3_nat 7870399488 hlk5 hld23 hlB)) (nn3_nat 7747288129 hlm4 hlm4 hlB)) (nn3_nat 43314237925 hlm4 hl2k4m hlmd12_sum)) (nn3_nat 5361225254 hlm4 hl2mk hlmd12_sum)) (nn3_nat 6785234456 hlm4 hlmd12_sum hld23)) (nn3_nat 16686805520 hlm4 hld23 hld31)) (nn3_nat 1965343968 hlm4 hld23 hllo)) (nn3_nat 32271272978 hl2k4m hl2k4m hld31)) (nn3_nat 4476412892 hl2k4m hl2mk hlB)) (nn3_nat 655114656 hl2k4m hlmd12 hld12)) (nn3_nat 42575734016 hl2k4m hld12 hllo)) (nn3_nat 96294022888 hl2k4m hlmd12_sum hld23)) (nn3_nat 1242642800 hl2k4m hld23 hlm3d123)) (nn3_nat 3954991712 hl2k4m hlB hlB)) (nn3_nat 7983986584 hl2mk hl2mk hlm3d123)) (nn3_nat 275322320 hl2mk hl2mk hlB)) (nn3_nat 735424872 hl2mk hld12 hlmd12_sum)) (nn3_nat 1310229312 hl2mk hld12 hld23)) (nn3_nat 21287867008 hl2mk hld12 hllo)) (nn3_nat 24214654016 hl2mk hlmd12_sum hld23)) (nn3_nat 20938479072 hl2mk hld23 hlm3d123)) (nn3_nat 9477220480 hl2mk hld23 hld31)) (nn3_nat 2329717768 hl2mk hlB hlB)) (nn3_nat 27822816 hl2mk hlB hllo)) (nn3_nat 3905422080 hlk2d1 hld31 hld31)) (nn3_nat 1952711040 hld12 hlmd12_sum hld31)) (nn3_nat 1952711040 hlmd12_sum hld31 hlremr)) (nn3_nat 3905422080 hld23 hld31 hlremr)) (nn3_nat 1952711040 hld31 hld31 hlB)) (nn2_nat 4949815584 hqkd1 hlmd12_sum)) (nn2_nat 13179415424 hqrB hlk2d1)) (nn2_nat 18448366384 hqrB hlB)
lemma cert_nv_01 (k m d1 d2 d3 : ℝ)
    (hlk5 : 0 ≤ k - 5) (hlm4 : 0 ≤ m - 4) (hl2k4m : 0 ≤ 2 * k - 4 - m)
    (hl2mk : 0 ≤ 2 * m - k) (hlk2d1 : 0 ≤ k - 2 - d1) (_hlmd12 : 0 ≤ m - d1 - 2)
    (hld12 : 0 ≤ d1 - d2) (hlmd12_sum : 0 ≤ m - d1 - d2) (hld23 : 0 ≤ d2 - d3)
    (hlm3d123 : 0 ≤ m + 3 - d1 - d2 - d3) (hld31 : 0 ≤ d3 - 1)
    (hlremr : 0 ≤ (2 * m - d1 - d2 - d3) - (k - 3))
    (hqkd1 : 0 ≤ k * d1 - 2 * m)
    (hqrB : 0 ≤ (k - 3) * (m + 6 - d1 - d2 - d3) - (2 * m - d1 - d2 - d3))
    (hlB : 0 ≤ d3 - (m + 6 - d1 - d2 - d3)) (hllo : 0 ≤ (m + 3) - 2 * (d1 + 1)) :
    0 ≤ 4475511744 * ((m + 3) ^ 2 * (k - 3) + 2 * (m - 3) ^ 2 - 2 * (k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + ((m + 6 - d1 - d2 - d3) + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * (m + 6 - d1 - d2 - d3) + 2 * m)) := by
  have hv_one : (0 : ℝ) ≤ 1 := zero_le_one
  let v_one : ℝ := 1
  let lk5 : ℝ := k - 5
  let lm4 : ℝ := m - 4
  let l2k4m : ℝ := 2 * k - 4 - m
  let l2mk : ℝ := 2 * m - k
  let lk2d1 : ℝ := k - 2 - d1
  let lmd12 : ℝ := m - d1 - 2
  let ld12 : ℝ := d1 - d2
  let lmd12_sum : ℝ := m - d1 - d2
  let ld23 : ℝ := d2 - d3
  let lm3d123 : ℝ := m + 3 - d1 - d2 - d3
  let ld31 : ℝ := d3 - 1
  let lremr : ℝ := (2 * m - d1 - d2 - d3) - (k - 3)
  let qkd1 : ℝ := k * d1 - 2 * m
  let qrB : ℝ := (k - 3) * (m + 6 - d1 - d2 - d3) - (2 * m - d1 - d2 - d3)
  let lB : ℝ := d3 - (m + 6 - d1 - d2 - d3)
  let llo : ℝ := (m + 3) - 2 * (d1 + 1)
  have hid : 4475511744 * ((m + 3) ^ 2 * (k - 3) + 2 * (m - 3) ^ 2 - 2 * (k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + ((m + 6 - d1 - d2 - d3) + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * (m + 6 - d1 - d2 - d3) + 2 * m)) =
      ((3025171904 : ℕ) : ℝ) * (v_one * v_one * l2k4m) +
      ((170177024 : ℕ) : ℝ) * (v_one * lk5 * lB) +
      ((4416358982 : ℕ) : ℝ) * (v_one * l2k4m * l2k4m) +
      ((2006754816 : ℕ) : ℝ) * (v_one * l2k4m * llo) +
      ((3193512192 : ℕ) : ℝ) * (v_one * lmd12_sum * lremr) +
      ((47313472 : ℕ) : ℝ) * (lk5 * lk5 * llo) +
      ((1922004928 : ℕ) : ℝ) * (lk5 * l2k4m * lmd12_sum) +
      ((881128872 : ℕ) : ℝ) * (lk5 * l2k4m * lB) +
      ((69088804 : ℕ) : ℝ) * (lk5 * l2mk * lmd12_sum) +
      ((273653856 : ℕ) : ℝ) * (lk5 * lmd12_sum * ld31) +
      ((707317760 : ℕ) : ℝ) * (lk5 * lm3d123 * lB) +
      ((130165568 : ℕ) : ℝ) * (lk5 * lremr * llo) +
      ((154892736 : ℕ) : ℝ) * (lk5 * lB * llo) +
      ((251763525 : ℕ) : ℝ) * (lm4 * lm4 * lm3d123) +
      ((245213385 : ℕ) : ℝ) * (lm4 * l2k4m * lmd12_sum) +
      ((630516216 : ℕ) : ℝ) * (lm4 * ld12 * llo) +
      ((351157984 : ℕ) : ℝ) * (lm4 * ld23 * lm3d123) +
      ((1263922624 : ℕ) : ℝ) * (lm4 * ld23 * ld31) +
      ((142154496 : ℕ) : ℝ) * (lm4 * ld23 * llo) +
      ((70127776 : ℕ) : ℝ) * (lm4 * lm3d123 * lB) +
      ((754746301 : ℕ) : ℝ) * (l2k4m * l2k4m * ld31) +
      ((1595984868 : ℕ) : ℝ) * (l2k4m * l2mk * lm3d123) +
      ((202749504 : ℕ) : ℝ) * (l2k4m * ld12 * lmd12_sum) +
      ((2797194840 : ℕ) : ℝ) * (l2k4m * ld12 * llo) +
      ((5894075648 : ℕ) : ℝ) * (l2k4m * lmd12_sum * ld23) +
      ((328787760 : ℕ) : ℝ) * (l2k4m * lmd12_sum * lB) +
      ((5302610320 : ℕ) : ℝ) * (l2k4m * lremr * lB) +
      ((662364700 : ℕ) : ℝ) * (l2mk * l2mk * lm3d123) +
      ((82852096 : ℕ) : ℝ) * (l2mk * lk2d1 * ld12) +
      ((232259866 : ℕ) : ℝ) * (l2mk * ld12 * lmd12_sum) +
      ((153929344 : ℕ) : ℝ) * (l2mk * ld12 * ld23) +
      ((299449044 : ℕ) : ℝ) * (l2mk * ld12 * lB) +
      ((1000487216 : ℕ) : ℝ) * (l2mk * ld12 * llo) +
      ((2197549532 : ℕ) : ℝ) * (l2mk * lmd12_sum * ld23) +
      ((900142442 : ℕ) : ℝ) * (l2mk * lmd12_sum * lB) +
      ((565353152 : ℕ) : ℝ) * (l2mk * ld23 * ld31) +
      ((2131908736 : ℕ) : ℝ) * (l2mk * lremr * lB) +
      ((10571152 : ℕ) : ℝ) * (ld12 * lmd12_sum * ld31) +
      ((10785792 : ℕ) : ℝ) * (lmd12_sum * ld23 * ld31) +
      ((42284608 : ℕ) : ℝ) * (lmd12_sum * ld31 * lremr) +
      ((20713024 : ℕ) : ℝ) * (ld23 * ld31 * lremr) +
      ((10356512 : ℕ) : ℝ) * (ld23 * ld31 * lB) +
      ((63426912 : ℕ) : ℝ) * (ld31 * lremr * lB) +
      ((31713456 : ℕ) : ℝ) * (ld31 * lB * lB) +
      ((414394288 : ℕ) : ℝ) * (qkd1 * lm3d123) +
      ((1077505408 : ℕ) : ℝ) * (qrB * lk2d1) := by
    dsimp [v_one, lk5, lm4, l2k4m, l2mk, lk2d1, lmd12, ld12, lmd12_sum, ld23,
      lm3d123, ld31, lremr, qkd1, qrB, lB, llo]
    ring
  rw [hid]
  exact add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (nn3_nat 3025171904 hv_one hv_one hl2k4m) (nn3_nat 170177024 hv_one hlk5 hlB)) (nn3_nat 4416358982 hv_one hl2k4m hl2k4m)) (nn3_nat 2006754816 hv_one hl2k4m hllo)) (nn3_nat 3193512192 hv_one hlmd12_sum hlremr)) (nn3_nat 47313472 hlk5 hlk5 hllo)) (nn3_nat 1922004928 hlk5 hl2k4m hlmd12_sum)) (nn3_nat 881128872 hlk5 hl2k4m hlB)) (nn3_nat 69088804 hlk5 hl2mk hlmd12_sum)) (nn3_nat 273653856 hlk5 hlmd12_sum hld31)) (nn3_nat 707317760 hlk5 hlm3d123 hlB)) (nn3_nat 130165568 hlk5 hlremr hllo)) (nn3_nat 154892736 hlk5 hlB hllo)) (nn3_nat 251763525 hlm4 hlm4 hlm3d123)) (nn3_nat 245213385 hlm4 hl2k4m hlmd12_sum)) (nn3_nat 630516216 hlm4 hld12 hllo)) (nn3_nat 351157984 hlm4 hld23 hlm3d123)) (nn3_nat 1263922624 hlm4 hld23 hld31)) (nn3_nat 142154496 hlm4 hld23 hllo)) (nn3_nat 70127776 hlm4 hlm3d123 hlB)) (nn3_nat 754746301 hl2k4m hl2k4m hld31)) (nn3_nat 1595984868 hl2k4m hl2mk hlm3d123)) (nn3_nat 202749504 hl2k4m hld12 hlmd12_sum)) (nn3_nat 2797194840 hl2k4m hld12 hllo)) (nn3_nat 5894075648 hl2k4m hlmd12_sum hld23)) (nn3_nat 328787760 hl2k4m hlmd12_sum hlB)) (nn3_nat 5302610320 hl2k4m hlremr hlB)) (nn3_nat 662364700 hl2mk hl2mk hlm3d123)) (nn3_nat 82852096 hl2mk hlk2d1 hld12)) (nn3_nat 232259866 hl2mk hld12 hlmd12_sum)) (nn3_nat 153929344 hl2mk hld12 hld23)) (nn3_nat 299449044 hl2mk hld12 hlB)) (nn3_nat 1000487216 hl2mk hld12 hllo)) (nn3_nat 2197549532 hl2mk hlmd12_sum hld23)) (nn3_nat 900142442 hl2mk hlmd12_sum hlB)) (nn3_nat 565353152 hl2mk hld23 hld31)) (nn3_nat 2131908736 hl2mk hlremr hlB)) (nn3_nat 10571152 hld12 hlmd12_sum hld31)) (nn3_nat 10785792 hlmd12_sum hld23 hld31)) (nn3_nat 42284608 hlmd12_sum hld31 hlremr)) (nn3_nat 20713024 hld23 hld31 hlremr)) (nn3_nat 10356512 hld23 hld31 hlB)) (nn3_nat 63426912 hld31 hlremr hlB)) (nn3_nat 31713456 hld31 hlB hlB)) (nn2_nat 414394288 hqkd1 hlm3d123)) (nn2_nat 1077505408 hqrB hlk2d1)
lemma cert_nv_10 (k m d1 d2 d3 : ℝ)
    (hlk5 : 0 ≤ k - 5) (hlm4 : 0 ≤ m - 4) (hl2k4m : 0 ≤ 2 * k - 4 - m)
    (hl2mk : 0 ≤ 2 * m - k) (hlk2d1 : 0 ≤ k - 2 - d1) (hlmd12 : 0 ≤ m - d1 - 2)
    (hld12 : 0 ≤ d1 - d2) (hlmd12_sum : 0 ≤ m - d1 - d2) (hld23 : 0 ≤ d2 - d3)
    (hlm3d123 : 0 ≤ m + 3 - d1 - d2 - d3) (hld31 : 0 ≤ d3 - 1)
    (hlremr : 0 ≤ (2 * m - d1 - d2 - d3) - (k - 3))
    (_hqkd1 : 0 ≤ k * d1 - 2 * m)
    (hqrB : 0 ≤ (k - 3) * (d3) - (2 * m - d1 - d2 - d3))
    (hlB : 0 ≤ (m + 6 - d1 - d2 - d3) - d3) (hllo : 0 ≤ 2 * (d1 + 1) - (m + 3)) :
    0 ≤ 2606079000 * (((d1 + 1) ^ 2 + (m + 2 - d1) ^ 2) * (k - 3) + (m - 3) ^ 2 - (k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (d3 + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * d3 + 2 * m)) := by
  let v_one : ℝ := 1
  let lk5 : ℝ := k - 5
  let lm4 : ℝ := m - 4
  let l2k4m : ℝ := 2 * k - 4 - m
  let l2mk : ℝ := 2 * m - k
  let lk2d1 : ℝ := k - 2 - d1
  let lmd12 : ℝ := m - d1 - 2
  let ld12 : ℝ := d1 - d2
  let lmd12_sum : ℝ := m - d1 - d2
  let ld23 : ℝ := d2 - d3
  let lm3d123 : ℝ := m + 3 - d1 - d2 - d3
  let ld31 : ℝ := d3 - 1
  let lremr : ℝ := (2 * m - d1 - d2 - d3) - (k - 3)
  let qkd1 : ℝ := k * d1 - 2 * m
  let qrB : ℝ := (k - 3) * (d3) - (2 * m - d1 - d2 - d3)
  let lB : ℝ := (m + 6 - d1 - d2 - d3) - d3
  let llo : ℝ := 2 * (d1 + 1) - (m + 3)
  have hid : 2606079000 * (((d1 + 1) ^ 2 + (m + 2 - d1) ^ 2) * (k - 3) + (m - 3) ^ 2 - (k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (d3 + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * d3 + 2 * m)) =
      ((288084460 : ℕ) : ℝ) * (lk5 * lmd12 * lB) +
      ((267840540 : ℕ) : ℝ) * (lk5 * ld23 * lB) +
      ((395255175 : ℕ) : ℝ) * (lm4 * lmd12_sum * ld23) +
      ((72386125 : ℕ) : ℝ) * (lm4 * lremr * lB) +
      ((836906700 : ℕ) : ℝ) * (l2k4m * lk2d1 * ld31) +
      ((106387225 : ℕ) : ℝ) * (l2k4m * lk2d1 * lB) +
      ((878462550 : ℕ) : ℝ) * (l2k4m * lmd12 * lmd12_sum) +
      ((17477519 : ℕ) : ℝ) * (l2k4m * lmd12 * lB) +
      ((1646796025 : ℕ) : ℝ) * (l2k4m * lmd12_sum * ld23) +
      ((60621750 : ℕ) : ℝ) * (l2k4m * lmd12_sum * lremr) +
      ((229195506 : ℕ) : ℝ) * (l2k4m * ld23 * lB) +
      ((744483733 : ℕ) : ℝ) * (l2k4m * ld31 * lB) +
      ((255996041 : ℕ) : ℝ) * (l2k4m * lB * lB) +
      ((145734750 : ℕ) : ℝ) * (l2mk * lk2d1 * lmd12_sum) +
      ((231006300 : ℕ) : ℝ) * (l2mk * lk2d1 * ld31) +
      ((159026700 : ℕ) : ℝ) * (l2mk * lmd12 * lmd12_sum) +
      ((257366926 : ℕ) : ℝ) * (l2mk * lmd12 * lB) +
      ((495735726 : ℕ) : ℝ) * (l2mk * lmd12_sum * ld23) +
      ((253171948 : ℕ) : ℝ) * (l2mk * ld23 * lm3d123) +
      ((206272542 : ℕ) : ℝ) * (l2mk * ld31 * lB) +
      ((34001100 : ℕ) : ℝ) * (l2mk * lremr * lB) +
      ((183899254 : ℕ) : ℝ) * (l2mk * lB * lB) +
      ((20202700 : ℕ) : ℝ) * (lk2d1 * lk2d1 * lB) +
      ((249501700 : ℕ) : ℝ) * (lk2d1 * lB * lB) +
      ((107898700 : ℕ) : ℝ) * (lmd12 * lmd12_sum * ld23) +
      ((61521600 : ℕ) : ℝ) * (lmd12 * lmd12_sum * llo) +
      ((71943900 : ℕ) : ℝ) * (lmd12 * ld31 * ld31) +
      ((1000089300 : ℕ) : ℝ) * (lmd12 * ld31 * lremr) +
      ((10101350 : ℕ) : ℝ) * (ld12 * ld23 * lB) +
      ((15144500 : ℕ) : ℝ) * (lmd12_sum * ld23 * ld23) +
      ((11585700 : ℕ) : ℝ) * (lmd12_sum * ld31 * llo) +
      ((85113000 : ℕ) : ℝ) * (lmd12_sum * lremr * llo) +
      ((143887800 : ℕ) : ℝ) * (ld23 * ld31 * lremr) +
      ((28607950 : ℕ) : ℝ) * (ld23 * lB * lB) +
      ((159062400 : ℕ) : ℝ) * (ld31 * lremr * lremr) +
      ((23564800 : ℕ) : ℝ) * (lB * lB * lB) +
      ((1538166000 : ℕ) : ℝ) * (qrB * lk2d1) +
      ((35122500 : ℕ) : ℝ) * (qrB * lm3d123) +
      ((651583660 : ℕ) : ℝ) * (qrB * lB) := by
    dsimp [v_one, lk5, lm4, l2k4m, l2mk, lk2d1, lmd12, ld12, lmd12_sum, ld23,
      lm3d123, ld31, lremr, qkd1, qrB, lB, llo]
    ring
  rw [hid]
  exact add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (nn3_nat 288084460 hlk5 hlmd12 hlB) (nn3_nat 267840540 hlk5 hld23 hlB)) (nn3_nat 395255175 hlm4 hlmd12_sum hld23)) (nn3_nat 72386125 hlm4 hlremr hlB)) (nn3_nat 836906700 hl2k4m hlk2d1 hld31)) (nn3_nat 106387225 hl2k4m hlk2d1 hlB)) (nn3_nat 878462550 hl2k4m hlmd12 hlmd12_sum)) (nn3_nat 17477519 hl2k4m hlmd12 hlB)) (nn3_nat 1646796025 hl2k4m hlmd12_sum hld23)) (nn3_nat 60621750 hl2k4m hlmd12_sum hlremr)) (nn3_nat 229195506 hl2k4m hld23 hlB)) (nn3_nat 744483733 hl2k4m hld31 hlB)) (nn3_nat 255996041 hl2k4m hlB hlB)) (nn3_nat 145734750 hl2mk hlk2d1 hlmd12_sum)) (nn3_nat 231006300 hl2mk hlk2d1 hld31)) (nn3_nat 159026700 hl2mk hlmd12 hlmd12_sum)) (nn3_nat 257366926 hl2mk hlmd12 hlB)) (nn3_nat 495735726 hl2mk hlmd12_sum hld23)) (nn3_nat 253171948 hl2mk hld23 hlm3d123)) (nn3_nat 206272542 hl2mk hld31 hlB)) (nn3_nat 34001100 hl2mk hlremr hlB)) (nn3_nat 183899254 hl2mk hlB hlB)) (nn3_nat 20202700 hlk2d1 hlk2d1 hlB)) (nn3_nat 249501700 hlk2d1 hlB hlB)) (nn3_nat 107898700 hlmd12 hlmd12_sum hld23)) (nn3_nat 61521600 hlmd12 hlmd12_sum hllo)) (nn3_nat 71943900 hlmd12 hld31 hld31)) (nn3_nat 1000089300 hlmd12 hld31 hlremr)) (nn3_nat 10101350 hld12 hld23 hlB)) (nn3_nat 15144500 hlmd12_sum hld23 hld23)) (nn3_nat 11585700 hlmd12_sum hld31 hllo)) (nn3_nat 85113000 hlmd12_sum hlremr hllo)) (nn3_nat 143887800 hld23 hld31 hlremr)) (nn3_nat 28607950 hld23 hlB hlB)) (nn3_nat 159062400 hld31 hlremr hlremr)) (nn3_nat 23564800 hlB hlB hlB)) (nn2_nat 1538166000 hqrB hlk2d1)) (nn2_nat 35122500 hqrB hlm3d123)) (nn2_nat 651583660 hqrB hlB)
lemma cert_nv_11 (k m d1 d2 d3 : ℝ)
    (hlk5 : 0 ≤ k - 5) (hlm4 : 0 ≤ m - 4) (hl2k4m : 0 ≤ 2 * k - 4 - m)
    (hl2mk : 0 ≤ 2 * m - k) (hlk2d1 : 0 ≤ k - 2 - d1) (hlmd12 : 0 ≤ m - d1 - 2)
    (hld12 : 0 ≤ d1 - d2) (hlmd12_sum : 0 ≤ m - d1 - d2) (hld23 : 0 ≤ d2 - d3)
    (hlm3d123 : 0 ≤ m + 3 - d1 - d2 - d3) (hld31 : 0 ≤ d3 - 1)
    (hlremr : 0 ≤ (2 * m - d1 - d2 - d3) - (k - 3))
    (_hqkd1 : 0 ≤ k * d1 - 2 * m)
    (hqrB : 0 ≤ (k - 3) * (m + 6 - d1 - d2 - d3) - (2 * m - d1 - d2 - d3))
    (hlB : 0 ≤ d3 - (m + 6 - d1 - d2 - d3)) (hllo : 0 ≤ 2 * (d1 + 1) - (m + 3)) :
    0 ≤ 1565956 * (((d1 + 1) ^ 2 + (m + 2 - d1) ^ 2) * (k - 3) + (m - 3) ^ 2 - (k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + ((m + 6 - d1 - d2 - d3) + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * (m + 6 - d1 - d2 - d3) + 2 * m)) := by
  have hv_one : (0 : ℝ) ≤ 1 := zero_le_one
  let v_one : ℝ := 1
  let lk5 : ℝ := k - 5
  let lm4 : ℝ := m - 4
  let l2k4m : ℝ := 2 * k - 4 - m
  let l2mk : ℝ := 2 * m - k
  let lk2d1 : ℝ := k - 2 - d1
  let lmd12 : ℝ := m - d1 - 2
  let ld12 : ℝ := d1 - d2
  let lmd12_sum : ℝ := m - d1 - d2
  let ld23 : ℝ := d2 - d3
  let lm3d123 : ℝ := m + 3 - d1 - d2 - d3
  let ld31 : ℝ := d3 - 1
  let lremr : ℝ := (2 * m - d1 - d2 - d3) - (k - 3)
  let qkd1 : ℝ := k * d1 - 2 * m
  let qrB : ℝ := (k - 3) * (m + 6 - d1 - d2 - d3) - (2 * m - d1 - d2 - d3)
  let lB : ℝ := d3 - (m + 6 - d1 - d2 - d3)
  let llo : ℝ := 2 * (d1 + 1) - (m + 3)
  have hid : 1565956 * (((d1 + 1) ^ 2 + (m + 2 - d1) ^ 2) * (k - 3) + (m - 3) ^ 2 - (k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + ((m + 6 - d1 - d2 - d3) + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * (m + 6 - d1 - d2 - d3) + 2 * m)) =
      ((606340 : ℕ) : ℝ) * (v_one * lmd12 * lremr) +
      ((33704 : ℕ) : ℝ) * (lk5 * lmd12_sum * lB) +
      ((153097 : ℕ) : ℝ) * (lm4 * lmd12_sum * ld23) +
      ((115234 : ℕ) : ℝ) * (lm4 * ld23 * lm3d123) +
      ((146797 : ℕ) : ℝ) * (lm4 * lm3d123 * lB) +
      ((42168 : ℕ) : ℝ) * (l2k4m * lk2d1 * lm3d123) +
      ((612780 : ℕ) : ℝ) * (l2k4m * lmd12_sum * lmd12_sum) +
      ((1509396 : ℕ) : ℝ) * (l2k4m * lmd12_sum * ld23) +
      ((1692260 : ℕ) : ℝ) * (l2k4m * lmd12_sum * lB) +
      ((687449 : ℕ) : ℝ) * (l2k4m * ld23 * lB) +
      ((586068 : ℕ) : ℝ) * (l2k4m * lm3d123 * ld31) +
      ((13517 : ℕ) : ℝ) * (l2k4m * lm3d123 * lB) +
      ((84336 : ℕ) : ℝ) * (l2mk * lk2d1 * lm3d123) +
      ((242851 : ℕ) : ℝ) * (l2mk * lmd12_sum * lmd12_sum) +
      ((556458 : ℕ) : ℝ) * (l2mk * lmd12_sum * ld23) +
      ((549309 : ℕ) : ℝ) * (l2mk * lmd12_sum * lB) +
      ((225512 : ℕ) : ℝ) * (l2mk * ld23 * lB) +
      ((124544 : ℕ) : ℝ) * (l2mk * lm3d123 * ld31) +
      ((94276 : ℕ) : ℝ) * (l2mk * lm3d123 * lB) +
      ((18228 : ℕ) : ℝ) * (lmd12 * lm3d123 * llo) +
      ((319872 : ℕ) : ℝ) * (lmd12 * ld31 * lremr) +
      ((32424 : ℕ) : ℝ) * (ld12 * lm3d123 * lB) +
      ((1008 : ℕ) : ℝ) * (lmd12_sum * lmd12_sum * llo) +
      ((36456 : ℕ) : ℝ) * (ld23 * ld23 * lm3d123) +
      ((159936 : ℕ) : ℝ) * (ld23 * ld31 * lremr) +
      ((2016 : ℕ) : ℝ) * (ld23 * ld31 * lB) +
      ((71736 : ℕ) : ℝ) * (lm3d123 * ld31 * ld31) +
      ((126504 : ℕ) : ℝ) * (lm3d123 * lremr * llo) +
      ((131544 : ℕ) : ℝ) * (lm3d123 * lB * llo) +
      ((79968 : ℕ) : ℝ) * (ld31 * ld31 * lremr) +
      ((4032 : ℕ) : ℝ) * (lB * lB * lB) +
      ((1565956 : ℕ) : ℝ) * (qrB * lk2d1) := by
    dsimp [v_one, lk5, lm4, l2k4m, l2mk, lk2d1, lmd12, ld12, lmd12_sum, ld23,
      lm3d123, ld31, lremr, qkd1, qrB, lB, llo]
    ring
  rw [hid]
  exact add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (add_nn (nn3_nat 606340 hv_one hlmd12 hlremr) (nn3_nat 33704 hlk5 hlmd12_sum hlB)) (nn3_nat 153097 hlm4 hlmd12_sum hld23)) (nn3_nat 115234 hlm4 hld23 hlm3d123)) (nn3_nat 146797 hlm4 hlm3d123 hlB)) (nn3_nat 42168 hl2k4m hlk2d1 hlm3d123)) (nn3_nat 612780 hl2k4m hlmd12_sum hlmd12_sum)) (nn3_nat 1509396 hl2k4m hlmd12_sum hld23)) (nn3_nat 1692260 hl2k4m hlmd12_sum hlB)) (nn3_nat 687449 hl2k4m hld23 hlB)) (nn3_nat 586068 hl2k4m hlm3d123 hld31)) (nn3_nat 13517 hl2k4m hlm3d123 hlB)) (nn3_nat 84336 hl2mk hlk2d1 hlm3d123)) (nn3_nat 242851 hl2mk hlmd12_sum hlmd12_sum)) (nn3_nat 556458 hl2mk hlmd12_sum hld23)) (nn3_nat 549309 hl2mk hlmd12_sum hlB)) (nn3_nat 225512 hl2mk hld23 hlB)) (nn3_nat 124544 hl2mk hlm3d123 hld31)) (nn3_nat 94276 hl2mk hlm3d123 hlB)) (nn3_nat 18228 hlmd12 hlm3d123 hllo)) (nn3_nat 319872 hlmd12 hld31 hlremr)) (nn3_nat 32424 hld12 hlm3d123 hlB)) (nn3_nat 1008 hlmd12_sum hlmd12_sum hllo)) (nn3_nat 36456 hld23 hld23 hlm3d123)) (nn3_nat 159936 hld23 hld31 hlremr)) (nn3_nat 2016 hld23 hld31 hlB)) (nn3_nat 71736 hlm3d123 hld31 hld31)) (nn3_nat 126504 hlm3d123 hlremr hllo)) (nn3_nat 131544 hlm3d123 hlB hllo)) (nn3_nat 79968 hld31 hld31 hlremr)) (nn3_nat 4032 hlB hlB hlB)) (nn2_nat 1565956 hqrB hlk2d1)

lemma non_vc2_real_contradiction (k m d1 d2 d3 B lam0 lam1 : ℝ)
    (hk5 : 5 ≤ k) (hm4 : 4 ≤ m) (h2k4m : m ≤ 2 * k - 4) (h2mk : k ≤ 2 * m)
    (hk2d1 : d1 ≤ k - 2) (hmd12 : d1 + 2 ≤ m) (hd12 : d2 ≤ d1) (hmd12_sum : d1 + d2 ≤ m)
    (hd23 : d3 ≤ d2) (hm3d123 : d1 + d2 + d3 ≤ m + 3) (hd31 : 1 ≤ d3)
    (hremr : k - 3 ≤ 2 * m - d1 - d2 - d3) (hqkd1 : 2 * m ≤ k * d1)
    (hB_eq : B = min d3 (m + 6 - d1 - d2 - d3))
    (hqrB : 2 * m - d1 - d2 - d3 ≤ (k - 3) * B)
    (_h01 : lam1 ≤ lam0) (hlam0_lo : d1 + 1 ≤ lam0)
    (hcs : (2 * m - lam0 - lam1) ^ 2 ≤
      (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (B + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * B +
        2 * m - lam0 ^ 2 - lam1 ^ 2) * (k - 3)) :
    lam0 + lam1 ≤ m + 3 := by
  by_contra hnot
  have hgt : m + 3 < lam0 + lam1 := lt_of_not_ge hnot
  let r := k - 3
  let rem := 2 * m - d1 - d2 - d3
  let ub := d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (B + 1) * rem - r * B + 2 * m
  let S := lam0 + lam1
  let S0 := m + 3
  have hr_pos : 0 < r := by dsimp [r]; linarith only [hk5]
  have hcs' : (lam0 ^ 2 + lam1 ^ 2) * r + (2 * m - S) ^ 2 ≤ r * ub := by
    dsimp [r, ub, rem, S] at hcs ⊢
    have h1 : (2 * m - (lam0 + lam1)) ^ 2 + (lam0 ^ 2 + lam1 ^ 2) * (k - 3) ≤
        (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (B + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * B + 2 * m) * (k - 3) := by
      have hexp : (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (B + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * B +
          2 * m - lam0 ^ 2 - lam1 ^ 2) * (k - 3) =
        (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (B + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * B + 2 * m) * (k - 3) -
          (lam0 ^ 2 + lam1 ^ 2) * (k - 3) := by ring
      have hl : (2 * m - lam0 - lam1) ^ 2 = (2 * m - (lam0 + lam1)) ^ 2 := by ring
      rw [hexp, hl] at hcs
      linarith only [hcs]
    have hcomm : (k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (B + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * B + 2 * m) =
        (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (B + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * B + 2 * m) * (k - 3) := by ring
    linarith only [h1, hcomm]
  have hsq_half : S ^ 2 ≤ 2 * (lam0 ^ 2 + lam1 ^ 2) := by
    have hid : 2 * (lam0 ^ 2 + lam1 ^ 2) - S ^ 2 = (lam0 - lam1) ^ 2 := by dsimp [S]; ring
    have hnn := sq_nonneg (lam0 - lam1)
    linarith only [hid, hnn]
  rcases le_total (2 * (d1 + 1)) S0 with hlo0 | hlo1
  · let dlt : ℝ := S - S0
    have hdlt_pos : 0 < dlt := by dsimp [dlt, S, S0]; linarith only [hgt]
    have hmono : S0 ^ 2 * r + 2 * (2 * m - S0) ^ 2 < S ^ 2 * r + 2 * (2 * m - S) ^ 2 := by
      have hid : (S ^ 2 * r + 2 * (2 * m - S) ^ 2) - (S0 ^ 2 * r + 2 * (2 * m - S0) ^ 2) =
          dlt * (2 * m * (k - 5) + 6 * (k - 5) + 24 + dlt * (k - 1)) := by
        dsimp [dlt, S0, r]; ring
      have hk5' : 0 ≤ k - 5 := by linarith only [hk5]
      have hk1 : 0 < k - 1 := by linarith only [hk5]
      have hm0 : 0 ≤ m := by linarith only [hm4]
      have hpos_rhs : 0 < dlt * (2 * m * (k - 5) + 6 * (k - 5) + 24 + dlt * (k - 1)) := by positivity
      linarith only [hid, hpos_rhs]
    have hmul_sq : S ^ 2 * r ≤ 2 * ((lam0 ^ 2 + lam1 ^ 2) * r) := by
      have := mul_le_mul_of_nonneg_right hsq_half (le_of_lt hr_pos)
      have hrw : 2 * (lam0 ^ 2 + lam1 ^ 2) * r = 2 * ((lam0 ^ 2 + lam1 ^ 2) * r) := by ring
      linarith only [this, hrw]
    have hub_lt : S0 ^ 2 * r + 2 * (2 * m - S0) ^ 2 < 2 * (r * ub) := by
      linarith only [hmono, hmul_sq, hcs']
    have h2m_S0 : 2 * m - S0 = m - 3 := by dsimp [S0]; ring
    rw [h2m_S0] at hub_lt
    rcases le_total d3 (m + 6 - d1 - d2 - d3) with hB0 | hB1
    · have hB_val : B = d3 := by rw [hB_eq, min_eq_left hB0]
      have hqrB' : 0 ≤ (k - 3) * d3 - (2 * m - d1 - d2 - d3) := by
        rw [hB_val] at hqrB; linarith only [hqrB]
      have hc := cert_nv_00 k m d1 d2 d3
        (by linarith only [hk5]) (by linarith only [hm4]) (by linarith only [h2k4m])
        (by linarith only [h2mk]) (by linarith only [hk2d1]) (by linarith only [hmd12])
        (by linarith only [hd12]) (by linarith only [hmd12_sum]) (by linarith only [hd23])
        (by linarith only [hm3d123]) (by linarith only [hd31]) (by linarith only [hremr])
        (by linarith only [hqkd1]) hqrB' (by linarith only [hB0])
        (by dsimp [S0] at hlo0; linarith only [hlo0])
      dsimp [S0, r, ub, rem] at hub_lt
      rw [hB_val] at hub_lt
      have hmul_assoc : 2 * (k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (d3 + 1) * (2 * m - d1 - d2 - d3) -
          (k - 3) * d3 + 2 * m) =
        2 * ((k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (d3 + 1) * (2 * m - d1 - d2 - d3) -
          (k - 3) * d3 + 2 * m)) := by ring
      linarith only [hc, hub_lt, hmul_assoc]
    · have hB_val : B = m + 6 - d1 - d2 - d3 := by rw [hB_eq, min_eq_right hB1]
      have hqrB' : 0 ≤ (k - 3) * (m + 6 - d1 - d2 - d3) - (2 * m - d1 - d2 - d3) := by
        rw [hB_val] at hqrB; linarith only [hqrB]
      have hc := cert_nv_01 k m d1 d2 d3
        (by linarith only [hk5]) (by linarith only [hm4]) (by linarith only [h2k4m])
        (by linarith only [h2mk]) (by linarith only [hk2d1]) (by linarith only [hmd12])
        (by linarith only [hd12]) (by linarith only [hmd12_sum]) (by linarith only [hd23])
        (by linarith only [hm3d123]) (by linarith only [hd31]) (by linarith only [hremr])
        (by linarith only [hqkd1]) hqrB' (by linarith only [hB1])
        (by dsimp [S0] at hlo0; linarith only [hlo0])
      dsimp [S0, r, ub, rem] at hub_lt
      rw [hB_val] at hub_lt
      have hmul_assoc : 2 * (k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 +
          (m + 6 - d1 - d2 - d3 + 1) * (2 * m - d1 - d2 - d3) -
          (k - 3) * (m + 6 - d1 - d2 - d3) + 2 * m) =
        2 * ((k - 3) * (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 +
          (m + 6 - d1 - d2 - d3 + 1) * (2 * m - d1 - d2 - d3) -
          (k - 3) * (m + 6 - d1 - d2 - d3) + 2 * m)) := by ring
      linarith only [hc, hub_lt, hmul_assoc]
  · have hub_lt : ((d1 + 1) ^ 2 + (m + 2 - d1) ^ 2) * r + (m - 3) ^ 2 < r * ub := by
      rcases le_or_gt S (2 * (d1 + 1)) with hS_le | hS_gt
      · have hlam1_hi : lam1 ≤ d1 + 1 := by dsimp [S] at hS_le; linarith only [hS_le, hlam0_lo]
        have hsq_lo : (d1 + 1) ^ 2 + (S - (d1 + 1)) ^ 2 ≤ lam0 ^ 2 + lam1 ^ 2 := by
          have hid : lam0 ^ 2 + lam1 ^ 2 - ((d1 + 1) ^ 2 + (S - (d1 + 1)) ^ 2) =
              2 * (lam0 - (d1 + 1)) * ((d1 + 1) - lam1) := by dsimp [S]; ring
          have hp1 : 0 ≤ lam0 - (d1 + 1) := sub_nonneg.mpr hlam0_lo
          have hp2 : 0 ≤ (d1 + 1) - lam1 := sub_nonneg.mpr hlam1_hi
          have hnn : 0 ≤ 2 * (lam0 - (d1 + 1)) * ((d1 + 1) - lam1) := by positivity
          linarith only [hid, hnn]
        let dlt : ℝ := S - S0
        have hdlt_pos : 0 < dlt := by dsimp [dlt, S, S0]; linarith only [hgt]
        have hmono : ((d1 + 1) ^ 2 + (m + 2 - d1) ^ 2) * r + (m - 3) ^ 2 <
            ((d1 + 1) ^ 2 + (S - (d1 + 1)) ^ 2) * r + (2 * m - S) ^ 2 := by
          have hid : (((d1 + 1) ^ 2 + (S - (d1 + 1)) ^ 2) * r + (2 * m - S) ^ 2) -
              (((d1 + 1) ^ 2 + (m + 2 - d1) ^ 2) * r + (m - 3) ^ 2) =
              dlt * (2 * (k - 4) * (m - d1 - 2) + 2 * (k - 2 - d1) + 6 * (k - 3) + dlt * (k - 2)) := by
            dsimp [dlt, S0, r]; ring
          have hk4 : 0 ≤ k - 4 := by linarith only [hk5]
          have hk3 : 0 < k - 3 := by linarith only [hk5]
          have hk2 : 0 < k - 2 := by linarith only [hk5]
          have hmd12' : 0 ≤ m - d1 - 2 := by linarith only [hmd12]
          have hk2d1' : 0 ≤ k - 2 - d1 := by linarith only [hk2d1]
          have hpos_rhs : 0 < dlt * (2 * (k - 4) * (m - d1 - 2) + 2 * (k - 2 - d1) +
              6 * (k - 3) + dlt * (k - 2)) := by positivity
          linarith only [hid, hpos_rhs]
        have hmul_lo := mul_le_mul_of_nonneg_right hsq_lo (le_of_lt hr_pos)
        linarith only [hmono, hmul_lo, hcs']
      · let Smid : ℝ := 2 * (d1 + 1)
        let llo : ℝ := 2 * (d1 + 1) - S0
        have hllo : 0 ≤ llo := by dsimp [llo]; linarith only [hlo1]
        have hstep1 : ((d1 + 1) ^ 2 + (m + 2 - d1) ^ 2) * r + (m - 3) ^ 2 ≤
            2 * (d1 + 1) ^ 2 * r + (2 * m - Smid) ^ 2 := by
          have hid : (2 * (d1 + 1) ^ 2 * r + (2 * m - Smid) ^ 2) -
              (((d1 + 1) ^ 2 + (m + 2 - d1) ^ 2) * r + (m - 3) ^ 2) =
              llo * (2 * (k - 4) * (m - d1 - 2) + 2 * (k - 2 - d1) + 6 * (k - 3) + llo * (k - 2)) := by
            dsimp [Smid, llo, S0, r]; ring
          have hk4 : 0 ≤ k - 4 := by linarith only [hk5]
          have hk3 : 0 ≤ k - 3 := by linarith only [hk5]
          have hk2 : 0 ≤ k - 2 := by linarith only [hk5]
          have hmd12' : 0 ≤ m - d1 - 2 := by linarith only [hmd12]
          have hk2d1' : 0 ≤ k - 2 - d1 := by linarith only [hk2d1]
          have hnn_rhs : 0 ≤ llo * (2 * (k - 4) * (m - d1 - 2) + 2 * (k - 2 - d1) +
              6 * (k - 3) + llo * (k - 2)) := by positivity
          linarith only [hid, hnn_rhs]
        let u : ℝ := S - Smid
        have hu_pos : 0 < u := by dsimp [u, Smid]; linarith only [hS_gt]
        have hstep2 : 2 * (2 * (d1 + 1) ^ 2 * r + (2 * m - Smid) ^ 2) <
            S ^ 2 * r + 2 * (2 * m - S) ^ 2 := by
          have hid : (S ^ 2 * r + 2 * (2 * m - S) ^ 2) -
              2 * (2 * (d1 + 1) ^ 2 * r + (2 * m - Smid) ^ 2) =
              u * (2 * llo * (k - 1) + 2 * m * (k - 5) + 6 * (k - 5) + 24 + u * (k - 1)) := by
            dsimp [u, Smid, llo, S0, r]; ring
          have hk5' : 0 ≤ k - 5 := by linarith only [hk5]
          have hk1 : 0 < k - 1 := by linarith only [hk5]
          have hm0 : 0 ≤ m := by linarith only [hm4]
          have hpos_rhs : 0 < u * (2 * llo * (k - 1) + 2 * m * (k - 5) +
              6 * (k - 5) + 24 + u * (k - 1)) := by positivity
          linarith only [hid, hpos_rhs]
        have hmul_sq : S ^ 2 * r ≤ 2 * ((lam0 ^ 2 + lam1 ^ 2) * r) := by
          have := mul_le_mul_of_nonneg_right hsq_half (le_of_lt hr_pos)
          have hrw : 2 * (lam0 ^ 2 + lam1 ^ 2) * r = 2 * ((lam0 ^ 2 + lam1 ^ 2) * r) := by ring
          linarith only [this, hrw]
        linarith only [hstep1, hstep2, hmul_sq, hcs']
    rcases le_total d3 (m + 6 - d1 - d2 - d3) with hB0 | hB1
    · have hB_val : B = d3 := by rw [hB_eq, min_eq_left hB0]
      have hqrB' : 0 ≤ (k - 3) * d3 - (2 * m - d1 - d2 - d3) := by
        rw [hB_val] at hqrB; linarith only [hqrB]
      have hc := cert_nv_10 k m d1 d2 d3
        (by linarith only [hk5]) (by linarith only [hm4]) (by linarith only [h2k4m])
        (by linarith only [h2mk]) (by linarith only [hk2d1]) (by linarith only [hmd12])
        (by linarith only [hd12]) (by linarith only [hmd12_sum]) (by linarith only [hd23])
        (by linarith only [hm3d123]) (by linarith only [hd31]) (by linarith only [hremr])
        (by linarith only [hqkd1]) hqrB' (by linarith only [hB0])
        (by dsimp [S0] at hlo1; linarith only [hlo1])
      dsimp [r, ub, rem] at hub_lt
      rw [hB_val] at hub_lt
      linarith only [hc, hub_lt]
    · have hB_val : B = m + 6 - d1 - d2 - d3 := by rw [hB_eq, min_eq_right hB1]
      have hqrB' : 0 ≤ (k - 3) * (m + 6 - d1 - d2 - d3) - (2 * m - d1 - d2 - d3) := by
        rw [hB_val] at hqrB; linarith only [hqrB]
      have hc := cert_nv_11 k m d1 d2 d3
        (by linarith only [hk5]) (by linarith only [hm4]) (by linarith only [h2k4m])
        (by linarith only [h2mk]) (by linarith only [hk2d1]) (by linarith only [hmd12])
        (by linarith only [hd12]) (by linarith only [hmd12_sum]) (by linarith only [hd23])
        (by linarith only [hm3d123]) (by linarith only [hd31]) (by linarith only [hremr])
        (by linarith only [hqkd1]) hqrB' (by linarith only [hB1])
        (by dsimp [S0] at hlo1; linarith only [hlo1])
      dsimp [r, ub, rem] at hub_lt
      rw [hB_val] at hub_lt
      linarith only [hc, hub_lt]

omit [Fintype V] in
noncomputable def devT (T : Finset V) (x : V → ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun v => if v ∈ T then x v - (∑ w ∈ T, x w) / (T.card : ℝ) else 0)

noncomputable def varT (T : Finset V) (x : V → ℝ) : ℝ :=
  inner ℝ (devT T x) (devT T x)

omit [Fintype V] in
lemma devT_sum_eq_zero (T : Finset V) (x : V → ℝ) :
    ∑ w ∈ T, (devT T x).ofLp w = 0 := by
  by_cases hne : T.Nonempty
  · have hc_pos : (0 : ℝ) < T.card := by exact_mod_cast Finset.Nonempty.card_pos hne
    have hc_ne : (T.card : ℝ) ≠ 0 := ne_of_gt hc_pos
    trans ∑ w ∈ T, (x w - (∑ z ∈ T, x z) / (T.card : ℝ))
    · refine Finset.sum_congr rfl fun w hw => ?_
      change (if w ∈ T then x w - (∑ z ∈ T, x z) / (T.card : ℝ) else 0) = _
      simp [hw]
    · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      field_simp [hc_ne]
      ring
  · have hempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hempty
    simp

lemma varT_nonneg (T : Finset V) (x : V → ℝ) : 0 ≤ varT T x :=
  real_inner_self_nonneg

lemma inner_toLp_devT (T : Finset V) (x : V → ℝ) :
    inner ℝ (WithLp.toLp 2 x) (devT T x) = varT T x := by
  dsimp [varT]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hlhs : ∑ v : V, (devT T x).ofLp v * x v = ∑ v ∈ T, (devT T x).ofLp v * x v := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    intro v _ hvT
    have hz : (devT T x).ofLp v = 0 := by
      change (if v ∈ T then _ else 0) = 0; simp [hvT]
    rw [hz, zero_mul]
  have hrhs : ∑ v : V, (devT T x).ofLp v * (devT T x).ofLp v =
      ∑ v ∈ T, (devT T x).ofLp v * (devT T x).ofLp v := by
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    intro v _ hvT
    have hz : (devT T x).ofLp v = 0 := by
      change (if v ∈ T then _ else 0) = 0; simp [hvT]
    rw [hz, zero_mul]
  rw [hlhs, hrhs]
  have hdiff : (∑ v ∈ T, (devT T x).ofLp v * x v) -
      (∑ v ∈ T, (devT T x).ofLp v * (devT T x).ofLp v) =
        ((∑ w ∈ T, x w) / (T.card : ℝ)) * ∑ v ∈ T, (devT T x).ofLp v := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hdv : (devT T x).ofLp v = x v - (∑ w ∈ T, x w) / (T.card : ℝ) := by
      change (if v ∈ T then _ else 0) = _; simp [hv]
    rw [hdv]; ring
  rw [devT_sum_eq_zero T x, mul_zero] at hdiff
  linarith

lemma varT_eq_sub (T : Finset V) (x : V → ℝ) :
    varT T x = (∑ w ∈ T, x w ^ 2) - (∑ w ∈ T, x w) ^ 2 / (T.card : ℝ) := by
  rw [← inner_toLp_devT]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ T)]
  · by_cases hne : T.Nonempty
    · have hc_pos : (0 : ℝ) < T.card := by exact_mod_cast Finset.Nonempty.card_pos hne
      have hc_ne : (T.card : ℝ) ≠ 0 := ne_of_gt hc_pos
      trans ∑ v ∈ T, (x v ^ 2 - ((∑ w ∈ T, x w) / (T.card : ℝ)) * x v)
      · refine Finset.sum_congr rfl fun v hv => ?_
        have hdv : (devT T x).ofLp v = x v - (∑ w ∈ T, x w) / (T.card : ℝ) := by
          change (if v ∈ T then _ else 0) = _; simp [hv]
        rw [hdv]; ring
      · rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        field_simp [hc_ne]
    · have hempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst hempty
      simp
  · intro v _ hvT
    have hz : (devT T x).ofLp v = 0 := by
      change (if v ∈ T then _ else 0) = 0; simp [hvT]
    rw [hz, zero_mul]

lemma sum_eigvec_varT {A : Matrix V V ℝ} (hA : A.IsHermitian) (T : Finset V) :
    ∑ i : V, varT T (hA.eigenvectorBasis i).ofLp =
      if T.Nonempty then (T.card : ℝ) - 1 else 0 := by
  let b := hA.eigenvectorBasis
  rw [Finset.sum_congr rfl fun i _ => varT_eq_sub T (hA.eigenvectorBasis i).ofLp]
  rw [Finset.sum_sub_distrib]
  have hs_diag : ∑ i : V, ∑ w ∈ T, ((b i).ofLp w) ^ 2 = (T.card : ℝ) := by
    rw [Finset.sum_comm]
    trans ∑ _w ∈ T, (1 : ℝ)
    · exact Finset.sum_congr rfl fun w _ => sum_eigvec_apply_sq hA w
    · simp
  let uT : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v => if v ∈ T then (1 : ℝ) else 0)
  have huT_inner : ∀ i : V, ∑ w ∈ T, (b i).ofLp w = inner ℝ (b i) uT := by
    intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change _ = ∑ v : V, (if v ∈ T then (1 : ℝ) else 0) * (b i).ofLp v
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · exact Finset.sum_congr rfl fun v hv => by simp [hv]
    · intro v _ hvT; simp [hvT]
  have huT_norm : ‖uT‖ ^ 2 = (T.card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    change ∑ v : V, ‖if v ∈ T then (1 : ℝ) else 0‖ ^ 2 = (T.card : ℝ)
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · trans ∑ _v ∈ T, (1 : ℝ)
      · exact Finset.sum_congr rfl fun v hv => by simp [hv]
      · simp
    · intro v _ hvT; simp [hvT]
  have hs_proj : ∑ i : V, (∑ w ∈ T, (b i).ofLp w) ^ 2 = (T.card : ℝ) := by
    simp_rw [huT_inner]
    have hp := b.sum_sq_norm_inner_right uT
    simpa [Real.norm_eq_abs, sq_abs, huT_norm] using hp
  have hs_div : ∑ i : V, (∑ w ∈ T, (b i).ofLp w) ^ 2 / (T.card : ℝ) =
      (T.card : ℝ) / (T.card : ℝ) := by
    rw [← Finset.sum_div, hs_proj]
  rw [hs_diag, hs_div]
  split_ifs with hne
  · have hc_pos : (0 : ℝ) < T.card := by exact_mod_cast Finset.Nonempty.card_pos hne
    rw [div_self (ne_of_gt hc_pos)]
  · have hempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hempty
    simp

lemma lap_mulVec_devT (G : SimpleGraph V) [DecidableRel G.Adj] {T N : Finset V}
    (hdisj : Disjoint T N) (hnb : ∀ w ∈ T, G.neighborFinset w = N) (x : V → ℝ) :
    (G.lapMatrix ℝ).mulVec (devT T x).ofLp = (N.card : ℝ) • (devT T x).ofLp := by
  ext v
  rw [lap_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hvT : v ∈ T
  · rw [hnb v hvT]
    have hout : ∀ z ∈ N, (devT T x).ofLp z = 0 := by
      intro z hzN
      have hzT : z ∉ T := Finset.disjoint_right.mp hdisj hzN
      change (if z ∈ T then _ else 0) = 0; simp [hzT]
    trans ∑ _z ∈ N, (devT T x).ofLp v
    · refine Finset.sum_congr rfl fun z hz => by rw [hout z hz, sub_zero]
    · rw [Finset.sum_const, nsmul_eq_mul]
  · have hdv0 : (devT T x).ofLp v = 0 := by
      change (if v ∈ T then _ else 0) = 0; simp [hvT]
    rw [hdv0, mul_zero]
    by_cases hvN : v ∈ N
    · have hsub : T ⊆ G.neighborFinset v := by
        intro w hwT
        have hv_mem : v ∈ G.neighborFinset w := by rw [hnb w hwT]; exact hvN
        exact (G.mem_neighborFinset v w).mpr ((G.mem_neighborFinset w v).mp hv_mem).symm
      rw [← Finset.sum_subset hsub]
      · trans -(∑ w ∈ T, (devT T x).ofLp w)
        · rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun w _ => by ring
        · rw [devT_sum_eq_zero T x, neg_zero]
      · intro z _ hzT
        have hz0 : (devT T x).ofLp z = 0 := by
          change (if z ∈ T then _ else 0) = 0; simp [hzT]
        rw [hz0, sub_zero]
    · refine Finset.sum_eq_zero fun z hz => ?_
      have hzT : z ∉ T := by
        intro hmemT
        have hv_mem : v ∈ G.neighborFinset z :=
          (G.mem_neighborFinset z v).mpr ((G.mem_neighborFinset v z).mp hz).symm
        rw [hnb z hmemT] at hv_mem
        exact hvN hv_mem
      have hz0 : (devT T x).ofLp z = 0 := by
        change (if z ∈ T then _ else 0) = 0; simp [hzT]
      rw [hz0, sub_zero]

lemma eig_inner_devT_eq (G : SimpleGraph V) [DecidableRel G.Adj] {T N : Finset V}
    (hdisj : Disjoint T N) (hnb : ∀ w ∈ T, G.neighborFinset w = N) (i : V) (x : V → ℝ) :
    ((G.isHermitian_lapMatrix (R := ℝ)).eigenvalues i - (N.card : ℝ)) *
      inner ℝ ((G.isHermitian_lapMatrix (R := ℝ)).eigenvectorBasis i) (devT T x) = 0 := by
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  let b := hL.eigenvectorBasis
  have hsymm : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := by simpa using hL.eq
  have hd1 : dotProduct (devT T x).ofLp ((G.lapMatrix ℝ).mulVec (b i).ofLp) =
      hL.eigenvalues i * inner ℝ (b i) (devT T x) := by
    rw [hL.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hd2 : dotProduct (devT T x).ofLp ((G.lapMatrix ℝ).mulVec (b i).ofLp) =
      (N.card : ℝ) * inner ℝ (b i) (devT T x) := by
    have hcomm : dotProduct (devT T x).ofLp ((G.lapMatrix ℝ).mulVec (b i).ofLp) =
        dotProduct ((G.lapMatrix ℝ).mulVec (devT T x).ofLp) (b i).ofLp := by
      simp only [dotProduct, Matrix.mulVec]
      trans ∑ v : V, ∑ w : V, (devT T x).ofLp v * ((G.lapMatrix ℝ) v w * (b i).ofLp w)
      · refine Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hvw : (G.lapMatrix ℝ) v w = (G.lapMatrix ℝ) w v := by
          simpa using congrFun (congrFun hsymm w) v
        rw [hvw]; ring
    rw [hcomm, lap_mulVec_devT G hdisj hnb x, smul_dotProduct, smul_eq_mul,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  linarith

lemma eig_mul_varT_eq (G : SimpleGraph V) [DecidableRel G.Adj] {T N : Finset V}
    (hdisj : Disjoint T N) (hnb : ∀ w ∈ T, G.neighborFinset w = N) (i : V) :
    let hL := G.isHermitian_lapMatrix (R := ℝ)
    let b := hL.eigenvectorBasis
    hL.eigenvalues i * varT T (b i).ofLp = (N.card : ℝ) * varT T (b i).ofLp ∧
    (hL.eigenvalues i) ^ 2 * varT T (b i).ofLp = (N.card : ℝ) ^ 2 * varT T (b i).ofLp := by
  intro hL b
  have heq_in : inner ℝ (b i) (devT T (b i).ofLp) = varT T (b i).ofLp :=
    inner_toLp_devT T (b i).ofLp
  have h0 := eig_inner_devT_eq G hdisj hnb i (b i).ofLp
  change (hL.eigenvalues i - (N.card : ℝ)) * inner ℝ (b i) (devT T (b i).ofLp) = 0 at h0
  rw [heq_in] at h0
  have h1 : hL.eigenvalues i * varT T (b i).ofLp = (N.card : ℝ) * varT T (b i).ofLp := by linarith
  refine ⟨h1, ?_⟩
  calc
    (hL.eigenvalues i) ^ 2 * varT T (b i).ofLp =
        hL.eigenvalues i * (hL.eigenvalues i * varT T (b i).ofLp) := by ring
    _ = hL.eigenvalues i * ((N.card : ℝ) * varT T (b i).ofLp) := by rw [h1]
    _ = (N.card : ℝ) * (hL.eigenvalues i * varT T (b i).ofLp) := by ring
    _ = (N.card : ℝ) * ((N.card : ℝ) * varT T (b i).ofLp) := by rw [h1]
    _ = (N.card : ℝ) ^ 2 * varT T (b i).ofLp := by ring

/-- Pure real-algebraic lemma closing nondegenerate VC2 (`1 ≤ k2, 1 ≤ ku, 1 ≤ kv, ku ≤ kv`). -/
lemma vc2_real_contradiction (a b c eps lam0 lam1 : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbc : b ≤ c) (heps : eps = 0 ∨ eps = 1)
    (_h01 : lam1 ≤ lam0) (hlam0_lo : eps + (1 + a) + (1 + c) + 1 ≤ lam0)
    (hcs : ((eps + 2 * (1 + a) + (1 + b) + (1 + c) + eps + 4) - lam0 - lam1) ^ 2 ≤
      2 * ((eps + (1 + a) + (1 + b)) ^ 2 + (eps + (1 + a) + (1 + c)) ^ 2 +
        4 * (1 + a) + (1 + b) + (1 + c) + 2 * (eps + 2 * (1 + a) + (1 + b) + (1 + c)) -
        4 * a - b - c - lam0 ^ 2 - lam1 ^ 2)) :
    lam0 + lam1 ≤ eps + 2 * (1 + a) + (1 + b) + (1 + c) + 3 := by
  by_contra hnot
  have hgt_not : eps + 2 * (1 + a) + (1 + b) + (1 + c) + 3 < lam0 + lam1 := lt_of_not_ge hnot
  let m := eps + 2 * (1 + a) + (1 + b) + (1 + c)
  let dv := eps + (1 + a) + (1 + c)
  let S := lam0 + lam1
  let dlt := S - (m + 3)
  have hdlt_pos : 0 < dlt := by dsimp [dlt, S, m]; linarith
  let w := c - b
  have hw : 0 ≤ w := by dsimp [w]; linarith
  rcases le_or_gt S (2 * (dv + 1)) with hS_le | hS_gt
  · have hlam1_hi : lam1 ≤ dv + 1 := by dsimp [S] at hS_le; linarith
    have hsq_lo : (dv + 1) ^ 2 + (S - (dv + 1)) ^ 2 ≤ lam0 ^ 2 + lam1 ^ 2 := by
      have hid : lam0 ^ 2 + lam1 ^ 2 - ((dv + 1) ^ 2 + (S - (dv + 1)) ^ 2) =
          2 * (lam0 - (dv + 1)) * ((dv + 1) - lam1) := by dsimp [S]; ring
      dsimp [dv] at hlam0_lo hlam1_hi ⊢; nlinarith
    rcases heps with rfl | rfl
    · have hid : 2 * ((dv + 1) ^ 2 + (S - (dv + 1)) ^ 2) +
          ((0 + 2 * (1 + a) + (1 + b) + (1 + c) + 0 + 4) - S) ^ 2 -
          2 * ((0 + (1 + a) + (1 + b)) ^ 2 + (0 + (1 + a) + (1 + c)) ^ 2 +
            4 * (1 + a) + (1 + b) + (1 + c) + 2 * (0 + 2 * (1 + a) + (1 + b) + (1 + c)) -
            4 * a - b - c) =
          4 * a * dlt + 4 * a + 4 * b * dlt + 4 * b + 3 * dlt ^ 2 + 14 * dlt + 7 := by
        dsimp [dv, dlt, m, S]; ring
      have hpos : 0 < 4 * a * dlt + 4 * a + 4 * b * dlt + 4 * b + 3 * dlt ^ 2 + 14 * dlt + 7 := by
        positivity
      dsimp [S] at hid hcs hsq_lo
      linarith
    · have hid : 2 * ((dv + 1) ^ 2 + (S - (dv + 1)) ^ 2) +
          ((1 + 2 * (1 + a) + (1 + b) + (1 + c) + 1 + 4) - S) ^ 2 -
          2 * ((1 + (1 + a) + (1 + b)) ^ 2 + (1 + (1 + a) + (1 + c)) ^ 2 +
            4 * (1 + a) + (1 + b) + (1 + c) + 2 * (1 + 2 * (1 + a) + (1 + b) + (1 + c)) -
            4 * a - b - c) =
          4 * a * dlt + 4 * b * dlt + 3 * dlt ^ 2 + 12 * dlt := by
        dsimp [dv, dlt, m, S]; ring
      have hpos : 0 < 4 * a * dlt + 4 * b * dlt + 3 * dlt ^ 2 + 12 * dlt := by positivity
      dsimp [S] at hid hcs hsq_lo
      linarith
  · let u := S - 2 * (dv + 1)
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hsq_half : S ^ 2 ≤ 2 * (lam0 ^ 2 + lam1 ^ 2) := by
      have : 2 * (lam0 ^ 2 + lam1 ^ 2) - S ^ 2 = (lam0 - lam1) ^ 2 := by dsimp [S]; ring
      nlinarith [sq_nonneg (lam0 - lam1)]
    rcases heps with rfl | rfl
    · have hid : S ^ 2 + ((0 + 2 * (1 + a) + (1 + b) + (1 + c) + 0 + 4) - S) ^ 2 -
          2 * ((0 + (1 + a) + (1 + b)) ^ 2 + (0 + (1 + a) + (1 + c)) ^ 2 +
            4 * (1 + a) + (1 + b) + (1 + c) + 2 * (0 + 2 * (1 + a) + (1 + b) + (1 + c)) -
            4 * a - b - c) =
          4 * a * (1 + dlt) + 4 * b * (1 + dlt) + 2 * dlt ^ 2 + 12 * dlt +
            w ^ 2 + 2 * w * u + 6 := by
        dsimp [w, u, dv, dlt, m, S]; ring
      have hpos : 0 < 4 * a * (1 + dlt) + 4 * b * (1 + dlt) + 2 * dlt ^ 2 + 12 * dlt +
          w ^ 2 + 2 * w * u + 6 := by positivity
      dsimp [S] at hid hcs hsq_half
      linarith
    · have hid : S ^ 2 + ((1 + 2 * (1 + a) + (1 + b) + (1 + c) + 1 + 4) - S) ^ 2 -
          2 * ((1 + (1 + a) + (1 + b)) ^ 2 + (1 + (1 + a) + (1 + c)) ^ 2 +
            4 * (1 + a) + (1 + b) + (1 + c) + 2 * (1 + 2 * (1 + a) + (1 + b) + (1 + c)) -
            4 * a - b - c) =
          4 * a * dlt + 4 * b * dlt + 2 * dlt ^ 2 + w ^ 2 + 2 * w * u + 12 * dlt := by
        dsimp [w, u, dv, dlt, m, S]; ring
      have hpos : 0 < 4 * a * dlt + 4 * b * dlt + 2 * dlt ^ 2 + w ^ 2 + 2 * w * u + 12 * dlt := by
        positivity
      dsimp [S] at hid hcs hsq_half
      linarith

omit [DecidableEq V] in
/-- Helper for subtracting an orthogonal projection `d` from a residual `p - r`. -/
lemma inner_sub_orth_step (p d r : EuclideanSpace ℝ V)
    (hpd : inner ℝ p d = inner ℝ d d) (hrd : inner ℝ r d = 0) :
    inner ℝ (p - (d + r)) (p - (d + r)) = inner ℝ (p - r) (p - r) - inner ℝ d d := by
  have hdp : inner ℝ d p = inner ℝ d d := by rw [real_inner_comm, hpd]
  have hdr : inner ℝ d r = 0 := by rw [real_inner_comm, hrd]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hpd, hdp, hrd, hdr]
  ring

lemma inner_devT_disjoint {T1 T2 : Finset V} (hdisj : Disjoint T1 T2) (x y : V → ℝ) :
    inner ℝ (devT T1 x) (devT T2 y) = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv1 : v ∈ T1
  · have hv2 : v ∉ T2 := Finset.disjoint_left.mp hdisj hv1
    have hz : (devT T2 y).ofLp v = 0 := by change (if v ∈ T2 then _ else 0) = 0; simp [hv2]
    rw [hz, zero_mul]
  · have hz : (devT T1 x).ofLp v = 0 := by change (if v ∈ T1 then _ else 0) = 0; simp [hv1]
    rw [hz, mul_zero]

set_option maxHeartbeats 800000 in
lemma vc2_bound_ordered (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV4 : 4 ≤ Fintype.card V)
    (_hk4 : 4 ≤ (Finset.univ.filter fun v : V => 0 < G.degree v).card)
    (hlam1_gt2 : 2 < (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨1, by omega⟩)
    (hno_cone : ∀ v : V, G.degree v + 1 < (Finset.univ.filter fun u : V => 0 < G.degree u).card)
    (hno_star : ∀ v : V, G.degree v + 1 < G.edgeFinset.card)
    (u₀ v₀ : V) (huv : u₀ ≠ v₀) (hdeg_uv : G.degree u₀ ≤ G.degree v₀)
    (hcov : ∀ a b : V, G.Adj a b → a = u₀ ∨ a = v₀ ∨ b = u₀ ∨ b = v₀) :
    (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, by omega⟩ +
      (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨1, by omega⟩ ≤
        (G.edgeFinset.card : ℝ) + 3 := by
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  let S := Finset.univ.filter fun v : V => 0 < G.degree v
  let lam0 := hL.eigenvalues₀ ⟨0, by omega⟩
  let lam1 := hL.eigenvalues₀ ⟨1, by omega⟩
  -- First show `0 < G.degree u₀` (otherwise `v₀` covers all edges, contradicting `hno_star v₀`):
  have hu0_pos : 0 < G.degree u₀ := by
    by_contra h0
    have hdu0 : G.degree u₀ = 0 := Nat.eq_zero_of_not_pos h0
    have hno_adj_u0 : ∀ z : V, ¬ G.Adj u₀ z := by
      intro z hadj
      have hp : 0 < G.degree u₀ := (G.degree_pos_iff_exists_adj u₀).mpr ⟨z, hadj⟩
      omega
    have hsub_e : G.edgeFinset ⊆ (G.neighborFinset v₀).image (fun z => s(v₀, z)) := by
      intro edge hedge
      induction edge using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp hedge
        have hau : a ≠ u₀ := fun h => hno_adj_u0 b (h ▸ hab)
        have hbu : b ≠ u₀ := fun h => hno_adj_u0 a (h ▸ hab.symm)
        rcases hcov a b hab with ha | ha | hb | hb
        · exact absurd ha hau
        · subst ha
          exact Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab, rfl⟩
        · exact absurd hb hbu
        · subst hb
          rw [Sym2.eq_swap]
          exact Finset.mem_image.mpr ⟨a, (G.mem_neighborFinset b a).mpr hab.symm, rfl⟩
    have hle_e : G.edgeFinset.card ≤ G.degree v₀ :=
      (Finset.card_le_card hsub_e).trans (Finset.card_image_le.trans (by rw [G.card_neighborFinset_eq_degree]))
    have hst := hno_star v₀
    omega
  have hv0_pos : 0 < G.degree v₀ := lt_of_lt_of_le hu0_pos hdeg_uv
  have hu0S : u₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0_pos⟩
  have hv0S : v₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_pos⟩
  have hv0_er : v₀ ∈ S.erase u₀ := Finset.mem_erase.mpr ⟨huv.symm, hv0S⟩
  let R_S : Finset V := (S.erase u₀).erase v₀
  have hS_card_RS : S.card = R_S.card + 2 := by
    have h1 := Finset.card_erase_of_mem hu0S
    have h2 := Finset.card_erase_of_mem hv0_er
    change R_S.card = (S.erase u₀).card - 1 at h2
    have hc1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨u₀, hu0S⟩
    have hc2 : 1 ≤ (S.erase u₀).card := Finset.card_pos.mpr ⟨v₀, hv0_er⟩
    omega
  let A2 : Finset V := R_S.filter fun w => G.Adj w u₀ ∧ G.Adj w v₀
  let Au : Finset V := R_S.filter fun w => G.Adj w u₀ ∧ ¬ G.Adj w v₀
  let Av : Finset V := R_S.filter fun w => ¬ G.Adj w u₀ ∧ G.Adj w v₀
  have hRS_adj : ∀ w ∈ R_S, G.Adj w u₀ ∨ G.Adj w v₀ := by
    intro w hw
    have hwv : w ≠ v₀ := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hwS : w ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).2
    obtain ⟨z, hadj⟩ := (G.degree_pos_iff_exists_adj w).mp (Finset.mem_filter.mp hwS).2
    rcases hcov w z hadj with h1 | h2 | h3 | h4
    · exact absurd h1 hwu
    · exact absurd h2 hwv
    · rw [h3] at hadj; exact Or.inl hadj
    · rw [h4] at hadj; exact Or.inr hadj
  have hRS_nb_sub : ∀ w ∈ R_S, G.neighborFinset w ⊆ {u₀, v₀} := by
    intro w hw z hz
    have hwv : w ≠ v₀ := (Finset.mem_erase.mp hw).1
    have hwu : w ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
    have hadj : G.Adj w z := (G.mem_neighborFinset w z).mp hz
    rcases hcov w z hadj with h1 | h2 | h3 | h4
    · exact absurd h1 hwu
    · exact absurd h2 hwv
    · simp [h3]
    · simp [h4]
  have hdisj_2u : Disjoint A2 Au := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hdisj_2u_v : Disjoint (A2 ∪ Au) Av := by
    rw [Finset.disjoint_left]; intro w h12 h3
    have hnu : ¬ G.Adj w u₀ := (Finset.mem_filter.mp h3).2.1
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact hnu (Finset.mem_filter.mp h1).2.1
    · exact hnu (Finset.mem_filter.mp h2).2.1
  have hdisj_2v : Disjoint A2 Av :=
    Disjoint.mono_left Finset.subset_union_left hdisj_2u_v
  have hdisj_uv : Disjoint Au Av :=
    Disjoint.mono_left Finset.subset_union_right hdisj_2u_v
  have hunion_RS : (A2 ∪ Au) ∪ Av = R_S := by
    ext w
    simp only [Finset.mem_union, A2, Au, Av, Finset.mem_filter]
    constructor
    · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    · intro hw
      rcases hRS_adj w hw with hau | hav
      · by_cases hav' : G.Adj w v₀
        · exact Or.inl (Or.inl ⟨hw, hau, hav'⟩)
        · exact Or.inl (Or.inr ⟨hw, hau, hav'⟩)
      · by_cases hau' : G.Adj w u₀
        · exact Or.inl (Or.inl ⟨hw, hau', hav⟩)
        · exact Or.inr ⟨hw, hau', hav⟩
  have hRS_card : R_S.card = A2.card + Au.card + Av.card := by
    rw [← hunion_RS, Finset.card_union_of_disjoint hdisj_2u_v, Finset.card_union_of_disjoint hdisj_2u]
  have hS_card : S.card = A2.card + Au.card + Av.card + 2 := by omega
  -- Twin neighborhood & disjointness properties:
  have hA2_disj : Disjoint A2 ({u₀, v₀} : Finset V) := by
    rw [Finset.disjoint_left]
    intro w hw hmem
    have hwR : w ∈ R_S := (Finset.mem_filter.mp hw).1
    have hwv : w ≠ v₀ := (Finset.mem_erase.mp hwR).1
    have hwu : w ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hwR).2).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact hwu h1
    · exact hwv h2
  have hAu_disj : Disjoint Au ({u₀} : Finset V) := by
    rw [Finset.disjoint_left]
    intro w hw hmem
    have hwR : w ∈ R_S := (Finset.mem_filter.mp hw).1
    have hwu : w ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hwR).2).1
    exact hwu (Finset.mem_singleton.mp hmem)
  have hAv_disj : Disjoint Av ({v₀} : Finset V) := by
    rw [Finset.disjoint_left]
    intro w hw hmem
    have hwR : w ∈ R_S := (Finset.mem_filter.mp hw).1
    have hwv : w ≠ v₀ := (Finset.mem_erase.mp hwR).1
    exact hwv (Finset.mem_singleton.mp hmem)
  have hA2_nb : ∀ w ∈ A2, G.neighborFinset w = {u₀, v₀} := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwR, hau, hav⟩
    apply Finset.Subset.antisymm (hRS_nb_sub w hwR)
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h1 | h2
    · rw [h1]; exact (G.mem_neighborFinset w u₀).mpr hau
    · rw [h2]; exact (G.mem_neighborFinset w v₀).mpr hav
  have hAu_nb : ∀ w ∈ Au, G.neighborFinset w = {u₀} := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwR, hau, hnav⟩
    ext z
    simp only [Finset.mem_singleton]
    constructor
    · intro hz
      have hsub := hRS_nb_sub w hwR hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with h1 | h2
      · exact h1
      · exfalso; apply hnav; rw [← h2]; exact (G.mem_neighborFinset w z).mp hz
    · intro hz; rw [hz]; exact (G.mem_neighborFinset w u₀).mpr hau
  have hAv_nb : ∀ w ∈ Av, G.neighborFinset w = {v₀} := by
    intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwR, hnau, hav⟩
    ext z
    simp only [Finset.mem_singleton]
    constructor
    · intro hz
      have hsub := hRS_nb_sub w hwR hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with h1 | h2
      · exfalso; apply hnau; rw [← h1]; exact (G.mem_neighborFinset w z).mp hz
      · exact h2
    · intro hz; rw [hz]; exact (G.mem_neighborFinset w v₀).mpr hav
  have hA2_deg : ∀ w ∈ A2, G.degree w = 2 := by
    intro w hw
    rw [← G.card_neighborFinset_eq_degree, hA2_nb w hw, Finset.card_pair huv]
  have hAu_deg : ∀ w ∈ Au, G.degree w = 1 := by
    intro w hw
    rw [← G.card_neighborFinset_eq_degree, hAu_nb w hw, Finset.card_singleton]
  have hAv_deg : ∀ w ∈ Av, G.degree w = 1 := by
    intro w hw
    rw [← G.card_neighborFinset_eq_degree, hAv_nb w hw, Finset.card_singleton]
  -- Exact degrees of `u₀` and `v₀`, edge count `m`, and `∑ deg^2`:
  let eps_n : ℕ := if G.Adj u₀ v₀ then 1 else 0
  have hdu0_eq : G.degree u₀ = eps_n + A2.card + Au.card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hpart : (G.neighborFinset u₀).filter (fun z => z ≠ v₀) = A2 ∪ Au := by
      ext z
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_union, A2, Au]
      constructor
      · rintro ⟨hadj, hzv⟩
        have hzu : z ≠ u₀ := hadj.ne.symm
        have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.degree_pos_iff_exists_adj z).mpr ⟨u₀, hadj.symm⟩⟩
        have hzR : z ∈ R_S := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hzS⟩⟩
        by_cases hzv_adj : G.Adj z v₀
        · exact Or.inl ⟨hzR, hadj.symm, hzv_adj⟩
        · exact Or.inr ⟨hzR, hadj.symm, hzv_adj⟩
      · rintro (⟨hzR, hadj, _⟩ | ⟨hzR, hadj, _⟩)
        · exact ⟨hadj.symm, (Finset.mem_erase.mp hzR).1⟩
        · exact ⟨hadj.symm, (Finset.mem_erase.mp hzR).1⟩
    have hcard_ne : ((G.neighborFinset u₀).filter (fun z => z ≠ v₀)).card = A2.card + Au.card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj_2u]
    have hcard_eq : ((G.neighborFinset u₀).filter (fun z => z = v₀)).card = eps_n := by
      by_cases hadj : G.Adj u₀ v₀
      · have hf : (G.neighborFinset u₀).filter (fun z => z = v₀) = {v₀} := by
          ext z; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hadj, h⟩⟩
        rw [hf, Finset.card_singleton]; simp [eps_n, hadj]
      · have hf : (G.neighborFinset u₀).filter (fun z => z = v₀) = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
          rcases Finset.mem_filter.mp hz with ⟨hz1, rfl⟩
          exact hadj ((G.mem_neighborFinset u₀ z).mp hz1)
        rw [hf, Finset.card_empty]; simp [eps_n, hadj]
    have htot : ((G.neighborFinset u₀).filter (fun z => z = v₀)).card + ((G.neighborFinset u₀).filter (fun z => z ≠ v₀)).card = (G.neighborFinset u₀).card := Finset.card_filter_add_card_filter_not _
    omega
  have hdv0_eq : G.degree v₀ = eps_n + A2.card + Av.card := by
    rw [← G.card_neighborFinset_eq_degree]
    have hpart : (G.neighborFinset v₀).filter (fun z => z ≠ u₀) = A2 ∪ Av := by
      ext z
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_union, A2, Av]
      constructor
      · rintro ⟨hadj, hzu⟩
        have hzv : z ≠ v₀ := hadj.ne.symm
        have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (G.degree_pos_iff_exists_adj z).mpr ⟨v₀, hadj.symm⟩⟩
        have hzR : z ∈ R_S := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hzS⟩⟩
        by_cases hzu_adj : G.Adj z u₀
        · exact Or.inl ⟨hzR, hzu_adj, hadj.symm⟩
        · exact Or.inr ⟨hzR, hzu_adj, hadj.symm⟩
      · rintro (⟨hzR, _, hadj⟩ | ⟨hzR, _, hadj⟩)
        · exact ⟨hadj.symm, (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).1⟩
        · exact ⟨hadj.symm, (Finset.mem_erase.mp (Finset.mem_erase.mp hzR).2).1⟩
    have hcard_ne : ((G.neighborFinset v₀).filter (fun z => z ≠ u₀)).card = A2.card + Av.card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj_2v]
    have hcard_eq : ((G.neighborFinset v₀).filter (fun z => z = u₀)).card = eps_n := by
      by_cases hadj : G.Adj u₀ v₀
      · have hf : (G.neighborFinset v₀).filter (fun z => z = u₀) = {u₀} := by
          ext z; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hadj.symm, h⟩⟩
        rw [hf, Finset.card_singleton]; simp [eps_n, hadj]
      · have hf : (G.neighborFinset v₀).filter (fun z => z = u₀) = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_
          rcases Finset.mem_filter.mp hz with ⟨hz1, rfl⟩
          exact hadj ((G.mem_neighborFinset v₀ z).mp hz1).symm
        rw [hf, Finset.card_empty]; simp [eps_n, hadj]
    have htot : ((G.neighborFinset v₀).filter (fun z => z = u₀)).card + ((G.neighborFinset v₀).filter (fun z => z ≠ u₀)).card = (G.neighborFinset v₀).card := Finset.card_filter_add_card_filter_not _
    omega
  have hm_eq : G.edgeFinset.card = eps_n + 2 * A2.card + Au.card + Av.card := by
    have h2m := G.sum_degrees_eq_twice_card_edges
    have hsum_S : ∑ v : V, G.degree v = ∑ v ∈ S, G.degree v := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro v _ hvS
      by_contra hne
      exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
    have hS1 := (Finset.add_sum_erase S (fun v => G.degree v) hu0S).symm
    have hS2 := (Finset.add_sum_erase (S.erase u₀) (fun v => G.degree v) hv0_er).symm
    change ∑ v ∈ S.erase u₀, G.degree v = G.degree v₀ + ∑ v ∈ R_S, G.degree v at hS2
    have hsum_RS : ∑ v ∈ R_S, G.degree v = 2 * A2.card + Au.card + Av.card := by
      rw [← hunion_RS, Finset.sum_union hdisj_2u_v, Finset.sum_union hdisj_2u]
      have hs1 : ∑ w ∈ A2, G.degree w = 2 * A2.card := by
        rw [Finset.sum_congr rfl hA2_deg, Finset.sum_const, smul_eq_mul, mul_comm]
      have hs2 : ∑ w ∈ Au, G.degree w = Au.card := by
        rw [Finset.sum_congr rfl hAu_deg, Finset.sum_const, smul_eq_mul, mul_one]
      have hs3 : ∑ w ∈ Av, G.degree w = Av.card := by
        rw [Finset.sum_congr rfl hAv_deg, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    omega
  have hsum_deg_sq : ∑ v : V, (G.degree v : ℝ) ^ 2 =
      (G.degree u₀ : ℝ) ^ 2 + (G.degree v₀ : ℝ) ^ 2 +
        4 * (A2.card : ℝ) + (Au.card : ℝ) + (Av.card : ℝ) := by
    have hsum_S : ∑ v : V, (G.degree v : ℝ) ^ 2 = ∑ v ∈ S, (G.degree v : ℝ) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro v _ hvS
      have hd0 : G.degree v = 0 := by
        by_contra hne
        exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
      simp [hd0]
    have hS1 := (Finset.add_sum_erase S (fun v => (G.degree v : ℝ) ^ 2) hu0S).symm
    have hS2 := (Finset.add_sum_erase (S.erase u₀) (fun v => (G.degree v : ℝ) ^ 2) hv0_er).symm
    change ∑ v ∈ S.erase u₀, (G.degree v : ℝ) ^ 2 =
      (G.degree v₀ : ℝ) ^ 2 + ∑ v ∈ R_S, (G.degree v : ℝ) ^ 2 at hS2
    have hsum_RS : ∑ v ∈ R_S, (G.degree v : ℝ) ^ 2 =
        4 * (A2.card : ℝ) + (Au.card : ℝ) + (Av.card : ℝ) := by
      rw [← hunion_RS, Finset.sum_union hdisj_2u_v, Finset.sum_union hdisj_2u]
      have hs1 : ∑ w ∈ A2, (G.degree w : ℝ) ^ 2 = 4 * (A2.card : ℝ) := by
        trans ∑ _w ∈ A2, (4 : ℝ)
        · refine Finset.sum_congr rfl fun w hw => by rw [hA2_deg w hw]; norm_num
        · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hs2 : ∑ w ∈ Au, (G.degree w : ℝ) ^ 2 = (Au.card : ℝ) := by
        trans ∑ _w ∈ Au, (1 : ℝ)
        · refine Finset.sum_congr rfl fun w hw => by rw [hAu_deg w hw]; norm_num
        · simp
      have hs3 : ∑ w ∈ Av, (G.degree w : ℝ) ^ 2 = (Av.card : ℝ) := by
        trans ∑ _w ∈ Av, (1 : ℝ)
        · refine Finset.sum_congr rfl fun w hw => by rw [hAv_deg w hw]; norm_num
        · simp
      linarith
    linarith

  -- Spectral setup on `W_5`:
  let b := hL.eigenvectorBasis
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let j0 : Fin (Fintype.card V) := ⟨0, by omega⟩
  let j1 : Fin (Fintype.card V) := ⟨1, by omega⟩
  let i0 := e j0
  let i1 := e j1
  have hj01 : j0 ≠ j1 := by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  have hi01 : i0 ≠ i1 := fun h => hj01 (e.injective h)
  have hlam0_eq : hL.eigenvalues i0 = lam0 := by
    change hL.eigenvalues₀ (e.symm (e j0)) = lam0; rw [e.symm_apply_apply]
  have hlam1_eq : hL.eigenvalues i1 = lam1 := by
    change hL.eigenvalues₀ (e.symm (e j1)) = lam1; rw [e.symm_apply_apply]
  have h01 : lam1 ≤ lam0 := hL.eigenvalues₀_antitone (show j0 ≤ j1 from Nat.zero_le 1)
  have hlam0_gt2 : 2 < hL.eigenvalues i0 := by rw [hlam0_eq]; linarith
  have hlam1_gt2' : 2 < hL.eigenvalues i1 := by rw [hlam1_eq]; exact hlam1_gt2
  have hlam0_ne : hL.eigenvalues i0 ≠ 0 := by linarith
  have hlam1_ne : hL.eigenvalues i1 ≠ 0 := by linarith

  have hk_pos : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  let inv_s : ℝ := (Real.sqrt (S.card : ℝ))⁻¹
  have hinv_sq : inv_s ^ 2 * (S.card : ℝ) = 1 := by
    dsimp [inv_s]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hk_pos), inv_mul_cancel₀ (ne_of_gt hk_pos)]
  let cS : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v => if v ∈ S then inv_s else 0)
  have hcS_inner_self : inner ℝ cS cS = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change ∑ v : V, (if v ∈ S then inv_s else 0) * (if v ∈ S then inv_s else 0) = 1
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · trans ∑ _v ∈ S, inv_s ^ 2
      · exact Finset.sum_congr rfl fun v hv => by simp [hv, pow_two]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hinv_sq]
    · intro v _ hvS; simp [hvS]
  have hcS_mul : (G.lapMatrix ℝ).mulVec cS.ofLp = 0 := by
    ext u
    rw [Pi.zero_apply, lap_mulVec_apply]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.degree_pos_iff_exists_adj u).mpr ⟨w, hadj⟩⟩
    have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.degree_pos_iff_exists_adj w).mpr ⟨u, hadj.symm⟩⟩
    change (if u ∈ S then inv_s else 0) - (if w ∈ S then inv_s else 0) = 0
    simp [huS, hwS]
  have heig_supp : ∀ i : V, hL.eigenvalues i ≠ 0 → ∀ v : V, v ∉ S → (b i).ofLp v = 0 := by
    intro i hne v hvS
    have hdeg0 : G.degree v = 0 := by
      by_contra hd0
      exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hd0⟩)
    have hempty : G.neighborFinset v = ∅ :=
      Finset.card_eq_zero.mp (by rw [G.card_neighborFinset_eq_degree, hdeg0])
    have hm1 : (G.lapMatrix ℝ).mulVec (b i).ofLp v = 0 := by
      rw [lap_mulVec_apply, hempty, Finset.sum_empty]
    have hm2 : (G.lapMatrix ℝ).mulVec (b i).ofLp v = hL.eigenvalues i * (b i).ofLp v := by
      simpa using congrArg (fun f => f v) (hL.mulVec_eigenvectorBasis i)
    rw [hm1] at hm2
    exact (mul_eq_zero.mp hm2.symm).resolve_left hne
  have heig_orth_cS : ∀ i : V, hL.eigenvalues i ≠ 0 → inner ℝ (b i) cS = 0 := by
    intro i hne
    have hsymm : (G.lapMatrix ℝ)ᵀ = G.lapMatrix ℝ := by simpa using hL.eq
    have hd1 : dotProduct cS.ofLp ((G.lapMatrix ℝ).mulVec (b i).ofLp) =
        hL.eigenvalues i * inner ℝ (b i) cS := by
      rw [hL.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hd2 : dotProduct cS.ofLp ((G.lapMatrix ℝ).mulVec (b i).ofLp) = 0 := by
      have hcomm : dotProduct cS.ofLp ((G.lapMatrix ℝ).mulVec (b i).ofLp) =
          dotProduct ((G.lapMatrix ℝ).mulVec cS.ofLp) (b i).ofLp := by
        simp only [dotProduct, Matrix.mulVec]
        trans ∑ v : V, ∑ w : V, cS.ofLp v * ((G.lapMatrix ℝ) v w * (b i).ofLp w)
        · refine Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => ?_
          have hvw : (G.lapMatrix ℝ) v w = (G.lapMatrix ℝ) w v := by
            simpa using congrFun (congrFun hsymm w) v
          rw [hvw]; ring
      rw [hcomm, hcS_mul, zero_dotProduct]
    rw [hd2] at hd1
    exact (mul_eq_zero.mp hd1.symm).resolve_left hne

  -- Orthogonality of `cS, b i0, b i1` to `devT A2, devT Au, devT Av`:
  have hA2_sub_S : A2 ⊆ S :=
    (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hAu_sub_S : Au ⊆ S :=
    (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hAv_sub_S : Av ⊆ S :=
    (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have hcS_orth_devT : ∀ (T : Finset V), T ⊆ S → ∀ x : V → ℝ, inner ℝ cS (devT T x) = 0 := by
    intro T hTS x
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ T)]
    · trans ∑ w ∈ T, (devT T x).ofLp w * inv_s
      · refine Finset.sum_congr rfl fun w hw => ?_
        have hwS : w ∈ S := hTS hw
        change (devT T x).ofLp w * (if w ∈ S then inv_s else 0) = _
        simp [hwS]
      · rw [← Finset.sum_mul, devT_sum_eq_zero T x, zero_mul]
    · intro v _ hvT
      have hz : (devT T x).ofLp v = 0 := by change (if v ∈ T then _ else 0) = 0; simp [hvT]
      rw [hz, zero_mul]
  have hi_gt2_orth_A2 : ∀ i : V, 2 < hL.eigenvalues i → ∀ x : V → ℝ, inner ℝ (b i) (devT A2 x) = 0 := by
    intro i hgt x
    have h0 := eig_inner_devT_eq G hA2_disj hA2_nb i x
    rw [Finset.card_pair huv] at h0
    change (hL.eigenvalues i - ((2 : ℕ) : ℝ)) * inner ℝ (b i) (devT A2 x) = 0 at h0
    have hne : hL.eigenvalues i - ((2 : ℕ) : ℝ) ≠ 0 := by norm_num; linarith
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hi_gt2_orth_Au : ∀ i : V, 2 < hL.eigenvalues i → ∀ x : V → ℝ, inner ℝ (b i) (devT Au x) = 0 := by
    intro i hgt x
    have h0 := eig_inner_devT_eq G hAu_disj hAu_nb i x
    rw [Finset.card_singleton] at h0
    change (hL.eigenvalues i - ((1 : ℕ) : ℝ)) * inner ℝ (b i) (devT Au x) = 0 at h0
    have hne : hL.eigenvalues i - ((1 : ℕ) : ℝ) ≠ 0 := by norm_num; linarith
    exact (mul_eq_zero.mp h0).resolve_left hne
  have hi_gt2_orth_Av : ∀ i : V, 2 < hL.eigenvalues i → ∀ x : V → ℝ, inner ℝ (b i) (devT Av x) = 0 := by
    intro i hgt x
    have h0 := eig_inner_devT_eq G hAv_disj hAv_nb i x
    rw [Finset.card_singleton] at h0
    change (hL.eigenvalues i - ((1 : ℕ) : ℝ)) * inner ℝ (b i) (devT Av x) = 0 at h0
    have hne : hL.eigenvalues i - ((1 : ℕ) : ℝ) ≠ 0 := by norm_num; linarith
    exact (mul_eq_zero.mp h0).resolve_left hne

  have hvar_i0_A2 : varT A2 (b i0).ofLp = 0 := by
    rw [← inner_toLp_devT]; exact hi_gt2_orth_A2 i0 hlam0_gt2 (b i0).ofLp
  have hvar_i1_A2 : varT A2 (b i1).ofLp = 0 := by
    rw [← inner_toLp_devT]; exact hi_gt2_orth_A2 i1 hlam1_gt2' (b i1).ofLp
  have hvar_i0_Au : varT Au (b i0).ofLp = 0 := by
    rw [← inner_toLp_devT]; exact hi_gt2_orth_Au i0 hlam0_gt2 (b i0).ofLp
  have hvar_i1_Au : varT Au (b i1).ofLp = 0 := by
    rw [← inner_toLp_devT]; exact hi_gt2_orth_Au i1 hlam1_gt2' (b i1).ofLp
  have hvar_i0_Av : varT Av (b i0).ofLp = 0 := by
    rw [← inner_toLp_devT]; exact hi_gt2_orth_Av i0 hlam0_gt2 (b i0).ofLp
  have hvar_i1_Av : varT Av (b i1).ofLp = 0 := by
    rw [← inner_toLp_devT]; exact hi_gt2_orth_Av i1 hlam1_gt2' (b i1).ofLp

  let q_S : V → ℝ := fun i =>
    (∑ v ∈ S, ((b i).ofLp v) ^ 2) - (inner ℝ (b i) cS) ^ 2 -
      (inner ℝ (b i) (b i0)) ^ 2 - (inner ℝ (b i) (b i1)) ^ 2
  let q_vc : V → ℝ := fun i =>
    q_S i - varT A2 (b i).ofLp - varT Au (b i).ofLp - varT Av (b i).ofLp

  have hq_vc_nonneg : ∀ i : V, 0 ≤ q_vc i := by
    intro i
    let pS : EuclideanSpace ℝ V := WithLp.toLp 2 (fun v => if v ∈ S then (b i).ofLp v else 0)
    have hpS_self : inner ℝ pS pS = ∑ v ∈ S, ((b i).ofLp v) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change ∑ v : V, (if v ∈ S then (b i).ofLp v else 0) * (if v ∈ S then (b i).ofLp v else 0) = _
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · exact Finset.sum_congr rfl fun v hv => by simp [hv, pow_two]
      · intro v _ hvS; simp [hvS]
    have hpS_inner : ∀ u : EuclideanSpace ℝ V, (∀ v : V, v ∉ S → u.ofLp v = 0) →
        inner ℝ pS u = inner ℝ (b i) u := by
      intro u hu_supp
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun v _ => ?_
      change u.ofLp v * (if v ∈ S then (b i).ofLp v else 0) = u.ofLp v * (b i).ofLp v
      by_cases hv : v ∈ S
      · simp [hv]
      · simp [hv, hu_supp v hv]
    have hcS_supp : ∀ v : V, v ∉ S → cS.ofLp v = 0 := fun v hv => by
      change (if v ∈ S then inv_s else 0) = 0; simp [hv]
    let aC := inner ℝ (b i) cS
    let a0 := inner ℝ (b i) (b i0)
    let a1 := inner ℝ (b i) (b i1)
    let r0 : EuclideanSpace ℝ V := aC • cS + a0 • b i0 + a1 • b i1
    have hqS_eq : inner ℝ (pS - r0) (pS - r0) = q_S i := by
      have hpC : inner ℝ pS cS = aC := hpS_inner cS hcS_supp
      have hp0 : inner ℝ pS (b i0) = a0 := hpS_inner (b i0) (heig_supp i0 hlam0_ne)
      have hp1 : inner ℝ pS (b i1) = a1 := hpS_inner (b i1) (heig_supp i1 hlam1_ne)
      have hb00 : inner ℝ (b i0) (b i0) = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i0, one_pow]
      have hb11 : inner ℝ (b i1) (b i1) = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i1, one_pow]
      have hb01 : inner ℝ (b i0) (b i1) = 0 := b.orthonormal.2 hi01
      have hb10 : inner ℝ (b i1) (b i0) = 0 := by rwa [real_inner_comm]
      have hb0C : inner ℝ (b i0) cS = 0 := heig_orth_cS i0 hlam0_ne
      have hbC0 : inner ℝ cS (b i0) = 0 := by rwa [real_inner_comm]
      have hb1C : inner ℝ (b i1) cS = 0 := heig_orth_cS i1 hlam1_ne
      have hbC1 : inner ℝ cS (b i1) = 0 := by rwa [real_inner_comm]
      have hCp : inner ℝ cS pS = aC := by rw [real_inner_comm, hpC]
      have h0p : inner ℝ (b i0) pS = a0 := by rw [real_inner_comm, hp0]
      have h1p : inner ℝ (b i1) pS = a1 := by rw [real_inner_comm, hp1]
      dsimp [r0, q_S]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        hpS_self, hpC, hp0, hp1, hCp, h0p, h1p, hcS_inner_self, hb00, hb11,
        hb01, hb10, hb0C, hbC0, hb1C, hbC1]
      ring
    let dA2 := devT A2 (b i).ofLp
    let dAu := devT Au (b i).ofLp
    let dAv := devT Av (b i).ofLp
    have hp_dA2 : inner ℝ pS dA2 = inner ℝ dA2 dA2 := by
      rw [hpS_inner dA2 (fun v hvS => by
        have hvT : v ∉ A2 := fun h => hvS (hA2_sub_S h)
        change (if v ∈ A2 then _ else 0) = 0; simp [hvT])]
      exact inner_toLp_devT A2 (b i).ofLp
    have hp_dAu : inner ℝ pS dAu = inner ℝ dAu dAu := by
      rw [hpS_inner dAu (fun v hvS => by
        have hvT : v ∉ Au := fun h => hvS (hAu_sub_S h)
        change (if v ∈ Au then _ else 0) = 0; simp [hvT])]
      exact inner_toLp_devT Au (b i).ofLp
    have hp_dAv : inner ℝ pS dAv = inner ℝ dAv dAv := by
      rw [hpS_inner dAv (fun v hvS => by
        have hvT : v ∉ Av := fun h => hvS (hAv_sub_S h)
        change (if v ∈ Av then _ else 0) = 0; simp [hvT])]
      exact inner_toLp_devT Av (b i).ofLp
    have hr0_dA2 : inner ℝ r0 dA2 = 0 := by
      dsimp [r0, dA2]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        hcS_orth_devT A2 hA2_sub_S, hi_gt2_orth_A2 i0 hlam0_gt2, hi_gt2_orth_A2 i1 hlam1_gt2']
      ring
    have hr0_dAu : inner ℝ r0 dAu = 0 := by
      dsimp [r0, dAu]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        hcS_orth_devT Au hAu_sub_S, hi_gt2_orth_Au i0 hlam0_gt2, hi_gt2_orth_Au i1 hlam1_gt2']
      ring
    have hr0_dAv : inner ℝ r0 dAv = 0 := by
      dsimp [r0, dAv]
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real,
        hcS_orth_devT Av hAv_sub_S, hi_gt2_orth_Av i0 hlam0_gt2, hi_gt2_orth_Av i1 hlam1_gt2']
      ring
    have hs1 := inner_sub_orth_step pS dA2 r0 hp_dA2 hr0_dA2
    have hs2 := inner_sub_orth_step pS dAu (dA2 + r0) hp_dAu (by
      rw [inner_add_left, inner_devT_disjoint hdisj_2u, hr0_dAu, add_zero])
    have hs3 := inner_sub_orth_step pS dAv (dAu + (dA2 + r0)) hp_dAv (by
      rw [inner_add_left, inner_add_left, inner_devT_disjoint hdisj_uv,
        inner_devT_disjoint hdisj_2v, hr0_dAv]; ring)
    have hnn : 0 ≤ inner ℝ (pS - (dAv + (dAu + (dA2 + r0))))
        (pS - (dAv + (dAu + (dA2 + r0)))) := real_inner_self_nonneg
    dsimp [q_vc, varT, dA2, dAu, dAv] at hs1 hs2 hs3 hnn ⊢
    linarith

  have hq_S_le_one : ∀ i : V, q_S i ≤ 1 := by
    intro i
    have hle : ∑ v ∈ S, ((b i).ofLp v) ^ 2 ≤ 1 := by
      calc
        ∑ v ∈ S, ((b i).ofLp v) ^ 2 ≤ ∑ v : V, ((b i).ofLp v) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun v => sq_nonneg _
        _ = 1 := by
          have hn := b.orthonormal.1 i
          have hsq : ‖b i‖ ^ 2 = 1 := by rw [hn]; ring
          rw [EuclideanSpace.norm_sq_eq] at hsq
          simpa [Real.norm_eq_abs, sq_abs] using hsq
    dsimp [q_S]
    nlinarith [sq_nonneg (inner ℝ (b i) cS), sq_nonneg (inner ℝ (b i) (b i0)),
      sq_nonneg (inner ℝ (b i) (b i1))]

  have hnorm_S_of_ne : ∀ i : V, hL.eigenvalues i ≠ 0 → ∑ v ∈ S, ((b i).ofLp v) ^ 2 = 1 := by
    intro i hne
    have hall : ∑ v : V, ((b i).ofLp v) ^ 2 = 1 := by
      have hn := b.orthonormal.1 i
      have hsq : ‖b i‖ ^ 2 = 1 := by rw [hn]; ring
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    rw [← hall, Finset.sum_subset (Finset.subset_univ S)]
    intro v _ hvS
    rw [heig_supp i hne v hvS]; ring

  have hq_S_i0 : q_S i0 = 0 := by
    have h1 := hnorm_S_of_ne i0 hlam0_ne
    have h2 := heig_orth_cS i0 hlam0_ne
    have h3 : inner ℝ (b i0) (b i0) = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i0, one_pow]
    have h4 : inner ℝ (b i0) (b i1) = 0 := b.orthonormal.2 hi01
    dsimp [q_S]; rw [h1, h2, h3, h4]; ring
  have hq_S_i1 : q_S i1 = 0 := by
    have h1 := hnorm_S_of_ne i1 hlam1_ne
    have h2 := heig_orth_cS i1 hlam1_ne
    have h3 : inner ℝ (b i1) (b i0) = 0 := b.orthonormal.2 hi01.symm
    have h4 : inner ℝ (b i1) (b i1) = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i1, one_pow]
    dsimp [q_S]; rw [h1, h2, h3, h4]; ring

  let R_idx : Finset V := (Finset.univ.erase i0).erase i1
  have hi1_mem_er0 : i1 ∈ Finset.univ.erase i0 :=
    Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩

  have hsum_var_R_A2 : ∑ i ∈ R_idx, varT A2 (b i).ofLp =
      if A2.Nonempty then (A2.card : ℝ) - 1 else 0 := by
    have h1 := Finset.add_sum_erase (Finset.univ.erase i0) (fun i => varT A2 (b i).ofLp) hi1_mem_er0
    have h2 := Finset.add_sum_erase Finset.univ (fun i => varT A2 (b i).ofLp) (Finset.mem_univ i0)
    change varT A2 (b i1).ofLp + ∑ i ∈ R_idx, varT A2 (b i).ofLp = _ at h1
    rw [sum_eigvec_varT hL A2, hvar_i0_A2] at h2
    rw [hvar_i1_A2] at h1
    linarith
  have hsum_var_R_Au : ∑ i ∈ R_idx, varT Au (b i).ofLp =
      if Au.Nonempty then (Au.card : ℝ) - 1 else 0 := by
    have h1 := Finset.add_sum_erase (Finset.univ.erase i0) (fun i => varT Au (b i).ofLp) hi1_mem_er0
    have h2 := Finset.add_sum_erase Finset.univ (fun i => varT Au (b i).ofLp) (Finset.mem_univ i0)
    change varT Au (b i1).ofLp + ∑ i ∈ R_idx, varT Au (b i).ofLp = _ at h1
    rw [sum_eigvec_varT hL Au, hvar_i0_Au] at h2
    rw [hvar_i1_Au] at h1
    linarith
  have hsum_var_R_Av : ∑ i ∈ R_idx, varT Av (b i).ofLp =
      if Av.Nonempty then (Av.card : ℝ) - 1 else 0 := by
    have h1 := Finset.add_sum_erase (Finset.univ.erase i0) (fun i => varT Av (b i).ofLp) hi1_mem_er0
    have h2 := Finset.add_sum_erase Finset.univ (fun i => varT Av (b i).ofLp) (Finset.mem_univ i0)
    change varT Av (b i1).ofLp + ∑ i ∈ R_idx, varT Av (b i).ofLp = _ at h1
    rw [sum_eigvec_varT hL Av, hvar_i0_Av] at h2
    rw [hvar_i1_Av] at h1
    linarith

  have hqS_rest_mul : ∀ i ∈ R_idx, hL.eigenvalues i * q_S i = hL.eigenvalues i := by
    intro i hi
    have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    by_cases hne : hL.eigenvalues i = 0
    · simp [hne]
    · have h1 := hnorm_S_of_ne i hne
      have h2 := heig_orth_cS i hne
      have h3 : inner ℝ (b i) (b i0) = 0 := b.orthonormal.2 hi0
      have h4 : inner ℝ (b i) (b i1) = 0 := b.orthonormal.2 hi1
      have hqi : q_S i = 1 := by dsimp [q_S]; rw [h1, h2, h3, h4]; ring
      rw [hqi, mul_one]

  have heig_q_vc : ∀ i ∈ R_idx, hL.eigenvalues i * q_vc i =
      hL.eigenvalues i - 2 * varT A2 (b i).ofLp - varT Au (b i).ofLp - varT Av (b i).ofLp := by
    intro i hi
    have hmA2 := (eig_mul_varT_eq G hA2_disj hA2_nb i).1
    rw [Finset.card_pair huv] at hmA2
    change hL.eigenvalues i * varT A2 (b i).ofLp = ((2 : ℕ) : ℝ) * varT A2 (b i).ofLp at hmA2
    have hmAu := (eig_mul_varT_eq G hAu_disj hAu_nb i).1
    rw [Finset.card_singleton] at hmAu
    change hL.eigenvalues i * varT Au (b i).ofLp = ((1 : ℕ) : ℝ) * varT Au (b i).ofLp at hmAu
    have hmAv := (eig_mul_varT_eq G hAv_disj hAv_nb i).1
    rw [Finset.card_singleton] at hmAv
    change hL.eigenvalues i * varT Av (b i).ofLp = ((1 : ℕ) : ℝ) * varT Av (b i).ofLp at hmAv
    dsimp [q_vc]
    rw [mul_sub, mul_sub, mul_sub, hqS_rest_mul i hi, hmA2, hmAu, hmAv]
    norm_num

  have hsum_eig_all : ∑ i : V, hL.eigenvalues i = 2 * (G.edgeFinset.card : ℝ) := by
    have h0 := OMA.R_wp_brouwer_s_conjecture_R1.brouwer_sum_eigenvalues₀_eq_twice_edges G
    rw [← h0]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

  have hsum_eig_R : ∑ i ∈ R_idx, hL.eigenvalues i =
      2 * (G.edgeFinset.card : ℝ) - lam0 - lam1 := by
    have h1 := Finset.add_sum_erase (Finset.univ.erase i0) (fun i => hL.eigenvalues i) hi1_mem_er0
    have h2 := Finset.add_sum_erase Finset.univ (fun i => hL.eigenvalues i) (Finset.mem_univ i0)
    change hL.eigenvalues i1 + ∑ i ∈ R_idx, hL.eigenvalues i = _ at h1
    rw [hlam0_eq] at h2
    rw [hlam1_eq] at h1
    linarith

  have hsum_eig_qvc : ∑ i ∈ R_idx, hL.eigenvalues i * q_vc i =
      2 * (G.edgeFinset.card : ℝ) - lam0 - lam1 -
        2 * (if A2.Nonempty then (A2.card : ℝ) - 1 else 0) -
        (if Au.Nonempty then (Au.card : ℝ) - 1 else 0) -
        (if Av.Nonempty then (Av.card : ℝ) - 1 else 0) := by
    rw [Finset.sum_congr rfl heig_q_vc]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_eig_R,
      hsum_var_R_A2, hsum_var_R_Au, hsum_var_R_Av]

  -- Check `eps_n ≤ Au.card` (from `hno_cone v₀`) and `Au.card ≤ Av.card` (from `hdeg_uv`):
  have hno_cone_v0 : G.degree v₀ + 1 < S.card := hno_cone v₀
  have heps_le_ku : eps_n ≤ Au.card := by omega
  have hku_le_kv : Au.card ≤ Av.card := by omega
  have heps_le1 : eps_n ≤ 1 := by dsimp [eps_n]; split_ifs <;> omega

  -- Split into degenerate (`A2 = ∅ ∨ Au = ∅ ∨ Av = ∅`) vs nondegenerate (`1 ≤ k2, ku, kv`):
  by_cases hdeg_case : A2.card = 0 ∨ Au.card = 0 ∨ Av.card = 0
  · have hsum_nn : 0 ≤ ∑ i ∈ R_idx, hL.eigenvalues i * q_vc i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (lap_eigenvalues_nonneg G i) (hq_vc_nonneg i)
    rw [hsum_eig_qvc] at hsum_nn
    -- Convert `if T.Nonempty then (T.card : ℝ) - 1 else 0` to `((T.card - 1 : ℕ) : ℝ)`:
    have hc_nat : ∀ T : Finset V,
        (if T.Nonempty then (T.card : ℝ) - 1 else 0) = ((T.card - 1 : ℕ) : ℝ) := by
      intro T
      by_cases hne : T.Nonempty
      · have hpos : 1 ≤ T.card := Finset.Nonempty.card_pos hne
        simp [hne, Nat.cast_sub hpos]
      · have hemp : T.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        simp [hne, hemp]
    rw [hc_nat A2, hc_nat Au, hc_nat Av] at hsum_nn
    have hnat_bound : 2 * G.edgeFinset.card ≤
        G.edgeFinset.card + 3 + 2 * (A2.card - 1) + (Au.card - 1) + (Av.card - 1) := by
      omega
    have hreal_bound : 2 * (G.edgeFinset.card : ℝ) ≤
        (G.edgeFinset.card : ℝ) + 3 + 2 * ((A2.card - 1 : ℕ) : ℝ) +
          ((Au.card - 1 : ℕ) : ℝ) + ((Av.card - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat_bound
    linarith
  · -- Nondegenerate VC2: `1 ≤ A2.card`, `1 ≤ Au.card`, `1 ≤ Av.card`!
    have hk2_1 : 1 ≤ A2.card := by omega
    have hku_1 : 1 ≤ Au.card := by omega
    have hkv_1 : 1 ≤ Av.card := by omega
    have hA2_ne : A2.Nonempty := Finset.card_pos.mp (by omega)
    have hAu_ne : Au.Nonempty := Finset.card_pos.mp (by omega)
    have hAv_ne : Av.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_qS_all : ∑ i : V, q_S i = (S.card : ℝ) - 3 := by
      have hs1 : ∑ i : V, ∑ v ∈ S, ((b i).ofLp v) ^ 2 = (S.card : ℝ) := by
        rw [Finset.sum_comm]
        trans ∑ _v ∈ S, (1 : ℝ)
        · exact Finset.sum_congr rfl fun v _ => sum_eigvec_apply_sq hL v
        · simp
      have hsC : ∑ i : V, (inner ℝ (b i) cS) ^ 2 = 1 := by
        have hp := b.sum_sq_norm_inner_right cS
        have hn : ‖cS‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hcS_inner_self]
        simpa [Real.norm_eq_abs, sq_abs, hn] using hp
      have hs0 : ∑ i : V, (inner ℝ (b i) (b i0)) ^ 2 = 1 := by
        have hp := b.sum_sq_norm_inner_right (b i0)
        have hn : ‖b i0‖ ^ 2 = 1 := by rw [b.orthonormal.1 i0]; ring
        simpa [Real.norm_eq_abs, sq_abs, hn] using hp
      have hs1' : ∑ i : V, (inner ℝ (b i) (b i1)) ^ 2 = 1 := by
        have hp := b.sum_sq_norm_inner_right (b i1)
        have hn : ‖b i1‖ ^ 2 = 1 := by rw [b.orthonormal.1 i1]; ring
        simpa [Real.norm_eq_abs, sq_abs, hn] using hp
      dsimp [q_S]
      simp only [Finset.sum_sub_distrib, hs1, hsC, hs0, hs1']
      ring
    have hsum_qS_R : ∑ i ∈ R_idx, q_S i = (S.card : ℝ) - 3 := by
      have h1 := Finset.add_sum_erase (Finset.univ.erase i0) q_S hi1_mem_er0
      have h2 := Finset.add_sum_erase Finset.univ q_S (Finset.mem_univ i0)
      change q_S i1 + ∑ i ∈ R_idx, q_S i = _ at h1
      linarith
    have hS_real : (S.card : ℝ) = (A2.card : ℝ) + (Au.card : ℝ) + (Av.card : ℝ) + 2 := by
      exact_mod_cast hS_card
    have hsum_qvc_R : ∑ i ∈ R_idx, q_vc i = 2 := by
      dsimp [q_vc]
      simp only [Finset.sum_sub_distrib, hsum_qS_R, hsum_var_R_A2, hsum_var_R_Au, hsum_var_R_Av,
        if_pos hA2_ne, if_pos hAu_ne, if_pos hAv_ne, hS_real]
      ring
    have heig_sq_qvc : ∀ i ∈ R_idx, (hL.eigenvalues i) ^ 2 * q_vc i ≤
        (hL.eigenvalues i) ^ 2 - 4 * varT A2 (b i).ofLp -
          varT Au (b i).ofLp - varT Av (b i).ofLp := by
      intro i _
      have hmA2 := (eig_mul_varT_eq G hA2_disj hA2_nb i).2
      rw [Finset.card_pair huv] at hmA2
      change (hL.eigenvalues i) ^ 2 * varT A2 (b i).ofLp = ((2 : ℕ) : ℝ) ^ 2 * varT A2 (b i).ofLp at hmA2
      have hmAu := (eig_mul_varT_eq G hAu_disj hAu_nb i).2
      rw [Finset.card_singleton] at hmAu
      change (hL.eigenvalues i) ^ 2 * varT Au (b i).ofLp = ((1 : ℕ) : ℝ) ^ 2 * varT Au (b i).ofLp at hmAu
      have hmAv := (eig_mul_varT_eq G hAv_disj hAv_nb i).2
      rw [Finset.card_singleton] at hmAv
      change (hL.eigenvalues i) ^ 2 * varT Av (b i).ofLp = ((1 : ℕ) : ℝ) ^ 2 * varT Av (b i).ofLp at hmAv
      have hq1 : (hL.eigenvalues i) ^ 2 * q_S i ≤ (hL.eigenvalues i) ^ 2 := by
        nlinarith [hq_S_le_one i, sq_nonneg (hL.eigenvalues i)]
      dsimp [q_vc]
      rw [mul_sub, mul_sub, mul_sub, hmA2, hmAu, hmAv]
      norm_num at *
      linarith
    have hsum_sq_R_base : ∑ i ∈ R_idx, (hL.eigenvalues i) ^ 2 =
        (∑ v : V, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) - lam0 ^ 2 - lam1 ^ 2 := by
      have hall := lap_sum_eigenvalues_sq G
      have h1 := Finset.add_sum_erase (Finset.univ.erase i0) (fun i => (hL.eigenvalues i) ^ 2) hi1_mem_er0
      have h2 := Finset.add_sum_erase Finset.univ (fun i => (hL.eigenvalues i) ^ 2) (Finset.mem_univ i0)
      change (hL.eigenvalues i1) ^ 2 + ∑ i ∈ R_idx, (hL.eigenvalues i) ^ 2 = _ at h1
      rw [hlam0_eq] at h2
      rw [hlam1_eq] at h1
      linarith
    have hsum_sq_qvc : ∑ i ∈ R_idx, (hL.eigenvalues i) ^ 2 * q_vc i ≤
        (∑ v : V, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) - lam0 ^ 2 - lam1 ^ 2 -
          4 * ((A2.card : ℝ) - 1) - ((Au.card : ℝ) - 1) - ((Av.card : ℝ) - 1) := by
      have hle := Finset.sum_le_sum heig_sq_qvc
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_sq_R_base,
        hsum_var_R_A2, hsum_var_R_Au, hsum_var_R_Av, if_pos hA2_ne, if_pos hAu_ne, if_pos hAv_ne] at hle
      exact hle
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq R_idx
      (fun i => hL.eigenvalues i * Real.sqrt (q_vc i)) (fun i => Real.sqrt (q_vc i))
    have hlhs_cs : (∑ i ∈ R_idx, (hL.eigenvalues i * Real.sqrt (q_vc i)) * Real.sqrt (q_vc i)) =
        ∑ i ∈ R_idx, hL.eigenvalues i * q_vc i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Real.mul_self_sqrt (hq_vc_nonneg i)]
    have hrhs1 : ∑ i ∈ R_idx, (hL.eigenvalues i * Real.sqrt (q_vc i)) ^ 2 =
        ∑ i ∈ R_idx, (hL.eigenvalues i) ^ 2 * q_vc i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hq_vc_nonneg i)]
    have hrhs2 : ∑ i ∈ R_idx, (Real.sqrt (q_vc i)) ^ 2 = 2 := by
      rw [← hsum_qvc_R]
      exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hq_vc_nonneg i)
    rw [hlhs_cs, hrhs1, hrhs2] at hcs
    -- Apply `vc2_real_contradiction`:
    let a : ℝ := (A2.card : ℝ) - 1
    let b_v : ℝ := (Au.card : ℝ) - 1
    let c_v : ℝ := (Av.card : ℝ) - 1
    let eps_r : ℝ := (eps_n : ℝ)
    have ha : 0 ≤ a := by
      have h1 : (1 : ℝ) ≤ (A2.card : ℝ) := by exact_mod_cast hk2_1
      dsimp [a]; linarith
    have hb_v : 0 ≤ b_v := by
      have h1 : (1 : ℝ) ≤ (Au.card : ℝ) := by exact_mod_cast hku_1
      dsimp [b_v]; linarith
    have hbc_v : b_v ≤ c_v := by
      have h1 : (Au.card : ℝ) ≤ (Av.card : ℝ) := by exact_mod_cast hku_le_kv
      dsimp [b_v, c_v]; linarith
    have heps_or : eps_r = 0 ∨ eps_r = 1 := by
      dsimp [eps_r, eps_n]; split_ifs
      · exact Or.inr (by norm_num)
      · exact Or.inl (by norm_num)
    have hdu_r : (G.degree u₀ : ℝ) = eps_r + (1 + a) + (1 + b_v) := by
      have : (G.degree u₀ : ℝ) = (eps_n : ℝ) + (A2.card : ℝ) + (Au.card : ℝ) := by exact_mod_cast hdu0_eq
      dsimp [eps_r, a, b_v]; linarith
    have hdv_r : (G.degree v₀ : ℝ) = eps_r + (1 + a) + (1 + c_v) := by
      have : (G.degree v₀ : ℝ) = (eps_n : ℝ) + (A2.card : ℝ) + (Av.card : ℝ) := by exact_mod_cast hdv0_eq
      dsimp [eps_r, a, c_v]; linarith
    have hm_r : (G.edgeFinset.card : ℝ) = eps_r + 2 * (1 + a) + (1 + b_v) + (1 + c_v) := by
      have : (G.edgeFinset.card : ℝ) = (eps_n : ℝ) + 2 * (A2.card : ℝ) + (Au.card : ℝ) + (Av.card : ℝ) := by
        exact_mod_cast hm_eq
      dsimp [eps_r, a, b_v, c_v]; linarith
    have hlam0_lo : eps_r + (1 + a) + (1 + c_v) + 1 ≤ lam0 := by
      rw [← hdv_r]
      exact deg_add_one_le_lam0 G (by omega) v₀ hv0_pos
    have hT1 : ∑ i ∈ R_idx, hL.eigenvalues i * q_vc i =
        (eps_r + 2 * (1 + a) + (1 + b_v) + (1 + c_v) + eps_r + 4) - lam0 - lam1 := by
      rw [hsum_eig_qvc, if_pos hA2_ne, if_pos hAu_ne, if_pos hAv_ne, hm_r]
      dsimp [a, b_v, c_v]; ring
    have hT2_eq : (∑ v : V, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) - lam0 ^ 2 - lam1 ^ 2 -
          4 * ((A2.card : ℝ) - 1) - ((Au.card : ℝ) - 1) - ((Av.card : ℝ) - 1) =
        (eps_r + (1 + a) + (1 + b_v)) ^ 2 + (eps_r + (1 + a) + (1 + c_v)) ^ 2 +
          4 * (1 + a) + (1 + b_v) + (1 + c_v) + 2 * (eps_r + 2 * (1 + a) + (1 + b_v) + (1 + c_v)) -
          4 * a - b_v - c_v - lam0 ^ 2 - lam1 ^ 2 := by
      rw [hsum_deg_sq, hdu_r, hdv_r, hm_r]
      dsimp [a, b_v, c_v]; ring
    have hT2_le : ∑ i ∈ R_idx, (hL.eigenvalues i) ^ 2 * q_vc i ≤
        (eps_r + (1 + a) + (1 + b_v)) ^ 2 + (eps_r + (1 + a) + (1 + c_v)) ^ 2 +
          4 * (1 + a) + (1 + b_v) + (1 + c_v) + 2 * (eps_r + 2 * (1 + a) + (1 + b_v) + (1 + c_v)) -
          4 * a - b_v - c_v - lam0 ^ 2 - lam1 ^ 2 := by
      rw [← hT2_eq]; exact hsum_sq_qvc
    have hcs_final : ((eps_r + 2 * (1 + a) + (1 + b_v) + (1 + c_v) + eps_r + 4) - lam0 - lam1) ^ 2 ≤
        2 * ((eps_r + (1 + a) + (1 + b_v)) ^ 2 + (eps_r + (1 + a) + (1 + c_v)) ^ 2 +
          4 * (1 + a) + (1 + b_v) + (1 + c_v) + 2 * (eps_r + 2 * (1 + a) + (1 + b_v) + (1 + c_v)) -
          4 * a - b_v - c_v - lam0 ^ 2 - lam1 ^ 2) := by
      rw [hT1] at hcs
      have hm2 := mul_le_mul_of_nonneg_left hT2_le (by norm_num : (0 : ℝ) ≤ 2)
      have hcomm : (∑ i ∈ R_idx, (hL.eigenvalues i) ^ 2 * q_vc i) * 2 =
          2 * ∑ i ∈ R_idx, (hL.eigenvalues i) ^ 2 * q_vc i := by ring
      linarith only [hcs, hm2, hcomm]
    have hres := vc2_real_contradiction a b_v c_v eps_r lam0 lam1 ha hb_v hbc_v heps_or h01 hlam0_lo hcs_final
    rw [hm_r]
    exact hres

lemma non_vc2_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV4 : 4 ≤ Fintype.card V) (hm4 : 4 ≤ G.edgeFinset.card)
    (hk5 : 5 ≤ (Finset.univ.filter fun v : V => 0 < G.degree v).card)
    (hm_sparse : G.edgeFinset.card ≤ 2 * (Finset.univ.filter fun v : V => 0 < G.degree v).card - 4)
    (hlam1_pos : 0 < (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨1, by omega⟩)
    (hno_cone : ∀ v : V, G.degree v + 1 < (Finset.univ.filter fun u : V => 0 < G.degree u).card)
    (hno_star : ∀ v : V, G.degree v + 1 < G.edgeFinset.card)
    (hnot_vc2 : ¬ ∃ u₀ v₀ : V, u₀ ≠ v₀ ∧ ∀ a b : V, G.Adj a b → a = u₀ ∨ a = v₀ ∨ b = u₀ ∨ b = v₀) :
    (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨0, by omega⟩ +
      (G.isHermitian_lapMatrix (R := ℝ)).eigenvalues₀ ⟨1, by omega⟩ ≤
        (G.edgeFinset.card : ℝ) + 3 := by
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  let S := Finset.univ.filter fun v : V => 0 < G.degree v
  have hk5' : 5 ≤ S.card := hk5
  obtain ⟨v1, hv1S, hv1_max⟩ := S.exists_max_image (fun v => G.degree v) (Finset.card_pos.mp (by omega))
  let S1 := S.erase v1
  have hS1_card : S1.card = S.card - 1 := Finset.card_erase_of_mem hv1S
  obtain ⟨v2, hv2S1, hv2_max⟩ := S1.exists_max_image (fun v => G.degree v) (Finset.card_pos.mp (by omega))
  have hv21 : v2 ≠ v1 := (Finset.mem_erase.mp hv2S1).1
  have hv12 : v1 ≠ v2 := hv21.symm
  have hv2S : v2 ∈ S := (Finset.mem_erase.mp hv2S1).2
  let S2 := S1.erase v2
  have hS2_card : S2.card = S.card - 2 := by
    have := Finset.card_erase_of_mem hv2S1
    change S2.card = S1.card - 1 at this
    omega
  obtain ⟨v3, hv3S2, hv3_max⟩ := S2.exists_max_image (fun v => G.degree v) (Finset.card_pos.mp (by omega))
  have hv32 : v3 ≠ v2 := (Finset.mem_erase.mp hv3S2).1
  have hv3S1 : v3 ∈ S1 := (Finset.mem_erase.mp hv3S2).2
  have hv31 : v3 ≠ v1 := (Finset.mem_erase.mp hv3S1).1
  have hv3S : v3 ∈ S := (Finset.mem_erase.mp hv3S1).2
  let R3 := S2.erase v3
  have hR3_card : R3.card = S.card - 3 := by
    have := Finset.card_erase_of_mem hv3S2
    change R3.card = S2.card - 1 at this
    omega

  -- Degree bounds on `v1, v2, v3` and `R3`:
  have hd3_pos : 1 ≤ G.degree v3 := (Finset.mem_filter.mp hv3S).2
  have hd32 : G.degree v3 ≤ G.degree v2 := hv2_max v3 hv3S1
  have hd21 : G.degree v2 ≤ G.degree v1 := hv1_max v2 hv2S
  have hd1_pos : 1 ≤ G.degree v1 := (Finset.mem_filter.mp hv1S).2
  have hd1_cone : G.degree v1 + 2 ≤ S.card := by
    have h := hno_cone v1; change G.degree v1 + 1 < S.card at h; omega
  have hd1_star : G.degree v1 + 2 ≤ G.edgeFinset.card := by have := hno_star v1; omega

  -- Non-VC2 gives an edge disjoint from `{v1, v2}`, hence `deg v1 + deg v2 ≤ m`:
  have hd12_le_m : G.degree v1 + G.degree v2 ≤ G.edgeFinset.card := by
    have hex : ∃ a b : V, G.Adj a b ∧ a ≠ v1 ∧ a ≠ v2 ∧ b ≠ v1 ∧ b ≠ v2 := by
      by_contra hall
      refine hnot_vc2 ⟨v1, v2, hv12, fun a b hab => ?_⟩
      by_contra hnone
      exact hall ⟨a, b, hab,
        fun h => hnone (Or.inl h),
        fun h => hnone (Or.inr (Or.inl h)),
        fun h => hnone (Or.inr (Or.inr (Or.inl h))),
        fun h => hnone (Or.inr (Or.inr (Or.inr h)))⟩
    rcases hex with ⟨a, b, hab, hau, hav, hbu, hbv⟩
    exact deg_add_deg_le_edges_of_not_vc2 G hv12 hab hau hav hbu hbv

  -- Subset incidence on `{v1, v2, v3}` gives `deg v1 + deg v2 + deg v3 ≤ m + 3`:
  have hv1_not23 : v1 ∉ ({v2, v3} : Finset V) := by
    simp [hv12, hv31.symm]
  have hv2_not3 : v2 ∉ ({v3} : Finset V) := by
    simp [hv32.symm]
  have hd123_le_m3 : G.degree v1 + G.degree v2 + G.degree v3 ≤ G.edgeFinset.card + 3 := by
    have hsub3 := sum_deg_subset_le_edges_add_choose_two G ({v1, v2, v3} : Finset V)
    have hcard3 : ({v1, v2, v3} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem hv1_not23, Finset.card_insert_of_notMem hv2_not3, Finset.card_singleton]
    have hsum3 : ∑ u ∈ ({v1, v2, v3} : Finset V), G.degree u =
        G.degree v1 + G.degree v2 + G.degree v3 := by
      rw [Finset.sum_insert hv1_not23, Finset.sum_insert hv2_not3, Finset.sum_singleton]
      omega
    rw [hsum3, hcard3] at hsub3
    have hc32 : Nat.choose 3 2 = 3 := by decide
    omega

  -- Subset incidence on `{v1, v2, v3, w}` for each `w ∈ R3`:
  have hw_bounds : ∀ w ∈ R3, 1 ≤ G.degree w ∧ G.degree w ≤ G.degree v3 ∧
      G.degree v1 + G.degree v2 + G.degree v3 + G.degree w ≤ G.edgeFinset.card + 6 := by
    intro w hw
    have hw3 : w ≠ v3 := (Finset.mem_erase.mp hw).1
    have hwS2 : w ∈ S2 := (Finset.mem_erase.mp hw).2
    have hw2 : w ≠ v2 := (Finset.mem_erase.mp hwS2).1
    have hwS1 : w ∈ S1 := (Finset.mem_erase.mp hwS2).2
    have hw1 : w ≠ v1 := (Finset.mem_erase.mp hwS1).1
    have hwS : w ∈ S := (Finset.mem_erase.mp hwS1).2
    have h1 : 1 ≤ G.degree w := (Finset.mem_filter.mp hwS).2
    have h2 : G.degree w ≤ G.degree v3 := hv3_max w hwS2
    have hw_not123 : w ∉ ({v1, v2, v3} : Finset V) := by simp [hw1, hw2, hw3]
    have hsub4 := sum_deg_subset_le_edges_add_choose_two G (Insert.insert w ({v1, v2, v3} : Finset V))
    have hcard4 : (Insert.insert w ({v1, v2, v3} : Finset V)).card = 4 := by
      rw [Finset.card_insert_of_notMem hw_not123, Finset.card_insert_of_notMem hv1_not23,
        Finset.card_insert_of_notMem hv2_not3, Finset.card_singleton]
    have hsum4 : ∑ u ∈ Insert.insert w ({v1, v2, v3} : Finset V), G.degree u =
        G.degree v1 + G.degree v2 + G.degree v3 + G.degree w := by
      rw [Finset.sum_insert hw_not123, Finset.sum_insert hv1_not23,
        Finset.sum_insert hv2_not3, Finset.sum_singleton]
      omega
    rw [hsum4, hcard4] at hsub4
    have hc42 : Nat.choose 4 2 = 6 := by decide
    refine ⟨h1, h2, by omega⟩

  -- Degree sums over `S` and `R3`:
  have h2m_sum_S : ∑ v ∈ S, G.degree v = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    rw [Finset.sum_subset (Finset.subset_univ S)]
    intro v _ hvS
    by_contra hne
    exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
  have hk_le_2m : S.card ≤ 2 * G.edgeFinset.card := by
    rw [← h2m_sum_S]
    calc
      S.card = ∑ _v ∈ S, 1 := by simp
      _ ≤ ∑ v ∈ S, G.degree v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
  have h2m_le_kd1 : 2 * G.edgeFinset.card ≤ S.card * G.degree v1 := by
    rw [← h2m_sum_S]
    calc
      ∑ v ∈ S, G.degree v ≤ ∑ _v ∈ S, G.degree v1 := Finset.sum_le_sum hv1_max
      _ = S.card * G.degree v1 := by rw [Finset.sum_const, smul_eq_mul]

  have hsum_R3_deg : G.degree v1 + G.degree v2 + G.degree v3 + ∑ w ∈ R3, G.degree w =
      2 * G.edgeFinset.card := by
    have h1 := Finset.add_sum_erase S (fun v => G.degree v) hv1S
    have h2 := Finset.add_sum_erase S1 (fun v => G.degree v) hv2S1
    have h3 := Finset.add_sum_erase S2 (fun v => G.degree v) hv3S2
    change G.degree v1 + ∑ v ∈ S1, G.degree v = _ at h1
    change G.degree v2 + ∑ v ∈ S2, G.degree v = _ at h2
    change G.degree v3 + ∑ v ∈ R3, G.degree v = _ at h3
    omega
  have hR3_sum_lo : S.card - 3 ≤ ∑ w ∈ R3, G.degree w := by
    rw [← hR3_card]
    calc
      R3.card = ∑ _w ∈ R3, 1 := by simp
      _ ≤ ∑ w ∈ R3, G.degree w := Finset.sum_le_sum fun w hw => (hw_bounds w hw).1

  -- Cast everything to `ℝ` and bound `∑ deg^2`:
  let k : ℝ := S.card
  let m : ℝ := G.edgeFinset.card
  let d1 : ℝ := G.degree v1
  let d2 : ℝ := G.degree v2
  let d3 : ℝ := G.degree v3
  let B : ℝ := min d3 (m + 6 - d1 - d2 - d3)
  let lam0 : ℝ := hL.eigenvalues₀ ⟨0, by omega⟩
  let lam1 : ℝ := hL.eigenvalues₀ ⟨1, by omega⟩
  have hw_real_B : ∀ w ∈ R3, 1 ≤ (G.degree w : ℝ) ∧ (G.degree w : ℝ) ≤ B := by
    intro w hw
    rcases hw_bounds w hw with ⟨h1, h2, h3⟩
    have h1r : (1 : ℝ) ≤ G.degree w := by exact_mod_cast h1
    have h2r : (G.degree w : ℝ) ≤ d3 := by dsimp [d3]; exact_mod_cast h2
    have h3r : d1 + d2 + d3 + (G.degree w : ℝ) ≤ m + 6 := by
      have h3' : (G.degree v1 : ℝ) + (G.degree v2 : ℝ) + (G.degree v3 : ℝ) + (G.degree w : ℝ) ≤
          (G.edgeFinset.card : ℝ) + 6 := by exact_mod_cast h3
      dsimp [d1, d2, d3, m]; linarith
    exact ⟨h1r, le_min h2r (by linarith)⟩

  have hR3_card_r : (R3.card : ℝ) = k - 3 := by
    have : R3.card + 3 = S.card := by omega
    have hr : (R3.card : ℝ) + 3 = (S.card : ℝ) := by exact_mod_cast this
    dsimp [k]; linarith
  have hsum_R3_r : ∑ w ∈ R3, (G.degree w : ℝ) = 2 * m - d1 - d2 - d3 := by
    have hr : (G.degree v1 : ℝ) + (G.degree v2 : ℝ) + (G.degree v3 : ℝ) +
        ∑ w ∈ R3, (G.degree w : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hsum_R3_deg
    dsimp [m, d1, d2, d3]; linarith
  have hqrB : 2 * m - d1 - d2 - d3 ≤ (k - 3) * B := by
    rw [← hsum_R3_r, ← hR3_card_r]
    calc
      ∑ w ∈ R3, (G.degree w : ℝ) ≤ ∑ _w ∈ R3, B := Finset.sum_le_sum fun w hw => (hw_real_B w hw).2
      _ = (R3.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]

  have hsum_R3_sq : ∑ w ∈ R3, (G.degree w : ℝ) ^ 2 ≤
      (B + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * B := by
    have hpt : ∀ w ∈ R3, (G.degree w : ℝ) ^ 2 ≤ (B + 1) * (G.degree w : ℝ) - B := by
      intro w hw
      rcases hw_real_B w hw with ⟨h1, h2⟩
      have hnn : 0 ≤ ((G.degree w : ℝ) - 1) * (B - (G.degree w : ℝ)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    calc
      ∑ w ∈ R3, (G.degree w : ℝ) ^ 2 ≤ ∑ w ∈ R3, ((B + 1) * (G.degree w : ℝ) - B) :=
        Finset.sum_le_sum hpt
      _ = (B + 1) * (∑ w ∈ R3, (G.degree w : ℝ)) - (R3.card : ℝ) * B := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ = (B + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * B := by rw [hsum_R3_r, hR3_card_r]

  have hsum_deg_sq_le : ∑ v : V, (G.degree v : ℝ) ^ 2 ≤
      d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (B + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * B := by
    have hsum_S : ∑ v : V, (G.degree v : ℝ) ^ 2 = ∑ v ∈ S, (G.degree v : ℝ) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro v _ hvS
      have hd0 : G.degree v = 0 := by
        by_contra hne
        exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
      simp [hd0]
    have h1 := Finset.add_sum_erase S (fun v => (G.degree v : ℝ) ^ 2) hv1S
    have h2 := Finset.add_sum_erase S1 (fun v => (G.degree v : ℝ) ^ 2) hv2S1
    have h3 := Finset.add_sum_erase S2 (fun v => (G.degree v : ℝ) ^ 2) hv3S2
    change d1 ^ 2 + ∑ v ∈ S1, (G.degree v : ℝ) ^ 2 = _ at h1
    change d2 ^ 2 + ∑ v ∈ S2, (G.degree v : ℝ) ^ 2 = _ at h2
    change d3 ^ 2 + ∑ v ∈ R3, (G.degree v : ℝ) ^ 2 = _ at h3
    linarith

  have hbessel := bessel_cs_nonisolated G hV4 (by omega) hlam1_pos
  change (2 * m - lam0 - lam1) ^ 2 ≤
    ((∑ v : V, (G.degree v : ℝ) ^ 2) + 2 * m - lam0 ^ 2 - lam1 ^ 2) * (k - 3) at hbessel
  have hk5_r : 5 ≤ k := by dsimp [k]; exact_mod_cast hk5'
  have hk3_nn : 0 ≤ k - 3 := by linarith
  have hcs : (2 * m - lam0 - lam1) ^ 2 ≤
      (d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + (B + 1) * (2 * m - d1 - d2 - d3) - (k - 3) * B +
        2 * m - lam0 ^ 2 - lam1 ^ 2) * (k - 3) :=
    hbessel.trans (mul_le_mul_of_nonneg_right (by linarith) hk3_nn)

  have hm4_r : 4 ≤ m := by dsimp [m]; exact_mod_cast hm4
  have hm_sparse' : G.edgeFinset.card ≤ 2 * S.card - 4 := hm_sparse
  have h2k4m_r : m ≤ 2 * k - 4 := by
    have : G.edgeFinset.card + 4 ≤ 2 * S.card := by omega
    have hr : (G.edgeFinset.card : ℝ) + 4 ≤ 2 * (S.card : ℝ) := by exact_mod_cast this
    dsimp [m, k]; linarith
  have h2mk_r : k ≤ 2 * m := by dsimp [k, m]; exact_mod_cast hk_le_2m
  have hk2d1_r : d1 ≤ k - 2 := by
    have hr : (G.degree v1 : ℝ) + 2 ≤ (S.card : ℝ) := by exact_mod_cast hd1_cone
    dsimp [d1, k]; linarith
  have hmd12_r : d1 + 2 ≤ m := by dsimp [d1, m]; exact_mod_cast hd1_star
  have hd12_r : d2 ≤ d1 := by dsimp [d1, d2]; exact_mod_cast hd21
  have hmd12_sum_r : d1 + d2 ≤ m := by dsimp [d1, d2, m]; exact_mod_cast hd12_le_m
  have hd23_r : d3 ≤ d2 := by dsimp [d2, d3]; exact_mod_cast hd32
  have hm3d123_r : d1 + d2 + d3 ≤ m + 3 := by dsimp [d1, d2, d3, m]; exact_mod_cast hd123_le_m3
  have hd31_r : 1 ≤ d3 := by dsimp [d3]; exact_mod_cast hd3_pos
  have hremr_r : k - 3 ≤ 2 * m - d1 - d2 - d3 := by
    rw [← hsum_R3_r, ← hR3_card_r]
    have : (R3.card : ℝ) ≤ ∑ w ∈ R3, (G.degree w : ℝ) := by
      rw [hR3_card]
      exact_mod_cast hR3_sum_lo
    linarith
  have hqkd1_r : 2 * m ≤ k * d1 := by dsimp [m, k, d1]; exact_mod_cast h2m_le_kd1
  have h01 : lam1 ≤ lam0 :=
    hL.eigenvalues₀_antitone (show (⟨0, by omega⟩ : Fin (Fintype.card V)) ≤ ⟨1, by omega⟩ from Nat.zero_le 1)
  have hlam0_lo : d1 + 1 ≤ lam0 := deg_add_one_le_lam0 G (by omega) v1 hd1_pos
  exact non_vc2_real_contradiction k m d1 d2 d3 B lam0 lam1 hk5_r hm4_r h2k4m_r h2mk_r
    hk2d1_r hmd12_r hd12_r hmd12_sum_r hd23_r hm3d123_r hd31_r hremr_r hqkd1_r rfl hqrB
    h01 hlam0_lo hcs

end SpectralHelpers

theorem OMA.solution : OMA.R_wp_brouwer_s_conjecture_R1.H2 := by
  intro V _ _ G _ hV4 hm4
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  let S := Finset.univ.filter fun v : V => 0 < G.degree v
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hlam0_S : hL.eigenvalues₀ ⟨0, by omega⟩ ≤ (S.card : ℝ) := by
    have heq : hL.eigenvalues₀ ⟨0, by omega⟩ = hL.eigenvalues (e ⟨0, by omega⟩) := by
      change _ = hL.eigenvalues₀ (e.symm (e ⟨0, by omega⟩)); rw [e.symm_apply_apply]
    rw [heq]; exact lap_eig_le_card_nonisolated G (e ⟨0, by omega⟩)
  have hlam1_S : hL.eigenvalues₀ ⟨1, by omega⟩ ≤ (S.card : ℝ) := by
    have heq : hL.eigenvalues₀ ⟨1, by omega⟩ = hL.eigenvalues (e ⟨1, by omega⟩) := by
      change _ = hL.eigenvalues₀ (e.symm (e ⟨1, by omega⟩)); rw [e.symm_apply_apply]
    rw [heq]; exact lap_eig_le_card_nonisolated G (e ⟨1, by omega⟩)
  -- Case 1: `S.card ≤ 3`
  by_cases hk3 : S.card ≤ 3
  · have hSr : (S.card : ℝ) ≤ 3 := by exact_mod_cast hk3
    have hmr : (4 : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast hm4
    linarith
  -- Case 2: Dense (`2 * S.card - 3 ≤ G.edgeFinset.card`)
  by_cases hdense : 2 * S.card ≤ G.edgeFinset.card + 3
  · have hdr : 2 * (S.card : ℝ) ≤ (G.edgeFinset.card : ℝ) + 3 := by exact_mod_cast hdense
    linarith
  -- Case 3: Small `λ₁` (`λ₁ ≤ 2`)
  by_cases hlam1_le2 : hL.eigenvalues₀ ⟨1, by omega⟩ ≤ 2
  · have ham := anderson_morley G (by omega)
    linarith
  -- Case 4: Cone (`∃ v₀, S.card ≤ G.degree v₀ + 1`)
  by_cases hcone : ∃ v₀ : V, S.card ≤ G.degree v₀ + 1
  · rcases hcone with ⟨v₀, hv₀⟩
    exact cone_bound G hV4 v₀ hv₀
  -- Case 5: Star + 1 (`∃ v₀, G.edgeFinset.card ≤ G.degree v₀ + 1`)
  by_cases hstar : ∃ v₀ : V, G.edgeFinset.card ≤ G.degree v₀ + 1
  · rcases hstar with ⟨v₀, hv₀⟩
    exact star_plus_one_bound G hV4 v₀ hv₀
  have hk4 : 4 ≤ S.card := by omega
  have hlam1_gt2 : 2 < hL.eigenvalues₀ ⟨1, by omega⟩ := lt_of_not_ge hlam1_le2
  have hno_cone : ∀ v : V, G.degree v + 1 < S.card := fun v =>
    lt_of_not_ge fun h => hcone ⟨v, h⟩
  have hno_star : ∀ v : V, G.degree v + 1 < G.edgeFinset.card := fun v =>
    lt_of_not_ge fun h => hstar ⟨v, h⟩
  -- Case 6: `S.card = 4` (with `m = 4` and max degree `≤ 2`, i.e., `C_4`)
  by_cases hk_eq4 : S.card = 4
  · have hm_eq4 : G.edgeFinset.card = 4 := by omega
    have hdeg_le2 : ∀ v : V, G.degree v ≤ 2 := by
      intro v; have := hno_cone v; omega
    have hsum_deg_sq : ∑ v : V, (G.degree v : ℝ) ^ 2 ≤ 16 := by
      calc
        ∑ v : V, (G.degree v : ℝ) ^ 2 ≤ ∑ v : V, 2 * (G.degree v : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hdv : (G.degree v : ℝ) ≤ 2 := by exact_mod_cast hdeg_le2 v
          have hnn : (0 : ℝ) ≤ G.degree v := Nat.cast_nonneg _
          nlinarith
        _ = 2 * ∑ v : V, (G.degree v : ℝ) := by rw [← Finset.mul_sum]
        _ = 2 * ((∑ v : V, G.degree v : ℕ) : ℝ) := by push_cast; rfl
        _ = 16 := by rw [G.sum_degrees_eq_twice_card_edges, hm_eq4]; norm_num
    have hbessel := bessel_cs_nonisolated G hV4 hk4 (by linarith)
    change (2 * (G.edgeFinset.card : ℝ) - hL.eigenvalues₀ ⟨0, by omega⟩ -
        hL.eigenvalues₀ ⟨1, by omega⟩) ^ 2 ≤
      ((∑ v : V, (G.degree v : ℝ) ^ 2) + 2 * (G.edgeFinset.card : ℝ) -
        (hL.eigenvalues₀ ⟨0, by omega⟩) ^ 2 - (hL.eigenvalues₀ ⟨1, by omega⟩) ^ 2) *
        ((S.card : ℝ) - 3) at hbessel
    have hS4 : (S.card : ℝ) = 4 := by exact_mod_cast hk_eq4
    have hm4r : (G.edgeFinset.card : ℝ) = 4 := by exact_mod_cast hm_eq4
    rw [hS4, hm4r] at hbessel
    have hsq_half : (hL.eigenvalues₀ ⟨0, by omega⟩ + hL.eigenvalues₀ ⟨1, by omega⟩) ^ 2 ≤
        2 * ((hL.eigenvalues₀ ⟨0, by omega⟩) ^ 2 + (hL.eigenvalues₀ ⟨1, by omega⟩) ^ 2) := by
      nlinarith [sq_nonneg (hL.eigenvalues₀ ⟨0, by omega⟩ - hL.eigenvalues₀ ⟨1, by omega⟩)]
    rw [hm4r]
    nlinarith
  -- Case 7: `5 ≤ S.card` — VC2 vs Non-VC2!
  have hk5 : 5 ≤ S.card := by omega
  by_cases hvc : ∃ u₀ v₀ : V, u₀ ≠ v₀ ∧ ∀ a b : V, G.Adj a b → a = u₀ ∨ a = v₀ ∨ b = u₀ ∨ b = v₀
  · rcases hvc with ⟨u₀, v₀, huv, hcov⟩
    rcases le_total (G.degree u₀) (G.degree v₀) with hle | hge
    · exact vc2_bound_ordered G hV4 hk4 hlam1_gt2 hno_cone hno_star u₀ v₀ huv hle hcov
    · refine vc2_bound_ordered G hV4 hk4 hlam1_gt2 hno_cone hno_star v₀ u₀ huv.symm hge ?_
      intro a b hab
      rcases hcov a b hab with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))
  · have hm_sp : G.edgeFinset.card ≤ 2 * S.card - 4 := by omega
    exact non_vc2_bound G hV4 hm4 hk5 hm_sp (by linarith) hno_cone hno_star hvc

