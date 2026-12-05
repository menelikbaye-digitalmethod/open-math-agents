import OMAStatements.S_mo_143681

-- Problem: Graphs with many positive eigenvalues of their distance matrix (MathOverflow 143681)
-- Upstream: statements/mo-143681.lean (declaration OMA.S_mo_143681.main)
-- Credit: @LewisCrabtree
-- Disproof via an explicit 13-vertex, 29-edge, diameter-3 connected graph G13 with degree sequence
-- [3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5] whose distance matrix D(G13) has inertia (7, 0, 6).
-- Positivity of at least 7 eigenvalues is certified by an explicit 7 x 13 integer matrix V such
-- that 27786 * (V * D(G13) * V^T) = W^T * diag(ck) * W with W upper triangular (positive diagonal)
-- and ck > 0, giving a 7-dimensional subspace on which D(G13) is strictly positive definite.
-- Non-isomorphism with paley13 follows immediately from G13.degree 5 = 3 != 6 = paley13.degree x.

namespace MO143681Disproof

open OMA.S_mo_143681

private def adjMask : Fin 13 → ℕ :=
  ![1306, 325, 4146, 5505, 645, 196, 3106, 2616, 6155, 7312, 4681, 960, 1804]

private def adjBool (u v : Fin 13) : Bool := (adjMask u).testBit v.val

private def G13 : SimpleGraph (Fin 13) where
  Adj u v := adjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel G13.Adj := fun u v =>
  inferInstanceAs (Decidable (adjBool u v = true))

private def D13 : Fin 13 → Fin 13 → ℕ := ![
  ![0, 1, 2, 1, 1, 3, 2, 2, 1, 2, 1, 2, 2],
  ![1, 0, 1, 2, 2, 2, 1, 3, 1, 3, 2, 2, 2],
  ![2, 1, 0, 2, 1, 1, 2, 2, 2, 2, 2, 3, 1],
  ![1, 2, 2, 0, 2, 2, 2, 1, 1, 2, 1, 2, 1],
  ![1, 2, 1, 2, 0, 2, 3, 1, 2, 1, 2, 2, 2],
  ![3, 2, 1, 2, 2, 0, 1, 1, 3, 2, 2, 2, 2],
  ![2, 1, 2, 2, 3, 1, 0, 2, 2, 2, 1, 1, 2],
  ![2, 3, 2, 1, 1, 1, 2, 0, 2, 1, 2, 1, 2],
  ![1, 1, 2, 1, 2, 3, 2, 2, 0, 2, 2, 1, 1],
  ![2, 3, 2, 2, 1, 2, 2, 1, 2, 0, 1, 1, 1],
  ![1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 0, 2, 1],
  ![2, 2, 3, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2],
  ![2, 2, 1, 1, 2, 2, 2, 2, 1, 1, 1, 2, 0]
]

private def hop13 : Fin 13 → Fin 13 → Fin 13 := ![
  ![0, 1, 1, 3, 4, 1, 1, 3, 8, 4, 10, 8, 3],
  ![0, 1, 2, 0, 0, 2, 6, 0, 8, 0, 0, 6, 2],
  ![1, 1, 2, 12, 4, 5, 1, 4, 1, 4, 12, 1, 12],
  ![0, 0, 12, 3, 0, 7, 10, 7, 8, 7, 10, 7, 12],
  ![0, 0, 2, 0, 4, 2, 0, 7, 0, 9, 0, 7, 2],
  ![2, 2, 2, 7, 2, 5, 6, 7, 2, 7, 6, 6, 2],
  ![1, 1, 1, 10, 1, 5, 6, 5, 1, 10, 10, 11, 10],
  ![3, 3, 4, 3, 4, 5, 5, 7, 3, 9, 3, 11, 3],
  ![0, 1, 1, 3, 0, 1, 1, 3, 8, 11, 0, 11, 12],
  ![4, 4, 4, 7, 4, 7, 10, 7, 11, 9, 10, 11, 12],
  ![0, 0, 12, 3, 0, 6, 6, 3, 0, 9, 10, 6, 12],
  ![8, 6, 6, 7, 7, 6, 6, 7, 8, 9, 6, 11, 8],
  ![3, 2, 2, 3, 2, 2, 10, 3, 8, 9, 10, 8, 12]
]

private lemma D13_diag : ∀ u : Fin 13, D13 u u = 0 := by decide

private lemma D13_eq_zero_iff : ∀ u v : Fin 13, D13 u v = 0 ↔ u = v := by decide

private lemma hop13_spec : ∀ u v : Fin 13, 0 < D13 u v →
    G13.Adj u (hop13 u v) ∧ D13 (hop13 u v) v + 1 = D13 u v := by decide

private lemma D13_lipschitz : ∀ u v w : Fin 13, G13.Adj u v → D13 u w ≤ D13 v w + 1 := by decide

private lemma exists_walk_D13 : ∀ (k : ℕ) (u v : Fin 13), D13 u v = k →
    ∃ p : G13.Walk u v, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro u v h
    have huv : u = v := (D13_eq_zero_iff u v).mp h
    subst huv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ k ih =>
    intro u v h
    have hpos : 0 < D13 u v := by omega
    obtain ⟨hadj, hstep⟩ := hop13_spec u v hpos
    have hprev : D13 (hop13 u v) v = k := by omega
    obtain ⟨p, hp⟩ := ih (hop13 u v) v hprev
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

private lemma G13_connected : G13.Connected := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, _⟩ := exists_walk_D13 (D13 u v) u v rfl
  exact ⟨p⟩

private lemma D13_le_walk_length {u w : Fin 13} (p : G13.Walk u w) : D13 u w ≤ p.length := by
  induction p with
  | nil => simp [D13_diag]
  | @cons a b c hadj _ ih =>
    have h1 := D13_lipschitz a b c hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma G13_dist_eq (u v : Fin 13) : G13.dist u v = D13 u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_D13 (D13 u v) u v rfl
    calc G13.dist u v ≤ p.length := G13.dist_le p
      _ = D13 u v := hp
  · obtain ⟨p, hp⟩ := G13_connected.exists_walk_length_eq_dist u v
    calc D13 u v ≤ p.length := D13_le_walk_length p
      _ = G13.dist u v := hp

private def V_int : Fin 7 → Fin 13 → ℤ := ![
  ![0, -1, 3, 0, -1, -4, 3, 3, 0, 0, -1, -1, -1],
  ![2, -3, 0, -3, -1, 1, 0, 1, 2, -2, 1, -1, 1],
  ![-1, -1, 0, 0, 2, -1, 0, 0, -1, -4, 2, 2, 2],
  ![-3, 0, 1, 0, 1, 0, -1, 0, 3, 0, 3, -1, -3],
  ![0, -3, 2, 2, 1, 0, 2, -3, 0, 1, -1, 1, -1],
  ![-1, 0, -3, 0, 3, 0, 3, 0, 1, 0, -1, -3, 1],
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
]

private def VD_int : Fin 7 → Fin 13 → ℤ := ![
  ![-1, -1, 0, -1, -1, -1, 0, -1, -1, 0, 0, -1, 0],
  ![-3, -3, -3, -5, -3, -3, -3, -3, -3, -4, -4, -3, -4],
  ![-1, 0, 0, -2, 1, 0, 0, 0, -1, -1, -1, 1, -1],
  ![-1, 0, -1, 0, -1, 0, 1, 0, 1, 0, 1, 1, -1],
  ![3, 2, 2, 3, 2, 1, 2, 0, 3, 0, 0, 2, 0],
  ![-1, 0, -1, 0, 1, 0, 1, 0, 1, 0, -1, -1, 1],
  ![20, 22, 21, 19, 21, 23, 21, 20, 20, 20, 19, 21, 19]
]

private def M_int : Fin 7 → Fin 7 → ℤ := ![
  ![4, 2, 0, 0, 2, 0, -8],
  ![2, 12, 0, 0, -6, 0, -44],
  ![0, 0, 6, 0, -1, 0, -5],
  ![0, 0, 0, 8, 0, 0, 0],
  ![2, -6, -1, 0, 12, 0, 20],
  ![0, 0, 0, 0, 0, 16, 0],
  ![-8, -44, -5, 0, 20, 0, 266]
]

private def W_int : Fin 7 → Fin 7 → ℤ := ![
  ![2, 1, 0, 0, 1, 0, -4],
  ![0, 11, 0, 0, -7, 0, -40],
  ![0, 0, 6, 0, -1, 0, -5],
  ![0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 421, 0, -151],
  ![0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 0, 1]
]

private def c_int : Fin 7 → ℤ := ![27786, 2526, 4631, 222288, 1, 444576, 2766324]

private lemma VD_eq : ∀ (i : Fin 7) (v : Fin 13),
    ∑ u : Fin 13, V_int i u * (D13 u v : ℤ) = VD_int i v := by decide

private lemma M_eq : ∀ (i j : Fin 7),
    ∑ v : Fin 13, VD_int i v * V_int j v = M_int i j := by decide

private lemma sos_eq_int : ∀ (i j : Fin 7),
    (27786 : ℤ) * M_int i j = ∑ k : Fin 7, c_int k * W_int k i * W_int k j := by decide

private lemma c_int_pos : ∀ k : Fin 7, (0 : ℤ) < c_int k := by decide

private lemma quad_eq_M (x : Fin 7 → ℝ) :
    let v : Fin 13 → ℝ := fun u => ∑ i : Fin 7, x i * (V_int i u : ℝ)
    ∑ u : Fin 13, ∑ w : Fin 13, v u * (D13 u w : ℝ) * v w =
      ∑ i : Fin 7, ∑ j : Fin 7, x i * (M_int i j : ℝ) * x j := by
  intro v
  have h1 : ∀ w : Fin 13, ∑ u : Fin 13, v u * (D13 u w : ℝ) =
      ∑ i : Fin 7, x i * (VD_int i w : ℝ) := by
    intro w
    dsimp only [v]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    have h := congrArg (Int.cast (R := ℝ)) (VD_eq i w)
    push_cast at h
    exact h
  calc ∑ u : Fin 13, ∑ w : Fin 13, v u * (D13 u w : ℝ) * v w
      = ∑ w : Fin 13, (∑ u : Fin 13, v u * (D13 u w : ℝ)) * v w := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ w : Fin 13, (∑ i : Fin 7, x i * (VD_int i w : ℝ)) * (∑ j : Fin 7, x j * (V_int j w : ℝ)) := by
        refine Finset.sum_congr rfl fun w _ => by rw [h1 w]
    _ = ∑ i : Fin 7, ∑ j : Fin 7, x i * (M_int i j : ℝ) * x j := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hM := congrArg (Int.cast (R := ℝ)) (M_eq i j)
        push_cast at hM
        rw [← hM, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => by ring

private lemma sos_identity (x : Fin 7 → ℝ) :
    (27786 : ℝ) * (∑ i : Fin 7, ∑ j : Fin 7, x i * (M_int i j : ℝ) * x j) =
      ∑ k : Fin 7, (c_int k : ℝ) * (∑ i : Fin 7, (W_int k i : ℝ) * x i) ^ 2 := by
  calc (27786 : ℝ) * (∑ i : Fin 7, ∑ j : Fin 7, x i * (M_int i j : ℝ) * x j)
      = ∑ i : Fin 7, ∑ j : Fin 7, x i * ((27786 : ℝ) * (M_int i j : ℝ)) * x j := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin 7, ∑ j : Fin 7, x i * (∑ k : Fin 7, (c_int k : ℝ) * (W_int k i : ℝ) * (W_int k j : ℝ)) * x j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have h := congrArg (Int.cast (R := ℝ)) (sos_eq_int i j)
        push_cast at h
        rw [h]
    _ = ∑ k : Fin 7, (c_int k : ℝ) * (∑ i : Fin 7, (W_int k i : ℝ) * x i) ^ 2 := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        trans ∑ i : Fin 7, ∑ k : Fin 7, ∑ j : Fin 7,
            x i * ((c_int k : ℝ) * (W_int k i : ℝ) * (W_int k j : ℝ)) * x j
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring

private lemma W_ker_trivial (x : Fin 7 → ℝ) (h : ∀ k : Fin 7, ∑ i : Fin 7, (W_int k i : ℝ) * x i = 0) :
    x = 0 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6
  simp only [Fin.sum_univ_seven, W_int, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Int.cast_ofNat, Int.cast_neg, Int.cast_zero, Int.cast_one] at h0 h1 h2 h3 h4 h5 h6
  have hx6 : x 6 = 0 := by linarith
  have hx5 : x 5 = 0 := by linarith
  have hx4 : x 4 = 0 := by linarith
  have hx3 : x 3 = 0 := by linarith
  have hx2 : x 2 = 0 := by linarith
  have hx1 : x 1 = 0 := by linarith
  have hx0 : x 0 = 0 := by linarith
  ext i
  fin_cases i <;> assumption

private lemma quad_pos_def (x : Fin 7 → ℝ)
    (hle : ∑ u : Fin 13, ∑ w : Fin 13,
      (∑ i : Fin 7, x i * (V_int i u : ℝ)) * (D13 u w : ℝ) * (∑ i : Fin 7, x i * (V_int i w : ℝ)) ≤ 0) :
    x = 0 := by
  rw [quad_eq_M] at hle
  have hsos : ∑ k : Fin 7, (c_int k : ℝ) * (∑ i : Fin 7, (W_int k i : ℝ) * x i) ^ 2 ≤ 0 := by
    rw [← sos_identity]
    linarith
  have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin 7)),
      0 ≤ (c_int k : ℝ) * (∑ i : Fin 7, (W_int k i : ℝ) * x i) ^ 2 := by
    intro k _
    have hc : (0 : ℝ) < (c_int k : ℝ) := by exact_mod_cast c_int_pos k
    positivity
  have hsum_nonneg : 0 ≤ ∑ k : Fin 7, (c_int k : ℝ) * (∑ i : Fin 7, (W_int k i : ℝ) * x i) ^ 2 :=
    Finset.sum_nonneg hterm_nonneg
  have hsum_zero : ∑ k : Fin 7, (c_int k : ℝ) * (∑ i : Fin 7, (W_int k i : ℝ) * x i) ^ 2 = 0 :=
    le_antisymm hsos hsum_nonneg
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
  apply W_ker_trivial
  intro k
  have hk := hall_zero k (Finset.mem_univ k)
  have hc : (0 : ℝ) < (c_int k : ℝ) := by exact_mod_cast c_int_pos k
  have hsq : (∑ i : Fin 7, (W_int k i : ℝ) * x i) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hk with h0 | h0
    · linarith
    · exact h0
  exact sq_eq_zero_iff.mp hsq

private lemma G13_isHermitian : (distMatrix G13).IsHermitian := by
  ext i j
  simp [distMatrix, SimpleGraph.dist_comm]

private lemma G13_numPos_ge_seven : 7 ≤ numPos G13 := by
  let hD := G13_isHermitian
  let b := hD.eigenvectorBasis
  let P : Finset (Fin 13) := Finset.univ.filter fun i : Fin 13 => 0 < distEigenvalues G13 i
  have hPcard : P.card = numPos G13 := rfl
  let toVec : (Fin 7 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 13) :=
    { toFun := fun x => WithLp.toLp 2 (fun u : Fin 13 => ∑ i : Fin 7, x i * (V_int i u : ℝ)),
      map_add' := fun x y => by
        ext u
        simp [PiLp.add_apply, add_mul, Finset.sum_add_distrib],
      map_smul' := fun r x => by
        ext u
        simp [PiLp.smul_apply, mul_assoc, Finset.mul_sum] }
  let φ : (Fin 7 → ℝ) →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun x i => (b.repr (toVec x)).ofLp i.val,
      map_add' := fun x y => by
        ext i
        simp [map_add, PiLp.add_apply],
      map_smul' := fun r x => by
        ext i
        simp [map_smul, PiLp.smul_apply] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    set v : EuclideanSpace ℝ (Fin 13) := toVec x
    let y : Fin 13 → ℝ := fun k => (b.repr v).ofLp k
    have hv_sum : v = ∑ k : Fin 13, y k • b k := (b.sum_repr v).symm
    have hDv : WithLp.toLp 2 ((distMatrix G13).mulVec v.ofLp) =
        ∑ k : Fin 13, (y k * hD.eigenvalues k) • b k := by
      have hv_ofLp : v.ofLp = ∑ k : Fin 13, y k • (b k).ofLp := by
        have hlin := congrArg (WithLp.linearEquiv 2 ℝ (Fin 13 → ℝ)) hv_sum
        rw [map_sum] at hlin
        simp only [map_smul] at hlin
        exact hlin
      apply (WithLp.linearEquiv 2 ℝ (Fin 13 → ℝ)).injective
      change (distMatrix G13).mulVec v.ofLp =
        (WithLp.linearEquiv 2 ℝ (Fin 13 → ℝ)) (∑ k : Fin 13, (y k * hD.eigenvalues k) • b k)
      rw [map_sum, hv_ofLp, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Matrix.mulVec_smul]
      change y k • (distMatrix G13).mulVec (hD.eigenvectorBasis k).ofLp =
        (y k * hD.eigenvalues k) • (hD.eigenvectorBasis k).ofLp
      rw [hD.mulVec_eigenvectorBasis, smul_smul]
    have hinner1 : inner ℝ v (WithLp.toLp 2 ((distMatrix G13).mulVec v.ofLp)) =
        ∑ k : Fin 13, hD.eigenvalues k * (y k) ^ 2 := by
      rw [hDv, hv_sum, sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_sum]
      have hterm : ∀ j : Fin 13,
          inner ℝ (y k • b k) ((y j * hD.eigenvalues j) • b j) =
            if k = j then hD.eigenvalues k * (y k) ^ 2 else 0 := by
        intro j
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        rw [orthonormal_iff_ite.mp b.orthonormal k j]
        split_ifs with hkj
        · subst hkj; ring
        · ring
      simp [hterm]
    have hinner2 : inner ℝ v (WithLp.toLp 2 ((distMatrix G13).mulVec v.ofLp)) =
        ∑ u : Fin 13, ∑ w : Fin 13,
          (∑ i : Fin 7, x i * (V_int i u : ℝ)) * (D13 u w : ℝ) * (∑ i : Fin 7, x i * (V_int i w : ℝ)) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, distMatrix,
        Matrix.of_apply, G13_dist_eq]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      change ((D13 u w : ℝ) * (∑ i : Fin 7, x i * (V_int i w : ℝ))) *
          (∑ i : Fin 7, x i * (V_int i u : ℝ)) = _
      ring
    have hle_zero : ∑ k : Fin 13, hD.eigenvalues k * (y k) ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun k _ => ?_
      by_cases hk : 0 < distEigenvalues G13 k
      · have hmem : k ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        have hyk : y k = 0 := congrFun hx ⟨k, hmem⟩
        simp [hyk]
      · have hle : hD.eigenvalues k ≤ 0 := by
          have : distEigenvalues G13 k = hD.eigenvalues k := rfl
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
    apply quad_pos_def x
    linarith [hinner1, hinner2, hle_zero]
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, hPcard] using hfin

private lemma G13_isOptimistic : IsOptimistic G13 := by
  refine ⟨G13_connected, ?_⟩
  have hpos := G13_numPos_ge_seven
  let P : Finset (Fin 13) := Finset.univ.filter fun i : Fin 13 => 0 < distEigenvalues G13 i
  let N : Finset (Fin 13) := Finset.univ.filter fun i : Fin 13 => distEigenvalues G13 i < 0
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    linarith
  have hle : P.card + N.card ≤ 13 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hPeq : P.card = numPos G13 := rfl
  have hNeq : N.card = numNeg G13 := rfl
  omega

private lemma G13_deg_five : G13.degree 5 = 3 := by decide

private instance : DecidableRel paley13.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ∃ a : ZMod 13, u - v = a * a))

private lemma paley13_not_iso : ¬ Nonempty (G13 ≃g paley13) := by
  rintro ⟨e⟩
  have hdeg : paley13.degree (e 5) = G13.degree 5 := e.degree_eq 5
  have hpal : ∀ x : ZMod 13, paley13.degree x = 6 := by decide
  rw [hpal (e 5), G13_deg_five] at hdeg
  omega

end MO143681Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143681.main) := by
  intro ⟨_, h13⟩
  exact MO143681Disproof.paley13_not_iso (h13 MO143681Disproof.G13 MO143681Disproof.G13_isOptimistic)
