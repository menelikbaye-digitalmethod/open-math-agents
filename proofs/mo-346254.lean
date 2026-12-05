import OMAStatements.S_mo_346254

namespace MO346254

open OMA.S_mo_346254

private def bernWeight (N k : ℕ) (t : ℝ) : ℝ :=
  (Nat.choose N k : ℝ) * t ^ k * (1 - t) ^ (N - k)

private lemma bernWeight_nonneg {N k : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernWeight N k t := by
  unfold bernWeight
  have h1 : 0 ≤ t := ht.1
  have h2 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  positivity

private lemma bernWeight_sum (N : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (N + 1), bernWeight N k t = 1 := by
  have h := add_pow t (1 - t) N
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold bernWeight
  ring

private lemma bernWeight_sum_mul (N : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) * bernWeight N k t = (N : ℝ) * t := by
  cases N with
  | zero => simp [bernWeight]
  | succ M =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (M + 1),
        ((k + 1 : ℕ) : ℝ) * bernWeight (M + 1) (k + 1) t =
          ((M + 1 : ℕ) : ℝ) * t * bernWeight M k t := by
      intro k _
      unfold bernWeight
      have hc : ((M + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((M + 1 : ℕ) : ℝ) * (M.choose k : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq M k).symm
      push_cast at hc
      rw [Nat.add_sub_add_right, pow_succ]
      push_cast
      linear_combination t * t ^ k * (1 - t) ^ (M - k) * hc
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, bernWeight_sum M t, mul_one]

private lemma bernWeight_sum_mul_pred (N : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) * ((k : ℝ) - 1) * bernWeight N k t =
      (N : ℝ) * ((N : ℝ) - 1) * t ^ 2 := by
  cases N with
  | zero => simp [bernWeight]
  | succ M =>
    cases M with
    | zero => simp [bernWeight, Finset.sum_range_succ]
    | succ K =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ k ∈ Finset.range (K + 1),
          ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
            bernWeight (K + 1 + 1) (k + 1 + 1) t =
            ((K + 1 + 1 : ℕ) : ℝ) * (((K + 1 + 1 : ℕ) : ℝ) - 1) * t ^ 2 * bernWeight K k t := by
        intro k _
        unfold bernWeight
        have hc1 : (K + 2).choose (k + 2) * (k + 2) = (K + 2) * (K + 1).choose (k + 1) :=
          (Nat.add_one_mul_choose_eq (K + 1) (k + 1)).symm
        have hc2 : (K + 1).choose (k + 1) * (k + 1) = (K + 1) * K.choose k :=
          (Nat.add_one_mul_choose_eq K k).symm
        have hc : ((K + 2).choose (k + 2) : ℝ) * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
            ((K + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * (K.choose k : ℝ) := by
          exact_mod_cast calc
            (K + 2).choose (k + 2) * (k + 2) * (k + 1)
                = (K + 2) * ((K + 1).choose (k + 1) * (k + 1)) := by rw [hc1]; ring
            _ = (K + 2) * (K + 1) * K.choose k := by rw [hc2]; ring
        push_cast at hc
        have hsub : K + 1 + 1 - (k + 1 + 1) = K - k := by omega
        rw [hsub, show K + 1 + 1 = K + 2 from rfl, show k + 1 + 1 = k + 2 from rfl]
        push_cast
        have hpow : t ^ (k + 2) = t ^ 2 * t ^ k := by ring
        rw [hpow]
        linear_combination t ^ 2 * t ^ k * (1 - t) ^ (K - k) * hc
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, bernWeight_sum K t, mul_one]
      push_cast
      ring

private lemma bernWeight_var {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ∑ k ∈ Finset.range (N + 1), ((k : ℝ) / N - t) ^ 2 * bernWeight N k t ≤ 1 / (4 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hhexp : ∀ k : ℕ, ((k : ℝ) / N - t) ^ 2 * bernWeight N k t =
      (1 / (N : ℝ) ^ 2) * ((k : ℝ) * ((k : ℝ) - 1) * bernWeight N k t +
        (1 - 2 * N * t) * ((k : ℝ) * bernWeight N k t) +
        (N : ℝ) ^ 2 * t ^ 2 * bernWeight N k t) := by
    intro k
    field_simp [hNne]
    ring
  rw [Finset.sum_congr rfl fun k _ => hhexp k, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    bernWeight_sum_mul_pred, bernWeight_sum_mul, bernWeight_sum]
  have hid : (1 / (N : ℝ) ^ 2) * ((N : ℝ) * ((N : ℝ) - 1) * t ^ 2 +
      (1 - 2 * N * t) * ((N : ℝ) * t) + (N : ℝ) ^ 2 * t ^ 2 * 1) =
      t * (1 - t) / N := by
    field_simp [hNne]
    ring
  rw [hid]
  have htq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
  exact (div_le_div_of_nonneg_right htq hNpos.le).trans_eq (by ring)

private lemma hasDerivAt_bernWeight_sum {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∑ k ∈ Finset.range (N + 1), a k * bernWeight N k s)
      ((N : ℝ) * ∑ k ∈ Finset.range N, (a (k + 1) - a k) * bernWeight (N - 1) k t) t := by
  have hterm : ∀ k ∈ Finset.range (N + 1),
      HasDerivAt (fun s => a k * bernWeight N k s)
        (a k * (Nat.choose N k : ℝ) *
          ((k : ℝ) * t ^ (k - 1) * (1 - t) ^ (N - k) -
            t ^ k * ((N - k : ℕ) : ℝ) * (1 - t) ^ (N - k - 1))) t := by
    intro k _
    have h1 : HasDerivAt (fun s => s ^ k) ((k : ℝ) * t ^ (k - 1)) t := hasDerivAt_pow k t
    have h2 : HasDerivAt (fun s => (1 - s) ^ (N - k))
        (((N - k : ℕ) : ℝ) * (1 - t) ^ (N - k - 1) * (-1)) t := by
      have hid : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      exact hid.pow (N - k)
    have hmul := (h1.fun_mul h2).const_mul (a k * (Nat.choose N k : ℝ))
    have heq : (fun s => a k * bernWeight N k s) =
        (fun s => a k * (Nat.choose N k : ℝ) * (s ^ k * (1 - s) ^ (N - k))) := by
      funext s; unfold bernWeight; ring
    rw [heq]
    refine hmul.congr_deriv ?_
    ring
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  have hsplit : ∑ k ∈ Finset.range (N + 1),
      a k * (Nat.choose N k : ℝ) *
        ((k : ℝ) * t ^ (k - 1) * (1 - t) ^ (N - k) -
          t ^ k * ((N - k : ℕ) : ℝ) * (1 - t) ^ (N - k - 1)) =
      (∑ k ∈ Finset.range (N + 1),
        a k * (Nat.choose N k : ℝ) * (k : ℝ) * t ^ (k - 1) * (1 - t) ^ (N - k)) -
      (∑ k ∈ Finset.range (N + 1),
        a k * (Nat.choose N k : ℝ) * t ^ k * ((N - k : ℕ) : ℝ) * (1 - t) ^ (N - k - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hsplit]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have hL : ∑ k ∈ Finset.range (M + 2),
      a k * ((M + 1).choose k : ℝ) * (k : ℝ) * t ^ (k - 1) * (1 - t) ^ (M + 1 - k) =
      (M + 1 : ℝ) * ∑ k ∈ Finset.range (M + 1), a (k + 1) * bernWeight M k t := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ((M + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((M + 1 : ℕ) : ℝ) * (M.choose k : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq M k).symm
    push_cast at hc
    have hsub : M + 1 - (k + 1) = M - k := by omega
    rw [hsub]
    simp only [Nat.add_sub_cancel, bernWeight]
    push_cast
    linear_combination a (k + 1) * t ^ k * (1 - t) ^ (M - k) * hc
  have hR : ∑ k ∈ Finset.range (M + 2),
      a k * ((M + 1).choose k : ℝ) * t ^ k * ((M + 1 - k : ℕ) : ℝ) *
        (1 - t) ^ (M + 1 - k - 1) =
      (M + 1 : ℝ) * ∑ k ∈ Finset.range (M + 1), a k * bernWeight M k t := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : ((M + 1).choose k : ℝ) * ((M + 1 - k : ℕ) : ℝ) =
        ((M + 1 : ℕ) : ℝ) * (M.choose k : ℝ) := by
      have h1 : (M + 1).choose k * (M + 1 - k) = (M + 1).choose (k + 1) * (k + 1) :=
        (Nat.choose_succ_right_eq (M + 1) k).symm
      have h2 : (M + 1) * M.choose k = (M + 1).choose (k + 1) * (k + 1) :=
        Nat.add_one_mul_choose_eq M k
      exact_mod_cast h1.trans h2.symm
    push_cast at hc
    have hsub : M + 1 - k - 1 = M - k := by omega
    rw [hsub]
    simp only [bernWeight]
    linear_combination a k * t ^ k * (1 - t) ^ (M - k) * hc
  rw [hL, hR, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  · push_cast; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Nat.succ_sub_one]
    ring

private noncomputable def gridPt (d N : ℕ) (j : Fin d → Fin (N + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r => (j r : ℝ) / N

private lemma gridPt_mem_unitCube {d N : ℕ} (hN : 1 ≤ N) (j : Fin d → Fin (N + 1)) :
    gridPt d N j ∈ unitCube d := by
  intro r
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hjle : (j r : ℝ) ≤ N := by
    exact_mod_cast Nat.le_of_lt_succ (j r).isLt
  refine ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_one hNpos).mpr hjle⟩

private noncomputable def mvWeight {d : ℕ} (N : ℕ) (j : Fin d → Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ r : Fin d, bernWeight N (j r) (x r)

private lemma mvWeight_nonneg {d N : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d)
    (j : Fin d → Fin (N + 1)) : 0 ≤ mvWeight N j x :=
  Finset.prod_nonneg fun r _ => bernWeight_nonneg (hx r)

private lemma mvWeight_sum (d N : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d → Fin (N + 1), mvWeight N j x = 1 := by
  unfold mvWeight
  have hps : ∑ j : Fin d → Fin (N + 1), ∏ r : Fin d, bernWeight N (j r) (x r) =
      ∏ r : Fin d, ∑ k : Fin (N + 1), bernWeight N k (x r) :=
    (Fintype.prod_sum (fun r (k : Fin (N + 1)) => bernWeight N k (x r))).symm
  rw [hps]
  refine Finset.prod_eq_one fun r _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => bernWeight N k (x r))]
  exact bernWeight_sum N (x r)

private lemma mvWeight_coord_moment {d N : ℕ} (r : Fin d) (g : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d → Fin (N + 1), g (j r) * mvWeight N j x =
      ∑ k ∈ Finset.range (N + 1), g k * bernWeight N k (x r) := by
  have hprod : ∏ s : Fin d,
      (∑ m : Fin (N + 1), if s = r then g m * bernWeight N m (x r) else bernWeight N m (x s)) =
      ∑ k ∈ Finset.range (N + 1), g k * bernWeight N k (x r) := by
    rw [Finset.prod_eq_single r]
    · simp [Fin.sum_univ_eq_sum_range (fun k => g k * bernWeight N k (x r))]
    · intro s _ hs
      simp [hs, Fin.sum_univ_eq_sum_range (fun k => bernWeight N k (x s)), bernWeight_sum]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  rw [← hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold mvWeight
  have h1 : ∏ s : Fin d,
      (if s = r then g (j s) * bernWeight N (j s) (x r) else bernWeight N (j s) (x s)) =
      (g (j r) * bernWeight N (j r) (x r)) *
        ∏ s ∈ Finset.univ.erase r, bernWeight N (j s) (x s) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), if_pos rfl]
    congr 1
    exact Finset.prod_congr rfl fun s hs => if_neg (Finset.mem_erase.mp hs).1
  have h2 : g (j r) * ∏ s : Fin d, bernWeight N (j s) (x s) =
      (g (j r) * bernWeight N (j r) (x r)) *
        ∏ s ∈ Finset.univ.erase r, bernWeight N (j s) (x s) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun s => bernWeight N (j s) (x s)) (Finset.mem_univ r),
      mul_assoc]
  exact h2.trans h1.symm

private noncomputable def bernPoly {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin d → Fin (N + 1), F (gridPt d N j) * mvWeight N j x

private lemma bernPoly_approx {d N : ℕ} (hN : 1 ≤ N) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : LipschitzOnWith 1 F (unitCube d)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    |bernPoly F N x - F x| ^ 2 ≤ (d : ℝ) / (4 * (N : ℝ)) := by
  have hdiff : bernPoly F N x - F x =
      ∑ j : Fin d → Fin (N + 1), (F (gridPt d N j) - F x) * mvWeight N j x := by
    unfold bernPoly
    conv_lhs => rhs; rw [← mul_one (F x), ← mvWeight_sum d N x, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h1 : |bernPoly F N x - F x| ≤
      ∑ j : Fin d → Fin (N + 1), dist (gridPt d N j) x * mvWeight N j x := by
    rw [hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (mvWeight_nonneg hx j)]
    refine mul_le_mul_of_nonneg_right ?_ (mvWeight_nonneg hx j)
    have hlip := hF.dist_le_mul (gridPt d N j) (gridPt_mem_unitCube hN j) x hx
    simpa [Real.dist_eq] using hlip
  have hsq : |bernPoly F N x - F x| ^ 2 ≤
      (∑ j : Fin d → Fin (N + 1), dist (gridPt d N j) x * mvWeight N j x) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hcs : (∑ j : Fin d → Fin (N + 1), dist (gridPt d N j) x * mvWeight N j x) ^ 2 ≤
      (∑ j : Fin d → Fin (N + 1), dist (gridPt d N j) x ^ 2 * mvWeight N j x) *
        (∑ j : Fin d → Fin (N + 1), mvWeight N j x) := by
    have hrewrite : ∀ j : Fin d → Fin (N + 1),
        dist (gridPt d N j) x * mvWeight N j x =
          (dist (gridPt d N j) x * Real.sqrt (mvWeight N j x)) * Real.sqrt (mvWeight N j x) := by
      intro j
      rw [mul_assoc, Real.mul_self_sqrt (mvWeight_nonneg hx j)]
    rw [Finset.sum_congr rfl fun j _ => hrewrite j]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (mvWeight_nonneg hx j)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact Real.sq_sqrt (mvWeight_nonneg hx j)
  rw [mvWeight_sum, mul_one] at hcs
  have hdist : ∑ j : Fin d → Fin (N + 1), dist (gridPt d N j) x ^ 2 * mvWeight N j x =
      ∑ r : Fin d, ∑ k ∈ Finset.range (N + 1),
        ((k : ℝ) / N - x r) ^ 2 * bernWeight N k (x r) := by
    have hpt : ∀ j : Fin d → Fin (N + 1),
        dist (gridPt d N j) x ^ 2 * mvWeight N j x =
          ∑ r : Fin d, ((j r : ℝ) / N - x r) ^ 2 * mvWeight N j x := by
      intro j
      rw [EuclideanSpace.dist_sq_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [gridPt, Real.dist_eq]
    rw [Finset.sum_congr rfl fun j _ => hpt j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => mvWeight_coord_moment r (fun k => ((k : ℝ) / N - x r) ^ 2) x
  have hbd : ∑ r : Fin d, ∑ k ∈ Finset.range (N + 1),
      ((k : ℝ) / N - x r) ^ 2 * bernWeight N k (x r) ≤ (d : ℝ) / (4 * (N : ℝ)) := by
    calc ∑ r : Fin d, ∑ k ∈ Finset.range (N + 1),
          ((k : ℝ) / N - x r) ^ 2 * bernWeight N k (x r)
        ≤ ∑ _r : Fin d, (1 / (4 * (N : ℝ))) :=
          Finset.sum_le_sum fun r _ => bernWeight_var hN (x r)
      _ = (d : ℝ) / (4 * (N : ℝ)) := by simp [div_eq_mul_inv]
  exact hsq.trans (hcs.trans (hdist ▸ hbd))

private noncomputable def mixPt (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r => if (r : ℕ) < m then y r else x r

private lemma mixPt_mem_unitCube {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitCube d) (hy : y ∈ unitCube d) (m : ℕ) :
    mixPt d x y m ∈ unitCube d := by
  intro r
  dsimp [mixPt]
  split_ifs
  · exact hy r
  · exact hx r

private lemma bernPoly_coord_lip {d N : ℕ} (hN : 1 ≤ N) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : LipschitzOnWith 1 F (unitCube d)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ unitCube d)
    (r : Fin d) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |bernPoly F N (WithLp.toLp 2 (Function.update z.ofLp r b)) -
        bernPoly F N (WithLp.toLp 2 (Function.update z.ofLp r a))| ≤ |b - a| := by
  let wRest : (Fin d → Fin (N + 1)) → ℝ :=
    fun j => ∏ s ∈ Finset.univ.erase r, bernWeight N (j s) (z s)
  let c : ℕ → ℝ := fun k =>
    if hk : k < N + 1 then
      ∑ j : Fin d → Fin (N + 1),
        if j r = 0 then F (gridPt d N (Function.update j r ⟨k, hk⟩)) * wRest j else 0
    else 0
  let slice : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (N + 1), c k * bernWeight N k t
  have hslice : ∀ t : ℝ, bernPoly F N (WithLp.toLp 2 (Function.update z.ofLp r t)) = slice t := by
    intro t
    unfold bernPoly
    have hsplit_sum : ∀ f : (Fin d → Fin (N + 1)) → ℝ,
        ∑ j : Fin d → Fin (N + 1), f j =
          ∑ k ∈ Finset.range (N + 1), ∑ j : Fin d → Fin (N + 1),
            if hk : k < N + 1 then
              if j r = 0 then f (Function.update j r ⟨k, hk⟩) else 0
            else 0 := by
      intro f
      have hrange : ∑ k ∈ Finset.range (N + 1), ∑ j : Fin d → Fin (N + 1),
          (if hk : k < N + 1 then
            if j r = 0 then f (Function.update j r ⟨k, hk⟩) else 0
          else 0) =
          ∑ k : Fin (N + 1), ∑ j : Fin d → Fin (N + 1),
            if j r = 0 then f (Function.update j r k) else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ j : Fin d → Fin (N + 1),
          if hk : k < N + 1 then
            if j r = 0 then f (Function.update j r ⟨k, hk⟩) else 0
          else 0)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [k.isLt]
      rw [hrange, Finset.sum_comm]
      have hinner : ∀ j : Fin d → Fin (N + 1),
          (∑ k : Fin (N + 1), if j r = 0 then f (Function.update j r k) else 0) =
            if j r = 0 then ∑ k : Fin (N + 1), f (Function.update j r k) else 0 := by
        intro j
        split_ifs <;> simp
      rw [Finset.sum_congr rfl fun j _ => hinner j]
      have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Fin d → Fin (N + 1)))
        (fun j => Function.update j r 0) f
      rw [← hfib]
      refine Finset.sum_congr rfl fun j0 _ => ?_
      by_cases hj0 : j0 r = 0
      · rw [if_pos hj0]
        refine Finset.sum_bij (fun j _ => j r) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j1 hj1 j2 hj2 heq
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          funext s
          by_cases hs : s = r
          · subst hs; exact heq
          · have e1 := congrFun h1 s
            have e2 := congrFun h2 s
            simp only [Function.update_of_ne hs] at e1 e2
            exact e1.trans e2.symm
        · intro k _
          refine ⟨Function.update j0 r k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · funext s; by_cases hs : s = r <;> simp [hs, hj0]
          · simp
        · intro j hj
          have h1 := (Finset.mem_filter.mp hj).2
          congr 1
          funext s
          by_cases hs : s = r
          · subst hs; simp
          · have e1 := congrFun h1 s
            simp only [Function.update_of_ne hs] at e1 ⊢
            exact e1
      · rw [if_neg hj0, Finset.sum_eq_zero]
        intro j hj
        exfalso
        have h1 := (Finset.mem_filter.mp hj).2
        have e1 := congrFun h1 r
        simp only [Function.update_self] at e1
        exact hj0 e1.symm
    rw [hsplit_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k < N + 1 := Finset.mem_range.mp hk
    simp only [c, dif_pos hkN, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjr : j r = 0
    · simp only [if_pos hjr]
      have hwt : mvWeight N (Function.update j r ⟨k, hkN⟩)
          (WithLp.toLp 2 (Function.update z.ofLp r t)) = wRest j * bernWeight N k t := by
        unfold mvWeight wRest
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
        rw [mul_comm (bernWeight N _ _)]
        congr 1
        · refine Finset.prod_congr rfl fun s hs => ?_
          have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
          simp [Function.update_of_ne hsr]
        · simp [Function.update_self]
      rw [hwt]
      ring
    · simp [hjr]
  have hw_nonneg : ∀ j, 0 ≤ wRest j := fun j =>
    Finset.prod_nonneg fun s _ => bernWeight_nonneg (hz s)
  have hw_sum : ∑ j : Fin d → Fin (N + 1), (if j r = 0 then wRest j else 0) = 1 := by
    have hprod : ∏ s : Fin d,
        (∑ m : Fin (N + 1), if s = r then (if m = 0 then (1 : ℝ) else 0) else bernWeight N m (z s)) =
        1 := by
      refine Finset.prod_eq_one fun s _ => ?_
      by_cases hsr : s = r
      · subst hsr; simp
      · simp [hsr, Fin.sum_univ_eq_sum_range (fun k => bernWeight N k (z s)), bernWeight_sum]
    rw [← hprod, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjr : j r = 0
    · rw [if_pos hjr]
      unfold wRest
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [ite_true, hjr, one_mul]
      refine Finset.prod_congr rfl fun s hs => ?_
      simp [(Finset.mem_erase.mp hs).1]
    · rw [if_neg hjr]
      exact (Finset.prod_eq_zero (Finset.mem_univ r) (by rw [if_pos rfl, if_neg hjr])).symm
  have hcdiff : ∀ k ∈ Finset.range N, |c (k + 1) - c k| ≤ 1 / (N : ℝ) := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    have hk1 : k < N + 1 := by omega
    have hk2 : k + 1 < N + 1 := by omega
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    simp only [c, dif_pos hk1, dif_pos hk2]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j : Fin d → Fin (N + 1),
        |(if j r = 0 then F (gridPt d N (Function.update j r ⟨k + 1, hk2⟩)) * wRest j else 0) -
          (if j r = 0 then F (gridPt d N (Function.update j r ⟨k, hk1⟩)) * wRest j else 0)| ≤
          (1 / (N : ℝ)) * (if j r = 0 then wRest j else 0) := by
      intro j
      by_cases hjr : j r = 0
      · simp only [if_pos hjr, ← sub_mul, abs_mul, abs_of_nonneg (hw_nonneg j)]
        refine mul_le_mul_of_nonneg_right ?_ (hw_nonneg j)
        have hlip := hF.dist_le_mul
          (gridPt d N (Function.update j r ⟨k + 1, hk2⟩))
          (gridPt_mem_unitCube hN (Function.update j r ⟨k + 1, hk2⟩))
          (gridPt d N (Function.update j r ⟨k, hk1⟩))
          (gridPt_mem_unitCube hN (Function.update j r ⟨k, hk1⟩))
        have hdist : dist (gridPt d N (Function.update j r ⟨k + 1, hk2⟩))
            (gridPt d N (Function.update j r ⟨k, hk1⟩)) = 1 / (N : ℝ) := by
          have hsq : dist (gridPt d N (Function.update j r ⟨k + 1, hk2⟩))
              (gridPt d N (Function.update j r ⟨k, hk1⟩)) ^ 2 = (1 / (N : ℝ)) ^ 2 := by
            rw [EuclideanSpace.dist_sq_eq]
            rw [Finset.sum_eq_single r]
            · simp [gridPt, Real.dist_eq, Function.update_self]
              ring
            · intro s _ hsr
              simp [gridPt, Function.update_of_ne hsr]
            · intro hr
              exact absurd (Finset.mem_univ r) hr
          have hdiv : 0 ≤ 1 / (N : ℝ) := by positivity
          nlinarith [dist_nonneg (x := gridPt d N (Function.update j r ⟨k + 1, hk2⟩))
            (y := gridPt d N (Function.update j r ⟨k, hk1⟩)), hdiv]
        simpa [Real.dist_eq, hdist] using hlip
      · simp [hjr]
    calc ∑ j : Fin d → Fin (N + 1),
          |(if j r = 0 then F (gridPt d N (Function.update j r ⟨k + 1, hk2⟩)) * wRest j else 0) -
            (if j r = 0 then F (gridPt d N (Function.update j r ⟨k, hk1⟩)) * wRest j else 0)|
        ≤ ∑ j : Fin d → Fin (N + 1), (1 / (N : ℝ)) * (if j r = 0 then wRest j else 0) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = 1 / (N : ℝ) := by rw [← Finset.mul_sum, hw_sum, mul_one]
  rw [hslice b, hslice a]
  have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ slice s := fun s _ =>
    (hasDerivAt_bernWeight_sum hN c s).differentiableAt
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv slice s‖ ≤ 1 := by
    intro s hs
    rw [(hasDerivAt_bernWeight_sum hN c s).deriv, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg N)]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have habs : |∑ k ∈ Finset.range N, (c (k + 1) - c k) * bernWeight (N - 1) k s| ≤
        1 / (N : ℝ) := by
      calc |∑ k ∈ Finset.range N, (c (k + 1) - c k) * bernWeight (N - 1) k s|
          ≤ ∑ k ∈ Finset.range N, |(c (k + 1) - c k) * bernWeight (N - 1) k s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range N, (1 / (N : ℝ)) * bernWeight (N - 1) k s := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_of_nonneg (bernWeight_nonneg hs)]
            exact mul_le_mul_of_nonneg_right (hcdiff k hk) (bernWeight_nonneg hs)
        _ = (1 / (N : ℝ)) * ∑ k ∈ Finset.range (N - 1 + 1), bernWeight (N - 1) k s := by
            rw [← Finset.mul_sum, Nat.sub_add_cancel hN]
        _ = 1 / (N : ℝ) := by rw [bernWeight_sum, mul_one]
    calc (N : ℝ) * |∑ k ∈ Finset.range N, (c (k + 1) - c k) * bernWeight (N - 1) k s|
        ≤ (N : ℝ) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left habs hNpos.le
      _ = 1 := mul_one_div_cancel hNpos.ne'
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Icc 0 1) ha hb
  simpa [Real.norm_eq_abs, one_mul] using hmvt

private lemma bernPoly_lipschitz {d N : ℕ} (hN : 1 ≤ N) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : LipschitzOnWith 1 F (unitCube d)) :
    LipschitzOnWith ⟨Real.sqrt d, Real.sqrt_nonneg d⟩ (bernPoly F N) (unitCube d) := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy x hx => ?_
  have htel : |bernPoly F N y - bernPoly F N x| ≤
      ∑ r : Fin d, |bernPoly F N (mixPt d x y (r + 1)) - bernPoly F N (mixPt d x y r)| := by
    have hsum : bernPoly F N y - bernPoly F N x =
        ∑ r : Fin d, (bernPoly F N (mixPt d x y (r + 1)) - bernPoly F N (mixPt d x y r)) := by
      have hid := Fin.sum_univ_eq_sum_range (fun m =>
        bernPoly F N (mixPt d x y (m + 1)) - bernPoly F N (mixPt d x y m)) d
      rw [hid, Finset.sum_range_sub (fun m => bernPoly F N (mixPt d x y m)) d]
      have hx0 : mixPt d x y 0 = x := by
        ext r; simp [mixPt]
      have hyd : mixPt d x y d = y := by
        ext r; simp [mixPt]
      rw [hx0, hyd]
    rw [hsum]
    exact Finset.abs_sum_le_sum_abs _ _
  have hstep : ∀ r : Fin d,
      |bernPoly F N (mixPt d x y (r + 1)) - bernPoly F N (mixPt d x y r)| ≤ |y r - x r| := by
    intro r
    have heq1 : mixPt d x y (r + 1) =
        WithLp.toLp 2 (Function.update (mixPt d x y r).ofLp r (y r)) := by
      ext s
      dsimp [mixPt]
      by_cases hs : s = r
      · subst hs; simp [Function.update_self]
      · have hsne : (s : ℕ) ≠ (r : ℕ) := fun h => hs (Fin.ext h)
        have hlt : ((s : ℕ) < (r : ℕ) + 1) ↔ ((s : ℕ) < (r : ℕ)) := by omega
        simp [Function.update_of_ne hs, hlt]
    have heq0 : mixPt d x y r =
        WithLp.toLp 2 (Function.update (mixPt d x y r).ofLp r (x r)) := by
      ext s
      dsimp [mixPt]
      by_cases hs : s = r
      · subst hs; simp [Function.update_self]
      · simp [Function.update_of_ne hs]
    rw [heq1]
    conv_lhs => arg 1; arg 2; rw [heq0]
    exact bernPoly_coord_lip hN hF (mixPt_mem_unitCube hx hy r) r (hx r) (hy r)
  have hsum_le : |bernPoly F N y - bernPoly F N x| ≤ ∑ r : Fin d, |y r - x r| :=
    htel.trans (Finset.sum_le_sum fun r _ => hstep r)
  have hcs : (∑ r : Fin d, |y r - x r|) ^ 2 ≤ (d : ℝ) * dist y x ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℝ)) (fun r => |y r - x r|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h1
    rw [EuclideanSpace.dist_sq_eq]
    simpa [Real.dist_eq] using h1
  have hsqrt : ∑ r : Fin d, |y r - x r| ≤ Real.sqrt d * dist y x := by
    have hnonneg : 0 ≤ Real.sqrt d * dist y x := mul_nonneg (Real.sqrt_nonneg d) dist_nonneg
    have hsq : (∑ r : Fin d, |y r - x r|) ^ 2 ≤ (Real.sqrt d * dist y x) ^ 2 := by
      calc (∑ r : Fin d, |y r - x r|) ^ 2 ≤ (d : ℝ) * dist y x ^ 2 := hcs
        _ = (Real.sqrt d * dist y x) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    nlinarith [sq_nonneg ((Real.sqrt d * dist y x) - ∑ r : Fin d, |y r - x r|),
      Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => abs_nonneg (y r - x r)]
  rw [Real.dist_eq]
  exact hsum_le.trans hsqrt

private lemma neg_one_pow_sub {a k : ℕ} (hk : k ≤ a) :
    (-1 : ℝ) ^ (a - k) = (-1 : ℝ) ^ a * (-1 : ℝ) ^ k := by
  have h : a = (a - k) + k := (Nat.sub_add_cancel hk).symm
  conv_rhs => arg 1; rw [h]
  rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma altSum_pow (a b : ℕ) (hb : b ≤ a) :
    ∑ k ∈ Finset.range (a + 1),
      (-1 : ℝ) ^ (a - k) * (Nat.choose a k : ℝ) * (k : ℝ) ^ b =
      if b = a then (a.factorial : ℝ) else 0 := by
  induction a generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp
  | succ M ih =>
    cases b with
    | zero =>
      simp only [Nat.zero_ne_add_one, ite_false, pow_zero, mul_one]
      have h0 := add_pow (-1 : ℝ) 1 (M + 1)
      rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero M)] at h0
      have hrewrite : ∑ k ∈ Finset.range (M + 2),
          (-1 : ℝ) ^ (M + 1 - k) * ((M + 1).choose k : ℝ) =
          (-1 : ℝ) ^ (M + 1) *
            ∑ k ∈ Finset.range (M + 2), (-1 : ℝ) ^ k * (1 : ℝ) ^ (M + 1 - k) *
              ((M + 1).choose k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkM : k ≤ M + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
        rw [one_pow, mul_one, ← mul_assoc, neg_one_pow_sub hkM]
      rw [hrewrite, ← h0, mul_zero]
    | succ b' =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero b'), mul_zero, add_zero]
      have hterm : ∀ k ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ (M + 1 - (k + 1)) * ((M + 1).choose (k + 1) : ℝ) *
            ((k + 1 : ℕ) : ℝ) ^ (b' + 1) =
            ((M + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ (M - k) * (M.choose k : ℝ) *
              ((k : ℝ) + 1) ^ b') := by
        intro k _
        have hc : ((M + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
            ((M + 1 : ℕ) : ℝ) * (M.choose k : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq M k).symm
        push_cast at hc
        have hsub : M + 1 - (k + 1) = M - k := by omega
        rw [hsub, pow_succ]
        push_cast
        linear_combination (-1 : ℝ) ^ (M - k) * ((k : ℝ) + 1) ^ b' * hc
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hexp : ∀ k ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ (M - k) * (M.choose k : ℝ) * ((k : ℝ) + 1) ^ b' =
            ∑ j ∈ Finset.range (b' + 1), (b'.choose j : ℝ) *
              ((-1 : ℝ) ^ (M - k) * (M.choose k : ℝ) * (k : ℝ) ^ j) := by
        intro k _
        rw [add_pow (k : ℝ) 1 b', Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [one_pow, mul_one]
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      have hinner : ∀ j ∈ Finset.range (b' + 1),
          (∑ k ∈ Finset.range (M + 1),
            (b'.choose j : ℝ) * ((-1 : ℝ) ^ (M - k) * (M.choose k : ℝ) * (k : ℝ) ^ j)) =
            (b'.choose j : ℝ) * (if j = M then (M.factorial : ℝ) else 0) := by
        intro j hj
        have hjM : j ≤ M := by
          have := Finset.mem_range.mp hj
          omega
        rw [← Finset.mul_sum, ih j hjM]
      rw [Finset.sum_congr rfl hinner]
      by_cases hbm : b' = M
      · rw [hbm, if_pos rfl, Finset.sum_eq_single M]
        · simp [Nat.factorial_succ]
        · intro j _ hjM
          simp [hjM]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self M)) hnot
      · have hne : b' + 1 ≠ M + 1 := by omega
        rw [if_neg hne, Finset.sum_eq_zero, mul_zero]
        intro j hj
        have hjM : j ≠ M := by
          have := Finset.mem_range.mp hj
          omega
        simp [hjM]

private lemma monomial_polarize {d M : ℕ} (a : Fin d → ℕ) (haM : ∑ r, a r ≤ M)
    (x : Fin d → ℝ) :
    ((∑ r, a r).factorial : ℝ) * ∏ r, x r ^ a r =
      ∑ s : Fin d → Fin (M + 1),
        (if ∀ r, (s r : ℕ) ≤ a r then
          (-1 : ℝ) ^ (∑ r, (a r - s r)) * (∏ r, (Nat.choose (a r) (s r) : ℝ))
        else 0) * (∑ r, (s r : ℝ) * x r) ^ (∑ r, a r) := by
  let m := ∑ r, a r
  change (m.factorial : ℝ) * ∏ r, x r ^ a r =
    ∑ s : Fin d → Fin (M + 1),
      (if ∀ r, (s r : ℕ) ≤ a r then
        (-1 : ℝ) ^ (∑ r, (a r - s r)) * (∏ r, (Nat.choose (a r) (s r) : ℝ))
      else 0) * (∑ r, (s r : ℝ) * x r) ^ m
  have hexp : ∀ s : Fin d → Fin (M + 1),
      (∑ r : Fin d, (s r : ℝ) * x r) ^ m =
        ∑ k ∈ Finset.piAntidiag Finset.univ m,
          (Nat.multinomial Finset.univ k : ℝ) *
            (∏ r : Fin d, (s r : ℝ) ^ k r) * (∏ r : Fin d, x r ^ k r) := by
    intro s
    rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun r => (s r : ℝ) * x r) m]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_congr rfl fun r _ => mul_pow (s r : ℝ) (x r) (k r),
      Finset.prod_mul_distrib, mul_assoc]
  rw [Finset.sum_congr rfl fun s _ => by rw [hexp s, Finset.mul_sum]]
  rw [Finset.sum_comm]
  have hswap : ∀ k ∈ Finset.piAntidiag Finset.univ m,
      (∑ s : Fin d → Fin (M + 1),
        (if ∀ r, (s r : ℕ) ≤ a r then
          (-1 : ℝ) ^ (∑ r, (a r - s r)) * (∏ r, (Nat.choose (a r) (s r) : ℝ))
        else 0) *
        ((Nat.multinomial Finset.univ k : ℝ) *
          (∏ r : Fin d, (s r : ℝ) ^ k r) * (∏ r : Fin d, x r ^ k r))) =
        (Nat.multinomial Finset.univ k : ℝ) * (∏ r : Fin d, x r ^ k r) *
          (∏ r : Fin d, ∑ j ∈ Finset.range (a r + 1),
            (-1 : ℝ) ^ (a r - j) * (Nat.choose (a r) j : ℝ) * (j : ℝ) ^ k r) := by
    intro k _
    have hterm : ∀ s : Fin d → Fin (M + 1),
        (if ∀ r, (s r : ℕ) ≤ a r then
          (-1 : ℝ) ^ (∑ r, (a r - s r)) * (∏ r, (Nat.choose (a r) (s r) : ℝ))
        else 0) *
        ((Nat.multinomial Finset.univ k : ℝ) *
          (∏ r : Fin d, (s r : ℝ) ^ k r) * (∏ r : Fin d, x r ^ k r)) =
          (Nat.multinomial Finset.univ k : ℝ) * (∏ r : Fin d, x r ^ k r) *
            (∏ r : Fin d, if (s r : ℕ) ≤ a r then
              (-1 : ℝ) ^ (a r - s r) * (Nat.choose (a r) (s r) : ℝ) * (s r : ℝ) ^ k r else 0) := by
      intro s
      by_cases hs : ∀ r, (s r : ℕ) ≤ a r
      · rw [if_pos hs]
        have hp1 : ∏ r : Fin d, (if (s r : ℕ) ≤ a r then
            (-1 : ℝ) ^ (a r - s r) * (Nat.choose (a r) (s r) : ℝ) * (s r : ℝ) ^ k r else 0) =
            ∏ r : Fin d, (-1 : ℝ) ^ (a r - s r) * (Nat.choose (a r) (s r) : ℝ) * (s r : ℝ) ^ k r :=
          Finset.prod_congr rfl fun r _ => if_pos (hs r)
        rw [hp1, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum]
        ring
      · rw [if_neg hs, zero_mul]
        push Not at hs
        rcases hs with ⟨r0, hr0⟩
        have hp0 : ∏ r : Fin d, (if (s r : ℕ) ≤ a r then
            (-1 : ℝ) ^ (a r - s r) * (Nat.choose (a r) (s r) : ℝ) * (s r : ℝ) ^ k r else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r0) (if_neg (not_le.mpr hr0))
        rw [hp0, mul_zero]
    have hps : ∑ s : Fin d → Fin (M + 1), ∏ r : Fin d,
        (if (s r : ℕ) ≤ a r then
          (-1 : ℝ) ^ (a r - s r) * (Nat.choose (a r) (s r) : ℝ) * (s r : ℝ) ^ k r
        else 0) =
        ∏ r : Fin d, ∑ j : Fin (M + 1),
          (if (j : ℕ) ≤ a r then
            (-1 : ℝ) ^ (a r - j) * (Nat.choose (a r) j : ℝ) * (j : ℝ) ^ k r
          else 0) :=
      (Fintype.prod_sum (fun r (j : Fin (M + 1)) =>
        if (j : ℕ) ≤ a r then
          (-1 : ℝ) ^ (a r - j) * (Nat.choose (a r) j : ℝ) * (j : ℝ) ^ k r
        else 0)).symm
    rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.mul_sum, hps]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    have har : a r ≤ M := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)).trans haM
    rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ a r then
      (-1 : ℝ) ^ (a r - j) * (Nat.choose (a r) j : ℝ) * (j : ℝ) ^ k r else 0)]
    have hcut : ∀ j ∈ Finset.range (M + 1),
        (if j ≤ a r then (-1 : ℝ) ^ (a r - j) * (Nat.choose (a r) j : ℝ) * (j : ℝ) ^ k r else 0) =
          (if j ∈ Finset.range (a r + 1) then
            (-1 : ℝ) ^ (a r - j) * (Nat.choose (a r) j : ℝ) * (j : ℝ) ^ k r else 0) := by
      intro j _
      simp [Finset.mem_range]
    rw [Finset.sum_congr rfl hcut, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.range_mono (by omega))]
  rw [Finset.sum_congr rfl hswap]
  have ha_mem : a ∈ Finset.piAntidiag Finset.univ m :=
    Finset.mem_piAntidiag.mpr ⟨rfl, fun r _ => Finset.mem_univ r⟩
  rw [Finset.sum_eq_single a]
  · have hprod_a : ∏ r : Fin d, ∑ j ∈ Finset.range (a r + 1),
        (-1 : ℝ) ^ (a r - j) * (Nat.choose (a r) j : ℝ) * (j : ℝ) ^ a r =
        ∏ r : Fin d, ((a r).factorial : ℝ) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [altSum_pow (a r) (a r) le_rfl, if_pos rfl]
    rw [hprod_a]
    have hmult : (Nat.multinomial Finset.univ a : ℝ) * ∏ r : Fin d, ((a r).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast (mul_comm _ _).trans (Nat.multinomial_spec Finset.univ a)
    rw [← hmult]
    ring
  · intro k hk hka
    have hk_sum : ∑ r : Fin d, k r = m := (Finset.mem_piAntidiag.mp hk).1
    have hlt : ∃ r0 : Fin d, k r0 < a r0 := by
      by_contra hge
      push Not at hge
      apply hka
      ext r
      by_contra hne
      have hgt : a r < k r := lt_of_le_of_ne (hge r) (Ne.symm hne)
      have hsum_lt : ∑ i : Fin d, a i < ∑ i : Fin d, k i :=
        Finset.sum_lt_sum (fun i _ => hge i) ⟨r, Finset.mem_univ r, hgt⟩
      exact (hk_sum.symm ▸ hsum_lt).false
    rcases hlt with ⟨r0, hr0⟩
    have hzero : ∏ r : Fin d, ∑ j ∈ Finset.range (a r + 1),
        (-1 : ℝ) ^ (a r - j) * (Nat.choose (a r) j : ℝ) * (j : ℝ) ^ k r = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ r0) ?_
      rw [altSum_pow (a r0) (k r0) hr0.le, if_neg hr0.ne]
    rw [hzero, mul_zero]
  · intro hnot
    exact absurd ha_mem hnot

private noncomputable def wCoeff {d : ℕ} (N : ℕ) (j l : Fin d → Fin (N + 1)) : ℝ :=
  ∏ r : Fin d,
    if (l r : ℕ) ≤ N - j r then
      (Nat.choose N (j r) : ℝ) * (Nat.choose (N - j r) (l r) : ℝ) * (-1 : ℝ) ^ (l r : ℕ)
    else 0

private lemma mvWeight_eq_sum_monomial (d N : ℕ) (j : Fin d → Fin (N + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    mvWeight N j x =
      ∑ l : Fin d → Fin (N + 1),
        wCoeff N j l * ∏ r : Fin d, (x r) ^ ((j r : ℕ) + (l r : ℕ)) := by
  unfold mvWeight
  have hfac : ∀ r : Fin d, bernWeight N (j r) (x r) =
      ∑ k : Fin (N + 1),
        (if (k : ℕ) ≤ N - j r then
          (Nat.choose N (j r) : ℝ) * (Nat.choose (N - j r) k : ℝ) * (-1 : ℝ) ^ (k : ℕ) *
            (x r) ^ ((j r : ℕ) + (k : ℕ))
        else 0) := by
    intro r
    unfold bernWeight
    have hsub := add_pow (-x r) (1 : ℝ) (N - j r)
    rw [neg_add_eq_sub] at hsub
    rw [hsub, Fin.sum_univ_eq_sum_range (fun k =>
      if k ≤ N - j r then
        (Nat.choose N (j r) : ℝ) * (Nat.choose (N - j r) k : ℝ) * (-1 : ℝ) ^ k *
          (x r) ^ ((j r : ℕ) + k)
      else 0)]
    have hcut : ∀ k ∈ Finset.range (N + 1),
        (if k ≤ N - j r then
          (Nat.choose N (j r) : ℝ) * (Nat.choose (N - j r) k : ℝ) * (-1 : ℝ) ^ k *
            (x r) ^ ((j r : ℕ) + k)
        else 0) =
          (if k ∈ Finset.range (N - j r + 1) then
            (Nat.choose N (j r) : ℝ) * (Nat.choose (N - j r) k : ℝ) * (-1 : ℝ) ^ k *
              (x r) ^ ((j r : ℕ) + k)
          else 0) := by
      intro k _
      simp [Finset.mem_range]
    rw [Finset.sum_congr rfl hcut, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.range_mono (by omega))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, pow_add]
    ring
  rw [Finset.prod_congr rfl fun r _ => hfac r, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ∀ r, (l r : ℕ) ≤ N - j r
  · have hp : ∏ r : Fin d, (if (l r : ℕ) ≤ N - j r then
        (Nat.choose N (j r) : ℝ) * (Nat.choose (N - j r) (l r) : ℝ) * (-1 : ℝ) ^ (l r : ℕ) *
          (x r) ^ ((j r : ℕ) + (l r : ℕ))
        else 0) =
        ∏ r : Fin d,
          ((Nat.choose N (j r) : ℝ) * (Nat.choose (N - j r) (l r) : ℝ) * (-1 : ℝ) ^ (l r : ℕ)) *
            (x r) ^ ((j r : ℕ) + (l r : ℕ)) :=
      Finset.prod_congr rfl fun r _ => if_pos (hl r)
    rw [hp, Finset.prod_mul_distrib]
    congr 1
    unfold wCoeff
    exact Finset.prod_congr rfl fun r _ => (if_pos (hl r)).symm
  · push Not at hl
    rcases hl with ⟨r0, hr0⟩
    have hL : ∏ r : Fin d, (if (l r : ℕ) ≤ N - j r then
        (Nat.choose N (j r) : ℝ) * (Nat.choose (N - j r) (l r) : ℝ) * (-1 : ℝ) ^ (l r : ℕ) *
          (x r) ^ ((j r : ℕ) + (l r : ℕ))
        else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r0) (if_neg (not_le.mpr hr0))
    have hw : wCoeff N j l = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r0) (if_neg (not_le.mpr hr0))
    rw [hL, hw, zero_mul]

private lemma bernPoly_inRidgeClass {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃ G : EuclideanSpace ℝ (Fin d) → ℝ,
      InRidgeClass d G ∧ ∀ x ∈ unitCube d, G x = bernPoly F N x := by
  let M := 2 * d * N
  let ι := (Fin d → Fin (N + 1)) × (Fin d → Fin (N + 1)) × (Fin d → Fin (M + 1))
  let deg : ι → Fin d → ℕ := fun p r => (p.1 r : ℕ) + (p.2.1 r : ℕ)
  let totDeg : ι → ℕ := fun p => ∑ r : Fin d, deg p r
  let coeff : ι → ℝ := fun p =>
    F (gridPt d N p.1) * wCoeff N p.1 p.2.1 *
      ((if ∀ r, (p.2.2 r : ℕ) ≤ deg p r then
        (-1 : ℝ) ^ (∑ r, (deg p r - p.2.2 r)) * (∏ r, (Nat.choose (deg p r) (p.2.2 r) : ℝ))
      else 0) / ((totDeg p).factorial : ℝ))
  let v0 : ι → EuclideanSpace ℝ (Fin d) := fun p => WithLp.toLp 2 fun r => (p.2.2 r : ℝ)
  let f0 : ι → ℝ → ℝ := fun p t => coeff p * (min (max t 0) (totDeg p : ℝ)) ^ (totDeg p)
  let n := Fintype.card ι
  have hn : 1 ≤ n := Fintype.card_pos (α := ι)
  let e := (Fintype.equivFin ι).symm
  let f : Fin n → ℝ → ℝ := fun k => f0 (e k)
  let v : Fin n → EuclideanSpace ℝ (Fin d) := fun k => v0 (e k)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ∑ k : Fin n, f k (inner ℝ (v k) x)
  refine ⟨G, ⟨n, hn, f, v, ?_, fun _ => rfl⟩, ?_⟩
  · intro k
    refine ⟨?_, |coeff (e k)| * ((totDeg (e k) : ℝ)) ^ (totDeg (e k)), fun t => ?_⟩
    · dsimp [f, f0]
      continuity
    · dsimp [f, f0]
      have h0 : 0 ≤ min (max t 0) (totDeg (e k) : ℝ) := le_min (le_max_right _ _) (Nat.cast_nonneg _)
      have hm : min (max t 0) (totDeg (e k) : ℝ) ≤ (totDeg (e k) : ℝ) := min_le_right _ _
      rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hm _) (abs_nonneg _)
  · intro x hx
    change ∑ k : Fin n, f0 (e k) (inner ℝ (v0 (e k)) x) = bernPoly F N x
    rw [Equiv.sum_comp e fun p => f0 p (inner ℝ (v0 p) x)]
    unfold bernPoly
    have hprod_sum : ∑ p : ι, f0 p (inner ℝ (v0 p) x) =
        ∑ j : Fin d → Fin (N + 1), ∑ l : Fin d → Fin (N + 1), ∑ s : Fin d → Fin (M + 1),
          f0 (j, l, s) (inner ℝ (v0 (j, l, s)) x) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => Fintype.sum_prod_type _
    rw [hprod_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mvWeight_eq_sum_monomial d N j x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have haM : ∑ r : Fin d, ((j r : ℕ) + (l r : ℕ)) ≤ M := by
      have hterm : ∀ r : Fin d, (j r : ℕ) + (l r : ℕ) ≤ 2 * N := fun r => by
        have h1 : (j r : ℕ) ≤ N := Nat.le_of_lt_succ (j r).isLt
        have h2 : (l r : ℕ) ≤ N := Nat.le_of_lt_succ (l r).isLt
        omega
      calc ∑ r : Fin d, ((j r : ℕ) + (l r : ℕ))
          ≤ ∑ _r : Fin d, (2 * N) := Finset.sum_le_sum fun r _ => hterm r
        _ = 2 * d * N := by simp; ring
    have hpol := monomial_polarize (d := d) (M := M) (fun r => (j r : ℕ) + (l r : ℕ)) haM
      (fun r => x r)
    have hinner : ∀ s : Fin d → Fin (M + 1),
        (∀ r, (s r : ℕ) ≤ (j r : ℕ) + (l r : ℕ)) →
          f0 (j, l, s) (inner ℝ (v0 (j, l, s)) x) =
            F (gridPt d N j) * wCoeff N j l /
              (((∑ r : Fin d, ((j r : ℕ) + (l r : ℕ))).factorial : ℝ)) *
              ((-1 : ℝ) ^ (∑ r, ((j r : ℕ) + (l r : ℕ) - s r)) *
                (∏ r, (Nat.choose ((j r : ℕ) + (l r : ℕ)) (s r) : ℝ)) *
                (∑ r : Fin d, (s r : ℝ) * x r) ^ (∑ r : Fin d, ((j r : ℕ) + (l r : ℕ)))) := by
      intro s hs
      have hip : inner ℝ (v0 (j, l, s)) x = ∑ r : Fin d, (s r : ℝ) * x r := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [v0, dotProduct, mul_comm]
      have hnonneg : 0 ≤ ∑ r : Fin d, (s r : ℝ) * x r :=
        Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (hx r).1
      have hle : ∑ r : Fin d, (s r : ℝ) * x r ≤
          (∑ r : Fin d, ((j r : ℕ) + (l r : ℕ)) : ℝ) := by
        calc ∑ r : Fin d, (s r : ℝ) * x r
            ≤ ∑ r : Fin d, ((j r : ℕ) + (l r : ℕ) : ℝ) * 1 := by
              refine Finset.sum_le_sum fun r _ => ?_
              have hsr : (s r : ℝ) ≤ ((j r : ℕ) + (l r : ℕ) : ℝ) := by exact_mod_cast hs r
              exact mul_le_mul hsr (hx r).2 (hx r).1 (by positivity)
          _ = _ := by simp
      dsimp [f0, coeff, deg, totDeg]
      rw [hip, if_pos hs, max_eq_left hnonneg, min_eq_left (by exact_mod_cast hle)]
      ring
    have hzero : ∀ s : Fin d → Fin (M + 1),
        ¬ (∀ r, (s r : ℕ) ≤ (j r : ℕ) + (l r : ℕ)) →
          f0 (j, l, s) (inner ℝ (v0 (j, l, s)) x) = 0 := by
      intro s hs
      dsimp [f0, coeff, deg, totDeg]
      rw [if_neg hs]
      ring
    have hsum_s : ∑ s : Fin d → Fin (M + 1), f0 (j, l, s) (inner ℝ (v0 (j, l, s)) x) =
        F (gridPt d N j) * wCoeff N j l /
          (((∑ r : Fin d, ((j r : ℕ) + (l r : ℕ))).factorial : ℝ)) *
          ∑ s : Fin d → Fin (M + 1),
            (if ∀ r, (s r : ℕ) ≤ (j r : ℕ) + (l r : ℕ) then
              (-1 : ℝ) ^ (∑ r, ((j r : ℕ) + (l r : ℕ) - s r)) *
                (∏ r, (Nat.choose ((j r : ℕ) + (l r : ℕ)) (s r) : ℝ))
            else 0) * (∑ r, (s r : ℝ) * x r) ^ (∑ r, ((j r : ℕ) + (l r : ℕ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : ∀ r, (s r : ℕ) ≤ (j r : ℕ) + (l r : ℕ)
      · rw [hinner s hs, if_pos hs]
      · rw [hzero s hs, if_neg hs, zero_mul, mul_zero]
    rw [hsum_s, ← hpol]
    have hfac_ne : (((∑ r : Fin d, ((j r : ℕ) + (l r : ℕ))).factorial : ℝ)) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    field_simp [hfac_ne]

theorem main_proof : type_of% @OMA.S_mo_346254.main := by
  intro d hd
  refine ⟨⟨Real.sqrt d, Real.sqrt_nonneg d⟩, ?_, ?_⟩
  · have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact Real.sqrt_pos.mpr hdpos
  · intro F hF ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((d : ℝ) / (4 * ε ^ 2))
    have hN1 : 1 ≤ N := by
      have hpos : (0 : ℝ) < (d : ℝ) / (4 * ε ^ 2) := by
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        positivity
      have : (0 : ℝ) < N := hpos.trans hN
      exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this)
    obtain ⟨G, hG_ridge, hG_eq⟩ := bernPoly_inRidgeClass (d := d) (N := N) F
    refine ⟨G, hG_ridge, ?_, ?_⟩
    · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [hG_eq x hx, hG_eq y hy]
      exact (bernPoly_lipschitz hN1 hF).dist_le_mul x hx y hy
    · intro x hx
      rw [hG_eq x hx]
      have hsq : |bernPoly F N x - F x| ^ 2 ≤ (d : ℝ) / (4 * (N : ℝ)) :=
        bernPoly_approx hN1 hF hx
      have hlt : (d : ℝ) / (4 * (N : ℝ)) < ε ^ 2 := by
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
        rw [div_lt_iff₀ (by positivity)]
        have h1 : (d : ℝ) < (N : ℝ) * (4 * ε ^ 2) := (div_lt_iff₀ (by positivity)).mp hN
        linarith
      have hsq_lt : |bernPoly F N x - F x| ^ 2 < ε ^ 2 := hsq.trans_lt hlt
      nlinarith [abs_nonneg (bernPoly F N x - F x), hε]

end MO346254

theorem OMA.solution : type_of% @OMA.S_mo_346254.main := MO346254.main_proof
