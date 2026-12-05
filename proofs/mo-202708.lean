import OMAStatements.S_mo_202708

open Filter Topology
open scoped ENNReal InnerProductSpace
open OMA.S_mo_202708

namespace OMA.P_mo_202708

/-! ### Section 1: Hilbert space `H = ℓ²(ℕ, ℝ)` helpers -/

private abbrev H := lp (fun _ : ℕ => ℝ) 2

private lemma summable_sq_of_mem_H (v : H) : Summable (fun i : ℕ => (v i) ^ 2) := by
  have h := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp v)
  simpa [Real.norm_eq_abs, sq_abs] using h

private noncomputable def mkH (f : ℕ → ℝ) (hf : Summable (fun i : ℕ => (f i) ^ 2)) : H :=
  ⟨f, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
    (by simpa [Real.norm_eq_abs, sq_abs] using hf)⟩

private lemma inner_H_eq_tsum (v w : H) : ⟪v, w⟫_ℝ = ∑' i : ℕ, v i * w i := by
  rw [lp.inner_eq_tsum]
  congr 1; ext i
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_H_eq_tsum (v : H) : ‖v‖ ^ 2 = ∑' i : ℕ, (v i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_H_eq_tsum]
  congr 1; ext i; ring

private lemma abs_apply_le_norm_H (v : H) (i : ℕ) : |v i| ≤ ‖v‖ := by
  have h := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) v i
  simpa [Real.norm_eq_abs] using h

private noncomputable def eVec (a : ℕ) : H := lp.single 2 a (1 : ℝ)

private lemma eVec_apply (a i : ℕ) : eVec a i = if i = a then 1 else 0 := by
  unfold eVec
  by_cases h : i = a
  · subst h; simp
  · rw [if_neg h]
    exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 a (1 : ℝ) h

private lemma inner_eVec_left (a : ℕ) (v : H) : ⟪eVec a, v⟫_ℝ = v a := by
  rw [inner_H_eq_tsum]
  rw [tsum_eq_single a]
  · simp [eVec_apply]
  · intro i hi; simp [eVec_apply, hi]

private lemma norm_eVec (a : ℕ) : ‖eVec a‖ = 1 := by
  have hsq : ‖eVec a‖ ^ 2 = 1 := by
    rw [norm_sq_H_eq_tsum, tsum_eq_single a]
    · simp [eVec_apply]
    · intro i hi; simp [eVec_apply, hi]
  nlinarith [norm_nonneg (eVec a)]

private noncomputable def absVec (v : H) : H :=
  mkH (fun i => |v i|) (by simpa [sq_abs] using summable_sq_of_mem_H v)

private lemma absVec_apply (v : H) (i : ℕ) : absVec v i = |v i| := rfl

private lemma norm_absVec (v : H) : ‖absVec v‖ = ‖v‖ := by
  have hsq : ‖absVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_H_eq_tsum, norm_sq_H_eq_tsum]
    congr 1; ext i; simp [absVec_apply]
  nlinarith [norm_nonneg (absVec v), norm_nonneg v]

/-! ### Section 2: The Hankel kernel `K` and operator `K_q` on `H` -/

private noncomputable def hankelK (q : ℝ) (i j : ℕ) : ℝ :=
  Real.sqrt q ^ (i + j + 2) / (1 - q ^ (i + j + 2))

private lemma hankelK_symm (q : ℝ) (i j : ℕ) : hankelK q i j = hankelK q j i := by
  unfold hankelK
  have : i + j + 2 = j + i + 2 := by omega
  rw [this]

private lemma hankelK_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i j : ℕ) :
    0 < hankelK q i j := by
  unfold hankelK
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hqpow : q ^ (i + j + 2) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
  exact div_pos (pow_pos hs _) (by linarith)

private lemma hankelK_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i j : ℕ) :
    hankelK q i j ≤ Real.sqrt q ^ (i + 1) * Real.sqrt q ^ (j + 1) / (1 - q ^ 2) := by
  unfold hankelK
  have hnum : Real.sqrt q ^ (i + j + 2) = Real.sqrt q ^ (i + 1) * Real.sqrt q ^ (j + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hnum]
  have hpow_le : q ^ (i + j + 2) ≤ q ^ 2 :=
    pow_le_pow_of_le_one hq0.le hq1.le (by omega)
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left (by positivity) h1mq2 (by linarith)

private lemma hankelK_sq_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i j : ℕ) :
    hankelK q i j ^ 2 ≤ q ^ (i + 1) * q ^ (j + 1) / (1 - q ^ 2) ^ 2 := by
  have hle := hankelK_le hq0 hq1 i j
  have hpos := (hankelK_pos hq0 hq1 i j).le
  have hsq := pow_le_pow_left₀ hpos hle 2
  have hrhs : (Real.sqrt q ^ (i + 1) * Real.sqrt q ^ (j + 1) / (1 - q ^ 2)) ^ 2 =
      q ^ (i + 1) * q ^ (j + 1) / (1 - q ^ 2) ^ 2 := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (i + 1) 2, mul_comm (j + 1) 2,
        pow_mul, pow_mul, Real.sq_sqrt hq0.le]
  rwa [hrhs] at hsq

private lemma summable_hankelK_row {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i : ℕ) :
    Summable (fun j : ℕ => hankelK q i j) := by
  have hs1 : Real.sqrt q < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hgeom : Summable (fun j : ℕ =>
      (Real.sqrt q ^ (i + 1) * Real.sqrt q / (1 - q ^ 2)) * Real.sqrt q ^ j) :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg q) hs1).mul_left _
  refine hgeom.of_nonneg_of_le (fun j => (hankelK_pos hq0 hq1 i j).le) fun j => ?_
  have hle := hankelK_le hq0 hq1 i j
  have hrew : Real.sqrt q ^ (i + 1) * Real.sqrt q ^ (j + 1) / (1 - q ^ 2) =
      (Real.sqrt q ^ (i + 1) * Real.sqrt q / (1 - q ^ 2)) * Real.sqrt q ^ j := by
    rw [pow_succ]; ring
  linarith

private lemma summable_hankelK_row_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i : ℕ) :
    Summable (fun j : ℕ => hankelK q i j ^ 2) := by
  have hgeom : Summable (fun j : ℕ => (q ^ (i + 1) * q / (1 - q ^ 2) ^ 2) * q ^ j) :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left _
  refine hgeom.of_nonneg_of_le (fun j => sq_nonneg _) fun j => ?_
  have hle := hankelK_sq_le hq0 hq1 i j
  have hrew : q ^ (i + 1) * q ^ (j + 1) / (1 - q ^ 2) ^ 2 =
      (q ^ (i + 1) * q / (1 - q ^ 2) ^ 2) * q ^ j := by
    rw [pow_succ]; ring
  linarith

private noncomputable def hankelRow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i : ℕ) : H :=
  mkH (fun j => hankelK q i j) (summable_hankelK_row_sq hq0 hq1 i)

private lemma hankelRow_apply {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i j : ℕ) :
    hankelRow hq0 hq1 i j = hankelK q i j := rfl

private lemma summable_hankelRow_norm_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun i : ℕ => ‖hankelRow hq0 hq1 i‖ ^ 2) := by
  have hgeom : Summable (fun i : ℕ =>
      (q ^ 2 / ((1 - q ^ 2) ^ 2 * (1 - q))) * q ^ i) :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left _
  refine hgeom.of_nonneg_of_le (fun i => sq_nonneg _) fun i => ?_
  rw [norm_sq_H_eq_tsum]
  have hdom : Summable (fun j : ℕ => (q ^ (i + 1) * q / (1 - q ^ 2) ^ 2) * q ^ j) :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left _
  have hle : ∑' j : ℕ, (hankelRow hq0 hq1 i j) ^ 2 ≤
      ∑' j : ℕ, (q ^ (i + 1) * q / (1 - q ^ 2) ^ 2) * q ^ j :=
    (summable_hankelK_row_sq hq0 hq1 i).tsum_le_tsum (fun j => by
      have h := hankelK_sq_le hq0 hq1 i j
      rw [hankelRow_apply]
      have hrew : q ^ (i + 1) * q ^ (j + 1) / (1 - q ^ 2) ^ 2 =
          (q ^ (i + 1) * q / (1 - q ^ 2) ^ 2) * q ^ j := by rw [pow_succ]; ring
      linarith) hdom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1] at hle
  have hrew : q ^ (i + 1) * q / (1 - q ^ 2) ^ 2 * (1 - q)⁻¹ =
      q ^ 2 / ((1 - q ^ 2) ^ 2 * (1 - q)) * q ^ i := by
    rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  linarith

private lemma summable_hankelRow_inner_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v : H) :
    Summable (fun i : ℕ => ⟪hankelRow hq0 hq1 i, v⟫_ℝ ^ 2) := by
  refine ((summable_hankelRow_norm_sq hq0 hq1).mul_right (‖v‖ ^ 2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) fun i => ?_
  have hcs := abs_real_inner_le_norm (hankelRow hq0 hq1 i) v
  simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hcs 2

private noncomputable def hankelOp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => mkH (fun i => ⟪hankelRow hq0 hq1 i, v⟫_ℝ) (summable_hankelRow_inner_sq hq0 hq1 v)
      map_add' := fun v w => by
        ext i; exact inner_add_right (hankelRow hq0 hq1 i) v w
      map_smul' := fun c v => by
        ext i; exact inner_smul_right (hankelRow hq0 hq1 i) v c }
    (Real.sqrt (∑' i : ℕ, ‖hankelRow hq0 hq1 i‖ ^ 2))
    (fun v => by
      let y : H := mkH (fun i => ⟪hankelRow hq0 hq1 i, v⟫_ℝ) (summable_hankelRow_inner_sq hq0 hq1 v)
      change ‖y‖ ≤ _
      have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt (∑' i : ℕ, ‖hankelRow hq0 hq1 i‖ ^ 2) * ‖v‖) ^ 2 := by
        rw [norm_sq_H_eq_tsum, mul_pow,
            Real.sq_sqrt (tsum_nonneg fun i => sq_nonneg _), ← tsum_mul_right]
        exact (summable_hankelRow_inner_sq hq0 hq1 v).tsum_le_tsum (fun i => by
          change ⟪hankelRow hq0 hq1 i, v⟫_ℝ ^ 2 ≤ ‖hankelRow hq0 hq1 i‖ ^ 2 * ‖v‖ ^ 2
          have hcs := abs_real_inner_le_norm (hankelRow hq0 hq1 i) v
          simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hcs 2)
          ((summable_hankelRow_norm_sq hq0 hq1).mul_right (‖v‖ ^ 2))
      have hrhs_nn : 0 ≤ Real.sqrt (∑' i : ℕ, ‖hankelRow hq0 hq1 i‖ ^ 2) * ‖v‖ := by positivity
      nlinarith [norm_nonneg y])

private lemma hankelOp_apply {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v : H) (i : ℕ) :
    hankelOp hq0 hq1 v i = ∑' j : ℕ, hankelK q i j * v j := by
  change ⟪hankelRow hq0 hq1 i, v⟫_ℝ = _
  rw [inner_H_eq_tsum]
  rfl

private lemma hankelOp_eVec_apply {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a i : ℕ) :
    hankelOp hq0 hq1 (eVec a) i = hankelK q i a := by
  rw [hankelOp_apply, tsum_eq_single a]
  · simp [eVec_apply]
  · intro j hj; simp [eVec_apply, hj]

private lemma hankelOp_eVec_norm_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a : ℕ) :
    ‖hankelOp hq0 hq1 (eVec a)‖ ^ 2 = ‖hankelRow hq0 hq1 a‖ ^ 2 := by
  rw [norm_sq_H_eq_tsum, norm_sq_H_eq_tsum]
  congr 1; ext i
  rw [hankelOp_eVec_apply, hankelRow_apply, hankelK_symm]

private lemma summable_hankelK_pair {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v w : H) :
    Summable (fun p : ℕ × ℕ => hankelK q p.1 p.2 * v p.1 * w p.2) := by
  have hnorm : Summable (fun p : ℕ × ℕ => ‖hankelK q p.1 p.2 * v p.1 * w p.2‖) := by
    have h1 : Summable (fun p : ℕ × ℕ => hankelK q p.1 p.2 ^ 2) := by
      rw [summable_prod_of_nonneg (fun _ => sq_nonneg _)]
      refine ⟨fun i => summable_hankelK_row_sq hq0 hq1 i, ?_⟩
      simpa [norm_sq_H_eq_tsum, hankelRow_apply] using summable_hankelRow_norm_sq hq0 hq1
    have h2 : Summable (fun p : ℕ × ℕ => (v p.1) ^ 2 * (w p.2) ^ 2) :=
      (summable_sq_of_mem_H v).mul_of_nonneg (summable_sq_of_mem_H w)
        (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    refine (h1.add h2).of_nonneg_of_le (fun _ => norm_nonneg _) fun ⟨i, j⟩ => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (hankelK_pos hq0 hq1 i j)]
    nlinarith [sq_nonneg (hankelK q i j - |v i| * |w j|), sq_abs (v i), sq_abs (w j)]
  exact hnorm.of_norm

private lemma inner_hankelOp_eq_tsum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v w : H) :
    ⟪v, hankelOp hq0 hq1 w⟫_ℝ = ∑' i : ℕ, ∑' j : ℕ, hankelK q i j * v i * w j := by
  rw [inner_H_eq_tsum]
  congr 1; ext i
  rw [hankelOp_apply, ← tsum_mul_left]
  congr 1; ext j; ring

private lemma hankelOp_symm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v w : H) :
    ⟪v, hankelOp hq0 hq1 w⟫_ℝ = ⟪hankelOp hq0 hq1 v, w⟫_ℝ := by
  rw [real_inner_comm w (hankelOp hq0 hq1 v), inner_hankelOp_eq_tsum, inner_hankelOp_eq_tsum]
  have hsum := summable_hankelK_pair hq0 hq1 v w
  rw [← Summable.tsum_comm (f := fun i j => hankelK q i j * v i * w j) hsum]
  congr 1; ext j; congr 1; ext i
  rw [hankelK_symm]; ring

/-! ### Section 3: Positive semidefiniteness and explicit `q / (1 - q)` lower bound -/

private noncomputable def phiVec {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) : H :=
  mkH (fun i => Real.sqrt q ^ ((2 * m + 1) * (i + 1))) (by
    have hpow : ∀ i : ℕ, (Real.sqrt q ^ ((2 * m + 1) * (i + 1))) ^ 2 =
        q ^ (2 * m + 1) * (q ^ (2 * m + 1)) ^ i := by
      intro i
      rw [← pow_mul, mul_comm ((2 * m + 1) * (i + 1)) 2, pow_mul, Real.sq_sqrt hq0.le,
          mul_add, mul_one, pow_add, pow_mul]
      ring
    simp_rw [hpow]
    exact (summable_geometric_of_lt_one (pow_nonneg hq0.le _)
      (pow_lt_one₀ hq0.le hq1 (by omega))).mul_left _)

private lemma phiVec_apply {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m i : ℕ) :
    phiVec hq0 hq1 m i = Real.sqrt q ^ ((2 * m + 1) * (i + 1)) := rfl

private lemma hankelK_eq_tsum_phi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (i j : ℕ) :
    hankelK q i j = ∑' m : ℕ, phiVec hq0 hq1 m i * phiVec hq0 hq1 m j := by
  have hterm : ∀ m : ℕ, phiVec hq0 hq1 m i * phiVec hq0 hq1 m j =
      Real.sqrt q ^ (i + j + 2) * (q ^ (i + j + 2)) ^ m := by
    intro m
    simp only [phiVec_apply, ← pow_add]
    have hexp : (2 * m + 1) * (i + 1) + (2 * m + 1) * (j + 1) =
        (i + j + 2) + 2 * ((i + j + 2) * m) := by ring
    rw [hexp, pow_add, pow_mul, Real.sq_sqrt hq0.le, pow_mul]
  simp_rw [hterm, tsum_mul_left]
  rw [tsum_geometric_of_lt_one (pow_nonneg hq0.le _) (pow_lt_one₀ hq0.le hq1 (by omega))]
  unfold hankelK
  rw [div_eq_mul_inv]

private lemma inner_hankelOp_eq_tsum_phi_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v : H) :
    ⟪v, hankelOp hq0 hq1 v⟫_ℝ = ∑' m : ℕ, ⟪phiVec hq0 hq1 m, v⟫_ℝ ^ 2 := by
  let f : (ℕ × ℕ) × ℕ → ℝ := fun p =>
    (phiVec hq0 hq1 p.2 p.1.1 * v p.1.1) * (phiVec hq0 hq1 p.2 p.1.2 * v p.1.2)
  have hf_abs : Summable (fun p : (ℕ × ℕ) × ℕ => |f p|) := by
    have hprod1 : Summable (fun p : ℕ × ℕ => ∑' m : ℕ, |f (p, m)|) := by
      have hterm_eq : ∀ p : ℕ × ℕ, ∑' m : ℕ, |f (p, m)| = hankelK q p.1 p.2 * |v p.1| * |v p.2| := by
        intro ⟨i, j⟩
        have hpos : ∀ m : ℕ, |f ((i, j), m)| =
            (phiVec hq0 hq1 m i * phiVec hq0 hq1 m j) * (|v i| * |v j|) := by
          intro m
          simp only [f, abs_mul, phiVec_apply,
            abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg q) _)]
          ring
        simp_rw [hpos, tsum_mul_right, ← hankelK_eq_tsum_phi hq0 hq1 i j]
        ring
      simp_rw [hterm_eq]
      have hpair := summable_hankelK_pair hq0 hq1 (absVec v) (absVec v)
      simpa [absVec_apply] using hpair
    have hinner_summ : ∀ p : ℕ × ℕ, Summable (fun m : ℕ => |f (p, m)|) := by
      intro ⟨i, j⟩
      have hpos : ∀ m : ℕ, |f ((i, j), m)| =
          (Real.sqrt q ^ (i + j + 2) * |v i| * |v j|) * (q ^ (i + j + 2)) ^ m := by
        intro m
        simp only [f, abs_mul, phiVec_apply, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg q) _)]
        have hexp : Real.sqrt q ^ ((2 * m + 1) * (i + 1)) * Real.sqrt q ^ ((2 * m + 1) * (j + 1)) =
            Real.sqrt q ^ (i + j + 2) * (q ^ (i + j + 2)) ^ m := by
          rw [← pow_add]
          have h1 : (2 * m + 1) * (i + 1) + (2 * m + 1) * (j + 1) =
              (i + j + 2) + 2 * ((i + j + 2) * m) := by ring
          rw [h1, pow_add, pow_mul, Real.sq_sqrt hq0.le, pow_mul]
        calc Real.sqrt q ^ ((2 * m + 1) * (i + 1)) * |v i| *
              (Real.sqrt q ^ ((2 * m + 1) * (j + 1)) * |v j|)
            = (Real.sqrt q ^ ((2 * m + 1) * (i + 1)) * Real.sqrt q ^ ((2 * m + 1) * (j + 1))) *
              (|v i| * |v j|) := by ring
          _ = (Real.sqrt q ^ (i + j + 2) * (q ^ (i + j + 2)) ^ m) * (|v i| * |v j|) := by rw [hexp]
          _ = Real.sqrt q ^ (i + j + 2) * |v i| * |v j| * (q ^ (i + j + 2)) ^ m := by ring
      simp_rw [hpos]
      exact (summable_geometric_of_lt_one (pow_nonneg hq0.le _)
        (pow_lt_one₀ hq0.le hq1 (by omega))).mul_left _
    exact (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨hinner_summ, hprod1⟩
  have hf_summ : Summable f := (by simpa [Real.norm_eq_abs] using hf_abs : Summable (fun p => ‖f p‖)).of_norm
  have hlhs : ⟪v, hankelOp hq0 hq1 v⟫_ℝ = ∑' p : ℕ × ℕ, ∑' m : ℕ, f (p, m) := by
    rw [inner_hankelOp_eq_tsum, ← (summable_hankelK_pair hq0 hq1 v v).tsum_prod]
    congr 1; ext ⟨i, j⟩
    have hmul : ∀ m : ℕ, f ((i, j), m) =
        (phiVec hq0 hq1 m i * phiVec hq0 hq1 m j) * (v i * v j) := by
      intro m; simp only [f]; ring
    simp_rw [hmul, tsum_mul_right, ← hankelK_eq_tsum_phi hq0 hq1 i j]
    ring
  have hrhs : ∑' m : ℕ, ⟪phiVec hq0 hq1 m, v⟫_ℝ ^ 2 = ∑' m : ℕ, ∑' p : ℕ × ℕ, f (p, m) := by
    congr 1; ext m
    rw [sq, inner_H_eq_tsum]
    have hs1 : Summable (fun i : ℕ => phiVec hq0 hq1 m i * v i) := by
      have hnorm : Summable (fun i : ℕ => ‖phiVec hq0 hq1 m i * v i‖) := by
        refine ((summable_sq_of_mem_H (phiVec hq0 hq1 m)).add (summable_sq_of_mem_H v)).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun i => ?_
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|phiVec hq0 hq1 m i| - |v i|), sq_abs (phiVec hq0 hq1 m i), sq_abs (v i)]
      exact hnorm.of_norm
    have hprod := hs1.tsum_mul_tsum hs1 (by
      have hnorm : Summable (fun p : ℕ × ℕ => ‖(phiVec hq0 hq1 m p.1 * v p.1) * (phiVec hq0 hq1 m p.2 * v p.2)‖) := by
        have habs : Summable (fun i : ℕ => |phiVec hq0 hq1 m i * v i|) := by
          refine ((summable_sq_of_mem_H (phiVec hq0 hq1 m)).add (summable_sq_of_mem_H v)).of_nonneg_of_le
            (fun _ => abs_nonneg _) fun i => ?_
          rw [abs_mul]
          nlinarith [sq_nonneg (|phiVec hq0 hq1 m i| - |v i|), sq_abs (phiVec hq0 hq1 m i), sq_abs (v i)]
        simpa [Real.norm_eq_abs, abs_mul] using habs.mul_of_nonneg habs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
      exact hnorm.of_norm)
    exact hprod
  rw [hlhs, hrhs]
  exact (Summable.tsum_comm (f := fun p m => f (p, m)) hf_summ).symm

private lemma hankelOp_psd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (v : H) :
    0 ≤ ⟪v, hankelOp hq0 hq1 v⟫_ℝ := by
  rw [inner_hankelOp_eq_tsum_phi_sq]
  exact tsum_nonneg fun m => sq_nonneg _

private lemma exists_unit_vec_gt_q_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ v : H, ‖v‖ = 1 ∧ q / (1 - q) < ⟪v, hankelOp hq0 hq1 v⟫_ℝ := by
  let v₀ : H := mkH (fun i => Real.sqrt (1 - q) * Real.sqrt q ^ i) (by
    have hsq : ∀ i : ℕ, (Real.sqrt (1 - q) * Real.sqrt q ^ i) ^ 2 = (1 - q) * q ^ i := by
      intro i
      rw [mul_pow, Real.sq_sqrt (by linarith), ← pow_mul, mul_comm i 2, pow_mul, Real.sq_sqrt hq0.le]
    simp_rw [hsq]
    exact (summable_geometric_of_lt_one hq0.le hq1).mul_left _)
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [norm_sq_H_eq_tsum]
      have hterm : ∀ i : ℕ, (v₀ i) ^ 2 = (1 - q) * q ^ i := by
        intro i
        change (Real.sqrt (1 - q) * Real.sqrt q ^ i) ^ 2 = _
        rw [mul_pow, Real.sq_sqrt (by linarith), ← pow_mul, mul_comm i 2, pow_mul, Real.sq_sqrt hq0.le]
      simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
      have h1mq : 1 - q ≠ 0 := by linarith
      exact mul_inv_cancel₀ h1mq
    nlinarith [norm_nonneg v₀]
  have hphi0 : ⟪phiVec hq0 hq1 0, v₀⟫_ℝ ^ 2 = q / (1 - q) := by
    rw [inner_H_eq_tsum]
    have hterm : ∀ i : ℕ, phiVec hq0 hq1 0 i * v₀ i = (Real.sqrt (1 - q) * Real.sqrt q) * q ^ i := by
      intro i
      change Real.sqrt q ^ ((2 * 0 + 1) * (i + 1)) * (Real.sqrt (1 - q) * Real.sqrt q ^ i) = _
      simp only [mul_zero, zero_add, one_mul, pow_succ]
      have hsq : Real.sqrt q ^ i * Real.sqrt q ^ i = q ^ i := by
        rw [← mul_pow, Real.mul_self_sqrt hq0.le]
      calc Real.sqrt q ^ i * Real.sqrt q * (Real.sqrt (1 - q) * Real.sqrt q ^ i)
          = (Real.sqrt (1 - q) * Real.sqrt q) * (Real.sqrt q ^ i * Real.sqrt q ^ i) := by ring
        _ = (Real.sqrt (1 - q) * Real.sqrt q) * q ^ i := by rw [hsq]
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hq0.le]
    have h1mq : 1 - q ≠ 0 := by linarith
    field_simp [h1mq]
  have hphi1_pos : 0 < ⟪phiVec hq0 hq1 1, v₀⟫_ℝ ^ 2 := by
    have hterm_nn : ∀ i : ℕ, 0 ≤ phiVec hq0 hq1 1 i * v₀ i := by
      intro i
      change 0 ≤ Real.sqrt q ^ ((2 * 1 + 1) * (i + 1)) * (Real.sqrt (1 - q) * Real.sqrt q ^ i)
      positivity
    have hs1 : Summable (fun i : ℕ => phiVec hq0 hq1 1 i * v₀ i) := by
      have hnorm : Summable (fun i : ℕ => ‖phiVec hq0 hq1 1 i * v₀ i‖) := by
        refine ((summable_sq_of_mem_H (phiVec hq0 hq1 1)).add (summable_sq_of_mem_H v₀)).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun i => ?_
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|phiVec hq0 hq1 1 i| - |v₀ i|), sq_abs (phiVec hq0 hq1 1 i), sq_abs (v₀ i)]
      exact hnorm.of_norm
    have h0_pos : 0 < phiVec hq0 hq1 1 0 * v₀ 0 := by
      change 0 < Real.sqrt q ^ ((2 * 1 + 1) * (0 + 1)) * (Real.sqrt (1 - q) * Real.sqrt q ^ 0)
      have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
      have h1 : 0 < Real.sqrt (1 - q) := Real.sqrt_pos.mpr (by linarith)
      positivity
    have hgt : 0 < ⟪phiVec hq0 hq1 1, v₀⟫_ℝ := by
      rw [inner_H_eq_tsum]
      exact lt_of_lt_of_le h0_pos (hs1.le_tsum 0 fun i _ => hterm_nn i)
    exact sq_pos_of_pos hgt
  have hsumm_phi : Summable (fun m : ℕ => ⟪phiVec hq0 hq1 m, v₀⟫_ℝ ^ 2) := by
    have hbound : ∀ m : ℕ, ⟪phiVec hq0 hq1 m, v₀⟫_ℝ ^ 2 ≤ ‖phiVec hq0 hq1 m‖ ^ 2 * ‖v₀‖ ^ 2 := by
      intro m
      have hcs := abs_real_inner_le_norm (phiVec hq0 hq1 m) v₀
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hphi_norm : Summable (fun m : ℕ => ‖phiVec hq0 hq1 m‖ ^ 2) := by
      have hdom : Summable (fun m : ℕ => (q / (1 - q)) * (q ^ 2) ^ m) :=
        (summable_geometric_of_lt_one (sq_nonneg q) (by nlinarith)).mul_left _
      refine hdom.of_nonneg_of_le (fun _ => sq_nonneg _) fun m => ?_
      rw [norm_sq_H_eq_tsum]
      have hterm : ∀ i : ℕ, (phiVec hq0 hq1 m i) ^ 2 = q ^ (2 * m + 1) * (q ^ (2 * m + 1)) ^ i := by
        intro i
        rw [phiVec_apply, ← pow_mul, mul_comm ((2 * m + 1) * (i + 1)) 2, pow_mul,
            Real.sq_sqrt hq0.le, mul_add, mul_one, pow_add, pow_mul]
        ring
      simp_rw [hterm, tsum_mul_left]
      have hqpow_lt : q ^ (2 * m + 1) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
      rw [tsum_geometric_of_lt_one (pow_nonneg hq0.le _) hqpow_lt]
      have hqpow_le : q ^ (2 * m + 1) ≤ q := by
        simpa using pow_le_pow_of_le_one hq0.le hq1.le (show 1 ≤ 2 * m + 1 by omega)
      have hden : 1 - q ≤ 1 - q ^ (2 * m + 1) := by linarith
      have hnum : q ^ (2 * m + 1) = q * (q ^ 2) ^ m := by rw [pow_succ, pow_mul]; ring
      rw [hnum] at hden
      rw [hnum, ← div_eq_mul_inv]
      calc q * (q ^ 2) ^ m / (1 - q * (q ^ 2) ^ m)
          ≤ q * (q ^ 2) ^ m / (1 - q) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) hden
        _ = q / (1 - q) * (q ^ 2) ^ m := by ring
    exact (hphi_norm.mul_right (‖v₀‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) hbound
  refine ⟨v₀, hv₀_norm, ?_⟩
  rw [inner_hankelOp_eq_tsum_phi_sq]
  have htwo : ⟪phiVec hq0 hq1 0, v₀⟫_ℝ ^ 2 + ⟪phiVec hq0 hq1 1, v₀⟫_ℝ ^ 2 ≤
      ∑' m : ℕ, ⟪phiVec hq0 hq1 m, v₀⟫_ℝ ^ 2 := by
    have hsub := hsumm_phi.sum_le_tsum ({0, 1} : Finset ℕ) (fun _ _ => sq_nonneg _)
    simpa [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] using hsub
  linarith

/-! ### Section 4: Compactness of `hankelOp` via Tychonoff + Dominated Convergence -/

private lemma compact_subseq_hankelOp {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (v : ℕ → H) (hbdd : ∀ k : ℕ, ‖v k‖ ≤ 1) :
    ∃ (u : H) (φ : ℕ → ℕ), StrictMono φ ∧ ‖u‖ ≤ 1 ∧
      (∀ i : ℕ, Tendsto (fun m => v (φ m) i) atTop (nhds (u i))) ∧
      Tendsto (fun m => hankelOp hq0 hq1 (v (φ m))) atTop (nhds (hankelOp hq0 hq1 u)) := by
  let S : Set (ℕ → ℝ) := Set.pi Set.univ (fun _ : ℕ => Set.Icc (-1 : ℝ) 1)
  have hS_compact : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ k : ℕ, (fun i => v k i) ∈ S := by
    intro k i _
    have h1 := abs_apply_le_norm_H (v k) i
    rw [abs_le] at h1
    exact ⟨by linarith [hbdd k], by linarith [hbdd k]⟩
  obtain ⟨u₀, hu₀S, φ, hφ_mono, hφ_tend⟩ := hS_compact.tendsto_subseq hmem
  have hcoord : ∀ i : ℕ, Tendsto (fun m => v (φ m) i) atTop (nhds (u₀ i)) :=
    tendsto_pi_nhds.mp hφ_tend
  have hu₀_fin : ∀ F : Finset ℕ, ∑ i ∈ F, (u₀ i) ^ 2 ≤ 1 := by
    intro F
    have ht : Tendsto (fun m => ∑ i ∈ F, (v (φ m) i) ^ 2) atTop (nhds (∑ i ∈ F, (u₀ i) ^ 2)) :=
      tendsto_finsetSum F fun i _ => (hcoord i).pow 2
    refine le_of_tendsto ht (Filter.Eventually.of_forall fun m => ?_)
    calc ∑ i ∈ F, (v (φ m) i) ^ 2
        ≤ ∑' i : ℕ, (v (φ m) i) ^ 2 :=
          (summable_sq_of_mem_H (v (φ m))).sum_le_tsum F (fun _ _ => sq_nonneg _)
      _ = ‖v (φ m)‖ ^ 2 := (norm_sq_H_eq_tsum (v (φ m))).symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbdd (φ m)) 2
      _ = 1 := one_pow 2
  have hu₀_summ : Summable (fun i : ℕ => (u₀ i) ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) hu₀_fin
  let u : H := mkH u₀ hu₀_summ
  have hu_norm : ‖u‖ ≤ 1 := by
    have hsq : ‖u‖ ^ 2 ≤ 1 := by
      rw [norm_sq_H_eq_tsum]
      exact hu₀_summ.tsum_le_of_sum_le hu₀_fin
    nlinarith [norm_nonneg u]
  have hnorm_tend : Tendsto (fun m => hankelOp hq0 hq1 (v (φ m))) atTop (nhds (hankelOp hq0 hq1 u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun m => ‖hankelOp hq0 hq1 (v (φ m)) - hankelOp hq0 hq1 u‖ ^ 2)
        atTop (nhds 0) := by
      have hrew : ∀ m : ℕ, ‖hankelOp hq0 hq1 (v (φ m)) - hankelOp hq0 hq1 u‖ ^ 2 =
          ∑' i : ℕ, (⟪hankelRow hq0 hq1 i, v (φ m) - u⟫_ℝ) ^ 2 := by
        intro m
        rw [← map_sub, norm_sq_H_eq_tsum]
        rfl
      simp_rw [hrew]
      have hpt_row : ∀ i : ℕ, Tendsto (fun m => ⟪hankelRow hq0 hq1 i, v (φ m) - u⟫_ℝ ^ 2)
          atTop (nhds 0) := by
        intro i
        have hlin : Tendsto (fun m => ⟪hankelRow hq0 hq1 i, v (φ m) - u⟫_ℝ) atTop (nhds 0) := by
          have hts : ∀ m : ℕ, ⟪hankelRow hq0 hq1 i, v (φ m) - u⟫_ℝ =
              ∑' j : ℕ, hankelK q i j * (v (φ m) j - u j) := by
            intro m; rw [inner_H_eq_tsum]; rfl
          simp_rw [hts]
          have hdom := tendsto_tsum_of_dominated_convergence
            (f := fun m j => hankelK q i j * (v (φ m) j - u j))
            (g := fun _ => (0 : ℝ))
            (bound := fun j => 2 * hankelK q i j)
            ((summable_hankelK_row hq0 hq1 i).mul_left 2)
            (fun j => by
              have hu_eq : u j = u₀ j := rfl
              have hsub : Tendsto (fun m => v (φ m) j - u j) atTop (nhds 0) := by
                rw [hu_eq]
                simpa using (hcoord j).sub (tendsto_const_nhds (x := u₀ j))
              simpa using hsub.const_mul (hankelK q i j))
            (Filter.Eventually.of_forall fun m j => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hankelK_pos hq0 hq1 i j)]
              have hdiff : |v (φ m) j - u j| ≤ 2 := by
                calc |v (φ m) j - u j| ≤ |v (φ m) j| + |u j| := abs_sub _ _
                  _ ≤ ‖v (φ m)‖ + ‖u‖ := add_le_add (abs_apply_le_norm_H _ j) (abs_apply_le_norm_H _ j)
                  _ ≤ 1 + 1 := add_le_add (hbdd (φ m)) hu_norm
                  _ = 2 := by norm_num
              nlinarith [hankelK_pos hq0 hq1 i j])
          simpa using hdom
        simpa using hlin.pow 2
      have hdom2 := tendsto_tsum_of_dominated_convergence
        (f := fun m i => ⟪hankelRow hq0 hq1 i, v (φ m) - u⟫_ℝ ^ 2)
        (g := fun _ => (0 : ℝ))
        (bound := fun i => 4 * ‖hankelRow hq0 hq1 i‖ ^ 2)
        ((summable_hankelRow_norm_sq hq0 hq1).mul_left 4)
        hpt_row
        (Filter.Eventually.of_forall fun m i => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hcs := abs_real_inner_le_norm (hankelRow hq0 hq1 i) (v (φ m) - u)
          have hwn : ‖v (φ m) - u‖ ≤ 2 := by
            calc ‖v (φ m) - u‖ ≤ ‖v (φ m)‖ + ‖u‖ := norm_sub_le _ _
              _ ≤ 1 + 1 := add_le_add (hbdd (φ m)) hu_norm
              _ = 2 := by norm_num
          have hle : |⟪hankelRow hq0 hq1 i, v (φ m) - u⟫_ℝ| ≤ 2 * ‖hankelRow hq0 hq1 i‖ := by
            nlinarith [norm_nonneg (hankelRow hq0 hq1 i)]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
          rw [sq_abs, mul_pow] at hsq
          norm_num at hsq
          exact hsq)
      simpa using hdom2
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun m => ?_
    exact Real.sqrt_sq (norm_nonneg _)
  exact ⟨u, φ, hφ_mono, hu_norm, hcoord, hnorm_tend⟩

private lemma tendsto_rayleigh_of_compact {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {w : ℕ → H} {u : H} (hbdd : ∀ m : ℕ, ‖w m‖ ≤ 1)
    (hK : Tendsto (fun m => hankelOp hq0 hq1 (w m)) atTop (nhds (hankelOp hq0 hq1 u))) :
    Tendsto (fun m => ⟪w m, hankelOp hq0 hq1 (w m)⟫_ℝ) atTop
      (nhds ⟪u, hankelOp hq0 hq1 u⟫_ℝ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hK ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
    (by simpa using hK.const_mul (1 + ‖u‖))
  have hdiff : ⟪w m, hankelOp hq0 hq1 (w m)⟫_ℝ - ⟪u, hankelOp hq0 hq1 u⟫_ℝ =
      ⟪w m, hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u⟫_ℝ +
      ⟪hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u, u⟫_ℝ := by
    have h1 : ⟪w m, hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u⟫_ℝ =
        ⟪w m, hankelOp hq0 hq1 (w m)⟫_ℝ - ⟪w m, hankelOp hq0 hq1 u⟫_ℝ :=
      inner_sub_right _ _ _
    have h2 : ⟪hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u, u⟫_ℝ =
        ⟪w m, hankelOp hq0 hq1 u⟫_ℝ - ⟪u, hankelOp hq0 hq1 u⟫_ℝ := by
      rw [inner_sub_left, ← hankelOp_symm hq0 hq1 (w m) u, real_inner_comm (hankelOp hq0 hq1 u) u]
    linarith
  rw [hdiff, Real.norm_eq_abs]
  calc |⟪w m, hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u⟫_ℝ +
        ⟪hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u, u⟫_ℝ|
      ≤ |⟪w m, hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u⟫_ℝ| +
        |⟪hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u, u⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖w m‖ * ‖hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u‖ +
        ‖hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u‖ * ‖u‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ 1 * ‖hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u‖ +
        ‖hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u‖ * ‖u‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (hbdd m) (norm_nonneg _)) le_rfl
    _ = (1 + ‖u‖) * ‖hankelOp hq0 hq1 (w m) - hankelOp hq0 hq1 u‖ := by ring

/-! ### Section 5: Leading eigenvalue `λ₁`, positive eigenvector `u`, and spectral gap `λ₂ < λ₁` -/

private lemma psd_symm_op_bound {T : H →L[ℝ] H}
    (hsymm : ∀ x y, ⟪x, T y⟫_ℝ = ⟪T x, y⟫_ℝ)
    (hpsd : ∀ x, 0 ≤ ⟪x, T x⟫_ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hub : ∀ x, ⟪x, T x⟫_ℝ ≤ M * ‖x‖ ^ 2) :
    ∀ x : H, ‖T x‖ ≤ M * ‖x‖ := by
  have hcs : ∀ x y : H, ⟪x, T y⟫_ℝ ^ 2 ≤ ⟪x, T x⟫_ℝ * ⟪y, T y⟫_ℝ := by
    intro x y
    have hquad : ∀ t : ℝ, 0 ≤ ⟪x, T x⟫_ℝ * t ^ 2 + (2 * ⟪x, T y⟫_ℝ) * t + ⟪y, T y⟫_ℝ := by
      intro t
      have h := hpsd (t • x + y)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          hsymm y x, real_inner_comm x (T y)] at h
      simp only [RCLike.conj_to_real] at h
      linarith
    rcases eq_or_lt_of_le (hpsd x) with hx0 | hx_pos
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * ⟪x, T y⟫_ℝ * t + ⟪y, T y⟫_ℝ := by
        intro t; simpa [← hx0] using hquad t
      have hxy0 : ⟪x, T y⟫_ℝ = 0 := by
        by_contra hne
        have hneg := hlin (-(⟪y, T y⟫_ℝ + 1) / (2 * ⟪x, T y⟫_ℝ))
        have h2ne : 2 * ⟪x, T y⟫_ℝ ≠ 0 := mul_ne_zero two_ne_zero hne
        rw [mul_div_cancel₀ _ h2ne] at hneg
        linarith
      rw [hxy0, sq, mul_zero, ← hx0, zero_mul]
    · have hmin := hquad (-⟪x, T y⟫_ℝ / ⟪x, T x⟫_ℝ)
      have hsimp : ⟪x, T x⟫_ℝ * (-⟪x, T y⟫_ℝ / ⟪x, T x⟫_ℝ) ^ 2 +
          2 * ⟪x, T y⟫_ℝ * (-⟪x, T y⟫_ℝ / ⟪x, T x⟫_ℝ) + ⟪y, T y⟫_ℝ =
          (⟪x, T x⟫_ℝ * ⟪y, T y⟫_ℝ - ⟪x, T y⟫_ℝ ^ 2) / ⟪x, T x⟫_ℝ := by
        field_simp [hx_pos.ne']
        ring
      rw [hsimp] at hmin
      have hnum : 0 ≤ ⟪x, T x⟫_ℝ * ⟪y, T y⟫_ℝ - ⟪x, T y⟫_ℝ ^ 2 := by
        exact (div_nonneg_iff.mp hmin).resolve_right (by intro h; linarith) |>.1
      linarith
  intro x
  have h4 : ‖T x‖ ^ 4 ≤ (M * ‖x‖) ^ 2 * ‖T x‖ ^ 2 := by
    have h1 : ‖T x‖ ^ 2 = ⟪x, T (T x)⟫_ℝ := by
      rw [hsymm x (T x), real_inner_self_eq_norm_sq]
    have h2 : ‖T x‖ ^ 4 = ⟪x, T (T x)⟫_ℝ ^ 2 := by rw [← h1]; ring
    rw [h2]
    calc ⟪x, T (T x)⟫_ℝ ^ 2
        ≤ ⟪x, T x⟫_ℝ * ⟪T x, T (T x)⟫_ℝ := hcs x (T x)
      _ ≤ (M * ‖x‖ ^ 2) * (M * ‖T x‖ ^ 2) :=
          mul_le_mul (hub x) (hub (T x)) (hpsd (T x)) (by positivity)
      _ = (M * ‖x‖) ^ 2 * ‖T x‖ ^ 2 := by ring
  by_cases hTx : ‖T x‖ = 0
  · rw [hTx]; positivity
  · have hpos : 0 < ‖T x‖ ^ 2 := sq_pos_of_ne_zero hTx
    have hsq : ‖T x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (T x), mul_nonneg hM (norm_nonneg x)]

private lemma exists_leading_eigenpair {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (lam₁ : ℝ) (u : H),
      q / (1 - q) < lam₁ ∧
      ‖u‖ = 1 ∧
      (∀ i : ℕ, 0 < u i) ∧
      hankelOp hq0 hq1 u = lam₁ • u ∧
      (∀ v : H, ⟪v, hankelOp hq0 hq1 v⟫_ℝ ≤ lam₁ * ‖v‖ ^ 2) := by
  let K := hankelOp hq0 hq1
  let S : Set ℝ := {y : ℝ | ∃ v : H, ‖v‖ = 1 ∧ y = ⟪v, K v⟫_ℝ}
  have hS_ne : S.Nonempty := ⟨⟪eVec 0, K (eVec 0)⟫_ℝ, eVec 0, norm_eVec 0, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨‖K‖, ?_⟩
    rintro y ⟨v, hv, rfl⟩
    calc ⟪v, K v⟫_ℝ ≤ |⟪v, K v⟫_ℝ| := le_abs_self _
      _ ≤ ‖v‖ * ‖K v‖ := abs_real_inner_le_norm v (K v)
      _ ≤ ‖v‖ * (‖K‖ * ‖v‖) := mul_le_mul_of_nonneg_left (K.le_opNorm v) (norm_nonneg v)
      _ = ‖K‖ := by rw [hv]; ring
  let lam₁ : ℝ := sSup S
  obtain ⟨v₀, hv₀_norm, hv₀_gt⟩ := exists_unit_vec_gt_q_div hq0 hq1
  have hlam₁_gt : q / (1 - q) < lam₁ :=
    lt_of_lt_of_le hv₀_gt (le_csSup hS_bdd ⟨v₀, hv₀_norm, rfl⟩)
  have hlam₁_pos : 0 < lam₁ := lt_trans (div_pos hq0 (by linarith)) hlam₁_gt
  have hub : ∀ v : H, ⟪v, K v⟫_ℝ ≤ lam₁ * ‖v‖ ^ 2 := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : H := ‖v‖⁻¹ • v
      have hw_norm : ‖w‖ = 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hw_le : ⟪w, K w⟫_ℝ ≤ lam₁ := le_csSup hS_bdd ⟨w, hw_norm, rfl⟩
      have hscale : ⟪w, K w⟫_ℝ = ⟪v, K v⟫_ℝ / ‖v‖ ^ 2 := by
        simp only [w, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp [hvn.ne']
      rw [hscale, div_le_iff₀ (sq_pos_of_pos hvn)] at hw_le
      exact hw_le
  have hex_seq : ∀ k : ℕ, ∃ v : H, ‖v‖ = 1 ∧ lam₁ - 1 / ((k : ℝ) + 1) < ⟪v, K v⟫_ℝ := by
    intro k
    have hlt : lam₁ - 1 / ((k : ℝ) + 1) < sSup S := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨v, hv, hy⟩
  choose vseq hvseq_norm hvseq_gt using hex_seq
  let aseq : ℕ → H := fun k => absVec (vseq k)
  have haseq_norm : ∀ k, ‖aseq k‖ ≤ 1 := fun k => by
    rw [norm_absVec, hvseq_norm k]
  have haseq_tend : Tendsto (fun k => ⟪aseq k, K (aseq k)⟫_ℝ) atTop (nhds lam₁) := by
    have hlo : Tendsto (fun k : ℕ => lam₁ - 1 / ((k : ℝ) + 1)) atTop (nhds lam₁) := by
      have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds (x := lam₁)).sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun k => ?_) (fun k => ?_)
    · have hle_abs : ⟪vseq k, K (vseq k)⟫_ℝ ≤ ⟪aseq k, K (aseq k)⟫_ℝ := by
        rw [inner_hankelOp_eq_tsum, inner_hankelOp_eq_tsum,
            ← (summable_hankelK_pair hq0 hq1 (vseq k) (vseq k)).tsum_prod,
            ← (summable_hankelK_pair hq0 hq1 (aseq k) (aseq k)).tsum_prod]
        refine (summable_hankelK_pair hq0 hq1 (vseq k) (vseq k)).tsum_le_tsum (fun ⟨i, j⟩ => ?_)
          (summable_hankelK_pair hq0 hq1 (aseq k) (aseq k))
        simp only [aseq, absVec_apply]
        have hpos := (hankelK_pos hq0 hq1 i j).le
        have h1 : vseq k i * vseq k j ≤ |vseq k i| * |vseq k j| := by
          rw [← abs_mul]; exact le_abs_self _
        nlinarith
      linarith [hvseq_gt k]
    · have h1 := hub (aseq k)
      have h2 : ‖aseq k‖ = 1 := by rw [norm_absVec, hvseq_norm k]
      rw [h2, one_pow, mul_one] at h1
      exact h1
  obtain ⟨u, φ, hφ_mono, hu_le1, hcoord, hK_tend⟩ := compact_subseq_hankelOp hq0 hq1 aseq haseq_norm
  have hray_sub := haseq_tend.comp hφ_mono.tendsto_atTop
  have hray_lim := tendsto_rayleigh_of_compact hq0 hq1 (fun m => haseq_norm (φ m)) hK_tend
  have hu_ray : ⟪u, K u⟫_ℝ = lam₁ := tendsto_nhds_unique hray_lim hray_sub
  have hu_norm : ‖u‖ = 1 := by
    have h1 := hub u
    rw [hu_ray] at h1
    have hsq_ge : 1 ≤ ‖u‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg u]
  have hu_nonneg : ∀ i : ℕ, 0 ≤ u i := fun i =>
    ge_of_tendsto (hcoord i) (Filter.Eventually.of_forall fun m => abs_nonneg _)
  have heig : K u = lam₁ • u := by
    let z : H := K u - lam₁ • u
    have hz_zero : ‖z‖ = 0 := by
      let t : ℝ := 1 / (lam₁ + 1)
      have ht_pos : 0 < t := by positivity
      have hvar := hub (u + t • z)
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          hankelOp_symm hq0 hq1 u z, real_inner_comm (K u) z, hu_ray] at hvar
      simp only [RCLike.conj_to_real] at hvar
      have hnorm_exp : ‖u + t • z‖ ^ 2 = 1 + 2 * t * ⟪u, z⟫_ℝ + t ^ 2 * ‖z‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
            real_inner_comm z u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu_norm]
        simp only [RCLike.conj_to_real]
        ring
      rw [hnorm_exp] at hvar
      have hz_inner : ⟪K u, z⟫_ℝ - lam₁ * ⟪u, z⟫_ℝ = ‖z‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [z, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      have hz_psd : 0 ≤ ⟪z, K z⟫_ℝ := hankelOp_psd hq0 hq1 z
      have h2t : 2 * t * ‖z‖ ^ 2 ≤ t ^ 2 * lam₁ * ‖z‖ ^ 2 := by nlinarith
      have ht_lam : t * lam₁ < 1 := by
        simp only [t]
        rw [one_div_mul_eq_div, div_lt_one (by linarith)]
        linarith
      have hsq0 : ‖z‖ ^ 2 = 0 := by
        by_contra hne
        have hz_pos : 0 < ‖z‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        have hrew : t ^ 2 * lam₁ * ‖z‖ ^ 2 = (t * lam₁) * (t * ‖z‖ ^ 2) := by ring
        nlinarith [mul_pos ht_pos hz_pos]
      nlinarith [norm_nonneg z]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz_zero)
  have hu_pos : ∀ i : ℕ, 0 < u i := by
    have hex_j : ∃ j : ℕ, u j ≠ 0 := by
      by_contra h
      push Not at h
      have hu0 : u = 0 := by ext j; exact h j
      rw [hu0, norm_zero] at hu_norm
      norm_num at hu_norm
    obtain ⟨j₀, hj₀⟩ := hex_j
    have hj₀_pos : 0 < u j₀ := lt_of_le_of_ne (hu_nonneg j₀) (Ne.symm hj₀)
    intro i
    have hci : lam₁ * u i = ∑' j : ℕ, hankelK q i j * u j := by
      have h := congrArg (fun w : H => w i) heig
      rw [hankelOp_apply] at h
      exact h.symm
    have hs_row : Summable (fun j : ℕ => hankelK q i j * u j) := by
      have hnorm : Summable (fun j : ℕ => ‖hankelK q i j * u j‖) := by
        refine ((summable_hankelK_row_sq hq0 hq1 i).add (summable_sq_of_mem_H u)).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun j => ?_
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|hankelK q i j| - |u j|), sq_abs (hankelK q i j), sq_abs (u j)]
      exact hnorm.of_norm
    have hgt0 : 0 < ∑' j : ℕ, hankelK q i j * u j :=
      lt_of_lt_of_le (mul_pos (hankelK_pos hq0 hq1 i j₀) hj₀_pos)
        (hs_row.le_tsum j₀ fun j _ => mul_nonneg (hankelK_pos hq0 hq1 i j).le (hu_nonneg j))
    nlinarith
  exact ⟨lam₁, u, hlam₁_gt, hu_norm, hu_pos, heig, hub⟩

private noncomputable def projCLM (u : H) : H →L[ℝ] H :=
  ContinuousLinearMap.smulRight (innerSL ℝ u) u

private lemma projCLM_apply (u v : H) : projCLM u v = ⟪u, v⟫_ℝ • u := rfl

private lemma spectral_gap {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {lam₁ : ℝ} {u : H} (hlam₁_pos : 0 < lam₁) (hu_norm : ‖u‖ = 1)
    (hu_pos : ∀ i : ℕ, 0 < u i) (heig : hankelOp hq0 hq1 u = lam₁ • u)
    (hub : ∀ v : H, ⟪v, hankelOp hq0 hq1 v⟫_ℝ ≤ lam₁ * ‖v‖ ^ 2) :
    let K := hankelOp hq0 hq1
    let R := K - lam₁ • projCLM u
    ∃ lam₂ : ℝ, 0 ≤ lam₂ ∧ lam₂ < lam₁ ∧
      (∀ x y, ⟪x, R y⟫_ℝ = ⟪R x, y⟫_ℝ) ∧
      (∀ x, 0 ≤ ⟪x, R x⟫_ℝ) ∧
      (∀ x, ‖R x‖ ≤ lam₂ * ‖x‖) := by
  intro K R
  have hu_sq : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hR_eq : ∀ v : H, R v = K (v - ⟪u, v⟫_ℝ • u) := by
    intro v
    simp only [R, K, sub_apply, smul_apply, projCLM_apply, map_sub, map_smul, heig, smul_smul,
      mul_comm]
  have hR_orth : ∀ v : H, ⟪u, R v⟫_ℝ = 0 := by
    intro v
    rw [hR_eq, hankelOp_symm hq0 hq1, heig, inner_smul_left, inner_sub_right, inner_smul_right,
        hu_sq]
    simp
  have hR_symm : ∀ x y : H, ⟪x, R y⟫_ℝ = ⟪R x, y⟫_ℝ := by
    intro x y
    simp only [R, K, sub_apply, smul_apply, projCLM_apply,
      inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, RCLike.conj_to_real]
    rw [hankelOp_symm hq0 hq1 x y, real_inner_comm u x]
    ring
  have hR_quad : ∀ v : H, ⟪v, R v⟫_ℝ = ⟪v - ⟪u, v⟫_ℝ • u, K (v - ⟪u, v⟫_ℝ • u)⟫_ℝ := by
    intro v
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, ← hR_eq, hR_orth v, mul_zero, sub_zero]
  have hR_psd : ∀ v : H, 0 ≤ ⟪v, R v⟫_ℝ := by
    intro v; rw [hR_quad]; exact hankelOp_psd hq0 hq1 _
  have hR_le_lam₁ : ∀ v : H, ⟪v, R v⟫_ℝ ≤ lam₁ * ‖v‖ ^ 2 := by
    intro v
    rw [hR_quad]
    have hperp_norm : ‖v - ⟪u, v⟫_ℝ • u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          hu_sq, real_inner_comm v u]
      simp only [RCLike.conj_to_real]
      nlinarith [sq_nonneg ⟪u, v⟫_ℝ]
    exact le_trans (hub _) (mul_le_mul_of_nonneg_left hperp_norm hlam₁_pos.le)
  let S₂ : Set ℝ := {y : ℝ | ∃ v : H, ‖v‖ = 1 ∧ y = ⟪v, R v⟫_ℝ}
  have hS₂_ne : S₂.Nonempty := ⟨⟪eVec 0, R (eVec 0)⟫_ℝ, eVec 0, norm_eVec 0, rfl⟩
  have hS₂_bdd : BddAbove S₂ := by
    refine ⟨lam₁, ?_⟩
    rintro y ⟨v, hv, rfl⟩
    simpa [hv] using hR_le_lam₁ v
  let lam₂ : ℝ := sSup S₂
  have hlam₂_nn : 0 ≤ lam₂ :=
    le_trans (hR_psd (eVec 0)) (le_csSup hS₂_bdd ⟨eVec 0, norm_eVec 0, rfl⟩)
  have hlam₂_le : lam₂ ≤ lam₁ := csSup_le hS₂_ne (by rintro y ⟨v, hv, rfl⟩; simpa [hv] using hR_le_lam₁ v)
  have hR_ub : ∀ v : H, ⟪v, R v⟫_ℝ ≤ lam₂ * ‖v‖ ^ 2 := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : H := ‖v‖⁻¹ • v
      have hw_norm : ‖w‖ = 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hw_le : ⟪w, R w⟫_ℝ ≤ lam₂ := le_csSup hS₂_bdd ⟨w, hw_norm, rfl⟩
      have hscale : ⟪w, R w⟫_ℝ = ⟪v, R v⟫_ℝ / ‖v‖ ^ 2 := by
        simp only [w, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        field_simp [hvn.ne']
      rw [hscale, div_le_iff₀ (sq_pos_of_pos hvn)] at hw_le
      exact hw_le
  have hlam₂_lt : lam₂ < lam₁ := by
    by_contra hge
    have heq : lam₂ = lam₁ := le_antisymm hlam₂_le (not_lt.mp hge)
    have hex_seq : ∀ k : ℕ, ∃ v : H, ‖v‖ = 1 ∧ lam₁ - 1 / ((k : ℝ) + 1) < ⟪v, R v⟫_ℝ := by
      intro k
      have hlt : lam₁ - 1 / ((k : ℝ) + 1) < sSup S₂ := by
        rw [← heq]
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      obtain ⟨y, ⟨v, hv, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS₂_ne hlt
      exact ⟨v, hv, hy⟩
    choose vseq hvseq_norm hvseq_gt using hex_seq
    let wseq : ℕ → H := fun k => vseq k - ⟪u, vseq k⟫_ℝ • u
    have hwseq_orth : ∀ k : ℕ, ⟪u, wseq k⟫_ℝ = 0 := by
      intro k
      simp only [wseq, inner_sub_right, inner_smul_right, hu_sq, mul_one, sub_self]
    have hwseq_norm : ∀ k : ℕ, ‖wseq k‖ ≤ 1 := by
      intro k
      have hsq : ‖wseq k‖ ^ 2 ≤ 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [wseq, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          hu_sq, RCLike.conj_to_real, real_inner_comm (vseq k) u, real_inner_self_eq_norm_sq,
          hvseq_norm k]
        nlinarith [sq_nonneg ⟪u, vseq k⟫_ℝ]
      nlinarith [norm_nonneg (wseq k)]
    have hwseq_tend : Tendsto (fun k => ⟪wseq k, K (wseq k)⟫_ℝ) atTop (nhds lam₁) := by
      have hlo : Tendsto (fun k : ℕ => lam₁ - 1 / ((k : ℝ) + 1)) atTop (nhds lam₁) := by
        have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (tendsto_const_nhds (x := lam₁)).sub h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun k => ?_) (fun k => ?_)
      · rw [← hR_quad (vseq k)]; exact (hvseq_gt k).le
      · calc ⟪wseq k, K (wseq k)⟫_ℝ ≤ lam₁ * ‖wseq k‖ ^ 2 := hub (wseq k)
          _ ≤ lam₁ * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hwseq_norm k) 2) hlam₁_pos.le
          _ = lam₁ := by ring
    obtain ⟨w, φ, hφ_mono, hw_le1, _, hK_tend⟩ := compact_subseq_hankelOp hq0 hq1 wseq hwseq_norm
    have hw_ray : ⟪w, K w⟫_ℝ = lam₁ :=
      tendsto_nhds_unique (tendsto_rayleigh_of_compact hq0 hq1 (fun m => hwseq_norm (φ m)) hK_tend)
        (hwseq_tend.comp hφ_mono.tendsto_atTop)
    have hw_norm : ‖w‖ = 1 := by
      have h1 := hub w
      rw [hw_ray] at h1
      have hsq_ge : 1 ≤ ‖w‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg w]
    have hw_orth : ⟪u, w⟫_ℝ = 0 := by
      have hlim1 : Tendsto (fun m => ⟪u, K (wseq (φ m))⟫_ℝ) atTop (nhds ⟪u, K w⟫_ℝ) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp hK_tend
      have hzero : ∀ m : ℕ, ⟪u, K (wseq (φ m))⟫_ℝ = 0 := by
        intro m
        rw [hankelOp_symm hq0 hq1, heig, inner_smul_left, RCLike.conj_to_real, hwseq_orth, mul_zero]
      simp_rw [hzero] at hlim1
      have hKu : ⟪u, K w⟫_ℝ = 0 := tendsto_nhds_unique hlim1 tendsto_const_nhds
      rw [hankelOp_symm hq0 hq1, heig, inner_smul_left, RCLike.conj_to_real] at hKu
      exact (mul_eq_zero.mp hKu).resolve_left hlam₁_pos.ne'
    have habs_eq : ⟪absVec w, K (absVec w)⟫_ℝ = ⟪w, K w⟫_ℝ := by
      have hle1 : ⟪absVec w, K (absVec w)⟫_ℝ ≤ lam₁ := by
        have h := hub (absVec w)
        rwa [norm_absVec, hw_norm, one_pow, mul_one] at h
      have hle2 : ⟪w, K w⟫_ℝ ≤ ⟪absVec w, K (absVec w)⟫_ℝ := by
        rw [inner_hankelOp_eq_tsum, inner_hankelOp_eq_tsum,
            ← (summable_hankelK_pair hq0 hq1 w w).tsum_prod,
            ← (summable_hankelK_pair hq0 hq1 (absVec w) (absVec w)).tsum_prod]
        refine (summable_hankelK_pair hq0 hq1 w w).tsum_le_tsum (fun ⟨i, j⟩ => ?_)
          (summable_hankelK_pair hq0 hq1 (absVec w) (absVec w))
        simp only [absVec_apply]
        have hpos := (hankelK_pos hq0 hq1 i j).le
        have h1 : w i * w j ≤ |w i| * |w j| := by rw [← abs_mul]; exact le_abs_self _
        nlinarith
      linarith
    have hdiff_zero : ∑' p : ℕ × ℕ, hankelK q p.1 p.2 * (|w p.1| * |w p.2| - w p.1 * w p.2) = 0 := by
      have hs1 := summable_hankelK_pair hq0 hq1 (absVec w) (absVec w)
      have hs2 := summable_hankelK_pair hq0 hq1 w w
      have hsub := hs1.tsum_sub hs2
      have heq1 : ∑' p : ℕ × ℕ, hankelK q p.1 p.2 * absVec w p.1 * absVec w p.2 =
          ⟪absVec w, K (absVec w)⟫_ℝ := by
        rw [inner_hankelOp_eq_tsum, ← hs1.tsum_prod]
      have heq2 : ∑' p : ℕ × ℕ, hankelK q p.1 p.2 * w p.1 * w p.2 = ⟪w, K w⟫_ℝ := by
        rw [inner_hankelOp_eq_tsum, ← hs2.tsum_prod]
      have hfn : (fun p : ℕ × ℕ => hankelK q p.1 p.2 * (|w p.1| * |w p.2| - w p.1 * w p.2)) =
          fun p => hankelK q p.1 p.2 * absVec w p.1 * absVec w p.2 - hankelK q p.1 p.2 * w p.1 * w p.2 := by
        ext ⟨i, j⟩; simp only [absVec_apply]; ring
      rw [hfn, hsub, heq1, heq2, habs_eq, sub_self]
    have hsame_sign : ∀ i j : ℕ, 0 ≤ w i * w j := by
      intro i j
      have hterm_nn : ∀ p : ℕ × ℕ, 0 ≤ hankelK q p.1 p.2 * (|w p.1| * |w p.2| - w p.1 * w p.2) := by
        intro ⟨a, b⟩
        have h1 : w a * w b ≤ |w a| * |w b| := by rw [← abs_mul]; exact le_abs_self _
        exact mul_nonneg (hankelK_pos hq0 hq1 a b).le (by linarith)
      have hsumm_diff : Summable (fun p : ℕ × ℕ =>
          hankelK q p.1 p.2 * (|w p.1| * |w p.2| - w p.1 * w p.2)) := by
        have hs1 := summable_hankelK_pair hq0 hq1 (absVec w) (absVec w)
        have hs2 := summable_hankelK_pair hq0 hq1 w w
        have hfn : (fun p : ℕ × ℕ => hankelK q p.1 p.2 * (|w p.1| * |w p.2| - w p.1 * w p.2)) =
            fun p => hankelK q p.1 p.2 * absVec w p.1 * absVec w p.2 - hankelK q p.1 p.2 * w p.1 * w p.2 := by
          ext ⟨a, b⟩; simp only [absVec_apply]; ring
        rw [hfn]; exact hs1.sub hs2
      have hle0 : hankelK q i j * (|w i| * |w j| - w i * w j) ≤ 0 := by
        rw [← hdiff_zero]
        exact hsumm_diff.le_tsum (i, j) fun p _ => hterm_nn p
      have h0 : |w i| * |w j| - w i * w j = 0 := by
        have hpos := hankelK_pos hq0 hq1 i j
        have hnn : 0 ≤ |w i| * |w j| - w i * w j := by
          have : w i * w j ≤ |w i| * |w j| := by rw [← abs_mul]; exact le_abs_self _
          linarith
        nlinarith
      nlinarith [abs_nonneg (w i), abs_nonneg (w j)]
    have hex_i : ∃ i₀ : ℕ, w i₀ ≠ 0 := by
      by_contra h
      push Not at h
      have hw0 : w = 0 := by ext j; exact h j
      rw [hw0, norm_zero] at hw_norm
      norm_num at hw_norm
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hsumm_uw : Summable (fun j : ℕ => u j * w j) := by
      have hnorm : Summable (fun j : ℕ => ‖u j * w j‖) := by
        refine ((summable_sq_of_mem_H u).add (summable_sq_of_mem_H w)).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun j => ?_
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_nonneg (|u j| - |w j|), sq_abs (u j), sq_abs (w j)]
      exact hnorm.of_norm
    rcases lt_or_gt_of_ne hi₀ with hneg | hpos
    · have hall_nonpos : ∀ j : ℕ, w j ≤ 0 := fun j => by
        have := hsame_sign i₀ j; nlinarith
      have hneg_sum : ∑' j : ℕ, u j * w j < 0 := by
        have hle : ∑' j : ℕ, u j * w j ≤ u i₀ * w i₀ := by
          have h1 := hsumm_uw.neg.le_tsum i₀ (fun j _ => by
            have := mul_nonpos_of_nonneg_of_nonpos (hu_pos j).le (hall_nonpos j)
            simp; linarith)
          rw [tsum_neg] at h1
          linarith
        linarith [mul_neg_of_pos_of_neg (hu_pos i₀) hneg]
      rw [inner_H_eq_tsum] at hw_orth
      linarith
    · have hall_nonneg : ∀ j : ℕ, 0 ≤ w j := fun j => by
        have := hsame_sign i₀ j; nlinarith
      have hpos_sum : 0 < ∑' j : ℕ, u j * w j :=
        lt_of_lt_of_le (mul_pos (hu_pos i₀) hpos)
          (hsumm_uw.le_tsum i₀ fun j _ => mul_nonneg (hu_pos j).le (hall_nonneg j))
      rw [inner_H_eq_tsum] at hw_orth
      linarith
  exact ⟨lam₂, hlam₂_nn, hlam₂_lt, hR_symm, hR_psd,
    psd_symm_op_bound hR_symm hR_psd hlam₂_nn hR_ub⟩

/-! ### Section 6: Trace identity `∑' a, ⟪e_a, K^n e_a⟫ = seqFun n q` and final bounds -/

private lemma cycSucc_bijective (n : ℕ) : Function.Bijective (@cycSucc n) := by
  have hinj : Function.Injective (@cycSucc n) := by
    intro a b h
    have hv : (a.val + 1) % n = (b.val + 1) % n := congrArg Fin.val h
    have ha := a.isLt
    have hb := b.isLt
    ext
    by_cases ha1 : a.val + 1 < n <;> by_cases hb1 : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hv; omega
    · have hb_eq : b.val + 1 = n := by omega
      rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self] at hv; omega
    · have ha_eq : a.val + 1 = n := by omega
      rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hv; omega
    · omega
  exact Finite.injective_iff_bijective.mp hinj

private lemma seqTerm_eq_prod_hankelK {q : ℝ} (hq0 : 0 < q) (n : ℕ) (i : Fin n → ℕ) :
    seqTerm n q i = ∏ k : Fin n, hankelK q (i k) (i (cycSucc k)) := by
  unfold seqTerm hankelK
  rw [Finset.prod_div_distrib]
  congr 1
  · have hnum : ∏ k : Fin n, Real.sqrt q ^ (i k + i (cycSucc k) + 2) =
        (∏ k : Fin n, Real.sqrt q ^ (i k + 1)) *
        (∏ k : Fin n, Real.sqrt q ^ (i (cycSucc k) + 1)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      rw [← pow_add]; congr 1; omega
    rw [hnum]
    have hshift : ∏ k : Fin n, Real.sqrt q ^ (i (cycSucc k) + 1) =
        ∏ k : Fin n, Real.sqrt q ^ (i k + 1) :=
      Fintype.prod_bijective cycSucc (cycSucc_bijective n) _ _ (fun _ => rfl)
    rw [hshift, ← sq, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro k _
    rw [← pow_mul, mul_comm (i k + 1) 2, pow_mul, Real.sq_sqrt hq0.le]
  · apply Finset.prod_congr rfl
    intro k _
    congr 2; omega

private lemma summable_pi_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ n : ℕ, Summable (fun i : Fin n → ℕ => ∏ k : Fin n, q ^ (i k + 1))
  | 0 => by
      have : Finite (Fin 0 → ℕ) := inferInstance
      exact summable_of_hasFiniteSupport (Set.toFinite _)
  | n + 1 => by
      let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)
      rw [← e.summable_iff]
      have h1 : Summable (fun a : ℕ => q ^ (a + 1)) := by
        simp_rw [pow_succ]
        exact (summable_geometric_of_lt_one hq0.le hq1).mul_right q
      have hprod := h1.mul_of_nonneg (summable_pi_pow hq0 hq1 n)
        (fun _ => pow_nonneg hq0.le _) (fun _ => Finset.prod_nonneg fun _ _ => pow_nonneg hq0.le _)
      have heq : ((fun i : Fin (n + 1) → ℕ => ∏ k : Fin (n + 1), q ^ (i k + 1)) ∘ e) =
          fun p : ℕ × (Fin n → ℕ) => q ^ (p.1 + 1) * ∏ k : Fin n, q ^ (p.2 k + 1) := by
        ext ⟨a, x⟩
        simp only [Function.comp_apply, e, Fin.consEquiv_apply,
          Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rwa [heq]

private lemma summable_seqTerm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    Summable (seqTerm n q) := by
  have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hdom : Summable (fun i : Fin n → ℕ => (1 - q ^ 2)⁻¹ ^ n * ∏ k : Fin n, q ^ (i k + 1)) :=
    (summable_pi_pow hq0 hq1 n).mul_left _
  refine hdom.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
  · rw [seqTerm_eq_prod_hankelK hq0]
    exact Finset.prod_nonneg fun k _ => (hankelK_pos hq0 hq1 _ _).le
  · rw [seqTerm_eq_prod_hankelK hq0]
    calc ∏ k : Fin n, hankelK q (i k) (i (cycSucc k))
        ≤ ∏ k : Fin n, (Real.sqrt q ^ (i k + 1) * Real.sqrt q ^ (i (cycSucc k) + 1) / (1 - q ^ 2)) :=
          Finset.prod_le_prod (fun k _ => (hankelK_pos hq0 hq1 _ _).le)
            (fun k _ => hankelK_le hq0 hq1 _ _)
      _ = (1 - q ^ 2)⁻¹ ^ n * ∏ k : Fin n, q ^ (i k + 1) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              div_eq_inv_mul, inv_pow, Finset.prod_mul_distrib]
          congr 1
          have hshift : ∏ k : Fin n, Real.sqrt q ^ (i (cycSucc k) + 1) =
              ∏ k : Fin n, Real.sqrt q ^ (i k + 1) :=
            Fintype.prod_bijective cycSucc (cycSucc_bijective n) _ _ (fun _ => rfl)
          rw [hshift, ← sq, ← Finset.prod_pow]
          apply Finset.prod_congr rfl
          intro k _
          rw [← pow_mul, mul_comm (i k + 1) 2, pow_mul, Real.sq_sqrt hq0.le]

private noncomputable def pathProd (q : ℝ) : ∀ m : ℕ, ℕ → ℕ → (Fin m → ℕ) → ℝ
  | 0, a, b, _ => hankelK q a b
  | m + 1, a, b, x => hankelK q a (x 0) * pathProd q m (x 0) b (x ∘ Fin.succ)

private lemma pathProd_nonneg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ (m a b : ℕ) (x : Fin m → ℕ), 0 ≤ pathProd q m a b x
  | 0, a, b, _ => (hankelK_pos hq0 hq1 a b).le
  | m + 1, a, b, x =>
      mul_nonneg (hankelK_pos hq0 hq1 a (x 0)).le (pathProd_nonneg hq0 hq1 m (x 0) b (x ∘ Fin.succ))

private lemma summable_pathProd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ (m a b : ℕ), Summable (pathProd q m a b)
  | 0, a, b => summable_of_hasFiniteSupport (Set.toFinite _)
  | m + 1, a, b => by
      let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
      rw [← e.summable_iff]
      have hfn : (pathProd q (m + 1) a b ∘ e) =
          fun p : ℕ × (Fin m → ℕ) => hankelK q a p.1 * pathProd q m p.1 b p.2 := by
        ext ⟨j, y⟩
        simp only [Function.comp_apply, e, Fin.consEquiv_apply, pathProd,
          Fin.cons_zero]
        rfl
      rw [hfn]
      have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
      have hdom_inner : ∀ (m : ℕ) (j b : ℕ) (y : Fin m → ℕ),
          pathProd q m j b y ≤
            (Real.sqrt q ^ (j + 1) * Real.sqrt q ^ (b + 1) / (1 - q ^ 2) ^ (m + 1)) *
              ∏ k : Fin m, q ^ (y k + 1) := by
        intro m
        induction m with
        | zero =>
            intro j b y
            simp only [pathProd, zero_add, pow_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
            exact hankelK_le hq0 hq1 j b
        | succ m ih =>
            intro j b y
            simp only [pathProd]
            have h1 := hankelK_le hq0 hq1 j (y 0)
            have h2 := ih (y 0) b (y ∘ Fin.succ)
            have hmul := mul_le_mul h1 h2 (pathProd_nonneg hq0 hq1 m _ _ _) (by positivity)
            refine le_trans hmul (le_of_eq ?_)
            rw [Fin.prod_univ_succ]
            have hsq : Real.sqrt q ^ (y 0 + 1) * Real.sqrt q ^ (y 0 + 1) = q ^ (y 0 + 1) := by
              rw [← mul_pow, Real.mul_self_sqrt hq0.le]
            have hpow : (1 - q ^ 2) ^ (m + 1 + 1) = (1 - q ^ 2) * (1 - q ^ 2) ^ (m + 1) := by
              rw [pow_succ']
            rw [hpow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
            simp only [Function.comp_apply]
            calc Real.sqrt q ^ (j + 1) * Real.sqrt q ^ (y 0 + 1) * (1 - q ^ 2)⁻¹ *
                  (Real.sqrt q ^ (y 0 + 1) * Real.sqrt q ^ (b + 1) * ((1 - q ^ 2) ^ (m + 1))⁻¹ *
                    ∏ k : Fin m, q ^ (y k.succ + 1))
                = Real.sqrt q ^ (j + 1) * Real.sqrt q ^ (b + 1) * ((1 - q ^ 2)⁻¹ * ((1 - q ^ 2) ^ (m + 1))⁻¹) *
                  ((Real.sqrt q ^ (y 0 + 1) * Real.sqrt q ^ (y 0 + 1)) *
                    ∏ k : Fin m, q ^ (y k.succ + 1)) := by ring
              _ = Real.sqrt q ^ (j + 1) * Real.sqrt q ^ (b + 1) * ((1 - q ^ 2)⁻¹ * ((1 - q ^ 2) ^ (m + 1))⁻¹) *
                  (q ^ (y 0 + 1) * ∏ k : Fin m, q ^ (y k.succ + 1)) := by rw [hsq]
      have hdom_prod : Summable (fun p : ℕ × (Fin m → ℕ) =>
          (Real.sqrt q ^ (a + 1) * Real.sqrt q ^ (b + 1) / (1 - q ^ 2) ^ (m + 2)) *
            (q ^ (p.1 + 1) * ∏ k : Fin m, q ^ (p.2 k + 1))) := by
        have h1 : Summable (fun j : ℕ => q ^ (j + 1)) := by
          simp_rw [pow_succ]
          exact (summable_geometric_of_lt_one hq0.le hq1).mul_right q
        exact (h1.mul_of_nonneg (summable_pi_pow hq0 hq1 m)
          (fun _ => pow_nonneg hq0.le _)
          (fun _ => Finset.prod_nonneg fun _ _ => pow_nonneg hq0.le _)).mul_left _
      refine hdom_prod.of_nonneg_of_le
        (fun p => mul_nonneg (hankelK_pos hq0 hq1 a p.1).le (pathProd_nonneg hq0 hq1 m p.1 b p.2))
        fun ⟨j, y⟩ => ?_
      have h1 := hankelK_le hq0 hq1 a j
      have h2 := hdom_inner m j b y
      have hmul := mul_le_mul h1 h2 (pathProd_nonneg hq0 hq1 m j b y) (by positivity)
      refine le_trans hmul (le_of_eq ?_)
      have hsq : Real.sqrt q ^ (j + 1) * Real.sqrt q ^ (j + 1) = q ^ (j + 1) := by
        rw [← mul_pow, Real.mul_self_sqrt hq0.le]
      have hpow : (1 - q ^ 2) ^ (m + 2) = (1 - q ^ 2) * (1 - q ^ 2) ^ (m + 1) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
      rw [hpow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      calc Real.sqrt q ^ (a + 1) * Real.sqrt q ^ (j + 1) * (1 - q ^ 2)⁻¹ *
            (Real.sqrt q ^ (j + 1) * Real.sqrt q ^ (b + 1) * ((1 - q ^ 2) ^ (m + 1))⁻¹ *
              ∏ k : Fin m, q ^ (y k + 1))
          = Real.sqrt q ^ (a + 1) * Real.sqrt q ^ (b + 1) * ((1 - q ^ 2)⁻¹ * ((1 - q ^ 2) ^ (m + 1))⁻¹) *
            ((Real.sqrt q ^ (j + 1) * Real.sqrt q ^ (j + 1)) * ∏ k : Fin m, q ^ (y k + 1)) := by ring
        _ = Real.sqrt q ^ (a + 1) * Real.sqrt q ^ (b + 1) * ((1 - q ^ 2)⁻¹ * ((1 - q ^ 2) ^ (m + 1))⁻¹) *
            (q ^ (j + 1) * ∏ k : Fin m, q ^ (y k + 1)) := by rw [hsq]

private lemma inner_hankelOp_pow_eVec {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ (m a b : ℕ),
      ⟪eVec a, (hankelOp hq0 hq1 ^ (m + 1)) (eVec b)⟫_ℝ = ∑' x : Fin m → ℕ, pathProd q m a b x
  | 0, a, b => by
      rw [pow_one, inner_eVec_left, hankelOp_eVec_apply]
      have huniq : ∀ x : Fin 0 → ℕ, x = Fin.elim0 := fun x => funext fun i => i.elim0
      rw [tsum_eq_single Fin.elim0 (fun x hx => (hx (huniq x)).elim)]
      rfl
  | m + 1, a, b => by
      have hpow : (hankelOp hq0 hq1 ^ (m + 2)) (eVec b) =
          hankelOp hq0 hq1 ((hankelOp hq0 hq1 ^ (m + 1)) (eVec b)) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
        rfl
      rw [hpow, inner_eVec_left, hankelOp_apply]
      have hih : ∀ j : ℕ, (hankelOp hq0 hq1 ^ (m + 1)) (eVec b) j =
          ∑' y : Fin m → ℕ, pathProd q m j b y := by
        intro j
        rw [← inner_eVec_left j, inner_hankelOp_pow_eVec hq0 hq1 m j b]
      simp_rw [hih, ← tsum_mul_left]
      let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
      have hs_prod : Summable (fun p : ℕ × (Fin m → ℕ) => hankelK q a p.1 * pathProd q m p.1 b p.2) := by
        have hs := summable_pathProd hq0 hq1 (m + 1) a b
        rw [← e.summable_iff] at hs
        have hfn : (pathProd q (m + 1) a b ∘ e) =
            fun p : ℕ × (Fin m → ℕ) => hankelK q a p.1 * pathProd q m p.1 b p.2 := by
          ext ⟨j, y⟩
          simp only [Function.comp_apply, e, Fin.consEquiv_apply, pathProd,
            Fin.cons_zero]
          rfl
        rwa [hfn] at hs
      rw [← hs_prod.tsum_prod, ← e.tsum_eq]
      congr 1

private lemma pathProd_eq_prod_next (q : ℝ) :
    ∀ (m b : ℕ) (y : Fin (m + 1) → ℕ),
      pathProd q m (y 0) b (y ∘ Fin.succ) =
        ∏ k : Fin (m + 1), hankelK q (y k) (if h : k.val + 1 < m + 1 then y ⟨k.val + 1, h⟩ else b)
  | 0, b, y => by
      simp [pathProd]
  | m + 1, b, y => by
      rw [Fin.prod_univ_succ]
      have h0 : (0 : Fin (m + 2)).val + 1 < m + 2 := by simp
      simp only [dif_pos h0]
      have h1 : (⟨(0 : Fin (m + 2)).val + 1, h0⟩ : Fin (m + 2)) = (0 : Fin (m + 1)).succ := by
        ext; rfl
      rw [h1]
      simp only [pathProd, Function.comp_apply]
      congr 1
      change pathProd q m ((y ∘ Fin.succ) 0) b ((y ∘ Fin.succ) ∘ Fin.succ) = _
      rw [pathProd_eq_prod_next q m b (y ∘ Fin.succ)]
      apply Finset.prod_congr rfl
      intro r _
      simp only [Function.comp_apply, Fin.val_succ]
      by_cases hr : r.val + 1 < m + 1
      · have hr' : r.val + 1 + 1 < m + 2 := by omega
        rw [dif_pos hr, dif_pos hr']
        rfl
      · have hr' : ¬ (r.val + 1 + 1 < m + 2) := by omega
        rw [dif_neg hr, dif_neg hr']

private lemma trace_hankelOp_pow_eq_seqFun {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    ∑' a : ℕ, ⟪eVec a, (hankelOp hq0 hq1 ^ (m + 1)) (eVec a)⟫_ℝ = seqFun (m + 1) q := by
  simp_rw [inner_hankelOp_pow_eVec hq0 hq1 m]
  let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
  have hfn : ∀ y : Fin (m + 1) → ℕ,
      pathProd q m (y 0) (y 0) (y ∘ Fin.succ) = seqTerm (m + 1) q y := by
    intro y
    rw [pathProd_eq_prod_next, seqTerm_eq_prod_hankelK hq0]
    apply Finset.prod_congr rfl
    intro k _
    congr 1
    by_cases hk : k.val + 1 < m + 1
    · rw [dif_pos hk]
      congr 1; ext
      simp [cycSucc, Nat.mod_eq_of_lt hk]
    · rw [dif_neg hk]
      have hkeq : k.val + 1 = m + 1 := by omega
      congr 1; ext
      simp [cycSucc, hkeq]
  have hs_prod : Summable (fun p : ℕ × (Fin m → ℕ) => pathProd q m p.1 p.1 p.2) := by
    have hs := summable_seqTerm hq0 hq1 (m + 1)
    rw [← e.summable_iff] at hs
    have heq : (seqTerm (m + 1) q ∘ e) = fun p : ℕ × (Fin m → ℕ) => pathProd q m p.1 p.1 p.2 := by
      ext ⟨a, x⟩
      change seqTerm (m + 1) q (Fin.cons a x) = pathProd q m a a x
      rw [← hfn (Fin.cons a x)]
      rfl
    rwa [heq] at hs
  rw [← hs_prod.tsum_prod]
  unfold seqFun
  rw [← e.tsum_eq]
  congr 1; ext ⟨a, x⟩
  change pathProd q m a a x = seqTerm (m + 1) q (Fin.cons a x)
  rw [← hfn (Fin.cons a x)]
  rfl

private lemma clm_pow_decomp {K P R : H →L[ℝ] H} {lam₁ : ℝ}
    (hK : K = lam₁ • P + R) (hPP : P * P = P) (hPR : P * R = 0) (hRP : R * P = 0) :
    ∀ n : ℕ, 1 ≤ n → K ^ n = lam₁ ^ n • P + R ^ n
  | 0, h => by omega
  | 1, _ => by simp [hK]
  | n + 2, _ => by
      have ih := clm_pow_decomp hK hPP hPR hRP (n + 1) (by omega)
      have hPRn : P * R ^ (n + 1) = 0 := by
        rw [pow_succ', ← mul_assoc, hPR, zero_mul]
      calc K ^ (n + 2) = K * K ^ (n + 1) := pow_succ' K (n + 1)
        _ = (lam₁ • P + R) * (lam₁ ^ (n + 1) • P + R ^ (n + 1)) := by rw [ih, hK]
        _ = lam₁ ^ (n + 2) • P + R ^ (n + 2) := by
              simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hPP, hPRn, hRP,
                smul_zero, add_zero, zero_add, smul_smul, ← pow_succ', ← pow_succ]

private lemma clm_pow_norm_le {R : H →L[ℝ] H} {M : ℝ} (hM : 0 ≤ M)
    (hR : ∀ x : H, ‖R x‖ ≤ M * ‖x‖) : ∀ (n : ℕ) (x : H), ‖(R ^ n) x‖ ≤ M ^ n * ‖x‖
  | 0, x => by simp
  | n + 1, x => by
      have hstep : (R ^ (n + 1)) x = R ((R ^ n) x) := by rw [pow_succ']; rfl
      rw [hstep]
      calc ‖R ((R ^ n) x)‖ ≤ M * ‖(R ^ n) x‖ := hR _
        _ ≤ M * (M ^ n * ‖x‖) := mul_le_mul_of_nonneg_left (clm_pow_norm_le hM hR n x) hM
        _ = M ^ (n + 1) * ‖x‖ := by rw [pow_succ']; ring

private lemma clm_pow_psd {R : H →L[ℝ] H}
    (hsymm : ∀ x y, ⟪x, R y⟫_ℝ = ⟪R x, y⟫_ℝ) (hpsd : ∀ x, 0 ≤ ⟪x, R x⟫_ℝ) :
    ∀ (n : ℕ) (x : H), 0 ≤ ⟪x, (R ^ n) x⟫_ℝ
  | 0, x => by simp
  | 1, x => by simpa using hpsd x
  | n + 2, x => by
      have hrew : ⟪x, (R ^ (n + 2)) x⟫_ℝ = ⟪R x, (R ^ n) (R x)⟫_ℝ := by
        have h1 : (R ^ (n + 2)) x = R ((R ^ n) (R x)) := by
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ', pow_succ]
          rfl
        rw [h1, hsymm]
      rw [hrew]
      exact clm_pow_psd hsymm hpsd n (R x)

private lemma main_for_q (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ n : ℕ, 1 ≤ n → Summable (seqTerm n q)) ∧
    ∃ (lam₁ lam₂ C : ℝ),
      q / (1 - q) < lam₁ ∧
      0 ≤ lam₂ ∧ lam₂ < lam₁ ∧ 0 ≤ C ∧
      (∀ n : ℕ, 2 ≤ n →
        lam₁ ^ n ≤ seqFun n q ∧ seqFun n q ≤ lam₁ ^ n + C * lam₂ ^ (n - 2)) ∧
      Tendsto (fun n : ℕ => seqFun n q / lam₁ ^ n) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => (seqFun n q) ^ ((1 : ℝ) / n)) atTop (nhds lam₁) := by
  refine ⟨fun n _ => summable_seqTerm hq0 hq1 n, ?_⟩
  obtain ⟨lam₁, u, hlam₁_gt, hu_norm, hu_pos, heig, hub⟩ := exists_leading_eigenpair hq0 hq1
  have hlam₁_pos : 0 < lam₁ := lt_trans (div_pos hq0 (by linarith)) hlam₁_gt
  let K := hankelOp hq0 hq1
  let P := projCLM u
  let R := K - lam₁ • P
  obtain ⟨lam₂, hlam₂_nn, hlam₂_lt, hR_symm, hR_psd, hR_norm⟩ :=
    spectral_gap hq0 hq1 hlam₁_pos hu_norm hu_pos heig hub
  have hu_sq : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hPP : P * P = P := by
    apply ContinuousLinearMap.ext; intro v
    change P (P v) = P v
    simp only [P, projCLM_apply, inner_smul_right, hu_sq, mul_one]
  have hRP : R * P = 0 := by
    apply ContinuousLinearMap.ext; intro v
    change R (P v) = 0
    simp only [R, K, P, sub_apply, smul_apply, projCLM_apply,
      map_smul, heig, hu_sq, mul_one, smul_smul, sub_self, smul_zero]
  have hPR : P * R = 0 := by
    apply ContinuousLinearMap.ext; intro v
    change P (R v) = 0
    simp only [P, projCLM_apply]
    have horth : ⟪u, R v⟫_ℝ = 0 := by
      rw [hR_symm]
      have hRu : R u = 0 := by
        simp only [R, K, P, sub_apply, smul_apply,
          projCLM_apply, heig, hu_sq, one_smul, sub_self]
      rw [hRu, inner_zero_left]
    rw [horth, zero_smul]
  have hK_eq : K = lam₁ • P + R := by simp [R]
  have hdecomp := clm_pow_decomp hK_eq hPP hPR hRP
  let C : ℝ := ∑' a : ℕ, ‖hankelRow hq0 hq1 a‖ ^ 2
  have hC_nn : 0 ≤ C := tsum_nonneg fun _ => sq_nonneg _
  have hbounds : ∀ n : ℕ, 2 ≤ n →
      lam₁ ^ n ≤ seqFun n q ∧ seqFun n q ≤ lam₁ ^ n + C * lam₂ ^ (n - 2) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← trace_hankelOp_pow_eq_seqFun hq0 hq1 m]
    have hsplit_a : ∀ a : ℕ,
        ⟪eVec a, (K ^ (m + 1)) (eVec a)⟫_ℝ =
          lam₁ ^ (m + 1) * (u a) ^ 2 + ⟪eVec a, (R ^ (m + 1)) (eVec a)⟫_ℝ := by
      intro a
      rw [hdecomp (m + 1) (by omega), add_apply, smul_apply, inner_add_right, inner_smul_right]
      have hPa : ⟪eVec a, P (eVec a)⟫_ℝ = (u a) ^ 2 := by
        simp only [P, projCLM_apply, inner_smul_right, real_inner_comm (eVec a) u,
          inner_eVec_left, sq]
      rw [hPa]
    have hRa_nn : ∀ a : ℕ, 0 ≤ ⟪eVec a, (R ^ (m + 1)) (eVec a)⟫_ℝ :=
      fun a => clm_pow_psd hR_symm hR_psd (m + 1) (eVec a)
    have hRa_le : ∀ a : ℕ, ⟪eVec a, (R ^ (m + 1)) (eVec a)⟫_ℝ ≤
        lam₂ ^ (m + 1 - 2) * ‖hankelRow hq0 hq1 a‖ ^ 2 := by
      intro a
      have hm1 : m + 1 = (m - 1) + 2 := by omega
      have hstep : ⟪eVec a, (R ^ (m + 1)) (eVec a)⟫_ℝ =
          ⟪R (eVec a), (R ^ (m - 1)) (R (eVec a))⟫_ℝ := by
        have h1 : (R ^ (m + 1)) (eVec a) = R ((R ^ (m - 1)) (R (eVec a))) := by
          rw [hm1, show (m - 1) + 2 = ((m - 1) + 1) + 1 by omega, pow_succ', pow_succ]
          rfl
        rw [h1, hR_symm]
      rw [hstep]
      have hRe_le : ‖R (eVec a)‖ ^ 2 ≤ ‖hankelRow hq0 hq1 a‖ ^ 2 := by
        rw [← hankelOp_eVec_norm_sq hq0 hq1 a]
        have horth : ⟪lam₁ • P (eVec a), R (eVec a)⟫_ℝ = 0 := by
          simp only [P, projCLM_apply, inner_smul_left, RCLike.conj_to_real]
          have h0 : ⟪u, R (eVec a)⟫_ℝ = 0 := by
            rw [hR_symm]
            have hRu : R u = 0 := by
              simp only [R, K, P, sub_apply, smul_apply,
                projCLM_apply, heig, hu_sq, one_smul, sub_self]
            rw [hRu, inner_zero_left]
          rw [h0, mul_zero, mul_zero]
        have hpyth : ‖K (eVec a)‖ ^ 2 = ‖lam₁ • P (eVec a)‖ ^ 2 + ‖R (eVec a)‖ ^ 2 := by
          have hsum : K (eVec a) = lam₁ • P (eVec a) + R (eVec a) := by
            rw [hK_eq]; rfl
          rw [hsum, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
              ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
              real_inner_comm (lam₁ • P (eVec a)) (R (eVec a)), horth]
          ring
        linarith [sq_nonneg ‖lam₁ • P (eVec a)‖]
      have hm_eq : m + 1 - 2 = m - 1 := by omega
      rw [hm_eq]
      calc ⟪R (eVec a), (R ^ (m - 1)) (R (eVec a))⟫_ℝ
          ≤ |⟪R (eVec a), (R ^ (m - 1)) (R (eVec a))⟫_ℝ| := le_abs_self _
        _ ≤ ‖R (eVec a)‖ * ‖(R ^ (m - 1)) (R (eVec a))‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖R (eVec a)‖ * (lam₂ ^ (m - 1) * ‖R (eVec a)‖) :=
            mul_le_mul_of_nonneg_left (clm_pow_norm_le hlam₂_nn hR_norm (m - 1) _) (norm_nonneg _)
        _ = lam₂ ^ (m - 1) * ‖R (eVec a)‖ ^ 2 := by ring
        _ ≤ lam₂ ^ (m - 1) * ‖hankelRow hq0 hq1 a‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hRe_le (pow_nonneg hlam₂_nn _)
    have hs_u : Summable (fun a : ℕ => lam₁ ^ (m + 1) * (u a) ^ 2) :=
      (summable_sq_of_mem_H u).mul_left _
    have hs_R : Summable (fun a : ℕ => ⟪eVec a, (R ^ (m + 1)) (eVec a)⟫_ℝ) :=
      ((summable_hankelRow_norm_sq hq0 hq1).mul_left (lam₂ ^ (m + 1 - 2))).of_nonneg_of_le
        hRa_nn hRa_le
    change lam₁ ^ (m + 1) ≤ ∑' a : ℕ, ⟪eVec a, (K ^ (m + 1)) (eVec a)⟫_ℝ ∧
      ∑' a : ℕ, ⟪eVec a, (K ^ (m + 1)) (eVec a)⟫_ℝ ≤ lam₁ ^ (m + 1) + C * lam₂ ^ (m + 1 - 2)
    simp_rw [hsplit_a]
    rw [hs_u.tsum_add hs_R, tsum_mul_left, ← norm_sq_H_eq_tsum u, hu_norm, one_pow, mul_one]
    constructor
    · have hR_nn : 0 ≤ ∑' a : ℕ, ⟪eVec a, (R ^ (m + 1)) (eVec a)⟫_ℝ := tsum_nonneg hRa_nn
      linarith
    · have hR_sum_le : ∑' a : ℕ, ⟪eVec a, (R ^ (m + 1)) (eVec a)⟫_ℝ ≤ C * lam₂ ^ (m + 1 - 2) := by
        calc ∑' a : ℕ, ⟪eVec a, (R ^ (m + 1)) (eVec a)⟫_ℝ
            ≤ ∑' a : ℕ, lam₂ ^ (m + 1 - 2) * ‖hankelRow hq0 hq1 a‖ ^ 2 :=
              hs_R.tsum_le_tsum hRa_le ((summable_hankelRow_norm_sq hq0 hq1).mul_left _)
          _ = lam₂ ^ (m + 1 - 2) * C := tsum_mul_left
          _ = C * lam₂ ^ (m + 1 - 2) := mul_comm _ _
      linarith
  have hratio_tend : Tendsto (fun n : ℕ => seqFun n q / lam₁ ^ n) atTop (nhds 1) := by
    have hdom : Tendsto (fun n : ℕ => 1 + (C / lam₁ ^ 2) * (lam₂ / lam₁) ^ (n - 2))
        atTop (nhds 1) := by
      have hpow0 : Tendsto (fun n : ℕ => (lam₂ / lam₁) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hlam₂_nn hlam₁_pos.le)
          ((div_lt_one hlam₁_pos).mpr hlam₂_lt)
      have hshift : Tendsto (fun n : ℕ => (lam₂ / lam₁) ^ (n - 2)) atTop (nhds 0) :=
        hpow0.comp (tendsto_sub_atTop_nat 2)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hshift.const_mul (C / lam₁ ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact (one_le_div (pow_pos hlam₁_pos n)).mpr (hbounds n hn).1
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hpow_pos : 0 < lam₁ ^ n := pow_pos hlam₁_pos n
      have hsplit : lam₁ ^ n = lam₁ ^ 2 * lam₁ ^ (n - 2) := by
        rw [← pow_add]; congr 1; omega
      calc seqFun n q / lam₁ ^ n
          ≤ (lam₁ ^ n + C * lam₂ ^ (n - 2)) / lam₁ ^ n :=
            div_le_div_of_nonneg_right (hbounds n hn).2 hpow_pos.le
        _ = 1 + C * lam₂ ^ (n - 2) / (lam₁ ^ 2 * lam₁ ^ (n - 2)) := by
            rw [add_div, div_self hpow_pos.ne', ← hsplit]
        _ = 1 + (C / lam₁ ^ 2) * (lam₂ / lam₁) ^ (n - 2) := by
            rw [div_pow]; ring
  have hroot_tend : Tendsto (fun n : ℕ => (seqFun n q) ^ ((1 : ℝ) / n)) atTop (nhds lam₁) := by
    let B : ℝ := 1 + C / lam₁ ^ 2
    have hB_ge1 : 1 ≤ B := by simp only [B]; linarith [div_nonneg hC_nn (sq_nonneg lam₁)]
    have hB_pos : 0 < B := by linarith
    have hhi : Tendsto (fun n : ℕ => lam₁ * B ^ ((1 : ℝ) / n)) atTop (nhds lam₁) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hpow : Tendsto (fun n : ℕ => B ^ ((1 : ℝ) / (n : ℝ))) atTop (nhds (B ^ (0 : ℝ))) :=
        (Real.continuousAt_const_rpow hB_pos.ne').tendsto.comp hinv
      rw [Real.rpow_zero] at hpow
      simpa using hpow.const_mul lam₁
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h1 : lam₁ = (lam₁ ^ n) ^ ((1 : ℝ) / n) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlam₁_pos.le,
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
      rw [h1]
      exact Real.rpow_le_rpow (pow_nonneg hlam₁_pos.le n) (hbounds n hn).1 (by positivity)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hle_B : seqFun n q ≤ lam₁ ^ n * B := by
        have hsplit : lam₁ ^ n = lam₁ ^ 2 * lam₁ ^ (n - 2) := by
          rw [← pow_add]; congr 1; omega
        have hpow_le : lam₂ ^ (n - 2) ≤ lam₁ ^ (n - 2) :=
          pow_le_pow_left₀ hlam₂_nn hlam₂_lt.le (n - 2)
        have h1 := (hbounds n hn).2
        have h2 : C * lam₂ ^ (n - 2) ≤ lam₁ ^ n * (C / lam₁ ^ 2) := by
          rw [hsplit]
          have hcancel : lam₁ ^ 2 * lam₁ ^ (n - 2) * (C / lam₁ ^ 2) = C * lam₁ ^ (n - 2) := by
            field_simp [hlam₁_pos.ne']
          rw [hcancel]
          exact mul_le_mul_of_nonneg_left hpow_le hC_nn
        simp only [B, mul_add, mul_one]
        linarith
      have hfn_nn : 0 ≤ seqFun n q := le_trans (pow_nonneg hlam₁_pos.le n) (hbounds n hn).1
      calc (seqFun n q) ^ ((1 : ℝ) / n)
          ≤ (lam₁ ^ n * B) ^ ((1 : ℝ) / n) := Real.rpow_le_rpow hfn_nn hle_B (by positivity)
        _ = (lam₁ ^ n) ^ ((1 : ℝ) / n) * B ^ ((1 : ℝ) / n) :=
            Real.mul_rpow (pow_nonneg hlam₁_pos.le n) hB_pos.le
        _ = lam₁ * B ^ ((1 : ℝ) / n) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlam₁_pos.le,
                mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  exact ⟨lam₁, lam₂, C, hlam₁_gt, hlam₂_nn, hlam₂_lt, hC_nn, hbounds, hratio_tend, hroot_tend⟩

end OMA.P_mo_202708

theorem OMA.solution : type_of% @OMA.S_mo_202708.main :=
  OMA.P_mo_202708.main_for_q
