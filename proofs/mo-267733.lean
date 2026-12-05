import OMAStatements.S_mo_267733

namespace OMA.X_mo_267733

open Polynomial Filter Topology

private lemma follow_roots {L : Type*} [NormedField L] [CompleteSpace L]
    (q : ℕ → L[X]) (hzero : ∃ a, (q 0).eval a = 0)
    (hstep : ∀ n a, (q n).eval a = 0 → ∃ b, (q (n+1)).eval b = 0 ∧
      dist a b ≤ (1/4 : ℝ)^n * max ‖a‖ 1) :
    ∃ (a : ℕ → L) (x : L), (∀ n, (q n).eval (a n) = 0) ∧ Tendsto a atTop (𝓝 x) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hzero
  let next (n : ℕ) (v : {a : L // (q n).eval a = 0}) :
      {b : L // (q (n+1)).eval b = 0} :=
    ⟨(hstep n v.val v.property).choose, (hstep n v.val v.property).choose_spec.1⟩
  let seq (n : ℕ) : {a : L // (q n).eval a = 0} :=
    Nat.rec (motive := fun i => {a : L // (q i).eval a = 0}) ⟨a₀,ha₀⟩ next n
  let a (n : ℕ) := (seq n).val
  have hdist (n : ℕ) : dist (a n) (a (n+1)) ≤ (1/4 : ℝ)^n * max ‖a n‖ 1 :=
    (hstep n (seq n).val (seq n).property).choose_spec.2
  let C := max ‖a 0‖ 1
  have hbound (n : ℕ) : max ‖a n‖ 1 ≤ C * 2^n := by
    induction n with
    | zero => simp [C]
    | succ n ih =>
      have hr : (1/4 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hpos : 0 ≤ max ‖a n‖ 1 := le_trans (norm_nonneg _) (le_max_left _ _)
      have h := (hdist n).trans (mul_le_of_le_one_left hpos hr)
      have htri := norm_le_insert' (a (n+1)) (a n)
      have hd : ‖a (n+1) - a n‖ = dist (a n) (a (n+1)) := (dist_eq_norm_sub' _ _).symm
      rw [pow_succ]
      apply max_le
      · have hh := le_max_left ‖a n‖ (1 : ℝ)
        linarith
      · have hh := le_max_right ‖a n‖ (1 : ℝ)
        linarith
  have hc : CauchySeq a := by
    apply cauchySeq_of_le_geometric (1/2) C (by norm_num)
    intro n
    calc
      _ ≤ (1/4 : ℝ)^n * max ‖a n‖ 1 := hdist n
      _ ≤ (1/4 : ℝ)^n * (C * 2^n) := by gcongr; exact hbound n
      _ = C * (1/2 : ℝ)^n := by rw [mul_left_comm,← mul_pow]; norm_num
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨a,x,fun n => (seq n).property,hx⟩

private lemma dense_algClosed {K L : Type*} [Field K] [NormedField L] [CompleteSpace L]
    [Algebra K L] [IsAlgClosed K] (hdense : DenseRange (algebraMap K L)) : IsAlgClosed L := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  let d := p.natDegree
  have hd : d ≠ 0 := hirr.natDegree_pos.ne'
  let r (n : ℕ) := (1/4 : ℝ)^n
  let err (n : ℕ) := (r n)^d / (2*((d:ℝ)+1))
  have hpos (n : ℕ) : 0 < err n := by dsimp [err,r]; positivity
  have hdec (n : ℕ) : err (n+1) ≤ err n := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by dsimp [r]; positivity)
    dsimp [r]
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  have approx (n : ℕ) : ∃ q : L[X], q.Monic ∧ q.natDegree = d ∧ q.Splits ∧
      ∀ i, ‖q.coeff i - p.coeff i‖ < err n := by
    obtain ⟨g,hm,hg,hcoeff⟩ :=
      exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hdense hp (hpos n)
    exact ⟨g.map (algebraMap K L),hm.map _,by simp [d,hg],(IsAlgClosed.splits g).map _,hcoeff⟩
  choose q qm qd qs qe using approx
  have hzero : ∃ a, (q 0).eval a = 0 :=
    (qs 0).exists_eval_eq_zero (by
      intro h
      apply hd
      rw [← qd 0]
      exact natDegree_eq_zero_iff_degree_le_zero.mpr h.le)
  have hstep (n : ℕ) (a : L) (ha : (q n).eval a = 0) :
      ∃ b, (q (n+1)).eval b = 0 ∧ dist a b ≤ r n * max ‖a‖ 1 := by
    have hclose (i : ℕ) : ‖(q (n+1)).coeff i - (q n).coeff i‖ < 2 * err n := by
      have ht := dist_triangle ((q (n+1)).coeff i) (p.coeff i) ((q n).coeff i)
      simp only [dist_eq_norm] at ht
      rw [norm_sub_rev (p.coeff i) ((q n).coeff i)] at ht
      linarith [qe (n+1) i,qe n i,hdec n]
    obtain ⟨b,hb,hbnd⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt
      (show 0 < 2 * err n by linarith [hpos n]) ha (qm n) (qm (n+1))
      ((qd (n+1)).trans (qd n).symm) hclose (qs (n+1))
    have he : ((d:ℝ)+1) * (2 * err n) = (r n)^d := by
      dsimp [err]
      field_simp
    rw [qd n,he,Real.pow_rpow_inv_natCast (by dsimp [r]; positivity) hd] at hbnd
    exact ⟨b,(mem_roots (qm _).ne_zero).mp hb,by simpa [dist_eq_norm] using hbnd.le⟩
  obtain ⟨a,x,hroot,hx⟩ := follow_roots q hzero hstep
  refine ⟨x,?_⟩
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : Tendsto err atTop (𝓝 0) := by
    simpa [err,zero_pow hd] using (hr.pow d).div_const (2*((d:ℝ)+1))
  have hc (i : ℕ) : Tendsto (fun n => (q n).coeff i) atTop (𝓝 (p.coeff i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (qe n i).le) he
  have hlim : Tendsto (fun n => ∑ i ∈ Finset.range (d+1), (q n).coeff i * (a n)^i)
      atTop (𝓝 (∑ i ∈ Finset.range (d+1), p.coeff i * x^i)) :=
    tendsto_finsetSum _ fun i _ => (hc i).mul (hx.pow i)
  have heq (n : ℕ) : (∑ i ∈ Finset.range (d+1), (q n).coeff i * (a n)^i) = 0 := by
    rw [← Polynomial.eval_eq_sum_range' (by rw [qd n]; omega : (q n).natDegree < d+1)]
    exact hroot n
  simp_rw [heq] at hlim
  rw [Polynomial.eval_eq_sum_range]
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end OMA.X_mo_267733

open OMA.X_mo_267733 in
theorem OMA.solution : type_of% @OMA.S_mo_267733.main := by
  intro F A _ _ _ _
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed F
  exact ⟨inferInstance,dense_algClosed (K := A) UniformSpace.Completion.denseRange_coe,
    UniformSpace.Completion.coe_isometry.comp (algebraMap_isometry F A)⟩

