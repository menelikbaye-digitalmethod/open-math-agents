import OMAStatements.S_mo_503934
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
open Set Metric MeasureTheory MvPolynomial
namespace BallApproximation
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A half-radius ball has only a 2^(-n) fraction of the unit ball's volume. -/
theorem another_center {n : ℕ} (s : Finset (E n)) (hs : s.card < 2^n) :
    ∃ x ∈ closedBall (0 : E n) 1, ∀ y ∈ s, 1/2 < dist x y := by
  classical
  by_contra! h
  let B := closedBall (0 : E n) 1
  have pos : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have sub : B ⊆ ⋃ y ∈ s, closedBall y (1/2 : ℝ) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := h x hx
    exact mem_iUnion₂.mpr ⟨y,hy,hxy⟩
  have hvol := (measureReal_mono (μ := volume) sub
    (by exact (measure_biUnion_lt_top s.finite_toSet (fun y _ => measure_closedBall_lt_top)).ne)).trans
    (measureReal_biUnion_finset_le s _)
  simp only [volume.addHaar_real_closedBall' _ (show (0:ℝ) ≤ 1/2 by norm_num),
    finrank_euclideanSpace_fin, Finset.sum_const, nsmul_eq_mul] at hvol
  change volume.real B ≤ (s.card:ℝ) * ((1/2 : ℝ)^n * volume.real B) at hvol
  have hratio : (s.card:ℝ)*(1/2 : ℝ)^n < 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact_mod_cast hs
  linarith only [hvol, show (s.card:ℝ)*((1/2:ℝ)^n * volume.real B) < volume.real B by
    rw [← mul_assoc]; exact mul_lt_of_lt_one_left pos hratio]

theorem packing (n m : ℕ) (hm : m ≤ 2^n) :
    ∃ s : Finset (E n), s.card = m ∧ (∀ x ∈ s, ‖x‖ ≤ 1) ∧
      (s : Set (E n)).Pairwise (fun x y => 1/2 < dist x y) := by
  classical
  induction m with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s,hs,hu,hp⟩ := ih (by omega)
    obtain ⟨x,hx,hd⟩ := another_center s (by omega)
    have hx' : x ∉ s := by
      intro h
      have := hd x h
      simp at this
      linarith
    refine ⟨insert x s, by simp [hx',hs], ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa using hx
      · exact hu z hz
    · rw [Finset.coe_insert, Set.pairwise_insert]
      exact ⟨hp, fun y hy _ => ⟨hd y hy, by simpa [dist_comm] using hd y hy⟩⟩

/-- Exponentially many separated polynomial outputs give linearly independent
peak polynomials in the parameter variables. -/
noncomputable def peak {k n : ℕ} (P : Fin n → MvPolynomial (Fin k) ℝ) (x : E n) :=
    (1 - C (1/4 : ℝ) * ∑ j, (P j - C (x j))^2)^(64*n)

theorem peak_eval {k n : ℕ} (P : Fin n → MvPolynomial (Fin k) ℝ)
    (x : E n) (t : Fin k → ℝ) (y : E n) (hy : ∀ j, eval t (P j) = y j) :
    eval t (peak P x) = (1 - (dist y x)^2/4)^(64*n) := by
  simp [peak, EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs, hy, div_eq_inv_mul]

theorem peak_degree {k n d : ℕ} (P : Fin n → MvPolynomial (Fin k) ℝ) (hd : ∀ j,(P j).totalDegree ≤ d)
    (x : E n) : (peak P x).totalDegree ≤ 128*n*d := by
  unfold peak
  apply (totalDegree_pow _ _).trans
  rw [show 128*n*d = (64*n)*(2*d) by ring]
  apply Nat.mul_le_mul_left
  apply (totalDegree_sub _ _).trans (max_le _ _)
  · simp
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_finsetSum _ _).trans (Finset.sup_le _)
    intro i _
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ((totalDegree_sub_C_le _ _).trans (hd i)))

theorem peaks_independent {n k : ℕ} {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = 2^n)
    (P : Fin n → MvPolynomial (Fin k) ℝ) (x : ι → E n) (t : ι → Fin k → ℝ)
    (he : ∀ i j, eval (t i) (P j) = x i j)
    (hu : ∀ i, ‖x i‖ ≤ 1) (sep : ∀ i j, i ≠ j → 1/4 ≤ dist (x i) (x j)) :
    LinearIndependent ℝ (fun i => peak P (x i)) := by
  classical
  let L : MvPolynomial (Fin k) ℝ →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.pi (fun i => (aeval (t i)).toLinearMap)
  let A : Matrix ι ι ℝ := fun i j => eval (t i) (peak P (x j))
  have diag (i) : A i i = 1 := by simp [A, peak_eval P (x i) _ (x i) (he i)]
  have off (i j) (h : i ≠ j) : ‖A i j‖ ≤ (1/2:ℝ)^n := by
    have hxy := sep i j h
    have ub := (dist_le_norm_add_norm (x i) (x j)).trans (add_le_add (hu i) (hu j))
    have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/4) hxy
    have hsq' := mul_self_le_mul_self (dist_nonneg : 0 ≤ dist (x i) (x j)) ub
    have h0 : 0 ≤ 1-dist (x i) (x j)^2/4 := by nlinarith
    have h1 : 1-dist (x i) (x j)^2/4 ≤ 63/64 := by nlinarith
    rw [show A i j = _ from peak_eval P (x j) _ (x i) (he i), Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg h0 _), pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg h0 _) ((pow_le_pow_left₀ h0 h1 64).trans (by norm_num)) n
  have hn : 0 < (1/2:ℝ)^n := by positivity
  have hdet : A.det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    rw [diag, norm_one]
    calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, (1/2:ℝ)^n :=
        Finset.sum_le_sum (fun j hj => off i j (Finset.ne_of_mem_erase hj).symm)
      _ < ∑ _j : ι, (1/2:ℝ)^n := by
        rw [← Finset.add_sum_erase Finset.univ (fun _ : ι => (1/2:ℝ)^n) (Finset.mem_univ i)]
        linarith
      _ = 1 := by simp [hcard,one_div]
  apply LinearIndependent.of_comp L
  exact Matrix.linearIndependent_cols_of_det_ne_zero hdet

/-- Pad a bounded exponent vector with one slack coordinate and use stars and bars. -/
theorem dimension_le (k D : ℕ) :
    Module.finrank ℝ (restrictTotalDegree (Fin k) ℝ D) ≤ (k+D).choose k := by
  classical
  let M := {v : Fin k →₀ ℕ | v.sum (fun _ e => e) ≤ D}
  let S := Finset.univ.finsuppAntidiag (ι := Fin (k+1)) D
  let pad (v : M) : Fin (k+1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.cons (D-∑ i, v.val i) (fun i => v.val i))
  have inside (v : M) : pad v ∈ S := by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    change (∑ i, Fin.cons _ (fun j => v.val j) i) = D
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hv : v.val.sum (fun _ e => e) ≤ D := v.property
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hv
    omega
  let f : M → S := fun v => ⟨pad v, inside v⟩
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    ext i
    exact congrArg (fun z : S => z.val i.succ) h
  change Module.finrank ℝ (restrictSupport ℝ M) ≤ _
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ M)]
  apply (Nat.card_le_card_of_injective f inj).trans
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show k+1+D-1 = k+D by omega, ← Nat.choose_symm (show D ≤ k+D by omega)]
  simp

set_option maxHeartbeats 1400000 in
theorem finite_obstruction {ε : ℝ} {k d : ℕ → ℕ}
    (ha : OMA.S_mo_503934.admissible ε k d) (he : 0 < ε) (hes : ε ≤ 1/8)
    {n : ℕ} (hn : 0 < n) : 2^n ≤ ((k n)+128*n*d n).choose (k n) := by
  classical
  obtain ⟨P,hdeg,approx⟩ := ha.2.2 n hn
  obtain ⟨S,hcard,hunit,hsep⟩ := packing n (2^n) le_rfl
  have choose_point (i : S) : ∃ t : Fin (k n) → ℝ, ∃ x : E n,
      (∀ j, eval t (P j) = x j) ∧ ‖x‖ ≤ 1 ∧ dist i.val x ≤ ε := by
    have hi := hunit i.val i.property
    obtain ⟨t, ht, ht'⟩ := approx (fun j => i.val j)
      (by rw [← EuclideanSpace.real_norm_sq_eq]; nlinarith [norm_nonneg i.val])
    let x : E n := WithLp.toLp 2 (fun j => eval t (P j))
    refine ⟨t, x, fun _ => rfl, ?_, ?_⟩
    · have hx := EuclideanSpace.real_norm_sq_eq x
      change ‖x‖^2 = ∑ j, (eval t (P j))^2 at hx
      nlinarith [norm_nonneg x]
    · have hx := EuclideanSpace.dist_sq_eq i.val x
      simp only [Real.dist_eq, sq_abs] at hx
      change dist i.val x ^ 2 = ∑ j, (i.val j-eval t (P j))^2 at hx
      nlinarith [dist_nonneg (x := i.val) (y := x)]
  choose t x ev unit close using choose_point
  have sep (i j : S) (hne : i ≠ j) : 1/4 ≤ dist (x i) (x j) := by
    have h := hsep i.property j.property (fun h => hne (Subtype.ext h))
    have h' := dist_triangle4 i.val (x i) (x j) j.val
    rw [dist_comm (x j) j.val] at h'
    linarith [close i,close j]
  have cardS : Fintype.card S = 2^n := by simpa using hcard
  have indep := peaks_independent cardS P x t ev unit sep
  let v (i : S) : restrictTotalDegree (Fin (k n)) ℝ (128*n*d n) :=
    ⟨peak P (x i), (mem_restrictTotalDegree _ _ _).mpr (peak_degree P hdeg (x i))⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp
    (restrictTotalDegree (Fin (k n)) ℝ (128*n*d n)).subtype indep
  rw [← cardS]
  exact hv.fintype_card_le_finrank.trans (dimension_le _ _)

/-- The single binomial summand at k gives a useful bound at any positive scale t. -/
theorem entropy_bound (A k n : ℕ) (hk : k ≤ A) (hcard : 2^n ≤ A.choose k)
    (t : ℝ) (ht : 0 < t) :
    (n : ℝ)*Real.log 2 ≤ (A:ℝ)*t - (k:ℝ)*Real.log t := by
  have bin : t^k * (A.choose k : ℝ) ≤ (t+1)^A := by
    rw [add_pow]
    apply le_trans _ (Finset.single_le_sum (f := fun i => t^i * (1:ℝ)^(A-i) * A.choose i)
      (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : k < A+1)))
    simp
  have lower : t^k * (2:ℝ)^n ≤ (t+1)^A :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (pow_nonneg ht.le k)).trans bin
  have logs := Real.log_le_log (by positivity) lower
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at logs
  have hg := Real.log_le_sub_one_of_pos (x := t+1) (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (show 0 ≤ t - Real.log (t+1) by linarith)]

open Filter Topology in
theorem impossible {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/8) {k d : ℕ → ℕ}
    (ha : OMA.S_mo_503934.admissible ε k d) {B : ℝ} (hB : 0 < B)
    (bound : ∀ᶠ n : ℕ in atTop, (k n:ℝ)*Real.log n / n ≤ B) : False := by
  have loglim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have rightlim : Tendsto (fun n : ℕ => (Real.log 1024 + Real.log (d n))/Real.log n)
      atTop (𝓝 0) := by
    simp_rw [add_div]
    simpa using (tendsto_const_nhds (x := Real.log 1024)).div_atTop loglim |>.add ha.2.1
  have small := rightlim.eventually_lt_const (show 0 < 1/(8*B) by positivity)
  obtain ⟨n, hn, hb, hl, hs⟩ := ((eventually_ge_atTop 1).and
    (bound.and ((loglim.eventually_ge_atTop B).and small))).exists
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : 0 < d n := (ha.1 n hn).2
  have hd' : (1:ℝ) ≤ d n := by exact_mod_cast hd
  have hlog : 0 < Real.log (n:ℝ) := lt_of_lt_of_le hB hl
  have hbudget := (div_le_iff₀ hn').mp hb
  have hkn : (k n : ℝ) ≤ n := by
    apply le_of_mul_le_mul_right (a := B) _ hB
    calc
      (k n:ℝ)*B ≤ k n*Real.log n := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ (n:ℝ)*B := by linarith
  have hs' := (div_lt_iff₀ hlog).mp hs
  have expense : (k n:ℝ)*(Real.log 1024+Real.log (d n)) ≤ (n:ℝ)/8 := by
    calc
      _ ≤ (k n:ℝ)*((1/(8*B))*Real.log n) := mul_le_mul_of_nonneg_left hs'.le (by positivity)
      _ = ((k n:ℝ)*Real.log n)/(8*B) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  let t : ℝ := (1024*(d n:ℝ))⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have eq : Real.log t = -(Real.log 1024 + Real.log (d n)) := by
    change Real.log ((1024*(d n:ℝ))⁻¹) = _
    rw [Real.log_inv, Real.log_mul (by norm_num : (1024:ℝ) ≠ 0) (by positivity : (d n:ℝ) ≠ 0)]
  have overhead : ((k n + 128*n*d n : ℕ):ℝ)*t ≤ (n:ℝ)/4 := by
    push_cast
    dsimp [t]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hn'.le (sub_nonneg.mpr hd')]
  have e := entropy_bound _ _ n (Nat.le_add_right ..) (finite_obstruction ha hε hε' hn) t ht
  rw [eq] at e
  have htwo : (1/2:ℝ) ≤ Real.log 2 := by
    have := Real.le_log_one_add_of_nonneg (x := 1) zero_le_one
    norm_num at this ⊢
    linarith
  nlinarith [mul_nonneg hn'.le (sub_nonneg.mpr htwo)]

end BallApproximation

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503934.main) := by
  rintro ⟨C,e,hC,he,H⟩
  let ε : ℝ := min (e/2) (1/8)
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hsmall : ε < e := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨k,d,ha,N,hn⟩ := H ε hε hsmall 1 zero_lt_one
  exact BallApproximation.impossible hε (min_le_right _ _) ha (by positivity : 0 < C*|Real.log ε|+1)
    (Filter.eventually_atTop.mpr ⟨N, hn⟩)
