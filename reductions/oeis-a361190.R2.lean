import OMAStatements.S_oeis_a361190

/- Stop the excursion immediately after each southeast step. In the translated slack coordinates
a block with u northeast steps and l west steps has increment (u-1,2-l). The aperiodic embedded
walk can use the fixed-endpoint local limit of Denisov and Wachtel, arXiv:1110.1254, Theorem 6.
A finite-square approximation transfers those limits to the original period-four excursions. -/
namespace OMA.R_oeis_a361190_R2
open OMA.S_oeis_a361190 Asymptotics Filter Finset
open scoped Topology

/-- Excursion words split at down-steps. After restricting the entrance and exit to a finite square,
the error is controlled by two additional steps of the same embedded walk. -/
def H1 : Prop :=
  let stepW (x y : ℕ × ℕ) : ℝ :=
    if x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2 then
      let u := y.1+1-x.1
      let l := x.2+2-y.2
      ((u+l).choose u : ℝ)/(4:ℝ)^(u+1)/(2:ℝ)^l
    else 0
  let K (n : ℕ) : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := Nat.rec
    (fun x y => if x=y then 1 else 0)
    (fun t tail x y => ∑ i ∈ range (y.1+t+1), ∑ j ∈ range (x.2+3), stepW x (i,j)*tail (i,j) y) n
  ∀ M n : ℕ,
    let S := ∑ r ∈ range M, ∑ s ∈ range M,
      (1/(4:ℝ)^(r+2))*K n (r,0) (0,s)*(1/(2:ℝ)^(s+2))
    S ≤ (a (n+1):ℝ)/(2:ℝ)^(6*(n+1)) ∧
      (a (n+1):ℝ)/(2:ℝ)^(6*(n+1)) ≤ S+(64/((M:ℝ)+1))*K (n+2) (0,0) (0,0)

/-- Fixed-endpoint cone local limit for the strongly aperiodic embedded law. Its covariance has
diagonal entries two and six and off-diagonal entry minus two. -/
def H2 : Prop :=
  let stepW (x y : ℕ × ℕ) : ℝ :=
    if x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2 then
      let u := y.1+1-x.1
      let l := x.2+2-y.2
      ((u+l).choose u : ℝ)/(4:ℝ)^(u+1)/(2:ℝ)^l
    else 0
  let K (n : ℕ) : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := Nat.rec
    (fun x y => if x=y then 1 else 0)
    (fun t tail x y => ∑ i ∈ range (y.1+t+1), ∑ j ∈ range (x.2+3), stepW x (i,j)*tail (i,j) y) n
  ∀ x y, ∃ c : ℝ, 0<c ∧ Tendsto (fun n : ℕ =>
    ((n:ℝ)+1)^(1+Real.pi/Real.arctan (Real.sqrt 2))*K n x y) atTop (𝓝 c)

theorem complete_limit (f : ℕ → ℝ) (S : ℕ → ℕ → ℝ)
    (finite : ∀ M, ∃ c, Tendsto (S M) atTop (𝓝 c))
    (approx : ∀ e : ℝ, 0<e → ∃ M, ∀ᶠ n in atTop, dist (f n) (S M n)<e) :
    ∃ c, Tendsto f atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro e he
  obtain ⟨M,hM⟩ := approx (e/3) (by positivity)
  obtain ⟨a,ha⟩ := finite M
  obtain ⟨i,hi⟩ := eventually_atTop.mp hM
  obtain ⟨j,hj⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq (e/3) (by positivity)
  refine ⟨max i j,?_⟩
  intro m hm n hn
  calc
    dist (f m) (f n) ≤ dist (f m) (S M m) + dist (S M m) (S M n) + dist (S M n) (f n) :=
      by
        have first := dist_triangle (f m) (S M m) (S M n)
        have second := dist_triangle (f m) (S M n) (f n)
        linarith
    _ < e := by
      have hm' := hi m (by omega)
      have hn' := hi n (by omega)
      have hm'n := hj m (by omega) n (by omega)
      rw [dist_comm (S M n) (f n)]
      linarith

theorem assemble (F : ℕ → ℝ) (K : ℕ → (ℕ × ℕ) → (ℕ × ℕ) → ℝ) (W : ℕ → ℝ)
    (wpos : ∀ n, 0 ≤ W n) (wmono : Monotone W) (nonneg : ∀ n x y, 0 ≤ K n x y)
    (points : ∀ x y, ∃ c : ℝ, 0<c ∧ Tendsto (fun n => W n*K n x y) atTop (𝓝 c))
    (enter exit : ℕ → ℝ) (e0 : 0<enter 0) (x0 : 0<exit 0)
    (bound : ∀ M n : ℕ, let rect := ∑ r ∈ range M, ∑ s ∈ range M, enter r*K n (r,0) (0,s)*exit s
      rect ≤ F n ∧ F n ≤ rect+(64/((M:ℝ)+1))*K (n+2) (0,0) (0,0)) :
    ∃ c : ℝ, 0<c ∧ Tendsto (fun n => W n*F n) atTop (𝓝 c) := by
  let T (M n : ℕ) := ∑ r ∈ range M, ∑ s ∈ range M, enter r*(W n*K n (r,0) (0,s))*exit s
  have split (M n : ℕ) : W n*(∑ r ∈ range M, ∑ s ∈ range M, enter r*K n (r,0) (0,s)*exit s)=T M n := by
    simp only [T,Finset.mul_sum]; apply Finset.sum_congr rfl; intro r hr
    apply Finset.sum_congr rfl; intro s hs; ring
  choose c positive point using points
  have small (M) : Tendsto (T M) atTop (𝓝 (∑ r ∈ range M, ∑ s ∈ range M, enter r*c (r,0) (0,s)*exit s)) := by
    apply tendsto_finsetSum; intro r hr; apply tendsto_finsetSum; intro s hs
    exact (tendsto_const_nhds.mul (point _ _)).mul tendsto_const_nhds
  have hb := (point (0,0) (0,0)).comp (tendsto_add_atTop_nat 2)
  have upper : ∀ᶠ n : ℕ in atTop, W (n+2)*K (n+2) (0,0) (0,0) < c (0,0) (0,0)+1 :=
    hb.eventually_lt_const (by linarith)
  obtain ⟨limit,hlim⟩ := complete_limit (fun n => W n*F n) T (fun M => ⟨_,small M⟩) (by
    intro e he
    obtain ⟨M,hM⟩ := exists_nat_gt (64*(c (0,0) (0,0)+1)/e)
    refine ⟨M,?_⟩
    filter_upwards [upper] with n hn
    obtain ⟨lo,hi⟩ := bound M n
    have l := mul_le_mul_of_nonneg_left lo (wpos n)
    have h := mul_le_mul_of_nonneg_left hi (wpos n)
    rw [split] at l; rw [mul_add,split] at h
    have d : W n*K (n+2) (0,0) (0,0) ≤ W (n+2)*K (n+2) (0,0) (0,0) :=
      mul_le_mul_of_nonneg_right (wmono (by omega)) (nonneg _ _ _)
    have den : 0<(M:ℝ)+1 := by positivity
    have margin := (div_lt_iff₀ he).mp hM
    have v : (64/((M:ℝ)+1))*(c (0,0) (0,0)+1)<e := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ den]; linarith
    have b := mul_le_mul_of_nonneg_left (d.trans hn.le) (by positivity : 0 ≤ 64/((M:ℝ)+1))
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)]
    linarith only [h,b,v,show W n*(64/((M:ℝ)+1)*K (n+2) (0,0) (0,0))=64/((M:ℝ)+1)*(W n*K (n+2) (0,0) (0,0)) by ring])
  refine ⟨limit,?_,hlim⟩
  have lower := le_of_tendsto_of_tendsto' (small 1) hlim (fun n => by
    rw [←split]; exact mul_le_mul_of_nonneg_left (bound 1 n).1 (wpos n))
  simp only [Finset.sum_range_one] at lower
  exact (mul_pos (mul_pos e0 (positive _ _)) x0).trans_le lower

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361190.main := by
  intro bound points
  let stepW (x y : ℕ × ℕ) : ℝ :=
    if x.1 ≤ y.1+1 ∧ y.2 ≤ x.2+2 then
      let u := y.1+1-x.1
      let l := x.2+2-y.2
      ((u+l).choose u : ℝ)/(4:ℝ)^(u+1)/(2:ℝ)^l
    else 0
  let K (n : ℕ) : (ℕ × ℕ) → (ℕ × ℕ) → ℝ := Nat.rec
    (fun x y => if x=y then 1 else 0)
    (fun t tail x y => ∑ i ∈ range (y.1+t+1), ∑ j ∈ range (x.2+3), stepW x (i,j)*tail (i,j) y) n
  let alpha := 1+Real.pi/Real.arctan (Real.sqrt 2)
  have apos : 0 ≤ alpha := by
    have := Real.arctan_pos.mpr (Real.sqrt_pos_of_pos (by norm_num : (0:ℝ)<2))
    dsimp only [alpha]; positivity
  let W (n : ℕ) := ((n:ℝ)+1)^alpha
  have pos (n) : 0 ≤ W n := by dsimp [W]; positivity
  have mono : Monotone W := by
    intro m n h
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ h) apos
  have nn (n) (x y : ℕ × ℕ) : 0 ≤ K n x y := by
    induction n generalizing x y with
    | zero => change 0 ≤ (if x=y then (1:ℝ) else 0); split <;> norm_num
    | succ n ih =>
      change 0 ≤ ∑ i ∈ range _, ∑ j ∈ range _, stepW x (i,j)*K n (i,j) y
      apply Finset.sum_nonneg; intro i hi; apply Finset.sum_nonneg; intro j hj
      apply mul_nonneg _ (ih _ _); dsimp only [stepW]; split <;> positivity
  change ∀ x y, ∃ c : ℝ, 0<c ∧ Tendsto (fun n => W n*K n x y) atTop (𝓝 c) at points
  obtain ⟨c,hc,lim⟩ := assemble (fun n => (a (n+1):ℝ)/(2:ℝ)^(6*(n+1))) K W pos mono nn points
    (fun r => 1/(4:ℝ)^(r+2)) (fun s => 1/(2:ℝ)^(s+2)) (by norm_num) (by norm_num) bound
  refine ⟨c,?_⟩
  apply (isEquivalent_iff_tendsto_one ?_).mpr
  · rw [←tendsto_add_atTop_iff_nat 1]
    have normalized := lim.div_const c
    rw [div_self hc.ne'] at normalized
    apply normalized.congr'
    filter_upwards with n
    change (W n*((a (n+1):ℝ)/(2:ℝ)^(6*(n+1))))/c =
      (a (n+1):ℝ)/(c*(2:ℝ)^(6*(n+1))/(((n+1:ℕ):ℝ)^alpha))
    rw [Nat.cast_add,Nat.cast_one]
    dsimp only [W]; simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    exact div_ne_zero (mul_ne_zero hc.ne' (by positivity)) (Real.rpow_pos_of_pos hp _).ne'

end OMA.R_oeis_a361190_R2
