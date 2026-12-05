import OMAStatements.S_oeis_a265842

/- Conjecture: Vaclav Kotesovec (OEIS A265842). Statement: @max-otc.
Formal proof: Hermes math03; general upper bound: Hermes math06. -/
open Finset Real
namespace DistinctWeights

def sets (n : ℕ) := (Icc 1 n).powerset.filter (fun S : Finset ℕ => S.sum id = n)

theorem geom (n : ℕ) (t : ℝ) (ht : 0 < t) :
    t * (∑ k ∈ Icc 1 n, exp (-(k : ℝ)*t)) ≤ 1 - exp (-(n:ℝ)*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, Nat.cast_succ]
    have he : exp (-((n:ℝ)+1)*t) * exp t = exp (-(n:ℝ)*t) := by
      rw [← Real.exp_add]; congr 1; ring
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (exp_pos (-((n:ℝ)+1)*t)).le
    nlinarith

theorem count (n : ℕ) (t : ℝ) (ht : 0 < t) : ((sets n).card : ℝ) ≤ exp ((n:ℝ)*t+1/t) := by
  let w := fun k : ℕ => exp (-(k:ℝ)*t)
  have h (S : Finset ℕ) (hs : S ∈ sets n) : ∏ k ∈ S, w k = exp (-(n:ℝ)*t) := by
    have hs' : S.sum id = n := (mem_filter.mp hs).2
    have hh : ∑ k ∈ S, (k:ℝ) = n := by rw [← Nat.cast_sum]; exact_mod_cast hs'
    dsimp [w]; rw [← Real.exp_sum, ← sum_mul, Finset.sum_neg_distrib, hh]
  have H : (sets n).card * exp (-(n:ℝ)*t) ≤ exp (1/t) := calc
    _ = ∑ S ∈ sets n, ∏ k ∈ S, w k := by simp_rw [sum_congr rfl h]; simp
    _ ≤ ∑ S ∈ (Icc 1 n).powerset, ∏ k ∈ S, w k := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; exact prod_nonneg fun i hi => (exp_pos _).le)
    _ = _ := (prod_one_add _).symm
    _ ≤ exp (∑ k ∈ Icc 1 n, w k) := prod_one_add_le_exp_sum _ (fun _ => (exp_pos _).le)
    _ ≤ _ := exp_le_exp.mpr ((le_div_iff₀ ht).mpr (by have := geom n t ht; dsimp [w]; linarith [exp_pos (-(n:ℝ)*t)]))
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at H
  simpa [exp_add, mul_comm] using H

theorem card_sq (S : Finset ℕ) (hp : ∀ k ∈ S, 0 < k) : S.card*(S.card+1) ≤ 2*S.sum id := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have ha : a ∉ s := fun h' => (lt_irrefl _ (h _ h'))
    have hc := card_le_card (show s ⊆ Ico 1 a from fun k hk => mem_Ico.mpr ⟨hp k (mem_insert_of_mem hk), h k hk⟩)
    simp only [Nat.card_Ico] at hc
    have ha' := hp a (mem_insert_self _ _)
    specialize ih (fun k hk => hp k (mem_insert_of_mem hk))
    rw [card_insert_of_notMem ha, sum_insert ha]; simp only [id_eq] at *; nlinarith [show s.card+1 ≤ a by omega]

def coeff (d n : ℕ) := ∑ S ∈ sets n, ∏ k ∈ S, k^d

theorem upper (d n : ℕ) (x : ℝ) (hx : 1 ≤ x) (hsize : 2*(n:ℝ) ≤ x^2) :
  (coeff d n : ℝ) ≤ exp ((d:ℝ)*(x*log x + n/x) + n/x+x) := by
  have hx' : 0 < x := by linarith
  have hw (S : Finset ℕ) (hs : S ∈ sets n) : (∏ k ∈ S, (k:ℝ)^d) ≤ exp ((d:ℝ)*(x*log x+n/x)) := by
    obtain ⟨hsub,hn⟩ := mem_filter.mp hs
    have hp (k) (hk : k ∈ S) : 0 < k := (mem_Icc.mp (mem_powerset.mp hsub hk)).1
    have hc := card_sq S hp
    rw [hn] at hc
    have hc' : (S.card:ℝ) * (S.card+1) ≤ 2*(n:ℝ) := by exact_mod_cast hc
    have hcx : (S.card:ℝ) ≤ x := by by_contra! hh; nlinarith [mul_self_lt_mul_self hx'.le hh, show (0:ℝ) ≤ S.card by positivity]
    have hsum : ∑ k ∈ S, (k:ℝ) = n := by rw [← Nat.cast_sum]; exact_mod_cast hn
    have hlog (k : ℕ) (hk : k ∈ S) : log (k:ℝ) ≤ log x + k/x := by
      have hk' : 0 < (k:ℝ) := by exact_mod_cast hp k hk
      have H := log_le_sub_one_of_pos (div_pos hk' hx'); rw [Real.log_div hk'.ne' hx'.ne'] at H; linarith
    have H := sum_le_sum hlog
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.sum_div, hsum] at H
    apply (Real.log_le_iff_le_exp (prod_pos (fun k hk => pow_pos (by exact_mod_cast hp k hk) _))).mp
    rw [Real.log_prod (fun k hk => pow_ne_zero _ (by exact_mod_cast (hp k hk).ne'))]; simp_rw [Real.log_pow, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hcx (Real.log_nonneg hx)]) (by positivity)
  have H := count n (1/x) (by positivity)
  simp only [one_div, inv_inv] at H
  unfold coeff; push_cast
  calc
    _ ≤ ∑ _S ∈ sets n, exp ((d:ℝ)*(x*log x+n/x)) := sum_le_sum hw
    _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right H (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring
end DistinctWeights
open Filter Asymptotics Real
open scoped Topology
namespace W842
noncomputable def x (n : ℕ) := √(2 * (n : ℝ))
private lemma xt : Tendsto x atTop atTop := by
  exact Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
private lemma exactScale (d : ℝ) (n : ℕ) :
    d * √((n:ℝ)/2) * (log (2*(n:ℝ))-2) = x n * (d*(log (x n)-1)) := by
  have h : √((n:ℝ)/2) = x n / 2 := by
    unfold x
    rw [show (n:ℝ)/2 = (2*n)/4 by ring, Real.sqrt_div (by positivity)]
    norm_num
  rw [h, show log (x n) = log (2*(n:ℝ))/2 from log_sqrt (by positivity)]
  ring
lemma squeeze (A : ℕ → ℝ) {d C : ℝ} (hd : 0 < d)
    (hl : ∀ᶠ n in atTop, x n * (d*log (x n)-C) ≤ A n)
    (hu : ∀ᶠ n in atTop, A n ≤ x n * (d*log (x n)+C)) :
    A ~[atTop] (fun n : ℕ => d * √((n:ℝ)/2) * (log (2*(n:ℝ))-2)) := by
  simp only [exactScale]
  have ht : Tendsto (fun n => d*(log (x n)-1)) atTop atTop :=
    by
      apply Tendsto.const_mul_atTop hd
      apply tendsto_atTop.2
      intro b
      filter_upwards [(Real.tendsto_log_atTop.comp xt).eventually_ge_atTop (b+1)] with n h
      change b+1 ≤ log (x n) at h
      linarith
  have hp := ht.eventually_gt_atTop 0
  have hx := xt.eventually_gt_atTop 0
  apply (isEquivalent_iff_tendsto_one ?_).2
  · have aux (k : ℝ) : Tendsto (fun n => 1 + k / (d*(log (x n)-1))) atTop (𝓝 1) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := k)).mul (tendsto_inv_atTop_zero.comp ht))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (aux (d-C)) (aux (d+C))
    all_goals filter_upwards [hl,hu,hp,hx] with n l u p q
    all_goals simp only [Pi.div_apply]
    · apply (le_div_iff₀ (mul_pos q p)).2
      calc
        _ = x n * (d * log (x n) - C) := by field_simp [hd.ne', right_ne_zero_of_mul p.ne']; ring
        _ ≤ _ := l
    · apply (div_le_iff₀ (mul_pos q p)).2
      calc
        _ ≤ _ := u
        _ = _ := by field_simp [hd.ne', right_ne_zero_of_mul p.ne']; ring
  · filter_upwards [hp,hx] with n h k using (mul_pos k h).ne'
end W842
open Filter Real Finset
namespace W842
lemma factorial_lower {m : ℕ} {z : ℝ} (hm : 1 ≤ m) (hz : 6 ≤ z) (hlo : z-3 ≤ m) (hhi : (m:ℝ) ≤ z) :
    z * (log z - 5) ≤ log (m.factorial : ℝ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1 := Stirling.le_log_factorial_stirling (n := m) (by omega)
  have h2 := log_nonneg hm'
  have h3 := log_nonneg (show (1:ℝ) ≤ 2*π by linarith [pi_gt_three])
  have hmpos : (0:ℝ) < m := by linarith
  have hh := log_le_log (by linarith : 0 < z/2) (by linarith : z/2 ≤ m)
  rw [log_div (by linarith) (by norm_num)] at hh
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have h5 := log_le_sub_one_of_pos (by linarith : 0<z)
  have h6 := mul_le_mul_of_nonneg_right hlo h2
  have h7 := mul_le_mul_of_nonneg_left (show log z - 1 ≤ log m by linarith) (show 0 ≤ z - 3 by linarith)
  nlinarith
private lemma icc_step (m : ℕ) : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
  ext k; simp only [mem_Icc, mem_insert]; omega
private lemma triSum (m : ℕ) : (∑ k ∈ Icc 1 m, k)*2 = m*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [icc_step, sum_insert (by simp)]; nlinarith
private lemma factProd (m : ℕ) : ∏ k ∈ Icc 1 m, k = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih => rw [icc_step, prod_insert (by simp), Nat.factorial_succ, ih]
lemma factorial_witness (n m d : ℕ) (h : m*(m+1)+2*m < 2*n) :
    m.factorial ^ d ≤ ∑ S ∈ ((Icc 1 n).powerset.filter (fun S => ∑ k ∈ S, k = n)), ∏ k ∈ S, k ^ d := by
  classical
  let T := Icc 1 m
  have ht : (∑ k ∈ T, k)*2 = m*(m+1) := triSum m
  let r := n - ∑ k ∈ T, k
  have hr : m < r := by dsimp [r]; omega
  have hrn : r ≤ n := Nat.sub_le ..
  have hrt : r ∉ T := by simp [T, not_le.mpr hr]
  have hs : insert r T ∈ ((Icc 1 n).powerset.filter (fun S => ∑ k ∈ S, k = n)) := by
    simp only [mem_filter, mem_powerset, insert_subset_iff, mem_Icc]
    refine ⟨⟨⟨by omega,hrn⟩, fun k hk => ?_⟩, ?_⟩
    · obtain ⟨h1,h2⟩ := mem_Icc.mp hk
      exact mem_Icc.mpr ⟨h1,by omega⟩
    · rw [sum_insert hrt]; dsimp [r]; omega
  apply le_trans _ (single_le_sum (f := fun S : Finset ℕ => ∏ k ∈ S, k ^ d) (fun _ _ => Nat.zero_le _) hs)
  rw [prod_insert hrt, prod_pow, show ∏ k ∈ T, k = m.factorial from factProd m]; exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
end W842
open Real Filter W842 DistinctWeights
lemma W842.bounds (d n : ℕ) (hz : 6 ≤ x n) :
    x n*((d:ℝ)*log (x n)-5*d) ≤ log (coeff d n : ℝ) ∧
    log (coeff d n : ℝ) ≤ x n*((d:ℝ)*log (x n)+(d+2)) := by
  let z := x n
  have he : z^2 = 2*(n:ℝ) := Real.sq_sqrt (by positivity)
  have hz' : 6 ≤ z := hz
  let m := ⌊z-2⌋₊
  have hm1 : (m:ℝ) ≤ z-2 := Nat.floor_le (by linarith)
  have hm2 : z-2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm3 : (1:ℕ) ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith)
  have hw := factorial_witness n m d (by
    have H : (m:ℝ)*(m+1)+2*m < 2*n := by nlinarith [mul_self_le_mul_self (show 0≤(m:ℝ)+2 by positivity) (show (m:ℝ)+2≤z by linarith)]
    exact_mod_cast H)
  change m.factorial^d ≤ coeff d n at hw
  have hp : (0:ℝ) < (m.factorial:ℝ)^d := by positivity
  have hw' : (m.factorial:ℝ)^d ≤ (coeff d n:ℝ) := by exact_mod_cast hw
  have hh := log_le_log hp hw'; rw [log_pow] at hh
  have H := factorial_lower hm3 hz' (by linarith) (by linarith)
  have U := upper d n z (by linarith) he.ge
  have U' := (log_le_iff_le_exp (lt_of_lt_of_le hp hw')).2 U
  have hzpos : 0<z := by linarith
  have hdiv : (n:ℝ)/z = z/2 := (div_eq_iff hzpos.ne').2 (by nlinarith)
  rw [hdiv] at U'
  change z*_ ≤ _ ∧ _ ≤ z*_
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left H (show 0≤(d:ℝ) by positivity)]
  · nlinarith [mul_nonneg (show 0≤(d:ℝ) by positivity) hzpos.le]

theorem OMA.solution : type_of% @OMA.S_oeis_a265842.main := by
  apply W842.squeeze (C := 25) _ (by norm_num)
  all_goals filter_upwards [show ∀ᶠ n : ℕ in atTop, 6 ≤ x n from (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))).eventually_ge_atTop 6] with n h
  · convert (W842.bounds 5 n h).1 using 1 <;> norm_num [coeff, DistinctWeights.sets, OMA.S_oeis_a265842.a]
  · have e := (W842.bounds 5 n h).2
    change log (coeff 5 n:ℝ) ≤ _
    exact e.trans (mul_le_mul_of_nonneg_left (by norm_num) (sqrt_nonneg _))
