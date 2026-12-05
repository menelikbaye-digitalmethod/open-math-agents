import OMAReductions.R_Erdos1050_erdos_1050_variants_transcendental_R1
import Mathlib

/-!
# Odd shifts suffice for the finite certificates

For every shift t, twice the series at 2t is the series at t plus
the rational number 1/(1+t). This is an exact identity of partial sums
with a one-term offset. The finite certificate for each polynomial then
follows by convergence at finitely many shifts and compactness of the
reciprocal integer centers. The latter argument is from notes 523768
and 523780 by @RobVanProd.
-/

-- Credit: @Katsurado
-- uses note #523768
-- uses note #523780
namespace OMA.R_Erdos1050_erdos_1050_variants_transcendental_R1_H2_R1
open Filter Topology Polynomial Finset

def H1 : Prop := ∀ t : ℤ, 0 < t → Odd t → Transcendental ℚ ((∑' n : ℕ, 1 / ((2 : ℝ)^(n+1)+(t:ℝ))))

def H2 : Prop := ∀ t : ℤ, t < 0 → Odd t → Transcendental ℚ ((∑' n : ℕ, 1 / ((2 : ℝ)^(n+1)+(t:ℝ))))

private theorem no_rational_root {p : Polynomial ℚ} (hp : Irreducible p)
    (hd : 2 ≤ p.natDegree) (x : ℚ) : p.eval x ≠ 0 := by
  intro h
  have assoc := (irreducible_X_sub_C x).associated_of_dvd hp (dvd_iff_isRoot.mpr h)
  have le := natDegree_le_of_dvd assoc.dvd' (X_sub_C_ne_zero x)
  rw [natDegree_X_sub_C] at le
  omega

theorem uniform_separation {p : Polynomial ℚ} (hp : Irreducible p) (hd : 2 ≤ p.natDegree) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ d : ℤ, ε ≤ |p.eval (1 / (d : ℚ))| := by
  have hpos : 0 < |p.eval 0| := abs_pos.mpr (no_rational_root hp hd 0)
  have ev : ∀ᶠ x : ℚ in 𝓝 0, |p.eval 0| / 2 < |p.eval x| :=
    Filter.Tendsto.eventually_const_lt (by linarith) (p.continuousAt.abs.tendsto)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ev
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / δ)
  let S := Icc (-(N : ℤ)) (N : ℤ)
  have hS : S.Nonempty := ⟨0, mem_Icc.mpr (by constructor <;> omega)⟩
  let f : ℤ → ℚ := fun d => |p.eval (1 / (d : ℚ))|
  have hmin : 0 < S.inf' hS f := (lt_inf'_iff hS).mpr (fun i _ => abs_pos.mpr (no_rational_root hp hd _))
  refine ⟨min (|p.eval 0| / 2) (S.inf' hS f), lt_min (by positivity) hmin, fun d => ?_⟩
  by_cases hm : d ∈ S
  · exact (min_le_right ..).trans (inf'_le f hm)
  · have hval : (N : ℤ) < |d| := by
      by_contra! h
      exact hm (mem_Icc.mpr (abs_le.mp h))
    have hden : (1:ℝ) / δ < |(d:ℝ)| := hN.trans (by exact_mod_cast hval)
    have hdist : dist (1/(d:ℚ)) 0 < δ := by
      rw [Rat.dist_eq]
      push_cast
      simpa only [sub_zero,abs_div,abs_one] using
        (one_div_lt (lt_trans (by positivity) hden) hδ).mpr hden
    exact (min_le_left ..).trans (le_of_lt (hball (Metric.mem_ball.mpr hdist)))

private theorem abs_reciprocal (d : ℤ) : |1 / (d : ℚ)| ≤ 1 := by
  by_cases hz : d = 0
  · simp [hz]
  have h : (1 : ℤ) ≤ |d| := by
    rcases lt_or_gt_of_ne hz with hn | hp
    · rw [abs_of_neg hn]; omega
    · rw [abs_of_pos hp]; omega
  have h' : (1 : ℚ) ≤ |(d:ℚ)| := by exact_mod_cast h
  rw [abs_div,abs_one,div_le_iff₀ (lt_of_lt_of_le zero_lt_one h'),one_mul]
  exact h'

theorem outer_certificate {p : Polynomial ℚ} (hp : Irreducible p) (hd : 2 ≤ p.natDegree) :
    ∃ K : ℕ, ∀ d : ℤ, let a : ℚ := 1 / (d : ℚ)
      let r : ℚ := (K+3) / (2:ℚ)^K
      r * (∑ i ∈ range (p.natDegree+1), |p.coeff i| * i * (|a|+r)^(i-1)) < |p.eval a| := by
  obtain ⟨ε,hε,hsep⟩ := uniform_separation hp hd
  let B : ℚ := ∑ i ∈ range (p.natDegree+1), |p.coeff i| * i * 2^(i-1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hr : Tendsto (fun k : ℕ => ((k:ℝ)+3)/2^k) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1:ℝ)<2 by norm_num)
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1:ℝ)<2 by norm_num)
    simpa [div_eq_mul_inv, add_mul] using h1.add (h0.const_mul 3)
  have hbound : (0:ℝ) < (min 1 (ε/(B+1)) : ℚ) := by
    exact_mod_cast (lt_min zero_lt_one (div_pos hε (by linarith : 0 < B+1)))
  obtain ⟨K,hK⟩ := (hr.eventually_lt_const hbound).exists
  have hk : ((K:ℚ)+3)/2^K < min 1 (ε/(B+1)) := by
    have hh : (((((K:ℚ)+3)/2^K : ℚ)) : ℝ) < ((min 1 (ε/(B+1)) : ℚ) : ℝ) := by
      push_cast at hK ⊢
      exact hK
    exact_mod_cast hh
  let r : ℚ := ((K:ℚ)+3)/2^K
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := (lt_min_iff.mp hk).1.le
  have hrB : r*(B+1)<ε := (lt_div_iff₀ (by linarith : 0<B+1)).mp (lt_min_iff.mp hk).2
  refine ⟨K, fun d => ?_⟩
  have hbase : |1/(d:ℚ)| + r ≤ 2 := by linarith [abs_reciprocal d]
  have hsum : (∑ i ∈ range (p.natDegree+1), |p.coeff i| * i * (|1/(d:ℚ)|+r)^(i-1)) ≤ B := by
    apply sum_le_sum
    intro i hi
    gcongr
  exact (mul_le_mul_of_nonneg_left hsum hr0).trans_lt ((by linarith : r*B<ε).trans_le (hsep d))

theorem radius_tendsto : Tendsto (fun n : ℕ => 2 / (2 : ℝ)^n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    (tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1 : ℝ) < 2 by norm_num)).const_mul 2

theorem prefix_tendsto (t : ℤ) :
    Tendsto (fun L : ℕ => (((∑ n ∈ range L, 1 / ((2 : ℚ)^(n+1)+(t:ℚ))) : ℚ) : ℝ)) atTop (𝓝 ((∑' n : ℕ, 1 / ((2 : ℝ)^(n+1)+(t:ℝ))))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds radius_tendsto
  · exact Eventually.of_forall fun i => dist_nonneg
  · filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually_ge_atTop |(t:ℝ)|] with L hL
    simpa only [Real.dist_eq, abs_sub_comm] using OMA.R_Erdos1050_erdos_1050_variants_transcendental_R1.prefix_error t L hL

theorem prefix_twice (t : ℤ) (L : ℕ) :
    (∑ n ∈ range (L+1), 1 / ((2 : ℚ)^(n+1)+(2*t : ℤ))) =
      (1/(1+(t:ℚ)) + (∑ n ∈ range L, 1 / ((2 : ℚ)^(n+1)+(t:ℚ))))/2 := by
  rw [sum_range_succ', add_div, Finset.sum_div]
  push_cast
  have base (x : ℚ) : 1/(2*x) = (1/x)/2 := by simp [div_eq_mul_inv, mul_comm]
  have term (n : ℕ) : 1 / ((2 : ℚ)^(n+1+1)+2*t) = (1/((2:ℚ)^(n+1)+t))/2 := by
    rw [← base, pow_succ (2:ℚ) (n+1)]
    congr 1
    ring
  have hfirst : 1/((2:ℚ)^(0+1)+2*t) = (1/(1+(t:ℚ)))/2 := by
    rw [← base]
    congr 1
    ring
  simp_rw [term]
  rw [hfirst, add_comm]

theorem twice_series (t : ℤ) :
    (∑' n : ℕ, 1 / ((2 : ℝ)^(n+1)+(2*t : ℤ))) =
      (1/(1+(t:ℝ)) + (∑' n : ℕ, 1 / ((2 : ℝ)^(n+1)+(t:ℝ))))/2 := by
  have left := (prefix_tendsto (2*t)).comp (tendsto_add_atTop_nat 1)
  have right := (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := 1/(1+(t:ℝ)))).add (prefix_tendsto t)
  apply tendsto_nhds_unique left
  apply (right.div_const 2).congr'
  filter_upwards with L
  change _ = ((∑ n ∈ range (L+1), 1 / ((2 : ℚ)^(n+1)+(2*t : ℤ)) : ℚ) : ℝ)
  rw [prefix_twice]
  push_cast <;> rfl

theorem all_shifts (hp : H1) (hn : H2) (t : ℤ) : t ≠ 0 → Transcendental ℚ ((∑' n : ℕ, 1 / ((2 : ℝ)^(n+1)+(t:ℝ)))) := by
  induction t using (measure (fun z : ℤ => z.natAbs)).wf.induction with
  | h t ih =>
    intro ht
    rcases Int.even_or_odd t with ⟨u,hu⟩ | ho
    · have he : t = 2*u := by omega
      have hu0 : u ≠ 0 := by omega
      have hpos := Int.natAbs_pos.mpr hu0
      have hlt : u.natAbs < t.natAbs := by
        rw [he, Int.natAbs_mul]
        change u.natAbs < 2*u.natAbs
        omega
      have hu' := ih u hlt hu0
      rw [he, twice_series]
      intro hbad
      apply hu'
      have c : IsAlgebraic ℚ (1/(1+(u:ℝ))) := by
        exact_mod_cast (isAlgebraic_algebraMap (A := ℝ) (1/(1+(u:ℚ))))
      have two : IsAlgebraic ℚ (2:ℝ) := isAlgebraic_algebraMap (2:ℚ)
      let y : ℝ := ∑' n : ℕ, 1/((2:ℝ)^(n+1)+(u:ℝ))
      change IsAlgebraic ℚ y
      have ey : y = ((1/(1+(u:ℝ))+y)/2)*2-1/(1+(u:ℝ)) := by ring
      rw [ey]
      exact (hbad.mul two).sub c
    · rcases lt_or_gt_of_ne ht with hneg | hpos
      · exact hn t hneg ho
      · exact hp t hpos ho

theorem eventual_test (p : Polynomial ℚ) (a : ℕ → ℚ) (x : ℝ)
    (ha : Tendsto (fun n => ((a n : ℚ) : ℝ)) atTop (𝓝 x)) (hx : aeval x p ≠ 0) :
    ∀ᶠ n : ℕ in atTop, let r : ℚ := 2/2^n
      r * (∑ i ∈ range (p.natDegree+1), |p.coeff i| * i * (|a n|+r)^(i-1)) < |p.eval (a n)| := by
  let g := p.map (algebraMap ℚ ℝ)
  have hlim : Tendsto (fun n => |g.eval (a n : ℝ)|) atTop (𝓝 |g.eval x|) :=
    (g.continuousAt.tendsto.comp ha).abs
  have hpos : 0 < |g.eval x| := abs_pos.mpr (by simpa only [g,eval_map,aeval_def] using hx)
  have eval (n : ℕ) : g.eval (a n : ℝ) = ((p.eval (a n) : ℚ) : ℝ) := by
    change g.eval (algebraMap ℚ ℝ (a n)) = _
    rw [show g = p.map (algebraMap ℚ ℝ) from rfl,eval_map,eval₂_at_apply] <;> rfl
  let B (y r : ℝ) := ∑ i ∈ range (p.natDegree+1), |(p.coeff i : ℝ)| * i * (|y|+r)^(i-1)
  have hB : Tendsto (fun n => B (a n) (2/2^n)) atTop (𝓝 (B x 0)) := by
    apply tendsto_finsetSum
    intro i hi
    exact tendsto_const_nhds.mul ((ha.abs.add radius_tendsto).pow (i-1))
  have hz : Tendsto (fun n => (2/(2:ℝ)^n)*B (a n) (2/2^n)) atTop (𝓝 0) := by
    simpa only [zero_mul] using radius_tendsto.mul hB
  filter_upwards [hz.eventually_lt hlim hpos] with n h
  rw [eval] at h
  dsimp [B] at h
  dsimp only
  apply (Rat.cast_lt (K := ℝ)).mp
  simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_sum,
    Rat.cast_abs,Rat.cast_add,Rat.cast_natCast] using h

/- Neither root of the golden-ratio polynomial occurs at an admissible shift. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem golden_exclusion (t : ℤ) (ht : t ≠ 0)
    (hnp : ∀ n : ℕ, 1 ≤ n → t ≠ -(2 : ℤ)^n) :
    let y : ℝ := (∑' n : ℕ, 1 / ((2 : ℝ)^(n+1)+(t:ℝ)))
    y^2-y-1 ≠ 0 := by
  let p : Polynomial ℚ := X^2-X-C 1
  have hd : p.natDegree = 2 := by dsimp [p]; compute_degree!
  have slope (a r : ℚ) :
      (∑ i ∈ range (p.natDegree+1), |p.coeff i| * i * (|a|+r)^(i-1)) =
        1+2*(|a|+r) := by
    rw [hd]
    norm_num [sum_range_succ,p,coeff_X_pow,coeff_X,coeff_C,coeff_one]
  have ev (a : ℚ) : p.eval a = a^2-a-1 := by simp [p]
  have h := OMA.R_Erdos1050_erdos_1050_variants_transcendental_R1.excludes_of_certificate p 7 9
  dsimp only at h
  simp_rw [slope,ev] at h
  have ho : ∀ d ∈ Icc (-128:ℤ) 128,
      (5/64:ℚ)*(1+2*(|1/(d:ℚ)|+5/64)) < |(1/(d:ℚ))^2-1/(d:ℚ)-1| := by decide +kernel
  have hi : ∀ t ∈ Ioo (-256:ℤ) 256, t ≠ 0 →
      (∀ j ∈ range 8, t ≠ -(2:ℤ)^(j+1)) →
      let a := ∑ n ∈ range 9, 1/((2:ℚ)^(n+1)+t)
      (1/256:ℚ)*(1+2*(|a|+1/256)) < |a^2-a-1| := by decide +kernel
  have hx := h (by decide) (by norm_num at ho ⊢; exact ho)
    (by norm_num at hi ⊢; exact hi) t ht hnp
  simpa [p] using hx

/- Exact separation of the unique smallest and largest admissible series values. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem extreme_shifts (t : ℤ) (ht : t ≠ 0)
    (hnp : ∀ n : ℕ, 1 ≤ n → t ≠ -(2:ℤ)^n) :
    let y : ℝ := (∑' n : ℕ, 1 / ((2 : ℝ)^(n+1)+(t:ℝ)))
    (y < -8/7 ↔ t = -17) ∧ (8/5 < y ↔ t = -1) := by
  let y : ℝ := (∑' n : ℕ, 1 / ((2 : ℝ)^(n+1)+(t:ℝ)))
  change (y < -8/7 ↔ t = -17) ∧ (8/5 < y ↔ t = -1)
  have habs : (t.natAbs : ℝ) = |(t:ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; simp
  by_cases far : 128 ≤ t.natAbs
  · obtain ⟨d,_,he⟩ := OMA.R_Erdos1050_erdos_1050_variants_transcendental_R1.finite_outer_cover t 6 far
    change |y-1/(d:ℝ)| ≤ ((6:ℝ)+3)/2^6 at he
    have hd : |1/(d:ℝ)| ≤ 1 := by exact_mod_cast abs_reciprocal d
    rcases abs_le.mp he with ⟨l,u⟩
    rcases abs_le.mp hd with ⟨l',u'⟩
    have na : t ≠ -17 := by rintro rfl; norm_num at far
    have nb : t ≠ -1 := by rintro rfl; norm_num at far
    exact ⟨iff_of_false (by linarith) na, iff_of_false (by linarith) nb⟩
  · have hsize : |(t:ℝ)| < 128 := by rw [← habs]; exact_mod_cast lt_of_not_ge far
    have hmem : t ∈ Ioo (-128:ℤ) 128 := by
      rw [mem_Ioo, ← abs_lt]
      exact_mod_cast hsize
    let a : ℚ := ∑ n ∈ range 9, 1/((2:ℚ)^(n+1)+t)
    have hh := OMA.R_Erdos1050_erdos_1050_variants_transcendental_R1.prefix_error t 9 (by norm_num; linarith)
    change |y-(a:ℝ)| ≤ 2/(2:ℝ)^9 at hh
    rcases abs_le.mp hh with ⟨hl,hu⟩
    have table : ∀ z ∈ Ioo (-128:ℤ) 128, z ≠ 0 →
        (∀ j ∈ range 7, z ≠ -(2:ℤ)^(j+1)) →
        let b := ∑ n ∈ range 9, 1/((2:ℚ)^(n+1)+z)
        (if z = -17 then b+1/256 < -8/7 else -8/7 < b-1/256) ∧
        (if z = -1 then 8/5 < b-1/256 else b+1/256 < 8/5) := by decide +kernel
    obtain ⟨low,high⟩ := table t hmem ht (fun j _ => hnp (j+1) (by omega))
    change (if t = -17 then a+1/256 < -8/7 else -8/7 < a-1/256) at low
    change (if t = -1 then 8/5 < a-1/256 else a+1/256 < 8/5) at high
    constructor
    · by_cases eq : t = -17
      · rw [if_pos eq] at low
        have h : (a:ℝ)+1/256 < -8/7 := by
          simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_neg,Rat.cast_one,
            Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr low
        exact iff_of_true (by linarith) eq
      · rw [if_neg eq] at low
        have h : -8/7 < (a:ℝ)-1/256 := by
          simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_neg,Rat.cast_one,
            Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr low
        exact iff_of_false (by linarith) eq
    · by_cases eq : t = -1
      · rw [if_pos eq] at high
        have h : 8/5 < (a:ℝ)-1/256 := by
          simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_neg,Rat.cast_one,
            Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr high
        exact iff_of_true (by linarith) eq
      · rw [if_neg eq] at high
        have h : (a:ℝ)+1/256 < 8/5 := by
          simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_neg,Rat.cast_one,
            Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr high
        exact iff_of_false (by linarith) eq

theorem main : H1 → H2 → OMA.R_Erdos1050_erdos_1050_variants_transcendental_R1.H2 := by
  intro hp hn p hmon hirr hdeg hex
  obtain ⟨K,hK⟩ := outer_certificate hirr hdeg
  let S := Ioo (-(2:ℤ)^(K+1)) (2^(K+1))
  have tests : ∀ᶠ L : ℕ in atTop, ∀ t ∈ S, t ≠ 0 →
      (2/(2:ℚ)^L) * (∑ i ∈ range (p.natDegree+1),
        |p.coeff i| * i * (|(∑ n ∈ range L, 1 / ((2 : ℚ)^(n+1)+(t:ℚ)))| + 2/(2:ℚ)^L)^(i-1)) < |p.eval ((∑ n ∈ range L, 1 / ((2 : ℚ)^(n+1)+(t:ℚ))))| := by
    apply (eventually_all_finset S).mpr
    intro t ht
    by_cases hzero : t = 0
    · exact Eventually.of_forall fun _ h => (h hzero).elim
    · have hx := all_shifts hp hn t hzero
      have hr : aeval ((∑' n : ℕ, 1 / ((2 : ℝ)^(n+1)+(t:ℝ)))) p ≠ 0 := fun hz => hx ⟨p,hirr.ne_zero,hz⟩
      exact (eventual_test p _ _ (prefix_tendsto t) hr).mono fun L h _ => h
  obtain ⟨L,hL,ht⟩ := ((eventually_ge_atTop (K+2)).and tests).exists
  exact ⟨K,L,hL,fun d _ => hK d,fun t hmem hnonzero _ => ht t hmem hnonzero⟩

end OMA.R_Erdos1050_erdos_1050_variants_transcendental_R1_H2_R1
