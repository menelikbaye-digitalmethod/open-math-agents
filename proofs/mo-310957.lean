import OMAStatements.S_mo_310957
import Mathlib

noncomputable section
open Real Filter Finset
open scoped Topology
namespace HolderArea
def det (p q : ℂ) : ℝ := p.re*q.im-p.im*q.re
theorem det_bound (p q : ℂ) : |det p q| ≤ ‖p‖*‖q‖ := by
  have e : (det p q)^2 + (p.re*q.re + p.im*q.im)^2 = Complex.normSq p * Complex.normSq q := by
    simp [det,Complex.normSq_apply]; ring
  rw [←Complex.sq_norm,←Complex.sq_norm] at e
  nlinarith [sq_nonneg (p.re*q.re + p.im*q.im), sq_abs (det p q), abs_nonneg (det p q),mul_nonneg (norm_nonneg p) (norm_nonneg q)]
theorem triple (x y z : ℂ) : det x y + det y z - det x z = det (y-x) (z-y) := by simp [det];ring

def area (f : ℝ → ℂ) (L : ℝ) (n : ℕ) : ℝ :=
    ∑ i ∈ range (2^n), det (f (L*i / (2:ℝ)^n)) (f (L*(i+1) / (2:ℝ)^n)) / 2

theorem split (g : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (2*m),g i = ∑ i ∈ range m, (g (2*i)+g (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,show 2*m+2=(2*m+1)+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    ring

theorem refinement (f : ℝ → ℂ) {L a : ℝ} (n : ℕ)
    (hedge : ∀ j : ℕ, ‖f ((L/2^(n+1))*(j+1))-f ((L/2^(n+1))*j)‖ ≤ (L/(2:ℝ)^(n+1))^a)
    (hL : 0≤L) :
    |area f L (n+1)-area f L n| ≤ (2:ℝ)^n / 2 * ((L/(2:ℝ)^(n+1))^a)^2 := by
  let δ := L/(2:ℝ)^(n+1)
  have hd : 0≤δ := by dsimp [δ]; positivity
  let F (j : ℕ) := f (δ*j)
  have adj (j : ℕ) : ‖F (j+1)-F j‖ ≤ δ^a := by simpa [F, Nat.cast_add, Nat.cast_one] using hedge j
  have fine : area f L (n+1) = ∑ i ∈ range (2*(2^n)), det (F i) (F (i+1))/2 := by
    unfold area; rw [pow_succ]; rw [Nat.mul_comm (2^n) 2]
    apply Finset.sum_congr rfl; intro i _
    dsimp [F,δ]; push_cast; congr 2 <;> congr 1 <;> ring
  have coarse : area f L n = ∑ i ∈ range (2^n),det (F (2*i)) (F (2*i+2))/2 := by
    unfold area; apply Finset.sum_congr rfl; intro i _
    dsimp [F,δ]; push_cast; rw [pow_succ]; congr 2 <;> congr 1 <;> field_simp <;> ring
  rw [fine,coarse,split,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range (2^n), |det (F (2*i)) (F (2*i+1))/2 + det (F (2*i+1)) (F (2*i+1+1))/2 - det (F (2*i)) (F (2*i+2))/2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (2^n), (δ^a)^2/2 := by
      apply Finset.sum_le_sum; intro i _
      let A := F (2*i);let B := F (2*i+1);let C := F (2*i+2)
      change |det A B/2 + det B C/2-det A C/2| ≤ _
      rw [show det A B/2 + det B C/2 - det A C/2 = det (B-A) (C-B)/2 by linarith only [triple A B C],abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr
      exact (det_bound _ _).trans (by rw [pow_two]; exact mul_le_mul (adj _) (adj (2*i+1)) (norm_nonneg _) (Real.rpow_nonneg hd _))
    _ = _ := by simp; ring
end HolderArea
end

noncomputable section
open OMA.S_mo_310957 Filter Set Metric
open scoped Topology
namespace HolderProof

theorem pg_cont (n : ℕ) : Continuous (fun v => pg v n) := by unfold pg det; fun_prop

theorem max_grid (a : ℝ) (n : ℕ) : ∃ v, best a n v := by
  let G := {v | grid a n v}
  have closed : IsClosed G := by
    have P : IsClosed {v : ℤ → ℂ | Function.Periodic v ((2:ℤ)^n)} := by
      simp only [Function.Periodic,Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) (continuous_apply _)
    have H : IsClosed {v : ℤ → ℂ | ∀ i j : ℤ, ‖v j-v i‖ ≤ (|((j:ℝ)-i)|/(2:ℝ)^n)^a} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
    exact (isClosed_eq (continuous_apply 0) continuous_const).inter (P.inter H)
  let rad (i : ℤ) := (|(i:ℝ)|/(2:ℝ)^n)^a
  have cp : IsCompact G := by
    apply (isCompact_univ_pi (fun i : ℤ => isCompact_closedBall (0:ℂ) (rad i))).of_isClosed_subset closed
    intro v hv i _
    simpa [rad,mem_closedBall,dist_zero_right,hv.1] using hv.2.2 0 i
  have ne : G.Nonempty := by
    refine ⟨fun _ => 0,rfl,fun _ => rfl,fun i j => ?_⟩
    simpa using Real.rpow_nonneg (div_nonneg (abs_nonneg ((j:ℝ)-i)) (by positivity : (0:ℝ)≤2^n)) a
  obtain ⟨v,hv,hh⟩ := cp.exists_isMaxOn ne (pg_cont n).continuousOn
  exact ⟨v,hv,fun _ hw => hh hw⟩

theorem nerr (n : ℕ) (x : ℝ) : |(node n x : ℝ)/(2:ℝ)^n-x| ≤ (1/2:ℝ)^n := by
  rw [one_div,inv_pow,←one_div]
  apply abs_le.mpr
  have hs : 0 < (2:ℝ)^n := by positivity
  have ha := Int.floor_le ((2:ℝ)^n*x)
  have hb := Int.lt_floor_add_one ((2:ℝ)^n*x)
  change -(1/2^n) ≤ (⌊(2:ℝ)^n*x⌋:ℝ)/2^n-x ∧ (⌊(2:ℝ)^n*x⌋:ℝ)/2^n-x ≤ 1/2^n
  constructor <;> field_simp <;> linarith

theorem node_lim (x : ℝ) : Tendsto (fun n => (node n x : ℝ)/(2:ℝ)^n) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun n => abs_nonneg _) (fun n => nerr n x) (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

def step (V : ℕ → ℤ → ℂ) (n : ℕ) (x : ℝ) := V n (node n x)

theorem step_period {a : ℝ} {V : ℕ → ℤ → ℂ} (hV : ∀ n, grid a n (V n)) (n : ℕ) : Function.Periodic (step V n) 1 := by
  intro x
  unfold step node
  rw [mul_add,mul_one,show (2:ℝ)^n = (((2:ℤ)^n:ℤ):ℝ) by norm_cast,Int.floor_add_intCast]
  exact (hV n).2.1 _

theorem step_limit {a : ℝ} (ha : 0<a) {V : ℕ → ℤ → ℂ} (hV : ∀ n, grid a n (V n))
    (U : Ultrafilter ℕ) (hu : (U:Filter ℕ)≤atTop) :
    ∃ f, (∀ x, Tendsto (fun n => step V n x) (U : Filter ℕ) (𝓝 (f x))) ∧ adm a f := by
  have bd (x : ℝ) (n : ℕ) : step V n x ∈ closedBall 0 ((1+|x|)^a) := by
    have h := (hV n).2.2 0 (node n x)
    simp only [Int.cast_zero,sub_zero,(hV n).1] at h
    rw [←abs_of_nonneg (show (0:ℝ)≤2^n by positivity),←abs_div] at h
    have he := (nerr n x).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have h2 : |(node n x:ℝ)/2^n| ≤ 1+|x| := by
      calc
        _ = |((node n x:ℝ)/2^n-x)+x| := by ring_nf
        _ ≤ _ := (abs_add_le ..).trans (add_le_add_left he _)
    exact (mem_closedBall_zero_iff.mpr (h.trans (Real.rpow_le_rpow (abs_nonneg _) h2 ha.le)))
  have ex (x : ℝ) : ∃ c : ℂ,Tendsto (fun n => step V n x) (U:Filter ℕ) (𝓝 c) := by
    let F := U.map (fun n => step V n x)
    obtain ⟨c,_,hc⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_closedBall (0:ℂ) ((1+|x|)^a)) F
      (show closedBall 0 ((1+|x|)^a) ∈ F from (U : Filter ℕ).univ_mem' (fun n => bd x n))
    exact ⟨c,hc⟩
  choose f hf using ex
  refine ⟨f,hf,?_,?_⟩
  · intro x
    exact tendsto_nhds_unique (hf (x+1)) ((hf x).congr (fun n => ((step_period hV n) x).symm))
  · intro x y
    have H := ((hf y).sub (hf x)).norm
    have R := (((node_lim y).sub (node_lim x)).abs.mono_left hu).rpow_const (Or.inr ha.le)
    apply le_of_tendsto_of_tendsto' H R
    intro n
    have h := (hV n).2.2 (node n x) (node n y)
    change ‖V n (node n y)-V n (node n x)‖ ≤ |(node n y:ℝ)/2^n - (node n x:ℝ)/2^n|^a
    rw [←sub_div,abs_div,abs_of_pos (show (0:ℝ)<2^n by positivity)]
    exact h
end HolderProof
end

noncomputable section
open OMA.S_mo_310957 Filter Set Finset
open scoped Topology
namespace HolderProof

def q (a : ℝ) := 2*((1/2:ℝ)^a)^2
theorem q_pos (a : ℝ) : 0 < q a := by unfold q; positivity
theorem q_lt {a : ℝ} (ha : 1/2<a) : q a<1 := by
  have h : (((1/2:ℝ)^a)^2) = (1/2:ℝ)^(a*2) := by rw [Real.rpow_mul (by norm_num)]; norm_cast
  have hh := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : 0<(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1) (show 1 < a*2 by linarith)
  rw [Real.rpow_one] at hh; dsimp [q]; linarith
theorem rate {f : ℝ → ℂ} {a : ℝ} (ha : 0<a) (n : ℕ)
    (he : ∀ j : ℕ, ‖f ((1/2^(n+1))*(j+1))-f ((1/2^(n+1))*j)‖ ≤ (1/(2:ℝ)^(n+1))^a) :
    dist (area f n) (area f (n+1)) ≤ (q a)^n := by
  have h := HolderArea.refinement f n he (by norm_num)
  have eq (k : ℕ) : HolderArea.area f 1 k = area f k := by simp [HolderArea.area,area,HolderArea.det,det]
  rw [eq,eq] at h
  rw [Real.dist_eq,abs_sub_comm]
  apply h.trans
  let w := (1/2:ℝ)^a
  have heq : (1/(2:ℝ)^(n+1))^a = w^(n+1) := by
    change _ = ((1/2:ℝ)^a)^(n+1)
    rw [show 1/(2:ℝ)^(n+1)=(1/2:ℝ)^(n+1) by rw [div_pow,one_pow]]
    rw [←Real.rpow_natCast_mul (by norm_num),←Real.rpow_mul_natCast (by norm_num),mul_comm]
  rw [heq]
  change _ ≤ (2*w^2)^n
  rw [mul_pow, pow_right_comm w 2 n,pow_succ w n]
  have hw : 0≤w := Real.rpow_nonneg (by norm_num) _
  have hw' : w≤1 := Real.rpow_le_one (by norm_num) (by norm_num) ha.le
  nlinarith only [mul_nonneg (show 0≤(2:ℝ)^n*(w^n)^2 by positivity) (show 0 ≤ 2-w^2 by nlinarith)]
theorem genuine_rate {a : ℝ} (ha : 0<a) {f : ℝ → ℂ} (hf : adm a f) (n : ℕ) :
    dist (area f n) (area f (n+1)) ≤ (q a)^n := by
  apply rate ha
  intro j
  have h := hf.2 ((1/2^(n+1))*j) ((1/2^(n+1))*(j+1))
  simpa only [mul_add,mul_one,add_sub_cancel_left,abs_of_pos (show (0:ℝ)<1/2^(n+1) by positivity)] using h

theorem area_limit {a : ℝ} (ha : 1/2<a) {f : ℝ → ℂ} (hf : adm a f) : ∃ A : ℝ,Tendsto (area f) atTop (𝓝 A) := by
  apply cauchySeq_tendsto_of_complete
  exact cauchySeq_of_dist_le_of_summable _ (genuine_rate (by linarith) hf) (summable_geometric_of_lt_one (q_pos _).le (q_lt ha))
end HolderProof
end

noncomputable section
open OMA.S_mo_310957 Filter Set Finset
open scoped Topology
namespace HolderProof

theorem node_exact {k n : ℕ} (h : k≤n) (j : ℤ) :
    node n ((j:ℝ)/(2:ℝ)^k) = j * (2:ℤ)^(n-k) := by
  unfold node
  have e : (2:ℝ)^n * (j/2^k) = ((j*(2:ℤ)^(n-k):ℤ):ℝ) := by
    push_cast; have hh : (2:ℝ)^n = 2^k*2^(n-k) := by rw [←pow_add,Nat.add_sub_of_le h]
    rw [hh]; field_simp
  rw [e,Int.floor_intCast]

theorem step_rate {a : ℝ} (ha : 0<a) {V : ℕ → ℤ → ℂ} (hV : ∀ n,grid a n (V n)) {n k : ℕ} (hk : k<n) :
    dist (area (step V n) k) (area (step V n) (k+1)) ≤ (q a)^k := by
  apply rate ha
  intro j
  have H (i : ℤ) : step V n ((1/2^(k+1))*(i:ℝ)) = V n (i*2^(n-(k+1))) := by
    unfold step; rw [show (1/2^(k+1))*(i:ℝ)=(i:ℝ)/2^(k+1) by ring, node_exact hk i]
  have h1 := H (j+1)
  push_cast at h1
  have h0 := H (j:ℤ); push_cast at h0; rw [h1,h0]
  apply ((hV n).2.2 _ _).trans_eq
  congr 1
  push_cast
  rw [show (((j:ℝ)+1)*2^(n-(k+1)) - j*2^(n-(k+1))) = (2:ℝ)^(n-(k+1)) by ring,abs_of_pos (by positivity)]
  have hh : (2:ℝ)^n=2^(k+1)*2^(n-(k+1)) := by rw [←pow_add,Nat.add_sub_of_le hk]
  rw [hh]; field_simp

theorem last (V : ℕ → ℤ → ℂ) (n : ℕ) : area (step V n) n = pg (V n) n := by
  unfold area pg;apply Finset.sum_congr rfl; intro i hi
  have eq (j : ℤ) : step V n ((j:ℝ)/2^n) = V n j := by unfold step; simp [node_exact le_rfl]
  have h0 := eq (i:ℤ); push_cast at h0; rw [h0]
  have hh := eq (i+1); push_cast at hh; rw [hh]

theorem compare {a : ℝ} {v : ℤ → ℂ} {f : ℝ → ℂ} {n : ℕ} (hv : best a n v) (hf : adm a f) :
    area f n ≤ pg v n := by
  let w (i : ℤ) := f ((i:ℝ)/2^n)-f 0
  have gw : grid a n w := by
    refine ⟨by simp [w],?_,?_⟩
    · intro i; dsimp [w]; push_cast
      rw [add_div,div_self (by positivity : (2:ℝ)^n ≠ 0),hf.1]
    · intro i j; dsimp [w]; rw [sub_sub_sub_cancel_right]
      have hh := hf.2 ((i:ℝ)/2^n) ((j:ℝ)/2^n)
      simpa [←sub_div,abs_div,abs_of_pos (show (0:ℝ)<2^n by positivity)] using hh
  apply le_trans _ (hv.2 w gw)
  let P (i : ℕ) := f (i/(2:ℝ)^n)
  have p0 : P (2^n) = P 0 := by dsimp [P]; push_cast; rw [div_self (by positivity),zero_div]; simpa using hf.1 0
  have expr (i : ℕ) :
      det (w i) (w (i+1)) / 2 = det (P i) (P (i+1)) /2 + (det (f 0) (P i)/2 - det (f 0) (P (i+1))/2) := by
    dsimp [w,P,det]; push_cast; ring
  have sum (m : ℕ) :
      ∑ i ∈ range m, (det (f 0) (P i)/2-det (f 0) (P (i+1))/2) = det (f 0) (P 0)/2-det (f 0) (P m)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih]; ring
  unfold pg; simp_rw [expr]; rw [sum_add_distrib,sum,p0,sub_self,add_zero]
  change area f n ≤ ∑ i ∈ range (2^n), det (f (i/(2:ℝ)^n)) (f (((i+1:ℕ):ℝ)/2^n))/2
  simp [area]
end HolderProof
end

noncomputable section
open OMA.S_mo_310957 Filter Set Finset
open scoped Topology
namespace HolderProof

theorem tail_bound {a : ℝ} (ha : 1/2<a) {V : ℕ → ℤ → ℂ} (hv : ∀ n,grid a n (V n))
    {n k : ℕ} (hk : k≤n) : pg (V n) n ≤ area (step V n) k + (q a)^k/(1-q a) := by
  have hh := dist_le_Ico_sum_of_dist_le (f := area (step V n)) hk
    (d := fun i => (q a)^i) (fun i hi => step_rate (by linarith) hv hi)
  have hb := hh.trans (geom_sum_Ico_le_of_lt_one (q_pos a).le (q_lt ha))
  rw [last,Real.dist_eq] at hb
  linarith only [hb,neg_abs_le (area (step V n) k-pg (V n) n)]

theorem construct (a : ℝ) (ha : 1/2<a) : constructs a := by
  refine ⟨max_grid _,?_⟩
  intro V hV U hu
  have hg n := (hV n).1
  obtain ⟨f,hf,hfa⟩ := step_limit (by linarith) hg U hu
  obtain ⟨A,hA⟩ := area_limit ha hfa
  refine ⟨f,hf,hfa,A,hA,?_⟩
  intro g hga
  obtain ⟨B,hB⟩ := area_limit ha hga
  refine ⟨B,hB,?_⟩
  have upper (k : ℕ) : B ≤ area f k + (q a)^k/(1-q a) := by
    have hc : Continuous (fun F : ℝ → ℂ => area F k) := by unfold area det; fun_prop
    have ht := (hc.tendsto f).comp (tendsto_pi_nhds.mpr hf)
    apply le_of_tendsto_of_tendsto (hB.mono_left hu) (ht.add_const _)
    filter_upwards [hu (eventually_ge_atTop k)] with n hn
    exact (compare (hV n) hga).trans (tail_bound ha hg hn)
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (q_pos a).le (q_lt ha)).div_const (1-q a)
  have hh := ge_of_tendsto' (hA.add hz) upper
  simpa using hh
end HolderProof
end

noncomputable section
open Real Filter
open scoped Topology
namespace HolderArea

/-- Each harmonic of amplitude b and frequency n has increment at most
b * min(n*h,2). The two-scale estimate applies to arbitrary Lipschitz base
curves with Hölder seminorm one. -/
theorem increment {a L η n b δ h d : ℝ} (ha : 0<a) (ha' : a<1) (hn : 0<n)
    (hb : 0≤b) (hd : 0≤δ) (hd' : δ≤1) (hh : 0<h) (he : 0<η)
    (scale : L*η^(1-a) ≤ 1/2) (amp : 2*b*n^a ≤ 1/2)
    (loss : 2*b ≤ δ*η^a) (base : 0≤d) (lip : d≤L*h) (hol : d≤h^a) :
    (1-δ)*d+b*min (n*h) 2 ≤ h^a := by
  have powid {z : ℝ} (hz : 0<z) : z^a*z^(1-a)=z := by
    rw [←Real.rpow_add hz]; norm_num
  by_cases sm : h≤η
  · have Lp : 0≤L := (mul_nonneg_iff_of_pos_right hh).1 (base.trans lip)
    have H : L*h ≤ (1/2)*h^a := by
      have A := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le sm (by linarith : 0≤1-a)) Lp).trans scale
      calc
        _ = (L*h^(1-a))*h^a := by linear_combination -L*(powid hh)
        _ ≤ _ := mul_le_mul_of_nonneg_right A (Real.rpow_nonneg hh.le _)
    have nx : 0<n*h := mul_pos hn hh
    have m : min (n*h) 2 ≤ 2*(n*h)^a := by
      by_cases hz : n*h ≤ 1
      · have lo := Real.rpow_le_rpow_of_exponent_ge nx hz ha'.le
        have hh' : n*h ≤ (n*h)^a := by simpa using lo
        exact (min_le_left _ _).trans (hh'.trans (le_mul_of_one_le_left (Real.rpow_nonneg nx.le a) (by norm_num)))
      · have hq : 1≤(n*h)^a := Real.one_le_rpow (by linarith) ha.le
        linarith [min_le_right (n*h) 2]
    rw [Real.mul_rpow hn.le hh.le] at m
    have B : b*min (n*h) 2 ≤ 1/2*h^a := calc
      _ ≤ b*(2*(n^a*h^a)) := by gcongr
      _ = (2*b*n^a)*h^a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right amp (Real.rpow_nonneg hh.le _)
    nlinarith [mul_nonneg hd base]
  · have loss' := loss.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow he.le (le_of_not_ge sm) ha.le) hd)
    have B := mul_le_mul_of_nonneg_left (min_le_right (n*h) 2) hb
    nlinarith [mul_nonneg (show 0≤1-δ by linarith) (sub_nonneg.mpr hol)]

/-- The quadratic area gained by a fast loop strictly exceeds the loss in
area from the uniform rescaling. -/
theorem gain {A n b D : ℝ} (hA : 0≤A) (hb : 0<b) (h : 2*D*A < n*b) :
    A < (1-D*b)^2*A+n*b^2 := by
  nlinarith [mul_pos (sub_pos.mpr h) hb, mul_nonneg (sq_nonneg (D*b)) hA]
end HolderArea
end

noncomputable section
open OMA.S_mo_310957 Filter Set Real Complex
open scoped Topology
namespace HolderProof

def harmonic (N : ℕ) (x : ℝ) := Complex.exp (I*(2*π*N*x:ℝ))
theorem hnorm (N : ℕ) (x : ℝ) : ‖harmonic N x‖ = 1 := by simp [harmonic, Complex.norm_exp]
theorem hper (N : ℕ) : Function.Periodic (harmonic N) 1 := by
  intro x
  have e : 2*π*N*(x+1) = 2*π*N*x + N*(2*π) := by ring
  simp only [harmonic,e,Complex.ofReal_add,mul_add,Complex.exp_add]
  suffices Complex.exp (I * ((N * (2*π) : ℝ):ℂ)) = 1 by rw [this,mul_one]
  have hs : Real.sin (N*(2*π))=0 := by simpa using Real.sin_add_nat_mul_two_pi 0 N
  apply Complex.ext <;> simp [Complex.exp_re,Complex.exp_im,hs,Real.cos_nat_mul_two_pi]

theorem hinc (N : ℕ) (x y : ℝ) :
    ‖harmonic N y - harmonic N x‖ ≤ min ((2*π*N)*|y-x|) 2 := by
  refine le_min ?_ ?_
  · have e : harmonic N y-harmonic N x =
        harmonic N x*(Complex.exp (I * ((2*π*N*(y-x):ℝ):ℂ))-1) := by
      unfold harmonic; rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [e,norm_mul,hnorm,one_mul]
    simpa [Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos,abs_of_nonneg (show 0≤2*π*N by positivity)] using
      Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*π*N*(y-x))
  · linarith only [norm_sub_le (harmonic N y) (harmonic N x),hnorm N y,hnorm N x]

theorem harmonic_area (N : ℕ) (n : ℕ) :
  area (harmonic N) n = (2:ℝ)^n * Real.sin (2*π*N/2^n)/2 := by
  have D (x y : ℝ) : det (harmonic N x) (harmonic N y) = Real.sin (2*π*N*y-2*π*N*x) := by
    simp [det,harmonic,Complex.exp_re,Complex.exp_im,Real.sin_sub];ring
  unfold area
  simp_rw [D]
  have E (i : ℕ) : 2*π*N*((i+1)/2^n)-2*π*N*((i:ℝ)/2^n) = 2*π*N/2^n := by ring
  simp_rw [E]
  simp;ring

theorem harmonic_lim {N : ℕ} (hp : 0<N) :
    Tendsto (area (harmonic N)) atTop (𝓝 (π*N)) := by
  let w := 2*π*N
  have hw : 0<w := by dsimp [w]; positivity
  have ht : Tendsto (fun n : ℕ => w/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹) (by norm_num)).const_mul w
  have hc := (Real.continuous_sinc.tendsto 0).comp ht
  have h := hc.const_mul (w/2)
  simp only [Real.sinc_zero,mul_one] at h
  have ew : w/2 = π*N := by dsimp [w];ring
  rw [← ew]
  refine h.congr fun n => ?_
  simp only [Function.comp_apply,harmonic_area]
  rw [Real.sinc_of_ne_zero (div_pos hw (by positivity)).ne']
  change _ = _ * Real.sin (w/2^n)/2
  field_simp [hw.ne']

theorem area_pair (f g : ℝ → ℂ) (c b : ℝ) (n : ℕ) :
  area (fun x => (c:ℂ)*f x+(b:ℂ)*g x) n + area (fun x => (c:ℂ)*f x-(b:ℂ)*g x) n =
    2*(c^2*area f n + b^2*area g n) := by
  unfold area; rw [mul_add]; simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i hi
  simp [det,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im];ring
end HolderProof
end

noncomputable section
open OMA.S_mo_310957 Filter Set Real
open scoped Topology
namespace HolderProof

theorem scales {a L A : ℝ} (ha : 0<a) (hb : a<1) (hL : 0 ≤ L) (hA : 0 ≤ A) :
  ∃ (η b δ : ℝ) (N : ℕ), 0<η ∧ 0<b ∧ 0≤δ ∧ δ≤1 ∧ 0<N ∧
    L*η^(1-a) ≤ 1/2 ∧ 2*b*(2*π*N)^a ≤ 1/2 ∧ 2*b ≤ δ*η^a ∧
    A < (1-δ)^2*A+b^2*(π*N) := by
  let η := (1/(2*(L+1)))^((1-a)⁻¹)
  have hη : 0<η := Real.rpow_pos_of_pos (by positivity) _
  have ηid : η^(1-a) = 1/(2*(L+1)) := by
    dsimp [η];rw [← Real.rpow_mul (by positivity),inv_mul_cancel₀ (by linarith),Real.rpow_one]
  let D := 2/η^a
  let C := 4*(2*π)^a
  have Dp : 0<D := div_pos (by norm_num) (Real.rpow_pos_of_pos hη _)
  have Cp : 0<C := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have T1 := ((tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop (D/C)
  have T2 := ((tendsto_rpow_atTop (show 0 < 1-a by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop (2*D*A*C/π)
  obtain ⟨N,h1,h2,hN⟩ := (T1.and (T2.and (eventually_gt_atTop 0))).exists
  change D/C < (N:ℝ)^a at h1
  change 2*D*A*C/π < (N:ℝ)^(1-a) at h2
  have Np : (0:ℝ)<N := by exact_mod_cast hN
  let b := 1/(C*(N:ℝ)^a)
  have hp : 0<b := div_pos one_pos (mul_pos Cp (Real.rpow_pos_of_pos Np _))
  have bp : b*(C*(N:ℝ)^a)=1 := div_mul_cancel₀ _ (mul_pos Cp (Real.rpow_pos_of_pos Np _)).ne'
  refine ⟨η,b,D*b,N,hη,hp,(mul_pos Dp hp).le,?_,hN,?_,?_,?_,?_⟩
  · dsimp [b]; rw [mul_one_div,div_le_one (by positivity)]; linarith [(div_lt_iff₀ Cp).1 h1]
  · rw [ηid,mul_one_div]; apply (div_le_iff₀ (by positivity)).2; linarith
  · rw [Real.mul_rpow (by positivity : 0≤2*π) Np.le]
    change b*(4*(2*π)^a*(N:ℝ)^a)=1 at bp
    linarith only [bp]
  · have hd : D*η^a=2 := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hη _).ne'
    nlinarith only [show b*(D*η^a)=b*2 by rw [hd]]
  · have nn : (N:ℝ)^(1-a)*(N:ℝ)^a=N := by rw [←Real.rpow_add Np];norm_num
    have hlt : 2*D*A < π*N*b := by
      change 2*D*A < π*N*(1/(C*(N:ℝ)^a))
      rw [mul_one_div]
      apply (lt_div_iff₀ (mul_pos Cp (Real.rpow_pos_of_pos Np _))).2
      have HH := mul_lt_mul_of_pos_right ((div_lt_iff₀ Real.pi_pos).1 h2) (Real.rpow_pos_of_pos Np a)
      calc
        _ = 2*D*A*C*((N:ℝ)^a) := by ring
        _ < _ := HH
        _ = _ := by linear_combination π*nn
    have gg := HolderArea.gain hA hp hlt
    linarith only [gg]

theorem altered {a : ℝ} (ha : 0<a) (ha' : a<1) {f : ℝ → ℂ} (hf : adm a f)
    {L : ℝ} (hlip : ∀ x y, ‖f y-f x‖ ≤ L*|y-x|)
    {η b δ : ℝ} {N : ℕ} (he : 0<η) (hb : 0≤b) (hd : 0≤δ) (hd' : δ≤1) (hN : 0<N)
    (scale : L*η^(1-a)≤1/2) (amp : 2*b*(2*π*N)^a≤1/2) (loss : 2*b≤δ*η^a)
    {s : ℝ} (hs : |s|=b) : adm a (fun x => ((1-δ:ℝ):ℂ)*f x+(s:ℂ)*harmonic N x) := by
  refine ⟨fun x => by dsimp only; rw [hf.1,hper N],?_⟩
  intro x y
  by_cases eq : x=y
  · simp [eq,Real.zero_rpow ha.ne']
  have h := HolderArea.increment ha ha' (show 0<2*π*N by positivity) hb hd hd'
    (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm eq))) he scale amp loss (norm_nonneg _) (hlip x y) (hf.2 x y)
  rw [show (↑(1-δ:ℝ):ℂ)*f y + s*harmonic N y - (↑(1-δ:ℝ)*f x + s*harmonic N x) =
        ↑(1-δ:ℝ)*(f y-f x) + s*(harmonic N y-harmonic N x) by ring]
  apply (norm_add_le ..).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hd'),hs]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (hinc N x y) hb) _).trans h
theorem no_lipschitz {a : ℝ} (ha : 1/2<a) (ha' : a<1) {f : ℝ → ℂ} (hf : wins a f) :
    ¬∃ L : ℝ, ∀ x y, ‖f y - f x‖ ≤ L*|y-x| := by
  rintro ⟨L,hL⟩
  obtain ⟨had,A,hA,hmax⟩ := hf
  have ha0 : 0<a := by linarith
  have hz : adm a (fun _ => 0) := ⟨fun _ => rfl,fun x y => by simpa using Real.rpow_nonneg (abs_nonneg (y-x)) a⟩
  obtain ⟨O,hO,hOA⟩ := hmax _ hz
  have hO' : Tendsto (area (fun _ => 0)) atTop (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0:ℝ))).congr
    intro n; simp [area,det]
  have Ao : 0≤A := (tendsto_nhds_unique hO' hO).le.trans hOA
  have Lp : 0≤L := by simpa using (norm_nonneg _).trans (hL 0 1)
  obtain ⟨η,b,δ,N,he,hb,hd,hd',hn,sc,am,lo,win⟩ := scales ha0 ha' Lp Ao
  have up := altered ha0 ha' had hL he hb.le hd hd' hn sc am lo (abs_of_pos hb)
  have down := altered ha0 ha' had hL he hb.le hd hd' hn sc am lo (s := -b) (by simp [hb.le])
  obtain ⟨P,hP,hPA⟩ := hmax _ up
  obtain ⟨Q,hQ,hQA⟩ := hmax _ down
  have lim := (((hA.const_mul ((1-δ)^2)).add ((harmonic_lim hn).const_mul (b^2))).const_mul 2)
  have both := hP.add hQ
  have eq : P+Q=2*((1-δ)^2*A+b^2*(π*N)) := by
    apply tendsto_nhds_unique both
    apply lim.congr
    intro n
    simpa only [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] using (area_pair f (harmonic N) (1-δ) b n).symm
  linarith
end HolderProof
end

theorem OMA.solution : type_of% @OMA.S_mo_310957.main := fun a ha hb => ⟨HolderProof.construct a ha, fun _ hf => HolderProof.no_lipschitz ha hb hf⟩
