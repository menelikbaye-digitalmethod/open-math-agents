import OMAStatements.S_oeis_a229118
import Mathlib

namespace McEachen
noncomputable section
open OMA.S_oeis_a229118

def α : ℝ := Real.sqrt 2/2
lemma αsq : 2*α^2=1 := by unfold α;nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
lemma αpos : 0<α := by unfold α;positivity
lemma αlim : α=1/Real.sqrt 2 := by
  rw [eq_div_iff (by positivity)];unfold α;nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
lemma αbounds : 1/2 ≤ α ∧ α ≤ 1 := by constructor <;> nlinarith [αsq,αpos,(sq_nonneg (α-1/2))]

def wave (x : ℝ) := |x-round x|
lemma wave_bd (x : ℝ) : 0 ≤ wave x ∧ wave x ≤ 1/2 := ⟨abs_nonneg _, abs_sub_round x⟩
lemma wave_lip (x y : ℝ) : |wave x-wave y| ≤ |x-y| := by
  have h (u v : ℝ) : wave u-wave v ≤ |u-v| := by
    have a:=round_le u (round v)
    have b:=abs_add_le (u-v) (v-round v)
    rw [show u-v+(v-round v)=u-round v by ring] at b
    unfold wave;linarith
  exact abs_le.mpr ⟨by linarith [h y x,abs_sub_comm x y],h x y⟩

lemma wave_period (x : ℝ) (k : ℕ) : wave (x+k)=wave x := by simp [wave,round_add_natCast]
lemma wave_half (x : ℝ) : wave (x+1/2)+wave x=1/2 := by
  unfold wave;rw [round_eq (x+1/2),show x+1/2+1/2=x+1 by ring,Int.floor_add_one,
    abs_sub_round_eq_min]
  push_cast
  have H:=Int.fract_add_floor x
  rw [show x+1/2-(⌊x⌋+1:ℝ)=Int.fract x-1/2 by linarith]
  by_cases h : Int.fract x ≤ 1/2
  · rw [abs_of_nonpos (by linarith),min_eq_left (by linarith)];ring
  · rw [abs_of_nonneg (by linarith),min_eq_right (by linarith)];ring

def phase (n : ℕ) := ((n:ℝ)+1/2)*α
def signal (n : ℕ) := wave (phase n)

lemma tri_eq (n : ℕ) : 2*(tri n)=n*(n+1) := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
lemma phase_sq (n : ℕ) : (phase n)^2=(tri n:ℝ)+1/8 := by
  have tr : 2*(tri n:ℝ)=(n:ℝ)*(n+1) := by exact_mod_cast tri_eq n
  unfold phase;linear_combination ((n:ℝ)+1/2)^2/2 * αsq-tr/2
lemma rootN (n : ℕ) : (lowerRoot n)^2 ≤ tri n ∧ tri n < (lowerRoot n+1)^2 := by
  exact ⟨Nat.sqrt_le' _, Nat.lt_succ_sqrt' _⟩

lemma phase_loc (n : ℕ) : (lowerRoot n:ℝ) ≤ phase n ∧ phase n < lowerRoot n+1 := by
  obtain ⟨L,U⟩:=rootN n
  have l : (lowerRoot n:ℝ)^2 ≤ tri n := by exact_mod_cast L
  have u : (tri n:ℝ)+1 ≤ (lowerRoot n+1:ℝ)^2 := by exact_mod_cast U
  have p : 0 ≤ phase n := by unfold phase;positivity [αpos]
  have s := phase_sq n
  constructor <;> nlinarith [show 0≤(lowerRoot n:ℝ) by positivity]

lemma signal_min (n : ℕ) :
    signal n=min (phase n-lowerRoot n) (lowerRoot n+1-phase n) := by
  obtain ⟨a,b⟩:=phase_loc n
  have fl : ⌊phase n⌋=(lowerRoot n:ℤ) := Int.floor_eq_iff.mpr (by push_cast;exact ⟨a,b⟩)
  rw [signal,wave,abs_sub_round_eq_min,Int.fract,fl];push_cast;congr 1;ring

lemma below_real (n : ℕ) : (below n:ℝ)=tri n-(lowerRoot n:ℝ)^2 := by
  rw [below,Nat.cast_sub (rootN n).1,Nat.cast_pow]
lemma above_real (n : ℕ) : (above n:ℝ)=((lowerRoot n:ℝ)+1)^2-tri n := by
  rw [above,Nat.cast_sub (rootN n).2.le,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

lemma approximation (n : ℕ) : |(distance n:ℝ)-2*α*(n:ℝ)*signal n| ≤ 2 := by
  obtain ⟨L,U⟩:=phase_loc n
  let z:=(lowerRoot n:ℝ)
  let u:=phase n
  have lo : 0 ≤ u-z := by dsimp [u,z];linarith
  have hi : u-z ≤ 1 := by dsimp [u,z];linarith
  have lo' : 0 ≤ z+1-u := by dsimp [u,z];linarith
  have hi' : z+1-u ≤ 1 := by dsimp [u,z];linarith
  have P : (0:ℝ) ≤ 2*u := by dsimp [u,phase];positivity [αpos]
  have e := abs_min_sub_min_le_max (below n:ℝ) (above n:ℝ) (2*u*(u-z)) (2*u*(z+1-u))
  have h1 : |(below n:ℝ)-2*u*(u-z)| ≤ 9/8 := by
    rw [below_real];apply abs_le.mpr
    have s:=phase_sq n;change u^2=_ at s;change _ ≤ (tri n:ℝ)-z^2-_ ∧ _ ≤ _ 
    constructor <;> nlinarith [sq_nonneg (u-z),mul_nonneg lo (sub_nonneg.mpr hi)]
  have h2 : |(above n:ℝ)-2*u*(z+1-u)| ≤ 9/8 := by
    rw [above_real];apply abs_le.mpr
    have s:=phase_sq n;change u^2=_ at s;change _ ≤ (z+1)^2-(tri n:ℝ)-_ ∧ _ ≤ _
    constructor <;> nlinarith [sq_nonneg (z+1-u),mul_nonneg lo' (sub_nonneg.mpr hi')]
  have E:=e.trans (max_le h1 h2)
  rw [←mul_min_of_nonneg _ _ P,←signal_min,←Nat.cast_min] at E
  change |(distance n:ℝ)-2*u*signal n| ≤ 9/8 at E
  have sn:=wave_bd (phase n)
  change 0 ≤ signal n ∧ signal n ≤ 1/2 at sn
  have un : 2*u=2*α*n+α := by dsimp [u,phase];ring
  rw [un] at E;apply abs_le.mpr
  obtain ⟨ea,eb⟩:=abs_le.mp E
  constructor <;> nlinarith [mul_nonneg αpos.le sn.1,mul_le_mul αbounds.2 sn.2 sn.1 (by norm_num : (0:ℝ)≤1)]
end
end McEachen

namespace McEachen
noncomputable section

/-- Write X=2a+1 and Y=2b+1 for odd solutions of X²−2Y²=−1. -/
def pell : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | j+1 => let (a,b):=pell j; (3*a+4*b+3,2*a+3*b+2)

lemma pell_data (j : ℕ) : j ≤ (pell j).1 ∧
    2*(2*(pell j).2+1)^2=(2*(pell j).1+1)^2+1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    obtain ⟨a,b,h⟩ : ∃ a b, pell j=(a,b) := ⟨_,_,rfl⟩
    rw [h] at ih
    simp [pell,h] at ih ⊢
    exact ⟨by omega,by nlinarith [ih.2]⟩

lemma approx_pell (δ : ℝ) (hp : 0<δ) (N : ℕ) : ∃ a b : ℕ, N ≤ a ∧
    |(2*(b:ℝ)+1)*α-((a:ℝ)+1/2)|<δ := by
  obtain ⟨j,hj⟩:=exists_nat_gt (1/δ)
  let J:=max j N
  obtain ⟨a,b,h⟩ : ∃ a b, pell J=(a,b) := ⟨_,_,rfl⟩
  have pd:=pell_data J
  rw [h] at pd;simp only at pd
  have bn : N≤a := (le_max_right j N).trans pd.1
  have ja : j≤a := (le_max_left j N).trans pd.1
  have aj : (j:ℝ)≤a := by exact_mod_cast ja
  have pa : (1:ℝ)<δ*(a+1) := by have:= (div_lt_iff₀ hp).mp hj;nlinarith [mul_le_mul_of_nonneg_left aj hp.le]
  have eq : 2*(2*(b:ℝ)+1)^2=(2*(a:ℝ)+1)^2+1 := by exact_mod_cast pd.2
  let u:=(2*(b:ℝ)+1)*α
  let v:=(a:ℝ)+1/2
  have fac : (u-v)*(u+v)=1/4 := by dsimp [u,v];linear_combination ((2*(b:ℝ)+1)^2/2)*αsq+eq/4
  have uv : 0<u := by dsimp [u];positivity [αpos]
  have vv : 0<v := by dsimp [v];positivity
  have pos : 0<u-v := by by_contra! hh;nlinarith [mul_nonpos_of_nonpos_of_nonneg hh (by linarith : 0≤u+v)]
  refine ⟨a,b,bn,?_⟩;change |u-v|<δ;rw [abs_of_pos pos]
  by_contra! hh
  have big := mul_le_mul_of_nonneg_right hh (show 0≤u+v by linarith)
  have vmin : (a:ℝ)+1 ≤ u+v := by dsimp [v] at *;linarith
  nlinarith [mul_le_mul_of_nonneg_left vmin hp.le]

lemma half_shifts (e : ℝ) (ep : 0<e) : ∃ k : ℕ, ∀ n : ℕ,
    |signal (n+k)+signal n-1/2| ≤ e := by
  obtain ⟨a,b,_,hh⟩:=approx_pell e ep 0
  refine ⟨2*b+1,?_⟩;intro n
  have L:=wave_lip (phase (n+(2*b+1))) (phase n+1/2+a)
  have eq : phase (n+(2*b+1))-(phase n+1/2+a)=(2*(b:ℝ)+1)*α-(a+1/2) := by unfold phase;push_cast;ring
  rw [eq,wave_period] at L
  unfold signal;rw [←show wave (phase (n+(2*b+1))) - wave (phase n+1/2)=
      wave (phase (n+(2*b+1)))+wave (phase n)-1/2 by linarith [wave_half (phase n)]]
  exact L.trans hh.le

lemma peaks (e : ℝ) (ep : 0<e) (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ 1/2-e<signal n := by
  obtain ⟨a,b,ha,hh⟩:=approx_pell e ep N
  refine ⟨a,ha,?_⟩
  have eq : phase a-(1/2+(b:ℝ))= -α*((2*(b:ℝ)+1)*α-(a+1/2)) := by unfold phase;linear_combination ((2*(b:ℝ)+1)/2)*αsq
  have L:=wave_lip (phase a) (1/2+(b:ℝ))
  rw [eq,wave_period,abs_mul,abs_neg,abs_of_pos αpos] at L
  have hhalf : wave (1/2)=1/2 := by have:=wave_half 0;norm_num [wave] at this ⊢
  rw [hhalf] at L;unfold signal
  have := (abs_le.mp L).1
  nlinarith [mul_le_mul_of_nonneg_right αbounds.2 (abs_nonneg ((2*(b:ℝ)+1)*α-(a+1/2)))]
end
end McEachen

namespace McEachen
noncomputable section
open Finset Filter OMA.S_oeis_a229118

def W (h N : ℕ) := ∑ i ∈ range N, ((i:ℝ)+1)*signal (h+i+1)
def plain (h N : ℕ) := ∑ i ∈ range N, signal (h+i+1)
def totalW (N : ℕ) := ∑ i ∈ range N, ((i:ℝ)+1)
lemma tw_formula (N : ℕ) : totalW N=(N:ℝ)*(N+1)/2 := by
  induction N with
  | zero => simp [totalW]
  | succ N ih => rw [totalW, sum_range_succ,←totalW,ih];push_cast;ring

lemma step_diff (h N : ℕ) : W (h+1) N-W h N=N*signal (h+N+1)-plain h N := by
  induction N with
  | zero => simp [W,plain]
  | succ N ih =>
    simp only [W,sum_range_succ] at ih ⊢
    simp only [plain,sum_range_succ] at ih ⊢
    push_cast
    rw [show h+1+N+1=h+(N+1)+1 by omega]
    linarith

lemma signal_bd (n : ℕ) : 0 ≤ signal n ∧ signal n ≤ 1/2 := wave_bd _

lemma shift_bound (N k : ℕ) : |W k N-W 0 N| ≤ (k:ℝ)*N := by
  induction k with
  | zero => simp
  | succ k ih =>
    have u : plain k N ≤ N := by
      calc _ ≤ ∑ _i ∈ range N, (1:ℝ) := sum_le_sum fun i hi=>by linarith [(signal_bd (k+i+1)).2]
           _ = _ := by simp
    have d : 0 ≤ plain k N := sum_nonneg fun i hi=>(signal_bd _).1
    have sz : 0 ≤ (N:ℝ) := by positivity
    have sig:=signal_bd (k+N+1)
    have ed : |W (k+1) N-W k N| ≤ N := by
      rw [step_diff];apply abs_le.mpr
      constructor <;> nlinarith [mul_nonneg sz sig.1,mul_le_mul_of_nonneg_left sig.2 sz]
    rw [show W (k+1) N-W 0 N=(W (k+1) N-W k N)+(W k N-W 0 N) by ring]
    exact (abs_add_le ..).trans (by push_cast;linarith)

lemma sum_half_bound {e : ℝ} {k : ℕ} (h : ∀ n : ℕ, |signal (n+k)+signal n-1/2| ≤ e)
    (N : ℕ) : |W k N+W 0 N-totalW N/2| ≤ e*totalW N := by
  have eq : W k N+W 0 N-totalW N/2=
      ∑ i ∈ range N, ((i:ℝ)+1)*(signal (i+1+k)+signal (i+1)-1/2) := by
    simp only [W,totalW,Nat.zero_add]
    rw [←sum_add_distrib,sum_div,←sum_sub_distrib]
    apply sum_congr rfl;intro i hi;rw [show k+i+1=i+1+k by omega];ring
  rw [eq,totalW,mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum;intro i hi
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+1),mul_comm e]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

lemma W_bound (e : ℝ) (ep : 0<e) : ∃ k : ℕ, ∀ N : ℕ,
    |2*W 0 N-totalW N/2| ≤ e*totalW N+(k:ℝ)*N := by
  obtain ⟨k,h⟩:=half_shifts e ep
  refine ⟨k,?_⟩;intro N
  rw [show 2*W 0 N-totalW N/2=(W k N+W 0 N-totalW N/2)-(W k N-W 0 N) by ring]
  exact (abs_sub ..).trans (add_le_add (sum_half_bound h N) (shift_bound N k))

lemma W_limit : Tendsto (fun N : ℕ=>W 0 N/(N:ℝ)^2) atTop (nhds (1/8)) := by
  apply Metric.tendsto_atTop.mpr;intro e ep
  obtain ⟨k,h⟩:=W_bound e ep
  obtain ⟨n,hn⟩:=exists_nat_gt (((k:ℝ)+1)/e)
  refine ⟨max n 1,?_⟩;intro N hN
  have a : n ≤ N := (le_max_left ..).trans hN
  have np : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N from (le_max_right ..).trans hN)
  have nh : (k:ℝ)+1 < e*N := by
    have:= (div_lt_iff₀ ep).mp hn
    have a' : (n:ℝ) ≤ N := by exact_mod_cast a
    nlinarith [mul_le_mul_of_nonneg_left a' ep.le]
  obtain ⟨hl,hu⟩:=abs_le.mp (h N)
  rw [tw_formula] at hl hu
  change |W 0 N/(N:ℝ)^2-1/8|<e
  apply abs_lt.mpr
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right nh (show (0:ℝ)<N by linarith),
      mul_nonneg ep.le (show 0≤(N:ℝ)*((N:ℝ)-1) by positivity [sub_nonneg.mpr np])]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right nh (show (0:ℝ)<N by linarith),
      mul_nonneg ep.le (show 0≤(N:ℝ)*((N:ℝ)-1) by positivity [sub_nonneg.mpr np])]

end
end McEachen

namespace McEachen
noncomputable section
open Filter OMA.S_oeis_a229118

lemma dist_le_floor (n : ℕ) : distance n ≤ lowerRoot n := by
  let s:=lowerRoot n
  obtain ⟨lo,hi⟩:=rootN n
  change s^2 ≤ tri n at lo
  change tri n<(s+1)^2 at hi
  have q : (s+1)^2=s^2+2*s+1 := by ring
  change min (tri n-s^2) ((s+1)^2-tri n) ≤ s
  rw [q] at hi ⊢;omega

lemma pointwise (n : ℕ) : (distance n:ℝ) ≤ α*n := by
  by_cases h : (lowerRoot n:ℝ) ≤ α*n
  · exact (show (distance n:ℝ) ≤ lowerRoot n by exact_mod_cast dist_le_floor n).trans h
  · have dd : (distance n:ℝ) ≤ below n := by exact_mod_cast min_le_left (below n) (above n)
    rw [below_real] at dd
    have tr : 2*(tri n:ℝ)=(n:ℝ)*(n+1) := by exact_mod_cast tri_eq n
    have sqcmp : (α*n)^2 ≤ (lowerRoot n:ℝ)^2 := by
      exact pow_le_pow_left₀ (mul_nonneg αpos.le (by positivity)) (by linarith) 2
    have asq : 2*α^2*(n:ℝ)^2=(n:ℝ)^2 := by rw [αsq,one_mul]
    nlinarith [mul_le_mul_of_nonneg_right αbounds.1 (show (0:ℝ)≤n by positivity)]

lemma attain (ε : ℝ) (ep : 0<ε) (N : ℕ) : ∃ n : ℕ,
    N ≤ n ∧ 0<n ∧ α-ε < (distance n:ℝ)/n := by
  obtain ⟨K,hK⟩ := exists_nat_gt (4/ε)
  obtain ⟨n,hn,hs⟩:=peaks (ε/4) (by positivity) (max N K)
  have hnN : N ≤ n := (le_max_left ..).trans hn
  have hnK : K ≤ n := (le_max_right ..).trans hn
  have hKr : (K:ℝ)≤n := by exact_mod_cast hnK
  have ne : 4<(n:ℝ)*ε := by have:= (div_lt_iff₀ ep).mp hK;nlinarith [mul_le_mul_of_nonneg_right hKr ep.le]
  have np : (0:ℝ)<n := by by_contra! h;nlinarith [mul_nonpos_of_nonpos_of_nonneg h ep.le]
  refine ⟨n,hnN,by exact_mod_cast np,(lt_div_iff₀ np).mpr ?_⟩
  have d:=(abs_le.mp (approximation n)).1
  have t:=mul_lt_mul_of_pos_left hs (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) αpos) np)
  have hsmall:=mul_le_mul_of_nonneg_right αbounds.2 (mul_nonneg ep.le np.le)
  nlinarith

lemma root_close (n : ℕ) : |(nearestRoot n:ℝ)-α*n| ≤ 2 := by
  obtain ⟨al,au⟩:=phase_loc n
  have pp : phase n=α*n+α/2 := by unfold phase;ring
  rw [pp] at al au
  unfold nearestRoot;split <;> push_cast <;> apply abs_le.mpr <;> constructor <;> linarith [αbounds.1,αbounds.2]

lemma sqrt_nearest (n : ℕ) : Real.sqrt (nearestSquare n)=(nearestRoot n:ℝ) := by
  rw [nearestSquare,Nat.cast_pow,Real.sqrt_sq (by positivity)]

lemma small_over_nat {f : ℕ→ℝ} (C : ℝ) (hd : ∀ n : ℕ, 0<n → |f n| ≤ C/n) :
    Tendsto f atTop (nhds 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact hd n (by omega)
  · simp_rw [div_eq_mul_inv];simpa using (tendsto_const_nhds (x:=C)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

lemma root_limit : Tendsto (fun n : ℕ=>(nearestRoot n:ℝ)/n) atTop (nhds α) := by
  have hh : Tendsto (fun n : ℕ=>(nearestRoot n:ℝ)/n-α) atTop (nhds 0) := by
    apply small_over_nat 2;intro n hn
    have pos : 0<(n:ℝ) := by exact_mod_cast hn
    rw [div_sub' pos.ne',abs_div,abs_of_pos pos]
    apply div_le_div_of_nonneg_right _ pos.le
    simpa [mul_comm] using root_close n
  simpa using hh.add (tendsto_const_nhds (x:=α))

end
end McEachen

namespace McEachen
noncomputable section
open Filter Finset OMA.S_oeis_a229118

def sumD (N : ℕ) := ∑ i ∈ range N, (distance (i+1):ℝ)
lemma sumD_err (N : ℕ) : |sumD N-2*α*W 0 N| ≤ 2*N := by
  rw [sumD,W,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ range N,(2:ℝ) := by
      apply sum_le_sum;intro i hi
      have h:=approximation (i+1)
      simpa only [Nat.zero_add,Nat.cast_add,Nat.cast_one,mul_assoc] using h
    _ = _ := by simp;ring

lemma mean_limit : Tendsto (fun n : ℕ=>average n/n) atTop (nhds (α/4)) := by
  have diff : Tendsto (fun n : ℕ=>(sumD n-2*α*W 0 n)/(n:ℝ)^2) atTop (nhds 0) := by
    apply small_over_nat 2;intro n hn
    have p : 0<(n:ℝ) := by exact_mod_cast hn
    rw [abs_div,abs_of_pos (by positivity : 0<(n:ℝ)^2),div_le_div_iff₀ (by positivity) p]
    nlinarith [mul_le_mul_of_nonneg_right (sumD_err n) p.le]
  have ww := W_limit.const_mul (2*α)
  have E := diff.add ww
  convert E using 1
  · funext n; change sumD n/n/n = (sumD n-2*α*W 0 n)/(n:ℝ)^2+2*α*(W 0 n/(n:ℝ)^2)
    by_cases z : n=0
    · subst n;simp
    · have nz : (n:ℝ)≠0 := by exact_mod_cast z
      field_simp;ring
  · ring_nf

lemma nearest_limit : Tendsto (fun n : ℕ=>average n/Real.sqrt (nearestSquare n)) atTop (nhds (1/4)) := by
  have D:=mean_limit.div root_limit αpos.ne'
  convert D using 1
  · funext n;rw [sqrt_nearest]
    by_cases hn : n=0
    · subst n;norm_num [average]
    · have nz : (n:ℝ)≠0 := by exact_mod_cast hn
      exact (div_div_div_cancel_right₀ nz _ _).symm
  · field_simp [αpos.ne']

lemma max_limit : Tendsto runningMax atTop (nhds α) := by
  apply Metric.tendsto_atTop.mpr;intro e ep
  obtain ⟨n,_,npos,hn⟩:=attain e ep 0
  refine ⟨n,?_⟩;intro N hN
  have ub : runningMax N ≤ α := by
    apply sup'_le;intro j hj
    by_cases hj0 : j=0
    · subst j;simp;exact αpos.le
    · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hj0)).mpr (pointwise j)
  have lb : (distance n:ℝ)/n ≤ runningMax N := le_sup' (fun j : ℕ => (distance j:ℝ)/j) (mem_range.mpr (by omega))
  rw [Real.dist_eq,abs_of_nonpos (by linarith)];linarith

theorem result : Statement := by
  have a:=αlim
  refine ⟨?_,nearest_limit,?_,?_,?_,?_⟩
  · convert mean_limit using 2;rw [a];ring
  · intro hy
    have E := nearest_limit.const_mul 2
    have hh : Tendsto (fun n : ℕ=>average n/(Real.sqrt (nearestSquare n)/2)) atTop (nhds (2*(1/4))) := by
      convert E using 1;funext n;rw [div_div_eq_mul_div];ring
    have bad:=tendsto_nhds_unique hy hh;norm_num at bad
  · rw [←a]
    exact max_limit
  · intro n;rw [div_eq_mul_one_div,←a,mul_comm];exact pointwise n
  · intro e ep N;rw [←a];exact attain e ep N
end
end McEachen

theorem OMA.solution : type_of% @OMA.S_oeis_a229118.main := McEachen.result
