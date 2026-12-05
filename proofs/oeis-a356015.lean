import OMAStatements.S_oeis_a356015
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Limits of normalized integer quotients and factorial tails -/

namespace Conjectures.FactorialAverages
open Filter Topology Finset

noncomputable def flRatio (n k : ℕ) : ℝ := ((n/k:ℕ):ℝ)/n

theorem flRatio_le {n k : ℕ} (hk : 0 < k) : flRatio n k ≤ 1/k := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [flRatio]
  · have nr : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have kr : (0:ℝ)<k := by exact_mod_cast hk
    rw [flRatio,div_le_div_iff₀ nr kr,one_mul]
    exact_mod_cast Nat.div_mul_le_self n k

theorem flRatio_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n => flRatio n k) atTop (𝓝 (1/k)) := by
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun n : ℕ => 1/(k:ℝ)-(n:ℝ)⁻¹)
      (h:=fun _ => 1/(k:ℝ)) (by simpa using tendsto_const_nhds.sub inv) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have nr : (0:ℝ)<n := by exact_mod_cast hn
    have kr : (0:ℝ)<k := by exact_mod_cast hk
    have rem := Nat.mod_lt n hk
    have recur := Nat.mod_add_div n k
    have bound : n ≤ (n/k)*k+k := by nlinarith
    have realBound : (n:ℝ) ≤ ((n/k:ℕ):ℝ)*k+k := by exact_mod_cast bound
    unfold flRatio
    field_simp
    nlinarith
  · exact Eventually.of_forall (fun _ => flRatio_le hk)

theorem div_atTop (k : ℕ) (hk : 0 < k) : Tendsto (fun n : ℕ => n/k) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b*k)] with n hn
  exact (Nat.le_div_iff_mul_le hk).mpr hn

theorem inv_factorial_sum : Summable (fun j : ℕ => ((j+1).factorial:ℝ)⁻¹) := by
  have all : Summable (fun j : ℕ => (j.factorial:ℝ)⁻¹) := by simpa using Real.summable_pow_div_factorial 1
  exact (summable_nat_add_iff 1).mpr all

theorem tail_factorial {r j : ℕ} (hr : 0 < r) :
    ((r+j).factorial:ℝ)⁻¹ ≤ (r.factorial:ℝ)⁻¹*(1/2:ℝ)^j := by
  have bound : r.factorial*2^j ≤ (r+j).factorial := by
    induction j with
    | zero => simp
    | succ j ih =>
      change r.factorial*2^(j+1) ≤ ((r+j)+1).factorial
      rw [Nat.factorial_succ,pow_succ]
      calc
        _ = 2*(r.factorial*2^j) := by ring
        _ ≤ (r+j+1)*(r+j).factorial := Nat.mul_le_mul (by omega) ih
  have h : (r.factorial:ℝ)*2^j ≤ ((r+j).factorial:ℝ) := by exact_mod_cast bound
  calc
    _ ≤ ((r.factorial:ℝ)*2^j)⁻¹ := inv_anti₀ (by positivity) h
    _ = _ := by simp only [mul_inv_rev,one_div,inv_pow];rw [mul_comm]

end Conjectures.FactorialAverages

/-! # Reindexing the divisors in A356459 -/

namespace Conjectures.FactorialAverages
open Finset Filter Topology

end Conjectures.FactorialAverages

/-! # The precise limiting series for A356459 -/

namespace Conjectures.FactorialAverages
open Finset Filter Topology

theorem sum_one_through {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ k∈Icc 1 n,f k=∑ j∈range n,f (j+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega),sum_range_succ,ih]

theorem tail_geometric (f : ℕ → ℝ) (hpos : ∀ i,0 ≤ f i)
    (hle : ∀ i,f i ≤ ((i+1).factorial:ℝ)⁻¹) (r : ℕ) :
    ∑' j,f (j+r) ≤ 2*((r+1).factorial:ℝ)⁻¹ := by
  have geom : Summable (fun j : ℕ => ((r+1).factorial:ℝ)⁻¹*(1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have dom (j : ℕ) : f (j+r) ≤ ((r+1).factorial:ℝ)⁻¹*(1/2:ℝ)^j := by
    apply (hle _).trans
    rw [show j+r+1=r+1+j by omega]
    exact tail_factorial (by omega)
  have sf:=Summable.of_nonneg_of_le (fun j => hpos (j+r)) dom geom
  apply (sf.tsum_le_tsum dom geom).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

end Conjectures.FactorialAverages

/-! # Grouping A356015 by the value of the floor quotient -/

namespace Conjectures.FactorialAverages
open Filter Topology Finset

abbrev harmonicSum := OMA.S_oeis_a356015.a

noncomputable def H (n : ℕ) : ℝ := ∑ k∈Icc 1 n,(k:ℝ)⁻¹

theorem H_eq (n : ℕ) : H n=(harmonic n:ℝ) := by
  rw [H,sum_one_through,harmonic]
  push_cast
  rfl

theorem H_sub (b a : ℕ) (le : a ≤ b) : H b-H a=∑ k∈Ioc a b,(k:ℝ)⁻¹ := by
  have sets : Icc 1 b=Icc 1 a ∪ Ioc a b := by ext k;simp only [mem_Icc,mem_union,mem_Ioc];omega
  have dis : Disjoint (Icc 1 a) (Ioc a b) := Finset.disjoint_left.mpr (by
    intro k hk hh;exact (mem_Ioc.mp hh).1.not_ge (mem_Icc.mp hk).2)
  unfold H
  rw [sets,sum_union dis];ring

theorem quotient_fiber (n j : ℕ) (hj : 0 < j) :
    (Icc 1 n).filter (fun k => n/k=j) = Ioc (n/(j+1)) (n/j) := by
  ext k
  simp only [mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨hk,_⟩,eq⟩
    have low : k*j ≤ n := by rw [← eq,mul_comm];exact Nat.div_mul_le_self _ _
    have high : n < k*(j+1) := by
      rw [mul_comm];exact (Nat.div_lt_iff_lt_mul hk).mp (by omega)
    exact ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr high,(Nat.le_div_iff_mul_le hj).mpr low⟩
  · rintro ⟨hl,hh⟩
    have hk : 0 < k := Nat.zero_lt_of_lt hl
    have upper : k ≤ n := hh.trans (Nat.div_le_self ..)
    have a := (Nat.le_div_iff_mul_le hj).mp hh
    have b := (Nat.div_lt_iff_lt_mul (by omega : 0 < j+1)).mp hl
    have jl : j ≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [mul_comm] using a)
    have ju : n/k < j+1 := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa [mul_comm] using b)
    exact ⟨⟨hk,upper⟩,by omega⟩

noncomputable def block (n j : ℕ) := H (n/j)-H (n/(j+1))

theorem block_bounds (n j : ℕ) (hj : 0 < j) : 0 ≤ block n j ∧ block n j ≤ 2 := by
  have le:=Nat.div_le_div_left (by omega : j ≤ j+1) hj (a:=n)
  rw [block,H_sub _ _ le]
  let a:=n/(j+1)
  let b:=n/j
  have hp : (0:ℝ)<a+1 := by positivity
  have hi : b ≤ 2*(a+1) := by
    have e : n < (a+1)*(j+1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self a)
    have e' : n < (2*(a+1))*j := lt_of_lt_of_le e (by nlinarith)
    exact ((Nat.div_lt_iff_lt_mul hj).mpr e').le
  refine ⟨sum_nonneg (fun _ _ => by positivity),?_⟩
  calc
    _ ≤ ∑ _k∈Ioc a b,(a+1:ℝ)⁻¹ := sum_le_sum (fun k hk => inv_anti₀ hp (by exact_mod_cast (mem_Ioc.mp hk).1))
    _ = ((b-a:ℕ):ℝ)/(a+1:ℝ) := by simp [div_eq_mul_inv]
    _ ≤ 2 := (div_le_iff₀ hp).mpr (by exact_mod_cast (Nat.sub_le b a).trans hi)

noncomputable def harmonicTerm (n i : ℕ) := block n (i+1)/((i+1).factorial:ℝ)
noncomputable def harmonicLimit (i : ℕ) := Real.log (1+(i+1:ℝ)⁻¹)/((i+1).factorial:ℝ)

theorem harmonic_tsum (n : ℕ) : (harmonicSum n:ℝ)/(n.factorial:ℝ)=∑' i,harmonicTerm n i := by
  rw [tsum_eq_sum (s:=range n) (fun i hi => by
    have h : n < i+1 := by simp only [mem_range,not_lt] at hi;omega
    simp [harmonicTerm,block,Nat.div_eq_of_lt h,Nat.div_eq_of_lt (by omega : n < i+1+1)])]
  unfold harmonicSum OMA.S_oeis_a356015.a
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity : (n.factorial:ℝ)≠0)]
  have maps : ∀ k∈Icc 1 n,n/k∈Icc 1 n := by
    intro k hk;obtain ⟨h,le⟩:=mem_Icc.mp hk
    exact mem_Icc.mpr ⟨Nat.div_pos le h,Nat.div_le_self ..⟩
  unfold harmonicTerm
  rw [← sum_fiberwise_of_maps_to maps,← sum_one_through (fun j => block n j/(j.factorial:ℝ))]
  apply sum_congr rfl
  intro j hj
  have jp:=(mem_Icc.mp hj).1
  rw [block,H_sub _ _ (Nat.div_le_div_left (by omega) jp),sum_div,← quotient_fiber n j jp]
  refine sum_congr rfl (fun k hk => ?_)
  rw [(mem_filter.mp hk).2];ring

end Conjectures.FactorialAverages

/-! # The limiting harmonic contribution from a fixed quotient -/

namespace Conjectures.FactorialAverages
open Filter Topology Finset

theorem block_limit (j : ℕ) (hj : 0 < j) :
    Tendsto (fun n => block n j) atTop (𝓝 (Real.log (1+(j:ℝ)⁻¹))) := by
  have centered (k : ℕ) (hk : 0 < k) : Tendsto
      (fun n : ℕ => H (n/k)-Real.log ((n/k:ℕ):ℝ)) atTop (𝓝 Real.eulerMascheroniConstant) := by
    simp_rw [H_eq]
    exact Real.tendsto_harmonic_sub_log.comp (div_atTop k hk)
  have a:=flRatio_limit j hj
  have b:=flRatio_limit (j+1) (by omega)
  have kr : (0:ℝ)<j := by exact_mod_cast hj
  have ratio:=a.div b (by positivity)
  have logs:=ratio.log (by positivity)
  have cst : (1/(j:ℝ))/(1/((j+1:ℕ):ℝ))=1+(j:ℝ)⁻¹ := by push_cast;field_simp
  rw [cst] at logs
  have lim:=((centered j hj).sub (centered (j+1) (by omega))).add logs
  simp only [sub_self,zero_add] at lim
  apply lim.congr'
  · filter_upwards [eventually_ge_atTop (j+1)] with n hn
    have nj : 0 < n/j := Nat.div_pos (by omega) hj
    have nk : 0 < n/(j+1) := Nat.div_pos hn (by omega)
    have pn : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    have pj : (0:ℝ)<((n/j:ℕ):ℝ) := by exact_mod_cast nj
    have pk : (0:ℝ)<((n/(j+1):ℕ):ℝ) := by exact_mod_cast nk
    change (_-_ - (_-_) + Real.log (flRatio n j/flRatio n (j+1)))=_
    have cancel : flRatio n j/flRatio n (j+1)=((n/j:ℕ):ℝ)/((n/(j+1):ℕ):ℝ) := by
      unfold flRatio
      field_simp
    rw [cancel,Real.log_div pj.ne' pk.ne']
    unfold block
    ring

theorem harmonic_asymptotic :
    Tendsto (fun n : ℕ => (harmonicSum n:ℝ)/(n.factorial:ℝ))
      atTop (𝓝 (∑' i,harmonicLimit i)) := by
  simp_rw [harmonic_tsum]
  apply tendsto_tsum_of_dominated_convergence (inv_factorial_sum.mul_left 2)
  · intro i
    simpa only [harmonicTerm,harmonicLimit,Nat.cast_add,Nat.cast_one] using
      (block_limit (i+1) (by omega)).div_const ((i+1).factorial:ℝ)
  · apply Eventually.of_forall
    intro n i
    obtain ⟨pos,le⟩:=block_bounds n (i+1) (by omega)
    unfold harmonicTerm
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right le (by positivity)

theorem harmonic_nonneg (i : ℕ) : 0 ≤ harmonicLimit i := by
  unfold harmonicLimit
  apply div_nonneg _ (by positivity)
  apply Real.log_nonneg
  have : (0:ℝ) ≤ (i+1:ℝ)⁻¹ := by positivity
  linarith

theorem harmonic_le_fact (i : ℕ) : harmonicLimit i ≤ ((i+1).factorial:ℝ)⁻¹ := by
  have h : 0 < 1+(i+1:ℝ)⁻¹ := by positivity
  have inv : (i+1:ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr (by have := Nat.cast_nonneg (α:=ℝ) i;linarith)
  have logle:=Real.log_le_sub_one_of_pos h
  unfold harmonicLimit
  rw [div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith : Real.log (1+(i+1:ℝ)⁻¹) ≤ 1)
    (by positivity : 0 ≤ ((i+1).factorial:ℝ)⁻¹)

end Conjectures.FactorialAverages

/-! # Certified rational approximations to the logarithms in A356015 -/

namespace Conjectures.FactorialAverages
open Finset

def logPiece (j k : ℕ) : ℚ := 2*(1/(2*k+1:ℚ))*(1/(2*j+1:ℚ))^(2*k+1)
def logCut (j : ℕ) : ℚ := ∑ k∈range 12,logPiece j k

theorem log_expansion (j : ℕ) (hj : 0 < j) : HasSum (fun k => (logPiece j k:ℝ)) (Real.log (1+(j:ℝ)⁻¹)) := by
  convert Real.hasSum_log_one_add_inv (by exact_mod_cast hj : (0:ℝ)<j) using 1
  funext k
  simp [logPiece]

private theorem piece_pos (j k : ℕ) : 0 ≤ (logPiece j k:ℝ) := by unfold logPiece;positivity

private theorem piece_tail (j k : ℕ) (hj : 0 < j) :
    (logPiece j (k+12):ℝ) ≤ (2*(1/3:ℝ)^25)*(1/9:ℝ)^k := by
  have jj : (1:ℝ) ≤ j := by exact_mod_cast hj
  have r : 1/(2*j+1:ℝ) ≤ 1/3 := by apply one_div_le_one_div_of_le (by norm_num);linarith
  have scale : 1/(2*(k+12)+1:ℝ) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have := Nat.cast_nonneg (α:=ℝ) k
    linarith
  unfold logPiece
  push_cast
  calc
    _ ≤ (2*1)*(1/3:ℝ)^(2*(k+12)+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left scale (by norm_num))
        (pow_le_pow_left₀ (by positivity) r _) (by positivity) (by norm_num)
    _ = _ := by
      rw [show 2*(k+12)+1=25+2*k by omega,pow_add,pow_mul]
      norm_num
      ring

theorem log_bounds (j : ℕ) (hj : 0 < j) :
    (logCut j:ℝ) ≤ Real.log (1+(j:ℝ)⁻¹) ∧
    Real.log (1+(j:ℝ)⁻¹) ≤ (logCut j:ℝ)+1/100000000000 := by
  have series := log_expansion j hj
  have sum := series.summable
  have lower:=sum.sum_le_tsum (range 12) (fun k _ => piece_pos j k)
  have tail:=(summable_nat_add_iff 12).mpr sum
  have geom : Summable (fun k : ℕ => (2*(1/3:ℝ)^25)*(1/9:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have bound:=tail.tsum_le_tsum (fun k => piece_tail j k hj) geom
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at bound
  have eq := sum.sum_add_tsum_nat_add 12
  rw [series.tsum_eq] at eq lower
  simp only [logCut,Rat.cast_sum]
  constructor
  · exact lower
  · linarith

end Conjectures.FactorialAverages

/-! # A356015. The limiting constant of the factorial and harmonic sum

The finite decimal integers below bound explicit rational Taylor sums.
The proof of each bound uses the kernel evaluator.
-/

namespace Conjectures.FactorialAverages
open Finset Filter Topology

private def rounded (i : ℕ) : ℕ :=
  [69314718055,20273255405,4794701207,929764797,151934630,21409816,2649432,292120,29034,2626,217][i]?.getD 0

private theorem rational_enclosure : ∀ z : Fin 11,
    let j:=z.val+1
    (rounded z.val:ℚ)/100000000000 ≤ logCut j/(j.factorial:ℚ) ∧
    logCut j/(j.factorial:ℚ) ≤ (rounded z.val+1:ℚ)/100000000000 := by
  decide +kernel

private theorem inside (i : ℕ) (hi : i < 11) :
    (rounded i:ℝ)/100000000000 ≤ harmonicLimit i ∧
    harmonicLimit i ≤ (rounded i+2:ℝ)/100000000000 := by
  obtain ⟨al,au⟩:=rational_enclosure ⟨i,hi⟩
  have lower : (rounded i:ℝ)/100000000000 ≤ (logCut (i+1):ℝ)/((i+1).factorial:ℝ) := by
    have h:= (Rat.cast_le (K:=ℝ)).mpr al
    push_cast at h;exact h
  have upper : (logCut (i+1):ℝ)/((i+1).factorial:ℝ) ≤ ((rounded i:ℝ)+1)/100000000000 := by
    have h:= (Rat.cast_le (K:=ℝ)).mpr au
    push_cast at h;exact h
  have fac : 1 ≤ ((i+1).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (i+1)
  obtain ⟨lo,up⟩:=log_bounds (i+1) (by omega)
  push_cast at lo up
  unfold harmonicLimit
  constructor
  · exact lower.trans (div_le_div_of_nonneg_right lo (by positivity))
  · have extra : (1/100000000000:ℝ)/((i+1).factorial:ℝ) ≤ 1/100000000000 :=
      div_le_self (by norm_num) fac
    have h:=div_le_div_of_nonneg_right up (by positivity : (0:ℝ) ≤ (i+1).factorial)
    rw [add_div] at h
    linarith

theorem harmonic_interval : (0.95488757:ℝ) ≤ ∑' i,harmonicLimit i ∧
    (∑' i,harmonicLimit i) ≤ (0.95488758:ℝ) := by
  have summable:=Summable.of_nonneg_of_le harmonic_nonneg harmonic_le_fact inv_factorial_sum
  have lower:=summable.sum_le_tsum (range 11) (fun i _ => harmonic_nonneg i)
  have eq:=summable.sum_add_tsum_nat_add 11
  have tail:=tail_geometric harmonicLimit harmonic_nonneg harmonic_le_fact 11
  have sl:=sum_le_sum (s:=range 11) (fun i hi => (inside i (mem_range.mp hi)).1)
  have su:=sum_le_sum (s:=range 11) (fun i hi => (inside i (mem_range.mp hi)).2)
  have a : (0.95488757:ℝ) ≤ ∑ i∈range 11,(rounded i:ℝ)/100000000000 := by
    norm_num [sum_range_succ,rounded]
  have b : (∑ i∈range 11,(rounded i+2:ℝ)/100000000000)+2*((11+1).factorial:ℝ)⁻¹ ≤ (0.95488758:ℝ) := by
    norm_num [sum_range_succ,rounded,Nat.factorial]
  exact ⟨a.trans (sl.trans lower),by linarith⟩

theorem harmonic_prediction : ∃ c : ℝ, (0.95488757 : ℝ) ≤ c ∧ c ≤ 0.95488758 ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (harmonicSum n : ℝ))
      (fun n : ℕ => c * (n.factorial : ℝ)) := by
  let c:=∑' i,harmonicLimit i
  obtain ⟨a,b⟩:=harmonic_interval
  refine ⟨c,a,b,Asymptotics.isEquivalent_of_tendsto_one ?_⟩
  have pos : c≠0 := by dsimp [c];linarith
  have lim:=harmonic_asymptotic.div_const c
  have eq : (fun n : ℕ => (harmonicSum n:ℝ))/(fun n : ℕ => c*(n.factorial:ℝ))=
      fun n : ℕ => (harmonicSum n:ℝ)/(n.factorial:ℝ)/c := by
    funext n;simp only [Pi.div_apply,div_div,mul_comm]
  rw [eq]
  simpa only [show (∑' i,harmonicLimit i)=c by rfl,div_self pos] using lim

end Conjectures.FactorialAverages

theorem OMA.solution : type_of% @OMA.S_oeis_a356015.main := Conjectures.FactorialAverages.harmonic_prediction
