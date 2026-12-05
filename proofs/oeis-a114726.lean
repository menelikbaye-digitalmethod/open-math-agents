import OMAStatements.S_oeis_a114726
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic
import Mathlib.Data.List.GetD
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Quet's logarithmic intervals and Brockhaus's fixed-point recurrence

The j-th interval starts at the least integer at least exp(j). The proposed
fixed positions F(j) satisfy F(0)=1 and F(j+1)+F(j)=2 ceil(exp(j+1))-1.
These inequalities place each F(j) inside its own interval. -/
namespace Conjectures.Brockhaus
noncomputable section

export OMA.S_oeis_a114726 (tab b fixedPts a)

def band (n : ℕ) : ℤ := ⌊Real.log (n:ℝ)⌋
def boundary (j : ℕ) : ℕ := ⌈Real.exp (j:ℝ)⌉₊

@[simp] theorem boundary_zero : boundary 0=1 := by simp [boundary]
theorem boundary_pos (j : ℕ) : 0 < boundary j := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem exp_step (j : ℕ) : Real.exp ((j+1:ℕ):ℝ)=Real.exp (j:ℝ)*Real.exp 1 := by
  rw [Nat.cast_add,Nat.cast_one,Real.exp_add]

theorem exp_large (j : ℕ) : 1 ≤ Real.exp (j:ℝ) := Real.one_le_exp (Nat.cast_nonneg _)

theorem boundary_lt (j : ℕ) : boundary j < boundary (j+1) := by
  apply Nat.lt_ceil.mpr
  have lo:=Nat.ceil_lt_add_one (Real.exp_pos (j:ℝ)).le
  have he:=Real.exp_one_gt_two
  rw [exp_step]
  change (⌈Real.exp (j:ℝ)⌉₊ : ℝ) < _
  nlinarith [mul_pos (Real.exp_pos (j:ℝ)) (sub_pos.mpr he),exp_large j]

theorem boundary_double (j : ℕ) : 2*boundary j-2 < boundary (j+1) := by
  apply Nat.lt_ceil.mpr
  rw [exp_step,Nat.cast_sub (by have:=boundary_pos j;omega),Nat.cast_mul,Nat.cast_ofNat]
  have lo:=Nat.ceil_lt_add_one (Real.exp_pos (j:ℝ)).le
  unfold boundary
  nlinarith [mul_pos (Real.exp_pos (j:ℝ)) (sub_pos.mpr Real.exp_one_gt_two)]

theorem band_of_bounds {j n : ℕ} (lo : boundary j ≤ n) (hi : n < boundary (j+1)) : band n=(j:ℤ) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (boundary_pos j) lo)
  apply Int.floor_eq_iff.mpr
  simp only [Int.cast_natCast]
  constructor
  · exact (Real.le_log_iff_exp_le hn).mpr (Nat.ceil_le.mp lo)
  · apply (Real.log_lt_iff_lt_exp hn).mpr
    simpa using Nat.lt_ceil.mp hi

def point : ℕ → ℕ
  | 0 => 1
  | j+1 => 2*boundary (j+1)-point j-1

theorem point_bounds (j : ℕ) : boundary j ≤ point j ∧ point j < boundary (j+1) := by
  induction j with
  | zero => exact ⟨by simp [point],by simpa [point] using boundary_lt 0⟩
  | succ j ih =>
    have hp:=lt_of_lt_of_le (boundary_pos j) ih.1
    have hb:=boundary_double (j+1)
    change _ ≤ 2*boundary (j+1)-point j-1 ∧ 2*boundary (j+1)-point j-1 < _
    omega

theorem point_pos (j : ℕ) : 0 < point j := lt_of_lt_of_le (boundary_pos _) (point_bounds _).1
theorem point_succ (j : ℕ) : point (j+1)+point j+1=2*boundary (j+1) := by
  have :=(point_bounds j).2
  change 2*boundary (j+1)-point j-1+point j+1=_
  omega
theorem point_strict : StrictMono point :=
  strictMono_nat_of_lt_succ fun j => (point_bounds j).2.trans_le (point_bounds (j+1)).1

def gap (j : ℕ) := boundary (j+1)-point j-1
theorem gap_eq (j : ℕ) : point j+gap j+1=boundary (j+1) := by
  have:=(point_bounds j).2; unfold gap; omega
theorem end_eq (j : ℕ) : point j+2*gap j+1=point (j+1) := by
  have:=point_succ j; have:=gap_eq j; omega

end
end Conjectures.Brockhaus

/-! # Alternating two logarithmic intervals

After position F, the values through F have been used. The next values
alternate between the first unused entry of the next interval and the
first unused entry of the current one. The two occupied segments record
all previous choices, which makes each minimum in the greedy rule exact. -/
namespace Conjectures.Brockhaus
noncomputable section

def Used (n m : ℕ) : Prop := m∈tab (n-1)
def candidates (n : ℕ) : Set ℕ := {m | 0 < m ∧ ¬Used n m ∧ band m≠band (b n)}

@[simp] theorem tab_length (n : ℕ) : (tab n).length=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab,ih]

theorem tab_step {n : ℕ} (hn : 0 < n) : tab n=tab (n-1)++[sInf (candidates n)] := by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rfl

theorem b_step {n : ℕ} (hn : 0 < n) : b (n+1)=sInf (candidates n) := by
  change (tab n).getD n 0=_
  rw [tab_step hn,List.getD_append_right]
  · simp [show n-(n-1+1)=0 by omega,List.getD]
  · simp; omega

theorem used_step {n : ℕ} (hn : 0 < n) (m : ℕ) : Used (n+1) m ↔ Used n m ∨ m=b (n+1) := by
  change m∈tab n ↔ _
  rw [tab_step hn,b_step hn]
  simp [Used]

theorem choose_min {n v : ℕ} (hn : 0 < n) (hv : v∈candidates n)
    (hl : ∀ m∈candidates n,v ≤ m) : b (n+1)=v := by
  rw [b_step hn]
  exact IsLeast.csInf_eq ⟨hv,hl⟩

def Closed (f : ℕ) := b f=f ∧ ∀ m, Used f m ↔ 0 < m ∧ m ≤ f

def Stage (j t : ℕ) : Prop :=
  b (point j+2*t)=point j+t ∧ ∀ m, Used (point j+2*t) m ↔
    (0 < m ∧ m ≤ point j+t) ∨ (boundary (j+1) ≤ m ∧ m < boundary (j+1)+t)

theorem stage_zero {j : ℕ} (hc : Closed (point j)) : Stage j 0 := by
  refine ⟨by simpa using hc.1,fun m => ?_⟩
  simpa only [Nat.mul_zero,Nat.add_zero] using ((hc.2 m).trans (by omega))

theorem low_band {j t : ℕ} (ht : t ≤ gap j) : band (point j+t)=j := by
  apply band_of_bounds
  · have:=(point_bounds j).1;omega
  · have:=gap_eq j; omega

theorem high_band {j t : ℕ} (ht : t ≤ gap j) : band (boundary (j+1)+t)=(j+1:ℕ) := by
  apply band_of_bounds
  · omega
  · have hg:=gap_eq j
    have hq:=end_eq j
    have hb:=(point_bounds (j+1)).2
    omega

theorem next_high {j t : ℕ} (ht : t ≤ gap j) (hs : Stage j t) :
    b (point j+2*t+1)=boundary (j+1)+t := by
  have hg:=gap_eq j
  have hp:=point_pos j
  have hb:=boundary_pos (j+1)
  have hdiff : band (boundary (j+1)+t)≠band (b (point j+2*t)) := by
    rw [hs.1,high_band ht,low_band ht]; push_cast; omega
  apply choose_min (by omega)
  · exact ⟨by omega,fun h => by have:=(hs.2 _).mp h; omega,hdiff⟩
  · rintro m ⟨hm,hu,hd⟩
    by_contra! hlt
    have hfree:=mt (hs.2 m).mpr hu
    have hlo : point j+t < m := by omega
    have hhi : m < boundary (j+1) := by omega
    have hmBand:=band_of_bounds (j:=j) (n:=m) (by have:=(point_bounds j).1;omega) hhi
    exact hd (by rw [hs.1,low_band ht,hmBand])

theorem high_used {j t : ℕ} (ht : t ≤ gap j) (hs : Stage j t) (m : ℕ) :
    Used (point j+2*t+1) m ↔ (0 < m ∧ m ≤ point j+t) ∨
      (boundary (j+1) ≤ m ∧ m < boundary (j+1)+t+1) := by
  rw [used_step (by have:=point_pos j;omega),hs.2,next_high ht hs]
  omega

theorem stage_succ {j t : ℕ} (ht : t < gap j) (hs : Stage j t) : Stage j (t+1) := by
  have hp:=point_pos j
  have hg:=gap_eq j
  have hh:=next_high ht.le hs
  have he : point j+2*(t+1)=point j+2*t+1+1 := by omega
  have low : b (point j+2*t+1+1)=point j+(t+1) := by
    apply choose_min (by omega)
    · refine ⟨by omega,fun h => ?_,?_⟩
      · have:=(high_used ht.le hs _).mp h;omega
      · rw [hh,high_band ht.le,low_band (show t+1 ≤ gap j by omega)];push_cast;omega
    · rintro m ⟨hm,hu,_⟩
      have hz:=mt (high_used ht.le hs m).mpr hu
      omega
  refine ⟨he ▸ low,?_⟩
  intro m
  rw [he,used_step (by omega),high_used ht.le hs,low]
  omega

theorem all_stages {j : ℕ} (hc : Closed (point j)) (t : ℕ) (ht : t ≤ gap j) : Stage j t := by
  induction t with
  | zero => exact stage_zero hc
  | succ t ih => exact stage_succ (by omega) (ih (by omega))

theorem closed_succ {j : ℕ} (hc : Closed (point j)) : Closed (point (j+1)) := by
  have hs:=all_stages hc (gap j) le_rfl
  have hg:=gap_eq j
  have he:=end_eq j
  have hh:=next_high le_rfl hs
  refine ⟨by rw [← he];omega,?_⟩
  intro m
  rw [← he,high_used le_rfl hs]
  omega

theorem closed_point (j : ℕ) : Closed (point j) := by
  induction j with
  | zero => change b 1=1 ∧ ∀ m, m∈[1] ↔ 0 < m ∧ m ≤ 1
            exact ⟨rfl,fun m => by simp;omega⟩
  | succ j ih => exact closed_succ ih

end
end Conjectures.Brockhaus

/-! # Exhaustion of the fixed points

In a block the even-offset entries are F+t. The odd-offset entries are B+t,
where B is the start of the next logarithmic interval. Equality with the
position occurs only at the two endpoints. -/
namespace Conjectures.Brockhaus
noncomputable section

theorem no_interior {j n : ℕ} (lo : point j < n) (hi : n < point (j+1)) : b n≠n := by
  intro h
  let t:=(n-point j)/2
  have he:=end_eq j
  have hg:=gap_eq j
  have ht : t ≤ gap j := by dsimp [t];omega
  have hs:=all_stages (closed_point j) t ht
  have cases' : n=point j+2*t ∨ n=point j+2*t+1 := by dsimp [t];omega
  rcases cases' with heven|hodd
  · rw [heven,hs.1] at h;omega
  · rw [hodd,next_high ht hs] at h;omega

theorem exhausted (j n : ℕ) (hn : n∈fixedPts) (hb : n ≤ point j) : n∈Set.range point := by
  obtain ⟨hp,hf⟩:=hn
  induction j with
  | zero =>
    change n ≤ 1 at hb
    exact ⟨0,by change 1=n; omega⟩
  | succ j ih =>
    by_cases h : n ≤ point j
    · exact ih h
    · by_cases e : n=point (j+1)
      · exact ⟨_,e.symm⟩
      · exact (no_interior (j:=j) (by omega) (by omega) hf).elim

theorem fixed_range : fixedPts=Set.range point := by
  ext n
  constructor
  · intro hn
    exact exhausted n n hn (point_strict.id_le n)
  · rintro ⟨j,rfl⟩
    exact ⟨point_pos j,(closed_point j).1⟩

theorem fixed_infinite : fixedPts.Infinite := by
  rw [fixed_range]
  exact Set.infinite_range_of_injective point_strict.injective

theorem enumerated (j : ℕ) : a (j+1)=point j := by
  have inside (n : ℕ) : point n∈fixedPts := fixed_range ▸ Set.mem_range_self n
  have h:=Nat.nth_comp_of_strictMono (p:=fun n => n∈fixedPts) (n:=j) point_strict
    (fun n hn => fixed_range ▸ hn) (fun hf => (fixed_infinite hf).elim)
  have total : (fun i => point i∈fixedPts)=(fun _ : ℕ => True) :=
    funext (fun i => propext ⟨fun _ => trivial,fun _ => inside i⟩)
  rw [total,Nat.nth_true] at h
  exact h.symm

end
end Conjectures.Brockhaus

/-! # A114726 · Fixed points of the logarithmic greedy permutation

Brockhaus conjectured that these fixed points are infinite and consecutive
points have limiting ratio e. Their exact recurrence differs from the
corresponding exponential solution by a rounding error of at most one
at each step. The total error through step j is consequently at most j+1,
which is negligible compared with exp(j).

Sources: https://oeis.org/A114726 and https://oeis.org/A114650
-/
namespace Conjectures.Brockhaus
open Filter
open scoped Topology
noncomputable section

def leading : ℝ := 2*Real.exp 1/(Real.exp 1+1)

theorem leading_pos : 0 < leading := by unfold leading; positivity
theorem leading_eq : leading*(Real.exp 1+1)=2*Real.exp 1 :=
  div_mul_cancel₀ _ (by positivity)

theorem exact_trend (j : ℕ) :
    leading*Real.exp ((j+1:ℕ):ℝ)+leading*Real.exp (j:ℝ)=2*Real.exp ((j+1:ℕ):ℝ) := by
  rw [exp_step]
  linear_combination Real.exp (j:ℝ)*leading_eq

theorem point_error (j : ℕ) : |(point j:ℝ)-leading*Real.exp (j:ℝ)|≤j+1 := by
  induction j with
  | zero =>
    simp only [point,Nat.cast_one,Nat.cast_zero,Real.exp_zero,mul_one,zero_add,abs_le]
    have hp:=leading_pos
    have ht : leading < 2 := by
      unfold leading
      apply (div_lt_iff₀ (by positivity)).mpr
      linarith
    constructor <;> linarith
  | succ j ih =>
    have he : (point (j+1):ℝ)+(point j:ℝ)+1=2*(boundary (j+1):ℝ) := by
      exact_mod_cast point_succ j
    have hlo : Real.exp ((j+1:ℕ):ℝ) ≤ (boundary (j+1):ℝ) := Nat.le_ceil _
    have hhi : (boundary (j+1):ℝ) < Real.exp ((j+1:ℕ):ℝ)+1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have ha:=exact_trend j
    rw [abs_le] at ih ⊢
    push_cast at *
    constructor <;> linarith

theorem exp_power (j : ℕ) : Real.exp (j:ℝ)=Real.exp 1^j := by
  simpa using Real.exp_nat_mul 1 j

def normalized (j : ℕ) := (point j:ℝ)/(Real.exp 1)^j

theorem normalized_limit : Tendsto normalized atTop (𝓝 leading) := by
  have hr : 1 < Real.exp 1 := by linarith [Real.exp_one_gt_two]
  have h1:=tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  have h0:=tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  have bound : Tendsto (fun j : ℕ => ((j:ℝ)+1)/Real.exp 1^j) atTop (𝓝 0) := by
    simpa only [add_div,pow_one,pow_zero,zero_add] using h1.add h0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) bound
  have hp : 0 < Real.exp 1^j := pow_pos (Real.exp_pos _) _
  have he:=point_error j
  rw [exp_power] at he
  rw [Real.norm_eq_abs]
  change |(point j:ℝ)/Real.exp 1^j-leading|≤_
  rw [show (point j:ℝ)/Real.exp 1^j-leading=((point j:ℝ)-leading*Real.exp 1^j)/Real.exp 1^j by
    field_simp,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right he hp.le

theorem consecutive_limit : Tendsto (fun j : ℕ => (point (j+1):ℝ)/(point j:ℝ)) atTop (𝓝 (Real.exp 1)) := by
  have hn:=normalized_limit
  have hs : Tendsto (fun j : ℕ => normalized (j+1)) atTop (𝓝 leading) :=
    hn.comp (tendsto_add_atTop_nat 1)
  have h:=(hs.div hn leading_pos.ne').const_mul (Real.exp 1)
  rw [div_self leading_pos.ne',mul_one] at h
  apply h.congr'
  filter_upwards with j
  have hp : (point j:ℝ)≠0 := by exact_mod_cast (point_pos j).ne'
  have he := (Real.exp_pos 1).ne'
  change Real.exp 1*(normalized (j+1)/normalized j)=_
  unfold normalized
  rw [pow_succ]
  field_simp

theorem brockhaus_fixed_points : fixedPts.Infinite ∧
    Tendsto (fun k : ℕ => (a (k+1):ℝ)/(a k:ℝ)) atTop (𝓝 (Real.exp 1)) := by
  refine ⟨fixed_infinite,(tendsto_add_atTop_iff_nat 1).mp ?_⟩
  simpa only [enumerated] using consecutive_limit

end
end Conjectures.Brockhaus

theorem OMA.solution : type_of% @OMA.S_oeis_a114726.main := Conjectures.Brockhaus.brockhaus_fixed_points
