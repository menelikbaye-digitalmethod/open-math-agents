import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1
import Mathlib

-- Credit: @Acelogic
-- The spectral weights use the odd-cycle representation of Lovász.

/-!
Lovasz's 1979 theorem: the Shannon capacity of an odd cycle is at most the Lovasz number of that
cycle. The witnessing matrix is the cycle circulant. Its Fourier weights are nonnegative, so the
matrix is a sum of squares, and the strong-power bound keeps only the constant mode.
-/

noncomputable section

namespace ShannonOddCycle

open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators

private abbrev len (k : ℕ) : ℕ := 2 * k + 1

private noncomputable abbrev ccos (k : ℕ) : ℝ :=
  Real.cos (Real.pi / (len k : ℝ))

private noncomputable abbrev theta (k : ℕ) : ℝ :=
  lovaszThetaOddCycle (len k)

private noncomputable def weight (k : ℕ) (r : Fin (len k)) : ℝ :=
  theta k / (len k : ℝ) *
    (1 + Real.cos (2 * Real.pi * (r.val : ℝ) / (len k : ℝ)) / ccos k)

private lemma len_ge_three {k : ℕ} (hk : 1 ≤ k) : 3 ≤ len k := by
  have : 3 ≤ 2 * k + 1 := by omega
  simpa [len] using this

private lemma len_pos_real {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < len k := by
  exact_mod_cast (show 0 < len k from by have := len_ge_three hk; omega)

private lemma ccos_pos {k : ℕ} (hk : 1 ≤ k) : 0 < ccos k := by
  unfold ccos
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · exact lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2)))
      (div_pos Real.pi_pos (len_pos_real hk))
  · rw [div_lt_div_iff₀ (len_pos_real hk) (by positivity : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) < len k := by
      have : (2 : ℕ) < len k := by have := len_ge_three hk; omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]

private lemma theta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < theta k := by
  unfold theta lovaszThetaOddCycle
  have hc : 0 < Real.cos (Real.pi / (len k : ℝ)) := by simpa [ccos] using ccos_pos hk
  exact div_pos (mul_pos (len_pos_real hk) hc) (by linarith)

end ShannonOddCycle

namespace SevenCycleFourier
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 ShannonOddCycle
open scoped BigOperators
noncomputable section
def theta := lovaszThetaOddCycle 7
theorem theta_pos : 0<theta := ShannonOddCycle.theta_pos (k:=3) (by decide)
end
end SevenCycleFourier


namespace SevenCycleDual
open Finset ComplexConjugate
open scoped BigOperators
noncomputable section

abbrev Letter := ZMod 7
abbrev Block (n : ℕ) := Fin n → Letter
abbrev ch : AddChar Letter ℂ := ZMod.stdAddChar
def c : ℝ := Real.cos (Real.pi / 7)
def w (r : Letter) : ℝ := (c + (ch r).re) / (1+c)

theorem c_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem ch_neg (r : Letter) : ch (-r) = conj (ch r) := by
  change ((ZMod.toCircle (-r) : Circle) : ℂ) = _
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

theorem ch_re (r : Letter) : (ch r).re = Real.cos (2*Real.pi*r.val/7) := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  congr 1
  ring

theorem w_neg (r : Letter) : w (-r)=w r := by simp [w,ch_neg]
theorem w_zero : w 0=1 := by
  have h := c_pos
  simp [w,add_comm c,show 1+c≠0 by linarith]
theorem w_nonneg (r : Letter) : 0 ≤ w r := by
  have short (a : Letter) (ha : a.val ≤ 3) : 0 ≤ w a := by
    have bound : (a.val:ℝ) ≤ 3 := by exact_mod_cast ha
    have le := Real.cos_le_cos_of_nonneg_of_le_pi (x:=2*Real.pi*a.val/7)
      (y:=Real.pi-Real.pi/7) (by positivity) (by linarith [Real.pi_pos])
      (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr bound)])
    rw [Real.cos_pi_sub] at le
    unfold w
    rw [ch_re]
    apply div_nonneg _ (by linarith [c_pos])
    unfold c
    linarith
  have halves : ∀ a : Letter, a.val≤3 ∨ (-a).val≤3 := by decide +kernel
  rcases halves r with h|h
  · exact short r h
  · rw [←w_neg]; exact short (-r) h

private theorem charSum (t : Letter) :
    ∑ r : Letter,ch (t*r)=if t=0 then (7:ℂ) else 0 := by
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 7 h)

def kernel (x : Letter) : ℂ := ∑ r : Letter,(w r:ℂ)*ch (r*x)

theorem kernel_eval (x : Letter) :
    (2*(1+c):ℂ) * kernel x =
    2*(c:ℂ)*(if x=0 then 7 else 0) + (if x+1=0 then 7 else 0) + (if x-1=0 then 7 else 0) := by
  unfold kernel
  rw [mul_sum]
  have term (r : Letter) :
      (2*(1+c):ℂ)*((w r:ℂ)*ch (r*x)) =
       2*(c:ℂ)*ch (x*r) + ch ((x+1)*r) + ch ((x-1)*r) := by
    have h : (1+(c:ℂ)) ≠ 0 := by exact_mod_cast show (1:ℝ)+c≠0 by linarith [c_pos]
    have hpair := Complex.add_conj (ch r)
    rw [← ch_neg] at hpair
    push_cast at hpair
    rw [add_mul,sub_mul,sub_eq_add_neg,one_mul,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,mul_comm r x]
    unfold w
    push_cast
    field_simp
    linear_combination -(ch (x*r))*hpair
  simp_rw [term]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,charSum,charSum,charSum]

theorem kernel_zero : kernel 0=(SevenCycleFourier.theta:ℂ) := by
  have h := kernel_eval 0
  simp [show (1:Letter)≠0 by decide, show (-1:Letter)≠0 by decide] at h
  change kernel 0 = ((7*c/(1+c):ℝ):ℂ)
  push_cast
  have nz : (1+(c:ℂ))≠0 := by exact_mod_cast show (1:ℝ)+c≠0 by linarith [c_pos]
  field_simp
  linear_combination h/2

theorem kernel_far (x : Letter) (a : x≠0) (b : x≠1) (d : x≠ -1) : kernel x=0 := by
  have h := kernel_eval x
  have p : x+1≠0 := by simpa only [ne_eq,add_eq_zero_iff_eq_neg] using d
  have m : x-1≠0 := sub_ne_zero.mpr b
  simp [a,p,m] at h
  exact h.resolve_left (by exact_mod_cast show 1+c≠0 by linarith [c_pos])

end
end SevenCycleDual



namespace SevenCycleDual
open Finset ComplexConjugate SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

def mass {n : ℕ} (s : Block n) : ℝ := ∏ i,w (s i)
def tone {n : ℕ} (s x : Block n) : ℂ := ∏ i,ch (s i*x i)
def amplitude {n : ℕ} (C : Finset (Block n)) (s : Block n) : ℂ := ∑ x∈C,tone s x

theorem mass_nonneg {n : ℕ} (s : Block n) : 0 ≤ mass s :=
  prod_nonneg fun i _ => w_nonneg (s i)

end
end SevenCycleDual



namespace SevenCycleParity
open Finset SevenCycleDual ComplexConjugate
open scoped BigOperators
noncomputable section

theorem tone_difference {m : ℕ} (s x y : Block m) :
    tone s (x-y)=tone s x*conj (tone s y) := by
  unfold tone
  rw [map_prod,←prod_mul_distrib]
  apply prod_congr rfl; intro i _
  rw [Pi.sub_apply,mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,ch_neg]

end
end SevenCycleParity


open Polynomial OMA.S_itp_shannon_capacity_c7

namespace SevenCycleQuantitative
noncomputable section

def cubic (R : Type*) [CommRing R] : R[X] :=
  X^3 + C 7 * X^2 - C 49 * X + C 49

theorem theta_cubic : (cubic ℝ).eval (lovaszThetaOddCycle 7) = 0 := by
  let x := Real.pi / 7
  let c := Real.cos x
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by dsimp [x]; linarith [Real.pi_pos],
    by dsimp [x]; linarith [Real.pi_pos]⟩
  have h : Real.cos (3*x) = -Real.cos (2*(2*x)) := by
    rw [show 3*x=Real.pi-2*(2*x) by dsimp [x]; ring, Real.cos_pi_sub]
  rw [Real.cos_three_mul,Real.cos_two_mul,Real.cos_two_mul] at h
  have product : (c+1)*(8*c^3-4*c^2-4*c+1)=0 := by
    dsimp [c]
    linear_combination h
  have root := (mul_eq_zero.mp product).resolve_left (by linarith)
  simp only [cubic,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C]
  change (7*c/(1+c))^3+7*(7*c/(1+c))^2-49*(7*c/(1+c))+49=0
  field_simp
  linear_combination 49*root

end
end SevenCycleQuantitative



namespace SevenCycleDual
open Finset SimpleGraph Polynomial OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open SevenCycleFourier (theta)

theorem theta_interval : 331/100 < theta ∧ theta < 83/25 := by
  have cubic := SevenCycleQuantitative.theta_cubic
  simp only [SevenCycleQuantitative.cubic,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at cubic
  change theta^3+7*theta^2-49*theta+49=0 at cubic
  have cosLower := Real.cos_le_cos_of_nonneg_of_le_pi
    (x:=Real.pi/7) (y:=Real.pi/6) (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at cosLower
  have low : 3 ≤ theta := by
    change 3 ≤ 7*c/(1+c)
    rw [le_div_iff₀ (by linarith [c_pos])]
    change Real.sqrt 3 / 2 ≤ c at cosLower
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sqrt_nonneg 3]
  constructor
  · by_contra! h
    have b : 0 ≤ theta^2+(331/100)*theta+(331/100)^2+7*(theta+331/100)-49 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) low 2]
    nlinarith only [cubic,mul_nonneg (sub_nonneg.mpr h) b]
  · by_contra! h
    have b : 0 ≤ theta^2+(83/25)*theta+(83/25)^2+7*(theta+83/25)-49 := by
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) low 2]
    nlinarith only [cubic,mul_nonneg (sub_nonneg.mpr h) b]

def dot {n : ℕ} (s x : Block n) : Letter := ∑ i,s i*x i

theorem tone_dot {n : ℕ} (s x : Block n) : tone s x=ch (dot s x) := by
  have eq (T : Finset (Fin n)) : ∏ i∈T,ch (s i*x i)=ch (∑ i∈T,s i*x i) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T h ih => rw [prod_insert h,sum_insert h,AddChar.map_add_eq_mul,ih]
  exact eq univ

theorem constant_amplitude {n : ℕ} (C : Finset (Block n)) (s : Block n) (b : Letter)
    (h : ∀ x∈C,dot s x=b) :
    Complex.normSq (amplitude C s)=(C.card:ℝ)^2 := by
  have equal : amplitude C s=(C.card:ℂ)*ch b := by
    unfold amplitude
    calc _ = ∑ _x∈C,ch b := sum_congr rfl fun x hx => by rw [tone_dot,h x hx]
         _ = _ := by simp
  rw [equal,map_mul,ZMod.stdAddChar_apply,Circle.normSq_coe,mul_one]
  simp [Complex.normSq_apply,pow_two]

end
end SevenCycleDual



namespace SevenCycleRobust
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators Topology
noncomputable section
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def separating {d : ℕ} (G : SimpleGraph V) (x y : Fin d→V) : Finset (Fin d) :=
  univ.filter fun i=>x i≠y i ∧ ¬G.Adj (x i) (y i)

def robust {d : ℕ} (G : SimpleGraph V) (r : ℕ) (C : Finset (Fin d→V)) : Prop :=
  ∀ x∈C,∀ y∈C,x ≠ y → r < (separating G x y).card


end
end SevenCycleRobust


namespace SevenCycleRobust
open Finset SevenCycleDual SevenCycleFourier SevenCycleParity SimpleGraph ComplexConjugate OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open Classical

private theorem sep_at {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : Fin n→V} {i : Fin n} (h : i∈separating G x y) : x i≠y i ∧ ¬G.Adj (x i) (y i) :=
  (mem_filter.mp h).2

theorem sum_weight : (∑ a : Letter,w a)=theta := by
  have h:=kernel_zero
  simp [kernel] at h
  exact_mod_cast h

/-- Replace the Lovász weights in any erased set of coordinates. The entire
product-weighted Fourier second moment still factors exactly. -/
theorem spectral_marginal {n r : ℕ} (C : Finset (Block n)) (safe : robust (cycleGraph 7) r C)
    (T : Finset (Fin n)) (small : T.card≤r) (f : Fin n→Letter→ℝ)
    (base : ∀ i,i∉T → f i=w) :
    (∑ s : Block n,(∏ i,f i (s i))*Complex.normSq (amplitude C s)) =
      (C.card:ℝ)*∏ i,∑ a : Letter,f i a := by
  let k (i : Fin n) (z : Letter) := ∑ a : Letter,(f i a:ℂ)*ch (a*z)
  have expand' (x y : Block n) : (∏ i,k i (x i-y i)) =
      ∑ s : Block n,((∏ i,f i (s i):ℝ):ℂ)*(tone s x*conj (tone s y)) := by
    simp only [k,Fintype.prod_sum]
    apply sum_congr rfl; intro s _
    rw [prod_mul_distrib,←tone_difference]
    simp [tone,Pi.sub_apply]
  have far : ∀ a b : Fin 7,a≠b → ¬(cycleGraph 7).Adj a b → a-b≠0 ∧ a-b≠1 ∧ a-b≠ -1 := by decide +kernel
  have diagonal (x y : Block n) (hx : x∈C) (hy : y∈C) :
      (∏ i,k i (x i-y i)) = if x=y then ((∏ i,∑ a : Letter,f i a : ℝ):ℂ) else 0 := by
    by_cases eq : x=y
    · subst y; simp [k]
    · rw [if_neg eq]
      obtain ⟨i,inside,out⟩ : ∃ i,i∈separating (cycleGraph 7) x y ∧ i∉T := by
        by_contra! subset; exact (not_le.mpr (safe x hx y hy eq)) ((card_le_card subset).trans small)
      obtain ⟨ne,noedge⟩ := sep_at (V:=Fin 7) inside
      obtain ⟨zero,plus,minus⟩ := far _ _ ne noedge
      apply prod_eq_zero (mem_univ i)
      change (∑ a,(f i a:ℂ)*ch (a*(x i-y i)))=0
      rw [base i out]; exact kernel_far _ zero plus minus
  have all : (∑ x∈C,∑ y∈C,∏ i,k i (x i-y i))=(C.card:ℂ)*((∏ i,∑ a:Letter,f i a:ℝ):ℂ) := by
    calc _ = ∑ x∈C,∑ y∈C,if x=y then ((∏ i,∑ a : Letter,f i a : ℝ):ℂ) else 0 :=
           sum_congr rfl (fun x hx=>sum_congr rfl (fun y hy=>diagonal x y hx hy))
         _ = _ := by simp
  have regroup : (∑ x∈C,∑ y∈C,∏ i,k i (x i-y i)) =
      ∑ s : Block n,((∏ i,f i (s i):ℝ):ℂ)*(amplitude C s*conj (amplitude C s)) := by
    simp_rw [expand']
    calc _ = ∑ x∈C,∑ s : Block n,∑ y∈C,((∏ i,f i (s i):ℝ):ℂ)*(tone s x*conj (tone s y)) :=
           sum_congr rfl (fun x _=>sum_comm)
         _ = ∑ s : Block n,∑ x∈C,∑ y∈C,((∏ i,f i (s i):ℝ):ℂ)*(tone s x*conj (tone s y)) := sum_comm
         _ = _ := by
           apply sum_congr rfl; intro s _; simp only [amplitude,map_sum,sum_mul,mul_sum]; exact sum_comm
  have val := regroup.symm.trans all
  simp_rw [Complex.mul_conj] at val
  exact_mod_cast val

end
end SevenCycleRobust



namespace SevenCycleRobust
open Finset SevenCycleDual SevenCycleFourier SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open Classical

def zeroFeature (a : Letter) : ℝ := (if a=0 then theta else 0)-1
def erasureFeature (S : Finset (Fin n)) (s : Block n) : ℝ := ∏ i∈S,zeroFeature (s i)
def spectralPower (C : Finset (Block n)) (s : Block n) := mass s*Complex.normSq (amplitude C s)

theorem feature_mean : (∑ a : Letter,w a*zeroFeature a)=0 := by
  simp [zeroFeature,mul_sub,mul_ite,sum_sub_distrib,w_zero,sum_weight]

theorem feature_variance : (∑ a : Letter,w a*(zeroFeature a)^2)=theta*(theta-1) := by
  have e (a : Letter) : w a*(zeroFeature a)^2 =
      (theta-2)*(w a*zeroFeature a)+(theta-1)*w a := by
    by_cases z : a=0 <;> simp [zeroFeature,z] <;> ring
  simp_rw [e]; rw [sum_add_distrib,←mul_sum,←mul_sum,feature_mean,sum_weight]; ring

theorem erasure_orthogonal {n r : ℕ} (C : Finset (Block n)) (safe : robust (cycleGraph 7) r C)
    (S T : Finset (Fin n)) (small : (S∪T).card≤r) :
    (∑ s : Block n,spectralPower C s*(erasureFeature S s*erasureFeature T s)) =
      if S=T then (C.card:ℝ)*theta^n*(theta-1)^S.card else 0 := by
  let factor (S : Finset (Fin n)) (i : Fin n) (a : Letter) := if i∈S then zeroFeature a else 1
  let f (i : Fin n) (a : Letter) := w a*(factor S i a*factor T i a)
  have same (Q : Finset (Fin n)) (s : Block n) : (∏ i,factor Q i (s i))=erasureFeature Q s := by
    simp [factor,erasureFeature,prod_ite,filter_mem_eq_inter]
  have val (s : Block n) : spectralPower C s*(erasureFeature S s*erasureFeature T s)=
      (∏ i,f i (s i))*Complex.normSq (amplitude C s) := by
    simp only [spectralPower,f,prod_mul_distrib,same,mass]; ring
  simp_rw [val]
  rw [spectral_marginal C safe (S∪T) small f (by
    intro i hi; funext a
    obtain ⟨s,t⟩ := not_or.mp (fun h=>hi (mem_union.mpr h)); simp [f,factor,s,t])]
  by_cases eq : S=T
  · subst T; rw [if_pos rfl]
    have one (i : Fin n) : (∑ a : Letter,f i a)=theta*(if i∈S then theta-1 else 1) := by
      by_cases h : i∈S
      · simpa [f,factor,h,pow_two] using feature_variance
      · simp [f,factor,h,sum_weight]
    simp_rw [one]; rw [prod_mul_distrib]
    have onSet : (∏ i : Fin n,if i∈S then theta-1 else 1)=(theta-1)^S.card := by
      simp [prod_ite,filter_mem_eq_inter]
    rw [onSet]; simp [mul_assoc]
  · rw [if_neg eq]
    obtain ⟨i,diff⟩ : ∃ i,¬(i∈S ↔ i∈T) := by
      by_contra! every; exact eq (ext every)
    have zero : (∑ a : Letter,f i a)=0 := by
      by_cases s : i∈S <;> by_cases t : i∈T <;> simp_all [f,factor,feature_mean]
    rw [prod_eq_zero (mem_univ i) zero,mul_zero]

end
end SevenCycleRobust



namespace SevenCycleRobust
open Finset SevenCycleDual SevenCycleFourier SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section
open Classical

theorem weighted_support_bound {n r : ℕ} (C : Finset (Block n)) (safe : robust (cycleGraph 7) r C)
    (B : Finset (Finset (Fin n))) (empty : ∅∈B) (fits : ∀ S∈B,∀ T∈B,(S∪T).card≤r) :
    (C.card:ℝ)*(∑ S∈B,(theta-1)^S.card) ≤ theta^n := by
  let D := ∑ S∈B,(theta-1)^S.card
  let F (s : Block n) := ∑ S∈B,erasureFeature S s
  have positive : 0<theta-1 := by linarith [theta_interval.1]
  have dp : 0<D := by
    have h:=single_le_sum (f:=fun S : Finset (Fin n)=>(theta-1)^S.card)
      (fun S _=>pow_nonneg positive.le S.card) empty
    simpa [D] using (lt_of_lt_of_le (by simp : (0:ℝ)<(theta-1)^(∅:Finset (Fin n)).card) h)
  have atZero : F 0=D := by simp [F,D,erasureFeature,zeroFeature]
  have powerZero : spectralPower C 0=(C.card:ℝ)^2 := by
    simp [spectralPower,mass,w_zero,constant_amplitude C 0 0 (by simp [dot])]
  have nonneg (s : Block n) : 0 ≤ spectralPower C s :=
    mul_nonneg (mass_nonneg s) (Complex.normSq_nonneg _)
  have value : (∑ s : Block n,spectralPower C s*(F s)^2)=(C.card:ℝ)*theta^n*D := by
    calc _ = ∑ s : Block n,∑ S∈B,∑ T∈B,spectralPower C s*(erasureFeature S s*erasureFeature T s) := by
           simp only [F,pow_two,sum_mul,mul_sum]
           apply sum_congr rfl; intro s _; apply sum_congr rfl; intro S _
           apply sum_congr rfl; intro T _; ring
         _ = ∑ S∈B,∑ T∈B,∑ s : Block n,spectralPower C s*(erasureFeature S s*erasureFeature T s) := by
           rw [sum_comm]; exact sum_congr rfl (fun _ _=>sum_comm)
         _ = ∑ S∈B,∑ T∈B,if S=T then (C.card:ℝ)*theta^n*(theta-1)^S.card else 0 := by
           apply sum_congr rfl; intro S hS; apply sum_congr rfl; intro T hT
           exact erasure_orthogonal C safe S T (fits S hS T hT)
         _ = _ := by simp [D,mul_sum]
  have hpeak := single_le_sum (f:=fun s : Block n=>spectralPower C s*(F s)^2)
    (fun s _=>mul_nonneg (nonneg s) (sq_nonneg _)) (mem_univ (0:Block n))
  rw [atZero,powerZero,value] at hpeak
  by_cases emptyC : C.card=0
  · simp [emptyC,theta_pos.le]
  · have cpos : (0:ℝ)<C.card := by exact_mod_cast Nat.pos_of_ne_zero emptyC
    have product : ((C.card:ℝ)*D)*((C.card:ℝ)*D) ≤ ((C.card:ℝ)*D)*theta^n := by nlinarith only [hpeak]
    exact le_of_mul_le_mul_left product (mul_pos cpos dp)

/-- Exact binomial upper bound for a seven-cycle code surviving 2t erasures.
The weight per chosen coordinate is theta(C₇)−1. -/
theorem weighted_erasure_bound {n t : ℕ} (C : Finset (Block n)) (safe : robust (cycleGraph 7) (2*t) C) :
    (C.card:ℝ)*(∑ j∈range (t+1),(n.choose j:ℝ)*(theta-1)^j) ≤ theta^n := by
  let B := (univ : Finset (Finset (Fin n))).filter fun S=>S.card≤t
  have bound:= weighted_support_bound C safe B (by simp [B]) (by
    intro S hs T ht
    have a := (mem_filter.mp hs).2; have b := (mem_filter.mp ht).2
    exact (card_union_le S T).trans (by omega))
  have maps (S) (hs : S∈B) : S.card∈range (t+1) := mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)
  have eq : (∑ S∈B,(theta-1)^S.card)=∑ j∈range (t+1),(n.choose j:ℝ)*(theta-1)^j := by
    rw [←sum_fiberwise_of_maps_to maps]
    apply sum_congr rfl; intro j hj
    have fiber : B.filter (fun S=>S.card=j)=(univ:Finset (Fin n)).powersetCard j := by
      ext S; have small : j≤t := Nat.le_of_lt_succ (mem_range.mp hj)
      simp [B,mem_powersetCard]; omega
    calc _ = ∑ _S∈B.filter (fun S=>S.card=j),(theta-1)^j := by
           apply sum_congr rfl; intro S hs; rw [(mem_filter.mp hs).2]
         _ = _ := by simp [fiber]
  rwa [←eq]

end
end SevenCycleRobust



namespace SevenCycleRobust
open Finset Polynomial SevenCycleDual SevenCycleFourier SimpleGraph OMA.S_itp_shannon_capacity_c7
noncomputable section

theorem theta_decimal_window : 331766/100000 < theta ∧ theta < 331767/100000 := by
  have cubic := SevenCycleQuantitative.theta_cubic
  simp only [SevenCycleQuantitative.cubic,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C] at cubic
  change theta^3+7*theta^2-49*theta+49=0 at cubic
  have t : 3≤theta := by linarith [theta_interval.1]
  have coeff (q : ℝ) (lo : 3≤q) : 0≤theta^2+theta*q+q^2+7*(theta+q)-49 := by
    nlinarith only [sq_nonneg (theta-3),sq_nonneg (q-3),mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr lo),lo,t]
  constructor
  · by_contra! bad
    have k:=coeff (331766/100000) (by norm_num)
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad) k,cubic]
  · by_contra! bad
    have k:=coeff (331767/100000) (by norm_num)
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad) k,cubic]

end
end SevenCycleRobust



namespace SevenCycleRobust
open Finset SevenCycleFourier SevenCycleDual SimpleGraph OMA.S_itp_shannon_capacity_c7
open scoped BigOperators
noncomputable section

private theorem block_choose (m h k : ℕ) : (m.choose h)^k ≤ (m*k).choose (h*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.add_choose_eq]
    apply (Nat.mul_le_mul_right _ ih).trans
    exact single_le_sum (f:=fun ij : ℕ×ℕ=>(m*k).choose ij.1*m.choose ij.2)
      (fun _ _=>Nat.zero_le _) (show (h*k,h)∈antidiagonal (h*k+h) by simp)

private theorem decimal_block :
    (331767/100000:ℝ)^2000 < (3257/1000:ℝ)^2000*(Nat.choose 2000 5:ℝ)*(231766/100000:ℝ)^5 := by
  have exactInt : (331767:ℕ)^2000 * 1000^2000 * 100000^5 <
      3257^2000 * (2000:ℕ).choose 5 * 231766^5 * 100000^2000 := by decide +kernel
  have h : (331767:ℝ)^2000 * 1000^2000 * 100000^5 <
      3257^2000 * (Nat.choose 2000 5:ℝ) * 231766^5 * 100000^2000 := by exact_mod_cast exactInt
  have divide (a b c d u v w : ℝ) (hu : 0<u) (hv : 0<v) (hw : 0<w)
      (h : a*v*w<b*c*d*u) : a/u<b/v*c*(d/w) := by
    have eq : b/v*c*(d/w)=(b*c*d)/(v*w) := by field_simp
    rw [eq,div_lt_div_iff₀ hu (mul_pos hv hw)]; nlinarith only [h]
  simp only [div_pow]
  exact divide _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) h

private theorem block_rate {n k : ℕ} (positive : 0<k) (fits : 2000*k≤n) (C : Finset (Block n))
    (safe : robust (cycleGraph 7) (10*k) C) : (C.card:ℝ)<theta^(n-2000*k)*(3257/1000:ℝ)^(2000*k) := by
  let z:=theta-1
  have zp : 0<z := by dsimp [z]; linarith [theta_interval.1]
  let V : ℝ := (Nat.choose 2000 5:ℝ)*z^5
  have vp : 0<V := mul_pos (by exact_mod_cast Nat.choose_pos (by decide : 5≤2000)) (pow_pos zp _)
  have bound := weighted_erasure_bound (t:=5*k) C (by convert safe using 1 <;> ring_nf)
  have choose : ((Nat.choose 2000 5:ℕ):ℝ)^k ≤ (Nat.choose n (5*k):ℝ) := by
    exact_mod_cast (block_choose 2000 5 k).trans (Nat.choose_le_choose (5*k) fits)
  have vol : V^k ≤ ∑ j∈range (5*k+1),(Nat.choose n j:ℝ)*z^j := by
    rw [show V=(Nat.choose 2000 5:ℝ)*z^5 from rfl,mul_pow,←pow_mul]
    apply (mul_le_mul_of_nonneg_right choose (pow_nonneg zp.le _)).trans
    exact single_le_sum (f:=fun j=>(Nat.choose n j:ℝ)*z^j)
      (fun j _=>mul_nonneg (by positivity) (pow_nonneg zp.le _)) (by simp)
  have zlo : 231766/100000≤z := by dsimp [z]; linarith [theta_decimal_window.1]
  have numerical : theta^2000 < (3257/1000:ℝ)^2000*V := by
    apply (pow_le_pow_left₀ theta_pos.le theta_decimal_window.2.le _).trans_lt
    apply decimal_block.trans_le; dsimp [V]; rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) zlo _) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) 2000)
  have last := pow_lt_pow_left₀ numerical (pow_nonneg theta_pos.le _) positive.ne'
  rw [mul_pow,←pow_mul,←pow_mul] at last
  have cap : (C.card:ℝ)*V^k ≤ theta^n :=
    (mul_le_mul_of_nonneg_left vol (by positivity : (0:ℝ)≤C.card)).trans bound
  have split : theta^n=theta^(n-2000*k)*theta^(2000*k) := by rw [←pow_add,Nat.sub_add_cancel fits]
  rw [split] at cap
  have result := cap.trans_lt (mul_lt_mul_of_pos_left last (pow_pos theta_pos _))
  rw [←mul_assoc] at result; exact lt_of_mul_lt_mul_right result (pow_nonneg vp.le _)

/-- At any multiple of 2000 coordinates, tolerance of one erased input in
every 200 puts the code rate below 3.257. -/
theorem half_percent_ceiling (k : ℕ) (positive : 0<k) (C : Finset (Block (2000*k)))
    (safe : robust (cycleGraph 7) (10*k) C) : (C.card:ℝ)<(3257/1000:ℝ)^(2000*k) := by
  simpa using block_rate positive le_rfl C safe

end
end SevenCycleRobust

namespace SevenCycleSubmission
open Finset SimpleGraph SevenCycleFourier SevenCycleDual OMA.S_itp_shannon_capacity_c7 SevenCycleRobust

theorem separation_reserve : 3*(3257/1000:ℝ)^2000 ≤ (32588/10000:ℝ)^2000 := by
  have i : 3*(32570:ℕ)^2000 ≤ 32588^2000 := by decide +kernel
  have h : 3*(32570:ℝ)^2000 ≤ 32588^2000 := by exact_mod_cast i
  rw [show (3257/1000:ℝ)=32570/10000 by norm_num, div_pow,div_pow,←mul_div_assoc]
  exact (div_le_div_iff_of_pos_right (by positivity)).mpr h

theorem reserve {n : ℕ} (divides : 2000∣n) (large : 2000≤n) (B : Finset (Fin n → Fin 7))
    (sep : robust (cycleGraph 7) (n/200) B) :
    (3:ℝ)^(n/2000)*B.card≤(32588/10000:ℝ)^n := by
  obtain ⟨k,rfl⟩:=divides
  have hk : 0<k := by omega
  have div200 : 2000*k/200=10*k := by omega
  have div2000 : 2000*k/2000=k := by omega
  rw [div200] at sep
  rw [div2000]
  have upper:=half_percent_ceiling k hk B sep
  have ratio:=pow_le_pow_left₀ (by positivity : (0:ℝ)≤3*(3257/1000:ℝ)^2000) separation_reserve k
  rw [mul_pow,←pow_mul,←pow_mul] at ratio
  exact (mul_le_mul_of_nonneg_left upper.le (by positivity)).trans ratio
end SevenCycleSubmission

theorem OMA.solution : OMA.R_itp_shannon_capacity_c7_R2_H1_R1.H1 := by
  refine ⟨32588/10000,by norm_num,?_,?_⟩
  · have h:=SevenCycleDual.theta_interval.1
    change (32588/10000:ℝ)<SevenCycleFourier.theta
    linarith
  · intro n divides large B sep
    apply SevenCycleSubmission.reserve divides large B
    intro x hx y hy ne
    have eq : SevenCycleRobust.separating (SimpleGraph.cycleGraph 7) x y =
        (Finset.univ.filter (fun i => x i≠y i ∧ ¬(SimpleGraph.cycleGraph 7).Adj (x i) (y i))) := by
      ext i; simp [SevenCycleRobust.separating]
    rw [eq]; exact sep x hx y hy ne
