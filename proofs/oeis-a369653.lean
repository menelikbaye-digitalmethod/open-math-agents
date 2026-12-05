import OMAStatements.S_oeis_a369653
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.ZMod.Basic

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

end Conjectures.FactorialAverages

/-! # Arithmetic differentiation of primorial-base encodings

The digits of n have radices 2, 3, 5, … . Interpret each digit as the
exponent of its corresponding prime. The two coordinates below evaluate
this product and its arithmetic derivative by the ordinary product rule.
-/
namespace Conjectures.PrimorialDerivative
noncomputable section

export OMA.S_oeis_a369653 (primeAt prepend jet)

theorem isPrime (i : ℕ) : (primeAt i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

def score (i n : ℕ) : ZMod 3 :=
  if h : n=0 then 0 else
    (primeAt i:ZMod 3)*(n % primeAt i:ℕ) + score (i+1) (n / primeAt i)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (isPrime i).one_lt

theorem jet_step (i n : ℕ) : jet i n =
    prepend (primeAt i) (n % primeAt i) (jet (i+1) (n / primeAt i)) := by
  rw [jet]
  split
  · subst n;simp [jet,prepend]
  · rfl

theorem score_step (i n : ℕ) : score i n =
    (primeAt i:ZMod 3)*(n % primeAt i:ℕ) + score (i+1) (n / primeAt i) := by
  rw [score]
  split
  · subst n;simp [score]
  · rfl

theorem prime_unit {i : ℕ} (hi : 2 ≤ i) : (primeAt i:ZMod 3)≠0 := by
  have hm := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show 1 < i by omega)
  have hp : 3 < primeAt i := by simpa [primeAt,Nat.nth_prime_one_eq_three] using hm
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  rcases (Nat.dvd_prime (isPrime i)).mp h with h|h <;> omega

private theorem sq_one (a : ZMod 3) (h : a≠0) : a*a=1 := by
  exact (show ∀ a : ZMod 3, a≠0 → a*a=1 by decide) a h

theorem jet_mod {i n : ℕ} (hi : 2 ≤ i) :
    ((jet i n).1:ZMod 3)≠0 ∧ ((jet i n).2:ZMod 3)=(jet i n).1*score i n := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hn : n=0
    · subst n;simp [jet,score]
    have hp := prime_unit hi
    have hs := sq_one _ hp
    obtain ⟨h0,h1⟩ := ih (n/primeAt i) (Nat.div_lt_self (by omega) (isPrime i).one_lt)
      (i:=i+1) (by omega)
    rw [jet_step,score_step]
    dsimp [prepend]
    push_cast
    refine ⟨mul_ne_zero (pow_ne_zero _ hp) h0,?_⟩
    rw [h1]
    generalize n % primeAt i=e
    cases e with
    | zero => simp
    | succ e =>
      simp only [Nat.add_one_sub_one,Nat.cast_succ,pow_succ]
      linear_combination -((e:ZMod 3)+1)*(primeAt i:ZMod 3)^e*((jet (i+1) (n/primeAt i)).1:ZMod 3)*hs

export OMA.S_oeis_a369653 (characteristic)

def hit (a b : ZMod 3) : ℝ := if a=b then 1 else 0

theorem six (t : ℕ) (r : Fin 6) :
    characteristic (6*t+r.val) =
      if r.val=0 then hit (score 2 t) 0 else if r.val=1 then hit (score 2 t) 1
      else if 4 ≤ r.val then 1 else 0 := by
  have ⟨h0,h1⟩ := jet_mod (i:=2) (n:=t) (by decide)
  unfold characteristic hit
  simp only [←ZMod.natCast_eq_zero_iff]
  have h2 : (2:ZMod 3)=-1 := by decide
  have h3 : (3:ZMod 3)=0 := by decide
  have h6 : (6:ZMod 3)=0 := by decide
  have h9 : (9:ZMod 3)=0 := by decide
  have ee (v z : ZMod 3) (hv : v≠0) : v+2*(v*z)=0 ↔ z=1 := by
    rw [show v+2*(v*z)=v*(1-z) by rw [h2];ring]
    simp [hv,sub_eq_zero] <;> exact eq_comm
  fin_cases r <;> rw [jet_step 0,jet_step 1] <;>
    simp [primeAt,Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three,prepend,
      show 6*t = 2*(3*t) by omega,Nat.mul_add_div,Nat.mul_add_mod] <;>
    push_cast <;> simp [h1,h0,h3,h6,h9,ee,show (2:ZMod 3)≠0 by decide]

end
end Conjectures.PrimorialDerivative

/-! # Counting residues on a block of mixed-radix digits -/
namespace Conjectures.PrimorialDerivative
open Finset
noncomputable section

def width (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => primeAt i * width (i+1) h

theorem width_pos (i h : ℕ) : 0 < width i h := by
  induction h generalizing i with
  | zero => simp [width]
  | succ h ih => exact Nat.mul_pos (isPrime i).pos (ih _)

theorem score_split (i h t r : ℕ) (hr : r < width i h) :
    score i (width i h*t+r)=score i r+score (i+h) t := by
  induction h generalizing i t r with
  | zero =>
    have : r=0 := by simpa [width] using hr
    subst r;simp [width,show score i 0=0 by rw [score];simp]
  | succ h ih =>
    have hp := (isPrime i).pos
    have hdiv : r/primeAt i < width (i+1) h :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [width,mul_comm] using hr)
    rw [score_step i (width i (h+1)*t+r),score_step i r]
    simp only [width,Nat.mul_assoc,Nat.mul_add_mod,Nat.mul_add_div hp]
    rw [ih (i+1) t (r/primeAt i) hdiv]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,add_assoc]

theorem sum_blocks (f : ℕ → ℝ) (t w b : ℕ) :
    (∑ n∈range (b*w),f (t+n)) =
    ∑ c∈range b,∑ r∈range w,f (t+c*w+r) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    simp [Nat.add_assoc]

def centered (x a : ZMod 3) : ℝ := if x=a then 2 else -1

theorem centered_abs (x a : ZMod 3) : |centered x a| ≤ 2 := by
  unfold centered;split <;> norm_num

private theorem triple (u v a : ZMod 3) (hu : u≠0) :
    centered v a+centered (v+u) a+centered (v+2*u) a=0 := by
  let c (x y : ZMod 3) : ℤ := if x=y then 2 else -1
  have e : ∀ u v a : ZMod 3, u≠0 → c v a+c (v+u) a+c (v+2*u) a=0 := by decide
  have e' := congrArg (Int.cast (R:=ℝ)) (e u v a hu)
  push_cast [c] at e'
  exact e'

theorem bounded_sum {m : ℕ} (f : ℕ → ℝ) (B : ℝ) (h : ∀ j < m, |f j| ≤ B) :
    |∑ j∈range m,f j| ≤ m*B := by
  calc
    _ ≤ ∑ j∈range m, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j∈range m,B := sum_le_sum (fun j hj => h j (mem_range.mp hj))
    _ = _ := by simp

theorem radix_error (p : ℕ) (u v a : ZMod 3) (hu : u≠0) :
    |∑ d∈range p,centered (v+(d:ZMod 3)*u) a| ≤ 4 := by
  let f (d : ℕ) := centered (v+(d:ZMod 3)*u) a
  have e (b : ℕ) : ∑ r∈range 3,f (b*3+r)=0 := by
    simp [f,sum_range_succ,show (3:ZMod 3)=0 by decide,triple u v a hu]
  have b := sum_blocks f 0 3 (p/3)
  simp only [zero_add] at b
  simp only [e,sum_const_zero] at b
  change |∑ d∈range p,f d| ≤ 4
  conv_lhs => arg 1;rw [show p=p/3*3+p%3 by omega,sum_range_add,b,zero_add]
  have h := bounded_sum (m:=p%3) (fun j => f (p/3*3+j)) 2 (fun _ _ => centered_abs _ _)
  have hm : ((p%3:ℕ):ℝ) ≤ 2 := by exact_mod_cast (show p%3≤2 by omega)
  linarith

theorem full_error (i h c : ℕ) (hi : 2 ≤ i) (a : ZMod 3) :
    let w := width i h
    let p := primeAt (i+h)
    |∑ n∈range (p*w), centered (score i (c*(p*w)+n)) a| ≤ w*4 := by
  dsimp only
  let w := width i h
  let p := primeAt (i+h)
  have hp := (isPrime (i+h)).pos
  have hu := prime_unit (i:=i+h) (by omega)
  rw [sum_blocks (fun n => centered (score i n) a),sum_comm]
  apply bounded_sum
  intro r hr
  have transform (d : ℕ) (hd : d < p) :
      score i (c*(p*w)+d*w+r) =
      (score i r+score (i+h+1) c)+(d:ZMod 3)*(p:ZMod 3) := by
    rw [show c*(p*w)+d*w+r=w*(p*c+d)+r by ring,score_split _ _ _ _ hr,
      score_step (i+h) (p*c+d)]
    change _+((p:ZMod 3)*((p*c+d)%p:ℕ)+score (i+h+1) ((p*c+d)/p))=_
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hd,Nat.mul_add_div hp,Nat.div_eq_of_lt hd]
    simp;ring
  convert radix_error p (p:ZMod 3) (score i r+score (i+h+1) c) a hu using 2
  apply sum_congr rfl
  intro d hd
  rw [transform d (mem_range.mp hd)]

end
end Conjectures.PrimorialDerivative

/-! # Uniform distribution of the primorial logarithmic derivative modulo three -/
namespace Conjectures.PrimorialDerivative
open Finset Filter Topology
noncomputable section

export OMA.S_oeis_a369653 (partialSum average)

theorem prefix_blocks (f : ℕ → ℝ) (N B : ℕ) (hB : 0 < B) :
    partialSum f N = (∑ c∈range (N/B),∑ r∈range B,f (c*B+r)) +
      ∑ r∈range (N%B),f (N/B*B+r) := by
  have h := sum_blocks f 0 B (N/B)
  simp only [zero_add] at h
  unfold partialSum
  conv_lhs => arg 1;rw [←Nat.div_add_mod' N B]
  rw [sum_range_add,h]

theorem average_error (i h N : ℕ) (hi : 2  ≤  i) (hN : 0 < N) (a : ZMod 3) :
    let p := primeAt (i+h)
    let w := width i h
    |average (fun j => centered (score i j) a) N|  ≤ 
      4/(p:ℝ)+(2*(p*w:ℕ):ℝ)/N := by
  dsimp only
  let p := primeAt (i+h)
  let w := width i h
  let f := fun j => centered (score i j) a
  have hp := (isPrime (i+h)).pos
  have hw := width_pos i h
  have hB : 0 < p*w := Nat.mul_pos hp hw
  have hn' : (0:ℝ) < N := by exact_mod_cast hN
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have big := bounded_sum (m:=N/(p*w)) (fun c => ∑ r∈range (p*w),f (c*(p*w)+r))
    ((w:ℝ)*4) (fun c _ => full_error i h c hi a)
  have rem := bounded_sum (m:=N%(p*w)) (fun r => f (N/(p*w)*(p*w)+r)) 2
    (fun _ _ => centered_abs _ _)
  have q : ((N/(p*w):ℕ):ℝ)*(p*w)  ≤  N := by exact_mod_cast Nat.div_mul_le_self N (p*w)
  have r : ((N%(p*w):ℕ):ℝ)  ≤  p*w := by exact_mod_cast (Nat.mod_lt N hB).le
  have main : |partialSum f N|  ≤  (N:ℝ)*(4/p)+2*(p*w) := by
    rw [prefix_blocks f N (p*w) hB]
    apply (abs_add_le ..).trans
    have x : ((N/(p*w):ℕ):ℝ)*(w*4)  ≤  (N:ℝ)*(4/p) := by
      rw [←mul_div_assoc,le_div_iff₀ hp']
      nlinarith
    linarith
  change |partialSum f N/(N:ℝ)|  ≤  _
  rw [abs_div,abs_of_pos hn',div_le_iff₀ hn']
  push_cast
  field_simp at main ⊢
  <;> nlinarith

theorem score_density (i : ℕ) (hi : 2  ≤  i) (a : ZMod 3) :
    Tendsto (average (fun j => centered (score i j) a)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨h,hh⟩ := exists_nat_gt (8/ε)
  have hp : h  ≤  primeAt (i+h) := le_trans (by omega : h ≤ i+h)
    ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (i+h))
  have hpr : (0:ℝ) < primeAt (i+h) := by exact_mod_cast (isPrime (i+h)).pos
  have hh' : 4/(primeAt (i+h):ℝ) < ε/2 := by
    have hh₂ : (h:ℝ)  ≤  primeAt (i+h) := by exact_mod_cast hp
    rw [div_lt_iff₀ hpr]
    have := (div_lt_iff₀ he).mp hh
    nlinarith [mul_le_mul_of_nonneg_right hh₂ he.le]
  have ht := tendsto_const_div_atTop_nhds_zero_nat (2*(primeAt (i+h)*width i h:ℕ):ℝ)
  filter_upwards [eventually_gt_atTop 0,(tendsto_order.mp ht).2 (ε/2) (by positivity)] with N hN htail
  rw [Real.dist_eq,sub_zero]
  exact (average_error i h N hi hN a).trans_lt (by linarith)

end
end Conjectures.PrimorialDerivative

/-! # Karttunen's 4/9 conjecture for the primorial-base arithmetic derivative -/
namespace Conjectures.PrimorialDerivative
open Finset Filter Topology
noncomputable section

private def g (a : ZMod 3) (t : ℕ) := centered (score 2 t) a

private theorem six_sum (t : ℕ) :
    ∑ r∈range 6,characteristic (t*6+r)=(g 0 t+g 1 t+8)/3 := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [mul_comm t 6,six]
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    Fin.val_zero, Fin.val_succ]
  norm_num [g,centered,hit] <;> split_ifs <;> norm_num

private def rest (N : ℕ) : ℝ :=
  (∑ r∈range (N%6),characteristic (N/6*6+r))/N

private theorem rest_zero : Tendsto rest atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ => (0:ℝ))
    (h:=fun N : ℕ => 6/(N:ℝ)) tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat 6)
  · intro N
    unfold rest
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro _ _
    unfold characteristic
    split <;> norm_num
  · intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _  ≤  ∑ _r∈range (N%6),(1:ℝ) := by
        apply sum_le_sum
        intro _ _
        unfold characteristic
        split <;> norm_num
      _  ≤  (6:ℝ) := by simp; exact_mod_cast (show N%6 ≤ 6 by omega)

private theorem decompose (N : ℕ) (hN : 6  ≤  N) : average characteristic N =
    ((average (g 0) (N/6)+average (g 1) (N/6)+8)/3) *
      Conjectures.FactorialAverages.flRatio N 6+rest N := by
  have h : (0:ℝ) < ((N/6:ℕ):ℝ) := by exact_mod_cast (show 0 < N/6 by omega)
  have h' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold average
  rw [prefix_blocks characteristic N 6 (by decide)]
  simp_rw [six_sum]
  simp only [←sum_div,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  unfold partialSum Conjectures.FactorialAverages.flRatio rest
  field_simp
  <;> ring

theorem asymptotic_mean : Tendsto (average characteristic) atTop (𝓝 (4/9)) := by
  have D := Conjectures.FactorialAverages.div_atTop 6 (by decide)
  have h0 := (score_density 2 (by decide) 0).comp D
  have h1 := (score_density 2 (by decide) 1).comp D
  have h := (((h0.add h1).add_const (8:ℝ)).div_const 3).mul
    (Conjectures.FactorialAverages.flRatio_limit 6 (by decide))
  have t := h.add rest_zero
  apply Tendsto.congr' _ (by convert t using 1 <;> norm_num)
  filter_upwards [eventually_ge_atTop 6] with N hN
  exact (decompose N hN).symm

end
end Conjectures.PrimorialDerivative

theorem OMA.solution : type_of% @OMA.S_oeis_a369653.main := Conjectures.PrimorialDerivative.asymptotic_mean
