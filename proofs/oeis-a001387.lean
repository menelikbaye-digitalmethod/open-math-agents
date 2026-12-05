import OMAStatements.S_oeis_a001387
import Mathlib.Data.List.Count
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Binary look-and-say digit-ratio limit

Known result of Nathaniel Johnston (2010), with the radical correction by
Kevin J. Gomez (2017) recorded in OEIS A001387. The ten-block description
is from Johnston's post; the Lean verification and convergence proofs
are independently written here. Statement formalization: @Dugongue,
PR38249. Full source credits are supplied in the PR description.
-/


namespace BinaryBlocks
open OMA.S_oeis_a001387

def atom : Fin 10 → List Bool :=
  ![[true], [true,true], [true,false], [true,true,false],
    [true,true,true,false], [true,true,true,true,false],
    [true,false,false], [true,true,false,false],
    [true,true,true,false,false], [true,true,true,true,false,false]]

def rule : Fin 10 → List (Fin 10) :=
  ![[1], [2,0], [4], [2,3], [5], [6,3], [8], [2,7], [9], [6,7]]

def decode (l : List (Fin 10)) : List Bool := l.flatMap atom

def evolve (l : List (Fin 10)) : List (Fin 10) := l.flatMap rule

def atomSeq (n : ℕ) : List (Fin 10) := evolve^[n] [0]

inductive Good : List (Fin 10) → Prop
  | tail0 : Good [0]
  | tail1 : Good [1]
  | cons {a : Fin 10} {l : List (Fin 10)} : 2 ≤ a.val → Good l → Good (a::l)

def atom_starts (a : Fin 10) : ∃ l, atom a = true::l := by
  fin_cases a <;> simp [atom]

def decode_starts {l : List (Fin 10)} (hl : Good l) :
    ∃ r, decode l = true::r := by
  cases hl with
  | tail0 => exact ⟨[],rfl⟩
  | tail1 => exact ⟨[true],rfl⟩
  | @cons a l ha hl =>
    obtain ⟨r,hr⟩ := atom_starts a
    exact ⟨r++decode l,by simp [decode,hr]⟩

def runs_starts {w : List Bool} (hw : ∃ r, w = true::r) :
    ∃ k r, runs w = (k,true)::r := by
  obtain ⟨l,rfl⟩ := hw
  cases he : runs l with
  | nil => simp [runs,he]
  | cons p r =>
    obtain ⟨k,b⟩ := p
    cases b <;> simp [runs,he]

def runs_append_atom {a : Fin 10} (ha : 2 ≤ a.val) {w : List Bool}
    (hw : ∃ r, w = true::r) :
    runs (atom a++w) = runs (atom a)++runs w := by
  obtain ⟨k,r,hr⟩ := runs_starts hw
  fin_cases a <;> simp_all [atom,runs]

def step_append_atom {a : Fin 10} (ha : 2 ≤ a.val) {w : List Bool}
    (hw : ∃ r, w = true::r) :
    step (atom a++w) = step (atom a)++step w := by
  simp only [step,runs_append_atom ha hw,List.flatMap_append]

def atom_evolves (a : Fin 10) : step (atom a) = decode (rule a) := by
  fin_cases a <;> decide

def good_append {xs l : List (Fin 10)} (hx : ∀ a ∈ xs, 2 ≤ a.val) (hl : Good l) :
    Good (xs++l) := by
  induction xs with
  | nil => exact hl
  | cons a xs ih =>
    apply Good.cons (hx a (by simp))
    exact ih (fun b hb => hx b (by simp [hb]))

def rule_body {a : Fin 10} (ha : 2 ≤ a.val) : ∀ b ∈ rule a, 2 ≤ b.val := by
  fin_cases a <;> simp_all [rule]

def good_evolve {l : List (Fin 10)} (hl : Good l) : Good (evolve l) := by
  induction hl with
  | tail0 => exact Good.tail1
  | tail1 => exact Good.cons (by decide) Good.tail0
  | @cons a l ha hl ih =>
    exact good_append (rule_body ha) ih

def decode_evolve {l : List (Fin 10)} (hl : Good l) :
    step (decode l) = decode (evolve l) := by
  induction hl with
  | tail0 => exact atom_evolves 0
  | tail1 => exact atom_evolves 1
  | @cons a l ha hl ih =>
    change step (atom a++decode l) = decode (rule a++evolve l)
    rw [step_append_atom ha (decode_starts hl),atom_evolves,ih]
    simp [decode]

def atomSeq_succ (n : ℕ) : atomSeq (n+1)=evolve (atomSeq n) := by
  simp only [atomSeq,Function.iterate_succ_apply']

def atomSeq_good (n : ℕ) : Good (atomSeq n) := by
  induction n with
  | zero => exact Good.tail0
  | succ n ih =>
    rw [atomSeq_succ]
    exact good_evolve ih

def decoded_term (n : ℕ) : decode (atomSeq n) = term n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [atomSeq_succ,← decode_evolve (atomSeq_good n)]
    simpa only [OMA.S_oeis_a001387.term,Function.iterate_succ_apply'] using congrArg step ih

end BinaryBlocks


namespace BinaryBlocks

def mass (w : Fin 10 → ℤ) (l : List (Fin 10)) : ℤ := (l.map w).sum

def pull (w : Fin 10 → ℤ) (a : Fin 10) : ℤ := mass w (rule a)

def measure (n : ℕ) (w : Fin 10 → ℤ) : ℤ := mass w (atomSeq n)

def oneWeight (a : Fin 10) : ℤ := (atom a).count true

def zeroWeight (a : Fin 10) : ℤ := (atom a).count false

def ones (n : ℕ) : ℤ := measure n oneWeight

def zeros (n : ℕ) : ℤ := measure n zeroWeight

def mass_append (w : Fin 10 → ℤ) (l r : List (Fin 10)) :
    mass w (l++r) = mass w l+mass w r := by simp [mass]

def mass_add (w z : Fin 10 → ℤ) (l : List (Fin 10)) :
    mass (fun a => w a+z a) l = mass w l+mass z l := by
  induction l with
  | nil => simp [mass]
  | cons a l ih => simp only [mass,List.map_cons,List.sum_cons] at ih ⊢; omega

def measure_add (w z : Fin 10 → ℤ) (n : ℕ) :
    measure n (fun a => w a+z a) = measure n w+measure n z := mass_add _ _ _

def mass_evolve (w : Fin 10 → ℤ) (l : List (Fin 10)) :
    mass w (evolve l) = mass (pull w) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [evolve,List.flatMap_cons,mass_append] at ih ⊢
    simpa only [mass,List.map_cons,List.sum_cons,pull] using congrArg (mass w (rule a)+·) ih

def measure_succ (n : ℕ) (w : Fin 10 → ℤ) :
    measure (n+1) w = measure n (pull w) := by
  simp only [measure,atomSeq,Function.iterate_succ_apply',mass_evolve]

def measure_pull_iter (w : Fin 10 → ℤ) (k n : ℕ) :
    measure n (pull^[k] w) = measure (n+k) w := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',← measure_succ,ih]
    congr 1
    omega

def one_weight_rec : ∀ a : Fin 10,
    pull^[6] oneWeight a+pull oneWeight a=pull^[5] oneWeight a+pull^[4] oneWeight a := by
  decide

def zero_weight_rec : ∀ a : Fin 10,
    pull^[6] zeroWeight a+pull zeroWeight a=pull^[5] zeroWeight a+pull^[4] zeroWeight a := by
  decide

def measure_rec (w : Fin 10 → ℤ)
    (hw : ∀ a, pull^[6] w a+pull w a=pull^[5] w a+pull^[4] w a) (n : ℕ) :
    measure (n+6) w+measure (n+1) w=measure (n+5) w+measure (n+4) w := by
  have h := congrArg (fun f => measure n f) (funext hw)
  simp only [measure_add] at h
  rw [measure_pull_iter w 6 n,← measure_succ,
    measure_pull_iter w 5 n,measure_pull_iter w 4 n] at h
  exact h

def decode_count (b : Bool) (l : List (Fin 10)) :
    ((decode l).count b : ℤ)=mass (fun a => (atom a).count b) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [decode,List.flatMap_cons,List.count_append,Nat.cast_add] at ih ⊢
    simpa only [mass,List.map_cons,List.sum_cons] using congrArg (((atom a).count b : ℤ)+·) ih

def term_count (b : Bool) (n : ℕ) :
    ((OMA.S_oeis_a001387.term n).count b : ℤ)=measure n (fun a => (atom a).count b) := by
  rw [← decoded_term n]
  exact decode_count b _

def cows : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | n+3 => cows (n+2)+cows n

def cows_rec (n : ℕ) : cows (n+3)=cows (n+2)+cows n := by rfl

def oneFormula (n : ℕ) : ℤ :=
  16*cows (n+2)-8*cows (n+1)+2*cows n+3-(-1)^n

def zeroFormula (n : ℕ) : ℤ := cows (n+1)+cows n-1

def oneFormula_rec (n : ℕ) :
    oneFormula (n+5)+oneFormula n=oneFormula (n+4)+oneFormula (n+3) := by
  simp [oneFormula,cows,Nat.add_assoc,pow_add] <;> ring

def zeroFormula_rec (n : ℕ) :
    zeroFormula (n+5)+zeroFormula n=zeroFormula (n+4)+zeroFormula (n+3) := by
  simp [zeroFormula,cows,Nat.add_assoc] <;> ring

def recurrence_unique5 (f g : ℕ → ℤ)
    (hf : ∀ n, f (n+5)+f n=f (n+4)+f (n+3))
    (hg : ∀ n, g (n+5)+g n=g (n+4)+g (n+3))
    (hsmall : ∀ n, n < 5 → f n=g n) (n : ℕ) : f n=g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · exact hsmall n hn
    · let k := n-5
      have hk : n=k+5 := by dsimp [k]; omega
      have h0 := ih k (by dsimp [k]; omega)
      have h3 := ih (k+3) (by dsimp [k]; omega)
      have h4 := ih (k+4) (by dsimp [k]; omega)
      have hF := hf k
      have hG := hg k
      rw [hk]
      omega

def ones_formula (n : ℕ) : 6*ones (n+2)=oneFormula n := by
  apply recurrence_unique5 (fun n => 6*ones (n+2)) oneFormula
  · intro k
    simpa only [ones,Nat.add_assoc,mul_add] using
      congrArg (fun z : ℤ => 6*z) (measure_rec oneWeight one_weight_rec (k+1))
  · exact oneFormula_rec
  · intro k hk
    interval_cases k <;> decide

def zeros_formula (n : ℕ) : zeros (n+2)=zeroFormula n := by
  apply recurrence_unique5 (fun n => zeros (n+2)) zeroFormula
  · intro k
    have h := measure_rec zeroWeight zero_weight_rec (k+1)
    simpa only [zeros,Nat.add_assoc] using h
  · exact zeroFormula_rec
  · intro k hk
    interval_cases k <;> decide

end BinaryBlocks


open Filter Topology

namespace BinaryLimit

def delta (v : ℕ → ℝ) (n : ℕ) : ℝ := v (n+1)-v n

def energy (b : ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  b*(delta v n)^2 + b*delta v n*delta v (n+1) + (delta v (n+1))^2

def delta_rec {v : ℕ → ℝ} {b : ℝ}
    (hv : ∀ n, v (n+3) = (1-b)*v (n+2)+b*v n) (n : ℕ) :
    delta v (n+2) = -b*(delta v n+delta v (n+1)) := by
  dsimp [delta]
  rw [show n+2+1=n+3 by omega, hv n]
  ring

def energy_rec {v : ℕ → ℝ} {b : ℝ}
    (hv : ∀ n, v (n+3) = (1-b)*v (n+2)+b*v n) (n : ℕ) :
    energy b v (n+1) = b*energy b v n := by
  dsimp only [energy]
  rw [show n+1+1=n+2 by omega, delta_rec hv n]
  ring

def energy_eq {v : ℕ → ℝ} {b : ℝ}
    (hv : ∀ n, v (n+3) = (1-b)*v (n+2)+b*v n) (n : ℕ) :
    energy b v n = b^n*energy b v 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [energy_rec hv, ih, pow_succ]; ring

def energy_bound (v : ℕ → ℝ) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (n : ℕ) :
    b/2*(delta v n)^2 ≤ energy b v n := by
  have hs := sq_nonneg (delta v n+delta v (n+1))
  have ht := sq_nonneg (delta v (n+1))
  have h₁ : 0 ≤ b/2*(delta v n+delta v (n+1))^2 := mul_nonneg (by linarith) hs
  have h₂ : 0 ≤ (1-b/2)*(delta v (n+1))^2 := mul_nonneg (by linarith) ht
  dsimp only [energy]
  nlinarith

def conserved {v : ℕ → ℝ} {b : ℝ}
    (hv : ∀ n, v (n+3) = (1-b)*v (n+2)+b*v n) (n : ℕ) :
    b*v n+b*v (n+1)+v (n+2)=b*v 0+b*v 1+v 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1+1=n+2 by omega, show n+1+2=n+3 by omega, hv n]
    linarith

def recurrence_tendsto {v : ℕ → ℝ} {b : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hv : ∀ n, v (n+3) = (1-b)*v (n+2)+b*v n) :
    Tendsto v atTop (𝓝 ((b*v 0+b*v 1+v 2)/(1+2*b))) := by
  have he : Tendsto (fun n => energy b v n) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hb1).mul_const (energy b v 0)
    simpa only [mul_zero,zero_mul,← energy_eq hv] using ht
  have hs : Tendsto (fun n => (delta v n)^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg _) (fun n => ?_)
      (by simpa using he.const_mul (2/b))
    calc
      (delta v n)^2 = (2/b)*(b/2*(delta v n)^2) := by field_simp <;> ring
      _ ≤ (2/b)*energy b v n := mul_le_mul_of_nonneg_left (energy_bound v hb hb1 n)
        (le_of_lt (div_pos (by norm_num) hb))
  have hd : Tendsto (delta v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hs
  have hd1 : Tendsto (fun n => delta v (n+1)) atTop (𝓝 0) :=
    hd.comp (tendsto_add_atTop_nat 1)
  have hz : 1+2*b ≠ 0 := by linarith
  have ht : Tendsto (fun n => ((b*v 0+b*v 1+v 2)-(1+b)*delta v n-delta v (n+1))/(1+2*b))
      atTop (𝓝 ((b*v 0+b*v 1+v 2)/(1+2*b))) := by
    simpa only [mul_zero,sub_zero] using
      ((tendsto_const_nhds.sub (hd.const_mul (1+b))).sub hd1).div_const (1+2*b)
  have hident (n : ℕ) :
      ((b*v 0+b*v 1+v 2)-(1+b)*delta v n-delta v (n+1))/(1+2*b)=v n := by
    apply (div_eq_iff hz).mpr
    have h := conserved hv n
    dsimp [delta]
    rw [show n+1+1=n+2 by omega]
    nlinarith
  simpa only [zero_mul, mul_zero, sub_zero, hident] using ht


end BinaryLimit


namespace BinaryAsymptotic
open Filter Topology BinaryBlocks BinaryLimit

noncomputable def cowLimit (r : ℝ) : ℝ :=
  ((r^3)⁻¹+(r^3)⁻¹/r+1/r^2)/(1+2*(r^3)⁻¹)

def cowLimit_pos {r : ℝ} (hr : 0 < r) : 0 < cowLimit r := by
  dsimp [cowLimit]
  positivity

def normalize_rec {u : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hc : r^3=r^2+1)
    (hu : ∀ n, u (n+3)=u (n+2)+u n) (n : ℕ) :
    u (n+3)/r^(n+3)=(1-(r^3)⁻¹)*(u (n+2)/r^(n+2))+(r^3)⁻¹*(u n/r^n) := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hi : 1-(r^3)⁻¹=r⁻¹ := by
    field_simp
    nlinarith [hc]
  rw [hi,hu n]
  simp only [pow_add]
  field_simp <;> ring

def cows_normalized {r : ℝ} (hr : 1 < r) (hc : r^3=r^2+1) :
    Tendsto (fun n => (cows n : ℝ)/r^n) atTop (𝓝 (cowLimit r)) := by
  have hr0 : 0 < r := by linarith
  have hb : 0 < (r^3)⁻¹ := inv_pos.mpr (pow_pos hr0 _)
  have hblt : (r^3)⁻¹ < 1 := by
    apply (inv_lt_one₀ (pow_pos hr0 _)).mpr
    nlinarith [sq_nonneg r]
  have hrec (n : ℕ) : (cows (n+3) : ℝ)=(cows (n+2) : ℝ)+(cows n : ℝ) := by
    exact_mod_cast cows_rec n
  have ht := BinaryLimit.recurrence_tendsto (v:=fun n => (cows n : ℝ)/r^n) hb hblt
    (normalize_rec (u:=fun n => (cows n : ℝ)) hr0 hc hrec)
  simpa only [cowLimit,cows,pow_zero,pow_one,div_one,Int.cast_one,mul_one,div_eq_mul_inv,one_mul,inv_one] using ht

def shifted_cows {r : ℝ} (hr : 1 < r) (hc : r^3=r^2+1) (k : ℕ) :
    Tendsto (fun n => (cows (n+k) : ℝ)/r^n) atTop (𝓝 (r^k*cowLimit r)) := by
  have ht := (cows_normalized hr hc).comp (tendsto_add_atTop_nat k)
  have hr0 : r ≠ 0 := ne_of_gt (by linarith : 0 < r)
  convert ht.const_mul (r^k) using 1
  funext n
  simp only [Function.comp_apply,pow_add]
  field_simp

def inverse_pow {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => 1/r^n) atTop (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  simpa only [one_div,inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt (inv_pos.mpr hr0))
      ((inv_lt_one₀ hr0).mpr hr)

def parity_scaled {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => (3-(-1 : ℝ)^n)/r^n) atTop (𝓝 0) := by
  have hb (n : ℕ) : -1 ≤ (-1 : ℝ)^n ∧ (-1 : ℝ)^n ≤ 1 := by
    apply abs_le.mp
    simp only [abs_pow,abs_neg,abs_one,one_pow,le_refl]
  have hr0 : 0 < r := by linarith
  have hlo (n : ℕ) : 0 ≤ (3-(-1 : ℝ)^n)/r^n :=
    div_nonneg (by have := hb n; linarith) (pow_pos hr0 n).le
  have hhi (n : ℕ) : (3-(-1 : ℝ)^n)/r^n ≤ 4/r^n :=
    div_le_div_of_nonneg_right (by have := hb n; linarith) (pow_pos hr0 n).le
  apply squeeze_zero hlo hhi
  simpa only [div_eq_mul_inv,one_mul,mul_zero] using (inverse_pow hr).const_mul 4

def ones_scaled_formula (r : ℝ) (n : ℕ) :
    (ones (n+2) : ℝ)/r^n=
      (16*((cows (n+2) : ℝ)/r^n)-8*((cows (n+1) : ℝ)/r^n)+
        2*((cows n : ℝ)/r^n)+(3-(-1 : ℝ)^n)/r^n)/6 := by
  have hh := ones_formula n
  dsimp only [oneFormula] at hh
  have hh' : 6*(ones (n+2) : ℝ)=16*(cows (n+2) : ℝ)-8*(cows (n+1) : ℝ)+
      2*(cows n : ℝ)+3-(-1 : ℝ)^n := by exact_mod_cast hh
  have ht := congrArg (fun x : ℝ => x/r^n) hh'
  simp only [add_div,sub_div,mul_div_assoc] at ht
  rw [sub_div]
  linarith

def zeros_scaled_formula (r : ℝ) (n : ℕ) :
    (zeros (n+2) : ℝ)/r^n=(cows (n+1) : ℝ)/r^n+(cows n : ℝ)/r^n-1/r^n := by
  have hh := zeros_formula n
  dsimp only [zeroFormula] at hh
  have hh' : (zeros (n+2) : ℝ)=(cows (n+1) : ℝ)+(cows n : ℝ)-1 := by exact_mod_cast hh
  rw [hh',sub_div,add_div]

def count_ratio {r : ℝ} (hr : 1 < r) (hc : r^3=r^2+1) :
    Tendsto (fun n : ℕ => (ones n : ℝ)/(zeros n : ℝ)) atTop
      (𝓝 ((8*r^2-4*r+1)/(3*(r+1)))) := by
  have h0 := shifted_cows hr hc 0
  have h1 := shifted_cows hr hc 1
  have h2 := shifted_cows hr hc 2
  simp only [Nat.add_zero,pow_zero,one_mul] at h0
  simp only [pow_one] at h1
  have hn : Tendsto (fun n => (ones (n+2) : ℝ)/r^n) atTop
      (𝓝 ((16*(r^2*cowLimit r)-8*(r*cowLimit r)+2*cowLimit r)/6)) := by
    simp_rw [ones_scaled_formula]
    simpa only [add_zero] using
      (((h2.const_mul 16).sub (h1.const_mul 8)).add (h0.const_mul 2)).add
        (parity_scaled hr) |>.div_const 6
  have hz : Tendsto (fun n => (zeros (n+2) : ℝ)/r^n) atTop
      (𝓝 (r*cowLimit r+cowLimit r)) := by
    simp_rw [zeros_scaled_formula]
    simpa only [sub_zero] using (h1.add h0).sub (inverse_pow hr)
  have hr0 : 0 < r := by linarith
  have hL : 0 < cowLimit r := cowLimit_pos hr0
  have hden : r*cowLimit r+cowLimit r ≠ 0 := by positivity
  have ht := hn.div hz hden
  have heq : ((16*(r^2*cowLimit r)-8*(r*cowLimit r)+2*cowLimit r)/6)/
      (r*cowLimit r+cowLimit r)=(8*r^2-4*r+1)/(3*(r+1)) := by
    field_simp
    ring
  rw [heq] at ht
  have hrn (n : ℕ) : r^n ≠ 0 := pow_ne_zero _ (ne_of_gt (by linarith : 0 < r))
  change Tendsto (fun n : ℕ => ((ones (n+2) : ℝ)/r^n)/((zeros (n+2) : ℝ)/r^n))
    atTop (𝓝 ((8*r^2-4*r+1)/(3*(r+1)))) at ht
  have hquot (n : ℕ) : ((ones (n+2) : ℝ)/r^n)/((zeros (n+2) : ℝ)/r^n)=
      (ones (n+2) : ℝ)/(zeros (n+2) : ℝ) :=
    div_div_div_cancel_right₀ (hrn n) _ _
  simp only [hquot] at ht
  exact (tendsto_add_atTop_iff_nat 2).mp ht

end BinaryAsymptotic



namespace BinaryRadical

noncomputable def rad : ℝ := (116+12*Real.sqrt 93)^((1 : ℝ)/3)

noncomputable def rate : ℝ := (2+rad+4/rad)/6

noncomputable def value : ℝ :=
  ((101-10*Real.sqrt 93)*rad^2+(139-13*Real.sqrt 93)*rad-76)/108

def rad_pos : 0 < rad := by
  apply Real.rpow_pos_of_pos
  positivity

def rad_cube : rad^3=116+12*Real.sqrt 93 := by
  simpa only [rad,one_div,Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (x:=116+12*Real.sqrt 93) (n:=3) (by positivity) (by decide)

def rate_pos : 0 < rate := by
  dsimp [rate]
  have := rad_pos
  positivity

def rate_cube : rate^3=rate^2+1 := by
  have ha := rad_cube
  have hs : (Real.sqrt 93)^2=93 := Real.sq_sqrt (by norm_num)
  have hp : rad^6-232*rad^3+64=0 := by
    linear_combination (rad^3-116+12*Real.sqrt 93)*ha+144*hs
  have ha0 : rad ≠ 0 := ne_of_gt rad_pos
  change ((2+rad+4/rad)/6)^3=((2+rad+4/rad)/6)^2+1
  field_simp
  nlinarith [hp]

def rate_gt_one : 1 < rate := by
  by_contra h
  have ht : rate ≤ 1 := le_of_not_gt h
  have hm := mul_le_mul_of_nonneg_right ht (sq_nonneg rate)
  nlinarith [rate_cube]

def ratio_value : (8*rate^2-4*rate+1)/(3*(rate+1))=value := by
  have ha := rad_cube
  have hs : (Real.sqrt 93)^2=93 := Real.sq_sqrt (by norm_num)
  have hp : 30*rad^5*Real.sqrt 93-303*rad^5+279*rad^4*Real.sqrt 93-2697*rad^4+
      432*rad^3*Real.sqrt 93-4176*rad^3+156*rad^2*Real.sqrt 93+1668*rad^2+
      1488*rad+2304=0 := by
    linear_combination
      (30*rad^2*Real.sqrt 93-303*rad^2+279*rad*Real.sqrt 93-2697*rad+
        432*Real.sqrt 93-4176)*ha+(360*rad^2+3348*rad+5184)*hs
  have hden : 3*(rate+1) ≠ 0 := by have := rate_pos; positivity
  have ha0 : rad ≠ 0 := ne_of_gt rad_pos
  dsimp only [value]
  apply (div_eq_div_iff hden (by norm_num : (108 : ℝ) ≠ 0)).mpr
  dsimp only [rate]
  field_simp
  nlinarith [hp]

end BinaryRadical


namespace BinaryFull
open Filter Topology BinaryBlocks

def result : Tendsto (fun n : ℕ => ((OMA.S_oeis_a001387.term n).count true : ℝ)/
    ((OMA.S_oeis_a001387.term n).count false : ℝ)) atTop (𝓝 BinaryRadical.value) := by
  have ht := BinaryAsymptotic.count_ratio BinaryRadical.rate_gt_one BinaryRadical.rate_cube
  rw [BinaryRadical.ratio_value] at ht
  convert ht using 1
  funext n
  have h1 : ((OMA.S_oeis_a001387.term n).count true : ℤ)=ones n := term_count true n
  have h0 : ((OMA.S_oeis_a001387.term n).count false : ℤ)=zeros n := term_count false n
  have h1' : ((OMA.S_oeis_a001387.term n).count true : ℝ)=(ones n : ℝ) := by exact_mod_cast h1
  have h0' : ((OMA.S_oeis_a001387.term n).count false : ℝ)=(zeros n : ℝ) := by exact_mod_cast h0
  rw [h1',h0']

end BinaryFull

theorem OMA.solution : type_of% @OMA.S_oeis_a001387.main := by
  change Filter.Tendsto (fun n : ℕ => ((OMA.S_oeis_a001387.term n).count true : ℝ)/
    ((OMA.S_oeis_a001387.term n).count false : ℝ)) Filter.atTop
    (nhds OMA.S_oeis_a001387.limitValue)
  simpa only [OMA.S_oeis_a001387.limitValue,BinaryRadical.value,BinaryRadical.rad]
    using BinaryFull.result
