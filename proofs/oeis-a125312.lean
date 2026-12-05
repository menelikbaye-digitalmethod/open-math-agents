import OMAStatements.S_oeis_a125312
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
-- oeis-a125312: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-! # Repeated partial sums after deleting the triangularly placed terms

The input is split into consecutive blocks of lengths 1,2,3,... .
At each stage the last surviving element of every block is circled
and removed before taking partial sums. The partial sums start from
the previous block's circled value at that stage. After t stages the
current block has length n-t.
-/

namespace Conjectures.Moessner
open Finset

def tri (n : ℕ) := n*(n+1)/2
def cell (input boundary : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,j => input j
  | t+1,j => boundary (t+1)+∑ i∈range j,cell input boundary t (i+1)

def block (s : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,t => if t≤n then cell (fun j => s (tri n+j)) (block s n) t (n+1-t) else 0

def rowSum (s : ℕ → ℕ) (n : ℕ) := ∑ t∈range n,block s n t
noncomputable def primes (j : ℕ) := Nat.nth Nat.Prime (j-1)
def ones (_ : ℕ) := 1

theorem cell_mono {a b c d : ℕ → ℕ} (hab : ∀ i,a i≤b i) (hcd : ∀ i,c i≤d i)
    (t j : ℕ) : cell a c t j≤cell b d t j := by
  induction t generalizing j with
  | zero => exact hab j
  | succ t ih =>
    exact Nat.add_le_add (hcd _) (sum_le_sum fun k _ => ih (k+1))

theorem block_mono {a b : ℕ → ℕ} (h : ∀ i,a i≤b i) (n t : ℕ) : block a n t≤block b n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [block]
    split
    · exact cell_mono (fun _ => h _) ih _ _
    · exact le_rfl

theorem prime_ge_one (j : ℕ) : 1≤primes j := (show Nat.Prime (primes j) from Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).one_lt.le

theorem prime_dominates (n : ℕ) : rowSum ones n≤rowSum primes n :=
  sum_le_sum fun t _ => block_mono prime_ge_one n t

def seed (b : ℕ → ℕ) (i : ℕ) := if i=0 then 1 else b i

theorem cell_one (b : ℕ → ℕ) (t : ℕ) :
    cell ones b t 1=∑ i∈range (t+1),seed b i := by
  induction t with
  | zero => simp [cell,ones,seed]
  | succ t ih =>
    rw [cell,sum_range_one,Nat.zero_add,ih,sum_range_succ (n:=t+1)]
    simp only [seed,Nat.succ_ne_zero,if_false]; omega

theorem cell_succ (b : ℕ → ℕ) (t j : ℕ) :
    cell ones b (t+1) (j+1)=cell ones b (t+1) j+cell ones b t (j+1) := by
  simp [cell,sum_range_succ,add_assoc]

theorem uniform_cell (b : ℕ → ℕ) (t j : ℕ) :
    cell ones b t (j+1)=∑ i∈range (t+1), (j+(t-i)).choose (t-i)*seed b i := by
  induction t generalizing j with
  | zero => simp [cell,ones,seed]
  | succ t ih =>
    induction j with
    | zero => simp [cell_one]
    | succ j hj =>
      rw [cell_succ,hj,ih]
      rw [sum_range_succ (f:=fun i => (j+(t+1-i)).choose (t+1-i)*seed b i),
        sum_range_succ (f:=fun i => (j+1+(t+1-i)).choose (t+1-i)*seed b i)]
      simp only [Nat.sub_self,Nat.add_zero,Nat.choose_zero_right,one_mul]
      rw [add_right_comm,←sum_add_distrib]
      apply congrArg (·+seed b (t+1))
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      rw [show t+1-i=(t-i)+1 by omega,show j+1+(t-i+1)=(j+1+(t-i))+1 by omega,
        Nat.choose_succ_succ,show j+(t-i+1)=j+1+(t-i) by omega]
      ring

theorem block_top (n : ℕ) : block ones (n+1) 0=1 := by simp [block,cell,ones]

theorem transfer {n t : ℕ} (hn : 0<n) (ht : t≤n) :
    block ones (n+1) t=∑ i∈range (t+1), (n-i).choose (t-i)*block ones n i := by
  rw [block,if_pos ht]
  change cell ones (block ones n) t (n+1-t)=_
  rw [show n+1-t=(n-t)+1 by omega,uniform_cell]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [show n-t+(t-i)=n-i by omega]
  unfold seed
  split
  next he =>
    subst i
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [block_top]
  next => rfl

end Conjectures.Moessner

/-! # The list sieve and its circled entries

An input block is a consecutive list of primes (or other input terms).
A pass deletes its last entry, then forms partial sums of all remaining
entries with the carry from the preceding block. Reading the final
entry before each pass gives one row, from right to left.
-/

namespace Conjectures.Moessner
open Finset

def passes (raw : List ℕ) (carry : ℕ → ℕ) : ℕ → List ℕ
  | 0 => raw
  | t+1 =>
    let kept := (passes raw carry t).dropLast
    (List.range kept.length).map fun j =>
      carry (t+1) + ∑ i∈range (j+1),kept[i]?.getD 0

def circled (s : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 =>
    let raw := (List.range (n+1)).map fun i => s (tri n+(i+1))
    let prev := circled s n
    (List.range (n+1)).map fun t =>
      let xs := passes raw (fun k => prev[k]?.getD 0) t
      xs[xs.length-1]?.getD 0

theorem passes_eq (input carry : ℕ → ℕ) (m t : ℕ) :
    passes ((List.range m).map fun i => input (i+1)) carry t =
      (List.range (m-t)).map fun i => cell input carry t (i+1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [passes,ih]
    simp only [List.length_dropLast,List.length_map,List.length_range]
    rw [show m-t-1=m-(t+1) by omega]
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    simp only [cell,Nat.add_left_cancel_iff]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have ho : i<((List.range (m-t)).map fun i => cell input carry t (i+1)).dropLast.length := by simp; omega
    simp [List.getElem?_eq_getElem ho, List.getElem_dropLast]

private theorem block_out (s : ℕ → ℕ) {n t : ℕ} (h : n≤t) : block s n t=0 := by
  cases n with
  | zero => rfl
  | succ n => simp [block,show ¬t≤n by omega]

theorem circled_eq (s : ℕ → ℕ) (n : ℕ) :
    circled s n=(List.range n).map (block s n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [circled,ih]
    have carry : (fun k : ℕ => ((List.range n).map (block s n))[k]?.getD 0)=block s n := by
      funext k
      by_cases h : k<n
      · simp [h]
      · simp [h,block_out s (show n≤k by omega)]
    rw [carry]
    apply List.map_congr_left
    intro t ht
    have ht' := List.mem_range.mp ht
    rw [passes_eq (fun j => s (tri n+j))]
    simp [show n+1-t-1<n+1-t by omega,block,show t≤n by omega,
      show n+1-t-1+1=n+1-t by omega]

theorem circled_sum (s : ℕ → ℕ) (n : ℕ) : (circled s n).sum=rowSum s n := by
  rw [circled_eq,rowSum]
  generalize block s n=f
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,List.map_append,ih,sum_range_succ]

end Conjectures.Moessner

/-! # Factorial row sums for the unit-input sieve

If Fₙ(x) weights the circled output at stage t by x^(n−1−t),
Pascal's rule inside each block gives Fₙ₊₁(x)=(1+x)Fₙ(1+x).
Starting at F₁=1 gives Fₙ(1)=n!.
-/

namespace Conjectures.Moessner
open Finset

theorem triangular_sum (n : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ t∈range (n+1),∑ i∈range (t+1),f i t)=
      ∑ i∈range (n+1),∑ j∈range (n-i+1),f i (i+j) := by
  calc
    _ = ∑ t∈range (n+1),∑ i∈range (n+1),if i≤t then f i t else 0 := by
      apply sum_congr rfl
      intro t ht
      rw [←sum_filter]
      apply sum_congr _ fun _ _ => rfl
      ext i
      simp only [mem_range,mem_filter] at *
      omega
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [←sum_filter]
      have eq : (range (n+1)).filter (fun t => i≤t)=Ico i (n+1) := by
        ext t; simp only [mem_filter,mem_range,mem_Ico]; tauto
      rw [eq,sum_Ico_eq_sum_range,show n+1-i=n-i+1 by have := mem_range.mp hi; omega]

def weighted (n x : ℕ) := ∑ t∈range n,block ones n t*x^(n-1-t)

theorem weights_transfer (n x : ℕ) (hn : 0<n) : weighted (n+1) x=(1+x)*weighted n (1+x) := by
  unfold weighted
  simp only [Nat.add_sub_cancel]
  calc
    _ = ∑ t∈range (n+1),∑ i∈range (t+1),((n-i).choose (t-i)*block ones n i)*x^(n-t) := by
      apply sum_congr rfl
      intro t ht
      rw [transfer hn (by have := mem_range.mp ht; omega),sum_mul]
    _ = ∑ i∈range (n+1),block ones n i*(1+x)^(n-i) := by
      rw [triangular_sum]
      apply sum_congr rfl
      intro i hi
      rw [add_pow, mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [show i+j-i=j by omega,show n-(i+j)=n-i-j by omega,one_pow,one_mul]
      change (n-i).choose j*block ones n i*x^(n-i-j)=block ones n i*(x^(n-i-j)*(n-i).choose j)
      ring
    _ = _ := by
      rw [sum_range_succ,mul_sum]
      have last : block ones n n=0 := by
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        simp [block]
      rw [last,zero_mul,add_zero]
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      rw [show n-i=n-1-i+1 by omega,pow_succ]
      ring

theorem weights_factorial (n x : ℕ) : weighted (n+1) x=(x+1).ascFactorial n := by
  induction n generalizing x with
  | zero => simp [weighted,block_top]
  | succ n ih =>
    rw [weights_transfer (n+1) x (by omega),ih]
    have e := Nat.ascFactorial_mul_ascFactorial (x+1) 1 n
    rw [show (x+1).ascFactorial 1=x+1 by simp [Nat.ascFactorial]] at e
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using e

theorem uniform_total (n : ℕ) : rowSum ones n=n.factorial ∨ n=0 := by
  cases n with
  | zero => exact Or.inr rfl
  | succ n =>
    left
    have h := weights_factorial n 1
    have e := Nat.factorial_mul_ascFactorial 1 n
    simpa [weighted,rowSum,add_comm] using h.trans (by simpa [add_comm] using e)

theorem factorial_lower {n : ℕ} (hn : 0<n) : n.factorial≤rowSum primes n := by
  have e := (uniform_total n).resolve_right hn.ne'
  exact e ▸ prime_dominates n

end Conjectures.Moessner

/-! # Polynomial control of every prime used in a sieve row -/

namespace Conjectures.Moessner
open Finset

theorem tri_next (n : ℕ) : tri (n+1)=tri n+n+1 := by
  unfold tri
  rw [show (n+1)*(n+1+1)=n*(n+1)+2*(n+1) by ring]
  omega

theorem cell_between {a b c d : ℕ → ℕ} (t j : ℕ) (h : ∀ i≤j,a i≤b i)
    (hb : ∀ i,c i≤d i) : cell a c t j≤cell b d t j := by
  induction t generalizing j with
  | zero => exact h j le_rfl
  | succ t ih =>
    apply Nat.add_le_add (hb _) (sum_le_sum _)
    intro i hi
    have := mem_range.mp hi
    exact ih _ (fun k hk => h k (by omega))

theorem block_between {a b : ℕ → ℕ} (n t : ℕ) (h : ∀ i≤tri n,a i≤b i) :
    block a n t≤block b n t := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [block]
    split
    · apply cell_between
      · intro i hi; apply h; rw [tri_next]; omega
      · intro i; apply ih; intro k hk; apply h; rw [tri_next]; omega
    · exact le_rfl

theorem scaled_cell (c : ℕ) (b : ℕ → ℕ) (t j : ℕ) :
    cell (fun _ => c) (fun i => c*b i) t j=c*cell ones b t j := by
  induction t generalizing j with
  | zero => simp [cell,ones]
  | succ t ih => simp only [cell,ih,mul_add,mul_sum]

theorem scaled_block (c n t : ℕ) : block (fun _ => c) n t=c*block ones n t := by
  induction n generalizing t with
  | zero => simp [block]
  | succ n ih =>
    rw [block,block]
    split
    · rw [show block (fun _ => c) n=(fun i => c*block ones n i) from funext ih,scaled_cell]
      rfl
    · simp_all

theorem primes_upto {n i : ℕ} (hn : 16≤n) (hi : i≤tri n) : primes i≤n^4 := by
  have hr : (16:ℝ)≤n := by exact_mod_cast hn
  have hp : 0<(n:ℝ) := by linarith
  have x : 1≤(n:ℝ)^4 := by nlinarith [one_le_pow₀ (by linarith : 1≤(n:ℝ)) (n:=4)]
  have logn := Real.log_le_sub_one_of_pos hp
  have logadd : Real.log ((n:ℝ)^4+1)≤1+4*Real.log n := by
    have a := Real.log_le_log (by positivity : 0<(n:ℝ)^4+1) (show (n:ℝ)^4+1≤2*(n:ℝ)^4 by linarith)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at a
    have b := Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))
    push_cast at a
    linarith
  have lower := (Chebyshev.psi_ge (n^4)).trans (Chebyshev.psi_le_primeCounting_mul_log (n^4))
  push_cast at lower
  rw [Real.log_pow] at lower
  have count : n^2<(n^4).primeCounting := by
    by_contra! h
    have hq : ((n^4).primeCounting:ℝ)≤(n:ℝ)^2 := by exact_mod_cast h
    have l0 := Real.log_nonneg (show 1≤(n:ℝ) by linarith)
    have z := mul_le_mul_of_nonneg_right hq (show 0≤(4:ℝ)*Real.log n by positivity)
    have zz := mul_le_mul_of_nonneg_left (show 4*Real.log n≤4*(n:ℝ) by linarith) (sq_nonneg (n:ℝ))
    have half := mul_le_mul_of_nonneg_left (show (1/2:ℝ)≤Real.log 2 by linarith [Real.log_two_gt_d9]) (pow_nonneg hp.le 4)
    have p := mul_nonneg (show (0:ℝ)≤n-16 by linarith) (pow_nonneg hp.le 3)
    have q := mul_nonneg (show (0:ℝ)≤n^2-1 by nlinarith) hp.le
    norm_num at lower
    nlinarith
  have bound : tri n≤n^2 := by
    unfold tri
    have e : n≤n*n := Nat.le_mul_of_pos_left _ (by omega)
    rw [pow_two]; nlinarith [Nat.div_mul_le_self (n*(n+1)) 2]
  have h : i-1<Nat.count Nat.Prime (n^4+1) := by
    change i-1<(n^4).primeCounting; omega
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count h)

theorem two_sided {n : ℕ} (hn : 16≤n) :
    n.factorial≤rowSum primes n ∧ rowSum primes n≤n^4*n.factorial := by
  refine ⟨factorial_lower (by omega),?_⟩
  have h := (uniform_total n).resolve_right (by omega)
  rw [←h,rowSum,rowSum,mul_sum]
  apply sum_le_sum
  intro t _
  rw [←scaled_block]
  exact block_between n t (fun _ hi => primes_upto hn hi)

end Conjectures.Moessner

/-! # Correct logarithmic growth of the prime-input Moessner row sums -/

namespace Conjectures.Moessner
open Filter Real
open scoped Topology

theorem log_bounds {n : ℕ} (hn : 16≤n) :
    (n:ℝ)*log n-n≤log (rowSum primes n) ∧ log (rowSum primes n)≤(n:ℝ)*log n+4*log n := by
  obtain ⟨low,high⟩ := two_sided hn
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have pos : (0:ℝ)<n.factorial := by positivity
  have ps : (0:ℝ)<rowSum primes n := pos.trans_le (by exact_mod_cast low)
  have lower := Stirling.le_log_factorial_stirling (show n≠0 by omega)
  have g := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega))
  have pi := Real.log_nonneg (show 1≤2*Real.pi by linarith [Real.two_le_pi])
  constructor
  · have le := Real.log_le_log pos (show (n.factorial:ℝ)≤rowSum primes n by exact_mod_cast low)
    linarith
  · have le := Real.log_le_log ps (show (rowSum primes n:ℝ)≤(n:ℝ)^4*n.factorial by exact_mod_cast high)
    have fac := Real.log_le_log pos (show (n.factorial:ℝ)≤(n:ℝ)^n by exact_mod_cast n.factorial_le_pow)
    rw [Real.log_mul (by positivity) pos.ne',Real.log_pow] at le
    rw [Real.log_pow] at fac
    push_cast at le
    linarith

theorem linear_gap :
    Tendsto (fun n : ℕ => Real.log (rowSum primes n)-(2*n-3:ℝ)) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 16,hlog.eventually_ge_atTop 4] with n hn hl
  have l := (log_bounds hn).1
  have p := mul_le_mul_of_nonneg_left hl (show (0:ℝ)≤n by positivity)
  linarith

end Conjectures.Moessner

open Conjectures.Moessner Filter
open scoped Topology
private theorem same_passes (l : List ℕ) (b : ℕ → ℕ) (t : ℕ) :
    OMA.S_oeis_a125312.passes l b t=passes l b t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [OMA.S_oeis_a125312.passes,passes,ih]
private theorem same_row (s : ℕ → ℕ) (n : ℕ) : OMA.S_oeis_a125312.circled s n=circled s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [OMA.S_oeis_a125312.circled,circled,ih]; simp only [same_passes,OMA.S_oeis_a125312.tri,tri]
private theorem escape :
    Tendsto (fun n : ℕ => Real.log (OMA.S_oeis_a125312.circled OMA.S_oeis_a125312.primes n).sum-(2*n-3:ℝ)) atTop atTop := by
  have hp : OMA.S_oeis_a125312.primes=Conjectures.Moessner.primes := by funext j; rfl
  simp only [hp,same_row,circled_sum]
  exact Conjectures.Moessner.linear_gap

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a125312.main) := by
  rintro ⟨c,_,_,h⟩
  exact not_tendsto_nhds_of_tendsto_atTop escape c h
