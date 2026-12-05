import OMAStatements.S_mo_143931
import Mathlib
open OMA.S_mo_143931 Finset Filter
namespace Predictor
abbrev M (i : ℕ) : Machine := (Encodable.decode (α := Machine) i).getD ⟨1,0,fun s _ => (s,false)⟩
structure C where
  bit : Bool
  st : (i : ℕ) → Fin (M i).1
  d : ℕ → ℤ
def p (c : C) (i : ℕ) := ((M i).2.2 (c.st i) c.bit).2
def sign (a b : Bool) : ℤ := if a = b then 1 else -1
def w (i : ℕ) : ℚ := (1/2)^i
def cost (n : ℕ) (c : C) (b : Bool) : ℚ := ∑ i ∈ range (n+1), w i * ((c.d i : ℚ) + (sign (p c i) b : ℚ))^2
def pick (n : ℕ) (c : C) := decide (cost n c true ≤ cost n c false)
def run : ℕ → C
  | 0 => ⟨false,fun i => (M i).2.1, fun _ => 0⟩
  | n+1 => let c := run n; let b := pick n c; ⟨b,fun i => ((M i).2.2 (c.st i) c.bit).1, fun i => if i ≤ n then c.d i + sign (p c i) b else 0⟩
def x (n : ℕ) := (run n).bit
lemma states (i n : ℕ) : (run n).st i = state (M i) x n := by induction n with | zero => rfl | succ n ih => simp only [run,state,← ih]; rfl
lemma pred (i n : ℕ) : p (run n) i = guess (M i) x n := by simp [p,guess,← states,x]
lemma fresh (n i : ℕ) (h : n ≤ i) : (run n).d i = 0 := by cases n with | zero => rfl | succ n => simp [run,show ¬ i ≤ n by omega]
lemma weights (n : ℕ) : (∑ i ∈ range n, w i) = 2 - 2*w n := by induction n with | zero => simp [w] | succ n ih => rw [sum_range_succ,ih]; unfold w; rw [pow_succ]; ring
lemma wp (i : ℕ) : 0 < w i := by unfold w; positivity
def E (n : ℕ) : ℚ := ∑ i ∈ range n, w i * ((run n).d i : ℚ)^2
lemma step (n : ℕ) : E (n+1) ≤ E n + 2 := by
  let c := run n
  have h : E (n+1) = cost n c (pick n c) := by
    apply sum_congr rfl; intro i hi; have ht : i ≤ n := by simpa using hi
    simp [run, cost, ht, c]
  have avg : cost n c true + cost n c false = 2 * E n + 2 * (∑ i ∈ range (n+1), w i) := by
    have he : E n = ∑ i ∈ range (n+1), w i * (c.d i : ℚ)^2 := by simp [sum_range_succ,c,fresh,E]
    rw [he,mul_sum,mul_sum,← sum_add_distrib]; unfold cost; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; cases hp : p c i <;> simp [sign,hp] <;> ring
  rw [weights] at avg
  rw [h]; unfold pick
  by_cases hh : cost n c true ≤ cost n c false
  · simp [hh]
    linarith [avg, wp (n+1)]
  · simp [hh]
    linarith [avg, wp (n+1)]
lemma bound (n : ℕ) : E n ≤ 2*n := by induction n with | zero => simp [E] | succ n ih => push_cast; linarith [step n]
def hits (i n : ℕ) : ℤ := ∑ j ∈ range n, if guess (M i) x j = x (j+1) then 1 else 0
lemma diff (i n : ℕ) (h : i ≤ n) : (run n).d i = 2*(hits i n-hits i i) - ((n:ℤ)-i) := by
  induction n, h using Nat.le_induction with
  | base => simp [fresh]
  | succ n hn ih =>
    change (if i ≤ n then (run n).d i + sign (p (run n) i) (x (n+1)) else 0) = _
    rw [if_pos hn,ih,pred]; simp only [hits,sum_range_succ,sign,Nat.cast_succ]; split_ifs <;> ring
end Predictor
open Predictor
theorem OMA.solution : type_of% @OMA.S_mo_143931.main := by
  refine ⟨x,fun m => ?_⟩
  let i := Encodable.encode m
  have hm : M i = m := by simp [M,i]
  have lim : Tendsto (fun n : ℕ => ((run n).d i : ℝ) / n) atTop (nhds 0) := by
    apply Metric.tendsto_nhds.mpr; intro ε he
    obtain ⟨K,hK⟩ := exists_nat_gt (2 / ((w i : ℝ)*ε^2))
    filter_upwards [eventually_ge_atTop (max (i+1) K)] with n hn
    have hi : i < n := by omega
    have hw : (0:ℝ) < w i := by exact_mod_cast wp i
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hb := (single_le_sum (f := fun j => w j * ((run n).d j : ℚ)^2) (fun j _ => mul_nonneg (wp j).le (sq_nonneg _)) (mem_range.mpr hi)).trans (bound n)
    have hb' : (w i : ℝ)*((run n).d i : ℝ)^2 ≤ 2*n := by exact_mod_cast hb
    have hk : 2 < (n:ℝ)*((w i : ℝ)*ε^2) := (div_lt_iff₀ (by positivity)).mp (hK.trans_le (by exact_mod_cast (show K ≤ n by omega)))
    have hs := mul_lt_mul_of_pos_right hk hn'
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hn',div_lt_iff₀ hn']; apply lt_of_pow_lt_pow_left₀ 2 (by positivity); rw [sq_abs]; apply lt_of_mul_lt_mul_left (a := (w i : ℝ)) _ hw.le; nlinarith
  have aux := ((lim.add (tendsto_const_div_atTop_nhds_zero_nat (2*(hits i i : ℝ)-i))).add (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)))).div_const 2
  simp only [zero_add,Function.comp_def] at aux
  apply aux.congr'; filter_upwards [eventually_ge_atTop (i+1)] with n hn
  have hd := diff i n (by omega)
  have hr : ((run n).d i : ℝ) = 2*((hits i n : ℝ)-hits i i) - ((n:ℝ)-i) := by exact_mod_cast hd
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change (((run n).d i : ℝ)/n + _ + 1)/2 = _
  rw [hr,← hm]; simp only [hits,Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero]; field_simp; ring
