import OMAStatements.S_oeis_a391251
import Mathlib

/-!
We classify every odd index with two runs of ones, of any positive lengths.
The 86 cases sort the three lengths, compare the largest with the sum of
the other two, and split off short runs. Each case explicitly encodes the
square, verifies its index algebraically, and determines the strict sign
of the difference at 1. Two scalar exceptions remain, and evaluation at
3 distinguishes them. The palindromic-power side follows by factoring
a square one greater than a power of two. The single-run identities,
evaluation at 2, the case 27, and the leading-digit cutoff are adapted
with credit from @samyycX, PR #131096, and Dilcher and Tomkins, Theorem 4.1.
-/
namespace OMA.R_oeis_a391251_R2
open OMA.S_oeis_a391251 Polynomial
private theorem bEven (n : ℕ) : B (2 * n) = X * B n := by
  cases n with
  | zero => simp [B]
  | succ n =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, B]
    simp only [show (2 * n + 2) % 2 = 0 by omega, if_true,
      show (2 * n + 2) / 2 = n + 1 by omega]

private theorem bOdd (n : ℕ) : B (2 * n + 1) = B n + B (n + 1) := by
  cases n with
  | zero => simp [B]
  | succ n =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, B]
    simp only [show ¬ ((2 * n + 1 + 2) % 2 = 0) by omega, if_false,
      show (2 * n + 1 + 2) / 2 = n + 1 by omega]

private theorem evalTwo (k : ℕ) : (B k).eval 2 = (k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | j
    · simp [B]
    · simp [B]
    · let a := (j + 2) / 2
      have hlt : a < j + 2 := by dsimp [a]; omega
      by_cases h : (j + 2) % 2 = 0
      · have he : j + 2 = 2 * a := by dsimp [a]; omega
        rw [he, bEven, eval_mul, eval_X, ih a hlt]
        push_cast
        ring
      · have ho : j + 2 = 2 * a + 1 := by dsimp [a]; omega
        have hb : a + 1 < j + 2 := by dsimp [a]; omega
        rw [ho, bOdd, eval_add, ih a hlt, ih (a + 1) hb]
        push_cast
        ring


private abbrev Runs := List (Bool × ℕ)

/-- Runs are stored from the least significant end. -/
private def value : Runs → ℤ
  | [] => 0
  | (true,j)::w => (value w + 1)*2^j-1
  | (false,j)::w => value w*2^j

private def row : Runs → ℤ × ℤ
  | [] => (0,1)
  | (true,j)::w => ((row w).1+j*(row w).2,(row w).2)
  | (false,j)::w => ((row w).1,j*(row w).1+(row w).2)

private def Realizes (v l r : ℤ) := ∃ n : ℕ, (n:ℤ)=v ∧ (B n).eval 1=l ∧ (B (n+1)).eval 1=r

private theorem zero_run {v l r : ℤ} (h : Realizes v l r) (j : ℕ) :
    Realizes (v*2^j) l (j*l+r) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    obtain ⟨n,hn,hl,hr⟩ := ih
    refine ⟨2*n,?_,?_,?_⟩
    · push_cast; rw [hn,pow_succ]; ring
    · rw [bEven,eval_mul,eval_X,one_mul,hl]
    · rw [bOdd,eval_add,hl,hr]; push_cast; ring

private theorem one_run {v l r : ℤ} (h : Realizes v l r) (j : ℕ) :
    Realizes ((v+1)*2^j-1) (l+j*r) r := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    obtain ⟨n,hn,hl,hr⟩ := ih
    refine ⟨2*n+1,?_,?_,?_⟩
    · push_cast; rw [hn,pow_succ]; ring
    · rw [bOdd,eval_add,hl,hr]; push_cast; ring
    · rw [show 2*n+1+1=2*(n+1) by omega,bEven,eval_mul,eval_X,one_mul,hr]

private theorem realize (w : Runs) : Realizes (value w) (row w).1 (row w).2 := by
  induction w with
  | nil => exact ⟨0,rfl,by simp [B,row],by simp [B,row]⟩
  | cons a w ih =>
    obtain ⟨b,j⟩ := a
    cases b
    · exact zero_run ih j
    · exact one_run ih j

private def pattern (a b : ℕ) : Runs := [(true,a),(false,b),(true,a)]

private def triple (a b c : ℕ) : Runs := [(true,c),(false,b),(true,a)]

private def twoBlocks (a b c : ℕ) : ℕ := (value (triple a b c)).toNat
private def HasTwoBlocks (k : ℕ) : Prop := ∃ a b c : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ k=twoBlocks a b c

private def Class3 (a b c : ℕ) :=
  let n := twoBlocks a b c
  (B (n^2)).eval 1 = ((B n).eval 1)^2 → n=27 ∨ n=7807

private lemma transport3 {a b c i j k : ℕ} (h : Class3 a b c)
    (h1 : a=i) (h2 : b=j) (h3 : c=k) : Class3 i j k := h1 ▸ h2 ▸ h3 ▸ h

private lemma mismatch3 (a b c : ℕ) (sq : Runs)
    (valEq : value sq=(value (triple a b c))^2)
    (different : (row sq).1≠((row (triple a b c)).1)^2) : Class3 a b c := by
  obtain ⟨n,hn,hl,-⟩ := realize (triple a b c)
  obtain ⟨m,hm,hml,-⟩ := realize sq
  have he : m = n^2 := by exact_mod_cast (hm.trans (valEq.trans (congrArg (·^2) hn.symm)))
  subst m
  unfold Class3 twoBlocks
  rw [← hn,Int.toNat_natCast]
  change (B (n^2)).eval 1 = ((B n).eval 1)^2 → _
  intro eq
  exact (different (hml ▸ hl ▸ eq)).elim

section
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide0 (y : ℕ) : Class3 1 (y+1) (y+2) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+2)),(true,(y+y+3)),(false,y),(true,1)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_lt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide1 (x : ℕ) : Class3 (x+2) (x+2) (x+x+4) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+x+4)),(true,(x+2)),(false,(x+1)),(true,(x+3)),(false,1),(true,x),(false,1),(true,1),(false,(x+1)),(true,(x+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide2 : Class3 2 3 5 := by
  apply mismatch3 _ _ _ [(true,1),(false,5),(true,3),(false,1),(true,4),(false,1),(true,2),(false,2),(true,1)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide3 (y : ℕ) : Class3 2 (y+4) (y+6) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+6)),(true,(y+4)),(false,1),(true,(y+5)),(false,1),(true,1),(false,(y+1)),(true,1),(false,2),(true,1)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide4 (x y : ℕ) : Class3 (x+3) (x+y+4) (x+x+y+7) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+x+y+7)),(true,(x+y+4)),(false,(x+2)),(true,(x+y+5)),(false,1),(true,(x+2)),(false,y),(true,1),(false,(x+3)),(true,(x+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide5 : Class3 1 1 3 := by
  apply mismatch3 _ _ _ [(true,1),(false,3),(true,1),(false,4),(true,1)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide6 : Class3 1 1 4 := by
  apply mismatch3 _ _ _ [(true,1),(false,4),(true,1),(false,1),(true,1),(false,3),(true,1)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide7 (z : ℕ) : Class3 1 1 (z+5) := by
  apply mismatch3 _ _ _ [(true,1),(false,(z+5)),(true,1),(false,1),(true,(z+2)),(false,3),(true,1)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide8 : Class3 2 2 5 := by
  apply mismatch3 _ _ _ [(true,1),(false,5),(true,2),(false,5),(true,1),(false,1),(true,1),(false,1),(true,1)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide9 (z : ℕ) : Class3 2 2 (z+6) := by
  apply mismatch3 _ _ _ [(true,1),(false,(z+6)),(true,2),(false,2),(true,(z+1)),(false,3),(true,1),(false,1),(true,1),(false,1),(true,1)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide10 (x z : ℕ) : Class3 (x+3) (x+3) (x+x+z+7) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+x+z+7)),(true,(x+3)),(false,(x+3)),(true,z),(false,(x+4)),(true,(x+2)),(false,1),(true,1),(false,(x+2)),(true,(x+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide11 (y : ℕ) : Class3 1 (y+2) (y+4) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+4)),(true,(y+2)),(false,(y+4)),(true,1),(false,y),(true,1)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_lt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide12 (x : ℕ) : Class3 (x+2) (x+3) (x+x+6) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+x+6)),(true,(x+3)),(false,(x+x+6)),(true,(x+3)),(false,(x+2)),(true,(x+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_lt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide13 (x y : ℕ) : Class3 (x+2) (x+y+4) (x+x+y+7) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+x+y+7)),(true,(x+y+4)),(false,(x+x+y+7)),(true,(x+2)),(false,(y+1)),(true,1),(false,(x+2)),(true,(x+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide14 (x y z : ℕ) : Class3 (x+1) (x+y+2) (x+x+y+z+5) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+x+y+z+5)),(true,(x+y+2)),(false,(x+1)),(true,(z+1)),(false,(x+y+3)),(true,(x+1)),(false,y),(true,1),(false,(x+1)),(true,x)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide15 (y : ℕ) : Class3 1 (y+1) (y+1) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+1)),(true,y),(false,1),(true,(y+1)),(false,y),(true,1)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_lt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide16 : Class3 2 2 2 := by
  apply mismatch3 _ _ _ [(true,1),(false,2),(true,1),(false,1),(true,1),(false,3),(true,1),(false,1),(true,1)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide17 (x : ℕ) : Class3 (x+3) (x+3) (x+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+3)),(true,(x+2)),(false,1),(true,1),(false,(x+3)),(true,(x+1)),(false,1),(true,1),(false,(x+2)),(true,(x+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide18 (x y : ℕ) : Class3 (x+2) (x+y+3) (x+y+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+y+3)),(true,(x+y+2)),(false,1),(true,1),(false,(x+1)),(true,(y+1)),(false,1),(true,(x+1)),(false,y),(true,1),(false,(x+2)),(true,(x+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide19 (x z : ℕ) : Class3 (x+z+2) (x+z+2) (x+z+z+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+z+z+3)),(true,(x+z+2)),(false,z),(true,1),(false,(x+1)),(true,(z+1)),(false,1),(true,(x+z)),(false,1),(true,1),(false,(x+z+1)),(true,(x+z+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide20 (x y z : ℕ) : Class3 (x+z+2) (x+y+z+3) (x+y+z+z+4) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+y+z+z+4)),(true,(x+y+z+3)),(false,z),(true,1),(false,(x+1)),(true,(y+z+2)),(false,1),(true,(x+z+1)),(false,y),(true,1),(false,(x+z+2)),(true,(x+z+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide21 (z : ℕ) : Class3 1 (z+2) 1 := by
  apply mismatch3 _ _ _ [(true,1),(false,(z+3)),(true,1),(false,(z+1)),(true,1)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_lt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide22 (y z : ℕ) : Class3 1 (y+z+3) (y+2) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+2)),(true,(y+1)),(false,(z+2)),(true,(y+2)),(false,(y+z+2)),(true,1)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide23 (x y z : ℕ) : Class3 (x+2) (x+x+y+z+4) (x+y+2) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+y+2)),(true,(x+y+1)),(false,(x+z+3)),(true,1),(false,(x+1)),(true,y),(false,1),(true,(x+1)),(false,(x+y+z+1)),(true,1),(false,(x+2)),(true,(x+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide24 (y : ℕ) : Class3 1 (y+1) (y+1) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+1)),(true,y),(false,1),(true,(y+1)),(false,y),(true,1)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_lt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide25 : Class3 2 2 2 := by
  apply mismatch3 _ _ _ [(true,1),(false,2),(true,1),(false,1),(true,1),(false,3),(true,1),(false,1),(true,1)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide26 (x : ℕ) : Class3 (x+3) (x+3) (x+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+3)),(true,(x+2)),(false,1),(true,1),(false,(x+3)),(true,(x+1)),(false,1),(true,1),(false,(x+2)),(true,(x+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide27 (x y : ℕ) : Class3 (x+2) (x+y+3) (x+y+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+y+3)),(true,(x+y+2)),(false,1),(true,1),(false,(x+1)),(true,(y+1)),(false,1),(true,(x+1)),(false,y),(true,1),(false,(x+2)),(true,(x+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide28 (x y z : ℕ) : Class3 (x+z+2) (x+y+z+z+3) (x+y+z+2) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+y+z+2)),(true,(x+y+z+1)),(false,(z+2)),(true,1),(false,(x+z+1)),(true,y),(false,1),(true,(x+z+1)),(false,(y+z)),(true,1),(false,(x+z+2)),(true,(x+z+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide29 (y : ℕ) : Class3 (y+1) 1 (y+2) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+2)),(true,1),(false,y),(true,(y+3)),(false,1),(true,y)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_lt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide30 (y : ℕ) : Class3 (y+1) 1 (y+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+3)),(true,1),(false,(y+y+4)),(true,(y+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_lt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide31 (y : ℕ) : Class3 (y+1) 1 (y+4) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+4)),(true,1),(false,(y+1)),(true,1),(false,(y+3)),(true,(y+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_lt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide32 (y z : ℕ) : Class3 (y+1) 1 (y+z+5) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+z+5)),(true,1),(false,(y+1)),(true,(z+2)),(false,(y+3)),(true,(y+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide33 (x y : ℕ) : Class3 (x+y+2) (x+2) (x+x+y+4) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+x+y+4)),(true,(x+2)),(false,(x+y+1)),(true,(x+3)),(false,1),(true,x),(false,(y+1)),(true,1),(false,(x+1)),(true,(x+y+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide34 : Class3 2 2 5 := by
  apply mismatch3 _ _ _ [(true,1),(false,5),(true,2),(false,5),(true,1),(false,1),(true,1),(false,1),(true,1)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide35 : Class3 3 2 6 := by
  apply mismatch3 _ _ _ [(true,1),(false,6),(true,2),(false,6),(true,1),(false,2),(true,1),(false,1),(true,2)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide36 : Class3 4 2 7 := by
  intro _; right; decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide37 (y : ℕ) : Class3 (y+5) 2 (y+8) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+8)),(true,2),(false,(y+8)),(true,1),(false,(y+4)),(true,1),(false,1),(true,(y+4))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide38 (y z : ℕ) : Class3 (y+2) 2 (y+z+6) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+z+6)),(true,2),(false,(y+2)),(true,(z+1)),(false,3),(true,1),(false,(y+1)),(true,1),(false,1),(true,(y+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide39 (x y z : ℕ) : Class3 (x+y+3) (x+3) (x+x+y+z+7) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+x+y+z+7)),(true,(x+3)),(false,(x+y+3)),(true,z),(false,(x+4)),(true,(x+2)),(false,(y+1)),(true,1),(false,(x+2)),(true,(x+y+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide40 : Class3 1 1 1 := by
  apply mismatch3 _ _ _ [(true,1),(false,2),(true,2)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide41 : Class3 2 1 2 := by
  intro _; left; decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide42 (y : ℕ) : Class3 (y+3) 1 (y+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+3)),(true,1),(false,(y+1)),(true,1),(false,1),(true,(y+3)),(false,1),(true,(y+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide43 : Class3 2 2 2 := by
  apply mismatch3 _ _ _ [(true,1),(false,2),(true,1),(false,1),(true,1),(false,3),(true,1),(false,1),(true,1)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide44 : Class3 3 2 3 := by
  apply mismatch3 _ _ _ [(true,1),(false,3),(true,3),(false,5),(true,1),(false,1),(true,2)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide45 : Class3 4 2 4 := by
  apply mismatch3 _ _ _ [(true,1),(false,4),(true,2),(false,1),(true,1),(false,6),(true,1),(false,1),(true,3)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide46 : Class3 5 2 5 := by
  apply mismatch3 _ _ _ [(true,1),(false,5),(true,2),(false,2),(true,1),(false,7),(true,1),(false,1),(true,4)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide47 : Class3 6 2 6 := by
  apply mismatch3 _ _ _ [(true,1),(false,6),(true,2),(false,3),(true,1),(false,8),(true,1),(false,1),(true,5)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide48 : Class3 7 2 7 := by
  apply mismatch3 _ _ _ [(true,1),(false,7),(true,2),(false,4),(true,1),(false,9),(true,1),(false,1),(true,6)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide49 (y : ℕ) : Class3 (y+8) 2 (y+8) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+8)),(true,2),(false,(y+5)),(true,1),(false,(y+10)),(true,1),(false,1),(true,(y+7))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide50 (x : ℕ) : Class3 (x+3) (x+3) (x+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+3)),(true,(x+2)),(false,1),(true,1),(false,(x+3)),(true,(x+1)),(false,1),(true,1),(false,(x+2)),(true,(x+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide51 (x y : ℕ) : Class3 (x+y+4) (x+3) (x+y+4) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+y+4)),(true,(x+3)),(false,y),(true,1),(false,(x+4)),(true,(x+1)),(false,(y+2)),(true,1),(false,(x+2)),(true,(x+y+3))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide52 (x y z : ℕ) : Class3 (x+y+z+2) (x+z+2) (x+y+z+z+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+y+z+z+3)),(true,(x+z+2)),(false,(y+z)),(true,1),(false,(x+1)),(true,(z+1)),(false,1),(true,(x+z)),(false,(y+1)),(true,1),(false,(x+z+1)),(true,(x+y+z+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide53 (z : ℕ) : Class3 1 (z+2) 1 := by
  apply mismatch3 _ _ _ [(true,1),(false,(z+3)),(true,1),(false,(z+1)),(true,1)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_lt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide54 (y z : ℕ) : Class3 (y+2) (y+z+3) 1 := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+z+4)),(true,(y+2)),(false,(z+1)),(true,1),(false,(y+2)),(true,(y+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide55 (x y z : ℕ) : Class3 (x+y+2) (x+x+y+z+4) (x+2) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+2)),(true,(x+1)),(false,(x+y+z+3)),(true,1),(false,(x+1)),(true,y),(false,1),(true,(x+1)),(false,(x+z+1)),(true,1),(false,(x+y+2)),(true,(x+y+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide56 (y : ℕ) : Class3 (y+1) (y+1) 1 := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+2)),(true,(y+2)),(false,(y+1)),(true,y)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_lt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide57 : Class3 2 2 2 := by
  apply mismatch3 _ _ _ [(true,1),(false,2),(true,1),(false,1),(true,1),(false,3),(true,1),(false,1),(true,1)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide58 (y : ℕ) : Class3 (y+3) (y+3) 2 := by
  apply mismatch3 _ _ _ [(true,1),(false,2),(true,1),(false,(y+2)),(true,1),(false,1),(true,(y+1)),(false,2),(true,1),(false,(y+2)),(true,(y+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide59 (x y : ℕ) : Class3 (x+y+3) (x+y+3) (x+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+3)),(true,(x+2)),(false,(y+1)),(true,1),(false,(x+2)),(true,y),(false,1),(true,(x+1)),(false,1),(true,1),(false,(x+y+2)),(true,(x+y+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide60 (x y z : ℕ) : Class3 (x+y+z+2) (x+y+z+z+3) (x+z+2) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+z+2)),(true,(x+z+1)),(false,(y+z+2)),(true,1),(false,(x+z+1)),(true,y),(false,1),(true,(x+z+1)),(false,z),(true,1),(false,(x+y+z+2)),(true,(x+y+z+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide61 (x z : ℕ) : Class3 (x+x+z+2) (x+1) (x+1) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+1)),(true,x),(false,1),(true,1),(false,x),(true,x),(false,(z+1)),(true,(x+1)),(false,(x+1)),(true,(x+x+z+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide62 (x y z : ℕ) : Class3 (x+x+y+z+3) (x+1) (x+y+2) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+y+2)),(true,(x+1)),(false,y),(true,1),(false,(x+1)),(true,x),(false,(z+1)),(true,(x+y+2)),(false,(x+1)),(true,(x+x+y+z+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide63 : Class3 1 1 1 := by
  apply mismatch3 _ _ _ [(true,1),(false,2),(true,2)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide64 (z : ℕ) : Class3 (z+z+3) (z+2) (z+2) := by
  apply mismatch3 _ _ _ [(true,1),(false,(z+2)),(true,(z+1)),(false,1),(true,1),(false,(z+1)),(true,(z+z+3)),(false,(z+2)),(true,(z+z+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide65 : Class3 2 1 2 := by
  intro _; left; decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide66 (z : ℕ) : Class3 (z+z+4) (z+2) (z+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(z+3)),(true,(z+3)),(false,(z+2)),(true,(z+z+4)),(false,(z+2)),(true,(z+z+3))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide67 (y z : ℕ) : Class3 (y+z+z+3) (z+1) (y+z+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+z+3)),(true,(z+1)),(false,(y+1)),(true,1),(false,(z+1)),(true,(y+z+z+3)),(false,(z+1)),(true,(y+z+z+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide68 : Class3 2 2 2 := by
  apply mismatch3 _ _ _ [(true,1),(false,2),(true,1),(false,1),(true,1),(false,3),(true,1),(false,1),(true,1)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide69 (z : ℕ) : Class3 (z+z+4) (z+3) (z+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(z+3)),(true,(z+2)),(false,1),(true,1),(false,(z+2)),(true,(z+1)),(false,(z+3)),(true,1),(false,(z+2)),(true,(z+z+3))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide70 : Class3 3 2 3 := by
  apply mismatch3 _ _ _ [(true,1),(false,3),(true,3),(false,5),(true,1),(false,1),(true,2)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide71 : Class3 4 2 4 := by
  apply mismatch3 _ _ _ [(true,1),(false,4),(true,2),(false,1),(true,1),(false,6),(true,1),(false,1),(true,3)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide72 : Class3 5 2 5 := by
  apply mismatch3 _ _ _ [(true,1),(false,5),(true,2),(false,2),(true,1),(false,7),(true,1),(false,1),(true,4)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide73 : Class3 6 2 6 := by
  apply mismatch3 _ _ _ [(true,1),(false,6),(true,2),(false,3),(true,1),(false,8),(true,1),(false,1),(true,5)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide74 : Class3 7 2 7 := by
  apply mismatch3 _ _ _ [(true,1),(false,7),(true,2),(false,4),(true,1),(false,9),(true,1),(false,1),(true,6)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide75 (y : ℕ) : Class3 (y+8) 2 (y+8) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+8)),(true,2),(false,(y+5)),(true,1),(false,(y+10)),(true,1),(false,1),(true,(y+7))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide76 (y z : ℕ) : Class3 (y+z+z+5) (z+3) (y+z+4) := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+z+4)),(true,(z+3)),(false,y),(true,1),(false,(z+3)),(true,(z+1)),(false,(y+z+4)),(true,1),(false,(z+2)),(true,(y+z+z+4))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide77 (x z : ℕ) : Class3 (x+z+z+3) (x+z+3) (x+z+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+z+3)),(true,(x+z+2)),(false,1),(true,1),(false,(x+z+2)),(true,z),(false,1),(true,(x+1)),(false,(z+1)),(true,1),(false,(x+z+2)),(true,(x+z+z+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide78 (x y z : ℕ) : Class3 (x+y+z+z+4) (x+z+3) (x+y+z+4) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+y+z+4)),(true,(x+z+3)),(false,y),(true,1),(false,(x+z+3)),(true,z),(false,1),(true,(x+1)),(false,(y+z+2)),(true,1),(false,(x+z+2)),(true,(x+y+z+z+3))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide79 (x y z : ℕ) : Class3 (x+x+y+z+2) (x+y+1) (x+1) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+1)),(true,x),(false,(y+1)),(true,1),(false,x),(true,(x+y)),(false,(z+1)),(true,(x+1)),(false,(x+y+1)),(true,(x+x+y+z+1))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide80 (y : ℕ) : Class3 (y+1) (y+1) 1 := by
  apply mismatch3 _ _ _ [(true,1),(false,(y+2)),(true,(y+2)),(false,(y+1)),(true,y)]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_lt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide81 (y z : ℕ) : Class3 (y+z+z+3) (y+z+2) (z+2) := by
  apply mismatch3 _ _ _ [(true,1),(false,(z+2)),(true,(z+1)),(false,(y+1)),(true,1),(false,(z+1)),(true,(y+z+z+3)),(false,(y+z+2)),(true,(y+z+z+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide82 : Class3 2 2 2 := by
  apply mismatch3 _ _ _ [(true,1),(false,2),(true,1),(false,1),(true,1),(false,3),(true,1),(false,1),(true,1)]
  · decide
  · decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide83 (z : ℕ) : Class3 (z+z+4) (z+3) (z+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(z+3)),(true,(z+2)),(false,1),(true,1),(false,(z+2)),(true,(z+1)),(false,(z+3)),(true,1),(false,(z+2)),(true,(z+z+3))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide84 (y z : ℕ) : Class3 (y+z+z+3) (y+z+3) (z+2) := by
  apply mismatch3 _ _ _ [(true,1),(false,(z+2)),(true,(z+1)),(false,(y+2)),(true,1),(false,(z+1)),(true,(y+z+1)),(false,(z+2)),(true,1),(false,(y+z+2)),(true,(y+z+z+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma wide85 (x y z : ℕ) : Class3 (x+y+z+z+3) (x+y+z+3) (x+z+3) := by
  apply mismatch3 _ _ _ [(true,1),(false,(x+z+3)),(true,(x+z+2)),(false,(y+1)),(true,1),(false,(x+z+2)),(true,(y+z)),(false,1),(true,(x+1)),(false,(z+1)),(true,1),(false,(x+y+z+2)),(true,(x+y+z+z+2))]
  · simp only [triple,value,pow_add]; norm_num; ring
  · apply ne_of_gt
    simp only [triple,row]; push_cast; apply sub_pos.mp; ring_nf
    all_goals positivity
end

private lemma side0 (x y z : ℕ) : Class3 (x+1) (x+y+1) (x+x+y+z+2) := by
  cases z with
  | zero =>
    cases x with
    | zero =>
      exact transport3 (wide0 y) (by omega) (by omega) (by omega)
    | succ x =>
      cases y with
      | zero =>
        exact transport3 (wide1 x) (by omega) (by omega) (by omega)
      | succ y =>
        cases x with
        | zero =>
          cases y with
          | zero =>
            exact transport3 (wide2) (by omega) (by omega) (by omega)
          | succ y =>
            exact transport3 (wide3 y) (by omega) (by omega) (by omega)
        | succ x =>
          exact transport3 (wide4 x y) (by omega) (by omega) (by omega)
  | succ z =>
    cases y with
    | zero =>
      cases x with
      | zero =>
        cases z with
        | zero =>
          exact transport3 (wide5) (by omega) (by omega) (by omega)
        | succ z =>
          cases z with
          | zero =>
            exact transport3 (wide6) (by omega) (by omega) (by omega)
          | succ z =>
            exact transport3 (wide7 z) (by omega) (by omega) (by omega)
      | succ x =>
        cases x with
        | zero =>
          cases z with
          | zero =>
            exact transport3 (wide8) (by omega) (by omega) (by omega)
          | succ z =>
            exact transport3 (wide9 z) (by omega) (by omega) (by omega)
        | succ x =>
          exact transport3 (wide10 x z) (by omega) (by omega) (by omega)
    | succ y =>
      cases z with
      | zero =>
        cases x with
        | zero =>
          exact transport3 (wide11 y) (by omega) (by omega) (by omega)
        | succ x =>
          cases y with
          | zero =>
            exact transport3 (wide12 x) (by omega) (by omega) (by omega)
          | succ y =>
            exact transport3 (wide13 x y) (by omega) (by omega) (by omega)
      | succ z =>
        exact transport3 (wide14 x y z) (by omega) (by omega) (by omega)
private lemma side1 (x y z : ℕ) : Class3 (x+z+1) (x+y+z+1) (x+y+z+z+1) := by
  cases z with
  | zero =>
    cases x with
    | zero =>
      exact transport3 (wide15 y) (by omega) (by omega) (by omega)
    | succ x =>
      cases y with
      | zero =>
        cases x with
        | zero =>
          exact transport3 (wide16) (by omega) (by omega) (by omega)
        | succ x =>
          exact transport3 (wide17 x) (by omega) (by omega) (by omega)
      | succ y =>
        exact transport3 (wide18 x y) (by omega) (by omega) (by omega)
  | succ z =>
    cases y with
    | zero =>
      exact transport3 (wide19 x z) (by omega) (by omega) (by omega)
    | succ y =>
      exact transport3 (wide20 x y z) (by omega) (by omega) (by omega)
private lemma side2 (x y z : ℕ) : Class3 (x+1) (x+x+y+z+2) (x+y+1) := by
  cases x with
  | zero =>
    cases y with
    | zero =>
      exact transport3 (wide21 z) (by omega) (by omega) (by omega)
    | succ y =>
      exact transport3 (wide22 y z) (by omega) (by omega) (by omega)
  | succ x =>
    exact transport3 (wide23 x y z) (by omega) (by omega) (by omega)
private lemma side3 (x y z : ℕ) : Class3 (x+z+1) (x+y+z+z+1) (x+y+z+1) := by
  cases z with
  | zero =>
    cases x with
    | zero =>
      exact transport3 (wide24 y) (by omega) (by omega) (by omega)
    | succ x =>
      cases y with
      | zero =>
        cases x with
        | zero =>
          exact transport3 (wide25) (by omega) (by omega) (by omega)
        | succ x =>
          exact transport3 (wide26 x) (by omega) (by omega) (by omega)
      | succ y =>
        exact transport3 (wide27 x y) (by omega) (by omega) (by omega)
  | succ z =>
    exact transport3 (wide28 x y z) (by omega) (by omega) (by omega)
private lemma side4 (x y z : ℕ) : Class3 (x+y+1) (x+1) (x+x+y+z+2) := by
  cases x with
  | zero =>
    cases z with
    | zero =>
      exact transport3 (wide29 y) (by omega) (by omega) (by omega)
    | succ z =>
      cases z with
      | zero =>
        exact transport3 (wide30 y) (by omega) (by omega) (by omega)
      | succ z =>
        cases z with
        | zero =>
          exact transport3 (wide31 y) (by omega) (by omega) (by omega)
        | succ z =>
          exact transport3 (wide32 y z) (by omega) (by omega) (by omega)
  | succ x =>
    cases z with
    | zero =>
      exact transport3 (wide33 x y) (by omega) (by omega) (by omega)
    | succ z =>
      cases x with
      | zero =>
        cases z with
        | zero =>
          cases y with
          | zero =>
            exact transport3 (wide34) (by omega) (by omega) (by omega)
          | succ y =>
            cases y with
            | zero =>
              exact transport3 (wide35) (by omega) (by omega) (by omega)
            | succ y =>
              cases y with
              | zero =>
                exact transport3 (wide36) (by omega) (by omega) (by omega)
              | succ y =>
                exact transport3 (wide37 y) (by omega) (by omega) (by omega)
        | succ z =>
          exact transport3 (wide38 y z) (by omega) (by omega) (by omega)
      | succ x =>
        exact transport3 (wide39 x y z) (by omega) (by omega) (by omega)
private lemma side5 (x y z : ℕ) : Class3 (x+y+z+1) (x+z+1) (x+y+z+z+1) := by
  cases z with
  | zero =>
    cases x with
    | zero =>
      cases y with
      | zero =>
        exact transport3 (wide40) (by omega) (by omega) (by omega)
      | succ y =>
        cases y with
        | zero =>
          exact transport3 (wide41) (by omega) (by omega) (by omega)
        | succ y =>
          exact transport3 (wide42 y) (by omega) (by omega) (by omega)
    | succ x =>
      cases x with
      | zero =>
        cases y with
        | zero =>
          exact transport3 (wide43) (by omega) (by omega) (by omega)
        | succ y =>
          cases y with
          | zero =>
            exact transport3 (wide44) (by omega) (by omega) (by omega)
          | succ y =>
            cases y with
            | zero =>
              exact transport3 (wide45) (by omega) (by omega) (by omega)
            | succ y =>
              cases y with
              | zero =>
                exact transport3 (wide46) (by omega) (by omega) (by omega)
              | succ y =>
                cases y with
                | zero =>
                  exact transport3 (wide47) (by omega) (by omega) (by omega)
                | succ y =>
                  cases y with
                  | zero =>
                    exact transport3 (wide48) (by omega) (by omega) (by omega)
                  | succ y =>
                    exact transport3 (wide49 y) (by omega) (by omega) (by omega)
      | succ x =>
        cases y with
        | zero =>
          exact transport3 (wide50 x) (by omega) (by omega) (by omega)
        | succ y =>
          exact transport3 (wide51 x y) (by omega) (by omega) (by omega)
  | succ z =>
    exact transport3 (wide52 x y z) (by omega) (by omega) (by omega)
private lemma side6 (x y z : ℕ) : Class3 (x+y+1) (x+x+y+z+2) (x+1) := by
  cases x with
  | zero =>
    cases y with
    | zero =>
      exact transport3 (wide53 z) (by omega) (by omega) (by omega)
    | succ y =>
      exact transport3 (wide54 y z) (by omega) (by omega) (by omega)
  | succ x =>
    exact transport3 (wide55 x y z) (by omega) (by omega) (by omega)
private lemma side7 (x y z : ℕ) : Class3 (x+y+z+1) (x+y+z+z+1) (x+z+1) := by
  cases z with
  | zero =>
    cases x with
    | zero =>
      exact transport3 (wide56 y) (by omega) (by omega) (by omega)
    | succ x =>
      cases x with
      | zero =>
        cases y with
        | zero =>
          exact transport3 (wide57) (by omega) (by omega) (by omega)
        | succ y =>
          exact transport3 (wide58 y) (by omega) (by omega) (by omega)
      | succ x =>
        exact transport3 (wide59 x y) (by omega) (by omega) (by omega)
  | succ z =>
    exact transport3 (wide60 x y z) (by omega) (by omega) (by omega)
private lemma side8 (x y z : ℕ) : Class3 (x+x+y+z+2) (x+1) (x+y+1) := by
  cases y with
  | zero =>
    exact transport3 (wide61 x z) (by omega) (by omega) (by omega)
  | succ y =>
    exact transport3 (wide62 x y z) (by omega) (by omega) (by omega)
private lemma side9 (x y z : ℕ) : Class3 (x+y+z+z+1) (x+z+1) (x+y+z+1) := by
  cases x with
  | zero =>
    cases y with
    | zero =>
      cases z with
      | zero =>
        exact transport3 (wide63) (by omega) (by omega) (by omega)
      | succ z =>
        exact transport3 (wide64 z) (by omega) (by omega) (by omega)
    | succ y =>
      cases y with
      | zero =>
        cases z with
        | zero =>
          exact transport3 (wide65) (by omega) (by omega) (by omega)
        | succ z =>
          exact transport3 (wide66 z) (by omega) (by omega) (by omega)
      | succ y =>
        exact transport3 (wide67 y z) (by omega) (by omega) (by omega)
  | succ x =>
    cases x with
    | zero =>
      cases y with
      | zero =>
        cases z with
        | zero =>
          exact transport3 (wide68) (by omega) (by omega) (by omega)
        | succ z =>
          exact transport3 (wide69 z) (by omega) (by omega) (by omega)
      | succ y =>
        cases z with
        | zero =>
          cases y with
          | zero =>
            exact transport3 (wide70) (by omega) (by omega) (by omega)
          | succ y =>
            cases y with
            | zero =>
              exact transport3 (wide71) (by omega) (by omega) (by omega)
            | succ y =>
              cases y with
              | zero =>
                exact transport3 (wide72) (by omega) (by omega) (by omega)
              | succ y =>
                cases y with
                | zero =>
                  exact transport3 (wide73) (by omega) (by omega) (by omega)
                | succ y =>
                  cases y with
                  | zero =>
                    exact transport3 (wide74) (by omega) (by omega) (by omega)
                  | succ y =>
                    exact transport3 (wide75 y) (by omega) (by omega) (by omega)
        | succ z =>
          exact transport3 (wide76 y z) (by omega) (by omega) (by omega)
    | succ x =>
      cases y with
      | zero =>
        exact transport3 (wide77 x z) (by omega) (by omega) (by omega)
      | succ y =>
        exact transport3 (wide78 x y z) (by omega) (by omega) (by omega)
private lemma side10 (x y z : ℕ) : Class3 (x+x+y+z+2) (x+y+1) (x+1) := by
  exact transport3 (wide79 x y z) (by omega) (by omega) (by omega)
private lemma side11 (x y z : ℕ) : Class3 (x+y+z+z+1) (x+y+z+1) (x+z+1) := by
  cases x with
  | zero =>
    cases z with
    | zero =>
      exact transport3 (wide80 y) (by omega) (by omega) (by omega)
    | succ z =>
      exact transport3 (wide81 y z) (by omega) (by omega) (by omega)
  | succ x =>
    cases x with
    | zero =>
      cases y with
      | zero =>
        cases z with
        | zero =>
          exact transport3 (wide82) (by omega) (by omega) (by omega)
        | succ z =>
          exact transport3 (wide83 z) (by omega) (by omega) (by omega)
      | succ y =>
        exact transport3 (wide84 y z) (by omega) (by omega) (by omega)
    | succ x =>
      exact transport3 (wide85 x y z) (by omega) (by omega) (by omega)
theorem two_block_scalar (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) : Class3 a b c := by
  by_cases h0 : a ≤ b ∧ b ≤ c
  · by_cases h : a+b ≤ c
    · exact transport3 (side0 (a-1) (b-a) (c-(a+b))) (by omega) (by omega) (by omega)
    · exact transport3 (side1 (a-1-(c-b)) (b-a) (c-b)) (by omega) (by omega) (by omega)
  by_cases h1 : a ≤ c ∧ c ≤ b
  · by_cases h : a+c ≤ b
    · exact transport3 (side2 (a-1) (c-a) (b-(a+c))) (by omega) (by omega) (by omega)
    · exact transport3 (side3 (a-1-(b-c)) (c-a) (b-c)) (by omega) (by omega) (by omega)
  by_cases h2 : b ≤ a ∧ a ≤ c
  · by_cases h : b+a ≤ c
    · exact transport3 (side4 (b-1) (a-b) (c-(b+a))) (by omega) (by omega) (by omega)
    · exact transport3 (side5 (b-1-(c-a)) (a-b) (c-a)) (by omega) (by omega) (by omega)
  by_cases h3 : c ≤ a ∧ a ≤ b
  · by_cases h : c+a ≤ b
    · exact transport3 (side6 (c-1) (a-c) (b-(c+a))) (by omega) (by omega) (by omega)
    · exact transport3 (side7 (c-1-(b-a)) (a-c) (b-a)) (by omega) (by omega) (by omega)
  by_cases h4 : b ≤ c ∧ c ≤ a
  · by_cases h : b+c ≤ a
    · exact transport3 (side8 (b-1) (c-b) (a-(b+c))) (by omega) (by omega) (by omega)
    · exact transport3 (side9 (b-1-(a-c)) (c-b) (a-c)) (by omega) (by omega) (by omega)
  by_cases h5 : c ≤ b ∧ b ≤ a
  · by_cases h : c+b ≤ a
    · exact transport3 (side10 (c-1) (b-c) (a-(c+b))) (by omega) (by omega) (by omega)
    · exact transport3 (side11 (c-1-(a-b)) (b-c) (a-b)) (by omega) (by omega) (by omega)
  omega

private def indexBits : List Bool → ℕ
  | [] => 0
  | true::w => 2*indexBits w+1
  | false::w => 2*indexBits w

private def atThree : List Bool → ℤ × ℤ
  | [] => (0,1)
  | true::w => ((atThree w).1+(atThree w).2,3*(atThree w).2)
  | false::w => (3*(atThree w).1,(atThree w).1+(atThree w).2)

private lemma readThree (w : List Bool) :
    (B (indexBits w)).eval 3=(atThree w).1 ∧ (B (indexBits w+1)).eval 3=(atThree w).2 := by
  induction w with
  | nil => simp [indexBits,atThree,B]
  | cons bit w ih =>
    cases bit
    · simp only [indexBits,atThree,bEven,bOdd,eval_mul,eval_add,eval_X,ih.1,ih.2,and_self]
    · simp only [indexBits,atThree,show 2*indexBits w+1+1=2*(indexBits w+1) by omega,
        bEven,bOdd,eval_add,eval_mul,eval_X,ih.1,ih.2,and_self]

private lemma reject7807 (h : B (7807^2)=B 7807^2) : False := by
  let short := [true,true,true,true,true,true,true,false,false,true,true,true,true]
  let long := [true,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,true,false,false,false,true,false,true,true,true]
  have f := (readThree short).1
  have g := (readThree long).1
  change (B 7807).eval 3=263773 at f
  change (B (7807^2)).eval 3=70641787849 at g
  rw [h,eval_pow,f] at g
  norm_num at g

theorem stern_two_blocks {k : ℕ} (h : HasTwoBlocks k) (hs : InSeq k) : k=27 := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := h
  obtain ⟨_,m,hm⟩ := hs
  have e := congrArg (fun p : ℤ[X] => p.eval 2) hm
  simp only [evalTwo,eval_pow] at e
  have idx : m=(twoBlocks a b c)^2 := by exact_mod_cast e
  subst m
  have e1 := congrArg (fun p : ℤ[X] => p.eval 1) hm
  rw [eval_pow] at e1
  rcases two_block_scalar a b c ha hb hc e1 with solved|other
  · exact solved
  · rw [other] at hm
    exact (reject7807 hm).elim

/-- The integer with bits 1^a 0^b 1^a, for positive run lengths. -/
private def twoRunNumber (a b : ℕ) : ℕ := (2^a-1)*(2^(a+b)+1)

private def TwoRun (k : ℕ) : Prop := ∃ a b : ℕ, 0<a ∧ 0<b ∧ k=twoRunNumber a b

private lemma read_pattern (a b : ℕ) : (value (pattern a b)).toNat = twoRunNumber a b := by
  have pos : 1  ≤  (2:ℕ)^a := Nat.one_le_pow _ _ (by decide)
  have eq : value (pattern a b)=(twoRunNumber a b : ℤ) := by
    simp only [pattern,value,twoRunNumber,pow_add]
    push_cast [Nat.cast_sub pos]
    ring
  rw [eq,Int.toNat_natCast]

private lemma order_unique (a b : ℕ) (u v : ℤ)
    (h : 2^a*(2*u+1)=2^b*(2*v+1)) : a=b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => rw [pow_zero,one_mul,pow_succ',mul_assoc] at h; omega
  | succ a ih =>
    cases b with
    | zero => rw [pow_zero,one_mul,pow_succ',mul_assoc] at h; omega
    | succ b =>
      rw [pow_succ' _ a,pow_succ' _ b,mul_assoc,mul_assoc] at h
      exact congrArg Nat.succ (ih b (by omega))

private lemma odd_lift (M z : ℤ) (oddM : M=2*z+1) (t : ℕ) :
    ∃ v : ℤ, M^(2*t+1)+1=(M+1)*(2*v+1) := by
  induction t with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨v*M^2+M*z,?_⟩
    rw [show 2*(t+1)+1=(2*t+1)+2 by omega,pow_add]
    linear_combination M^2*h + M*(M+1)*oddM

private lemma square_above_power {s j : ℕ} (hj : 1 ≤ j) (h : s^2=2^j+1) : s=3 := by
  have hp := Nat.pow_le_pow_right (by decide : 0<2) hj
  have hs : 1<s := by nlinarith [show 2 ≤ 2^j by simpa using hp]
  have prod : (s-1)*(s+1)=2^j := by
    have he : s-1+1=s := by omega
    nlinarith [congrArg (fun n : ℕ => n*(s+1)) he]
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show s-1∣2^j from ⟨s+1,prod.symm⟩)
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show s+1∣2^j from ⟨s-1,by rw [←prod,Nat.mul_comm]⟩)
  have uv : u<v := by
    by_contra! le
    have := Nat.pow_le_pow_right (by decide : 0<2) le
    omega
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show u+1 ≤ v by omega)
  rw [pow_succ] at le
  have top : s ≤ 3 := by omega
  have ne : s≠2 := by
    rintro rfl
    rcases j with _|j
    · omega
    · rw [pow_succ] at h; norm_num at h; omega
  omega

/-- A palindromic two-run odd Mersenne power must be the cube of three. -/
theorem power_two_run {k n t : ℕ} (h : TwoRun k) (hn : 0<n)
    (power : k=(2^n-1)^(2*t+1)) : k=27 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  let M := 2^(i+1)-1
  have pos : 1  ≤  (2:ℕ)^(i+1) := Nat.one_le_pow _ _ (by decide)
  have pA : 1  ≤  (2:ℕ)^a := Nat.one_le_pow _ _ (by decide)
  have mcast : (M:ℤ)=(2:ℤ)^(i+1)-1 := by dsimp [M]; push_cast [Nat.cast_sub pos]; rfl
  have oddM : (M:ℤ)=2*((2:ℤ)^i-1)+1 := by rw [mcast,pow_succ]; ring
  obtain ⟨v,eq⟩ := odd_lift _ _ oddM t
  have pat : (twoRunNumber a (j+1) : ℤ)+1 =
      2^a*(2*(((2:ℤ)^a-1)*2^j)+1) := by
    simp only [twoRunNumber,pow_add]
    push_cast [Nat.cast_sub pA]
    ring
  change twoRunNumber a (j+1)=M^(2*t+1) at power
  rw [power,Nat.cast_pow,eq,mcast] at pat
  have same : a=i+1 := order_unique a (i+1) (((2:ℤ)^a-1)*2^j) v (by simpa using pat.symm)
  subst a
  have mp : 0<M := by
    have h2 := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ i+1 by omega)
    dsimp [M]; norm_num at h2; omega
  have prod : M*(2^(i+1+(j+1))+1)=M*(M^t)^2 := by
    change M*(2^(i+1+(j+1))+1)=M^(2*t+1) at power
    rw [power,pow_succ, Nat.mul_comm 2 t,pow_mul, Nat.mul_comm]
  have sq := (Nat.eq_of_mul_eq_mul_left mp prod).symm
  have s := square_above_power (by omega) sq
  rw [s] at sq
  have nz : t≠0 := by rintro rfl; simp at s
  have dvd : M∣3 := s ▸ (dvd_pow_self M nz)
  have nM : M≠1 := by rintro h; simp [h] at s
  have three : M=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dvd |>.resolve_left nM
  change M*(2^(i+1+(j+1))+1)=27
  rw [← sq,three]; decide

private lemma suffix_ones (k m : ℕ) :
    Nat.digits 2 (2^k*(m+1)-1)=List.replicate k 1 ++ Nat.digits 2 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 0<2^k*(m+1) := by positivity
    rw [pow_succ',Nat.mul_assoc,show 2*(2^k*(m+1))-1=1+2*(2^k*(m+1)-1) by omega,
      Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide)),ih,List.replicate_succ,List.cons_append]

private lemma triple_read (a b c : ℕ) :
    twoBlocks a b c=2^c*(2^b*(2^a-1)+1)-1 := by
  have pa : 1≤(2:ℕ)^a := Nat.one_le_pow _ _ (by decide)
  have pp : 1≤2^c*(2^b*(2^a-1)+1) := by
    change 0<2^c*(2^b*(2^a-1)+1); positivity
  have e : value (triple a b c)=((2^c*(2^b*(2^a-1)+1)-1 : ℕ) : ℤ) := by
    simp only [triple,value]
    push_cast [Nat.cast_sub pp,Nat.cast_sub pa]
    ring
  unfold twoBlocks; rw [e,Int.toNat_natCast]

private def leadOnes : List ℕ → ℕ
  | 1::xs => 1+leadOnes xs
  | _ => 0

private lemma lead (a : ℕ) (w : List ℕ) :
    leadOnes (List.replicate a 1 ++ 0::w)=a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [List.replicate_succ,leadOnes,ih,Nat.add_comm]

private lemma pal_sym {k : ℕ} (w : HasTwoBlocks k) (pal : IsBinPal k) : TwoRun k := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := w
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  have pa : 0<2^a-1 := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ a by omega)
    norm_num at this; omega
  unfold IsBinPal at pal
  rw [triple_read,suffix_ones,Nat.digits_base_pow_mul (by decide) pa] at pal
  have digits : Nat.digits 2 (2^a-1)=List.replicate a 1 := by simpa using suffix_ones a 0
  rw [digits] at pal
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc] at pal
  have eq := congrArg leadOnes pal
  simp only [List.replicate_succ (n:=j),List.cons_append,lead] at eq
  have ac : c=a := eq
  subst c
  exact ⟨a,j+1,ha,hb,read_pattern a (j+1)⟩

private theorem scaled (d m : ℕ) : B (2 ^ d * m) = X ^ d * B m := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', mul_assoc, bEven, ih, pow_succ', mul_assoc]

private theorem nextMersenne (d : ℕ) :
    B (2 ^ (d + 1) - 1) = B (2 ^ d - 1) + X ^ d := by
  have hp : 0 < 2 ^ d := by positivity
  rw [pow_succ', show 2 * 2 ^ d - 1 = 2 * (2 ^ d - 1) + 1 by omega,
    bOdd, Nat.sub_add_cancel hp]
  have := scaled d 1
  simpa [show B 1 = 1 by rw [B]] using congrArg (B (2 ^ d - 1) + ·) this

private theorem mersenneStep (d : ℕ) :
    B (2 ^ (d + 1) - 1) = X * B (2 ^ d - 1) + 1 := by
  induction d with
  | zero => norm_num [B]
  | succ d ih =>
    calc
      _ = B (2 ^ (d+1) - 1) + X^(d+1) := nextMersenne (d+1)
      _ = (X * B (2^d-1) + 1) + X^d * X := by rw [ih, pow_succ X d]
      _ = X * (B (2^d-1) + X^d) + 1 := by ring
      _ = _ := by rw [nextMersenne d]

private theorem scaledSucc (d m : ℕ) :
    B (2 ^ d * m + 1) = B (2 ^ d - 1) * B m + B (m + 1) := by
  induction d with
  | zero => simp [B]
  | succ d ih =>
    rw [pow_succ', mul_assoc, bOdd, scaled, ih, ← pow_succ', nextMersenne]
    ring

private theorem mersenneSquare (d : ℕ) :
    B ((2 ^ (d + 1) - 1) ^ 2) = B (2 ^ (d + 1) - 1) ^ 2 := by
  let p := 2 ^ d
  have hp : 0 < p := by dsimp [p]; positivity
  have hpow : 2 ^ (d+1) = 2*p := pow_succ' 2 d
  have hsub : 2*p-1 = 2*(p-1)+1 := by omega
  have heq : (2 ^ (d+1)-1)^2 = 2 ^ (d+1) * (2*(p-1)) + 1 := by
    rw [hpow, hsub, show 2*p = 2*(p-1)+2 by omega]
    ring
  rw [heq, scaledSucc, bEven, ← hsub, ← hpow]
  have h := mersenneStep d
  change B (2 ^ (d+1)-1) = X * B (p-1) + 1 at h
  rw [h]
  ring

private theorem digitsMersenne (n : ℕ) :
    Nat.digits 2 (2 ^ n - 1) = List.replicate n 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < 2^n := by positivity
    rw [pow_succ', show 2*2^n-1 = 1+2*(2^n-1) by omega,
      Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide)),
      ih, List.replicate_succ]

private theorem powerLoss (a j : ℕ) :
    (a+1)^(j+1) ≤ a^(j+1) + (j+1)*(a+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      (a+1)^(j+1+1) = (a+1)^(j+1)*(a+1) := pow_succ _ _
      _ ≤ (a^(j+1)+(j+1)*(a+1)^j)*(a+1) := Nat.mul_le_mul_right _ ih
      _ = a^(j+1+1) + (j+1)*(a+1)^(j+1) + a^(j+1) := by ring
      _ ≤ a^(j+1+1) + (j+1)*(a+1)^(j+1) + (a+1)^(j+1) := by
        gcongr
        omega
      _ = _ := by ring

private theorem oddResidue (v t : ℕ) :
    ∃ q : ℕ, (v+1)^(2*t+1) = v+1 + (v+2)*q := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨q*(v+1)^2 + v*(v+1), ?_⟩
    rw [show 2*(t+1)+1 = (2*t+1)+2 by omega, pow_add, hq]
    ring

/-- An odd Mersenne power ending in n ones cannot also begin in n ones
when the exponent is at least two and at most half of 2^n. -/
private theorem palindromeBound (n j : ℕ) (hn : 2 ≤ n) (hj : 0 < j)
    (ho : Odd (j+1)) (hp : IsBinPal ((2^n-1)^(j+1))) :
    2^n < 2*(j+1) := by
  by_contra! hsmall
  let a := 2^n-1
  have hb : 2 ≤ 2^n := le_trans (by decide : 2 ≤ 2^2)
    (Nat.pow_le_pow_right (by decide) hn)
  have ha : a+1 = 2^n := by dsimp [a]; omega
  have ha' : 0 < a := by dsimp [a]; omega
  have hbase : a < 2^n := by omega
  obtain ⟨t, ht⟩ := ho
  obtain ⟨q, hq⟩ := oddResidue (a-1) t
  rw [show a-1+1 = a by omega, show a-1+2 = 2^n by omega,
    show 2*t+1 = j+1 by omega] at hq
  have dlen : (Nat.digits 2 a).length = n := by simp only [a, digitsMersenne, List.length_replicate]
  have digitSplit : (Nat.digits 2 a) ++ Nat.digits 2 q = Nat.digits 2 (a^(j+1)) := by
    rw [Nat.digits_append_digits (by decide), dlen, ← hq]
  have hlow : 2^(n*(j+1)) ≤ 2*a^(j+1) := by
    have h₁ := powerLoss a j
    rw [ha] at h₁
    have h₂ := Nat.mul_le_mul_right ((2^n)^j) hsmall
    rw [pow_succ] at h₁
    rw [pow_mul, pow_succ]
    nlinarith only [h₁,h₂]
  have fullLength : n*(j+1) ≤ (Nat.digits 2 (a^(j+1))).length := by
    by_contra! hlen
    have h₁ := Nat.lt_base_pow_length_digits (m := a^(j+1)) (by decide : 1 < 2)
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hlen)
    rw [pow_succ] at h₂
    omega
  rw [← digitSplit, List.length_append, dlen, Nat.mul_add, Nat.mul_one] at fullLength
  have tailLength : n*j ≤ (Nat.digits 2 q).length := by omega
  change Nat.digits 2 (a^(j+1)) = (Nat.digits 2 (a^(j+1))).reverse at hp
  rw [← digitSplit, List.reverse_append] at hp
  have hd : (Nat.digits 2 a).reverse = Nat.digits 2 a := by
    simp only [a, digitsMersenne, List.reverse_replicate]
  rw [hd, digitSplit] at hp
  have highBlock := congrArg (Nat.ofDigits 2) hp
  rw [Nat.ofDigits_digits, Nat.ofDigits_append, List.length_reverse,
    Nat.ofDigits_digits] at highBlock
  have floor : (2^n)^j * a ≤ a^(j+1) := by
    rw [← pow_mul]
    have bound := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0 < 2) tailLength)
    omega
  have strict := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hbase (by omega : j ≠ 0)) ha'
  rw [pow_succ] at floor
  omega


private theorem s27 : B (27^2) = B 27 ^ 2 := by
  change B 729 = B 27 ^ 2
  simp only [show B 729 = B 364 + B 365 from bOdd 364,
    show B 365 = B 182 + B 183 from bOdd 182,
    show B 364 = X * B 182 from bEven 182,
    show B 183 = B 91 + B 92 from bOdd 91,
    show B 182 = X * B 91 from bEven 91,
    show B 92 = X * B 46 from bEven 46,
    show B 91 = B 45 + B 46 from bOdd 45,
    show B 46 = X * B 23 from bEven 23,
    show B 45 = B 22 + B 23 from bOdd 22,
    show B 27 = B 13 + B 14 from bOdd 13,
    show B 23 = B 11 + B 12 from bOdd 11,
    show B 22 = X * B 11 from bEven 11,
    show B 14 = X * B 7 from bEven 7,
    show B 13 = B 6 + B 7 from bOdd 6,
    show B 12 = X * B 6 from bEven 6,
    show B 11 = B 5 + B 6 from bOdd 5,
    show B 7 = B 3 + B 4 from bOdd 3,
    show B 6 = X * B 3 from bEven 3,
    show B 5 = B 2 + B 3 from bOdd 2,
    show B 4 = X * B 2 from bEven 2,
    show B 3 = B 1 + B 2 from bOdd 1,
    show B 2 = X * B 1 from bEven 1,
    show B 1 = 1 by rw [B]]
  ring

private lemma evalOneRuns (w : Runs) (k : ℕ) (hk : value w = (k : ℤ)) :
    (B k).eval 1 = (row w).1 := by
  obtain ⟨n,hn,hl,_⟩ := realize w
  have h : n=k := by exact_mod_cast hn.trans hk
  simpa only [h] using hl

private lemma scalar7807 : (B 7807).eval 1 = 67 := by
  exact evalOneRuns [(true,7), (false,2), (true,4)] 7807 (by decide)

private lemma scalar60949249 : (B 60949249).eval 1 = 4489 := by
  exact evalOneRuns [(true,1), (false,7), (true,2), (false,7), (true,1), (false,3), (true,1), (false,1), (true,3)] 60949249 (by decide)

/-- At 1 the only square identities for a positive two-run word occur at 27 and 7807. -/
theorem two_run_scalar_iff {a b c k : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hk : k=2^c*(2^b*(2^a-1)+1)-1) :
    (B (k^2)).eval 1 = ((B k).eval 1)^2 ↔ k=27 ∨ k=7807 := by
  have h : k=twoBlocks a b c := hk.trans (triple_read a b c).symm
  constructor
  · rw [h]; exact two_block_scalar a b c ha hb hc
  · rintro (rfl|rfl)
    · rw [s27,eval_pow]
    · change (B 60949249).eval 1 = ((B 7807).eval 1)^2
      rw [scalar60949249,scalar7807]; norm_num

/-- Among all positive two-run words, exactly 11011 in binary belongs to A391251. -/
theorem two_run_square_iff {a b c k : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hk : k=2^c*(2^b*(2^a-1)+1)-1) : InSeq k ↔ k=27 := by
  constructor
  · exact stern_two_blocks ⟨a,b,c,ha,hb,hc,hk.trans (triple_read a b c).symm⟩
  · rintro rfl; exact ⟨by decide,27^2,s27⟩

/-- Odd square indices after the complete two-run classification. -/
def H1 : Prop := ∀ k : ℕ, Odd k → (¬ ∃ a b c : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ k=2^c*(2^b*(2^a-1)+1)-1) → B (k^2)=B k^2 →
    k=27 ∨ ∃ d : ℕ, k=2^(d+1)-1

/-- Palindromic powers outside the resolved two-run cases and the leading-digit bound. -/
def H2 : Prop := ∀ n e : ℕ, 2 ≤ n → 2 ≤ e → 2^n<2*(2*e-1) →
    IsBinPal ((2^n-1)^(2*e-1)) → (¬ ∃ a b c : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ (2^n-1)^(2*e-1)=2^c*(2^b*(2^a-1)+1)-1) →
    (2^n-1)^(2*e-1)=27 ∨ ∃ d : ℕ, (2^n-1)^(2*e-1)=2^(d+1)-1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391251.main := by
  intro squares powers
  have mOdd (d : ℕ) : Odd (2^(d+1)-1) := by
    refine ⟨2^d-1, ?_⟩
    have hp : 0 < 2^d := by positivity
    rw [pow_succ']
    omega
  have mPal (d : ℕ) : IsBinPal (2^(d+1)-1) := by
    unfold IsBinPal
    rw [digitsMersenne, List.reverse_replicate]
  have p27 : IsBinPal 27 := by unfold IsBinPal; decide
  ext k
  change (InSeq k ∧ Odd k) ↔ IsBinPal k ∧ ∃ n e : ℕ, 1 ≤ n ∧ 1 ≤ e ∧
    k = (2 ^ n - 1) ^ (2 * e - 1)
  constructor
  · rintro ⟨⟨_, m, hm⟩, ho⟩
    have hv := congrArg (Polynomial.eval (2 : ℤ)) hm
    rw [evalTwo, eval_pow, evalTwo] at hv
    have idx : m = k ^ 2 := by exact_mod_cast hv
    subst m
    have cls : k=27 ∨ ∃ d : ℕ, k=2^(d+1)-1 := by
      by_cases blocks : HasTwoBlocks k
      · exact Or.inl (stern_two_blocks blocks ⟨by obtain ⟨t,ht⟩ := ho; omega,k^2,hm⟩)
      · exact squares k ho (by simpa only [HasTwoBlocks,triple_read] using blocks) hm
    rcases cls with rfl | ⟨d, rfl⟩
    · exact ⟨p27, 2, 2, by decide, by decide, by decide⟩
    · exact ⟨mPal d, d+1, 1, by omega, by decide, by simp⟩
  · rintro ⟨hp, n, e, hn, he, rfl⟩
    have known : (2^n-1)^(2*e-1) = 27 ∨ ∃ d : ℕ,
        (2^n-1)^(2*e-1) = 2^(d+1)-1 := by
      by_cases h : n = 1
      · subst n; exact Or.inr ⟨0, by norm_num⟩
      by_cases j : e = 1
      · subst e; exact Or.inr ⟨n-1, by simp [Nat.sub_add_cancel hn]⟩
      have heq : 2*e-1 = (2*e-2)+1 := by omega
      have hb := palindromeBound n (2*e-2) (by omega) (by omega)
        (show Odd (2*e-2+1) from ⟨e-1, by omega⟩) (heq ▸ hp)
      by_cases blocks : HasTwoBlocks ((2^n-1)^(2*e-1))
      · exact Or.inl (power_two_run (pal_sym blocks hp) hn
          (show (2^n-1)^(2*e-1)=(2^n-1)^(2*(e-1)+1) by congr 1; omega))
      · exact powers n e (by omega) (by omega) (by omega) hp (by simpa only [HasTwoBlocks,triple_read] using blocks)
    rcases known with hs | ⟨d, hs⟩
    · rw [hs]; exact ⟨⟨by decide, 27^2, s27⟩, by decide⟩
    · rw [hs]
      have hp' : 0 < 2^d := by positivity
      exact ⟨⟨by rw [pow_succ']; omega, _, mersenneSquare d⟩, mOdd d⟩

end OMA.R_oeis_a391251_R2
