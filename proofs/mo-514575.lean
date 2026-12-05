import OMAStatements.S_mo_514575
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! A finite sign-variation argument for the Hilbert series in MO 514575. -/

namespace HilbertBell
open Nat

theorem pascal (n d : ℕ) : (n+1).choose (d+1) = n.choose d + n.choose (d+1) :=
  Nat.choose_succ_succ n d

theorem pascal₂ (n d : ℕ) : (n+1).choose (d+2) = n.choose (d+1) + n.choose (d+2) :=
  Nat.choose_succ_succ n (d+1)

/-- Descending upper entries of a greedy binomial expansion. -/
inductive Code : ℕ → List ℕ → Prop
  | nil (d) : Code d []
  | cons {d n xs} (lo : d+1 ≤ n) (hi : ∀ t ∈ xs, t < n)
      (tail : Code d xs) : Code (d+1) (n :: xs)

def eval : ℕ → List ℕ → ℕ
  | d+1, n :: xs => n.choose (d+1) + eval d xs
  | _, _ => 0

@[simp] theorem eval_nil (d : ℕ) : eval d [] = 0 := by cases d <;> rfl

theorem Code.length_le {d xs} (c : Code d xs) : xs.length ≤ d := by
  induction c with
  | nil => simp
  | cons _ _ _ ih => simpa using ih

theorem Code.eval_lt {d xs} (c : Code d xs) {n : ℕ} (hd : d ≤ n)
    (hb : ∀ t ∈ xs, t < n) : eval d xs < n.choose d := by
  induction c generalizing n with
  | nil d => simpa using Nat.choose_pos hd
  | @cons d t xs dt ht ct ih =>
    have tn := hb t (List.mem_cons_self)
    have hh := ih (n := t) (by omega) ht
    have hc := Nat.choose_le_choose (d+1) (show t+1 ≤ n by omega)
    rw [pascal] at hc
    simp only [eval]
    omega

theorem Code.eval_bump_le {d xs} (c : Code d xs) {n : ℕ}
    (hb : ∀ t ∈ xs, t < n) : eval (d+1) xs ≤ n.choose (d+1) := by
  induction c generalizing n with
  | nil d => simp
  | @cons d t xs dt ht ct ih =>
    have tn := hb t (List.mem_cons_self)
    have hh := ih (n := t) ht
    have hc := Nat.choose_le_choose (d+2) (show t+1 ≤ n by omega)
    rw [pascal₂] at hc
    change t.choose (d+2) + eval (d+1) xs ≤ n.choose (d+2)
    omega

theorem Code.map_succ {d xs} (c : Code d xs) : Code d (xs.map (·+1)) := by
  induction c with
  | nil d => exact .nil d
  | @cons d n xs hn hh ct ih =>
    refine .cons (show d+1 ≤ n+1 by omega) (fun a h => ?_) ih
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    have := hh b hb
    change b+1 < n+1
    omega

def top (d h : ℕ) : ℕ := Nat.findGreatest (fun n => n.choose d ≤ h) (h+d)

def grow : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, h => if h = 0 then 0 else
    (top (d+1) h + 1).choose (d+2) + grow d (h - (top (d+1) h).choose (d+1))

@[simp] theorem grow_zero (d : ℕ) : grow d 0 = 0 := by cases d <;> simp [grow]

theorem choose_succ_lower (d n : ℕ) (h : d+1 ≤ n) : n+1-(d+1) ≤ n.choose (d+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h' : d+1 ≤ n
    · rw [pascal]
      have := ih h'
      have := Nat.choose_pos (n := n) (k := d) (by omega)
      omega
    · have : d+1 = n+1 := by omega
      rw [this, Nat.choose_self]
      omega

theorem top_spec (d h : ℕ) (hh : 0 < h) :
    d+1 ≤ top (d+1) h ∧ (top (d+1) h).choose (d+1) ≤ h ∧
    h < (top (d+1) h+1).choose (d+1) := by
  have hfit : d+1 ≤ h+(d+1) := by omega
  have hgood : (d+1).choose (d+1) ≤ h := by simpa
  have hlo := Nat.le_findGreatest (P := fun n => n.choose (d+1) ≤ h) hfit hgood
  have hvalid := Nat.findGreatest_spec (P := fun n => n.choose (d+1) ≤ h) hfit hgood
  have hbound := Nat.findGreatest_le (P := fun n => n.choose (d+1) ≤ h) (h+(d+1))
  change d+1 ≤ top (d+1) h at hlo
  change (top (d+1) h).choose (d+1) ≤ h at hvalid
  change top (d+1) h ≤ h+(d+1) at hbound
  have hstrict : top (d+1) h < h+(d+1) := by
    by_contra! hc
    have hEq : top (d+1) h = h+(d+1) := by omega
    have hl := choose_succ_lower d (h+(d+1)) (by omega)
    rw [hEq] at hvalid
    omega
  refine ⟨hlo, hvalid, ?_⟩
  exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun n => n.choose (d+1) ≤ h)
    (by change top (d+1) h < top (d+1) h + 1; omega) (by omega))

theorem top_eq_of_bounds {d h n : ℕ} (hd : d+1 ≤ n)
    (hlo : n.choose (d+1) ≤ h) (hhi : h < (n+1).choose (d+1)) : top (d+1) h = n := by
  have hh : 0 < h := (Nat.choose_pos hd).trans_le hlo
  obtain ⟨_, ha, hb⟩ := top_spec d h hh
  by_contra! hc
  rcases lt_or_gt_of_ne hc with ht | ht
  · have := Nat.choose_le_choose (d+1) (show top (d+1) h+1 ≤ n by omega)
    omega
  · have := Nat.choose_le_choose (d+1) (show n+1 ≤ top (d+1) h by omega)
    omega

theorem code_exists {d h : ℕ} (hd : 0 < d) : ∃ xs, Code d xs ∧ eval d xs = h := by
  induction d generalizing h with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · exact ⟨[], .nil _, eval_nil _⟩
    obtain ⟨hlo, hval, hmax⟩ := top_spec d h hh
    let n := top (d+1) h
    let rem := h - n.choose (d+1)
    have hrem : rem < n.choose d := by
      rw [pascal] at hmax
      change n.choose (d+1) ≤ h at hval
      change h < n.choose d + n.choose (d+1) at hmax
      dsimp only [rem]
      omega
    have hx : ∃ xs, Code d xs ∧ eval d xs = rem := by
      by_cases hz : d = 0
      · subst d
        have he : rem = 0 := by simpa using hrem
        exact ⟨[], .nil 0, by simp [he]⟩
      · exact ih (by omega)
    obtain ⟨xs, cx, ex⟩ := hx
    have htail : ∀ t ∈ xs, t < n := by
      cases cx with
      | nil => simp
      | @cons e t ts e_le_t ht ct =>
        intro u hu
        have tn : t < n := by
          by_contra! hw
          have hk := Nat.choose_le_choose (e+1) hw
          change t.choose (e+1) + eval e ts = rem at ex
          omega
        rcases List.mem_cons.mp hu with rfl | hu
        · exact tn
        · exact (ht u hu).trans tn
    refine ⟨n :: xs, .cons hlo htail cx, ?_⟩
    simp only [eval, ex]
    change n.choose (d+1) ≤ h at hval
    dsimp only [rem]
    omega

theorem Code.grow_eq {d xs} (c : Code d xs) : grow d (eval d xs) = eval d xs + eval (d+1) xs := by
  induction c with
  | nil d => simp
  | @cons d n xs dn ht ct ih =>
    have hh := ct.eval_lt (n := n) (by omega) ht
    have hg := Nat.choose_pos dn
    have hs := pascal n d
    have hs' := pascal₂ n d
    have nex : top (d+1) (n.choose (d+1) + eval d xs) = n :=
      top_eq_of_bounds dn (by omega) (by omega)
    simp only [eval]
    rw [grow, if_neg (by omega), nex, Nat.add_sub_cancel_left, ih]
    change (n+1).choose (d+2) + (eval d xs + eval (d+1) xs) =
      n.choose (d+1) + eval d xs + (n.choose (d+2) + eval (d+1) xs)
    omega

theorem Code.grow_eval_map {d xs} (c : Code d xs) :
    grow d (eval d xs) = eval (d+1) (xs.map (·+1)) := by
  induction c with
  | nil d => simp
  | @cons d n xs dn ht ct ih =>
    have hh := ct.eval_lt (n := n) (by omega) ht
    have hg := Nat.choose_pos dn
    have hs := pascal n d
    have nex : top (d+1) (n.choose (d+1) + eval d xs) = n :=
      top_eq_of_bounds dn (by omega) (by omega)
    simp only [eval, List.map_cons]
    rw [grow, if_neg (by omega), nex, Nat.add_sub_cancel_left, ih]

theorem eval_bump_mono {d xs ys} (cx : Code d xs) (cy : Code d ys)
    (h : eval d xs ≤ eval d ys) : eval (d+1) xs ≤ eval (d+1) ys := by
  induction cx generalizing ys with
  | nil d => simp
  | @cons d t xs dt ht ct ih =>
    cases cy with
    | nil =>
      have hp := Nat.choose_pos dt
      simp only [eval] at h
      omega
    | @cons _ u ys du hu cu =>
      have hx := ct.eval_lt (n := t) (by omega) ht
      have hy := cu.eval_lt (n := u) (by omega) hu
      have hw := ct.eval_bump_le ht
      have htu : t ≤ u := by
        by_contra! htu
        have hmono := Nat.choose_le_choose (d+1) (show u+1 ≤ t by omega)
        rw [pascal] at hmono
        simp only [eval] at h
        omega
      rcases lt_or_eq_of_le htu with hlt | rfl
      · have hmono := Nat.choose_le_choose (d+2) (show t+1 ≤ u by omega)
        rw [pascal₂] at hmono
        change t.choose (d+2) + eval (d+1) xs ≤ u.choose (d+2) + eval (d+1) ys
        omega
      · simp only [eval] at h ⊢
        exact Nat.add_le_add_left (ih cu (by omega)) _

theorem grow_add_monotone {d x y : ℕ} (hd : 0 < d) (hxy : x ≤ y) :
    grow d x + y ≤ grow d y + x := by
  obtain ⟨xs, cx, rfl⟩ := code_exists (h := x) hd
  obtain ⟨ys, cy, rfl⟩ := code_exists (h := y) hd
  rw [cx.grow_eq, cy.grow_eq]
  have := eval_bump_mono cx cy hxy
  omega

theorem self_le_grow {d x : ℕ} (hd : 0 < d) : x ≤ grow d x := by
  obtain ⟨xs, cx, rfl⟩ := code_exists (h := x) hd
  rw [cx.grow_eq]
  omega

theorem grow_mono {d : ℕ} (hd : 0 < d) : Monotone (grow d) := by
  intro a b ab
  have := grow_add_monotone hd ab
  omega

theorem grow_strictMono {d : ℕ} (hd : 0 < d) : StrictMono (grow d) := by
  intro a b ab
  have := grow_add_monotone hd (Nat.le_of_lt ab)
  omega

end HilbertBell

namespace HilbertBell

open Nat Finset

def trunc (s d : ℕ) (xs : List ℕ) : List ℕ := (xs.take d).map (·-s)

def partialEval (s : ℕ) : ℕ → List ℕ → ℕ
  | d+1, n::xs => (n-s).choose (d+1) + partialEval s d xs
  | _, _ => 0

def edge (d : ℕ) (xs : List ℕ) : ℕ := if d < xs.length then 1 else 0

def grid (s d : ℕ) (xs : List ℕ) : ℕ := partialEval s d xs + edge d xs

def extra (s : ℕ) : ℕ → List ℕ → ℕ
  | 0,n::_ => n-s
  | d+1,_::xs => extra s d xs
  | _,_ => 0

@[simp] theorem partialEval_nil (s d : ℕ) : partialEval s d [] = 0 := by cases d <;> rfl
@[simp] theorem extra_nil (s d : ℕ) : extra s d [] = 0 := by cases d <;> rfl
@[simp] theorem edge_nil (d : ℕ) : edge d [] = 0 := by simp [edge]
@[simp] theorem grid_nil (s d : ℕ) : grid s d [] = 0 := by simp [grid]

theorem Code.trunc_code {d s xs} (c : Code (d+s) xs) : Code d (trunc s d xs) := by
  induction d generalizing xs with
  | zero => exact .nil _
  | succ d ih =>
    rw [Nat.succ_add] at c
    cases c with
    | nil => exact .nil _
    | @cons _ n xs dlo bound ct =>
      simp only [trunc, List.take_succ_cons, List.map_cons]
      refine .cons (by omega) (fun t ht => ?_) (ih ct)
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      have hu' := bound u (List.mem_of_mem_take hu)
      omega

theorem partialEval_eq (s d : ℕ) (xs : List ℕ) : partialEval s d xs = eval d (trunc s d xs) := by
  induction d generalizing xs with
  | zero => cases xs <;> rfl
  | succ d ih =>
    cases xs with
    | nil => simp [trunc]
    | cons n xs => simp [trunc, partialEval, eval, ih xs]

theorem edge_succ_cons (d n : ℕ) (xs : List ℕ) : edge (d+1) (n::xs) = edge d xs := by
  simp [edge]

theorem Code.split_partial {s d xs} (c : Code ((d+1)+s) xs) :
    partialEval s (d+1) xs = eval (d+1) ((trunc (s+1) d xs).map (·+1)) + extra s d xs := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [trunc]
    | cons n xs => simp [trunc, partialEval, extra]
  | succ d ih =>
    rw [Nat.succ_add] at c
    cases c with
    | nil => simp [trunc]
    | @cons _ n xs hn bound ct =>
      have he : n-(s+1)+1 = n-s := by omega
      have hi := ih ct
      simp only [trunc, extra, partialEval, eval, List.take_succ_cons, List.map_cons, he] at *
      omega

theorem Code.extra_pos {s d xs} (c : Code ((d+1)+s) xs) (h : edge d xs = 1) :
    0 < extra s d xs := by
  induction d generalizing xs with
  | zero =>
    rw [Nat.succ_add] at c
    cases c with
    | nil => simp at h
    | @cons _ n xs hn bn ct =>
      change 0 < n-s
      omega
  | succ d ih =>
    rw [Nat.succ_add] at c
    cases c with
    | nil => simp at h
    | @cons _ n xs hn bn ct =>
      rw [edge_succ_cons] at h
      exact ih ct h

/-- A growth inequality permits one step in the reverse direction on the grid. -/
theorem Code.grid_pred {s d xs x y} (c : Code ((d+1)+s) xs) (hd : 0 < d)
    (h : y ≤ grow d x) (hy : grid s (d+1) xs ≤ y) : grid (s+1) d xs ≤ x := by
  have eq : (d+1)+s=d+(s+1) := by omega
  have c' : Code (d+(s+1)) xs := eq ▸ c
  have ct := c'.trunc_code
  have hsplit := c.split_partial
  have hg : grow d (partialEval (s+1) d xs) ≤ grid s (d+1) xs := by
    rw [partialEval_eq, ct.grow_eval_map]
    unfold grid
    omega
  have hbase : partialEval (s+1) d xs ≤ x := by
    by_contra! hb
    have hh := grow_strictMono hd hb
    omega
  by_cases ha : d < xs.length
  · have he : edge d xs = 1 := by simp [edge, ha]
    have hp := c.extra_pos he
    have hstr : grow d (partialEval (s+1) d xs) < grid s (d+1) xs := by
      rw [partialEval_eq, ct.grow_eval_map]
      unfold grid
      omega
    unfold grid
    rw [he]
    by_contra! hb
    have hle := grow_mono hd (show x ≤ partialEval (s+1) d xs by omega)
    omega
  · simpa [grid, edge, ha] using hbase

theorem grid_base (d : ℕ) (xs : List ℕ) : grid d 0 xs ≤ 1 := by
  cases xs <;> simp [grid, edge, partialEval]

theorem Code.grid_sum {D xs} (c : Code D xs) :
    (∑ d ∈ range (D+1), grid (D-d) d xs) = eval D (xs.map (·+1)) := by
  induction c with
  | nil d => simp
  | @cons D n xs hn hbound ct ih =>
    rw [sum_range_succ']
    have hg (d : ℕ) (hd : d ∈ range (D+1)) :
        grid (D+1-(d+1)) (d+1) (n::xs) =
          (n-(D-d)).choose (d+1) + grid (D-d) d xs := by
      simp [grid, partialEval, edge_succ_cons, Nat.add_assoc]
    rw [sum_congr rfl hg, sum_add_distrib, ih]
    have hs (d : ℕ) (hd : d ∈ range (D+1)) :
        (n-(D-d)).choose (d+1) =
          ((d+1)+(n-(D+1))).choose (n-(D+1)) := by
      have hd' := Finset.mem_range.mp hd
      have he : n-(D-d) = ((d+1)+(n-(D+1))) := by omega
      rw [he, Nat.choose_symm_of_eq_add (by omega : (d+1)+(n-(D+1)) = n-(D+1)+(d+1))]
    rw [sum_congr rfl hs]
    have hb : grid (D+1-0) 0 (n::xs) = (0+(n-(D+1))).choose (n-(D+1)) := by
      simp [grid, edge, partialEval]
    rw [hb]
    have hsum := sum_range_succ' (fun t => (t+(n-(D+1))).choose (n-(D+1))) (D+1)
    have hh := Nat.sum_range_add_choose (D+1) (n-(D+1))
    rw [hsum] at hh
    rw [Nat.add_right_comm, hh]
    simp only [List.map_cons, eval]
    have hn' : D+1+(n-(D+1))+1 = n+1 := by omega
    rw [hn']
    exact congrArg (fun t => t + eval D (xs.map (·+1)))
      (Nat.choose_symm_of_eq_add (by omega : n+1 = n-(D+1)+1+(D+1)))

def OSequence (h : ℕ → ℕ) : Prop :=
  h 0 = 1 ∧ ∀ k : ℕ, 1 ≤ k → h (k+1) ≤ grow k (h k)

def cumul (f : ℕ → ℕ) (k : ℕ) : ℕ := ∑ j ∈ range (k+1), f j

theorem cumul_step (f : ℕ → ℕ) (k : ℕ) : cumul f (k+1) = cumul f k + f (k+1) := by
  simp only [cumul, sum_range_succ]

theorem cumul_oSequence {f : ℕ → ℕ} (hf : OSequence f) : OSequence (cumul f) := by
  refine ⟨by simpa [cumul] using hf.1, fun k hk => ?_⟩
  obtain ⟨xs, cx, hx⟩ := code_exists (h := f k) (by omega : 0 < k)
  have hbound (s : ℕ) (hs : s ≤ k) : grid s (k-s) xs ≤ f (k-s) := by
    induction s with
    | zero =>
      have hele := cx.length_le
      simp [grid, edge, (not_lt_of_ge hele), partialEval_eq, trunc,
        List.take_of_length_le hele, hx]
    | succ s ih =>
      have hsk : s ≤ k := by omega
      by_cases hz : k-(s+1)=0
      · rw [hz, hf.1]
        exact grid_base _ _
      · have hdeg : (k-(s+1)+1)+s=k := by omega
        have c' : Code ((k-(s+1)+1)+s) xs := by simpa only [hdeg] using cx
        have haux : k-(s+1)+1=k-s := by omega
        exact c'.grid_pred (by omega) (hf.2 _ (by omega)) (by simpa only [haux] using ih hsk)
  have hweight (d : ℕ) (hd : d ∈ range (k+1)) : grid (k-d) d xs ≤ f d := by
    have hd' := Finset.mem_range.mp hd
    have hs : k-(k-d)=d := by omega
    simpa only [hs] using hbound (k-d) (by omega)
  have hsum := Finset.sum_le_sum hweight
  rw [cx.grid_sum] at hsum
  change eval k (xs.map (·+1)) ≤ cumul f k at hsum
  have hmon := grow_add_monotone (by omega : 0 < k) hsum
  have hgg := cx.map_succ.grow_eq
  have hgf := cx.grow_eval_map
  rw [hx] at hgf
  rw [hgg, ← hgf] at hmon
  rw [cumul_step]
  have hs := hf.2 k hk
  omega

end HilbertBell

namespace HilbertBell
open Finset

def delta (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | n+1 => f (n+1) - f n

def eventualZero (f : ℕ → ℤ) : Prop := ∃ N, ∀ k ≥ N, f k = 0

def opp (x y : ℤ) : Prop := (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y)

def same (x y : ℤ) : Prop := (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)

inductive Trail (f : ℕ → ℤ) : ℕ → ℕ → Prop
  | zero (i) : Trail f i 0
  | step {i j r} (ij : i < j) (flip : opp (f i) (f j)) (rest : Trail f j r) :
      Trail f i (r+1)

theorem opp.left_ne {x y} (h : opp x y) : x ≠ 0 := by rcases h with h|h <;> omega

theorem opp.right_ne {x y} (h : opp x y) : y ≠ 0 := by rcases h with h|h <;> omega

theorem same.left_ne {x y} (h : same x y) : x ≠ 0 := by rcases h with h|h <;> omega

theorem same.right_ne {x y} (h : same x y) : y ≠ 0 := by rcases h with h|h <;> omega

theorem same_opp {a b c d : ℤ} (h : same a b) (o : opp b c) (k : same d c) : opp a d := by
  rcases h with h|h <;> rcases o with o|o <;> rcases k with k|k
  all_goals first | exact Or.inl ⟨h.1,k.1⟩ | exact Or.inr ⟨h.1,k.1⟩ | omega

theorem delta_pos_exists {f : ℕ → ℤ} {i j : ℕ} (ij : i ≤ j) (h : f i < f j) :
    ∃ k, i < k ∧ k ≤ j ∧ 0 < delta f k := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    omega
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; omega
    have ih' : i ≤ j := by omega
    by_cases hh : f j < f (j+1)
    · exact ⟨j+1, by omega, le_rfl, by simpa [delta] using hh⟩
    · obtain ⟨k, hik, hkj, hp⟩ := ih ih' (by omega)
      exact ⟨k, hik, by omega, hp⟩

theorem delta_neg_exists {f : ℕ → ℤ} {i j : ℕ} (ij : i ≤ j) (h : f j < f i) :
    ∃ k, i < k ∧ k ≤ j ∧ delta f k < 0 := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    omega
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; omega
    have ih' : i ≤ j := by omega
    by_cases hh : f (j+1) < f j
    · exact ⟨j+1, by omega, le_rfl, by simpa [delta] using hh⟩
    · obtain ⟨k, hik, hkj, hp⟩ := ih ih' (by omega)
      exact ⟨k, hik, by omega, hp⟩

theorem Trail.lift {f : ℕ → ℤ} {i n} (tr : Trail f i n) (hz : eventualZero f)
    {p : ℕ} (hp : p ≤ i) (hs : same (delta f p) (f i)) : Trail (delta f) p (n+1) := by
  induction tr generalizing p with
  | zero i =>
    obtain ⟨N, hN⟩ := hz
    let j := max N i
    have fj : f j = 0 := hN j (Nat.le_max_left _ _)
    have ij : i ≤ j := Nat.le_max_right _ _
    rcases hs with hh | hh
    · obtain ⟨k, hik, _, hk⟩ := delta_neg_exists ij (by omega : f j < f i)
      exact .step (by omega) (Or.inl ⟨hh.1,hk⟩) (.zero k)
    · obtain ⟨k, hik, _, hk⟩ := delta_pos_exists ij (by omega : f i < f j)
      exact .step (by omega) (Or.inr ⟨hh.1,hk⟩) (.zero k)
  | @step i j n ij flip tr ih =>
    suffices ∃ k, i < k ∧ k ≤ j ∧ same (delta f k) (f j) by
      obtain ⟨k, hik, hkj, hflip⟩ := this
      exact .step (by omega) (same_opp hs flip hflip) (ih hkj hflip)
    rcases flip with hh | hh
    · obtain ⟨k, hi, hj, hk⟩ := delta_neg_exists ij.le (by omega : f j < f i)
      exact ⟨k, hi, hj, Or.inr ⟨hk,hh.2⟩⟩
    · obtain ⟨k, hi, hj, hk⟩ := delta_pos_exists ij.le (by omega : f i < f j)
      exact ⟨k, hi, hj, Or.inl ⟨hk,hh.2⟩⟩

theorem Trail.shorten {f : ℕ → ℤ} {n i} (tr : Trail f i n) :
    ∀ m ≤ n, Trail f i m := by
  induction tr with
  | zero i =>
    intro m hm
    have : m=0 := by omega
    subst m
    exact .zero _
  | @step i j n ij flip tr ih =>
    intro m hm
    cases m with
    | zero => exact .zero _
    | succ m => exact .step ij flip (ih _ (by omega))

theorem Trail.replace_zero {f : ℕ → ℤ} {n} (tr : Trail f 0 n) (h0 : 0 < f 0)
    {p : ℕ} (hp : 0 < f p) (hn : ∀ j ≤ p, 0 ≤ f j) : Trail f p n := by
  cases tr with
  | zero => exact .zero _
  | @step _ j r _ flip tr =>
    have hj : f j < 0 := by rcases flip with hh | hh <;> omega
    have hlt : p < j := by
      by_contra! h
      have := hn j h
      omega
    exact .step hlt (Or.inl ⟨hp,hj⟩) tr

theorem Trail.card_bound {f : ℕ → ℤ} {n i} (tr : Trail f i n)
    (S : Finset ℕ) (hs : ∀ j, f j ≠ 0 → j ∈ S) :
    n ≤ (S.filter fun j => i < j).card := by
  induction tr with
  | zero i => omega
  | @step i j r i_lt_j flip tr ih =>
    have hj : j ∈ S := hs _ flip.right_ne
    have hsubset : (S.filter fun t => j < t) ⊂ (S.filter fun t => i < t) := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro k hk
        rw [mem_filter] at hk ⊢
        exact ⟨hk.1, by omega⟩
      · intro h
        have hj' : j ∈ S.filter fun t => i < t := mem_filter.mpr ⟨hj,i_lt_j⟩
        rw [← h, mem_filter] at hj'
        exact (Nat.lt_irrefl _ hj'.2)
    have hc := card_lt_card hsubset
    omega

theorem delta_no_rebound {f : ℕ → ℤ} {r : ℕ} (h0 : 0 < f 0) (hz : eventualZero f)
    (lo : Trail f 0 r) (hi : ¬Trail (delta f) 0 (r+2))
    {i j : ℕ} (ij : i < j) (hj : ∀ k ≤ j, 0 ≤ f k)
    (hneg : delta f i < 0) (hpos : 0 < delta f j) : False := by
  have i0 : 0 < i := by
    cases i with
    | zero => simp [delta] at hneg; omega
    | succ i => omega
  have fj : 0 < f j := by
    cases j with
    | zero => omega
    | succ j =>
      have hh := hj j (by omega)
      simp only [delta] at hpos
      omega
  have aux := (lo.replace_zero h0 fj hj).lift hz le_rfl (Or.inl ⟨hpos,fj⟩)
  have tr : Trail (delta f) 0 (r+3) :=
    .step i0 (Or.inl ⟨h0,hneg⟩) (.step ij (Or.inr ⟨hneg,hpos⟩) aux)
  exact hi (tr.shorten _ (by omega))

theorem no_gap {f : ℕ → ℤ} {r : ℕ} (h0 : 0 < f 0) (hz : eventualZero f)
    (lo : Trail f 0 r) (hi : ¬Trail (delta f) 0 (r+2))
    {j : ℕ} (hj : ∀ k ≤ j, 0 ≤ f k) (hf : 0 < f j) :
    ∀ k ≤ j, 0 < f k := by
  intro k hk
  by_contra! h
  have hk0 : f k = 0 := le_antisymm h (hj k hk)
  obtain ⟨u, _, huk, hu⟩ := delta_neg_exists (Nat.zero_le k) (by omega : f k < f 0)
  obtain ⟨v, hkv, hvj, hv⟩ := delta_pos_exists hk (by omega : f k < f j)
  exact delta_no_rebound h0 hz lo hi (by omega)
    (fun t ht => hj t (by omega)) hu hv

end HilbertBell

namespace HilbertBell
open Finset

noncomputable def positivePrefix (f : ℕ → ℤ) (k : ℕ) : ℕ := by
  classical
  exact if (∀ i ≤ k, 0 < f i) then (f k).toNat else 0

theorem prefix_agrees {f : ℕ → ℤ} {k : ℕ}
    (gap : ∀ j, (∀ i ≤ j, 0 ≤ f i) → 0 < f j → ∀ i ≤ j, 0 < f i)
    (h : ∀ i ≤ k, 0 ≤ f i) : positivePrefix f k = (f k).toNat := by
  by_cases hp : 0 < f k
  · unfold positivePrefix
    rw [if_pos (gap k h hp)]
  · have e : f k = 0 := by have := h k le_rfl; omega
    simp [positivePrefix, e]

theorem cumul_eq_of_delta {f : ℕ → ℤ} {k : ℕ}
    (hf : ∀ i ≤ k, 0 ≤ f i) (hg : ∀ i ≤ k, 0 ≤ delta f i)
    (ha : ∀ i ≤ k, positivePrefix (delta f) i = (delta f i).toNat) :
    cumul (positivePrefix (delta f)) k = (f k).toNat := by
  induction k with
  | zero => simpa [cumul, delta] using ha 0 le_rfl
  | succ k ih =>
    have hk : ∀ i ≤ k, i ≤ k+1 := fun i hi => by omega
    have hprev := ih (fun i hi => hf i (hk i hi)) (fun i hi => hg i (hk i hi))
      (fun i hi => ha i (hk i hi))
    rw [cumul_step, hprev, ha _ le_rfl]
    rw [← Int.toNat_add (hf k (by omega)) (hg (k+1) le_rfl)]
    simp [delta]

theorem prefix_oSequence {f : ℕ → ℤ} {r : ℕ} (h0 : f 0 = 1) (hz : eventualZero f)
    (lo : Trail f 0 r) (hi : ¬Trail (delta f) 0 (r+2))
    (gapDelta : ∀ j, (∀ i ≤ j, 0 ≤ delta f i) → 0 < delta f j → ∀ i ≤ j, 0 < delta f i)
    (hΔ : OSequence (positivePrefix (delta f))) :
    OSequence (positivePrefix f) := by
  have fpos : 0 < f 0 := by omega
  have hc := cumul_oSequence hΔ
  refine ⟨by simp [positivePrefix, h0], fun k hk => ?_⟩
  by_cases hdecr : positivePrefix f (k+1) ≤ positivePrefix f k
  · exact hdecr.trans (self_le_grow (by omega))
  · have hn : ∀ i ≤ k+1, 0 < f i := by
      by_contra! hf
      have h' : ¬ (∀ i ≤ k+1, 0 < f i) := by
        obtain ⟨i, hi, hb⟩ := hf
        exact fun H => (not_lt_of_ge hb) (H i hi)
      simp [positivePrefix, h'] at hdecr
    have hkn : ∀ i ≤ k, 0 < f i := fun i hi => hn i (by omega)
    have hinc : 0 < delta f (k+1) := by
      simp only [positivePrefix, if_pos hn, if_pos hkn] at hdecr
      change 0 < f (k+1) - f k
      omega
    have hdpos (i : ℕ) (hi' : i ≤ k+1) : 0 ≤ delta f i := by
      by_contra! hneg
      have ine : i ≠ k+1 := by intro he; subst i; omega
      have ir : i < k+1 := by omega
      exact delta_no_rebound fpos hz lo hi ir (fun j hj => (hn j hj).le) hneg hinc
    have heq (j : ℕ) (hj : j ≤ k+1) : positivePrefix (delta f) j = (delta f j).toNat :=
      prefix_agrees gapDelta (fun i hi => hdpos i (hi.trans hj))
    have hk0 := cumul_eq_of_delta (k := k)
      (fun i hi => (hkn i hi).le) (fun i hi => hdpos i (by omega)) (fun i hi => heq i (by omega))
    have hk1 := cumul_eq_of_delta (k := k+1) (fun i hi => (hn i hi).le) hdpos heq
    simpa only [positivePrefix, if_pos hn, if_pos hkn, ← hk0, ← hk1] using hc.2 k hk

/-- An exact number of sign alternations at the highest backward difference
forces the original coefficients to be an O-sequence. -/
theorem bell {m : ℕ} (f : ℕ → ℕ → ℤ) (h0 : ∀ r ≤ m, f r 0 = 1)
    (hz : ∀ r ≤ m, eventualZero (f r)) (hd : ∀ r < m, f (r+1) = delta (f r))
    (hupper : ¬Trail (f m) 0 (m+1))
    (htop : ∀ j, (∀ i ≤ j, 0 ≤ f m i) → 0 < f m j → j=0) :
    (∀ j, 0 ≤ f 0 j) ∧ OSequence (fun j => (f 0 j).toNat) := by
  have lo (r : ℕ) (hr : r ≤ m) : Trail (f r) 0 r := by
    induction r with
    | zero => exact .zero 0
    | succ r ih =>
      rw [hd r (by omega)]
      have hp : 0 < f r 0 := by rw [h0 r (by omega)]; omega
      exact (ih (by omega)).lift (hz r (by omega)) le_rfl (Or.inl ⟨hp,hp⟩)
  have backward (s : ℕ) (hs : s ≤ m) : ¬Trail (f (m-s)) 0 (m-s+1) := by
    induction s with
    | zero => simpa using hupper
    | succ s ih =>
      intro tr
      let r := m-(s+1)
      have e : r+1 = m-s := by dsimp [r]; omega
      have hp : 0 < f r 0 := by rw [h0 r (by dsimp [r]; omega)]; omega
      change Trail (f r) 0 (r+1) at tr
      have h' := tr.lift (hz r (by dsimp [r]; omega)) le_rfl (Or.inl ⟨hp,hp⟩)
      rw [← hd r (by dsimp [r]; omega)] at h'
      exact ih (by omega) (by simpa only [e] using h')
  have hi (r : ℕ) (hr : r ≤ m) : ¬Trail (f r) 0 (r+1) := by
    have e : m-(m-r)=r := by omega
    simpa only [e] using backward (m-r) (by omega)
  have gap (r : ℕ) (hr : r ≤ m) (j : ℕ)
      (hn : ∀ i ≤ j, 0 ≤ f r i) (hp : 0 < f r j) : ∀ i ≤ j, 0 < f r i := by
    by_cases e : r = m
    · subst r
      have e' := htop j hn hp
      subst j
      intro i hi'
      have : i=0 := by omega
      subst i
      exact hp
    · have hr' : r < m := by omega
      have hhi := hi (r+1) (by omega)
      rw [hd r hr'] at hhi
      exact no_gap (by rw [h0 r hr]; omega) (hz r hr) (lo r hr) hhi hn hp
  have O (s : ℕ) (hs : s ≤ m) : OSequence (positivePrefix (f (m-s))) := by
    induction s with
    | zero =>
      simp only [Nat.sub_zero]
      refine ⟨by simp [positivePrefix, h0], fun k hk => ?_⟩
      have hn : ¬ ∀ i ≤ k+1, 0 < f m i := by
        intro h
        have e := htop (k+1) (fun i hi => (h i hi).le) (h _ le_rfl)
        omega
      simp [positivePrefix, hn]
    | succ s ih =>
      let r := m-(s+1)
      change OSequence (positivePrefix (f r))
      have e : r+1 = m-s := by dsimp [r]; omega
      have hr : r < m := by dsimp [r]; omega
      have hr' : r ≤ m := hr.le
      have hhi := hi (r+1) (by omega)
      have hg := gap (r+1) (by omega)
      have ho := ih (by omega)
      rw [← e] at ho
      rw [hd r hr] at hhi hg ho
      exact prefix_oSequence (h0 r hr') (hz r hr') (lo r hr') hhi hg ho
  have nonneg : ∀ j, 0 ≤ f 0 j := by
    intro j
    by_contra! hj
    have hp : 0 < f 0 0 := by rw [h0 0 (Nat.zero_le _)]; omega
    have hlt : 0 < j := by
      by_contra! hh
      have : j=0 := by omega
      subst j
      omega
    exact hi 0 (Nat.zero_le _) (.step hlt (Or.inl ⟨hp,hj⟩) (.zero _))
  have heq : positivePrefix (f 0) = fun j => (f 0 j).toNat :=
    funext fun j => prefix_agrees (gap 0 (Nat.zero_le _)) (fun i _ => nonneg i)
  have ho := O m le_rfl
  rw [Nat.sub_self, heq] at ho
  exact ⟨nonneg,ho⟩

end HilbertBell

namespace HilbertBell

open Nat Finset Polynomial

def knot (m j : ℕ) : ℕ := j*(2*m-j)
def raw (m j : ℕ) : ℤ := (-1 : ℤ)^j * ((2*m).choose j : ℤ)

def weight (m j : ℕ) : ℤ :=
  (-1 : ℤ)^j * (if j=m then (2*m-1).choose (m-1) else (2*m).choose j : ℕ)

def kernel : ℕ → ℤ → ℤ
  | 0,t => if t=0 then 1 else 0
  | d+1,t => if t < 0 then 0 else ((d+t.toNat).choose d : ℤ)

def coeffs (m p : ℕ) (k : ℤ) : ℤ :=
  ∑ j ∈ range (m+1), weight m j * kernel p (k - (knot m j : ℤ))

@[simp] theorem knot_zero (m : ℕ) : knot m 0 = 0 := by simp [knot]
@[simp] theorem knot_center (m : ℕ) : knot m m = m^2 := by
  have e : 2*m-m=m := by omega
  rw [knot, e, pow_two]

theorem knot_cast {m j : ℕ} (h : j ≤ 2*m) :
    (knot m j : ℤ) = (2*(m:ℤ))*(j:ℤ)-(j:ℤ)^2 := by
  simp only [knot, Nat.cast_mul, Nat.cast_sub h, Nat.cast_ofNat]
  ring

theorem knot_le {m j : ℕ} (h : j ≤ 2*m) : knot m j ≤ m^2 := by
  have eq := knot_cast h
  have hn := sq_nonneg ((m:ℤ)-(j:ℤ))
  apply Int.ofNat_le.mp
  push_cast
  nlinarith

theorem knot_lt {m i j : ℕ} (ij : i < j) (hj : j ≤ m) : knot m i < knot m j := by
  have h1 := knot_cast (m := m) (j := i) (by omega)
  have h2 := knot_cast (m := m) (j := j) (by omega)
  have hp : (0:ℤ) < ((j:ℤ)-(i:ℤ))*(2*(m:ℤ)-(j:ℤ)-(i:ℤ)) :=
    mul_pos (by omega) (by omega)
  apply Int.ofNat_lt.mp
  nlinarith

theorem knot_reflect {m j : ℕ} (h : j ≤ 2*m) : knot m (2*m-j) = knot m j := by
  have e : 2*m-(2*m-j)=j := by omega
  rw [knot, e, mul_comm, knot]

theorem sign_reflect {m j : ℕ} (h : j ≤ m) : (-1 : ℤ)^(2*m-j) = (-1 : ℤ)^j := by
  have e : 2*m-j = j+2*(m-j) := by omega
  rw [e, pow_add, pow_mul]
  norm_num

theorem raw_reflect {m j : ℕ} (h : j ≤ m) : raw m (2*m-j) = raw m j := by
  have hm : j ≤ 2*m := by omega
  rw [raw, raw, sign_reflect h, Nat.choose_symm hm]

theorem choose_center {m : ℕ} (hm : 0 < m) : (2*m).choose m = 2*((2*m-1).choose (m-1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have e : 2*(k+1) = (2*(k+1)-1)+1 := by omega
  have es : 2*(k+1)-1-(k+1)=k := by omega
  have h := Nat.choose_symm (n := 2*(k+1)-1) (k := k+1) (by omega)
  rw [es] at h
  nth_rw 1 [e]
  rw [Nat.choose_succ_succ]
  change (2*(k+1)-1).choose k + (2*(k+1)-1).choose (k+1) =
    2 * (2*(k+1)-1).choose k
  omega

theorem weight_eq_raw {m j : ℕ} (h : j ≠ m) : weight m j = raw m j := by
  simp [weight, raw, h]

theorem raw_center {m : ℕ} (hm : 0 < m) : raw m m = 2*weight m m := by
  rw [raw, weight, if_pos rfl, choose_center hm]
  push_cast
  ring

theorem weight_zero {m : ℕ} (hm : 0 < m) : weight m 0 = 1 := by
  simp [weight_eq_raw (show 0 ≠ m by omega), raw]

theorem weight_one_neg {m : ℕ} (hm : 0 < m) : weight m 1 < 0 := by
  by_cases h : 1=m
  · have he : m=1 := h.symm
    subst m
    norm_num [weight]
  · have hp : 0 < (2*m).choose 1 := Nat.choose_pos (by omega)
    simp only [weight, if_neg h, pow_one]
    omega

theorem half_sum (m : ℕ) (hm : 0 < m) (A : ℕ → ℤ) :
    (∑ j ∈ range (2*m+1), raw m j * A (knot m j)) =
      2* (∑ j ∈ range (m+1), weight m j * A (knot m j)) := by
  let F (j : ℕ) := raw m j * A (knot m j)
  change (∑ j ∈ range (2*m+1), F j) = _
  have e : 2*m+1=(m+1)+m := by omega
  rw [e, Finset.sum_range_add]
  rw [← Finset.sum_range_reflect (fun j => F ((m+1)+j)) m]
  have hh (j : ℕ) (hj : j ∈ range m) : F ((m+1)+(m-1-j)) = F j := by
    have hj' := mem_range.mp hj
    have he : (m+1)+(m-1-j)=2*m-j := by omega
    rw [he]
    dsimp only [F]
    rw [raw_reflect (by omega), knot_reflect (by omega)]
  rw [sum_congr rfl hh, sum_range_succ, sum_range_succ]
  have hb : (∑ j ∈ range m, weight m j * A (knot m j)) = ∑ j ∈ range m, F j := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    simp [F, weight_eq_raw (show j ≠ m by omega)]
  rw [hb]
  unfold F
  rw [raw_center hm]
  ring

theorem kernel_neg {p : ℕ} {t : ℤ} (h : t < 0) : kernel p t = 0 := by
  cases p with
  | zero => simp [kernel, show t ≠ 0 by omega]
  | succ p => simp [kernel, h]

@[simp] theorem kernel_zero_arg (p : ℕ) : kernel p 0 = 1 := by
  cases p <;> simp [kernel]

theorem kernel_diff (d : ℕ) (t : ℤ) :
    kernel (d+1) t - kernel (d+1) (t-1) = kernel d t := by
  by_cases hn : t < 0
  · rw [kernel_neg hn, kernel_neg hn, kernel_neg (show t-1 < 0 by omega), sub_zero]
  by_cases hz : t = 0
  · subst t
    rw [kernel_zero_arg, kernel_zero_arg, kernel_neg (by omega), sub_zero]
  have hp : 0 < t := by omega
  have ht : (t-1).toNat+1 = t.toNat := by omega
  cases d with
  | zero => simp [kernel, hz, hn, show ¬t-1 < 0 by omega]
  | succ d =>
    simp only [kernel, if_neg hn, if_neg (show ¬t-1 < 0 by omega)]
    have e1 : d+1+t.toNat = (d+1+(t-1).toNat)+1 := by omega
    have e2 : d+1+(t-1).toNat = d+t.toNat := by omega
    rw [e1, ← Nat.succ_eq_add_one, Nat.choose_succ_succ, e2]
    push_cast
    ring

theorem coeffs_neg {m p : ℕ} {k : ℤ} (hn : k < 0) : coeffs m p k = 0 := by
  unfold coeffs
  refine sum_eq_zero fun j hj => ?_
  rw [kernel_neg (by omega), mul_zero]

theorem coeffs_diff (m p : ℕ) (k : ℤ) :
    coeffs m (p+1) k - coeffs m (p+1) (k-1) = coeffs m p k := by
  simp only [coeffs, ← Finset.sum_sub_distrib, ← mul_sub]
  apply sum_congr rfl
  intro j hj
  rw [show k-1-(knot m j : ℤ) = k-(knot m j : ℤ)-1 by ring, kernel_diff]


theorem coeffs_zero_arg {m : ℕ} (hm : 0 < m) (p : ℕ) : coeffs m p 0 = 1 := by
  unfold coeffs
  rw [Finset.sum_eq_single 0]
  · simp [weight_zero hm]
  · intro j hj hjne
    have hp := knot_lt (i := 0) (m := m) (j := j) (by omega) (by have := mem_range.mp hj; omega)
    rw [knot_zero] at hp
    rw [kernel_neg (by omega), mul_zero]
  · simp

theorem coeffs_top_at {m j : ℕ} (hj : j ≤ m) :
    coeffs m 0 (knot m j : ℤ) = weight m j := by
  unfold coeffs
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hne
    have hi' : i ≤ m := by have := mem_range.mp hi; omega
    have hneq : knot m i ≠ knot m j := by
      rcases lt_or_gt_of_ne hne with hil | hil
      · exact (knot_lt hil hj).ne
      · exact (knot_lt hil hi').ne'
    simp [kernel, show (knot m j : ℤ)-(knot m i : ℤ) ≠ 0 by omega]
  · simp [mem_range, show j < m+1 by omega]

theorem coeffs_top_support {m k : ℕ} (h : coeffs m 0 k ≠ 0) :
    ∃ j ≤ m, knot m j = k := by
  by_contra! hc
  apply h
  unfold coeffs
  apply sum_eq_zero
  intro j hj
  have hj' : j ≤ m := by have := mem_range.mp hj; omega
  have hzero : (k:ℤ)-(knot m j:ℤ) ≠ 0 := by
    have := hc j hj'
    omega
  simp [kernel, hzero]

noncomputable def tailPoly (m d k : ℕ) : ℤ[X] :=
  (descPochhammer ℤ d).comp (C ((d:ℤ)+(k:ℤ)) - C (2*(m:ℤ))*X + X^2)

theorem tailPoly_degree (m d k : ℕ) : (tailPoly m d k).natDegree ≤ 2*d := by
  unfold tailPoly
  have hsmall : (C ((d:ℤ)+(k:ℤ)) - C (2*(m:ℤ))*X + X^2 : ℤ[X]).natDegree ≤ 2 := by
    apply natDegree_add_le_of_le (m := 2) (n := 2)
    · apply natDegree_sub_le_of_le (m := 2) (n := 2)
      · simp only [natDegree_C, Nat.zero_le]
      · refine (natDegree_mul_le_of_le (m := 0) (n := 1) ?_ ?_).trans (by decide)
        · simp only [natDegree_C, le_refl]
        · simp only [natDegree_X, le_refl]
    · simp
  refine (natDegree_comp_le).trans ?_
  rw [descPochhammer_natDegree, Nat.mul_comm 2 d]
  exact Nat.mul_le_mul_left d hsmall

theorem kernel_ponchhammer {d : ℕ} {t : ℤ} (ht : 0 ≤ (d:ℤ)+t) :
    (descPochhammer ℤ d).eval ((d:ℤ)+t) = (d.factorial : ℤ)*kernel (d+1) t := by
  let u := ((d:ℤ)+t).toNat
  have e : (u:ℤ) = (d:ℤ)+t := Int.toNat_of_nonneg ht
  rw [← e, descPochhammer_eval_eq_descFactorial]
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  by_cases hn : t < 0
  · have hu : u < d := by omega
    rw [Nat.choose_eq_zero_of_lt hu, kernel_neg hn]
    norm_num
  · have hu : u = d+t.toNat := by omega
    simp [kernel, hn, hu]

theorem tailPoly_eval {m d k j : ℕ} (hj : j ≤ 2*m) (hk : m^2 ≤ k+d) :
    (tailPoly m d k).eval (j : ℤ) =
      (d.factorial : ℤ)*kernel (d+1) ((k:ℤ)-(knot m j : ℤ)) := by
  have hle := knot_le hj
  have eq := knot_cast hj
  unfold tailPoly
  rw [eval_comp]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
  have hcalc : (d:ℤ)+(k:ℤ)-2*(m:ℤ)*(j:ℤ)+(j:ℤ)^2 =
      (d:ℤ)+((k:ℤ)-(knot m j : ℤ)) := by linarith
  rw [hcalc]
  exact kernel_ponchhammer (by omega)

theorem coeffs_tail_zero {m d k : ℕ} (hm : 0 < m) (hd : d < m) (hk : m^2 ≤ k+d) :
    coeffs m (d+1) k = 0 := by
  let P := tailPoly m d k
  have hdeg : P.natDegree < 2*m := by
    have hdeg' := tailPoly_degree m d k
    dsimp [P]
    omega
  have H := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := P) hdeg) (0:ℤ)
  rw [fwdDiff_iter_eq_sum_shift] at H
  simp only [Pi.zero_apply, nsmul_one, zero_add, smul_eq_mul] at H
  have hs (j : ℕ) (hj : j ∈ range (2*m+1)) :
      (-1 : ℤ)^(2*m-j) * ((2*m).choose j : ℤ) * P.eval (j : ℤ) =
        (d.factorial : ℤ) * (raw m j * kernel (d+1) ((k:ℤ)-(knot m j:ℤ))) := by
    have hj' : j ≤ 2*m := by have := mem_range.mp hj; omega
    have es : (-1:ℤ)^(2*m-j) = (-1:ℤ)^j := by
      by_cases h : j ≤ m
      · exact sign_reflect h
      · have h' : 2*m-j ≤ m := by omega
        have E := sign_reflect (m := m) h'
        rw [show 2*m-(2*m-j)=j by omega] at E
        exact E.symm
    rw [es, tailPoly_eval hj' hk, raw]
    ring
  rw [sum_congr rfl hs, ← mul_sum, half_sum m hm (fun t => kernel (d+1) ((k:ℤ)-(t:ℤ)))] at H
  have Hn : (d.factorial : ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero d)
  change (d.factorial : ℤ) * (2 * coeffs m (d+1) k) = 0 at H
  have Htwo : 2 * coeffs m (d+1) (k:ℤ) = 0 := (_root_.mul_eq_zero.mp H).resolve_left Hn
  exact (_root_.mul_eq_zero.mp Htwo).resolve_left (by norm_num)

end HilbertBell

namespace HilbertBell

open Finset

theorem coeffs_eventualZero {m p : ℕ} (hm : 0 < m) (hp : p ≤ m) :
    eventualZero (fun k => coeffs m p (k:ℤ)) := by
  refine ⟨m^2+1, fun k hk => ?_⟩
  cases p with
  | zero =>
    by_contra h
    obtain ⟨j,hj,hknot⟩ := coeffs_top_support h
    have hle := knot_le (m := m) (j := j) (by omega)
    omega
  | succ d =>
    exact coeffs_tail_zero hm (by omega) (by omega)

theorem coeffs_delta (m d : ℕ) :
    (fun k : ℕ => coeffs m d (k:ℤ)) = delta (fun k : ℕ => coeffs m (d+1) (k:ℤ)) := by
  funext k
  cases k with
  | zero =>
    simp only [delta, Nat.cast_zero]
    have hh := coeffs_diff m d 0
    rw [coeffs_neg (by omega : (0:ℤ)-1 < 0), sub_zero] at hh
    exact hh.symm
  | succ k =>
    change coeffs m d ((k+1:ℕ):ℤ) =
      coeffs m (d+1) ((k+1:ℕ):ℤ) - coeffs m (d+1) (k:ℤ)
    have hh := coeffs_diff m d ((k+1:ℕ):ℤ)
    rw [show (((k+1:ℕ):ℤ)-1)=(k:ℤ) by omega] at hh
    exact hh.symm

theorem top_no_trail (m : ℕ) :
    ¬Trail (fun k : ℕ => coeffs m 0 (k:ℤ)) 0 (m+1) := by
  intro tr
  let S := (range (m+1)).image (knot m)
  have hs (k : ℕ) (h : coeffs m 0 (k:ℤ) ≠ 0) : k ∈ S := by
    obtain ⟨j, hj, hkj⟩ := coeffs_top_support h
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),hkj⟩
  have hzero : 0 ∈ S := mem_image.mpr ⟨0,mem_range.mpr (by omega),knot_zero _⟩
  have hsub : (S.filter fun j => 0 < j) ⊆ S.erase 0 := by
    intro j hj
    have hh := mem_filter.mp hj
    exact mem_erase.mpr ⟨by omega,hh.1⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hzero] at hcard
  have hb : S.card ≤ m+1 := card_image_le.trans (by simp)
  have hh := tr.card_bound S hs
  omega

theorem top_only_zero {m : ℕ} (hm : 0 < m) (k : ℕ)
    (h : ∀ i ≤ k, 0 ≤ coeffs m 0 (i:ℤ)) (hp : 0 < coeffs m 0 (k:ℤ)) : k=0 := by
  obtain ⟨j,hj,hjk⟩ := coeffs_top_support hp.ne'
  by_cases j0 : j=0
  · simpa [j0] using hjk.symm
  · have hj1 : 1 ≤ j := by omega
    have hle : knot m 1 ≤ k := by
      rcases lt_or_eq_of_le hj1 with he | he
      · exact (knot_lt he hj).le.trans (hjk.le)
      · simpa [he] using hjk.le
    have hnon := h (knot m 1) hle
    rw [coeffs_top_at (show 1 ≤ m by omega)] at hnon
    have hneg := weight_one_neg hm
    omega

theorem coeffs_oSequence {m : ℕ} (hm : 0 < m) :
    (∀ k : ℕ, 0 ≤ coeffs m m (k:ℤ)) ∧
      OSequence (fun k : ℕ => (coeffs m m (k:ℤ)).toNat) := by
  let f (r k : ℕ) : ℤ := coeffs m (m-r) (k:ℤ)
  have h0 (r : ℕ) (hr : r ≤ m) : f r 0 = 1 := coeffs_zero_arg hm _
  have hz (r : ℕ) (hr : r ≤ m) : eventualZero (f r) := coeffs_eventualZero hm (by omega)
  have hd (r : ℕ) (hr : r < m) : f (r+1) = delta (f r) := by
    have e : m-r=m-(r+1)+1 := by omega
    unfold f
    simpa only [← e] using coeffs_delta m (m-(r+1))
  have ht : f m = fun k : ℕ => coeffs m 0 (k:ℤ) := by simp [f]
  have hh := bell f h0 hz hd (by rw [ht]; exact top_no_trail m) (by rw [ht]; exact top_only_zero hm)
  simpa [f] using hh

theorem kernel_eq_cb {m : ℕ} (hm : 0 < m) (t : ℤ) : kernel m t = OMA.S_mo_514575.cb m t := by
  cases m with
  | zero => omega
  | succ m => simp [kernel, OMA.S_mo_514575.cb]

theorem a_eq_coeffs {m : ℕ} (hm : 0 < m) (k : ℕ) :
    OMA.S_mo_514575.a m k = coeffs m m (k:ℤ) := by
  have hsq : m ≤ m^2 := by
    simpa [pow_two] using (Nat.mul_le_mul_left m (show 1 ≤ m by omega))
  by_cases hk : k ≤ m^2 - m
  · unfold OMA.S_mo_514575.a coeffs
    rw [if_pos hk]
    apply sum_congr rfl
    intro j hj
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    have eq := knot_cast (m := m) (j := j) (by omega)
    have he : (k:ℤ)-2*(m:ℤ)*(j:ℤ)+(j:ℤ)^2 = (k:ℤ)-(knot m j:ℤ) := by linarith
    rw [he, ← kernel_eq_cb hm]
    by_cases h : j=m
    · subst j
      rw [knot_center]
      have hlt : (k:ℤ)-(m^2:ℕ) < 0 := by
        have : k < m^2 := by omega
        omega
      rw [kernel_neg hlt, mul_zero, mul_zero]
    · rw [weight_eq_raw h]
      rfl
  · unfold OMA.S_mo_514575.a
    rw [if_neg hk]
    have he : m-1+1=m := by omega
    have hh := coeffs_tail_zero (m := m) (d := m-1) (k := k) hm (by omega) (by omega)
    rw [he] at hh
    exact hh.symm

theorem macPow_eq : OMA.S_mo_514575.macPow = grow := by
  funext d h
  induction d generalizing h with
  | zero => rfl
  | succ d ih =>
    rw [OMA.S_mo_514575.macPow, grow]
    by_cases hh : h=0
    · simp [hh]
    · simp only [if_neg hh, top, ih]
      rfl

theorem result : ∀ m : ℕ, 1 ≤ m → (∀ k, 0 ≤ OMA.S_mo_514575.a m k) ∧
    OMA.S_mo_514575.IsOSequence (fun k => (OMA.S_mo_514575.a m k).toNat) := by
  intro m hm
  have hc := coeffs_oSequence (show 0 < m by omega)
  simp_rw [a_eq_coeffs (show 0 < m by omega)]
  simpa only [OMA.S_mo_514575.IsOSequence, macPow_eq, OSequence] using hc

end HilbertBell

theorem OMA.solution : type_of% @OMA.S_mo_514575.main := HilbertBell.result
