import OMAStatements.S_oeis_a181198
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Four-row rectangles. The source definitions and target were contributed by
Sudharsan Rajendiran under Apache-2.0 in the LeftToSolve catalogue at
https://github.com/lefttosolve2/open-math-agents/blob/5e1a65e1a62661c03269f7793e9c95e727930e45/statements/oeis-a181198.lean.
The new proof formalizes the computation published at
https://github.com/Toolbloxindex/solved-problems/tree/e130814b40c485b8a1f9c8eeafbec7f166786228/results/a181198-order-two.
-/

section
namespace FixedRowTableaux

abbrev Row (r : Nat) := Fin r → Nat

def Ordinary {r : Nat} (n : Nat) (x : Row r) : Prop :=
  (∀ i, x i ≤ n) ∧ ∀ i j, i < j → x j ≤ x i

def Legal {r : Nat} (n : Nat) (x : Row r) : Prop :=
  (∀ i, x i ≤ n) ∧ ∀ i j, i < j →
    x j < x i ∨ (x j = 0 ∧ x i = 0) ∨ (x j = n ∧ x i = n)

def Step {r : Nat} (x : Row r) (i : Fin r) (y : Row r) : Prop :=
  y i = x i + 1 ∧ ∀ j, j ≠ i → y j = x j

inductive Trace {r : Nat} (P : Row r → Prop) : Row r → List (Fin r) → Row r → Prop
  | nil {x} : P x → Trace P x [] x
  | cons {x y z i w} : P x → Step x i y → Trace P y w z → Trace P x (i::w) z

def stair {r : Nat} : Row r := fun i => i.rev.val
def shift {r : Nat} (x : Row r) : Row r := fun i => stair i + x i
def reflect {r : Nat} (n : Nat) (x : Row r) : Row r := fun i => n - x i.rev

theorem trace_append {r : Nat} {P : Row r → Prop} {x y z u v}
    (a : Trace P x u y) (b : Trace P y v z) : Trace P x (u++v) z := by
  induction a with
  | nil => exact b
  | cons h s _ ih => exact .cons h s (ih b)

theorem forget {r n : Nat} {x y : Row r} {w} (p : Trace (Legal n) x w y) :
    Trace (Ordinary n) x w y := by
  have weaken {z : Row r} (h : Legal n z) : Ordinary n z := by
    refine ⟨h.1, fun i j ij => ?_⟩
    rcases h.2 i j ij with hs | he | he <;> omega
  induction p with
  | nil h => exact .nil (weaken h)
  | cons h s _ ih => exact .cons (weaken h) s ih

theorem shift_trace {r m : Nat} {x y : Row r} {w} (p : Trace (Ordinary m) x w y) :
    Trace (Legal (m+(r-1))) (shift x) w (shift y) := by
  have legal {z : Row r} (h : Ordinary m z) : Legal (m+(r-1)) (shift z) := by
    constructor
    · intro i
      have h₁ := h.1 i
      have h₂ := i.rev.isLt
      simp only [shift, stair]
      omega
    · intro i j hij
      left
      have h₁ := h.2 i j hij
      have h₂ : j.rev.val < i.rev.val := Fin.rev_lt_rev.mpr hij
      simp only [shift, stair]
      omega
  induction p with
  | nil h => exact .nil (legal h)
  | cons h s _ ih =>
    exact .cons (legal h) ⟨by simp [shift,s.1,Nat.add_assoc],
      fun j hj => by simp [shift,s.2 j hj]⟩ ih

theorem reflect_legal {r n : Nat} {x : Row r} (h : Legal n x) : Legal n (reflect n x) := by
  constructor
  · intro i; exact Nat.sub_le _ _
  · intro i j hij
    have a := h.1 i.rev
    have b := h.1 j.rev
    rcases h.2 j.rev i.rev (Fin.rev_lt_rev.mpr hij) with hs | he | he
    · left; unfold reflect; omega
    · right; right; simp [reflect,he.1,he.2]
    · right; left; simp [reflect,he.1,he.2]

theorem reflect_trace {r n : Nat} {x y : Row r} {w} (p : Trace (Legal n) x w y) :
    Trace (Legal n) (reflect n y) (w.reverse.map Fin.rev) (reflect n x) := by
  induction p with
  | nil h => exact .nil (reflect_legal h)
  | @cons x y z i w h s rest ih =>
    have hy := (show Legal n _ from by cases rest with | nil h => exact h | cons h _ _ => exact h)
    rw [List.reverse_cons, List.map_append]
    apply trace_append ih
    apply Trace.cons (reflect_legal hy) _ (Trace.nil (reflect_legal h))
    constructor
    · simp only [reflect,Fin.rev_rev]
      have hi := hy.1 i
      obtain ⟨hs,_⟩ := s
      omega
    · intro j hj
      have hne : j.rev ≠ i := by
        intro e
        apply hj
        simpa using congrArg Fin.rev e
      simp [reflect, s.2 _ hne]

theorem staircase_lower {r m : Nat} {u v w : List (Fin r)}
    (a : Trace (Legal (m+(r-1))) (fun _ => 0) u stair)
    (b : Trace (Ordinary m) (fun _ => 0) v (fun _ => m))
    (c : Trace (Legal (m+(r-1))) (fun _ => 0) w stair) :
    Trace (Legal (m+(r-1))) (fun _ => 0) ((u++v)++w.reverse.map Fin.rev)
      (fun _ => m+(r-1)) := by
  have mid := shift_trace b
  have tail := reflect_trace c
  have first : shift (fun _ : Fin r => 0) = stair := by funext i; simp [shift]
  have last : shift (fun _ : Fin r => m) = reflect (m+(r-1)) stair := by
    funext i
    simp only [shift,reflect,stair,Fin.rev_rev,Fin.val_rev]
    have := i.isLt
    omega
  rw [first,last] at mid
  have endEq : reflect (m+(r-1)) (fun _ : Fin r => 0) = (fun _ => m+(r-1)) := by
    funext i; exact Nat.sub_zero _
  rw [endEq] at tail
  exact trace_append (trace_append a mid) tail

theorem decode_sections {r : Nat} {a b c d e f : List (Fin r)}
    (ha : a.length = d.length) (hb : b.length = e.length)
    (hw : (a++b)++c.reverse.map Fin.rev = (d++e)++f.reverse.map Fin.rev) :
    a = d ∧ b = e ∧ c = f := by
  have le : (a++b).length = (d++e).length := by simp [ha,hb]
  obtain ⟨ab,cf⟩ := List.append_inj hw le
  obtain ⟨ad,be⟩ := List.append_inj ab ha
  refine ⟨ad,be,?_⟩
  have h := congrArg (fun l : List (Fin r) => (l.map Fin.rev).reverse) cf
  simpa [List.map_map,Function.comp_def] using h

end FixedRowTableaux
end

section
namespace FixedRowTableaux

abbrev Cell (r n : ℕ) := Fin r × Fin n

inductive CellEdge {r n : ℕ} : Cell r n → Cell r n → Prop
  | right (i : Fin r) (j k : Fin n) (h : j.val + 1 = k.val) : CellEdge (i,j) (i,k)
  | down (i l : Fin r) (j : Fin n) (h : i.val + 1 = l.val) : CellEdge (i,j) (l,j)
  | downRight (i l : Fin r) (j k : Fin n) (h : i.val + 1 = l.val)
      (v : j.val + 1 = k.val) : CellEdge (i,j) (l,k)
  | downLeft (i l : Fin r) (j k : Fin n) (h : i.val + 1 = l.val)
      (v : j.val + 1 = k.val) : CellEdge (i,k) (l,j)

def ClosedPrefix {r n : ℕ} (S : Cell r n → Prop) :=
  ∀ ⦃p q⦄, CellEdge p q → S q → S p

def RowCells {r : ℕ} (n : ℕ) (x : Row r) (p : Cell r n) := p.2.val < x p.1

private theorem from_adjacent {k : ℕ} {R : Fin k → Fin k → Prop}
    (trans : ∀ a b c, R a b → R b c → R a c)
    (adj : ∀ a b, a.val + 1 = b.val → R a b)
    (a b : Fin k) (h : a.val < b.val) : R a b := by
  obtain ⟨b,hb⟩ := b
  induction b with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ b ih =>
    change a.val < b+1 at h
    by_cases e : a.val = b
    · exact adj _ _ (by simp [e])
    · exact trans _ ⟨b,by omega⟩ _ (ih (by omega) (show a.val < b by omega))
        (adj _ _ rfl)

private theorem width_exists {r n : ℕ} (S : Cell r n → Prop) (i : Fin r) :
    ∃ b : ℕ, ∀ j : Fin n, b ≤ j.val → ¬S (i,j) :=
  ⟨n, fun j hj => (Nat.not_le_of_gt j.isLt hj).elim⟩

noncomputable def prefixWidth {r n : ℕ} (S : Cell r n → Prop) (i : Fin r) : ℕ := by
  classical
  exact Nat.find (width_exists S i)

theorem prefixWidth_le {r n : ℕ} (S : Cell r n → Prop) (i : Fin r) :
    prefixWidth S i ≤ n := by
  classical
  exact Nat.find_min' (width_exists S i) (fun j hj => (Nat.not_le_of_gt j.isLt hj).elim)

theorem mem_iff_width {r n : ℕ} {S : Cell r n → Prop} (hs : ClosedPrefix S)
    (i : Fin r) (j : Fin n) : S (i,j) ↔ j.val < prefixWidth S i := by
  classical
  constructor
  · intro hit
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.find_spec (width_exists S i) j h hit
  · intro hj
    by_contra miss
    have cap : ∀ k : Fin n, j.val ≤ k.val → ¬S (i,k) := by
      intro k le hit
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · exact miss ((show j = k from Fin.ext eq) ▸ hit)
      · apply miss
        exact from_adjacent (R := fun a b => S (i,b) → S (i,a))
          (fun _ _ _ f g v => f (g v)) (fun a b h => hs (.right i a b h)) j k lt hit
    exact (Nat.not_le_of_gt hj) (Nat.find_min' (width_exists S i) cap)

theorem rowCells_closed {r n : ℕ} {x : Row r} (h : Legal n x) :
    ClosedPrefix (RowCells n x) := by
  intro p q edge hit
  cases edge with
  | right i j k hk => change k.val < x i at hit; change j.val < x i; omega
  | down i l j hi =>
    change j.val < x l at hit
    change j.val < x i
    rcases h.2 i l (show i.val < l.val by omega) with a | a | a <;> omega
  | downRight i l j k hi hk =>
    change k.val < x l at hit
    change j.val < x i
    rcases h.2 i l (show i.val < l.val by omega) with a | a | a <;> omega
  | downLeft i l j k hi hk =>
    change j.val < x l at hit
    change k.val < x i
    have kb := k.isLt
    rcases h.2 i l (show i.val < l.val by omega) with a | a | a <;> omega

theorem width_legal {r n : ℕ} {S : Cell r n → Prop} (h : ClosedPrefix S) :
    Legal n (prefixWidth S) := by
  let x := prefixWidth S
  have bound (i : Fin r) : x i ≤ n := prefixWidth_le S i
  let R := fun i l : Fin r => x l < x i ∨ (x l = 0 ∧ x i = 0) ∨ (x l = n ∧ x i = n)
  have adj (i l : Fin r) (hi : i.val+1 = l.val) : R i l := by
    change x l < x i ∨ (x l = 0 ∧ x i = 0) ∨ (x l = n ∧ x i = n)
    have bi := bound i
    have bl := bound l
    by_cases zero : x l = 0
    · omega
    let j : Fin n := ⟨x l-1, by omega⟩
    have yes := (mem_iff_width h l j).2 (show j.val < x l by dsimp [j]; omega)
    have above : j.val < x i := (mem_iff_width h i j).1 (h (.down i l j hi) yes)
    by_cases full : x l = n
    · dsimp [j] at above; omega
    · let k : Fin n := ⟨x l,by omega⟩
      have v : j.val+1=k.val := by dsimp [j,k]; omega
      exact Or.inl ((mem_iff_width h i k).1 (h (.downLeft i l j k hi v) yes))
  refine ⟨bound, fun i l lt => from_adjacent (R := R) ?_ adj i l lt⟩
  intro a b c ab bc
  dsimp [R] at ab bc ⊢
  omega

theorem rowCells_injective {r n : ℕ} {x y : Row r}
    (hx : ∀ i, x i ≤ n) (hy : ∀ i, y i ≤ n) (e : RowCells n x = RowCells n y) : x = y := by
  funext i
  have cmp (j : Fin n) : j.val < x i ↔ j.val < y i :=
    Iff.of_eq (congrFun e (i,j))
  have bx := hx i
  have by' := hy i
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have bad := (cmp ⟨x i,by omega⟩).2 lt
    exact (Nat.lt_irrefl _) bad
  · have bad := (cmp ⟨y i,by omega⟩).1 lt
    exact (Nat.lt_irrefl _) bad

noncomputable def prefixShapeEquiv (r n : ℕ) :
    {S : Cell r n → Prop // ClosedPrefix S} ≃ {x : Row r // Legal n x} where
  toFun S := ⟨prefixWidth S.val, width_legal S.property⟩
  invFun x := ⟨RowCells n x.val, rowCells_closed x.property⟩
  left_inv S := by
    apply Subtype.ext
    funext p
    exact propext (mem_iff_width S.property p.1 p.2).symm
  right_inv x := by
    apply Subtype.ext
    apply rowCells_injective (fun i => prefixWidth_le _ i) x.property.1
    funext p
    exact propext (mem_iff_width (rowCells_closed x.property) p.1 p.2).symm

end FixedRowTableaux
end

section
namespace FixedRowTableaux

structure IsFilling {r n : ℕ} (M : Cell r n → ℕ) : Prop where
  bounds : ∀ p, 1 ≤ M p ∧ M p ≤ r*n
  inj : Function.Injective M
  increasing : ∀ ⦃p q⦄, CellEdge p q → M p < M q

def NewCell {r n : ℕ} (x : ℕ → Row r) (t : ℕ) (p : Cell r n) : Prop :=
  ¬RowCells n (x t) p ∧ RowCells n (x (t+1)) p

structure IsHistory {r : ℕ} (n : ℕ) (x : ℕ → Row r) : Prop where
  legal : ∀ t, Legal n (x t)
  mono : ∀ t u, t ≤ u → ∀ i, x t i ≤ x u i
  start : ∀ i, x 0 i = 0
  finish : ∀ i, x (r*n) i = n
  single : ∀ t, t < r*n → ∃! p : Cell r n, NewCell x t p

theorem label_exists {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (t : ℕ) (ht : t < r*n) :
    ∃ p, M p = t+1 := by
  let f : Cell r n → Fin (r*n) := fun p => ⟨M p-1,by have := h.bounds p; omega⟩
  have inj : Function.Injective f := by
    intro p q e
    have val := congrArg Fin.val e
    change M p-1=M q-1 at val
    have := h.bounds p
    have := h.bounds q
    exact h.inj (by omega)
  have bij := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, by simp [Cell]⟩
  obtain ⟨p,e⟩ := bij.2 ⟨t,ht⟩
  have val := congrArg Fin.val e
  change M p-1=t at val
  have := h.bounds p
  exact ⟨p,by omega⟩

def below {r n : ℕ} (M : Cell r n → ℕ) (t : ℕ) (p : Cell r n) := M p ≤ t

theorem below_closed {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (t : ℕ) :
    ClosedPrefix (below M t) := fun _ _ edge hit => Nat.le_trans (Nat.le_of_lt (h.increasing edge)) hit

noncomputable def widths {r n : ℕ} (M : Cell r n → ℕ) (t : ℕ) := prefixWidth (below M t)

theorem below_widths {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (t : ℕ) (p : Cell r n) :
    M p ≤ t ↔ RowCells n (widths M t) p := mem_iff_width (below_closed h t) p.1 p.2

theorem widths_history {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) : IsHistory n (widths M) := by
  have bound (t i) : widths M t i ≤ n := prefixWidth_le _ _
  refine ⟨fun t => width_legal (below_closed h t), ?_, ?_, ?_, ?_⟩
  · intro t u le i
    by_contra! lt
    let j : Fin n := ⟨widths M u i,lt_of_lt_of_le lt (bound t i)⟩
    have hit := (below_widths h t (i,j)).2 lt
    exact (Nat.lt_irrefl _) ((below_widths h u (i,j)).1 (hit.trans le))
  · intro i
    by_contra ne
    let j : Fin n := ⟨0,by have := bound 0 i; omega⟩
    have hit := (below_widths h 0 (i,j)).2 (show 0 < widths M 0 i by omega)
    have := h.bounds (i,j)
    omega
  · intro i
    by_contra ne
    let j : Fin n := ⟨widths M (r*n) i,by have := bound (r*n) i; omega⟩
    exact (Nat.lt_irrefl _) ((below_widths h (r*n) (i,j)).1 (h.bounds (i,j)).2)
  · intro t ht
    have occurs (p : Cell r n) : NewCell (widths M) t p ↔ M p=t+1 := by
      unfold NewCell
      rw [← below_widths h, ← below_widths h]
      omega
    obtain ⟨p,hp⟩ := label_exists h t ht
    exact ⟨p,(occurs p).2 hp, fun q hq => h.inj (((occurs q).1 hq).trans hp.symm)⟩

private theorem appears {r n : ℕ} {x : ℕ → Row r} (h : IsHistory n x) (p : Cell r n) :
    ∃ t, RowCells n (x t) p := ⟨r*n,by change p.2.val < x (r*n) p.1; rw [h.finish]; exact p.2.isLt⟩

noncomputable def entry {r n : ℕ} {x : ℕ → Row r} (h : IsHistory n x) (p : Cell r n) : ℕ := by
  classical
  exact Nat.find (appears h p)

theorem entry_le_iff {r n : ℕ} {x : ℕ → Row r} (h : IsHistory n x) (p : Cell r n) (t : ℕ) :
    entry h p ≤ t ↔ RowCells n (x t) p := by
  classical
  constructor
  · intro le
    exact Nat.lt_of_lt_of_le (Nat.find_spec (appears h p)) (h.mono _ _ le p.1)
  · exact Nat.find_min' (appears h p)

theorem entry_filling {r n : ℕ} {x : ℕ → Row r} (h : IsHistory n x) : IsFilling (entry h) := by
  have bounds (p : Cell r n) : 1 ≤ entry h p ∧ entry h p ≤ r*n := by
    constructor
    · by_contra! z
      have hit := (entry_le_iff h p 0).1 (by omega)
      change p.2.val < x 0 p.1 at hit
      rw [h.start] at hit
      omega
    · apply (entry_le_iff h p _).2
      change p.2.val < x (r*n) p.1
      rw [h.finish]
      exact p.2.isLt
  have newcell (p : Cell r n) (t : ℕ) (e : entry h p=t+1) : NewCell x t p := by
    unfold NewCell
    rw [← entry_le_iff h, ← entry_le_iff h, e]
    omega
  have inj : Function.Injective (entry h) := by
    intro p q e
    let t := entry h p - 1
    have hp := bounds p
    have ep : entry h p=t+1 := by dsimp [t]; omega
    have eq := e.symm.trans ep
    exact (h.single t (by omega)).unique (newcell p t ep) (newcell q t eq)
  refine ⟨bounds,inj,?_⟩
  intro p q edge
  have hit := (entry_le_iff h q (entry h q)).1 le_rfl
  have le := (entry_le_iff h p _).2 (rowCells_closed (h.legal _) edge hit)
  apply Nat.lt_of_le_of_ne le
  intro eq
  have ep := inj eq
  cases edge <;> simp_all

noncomputable def fillingHistoryEquiv (r n : ℕ) :
    {M : Cell r n → ℕ // IsFilling M} ≃ {x : ℕ → Row r // IsHistory n x} where
  toFun M := ⟨widths M.val, widths_history M.property⟩
  invFun x := ⟨entry x.property, entry_filling x.property⟩
  left_inv M := by
    apply Subtype.ext
    funext p
    apply Nat.le_antisymm
    · exact (entry_le_iff (widths_history M.property) p _).2 ((below_widths M.property _ p).1 le_rfl)
    · exact (below_widths M.property _ p).2 ((entry_le_iff (widths_history M.property) p _).1 le_rfl)
  right_inv x := by
    apply Subtype.ext
    funext t
    apply rowCells_injective (fun i => prefixWidth_le _ i) (x.property.legal t).1
    funext p
    exact propext ((below_widths (entry_filling x.property) t p).symm.trans (entry_le_iff x.property p t))

end FixedRowTableaux
end

section
namespace FixedRowTableaux

def fourRows (a b c d : ℕ) (i : Fin 4) : ℕ :=
  if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d

def CutPair (n c d : ℕ) : Prop := c ≤ n-2 ∧ (d < c ∨ (c=0 ∧ d=0))

theorem cutPair_iff {n : ℕ} (hn : 2 ≤ n) (x : Row 4) :
    (Legal n x ∧ x 1=n-1) ↔
      ∃ c d, CutPair n c d ∧ x = fourRows n (n-1) c d := by
  constructor
  · rintro ⟨h,one⟩
    have a := h.2 0 1 (by decide)
    have b := h.2 1 2 (by decide)
    have c := h.2 2 3 (by decide)
    have hi := h.1 0
    have zero : x 0 = n := by omega
    refine ⟨x 2,x 3,⟨by omega,by omega⟩,?_⟩
    funext i
    fin_cases i
    · exact zero
    · exact one
    · rfl
    · rfl
  · rintro ⟨c,d,⟨hc,hd⟩,rfl⟩
    refine ⟨⟨?_,?_⟩,rfl⟩
    · intro i
      fin_cases i <;> simp [fourRows] <;> omega
    · intro i j lt
      fin_cases i <;> fin_cases j <;> simp_all [fourRows] <;> omega

theorem after_cut_legal {n c d : ℕ} (hn : 2 ≤ n) (h : CutPair n c d) :
    Legal n (fourRows n n c d) := by
  obtain ⟨hc,hd⟩ := h
  constructor
  · intro i
    fin_cases i <;> simp [fourRows] <;> omega
  · intro i j lt
    fin_cases i <;> fin_cases j <;> simp_all [fourRows] <;> omega

def pivot (n : ℕ) (hn : 2 ≤ n) : Cell 4 n := (1,⟨n-1,by omega⟩)

theorem before_pivot {n : ℕ} (hn : 2 ≤ n) {M : Cell 4 n → ℕ} (h : IsFilling M) :
    ∃ c d, CutPair n c d ∧ widths M (M (pivot n hn)-1) = fourRows n (n-1) c d := by
  let p := pivot n hn
  let t := M p - 1
  have bp := h.bounds p
  have hmiss : ¬ RowCells n (widths M t) p := by
    rw [← below_widths h]; dsimp [t]; omega
  let j : Fin n := ⟨n-2,by omega⟩
  have lt : M (1,j) < M p := h.increasing (.right 1 j p.2 (by dsimp [j,p,pivot]; omega))
  have hit := (below_widths h t (1,j)).1 (show M (1,j) ≤ t by dsimp [t]; omega)
  change n-2 < widths M t 1 at hit
  change ¬n-1 < widths M t 1 at hmiss
  have row : widths M t 1 = n-1 := by omega
  exact (cutPair_iff hn (widths M t)).1 ⟨(widths_history h).legal t, row⟩

end FixedRowTableaux
end

section
namespace FixedRowTableaux

private def rowCode {r n : ℕ} (p : Cell r n) := (finProdFinEquiv p).val

private theorem code_strict {r n : ℕ} {p q : Cell r n} (e : CellEdge p q) : rowCode p < rowCode q := by
  cases e with
  | right i j k h =>
    change j.val+n*i.val < k.val+n*i.val; omega
  | down i l j h =>
    change j.val+n*i.val < j.val+n*l.val
    rw [← h, Nat.mul_succ]; have := j.isLt; omega
  | downRight i l j k h v =>
    change j.val+n*i.val < k.val+n*l.val
    rw [← h, Nat.mul_succ]; omega
  | downLeft i l j k h v =>
    change k.val+n*i.val < j.val+n*l.val
    rw [← h, Nat.mul_succ]; have := k.isLt; omega

private noncomputable def rankLabel {α : Type*} [Fintype α] (key : α → ℕ) (p : α) : ℕ :=
  (Finset.univ.filter (fun a => key a ≤ key p)).card

private theorem rank_strict {α : Type*} [Fintype α] (key : α → ℕ) {p q : α} (lt : key p < key q) :
    rankLabel key p < rankLabel key q := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (fun a ha => Finset.mem_filter.mpr
    ⟨Finset.mem_univ a, ((Finset.mem_filter.mp ha).2).trans lt.le⟩)).2
  exact ⟨q,by simp,by simp [Nat.not_le_of_lt lt]⟩

/-- Place one available cell immediately after a specified closed prefix. -/
theorem realize_ideal {r n : ℕ} {S : Cell r n → Prop} (v : Cell r n)
    (hS : ClosedPrefix S) (miss : ¬S v) (ready : ClosedPrefix (fun p => S p ∨ p=v)) :
    ∃ M : Cell r n → ℕ, IsFilling M ∧ ∀ p, S p ↔ M p < M v := by
  classical
  let key (p : Cell r n) := if S p then rowCode p else if p=v then r*n else r*n+1+rowCode p
  have bound (p : Cell r n) : rowCode p < r*n := (finProdFinEquiv p).isLt
  have uniqueCode {p q : Cell r n} (eq : rowCode p = rowCode q) : p=q :=
    finProdFinEquiv.injective (Fin.ext eq)
  have inj : Function.Injective key := by
    intro p q eq
    have bp := bound p
    have bq := bound q
    dsimp only [key] at eq
    split at eq <;> split at eq <;> repeat first | split at eq
    all_goals first | exact uniqueCode (by omega) | grind
  have inc {p q : Cell r n} (e : CellEdge p q) : key p < key q := by
    have edge := code_strict e
    have bp := bound p
    have bq := bound q
    by_cases sq : S q
    · simp [key,sq,hS e sq,edge]
    · by_cases qv : q=v
      · have lower : S p ∨ p=v := ready e (Or.inr qv)
        have ne : p ≠ v := by intro ep; rw [ep,qv] at edge; omega
        simpa [key,qv,miss,lower.resolve_right ne] using bp
      · simp only [key,if_neg sq,if_neg qv]
        split <;> (repeat first | split) <;> omega
  let M := rankLabel key
  have mi : Function.Injective M := by
    intro p q eq
    rcases lt_trichotomy (key p) (key q) with lt | same | gt
    · exact ((rank_strict key lt).ne eq).elim
    · exact inj same
    · exact ((rank_strict key gt).ne eq.symm).elim
  refine ⟨M, ⟨?_, mi, fun _ _ e => rank_strict key (inc e)⟩, ?_⟩
  · intro p
    constructor
    · exact Finset.card_pos.mpr ⟨p,by simp⟩
    · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [Cell])
  · intro p
    by_cases sp : S p
    · exact iff_of_true sp (rank_strict key (by simp [key,miss,sp,bound]))
    · apply iff_of_false sp
      by_cases eq : p=v
      · simp [eq]
      · exact (rank_strict key (p := v) (q := p) (by simp [key,miss,sp,eq]; omega)).asymm

theorem realize_cutPair {n c d : ℕ} (hn : 2 ≤ n) (good : CutPair n c d) :
    ∃ M : Cell 4 n → ℕ, IsFilling M ∧
      widths M (M (pivot n hn)-1) = fourRows n (n-1) c d := by
  let x := fourRows n (n-1) c d
  have legal : Legal n x := ((cutPair_iff hn x).2 ⟨c,d,good,rfl⟩).1
  have after : (fun p : Cell 4 n => RowCells n x p ∨ p=pivot n hn) =
      RowCells n (fourRows n n c d) := by
    funext ⟨i,j⟩
    apply propext
    have bj := j.isLt
    fin_cases i <;> simp [RowCells,x,fourRows,pivot,Fin.ext_iff]
    omega
  have miss : ¬RowCells n x (pivot n hn) := Nat.lt_irrefl _
  obtain ⟨M,hM,exactCut⟩ := realize_ideal (pivot n hn) (rowCells_closed legal) miss
    (after ▸ rowCells_closed (after_cut_legal hn good))
  refine ⟨M,hM,rowCells_injective (fun i => prefixWidth_le _ i) legal.1 ?_⟩
  funext p
  apply propext
  rw [← below_widths hM,exactCut]
  have := hM.bounds (pivot n hn)
  omega

end FixedRowTableaux
end

section
namespace FixedRowTableaux

structure OnCells {r n : ℕ} (S : Cell r n → Prop) (k : ℕ) (L : Subtype S → ℕ) : Prop where
  bounds : ∀ p, 1 ≤ L p ∧ L p ≤ k
  inj : Function.Injective L
  inc : ∀ p q, CellEdge p.val q.val → L p < L q

def Remainder {r n : ℕ} (S : Cell r n → Prop) (v p : Cell r n) := ¬S p ∧ p ≠ v

structure AtCut {r n : ℕ} (S : Cell r n → Prop) (v : Cell r n) (k : ℕ)
    (M : Cell r n → ℕ) : Prop extends IsFilling M where
  rank : M v=k+1
  before : ∀ p, S p ↔ M p < M v

private theorem past_rank {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n}
    {M : Cell r n → ℕ} (h : AtCut S v k M) (p : Subtype (Remainder S v)) : k+1 < M p := by
  have ge := mt (h.before p).2 p.property.1
  have ne : M p ≠ M v := fun eq => p.property.2 (h.inj eq)
  have := h.rank
  omega

private theorem left_restriction {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n}
    {M : Cell r n → ℕ} (h : AtCut S v k M) : OnCells S k (fun p => M p) := by
  refine ⟨fun p => ⟨(h.bounds p).1,?_⟩, fun _ _ e => Subtype.ext (h.inj e),
    fun _ _ e => h.increasing e⟩
  have := (h.before p).1 p.property
  have := h.rank
  omega

private theorem right_restriction {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n}
    {M : Cell r n → ℕ} (h : AtCut S v k M) :
    OnCells (Remainder S v) (r*n-(k+1)) (fun p => M p-(k+1)) := by
  refine ⟨?_,?_,?_⟩
  · intro p
    have := past_rank h p
    have := (h.bounds p).2
    omega
  · intro p q eq
    apply Subtype.ext
    apply h.inj
    have := past_rank h p
    have := past_rank h q
    dsimp at eq
    omega
  · intro p q e
    have := past_rank h p
    have := h.increasing e
    omega

private noncomputable def glue {r n : ℕ} {S : Cell r n → Prop} {v : Cell r n} (k : ℕ)
    (L : Subtype S → ℕ) (R : Subtype (Remainder S v) → ℕ) (p : Cell r n) : ℕ := by
  classical
  exact if sp : S p then L ⟨p,sp⟩ else if eq : p=v then k+1 else k+1+R ⟨p,sp,eq⟩

private theorem glue_valid {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n} (hk : k < r*n)
    (hS : ClosedPrefix S) (miss : ¬S v) (ready : ClosedPrefix (fun p => S p ∨ p=v))
    {L : Subtype S → ℕ} {R : Subtype (Remainder S v) → ℕ}
    (hL : OnCells S k L) (hR : OnCells (Remainder S v) (r*n-(k+1)) R) :
    AtCut S v k (glue k L R) := by
  classical
  have pre (p) (h : S p) : glue k L R p=L ⟨p,h⟩ := by simp [glue,h]
  have mid : glue k L R v=k+1 := by simp [glue,miss]
  have post (p) (h : Remainder S v p) : glue k L R p=k+1+R ⟨p,h⟩ := by simp [glue,h.1,h.2]
  have splitAt (p : Cell r n) : S p ∨ p=v ∨ Remainder S v p := by unfold Remainder; tauto
  refine ⟨⟨?_,?_,?_⟩,mid,?_⟩
  · intro p
    rcases splitAt p with h | rfl | h
    · rw [pre p h]; have := hL.bounds ⟨p,h⟩; omega
    · rw [mid]; omega
    · rw [post p h]; have := hR.bounds ⟨p,h⟩; omega
  · intro p q eq
    rcases splitAt p with a | rfl | a <;> rcases splitAt q with b | rfl | b
    all_goals first | rfl | skip
    all_goals first | rw [pre _ a] at eq | rw [post _ a] at eq | rw [mid] at eq
    all_goals first | rw [pre _ b] at eq | rw [post _ b] at eq | try rw [mid] at eq
    all_goals first | exact congrArg Subtype.val (hL.inj eq) | exact congrArg Subtype.val (hR.inj (Nat.add_left_cancel eq)) | skip
    all_goals first | have := hL.bounds ⟨_,a⟩ | have := hR.bounds ⟨_,a⟩ | skip
    all_goals first | have := hL.bounds ⟨_,b⟩ | have := hR.bounds ⟨_,b⟩ | skip
    all_goals omega
  · intro p q edge
    rcases splitAt q with b | rfl | b
    · have a := hS edge b
      rw [pre _ a,pre _ b]
      exact hL.inc _ _ edge
    · have a := ready edge (Or.inr rfl)
      rcases a with a | eq
      · rw [pre _ a,mid]; have := hL.bounds ⟨_,a⟩; omega
      · subst p; cases edge <;> simp_all
    · rw [post _ b]
      rcases splitAt p with a | rfl | a
      · rw [pre _ a]; have := hL.bounds ⟨_,a⟩; omega
      · rw [mid]; have := hR.bounds ⟨_,b⟩; omega
      · rw [post _ a]; exact Nat.add_lt_add_left (hR.inc _ _ edge) _
  · intro p
    rw [mid]
    rcases splitAt p with a | rfl | a
    · rw [pre _ a]; have := hL.bounds ⟨_,a⟩; exact iff_of_true a (by omega)
    · simp [miss,mid]
    · rw [post _ a]; exact iff_of_false a.1 (by omega)

noncomputable def cutProductEquiv {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n}
    (hk : k < r*n) (hS : ClosedPrefix S) (miss : ¬S v)
    (ready : ClosedPrefix (fun p => S p ∨ p=v)) :
    {M // AtCut S v k M} ≃
      {L // OnCells S k L} × {R // OnCells (Remainder S v) (r*n-(k+1)) R} where
  toFun M := (⟨fun p => M.val p,left_restriction M.property⟩,
              ⟨fun p => M.val p-(k+1),right_restriction M.property⟩)
  invFun z := ⟨glue k z.1.val z.2.val,glue_valid hk hS miss ready z.1.property z.2.property⟩
  left_inv M := by
    apply Subtype.ext
    funext p
    change glue k _ _ p=M.val p
    by_cases a : S p
    · simp [glue,a]
    · by_cases eq : p=v
      · subst p; simp [glue,miss,M.property.rank]
      · simp only [glue,dif_neg a,dif_neg eq]
        have pos : k+1 < M.val p := past_rank M.property ⟨p,a,eq⟩
        omega
  right_inv z := by
    apply Prod.ext <;> apply Subtype.ext <;> funext p
    · change glue k z.1.val z.2.val p.val=z.1.val p
      simp [glue,p.property]
    · change glue k z.1.val z.2.val p.val-(k+1)=z.2.val p
      simp [glue,p.property.1,p.property.2]

end FixedRowTableaux
end

section
namespace FixedRowTableaux

theorem before_card {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (v : Cell r n) :
    Fintype.card {p : Cell r n // M p < M v} = M v-1 := by
  let f (p : {p : Cell r n // M p < M v}) : Fin (M v-1) :=
    ⟨M p-1, by have := h.bounds p; have := p.property; omega⟩
  have bij : Function.Bijective f := by
    constructor
    · intro p q eq
      have val := congrArg Fin.val eq
      change M p.val-1 = M q.val-1 at val
      have := h.bounds p
      have := h.bounds q
      exact Subtype.ext (h.inj (by omega))
    · intro y
      have hy := y.isLt
      have hv := h.bounds v
      obtain ⟨p,hp⟩ := label_exists h y.val (by omega)
      exact ⟨⟨p,by omega⟩,Fin.ext (by change M p-1=y.val; omega)⟩
  rw [Fintype.card_congr (Equiv.ofBijective f bij), Fintype.card_fin]

def rotateCell {r n : ℕ} (p : Cell r n) : Cell r n := (p.1.rev,p.2.rev)

private theorem rev_adj {m : ℕ} {i j : Fin m} (h : i.val+1=j.val) :
    j.rev.val+1=i.rev.val := by
  have := j.isLt
  simp only [Fin.val_rev]
  omega

theorem rotate_edge {r n : ℕ} {p q : Cell r n} (e : CellEdge p q) :
    CellEdge (rotateCell q) (rotateCell p) := by
  cases e with
  | right i j k v => exact .right _ _ _ (rev_adj v)
  | down i l j u => exact .down _ _ _ (rev_adj u)
  | downRight i l j k u v => exact .downRight _ _ _ _ (rev_adj u) (rev_adj v)
  | downLeft i l j k u v => exact .downLeft _ _ _ _ (rev_adj u) (rev_adj v)

theorem rotated_remainder {n c d : ℕ} (hn : 2 ≤ n) (good : CutPair n c d) (p : Cell 4 n) :
    Remainder (RowCells n (fourRows n (n-1) c d)) (pivot n hn) p ↔
    RowCells n (fourRows (n-d) (n-c) 0 0) (rotateCell p) := by
  obtain ⟨i,j⟩ := p
  have hj := j.isLt
  obtain ⟨hc,hd⟩ := good
  fin_cases i <;> simp [Remainder,RowCells,fourRows,rotateCell,Fin.val_rev,pivot,Fin.ext_iff] <;> omega

end FixedRowTableaux
end

section
namespace A181198Reduction

open FixedRowTableaux
open OMA.S_oeis_a181198 (Incr a)

theorem edge_iff_incr {n : ℕ} (M : Fin 4 → Fin n → ℕ) :
    (∀ ⦃p q : Cell 4 n⦄, CellEdge p q → M p.1 p.2 < M q.1 q.2) ↔ Incr n M := by
  constructor
  · intro h
    exact ⟨fun i j k v => h (.right i j k v), fun i l j v => h (.down i l j v),
      fun i l j k u v => ⟨h (.downRight i l j k u v), h (.downLeft i l j k u v)⟩⟩
  · intro h p q edge
    obtain ⟨right,down,diag⟩ := h
    cases edge with
    | right i j k v => exact right i j k v
    | down i l j u => exact down i l j u
    | downRight i l j k u v => exact (diag i l j k u v).1
    | downLeft i l j k u v => exact (diag i l j k u v).2

noncomputable def sourceSet (n : ℕ) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin 4 => Fintype.piFinset fun _ : Fin n => Finset.Icc 1 (4*n)).filter
    (fun M => Function.Injective (fun p : Cell 4 n => M p.1 p.2) ∧ Incr n M))

theorem mem_sourceSet {n : ℕ} (M : Fin 4 → Fin n → ℕ) :
    M ∈ sourceSet n ↔ IsFilling (fun p : Cell 4 n => M p.1 p.2) := by
  classical
  simp only [sourceSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨b,inj,inc⟩
    exact ⟨fun p => b p.1 p.2, inj, (edge_iff_incr M).2 inc⟩
  · intro h
    exact ⟨fun i j => h.bounds (i,j), h.inj, (edge_iff_incr M).1 h.increasing⟩

noncomputable def sourceHistoryEquiv (n : ℕ) :
    ↥(sourceSet n) ≃ {x : ℕ → Row 4 // IsHistory n x} :=
  Equiv.trans (β := {M : Cell 4 n → ℕ // IsFilling M})
    { toFun := fun M => ⟨fun p => M.val p.1 p.2, (mem_sourceSet _).1 M.property⟩
      invFun := fun M => ⟨fun i j => M.val (i,j), (mem_sourceSet _).2 M.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fillingHistoryEquiv 4 n)

theorem source_count_histories (n : ℕ) :
    a n = Nat.card {x : ℕ → Row 4 // IsHistory n x} := by
  rw [← Nat.card_congr (sourceHistoryEquiv n), Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

end A181198Reduction
end

section
namespace FixedRowTableaux

/-- Cells of a shifted diagram in actual row and column coordinates. -/
def ShiftCell {r : ℕ} (x : Row r) := {p : Fin r × ℕ // p.1.val ≤ p.2 ∧ p.2 < p.1.val+x p.1}

def shiftCells {r n : ℕ} {x : Row r} (bound : ∀ i, x i ≤ n) :
    Subtype (RowCells n x) ≃ ShiftCell x where
  toFun p := ⟨(p.val.1,p.val.1.val+p.val.2.val),by
    have hp := p.property
    unfold RowCells at hp
    simp only [Nat.le_add_right, Nat.add_lt_add_iff_left, true_and]
    exact hp⟩
  invFun p := ⟨(p.val.1,⟨p.val.2-p.val.1.val,by have := p.property; have := bound p.val.1; omega⟩),
    by have := p.property; change p.val.2-p.val.1.val < x p.val.1; omega⟩
  left_inv p := by apply Subtype.ext; refine Prod.ext (by rfl) ?_; apply Fin.ext; simp
  right_inv p := by apply Subtype.ext; refine Prod.ext (by rfl) ?_; dsimp; have := p.property; omega

def ShiftEdge {r : ℕ} {x : Row r} (p q : ShiftCell x) : Prop :=
  (p.val.1=q.val.1 ∧ p.val.2+1=q.val.2) ∨ (p.val.1.val+1=q.val.1.val ∧ p.val.2=q.val.2)

structure ShiftLabels {r : ℕ} (x : Row r) (k : ℕ) (M : ShiftCell x → ℕ) : Prop where
  bounds : ∀ p, 1 ≤ M p ∧ M p ≤ k
  inj : Function.Injective M
  inc : ∀ p q, ShiftEdge p q → M p < M q

/-- A positive lower row ends strictly earlier in unshifted column coordinates. -/
def StrictRows {r : ℕ} (x : Row r) : Prop :=
  ∀ i l : Fin r, i.val+1=l.val → 0 < x l → x l < x i

private theorem shifted_to_source {r n : ℕ} {x : Row r} (b : ∀ i, x i ≤ n)
    {p q : Subtype (RowCells n x)} (e : ShiftEdge (shiftCells b p) (shiftCells b q)) :
    CellEdge p.val q.val := by
  obtain ⟨⟨i,j⟩,hp⟩ := p
  obtain ⟨⟨l,k⟩,hq⟩ := q
  rcases e with ⟨eq,h⟩ | ⟨u,v⟩
  · change i=l at eq
    subst l
    exact .right i j k (by change i.val+j.val+1=i.val+k.val at h; omega)
  · change i.val+1=l.val at u
    exact .downLeft i l k j u (by change i.val+j.val=l.val+k.val at v; omega)

private theorem source_to_shifted {r n : ℕ} {x : Row r} (b : ∀ i, x i ≤ n)
    (strict : StrictRows x) {M : ShiftCell x → ℕ}
    (inc : ∀ p q, ShiftEdge p q → M p < M q)
    (p q : Subtype (RowCells n x)) (e : CellEdge p.val q.val) :
    M (shiftCells b p) < M (shiftCells b q) := by
  have right (i : Fin r) (j k : Fin n) (v : j.val+1=k.val) (a : j.val < x i) (d : k.val < x i) :
      M (shiftCells b ⟨(i,j),a⟩) < M (shiftCells b ⟨(i,k),d⟩) :=
    inc _ _ (Or.inl ⟨rfl,by change i.val+j.val+1=i.val+k.val; omega⟩)
  have left (i l : Fin r) (j k : Fin n) (u : i.val+1=l.val) (v : j.val+1=k.val)
      (a : k.val < x i) (d : j.val < x l) :
      M (shiftCells b ⟨(i,k),a⟩) < M (shiftCells b ⟨(l,j),d⟩) :=
    inc _ _ (Or.inr ⟨u,by change i.val+k.val=l.val+j.val; omega⟩)
  have down (i l : Fin r) (j : Fin n) (u : i.val+1=l.val) (a : j.val < x i) (d : j.val < x l) :
      M (shiftCells b ⟨(i,j),a⟩) < M (shiftCells b ⟨(l,j),d⟩) := by
    have lt := strict i l u (by omega)
    let k : Fin n := ⟨j.val+1,by have := b i; omega⟩
    have ak : k.val < x i := by dsimp [k]; omega
    exact (right i j k rfl a ak).trans (left i l j k u rfl ak d)
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  cases e with
  | right i j k v => exact right i j k v hp hq
  | downLeft i l j k u v => exact left i l j k u v hp hq
  | down i l j u => exact down i l j u hp hq
  | downRight i l j k u v =>
    have d : j.val < x l := by change k.val < x l at hq; omega
    exact (down i l j u hp d).trans (right l j k v d hq)

noncomputable def shiftedLabelsEquiv {r n k : ℕ} {x : Row r} (b : ∀ i, x i ≤ n)
    (strict : StrictRows x) :
    {L // OnCells (RowCells n x) k L} ≃ {M // ShiftLabels x k M} where
  toFun L := ⟨fun p => L.val ((shiftCells b).symm p),
    functor L⟩
  invFun M := ⟨fun p => M.val (shiftCells b p),
    ⟨fun p => M.property.bounds _, M.property.inj.comp (shiftCells b).injective,
      source_to_shifted b strict M.property.inc⟩⟩
  left_inv L := by apply Subtype.ext; funext p; simp
  right_inv M := by apply Subtype.ext; funext p; simp
where
  functor (L : {L // OnCells (RowCells n x) k L}) :
      ShiftLabels x k (fun p => L.val ((shiftCells b).symm p)) := by
    refine ⟨fun _ => L.property.bounds _, L.property.inj.comp (shiftCells b).symm.injective, ?_⟩
    intro p q e
    apply L.property.inc
    apply shifted_to_source b
    simpa only [Equiv.apply_symm_apply] using e

def rowsSigma {r n : ℕ} {x : Row r} (b : ∀ i, x i ≤ n) :
    Subtype (RowCells n x) ≃ (i : Fin r) × Fin (x i) where
  toFun p := ⟨p.val.1,⟨p.val.2.val,p.property⟩⟩
  invFun p := ⟨(p.1,⟨p.2.val,lt_of_lt_of_le p.2.isLt (b p.1)⟩),p.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rowSize {r n : ℕ} {x : Row r} (b : ∀ i, x i ≤ n) [Fintype (Subtype (RowCells n x))] :
    Fintype.card (Subtype (RowCells n x)) = ∑ i, x i := by
  rw [Fintype.card_congr (rowsSigma b), Fintype.card_sigma]
  simp

end FixedRowTableaux
end

section
namespace FixedRowTableaux

private theorem label_top {r n k : ℕ} {S : Cell r n → Prop} [Fintype (Subtype S)]
    {L : Subtype S → ℕ} (h : OnCells S (k+1) L) (size : Fintype.card (Subtype S)=k+1) :
    ∃ p, L p=k+1 := by
  let f (p : Subtype S) : Fin (k+1) := ⟨L p-1,by have := h.bounds p; omega⟩
  have inj : Function.Injective f := by
    intro p q e
    have v := congrArg Fin.val e
    change L p-1=L q-1 at v
    have := h.bounds p
    have := h.bounds q
    exact h.inj (by omega)
  obtain ⟨p,e⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj,by simpa using size⟩).2 ⟨k,by omega⟩
  have val := congrArg Fin.val e
  change L p-1=k at val
  have := h.bounds p
  exact ⟨p,by omega⟩

/-- Deleting a sole sink preserves the number of consecutive bijective fillings. -/
noncomputable def deleteLastEquiv {r n k : ℕ} {S T : Cell r n → Prop} [Fintype (Subtype S)]
    (v : Subtype S) (small : ∀ p, T p ↔ S p ∧ p≠v.val)
    (size : Fintype.card (Subtype S)=k+1)
    (sink : ∀ q : Subtype S, ¬CellEdge v.val q.val)
    (next : ∀ p : Subtype S, p≠v → ∃ q : Subtype S, CellEdge p.val q.val) :
    {L // OnCells S (k+1) L} ≃ {M // OnCells T k M} := by
  classical
  let incl (p : Subtype T) : Subtype S := ⟨p.val,((small _).1 p.property).1⟩
  have away (p : Subtype T) : incl p ≠ v := fun e => ((small _).1 p.property).2 (congrArg Subtype.val e)
  have back (p : Subtype S) (h : p≠v) : T p.val := (small _).2 ⟨p.property, fun e => h (Subtype.ext e)⟩
  let ext (M : Subtype T → ℕ) (p : Subtype S) := if h : p=v then k+1 else M ⟨p.val,back p h⟩
  have atTop {L : Subtype S → ℕ} (h : OnCells S (k+1) L) : L v=k+1 := by
    obtain ⟨p,hp⟩ := label_top h size
    by_cases eq : p=v
    · exact eq ▸ hp
    · obtain ⟨q,e⟩ := next p eq
      have := h.inc p q e
      have := h.bounds q
      omega
  refine ⟨fun L => ⟨fun p => L.val (incl p),?_⟩, fun M => ⟨ext M.val,?_⟩, ?_, ?_⟩
  · refine ⟨fun p => ⟨(L.property.bounds _).1,?_⟩,?_,fun p q e => L.property.inc (incl p) (incl q) e⟩
    · have le := (L.property.bounds (incl p)).2
      have ne : L.val (incl p) ≠ L.val v := fun e => away p (L.property.inj e)
      have := atTop L.property
      omega
    · intro p q e
      exact Subtype.ext (congrArg (fun a : Subtype S => a.val) (L.property.inj e))
  · refine ⟨?_,?_,?_⟩
    · intro p
      by_cases pv : p=v
      · simp [ext,pv]
      · simp only [ext,dif_neg pv]
        have := M.property.bounds ⟨p.val,back p pv⟩
        omega
    · intro p q e
      by_cases pv : p=v <;> by_cases qv : q=v
      · exact pv.trans qv.symm
      · simp only [ext,dif_pos pv,dif_neg qv] at e
        have := M.property.bounds ⟨q.val,back q qv⟩
        omega
      · simp only [ext,dif_pos qv,dif_neg pv] at e
        have := M.property.bounds ⟨p.val,back p pv⟩
        omega
      · simp only [ext,dif_neg pv,dif_neg qv] at e
        exact Subtype.ext (congrArg (fun a : Subtype T => a.val) (M.property.inj e))
    · intro p q edge
      have pv : p≠v := fun e => sink q (e ▸ edge)
      by_cases qv : q=v
      · simp only [ext,dif_neg pv,dif_pos qv]
        have := M.property.bounds ⟨p.val,back p pv⟩
        omega
      · simp only [ext,dif_neg pv,dif_neg qv]
        exact M.property.inc _ _ edge
  · intro L
    apply Subtype.ext
    funext p
    change ext _ p=L.val p
    by_cases pv : p=v
    · subst p; simp [ext,atTop L.property]
    · simp only [ext,dif_neg pv]; rfl
  · intro M
    apply Subtype.ext
    funext p
    change ext M.val (incl p)=M.val p
    simp only [ext,dif_neg (away p)]
    rfl

abbrev UpperTwo (n : ℕ) := RowCells n (fourRows n n 0 0)
abbrev ShortTwo (n : ℕ) := RowCells n (fourRows n (n-1) 0 0)

private theorem two_rows {n : ℕ} (p : Cell 4 n) : UpperTwo n p ↔ p.1=0 ∨ p.1=1 := by
  obtain ⟨i,j⟩ := p
  have hj := j.isLt
  fin_cases i <;> simp_all [UpperTwo,RowCells,fourRows]

noncomputable def delete_equal_rows (n : ℕ) (hn : 2 ≤ n) :
    {L // OnCells (UpperTwo n) (2*n) L} ≃ {M // OnCells (ShortTwo n) (2*n-1) M} := by
  classical
  let v : Subtype (UpperTwo n) := ⟨pivot n hn,(two_rows _).2 (Or.inr rfl)⟩
  have last : 2*n=(2*n-1)+1 := by omega
  rw [last] at ⊢
  simp only [Nat.add_sub_cancel]
  apply deleteLastEquiv v
  · rintro ⟨i,j⟩
    have hj := j.isLt
    fin_cases i <;> simp [ShortTwo,UpperTwo,RowCells,fourRows,v,pivot,Fin.ext_iff]
    omega
  · have b : ∀ i, fourRows n n 0 0 i ≤ n := by intro i; fin_cases i <;> simp [fourRows]
    rw [rowSize b,Fin.sum_univ_four]
    simp [fourRows]; omega
  · rintro ⟨⟨i,j⟩,hq⟩ edge
    rcases (two_rows _).1 hq with e | e <;> change i=_ at e <;> subst i
    all_goals change CellEdge (1,⟨n-1,_⟩) (_,j) at edge
    all_goals cases edge <;> simp_all
    all_goals have := j.isLt; omega
  · rintro ⟨⟨i,j⟩,hp⟩ ne
    rcases (two_rows _).1 hp with e | e <;> change i=_ at e <;> subst i
    · exact ⟨⟨(1,j),(two_rows _).2 (Or.inr rfl)⟩,.down _ _ _ rfl⟩
    · have notLast : j.val ≠ n-1 := fun eq => ne (Subtype.ext (Prod.ext (by rfl) (Fin.ext eq)))
      let jj : Fin n := ⟨j.val+1,by have := j.isLt; omega⟩
      exact ⟨⟨(1,jj),(two_rows _).2 (Or.inr rfl)⟩,.right _ _ _ rfl⟩

end FixedRowTableaux
end

section
namespace FixedRowTableaux

abbrev FirstShape (n c d : ℕ) := fourRows n (n-1) c d
def LastShape (n c d : ℕ) := if c=0 then fourRows n (n-1) 0 0 else fourRows (n-d) (n-c) 0 0
def firstSize (n c d : ℕ) := n+(n-1)+c+d
def lastSize (n c d : ℕ) := if c=0 then 2*n-1 else (n-d)+(n-c)

abbrev LocalLabels {r n : ℕ} (S : Cell r n → Prop) (k : ℕ) := {L // OnCells S k L}
abbrev ShiftTableaux {r : ℕ} (x : Row r) (k : ℕ) := {L // ShiftLabels x k L}

theorem shape_bound {n a b c d : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) (hd : d ≤ n) :
    ∀ i, fourRows a b c d i ≤ n := by intro i; fin_cases i <;> assumption

theorem first_strict {n c d : ℕ} (hn : 2 ≤ n) (good : CutPair n c d) :
    StrictRows (FirstShape n c d) := by
  obtain ⟨hc,hd⟩ := good
  intro i l adj pos
  fin_cases i <;> fin_cases l <;> simp_all [FirstShape,fourRows] <;> omega

private theorem rot_rot {r n : ℕ} (p : Cell r n) : rotateCell (rotateCell p)=p := by
  simp [rotateCell]

private noncomputable def reverseLabels {r n k : ℕ} {S T : Cell r n → Prop}
    (e : ∀ p, S p ↔ T (rotateCell p)) : LocalLabels S k → LocalLabels T k := by
  let f (p : Subtype T) : Subtype S :=
    ⟨rotateCell p.val,(e _).2 (by simpa only [rot_rot] using p.property)⟩
  intro L
  refine ⟨fun p => k+1-L.val (f p), ⟨?_,?_,?_⟩⟩
  · intro p; have := L.property.bounds (f p); omega
  · intro p q eq
    have hp := L.property.bounds (f p)
    have hq := L.property.bounds (f q)
    dsimp only at eq
    have same : f p = f q := L.property.inj (by omega)
    have rot := congrArg (fun a : Subtype S => rotateCell a.val) same
    exact Subtype.ext (by simpa only [f,rot_rot] using rot)
  · intro p q edge
    have lt := L.property.inc (f q) (f p) (rotate_edge edge)
    have hp := L.property.bounds (f p)
    have hq := L.property.bounds (f q)
    omega

private theorem reverse_twice {r n k : ℕ} {S T : Cell r n → Prop}
    (a : ∀ p, S p ↔ T (rotateCell p)) (b : ∀ p, T p ↔ S (rotateCell p))
    (L : LocalLabels S k) : reverseLabels b (reverseLabels a L)=L := by
  apply Subtype.ext
  funext p
  change k+1-(k+1-L.val ⟨rotateCell (rotateCell p.val),_⟩)=L.val p
  have eq : (⟨rotateCell (rotateCell p.val),by simpa only [rot_rot] using p.property⟩ : Subtype S)=p := Subtype.ext (rot_rot _)
  rw [eq]
  have := L.property.bounds p
  omega

noncomputable def rotationEquiv {r n k : ℕ} {S T : Cell r n → Prop}
    (a : ∀ p, S p ↔ T (rotateCell p)) : LocalLabels S k ≃ LocalLabels T k := by
  have b (p) : T p ↔ S (rotateCell p) := by simpa only [rot_rot] using (a (rotateCell p)).symm
  exact ⟨reverseLabels a,reverseLabels b,reverse_twice a b,reverse_twice b a⟩

theorem pivot_ready {n c d : ℕ} (hn : 2 ≤ n) (good : CutPair n c d) :
    ClosedPrefix (fun p => RowCells n (FirstShape n c d) p ∨ p=pivot n hn) := by
  have eq : (fun p => RowCells n (FirstShape n c d) p ∨ p=pivot n hn) =
      RowCells n (fourRows n n c d) := by
    funext ⟨i,j⟩
    apply propext
    have bj := j.isLt
    fin_cases i <;> simp [RowCells,FirstShape,fourRows,pivot,Fin.ext_iff]
    omega
  exact eq ▸ rowCells_closed (after_cut_legal hn good)

noncomputable def cutShiftEquiv {n c d : ℕ} (hn : 2 ≤ n) (good : CutPair n c d) :
    {M // AtCut (RowCells n (FirstShape n c d)) (pivot n hn) (firstSize n c d) M} ≃
    ShiftTableaux (FirstShape n c d) (firstSize n c d) ×
    ShiftTableaux (LastShape n c d) (lastSize n c d) := by
  have hc := good.1
  have hd := good.2
  have leg := ((cutPair_iff hn _).2 ⟨c,d,good,rfl⟩).1
  have sizeLt : firstSize n c d < 4*n := by unfold firstSize; omega
  refine (cutProductEquiv sizeLt (rowCells_closed leg) (v := pivot n hn) (Nat.lt_irrefl _)
    (pivot_ready hn good)).trans ((shiftedLabelsEquiv leg.1 (first_strict hn good)).prodCongr ?_)
  refine (rotationEquiv (rotated_remainder hn good)).trans ?_
  by_cases eq : c=0
  · have ed : d=0 := by omega
    subst c; subst d
    have sz : 4*n-(firstSize n 0 0+1) = 2*n := by unfold firstSize; omega
    simp only [Nat.sub_zero,LastShape,lastSize,if_true,sz]
    exact (delete_equal_rows n hn).trans (shiftedLabelsEquiv
      (shape_bound le_rfl (Nat.sub_le _ _) (Nat.zero_le _) (Nat.zero_le _)) (first_strict hn good))
  · have strict : StrictRows (fourRows (n-d) (n-c) 0 0) := by
      intro i l adj pos
      fin_cases i <;> fin_cases l <;> simp_all [fourRows]
      omega
    have sz : 4*n-(firstSize n c d+1)=(n-d)+(n-c) := by unfold firstSize; omega
    simp only [sz,LastShape,lastSize,if_neg eq]
    exact shiftedLabelsEquiv (shape_bound (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.zero_le _) (Nat.zero_le _)) strict

end FixedRowTableaux
end

section
namespace FixedRowTableaux

abbrev CutIndex (n : ℕ) := {p : Fin n × Fin n // CutPair n p.1.val p.2.val}

abbrev CutFiber {n : ℕ} (hn : 2 ≤ n) (z : CutIndex n) :=
  {M // AtCut (RowCells n (FirstShape n z.val.1.val z.val.2.val)) (pivot n hn)
    (firstSize n z.val.1.val z.val.2.val) M}

private theorem first_bound {n c d : ℕ} (good : CutPair n c d) : ∀ i, FirstShape n c d i ≤ n := by
  obtain ⟨hc,hd⟩ := good
  exact shape_bound le_rfl (Nat.sub_le _ _) (by omega) (by omega)

private theorem fiber_unique {n : ℕ} {hn : 2 ≤ n} {z w : CutIndex n} (u : CutFiber hn z)
    (v : CutFiber hn w) (same : u.val=v.val) : z=w := by
  have eq : RowCells n (FirstShape n z.val.1.val z.val.2.val) =
      RowCells n (FirstShape n w.val.1.val w.val.2.val) := by
    funext p
    exact propext ((u.property.before p).trans (same ▸ (v.property.before p).symm))
  have lengths := rowCells_injective (first_bound z.property) (first_bound w.property) eq
  exact Subtype.ext (Prod.ext (Fin.ext (congrFun lengths 2)) (Fin.ext (congrFun lengths 3)))

noncomputable def fillingCutEquiv (n : ℕ) (hn : 2 ≤ n) :
    ((z : CutIndex n) × CutFiber hn z) ≃ {M : Cell 4 n → ℕ // IsFilling M} := by
  classical
  let f (z : (z : CutIndex n) × CutFiber hn z) : {M : Cell 4 n → ℕ // IsFilling M} :=
    ⟨z.2.val,z.2.property.toIsFilling⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨z,u⟩ ⟨w,v⟩ eq
    have same : u.val=v.val := congrArg Subtype.val eq
    obtain rfl := fiber_unique u v same
    exact congrArg (Sigma.mk z) (Subtype.ext same)
  · rintro ⟨M,h⟩
    let p := pivot n hn
    obtain ⟨c,d,good,shape⟩ := before_pivot hn h
    have hc := good.1
    have hd := good.2
    let z : CutIndex n := ⟨(⟨c,by omega⟩,⟨d,by omega⟩),good⟩
    have before (q) : RowCells n (FirstShape n c d) q ↔ M q < M p := by
      change RowCells n (fourRows n (n-1) c d) q ↔ _
      rw [← shape,← below_widths h]
      have := h.bounds p
      change M q ≤ M p-1 ↔ M q < M p
      omega
    have eq : (fun q => M q < M p) = RowCells n (FirstShape n c d) := by
      funext q; exact propext (before q).symm
    have sz := before_card h p
    have size : Nat.card {q : Cell 4 n // M q < M p} = firstSize n c d := by
      rw [eq,Nat.card_eq_fintype_card,rowSize (first_bound good),Fin.sum_univ_four]
      simp [FirstShape,fourRows,firstSize]
    rw [Nat.card_eq_fintype_card,sz] at size
    have bp := h.bounds p
    have cut : AtCut (RowCells n (FirstShape n c d)) p (firstSize n c d) M := ⟨h,by omega,before⟩
    exact ⟨⟨z,⟨M,cut⟩⟩,rfl⟩

private instance shiftCellFinite {r : ℕ} (x : Row r) : Finite (ShiftCell x) := by
  let f (p : ShiftCell x) : (i : Fin r) × Fin (x i) :=
    ⟨p.val.1,⟨p.val.2-p.val.1.val,by have := p.property; omega⟩⟩
  apply Finite.of_injective f
  rintro ⟨⟨i,j⟩,a⟩ ⟨⟨l,k⟩,b⟩ eq
  have il : i=l := congrArg Sigma.fst eq
  subst l
  have jk := congrArg (fun s : (i : Fin r) × Fin (x i) => s.2.val) eq
  apply Subtype.ext
  apply Prod.ext (by rfl)
  change j-i.val=k-i.val at jk
  have aj : i.val ≤ j := a.1
  have bk : i.val ≤ k := b.1
  change j=k
  omega

private instance labelsFinite {r : ℕ} (x : Row r) (k : ℕ) : Finite (ShiftTableaux x k) := by
  let f (L : ShiftTableaux x k) (p : ShiftCell x) : Fin (k+1) := ⟨L.val p,by have := L.property.bounds p; omega⟩
  apply Finite.of_injective f
  intro L M eq
  apply Subtype.ext
  funext p
  exact congrArg Fin.val (congrFun eq p)

noncomputable def shiftedCount {r : ℕ} (x : Row r) (k : ℕ) := Nat.card (ShiftTableaux x k)

noncomputable def fourRowSum (n : ℕ) : ℕ := by
  classical
  exact ∑ z : CutIndex n, shiftedCount (FirstShape n z.val.1 z.val.2) (firstSize n z.val.1 z.val.2) *
    shiftedCount (LastShape n z.val.1 z.val.2) (lastSize n z.val.1 z.val.2)

theorem fillings_eq_shiftedSum (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {M : Cell 4 n → ℕ // IsFilling M}=fourRowSum n := by
  classical
  let e := (fillingCutEquiv n hn).symm.trans (Equiv.sigmaCongrRight (fun z => cutShiftEquiv hn z.property))
  rw [Nat.card_congr e,Nat.card_sigma]
  unfold fourRowSum
  apply Finset.sum_congr rfl
  intro i _
  exact Nat.card_prod _ _

end FixedRowTableaux
end

section
namespace A181198Reduction

open FixedRowTableaux

/-- The literal catalogue count as a sum of independent straight shifted-tableau counts. -/
theorem source_eq_shiftedSum (n : ℕ) (hn : 2 ≤ n) :
    OMA.S_oeis_a181198.a n = fourRowSum n := by
  rw [source_count_histories, ← Nat.card_congr (fillingHistoryEquiv 4 n)]
  exact fillings_eq_shiftedSum n hn

end A181198Reduction
end

section
namespace FixedRowTableaux.HookBranch

/-- Oriented denominator for a pair of strict positive row lengths. -/
def pair (x y : ℚ) := (x-y)*(x+y-1)
def upper (x y : ℚ) := (x-y-1)*(x+y)/pair x y
def lower (x y : ℚ) := (x-y+1)*(x+y)/pair x y

private theorem pair_ne {x y : ℚ} (h : y < x) (pos : 1 ≤ y) : pair x y ≠ 0 := by
  unfold pair
  exact mul_ne_zero (by linarith) (by linarith)

/-- Decrementing an upper row that would meet the next positive row contributes zero. -/
theorem forbidden (x : ℚ) : upper (x+1) x=0 := by simp [upper]

theorem two {a b : ℚ} (ab : b < a) (hb : 1 ≤ b) :
    a*upper a b+b*lower a b=a+b := by
  unfold upper lower
  field_simp [pair_ne ab hb]
  unfold pair
  ring

theorem three {a b c : ℚ} (ab : b < a) (bc : c < b) (hc : 1 ≤ c) :
    a*upper a b*upper a c + b*lower a b*upper b c + c*lower a c*lower b c=a+b+c := by
  unfold upper lower
  field_simp [pair_ne ab (hc.trans bc.le),pair_ne (bc.trans ab) hc,pair_ne bc hc]
  unfold pair
  ring

set_option maxHeartbeats 1200000 in
theorem four {a b c d : ℚ} (ab : b < a) (bc : c < b) (cd : d < c) (hd : 1 ≤ d) :
    a*upper a b*upper a c*upper a d + b*lower a b*upper b c*upper b d +
    c*lower a c*lower b c*upper c d + d*lower a d*lower b d*lower c d = a+b+c+d := by
  have hc := hd.trans cd.le
  have hb := hc.trans bc.le
  unfold upper lower
  field_simp [pair_ne ab hb,pair_ne (bc.trans ab) hc,pair_ne (cd.trans (bc.trans ab)) hd,
    pair_ne bc hc,pair_ne (cd.trans bc) hd,pair_ne cd hd]
  unfold pair
  ring

end FixedRowTableaux.HookBranch
end

section
namespace FixedRowTableaux.HookBranch

def skew (a b : ℚ) : ℚ := (a-b)/(a+b)

def normalized : List ℕ → ℚ
  | [] => 1
  | a::tail => ((a.factorial : ℚ)⁻¹ * (tail.map (fun b : ℕ => skew a b)).prod) * normalized tail

def hookValue (rows : List ℕ) : ℚ := (rows.sum.factorial : ℚ) * normalized rows

private theorem decrement_upper {x y : ℚ} (h : y < x) (hy : 1 ≤ y) :
    skew (x-1) y=skew x y * upper x y := by
  unfold skew upper pair
  field_simp [show x-y≠0 by linarith,show x+y≠0 by linarith,
    show x+y-1≠0 by linarith,show x-1+y≠0 by linarith]
  ring

private theorem decrement_lower {x y : ℚ} (h : y < x) (hy : 1 ≤ y) :
    skew x (y-1)=skew x y * lower x y := by
  unfold skew lower pair
  field_simp [show x-y≠0 by linarith,show x+y≠0 by linarith,
    show x+y-1≠0 by linarith,show x+(y-1)≠0 by linarith]
  ring

private theorem upper_prod (a : ℕ) (ys : List ℕ) (h : ∀ y∈ys, 1 ≤ y ∧ y < a+1) :
    (ys.map (fun y : ℕ => skew a y)).prod =
    (ys.map (fun y : ℕ => skew (a+1 : ℕ) y)).prod *
    (ys.map (fun y : ℕ => upper (a+1 : ℕ) y)).prod := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have bounds := h y (by simp)
    have e := decrement_upper (x := ((a+1 : ℕ) : ℚ)) (y := (y:ℚ))
      (by exact_mod_cast bounds.2) (by exact_mod_cast bounds.1)
    simp only [Nat.cast_add_one,add_sub_cancel_right] at e
    simp only [List.map_cons,List.prod_cons,Nat.cast_add_one]
    rw [e,ih (fun y hy => h y (by simp [hy]))]
    push_cast
    ring

private theorem normalized_ratio (xs : List ℕ) (a : ℕ) (ys : List ℕ)
    (leftBig : ∀ x∈xs, a+1 < x) (rightSmall : ∀ y∈ys, 1 ≤ y ∧ y < a+1) :
    normalized (xs ++ a :: ys) =
      normalized (xs ++ (a+1) :: ys) * (a+1 : ℕ) *
      (xs.map (fun x : ℕ => lower x (a+1 : ℕ))).prod * (ys.map (fun y : ℕ => upper (a+1 : ℕ) y)).prod := by
  induction xs with
  | nil =>
    simp only [List.nil_append,List.map_nil,List.prod_nil,mul_one,normalized]
    rw [upper_prod a ys rightSmall, Nat.factorial_succ]
    push_cast
    field_simp
  | cons x xs ih =>
    have lt := leftBig x (by simp)
    have e := decrement_lower (x := (x:ℚ)) (y := ((a+1:ℕ) : ℚ))
      (by exact_mod_cast lt) (by exact_mod_cast (show 1 ≤ a+1 by omega))
    simp only [Nat.cast_add_one,add_sub_cancel_right] at e
    simp only [List.cons_append,normalized,List.map_append,List.prod_append,
      List.map_cons,List.prod_cons,Nat.cast_add_one]
    rw [e,ih (fun y hy => leftBig y (by simp [hy]))]
    push_cast
    ring

/-- A single row deletion in the shifted hook product, retaining a final zero row. -/
theorem hook_ratio (xs : List ℕ) (a : ℕ) (ys : List ℕ)
    (leftBig : ∀ x∈xs, a+1 < x) (rightSmall : ∀ y∈ys, 1 ≤ y ∧ y < a+1) :
    hookValue (xs ++ a :: ys) * ((xs ++ (a+1) :: ys).sum : ℚ) =
      hookValue (xs ++ (a+1) :: ys) * (a+1 : ℕ) *
      (xs.map (fun x : ℕ => lower x (a+1 : ℕ))).prod * (ys.map (fun y : ℕ => upper (a+1 : ℕ) y)).prod := by
  have sum : (xs ++ (a+1) :: ys).sum=(xs ++ a :: ys).sum+1 := by
    simp only [List.sum_append,List.sum_cons]; omega
  unfold hookValue
  rw [sum,Nat.factorial_succ,normalized_ratio xs a ys leftBig rightSmall]
  push_cast
  ring

theorem hook_trailing_zero (xs : List ℕ) (pos : ∀ x∈xs, 0 < x) :
    hookValue (xs++[0])=hookValue xs := by
  have z : normalized (xs++[0])=normalized xs := by
    induction xs with
    | nil => simp [normalized]
    | cons x xs ih =>
      have h : (x:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt (pos x (by simp)))
      simp [normalized,List.map_append,skew,h,ih (fun y hy => pos y (by simp [hy]))]
  simp [hookValue,z]

end FixedRowTableaux.HookBranch
end

section
namespace FixedRowTableaux.HookBranch

theorem branch1 (a : ℕ) :
    hookValue [a+1] = hookValue [a] := by
  have e1 := hook_ratio [] a []
    (by simp)
    (by simp)
  have positive : 0 < ((a : ℚ)+1) := by positivity
  apply (mul_left_inj' (ne_of_gt positive)).1
  simp only [List.nil_append,List.sum_cons,List.sum_nil,List.map_nil,
    List.prod_nil,Nat.cast_add,Nat.cast_one,add_zero,mul_one] at *
  linear_combination (norm := ring) -e1

theorem branch2 (a b : ℕ) (hab : b < a) :
    hookValue [a+1,b+1] = hookValue [a,b+1] + hookValue [a+1,b] := by
  have e1 := hook_ratio [] a [b+1]
    (by simp)
    (by intro t ht; simp at ht; omega)
  have e2 := hook_ratio [a+1] b []
    (by intro t ht; simp at ht; omega)
    (by simp)
  have positive : 0 < ((a : ℚ)+1) + ((b : ℚ)+1) := by positivity
  apply (mul_left_inj' (ne_of_gt positive)).1
  have total := two (by exact_mod_cast (show b+1 < a+1 by omega) : ((b:ℚ)+1) < ((a:ℚ)+1)) (by have h := Nat.cast_nonneg (α := ℚ) b; linarith : (1:ℚ) ≤ (b:ℚ)+1)
  simp only [List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Nat.cast_add,Nat.cast_one,add_zero,mul_one] at *
  linear_combination (norm := ring) -e1 - e2 - hookValue [a+1,b+1] * total

theorem branch3 (a b c : ℕ) (hab : b < a) (hbc : c < b) :
    hookValue [a+1,b+1,c+1] = hookValue [a,b+1,c+1] + hookValue [a+1,b,c+1] + hookValue [a+1,b+1,c] := by
  have e1 := hook_ratio [] a [b+1,c+1]
    (by simp)
    (by intro t ht; simp at ht; omega)
  have e2 := hook_ratio [a+1] b [c+1]
    (by intro t ht; simp at ht; omega)
    (by intro t ht; simp at ht; omega)
  have e3 := hook_ratio [a+1,b+1] c []
    (by intro t ht; simp at ht; omega)
    (by simp)
  have positive : 0 < ((a : ℚ)+1) + ((b : ℚ)+1) + ((c : ℚ)+1) := by positivity
  apply (mul_left_inj' (ne_of_gt positive)).1
  have total := three (by exact_mod_cast (show b+1 < a+1 by omega) : ((b:ℚ)+1) < ((a:ℚ)+1)) (by exact_mod_cast (show c+1 < b+1 by omega) : ((c:ℚ)+1) < ((b:ℚ)+1)) (by have h := Nat.cast_nonneg (α := ℚ) c; linarith : (1:ℚ) ≤ (c:ℚ)+1)
  simp only [List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Nat.cast_add,Nat.cast_one,add_zero,mul_one] at *
  linear_combination (norm := ring) -e1 - e2 - e3 - hookValue [a+1,b+1,c+1] * total

theorem branch4 (a b c d : ℕ) (hab : b < a) (hbc : c < b) (hcd : d < c) :
    hookValue [a+1,b+1,c+1,d+1] = hookValue [a,b+1,c+1,d+1] + hookValue [a+1,b,c+1,d+1] + hookValue [a+1,b+1,c,d+1] + hookValue [a+1,b+1,c+1,d] := by
  have e1 := hook_ratio [] a [b+1,c+1,d+1]
    (by simp)
    (by intro t ht; simp at ht; omega)
  have e2 := hook_ratio [a+1] b [c+1,d+1]
    (by intro t ht; simp at ht; omega)
    (by intro t ht; simp at ht; omega)
  have e3 := hook_ratio [a+1,b+1] c [d+1]
    (by intro t ht; simp at ht; omega)
    (by intro t ht; simp at ht; omega)
  have e4 := hook_ratio [a+1,b+1,c+1] d []
    (by intro t ht; simp at ht; omega)
    (by simp)
  have positive : 0 < ((a : ℚ)+1) + ((b : ℚ)+1) + ((c : ℚ)+1) + ((d : ℚ)+1) := by positivity
  apply (mul_left_inj' (ne_of_gt positive)).1
  have total := four (by exact_mod_cast (show b+1 < a+1 by omega) : ((b:ℚ)+1) < ((a:ℚ)+1)) (by exact_mod_cast (show c+1 < b+1 by omega) : ((c:ℚ)+1) < ((b:ℚ)+1)) (by exact_mod_cast (show d+1 < c+1 by omega) : ((d:ℚ)+1) < ((c:ℚ)+1)) (by have h := Nat.cast_nonneg (α := ℚ) d; linarith : (1:ℚ) ≤ (d:ℚ)+1)
  simp only [List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Nat.cast_add,Nat.cast_one,add_zero,mul_one] at *
  linear_combination (norm := ring) -e1 - e2 - e3 - e4 - hookValue [a+1,b+1,c+1,d+1] * total

end FixedRowTableaux.HookBranch
end

section
namespace FixedRowTableaux.HookBranch

theorem equal_rows_zero (k : ℕ) : hookValue [k,k]=0 := by
  simp [hookValue,normalized,skew]

/-- The numerical hook value of the shape obtained by deleting the forced last cell. -/
theorem short_pair_catalan (k : ℕ) : hookValue [k+1,k]=(catalan k : ℚ) := by
  have hc := congrArg (fun z : ℕ => (z : ℚ)) (succ_mul_catalan_eq_centralBinom k)
  have hf := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)
  rw [show 2*k-k=k by omega] at hf
  have hfac := congrArg (fun z : ℕ => (z : ℚ)) hf
  simp only [Nat.centralBinom,Nat.cast_mul,Nat.cast_succ] at hc
  simp only [Nat.cast_mul] at hfac
  have fac : ((k+1+k).factorial : ℚ)=((2*k : ℕ)+1 : ℚ)*( (2*k).factorial : ℚ) := by
    rw [show k+1+k=2*k+1 by omega,Nat.factorial_succ]
    push_cast
    ring
  simp only [hookValue,normalized,List.sum_cons,List.sum_nil,add_zero,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,skew,fac]
  rw [Nat.factorial_succ]
  push_cast at *
  have pos : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination (norm := ring) (-((2*(k:ℚ)+1)) * hfac) - ((2*(k:ℚ)+1)*(k.factorial:ℚ)^2 * hc)

end FixedRowTableaux.HookBranch
end

section
namespace FixedRowTableaux

/-- A removable end has neither a right neighbor nor a cell immediately below it. -/
def IsCorner {r : ℕ} (x : Row r) (i : Fin r) : Prop :=
  0 < x i ∧ ∀ j : Fin r, i.val+1 = j.val → x i = 1 ∨ x j + 1 < x i

def shorten {r : ℕ} (x : Row r) (i : Fin r) : Row r :=
  fun j => if j = i then x j - 1 else x j

/-- In a strict shape, the allowed deletions are exactly the positive row decrements
that leave a strict shape, including removal of a trailing singleton. -/
theorem corner_iff_strict_shorten {r : ℕ} {x : Row r} (strict : StrictRows x)
    (i : Fin r) (pos : 0 < x i) : IsCorner x i ↔ StrictRows (shorten x i) := by
  constructor
  · intro corner a b adj hb
    by_cases ai : a=i
    · subst a
      have bi : b≠i := by intro e; subst b; omega
      simp only [shorten,if_neg bi] at hb
      simp [shorten,bi]
      have h := strict i b adj hb
      obtain h1|h1 := corner.2 b adj <;> omega
    · by_cases bi : b=i
      · subst b
        simp [shorten,ai]
        have h := strict a i adj pos
        omega
      · simpa [shorten,ai,bi] using strict a b adj (by simpa [shorten,bi] using hb)
  · intro child
    refine ⟨pos,?_⟩
    intro j adj
    have ji : j≠i := by intro e; subst j; omega
    by_cases zero : x j=0
    · omega
    · have h := child i j adj (by simp [shorten,ji]; omega)
      simp [shorten,ji] at h
      omega

private def endCell {r : ℕ} (x : Row r) (i : Fin r) (hi : 0 < x i) : ShiftCell x :=
  ⟨(i,i.val+x i-1),by constructor <;> dsimp <;> omega⟩

private theorem sink_iff {r : ℕ} {x : Row r} (p : ShiftCell x) :
    (∀ q, ¬ShiftEdge p q) ↔
    p.val.2+1 = p.val.1.val+x p.val.1 ∧ IsCorner x p.val.1 := by
  rcases p with ⟨⟨i,b⟩,lo,hi⟩
  change i.val ≤ b at lo
  change b < i.val+x i at hi
  change _ ↔ b+1=i.val+x i ∧ IsCorner x i
  constructor
  · intro sink
    have last : b+1=i.val+x i := by
      by_contra hn
      let q : ShiftCell x := ⟨(i,b+1),by constructor <;> dsimp <;> omega⟩
      exact sink q (Or.inl ⟨rfl,rfl⟩)
    refine ⟨last,by omega,?_⟩
    intro j ij
    by_contra! h
    let q : ShiftCell x := ⟨(j,b),by constructor <;> dsimp <;> omega⟩
    exact sink q (Or.inr ⟨ij,rfl⟩)
  · rintro ⟨last,_,below⟩ ⟨⟨j,c⟩,ql,qh⟩ e
    change j.val ≤ c at ql
    change c < j.val+x j at qh
    rcases e with ⟨u,v⟩ | ⟨u,v⟩
    · change i=j at u
      change b+1=c at v
      subst j
      omega
    · change i.val+1=j.val at u
      change b=c at v
      obtain h|h := below j u <;> omega

private def includeCell {r : ℕ} (x : Row r) (i : Fin r) (p : ShiftCell (shorten x i)) : ShiftCell x :=
  ⟨p.val,p.property.1,by
    have hp := p.property.2
    change p.val.2 < p.val.1.val + shorten x i p.val.1 at hp
    unfold shorten at hp
    split at hp <;> omega⟩

private theorem in_shorter {r : ℕ} (x : Row r) (i : Fin r) (hi : 0 < x i) (p : ShiftCell x) :
    p.val.2 < p.val.1.val + shorten x i p.val.1 ↔ p ≠ endCell x i hi := by
  rcases p with ⟨⟨j,b⟩,lo,ub⟩
  change b < j.val+shorten x i j ↔ _
  change b < j.val+x j at ub
  by_cases eq : j=i
  · subst j
    simp [shorten]
    constructor
    · intro h e
      have v := congrArg (fun p : ShiftCell x => p.val.2) e
      change b=i.val+x i-1 at v
      omega
    · intro ne
      by_contra! h
      apply ne
      apply Subtype.ext
      refine Prod.ext (by rfl) ?_
      change b=i.val+x i-1
      omega
  · simp only [shorten,if_neg eq,ub,true_iff]
    exact fun e => eq (congrArg (fun p : ShiftCell x => p.val.1) e)

private theorem top_exists {r k : ℕ} {x : Row r} (size : ∑ i, x i = k+1)
    (L : ShiftTableaux x (k+1)) : ∃ p, L.val p=k+1 := by
  classical
  have b (i : Fin r) : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
  let _ : Fintype (ShiftCell x) := Fintype.ofEquiv _ (shiftCells b)
  have sz : Fintype.card (ShiftCell x) = k+1 := (Fintype.card_congr (shiftCells b).symm).trans ((rowSize b).trans size)
  let f (p : ShiftCell x) : Fin (k+1) := ⟨L.val p-1,by have := L.property.bounds p; omega⟩
  have inj : Function.Injective f := by
    intro p q e
    have v := congrArg Fin.val e
    change L.val p-1 = L.val q-1 at v
    have := L.property.bounds p
    have := L.property.bounds q
    exact L.property.inj (by omega)
  obtain ⟨p,e⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj,by simpa using sz⟩).2 ⟨k,by omega⟩
  have v := congrArg Fin.val e
  change L.val p-1=k at v
  have := L.property.bounds p
  exact ⟨p,by omega⟩

/-- Deleting a specified removable end carrying the greatest entry is a bijection. -/
private noncomputable def removeAt {r k : ℕ} (x : Row r) (i : Fin r) (hi : IsCorner x i) :
    {L : ShiftTableaux x (k+1) // L.val (endCell x i hi.1)=k+1} ≃ ShiftTableaux (shorten x i) k := by
  classical
  let v := endCell x i hi.1
  let incl := includeCell x i
  have exclude (p : ShiftCell (shorten x i)) : incl p ≠ v := (in_shorter x i hi.1 (incl p)).1 p.property.2
  let back (p : ShiftCell x) (h : p≠v) : ShiftCell (shorten x i) := ⟨p.val,p.property.1,(in_shorter x i hi.1 p).2 h⟩
  let ext (M : ShiftCell (shorten x i) → ℕ) (p : ShiftCell x) := if h : p=v then k+1 else M (back p h)
  have sink := (sink_iff v).2 ⟨by change i.val+x i-1+1=i.val+x i; have := hi.1; omega,hi⟩
  refine ⟨fun L => ⟨fun p => L.val.val (incl p),?_⟩,fun M => ⟨⟨ext M.val,?_⟩,by simp [ext,v]⟩,?_,?_⟩
  · refine ⟨fun p => ⟨(L.val.property.bounds _).1,?_⟩,?_,fun p q e => L.val.property.inc (incl p) (incl q) e⟩
    · have le := (L.val.property.bounds (incl p)).2
      have ne : L.val.val (incl p) ≠ L.val.val v := fun e => exclude p (L.val.property.inj e)
      have eq : L.val.val v=k+1 := L.property
      omega
    · intro p q e
      exact Subtype.ext (congrArg (fun z : ShiftCell x => z.val) (L.val.property.inj e))
  · refine ⟨?_,?_,?_⟩
    · intro p
      by_cases h : p=v
      · simp [ext,h]
      · simp only [ext,dif_neg h]
        have := M.property.bounds (back p h)
        omega
    · intro p q e
      by_cases pv : p=v <;> by_cases qv : q=v
      · exact pv.trans qv.symm
      · simp only [ext,dif_pos pv,dif_neg qv] at e
        have := M.property.bounds (back q qv)
        omega
      · simp only [ext,dif_pos qv,dif_neg pv] at e
        have := M.property.bounds (back p pv)
        omega
      · simp only [ext,dif_neg pv,dif_neg qv] at e
        exact Subtype.ext (congrArg (fun z : ShiftCell (shorten x i) => z.val) (M.property.inj e))
    · intro p q edge
      have pv : p≠v := fun e => sink q (e ▸ edge)
      by_cases qv : q=v
      · simp only [ext,dif_neg pv,dif_pos qv]
        have := M.property.bounds (back p pv)
        omega
      · simp only [ext,dif_neg pv,dif_neg qv]
        exact M.property.inc _ _ edge
  · intro L
    apply Subtype.ext
    apply Subtype.ext
    funext p
    change ext _ p=L.val.val p
    by_cases pv : p=v
    · subst p; simpa [ext] using L.property.symm
    · simp only [ext,dif_neg pv]; rfl
  · intro M
    apply Subtype.ext
    funext p
    change ext M.val (incl p)=M.val p
    simp only [ext,dif_neg (exclude p)]
    rfl

noncomputable def tableauBranchEquiv {r k : ℕ} (x : Row r) (size : ∑ i, x i=k+1) :
    ShiftTableaux x (k+1) ≃ (i : {j // IsCorner x j}) × ShiftTableaux (shorten x i.val) k := by
  classical
  let top (L : ShiftTableaux x (k+1)) := (top_exists size L).choose
  have greatest (L : ShiftTableaux x (k+1)) : L.val (top L) = k+1 := (top_exists size L).choose_spec
  have sink (L) : ∀ q, ¬ShiftEdge (top L) q := by
    intro q e
    have := L.property.inc _ _ e
    have := L.property.bounds q
    have := greatest L
    omega
  let row (L) : {j // IsCorner x j} := ⟨(top L).val.1,((sink_iff _).1 (sink L)).2⟩
  have last (L) : top L = endCell x (row L).val (row L).property.1 := by
    apply Subtype.ext
    refine Prod.ext (by rfl) ?_
    change (top L).val.2 = (top L).val.1.val + x (top L).val.1 - 1
    have := ((sink_iff _).1 (sink L)).1
    omega
  refine (Equiv.sigmaFiberEquiv row).symm.trans (Equiv.sigmaCongrRight (fun i => ?_))
  refine Equiv.trans ?_ (removeAt x i.val i.property)
  apply Equiv.subtypeEquivRight
  intro L
  constructor
  · intro eq
    have h := last L
    rw [eq] at h
    exact h ▸ greatest L
  · intro h
    have e := L.property.inj ((greatest L).trans h.symm)
    exact Subtype.ext (congrArg (fun p : ShiftCell x => p.val.1) e)

open Classical in
theorem tableau_branch {r k : ℕ} (x : Row r) (size : ∑ i, x i=k+1) :
    shiftedCount x (k+1) = ∑ i : {j // IsCorner x j}, shiftedCount (shorten x i.val) k := by
  classical
  unfold shiftedCount
  rw [Nat.card_congr (tableauBranchEquiv x size),Nat.card_sigma]

end FixedRowTableaux
end

section
namespace FixedRowTableaux

open HookBranch

/-- Evaluate the strict shifted hook product after dropping trailing empty rows.
The empty diagram is represented by [0], whose hook value is one. -/
def hookFour (a b c d : ℕ) : ℚ :=
  if d ≠ 0 then hookValue [a,b,c,d] else
  if c ≠ 0 then hookValue [a,b,c] else
  if b ≠ 0 then hookValue [a,b] else hookValue [a]

def rowHook (x : Row 4) : ℚ := hookFour (x 0) (x 1) (x 2) (x 3)

theorem hookFour_pair {a : ℕ} (ha : 0 < a) (b : ℕ) : hookFour a b 0 0 = hookValue [a,b] := by
  cases b with
  | zero => exact (hook_trailing_zero [a] (by simpa using ha)).symm
  | succ b => rfl

theorem hookFour_triple {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℕ) :
    hookFour a b c 0 = hookValue [a,b,c] := by
  cases c with
  | zero =>
    rw [hookFour_pair ha]
    exact (hook_trailing_zero [a,b] (by simp [ha,hb])).symm
  | succ c => rfl

theorem hookFour_quad {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (d : ℕ) :
    hookFour a b c d = hookValue [a,b,c,d] := by
  cases d with
  | zero =>
    rw [hookFour_triple ha hb]
    exact (hook_trailing_zero [a,b,c] (by simp [ha,hb,hc])).symm
  | succ d => rfl

private theorem numeric_branch (a b c d : ℕ) (nonempty : 0 < a)
    (ab : 0 < b → b < a) (bc : 0 < c → c < b) (cd : 0 < d → d < c) :
    hookFour a b c d =
      (if 0 < a then hookFour (a-1) b c d else 0) +
      (if 0 < b then hookFour a (b-1) c d else 0) +
      (if 0 < c then hookFour a b (c-1) d else 0) +
      (if 0 < d then hookFour a b c (d-1) else 0) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  cases b with
  | zero =>
    have hc : c=0 := by omega
    have hd : d=0 := by omega
    subst c; subst d
    simpa [hookFour] using branch1 a
  | succ b =>
    cases c with
    | zero =>
      have hd : d=0 := by omega
      subst d
      simp only [Nat.zero_lt_succ, ↓reduceIte, lt_self_iff_false, Nat.add_one_sub_one, add_zero]
      rw [hookFour_pair (by omega) b]
      exact branch2 a b (by omega)
    | succ c =>
      cases d with
      | zero =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, lt_self_iff_false, Nat.add_one_sub_one, add_zero]
        rw [hookFour_triple (by omega) (by omega) c]
        exact branch3 a b c (by omega) (by omega)
      | succ d =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_one_sub_one]
        rw [hookFour_quad (by omega) (by omega) (by omega) d]
        exact branch4 a b c d (by omega) (by omega) (by omega)

/-- A forbidden positive decrement in a strict shape hits the next positive row. -/
theorem forbidden_tie {r : ℕ} {x : Row r} (hs : StrictRows x) (i : Fin r)
    (hp : 0 < x i) (bad : ¬IsCorner x i) :
    ∃ j : Fin r, i.val+1=j.val ∧ 0 < x j ∧ x i=x j+1 := by
  by_contra! absent
  apply bad
  refine ⟨hp,?_⟩
  intro j adj
  by_cases p : 0 < x j
  · have neq := absent j adj p
    have lt := hs i j adj p
    omega
  · omega

private theorem tie_top (t c d : ℕ) (ht : 0 < t) : hookFour t t c d=0 := by
  simp [hookFour,hookValue,normalized,skew,if_neg (Nat.ne_of_gt ht)]
private theorem tie_middle (a t d : ℕ) (ht : 0 < t) : hookFour a t t d=0 := by
  simp [hookFour,hookValue,normalized,skew,if_neg (Nat.ne_of_gt ht)]
private theorem tie_bottom (a b t : ℕ) (ht : 0 < t) : hookFour a b t t=0 := by
  simp [hookFour,hookValue,normalized,skew,if_neg (Nat.ne_of_gt ht)]

theorem forbidden_hook_zero {x : Row 4} (hs : StrictRows x) (i : Fin 4)
    (hp : 0 < x i) (bad : ¬IsCorner x i) : rowHook (shorten x i)=0 := by
  obtain ⟨j,adj,hj,eq⟩ := forbidden_tie hs i hp bad
  fin_cases i <;> fin_cases j <;> norm_num at adj
  · change x 0=x 1+1 at eq
    simpa [rowHook,shorten,eq] using tie_top (x 1) (x 2) (x 3) hj
  · change x 1=x 2+1 at eq
    simpa [rowHook,shorten,eq] using tie_middle (x 0) (x 2) (x 3) hj
  · change x 2=x 3+1 at eq
    simpa [rowHook,shorten,eq] using tie_bottom (x 0) (x 1) (x 3) hj

open Classical in
theorem rowHook_branch {x : Row 4} {k : ℕ} (hs : StrictRows x) (sz : ∑ i, x i=k+1) :
    rowHook x = ∑ i : {j // IsCorner x j}, rowHook (shorten x i.val) := by
  classical
  let f (i : Fin 4) := if 0 < x i then rowHook (shorten x i) else 0
  have ab := hs 0 1 (by decide)
  have bc := hs 1 2 (by decide)
  have cd := hs 2 3 (by decide)
  have pos : 0 < x 0 := by rw [Fin.sum_univ_four] at sz; omega
  calc
    rowHook x = ∑ i, f i := by
      rw [Fin.sum_univ_four]
      simpa [f,rowHook,shorten] using numeric_branch (x 0) (x 1) (x 2) (x 3) pos ab bc cd
    _ = _ := by
      symm
      apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
      · intro i absent
        have bad : ¬IsCorner x i := fun h => absent ⟨⟨i,h⟩,rfl⟩
        by_cases hp : 0 < x i
        · simp [f,hp,forbidden_hook_zero hs i hp bad]
        · simp [f,hp]
      · intro i
        simp [f,i.property.1]

private theorem empty_count {r : ℕ} (x : Row r) (zero : ∀ i, x i=0) :
    shiftedCount x 0=1 := by
  have empty (p : ShiftCell x) : False := by
    have lo := p.property.1
    have hi := p.property.2
    rw [zero, Nat.add_zero] at hi
    omega
  unfold shiftedCount
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨fun _ => 0,⟨fun p => (empty p).elim,fun {p} => (empty p).elim,
    fun p => (empty p).elim⟩⟩,?_⟩
  intro L
  apply Subtype.ext
  funext p
  exact (empty p).elim

private theorem shorten_size {x : Row 4} (i : Fin 4) (hp : 0 < x i) :
    (∑ j, shorten x i j) + 1 = ∑ j, x j := by
  rw [Fin.sum_univ_four,Fin.sum_univ_four]
  fin_cases i <;> simp [shorten]
  · change 0 < x 0 at hp; omega
  · change 0 < x 1 at hp; omega
  · change 0 < x 2 at hp; omega
  · change 0 < x 3 at hp; omega

/-- The shifted tableau count on every strict shape padded to four rows equals
the factorial hook product on its occupied rows. -/
theorem shiftedCount_eq_hookFour (k : ℕ) (x : Row 4) (hs : StrictRows x) (sz : ∑ i, x i=k) :
    (shiftedCount x k : ℚ) = rowHook x := by
  classical
  induction k generalizing x with
  | zero =>
    have zero (i : Fin 4) : x i=0 := by
      have bound : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
      omega
    simp [empty_count x zero,rowHook,zero,hookFour,hookValue,normalized]
  | succ k ih =>
    rw [tableau_branch x sz,rowHook_branch hs sz,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply ih
    · exact (corner_iff_strict_shorten hs i.val i.property.1).1 i.property
    · have small := shorten_size i.val i.property.1
      omega

end FixedRowTableaux
end

section
namespace A181198Reduction

open FixedRowTableaux FixedRowTableaux.HookBranch

/-- Contribution from a positive third row and a strictly shorter fourth row. -/
def hookTerm (n c d : ℕ) : ℚ := hookValue [n,n-1,c,d] * hookValue [n-d,n-c]

private def contribution (n : ℕ) (z : CutIndex n) : ℚ :=
  rowHook (FirstShape n z.val.1 z.val.2) * rowHook (LastShape n z.val.1 z.val.2)

open Classical in
private theorem count_eq_cut_hooks (n : ℕ) (hn : 2 ≤ n) :
    (fourRowSum n : ℚ) = ∑ z : CutIndex n, contribution n z := by
  classical
  unfold fourRowSum
  push_cast
  apply Finset.sum_congr rfl
  rintro ⟨⟨c,d⟩,good⟩ _
  unfold contribution
  apply congrArg₂ (· * ·)
  · apply shiftedCount_eq_hookFour _ _ (first_strict hn good)
    simp [Fin.sum_univ_four,FirstShape,firstSize,fourRows]
  · apply shiftedCount_eq_hookFour
    · have bounds := good.1
      have order := good.2
      change StrictRows (LastShape n c.val d.val)
      unfold LastShape
      split <;> intro i j ij jp <;> fin_cases i <;> fin_cases j <;> simp_all [fourRows] <;> omega
    · simp only [LastShape,lastSize]
      split <;> simp [Fin.sum_univ_four,fourRows]
      omega

abbrev PositiveCuts (n : ℕ) := (c : Fin (n-1)) × Fin c.val

private def decodeCut (n : ℕ) (hn : 2 ≤ n) : Option (PositiveCuts n) → CutIndex n
  | none => ⟨(⟨0,by omega⟩,⟨0,by omega⟩),by exact ⟨Nat.zero_le _,Or.inr ⟨rfl,rfl⟩⟩⟩
  | some ⟨c,d⟩ =>
    ⟨(⟨c.val,by have := c.isLt; omega⟩,⟨d.val,by have := c.isLt; have := d.isLt; omega⟩),
      by exact ⟨by change c.val ≤ n-2; have := c.isLt; omega,Or.inl d.isLt⟩⟩

private def encodeCut (n : ℕ) (hn : 2 ≤ n) (z : CutIndex n) : Option (PositiveCuts n) :=
  if eq : z.val.1.val=0 then none else some
    ⟨⟨z.val.1.val,by have := z.property.1; omega⟩,
     ⟨z.val.2.val,by have := z.property.2; change z.val.2.val < z.val.1.val; omega⟩⟩

private def cutsEquiv (n : ℕ) (hn : 2 ≤ n) : Option (PositiveCuts n) ≃ CutIndex n where
  toFun := decodeCut n hn
  invFun := encodeCut n hn
  left_inv
    | none => rfl
    | some ⟨c,d⟩ => by
      have h : c.val ≠ 0 := by have := d.isLt; omega
      simp [decodeCut,encodeCut,h]
  right_inv z := by
    rcases z with ⟨⟨c,d⟩,good⟩
    by_cases hc : c.val=0
    · have hd : d.val=0 := by have := good.2; change d.val < c.val ∨ c.val=0 ∧ d.val=0 at this; omega
      apply Subtype.ext
      exact Prod.ext (Fin.ext (by simp [encodeCut,decodeCut,hc])) (Fin.ext (by simp [encodeCut,decodeCut,hc,hd]))
    · apply Subtype.ext
      simp [encodeCut,decodeCut,hc]

private theorem cut_zero (n : ℕ) (hn : 2 ≤ n) :
    contribution n (decodeCut n hn none) = (catalan (n-1) : ℚ)^2 := by
  change hookFour n (n-1) 0 0 * hookFour n (n-1) 0 0 = _
  rw [hookFour_pair (by omega)]
  have cat := short_pair_catalan (n-1)
  rw [show n-1+1=n by omega] at cat
  rw [cat,pow_two]

private theorem cut_positive (n : ℕ) (hn : 2 ≤ n) (p : PositiveCuts n) :
    contribution n (decodeCut n hn (some p)) = hookTerm n p.1.val p.2.val := by
  rcases p with ⟨c,d⟩
  have cmax := c.isLt
  have dmax := d.isLt
  have cpos : c.val ≠ 0 := by omega
  change hookFour n (n-1) c.val d.val * rowHook (LastShape n c.val d.val) = _
  rw [hookFour_quad (by omega) (by omega) (by omega)]
  simp only [LastShape,if_neg cpos]
  change _ * hookFour (n-d.val) (n-c.val) 0 0 = _
  rw [hookFour_pair (by omega)]
  rfl

/-- Corollary 3.6 and the four-row specialization of Vera López et al.,
with its exceptional Catalan-square term. -/
theorem fourRowSum_eq_hooks (n : ℕ) (hn : 2 ≤ n) :
    (fourRowSum n : ℚ) = (catalan (n-1) : ℚ)^2 +
      ∑ c ∈ Finset.range (n-1), ∑ d ∈ Finset.range c, hookTerm n c d := by
  classical
  rw [count_eq_cut_hooks n hn]
  have e := (cutsEquiv n hn).sum_comp (contribution n)
  rw [← e,Fintype.sum_option]
  change contribution n (decodeCut n hn none) + (∑ p : PositiveCuts n, contribution n (decodeCut n hn (some p))) = _
  simp only [cut_zero n hn,cut_positive n hn]
  congr 1
  rw [Fintype.sum_sigma]
  simp only [Fin.sum_univ_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun c => ∑ d ∈ Finset.range c, hookTerm n c d) _

end A181198Reduction
end

section
namespace A181198Reduction

open FixedRowTableaux.HookBranch

def fac (n : ℕ) : ℚ := n.factorial

private theorem fac_ne (n : ℕ) : fac n ≠ 0 := by
  unfold fac
  exact_mod_cast n.factorial_ne_zero

private theorem fac_succ (n : ℕ) : fac (n+1) = (n+1 : ℚ)*fac n := by
  simp [fac,Nat.factorial_succ]

/-- Scale used in the coefficient form of the four-row sum, at width m+2. -/
def scale (m : ℕ) : ℚ := fac (m+2)*fac (m+1)*(2*m+3)*fac m^2

private theorem four_expand (a b c d : ℕ) :
    hookValue [a,b,c,d] =
      fac (a+b+c+d) / (fac a*fac b*fac c*fac d) *
      (skew a b*skew a c*skew a d*skew b c*skew b d*skew c d) := by
  simp only [hookValue,normalized,List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,add_zero,fac,div_eq_mul_inv,mul_inv_rev]
  rw [show a+(b+(c+d))=a+b+c+d by omega]
  ring

private theorem two_expand (a b : ℕ) :
    hookValue [a,b] = fac (a+b) / (fac a*fac b) * skew a b := by
  simp [hookValue,normalized,fac,div_eq_mul_inv]
  ring

private theorem choose_factors (m i : ℕ) (hi : i ≤ m) :
    (m.choose i : ℚ) =
    fac m * ((m:ℚ)+2-i) * ((m:ℚ)+1-i) / (fac i*fac (m+2-i)) := by
  have h : (m.choose i : ℚ) * fac i * fac (m-i) = fac m := by
    unfold fac
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have cast : ((m-i : ℕ) : ℚ) = (m:ℚ)-i := Nat.cast_sub hi
  apply (eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _))).2
  rw [show m+2-i=(m-i+1)+1 by omega,fac_succ (m-i+1),fac_succ (m-i)]
  push_cast
  rw [cast]
  linear_combination (norm := ring) ((m:ℚ)+2-i)*((m:ℚ)+1-i)*h

def cutKernel (m c d : ℕ) : ℚ :=
  fac (2*m+3+(c+d)) * fac (2*m+3-(c+d)) / (c+d : ℚ) *
  (m.choose c : ℚ)*(m.choose d : ℚ) * ((c:ℚ)-d)^2 /
  (((m:ℚ)+c+1)*((m:ℚ)+d+1)*((m:ℚ)+c+2)*((m:ℚ)+d+2))

theorem scale_hookTerm (m c d : ℕ) (hc : c ≤ m) (hd : d < c) :
    scale m * hookTerm (m+2) c d = cutKernel m c d := by
  have hdm : d ≤ m := by omega
  have unit : 0 < c+d := by omega
  have ht : 0 < 2*m+4-(c+d) := by omega
  have fc : ((m+2-c : ℕ) : ℚ) = (m:ℚ)+2-c := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have fd : ((m+2-d : ℕ) : ℚ) = (m:ℚ)+2-d := by rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have last : fac ((m+2-d)+(m+2-c)) =
      (2*(m:ℚ)+4-(c+d))*fac (2*m+3-(c+d)) := by
    rw [show (m+2-d)+(m+2-c)=(2*m+3-(c+d))+1 by omega,fac_succ,Nat.cast_sub (by omega)]
    push_cast
    ring
  have factor : 2*(m:ℚ)+4-(c+d) ≠ 0 := by
    have : (c:ℚ) ≤ m := by exact_mod_cast hc
    have : (d:ℚ) ≤ m := by exact_mod_cast hdm
    linarith
  have s : (c:ℚ)+d ≠ 0 := by exact_mod_cast (Nat.ne_of_gt unit)
  rw [hookTerm,four_expand,two_expand,show m+2-1=m+1 by omega,
    show (m+2)+(m+1)+c+d=2*m+3+(c+d) by omega,last]
  unfold scale cutKernel skew
  rw [choose_factors m c hc,choose_factors m d hdm,fc,fd]
  push_cast
  have sum1 : (m:ℚ)+2 + (m+1) = 2*m+3 := by ring
  have sum2 : (m:ℚ)+2-d+(m+2-c) = 2*m+4-(c+d) := by ring
  rw [sum1,sum2]
  field_simp [fac_ne,factor,s]
  ring

end A181198Reduction
end

section
namespace A181198Reduction

/-- Binomial convolution with one denominator, for the two moments j=0,1. -/
def moment (m s j : ℕ) : ℚ :=
  ∑ c ∈ Finset.range (s+1),
    (m.choose c : ℚ) * (m.choose (s-c) : ℚ) / ((m:ℚ)+c+1+j)

def rankWeight (m s : ℕ) : ℚ := fac (2*m+2+s)*fac (2*m+3-s)/s

def rankTerm (m s : ℕ) : ℚ :=
  rankWeight m s * (((s:ℚ)+2*m+2)*moment m s 0 - ((s:ℚ)+2*m+4)*moment m s 1)

private def oriented (m c d : ℕ) : ℚ :=
  rankWeight m (c+d) * ((m.choose c : ℚ)*(m.choose d : ℚ)) *
    ((((c+d:ℕ):ℚ)+2*m+2)/((m:ℚ)+c+1) - (((c+d:ℕ):ℚ)+2*m+4)/((m:ℚ)+c+2))

private theorem split_kernel (m c d : ℕ) (hd : d < c) :
    cutKernel m c d = oriented m c d + oriented m d c := by
  have pos : (c:ℚ)+d ≠ 0 := by exact_mod_cast (show c+d ≠ 0 by omega)
  unfold cutKernel oriented rankWeight
  rw [Nat.add_comm d c,show 2*m+3+(c+d)=(2*m+2+(c+d))+1 by omega]
  simp only [fac,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp [pos]
  ring

private theorem diag_zero (m c : ℕ) : oriented m c c = 0 := by
  unfold oriented
  push_cast
  have a : (c:ℚ)+c+2*m+2=2*((m:ℚ)+c+1) := by ring
  have b : (c:ℚ)+c+2*m+4=2*((m:ℚ)+c+2) := by ring
  rw [a,b]
  field_simp
  ring

private theorem outside_zero (m c d : ℕ) (h : m < c ∨ m < d) : oriented m c d=0 := by
  rcases h with h|h <;> simp [oriented,Nat.choose_eq_zero_of_lt h]

private theorem triangular_sum (M : ℕ) (f : ℕ → ℕ → ℚ) (diag : ∀ c, f c c=0) :
    ∑ c ∈ Finset.range M, ∑ d ∈ Finset.range M, f c d =
    ∑ c ∈ Finset.range M, ∑ d ∈ Finset.range c, (f c d+f d c) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ (f := fun c => ∑ d ∈ Finset.range (M+1), f c d),
        Finset.sum_range_succ (f := fun c => ∑ d ∈ Finset.range c, (f c d+f d c))]
    simp_rw [Finset.sum_range_succ (f := fun d => f _ d)]
    rw [Finset.sum_add_distrib,ih,diag,add_zero,Finset.sum_add_distrib]
    ring

private theorem group_square (m : ℕ) (f : ℕ→ℕ→ℚ) (outside : ∀ c d, m < c ∨ m < d → f c d=0) :
    ∑ c ∈ Finset.range (m+1), ∑ d ∈ Finset.range (m+1), f c d =
      ∑ s ∈ Finset.range (2*m+1), ∑ c ∈ Finset.range (s+1), f c (s-c) := by
  classical
  let sq := (Finset.range (m+1)) ×ˢ (Finset.range (m+1))
  let total (p : ℕ×ℕ) := p.1+p.2
  have inside (p : ℕ×ℕ) (h : p∈sq) : total p ∈ Finset.range (2*m+1) := by
    simp only [sq,Finset.mem_product,Finset.mem_range] at h
    simp only [total,Finset.mem_range]
    omega
  rw [← Finset.sum_product']
  change (∑ p ∈ sq, f p.1 p.2) = _
  rw [← Finset.sum_fiberwise_of_maps_to inside]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p => f p.1 p.2)]
  apply Finset.sum_subset_zero_on_sdiff
  · intro p hp
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (Finset.mem_filter.mp hp).2
  · intro p hp
    obtain ⟨diag,notmem⟩ := Finset.mem_sdiff.mp hp
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp diag
    apply outside
    by_contra! h
    apply notmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩,e⟩
  · intros; rfl

private theorem on_rank (m s : ℕ) :
    (∑ c ∈ Finset.range (s+1), oriented m c (s-c)) = rankTerm m s := by
  unfold rankTerm moment
  simp only [Finset.mul_sum,mul_sub]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c hc
  have le : c ≤ s := by have := Finset.mem_range.mp hc; omega
  simp only [oriented,Nat.add_sub_of_le le,Nat.cast_zero,Nat.cast_one,add_zero]
  rw [show (m:ℚ)+c+1+1=m+c+2 by ring]
  ring

/-- The Catalan square is kept separate, and the two orientations at rank zero have weight zero. -/
theorem scaled_fourRowSum (m : ℕ) :
    scale m*(FixedRowTableaux.fourRowSum (m+2) : ℚ) =
      scale m*(catalan (m+1):ℚ)^2 + ∑ s ∈ Finset.range (2*m+1), rankTerm m s := by
  rw [fourRowSum_eq_hooks _ (by omega)]
  simp only [show m+2-1=m+1 by omega,mul_add]
  congr 1
  rw [Finset.mul_sum]
  calc
    _ = ∑ c ∈ Finset.range (m+1), ∑ d ∈ Finset.range c, (oriented m c d+oriented m d c) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      have hc' := Finset.mem_range.mp hc
      have hd' := Finset.mem_range.mp hd
      rw [scale_hookTerm _ _ _ (by omega) hd',split_kernel _ _ _ hd']
    _ = _ := by
      rw [← triangular_sum (m+1) (oriented m) (diag_zero m),group_square m (oriented m) (outside_zero m)]
      simp_rw [on_rank]

end A181198Reduction
end

section
namespace A181198Reduction

open Polynomial
open scoped Polynomial

/-- The antiderivative coefficients occurring in the binomial convolution. -/
private noncomputable def raw (m j : ℕ) : ℚ[X] := ∑ i ∈ Finset.range (m+1),
  monomial i ((m.choose i : ℚ)/((m:ℚ)+i+1+j))

private noncomputable def B : ℚ[X] := 1+X
private noncomputable def gen (m j : ℕ) : ℚ[X] := raw m j * B^m

private theorem raw_coeff (m j i : ℕ) :
    (raw m j).coeff i = (m.choose i : ℚ)/((m:ℚ)+i+1+j) := by
  classical
  simp only [raw,finsetSum_coeff,coeff_monomial]
  by_cases le : i ≤ m
  · simp [Finset.sum_ite_eq',Finset.mem_range,show i < m+1 by omega]
  · have out : ¬i < m+1 := by omega
    have z : m.choose i=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [Finset.sum_ite_eq',Finset.mem_range,out,z]

private theorem gen_coeff (m s j : ℕ) : (gen m j).coeff s = moment m s j := by
  rw [gen,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold moment
  apply Finset.sum_congr rfl
  intro c _
  simp only [B,raw_coeff,coeff_one_add_X_pow]
  ring

private theorem euler_coeff (p : ℚ[X]) (s : ℕ) :
    (X*p.derivative).coeff s = (s:ℚ)*p.coeff s := by
  cases s with
  | zero => simp
  | succ s => rw [coeff_X_mul,coeff_derivative,mul_comm,Nat.cast_succ]

private theorem raw_ode (m : ℕ) :
    C ((m:ℚ)+1)*raw m 0 + X*(raw m 0).derivative = B^m := by
  ext s
  rw [coeff_add,coeff_C_mul,euler_coeff,B,coeff_one_add_X_pow,raw_coeff]
  simp only [Nat.cast_zero,add_zero]
  field_simp
  ring

private theorem binomial_derivative (m : ℕ) :
    B*(B^m).derivative = C (m:ℚ)*B^m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow_succ,pow_succ]
    simp [B]
    ring

/-- The first-order coefficient equation at the positive rank s+1. -/
theorem moment_rank_step (m s : ℕ) :
    ((s:ℚ)+1+m+1)*moment m (s+1) 0 + (s+1)*moment m s 0 =
      ((2*m+1).choose (s+1):ℚ) := by
  let P := gen m 0
  have ode : C ((m:ℚ)+1)*P + X*P + X*P.derivative + X*(X*P.derivative) = B^(2*m+1) := by
    rw [show 2*m+1=m+(m+1) by omega,pow_add,pow_succ]
    dsimp only [P,gen]
    rw [derivative_mul]
    have hb := binomial_derivative m
    have hr := raw_ode m
    rw [map_add,map_one] at hr ⊢
    unfold B at *
    linear_combination (norm := ring) (1+X)*((1+X)^m)*hr + X*(raw m 0)*hb
  have e := congrArg (fun p : ℚ[X] => p.coeff (s+1)) ode
  simp only [coeff_add,coeff_C_mul,coeff_X_mul,euler_coeff,coeff_derivative,
    P,gen_coeff,B,coeff_one_add_X_pow] at e
  linear_combination (norm := ring) e

private theorem adjacent_choose (m s : ℕ) :
    ((m:ℚ)+1)*(m.choose s : ℚ) = ((m+1).choose (s+1):ℚ)*((s:ℚ)+1) := by
  exact_mod_cast Nat.add_one_mul_choose_eq m s

private theorem raw_second (m : ℕ) :
    C ((m:ℚ)+1)*(raw m 0 + C 2*(X*raw m 1)) = B^(m+1) := by
  ext s
  cases s with
  | zero => simp [raw_coeff,B,coeff_one_add_X_pow,show (m:ℚ)+1≠0 by positivity]
  | succ s =>
    simp only [coeff_C_mul,coeff_add,coeff_X_mul,raw_coeff,B,coeff_one_add_X_pow,
      Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
    rw [show (m:ℚ)+(s+1)+1=m+s+1+1 by ring]
    field_simp
    have h := adjacent_choose m s
    rw [Nat.choose_succ_succ,Nat.cast_add] at h ⊢
    linear_combination (norm := ring) h

private theorem raw_next (m : ℕ) :
    C (2*(2*(m:ℚ)+3))*(X*raw (m+1) 0) =
    B^(m+1) + C 2*(X*B^(m+1)) - C ((m:ℚ)+1)*raw m 0 := by
  ext s
  cases s with
  | zero => simp [raw_coeff,B,coeff_one_add_X_pow,show (m:ℚ)+1≠0 by positivity]
  | succ s =>
    simp only [coeff_sub,coeff_add,coeff_C_mul,coeff_X_mul,raw_coeff,B,coeff_one_add_X_pow,
      Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
    rw [show (m:ℚ)+1+s+1=m+(s+1)+1 by ring]
    field_simp
    have h := adjacent_choose m s
    have g := adjacent_choose (m+1) s
    rw [Nat.cast_succ,Nat.choose_succ_succ,Nat.cast_add] at g
    rw [Nat.choose_succ_succ,Nat.cast_add] at h g ⊢
    linear_combination (norm := ring) 2*g - h

/-- Eliminate the second moment. Its index is s, while the first moment has index s+1. -/
theorem moment_second (m s : ℕ) :
    ((m:ℚ)+1)*(moment m (s+1) 0 + 2*moment m s 1) = ((2*m+1).choose (s+1):ℚ) := by
  have e := congrArg (fun p : ℚ[X] => p*B^m) (raw_second m)
  have p : C ((m:ℚ)+1)*(gen m 0 + C 2*(X*gen m 1)) = B^(2*m+1) := by
    rw [show 2*m+1=(m+1)+m by omega,pow_add]
    unfold gen
    linear_combination (norm := ring) e
  have h := congrArg (fun p : ℚ[X] => p.coeff (s+1)) p
  simpa only [coeff_C_mul,coeff_add,coeff_X_mul,gen_coeff,B,coeff_one_add_X_pow] using h

/-- Move from width m to width m+1. All indices may lie outside the polynomial's support. -/
theorem moment_width_step (m s : ℕ) :
    2*(2*(m:ℚ)+3)*moment (m+1) s 0 =
      ((2*m+2).choose (s+1):ℚ) + 2*((2*m+2).choose s:ℚ) -
      ((m:ℚ)+1)*(moment m (s+1) 0 + moment m s 0) := by
  have e := congrArg (fun p : ℚ[X] => p*B^(m+1)) (raw_next m)
  have p : C (2*(2*(m:ℚ)+3))*(X*gen (m+1) 0) =
      B^(2*m+2)+C 2*(X*B^(2*m+2)) - C ((m:ℚ)+1)*(gen m 0 + X*gen m 0) := by
    rw [show 2*m+2=(m+1)+(m+1) by omega,pow_add]
    unfold gen
    rw [pow_succ B m] at e ⊢
    unfold B at *
    linear_combination (norm := ring) e
  have h := congrArg (fun p : ℚ[X] => p.coeff (s+1)) p
  simpa only [coeff_sub,coeff_add,coeff_C_mul,coeff_X_mul,gen_coeff,B,coeff_one_add_X_pow] using h

end A181198Reduction
end

section
namespace A181198Reduction

/-- Constant part of a width shift after eliminating the first moment of that width. -/
def binPart (m : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | j+1, s =>
    (((2*(m+j)+2).choose (s+1) : ℚ) + 2*((2*(m+j)+2).choose s : ℚ) -
      ((m+j:ℕ)+1:ℚ)*(binPart m j s + binPart m j (s+1))) / (2*(2*(m+j:ℕ)+3:ℚ))

def shiftFactor (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 => -((m+j:ℕ)+1:ℚ) / (2*(2*(m+j:ℕ)+3:ℚ)) * shiftFactor m j

/-- Repeated adjacent sums of the base-width moment. -/
def adjacentSum (m : ℕ) : ℕ → ℕ → ℚ
  | 0, s => moment m s 0
  | j+1, s => adjacentSum m j s + adjacentSum m j (s+1)

theorem moment_transport (m j s : ℕ) :
    moment (m+j) s 0 = binPart m j s + shiftFactor m j * adjacentSum m j s := by
  induction j generalizing s with
  | zero => simp [binPart,shiftFactor,adjacentSum]
  | succ j ih =>
    have eq := moment_width_step (m+j) s
    have pos : (2*(2*(m+j:ℕ)+3:ℚ)) ≠ 0 := by positivity
    rw [Nat.add_succ]
    calc
      moment (m+j+1) s 0 = _ := (eq_div_iff pos).mpr ((mul_comm _ _).trans eq)
      _ = _ := by rw [ih s,ih (s+1)]; simp only [binPart,shiftFactor,adjacentSum]; ring

private theorem second_as_first (m s : ℕ) :
    moment m s 1 = (((2*m+1).choose (s+1):ℚ)/((m:ℚ)+1)-moment m (s+1) 0)/2 := by
  have h := moment_second m s
  field_simp
  linear_combination (norm := ring) h

def binRank (m j s : ℕ) : ℚ :=
  ((s:ℚ)+2*(m+j:ℕ)+2)*binPart m j s +
  (((s:ℚ)+2*(m+j:ℕ)+4)/2) *
    (binPart m j (s+1)-((2*(m+j)+1).choose (s+1):ℚ)/((m+j:ℕ)+1:ℚ))

theorem rank_transport (m j s : ℕ) :
    rankTerm (m+j) s = rankWeight (m+j) s * (binRank m j s +
      shiftFactor m j * (((s:ℚ)+2*(m+j:ℕ)+2)*adjacentSum m j s +
                        (((s:ℚ)+2*(m+j:ℕ)+4)/2)*adjacentSum m j (s+1))) := by
  rw [rankTerm,second_as_first,moment_transport m j s,moment_transport m j (s+1)]
  unfold binRank
  ring

theorem moment_outside (m s t : ℕ) (out : 2*m < s) : moment m s t=0 := by
  unfold moment
  apply Finset.sum_eq_zero
  intro c hc
  by_cases left : m < c
  · simp [Nat.choose_eq_zero_of_lt left]
  · have right : m < s-c := by omega
    simp [Nat.choose_eq_zero_of_lt right]

private theorem adjacent_outside (m j s : ℕ) (out : 2*m < s) : adjacentSum m j s=0 := by
  induction j generalizing s with
  | zero => exact moment_outside m s 0 out
  | succ j ih => simp [adjacentSum,ih s out,ih (s+1) (by omega)]

/-- All ranks above the base support are carried by the binomial part, including
the extra ranks at the upper boundary of each shifted width. -/
theorem rank_above_base (m j s : ℕ) (out : 2*m < s) :
    rankTerm (m+j) s = rankWeight (m+j) s * binRank m j s := by
  rw [rank_transport,adjacent_outside m j s out,adjacent_outside m j (s+1) (by omega)]
  ring

end A181198Reduction
end

section
namespace A181198Reduction

/-- The step ratio with the factors retained on opposite sides, so that neither
a reciprocal rank nor a negative factorial argument enters the endpoint proof. -/
private theorem weight_step (m s : ℕ) (pos : 0 < s) (hi : s ≤ 2*m+2) :
    ((s:ℚ)+1)*rankWeight m (s+1)*(2*(m:ℚ)+3-s) =
      (s:ℚ)*rankWeight m s*(2*(m:ℚ)+3+s) := by
  unfold rankWeight
  have same : 2*m+3-s = (2*m+3-(s+1))+1 := by omega
  rw [show 2*m+2+(s+1)=(2*m+2+s)+1 by omega,same]
  simp only [fac,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp [show (s:ℚ)≠0 by exact_mod_cast (Nat.ne_of_gt pos)]
  ring

def flux (m : ℕ) (r : ℕ→ℚ) (s : ℕ) : ℚ :=
  s*rankWeight m s*(2*(m:ℚ)+4-s)*r s*moment m (s-1) 0

def adjoint (m : ℕ) (r : ℕ→ℚ) (s : ℕ) : ℚ :=
  ((s:ℚ)+m+1)*(2*(m:ℚ)+4-s)*r s + s*((s:ℚ)+2*m+3)*r (s+1)

/-- Summation by parts for the actual binomial convolution at all positive
interior indices, for an arbitrary rational-valued certificate. -/
theorem weighted_adjoint (m s : ℕ) (pos : 0 < s) (hi : s ≤ 2*m+2) (r : ℕ→ℚ) :
    rankWeight m s * adjoint m r s * moment m s 0 =
      rankWeight m s*(2*(m:ℚ)+4-s)*r s*((2*m+1).choose s:ℚ) + flux m r (s+1) - flux m r s := by
  have e := moment_rank_step m (s-1)
  have hp : s-1+1=s := by omega
  rw [hp,Nat.cast_sub (by omega),Nat.cast_one] at e
  have w := weight_step m s pos hi
  simp only [adjoint,flux,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  linear_combination (norm := ring)
    (rankWeight m s*(2*(m:ℚ)+4-s)*r s)*e -
    r (s+1)*moment m s 0*w

private theorem diagonal_choose (a s : ℕ) :
    ((a+s+1).choose (s+1):ℚ)*((s:ℚ)+1) =
      ((a+s).choose s:ℚ)*((a:ℚ)+s+1) := by
  have h := Nat.add_one_mul_choose_eq (a+s) s
  exact_mod_cast h.symm.trans (Nat.mul_comm _ _)

def binFlux (m : ℕ) (z : ℕ→ℚ) (s : ℕ) : ℚ :=
  fac (2*m+1)*fac (2*m+2)*((2*m+2+s).choose s:ℚ)*z s

/-- Telescope the binomial remainder against its diagonal binomial coefficient. -/
theorem binomial_flux_step (m s : ℕ) (z : ℕ→ℚ) :
    fac (2*m+1)*fac (2*m+2)*((2*m+2+s).choose s:ℚ)*
      ((((s:ℚ)+2*m+3)/((s:ℚ)+1))*z (s+1)-z s) = binFlux m z (s+1)-binFlux m z s := by
  have e := diagonal_choose (2*m+2) s
  push_cast at e
  unfold binFlux
  rw [show 2*m+2+(s+1)=2*m+2+s+1 by omega]
  field_simp
  linear_combination (norm := ring) -fac (2*m+1)*fac (2*m+2)*z (s+1)*e

end A181198Reduction
end

section
namespace A181198Reduction

/-- The ratio (a+k)!/a!, defined also when k=0. -/
def factorialRise (a k : ℕ) : ℚ := (a+1).ascFactorial k

private theorem rise_ne (a k : ℕ) : factorialRise a k ≠ 0 := by
  unfold factorialRise
  exact_mod_cast (Nat.ne_of_gt (Nat.ascFactorial_pos a k))

private theorem facNZ (a : ℕ) : fac a ≠ 0 := by unfold fac; exact_mod_cast a.factorial_ne_zero

private theorem fac_add (a k : ℕ) : fac (a+k) = fac a * factorialRise a k := by
  unfold fac factorialRise
  exact_mod_cast (a.factorial_mul_ascFactorial k).symm

private theorem choose_quotient (a s : ℕ) (h : s ≤ a) :
    (a.choose s : ℚ) = fac a / (fac s*fac (a-s)) := by
  apply (eq_div_iff (mul_ne_zero (facNZ _) (facNZ _))).2
  rw [← mul_assoc]
  unfold fac
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

/-- This ratio handles a numerator factorial that moves backwards by one
in the unshifted-width, one-rank-back term. -/
def factorialRatio (a j b : ℕ) : ℚ :=
  if b ≤ j then factorialRise a (j-b) else (factorialRise (a+j-b) (b-j))⁻¹

private theorem fac_ratio (a j b : ℕ) (h : b ≤ a+j) :
    fac (a+j-b) = fac a * factorialRatio a j b := by
  unfold factorialRatio
  split
  · rename_i le
    rw [show a+j-b=a+(j-b) by omega,fac_add]
  · rename_i lt
    have e := fac_add (a+j-b) (b-j)
    rw [show a+j-b+(b-j)=a by omega] at e
    rw [e]
    field_simp [rise_ne]

def shiftedWeightRatio (m s j b : ℕ) : ℚ :=
  (s:ℚ)/(s-b:ℕ) * factorialRatio (2*m+2+s) (2*j) b *
    factorialRise (2*m+3-s) (2*j+b)

theorem rankWeight_shift (m s j b : ℕ) (pos : b < s) (upper : s ≤ 2*m+3) :
    rankWeight (m+j) (s-b) = rankWeight m s * shiftedWeightRatio m s j b := by
  have hs : (s:ℚ)≠0 := by exact_mod_cast (show s≠0 by omega)
  unfold rankWeight shiftedWeightRatio
  rw [show 2*(m+j)+2+(s-b)=(2*m+2+s)+2*j-b by omega,fac_ratio _ _ _ (by omega)]
  rw [show 2*(m+j)+3-(s-b)=(2*m+3-s)+(2*j+b) by omega,fac_add (2*m+3-s) (2*j+b)]
  field_simp [hs]

/-- Shift both indices of a binomial coefficient. If the new lower index
exceeds the new upper index, the descending factorial gives zero. -/
def shiftedChooseRatio (N s δ e : ℕ) : ℚ :=
  factorialRise N δ / factorialRise s e *
    (if e ≤ δ then (factorialRise (N-s) (δ-e))⁻¹ else ((N-s).descFactorial (e-δ) : ℚ))

theorem choose_shift (N s δ e : ℕ) (inside : s ≤ N) :
    ((N+δ).choose (s+e):ℚ) = (N.choose s:ℚ)*shiftedChooseRatio N s δ e := by
  unfold shiftedChooseRatio
  by_cases target : s+e ≤ N+δ
  · rw [choose_quotient _ _ target,choose_quotient _ _ inside,fac_add N δ,fac_add s e]
    split
    · rename_i h
      rw [show N+δ-(s+e)=(N-s)+(δ-e) by omega,fac_add]
      ring
    · rename_i h
      have cancel : fac (N-s) = fac (N+δ-(s+e))*((N-s).descFactorial (e-δ) : ℚ) := by
        rw [show N+δ-(s+e)=(N-s)-(e-δ) by omega]
        unfold fac
        exact_mod_cast (Nat.factorial_mul_descFactorial (show e-δ ≤ N-s by omega)).symm
      have nz : ((N-s).descFactorial (e-δ) : ℚ) ≠ 0 := by
        exact_mod_cast (fun h0 => (by have := Nat.descFactorial_eq_zero_iff_lt.mp h0; omega : False))
      rw [cancel]
      field_simp [facNZ,rise_ne,nz]
  · have excess : N-s < e-δ := by omega
    have z := Nat.descFactorial_eq_zero_iff_lt.mpr excess
    simp [Nat.choose_eq_zero_of_lt (show N+δ < s+e by omega),show ¬e ≤ δ by omega,z]

/-- Normalizing the ordinary binomial factor leaves the diagonal binomial of
the second telescoping difference and two complementary linear factors. -/
theorem weight_choose (m s : ℕ) (inside : s ≤ 2*m+1) :
    rankWeight m s * ((2*m+1).choose s : ℚ) =
      fac (2*m+1)*fac (2*m+2)*((2*m+2+s).choose s : ℚ) *
        ((2*(m:ℚ)+3-s)*(2*(m:ℚ)+2-s)/s) := by
  unfold rankWeight
  rw [choose_quotient _ _ inside,choose_quotient _ _ (by omega)]
  rw [show 2*m+2+s-s=2*m+2 by omega,
    show 2*m+3-s=(2*m+1-s)+2 by omega,fac_add (2*m+1-s) 2]
  have comp : ((2*m+1-s:ℕ):ℚ)=2*(m:ℚ)+1-s := by
    rw [Nat.cast_sub inside]
    push_cast
    ring
  simp only [factorialRise,Nat.ascFactorial_succ,Nat.ascFactorial_zero,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  rw [comp]
  field_simp [facNZ]
  ring

end A181198Reduction
end

section
namespace A181198Reduction

/-- The part independent of the base moment, divided by the binomial at the
base index. The offset is retained even when the numerator binomial is zero. -/
def normalizedPart (m s : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | j+1, e =>
    (shiftedChooseRatio (2*m+1) s (2*j+1) (e+1) +
      2*shiftedChooseRatio (2*m+1) s (2*j+1) e -
      ((m+j:ℕ)+1:ℚ)*(normalizedPart m s j e + normalizedPart m s j (e+1))) /
      (2*(2*(m+j:ℕ)+3:ℚ))

theorem binPart_eq_normalized (m s j e : ℕ) (inside : s ≤ 2*m+1) :
    binPart m j (s+e) = ((2*m+1).choose s : ℚ)*normalizedPart m s j e := by
  induction j generalizing e with
  | zero => simp [binPart,normalizedPart]
  | succ j ih =>
    simp only [binPart,normalizedPart]
    rw [show 2*(m+j)+2=(2*m+1)+(2*j+1) by omega, Nat.add_assoc s e 1,
      choose_shift _ _ _ _ inside,choose_shift _ _ _ _ inside,ih e,ih (e+1)]
    ring

def normalizedRank (m j s : ℕ) : ℚ :=
  ((s:ℚ)+2*(m+j:ℕ)+2)*normalizedPart m s j 0 +
    (((s:ℚ)+2*(m+j:ℕ)+4)/2)*
      (normalizedPart m s j 1-shiftedChooseRatio (2*m+1) s (2*j) 1 / ((m+j:ℕ)+1:ℚ))

theorem binRank_eq_normalized (m j s : ℕ) (inside : s ≤ 2*m+1) :
    binRank m j s = ((2*m+1).choose s : ℚ)*normalizedRank m j s := by
  unfold binRank normalizedRank
  rw [show 2*(m+j)+1=2*m+1+2*j by omega,choose_shift _ _ _ _ inside,
    binPart_eq_normalized m s j 1 inside]
  have eq := binPart_eq_normalized m s j 0 inside
  rw [Nat.add_zero] at eq
  rw [eq]
  ring

/-- On the common positive ranks all shifted binomial-only terms normalize
without assuming that their shifted binomial numerators are positive. -/
theorem normalized_binomial_term (m j s : ℕ) (pos : 0 < s) (inside : s ≤ 2*m+1) :
    rankWeight (m+j) s * binRank m j s =
      (rankWeight m s * ((2*m+1).choose s : ℚ)) *
      (shiftedWeightRatio m s j 0 * normalizedRank m j s) := by
  have h := rankWeight_shift m s j 0 pos (by omega)
  simp only [Nat.sub_zero] at h
  rw [h,binRank_eq_normalized m j s inside]
  ring

end A181198Reduction
end

section
/-! Generated from the exact v1.68.0 certificate by generate_certificate.py. -/
namespace A181198Reduction.Certificate

def common (m : ℚ) : ℚ := m*(3*m+10)*(3*m+11)*(34*m^3+235*m^2+530*m+389)
def widthDen (m : ℚ) : ℚ := 3*common m
def middleDen (m s : ℚ) : ℚ := 12*common m*(2*m+3)*(2*m+5)*(s-3)*(s-2)*(2*m+s+2)
def rDen (m s : ℚ) : ℚ := middleDen m s*(m+4)
def zDen (m s : ℚ) : ℚ := middleDen m s*(m+3)*(m+4)^2*(s-1)*(s+1)*(s+2)

def x0Num (m : ℚ) : ℚ :=
  ((-14529715200)
    + m*((-94557657600)
    + m*((-281826787968)
    + m*((-510336339904)
    + m*((-627732780064)
    + m*((-555200195760)
    + m*((-364334009216)
    + m*((-180299082176)
    + m*((-67648060224)
    + m*((-19158582800)
    + m*((-4033297952)
    + m*((-612288192)
    + m*((-63385984)
    + m*((-4006912)
    + m*(-116736)))))))))))))))

def x0 (m : ℚ) : ℚ := x0Num m / widthDen m

theorem x0_denominator (m : ℚ) :
  (m*(128370
    + m*(248421
    + m*(188223
    + m*(69945
    + m*(12771
    + m*918)))))) = widthDen m := by
  unfold widthDen common
  ring

def x1Num (m : ℚ) : ℚ :=
  ((-145297152)
    + m*((-526261680)
    + m*((-849751512)
    + m*((-805270276)
    + m*((-495845898)
    + m*((-207243580)
    + m*((-59533640)
    + m*((-11605144)
    + m*((-1469150)
    + m*((-109080)
    + m*(-3608)))))))))))

def x1 (m : ℚ) : ℚ := x1Num m / widthDen m

theorem x1_denominator (m : ℚ) :
  (m*(128370
    + m*(248421
    + m*(188223
    + m*(69945
    + m*(12771
    + m*918)))))) = widthDen m := by
  unfold widthDen common
  ring

def rNum (m s : ℚ) : ℚ :=
  (((-4184557977600) + s*((-7166885806080) + s*(4729214730240 + s*(159227228160 + s*((-294376642560) + s*(1291530240 + s*3228825600))))))
    + m*(((-45747039098880) + s*((-47896953167232) + s*(37131895495584 + s*(576987069456 + s*((-2356774731688) + s*(49825070420 + s*(30593677568 + s*((-1474867048) + s*((-45917560) + s*7787780)))))))))
    + m*(((-214766186144256) + s*((-141696832590720) + s*(134623243223328 + s*((-1252825468672) + s*((-8236663189144) + s*(299839833840 + s*(104722833976 + s*((-7312148248) + s*((-159139008) + s*31373864)))))))))
    + m*(((-593416236734208) + s*((-238935995481120) + s*(298221797171576 + s*((-11226854158132) + s*((-16897619535366) + s*(848134228643 + s*(191821976688 + s*((-16044660486) + s*((-217027042) + s*54478839)))))))))
    + m*(((-1098451753048704) + s*((-238205529546080) + s*(450706023736120 + s*((-30397189560672) + s*((-22939577839938) + s*(1432758142464 + s*(218141225218 + s*((-20598305378) + s*((-135936536) + s*53760354)))))))))
    + m*(((-1459373352480960) + s*((-108869882052832) + s*(491778952011768 + s*((-48043876889532) + s*((-21933018177272) + s*(1604828312880 + s*(165183081836 + s*((-17213755708) + s*((-17773668) + s*33336384)))))))))
    + m*(((-1449868480325184) + s*(56443527464560 + s*(399920010332760 + s*((-51286118655140) + s*((-15297110545844) + s*(1259446805154 + s*(85962251048 + s*((-9843541940) + s*(31307964 + s*13505598)))))))))
    + m*(((-1104868026341760) + s*(146207155390144 + s*(246557073133160 + s*((-39380162665156) + s*((-7931388451966) + s*(713673295057 + s*(30884349532 + s*((-3934271462) + s*(23852218 + s*3582217)))))))))
    + m*(((-655834590862464) + s*(138334600988464 + s*(115936560674744 + s*((-22465496382760) + s*((-3079549479346) + s*(296167012714 + s*(7465738022 + s*((-1099965506) + s*(8392260 + s*600880)))))))))
    + m*(((-305676594482880) + s*(85044297758464 + s*(41376280625400 + s*((-9676061591668) + s*((-892704932892) + s*(90146871784 + s*(1114528152 + s*((-210968256) + s*(1661236 + s*57924)))))))))
    + m*(((-112073212085568) + s*(37721925874832 + s*(10987340221496 + s*((-3161878338116) + s*((-190436614176) + s*(19901561580 + s*(73046216 + s*((-26449072) + s*(178664 + s*2448)))))))))
    + m*(((-32186397120768) + s*(12479675877024 + s*(2067040473360 + s*((-780027626856) + s*((-29011729792) + s*(3100524984 + s*((-4849184) + s*((-1951376) + s*8160))))))))
    + m*(((-7160531047296) + s*(3099922551344 + s*(239802842208 + s*((-142993383280) + s*((-2982775840) + s*(323028048 + s*((-1220576) + s*(-64192))))))))
    + m*(((-1209348296448) + s*(572138808608 + s*(6682276480 + s*((-18886796384) + s*((-184616896) + s*(20181408 + s*(-65088)))))))
    + m*(((-149870118912) + s*(76285643648 + s*((-2985707264) + s*((-1698894592) + s*((-5076736) + s*571136)))))
    + m*(((-12851533824) + s*(6955964672 + s*((-553382912) + s*((-93144832) + s*12288))))
    + m*(((-681302016) + s*(388553472 + s*((-43646976) + s*(-2348032))))
    + m*((-16822272) + s*(10035712 + s*(-1397760))))))))))))))))))))

def r (m s : ℚ) : ℚ := rNum m s / rDen m s

theorem r_denominator (m s : ℚ) :
  (m*((369705600 + s*((-123235200) + s*((-92426400) + s*30808800)))
    + m*((1571937120 + s*((-708831840) + s*((-238940280) + s*100185960)))
    + m*((2883502512 + s*((-1562283264) + s*((-219945828) + s*140105916)))
    + m*((3002675904 + s*((-1841527464) + s*((-50139396) + s*110117076)))
    + m*((1960224192 + s*((-1314110520) + s*(60529332 + s*53234940)))
    + m*((833465088 + s*((-597231336) + s*(57808428 + s*16220484)))
    + m*((231172560 + s*((-174380424) + s*(23309280 + s*3043896)))
    + m*((40388832 + s*((-31726320) + s*(5122272 + s*321840)))
    + m*((4038336 + s*((-3277152) + s*(599616 + s*14688)))
    + m*(176256 + s*((-146880) + s*29376)))))))))))) = rDen m s := by
  unfold rDen middleDen common
  ring

def zNum (m s : ℚ) : ℚ :=
  (((-10243797929164800) + s*(18106941045473280 + s*((-2085424284303360) + s*((-11004895961579520) + s*(4904556565708800 + s*(1218938491330560 + s*((-1035658726502400) + s*(119877622824960 + s*(24029658132480 + s*((-4745820119040) + s*(221958696960 + s*((-46495088640) + s*3874590720))))))))))))
    + m*(((-125897854558371840) + s*(203026953283817472 + s*((-16790825431673856) + s*((-109758512650074624) + s*(44386317556846848 + s*(11712581212078848 + s*((-9013758407770176) + s*(945761576219616 + s*(228207108349296 + s*((-45745378463184) + s*(1748020902192 + s*((-13431091152) + s*((-12334125744) + s*(627509904 + s*(113432400 + s*(-5134800))))))))))))))))
    + m*(((-725770597545197568) + s*(1092206165470930944 + s*((-71244814954489344) + s*((-524938931577051264) + s*(195438404006815680 + s*(52229105416172416 + s*((-37133591474794368) + s*(3579088520838808 + s*(958574082557964 + s*((-191012210082260) + s*(6530421945564 + s*(739975439084 + s*((-130704239004) + s*(3596592068 + s*(506305140 + s*(-21661300))))))))))))))))
    + m*(((-2620744422978631680) + s*(3736649555480411136 + s*((-219257195173130880) + s*((-1597190542313689344) + s*(556623252814309632 + s*(143963049142453120 + s*((-96307585430415880) + s*(8666355677920912 + s*(2408705069475748 + s*((-472116061401956) + s*(15272712525108 + s*(2613941850620 + s*((-375759707060) + s*(9180001268 + s*(996706916 + s*(-39845788))))))))))))))))
    + m*(((-6671957334021273600) + s*(9102414964081987584 + s*((-542286122639524608) + s*((-3460853528414566432) + s*(1147588064489035312 + s*(275318941349366384 + s*((-176351765208214640) + s*(15073915120119410 + s*(4099316668327177 + s*((-785731295285231) + s*(24880741552949 + s*(4633853492113 + s*((-598378222837) + s*(13824511027 + s*(1146139127 + s*(-42257559))))))))))))))))
    + m*(((-12769060101313895424) + s*(16773649044463377408 + s*((-1094899737734141344) + s*((-5669359404029478048) + s*(1814391746401339184 + s*(388308775718337520 + s*((-242257952662750914) + s*(19990038727426142 + s*(5049104184096572 + s*((-943270461500950) + s*(29789205710572 + s*(5246471578450 + s*((-622205279700) + s*(13708792854 + s*(857408222 + s*(-28696320))))))))))))))))
    + m*(((-19116878063717102592) + s*(24272819530370958464 + s*((-1793305737219039072) + s*((-7279736244310448432) + s*(2274009736884091608 + s*(418692442777065132 + s*((-258871326301504532) + s*(20894283936853022 + s*(4682115415653571 + s*((-850972852324313) + s*(27009011181091 + s*(4145184060939 + s*((-453538757239) + s*(9449037633 + s*(438827821 + s*(-13066893))))))))))))))))
    + m*(((-22990212800944289664) + s*(28279624277606111232 + s*((-2378502942727657664) + s*((-7501706393680815136) + s*(2305715488490744896 + s*(352689607924081128 + s*((-220144432769320218) + s*(17537147802707198 + s*(3349338600409658 + s*((-591627563140728) + s*(18862365648834 + s*(2384760296560 + s*((-240086890826) + s*(4650497992 + s*(156951016 + s*(-4047366))))))))))))))))
    + m*(((-22621511741655422592) + s*(26993390600000840512 + s*((-2567261132900471712) + s*((-6303430738953588784) + s*(1916073134907446616 + s*(234853345426287892 + s*((-151163513321588600) + s*(11937190192338458 + s*(1875133882191047 + s*((-321745139248489) + s*(10233595904471 + s*(1019828416715 + s*((-93784146075) + s*(1649444089 + s*(39247165 + s*(-843161))))))))))))))))
    + m*(((-18448901048759612160) + s*(21372462966784267008 + s*((-2272895146318014048) + s*((-4365594861947615232) + s*(1315963493468280352 + s*(124045336509565320 + s*((-84551142138256302) + s*(6618028215446282 + s*(827440067235448 + s*((-137875285013630) + s*(4321516509896 + s*(326346550498 + s*((-27087888480) + s*(419062438 + s*(6724238 + s*(-113180))))))))))))))))
    + m*(((-12583419426483142656) + s*(14159936071111193856 + s*((-1663720241656362592) + s*((-2509517437094904752) + s*(750807332718773688 + s*(51651041415293892 + s*((-38696116574555732) + s*(2989490933117794 + s*(288027159969313 + s*((-46598750891451) + s*(1414336054609 + s*(77761694369 + s*((-5720517325) + s*(74478515 + s*(751319 + s*(-8847))))))))))))))))
    + m*(((-7220968050231976704) + s*(7896497239671698560 + s*((-1013500973949810208) + s*((-1202043208414130176) + s*(356763920355500256 + s*(16598787212744504 + s*((-14502985451585686) + s*(1097073072080282 + s*(78671268388694 + s*((-12356256099096) + s*(354727764654 + s*(13561504016 + s*((-859168358) + s*(8800488 + s*(49208 + s*(-306))))))))))))))))
    + m*(((-3498320371807872768) + s*(3719561145768339328 + s*((-516196867610695392) + s*((-480355853513970928) + s*(141226715639557240 + s*(3893239642624316 + s*((-4439882849147744) + s*(325026183050588 + s*(16653991484864 + s*((-2539271773648) + s*(66808293684 + s*(1673634444 + s*((-86931520) + s*(621468 + s*1428))))))))))))))
    + m*(((-1432594336616236032) + s*(1481884715205499520 + s*((-220353856699362560) + s*((-159924735631131872) + s*(46478161469088816 + s*(552307592151496 + s*((-1103357975592824) + s*(76945405008304 + s*(2673540427656 + s*((-395886841032) + s*(9130942456 + s*(137495840 + s*((-5311032) + s*19856)))))))))))))
    + m*(((-495444652455223296) + s*(498973487275660416 + s*((-78854131172658624) + s*((-44174877514831520) + s*(12658556028604464 + s*((-8033034804144) + s*((-220256487480720) + s*(14329302263616 + s*(313843318464 + s*((-45206815344) + s*(853901744 + s*(6678656 + s*(-147920)))))))))))))
    + m*(((-144255199354571136) + s*(141582785253563264 + s*((-23603155665796896) + s*((-10049794438655328) + s*(2831459295205600 + s*((-28661553140832) + s*((-34752275925984) + s*(2050102313376 + s*(25286757408 + s*((-3561738464) + s*(48812288 + s*142848)))))))))))
    + m*(((-35166300341492352) + s*(33673076477377856 + s*((-5880957215534848) + s*((-1861841080994240) + s*(514189769354112 + s*((-8596276051328) + s*((-4229430458112) + s*(217224067200 + s*(1233028416 + s*((-172820224) + s*1284928))))))))))
    + m*(((-7117050530137344) + s*(6657128638658688 + s*((-1210016216761984) + s*((-276219810574848) + s*(74539987163520 + s*((-1531247280384) + s*((-382359192576) + s*(16041772544 + s*(25544320 + s*(-3887360))))))))))
    + m*(((-1181203415952384) + s*(1080850967880192 + s*((-203149764779520) + s*((-32012839060224) + s*(8414060533504 + s*((-182504465408) + s*((-24135442944) + s*(736523264 + s*(-157696)))))))))
    + m*(((-157975671561216) + s*(141636483928576 + s*((-27352632753152) + s*((-2790483399168) + s*(712046789632 + s*((-14397976576) + s*((-947479040) + s*15819264)))))))
    + m*(((-16598355259392) + s*(14606509469696 + s*((-2879700728832) + s*((-171905178624) + s*(42460402688 + s*((-685709312) + s*(-17374208)))))))
    + m*(((-1318569553920) + s*(1141023741952 + s*((-228147259392) + s*((-6659481600) + s*(1589489664 + s*(-15007744))))))
    + m*(((-74414014464) + s*(63449915392 + s*((-12779683840) + s*((-121016320) + s*28069888))))
    + m*(((-2657402880) + s*(2237456384 + s*((-450748416) + s*65536)))
    + m*((-45121536) + s*(37601280 + s*(-7520256)))))))))))))))))))))))))))

def z (m s : ℚ) : ℚ := zNum m s / zDen m s

theorem z_denominator (m s : ℚ) :
  (m*(((-8872934400) + s*((-1478822400) + s*(12569990400 + s*(1848528000 + s*((-4066761600) + s*((-369705600) + s*369705600))))))
    + m*(((-42902369280) + s*((-2713927680) + s*(59299534080 + s*(3392409600 + s*((-17815057920) + s*((-678481920) + s*1417893120))))))
    + m*(((-91950591168) + s*(1689618912 + s*(124591765008 + s*((-2112023640) + s*((-35054555352) + s*(422404728 + s*2413381512))))))
    + m*(((-115577131104) + s*(9697722960 + s*(154080743016 + s*((-12122153700) + s*((-40905944196) + s*(2424430740 + s*2402332284))))))
    + m*(((-94849848288) + s*(13019679360 + s*(124761289272 + s*((-16274599200) + s*((-31461185712) + s*(3254919840 + s*1549744728))))))
    + m*(((-53451652608) + s*(9688327968 + s*(69524195616 + s*((-12110409960) + s*((-16749950472) + s*(2422081992 + s*677407464))))))
    + m*(((-21137101056) + s*(4606039392 + s*(27234596640 + s*((-5757549240) + s*((-6300800664) + s*(1151509848 + s*203305080))))))
    + m*(((-5872677984) + s*(1460881296 + s*(7506406824 + s*((-1826101620) + s*((-1675118676) + s*(365220324 + s*41389836))))))
    + m*(((-1124708832) + s*(309226560 + s*(1427778168 + s*((-386533200) + s*((-308542368) + s*(77306640 + s*5473032))))))
    + m*(((-141544512) + s*(42085632 + s*(178629264 + s*((-52607040) + s*((-37509408) + s*(10521408 + s*424656))))))
    + m*(((-10544256) + s*(3338496 + s*(13239072 + s*((-4173120) + s*((-2709504) + s*(834624 + s*14688))))))
    + m*((-352512) + s*(117504 + s*(440640 + s*((-146880) + s*((-88128) + s*29376))))))))))))))))) = zDen m s := by
  unfold zDen middleDen common
  ring

theorem denominators_positive {m s : ℚ} (hm : 2 ≤ m) (hs : 4 ≤ s) :
    0 < widthDen m ∧ 0 < rDen m s ∧ 0 < zDen m s := by
  have mp : 0 < m := by linarith
  have s1 : 0 < s-1 := by linarith
  have s2 : 0 < s-2 := by linarith
  have s3 : 0 < s-3 := by linarith
  unfold widthDen rDen zDen middleDen common
  exact ⟨by positivity,by positivity,by positivity⟩

end A181198Reduction.Certificate
end

section
namespace A181198Reduction

/-- Consecutive factors starting at x. In the binomial numerator the first
factor may be negative and the product may pass through zero. -/
def riseQ (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => (x+k)*riseQ x k

theorem riseQ_cast (a k : ℕ) : riseQ (a:ℚ) k = (a.ascFactorial k : ℚ) := by
  induction k with
  | zero => simp [riseQ]
  | succ k ih => simp [riseQ,Nat.ascFactorial_succ,ih]

theorem riseQ_falling (a k : ℕ) :
    riseQ ((a:ℚ)+1-k) k = (a.descFactorial k : ℚ) := by
  induction k generalizing a with
  | zero => simp [riseQ]
  | succ k ih =>
    rcases a with _|a
    · simp [riseQ]
    · rw [Nat.succ_descFactorial_succ]
      simp only [Nat.cast_succ,Nat.cast_mul,riseQ]
      rw [show (a:ℚ)+1+1-(k+1)=a+1-k by ring,ih]
      ring

def weightQ (m s : ℚ) (j b : ℕ) : ℚ :=
  s/(s-b)*(if b ≤ 2*j then riseQ (2*m+3+s) (2*j-b)
           else (riseQ (2*m+3+s+2*j-b) (b-2*j))⁻¹)*
    riseQ (2*m+4-s) (2*j+b)

theorem weightQ_nat (m s j b : ℕ) (pos : b < s) (h : s ≤ 2*m+3) :
    weightQ m s j b = shiftedWeightRatio m s j b := by
  unfold weightQ shiftedWeightRatio factorialRatio factorialRise
  rw [Nat.cast_sub (show b ≤ s by omega)]
  split <;> rename_i hb
  · rw [show (2*(m:ℚ)+3+s)=((2*m+2+s+1:ℕ):ℚ) by push_cast; ring,
      show 2*(m:ℚ)+4-s=((2*m+3-s+1:ℕ):ℚ) by rw [Nat.cast_add,Nat.cast_sub h]; push_cast; ring,
      riseQ_cast,riseQ_cast]
  · rw [show 2*(m:ℚ)+3+s+2*j-b=((2*m+2+s+2*j-b+1:ℕ):ℚ) by
          rw [Nat.cast_add,Nat.cast_sub (by omega)]; push_cast; ring,
      show 2*(m:ℚ)+4-s=((2*m+3-s+1:ℕ):ℚ) by rw [Nat.cast_add,Nat.cast_sub h]; push_cast; ring,
      riseQ_cast,riseQ_cast]

def chooseQ (m s : ℚ) (δ e : ℕ) : ℚ :=
  riseQ (2*m+2) δ / riseQ (s+1) e *
    (if e ≤ δ then (riseQ (2*m+2-s) (δ-e))⁻¹ else riseQ (2*m+2-s+δ-e) (e-δ))

theorem chooseQ_nat (m s δ e : ℕ) (h : s ≤ 2*m+1) :
    chooseQ m s δ e = shiftedChooseRatio (2*m+1) s δ e := by
  unfold chooseQ shiftedChooseRatio factorialRise
  rw [show 2*(m:ℚ)+2=((2*m+1+1:ℕ):ℚ) by push_cast; ring,
      show (s:ℚ)+1=((s+1:ℕ):ℚ) by push_cast; ring, riseQ_cast, riseQ_cast]
  have comp : ((2*m+1-s:ℕ):ℚ)=2*(m:ℚ)+1-s := by rw [Nat.cast_sub h]; push_cast; ring
  split <;> rename_i he
  · congr 2
    rw [← riseQ_cast]
    congr 2
    push_cast
    rw [comp]
    ring
  · rw [← riseQ_falling]
    congr 2
    rw [comp, Nat.cast_sub (show δ ≤ e by omega)]
    push_cast
    ring

end A181198Reduction
end

section
namespace A181198Reduction.Certificate

/-- Contributions to the same base rank from source ranks s-t and s-t-1. -/
def pairCoeff (m s : ℚ) (j t : ℕ) : ℚ :=
  (s+2*m+2*j+2-t)*weightQ m s j t +
  (s+2*m+2*j+3-t)*weightQ m s j (t+1)/2

def coeff0 (m s : ℚ) : ℚ := pairCoeff m s 0 0

def coeff1 (m s : ℚ) : ℚ :=
  -(m+1)/(2*(2*m+3))*(pairCoeff m s 1 0 + pairCoeff m s 1 1)

def coeff2 (m s : ℚ) : ℚ :=
  (m+1)*(m+2)/(4*(2*m+3)*(2*m+5))*
    (pairCoeff m s 2 0 + 2*pairCoeff m s 2 1 + pairCoeff m s 2 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- The first interior certificate identity for the three shifted widths. -/
theorem actual_adjoint {m s : ℚ} (hm : 2 ≤ m) (hs : 4 ≤ s) :
    x0 m * coeff0 m s + x1 m * coeff1 m s + coeff2 m s =
      (s+m+1)*(2*m+4-s)*r m s + s*(s+2*m+3)*r m (s+1) := by
  have mp : 0 < m := by linarith
  have sp : 0 < s := by linarith
  have s1 : 0 < s-1 := by linarith
  have s2 : 0 < s-2 := by linarith
  have s3 : 0 < s-3 := by linarith
  have commonPos : 0 < common m := by unfold common; positivity
  unfold x0 x1 r coeff0 coeff1 coeff2 pairCoeff rDen middleDen widthDen
  rw [show s+1-3=s-2 by ring,show s+1-2=s-1 by ring]
  norm_num [weightQ,riseQ]
  rw [show 2*m+3+s-1=2*m+s+2 by ring]
  field_simp
  unfold x0Num x1Num rNum common
  ring

end A181198Reduction.Certificate
end

section
namespace A181198Reduction

/-- Moving a summand forward by b retains exactly those ranks with source
index in [1,U]. The factor p vanishes above V. -/
theorem translateSum (U V b : ℕ) (f p : ℕ→ℚ) (support : ∀ s, V < s → p s=0) :
    ∑ k ∈ Finset.Icc 1 U, f k*p (k+b) =
      ∑ s ∈ Finset.Icc 1 V, (if b < s ∧ s-b ≤ U then f (s-b) else 0)*p s := by
  classical
  have each (k : ℕ) (hk : k ∈ Finset.Icc 1 U) :
      f k*p (k+b) = ∑ s ∈ Finset.Icc 1 V, if k+b=s then f k*p s else 0 := by
    have hk1 := (Finset.mem_Icc.mp hk).1
    by_cases h : k+b ≤ V
    · simp [Finset.sum_ite_eq,Finset.mem_Icc,show 1 ≤ k+b by omega,h]
    · simp [Finset.sum_ite_eq,Finset.mem_Icc,h,support (k+b) (by omega)]
  rw [Finset.sum_congr rfl each,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hb : b < s
  · have eq (k : ℕ) : (k+b=s) ↔ s-b=k := by omega
    simp [eq,Finset.sum_ite_eq,Finset.mem_Icc,show 1 ≤ s-b by omega,hb,ite_mul]
  · rw [if_neg (by simp [hb]),zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    exact if_neg (by omega)

def sliceWeight (m j t e k : ℕ) : ℚ :=
  rankWeight (m+j) k * shiftFactor m j * (j.choose t : ℚ) *
    (((k:ℚ)+2*(m+j:ℕ)+2+2*e) / (2:ℚ)^e)

def atBaseRank (m j t e s : ℕ) : ℚ :=
  if t+e < s ∧ s-(t+e) ≤ 2*(m+j) then sliceWeight m j t e (s-(t+e)) else 0

def ordinaryRank (m j s : ℕ) : ℚ :=
  ∑ t ∈ Finset.range (j+1), (atBaseRank m j t 0 s+atBaseRank m j t 1 s)

/-- Each adjacent-sum stencil through the two width shifts of the published
certificate equals its explicit Pascal stencil. -/
private theorem adjacent_small (m j s : ℕ) (hj : j ≤ 2) :
    adjacentSum m j s = ∑ t ∈ Finset.range (j+1),
      (j.choose t:ℚ)*moment m (s+t) 0 := by
  have cases : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases cases with rfl|rfl|rfl <;> norm_num [adjacentSum,Finset.sum_range_succ,Nat.choose]
  ring

private theorem perRank (m j k : ℕ) (hj : j ≤ 2) :
    rankTerm (m+j) k = rankWeight (m+j) k * binRank m j k +
      ∑ t ∈ Finset.range (j+1),
        (sliceWeight m j t 0 k * moment m (k+(t+0)) 0 +
         sliceWeight m j t 1 k * moment m (k+(t+1)) 0) := by
  rw [rank_transport,adjacent_small m j k hj,adjacent_small m j (k+1) hj]
  simp only [mul_add,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [show k+1+t=k+(t+1) by omega]
  simp [sliceWeight]
  ring

theorem sum_transported (m j : ℕ) (hj : j ≤ 2) :
    ∑ k ∈ Finset.Icc 1 (2*(m+j)), rankTerm (m+j) k =
      (∑ k ∈ Finset.Icc 1 (2*(m+j)), rankWeight (m+j) k * binRank m j k) +
      ∑ s ∈ Finset.Icc 1 (2*m), ordinaryRank m j s * moment m s 0 := by
  simp_rw [perRank m j _ hj]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib,
    translateSum _ (2*m) _ _ (fun s => moment m s 0) (fun s hs => moment_outside m s 0 hs)]
  simp only [ordinaryRank,atBaseRank,Finset.sum_mul,add_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

end A181198Reduction
end

section
namespace A181198Reduction

private theorem at_interior (m j s t e : ℕ) (lo : t+e < s) (hi : s ≤ 2*m) :
    atBaseRank m j t e s = rankWeight m s * shiftFactor m j * (j.choose t:ℚ) *
      (((s:ℚ)-t-e+2*(m+j:ℕ)+2+2*e) / (2:ℚ)^e) * weightQ m s j (t+e) := by
  rw [atBaseRank,if_pos ⟨lo,by omega⟩,sliceWeight,rankWeight_shift _ _ _ _ lo (by omega),
    weightQ_nat _ _ _ _ lo (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem rank_pair (m j s t : ℕ) (lo : t+1 < s) (hi : s ≤ 2*m) :
    atBaseRank m j t 0 s + atBaseRank m j t 1 s =
      rankWeight m s * shiftFactor m j * (j.choose t:ℚ) * Certificate.pairCoeff m s j t := by
  rw [at_interior _ _ _ _ _ (by omega) hi,at_interior _ _ _ _ _ lo hi]
  simp only [Certificate.pairCoeff,Nat.add_zero,Nat.cast_zero,Nat.cast_one,Nat.cast_add,
    sub_zero,pow_zero,pow_one]
  ring

private theorem coeff_at (m j s : ℕ) (lo : j+1 < s) (hi : s ≤ 2*m) :
    ordinaryRank m j s =
      ∑ t ∈ Finset.range (j+1), rankWeight m s * shiftFactor m j * (j.choose t:ℚ) *
        Certificate.pairCoeff m s j t := by
  apply Finset.sum_congr rfl
  intro t ht
  have bound := Finset.mem_range.mp ht
  exact rank_pair m j s t (by omega) hi

/-- The checked adjoint is the actual coefficient after moving all three
ordinary moment sums back onto the base ranks. -/
theorem ordinary_adjoint (m s : ℕ) (hm : 2 ≤ m) (hs : 4 ≤ s) (hi : s ≤ 2*m) :
    Certificate.x0 m * ordinaryRank m 0 s + Certificate.x1 m * ordinaryRank m 1 s +
      ordinaryRank m 2 s =
    rankWeight m s * adjoint m (fun k => Certificate.r m k) s := by
  have h := Certificate.actual_adjoint (m:= (m:ℚ)) (s:=(s:ℚ)) (by exact_mod_cast hm) (by exact_mod_cast hs)
  rw [coeff_at _ 0 _ (by omega) hi,coeff_at _ 1 _ (by omega) hi,coeff_at _ 2 _ (by omega) hi]
  unfold Certificate.coeff0 Certificate.coeff1 Certificate.coeff2 at h
  norm_num [Finset.sum_range_succ,shiftFactor,Nat.choose,adjoint]
  linear_combination (norm := (field_simp; ring)) rankWeight m s * h

end A181198Reduction
end

section
namespace A181198Reduction.Certificate

def dQ (m s : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | j+1, e =>
    (chooseQ m s (2*j+1) (e+1) + 2*chooseQ m s (2*j+1) e -
      (m+j+1)*(dQ m s j e + dQ m s j (e+1))) / (2*(2*(m+j)+3))

theorem dQ_nat (m s j e : ℕ) (hi : s ≤ 2*m+1) :
    dQ m s j e = normalizedPart m s j e := by
  induction j generalizing e with
  | zero => rfl
  | succ j ih =>
    simp only [dQ,normalizedPart,chooseQ_nat m s _ _ hi,ih,Nat.cast_add]

def bQ (m s : ℚ) (j : ℕ) : ℚ :=
  (s+2*(m+j)+2)*dQ m s j 0 +
  ((s+2*(m+j)+4)/2)*(dQ m s j 1 - chooseQ m s (2*j) 1/(m+j+1))

theorem bQ_nat (m s j : ℕ) (hi : s ≤ 2*m+1) : bQ m s j = normalizedRank m j s := by
  simp only [bQ,normalizedRank,dQ_nat m s _ _ hi,chooseQ_nat m s _ _ hi,Nat.cast_add]

def remainder (m s : ℚ) : ℚ :=
  (2*m+4-s)*r m s + x0 m*weightQ m s 0 0*bQ m s 0 +
    x1 m*weightQ m s 1 0*bQ m s 1 + weightQ m s 2 0*bQ m s 2

end A181198Reduction.Certificate
end

section
/-! Dense Horner polynomials for checking the two-variable integer certificate.
Every coefficient computation reduces in the kernel. -/
namespace A181198Reduction.Certificate.Polynomial

structure Model (C : Type) where
  zero : C
  add : C → C → C
  neg : C → C
  mul : C → C → C
  eval : C → ℚ
  eval_zero : eval zero = 0
  eval_add : ∀ a b, eval (add a b) = eval a + eval b
  eval_neg : ∀ a, eval (neg a) = -eval a
  eval_mul : ∀ a b, eval (mul a b) = eval a * eval b

namespace Dense

def eval {C} (f : C → ℚ) (x : ℚ) : List C → ℚ
  | [] => 0
  | a::as => f a + x * eval f x as

def add {C} (plus : C → C → C) : List C → List C → List C
  | [], bs => bs
  | as, [] => as
  | a::as, b::bs => plus a b :: add plus as bs

def mul {C} (z : C) (plus times : C → C → C) : List C → List C → List C
  | [], _ => []
  | a::as, bs => add plus (bs.map (times a)) (z :: mul z plus times as bs)

private theorem eval_add {C} (M : Model C) (x : ℚ) (as bs : List C) :
    eval M.eval x (add M.add as bs) = eval M.eval x as + eval M.eval x bs := by
  induction as generalizing bs with
  | nil => simp [add, eval]
  | cons a as ih =>
    cases bs with
    | nil => simp [add, eval]
    | cons b bs => simp only [add,eval,ih,M.eval_add]; ring

private theorem eval_map_mul {C} (M : Model C) (x : ℚ) (a : C) (bs : List C) :
    eval M.eval x (bs.map (M.mul a)) = M.eval a * eval M.eval x bs := by
  induction bs with
  | nil => simp [eval]
  | cons b bs ih => simp only [List.map_cons,eval,M.eval_mul,ih]; ring

private theorem eval_mul {C} (M : Model C) (x : ℚ) (as bs : List C) :
    eval M.eval x (mul M.zero M.add M.mul as bs) = eval M.eval x as * eval M.eval x bs := by
  induction as with
  | nil => simp [mul,eval]
  | cons a as ih => rw [mul,eval_add,eval_map_mul,eval,M.eval_zero,ih,eval]; ring

private theorem eval_neg {C} (M : Model C) (x : ℚ) (as : List C) :
    eval M.eval x (as.map M.neg) = -eval M.eval x as := by
  induction as with
  | nil => simp [eval]
  | cons a as ih => simp only [List.map_cons,eval,M.eval_neg,ih]; ring

def extend {C} (M : Model C) (x : ℚ) : Model (List C) where
  zero := []
  add := add M.add
  neg := List.map M.neg
  mul := mul M.zero M.add M.mul
  eval := eval M.eval x
  eval_zero := rfl
  eval_add := eval_add M x
  eval_mul := eval_mul M x
  eval_neg := eval_neg M x

end Dense

def integer : Model ℤ where
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  eval := Int.cast
  eval_zero := Int.cast_zero
  eval_add := Int.cast_add
  eval_neg := Int.cast_neg
  eval_mul := Int.cast_mul

abbrev Coeffs := List (List ℤ)
def model (m s : ℚ) := Dense.extend (Dense.extend integer s) m

/-- Its operations use only coefficients. The evaluation point enters only in soundness. -/
inductive Expr
  | lit (i : ℤ) | width | rank
  | add (a b : Expr) | neg (a : Expr) | mul (a b : Expr) | pow (a : Expr) (k : ℕ)

instance (n : ℕ) : OfNat Expr n := ⟨.lit n⟩
instance : Neg Expr := ⟨.neg⟩
instance : Add Expr := ⟨.add⟩
instance : Sub Expr := ⟨fun a b => .add a (.neg b)⟩
instance : Mul Expr := ⟨.mul⟩
instance : HPow Expr ℕ Expr := ⟨.pow⟩

def powers (a : Coeffs) : ℕ → Coeffs
  | 0 => [[1]]
  | k+1 => (model 0 0).mul (powers a k) a

def coefficients : Expr → Coeffs
  | .lit i => [[i]]
  | .width => [[],[1]]
  | .rank => [[0,1]]
  | .add a b => (model 0 0).add (coefficients a) (coefficients b)
  | .neg a => (model 0 0).neg (coefficients a)
  | .mul a b => (model 0 0).mul (coefficients a) (coefficients b)
  | .pow a k => powers (coefficients a) k

def value (m s : ℚ) : Expr → ℚ
  | .lit i => (i:ℚ)
  | .width => m
  | .rank => s
  | .add a b => value m s a + value m s b
  | .neg a => -value m s a
  | .mul a b => value m s a * value m s b
  | .pow a k => value m s a ^ k

private theorem power_value (m s : ℚ) (a : Coeffs) (k : ℕ) :
    (model m s).eval (powers a k) = (model m s).eval a ^ k := by
  induction k with
  | zero => simp [powers,model,Dense.extend,integer,Dense.eval]
  | succ k ih => exact ((model m s).eval_mul _ _).trans (by rw [ih,pow_succ])

theorem correct (m s : ℚ) (e : Expr) :
    (model m s).eval (coefficients e) = value m s e := by
  induction e with
  | lit i => simp [coefficients,model,Dense.extend,integer,Dense.eval,value]
  | width => simp [coefficients,model,Dense.extend,integer,Dense.eval,value]
  | rank => simp [coefficients,model,Dense.extend,integer,Dense.eval,value]
  | add a b ha hb => exact ((model m s).eval_add _ _).trans (by rw [ha,hb]; rfl)
  | neg a ha => exact ((model m s).eval_neg _).trans (by rw [ha]; rfl)
  | mul a b ha hb => exact ((model m s).eval_mul _ _).trans (by rw [ha,hb]; rfl)
  | pow a k ha => exact (power_value ..).trans (by rw [ha]; rfl)

private theorem row_zero (s : ℚ) (row : List ℤ) (h : row.all (· == 0) = true) :
    (Dense.extend integer s).eval row = 0 := by
  induction row with
  | nil => rfl
  | cons a row ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with ⟨rfl, h⟩
    change (0:ℚ) + s * (Dense.extend integer s).eval row = 0
    rw [ih h]; ring

private theorem all_zero (m s : ℚ) (p : Coeffs) (h : p.all (·.all (· == 0)) = true) :
    (model m s).eval p = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    change (Dense.extend integer s).eval a + m*(model m s).eval p = 0
    rw [row_zero _ _ h.1,ih h.2]; ring

theorem zero_of_coefficients (e : Expr) (h : (coefficients e).all (·.all (· == 0)) = true)
    (m s : ℚ) : value m s e = 0 := (correct m s e).symm.trans (all_zero m s _ h)

end A181198Reduction.Certificate.Polynomial

namespace A181198Reduction.Certificate.Polynomial

theorem equal_of_coefficients (a b : Expr)
    (h : (coefficients (.add a (.neg b))).all (·.all (· == 0)) = true)
    (m s : ℚ) : value m s a = value m s b := by
  have h0 := zero_of_coefficients _ h m s
  change value m s a + -value m s b = 0 at h0
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h0)

end A181198Reduction.Certificate.Polynomial
end

section
/-! Explicit integer-polynomial identities for the four-row telescoping proof.
Each equality is checked by kernel reduction of its two coefficient arrays. -/
namespace A181198Reduction.Certificate.Polynomial.Tables

private abbrev w : Expr := .width
private abbrev t : Expr := .rank

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def bin_width_0_left : Expr :=
  (-(((((t + (2 * w)) + 4) * ((2 * (w + 1)) + (-t))) * (((2 * (w + 1)) + (-t)) + (-1))) * (((2 * w) + 3) + (-t))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def bin_width_0_right : Expr :=
  ((((((-(2 * w)) + t) + (-3)) * (((-(2 * w)) + t) + (-2))) * (((-(2 * w)) + t) + (-1))) * (((2 * w) + t) + 4))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem bin_width_0 (m s : ℚ) : value m s bin_width_0_left = value m s bin_width_0_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def bin_width_1_left : Expr :=
  (((((((((((2 * w) + 3) + t) * ((((2 * w) + 3) + t) + 1)) * (((2 * w) + 4) + (-t))) * ((((2 * w) + 4) + (-t)) + 1)) * (w + 1)) * (((((2 * ((t + (2 * (w + 1))) + 2)) * (((2 * (w + 1)) + (-t)) + (2 * (t + 1)))) * ((t + 1) + 1)) * ((w + 1) + 1)) + (((t + (2 * (w + 1))) + 4) * (((((2 * (w + 1)) + (-t)) * (((((2 * (w + 1)) + (-t)) + 1) + (-2)) + (2 * ((t + 1) + 1)))) * ((w + 1) + 1)) + (-(((2 * ((2 * w) + 3)) * ((t + 1) + 1)) * ((2 * (w + 1)) + 1))))))) * (((2 * w) + 3) + (-t))) * (w + 2)) * (t + 2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def bin_width_1_right : Expr :=
  (((((((((((t + 1) + 1) * ((w + 1) + 1)) * ((-1) + (-w))) * (((-(2 * w)) + t) + (-5))) * (((-(2 * w)) + t) + (-4))) * (((-(2 * w)) + t) + (-3))) * (((-(2 * w)) + t) + (-2))) * (((2 * w) + t) + 3)) * (((2 * w) + t) + 4)) * ((((w * ((((w * ((-(w * 4)) + (-22))) + (t ^ 2)) + (t * 5)) + (-34))) + ((t ^ 2) * 2)) + (t * 8)) + (-16)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem bin_width_1 (m s : ℚ) : value m s bin_width_1_left = value m s bin_width_1_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def bin_width_2_left : Expr :=
  ((((((((((((((((((2 * w) + 3) + t) * ((((2 * w) + 3) + t) + 3)) * ((((2 * w) + 3) + t) + 2)) * ((((2 * w) + 3) + t) + 1)) * 4) * (((2 * w) + 4) + (-t))) * ((((2 * w) + 4) + (-t)) + 3)) * ((((2 * w) + 4) + (-t)) + 2)) * ((((2 * w) + 4) + (-t)) + 1)) * ((w + 1) + 1)) * (((((2 * ((t + (2 * (w + 2))) + 2)) * ((((((2 ^ 2) * ((2 * w) + 3)) * ((2 * (w + 1)) + 1)) * ((((2 * (w + 1)) + (-t)) + 2) + (2 * (t + 1)))) * ((t + 1) + 1)) + (-(((((2 * (w + 1)) + (-t)) + 1) * (((2 * (w + 1)) + (-t)) + 2)) * (((((2 * (w + 1)) + (-t)) + (2 * (t + 1))) * ((t + 1) + 1)) + (((2 * (w + 1)) + (-t)) * (((((2 * (w + 1)) + (-t)) + 1) + (-2)) + (2 * ((t + 1) + 1))))))))) * ((t + 1) + 2)) * ((w + 2) + 1)) + (((t + (2 * (w + 2))) + 4) * ((((((2 * (w + 1)) + (-t)) + 2) * ((((((2 ^ 2) * ((2 * w) + 3)) * ((2 * (w + 1)) + 1)) * ((((2 * (w + 1)) + (-t)) + 1) + (2 * ((t + 1) + 1)))) * ((t + 1) + 2)) + (-((((2 * (w + 1)) + (-t)) * (((2 * (w + 1)) + (-t)) + 1)) * (((((((2 * (w + 1)) + (-t)) + 1) + (-2)) + (2 * ((t + 1) + 1))) * ((t + 1) + 2)) + ((((((2 * (w + 1)) + (-t)) + 1) + (-3)) * (((((2 * (w + 1)) + (-t)) + 1) + (-3)) + 1)) + ((2 * ((((2 * (w + 1)) + (-t)) + 1) + (-2))) * ((t + 1) + 2)))))))) * ((w + 2) + 1)) + (-((((((2 ^ 3) * ((2 * w) + 3)) * ((2 * (w + 1)) + 1)) * ((t + 1) + 1)) * (((2 * (w + 1)) + 3) ^ 2)) * ((t + 1) + 2))))))) * (((2 * w) + 3) + (-t))) * (w + 3)) * ((2 * w) + 5)) * (t + 2)) * (t + 3))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def bin_width_2_right : Expr :=
  ((((((((((((((((((2 ^ 2) * ((2 * w) + 3)) * (w + 2)) * (((2 * (w + 1)) + (-t)) + 1)) * (((2 * (w + 1)) + (-t)) + 2)) * ((t + 1) + 1)) * ((2 * (w + 1)) + 3)) * ((t + 1) + 2)) * ((w + 2) + 1)) * (((-(2 * w)) + t) + (-7))) * (((-(2 * w)) + t) + (-6))) * (((-(2 * w)) + t) + (-5))) * (((-(2 * w)) + t) + (-4))) * (((2 * w) + t) + 3)) * (((2 * w) + t) + 4)) * (((2 * w) + t) + 5)) * (((2 * w) + t) + 6)) * ((((((w * ((((((w * (((((w * (((w * ((16 * ((-w) + t)) + (-160))) + (t * 168)) + (-572))) + (-((t ^ 3) * 4))) + (-((t ^ 2) * 36))) + (t * 536)) + (-944))) + (t ^ 4)) + (-((t ^ 3) * 10))) + (-((t ^ 2) * 121))) + (t * 690)) + (-732))) + ((t ^ 4) * 3)) + ((t ^ 3) * 6)) + (-((t ^ 2) * 63))) + (t * 366)) + (-216)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem bin_width_2 (m s : ℚ) : value m s bin_width_2_left = value m s bin_width_2_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def actual_binomial_left : Expr :=
  (((((2 * 3) * 4) * ((((((t + (2 * w)) + 3) * (((-10243797929164800) + ((t + 1) * (18106941045473280 + ((t + 1) * ((-2085424284303360) + ((t + 1) * ((-11004895961579520) + ((t + 1) * (4904556565708800 + ((t + 1) * (1218938491330560 + ((t + 1) * ((-1035658726502400) + ((t + 1) * (119877622824960 + ((t + 1) * (24029658132480 + ((t + 1) * ((-4745820119040) + ((t + 1) * (221958696960 + ((t + 1) * ((-46495088640) + ((t + 1) * 3874590720))))))))))))))))))))))))
    + (w * (((-125897854558371840) + ((t + 1) * (203026953283817472 + ((t + 1) * ((-16790825431673856) + ((t + 1) * ((-109758512650074624) + ((t + 1) * (44386317556846848 + ((t + 1) * (11712581212078848 + ((t + 1) * ((-9013758407770176) + ((t + 1) * (945761576219616 + ((t + 1) * (228207108349296 + ((t + 1) * ((-45745378463184) + ((t + 1) * (1748020902192 + ((t + 1) * ((-13431091152) + ((t + 1) * ((-12334125744) + ((t + 1) * (627509904 + ((t + 1) * (113432400 + ((t + 1) * (-5134800)))))))))))))))))))))))))))))))
    + (w * (((-725770597545197568) + ((t + 1) * (1092206165470930944 + ((t + 1) * ((-71244814954489344) + ((t + 1) * ((-524938931577051264) + ((t + 1) * (195438404006815680 + ((t + 1) * (52229105416172416 + ((t + 1) * ((-37133591474794368) + ((t + 1) * (3579088520838808 + ((t + 1) * (958574082557964 + ((t + 1) * ((-191012210082260) + ((t + 1) * (6530421945564 + ((t + 1) * (739975439084 + ((t + 1) * ((-130704239004) + ((t + 1) * (3596592068 + ((t + 1) * (506305140 + ((t + 1) * (-21661300)))))))))))))))))))))))))))))))
    + (w * (((-2620744422978631680) + ((t + 1) * (3736649555480411136 + ((t + 1) * ((-219257195173130880) + ((t + 1) * ((-1597190542313689344) + ((t + 1) * (556623252814309632 + ((t + 1) * (143963049142453120 + ((t + 1) * ((-96307585430415880) + ((t + 1) * (8666355677920912 + ((t + 1) * (2408705069475748 + ((t + 1) * ((-472116061401956) + ((t + 1) * (15272712525108 + ((t + 1) * (2613941850620 + ((t + 1) * ((-375759707060) + ((t + 1) * (9180001268 + ((t + 1) * (996706916 + ((t + 1) * (-39845788)))))))))))))))))))))))))))))))
    + (w * (((-6671957334021273600) + ((t + 1) * (9102414964081987584 + ((t + 1) * ((-542286122639524608) + ((t + 1) * ((-3460853528414566432) + ((t + 1) * (1147588064489035312 + ((t + 1) * (275318941349366384 + ((t + 1) * ((-176351765208214640) + ((t + 1) * (15073915120119410 + ((t + 1) * (4099316668327177 + ((t + 1) * ((-785731295285231) + ((t + 1) * (24880741552949 + ((t + 1) * (4633853492113 + ((t + 1) * ((-598378222837) + ((t + 1) * (13824511027 + ((t + 1) * (1146139127 + ((t + 1) * (-42257559)))))))))))))))))))))))))))))))
    + (w * (((-12769060101313895424) + ((t + 1) * (16773649044463377408 + ((t + 1) * ((-1094899737734141344) + ((t + 1) * ((-5669359404029478048) + ((t + 1) * (1814391746401339184 + ((t + 1) * (388308775718337520 + ((t + 1) * ((-242257952662750914) + ((t + 1) * (19990038727426142 + ((t + 1) * (5049104184096572 + ((t + 1) * ((-943270461500950) + ((t + 1) * (29789205710572 + ((t + 1) * (5246471578450 + ((t + 1) * ((-622205279700) + ((t + 1) * (13708792854 + ((t + 1) * (857408222 + ((t + 1) * (-28696320)))))))))))))))))))))))))))))))
    + (w * (((-19116878063717102592) + ((t + 1) * (24272819530370958464 + ((t + 1) * ((-1793305737219039072) + ((t + 1) * ((-7279736244310448432) + ((t + 1) * (2274009736884091608 + ((t + 1) * (418692442777065132 + ((t + 1) * ((-258871326301504532) + ((t + 1) * (20894283936853022 + ((t + 1) * (4682115415653571 + ((t + 1) * ((-850972852324313) + ((t + 1) * (27009011181091 + ((t + 1) * (4145184060939 + ((t + 1) * ((-453538757239) + ((t + 1) * (9449037633 + ((t + 1) * (438827821 + ((t + 1) * (-13066893)))))))))))))))))))))))))))))))
    + (w * (((-22990212800944289664) + ((t + 1) * (28279624277606111232 + ((t + 1) * ((-2378502942727657664) + ((t + 1) * ((-7501706393680815136) + ((t + 1) * (2305715488490744896 + ((t + 1) * (352689607924081128 + ((t + 1) * ((-220144432769320218) + ((t + 1) * (17537147802707198 + ((t + 1) * (3349338600409658 + ((t + 1) * ((-591627563140728) + ((t + 1) * (18862365648834 + ((t + 1) * (2384760296560 + ((t + 1) * ((-240086890826) + ((t + 1) * (4650497992 + ((t + 1) * (156951016 + ((t + 1) * (-4047366)))))))))))))))))))))))))))))))
    + (w * (((-22621511741655422592) + ((t + 1) * (26993390600000840512 + ((t + 1) * ((-2567261132900471712) + ((t + 1) * ((-6303430738953588784) + ((t + 1) * (1916073134907446616 + ((t + 1) * (234853345426287892 + ((t + 1) * ((-151163513321588600) + ((t + 1) * (11937190192338458 + ((t + 1) * (1875133882191047 + ((t + 1) * ((-321745139248489) + ((t + 1) * (10233595904471 + ((t + 1) * (1019828416715 + ((t + 1) * ((-93784146075) + ((t + 1) * (1649444089 + ((t + 1) * (39247165 + ((t + 1) * (-843161)))))))))))))))))))))))))))))))
    + (w * (((-18448901048759612160) + ((t + 1) * (21372462966784267008 + ((t + 1) * ((-2272895146318014048) + ((t + 1) * ((-4365594861947615232) + ((t + 1) * (1315963493468280352 + ((t + 1) * (124045336509565320 + ((t + 1) * ((-84551142138256302) + ((t + 1) * (6618028215446282 + ((t + 1) * (827440067235448 + ((t + 1) * ((-137875285013630) + ((t + 1) * (4321516509896 + ((t + 1) * (326346550498 + ((t + 1) * ((-27087888480) + ((t + 1) * (419062438 + ((t + 1) * (6724238 + ((t + 1) * (-113180)))))))))))))))))))))))))))))))
    + (w * (((-12583419426483142656) + ((t + 1) * (14159936071111193856 + ((t + 1) * ((-1663720241656362592) + ((t + 1) * ((-2509517437094904752) + ((t + 1) * (750807332718773688 + ((t + 1) * (51651041415293892 + ((t + 1) * ((-38696116574555732) + ((t + 1) * (2989490933117794 + ((t + 1) * (288027159969313 + ((t + 1) * ((-46598750891451) + ((t + 1) * (1414336054609 + ((t + 1) * (77761694369 + ((t + 1) * ((-5720517325) + ((t + 1) * (74478515 + ((t + 1) * (751319 + ((t + 1) * (-8847)))))))))))))))))))))))))))))))
    + (w * (((-7220968050231976704) + ((t + 1) * (7896497239671698560 + ((t + 1) * ((-1013500973949810208) + ((t + 1) * ((-1202043208414130176) + ((t + 1) * (356763920355500256 + ((t + 1) * (16598787212744504 + ((t + 1) * ((-14502985451585686) + ((t + 1) * (1097073072080282 + ((t + 1) * (78671268388694 + ((t + 1) * ((-12356256099096) + ((t + 1) * (354727764654 + ((t + 1) * (13561504016 + ((t + 1) * ((-859168358) + ((t + 1) * (8800488 + ((t + 1) * (49208 + ((t + 1) * (-306)))))))))))))))))))))))))))))))
    + (w * (((-3498320371807872768) + ((t + 1) * (3719561145768339328 + ((t + 1) * ((-516196867610695392) + ((t + 1) * ((-480355853513970928) + ((t + 1) * (141226715639557240 + ((t + 1) * (3893239642624316 + ((t + 1) * ((-4439882849147744) + ((t + 1) * (325026183050588 + ((t + 1) * (16653991484864 + ((t + 1) * ((-2539271773648) + ((t + 1) * (66808293684 + ((t + 1) * (1673634444 + ((t + 1) * ((-86931520) + ((t + 1) * (621468 + ((t + 1) * 1428))))))))))))))))))))))))))))
    + (w * (((-1432594336616236032) + ((t + 1) * (1481884715205499520 + ((t + 1) * ((-220353856699362560) + ((t + 1) * ((-159924735631131872) + ((t + 1) * (46478161469088816 + ((t + 1) * (552307592151496 + ((t + 1) * ((-1103357975592824) + ((t + 1) * (76945405008304 + ((t + 1) * (2673540427656 + ((t + 1) * ((-395886841032) + ((t + 1) * (9130942456 + ((t + 1) * (137495840 + ((t + 1) * ((-5311032) + ((t + 1) * 19856))))))))))))))))))))))))))
    + (w * (((-495444652455223296) + ((t + 1) * (498973487275660416 + ((t + 1) * ((-78854131172658624) + ((t + 1) * ((-44174877514831520) + ((t + 1) * (12658556028604464 + ((t + 1) * ((-8033034804144) + ((t + 1) * ((-220256487480720) + ((t + 1) * (14329302263616 + ((t + 1) * (313843318464 + ((t + 1) * ((-45206815344) + ((t + 1) * (853901744 + ((t + 1) * (6678656 + ((t + 1) * (-147920)))))))))))))))))))))))))
    + (w * (((-144255199354571136) + ((t + 1) * (141582785253563264 + ((t + 1) * ((-23603155665796896) + ((t + 1) * ((-10049794438655328) + ((t + 1) * (2831459295205600 + ((t + 1) * ((-28661553140832) + ((t + 1) * ((-34752275925984) + ((t + 1) * (2050102313376 + ((t + 1) * (25286757408 + ((t + 1) * ((-3561738464) + ((t + 1) * (48812288 + ((t + 1) * 142848))))))))))))))))))))))
    + (w * (((-35166300341492352) + ((t + 1) * (33673076477377856 + ((t + 1) * ((-5880957215534848) + ((t + 1) * ((-1861841080994240) + ((t + 1) * (514189769354112 + ((t + 1) * ((-8596276051328) + ((t + 1) * ((-4229430458112) + ((t + 1) * (217224067200 + ((t + 1) * (1233028416 + ((t + 1) * ((-172820224) + ((t + 1) * 1284928))))))))))))))))))))
    + (w * (((-7117050530137344) + ((t + 1) * (6657128638658688 + ((t + 1) * ((-1210016216761984) + ((t + 1) * ((-276219810574848) + ((t + 1) * (74539987163520 + ((t + 1) * ((-1531247280384) + ((t + 1) * ((-382359192576) + ((t + 1) * (16041772544 + ((t + 1) * (25544320 + ((t + 1) * (-3887360)))))))))))))))))))
    + (w * (((-1181203415952384) + ((t + 1) * (1080850967880192 + ((t + 1) * ((-203149764779520) + ((t + 1) * ((-32012839060224) + ((t + 1) * (8414060533504 + ((t + 1) * ((-182504465408) + ((t + 1) * ((-24135442944) + ((t + 1) * (736523264 + ((t + 1) * (-157696)))))))))))))))))
    + (w * (((-157975671561216) + ((t + 1) * (141636483928576 + ((t + 1) * ((-27352632753152) + ((t + 1) * ((-2790483399168) + ((t + 1) * (712046789632 + ((t + 1) * ((-14397976576) + ((t + 1) * ((-947479040) + ((t + 1) * 15819264))))))))))))))
    + (w * (((-16598355259392) + ((t + 1) * (14606509469696 + ((t + 1) * ((-2879700728832) + ((t + 1) * ((-171905178624) + ((t + 1) * (42460402688 + ((t + 1) * ((-685709312) + ((t + 1) * (-17374208)))))))))))))
    + (w * (((-1318569553920) + ((t + 1) * (1141023741952 + ((t + 1) * ((-228147259392) + ((t + 1) * ((-6659481600) + ((t + 1) * (1589489664 + ((t + 1) * (-15007744)))))))))))
    + (w * (((-74414014464) + ((t + 1) * (63449915392 + ((t + 1) * ((-12779683840) + ((t + 1) * ((-121016320) + ((t + 1) * 28069888))))))))
    + (w * (((-2657402880) + ((t + 1) * (2237456384 + ((t + 1) * ((-450748416) + ((t + 1) * 65536))))))
    + (w * ((-45121536) + ((t + 1) * (37601280 + ((t + 1) * (-7520256)))))))))))))))))))))))))))))))))))))))))))))))))))))) * (t + (-3))) * (((2 * w) + t) + 2)) + (-(((t * (((2 * w) + t) + 3)) * (t + 3)) * (((-10243797929164800) + (t * (18106941045473280 + (t * ((-2085424284303360) + (t * ((-11004895961579520) + (t * (4904556565708800 + (t * (1218938491330560 + (t * ((-1035658726502400) + (t * (119877622824960 + (t * (24029658132480 + (t * ((-4745820119040) + (t * (221958696960 + (t * ((-46495088640) + (t * 3874590720))))))))))))))))))))))))
    + (w * (((-125897854558371840) + (t * (203026953283817472 + (t * ((-16790825431673856) + (t * ((-109758512650074624) + (t * (44386317556846848 + (t * (11712581212078848 + (t * ((-9013758407770176) + (t * (945761576219616 + (t * (228207108349296 + (t * ((-45745378463184) + (t * (1748020902192 + (t * ((-13431091152) + (t * ((-12334125744) + (t * (627509904 + (t * (113432400 + (t * (-5134800)))))))))))))))))))))))))))))))
    + (w * (((-725770597545197568) + (t * (1092206165470930944 + (t * ((-71244814954489344) + (t * ((-524938931577051264) + (t * (195438404006815680 + (t * (52229105416172416 + (t * ((-37133591474794368) + (t * (3579088520838808 + (t * (958574082557964 + (t * ((-191012210082260) + (t * (6530421945564 + (t * (739975439084 + (t * ((-130704239004) + (t * (3596592068 + (t * (506305140 + (t * (-21661300)))))))))))))))))))))))))))))))
    + (w * (((-2620744422978631680) + (t * (3736649555480411136 + (t * ((-219257195173130880) + (t * ((-1597190542313689344) + (t * (556623252814309632 + (t * (143963049142453120 + (t * ((-96307585430415880) + (t * (8666355677920912 + (t * (2408705069475748 + (t * ((-472116061401956) + (t * (15272712525108 + (t * (2613941850620 + (t * ((-375759707060) + (t * (9180001268 + (t * (996706916 + (t * (-39845788)))))))))))))))))))))))))))))))
    + (w * (((-6671957334021273600) + (t * (9102414964081987584 + (t * ((-542286122639524608) + (t * ((-3460853528414566432) + (t * (1147588064489035312 + (t * (275318941349366384 + (t * ((-176351765208214640) + (t * (15073915120119410 + (t * (4099316668327177 + (t * ((-785731295285231) + (t * (24880741552949 + (t * (4633853492113 + (t * ((-598378222837) + (t * (13824511027 + (t * (1146139127 + (t * (-42257559)))))))))))))))))))))))))))))))
    + (w * (((-12769060101313895424) + (t * (16773649044463377408 + (t * ((-1094899737734141344) + (t * ((-5669359404029478048) + (t * (1814391746401339184 + (t * (388308775718337520 + (t * ((-242257952662750914) + (t * (19990038727426142 + (t * (5049104184096572 + (t * ((-943270461500950) + (t * (29789205710572 + (t * (5246471578450 + (t * ((-622205279700) + (t * (13708792854 + (t * (857408222 + (t * (-28696320)))))))))))))))))))))))))))))))
    + (w * (((-19116878063717102592) + (t * (24272819530370958464 + (t * ((-1793305737219039072) + (t * ((-7279736244310448432) + (t * (2274009736884091608 + (t * (418692442777065132 + (t * ((-258871326301504532) + (t * (20894283936853022 + (t * (4682115415653571 + (t * ((-850972852324313) + (t * (27009011181091 + (t * (4145184060939 + (t * ((-453538757239) + (t * (9449037633 + (t * (438827821 + (t * (-13066893)))))))))))))))))))))))))))))))
    + (w * (((-22990212800944289664) + (t * (28279624277606111232 + (t * ((-2378502942727657664) + (t * ((-7501706393680815136) + (t * (2305715488490744896 + (t * (352689607924081128 + (t * ((-220144432769320218) + (t * (17537147802707198 + (t * (3349338600409658 + (t * ((-591627563140728) + (t * (18862365648834 + (t * (2384760296560 + (t * ((-240086890826) + (t * (4650497992 + (t * (156951016 + (t * (-4047366)))))))))))))))))))))))))))))))
    + (w * (((-22621511741655422592) + (t * (26993390600000840512 + (t * ((-2567261132900471712) + (t * ((-6303430738953588784) + (t * (1916073134907446616 + (t * (234853345426287892 + (t * ((-151163513321588600) + (t * (11937190192338458 + (t * (1875133882191047 + (t * ((-321745139248489) + (t * (10233595904471 + (t * (1019828416715 + (t * ((-93784146075) + (t * (1649444089 + (t * (39247165 + (t * (-843161)))))))))))))))))))))))))))))))
    + (w * (((-18448901048759612160) + (t * (21372462966784267008 + (t * ((-2272895146318014048) + (t * ((-4365594861947615232) + (t * (1315963493468280352 + (t * (124045336509565320 + (t * ((-84551142138256302) + (t * (6618028215446282 + (t * (827440067235448 + (t * ((-137875285013630) + (t * (4321516509896 + (t * (326346550498 + (t * ((-27087888480) + (t * (419062438 + (t * (6724238 + (t * (-113180)))))))))))))))))))))))))))))))
    + (w * (((-12583419426483142656) + (t * (14159936071111193856 + (t * ((-1663720241656362592) + (t * ((-2509517437094904752) + (t * (750807332718773688 + (t * (51651041415293892 + (t * ((-38696116574555732) + (t * (2989490933117794 + (t * (288027159969313 + (t * ((-46598750891451) + (t * (1414336054609 + (t * (77761694369 + (t * ((-5720517325) + (t * (74478515 + (t * (751319 + (t * (-8847)))))))))))))))))))))))))))))))
    + (w * (((-7220968050231976704) + (t * (7896497239671698560 + (t * ((-1013500973949810208) + (t * ((-1202043208414130176) + (t * (356763920355500256 + (t * (16598787212744504 + (t * ((-14502985451585686) + (t * (1097073072080282 + (t * (78671268388694 + (t * ((-12356256099096) + (t * (354727764654 + (t * (13561504016 + (t * ((-859168358) + (t * (8800488 + (t * (49208 + (t * (-306)))))))))))))))))))))))))))))))
    + (w * (((-3498320371807872768) + (t * (3719561145768339328 + (t * ((-516196867610695392) + (t * ((-480355853513970928) + (t * (141226715639557240 + (t * (3893239642624316 + (t * ((-4439882849147744) + (t * (325026183050588 + (t * (16653991484864 + (t * ((-2539271773648) + (t * (66808293684 + (t * (1673634444 + (t * ((-86931520) + (t * (621468 + (t * 1428))))))))))))))))))))))))))))
    + (w * (((-1432594336616236032) + (t * (1481884715205499520 + (t * ((-220353856699362560) + (t * ((-159924735631131872) + (t * (46478161469088816 + (t * (552307592151496 + (t * ((-1103357975592824) + (t * (76945405008304 + (t * (2673540427656 + (t * ((-395886841032) + (t * (9130942456 + (t * (137495840 + (t * ((-5311032) + (t * 19856))))))))))))))))))))))))))
    + (w * (((-495444652455223296) + (t * (498973487275660416 + (t * ((-78854131172658624) + (t * ((-44174877514831520) + (t * (12658556028604464 + (t * ((-8033034804144) + (t * ((-220256487480720) + (t * (14329302263616 + (t * (313843318464 + (t * ((-45206815344) + (t * (853901744 + (t * (6678656 + (t * (-147920)))))))))))))))))))))))))
    + (w * (((-144255199354571136) + (t * (141582785253563264 + (t * ((-23603155665796896) + (t * ((-10049794438655328) + (t * (2831459295205600 + (t * ((-28661553140832) + (t * ((-34752275925984) + (t * (2050102313376 + (t * (25286757408 + (t * ((-3561738464) + (t * (48812288 + (t * 142848))))))))))))))))))))))
    + (w * (((-35166300341492352) + (t * (33673076477377856 + (t * ((-5880957215534848) + (t * ((-1861841080994240) + (t * (514189769354112 + (t * ((-8596276051328) + (t * ((-4229430458112) + (t * (217224067200 + (t * (1233028416 + (t * ((-172820224) + (t * 1284928))))))))))))))))))))
    + (w * (((-7117050530137344) + (t * (6657128638658688 + (t * ((-1210016216761984) + (t * ((-276219810574848) + (t * (74539987163520 + (t * ((-1531247280384) + (t * ((-382359192576) + (t * (16041772544 + (t * (25544320 + (t * (-3887360)))))))))))))))))))
    + (w * (((-1181203415952384) + (t * (1080850967880192 + (t * ((-203149764779520) + (t * ((-32012839060224) + (t * (8414060533504 + (t * ((-182504465408) + (t * ((-24135442944) + (t * (736523264 + (t * (-157696)))))))))))))))))
    + (w * (((-157975671561216) + (t * (141636483928576 + (t * ((-27352632753152) + (t * ((-2790483399168) + (t * (712046789632 + (t * ((-14397976576) + (t * ((-947479040) + (t * 15819264))))))))))))))
    + (w * (((-16598355259392) + (t * (14606509469696 + (t * ((-2879700728832) + (t * ((-171905178624) + (t * (42460402688 + (t * ((-685709312) + (t * (-17374208)))))))))))))
    + (w * (((-1318569553920) + (t * (1141023741952 + (t * ((-228147259392) + (t * ((-6659481600) + (t * (1589489664 + (t * (-15007744)))))))))))
    + (w * (((-74414014464) + (t * (63449915392 + (t * ((-12779683840) + (t * ((-121016320) + (t * 28069888))))))))
    + (w * (((-2657402880) + (t * (2237456384 + (t * ((-450748416) + (t * 65536))))))
    + (w * ((-45121536) + (t * (37601280 + (t * (-7520256))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (w + 1)) * (w + 2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def actual_binomial_right : Expr :=
  ((((t + (-1)) * (((2 * w) + t) + 3)) * (w + 4)) * (((((w + 3) * 4) * (t + 3)) * ((((t + 2) * ((((((((2 * 3) * (t + 1)) * (((2 * w) + 4) + (-t))) * (((-4184557977600) + (t * ((-7166885806080) + (t * (4729214730240 + (t * (159227228160 + (t * ((-294376642560) + (t * (1291530240 + (t * 3228825600))))))))))))
    + (w * (((-45747039098880) + (t * ((-47896953167232) + (t * (37131895495584 + (t * (576987069456 + (t * ((-2356774731688) + (t * (49825070420 + (t * (30593677568 + (t * ((-1474867048) + (t * ((-45917560) + (t * 7787780))))))))))))))))))
    + (w * (((-214766186144256) + (t * ((-141696832590720) + (t * (134623243223328 + (t * ((-1252825468672) + (t * ((-8236663189144) + (t * (299839833840 + (t * (104722833976 + (t * ((-7312148248) + (t * ((-159139008) + (t * 31373864))))))))))))))))))
    + (w * (((-593416236734208) + (t * ((-238935995481120) + (t * (298221797171576 + (t * ((-11226854158132) + (t * ((-16897619535366) + (t * (848134228643 + (t * (191821976688 + (t * ((-16044660486) + (t * ((-217027042) + (t * 54478839))))))))))))))))))
    + (w * (((-1098451753048704) + (t * ((-238205529546080) + (t * (450706023736120 + (t * ((-30397189560672) + (t * ((-22939577839938) + (t * (1432758142464 + (t * (218141225218 + (t * ((-20598305378) + (t * ((-135936536) + (t * 53760354))))))))))))))))))
    + (w * (((-1459373352480960) + (t * ((-108869882052832) + (t * (491778952011768 + (t * ((-48043876889532) + (t * ((-21933018177272) + (t * (1604828312880 + (t * (165183081836 + (t * ((-17213755708) + (t * ((-17773668) + (t * 33336384))))))))))))))))))
    + (w * (((-1449868480325184) + (t * (56443527464560 + (t * (399920010332760 + (t * ((-51286118655140) + (t * ((-15297110545844) + (t * (1259446805154 + (t * (85962251048 + (t * ((-9843541940) + (t * (31307964 + (t * 13505598))))))))))))))))))
    + (w * (((-1104868026341760) + (t * (146207155390144 + (t * (246557073133160 + (t * ((-39380162665156) + (t * ((-7931388451966) + (t * (713673295057 + (t * (30884349532 + (t * ((-3934271462) + (t * (23852218 + (t * 3582217))))))))))))))))))
    + (w * (((-655834590862464) + (t * (138334600988464 + (t * (115936560674744 + (t * ((-22465496382760) + (t * ((-3079549479346) + (t * (296167012714 + (t * (7465738022 + (t * ((-1099965506) + (t * (8392260 + (t * 600880))))))))))))))))))
    + (w * (((-305676594482880) + (t * (85044297758464 + (t * (41376280625400 + (t * ((-9676061591668) + (t * ((-892704932892) + (t * (90146871784 + (t * (1114528152 + (t * ((-210968256) + (t * (1661236 + (t * 57924))))))))))))))))))
    + (w * (((-112073212085568) + (t * (37721925874832 + (t * (10987340221496 + (t * ((-3161878338116) + (t * ((-190436614176) + (t * (19901561580 + (t * (73046216 + (t * ((-26449072) + (t * (178664 + (t * 2448))))))))))))))))))
    + (w * (((-32186397120768) + (t * (12479675877024 + (t * (2067040473360 + (t * ((-780027626856) + (t * ((-29011729792) + (t * (3100524984 + (t * ((-4849184) + (t * ((-1951376) + (t * 8160))))))))))))))))
    + (w * (((-7160531047296) + (t * (3099922551344 + (t * (239802842208 + (t * ((-142993383280) + (t * ((-2982775840) + (t * (323028048 + (t * ((-1220576) + (t * (-64192)))))))))))))))
    + (w * (((-1209348296448) + (t * (572138808608 + (t * (6682276480 + (t * ((-18886796384) + (t * ((-184616896) + (t * (20181408 + (t * (-65088)))))))))))))
    + (w * (((-149870118912) + (t * (76285643648 + (t * ((-2985707264) + (t * ((-1698894592) + (t * ((-5076736) + (t * 571136))))))))))
    + (w * (((-12851533824) + (t * (6955964672 + (t * ((-553382912) + (t * ((-93144832) + (t * 12288))))))))
    + (w * (((-681302016) + (t * (388553472 + (t * ((-43646976) + (t * (-2348032)))))))
    + (w * ((-16822272) + (t * (10035712 + (t * (-1397760)))))))))))))))))))))))))))))))))))))))) * (((2 * w) + 3) + (-t))) * (w + 1)) * ((2 * (w + 1)) + (-t))) + ((((((((12 * ((2 * w) + 3)) * ((2 * w) + 5)) * (t + (-2))) * (w + 4)) * (t + (-3))) * (((2 * w) + t) + 2)) * ((-14529715200)
    + (w * ((-94557657600)
    + (w * ((-281826787968)
    + (w * ((-510336339904)
    + (w * ((-627732780064)
    + (w * ((-555200195760)
    + (w * ((-364334009216)
    + (w * ((-180299082176)
    + (w * ((-67648060224)
    + (w * ((-19158582800)
    + (w * ((-4033297952)
    + (w * ((-612288192)
    + (w * ((-63385984)
    + (w * ((-4006912)
    + (w * (-116736)))))))))))))))))))))))))))))) * (((((((-2) * w) + t) + (-3)) * ((((-2) * w) + t) + (-2))) * ((((-2) * w) + t) + (-1))) * (((2 * w) + t) + 4))))) * (w + 2)) + ((((((((12 * ((2 * w) + 5)) * (t + (-2))) * (w + 4)) * (t + (-3))) * (((2 * w) + t) + 2)) * (w + 1)) * ((-145297152)
    + (w * ((-526261680)
    + (w * ((-849751512)
    + (w * ((-805270276)
    + (w * ((-495845898)
    + (w * ((-207243580)
    + (w * ((-59533640)
    + (w * ((-11605144)
    + (w * ((-1469150)
    + (w * ((-109080)
    + (w * (-3608)))))))))))))))))))))) * ((((((((-(w + 1)) * ((((-2) * w) + t) + (-5))) * ((((-2) * w) + t) + (-4))) * ((((-2) * w) + t) + (-3))) * ((((-2) * w) + t) + (-2))) * (((2 * w) + t) + 3)) * (((2 * w) + t) + 4)) * (((((((((-4) * (w ^ 3)) + (-(22 * (w ^ 2))))
    + (w * (t ^ 2))) + ((5 * w) * t)) + (-(34 * w))) + (2 * (t ^ 2))) + (8 * t)) + (-16)))))) + (((((((((((2 * 3) * 12) * (((w * ((3 * w) + 10)) * ((3 * w) + 11)) * ((((34 * (w ^ 3)) + (235 * (w ^ 2))) + (530 * w)) + 389))) * ((2 * w) + 3)) * (t + (-2))) * (w + 4)) * (t + (-3))) * (((2 * w) + t) + 2)) * (w + 1)) * (w + 2)) * (((((((((((w + 1) * (w + 2)) * ((((-2) * w) + t) + (-7))) * ((((-2) * w) + t) + (-6))) * ((((-2) * w) + t) + (-5))) * ((((-2) * w) + t) + (-4))) * (((2 * w) + t) + 3)) * (((2 * w) + t) + 4)) * (((2 * w) + t) + 5)) * (((2 * w) + t) + 6)) * ((((((((((((((((((((-16) * (w ^ 5)) + ((16 * (w ^ 4)) * t)) + (-(160 * (w ^ 4)))) + ((168 * (w ^ 3)) * t)) + (-(572 * (w ^ 3)))) + (-((4 * (w ^ 2)) * (t ^ 3)))) + (-((36 * (w ^ 2)) * (t ^ 2)))) + ((536 * (w ^ 2)) * t)) + (-(944 * (w ^ 2))))
    + (w * (t ^ 4))) + (-((10 * w) * (t ^ 3)))) + (-((121 * w) * (t ^ 2)))) + ((690 * w) * t)) + (-(732 * w))) + (3 * (t ^ 4))) + (6 * (t ^ 3))) + (-(63 * (t ^ 2)))) + (366 * t)) + (-216))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem actual_binomial (m s : ℚ) : value m s actual_binomial_left = value m s actual_binomial_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_0_1_left : Expr :=
  (((((2 * w) + 1) + 1) * (((((2 ^ 2) * w) * ((1 + (2 * w)) + 2)) * (((w + 1) + 1) + (w + 1))) + (-(((((w + 1) + 1) * ((1 + (2 * w)) + 4)) * ((((2 * w) + 1) + 1) + (-2))) * (((((2 * w) + 1) + 1) + (-2)) + 1))))) * (w + 2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_0_1_right : Expr :=
  (-(((((2 ^ 2) * w) * (w + 1)) * ((w + 1) + 1)) * ((w * ((w * ((w * 4) + 12)) + 5)) + (-8))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem low_0_1 (m s : ℚ) : value m s low_0_1_left = value m s low_0_1_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_0_2_left : Expr :=
  (((3 * (w + 2)) * ((((((2 * (((2 * w) + 3) + 1)) * ((1 + w) + 1)) + ((((2 * w) + 1) + 1) * (((1 + (2 * w)) + 2) + 2))) * (((((((w + 1) + (-2)) * (((w + 1) + (-2)) + 1)) * ((w + 1) + 1)) + ((2 * (w ^ 2)) * (w + 1))) * ((w + 2) + 1)) + ((((w + 1) * ((w + 1) + (-2))) * (((w + 1) + (-2)) + 1)) * ((w + 1) + 1)))) * 6) + (-(((((((((2 * w) + 3) + 1) * ((w + 1) + 1)) * ((w + 2) + 1)) * ((2 * (1 + w)) + 4)) * ((((2 * w) + 1) + 1) + (-3))) * (((((2 * w) + 1) + 1) + (-3)) + 2)) * (((((2 * w) + 1) + 1) + (-3)) + 1))))) * (w + 3))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_0_2_right : Expr :=
  (-(((((((2 ^ 2) * w) * ((w + 1) + 1)) * ((w + 2) + 1)) * 6) * ((2 * w) + 5)) * ((w * ((w * ((w * ((w * ((2 * w) + 3)) + (-21))) + (-47))) + (-9))) + 24)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem low_0_2 (m s : ℚ) : value m s low_0_2_left = value m s low_0_2_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_0_3_left : Expr :=
  ((((((((2 * w) + 3) + 1) * ((2 * w) + 1)) * (w + 3)) * ((((((2 * (((2 * w) + 3) + 2)) * ((3 + (2 * w)) + 2)) + ((3 * (((((2 * w) + 1) + 1) + 2) + (-3))) * (((1 + w) + 1) + 1))) * (((((((((2 * ((w + 1) + (-3))) * (((w + 1) + (-3)) + 2)) * (((w + 1) + (-3)) + 1)) * ((w + 1) + 1)) + ((((w * (w + 1)) * 6) * ((w + 1) + (-2))) * (((w + 1) + (-2)) + 1))) * ((w + 2) + 1)) + (((((w * (w + 1)) * 6) * ((w + 1) + (-2))) * (((w + 1) + (-2)) + 1)) * ((w + 1) + 1))) * ((w + 3) + 1)) + ((((((2 * (w + 1)) * ((w + 1) + (-3))) * (((w + 1) + (-3)) + 2)) * (((w + 1) + (-3)) + 1)) * ((w + 1) + 1)) * ((w + 2) + 1)))) * 24) + (-((((((((((2 * (((2 * w) + 3) + 2)) * 6) * ((w + 1) + 1)) * ((w + 2) + 1)) * ((w + 3) + 1)) * ((3 + (2 * w)) + 4)) * ((((2 * w) + 1) + 1) + (-4))) * (((((2 * w) + 1) + 1) + (-4)) + 3)) * (((((2 * w) + 1) + 1) + (-4)) + 2)) * (((((2 * w) + 1) + 1) + (-4)) + 1))))) * 18) * (w + 4))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_0_3_right : Expr :=
  (-((((((((((((2 ^ 2) * w) * 3) * (((((2 * w) + 1) + 1) + 2) + (-3))) * 6) * ((w + 1) + 1)) * ((w + 2) + 1)) * ((w + 3) + 1)) * 24) * (w + (-1))) * ((2 * w) + 5)) * ((w * ((w * ((w * ((w * ((w * ((w * 8) + 44)) + (-38))) + (-551))) + (-825))) + 30)) + 540)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem low_0_3 (m s : ℚ) : value m s low_0_3_left = value m s low_0_3_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_block_0_left : Expr :=
  (((2 * w) + 3) * (((((((3 * (2 + (-((w * (w + 1)) * ((w * ((w * ((w * 4) + 12)) + 5)) + (-8)))))) * (w + 3)) + (-((w * ((2 * w) + 5)) * ((w * ((w * ((w * ((w * ((2 * w) + 3)) + (-21))) + (-47))) + (-9))) + 24)))) * 18) * (w + 4)) * ((2 * w) + 1)) + (-(((((w * 3) * (w + 2)) * ((2 * w) + 5)) * (w + (-1))) * ((w * ((w * ((w * ((w * ((w * ((w * 8) + 44)) + (-38))) + (-551))) + (-825))) + 30)) + 540)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_block_0_right : Expr :=
  ((3 * ((-3) + (-(2 * w)))) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 16) + 192)) + 792)) + 888)) + (-2283))) + (-6042))) + (-583))) + 7356)) + 1140)) + (-5364))) + (-432)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem low_block_0 (m s : ℚ) : value m s low_block_0_left = value m s low_block_0_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_1_1_left : Expr :=
  ((((((3 * (((2 * w) + 3) + 2)) * (((2 * w) + 3) + 1)) * (((2 * w) + 1) + 1)) * ((((2 * w) + 1) + 1) + 2)) * ((((2 * w) + 1) + 1) + 1)) * ((((((2 * w) * ((-1) + (-w))) * ((1 + (2 * (w + 1))) + 2)) * (((w + 1) + 1) + (w + 1))) * 6) + ((w + 1) * ((((((1 + (2 * (w + 1))) + 2) * ((w + 1) + 1)) * (((((((2 * w) + 1) + 1) + 1) + (-2)) * ((((((2 * w) + 1) + 1) + 1) + (-2)) + 1)) + ((2 ^ 2) * (((2 * w) + 1) + 1)))) * 6) + (((1 + (2 * (w + 1))) + 4) * ((((w + 1) + 1) * ((((((((2 * w) + 1) + 1) + 1) + (-3)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 1)) + (((((((2 * w) + 1) + 1) + 1) + (-2)) * ((((((2 * w) + 1) + 1) + 1) + (-2)) + 1)) * 6))) + (-(((((2 * w) + 3) * 6) * (((((2 * w) + 1) + 2) + 1) + (-2))) * ((((((2 * w) + 1) + 2) + 1) + (-2)) + 1)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_1_1_right : Expr :=
  (((((((((2 ^ 2) * (((2 * w) + 3) ^ 2)) * ((w + 1) ^ 2)) * ((w + 1) + 1)) * 4) * 6) * (w + 2)) * ((2 * w) + 5)) * ((w * ((w * ((w * ((2 * w) + 11)) + 9)) + (-8))) + 1))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem low_1_1 (m s : ℚ) : value m s low_1_1_left = value m s low_1_1_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_1_2_left : Expr :=
  ((((((3 * (((2 * w) + 3) + 2)) * (((2 * w) + 3) + 1)) * (((2 * w) + 1) + 1)) * ((((2 * w) + 1) + 1) + 1)) * (((((((-1) + (-w)) * ((((2 * (((2 * w) + 3) + 3)) * ((1 + (w + 1)) + 1)) + (((((2 * w) + 1) + 1) + 2) * (((1 + (2 * (w + 1))) + 2) + 2))) + ((2 * ((((2 * w) + 1) + 1) + 2)) * ((1 + (2 * (w + 1))) + 2)))) * (((((((w + 1) + (-2)) * (((w + 1) + (-2)) + 1)) * ((w + 1) + 1)) + ((2 * (w ^ 2)) * (w + 1))) * ((w + 2) + 1)) + ((((w + 1) * ((w + 1) + (-2))) * (((w + 1) + (-2)) + 1)) * ((w + 1) + 1)))) * 6) * 24) + ((((((2 * w) + 3) + 3) * (w + 1)) * ((w + 2) + 1)) * ((((((2 ^ 2) * ((1 + (w + 1)) + 1)) * ((w + 1) + 1)) * ((((((((2 * w) + 1) + 1) + 1) + (-3)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 1)) + ((6 * (((((2 * w) + 1) + 1) + 1) + (-2))) * ((((((2 * w) + 1) + 1) + 1) + (-2)) + 1)))) * 24) + (((2 * (1 + (w + 1))) + 4) * ((((w + 1) + 1) * (((((6 * (((((2 * w) + 1) + 1) + 1) + (-4))) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 1)) + ((((2 * (((((2 * w) + 1) + 1) + 1) + (-3))) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 1)) * 24))) + (-(((((2 * ((2 * w) + 3)) * 24) * (((((2 * w) + 1) + 2) + 1) + (-3))) * ((((((2 * w) + 1) + 2) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 2) + 1) + (-3)) + 1))))))))) * (w + 3))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_1_2_right : Expr :=
  ((((((((((2 ^ 3) * w) * ((2 * w) + 3)) * ((w + 1) ^ 2)) * ((w + 1) + 1)) * ((w + 2) + 1)) * 6) * 24) * ((2 * w) + 5)) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 4) + 52)) + 163)) + (-213))) + (-1799))) + (-2449))) + 6)) + 1212))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem low_1_2 (m s : ℚ) : value m s low_1_2_left = value m s low_1_2_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_1_3_left : Expr :=
  (((((((((2 * w) + 3) + 2) * (((2 * w) + 3) + 1)) * (((2 * w) + 1) + 1)) * (w + 3)) * (((((((-1) + (-w)) * (((((2 * w) + 3) + 3) * (((2 * (((2 * w) + 3) + 4)) * ((3 + (2 * (w + 1))) + 2)) + ((3 * ((((2 * w) + 1) + 1) + 1)) * (((1 + (w + 1)) + 1) + 1)))) + ((3 * ((((2 * w) + 1) + 1) + 1)) * (((2 * (((2 * w) + 3) + 3)) * ((1 + (w + 1)) + 1)) + (((((2 * w) + 1) + 1) + 2) * (((1 + (2 * (w + 1))) + 2) + 2)))))) * (((((((((2 * ((w + 1) + (-3))) * (((w + 1) + (-3)) + 2)) * (((w + 1) + (-3)) + 1)) * ((w + 1) + 1)) + ((((w * (w + 1)) * 6) * ((w + 1) + (-2))) * (((w + 1) + (-2)) + 1))) * ((w + 2) + 1)) + (((((w * (w + 1)) * 6) * ((w + 1) + (-2))) * (((w + 1) + (-2)) + 1)) * ((w + 1) + 1))) * ((w + 3) + 1)) + ((((((2 * (w + 1)) * ((w + 1) + (-3))) * (((w + 1) + (-3)) + 2)) * (((w + 1) + (-3)) + 1)) * ((w + 1) + 1)) * ((w + 2) + 1)))) * 24) * 120) + ((((((2 * (((2 * w) + 3) + 4)) * (((2 * w) + 3) + 3)) * (w + 1)) * ((w + 2) + 1)) * ((w + 3) + 1)) * (((((2 * ((3 + (2 * (w + 1))) + 2)) * ((w + 1) + 1)) * (((((6 * (((((2 * w) + 1) + 1) + 1) + (-4))) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 1)) + ((((2 * 24) * (((((2 * w) + 1) + 1) + 1) + (-3))) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 1)))) * 120) + ((6 * ((3 + (2 * (w + 1))) + 4)) * ((((w + 1) + 1) * ((((((24 * (((((2 * w) + 1) + 1) + 1) + (-5))) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 4)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 1)) + (((((2 * (((((2 * w) + 1) + 1) + 1) + (-4))) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 1)) * 120))) + (-((((((2 * ((2 * w) + 3)) * 120) * (((((2 * w) + 1) + 2) + 1) + (-4))) * ((((((2 * w) + 1) + 2) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 2) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 2) + 1) + (-4)) + 1))))))))) * 45) * (w + 4))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_1_3_right : Expr :=
  ((((((((((((2 ^ 4) * w) * 3) * ((w + 1) ^ 2)) * 6) * ((w + 1) + 1)) * ((w + 2) + 1)) * ((w + 3) + 1)) * 24) * 120) * ((2 * w) + 5)) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 16) + 320)) + 1856)) + 420)) + (-32497))) + (-115425))) + (-113972))) + 115495)) + 248556)) + 17055)) + (-100224)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem low_1_3 (m s : ℚ) : value m s low_1_3_left = value m s low_1_3_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_block_1_left : Expr :=
  ((((((2 * w) + 3) * ((((((((2 ^ 2) * ((2 * (w + 1)) + 1)) * 3) * (((2 * w) + 3) + 1)) * ((2 * (w + 1)) + 3)) + ((((((((2 * w) + 3) * ((w + 1) + 1)) * ((w + 1) + 2)) * 4) * (w + 2)) * ((2 * w) + 5)) * ((w * ((w * ((w * ((2 * w) + 11)) + 9)) + (-8))) + 1))) * (w + 3)) + ((((w * ((w + 1) + 1)) * ((w + 1) + 2)) * ((2 * w) + 5)) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 4) + 52)) + 163)) + (-213))) + (-1799))) + (-2449))) + 6)) + 1212)))) * 45) * (w + 4)) + ((((((2 * w) * 3) * ((w + 1) + 1)) * ((w + 1) + 2)) * ((2 * w) + 5)) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 16) + 320)) + 1856)) + 420)) + (-32497))) + (-115425))) + (-113972))) + 115495)) + 248556)) + 17055)) + (-100224))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_block_1_right : Expr :=
  ((((3 * ((w + 1) + 1)) * ((w + 1) + 2)) * ((2 * w) + 5)) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 32) + 760)) + 6412)) + 23430)) + 25231)) + (-62085))) + (-154669))) + 34565)) + 298062)) + 140670)) + (-34128))) + 25920))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem low_block_1 (m s : ℚ) : value m s low_block_1_left = value m s low_block_1_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_2_1_left : Expr :=
  ((((((((((3 * (((2 * w) + 3) + 4)) * (((2 * w) + 3) + 3)) * (((2 * w) + 3) + 2)) * (((2 * w) + 3) + 1)) * (((2 * w) + 1) + 1)) * ((((2 * w) + 1) + 1) + 4)) * ((((2 * w) + 1) + 1) + 3)) * ((((2 * w) + 1) + 1) + 2)) * ((((2 * w) + 1) + 1) + 1)) * (((((((((2 * w) * ((-1) + (-w))) * ((-1) + ((-1) + (-w)))) * ((1 + (2 * (w + 2))) + 2)) * (((w + 1) + 1) + (w + 1))) * 6) * 24) * ((w + 2) + 1)) + (((w + 1) * ((w + 1) + 1)) * ((((((1 + (2 * (w + 2))) + 2) * ((((2 * ((2 * w) + 3)) * (((((((2 * w) + 1) + 3) + 1) + (-2)) * ((((((2 * w) + 1) + 3) + 1) + (-2)) + 1)) + ((2 ^ 2) * (((2 * w) + 1) + 3)))) * 6) + (-(((w + 1) + 1) * (((((((((2 * w) + 1) + 1) + 1) + (-2)) * ((((((2 * w) + 1) + 1) + 1) + (-2)) + 1)) + ((2 ^ 2) * (((2 * w) + 1) + 1))) * 6) + (2 * ((((((((2 * w) + 1) + 1) + 1) + (-3)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 1)) + (((((((2 * w) + 1) + 1) + 1) + (-2)) * ((((((2 * w) + 1) + 1) + 1) + (-2)) + 1)) * 6)))))))) * 24) * ((w + 2) + 1)) + (((1 + (2 * (w + 2))) + 4) * ((((((2 * ((2 * w) + 3)) * ((((((((2 * w) + 1) + 3) + 1) + (-3)) * ((((((2 * w) + 1) + 3) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 3) + 1) + (-3)) + 1)) + (((((((2 * w) + 1) + 3) + 1) + (-2)) * ((((((2 * w) + 1) + 3) + 1) + (-2)) + 1)) * 6))) * 24) + (-(((w + 1) + 1) * ((((((((((2 * w) + 1) + 1) + 1) + (-3)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 1)) + (((((((2 * w) + 1) + 1) + 1) + (-2)) * ((((((2 * w) + 1) + 1) + 1) + (-2)) + 1)) * 6)) * 24) + (((((6 * (((((2 * w) + 1) + 1) + 1) + (-4))) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 1)) + ((((2 * (((((2 * w) + 1) + 1) + 1) + (-3))) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 1)) * 24)))))) * ((w + 2) + 1)) + (-((((((2 * ((2 * w) + 3)) * ((2 * (w + 1)) + 3)) * 6) * 24) * (((((2 * w) + 1) + 4) + 1) + (-2))) * ((((((2 * w) + 1) + 4) + 1) + (-2)) + 1)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_2_1_right : Expr :=
  (-(((((((((((((2 ^ 4) * (((2 * w) + 3) ^ 2)) * ((w + 1) ^ 2)) * ((2 * (w + 1)) + 3)) * ((w + 2) ^ 2)) * ((w + 1) + 1)) * 6) * 24) * ((w + 2) + 1)) * (w + 3)) * ((2 * w) + 5)) * ((2 * w) + 7)) * ((w * ((w * ((w * ((w * ((w * ((w * 4) + 44)) + 173)) + 290)) + 111)) + (-190))) + (-48))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem low_2_1 (m s : ℚ) : value m s low_2_1_left = value m s low_2_1_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_2_2_left : Expr :=
  ((((((((((((2 * w) + 3) + 4) * (((2 * w) + 3) + 3)) * (((2 * w) + 3) + 2)) * (((2 * w) + 3) + 1)) * (((2 * w) + 1) + 1)) * ((((2 * w) + 1) + 1) + 3)) * ((((2 * w) + 1) + 1) + 2)) * ((((2 * w) + 1) + 1) + 1)) * (((((((((-1) + (-w)) * ((-1) + ((-1) + (-w)))) * ((((2 * (((2 * w) + 3) + 5)) * ((1 + (w + 2)) + 1)) + (((((2 * w) + 1) + 1) + 4) * (((1 + (2 * (w + 2))) + 2) + 2))) + (((2 ^ 2) * ((((2 * w) + 1) + 1) + 4)) * ((1 + (2 * (w + 2))) + 2)))) * (((((((w + 1) + (-2)) * (((w + 1) + (-2)) + 1)) * ((w + 1) + 1)) + ((2 * (w ^ 2)) * (w + 1))) * ((w + 2) + 1)) + ((((w + 1) * ((w + 1) + (-2))) * (((w + 1) + (-2)) + 1)) * ((w + 1) + 1)))) * 6) * 24) * 120) + ((((((2 * w) + 3) + 5) * (w + 1)) * ((w + 1) + 1)) * ((((((2 ^ 2) * ((1 + (w + 2)) + 1)) * ((w + 2) + 1)) * ((((2 * ((2 * w) + 3)) * ((((((((2 * w) + 1) + 3) + 1) + (-3)) * ((((((2 * w) + 1) + 3) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 3) + 1) + (-3)) + 1)) + ((6 * (((((2 * w) + 1) + 3) + 1) + (-2))) * ((((((2 * w) + 1) + 3) + 1) + (-2)) + 1)))) * 24) + (-(((w + 1) + 1) * ((((((((((2 * w) + 1) + 1) + 1) + (-3)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 1)) + ((6 * (((((2 * w) + 1) + 1) + 1) + (-2))) * ((((((2 * w) + 1) + 1) + 1) + (-2)) + 1))) * 24) + (((((6 * (((((2 * w) + 1) + 1) + 1) + (-4))) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 1)) + ((((2 * (((((2 * w) + 1) + 1) + 1) + (-3))) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 1)) * 24))))))) * 120) + (((2 * (1 + (w + 2))) + 4) * ((((w + 2) + 1) * ((((2 * ((2 * w) + 3)) * (((((6 * (((((2 * w) + 1) + 3) + 1) + (-4))) * ((((((2 * w) + 1) + 3) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 3) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 3) + 1) + (-4)) + 1)) + ((((2 * (((((2 * w) + 1) + 3) + 1) + (-3))) * ((((((2 * w) + 1) + 3) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 3) + 1) + (-3)) + 1)) * 24))) * 120) + (-(((w + 1) + 1) * (((((((6 * (((((2 * w) + 1) + 1) + 1) + (-4))) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 1)) + ((((2 * (((((2 * w) + 1) + 1) + 1) + (-3))) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 1)) * 24)) * 120) + (6 * ((((((24 * (((((2 * w) + 1) + 1) + 1) + (-5))) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 4)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 1)) + (((((2 * (((((2 * w) + 1) + 1) + 1) + (-4))) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 1)) * 120)))))))) + (-((((((((2 ^ 2) * ((2 * w) + 3)) * ((2 * (w + 1)) + 3)) * 24) * 120) * (((((2 * w) + 1) + 4) + 1) + (-3))) * ((((((2 * w) + 1) + 4) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 4) + 1) + (-3)) + 1))))))))) * 15)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_2_2_right : Expr :=
  (-(((((((((((((2 ^ 5) * ((2 * w) + 3)) * ((w + 1) ^ 2)) * ((2 * (w + 1)) + 3)) * ((w + 2) ^ 2)) * ((w + 1) + 1)) * ((w + 2) + 1)) * 6) * 24) * 120) * ((2 * w) + 5)) * ((2 * w) + 7)) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 8) + 132)) + 858)) + 2107)) + (-2503))) + (-22917))) + (-36703))) + (-8482))) + 11340)) + (-2160))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem low_2_2 (m s : ℚ) : value m s low_2_2_left = value m s low_2_2_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_2_3_left : Expr :=
  (((((((((((2 * w) + 3) + 4) * (((2 * w) + 3) + 3)) * (((2 * w) + 3) + 2)) * (((2 * w) + 3) + 1)) * (((2 * w) + 1) + 1)) * ((((2 * w) + 1) + 1) + 2)) * ((((2 * w) + 1) + 1) + 1)) * (((((((((-1) + (-w)) * ((-1) + ((-1) + (-w)))) * ((((((2 * w) + 3) + 5) * (((2 * (((2 * w) + 3) + 6)) * ((3 + (2 * (w + 2))) + 2)) + ((3 * ((((2 * w) + 1) + 1) + 3)) * (((1 + (w + 2)) + 1) + 1)))) + (((2 * 3) * ((((2 * w) + 1) + 1) + 3)) * (((2 * (((2 * w) + 3) + 5)) * ((1 + (w + 2)) + 1)) + (((((2 * w) + 1) + 1) + 4) * (((1 + (2 * (w + 2))) + 2) + 2))))) + ((((2 * 3) * ((((2 * w) + 1) + 1) + 3)) * ((((2 * w) + 1) + 1) + 4)) * ((1 + (2 * (w + 2))) + 2)))) * (((((((((2 * ((w + 1) + (-3))) * (((w + 1) + (-3)) + 2)) * (((w + 1) + (-3)) + 1)) * ((w + 1) + 1)) + ((((w * 6) * (w + 1)) * ((w + 1) + (-2))) * (((w + 1) + (-2)) + 1))) * ((w + 2) + 1)) + (((((w * 6) * (w + 1)) * ((w + 1) + (-2))) * (((w + 1) + (-2)) + 1)) * ((w + 1) + 1))) * ((w + 3) + 1)) + ((((((2 * (w + 1)) * ((w + 1) + (-3))) * (((w + 1) + (-3)) + 2)) * (((w + 1) + (-3)) + 1)) * ((w + 1) + 1)) * ((w + 2) + 1)))) * 24) * 120) * 720) + ((((((2 * (((2 * w) + 3) + 6)) * (((2 * w) + 3) + 5)) * (w + 1)) * ((w + 1) + 1)) * ((w + 3) + 1)) * (((((2 * ((3 + (2 * (w + 2))) + 2)) * ((w + 2) + 1)) * ((((2 * ((2 * w) + 3)) * (((((6 * (((((2 * w) + 1) + 3) + 1) + (-4))) * ((((((2 * w) + 1) + 3) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 3) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 3) + 1) + (-4)) + 1)) + ((((2 * 24) * (((((2 * w) + 1) + 3) + 1) + (-3))) * ((((((2 * w) + 1) + 3) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 3) + 1) + (-3)) + 1)))) * 120) + (-(((w + 1) + 1) * (((((((6 * (((((2 * w) + 1) + 1) + 1) + (-4))) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 1)) + ((((2 * 24) * (((((2 * w) + 1) + 1) + 1) + (-3))) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-3)) + 1))) * 120) + (6 * ((((((24 * (((((2 * w) + 1) + 1) + 1) + (-5))) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 4)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 1)) + (((((2 * (((((2 * w) + 1) + 1) + 1) + (-4))) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 1)) * 120)))))))) * 720) + ((6 * ((3 + (2 * (w + 2))) + 4)) * ((((w + 2) + 1) * ((((2 * ((2 * w) + 3)) * ((((((24 * (((((2 * w) + 1) + 3) + 1) + (-5))) * ((((((2 * w) + 1) + 3) + 1) + (-5)) + 4)) * ((((((2 * w) + 1) + 3) + 1) + (-5)) + 3)) * ((((((2 * w) + 1) + 3) + 1) + (-5)) + 2)) * ((((((2 * w) + 1) + 3) + 1) + (-5)) + 1)) + (((((2 * (((((2 * w) + 1) + 3) + 1) + (-4))) * ((((((2 * w) + 1) + 3) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 3) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 3) + 1) + (-4)) + 1)) * 120))) * 720) + (-(((w + 1) + 1) * ((((((((24 * (((((2 * w) + 1) + 1) + 1) + (-5))) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 4)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 1)) + (((((2 * (((((2 * w) + 1) + 1) + 1) + (-4))) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-4)) + 1)) * 120)) * 720) + (24 * (((((((120 * (((((2 * w) + 1) + 1) + 1) + (-6))) * ((((((2 * w) + 1) + 1) + 1) + (-6)) + 5)) * ((((((2 * w) + 1) + 1) + 1) + (-6)) + 4)) * ((((((2 * w) + 1) + 1) + 1) + (-6)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-6)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-6)) + 1)) + ((((((2 * (((((2 * w) + 1) + 1) + 1) + (-5))) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 4)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 3)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 2)) * ((((((2 * w) + 1) + 1) + 1) + (-5)) + 1)) * 720)))))))) + (-(((((((((2 ^ 2) * ((2 * w) + 3)) * ((2 * (w + 1)) + 3)) * 120) * 720) * (((((2 * w) + 1) + 4) + 1) + (-4))) * ((((((2 * w) + 1) + 4) + 1) + (-4)) + 3)) * ((((((2 * w) + 1) + 4) + 1) + (-4)) + 2)) * ((((((2 * w) + 1) + 4) + 1) + (-4)) + 1))))))))) * 135)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_2_3_right : Expr :=
  (-(((((((((((((((2 ^ 5) * 3) * ((2 * w) + 3)) * 6) * ((w + 1) ^ 2)) * ((2 * (w + 1)) + 3)) * ((w + 2) ^ 2)) * ((w + 1) + 1)) * ((w + 2) + 1)) * ((w + 3) + 1)) * 24) * 120) * 720) * ((2 * w) + 7)) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 32) + 656)) + 5376)) + 12024)) + (-78318))) + (-512043))) + (-938441))) + (-299))) + 1339131)) + 137862)) + (-936900))) + (-38880))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem low_2_3 (m s : ℚ) : value m s low_2_3_left = value m s low_2_3_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_block_2_left : Expr :=
  (((((((((((((((2 ^ 2) * 3) * ((2 * (w + 1)) + 3)) * ((w + 1) + 1)) * ((2 * (w + 1)) + 1)) * (((2 * w) + 3) + 3)) * (((2 * w) + 3) + 2)) * (((2 * w) + 3) + 1)) * ((2 * (w + 2)) + 3)) + (-(((((((((2 * w) + 3) * ((w + 2) ^ 2)) * ((w + 2) + 1)) * ((w + 2) + 2)) * (w + 3)) * ((2 * w) + 5)) * ((2 * w) + 7)) * ((w * ((w * ((w * ((w * ((w * ((w * 4) + 44)) + 173)) + 290)) + 111)) + (-190))) + (-48))))) * 15) + (-((((((3 * ((w + 2) ^ 2)) * ((w + 2) + 1)) * ((w + 2) + 2)) * ((2 * w) + 5)) * ((2 * w) + 7)) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 8) + 132)) + 858)) + 2107)) + (-2503))) + (-22917))) + (-36703))) + (-8482))) + 11340)) + (-2160))))) * 135) + (-((((((3 * ((w + 2) ^ 2)) * ((w + 2) + 1)) * ((w + 2) + 2)) * ((2 * w) + 7)) * 15) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 32) + 656)) + 5376)) + 12024)) + (-78318))) + (-512043))) + (-938441))) + (-299))) + 1339131)) + 137862)) + (-936900))) + (-38880))))) * (w + 4))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def low_block_2_right : Expr :=
  (-((((((3 * ((w + 2) ^ 2)) * ((w + 2) + 1)) * ((w + 2) + 2)) * ((2 * w) + 7)) * 15) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 32) + 928)) + 12032)) + 81696)) + 281610)) + 325290)) + (-735695))) + (-2408671))) + (-1467617))) + 323517)) + (-2754882))) + (-4416120))) + (-1095120))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem low_block_2 (m s : ℚ) : value m s low_block_2_left = value m s low_block_2_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def high_1_0_left : Expr :=
  ((((4 * ((4 * (w + 1)) + 1)) * 24) * (((((((w * 2) + 1) + ((w + 1) * 2)) + 2) * (1 + (2 * (((w * 2) + 1) + 1)))) * ((w + 1) + 1)) + (((((w * 2) + 1) + ((w + 1) * 2)) + 4) * (((w + 1) + 1) + (-(((w * 2) + 3) * (((w * 2) + 1) + 2))))))) * (w + 2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def high_1_0_right : Expr :=
  (((2 * ((w + 1) + 1)) * 48) * ((4 * w) + 5))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem high_1_0 (m s : ℚ) : value m s high_1_0_left = value m s high_1_0_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def high_2_0_left : Expr :=
  (((((((4 * ((4 * (w + 1)) + 3)) * ((4 * (w + 1)) + 2)) * ((4 * (w + 1)) + 1)) * 720) * (((((((w * 2) + 1) + (2 * (w + 2))) + 2) * ((((((((((w * 2) + 1) + 3) + 1) + (-2)) * ((((((w * 2) + 1) + 3) + 1) + (-2)) + 1)) * 6) + ((((2 ^ 2) * (((((w * 2) + 1) + 3) + 1) + (-3))) * ((((((w * 2) + 1) + 3) + 1) + (-3)) + 2)) * ((((((w * 2) + 1) + 3) + 1) + (-3)) + 1))) * ((w * 2) + 3)) + (-((6 * ((w + 1) + 1)) * ((1 + (2 * (((w * 2) + 1) + 1))) + 2))))) * ((w + 2) + 1)) + (((((w * 2) + 1) + (2 * (w + 2))) + 4) * (((6 * ((((w * 2) + 3) * ((((w * 2) + 1) + 3) + ((((((w * 2) + 1) + 3) + 1) + (-2)) * ((((((w * 2) + 1) + 3) + 1) + (-2)) + 1)))) + (-((w + 1) + 1)))) * ((w + 2) + 1)) + (-(((((2 * ((w * 2) + 3)) * (((w + 1) * 2) + 3)) * (((((w * 2) + 1) + 4) + 1) + (-3))) * ((((((w * 2) + 1) + 4) + 1) + (-3)) + 2)) * ((((((w * 2) + 1) + 4) + 1) + (-3)) + 1))))))) * (w + 3)) * ((w * 2) + 5))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def high_2_0_right : Expr :=
  ((((((((((2 ^ 2) * (w + 2)) * 6) * ((w * 2) + 3)) * (((w + 1) * 2) + 3)) * ((w + 2) + 1)) * 2880) * ((4 * w) + 5)) * ((4 * w) + 7)) * ((w * ((4 * w) + 10)) + 3))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem high_2_0 (m s : ℚ) : value m s high_2_0_left = value m s high_2_0_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def high_2_1_left : Expr :=
  (((((((((4 ^ 2) * ((w + 1) + 1)) * ((4 * (w + 1)) + 3)) * ((4 * (w + 1)) + 2)) * ((4 * (w + 1)) + 1)) * 120) * ((((2 * (((((w * 2) + 1) + 1) + (2 * (w + 2))) + 2)) * ((((((w * 2) + 1) + 3) + ((((((w * 2) + 1) + 3) + 1) + (-2)) * ((((((w * 2) + 1) + 3) + 1) + (-2)) + 1))) * ((w * 2) + 3)) + (-((w + 1) + 1)))) * ((w + 2) + 1)) + ((((w * 2) + 3) * (((((w * 2) + 1) + 1) + (2 * (w + 2))) + 4)) * (((1 + (2 * (((w * 2) + 1) + 3))) * ((w + 2) + 1)) + (-(((((w + 1) * 2) + 3) * (((((w * 2) + 1) + 4) + 1) + (-2))) * ((((((w * 2) + 1) + 4) + 1) + (-2)) + 1))))))) * (w + 3)) * ((w * 2) + 5))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def high_2_1_right : Expr :=
  ((((((((((2 ^ 2) * (((w * 2) + 1) + 1)) * (w + 2)) * ((w * 2) + 3)) * (((w + 1) * 2) + 3)) * ((w + 2) + 1)) * 960) * ((4 * w) + 5)) * ((4 * w) + 7)) * ((4 * w) + 9))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem high_2_1 (m s : ℚ) : value m s high_2_1_left = value m s high_2_1_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def high_2_2_left : Expr :=
  ((((((((((4 ^ 2) * ((4 * (w + 1)) + 5)) * ((w + 1) + 1)) * ((4 * (w + 1)) + 3)) * ((4 * (w + 1)) + 2)) * ((4 * (w + 1)) + 1)) * 24) * ((((((((w * 2) + 1) + 2) + (2 * (w + 2))) + 2) * (1 + (2 * (((w * 2) + 1) + 3)))) * ((w + 2) + 1)) + ((((((w * 2) + 1) + 2) + (2 * (w + 2))) + 4) * (((w + 2) + 1) + (-((((w + 1) * 2) + 3) * (((w * 2) + 1) + 4))))))) * (w + 3)) * ((w * 2) + 5))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def high_2_2_right : Expr :=
  ((((((((2 * (((w * 2) + 1) + 2)) * (w + 2)) * (((w + 1) * 2) + 3)) * ((w + 2) + 1)) * 384) * ((4 * w) + 5)) * ((4 * w) + 7)) * ((4 * w) + 9))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem high_2_2 (m s : ℚ) : value m s high_2_2_left = value m s high_2_2_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def high_block_2_left : Expr :=
  (((2880 * ((w * ((w * 4) + 10)) + 3)) + ((((w * 2) + 1) * 960) * ((w * 4) + 9))) + ((((w * 2) + 1) * ((w * 4) + 9)) * 384))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def high_block_2_right : Expr :=
  (768 * ((w * ((w * 29) + 76)) + 27))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem high_block_2 (m s : ℚ) : value m s high_block_2_left = value m s high_block_2_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def lower_identity_left : Expr :=
  ((((((((((((((((2 ^ 2) * 4) * (w + 4)) * 5) * ((2 * w) + 5)) * ((2 * w) + 3)) * ((((((((-14529715200)
    + (w * ((-94557657600)
    + (w * ((-281826787968)
    + (w * ((-510336339904)
    + (w * ((-627732780064)
    + (w * ((-555200195760)
    + (w * ((-364334009216)
    + (w * ((-180299082176)
    + (w * ((-67648060224)
    + (w * ((-19158582800)
    + (w * ((-4033297952)
    + (w * ((-612288192)
    + (w * ((-63385984)
    + (w * ((-4006912)
    + (w * (-116736))))))))))))))))))))))))))))) * ((-3) + (-(2 * w)))) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 16) + 192)) + 792)) + 888)) + (-2283))) + (-6042))) + (-583))) + 7356)) + 1140)) + (-5364))) + (-432))) * 45) + ((((((18 * ((w + 1) ^ 2)) * (w + 2)) * ((2 * w) + 1)) * ((-145297152)
    + (w * ((-526261680)
    + (w * ((-849751512)
    + (w * ((-805270276)
    + (w * ((-495845898)
    + (w * ((-207243580)
    + (w * ((-59533640)
    + (w * ((-11605144)
    + (w * ((-1469150)
    + (w * ((-109080)
    + (w * (-3608)))))))))))))))))))))) * ((2 * w) + 5)) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 32) + 760)) + 6412)) + 23430)) + 25231)) + (-62085))) + (-154669))) + 34565)) + 298062)) + 140670)) + (-34128))) + 25920))) * 135) + (-(((((((((((3 * (((w * ((3 * w) + 10)) * ((3 * w) + 11)) * ((((34 * (w ^ 3)) + (235 * (w ^ 2))) + (530 * w)) + 389))) * 2) * 18) * ((w + 1) ^ 2)) * ((w + 2) ^ 3)) * (w + 3)) * ((2 * w) + 1)) * 45) * ((2 * w) + 3)) * ((2 * w) + 7)) * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * ((w * 32) + 928)) + 12032)) + 81696)) + 281610)) + 325290)) + (-735695))) + (-2408671))) + (-1467617))) + 323517)) + (-2754882))) + (-4416120))) + (-1095120)))))) * (((((2 * w) + 1) + 1) + 2) + (-4))) * ((((((2 * w) + 1) + 1) + 2) + (-4)) + 1)) * 6) * ((w + 1) + 1)) * ((w + 2) + 1)) * ((w + 3) + 1)) * 12) * (((2 * w) + 4) + 2)) * 24)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def lower_identity_right : Expr :=
  (((((18 * (w + 2)) * ((2 * w) + 1)) * 45) * 135) * (((((((((((((3 * w) * (w + 3)) * (w + 4)) * 5) * ((2 * w) + 3)) * 8) * (((2 * w) + 3) + 3)) * (((2 * w) + 3) + 2)) * (((2 * w) + 3) + 1)) * (((((((((2 * ((w + 1) + (-3))) * (((w + 1) + (-3)) + 2)) * (((w + 1) + (-3)) + 1)) * ((w + 1) + 1)) + ((((w * (w + 1)) * 6) * ((w + 1) + (-2))) * (((w + 1) + (-2)) + 1))) * ((w + 2) + 1)) + (((((w * (w + 1)) * 6) * ((w + 1) + (-2))) * (((w + 1) + (-2)) + 1)) * ((w + 1) + 1))) * ((w + 3) + 1)) + ((((((2 * (w + 1)) * ((w + 1) + (-3))) * (((w + 1) + (-3)) + 2)) * (((w + 1) + (-3)) + 1)) * ((w + 1) + 1)) * ((w + 2) + 1)))) * (((-4184557977600) + (4 * ((-7166885806080) + (4 * (4729214730240 + (4 * (159227228160 + (4 * ((-294376642560) + (4 * (1291530240 + (4 * 3228825600))))))))))))
    + (w * (((-45747039098880) + (4 * ((-47896953167232) + (4 * (37131895495584 + (4 * (576987069456 + (4 * ((-2356774731688) + (4 * (49825070420 + (4 * (30593677568 + (4 * ((-1474867048) + (4 * ((-45917560) + (4 * 7787780))))))))))))))))))
    + (w * (((-214766186144256) + (4 * ((-141696832590720) + (4 * (134623243223328 + (4 * ((-1252825468672) + (4 * ((-8236663189144) + (4 * (299839833840 + (4 * (104722833976 + (4 * ((-7312148248) + (4 * ((-159139008) + (4 * 31373864))))))))))))))))))
    + (w * (((-593416236734208) + (4 * ((-238935995481120) + (4 * (298221797171576 + (4 * ((-11226854158132) + (4 * ((-16897619535366) + (4 * (848134228643 + (4 * (191821976688 + (4 * ((-16044660486) + (4 * ((-217027042) + (4 * 54478839))))))))))))))))))
    + (w * (((-1098451753048704) + (4 * ((-238205529546080) + (4 * (450706023736120 + (4 * ((-30397189560672) + (4 * ((-22939577839938) + (4 * (1432758142464 + (4 * (218141225218 + (4 * ((-20598305378) + (4 * ((-135936536) + (4 * 53760354))))))))))))))))))
    + (w * (((-1459373352480960) + (4 * ((-108869882052832) + (4 * (491778952011768 + (4 * ((-48043876889532) + (4 * ((-21933018177272) + (4 * (1604828312880 + (4 * (165183081836 + (4 * ((-17213755708) + (4 * ((-17773668) + (4 * 33336384))))))))))))))))))
    + (w * (((-1449868480325184) + (4 * (56443527464560 + (4 * (399920010332760 + (4 * ((-51286118655140) + (4 * ((-15297110545844) + (4 * (1259446805154 + (4 * (85962251048 + (4 * ((-9843541940) + (4 * (31307964 + (4 * 13505598))))))))))))))))))
    + (w * (((-1104868026341760) + (4 * (146207155390144 + (4 * (246557073133160 + (4 * ((-39380162665156) + (4 * ((-7931388451966) + (4 * (713673295057 + (4 * (30884349532 + (4 * ((-3934271462) + (4 * (23852218 + (4 * 3582217))))))))))))))))))
    + (w * (((-655834590862464) + (4 * (138334600988464 + (4 * (115936560674744 + (4 * ((-22465496382760) + (4 * ((-3079549479346) + (4 * (296167012714 + (4 * (7465738022 + (4 * ((-1099965506) + (4 * (8392260 + (4 * 600880))))))))))))))))))
    + (w * (((-305676594482880) + (4 * (85044297758464 + (4 * (41376280625400 + (4 * ((-9676061591668) + (4 * ((-892704932892) + (4 * (90146871784 + (4 * (1114528152 + (4 * ((-210968256) + (4 * (1661236 + (4 * 57924))))))))))))))))))
    + (w * (((-112073212085568) + (4 * (37721925874832 + (4 * (10987340221496 + (4 * ((-3161878338116) + (4 * ((-190436614176) + (4 * (19901561580 + (4 * (73046216 + (4 * ((-26449072) + (4 * (178664 + (4 * 2448))))))))))))))))))
    + (w * (((-32186397120768) + (4 * (12479675877024 + (4 * (2067040473360 + (4 * ((-780027626856) + (4 * ((-29011729792) + (4 * (3100524984 + (4 * ((-4849184) + (4 * ((-1951376) + (4 * 8160))))))))))))))))
    + (w * (((-7160531047296) + (4 * (3099922551344 + (4 * (239802842208 + (4 * ((-142993383280) + (4 * ((-2982775840) + (4 * (323028048 + (4 * ((-1220576) + (4 * (-64192)))))))))))))))
    + (w * (((-1209348296448) + (4 * (572138808608 + (4 * (6682276480 + (4 * ((-18886796384) + (4 * ((-184616896) + (4 * (20181408 + (4 * (-65088)))))))))))))
    + (w * (((-149870118912) + (4 * (76285643648 + (4 * ((-2985707264) + (4 * ((-1698894592) + (4 * ((-5076736) + (4 * 571136))))))))))
    + (w * (((-12851533824) + (4 * (6955964672 + (4 * ((-553382912) + (4 * ((-93144832) + (4 * 12288))))))))
    + (w * (((-681302016) + (4 * (388553472 + (4 * ((-43646976) + (4 * (-2348032)))))))
    + (w * ((-16822272) + (4 * (10035712 + (4 * (-1397760)))))))))))))))))))))))))))))))))))))))) * 24) + ((((((((((((2 * (w + 1)) * 4) * (((((2 * w) + 1) + 1) + 2) + (-4))) * ((((((2 * w) + 1) + 1) + 2) + (-4)) + 1)) * ((w + 1) + 1)) * ((w + 2) + 1)) * ((w + 3) + 1)) * ((((2 * w) + 6) + 1) + (-4))) * (((((2 * w) + 6) + 1) + (-4)) + 3)) * (((((2 * w) + 6) + 1) + (-4)) + 2)) * (((((2 * w) + 6) + 1) + (-4)) + 1)) * (((-10243797929164800) + (4 * (18106941045473280 + (4 * ((-2085424284303360) + (4 * ((-11004895961579520) + (4 * (4904556565708800 + (4 * (1218938491330560 + (4 * ((-1035658726502400) + (4 * (119877622824960 + (4 * (24029658132480 + (4 * ((-4745820119040) + (4 * (221958696960 + (4 * ((-46495088640) + (4 * 3874590720))))))))))))))))))))))))
    + (w * (((-125897854558371840) + (4 * (203026953283817472 + (4 * ((-16790825431673856) + (4 * ((-109758512650074624) + (4 * (44386317556846848 + (4 * (11712581212078848 + (4 * ((-9013758407770176) + (4 * (945761576219616 + (4 * (228207108349296 + (4 * ((-45745378463184) + (4 * (1748020902192 + (4 * ((-13431091152) + (4 * ((-12334125744) + (4 * (627509904 + (4 * (113432400 + (4 * (-5134800)))))))))))))))))))))))))))))))
    + (w * (((-725770597545197568) + (4 * (1092206165470930944 + (4 * ((-71244814954489344) + (4 * ((-524938931577051264) + (4 * (195438404006815680 + (4 * (52229105416172416 + (4 * ((-37133591474794368) + (4 * (3579088520838808 + (4 * (958574082557964 + (4 * ((-191012210082260) + (4 * (6530421945564 + (4 * (739975439084 + (4 * ((-130704239004) + (4 * (3596592068 + (4 * (506305140 + (4 * (-21661300)))))))))))))))))))))))))))))))
    + (w * (((-2620744422978631680) + (4 * (3736649555480411136 + (4 * ((-219257195173130880) + (4 * ((-1597190542313689344) + (4 * (556623252814309632 + (4 * (143963049142453120 + (4 * ((-96307585430415880) + (4 * (8666355677920912 + (4 * (2408705069475748 + (4 * ((-472116061401956) + (4 * (15272712525108 + (4 * (2613941850620 + (4 * ((-375759707060) + (4 * (9180001268 + (4 * (996706916 + (4 * (-39845788)))))))))))))))))))))))))))))))
    + (w * (((-6671957334021273600) + (4 * (9102414964081987584 + (4 * ((-542286122639524608) + (4 * ((-3460853528414566432) + (4 * (1147588064489035312 + (4 * (275318941349366384 + (4 * ((-176351765208214640) + (4 * (15073915120119410 + (4 * (4099316668327177 + (4 * ((-785731295285231) + (4 * (24880741552949 + (4 * (4633853492113 + (4 * ((-598378222837) + (4 * (13824511027 + (4 * (1146139127 + (4 * (-42257559)))))))))))))))))))))))))))))))
    + (w * (((-12769060101313895424) + (4 * (16773649044463377408 + (4 * ((-1094899737734141344) + (4 * ((-5669359404029478048) + (4 * (1814391746401339184 + (4 * (388308775718337520 + (4 * ((-242257952662750914) + (4 * (19990038727426142 + (4 * (5049104184096572 + (4 * ((-943270461500950) + (4 * (29789205710572 + (4 * (5246471578450 + (4 * ((-622205279700) + (4 * (13708792854 + (4 * (857408222 + (4 * (-28696320)))))))))))))))))))))))))))))))
    + (w * (((-19116878063717102592) + (4 * (24272819530370958464 + (4 * ((-1793305737219039072) + (4 * ((-7279736244310448432) + (4 * (2274009736884091608 + (4 * (418692442777065132 + (4 * ((-258871326301504532) + (4 * (20894283936853022 + (4 * (4682115415653571 + (4 * ((-850972852324313) + (4 * (27009011181091 + (4 * (4145184060939 + (4 * ((-453538757239) + (4 * (9449037633 + (4 * (438827821 + (4 * (-13066893)))))))))))))))))))))))))))))))
    + (w * (((-22990212800944289664) + (4 * (28279624277606111232 + (4 * ((-2378502942727657664) + (4 * ((-7501706393680815136) + (4 * (2305715488490744896 + (4 * (352689607924081128 + (4 * ((-220144432769320218) + (4 * (17537147802707198 + (4 * (3349338600409658 + (4 * ((-591627563140728) + (4 * (18862365648834 + (4 * (2384760296560 + (4 * ((-240086890826) + (4 * (4650497992 + (4 * (156951016 + (4 * (-4047366)))))))))))))))))))))))))))))))
    + (w * (((-22621511741655422592) + (4 * (26993390600000840512 + (4 * ((-2567261132900471712) + (4 * ((-6303430738953588784) + (4 * (1916073134907446616 + (4 * (234853345426287892 + (4 * ((-151163513321588600) + (4 * (11937190192338458 + (4 * (1875133882191047 + (4 * ((-321745139248489) + (4 * (10233595904471 + (4 * (1019828416715 + (4 * ((-93784146075) + (4 * (1649444089 + (4 * (39247165 + (4 * (-843161)))))))))))))))))))))))))))))))
    + (w * (((-18448901048759612160) + (4 * (21372462966784267008 + (4 * ((-2272895146318014048) + (4 * ((-4365594861947615232) + (4 * (1315963493468280352 + (4 * (124045336509565320 + (4 * ((-84551142138256302) + (4 * (6618028215446282 + (4 * (827440067235448 + (4 * ((-137875285013630) + (4 * (4321516509896 + (4 * (326346550498 + (4 * ((-27087888480) + (4 * (419062438 + (4 * (6724238 + (4 * (-113180)))))))))))))))))))))))))))))))
    + (w * (((-12583419426483142656) + (4 * (14159936071111193856 + (4 * ((-1663720241656362592) + (4 * ((-2509517437094904752) + (4 * (750807332718773688 + (4 * (51651041415293892 + (4 * ((-38696116574555732) + (4 * (2989490933117794 + (4 * (288027159969313 + (4 * ((-46598750891451) + (4 * (1414336054609 + (4 * (77761694369 + (4 * ((-5720517325) + (4 * (74478515 + (4 * (751319 + (4 * (-8847)))))))))))))))))))))))))))))))
    + (w * (((-7220968050231976704) + (4 * (7896497239671698560 + (4 * ((-1013500973949810208) + (4 * ((-1202043208414130176) + (4 * (356763920355500256 + (4 * (16598787212744504 + (4 * ((-14502985451585686) + (4 * (1097073072080282 + (4 * (78671268388694 + (4 * ((-12356256099096) + (4 * (354727764654 + (4 * (13561504016 + (4 * ((-859168358) + (4 * (8800488 + (4 * (49208 + (4 * (-306)))))))))))))))))))))))))))))))
    + (w * (((-3498320371807872768) + (4 * (3719561145768339328 + (4 * ((-516196867610695392) + (4 * ((-480355853513970928) + (4 * (141226715639557240 + (4 * (3893239642624316 + (4 * ((-4439882849147744) + (4 * (325026183050588 + (4 * (16653991484864 + (4 * ((-2539271773648) + (4 * (66808293684 + (4 * (1673634444 + (4 * ((-86931520) + (4 * (621468 + (4 * 1428))))))))))))))))))))))))))))
    + (w * (((-1432594336616236032) + (4 * (1481884715205499520 + (4 * ((-220353856699362560) + (4 * ((-159924735631131872) + (4 * (46478161469088816 + (4 * (552307592151496 + (4 * ((-1103357975592824) + (4 * (76945405008304 + (4 * (2673540427656 + (4 * ((-395886841032) + (4 * (9130942456 + (4 * (137495840 + (4 * ((-5311032) + (4 * 19856))))))))))))))))))))))))))
    + (w * (((-495444652455223296) + (4 * (498973487275660416 + (4 * ((-78854131172658624) + (4 * ((-44174877514831520) + (4 * (12658556028604464 + (4 * ((-8033034804144) + (4 * ((-220256487480720) + (4 * (14329302263616 + (4 * (313843318464 + (4 * ((-45206815344) + (4 * (853901744 + (4 * (6678656 + (4 * (-147920)))))))))))))))))))))))))
    + (w * (((-144255199354571136) + (4 * (141582785253563264 + (4 * ((-23603155665796896) + (4 * ((-10049794438655328) + (4 * (2831459295205600 + (4 * ((-28661553140832) + (4 * ((-34752275925984) + (4 * (2050102313376 + (4 * (25286757408 + (4 * ((-3561738464) + (4 * (48812288 + (4 * 142848))))))))))))))))))))))
    + (w * (((-35166300341492352) + (4 * (33673076477377856 + (4 * ((-5880957215534848) + (4 * ((-1861841080994240) + (4 * (514189769354112 + (4 * ((-8596276051328) + (4 * ((-4229430458112) + (4 * (217224067200 + (4 * (1233028416 + (4 * ((-172820224) + (4 * 1284928))))))))))))))))))))
    + (w * (((-7117050530137344) + (4 * (6657128638658688 + (4 * ((-1210016216761984) + (4 * ((-276219810574848) + (4 * (74539987163520 + (4 * ((-1531247280384) + (4 * ((-382359192576) + (4 * (16041772544 + (4 * (25544320 + (4 * (-3887360)))))))))))))))))))
    + (w * (((-1181203415952384) + (4 * (1080850967880192 + (4 * ((-203149764779520) + (4 * ((-32012839060224) + (4 * (8414060533504 + (4 * ((-182504465408) + (4 * ((-24135442944) + (4 * (736523264 + (4 * (-157696)))))))))))))))))
    + (w * (((-157975671561216) + (4 * (141636483928576 + (4 * ((-27352632753152) + (4 * ((-2790483399168) + (4 * (712046789632 + (4 * ((-14397976576) + (4 * ((-947479040) + (4 * 15819264))))))))))))))
    + (w * (((-16598355259392) + (4 * (14606509469696 + (4 * ((-2879700728832) + (4 * ((-171905178624) + (4 * (42460402688 + (4 * ((-685709312) + (4 * (-17374208)))))))))))))
    + (w * (((-1318569553920) + (4 * (1141023741952 + (4 * ((-228147259392) + (4 * ((-6659481600) + (4 * (1589489664 + (4 * (-15007744)))))))))))
    + (w * (((-74414014464) + (4 * (63449915392 + (4 * ((-12779683840) + (4 * ((-121016320) + (4 * 28069888))))))))
    + (w * (((-2657402880) + (4 * (2237456384 + (4 * ((-450748416) + (4 * 65536))))))
    + (w * ((-45121536) + (4 * (37601280 + (4 * (-7520256))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem lower_identity (m s : ℚ) : value m s lower_identity_left = value m s lower_identity_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def upper_identity_left : Expr :=
  ((((((((((((((((w + 2) * (((3 * ((((((((6 * 2) * w) * (((-4184557977600) + (((2 * w) + 1) * ((-7166885806080) + (((2 * w) + 1) * (4729214730240 + (((2 * w) + 1) * (159227228160 + (((2 * w) + 1) * ((-294376642560) + (((2 * w) + 1) * (1291530240 + (((2 * w) + 1) * 3228825600))))))))))))
    + (w * (((-45747039098880) + (((2 * w) + 1) * ((-47896953167232) + (((2 * w) + 1) * (37131895495584 + (((2 * w) + 1) * (576987069456 + (((2 * w) + 1) * ((-2356774731688) + (((2 * w) + 1) * (49825070420 + (((2 * w) + 1) * (30593677568 + (((2 * w) + 1) * ((-1474867048) + (((2 * w) + 1) * ((-45917560) + (((2 * w) + 1) * 7787780))))))))))))))))))
    + (w * (((-214766186144256) + (((2 * w) + 1) * ((-141696832590720) + (((2 * w) + 1) * (134623243223328 + (((2 * w) + 1) * ((-1252825468672) + (((2 * w) + 1) * ((-8236663189144) + (((2 * w) + 1) * (299839833840 + (((2 * w) + 1) * (104722833976 + (((2 * w) + 1) * ((-7312148248) + (((2 * w) + 1) * ((-159139008) + (((2 * w) + 1) * 31373864))))))))))))))))))
    + (w * (((-593416236734208) + (((2 * w) + 1) * ((-238935995481120) + (((2 * w) + 1) * (298221797171576 + (((2 * w) + 1) * ((-11226854158132) + (((2 * w) + 1) * ((-16897619535366) + (((2 * w) + 1) * (848134228643 + (((2 * w) + 1) * (191821976688 + (((2 * w) + 1) * ((-16044660486) + (((2 * w) + 1) * ((-217027042) + (((2 * w) + 1) * 54478839))))))))))))))))))
    + (w * (((-1098451753048704) + (((2 * w) + 1) * ((-238205529546080) + (((2 * w) + 1) * (450706023736120 + (((2 * w) + 1) * ((-30397189560672) + (((2 * w) + 1) * ((-22939577839938) + (((2 * w) + 1) * (1432758142464 + (((2 * w) + 1) * (218141225218 + (((2 * w) + 1) * ((-20598305378) + (((2 * w) + 1) * ((-135936536) + (((2 * w) + 1) * 53760354))))))))))))))))))
    + (w * (((-1459373352480960) + (((2 * w) + 1) * ((-108869882052832) + (((2 * w) + 1) * (491778952011768 + (((2 * w) + 1) * ((-48043876889532) + (((2 * w) + 1) * ((-21933018177272) + (((2 * w) + 1) * (1604828312880 + (((2 * w) + 1) * (165183081836 + (((2 * w) + 1) * ((-17213755708) + (((2 * w) + 1) * ((-17773668) + (((2 * w) + 1) * 33336384))))))))))))))))))
    + (w * (((-1449868480325184) + (((2 * w) + 1) * (56443527464560 + (((2 * w) + 1) * (399920010332760 + (((2 * w) + 1) * ((-51286118655140) + (((2 * w) + 1) * ((-15297110545844) + (((2 * w) + 1) * (1259446805154 + (((2 * w) + 1) * (85962251048 + (((2 * w) + 1) * ((-9843541940) + (((2 * w) + 1) * (31307964 + (((2 * w) + 1) * 13505598))))))))))))))))))
    + (w * (((-1104868026341760) + (((2 * w) + 1) * (146207155390144 + (((2 * w) + 1) * (246557073133160 + (((2 * w) + 1) * ((-39380162665156) + (((2 * w) + 1) * ((-7931388451966) + (((2 * w) + 1) * (713673295057 + (((2 * w) + 1) * (30884349532 + (((2 * w) + 1) * ((-3934271462) + (((2 * w) + 1) * (23852218 + (((2 * w) + 1) * 3582217))))))))))))))))))
    + (w * (((-655834590862464) + (((2 * w) + 1) * (138334600988464 + (((2 * w) + 1) * (115936560674744 + (((2 * w) + 1) * ((-22465496382760) + (((2 * w) + 1) * ((-3079549479346) + (((2 * w) + 1) * (296167012714 + (((2 * w) + 1) * (7465738022 + (((2 * w) + 1) * ((-1099965506) + (((2 * w) + 1) * (8392260 + (((2 * w) + 1) * 600880))))))))))))))))))
    + (w * (((-305676594482880) + (((2 * w) + 1) * (85044297758464 + (((2 * w) + 1) * (41376280625400 + (((2 * w) + 1) * ((-9676061591668) + (((2 * w) + 1) * ((-892704932892) + (((2 * w) + 1) * (90146871784 + (((2 * w) + 1) * (1114528152 + (((2 * w) + 1) * ((-210968256) + (((2 * w) + 1) * (1661236 + (((2 * w) + 1) * 57924))))))))))))))))))
    + (w * (((-112073212085568) + (((2 * w) + 1) * (37721925874832 + (((2 * w) + 1) * (10987340221496 + (((2 * w) + 1) * ((-3161878338116) + (((2 * w) + 1) * ((-190436614176) + (((2 * w) + 1) * (19901561580 + (((2 * w) + 1) * (73046216 + (((2 * w) + 1) * ((-26449072) + (((2 * w) + 1) * (178664 + (((2 * w) + 1) * 2448))))))))))))))))))
    + (w * (((-32186397120768) + (((2 * w) + 1) * (12479675877024 + (((2 * w) + 1) * (2067040473360 + (((2 * w) + 1) * ((-780027626856) + (((2 * w) + 1) * ((-29011729792) + (((2 * w) + 1) * (3100524984 + (((2 * w) + 1) * ((-4849184) + (((2 * w) + 1) * ((-1951376) + (((2 * w) + 1) * 8160))))))))))))))))
    + (w * (((-7160531047296) + (((2 * w) + 1) * (3099922551344 + (((2 * w) + 1) * (239802842208 + (((2 * w) + 1) * ((-142993383280) + (((2 * w) + 1) * ((-2982775840) + (((2 * w) + 1) * (323028048 + (((2 * w) + 1) * ((-1220576) + (((2 * w) + 1) * (-64192)))))))))))))))
    + (w * (((-1209348296448) + (((2 * w) + 1) * (572138808608 + (((2 * w) + 1) * (6682276480 + (((2 * w) + 1) * ((-18886796384) + (((2 * w) + 1) * ((-184616896) + (((2 * w) + 1) * (20181408 + (((2 * w) + 1) * (-65088)))))))))))))
    + (w * (((-149870118912) + (((2 * w) + 1) * (76285643648 + (((2 * w) + 1) * ((-2985707264) + (((2 * w) + 1) * ((-1698894592) + (((2 * w) + 1) * ((-5076736) + (((2 * w) + 1) * 571136))))))))))
    + (w * (((-12851533824) + (((2 * w) + 1) * (6955964672 + (((2 * w) + 1) * ((-553382912) + (((2 * w) + 1) * ((-93144832) + (((2 * w) + 1) * 12288))))))))
    + (w * (((-681302016) + (((2 * w) + 1) * (388553472 + (((2 * w) + 1) * ((-43646976) + (((2 * w) + 1) * (-2348032)))))))
    + (w * ((-16822272) + (((2 * w) + 1) * (10035712 + (((2 * w) + 1) * (-1397760)))))))))))))))))))))))))))))))))))))))) * (w + 4)) * (w + 3)) * (((2 * w) + 1) + 1)) * (((2 * w) + 1) + 2)) + (((2 * w) + 1) * (((-10243797929164800) + (((2 * w) + 1) * (18106941045473280 + (((2 * w) + 1) * ((-2085424284303360) + (((2 * w) + 1) * ((-11004895961579520) + (((2 * w) + 1) * (4904556565708800 + (((2 * w) + 1) * (1218938491330560 + (((2 * w) + 1) * ((-1035658726502400) + (((2 * w) + 1) * (119877622824960 + (((2 * w) + 1) * (24029658132480 + (((2 * w) + 1) * ((-4745820119040) + (((2 * w) + 1) * (221958696960 + (((2 * w) + 1) * ((-46495088640) + (((2 * w) + 1) * 3874590720))))))))))))))))))))))))
    + (w * (((-125897854558371840) + (((2 * w) + 1) * (203026953283817472 + (((2 * w) + 1) * ((-16790825431673856) + (((2 * w) + 1) * ((-109758512650074624) + (((2 * w) + 1) * (44386317556846848 + (((2 * w) + 1) * (11712581212078848 + (((2 * w) + 1) * ((-9013758407770176) + (((2 * w) + 1) * (945761576219616 + (((2 * w) + 1) * (228207108349296 + (((2 * w) + 1) * ((-45745378463184) + (((2 * w) + 1) * (1748020902192 + (((2 * w) + 1) * ((-13431091152) + (((2 * w) + 1) * ((-12334125744) + (((2 * w) + 1) * (627509904 + (((2 * w) + 1) * (113432400 + (((2 * w) + 1) * (-5134800)))))))))))))))))))))))))))))))
    + (w * (((-725770597545197568) + (((2 * w) + 1) * (1092206165470930944 + (((2 * w) + 1) * ((-71244814954489344) + (((2 * w) + 1) * ((-524938931577051264) + (((2 * w) + 1) * (195438404006815680 + (((2 * w) + 1) * (52229105416172416 + (((2 * w) + 1) * ((-37133591474794368) + (((2 * w) + 1) * (3579088520838808 + (((2 * w) + 1) * (958574082557964 + (((2 * w) + 1) * ((-191012210082260) + (((2 * w) + 1) * (6530421945564 + (((2 * w) + 1) * (739975439084 + (((2 * w) + 1) * ((-130704239004) + (((2 * w) + 1) * (3596592068 + (((2 * w) + 1) * (506305140 + (((2 * w) + 1) * (-21661300)))))))))))))))))))))))))))))))
    + (w * (((-2620744422978631680) + (((2 * w) + 1) * (3736649555480411136 + (((2 * w) + 1) * ((-219257195173130880) + (((2 * w) + 1) * ((-1597190542313689344) + (((2 * w) + 1) * (556623252814309632 + (((2 * w) + 1) * (143963049142453120 + (((2 * w) + 1) * ((-96307585430415880) + (((2 * w) + 1) * (8666355677920912 + (((2 * w) + 1) * (2408705069475748 + (((2 * w) + 1) * ((-472116061401956) + (((2 * w) + 1) * (15272712525108 + (((2 * w) + 1) * (2613941850620 + (((2 * w) + 1) * ((-375759707060) + (((2 * w) + 1) * (9180001268 + (((2 * w) + 1) * (996706916 + (((2 * w) + 1) * (-39845788)))))))))))))))))))))))))))))))
    + (w * (((-6671957334021273600) + (((2 * w) + 1) * (9102414964081987584 + (((2 * w) + 1) * ((-542286122639524608) + (((2 * w) + 1) * ((-3460853528414566432) + (((2 * w) + 1) * (1147588064489035312 + (((2 * w) + 1) * (275318941349366384 + (((2 * w) + 1) * ((-176351765208214640) + (((2 * w) + 1) * (15073915120119410 + (((2 * w) + 1) * (4099316668327177 + (((2 * w) + 1) * ((-785731295285231) + (((2 * w) + 1) * (24880741552949 + (((2 * w) + 1) * (4633853492113 + (((2 * w) + 1) * ((-598378222837) + (((2 * w) + 1) * (13824511027 + (((2 * w) + 1) * (1146139127 + (((2 * w) + 1) * (-42257559)))))))))))))))))))))))))))))))
    + (w * (((-12769060101313895424) + (((2 * w) + 1) * (16773649044463377408 + (((2 * w) + 1) * ((-1094899737734141344) + (((2 * w) + 1) * ((-5669359404029478048) + (((2 * w) + 1) * (1814391746401339184 + (((2 * w) + 1) * (388308775718337520 + (((2 * w) + 1) * ((-242257952662750914) + (((2 * w) + 1) * (19990038727426142 + (((2 * w) + 1) * (5049104184096572 + (((2 * w) + 1) * ((-943270461500950) + (((2 * w) + 1) * (29789205710572 + (((2 * w) + 1) * (5246471578450 + (((2 * w) + 1) * ((-622205279700) + (((2 * w) + 1) * (13708792854 + (((2 * w) + 1) * (857408222 + (((2 * w) + 1) * (-28696320)))))))))))))))))))))))))))))))
    + (w * (((-19116878063717102592) + (((2 * w) + 1) * (24272819530370958464 + (((2 * w) + 1) * ((-1793305737219039072) + (((2 * w) + 1) * ((-7279736244310448432) + (((2 * w) + 1) * (2274009736884091608 + (((2 * w) + 1) * (418692442777065132 + (((2 * w) + 1) * ((-258871326301504532) + (((2 * w) + 1) * (20894283936853022 + (((2 * w) + 1) * (4682115415653571 + (((2 * w) + 1) * ((-850972852324313) + (((2 * w) + 1) * (27009011181091 + (((2 * w) + 1) * (4145184060939 + (((2 * w) + 1) * ((-453538757239) + (((2 * w) + 1) * (9449037633 + (((2 * w) + 1) * (438827821 + (((2 * w) + 1) * (-13066893)))))))))))))))))))))))))))))))
    + (w * (((-22990212800944289664) + (((2 * w) + 1) * (28279624277606111232 + (((2 * w) + 1) * ((-2378502942727657664) + (((2 * w) + 1) * ((-7501706393680815136) + (((2 * w) + 1) * (2305715488490744896 + (((2 * w) + 1) * (352689607924081128 + (((2 * w) + 1) * ((-220144432769320218) + (((2 * w) + 1) * (17537147802707198 + (((2 * w) + 1) * (3349338600409658 + (((2 * w) + 1) * ((-591627563140728) + (((2 * w) + 1) * (18862365648834 + (((2 * w) + 1) * (2384760296560 + (((2 * w) + 1) * ((-240086890826) + (((2 * w) + 1) * (4650497992 + (((2 * w) + 1) * (156951016 + (((2 * w) + 1) * (-4047366)))))))))))))))))))))))))))))))
    + (w * (((-22621511741655422592) + (((2 * w) + 1) * (26993390600000840512 + (((2 * w) + 1) * ((-2567261132900471712) + (((2 * w) + 1) * ((-6303430738953588784) + (((2 * w) + 1) * (1916073134907446616 + (((2 * w) + 1) * (234853345426287892 + (((2 * w) + 1) * ((-151163513321588600) + (((2 * w) + 1) * (11937190192338458 + (((2 * w) + 1) * (1875133882191047 + (((2 * w) + 1) * ((-321745139248489) + (((2 * w) + 1) * (10233595904471 + (((2 * w) + 1) * (1019828416715 + (((2 * w) + 1) * ((-93784146075) + (((2 * w) + 1) * (1649444089 + (((2 * w) + 1) * (39247165 + (((2 * w) + 1) * (-843161)))))))))))))))))))))))))))))))
    + (w * (((-18448901048759612160) + (((2 * w) + 1) * (21372462966784267008 + (((2 * w) + 1) * ((-2272895146318014048) + (((2 * w) + 1) * ((-4365594861947615232) + (((2 * w) + 1) * (1315963493468280352 + (((2 * w) + 1) * (124045336509565320 + (((2 * w) + 1) * ((-84551142138256302) + (((2 * w) + 1) * (6618028215446282 + (((2 * w) + 1) * (827440067235448 + (((2 * w) + 1) * ((-137875285013630) + (((2 * w) + 1) * (4321516509896 + (((2 * w) + 1) * (326346550498 + (((2 * w) + 1) * ((-27087888480) + (((2 * w) + 1) * (419062438 + (((2 * w) + 1) * (6724238 + (((2 * w) + 1) * (-113180)))))))))))))))))))))))))))))))
    + (w * (((-12583419426483142656) + (((2 * w) + 1) * (14159936071111193856 + (((2 * w) + 1) * ((-1663720241656362592) + (((2 * w) + 1) * ((-2509517437094904752) + (((2 * w) + 1) * (750807332718773688 + (((2 * w) + 1) * (51651041415293892 + (((2 * w) + 1) * ((-38696116574555732) + (((2 * w) + 1) * (2989490933117794 + (((2 * w) + 1) * (288027159969313 + (((2 * w) + 1) * ((-46598750891451) + (((2 * w) + 1) * (1414336054609 + (((2 * w) + 1) * (77761694369 + (((2 * w) + 1) * ((-5720517325) + (((2 * w) + 1) * (74478515 + (((2 * w) + 1) * (751319 + (((2 * w) + 1) * (-8847)))))))))))))))))))))))))))))))
    + (w * (((-7220968050231976704) + (((2 * w) + 1) * (7896497239671698560 + (((2 * w) + 1) * ((-1013500973949810208) + (((2 * w) + 1) * ((-1202043208414130176) + (((2 * w) + 1) * (356763920355500256 + (((2 * w) + 1) * (16598787212744504 + (((2 * w) + 1) * ((-14502985451585686) + (((2 * w) + 1) * (1097073072080282 + (((2 * w) + 1) * (78671268388694 + (((2 * w) + 1) * ((-12356256099096) + (((2 * w) + 1) * (354727764654 + (((2 * w) + 1) * (13561504016 + (((2 * w) + 1) * ((-859168358) + (((2 * w) + 1) * (8800488 + (((2 * w) + 1) * (49208 + (((2 * w) + 1) * (-306)))))))))))))))))))))))))))))))
    + (w * (((-3498320371807872768) + (((2 * w) + 1) * (3719561145768339328 + (((2 * w) + 1) * ((-516196867610695392) + (((2 * w) + 1) * ((-480355853513970928) + (((2 * w) + 1) * (141226715639557240 + (((2 * w) + 1) * (3893239642624316 + (((2 * w) + 1) * ((-4439882849147744) + (((2 * w) + 1) * (325026183050588 + (((2 * w) + 1) * (16653991484864 + (((2 * w) + 1) * ((-2539271773648) + (((2 * w) + 1) * (66808293684 + (((2 * w) + 1) * (1673634444 + (((2 * w) + 1) * ((-86931520) + (((2 * w) + 1) * (621468 + (((2 * w) + 1) * 1428))))))))))))))))))))))))))))
    + (w * (((-1432594336616236032) + (((2 * w) + 1) * (1481884715205499520 + (((2 * w) + 1) * ((-220353856699362560) + (((2 * w) + 1) * ((-159924735631131872) + (((2 * w) + 1) * (46478161469088816 + (((2 * w) + 1) * (552307592151496 + (((2 * w) + 1) * ((-1103357975592824) + (((2 * w) + 1) * (76945405008304 + (((2 * w) + 1) * (2673540427656 + (((2 * w) + 1) * ((-395886841032) + (((2 * w) + 1) * (9130942456 + (((2 * w) + 1) * (137495840 + (((2 * w) + 1) * ((-5311032) + (((2 * w) + 1) * 19856))))))))))))))))))))))))))
    + (w * (((-495444652455223296) + (((2 * w) + 1) * (498973487275660416 + (((2 * w) + 1) * ((-78854131172658624) + (((2 * w) + 1) * ((-44174877514831520) + (((2 * w) + 1) * (12658556028604464 + (((2 * w) + 1) * ((-8033034804144) + (((2 * w) + 1) * ((-220256487480720) + (((2 * w) + 1) * (14329302263616 + (((2 * w) + 1) * (313843318464 + (((2 * w) + 1) * ((-45206815344) + (((2 * w) + 1) * (853901744 + (((2 * w) + 1) * (6678656 + (((2 * w) + 1) * (-147920)))))))))))))))))))))))))
    + (w * (((-144255199354571136) + (((2 * w) + 1) * (141582785253563264 + (((2 * w) + 1) * ((-23603155665796896) + (((2 * w) + 1) * ((-10049794438655328) + (((2 * w) + 1) * (2831459295205600 + (((2 * w) + 1) * ((-28661553140832) + (((2 * w) + 1) * ((-34752275925984) + (((2 * w) + 1) * (2050102313376 + (((2 * w) + 1) * (25286757408 + (((2 * w) + 1) * ((-3561738464) + (((2 * w) + 1) * (48812288 + (((2 * w) + 1) * 142848))))))))))))))))))))))
    + (w * (((-35166300341492352) + (((2 * w) + 1) * (33673076477377856 + (((2 * w) + 1) * ((-5880957215534848) + (((2 * w) + 1) * ((-1861841080994240) + (((2 * w) + 1) * (514189769354112 + (((2 * w) + 1) * ((-8596276051328) + (((2 * w) + 1) * ((-4229430458112) + (((2 * w) + 1) * (217224067200 + (((2 * w) + 1) * (1233028416 + (((2 * w) + 1) * ((-172820224) + (((2 * w) + 1) * 1284928))))))))))))))))))))
    + (w * (((-7117050530137344) + (((2 * w) + 1) * (6657128638658688 + (((2 * w) + 1) * ((-1210016216761984) + (((2 * w) + 1) * ((-276219810574848) + (((2 * w) + 1) * (74539987163520 + (((2 * w) + 1) * ((-1531247280384) + (((2 * w) + 1) * ((-382359192576) + (((2 * w) + 1) * (16041772544 + (((2 * w) + 1) * (25544320 + (((2 * w) + 1) * (-3887360)))))))))))))))))))
    + (w * (((-1181203415952384) + (((2 * w) + 1) * (1080850967880192 + (((2 * w) + 1) * ((-203149764779520) + (((2 * w) + 1) * ((-32012839060224) + (((2 * w) + 1) * (8414060533504 + (((2 * w) + 1) * ((-182504465408) + (((2 * w) + 1) * ((-24135442944) + (((2 * w) + 1) * (736523264 + (((2 * w) + 1) * (-157696)))))))))))))))))
    + (w * (((-157975671561216) + (((2 * w) + 1) * (141636483928576 + (((2 * w) + 1) * ((-27352632753152) + (((2 * w) + 1) * ((-2790483399168) + (((2 * w) + 1) * (712046789632 + (((2 * w) + 1) * ((-14397976576) + (((2 * w) + 1) * ((-947479040) + (((2 * w) + 1) * 15819264))))))))))))))
    + (w * (((-16598355259392) + (((2 * w) + 1) * (14606509469696 + (((2 * w) + 1) * ((-2879700728832) + (((2 * w) + 1) * ((-171905178624) + (((2 * w) + 1) * (42460402688 + (((2 * w) + 1) * ((-685709312) + (((2 * w) + 1) * (-17374208)))))))))))))
    + (w * (((-1318569553920) + (((2 * w) + 1) * (1141023741952 + (((2 * w) + 1) * ((-228147259392) + (((2 * w) + 1) * ((-6659481600) + (((2 * w) + 1) * (1589489664 + (((2 * w) + 1) * (-15007744)))))))))))
    + (w * (((-74414014464) + (((2 * w) + 1) * (63449915392 + (((2 * w) + 1) * ((-12779683840) + (((2 * w) + 1) * ((-121016320) + (((2 * w) + 1) * 28069888))))))))
    + (w * (((-2657402880) + (((2 * w) + 1) * (2237456384 + (((2 * w) + 1) * ((-450748416) + (((2 * w) + 1) * 65536))))))
    + (w * ((-45121536) + (((2 * w) + 1) * (37601280 + (((2 * w) + 1) * (-7520256)))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (w + 2)) + (((((((((((2 * w) * 12) * (((2 * w) + 1) + (-3))) * (((2 * w) + 1) + (-2))) * (((2 * w) + ((2 * w) + 1)) + 2)) * ((w + 4) ^ 2)) * (((2 * w) + 1) + 1)) * (((2 * w) + 1) + 2)) * (w + 1)) * ((w * 4) + 5)) * ((((((2 * w) + 5) * (w + 3)) * ((-145297152)
    + (w * ((-526261680)
    + (w * ((-849751512)
    + (w * ((-805270276)
    + (w * ((-495845898)
    + (w * ((-207243580)
    + (w * ((-59533640)
    + (w * ((-11605144)
    + (w * ((-1469150)
    + (w * ((-109080)
    + (w * (-3608)))))))))))))))))))))) * 48) + (((((((((w * ((3 * w) + 10)) * ((3 * w) + 11)) * ((((34 * (w ^ 3)) + (235 * (w ^ 2))) + (530 * w)) + 389)) * 3) * ((2 * w) + 3)) * ((w + 2) ^ 2)) * 768) * ((w * 4) + 7)) * ((w * ((w * 29) + 76)) + 27)))))) * (((w + 2) + 1) ^ 2)) * ((((w + 2) + 1) + 1) ^ 2)) * (((2 * ((w + 2) + 1)) + (-1)) ^ 2)) * ((2 * ((w + 2) + 1)) + 1)) * ((3 * ((w + 2) + 1)) + 1)) * ((3 * ((w + 2) + 1)) + 2)) * ((3 * ((w + 1) + 2)) + 1)) * ((3 * ((w + 1) + 2)) + 2)) * ((2 * ((w + 1) + 2)) + (-1))) * ((w + 2) + (-1))) * (((2 * (w + 2)) + (-1)) ^ 2)) * ((2 * (w + 2)) + 1)) * ((3 * (w + 2)) + 1)) * ((3 * (w + 2)) + 2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def upper_identity_right : Expr :=
  (((((((((((((((((((((2 * w) * ((2 * w) + 1)) * 12) * ((2 * w) + 3)) * ((2 * w) + 5)) * (((2 * w) + 1) + (-3))) * (((2 * w) + 1) + (-2))) * (((2 * w) + ((2 * w) + 1)) + 2)) * (4 ^ 2)) * ((w + 4) ^ 2)) * (w + 3)) * (((2 * w) + 1) + 1)) * (((2 * w) + 1) + 2)) * (w + 1)) * ((4 * (w + 1)) + 6)) * ((4 * (w + 1)) + 5)) * ((w + 1) + 1)) * ((4 * (w + 1)) + 3)) * ((4 * (w + 1)) + 2)) * ((4 * (w + 1)) + 1)) * (((((((((((((((((((w * ((3 * w) + 10)) * ((3 * w) + 11)) * ((((34 * (w ^ 3)) + (235 * (w ^ 2))) + (530 * w)) + 389)) * 3) * (w + 2)) * ((7 * (((w + 2) + 1) ^ 2)) + (-1))) * ((4 * (w + 1)) + 10)) * ((4 * (w + 1)) + 9)) * ((4 * (w + 1)) + 8)) * ((4 * (w + 1)) + 7)) * ((3 * ((w + 1) + 2)) + 1)) * ((3 * ((w + 1) + 2)) + 2)) * ((2 * ((w + 1) + 2)) + (-1))) * ((w + 2) + (-1))) * (((2 * (w + 2)) + (-1)) ^ 2)) * ((2 * (w + 2)) + 1)) * ((3 * (w + 2)) + 1)) * ((3 * (w + 2)) + 2)) + ((((((((((w + 2) + 1) + 1) ^ 2) * (((2 * ((w + 2) + 1)) + (-1)) ^ 2)) * ((2 * ((w + 2) + 1)) + 1)) * ((3 * ((w + 2) + 1)) + 1)) * ((3 * ((w + 2) + 1)) + 2)) * ((((((-145297152)
    + (w * ((-526261680)
    + (w * ((-849751512)
    + (w * ((-805270276)
    + (w * ((-495845898)
    + (w * ((-207243580)
    + (w * ((-59533640)
    + (w * ((-11605144)
    + (w * ((-1469150)
    + (w * ((-109080)
    + (w * (-3608))))))))))))))))))))) * ((3 * ((w + 1) + 2)) + 1)) * ((3 * ((w + 1) + 2)) + 2)) * ((2 * ((w + 1) + 2)) + (-1))) + (-((((((((((w * ((3 * w) + 10)) * ((3 * w) + 11)) * ((((34 * (w ^ 3)) + (235 * (w ^ 2))) + (530 * w)) + 389)) * 4) * (((w + 1) + 2) ^ 2)) * ((4 * ((w + 1) + 2)) + (-1))) * ((4 * ((w + 1) + 2)) + 1)) * ((4 * ((w + 1) + 2)) + 2)) * (((w + 1) + 2) + (-1))) * ((2 * ((w + 1) + 2)) + 1))))) * ((((w + 2) ^ 2) * 7) + (-1)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem upper_identity (m s : ℚ) : value m s upper_identity_left = value m s upper_identity_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def factor_width_left : Expr :=
  (((((((((-14529715200)
    + (w * ((-94557657600)
    + (w * ((-281826787968)
    + (w * ((-510336339904)
    + (w * ((-627732780064)
    + (w * ((-555200195760)
    + (w * ((-364334009216)
    + (w * ((-180299082176)
    + (w * ((-67648060224)
    + (w * ((-19158582800)
    + (w * ((-4033297952)
    + (w * ((-612288192)
    + (w * ((-63385984)
    + (w * ((-4006912)
    + (w * (-116736))))))))))))))))))))))))))))) * 3) * ((3 * ((w + 1) + 2)) + 1)) * ((3 * ((w + 1) + 2)) + 2)) * ((2 * ((w + 1) + 2)) + (-1))) * ((3 * (w + 2)) + 1)) * ((3 * (w + 2)) + 2)) * ((2 * (w + 2)) + (-1)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def factor_width_right : Expr :=
  (((((((4 * ((((((-145297152)
    + (w * ((-526261680)
    + (w * ((-849751512)
    + (w * ((-805270276)
    + (w * ((-495845898)
    + (w * ((-207243580)
    + (w * ((-59533640)
    + (w * ((-11605144)
    + (w * ((-1469150)
    + (w * ((-109080)
    + (w * (-3608))))))))))))))))))))) * ((3 * ((w + 1) + 2)) + 1)) * ((3 * ((w + 1) + 2)) + 2)) * ((2 * ((w + 1) + 2)) + (-1))) + (-((((((((((w * ((3 * w) + 10)) * ((3 * w) + 11)) * ((((34 * (w ^ 3)) + (235 * (w ^ 2))) + (530 * w)) + 389)) * 4) * (((w + 1) + 2) ^ 2)) * ((4 * ((w + 1) + 2)) + (-1))) * ((4 * ((w + 1) + 2)) + 1)) * ((4 * ((w + 1) + 2)) + 2)) * (((w + 1) + 2) + (-1))) * ((2 * ((w + 1) + 2)) + 1))))) * ((w + 2) ^ 2)) * ((4 * (w + 2)) + (-1))) * ((4 * (w + 2)) + 1)) * ((4 * (w + 2)) + 2)) * ((w + 2) + (-1))) * ((2 * (w + 2)) + 1))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem factor_width (m s : ℚ) : value m s factor_width_left = value m s factor_width_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def forcing_step_left : Expr :=
  ((((((((4 * (w + 1)) + 10) * ((4 * (w + 1)) + 9)) * ((4 * (w + 1)) + 8)) * ((4 * (w + 1)) + 7)) * (((w + 2) + 2) ^ 2)) * (((2 * (w + 2)) + 3) ^ 2)) * ((2 * (w + 2)) + 1))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 5000000 in
private def forcing_step_right : Expr :=
  (((((((((w + 2) + 1) * 4) * ((((w + 2) + 1) + 1) ^ 2)) * ((2 * ((w + 2) + 1)) + (-1))) * (((2 * ((w + 2) + 1)) + 1) ^ 2)) * ((((w + 2) + 1) * 4) + (-1))) * ((((w + 2) + 1) * 4) + 1)) * ((((w + 2) + 1) * 4) + 2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem forcing_step (m s : ℚ) : value m s forcing_step_left = value m s forcing_step_right :=
  equal_of_coefficients _ _ (by decide +kernel) m s

end A181198Reduction.Certificate.Polynomial.Tables
end

section
namespace A181198Reduction.Certificate

def complement (m s : ℚ) : ℚ := (2*m+3-s)*(2*m+2-s)/s

def width0Num (m s : ℚ) : ℚ :=
  (-2*m + s - 3)*(-2*m + s - 2)*(-2*m + s - 1)*(2*m + s + 4)

def width0Den (m s : ℚ) : ℚ :=
  2*s*(m + 1)*(s + 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem bin_width_0 {m s : ℚ} (hm : 2 ≤ m) (hs : 4 ≤ s) (upper : s ≤ 2*m) :
    weightQ m s 0 0 * bQ m s 0 * complement m s =
      width0Num m s / width0Den m s := by
  have mp : 0 < m := by linarith
  have hc : 0 < 2*(m+1)-s := by linarith
  have sp : 0 < s := by linarith
  have hp : 0 < 2*m+2-s := by linarith
  have hq : 0 < 2*m+2-s+1 := by linarith
  have hr : 0 < 2*m+2-s+2 := by linarith
  unfold width0Num width0Den complement
  norm_num [weightQ,bQ,dQ,chooseQ,riseQ]
  field_simp
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.bin_width_0 m s

def width1Num (m s : ℚ) : ℚ :=
  -(m + 1)*(-2*m + s - 5)*(-2*m + s - 4)*(-2*m + s - 3)*(-2*m + s - 2)*(2*m + s + 3)*(2*m + s + 4)*(-4*m^3 - 22*m^2 + m*s^2 + 5*m*s - 34*m + 2*s^2 + 8*s - 16)

def width1Den (m s : ℚ) : ℚ :=
  2*s*(m + 2)*(2*m + 3)*(s + 1)*(s + 2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem bin_width_1 {m s : ℚ} (hm : 2 ≤ m) (hs : 4 ≤ s) (upper : s ≤ 2*m) :
    weightQ m s 1 0 * bQ m s 1 * complement m s =
      width1Num m s / width1Den m s := by
  have mp : 0 < m := by linarith
  have hc : 0 < 2*(m+1)-s := by linarith
  have sp : 0 < s := by linarith
  have hp : 0 < 2*m+2-s := by linarith
  have hq : 0 < 2*m+2-s+1 := by linarith
  have hr : 0 < 2*m+2-s+2 := by linarith
  unfold width1Num width1Den complement
  norm_num [weightQ,bQ,dQ,chooseQ,riseQ]
  field_simp
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.bin_width_1 m s

def width2Num (m s : ℚ) : ℚ :=
  (m + 1)*(m + 2)*(-2*m + s - 7)*(-2*m + s - 6)*(-2*m + s - 5)*(-2*m + s - 4)*(2*m + s + 3)*(2*m + s + 4)*(2*m + s + 5)*(2*m + s + 6)*(-16*m^5 + 16*m^4*s - 160*m^4 + 168*m^3*s - 572*m^3 - 4*m^2*s^3 - 36*m^2*s^2 + 536*m^2*s - 944*m^2 + m*s^4 - 10*m*s^3 - 121*m*s^2 + 690*m*s - 732*m + 3*s^4 + 6*s^3 - 63*s^2 + 366*s - 216)

def width2Den (m s : ℚ) : ℚ :=
  4*s*(m + 3)*(2*m + 5)*(s + 1)*(s + 2)*(s + 3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem bin_width_2 {m s : ℚ} (hm : 2 ≤ m) (hs : 4 ≤ s) (upper : s ≤ 2*m) :
    weightQ m s 2 0 * bQ m s 2 * complement m s =
      width2Num m s / width2Den m s := by
  have mp : 0 < m := by linarith
  have hc : 0 < 2*(m+1)-s := by linarith
  have sp : 0 < s := by linarith
  have hp : 0 < 2*m+2-s := by linarith
  have hq : 0 < 2*m+2-s+1 := by linarith
  have hr : 0 < 2*m+2-s+2 := by linarith
  unfold width2Num width2Den complement
  norm_num [weightQ,bQ,dQ,chooseQ,riseQ]
  field_simp
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.bin_width_2 m s

end A181198Reduction.Certificate
end

section
namespace A181198Reduction.Certificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
/-- The second interior identity holds up to and including the last common
rank. Only denominators are cancelled in the three individual width steps. -/
theorem actual_binomial {m s : ℚ} (hm : 2 ≤ m) (hs : 4 ≤ s) (upper : s ≤ 2*m) :
    ((s+2*m+3)/(s+1))*z m (s+1)-z m s = remainder m s * complement m s := by
  have mp : 0 < m := by linarith
  have sp : 0 < s := by linarith
  have s1 : 0 < s-1 := by linarith
  have s2 : 0 < s-2 := by linarith
  have s3 : 0 < s-3 := by linarith
  have commonPos : 0 < common m := by unfold common; positivity
  have splitRhs : remainder m s * complement m s =
      (2*m+4-s)*r m s*complement m s +
      x0 m*(weightQ m s 0 0 * bQ m s 0 * complement m s) +
      x1 m*(weightQ m s 1 0 * bQ m s 1 * complement m s) +
      weightQ m s 2 0 * bQ m s 2 * complement m s := by unfold remainder; ring
  rw [splitRhs, bin_width_0 hm hs upper, bin_width_1 hm hs upper, bin_width_2 hm hs upper]
  unfold z r x0 x1 complement width0Den width1Den width2Den zDen rDen middleDen widthDen
  rw [show s+1-3=s-2 by ring, show s+1-2=s-1 by ring, show s+1-1=s by ring,
      show s+1+1=s+2 by ring, show s+1+2=s+3 by ring,
      show 2*m+(s+1)+2=2*m+s+3 by ring]
  field_simp
  unfold zNum rNum x0Num x1Num width0Num width1Num width2Num common
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.actual_binomial m s

end A181198Reduction.Certificate
end

section
namespace A181198Reduction

/-- A width's contribution at a common rank after shifting the moment indices. -/
def commonTerm (m j s : ℕ) : ℚ :=
  ordinaryRank m j s * moment m s 0 + rankWeight (m+j) s * binRank m j s

def combinedTerm (m s : ℕ) : ℚ :=
  Certificate.x0 m * commonTerm m 0 s + Certificate.x1 m * commonTerm m 1 s +
    commonTerm m 2 s

def combinedFlux (m s : ℕ) : ℚ :=
  flux m (fun k => Certificate.r m k) s + binFlux m (fun k => Certificate.z m k) s

private theorem width_bin (m j s : ℕ) (hs : 0 < s) (hi : s ≤ 2*m) :
    rankWeight (m+j) s * binRank m j s =
      (rankWeight m s * ((2*m+1).choose s : ℚ)) *
      (weightQ m s j 0 * Certificate.bQ m s j) := by
  rw [normalized_binomial_term m j s hs (by omega),weightQ_nat _ _ _ _ hs (by omega),
    Certificate.bQ_nat _ _ _ (by omega)]

theorem combined_step (m s : ℕ) (hm : 2 ≤ m) (hs : 4 ≤ s) (hi : s ≤ 2*m) :
    combinedTerm m s = combinedFlux m (s+1) - combinedFlux m s := by
  have ordinary := ordinary_adjoint m s hm hs hi
  have momentStep := weighted_adjoint m s (by omega) (by omega) (fun k => Certificate.r m k)
  have binStep := binomial_flux_step m s (fun k => Certificate.z m k)
  have cert := Certificate.actual_binomial (m:=(m:ℚ)) (s:=(s:ℚ))
    (by exact_mod_cast hm) (by exact_mod_cast hs) (by exact_mod_cast hi)
  simp only [Nat.cast_add,Nat.cast_one] at binStep
  rw [cert] at binStep
  let D : ℚ := fac (2*m+1)*fac (2*m+2)*((2*m+2+s).choose s:ℚ)
  have ratio : rankWeight m s * ((2*m+1).choose s:ℚ) =
      D * Certificate.complement m s := weight_choose m s (by omega)
  change D * (Certificate.remainder m s * Certificate.complement m s) = _ at binStep
  rw [show D * (Certificate.remainder m s * Certificate.complement m s) =
    (D * Certificate.complement m s) * Certificate.remainder m s by ring, ← ratio] at binStep
  unfold Certificate.remainder at binStep
  unfold combinedTerm commonTerm combinedFlux
  rw [width_bin m 0 s (by omega) hi, width_bin m 1 s (by omega) hi,
      width_bin m 2 s (by omega) hi]
  linear_combination (norm := ring) moment m s 0 * ordinary + momentStep + binStep

/-- The full common interval, including the singleton interval at m=2. -/
theorem common_interval_sum (m : ℕ) (hm : 2 ≤ m) :
    ∑ s ∈ Finset.Icc 4 (2*m), combinedTerm m s = combinedFlux m (2*m+1) - combinedFlux m 4 := by
  have partialSum (k : ℕ) (hi : 4+k ≤ 2*m) :
      ∑ s ∈ Finset.Icc 4 (4+k), combinedTerm m s =
        combinedFlux m (4+k+1) - combinedFlux m 4 := by
    induction k with
    | zero => simpa using combined_step m 4 hm (by omega) hi
    | succ k ih =>
      rw [show 4+(k+1)=(4+k)+1 by omega, Finset.sum_Icc_succ_top (by omega),ih (by omega),
        combined_step m (4+k+1) hm (by omega) hi]
      ring
  simpa [show 4+(2*m-4)=2*m by omega] using partialSum (2*m-4) (by omega)

end A181198Reduction
end

section
namespace A181198Reduction.Boundary

def mass (m : ℕ) : ℚ := fac (2*m+1)*fac (2*m+2)

def chooseSmall (x : ℚ) (k : ℕ) : ℚ := riseQ (x+1-k) k / fac k

theorem choose_small (a k : ℕ) : (a.choose k : ℚ) = chooseSmall a k := by
  rw [chooseSmall,riseQ_falling,Nat.descFactorial_eq_factorial_mul_choose]
  unfold fac
  push_cast
  field_simp

private theorem fac_rise (a k : ℕ) : fac (a+k) = fac a * riseQ ((a:ℚ)+1) k := by
  rw [show (a:ℚ)+1=((a+1:ℕ):ℚ) by push_cast; rfl,riseQ_cast]
  unfold fac
  exact_mod_cast (a.factorial_mul_ascFactorial k).symm

def fracRise (x : ℚ) (j k : ℕ) :=
  if k ≤ j then riseQ (x+1) (j-k) else (riseQ (x+1+j-k) (k-j))⁻¹

theorem fac_difference (a j k : ℕ) (h : k ≤ a+j) :
    fac (a+j-k) = fac a * fracRise a j k := by
  unfold fracRise
  split
  · rename_i le
    rw [← fac_rise,show a+j-k=a+(j-k) by omega]
  · rename_i lt
    have eq := fac_rise (a+j-k) (k-j)
    rw [show a+j-k+(k-j)=a by omega] at eq
    have arg : ((a+j-k:ℕ):ℚ)+1=(a:ℚ)+1+j-k := by rw [Nat.cast_sub h]; push_cast; ring
    rw [← arg,eq]
    have nz : riseQ ((a+j-k:ℕ)+1:ℚ) (k-j) ≠ 0 := by
      rw [show ((a+j-k:ℕ):ℚ)+1=((a+j-k+1:ℕ):ℚ) by push_cast; rfl,riseQ_cast]
      exact_mod_cast (Nat.ne_of_gt (Nat.ascFactorial_pos (a+j-k) (k-j)))
    field_simp [nz]

def lowWeight (m : ℚ) (j k : ℕ) : ℚ :=
  riseQ (2*m+3) (2*j+k) * fracRise (2*m+1) (2*j+2) k / k

theorem lower_weight (m j k : ℕ) (h : k ≤ 2*m+3+2*j) :
    rankWeight (m+j) k = mass m * lowWeight m j k := by
  unfold rankWeight mass lowWeight
  rw [show 2*(m+j)+2+k=2*m+2+(2*j+k) by omega,fac_rise,
    show 2*(m+j)+3-k=(2*m+1)+(2*j+2)-k by omega,fac_difference _ _ _ (by omega)]
  push_cast
  ring

def smallMoment (m : ℚ) (k : ℕ) : ℚ :=
  ∑ c ∈ Finset.range (k+1), chooseSmall m c * chooseSmall m (k-c) / (m+c+1)

theorem low_moment (m k : ℕ) : moment m k 0 = smallMoment m k := by
  simp only [moment,smallMoment,choose_small,Nat.cast_zero,add_zero]

def tailChoose (m : ℚ) (offset δ e : ℕ) : ℚ :=
  if offset+e ≤ δ then chooseSmall (2*m+1+δ) (δ-(offset+e)) else 0

theorem tail_choose (m d δ e : ℕ) :
    ((2*m+1+δ).choose (2*m+1+d+e):ℚ) = tailChoose m d δ e := by
  unfold tailChoose
  split
  · rw [← Nat.choose_symm (show 2*m+1+d+e ≤ 2*m+1+δ by omega),
      show 2*m+1+δ-(2*m+1+d+e)=δ-(d+e) by omega,choose_small]
    push_cast
    rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

def rawPart (m : ℚ) (C : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | j+1,e => (C (2*j+1) (e+1) + 2*C (2*j+1) e -
      (m+j+1)*(rawPart m C j e+rawPart m C j (e+1))) / (2*(2*(m+j)+3))

def rawRank (m s : ℚ) (j : ℕ) (C : ℕ → ℕ → ℚ) : ℚ :=
  (s+2*(m+j)+2)*rawPart m C j 0 +
    ((s+2*(m+j)+4)/2)*(rawPart m C j 1-C (2*j) 1/(m+j+1))

private theorem raw_part (m k j e : ℕ) (C : ℕ → ℕ → ℚ)
    (h : ∀ δ t, ((2*m+1+δ).choose (k+t):ℚ)=C δ t) :
    binPart m j (k+e) = rawPart m C j e := by
  induction j generalizing e with
  | zero => rfl
  | succ j ih =>
    simp only [binPart,rawPart,show 2*(m+j)+2=2*m+1+(2*j+1) by omega,
      Nat.add_assoc k e 1, h, ih, Nat.cast_add]

theorem raw_rank (m k j : ℕ) (C : ℕ → ℕ → ℚ)
    (h : ∀ δ t, ((2*m+1+δ).choose (k+t):ℚ)=C δ t) :
    binRank m j k = rawRank m k j C := by
  unfold binRank rawRank
  rw [show 2*(m+j)+1=2*m+1+2*j by omega,h,
    raw_part m k j 1 C h,← Nat.add_zero k,raw_part m k j 0 C h]
  simp only [Nat.add_zero,Nat.cast_add]

theorem low_binRank (m k j : ℕ) :
    binRank m j k = rawRank m k j (fun δ e => chooseSmall (2*(m:ℚ)+1+δ) (k+e)) := by
  apply raw_rank
  intro δ e
  rw [choose_small]; push_cast; rfl

theorem high_binRank (m d j : ℕ) :
    binRank m j (2*m+1+d) = rawRank m (2*(m:ℚ)+1+d) j (tailChoose m d) := by
  rw [raw_rank _ _ _ _ (tail_choose m d)]
  push_cast
  rfl

end A181198Reduction.Boundary
end

section
namespace A181198Reduction.Boundary

private theorem fac_nz (a : ℕ) : fac a ≠ 0 := by
  unfold fac; exact_mod_cast a.factorial_ne_zero

private theorem fac_step (a : ℕ) : fac (a+1)=((a:ℚ)+1)*fac a := by
  simp [fac,Nat.factorial_succ]

private theorem multiple (a k : ℕ) :
    fac (a+k)=fac a*riseQ ((a:ℚ)+1) k := by
  rw [show (a:ℚ)+1=((a+1:ℕ):ℚ) by push_cast; rfl,riseQ_cast]
  unfold fac
  exact_mod_cast (a.factorial_mul_ascFactorial k).symm

def lowCatalan (m : ℚ) (j : ℕ) : ℚ :=
  riseQ (2*m+2) (2*j)*riseQ (2*m+3) (2*j)*2*(2*(m+j)+3)/((m+j+1)*(m+j+2))

theorem catalan_base (b : ℕ) :
    scale b*(catalan (b+1):ℚ)^2 = mass b*(2*(2*(b:ℚ)+3)/((b+1)*(b+2))) := by
  have h := succ_mul_catalan_eq_centralBinom (b+1)
  have hf := Nat.choose_mul_factorial_mul_factorial (show b+1 ≤ 2*(b+1) by omega)
  rw [show 2*(b+1)-(b+1)=b+1 by omega,← Nat.centralBinom,← h] at hf
  have eq := congrArg (fun x : ℕ => (x:ℚ)) hf
  change (((((b+1)+1)*catalan (b+1))*(b+1).factorial*(b+1).factorial:ℕ):ℚ) =
    fac (2*(b+1)) at eq
  rw [show 2*(b+1)=2*b+2 by omega,fac_step (2*b+1)] at eq
  push_cast at eq
  change (((b:ℚ)+1+1)*(catalan (b+1):ℚ))*fac (b+1)*fac (b+1)=_ at eq
  have solved : (catalan (b+1):ℚ) = ((2*(b:ℚ)+1+1)*fac (2*b+1)) /
      (((b:ℚ)+1+1)*fac (b+1)^2) := by
    apply (eq_div_iff (by have := fac_nz (b+1); positivity)).mpr
    linear_combination (norm := ring) eq
  rw [solved]
  unfold scale mass
  rw [fac_step (b+1),fac_step b,fac_step (2*b+1)]
  push_cast
  field_simp [fac_nz]
  ring

theorem low_catalan (m j : ℕ) :
    scale (m+j)*(catalan (m+j+1):ℚ)^2 = mass m*lowCatalan m j := by
  rw [catalan_base]
  unfold mass lowCatalan
  rw [show 2*(m+j)+1=2*m+1+2*j by omega, multiple (2*m+1),
    show 2*(m+j)+2=2*m+2+2*j by omega, multiple (2*m+2)]
  push_cast
  ring

def lowFlux (m : ℚ) : ℚ :=
  8*m*lowWeight m 0 4*smallMoment m 3*Certificate.r m 4 +
  chooseSmall (2*m+6) 4*Certificate.z m 4

theorem lower_flux (m : ℕ) (hm : 2 ≤ m) : combinedFlux m 4 = mass m*lowFlux m := by
  unfold combinedFlux flux binFlux lowFlux
  have lw := lower_weight m 0 4 (by omega)
  simp only [Nat.add_zero] at lw
  rw [lw,show 4-1=3 by decide,low_moment,choose_small]
  unfold mass
  push_cast
  ring

def highWeight (m : ℚ) (j d : ℕ) : ℚ :=
  riseQ (4*m+4) (2*j+d)*fac (2*j+2-d)/(2*m+1+d)

theorem upper_weight (m j d : ℕ) :
    rankWeight (m+j) (2*m+1+d) = fac (4*m+3)*highWeight m j d := by
  unfold rankWeight highWeight
  rw [show 2*(m+j)+2+(2*m+1+d)=4*m+3+(2*j+d) by omega, multiple,
    show 2*(m+j)+3-(2*m+1+d)=2*j+2-d by omega]
  push_cast
  ring

theorem top_moment (m : ℕ) : moment m (2*m) 0 = 1/(2*(m:ℚ)+1) := by
  unfold moment
  rw [Finset.sum_eq_single m]
  · rw [show 2*m-m=m by omega]
    simp only [Nat.choose_self,Nat.cast_one,Nat.cast_zero,add_zero,one_mul]
    ring
  · intro c _ hc
    rcases lt_or_gt_of_ne hc with h|h
    · simp [Nat.choose_eq_zero_of_lt (show m < 2*m-c by omega)]
    · simp [Nat.choose_eq_zero_of_lt h]
  · simp [Finset.mem_range,show m < 2*m+1 by omega]

theorem top_diagonal (m : ℕ) :
    mass m * ((2*m+2+(2*m+1)).choose (2*m+1):ℚ) = fac (4*m+3) := by
  have eq := Nat.choose_mul_factorial_mul_factorial (show 2*m+1 ≤ 2*m+2+(2*m+1) by omega)
  rw [show 2*m+2+(2*m+1)-(2*m+1)=2*m+2 by omega,
    show 2*m+2+(2*m+1)=4*m+3 by omega] at eq
  rw [show 2*m+2+(2*m+1)=4*m+3 by omega]
  unfold mass fac
  exact_mod_cast (by simpa only [mul_comm,mul_left_comm,mul_assoc] using eq :
    (2*m+1).factorial*(2*m+2).factorial*((4*m+3).choose (2*m+1))=(4*m+3).factorial)

def highFlux (m : ℚ) : ℚ := 6*Certificate.r m (2*m+1)/(2*m+1)+Certificate.z m (2*m+1)

theorem upper_flux (m : ℕ) : combinedFlux m (2*m+1) = fac (4*m+3)*highFlux m := by
  unfold combinedFlux flux binFlux highFlux
  rw [show 2*m+1-1=2*m by omega,top_moment,← mass,top_diagonal]
  have w := upper_weight m 0 0
  simp only [Nat.add_zero] at w
  rw [w]
  norm_num [highWeight,riseQ,fac] at *
  field_simp
  ring

end A181198Reduction.Boundary
end

section
namespace A181198Reduction.Boundary

def shift (m : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => -(m+j+1)/(2*(2*(m+j)+3))*shift m j

theorem shift_cast (m j : ℕ) : shiftFactor m j = shift m j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [shiftFactor,shift,ih,Nat.cast_add]

def lowSlice (m : ℚ) (j t e s : ℕ) : ℚ :=
  if t+e < s then lowWeight m j (s-(t+e)) * shift m j * (j.choose t:ℚ) *
    (((s-(t+e):ℕ):ℚ)+2*(m+j)+2+2*e) / 2^e else 0

private theorem slice_cast (m j t e s : ℕ) (hi : s ≤ 2*m) :
    atBaseRank m j t e s = mass m * lowSlice m j t e s := by
  unfold atBaseRank lowSlice
  by_cases h : t+e < s
  · rw [if_pos ⟨h,by omega⟩,if_pos h,sliceWeight,lower_weight _ _ _ (by omega),shift_cast]
    push_cast
    ring
  · simp [h]

def lowTerm (m : ℚ) (j s : ℕ) : ℚ :=
  (∑ t ∈ Finset.range (j+1), (lowSlice m j t 0 s + lowSlice m j t 1 s))*smallMoment m s +
    lowWeight m j s*rawRank m s j (fun δ e => chooseSmall (2*m+1+δ) (s+e))

theorem common_low (m j s : ℕ) (hi : s ≤ 2*m) :
    commonTerm m j s = mass m * lowTerm m j s := by
  simp only [commonTerm,ordinaryRank,slice_cast _ _ _ _ _ hi,low_moment,lowTerm,
    low_binRank,lower_weight m j s (by omega),← mul_add,← Finset.mul_sum]
  ring

def lowBlock (m : ℚ) (j : ℕ) : ℚ :=
  lowCatalan m j + lowTerm m j 1 + lowTerm m j 2 + lowTerm m j 3

def highTerm (m : ℚ) (j d : ℕ) : ℚ :=
  highWeight m j d * rawRank m (2*m+1+d) j (tailChoose m d)

theorem tail_term (m j d : ℕ) :
    rankWeight (m+j) (2*m+1+d) * binRank m j (2*m+1+d) =
      fac (4*m+3)*highTerm m j d := by
  rw [upper_weight,high_binRank,highTerm,mul_assoc]

def highBlock (m : ℚ) (j : ℕ) : ℚ :=
  ∑ d ∈ Finset.range (2*j), highTerm m j d

end A181198Reduction.Boundary
end

section
namespace A181198Reduction.Boundary

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_0_1 {m : ℚ} (hm : 2 ≤ m) :
    lowTerm m 0 1 = (-m*(2*m + 3)*(4*m^3 + 12*m^2 + 5*m - 8)) / (m + 2) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.low_0_1 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_0_2 {m : ℚ} (hm : 2 ≤ m) :
    lowTerm m 0 2 = (-m*(2*m + 3)*(2*m + 5)*(2*m^5 + 3*m^4 - 21*m^3 - 47*m^2 - 9*m + 24)) / (3*(m + 1)*(m + 2)*(m + 3)) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.low_0_2 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_0_3 {m : ℚ} (hm : 2 ≤ m) :
    lowTerm m 0 3 = (-m*(m - 1)*(2*m + 3)*(2*m + 5)*(8*m^6 + 44*m^5 - 38*m^4 - 551*m^3 - 825*m^2 + 30*m + 540)) / (18*(m + 1)*(m + 3)*(m + 4)*(2*m + 1)) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.low_0_3 m m

def low0 (m : ℚ) : ℚ := (-(2*m + 3)*(16*m^10 + 192*m^9 + 792*m^8 + 888*m^7 - 2283*m^6 - 6042*m^5 - 583*m^4 + 7356*m^3 + 1140*m^2 - 5364*m - 432))/(18*(m + 1)*(m + 2)*(m + 3)*(m + 4)*(2*m + 1))

theorem low_block_0 {m : ℚ} (hm : 2 ≤ m) :
    lowBlock m 0 = low0 m := by
  have mp : 0 < m := by linarith
  simp only [lowBlock,low_0_1 hm,low_0_2 hm,low_0_3 hm]
  norm_num [lowCatalan,riseQ,low0]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_block_0 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_1_1 {m : ℚ} (hm : 2 ≤ m) :
    lowTerm m 1 1 = (4*(m + 1)*(m + 2)*(2*m + 3)^2*(2*m + 5)*(2*m^4 + 11*m^3 + 9*m^2 - 8*m + 1)) / (3) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.low_1_1 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_1_2 {m : ℚ} (hm : 2 ≤ m) :
    lowTerm m 1 2 = (m*(m + 1)*(2*m + 3)*(2*m + 5)*(4*m^7 + 52*m^6 + 163*m^5 - 213*m^4 - 1799*m^3 - 2449*m^2 + 6*m + 1212)) / (3*(m + 3)) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.low_1_2 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_1_3 {m : ℚ} (hm : 2 ≤ m) :
    lowTerm m 1 3 = (2*m*(m + 1)*(2*m + 5)*(16*m^10 + 320*m^9 + 1856*m^8 + 420*m^7 - 32497*m^6 - 115425*m^5 - 113972*m^4 + 115495*m^3 + 248556*m^2 + 17055*m - 100224)) / (45*(m + 3)*(m + 4)) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.low_1_3 m m

def low1 (m : ℚ) : ℚ := ((m + 1)*(2*m + 5)*(32*m^11 + 760*m^10 + 6412*m^9 + 23430*m^8 + 25231*m^7 - 62085*m^6 - 154669*m^5 + 34565*m^4 + 298062*m^3 + 140670*m^2 - 34128*m + 25920))/(45*(m + 3)*(m + 4))

theorem low_block_1 {m : ℚ} (hm : 2 ≤ m) :
    lowBlock m 1 = low1 m := by
  have mp : 0 < m := by linarith
  simp only [lowBlock,low_1_1 hm,low_1_2 hm,low_1_3 hm]
  norm_num [lowCatalan,riseQ,low1]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_block_1 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_2_1 {m : ℚ} (hm : 2 ≤ m) :
    lowTerm m 2 1 = (-2*(m + 1)*(m + 2)^2*(m + 3)*(2*m + 3)^2*(2*m + 5)*(2*m + 7)*(4*m^6 + 44*m^5 + 173*m^4 + 290*m^3 + 111*m^2 - 190*m - 48)) / (3) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.low_2_1 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_2_2 {m : ℚ} (hm : 2 ≤ m) :
    lowTerm m 2 2 = (-2*(m + 1)*(m + 2)^2*(2*m + 3)*(2*m + 5)*(2*m + 7)*(8*m^9 + 132*m^8 + 858*m^7 + 2107*m^6 - 2503*m^5 - 22917*m^4 - 36703*m^3 - 8482*m^2 + 11340*m - 2160)) / (15) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.low_2_2 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem low_2_3 {m : ℚ} (hm : 2 ≤ m) :
    lowTerm m 2 3 = (-2*(m + 1)*(m + 2)^2*(2*m + 3)*(2*m + 7)*(32*m^11 + 656*m^10 + 5376*m^9 + 12024*m^8 - 78318*m^7 - 512043*m^6 - 938441*m^5 - 299*m^4 + 1339131*m^3 + 137862*m^2 - 936900*m - 38880)) / (135) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [lowTerm,lowSlice,lowWeight,fracRise,shift,smallMoment,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.low_2_3 m m

def low2 (m : ℚ) : ℚ := (-2*(m + 1)*(m + 2)^2*(2*m + 3)*(2*m + 7)*(32*m^12 + 928*m^11 + 12032*m^10 + 81696*m^9 + 281610*m^8 + 325290*m^7 - 735695*m^6 - 2408671*m^5 - 1467617*m^4 + 323517*m^3 - 2754882*m^2 - 4416120*m - 1095120))/(135*(m + 4))

theorem low_block_2 {m : ℚ} (hm : 2 ≤ m) :
    lowBlock m 2 = low2 m := by
  have mp : 0 < m := by linarith
  simp only [lowBlock,low_2_1 hm,low_2_2 hm,low_2_3 hm]
  norm_num [lowCatalan,riseQ,low2]
  field_simp (disch := first | positivity | linarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.low_block_2 m m

def high0 (_m : ℚ) : ℚ := 0

theorem high_block_0 {m : ℚ} (hm : 2 ≤ m) :
    highBlock m 0 = high0 m := by
  have mp : 0 < m := by linarith
  norm_num [highBlock,Finset.sum_range_succ,high0]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem high_1_0 {m : ℚ} (hm : 2 ≤ m) :
    highTerm m 1 0 = (48*(m + 1)*(4*m + 5)) / ((m + 2)*(2*m + 1)*(2*m + 3)) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [highTerm,highWeight,tailChoose,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.high_1_0 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem high_1_1 {m : ℚ} (hm : 2 ≤ m) :
    highTerm m 1 1 = 0 := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [highTerm,highWeight,tailChoose,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)

  right; ring

def high1 (m : ℚ) : ℚ := (48*(m + 1)*(4*m + 5))/((m + 2)*(2*m + 1)*(2*m + 3))

theorem high_block_1 {m : ℚ} (hm : 2 ≤ m) :
    highBlock m 1 = high1 m := by
  have mp : 0 < m := by linarith
  norm_num [highBlock,Finset.sum_range_succ,high1,high_1_0 hm,high_1_1 hm]




set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem high_2_0 {m : ℚ} (hm : 2 ≤ m) :
    highTerm m 2 0 = (2880*(m + 1)*(m + 2)*(4*m + 5)*(4*m + 7)*(4*m^2 + 10*m + 3)) / ((m + 3)*(2*m + 1)*(2*m + 5)) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [highTerm,highWeight,tailChoose,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.high_2_0 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem high_2_1 {m : ℚ} (hm : 2 ≤ m) :
    highTerm m 2 1 = (960*(m + 1)*(m + 2)*(4*m + 5)*(4*m + 7)*(4*m + 9)) / ((m + 3)*(2*m + 5)) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [highTerm,highWeight,tailChoose,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.high_2_1 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem high_2_2 {m : ℚ} (hm : 2 ≤ m) :
    highTerm m 2 2 = (384*(m + 1)*(m + 2)*(4*m + 5)*(4*m + 7)*(4*m + 9)) / ((m + 3)*(2*m + 5)) := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [highTerm,highWeight,tailChoose,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)
  all_goals simp only [sub_eq_add_neg]
  all_goals exact A181198Reduction.Certificate.Polynomial.Tables.high_2_2 m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 20000 in
private theorem high_2_3 {m : ℚ} (hm : 2 ≤ m) :
    highTerm m 2 3 = 0 := by
  have mp : 0 < m := by linarith
  have mixed : 0 < 2*m+1+1+2-3 := by linarith
  norm_num [highTerm,highWeight,tailChoose,rawRank,rawPart,chooseSmall,riseQ,fac,Finset.sum_range_succ,Nat.choose,Nat.factorial_succ]
  all_goals field_simp (disch := first | positivity | linarith)

  right; ring

def high2 (m : ℚ) : ℚ := (768*(m + 1)*(m + 2)*(4*m + 5)*(4*m + 7)*(29*m^2 + 76*m + 27))/((m + 3)*(2*m + 1)*(2*m + 5))

theorem high_block_2 {m : ℚ} (hm : 2 ≤ m) :
    highBlock m 2 = high2 m := by
  have mp : 0 < m := by linarith
  norm_num [highBlock,Finset.sum_range_succ,high2,high_2_0 hm,high_2_1 hm,high_2_2 hm,high_2_3 hm]
  field_simp (disch := first | positivity | linarith)

  exact A181198Reduction.Certificate.Polynomial.Tables.high_block_2 m m

end A181198Reduction.Boundary
end

section
namespace A181198Reduction.Boundary

def scaleStep (n : ℚ) : ℚ := (n+1)*n*(n-1)^2*(2*n+1)/(2*n-1)

def lambda (m : ℚ) : ℚ :=
  let n := m+2
  (4*n-1)*(4*n)*(4*n+1)*(4*n+2)/((n-1)*(3*n+1)*(3*n+2)*(3*n+3)) * scaleStep n

def forcing (m : ℚ) (j : ℕ) : ℚ :=
  let n := m+2+j
  3*(7*n^2-1)*riseQ (4*m+4) (7+4*j) /
    ((n-1)*n^2*(n+1)*(2*n-1)^2*(2*n+1)*(3*n+1)*(3*n+2)*(3*n+3))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem lower_identity {m : ℚ} (hm : 2 ≤ m) :
    Certificate.x0 m * lowBlock m 0 + Certificate.x1 m * lowBlock m 1 + lowBlock m 2 =
      lowFlux m := by
  have mp : 0 < m := by linarith
  have commonPos : 0 < Certificate.common m := by unfold Certificate.common; positivity
  rw [low_block_0 hm,low_block_1 hm,low_block_2 hm]
  unfold low0 low1 low2 lowFlux Certificate.x0 Certificate.x1 Certificate.r Certificate.z
  unfold Certificate.widthDen Certificate.rDen Certificate.zDen Certificate.middleDen
  norm_num [lowWeight,fracRise,smallMoment,chooseSmall,riseQ,fac,Finset.sum_range_succ,
    Nat.factorial_succ]
  field_simp (disch := first | positivity | linarith)
  unfold Certificate.x0Num Certificate.x1Num Certificate.rNum Certificate.zNum Certificate.common
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.lower_identity m m

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem upper_identity {m : ℚ} (hm : 2 ≤ m) :
    highFlux m + (Certificate.x0 m * highBlock m 0 +
      Certificate.x1 m * highBlock m 1 + highBlock m 2) =
      forcing m 1 + (Certificate.x1 m-lambda (m+1))*forcing m 0 := by
  have mp : 0 < m := by linarith
  have hs : 0 < 2*m+1-3 := by linarith
  have hs' : 0 < 2*m+1-2 := by linarith
  have commonPos : 0 < Certificate.common m := by unfold Certificate.common; positivity
  rw [high_block_0 hm,high_block_1 hm,high_block_2 hm]
  unfold high0 high1 high2 highFlux Certificate.x0 Certificate.x1 Certificate.r Certificate.z
  unfold Certificate.widthDen Certificate.rDen Certificate.zDen Certificate.middleDen
  norm_num [lambda,scaleStep,forcing,riseQ]
  field_simp (disch := first | positivity | linarith)
  unfold Certificate.x1Num Certificate.rNum Certificate.zNum Certificate.common
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.upper_identity m m

set_option maxHeartbeats 2000000 in
theorem factor_width {m : ℚ} (hm : 2 ≤ m) :
    Certificate.x0 m = (Certificate.x1 m-lambda (m+1))*lambda m := by
  have mp : 0 < m := by linarith
  have commonPos : 0 < Certificate.common m := by unfold Certificate.common; positivity
  unfold Certificate.x0 Certificate.x1 Certificate.widthDen lambda scaleStep
  field_simp (disch := first | positivity | linarith)
  unfold Certificate.x1Num Certificate.x0Num Certificate.common
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.factor_width m m

end A181198Reduction.Boundary
end

section
namespace A181198Reduction

/-- The explicit shifted-hook double sum for the literal OEIS A181198 count. -/
theorem source_eq_hook_sum (n : ℕ) (hn : 2 ≤ n) :
    (OMA.S_oeis_a181198.a n : ℚ) = (catalan (n-1) : ℚ)^2 +
      ∑ c ∈ Finset.range (n-1), ∑ d ∈ Finset.range c, hookTerm n c d := by
  rw [source_eq_shiftedSum n hn]
  exact fourRowSum_eq_hooks n hn

/-- At width m+2, group the source cut by rank. The two moments have j=0,1;
the sum starts at rank one, including the empty range when m=0. -/
theorem source_eq_rank_convolution (m : ℕ) :
    scale m * (OMA.S_oeis_a181198.a (m+2) : ℚ) = scale m * (catalan (m+1) : ℚ)^2 +
      ∑ s ∈ Finset.range (2*m), rankTerm m (s+1) := by
  rw [source_eq_shiftedSum _ (by omega),scaled_fourRowSum,Finset.sum_range_succ']
  simp [rankTerm,rankWeight]

end A181198Reduction
end

section
namespace A181198Reduction

open OMA.S_oeis_a181198 (a)

theorem width_one : a 1 = 1 := by
  classical
  let M : Fin 4 → Fin 1 → ℕ := fun i _ => i.val+1
  have mem : M ∈ sourceSet 1 := by
    apply (mem_sourceSet _).2
    refine ⟨?_,?_,(edge_iff_incr M).2 ?_⟩
    · intro p
      have h := p.1.isLt
      exact ⟨by simp [M],by dsimp [M]; omega⟩
    · intro p q eq
      apply Prod.ext
      · apply Fin.ext
        simpa [M] using eq
      · exact Subsingleton.elim _ _
    · refine ⟨?_,?_,?_⟩
      · intro i j k h
        have := j.isLt; have := k.isLt; omega
      · intro i l j h
        dsimp [M]; omega
      · intro i l j k _ h
        have := j.isLt; have := k.isLt; omega
  have unique {N} (hn : N ∈ sourceSet 1) : N=M := by
    obtain ⟨bounds,_,incr⟩ := (mem_sourceSet _).1 hn
    have down := ((edge_iff_incr N).1 incr).2.1
    have h0 := (bounds ((0:Fin 4),(0:Fin 1))).1
    have h3 := (bounds ((3:Fin 4),(0:Fin 1))).2
    have h01 := down 0 1 0 (by decide)
    have h12 := down 1 2 0 (by decide)
    have h23 := down 2 3 0 (by decide)
    change 1 ≤ N 0 0 at h0
    change N 3 0 ≤ 4 at h3
    funext i j
    have j0 : j=0 := Subsingleton.elim _ _
    subst j
    fin_cases i <;> dsimp [M] <;> omega
  have singleton : sourceSet 1 = {M} := by
    ext N
    simpa only [Finset.mem_singleton] using (⟨unique,fun h => h ▸ mem⟩ : N ∈ sourceSet 1 ↔ N=M)
  change (sourceSet 1).card = 1
  rw [singleton,Finset.card_singleton]

/-- Direct integer-binomial convolutions at the four small scaled widths. -/
theorem small_counts : a 2 = 1 ∧ a 3 = 8 ∧ a 4 = 169 ∧ a 5 = 6392 := by
  have count (m v : ℕ) (test : scale m*(v:ℚ) = scale m * (catalan (m+1):ℚ)^2 +
      ∑ s ∈ Finset.range (2*m), rankTerm m (s+1)) : a (m+2)=v := by
    have equal := (source_eq_rank_convolution m).trans test.symm
    have pos : 0 < scale m := by unfold scale fac; positivity
    exact_mod_cast (mul_left_cancel₀ pos.ne' equal)
  exact ⟨count 0 1 (by decide +kernel),count 1 8 (by decide +kernel),
    count 2 169 (by decide +kernel),count 3 6392 (by decide +kernel)⟩

end A181198Reduction
end

section
namespace A181198Reduction.Boundary

noncomputable def scaledCount (m : ℕ) : ℚ := scale m * (OMA.S_oeis_a181198.a (m+2):ℚ)

private theorem interval (N : ℕ) (f : ℕ→ℚ) :
    ∑ s ∈ Finset.Icc 1 N, f s = ∑ k ∈ Finset.range N, f (k+1) := by
  rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

private theorem split_top (N k : ℕ) (f : ℕ→ℚ) :
    ∑ s ∈ Finset.Icc 1 (N+k), f s =
      (∑ s ∈ Finset.Icc 1 N, f s) + ∑ d ∈ Finset.range k, f (N+1+d) := by
  rw [interval,interval,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [show N+d+1=N+1+d by omega]

private theorem split_bottom (N : ℕ) (h : 4 ≤ N) (f : ℕ→ℚ) :
    ∑ s ∈ Finset.Icc 1 N, f s = f 1 + f 2 + f 3 + ∑ s ∈ Finset.Icc 4 N, f s := by
  have whole : Finset.Icc 1 N = Finset.Icc 1 3 ∪ Finset.Icc 4 N := by
    ext i
    simp only [Finset.mem_union,Finset.mem_Icc]
    omega
  have disjoint : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 N) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Icc]; omega
  rw [whole,Finset.sum_union disjoint,interval]
  norm_num [Finset.sum_range_succ]

theorem source_slices (m j : ℕ) (hm : 2 ≤ m) (hj : j ≤ 2) :
    scaledCount (m+j) = mass m * lowBlock m j +
      (∑ s ∈ Finset.Icc 4 (2*m), commonTerm m j s) +
      fac (4*m+3)*highBlock m j := by
  rw [scaledCount,source_eq_rank_convolution,← interval, sum_transported _ _ hj]
  conv_lhs =>
    arg 2; arg 1
    rw [show 2*(m+j)=2*m+2*j by omega,split_top]
  have sumEq : (∑ s ∈ Finset.Icc 1 (2*m), rankWeight (m+j) s * binRank m j s) +
      (∑ s ∈ Finset.Icc 1 (2*m), ordinaryRank m j s * moment m s 0) =
      ∑ s ∈ Finset.Icc 1 (2*m), commonTerm m j s := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    exact add_comm _ _
  have group (a b c d : ℚ) : a+((b+c)+d)=a+(b+d)+c := by ring
  rw [group,sumEq,split_bottom _ (by omega),common_low m j 1 (by omega),
      common_low m j 2 (by omega),common_low m j 3 (by omega),low_catalan]
  simp only [tail_term,← Finset.mul_sum,lowBlock,highBlock]
  ring

end A181198Reduction.Boundary
end

section
namespace A181198Reduction.Boundary

def inhom (m : ℕ) : ℚ := fac (4*m+3)*forcing m 0

theorem inhom_one (m : ℕ) : fac (4*m+3)*forcing m 1=inhom (m+1) := by
  have core (x : ℚ) : forcing x 1 = riseQ (4*x+4) 4 * forcing (x+1) 0 := by
    unfold forcing
    norm_num [riseQ]
    ring
  have rise (a : ℕ) : fac (a+4)=fac a*riseQ ((a:ℚ)+1) 4 := by
    rw [show (a:ℚ)+1=((a+1:ℕ):ℚ) by push_cast; rfl,riseQ_cast]
    unfold fac; exact_mod_cast (a.factorial_mul_ascFactorial 4).symm
  rw [inhom,show 4*(m+1)+3=(4*m+3)+4 by omega,rise,core]
  push_cast
  ring

theorem scaled_recurrence (m : ℕ) (hm : 2 ≤ m) :
    Certificate.x0 m*scaledCount m + Certificate.x1 m*scaledCount (m+1) + scaledCount (m+2) =
      inhom (m+1)+(Certificate.x1 m-lambda ((m:ℚ)+1))*inhom m := by
  have a := source_slices m 0 hm (by decide)
  have b := source_slices m 1 hm (by decide)
  have c := source_slices m 2 hm (by decide)
  simp only [Nat.add_zero] at a
  have sum := common_interval_sum m hm
  simp only [combinedTerm,Finset.sum_add_distrib,← Finset.mul_sum] at sum
  rw [upper_flux,lower_flux m hm] at sum
  have low := lower_identity (m:=(m:ℚ)) (by exact_mod_cast hm)
  have high := upper_identity (m:=(m:ℚ)) (by exact_mod_cast hm)
  rw [← inhom_one,inhom]
  linear_combination (norm := ring)
    Certificate.x0 m*a + Certificate.x1 m*b + c + mass m*low + fac (4*m+3)*high + sum

theorem scaled_step (m : ℕ) (hm : 2 ≤ m) :
    scaledCount (m+1)+lambda m*scaledCount m=inhom m := by
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨_,_,h4,h5⟩ := small_counts
    norm_num [scaledCount,show 2+1+2=5 by decide,h4,h5,scale,inhom,forcing,lambda,scaleStep,
      fac,riseQ,Nat.factorial_succ]
  | succ m hm ih =>
    have h := scaled_recurrence m hm
    rw [factor_width (by exact_mod_cast hm : (2:ℚ) ≤ m)] at h
    push_cast
    linear_combination (norm := ring) h-(Certificate.x1 m-lambda ((m:ℚ)+1))*ih

end A181198Reduction.Boundary
end

section
namespace FourRowRecurrence

noncomputable section
def poch (x : ℚ) (n : ℕ) := (ascPochhammer ℚ n).eval x
def gbinom (x : ℚ) (n : ℕ) := (descPochhammer ℚ n).eval x / (n.factorial : ℚ)

def prefactor (n : ℕ) : ℚ := (-64 : ℚ)^n * ((n : ℚ)-1) *
  poch (-1/2) (2*n) * poch (1/2) n / (4*((3*n).factorial : ℚ))

def term (n : ℕ) : ℚ := (-4 : ℚ)^n * (7*(n:ℚ)^2-1) /
  (((n:ℚ)-1)*n*(n+1)^2*(2*n-1)^2*(2*n+1)^3) *
  (Nat.choose (3*n) (2*n) : ℚ) * gbinom ((n:ℚ)+1/2) n

def closed (n : ℕ) : ℚ := prefactor n * (-1 + 3*∑ k ∈ Finset.Ico 2 n, term k)

def q (x : ℚ) : ℚ := (4*x-1)*(4*x)*(4*x+1)*(4*x+2) /
  ((x-1)*(3*x+1)*(3*x+2)*(3*x+3))

def u (x : ℚ) : ℚ := -((7*(x+1)^2-1)*(3*x+1)*(3*x+2)*(3*x+3)*(x-1)*(2*x-1)^2) /
  ((7*x^2-1)*(x+1)^2*(x+2)^2*(2*x+3)^2)

def A (x : ℚ) := -64*(2*x-1)^2*(2*x+1)*(4*x-1)*(4*x+1)*(4*x+3)*(4*x+5)*(7*x^2+14*x+6)
def B (x : ℚ) := -8*(x+1)*(2*x+1)*(4*x+3)*(4*x+5)*(364*x^5+84*x^4-1025*x^3-534*x^2+157*x+54)
def C (x : ℚ) := 3*(x+1)*(2*x+3)*(3*x+4)*(3*x+5)*(7*x^2-1)*(x+2)^3

private theorem fsucc3 (n : ℕ) :
    (((3*(n+1)).factorial : ℕ) : ℚ) =
    ((3*(n:ℚ)+3)*(3*n+2)*(3*n+1))*((3*n).factorial : ℚ) := by
  rw [show 3*(n+1)=3*n+3 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  push_cast
  ring

private theorem poch_succ (x : ℚ) (n : ℕ) :
    poch x (n+1) = poch x n * (x+n) := ascPochhammer_succ_eval _ _

theorem prefactor_step (n : ℕ) (hn : 2 ≤ n) :
    prefactor (n+1) = -q n * prefactor n := by
  have hnq : (2:ℚ) ≤ n := by exact_mod_cast hn
  unfold prefactor q
  rw [show 2*(n+1)=2*n+1+1 by omega, poch_succ, poch_succ (-1/2), poch_succ (1/2),
    pow_succ, fsucc3]
  push_cast
  field_simp [show (n:ℚ)-1≠0 by linarith, show ((3*n).factorial : ℚ) ≠ 0 by positivity]
  ring

private theorem choose_eq (n : ℕ) :
    (Nat.choose (3*n) (2*n) : ℚ) =
    ((3*n).factorial : ℚ) / (((2*n).factorial : ℚ) * (n.factorial : ℚ)) := by
  apply (eq_div_iff (by positivity)).2
  have h := Nat.choose_mul_factorial_mul_factorial (show 2*n ≤ 3*n by omega)
  rw [show 3*n-2*n=n by omega] at h
  rw [← mul_assoc]
  exact_mod_cast h

private theorem gbinom_eq (n : ℕ) :
    gbinom ((n:ℚ)+1/2) n = poch (3/2) n / (n.factorial : ℚ) := by
  unfold gbinom poch
  rw [descPochhammer_eval_eq_ascPochhammer]
  congr 2
  ring

private theorem fsucc2 (n : ℕ) :
    (((2*(n+1)).factorial : ℕ) : ℚ) =
    ((2*(n:ℚ)+2)*(2*n+1))*((2*n).factorial : ℚ) := by
  rw [show 2*(n+1)=2*n+2 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  push_cast
  ring

theorem term_step (n : ℕ) (hn : 2 ≤ n) :
    term (n+1) = u n * term n := by
  have hnq : (2:ℚ) ≤ n := by exact_mod_cast hn
  have hns : (7:ℚ)*(n:ℚ)^2-1≠0 := by nlinarith [sq_nonneg ((n:ℚ)-2)]
  unfold term u
  rw [choose_eq, choose_eq, gbinom_eq, gbinom_eq, poch_succ, pow_succ, fsucc3, fsucc2,
    Nat.factorial_succ]
  push_cast
  have hnpos : 0 < (n:ℚ) := by linarith
  have hn2 : (2*(n:ℚ)-1) > 0 := by linarith
  field_simp (disch := first | positivity | assumption | linarith | nlinarith)
  ring

private theorem closed_step (n : ℕ) (hn : 2 ≤ n) :
    closed (n+1) + q n * closed n = 3 * prefactor (n+1) * term n := by
  unfold closed
  rw [Finset.sum_Ico_succ_top hn, prefactor_step n hn]
  ring

private theorem factors (x : ℚ) (hx : 2 ≤ x) :
    A x = C x * q x * q (x+1) * u x ∧
      B x = C x * (q (x+1) + q (x+1) * u x) := by
  have h : 7*x^2-1≠0 := by nlinarith [sq_nonneg (x-2)]
  have hxp : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hxp2 : 0 < 7*x^2-1 := by nlinarith [sq_nonneg (x-2)]
  unfold A B C q u
  constructor <;> field_simp (disch := first | positivity | assumption | linarith | nlinarith) <;> ring

def Satisfies (a : ℕ → ℚ) (n : ℕ) : Prop :=
  C n * a (n+2) + B n * a (n+1) + A n * a n = 0

theorem closed_recurrence (n : ℕ) (hn : 2 ≤ n) : Satisfies closed n := by
  have hnext : 2 ≤ n+1 := by omega
  have f := factors (n:ℚ) (by exact_mod_cast hn)
  have one := closed_step n hn
  have two := closed_step (n+1) hnext
  rw [prefactor_step (n+1) hnext, term_step n hn] at two
  rw [Nat.cast_succ] at two
  unfold Satisfies
  rw [f.1, f.2]
  linear_combination C n * two + C n * q ((n:ℚ)+1) * u n * one

private theorem closed_two : closed 2 = 1 := by
  norm_num [closed, prefactor, poch, Nat.factorial, ascPochhammer_succ_eval,
    show (4:ℕ)=3+1 by rfl, show (3:ℕ)=2+1 by rfl, show (2:ℕ)=1+1 by rfl]

private theorem closed_three : closed 3 = 8 := by
  have h := closed_step 2 (by omega)
  rw [closed_two] at h
  norm_num [prefactor, term, q, poch, gbinom, descPochhammer_eval_eq_ascPochhammer,
    ascPochhammer_succ_eval, Nat.factorial, Nat.choose] at h ⊢
  linarith

private theorem leading_ne_zero (n : ℕ) (hn : 2 ≤ n) : C n ≠ 0 := by
  have h : (2:ℚ) ≤ n := by exact_mod_cast hn
  have hs : 0 < 7*(n:ℚ)^2-1 := by nlinarith [sq_nonneg ((n:ℚ)-2)]
  unfold C
  positivity

theorem recurrence_iff_closed (a : ℕ → ℚ) (a1 : a 1 = 1) (a2 : a 2 = 1) :
    (∀ n, 1 ≤ n → Satisfies a n) ↔ (∀ n, 2 ≤ n → a n = closed n) := by
  constructor
  · intro rec
    have a3 : a 3 = 8 := by
      have h := rec 1 (by omega)
      norm_num [Satisfies, A, B, C, a1, a2] at h
      linarith
    have pair (n : ℕ) (hn : 2 ≤ n) : a n = closed n ∧ a (n+1) = closed (n+1) := by
      induction n, hn using Nat.le_induction with
      | base => exact ⟨a2.trans closed_two.symm, a3.trans closed_three.symm⟩
      | succ n hn ih =>
        refine ⟨ih.2, ?_⟩
        have h := rec n (by omega)
        have hc := closed_recurrence n hn
        unfold Satisfies at h hc
        rw [ih.1,ih.2] at h
        have zero : C n * (a (n+2)-closed (n+2)) = 0 := by linear_combination h-hc
        exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (leading_ne_zero n hn))
    exact fun n hn => (pair n hn).1
  · intro all n hn
    by_cases h : n=1
    · subst n
      have a3 := (all 3 (by omega)).trans closed_three
      norm_num [Satisfies, A, B, C, a1, a2, a3]
    · have h2 : 2 ≤ n := by omega
      have hc := closed_recurrence n h2
      unfold Satisfies at hc ⊢
      rwa [all n h2, all (n+1) (by omega), all (n+2) (by omega)]

end
end FourRowRecurrence
end

section
namespace A181198Reduction

open OMA.S_oeis_a181198
open FourRowRecurrence (Satisfies)

theorem source_of_recurrence
    (hone : a 1 = 1) (htwo : a 2 = 1)
    (hrec : ∀ n, 1 ≤ n → Satisfies (fun i => (a i : ℚ)) n) :
    type_of% @OMA.S_oeis_a181198.main := by
  constructor
  · intro n hn
    have h := hrec n hn
    unfold Satisfies FourRowRecurrence.A FourRowRecurrence.B FourRowRecurrence.C at h
    apply (Int.cast_inj (α := ℚ)).mp
    push_cast
    linear_combination h
  · exact (FourRowRecurrence.recurrence_iff_closed _ (by exact_mod_cast hone)
      (by exact_mod_cast htwo)).mp hrec

end A181198Reduction
end

section
namespace A181198Reduction.Boundary
open FourRowRecurrence (q u A B C Satisfies)
open OMA.S_oeis_a181198 (a)

theorem scale_step (m : ℕ) : scale (m+1) = scale m*scaleStep ((m:ℚ)+2) := by
  have fac_step (k : ℕ) : fac (k+1)=((k:ℚ)+1)*fac k := by simp [fac,Nat.factorial_succ]
  unfold scale scaleStep
  rw [show m+1+2=(m+2)+1 by omega,fac_step (m+2),fac_step (m+1),fac_step m]
  push_cast
  field_simp (disch := first | positivity | linarith)
  ring

def residual (m : ℕ) : ℚ := inhom m/scale (m+1)

private theorem scalePos (m : ℕ) : 0 < scale m := by unfold scale fac; positivity

theorem first_difference (m : ℕ) (hm : 2 ≤ m) :
    (a (m+3):ℚ)+q ((m:ℚ)+2)*(a (m+2):ℚ)=residual m := by
  apply (eq_div_iff (scalePos _).ne').mpr
  have h := scaled_step m hm
  unfold scaledCount at h
  change scale (m+1)*(a (m+3):ℚ) +
    (q ((m:ℚ)+2)*scaleStep ((m:ℚ)+2))*(scale m*(a (m+2):ℚ)) = inhom m at h
  rw [scale_step] at h ⊢
  linear_combination (norm := ring) h

private theorem forcing_step {x : ℚ} (hx : 2 ≤ x) :
    forcing x 1 = -q (x+2+1)*u (x+2)*scaleStep (x+2+1)*forcing x 0 := by
  have xp : 0 < x := by linarith
  have quad : 0 < 7*(x+2)^2-1 := by nlinarith [sq_nonneg x]
  unfold forcing q u scaleStep
  norm_num [riseQ]
  field_simp (disch := first | positivity | assumption | linarith | nlinarith)
  simp only [sub_eq_add_neg]
  exact A181198Reduction.Certificate.Polynomial.Tables.forcing_step x x

theorem residual_step (m : ℕ) (hm : 2 ≤ m) :
    residual (m+1) = -q ((m:ℚ)+2+1)*u ((m:ℚ)+2)*residual m := by
  unfold residual
  rw [← inhom_one, forcing_step (by exact_mod_cast hm : (2:ℚ) ≤ m),inhom,scale_step (m+1)]
  push_cast
  rw [show (m:ℚ)+1+2=m+2+1 by ring]
  have sp : 0 < scaleStep ((m:ℚ)+2+1) := by
    unfold scaleStep
    have hp : 0 < (m:ℚ)+2+1-1 := by linarith [Nat.cast_nonneg (α:=ℚ) m]
    have hq : 0 < 2*((m:ℚ)+2+1)-1 := by linarith [Nat.cast_nonneg (α:=ℚ) m]
    positivity
  field_simp [(scalePos (m+1)).ne',sp.ne']

private theorem factors {x : ℚ} (hx : 2 ≤ x) : A x=C x*q x*q (x+1)*u x ∧
    FourRowRecurrence.B x=C x*(q (x+1)+q (x+1)*u x) := by
  have xp : 0 < x := by linarith
  have quad : 0 < 7*x^2-1 := by nlinarith [sq_nonneg (x-2)]
  unfold A FourRowRecurrence.B C q u
  constructor <;> field_simp (disch := first | positivity | linarith | nlinarith) <;> ring

theorem recurrence_all (n : ℕ) (hn : 1 ≤ n) : Satisfies (fun k => (a k:ℚ)) n := by
  by_cases hsmall : n < 4
  · have h1 := width_one
    obtain ⟨h2,h3,h4,h5⟩ := small_counts
    rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl <;>
      norm_num [Satisfies,A,FourRowRecurrence.B,C,h1,h2,h3,h4,h5]
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    have hm : 2 ≤ m := by omega
    have h0 := first_difference m hm
    have h1 := first_difference (m+1) (by omega)
    rw [residual_step m hm,← h0] at h1
    push_cast at h1
    rw [show (m:ℚ)+1+2=m+2+1 by ring] at h1
    obtain ⟨ac,bc⟩ := factors (x:=(m:ℚ)+2) (by linarith [Nat.cast_nonneg (α:=ℚ) m])
    unfold Satisfies
    push_cast
    rw [ac,bc]
    linear_combination (norm := ring) C ((m:ℚ)+2)*h1

theorem four_row_source : type_of% @OMA.S_oeis_a181198.main :=
  source_of_recurrence width_one small_counts.1 recurrence_all

end A181198Reduction.Boundary
end

theorem OMA.solution : type_of% @OMA.S_oeis_a181198.main :=
  A181198Reduction.Boundary.four_row_source
