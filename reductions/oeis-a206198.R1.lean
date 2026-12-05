import OMAStatements.S_oeis_a206198

/-!
Hardin's square arrays and Barker's two counting conjectures, OEIS A206198.
The source's clockwise ascents are equivalent to local perimeter costs of
four. A closed edge assignment lifts to exactly four vertex colorings. The
two residuals count only closed modular edge assignments, isolating a finite
calculation and the corner-preserving extension at large widths.
https://github.com/Mapika/open-math-agents/blob/040ca1d4fb4ce62b57d5aba6723641f13f4e06d2/research/clockwise-square-arrays/proof.md
-/


namespace ClockwiseLift

private abbrev Col := ZMod 4
private abbrev Grid (n : ℕ) := Fin (n+1) → Fin (n+1) → Col
private abbrev HEdge (n : ℕ) := Fin (n+1) → Fin n → Col
private abbrev VEdge (n : ℕ) := Fin n → Fin (n+1) → Col

private def across {n : ℕ} (u : Grid n) : HEdge n :=
  fun i j => u i j.castSucc - u i j.succ

private def down {n : ℕ} (u : Grid n) : VEdge n :=
  fun i j => u i.castSucc j - u i.succ j

private def Closed {n : ℕ} (h : HEdge n) (v : VEdge n) : Prop :=
  ∀ i j : Fin n, h i.castSucc j + v i j.succ = v i j.castSucc + h i.succ j

theorem grad_closed {n : ℕ} (u : Grid n) : Closed (across u) (down u) := by
  intro i j
  simp only [across,down]
  abel

private def edgeSum {n : ℕ} (f : Fin n → Col) (i : Fin (n+1)) : Col :=
  ∑ j ∈ Finset.range i.val, if hj : j < n then f ⟨j,hj⟩ else 0

private theorem prefix_zero {n : ℕ} (f : Fin n → Col) : edgeSum f 0 = 0 := by
  simp [edgeSum]

private theorem prefix_succ {n : ℕ} (f : Fin n → Col) (i : Fin n) :
    edgeSum f i.succ = edgeSum f i.castSucc + f i := by
  simp [edgeSum,Finset.sum_range_succ, i.isLt]

private def lift {n : ℕ} (a : Col) (h : HEdge n) (v : VEdge n) : Grid n :=
  fun i j => a - edgeSum (fun k => v k 0) i - edgeSum (h i) j

theorem lift_zero {n : ℕ} (a : Col) (h : HEdge n) (v : VEdge n) :
    lift a h v 0 0 = a := by simp [lift,prefix_zero]

theorem lift_across {n : ℕ} (a : Col) (h : HEdge n) (v : VEdge n) :
    across (lift a h v) = h := by
  funext i j
  rw [across,lift,lift,prefix_succ]
  abel

theorem lift_down {n : ℕ} (a : Col) (h : HEdge n) (v : VEdge n) (closed : Closed h v) :
    down (lift a h v) = v := by
  funext i c
  induction c using Fin.induction with
  | zero =>
    simp only [down,lift,prefix_zero,sub_zero,prefix_succ]
    abel
  | succ j ih =>
    have ha := congrFun (congrFun (lift_across a h v) i.castSucc) j
    have hb := congrFun (congrFun (lift_across a h v) i.succ) j
    have hc := closed i j
    simp only [across,down] at ha hb ih ⊢
    linear_combination ih - ha + hb - hc

theorem lift_gradient {n : ℕ} (u : Grid n) :
    lift (u 0 0) (across u) (down u) = u := by
  let f := lift (u 0 0) (across u) (down u)
  have hH : across f = across u := lift_across _ _ _
  have hV : down f = down u := lift_down _ _ _ (grad_closed u)
  have init (r : Fin (n+1)) : f r 0 = u r 0 := by
    induction r using Fin.induction with
    | zero => exact lift_zero _ _ _
    | succ i ih =>
      have hv := congrFun (congrFun hV i) 0
      simp only [down] at hv
      linear_combination ih - hv
  funext r c
  change f r c = u r c
  induction c using Fin.induction with
  | zero => exact init r
  | succ j ih =>
    have hh := congrFun (congrFun hH r) j
    simp only [across] at hh
    linear_combination ih - hh

private abbrev Flow (n : ℕ) := {p : HEdge n × VEdge n // Closed p.1 p.2}

private def colorEquiv (n : ℕ) : Grid n ≃ Col × Flow n where
  toFun u := (u 0 0, ⟨(across u,down u),grad_closed u⟩)
  invFun q := lift q.1 q.2.val.1 q.2.val.2
  left_inv := lift_gradient
  right_inv := by
    rintro ⟨a,⟨⟨h,v⟩,hc⟩⟩
    apply Prod.ext (lift_zero a h v)
    apply Subtype.ext
    exact Prod.ext (lift_across _ _ _) (lift_down _ _ _ hc)

/-- Select admissible edges after integrating, keeping the anchor unrestricted. -/
private def allowedEquiv (n : ℕ) (P : HEdge n → VEdge n → Prop) :
    {u : Grid n // P (across u) (down u)} ≃ Col ×
        {p : HEdge n × VEdge n // Closed p.1 p.2 ∧ P p.1 p.2} where
  toFun u := (u.val 0 0,⟨(across u.val,down u.val),grad_closed u.val,u.property⟩)
  invFun q := ⟨lift q.1 q.2.val.1 q.2.val.2, by
    rw [lift_across,lift_down _ _ _ q.2.property.1]
    exact q.2.property.2⟩
  left_inv u := Subtype.ext (lift_gradient u.val)
  right_inv := by
    rintro ⟨a,⟨⟨h,v⟩,hc,_⟩⟩
    apply Prod.ext (lift_zero a h v)
    apply Subtype.ext
    exact Prod.ext (lift_across a h v) (lift_down a h v hc)

open scoped Classical in
theorem count_allowed (n : ℕ) (P : HEdge n → VEdge n → Prop) :
    (Finset.univ.filter fun u : Grid n => P (across u) (down u)).card =
       4 * (Finset.univ.filter fun p : HEdge n × VEdge n => Closed p.1 p.2 ∧ P p.1 p.2).card := by
  classical
  simpa only [Fintype.card_prod,ZMod.card,Fintype.card_subtype] using
    Fintype.card_congr (allowedEquiv n P)

end ClockwiseLift


namespace ClockwiseLift
open OMA.S_oeis_a206198

/-- Clockwise cost of a two-row rectangle. The last three edges use reversed directions. -/
private def cost23 {n : ℕ} (h : HEdge n) (v : VEdge n) (i j : ℕ) (hi : i+1≤n) (hj : j+2≤n) : ℕ :=
  (h ⟨i, by omega⟩ ⟨j, by omega⟩).val +
  (h ⟨i, by omega⟩ ⟨j+1, by omega⟩).val +
  (v ⟨i, by omega⟩ ⟨j+2, by omega⟩).val +
  (-(h ⟨i+1, by omega⟩ ⟨j+1, by omega⟩)).val +
  (-(h ⟨i+1, by omega⟩ ⟨j, by omega⟩)).val +
  (-(v ⟨i, by omega⟩ ⟨j, by omega⟩)).val

/-- Clockwise cost of a two-column rectangle. -/
private def cost32 {n : ℕ} (h : HEdge n) (v : VEdge n) (i j : ℕ) (hi : i+2≤n) (hj : j+1≤n) : ℕ :=
  (h ⟨i, by omega⟩ ⟨j, by omega⟩).val +
  (v ⟨i, by omega⟩ ⟨j+1, by omega⟩).val +
  (v ⟨i+1, by omega⟩ ⟨j+1, by omega⟩).val +
  (-(h ⟨i+2, by omega⟩ ⟨j, by omega⟩)).val +
  (-(v ⟨i+1, by omega⟩ ⟨j, by omega⟩)).val +
  (-(v ⟨i, by omega⟩ ⟨j, by omega⟩)).val

private def Perimeters {n : ℕ} (h : HEdge n) (v : VEdge n) : Prop :=
  ∀ i j : ℕ, (∀ (hi : i+1≤n) (hj : j+2≤n), cost23 h v i j hi hj = 4) ∧
             (∀ (hi : i+2≤n) (hj : j+1≤n), cost32 h v i j hi hj = 4)

private def six (a b c d e f : Col) : ℕ → ℕ
  | 0 => a.val
  | 1 => b.val
  | 2 => c.val
  | 3 => d.val
  | 4 => e.val
  | _ => f.val

private theorem cycle_ok (a b c d e f : Col) :
    ups (six a b c d e f)=1 ↔
      (a-b).val + (b-c).val + (c-d).val + (d-e).val + (e-f).val + (f-a).val = 4 := by
  revert a b c d e f
  decide +kernel

private theorem raw23 {n : ℕ} (u : Grid n) (i j : ℕ) (hi : i+1≤n) (hj : j+2≤n) :
    ups (cyc23 (ent u) i j) = 1 ↔ cost23 (across u) (down u) i j hi hj = 4 := by
  let r0 : Fin (n+1) := ⟨i,by omega⟩
  let r1 : Fin (n+1) := ⟨i+1,by omega⟩
  let c0 : Fin (n+1) := ⟨j,by omega⟩
  let c1 : Fin (n+1) := ⟨j+1,by omega⟩
  let c2 : Fin (n+1) := ⟨j+2,by omega⟩
  have word : cyc23 (ent u) i j = six (u r0 c0) (u r0 c1) (u r0 c2)
      (u r1 c2) (u r1 c1) (u r1 c0) := by
    funext k
    rcases k with _|_|_|_|_|k <;> simp [cyc23,six,ent,r0,r1,c0,c1,c2,show i<n+1 by omega,
      show i+1<n+1 by omega,show j<n+1 by omega,show j+1<n+1 by omega,show j+2<n+1 by omega] <;> rfl
  rw [word,cycle_ok]
  simp only [cost23,across,down,neg_sub]
  rfl

private theorem raw32 {n : ℕ} (u : Grid n) (i j : ℕ) (hi : i+2≤n) (hj : j+1≤n) :
    ups (cyc32 (ent u) i j) = 1 ↔ cost32 (across u) (down u) i j hi hj = 4 := by
  let r0 : Fin (n+1) := ⟨i,by omega⟩
  let r1 : Fin (n+1) := ⟨i+1,by omega⟩
  let r2 : Fin (n+1) := ⟨i+2,by omega⟩
  let c0 : Fin (n+1) := ⟨j,by omega⟩
  let c1 : Fin (n+1) := ⟨j+1,by omega⟩
  have word : cyc32 (ent u) i j = six (u r0 c0) (u r0 c1) (u r1 c1)
      (u r2 c1) (u r2 c0) (u r1 c0) := by
    funext k
    rcases k with _|_|_|_|_|k <;> simp [cyc32,six,ent,r0,r1,r2,c0,c1,show i<n+1 by omega,
      show i+1<n+1 by omega,show i+2<n+1 by omega,show j<n+1 by omega,show j+1<n+1 by omega] <;> rfl
  rw [word,cycle_ok]
  simp only [cost32,across,down,neg_sub]
  rfl

theorem good_gradient {n : ℕ} (u : Grid n) : Good u ↔ Perimeters (across u) (down u) := by
  constructor
  · intro good i j
    exact ⟨fun hi hj => (raw23 u i j hi hj).mp ((good i (by omega) j (by omega)).1 hi hj),
      fun hi hj => (raw32 u i j hi hj).mp ((good i (by omega) j (by omega)).2 hi hj)⟩
  · intro ok i _ j _
    exact ⟨fun hi hj => (raw23 u i j hi hj).mpr ((ok i j).1 hi hj),
      fun hi hj => (raw32 u i j hi hj).mpr ((ok i j).2 hi hj)⟩

open scoped Classical in
theorem source_count (n : ℕ) :
    a n = 4 * (Finset.univ.filter fun p : HEdge n × VEdge n =>
        Closed p.1 p.2 ∧ Perimeters p.1 p.2).card := by
  rw [← count_allowed]
  unfold a
  congr 1
  ext u
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  refine (good_gradient (n:=n) u).trans ?_
  have membership (w : Grid n) :
      w ∈ (Finset.univ.filter (fun u : Grid n => Perimeters (across u) (down u))) ↔
      Perimeters (across w) (down w) := by simp
  exact (membership u).symm

end ClockwiseLift

namespace Clockwise
open OMA.S_oeis_a206198 PowerSeries

theorem first_board : a 1=256 := by
  classical
  have allGood (v : Fin 2 → Fin 2 → Fin 4) : Good v := by
    intro i _ j _
    constructor <;> intros <;> omega
  have full : (Finset.univ.filter (fun v : Fin 2 → Fin 2 → Fin 4 => Good v)) = Finset.univ :=
    Finset.filter_true_of_mem (fun v _ => allGood v)
  unfold a
  rw [full]
  simp

theorem series_of_growth (small : a 2=1060 ∧ a 3=5136 ∧ a 4=32920 ∧
    a 5=118936 ∧ a 6=484704 ∧ a 7=3270240)
    (growth : ∀ n : ℕ, 7<n → a n=100*a (n-3)) :
    type_of% @OMA.S_oeis_a206198.main := by
  constructor
  · let F : PowerSeries ℚ := mk fun n => if n=0 then 0 else (a n:ℚ)
    change F * (1-100*X^3) = _
    have expansion : (4*X*(64+265*X+1284*X^2+1830*X^3+3234*X^4-7224*X^5-5440*X^6) : PowerSeries ℚ) =
      256 • (X^1)+1060 • (X^2)+5136 • (X^3)+7320 • (X^4)+12936 • (X^5)-28896 • (X^6)-21760 • (X^7) := by
      simp only [nsmul_eq_mul]; ring
    rw [expansion,show F*(1-100*X^3)=F-100 • (F*X^3) by simp only [nsmul_eq_mul]; ring]
    ext n
    simp only [map_sub,map_add,map_nsmul,coeff_X_pow,coeff_mul_X_pow',F,coeff_mk]
    simp only [nsmul_eq_mul]
    obtain ⟨h₂,h₃,h₄,h₅,h₆,h₇⟩ := small
    by_cases hn : n≤7
    · interval_cases n <;> norm_num [first_board,h₂,h₃,h₄,h₅,h₆,h₇]
    · have he : (a n : ℚ) = 100*(a (n-3):ℚ) := by exact_mod_cast growth n (by omega)
      simp only [if_neg (by omega : n≠0),if_pos (by omega : 3≤n),if_neg (by omega : n-3≠0),
        if_neg (by omega:n≠1),if_neg (by omega:n≠2),if_neg (by omega:n≠3),if_neg (by omega:n≠4),
        if_neg (by omega:n≠5),if_neg (by omega:n≠6),if_neg (by omega:n≠7)]
      norm_num1
      linarith only [he]
  · intro n hn
    exact_mod_cast growth n hn

end Clockwise

namespace ClockwiseLift
open OMA.S_oeis_a206198
open scoped Classical
private noncomputable def flows (n : ℕ) := Finset.univ.filter fun p : HEdge n × VEdge n =>
  Closed p.1 p.2 ∧ Perimeters p.1 p.2

private def expected (n : ℕ) :=
  if n<5 then [0,64,265,1284,8230][n]! else
    [29734,121176,817560][(n-5)%3]! * 100^((n-5)/3)

private theorem expected_growth {n : ℕ} (big : 8≤n) :
    expected n = 100*expected (n-3) := by
  simp only [expected,if_neg (by omega : ¬ n<5), if_neg (by omega : ¬ n-3<5)]
  rw [show (n-5)%3=(n-3-5)%3 by omega,
    show (n-5)/3=(n-3-5)/3+1 by omega,pow_succ]
  ring

private abbrev Mask := Bool → Bool → Fin 7 → Fin 7 → Bool

/-- Four constant-face indicators, with both coordinates measured in the
ordinary increasing board directions in every corner. -/
private def cornerMask {n} (p : HEdge n × VEdge n) : Mask := fun bottom right u v =>
  let i := (if bottom then n-7 else 0)+u.val
  let j := (if right then n-7 else 0)+v.val
  if h : i<n ∧ j<n then
    let a : Fin n := ⟨i,h.1⟩
    let b : Fin n := ⟨j,h.2⟩
    decide (p.1 a.castSucc b=0 ∧ p.1 a.succ b=0 ∧ p.2 a b.castSucc=0 ∧ p.2 a b.succ=0)
  else false

private theorem count_by_key {X Y : Type*} [Fintype Y] [DecidableEq Y] (s : Finset X) (f : X → Y) :
    s.card = ∑ y : Y, (s.filter (fun x => f x=y)).card :=
  Finset.card_eq_sum_card_fiberwise (s:=s) (t:=Finset.univ) (f:=f)
    (by intro x _; exact Finset.mem_univ (f x))

theorem from_masks
    (initial : ∀ n : ℕ, 2≤n → n≤42 → (flows n).card=expected n)
    (lift : ∀ n : ℕ, 40≤n → ∀ m : Mask,
      ((flows (n+3)).filter (fun p => cornerMask p=m)).card =
        100*((flows n).filter (fun p => cornerMask p=m)).card) :
    type_of% @OMA.S_oeis_a206198.main := by
  classical
  have source (n : ℕ) : a n = 4*(flows n).card := source_count n
  have small {n : ℕ} (lb : 2≤n) (ub : n≤42) : a n=4*expected n := by rw [source,initial n lb ub]
  apply Clockwise.series_of_growth
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals
      apply Eq.trans (small (by decide) (by decide))
      decide
  · intro n big
    by_cases finite : n≤42
    · rw [small (by omega) finite,small (by omega) (by omega),expected_growth (by omega)]
      ring
    have sum (k : ℕ) : (flows k).card =
        ∑ m : Mask, ((flows k).filter (fun p => cornerMask p=m)).card :=
      count_by_key (flows k) (@cornerMask k)
    have id : n=(n-3)+3 := by omega
    have band : (flows ((n-3)+3)).card = 100*(flows (n-3)).card := by
      rw [sum ((n-3)+3),sum (n-3),Finset.mul_sum]
      exact Finset.sum_congr rfl (fun m _ => lift _ (by omega) m)
    rw [←id] at band
    rw [source,source,band]
    ring
end ClockwiseLift

namespace OMA.R_oeis_a206198_R1
open ClockwiseLift
open scoped Classical

/-- Count closed edge assignments at the finite widths needed before the
uniform geometric extension. The anchor color has already been divided out. -/
def H1 : Prop := ∀ n : ℕ, 2≤n → n≤42 →
  (Finset.univ.filter (fun p : HEdge n × VEdge n => Closed p.1 p.2 ∧ Perimeters p.1 p.2)).card =
    if n<5 then [0,64,265,1284,8230][n]! else
      [29734,121176,817560][(n-5)%3]! * 100^((n-5)/3)

/-- At each fixed ordered quadruple of 7-by-7 corner patterns, count the
extensions as the board grows by three. A mask bit means that all four
edges of the corresponding unit face have zero difference. -/
def H2 : Prop := ∀ n : ℕ, 40≤n → ∀ mask : Bool → Bool → Fin 7 → Fin 7 → Bool,
  let byCorner (k : ℕ) := (Finset.univ.filter
    (fun p : HEdge k × VEdge k => Closed p.1 p.2 ∧ Perimeters p.1 p.2)).filter
    (fun p => cornerMask p=mask)
  (byCorner (n+3)).card = 100*(byCorner n).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a206198.main :=
  from_masks
end OMA.R_oeis_a206198_R1
