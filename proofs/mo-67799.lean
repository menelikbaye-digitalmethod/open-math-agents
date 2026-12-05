import OMAStatements.S_mo_67799
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The coordinate stationary weights are positive and normalize independently. -/

open OMA.S_mo_67799
open scoped BigOperators

namespace ReflectedBox

theorem edgeRatio_pos {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    {prob : Direction n → ℝ} (hp : ∀ d, 0 < prob d) (i : Fin n) (j : ℕ) :
    0 < edgeRatio length rule prob i j := by
  unfold edgeRatio
  apply div_pos
  · split
    · exact add_pos (hp _) (hp _)
    · exact hp _
  · split
    · exact add_pos (hp _) (hp _)
    · exact hp _

theorem axisWeight_pos {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    {prob : Direction n → ℝ} (hp : ∀ d, 0 < prob d) (i : Fin n) (z : Fin (length i + 1)) :
    0 < axisWeight length rule prob i z := by
  unfold axisWeight
  exact Finset.prod_pos (fun j _ => edgeRatio_pos length rule hp i j)

theorem axisDenominator_pos {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    {prob : Direction n → ℝ} (hp : ∀ d, 0 < prob d) (i : Fin n) :
    0 < ∑ j : Fin (length i + 1), axisWeight length rule prob i j := by
  apply Finset.sum_pos (fun j _ => axisWeight_pos length rule hp i j)
  exact ⟨0, Finset.mem_univ _⟩

theorem stationary_pos {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    {prob : Direction n → ℝ} (hp : ∀ d, 0 < prob d) (x : Vertex length) :
    0 < stationary rule prob x := by
  unfold stationary
  exact Finset.prod_pos (fun i _ => div_pos (axisWeight_pos length rule hp i (x i))
    (axisDenominator_pos length rule hp i))

theorem stationary_sum_one {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    {prob : Direction n → ℝ} (hp : ∀ d, 0 < prob d) :
    (∑ x : Vertex length, stationary rule prob x) = 1 := by
  classical
  have hh := Finset.prod_univ_sum
    (fun i : Fin n => (Finset.univ : Finset (Fin (length i + 1))))
    (fun i j => axisWeight length rule prob i j /
      (∑ z : Fin (length i + 1), axisWeight length rule prob i z))
  rw [Fintype.piFinset_univ] at hh
  unfold stationary
  rw [← hh]
  simp_rw [← Finset.sum_div, div_self (ne_of_gt (axisDenominator_pos length rule hp _)),
    Finset.prod_const_one]

theorem minMass_pos {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    {prob : Direction n → ℝ} (hp : ∀ d, 0 < prob d) :
    0 < minMass (length := length) rule prob := by
  unfold minMass
  obtain ⟨x, hx⟩ := Set.Nonempty.csInf_mem
    (Set.range_nonempty (stationary (length := length) rule prob))
    (Set.finite_range (stationary (length := length) rule prob))
  rw [← hx]
  exact stationary_pos rule hp x

theorem transitions_row_sum {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (prob : Direction n → ℝ) (hp : (∑ d, prob d) = 1) (x : Vertex length) :
    (∑ y : Vertex length, transitions rule prob x y) = 1 := by
  classical
  unfold transitions
  rw [Finset.sum_comm]
  simpa using hp

end ReflectedBox

/-! The adjacent-edge ratios also account for the doubled inward proposal at a bounce. -/

open OMA.S_mo_67799
open scoped BigOperators

namespace ReflectedBox

theorem advance_adjacent (rule : Reflection) {l : ℕ} (z : Fin (l + 1)) (sgn : Bool) :
    (advance rule z sgn).val ≤ z.val + 1 ∧ z.val ≤ (advance rule z sgn).val + 1 := by
  cases rule <;> cases sgn <;> simp [advance] <;> (try split_ifs) <;> simp_all <;> omega

theorem advance_eq_next (rule : Reflection) {l : ℕ} {z w : Fin (l + 1)}
    (h : w.val = z.val + 1) (sgn : Bool) :
    advance rule z sgn = w ↔ sgn = true ∨ (rule = .bounce ∧ z.val = 0) := by
  have hz : z.val < l := by have := w.isLt; omega
  have hl : 1 ≤ l := by omega
  rw [← Fin.val_inj]
  cases rule <;> cases sgn <;> simp [advance, hz, h, min_eq_right hl] <;> (try split_ifs) <;> simp_all

theorem advance_eq_prev (rule : Reflection) {l : ℕ} {z w : Fin (l + 1)}
    (h : w.val = z.val + 1) (sgn : Bool) :
    advance rule w sgn = z ↔ sgn = false ∨ (rule = .bounce ∧ w.val = l) := by
  have hw0 : w.val ≠ 0 := by omega
  have hwle : w.val ≤ l := Nat.le_of_lt_succ w.isLt
  rw [← Fin.val_inj]
  cases rule <;> cases sgn <;> simp [advance, hw0] <;> (try split_ifs) <;> simp_all <;> omega

noncomputable def axisMove {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    (prob : Direction n → ℝ) (i : Fin n) (z w : Fin (length i + 1)) : ℝ :=
  ∑ sgn : Bool, if advance rule z sgn = w then prob (i, sgn) else 0

theorem axisMove_next {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    (prob : Direction n → ℝ) (i : Fin n) {z w : Fin (length i + 1)}
    (h : w.val = z.val + 1) :
    axisMove length rule prob i z w =
      if rule = .bounce ∧ z.val = 0 then prob (i, true) + prob (i, false)
      else prob (i, true) := by
  unfold axisMove
  rw [Fintype.sum_bool]
  have ht := (advance_eq_next rule h true).mpr (Or.inl rfl)
  have hf : advance rule z false = w ↔ rule = .bounce ∧ z.val = 0 := by
    simpa only [Bool.false_eq_true, false_or] using advance_eq_next rule h false
  rw [if_pos ht]
  by_cases hc : rule = .bounce ∧ z.val = 0
  · rw [if_pos (hf.mpr hc), if_pos hc, add_comm]
  · simp only [if_neg (fun e => hc (hf.mp e)), if_neg hc, add_zero]

theorem axisMove_prev {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    (prob : Direction n → ℝ) (i : Fin n) {z w : Fin (length i + 1)}
    (h : w.val = z.val + 1) :
    axisMove length rule prob i w z =
      if rule = .bounce ∧ z.val + 1 = length i then prob (i, true) + prob (i, false)
      else prob (i, false) := by
  unfold axisMove
  rw [Fintype.sum_bool]
  have hf := (advance_eq_prev rule h false).mpr (Or.inl rfl)
  have ht : advance rule w true = z ↔ rule = .bounce ∧ z.val + 1 = length i := by
    simpa only [Bool.true_eq_false, false_or, h] using advance_eq_prev rule h true
  rw [if_pos hf]
  by_cases hc : rule = .bounce ∧ z.val + 1 = length i
  · rw [if_pos (ht.mpr hc), if_pos hc, add_comm]
  · simp only [if_neg (fun e => hc (ht.mp e)), if_neg hc, zero_add]

theorem axisMove_zero {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    (prob : Direction n → ℝ) (i : Fin n) (z w : Fin (length i + 1))
    (hf : ¬ (w.val ≤ z.val + 1 ∧ z.val ≤ w.val + 1)) :
    axisMove length rule prob i z w = 0 := by
  unfold axisMove
  apply Finset.sum_eq_zero
  intro sgn _
  apply if_neg
  intro he
  apply hf
  simpa [he] using advance_adjacent rule z sgn

theorem axisBalance_up {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    {prob : Direction n → ℝ} (hp : ∀ d, 0 < prob d) (i : Fin n)
    {z w : Fin (length i + 1)} (h : w.val = z.val + 1) :
    axisWeight length rule prob i z * axisMove length rule prob i z w =
      axisWeight length rule prob i w * axisMove length rule prob i w z := by
  have hweight : axisWeight length rule prob i w =
      axisWeight length rule prob i z * edgeRatio length rule prob i z.val := by
    unfold axisWeight
    rw [h, Finset.prod_range_succ]
  have hreverse : 0 < axisMove length rule prob i w z := by
    rw [axisMove_prev length rule prob i h]
    split
    · exact add_pos (hp _) (hp _)
    · exact hp _
  have hratio : edgeRatio length rule prob i z.val =
      axisMove length rule prob i z w / axisMove length rule prob i w z := by
    rw [axisMove_next length rule prob i h, axisMove_prev length rule prob i h]
    rfl
  rw [hweight, hratio]
  field_simp

theorem axisBalance {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    {prob : Direction n → ℝ} (hp : ∀ d, 0 < prob d) (i : Fin n)
    (z w : Fin (length i + 1)) :
    axisWeight length rule prob i z * axisMove length rule prob i z w =
      axisWeight length rule prob i w * axisMove length rule prob i w z := by
  by_cases heq : z = w
  · subst w
    rfl
  by_cases hnext : w.val = z.val + 1
  · exact axisBalance_up length rule hp i hnext
  by_cases hprev : z.val = w.val + 1
  · exact (axisBalance_up length rule hp i hprev).symm
  have hv : z.val ≠ w.val := fun e => heq (Fin.ext e)
  have hf : ¬ (w.val ≤ z.val + 1 ∧ z.val ≤ w.val + 1) := by omega
  have hf' : ¬ (z.val ≤ w.val + 1 ∧ w.val ≤ z.val + 1) := by omega
  rw [axisMove_zero length rule prob i z w hf, axisMove_zero length rule prob i w z hf']
  simp

end ReflectedBox

/-! Detailed balance follows coordinate by coordinate. -/

open OMA.S_mo_67799
open scoped BigOperators

namespace ReflectedBox

noncomputable def normalized {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    (prob : Direction n → ℝ) (i : Fin n) (z : Fin (length i + 1)) : ℝ :=
  axisWeight length rule prob i z /
    (∑ j : Fin (length i + 1), axisWeight length rule prob i j)

theorem normalized_balance {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    {prob : Direction n → ℝ} (hp : ∀ d, 0 < prob d) (i : Fin n)
    (z w : Fin (length i + 1)) :
    normalized length rule prob i z * axisMove length rule prob i z w =
      normalized length rule prob i w * axisMove length rule prob i w z := by
  simpa only [normalized, div_mul_eq_mul_div] using congrArg
    (fun t => t / (∑ j : Fin (length i + 1), axisWeight length rule prob i j))
    (axisBalance length rule hp i z w)

def agreeExcept {n : ℕ} {length : Fin n → ℕ} (i : Fin n)
    (x y : Vertex length) : Prop :=
  ∀ j, j ≠ i → x j = y j

theorem agreeExcept_symm {n : ℕ} {length : Fin n → ℕ} {i : Fin n}
    {x y : Vertex length} (h : agreeExcept i x y) : agreeExcept i y x :=
  fun j hj => (h j hj).symm

theorem step_eq_iff {n : ℕ} {length : Fin n → ℕ} (rule : Reflection) (i : Fin n)
    (x y : Vertex length) (b : Bool) :
    step rule x (i, b) = y ↔ advance rule (x i) b = y i ∧ agreeExcept i x y := by
  constructor
  · intro h
    constructor
    · simpa [step] using congrFun h i
    · intro j hj
      simpa [step, Function.update_of_ne hj] using congrFun h j
  · rintro ⟨hi, h⟩
    funext j
    by_cases hj : j = i
    · subst j
      simpa [step] using hi
    · simpa [step, Function.update_of_ne hj] using h j hj

theorem transition_axis {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (prob : Direction n → ℝ) (i : Fin n) (x y : Vertex length)
    (h : agreeExcept i x y) :
    (∑ b : Bool, if step rule x (i,b) = y then prob (i,b) else 0) =
      axisMove length rule prob i (x i) (y i) := by
  unfold axisMove
  apply Finset.sum_congr rfl
  intro b _
  simp only [step_eq_iff, h, and_true]

theorem transition_axis_zero {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (prob : Direction n → ℝ) (i : Fin n) (x y : Vertex length)
    (h : ¬ agreeExcept i x y) :
    (∑ b : Bool, if step rule x (i,b) = y then prob (i,b) else 0) = 0 := by
  simp [step_eq_iff, h]

theorem stationary_factor {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (prob : Direction n → ℝ) (i : Fin n) (x : Vertex length) :
    stationary rule prob x = normalized length rule prob i (x i) *
      ∏ j ∈ Finset.univ.erase i, normalized length rule prob j (x j) := by
  unfold stationary
  change ∏ j : Fin n, normalized length rule prob j (x j) = _
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem balanced {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    {prob : Direction n → ℝ} (hp : ∀ d, 0 < prob d) (x y : Vertex length) :
    stationary rule prob x * transitions rule prob x y =
      stationary rule prob y * transitions rule prob y x := by
  classical
  simp only [transitions, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Finset.mul_sum]
  by_cases h : agreeExcept i x y
  · have hprod :
        (∏ j ∈ Finset.univ.erase i, normalized length rule prob j (x j)) =
          ∏ j ∈ Finset.univ.erase i, normalized length rule prob j (y j) := by
      exact Finset.prod_congr rfl (fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)])
    rw [transition_axis rule prob i x y h,
      transition_axis rule prob i y x (agreeExcept_symm h),
      stationary_factor rule prob i x, stationary_factor rule prob i y, hprod]
    have hb := normalized_balance length rule hp i (x i) (y i)
    calc
      _ = (normalized length rule prob i (x i) * axisMove length rule prob i (x i) (y i)) *
          (∏ j ∈ Finset.univ.erase i, normalized length rule prob j (y j)) := by ring
      _ = _ := by rw [hb]; ring
  · have h' : ¬ agreeExcept i y x := fun ht => h (agreeExcept_symm ht)
    rw [transition_axis_zero rule prob i x y h, transition_axis_zero rule prob i y x h', mul_zero, mul_zero]

end ReflectedBox

/-! A coordinate can always move one unit toward its destination. -/

open OMA.S_mo_67799
open scoped BigOperators

namespace ReflectedBox

def gap (a b : ℕ) : ℕ := (a - b) + (b - a)

def distance {n : ℕ} {length : Fin n → ℕ} (x y : Vertex length) : ℕ :=
  ∑ i, gap (x i).val (y i).val

theorem distance_le {n : ℕ} {length : Fin n → ℕ} (x y : Vertex length) :
    distance x y ≤ ∑ i, length i := by
  unfold distance
  apply Finset.sum_le_sum
  intro i _
  have hx := Nat.le_of_lt_succ (x i).isLt
  have hy := Nat.le_of_lt_succ (y i).isLt
  unfold gap
  omega

theorem exists_step_decreases {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (x y : Vertex length) (h : x ≠ y) :
    ∃ d : Direction n, distance (step rule x d) y + 1 = distance x y := by
  classical
  have hx : ¬ ∀ i, x i = y i := fun he => h (funext he)
  obtain ⟨i, hi⟩ := not_forall.mp hx
  have hiv : (x i).val ≠ (y i).val := fun eq => hi (Fin.ext eq)
  let goUp : Bool := decide ((x i).val < (y i).val)
  refine ⟨(i,goUp), ?_⟩
  let z := step rule x (i, goUp)
  have hexcept : ∀ j, j ≠ i → z j = x j := by
    intro j hj
    simp [z, step, Function.update_of_ne hj]
  have hz : gap (z i).val (y i).val + 1 = gap (x i).val (y i).val := by
    have hmax := Nat.le_of_lt_succ (y i).isLt
    by_cases hlt : (x i).val < (y i).val
    · have hxmax : (x i).val < length i := by omega
      change gap ((step rule x (i, goUp)) i).val (y i).val + 1 = _
      simp only [step, Function.update_self]
      have hup : goUp = true := by simp [goUp, hlt]
      rw [hup]
      simp [advance, hxmax, gap]
      omega
    · have h0 : (x i).val ≠ 0 := by omega
      change gap ((step rule x (i, goUp)) i).val (y i).val + 1 = _
      simp only [step, Function.update_self]
      have hdown : goUp = false := by simp [goUp, hlt]
      rw [hdown]
      simp [advance, h0, gap]
      omega
  have hsum : (∑ j ∈ Finset.univ.erase i, gap (z j).val (y j).val) =
      ∑ j ∈ Finset.univ.erase i, gap (x j).val (y j).val := by
    exact Finset.sum_congr rfl (fun j hj => by rw [hexcept j (Finset.ne_of_mem_erase hj)])
  change distance z y + 1 = distance x y
  unfold distance
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), hsum]
  omega

theorem monotone_path {n : ℕ} {length : Fin n → ℕ} (rule : Reflection)
    (x y : Vertex length) :
    ∃ path : List (Direction n),
      path.foldl (step rule) x = y ∧ path.length = distance x y := by
  let goal (k : ℕ) : Prop := ∀ z : Vertex length, distance z y = k →
    ∃ path : List (Direction n),
      path.foldl (step rule) z = y ∧ path.length = k
  have hg : ∀ k, goal k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro z hk
        by_cases he : z = y
        · subst z
          refine ⟨[], rfl, ?_⟩
          simp [distance, gap] at hk
          simpa using hk
        · obtain ⟨d, hd⟩ := exists_step_decreases rule z y he
          have hlt : distance (step rule z d) y < k := by omega
          obtain ⟨path, hpath, hlen⟩ := ih _ hlt (step rule z d) rfl
          exact ⟨d :: path, hpath, by simp [hlen, ← hk, hd]⟩
  exact hg (distance x y) x rfl

end ReflectedBox

/-! The maximum principle uses strict positivity and reachability. -/

open OMA.S_mo_67799
open scoped BigOperators

namespace ReflectedBox

structure FiniteWalk (V D : Type*) [Fintype D] where
  next : V → D → V
  prob : D → ℝ
  prob_pos : ∀ d, 0 < prob d
  sus : (∑ d, prob d) = 1
  reachable : ∀ x y, ∃ path : List D, path.foldl next x = y

namespace FiniteWalk

variable {V D : Type*} [Fintype V] [Fintype D]

noncomputable def row (w : FiniteWalk V D) (x y : V) : ℝ := by
  classical
  exact ∑ d, if w.next x d = y then w.prob d else 0

noncomputable def average (w : FiniteWalk V D) (f : V → ℝ) (x : V) : ℝ :=
  ∑ d, w.prob d * f (w.next x d)

omit [Fintype V] in
theorem row_nonneg (w : FiniteWalk V D) (x y : V) : 0 ≤ w.row x y := by
  classical
  unfold row
  exact Finset.sum_nonneg (fun _ _ => by split <;> first | exact (w.prob_pos _).le | exact le_rfl)

omit [Fintype V] in
theorem prob_le_row (w : FiniteWalk V D) (x : V) (d : D) :
    w.prob d ≤ w.row x (w.next x d) := by
  classical
  unfold row
  have h := Finset.single_le_sum (f := fun e => if w.next x e = w.next x d then w.prob e else 0)
    (fun e _ => by split <;> first | exact (w.prob_pos e).le | exact le_rfl) (Finset.mem_univ d)
  rw [if_pos rfl] at h
  exact h

theorem row_sum (w : FiniteWalk V D) (x : V) : (∑ y, w.row x y) = 1 := by
  classical
  unfold row
  rw [Finset.sum_comm]
  simpa using w.sus

theorem average_as_row (w : FiniteWalk V D) (f : V → ℝ) (x : V) :
    w.average f x = ∑ y, w.row x y * f y := by
  classical
  unfold average row
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [show (∑ y, (if w.next x d = y then w.prob d else 0) * f y) =
      ∑ y, if w.next x d = y then w.prob d * f y else 0 by
    apply Finset.sum_congr rfl
    intro y _
    split <;> simp_all]
  simp

omit [Fintype V] in
theorem average_mono (w : FiniteWalk V D) {f g : V → ℝ}
    (h : ∀ x, f x ≤ g x) (x : V) : w.average f x ≤ w.average g x :=
  Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (h _) (w.prob_pos d).le)

omit [Fintype V] in
theorem average_const (w : FiniteWalk V D) (c : ℝ) (x : V) :
    w.average (fun _ => c) x = c := by
  unfold average
  rw [← Finset.sum_mul, w.sus, one_mul]

omit [Fintype V] in
theorem average_add (w : FiniteWalk V D) (f g : V → ℝ) (x : V) :
    w.average (fun y => f y + g y) x = w.average f x + w.average g x := by
  simp only [average, mul_add, Finset.sum_add_distrib]

omit [Fintype V] in
theorem average_sub (w : FiniteWalk V D) (f g : V → ℝ) (x : V) :
    w.average (fun y => f y - g y) x = w.average f x - w.average g x := by
  simp only [average, mul_sub, Finset.sum_sub_distrib]

omit [Fintype V] in
theorem average_neg (w : FiniteWalk V D) (f : V → ℝ) (x : V) :
    w.average (fun y => -f y) x = -w.average f x := by
  simp only [average, mul_neg, Finset.sum_neg_distrib]

omit [Fintype V] in
theorem average_scale (w : FiniteWalk V D) (c : ℝ) (f : V → ℝ) (x : V) :
    w.average (fun y => c * f y) x = c * w.average f x := by
  simp only [average, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

omit [Fintype V] in
theorem sum_average (w : FiniteWalk V D) {ι : Type*} (s : Finset ι)
    (f : ι → V → ℝ) (x : V) :
    ∑ i ∈ s, w.average (f i) x = w.average (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [average]
  | insert a s h ih =>
      simp_rw [Finset.sum_insert h, ih]
      rw [w.average_add]

omit [Fintype V] in
theorem average_max_step (w : FiniteWalk V D) (f : V → ℝ) (x : V)
    (hmax : ∀ y, f y ≤ f x) (hx : f x ≤ w.average f x) (d : D) :
    f (w.next x d) = f x := by
  let gap e := w.prob e * (f x - f (w.next x e))
  have hNonneg : ∀ e, 0 ≤ gap e := fun e =>
    mul_nonneg (w.prob_pos e).le (sub_nonneg.mpr (hmax _))
  have hSum : (∑ e, gap e) = f x - w.average f x := by
    dsimp [gap, average]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, w.sus, one_mul]
  have hle := Finset.single_le_sum (f := gap) (fun e _ => hNonneg e) (Finset.mem_univ d)
  rw [hSum] at hle
  have hzero : gap d = 0 := le_antisymm (hle.trans (sub_nonpos.mpr hx)) (hNonneg d)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (w.prob_pos d).ne')).symm

theorem maximum_principle (w : FiniteWalk V D) {boundary : Finset V}
    (hb : boundary.Nonempty) (f : V → ℝ) (c : ℝ)
    (hbc : ∀ x ∈ boundary, f x ≤ c)
    (hsub : ∀ x ∉ boundary, f x ≤ w.average f x) : ∀ x, f x ≤ c := by
  classical
  intro x
  obtain ⟨xmax, _, hmax⟩ := Finset.exists_max_image Finset.univ f
    (⟨x, Finset.mem_univ x⟩ : (Finset.univ : Finset V).Nonempty)
  suffices hm : f xmax ≤ c from (hmax x (Finset.mem_univ x)).trans hm
  by_contra! hm
  have hstep (y : V) (hy : f y = f xmax) (d : D) : f (w.next y d) = f xmax := by
    have hnb : y ∉ boundary := fun hyb => hm.not_ge (hy ▸ hbc y hyb)
    rw [← hy]
    exact w.average_max_step f y (fun z => by rw [hy]; exact hmax z (Finset.mem_univ z))
      (hsub y hnb) d
  have hpath (p : List D) (y : V) (hy : f y = f xmax) :
      f (p.foldl w.next y) = f xmax := by
    induction p generalizing y with
    | nil => exact hy
    | cons d p ih => exact ih (w.next y d) (hstep y hy d)
  obtain ⟨z, hz⟩ := hb
  obtain ⟨p, hp⟩ := w.reachable xmax z
  have hfz := hpath p xmax rfl
  rw [hp] at hfz
  exact hm.not_ge (hfz ▸ hbc z hz)

end FiniteWalk

noncomputable def boxWalk {n : ℕ} (length : Fin n → ℕ) (rule : Reflection)
    (prob : Direction n → ℝ) (hp : ∀ d, 0 < prob d) (hs : (∑ d, prob d) = 1) :
    FiniteWalk (Vertex length) (Direction n) where
  next := step rule
  prob := prob
  prob_pos := hp
  sus := hs
  reachable x y := by
    obtain ⟨p, h, _⟩ := monotone_path rule x y
    exact ⟨p, h⟩

end ReflectedBox

/-! The killed inverse is characterized by its finite Dirichlet problem. -/

open Matrix
open scoped BigOperators

namespace ReflectedBox.FiniteWalk

variable {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]

noncomputable def alive (a : Finset V) (x : V) : ℝ :=
  if x ∈ a then 0 else 1

noncomputable def killedMat (w : FiniteWalk V D) (a : Finset V) : Matrix V V ℝ :=
  fun x y => if x ∈ a ∨ y ∈ a then 0 else w.row x y

theorem killed_apply (w : FiniteWalk V D) (a : Finset V) (f : V → ℝ) (x : V) :
    (w.killedMat a *ᵥ f) x =
      if x ∈ a then 0 else w.average (fun y => if y ∈ a then 0 else f y) x := by
  simp only [Matrix.mulVec, dotProduct, killedMat, w.average_as_row]
  split_ifs with hx
  · simp [hx]
  · apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∈ a <;> simp [hx, hy]

omit [DecidableEq V] in
theorem zero_of_harmonic (w : FiniteWalk V D) {a : Finset V} (ha : a.Nonempty)
    (f : V → ℝ) (hb : ∀ x ∈ a, f x = 0)
    (hh : ∀ x ∉ a, f x = w.average f x) : f = 0 := by
  have hle := w.maximum_principle ha f 0 (fun x hx => (hb x hx).le)
    (fun x hx => (hh x hx).le)
  have hge := w.maximum_principle ha (fun x => -f x) 0
    (fun x hx => by simp [hb x hx])
    (fun x hx => by rw [w.average_neg, hh x hx])
  funext x
  exact le_antisymm (hle x) (neg_nonpos.mp (hge x))

theorem killed_unit (w : FiniteWalk V D) {a : Finset V} (ha : a.Nonempty) :
    IsUnit (1 - w.killedMat a).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro f g h
  let u := f - g
  have hu : (1 - w.killedMat a) *ᵥ u = 0 := by
    simp [u, Matrix.mulVec_sub, h]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu
  have hz (x : V) (hx : x ∈ a) : u x = 0 := by
    simpa [w.killed_apply, hx] using congrFun hu x
  have he (y : V) : (if y ∈ a then 0 else u y) = u y := by
    split_ifs with hy
    · exact (hz y hy).symm
    · rfl
  have hhar (x : V) (hx : x ∉ a) : u x = w.average u x := by
    simpa [w.killed_apply, hx, he] using congrFun hu x
  exact sub_eq_zero.mp (w.zero_of_harmonic ha u hz hhar)

noncomputable def hitValue (w : FiniteWalk V D) (a : Finset V) : V → ℝ :=
  (1 - w.killedMat a)⁻¹ *ᵥ alive a

theorem hit_kernel (w : FiniteWalk V D) {a : Finset V} (ha : a.Nonempty) :
    w.hitValue a = alive a + w.killedMat a *ᵥ w.hitValue a := by
  have hm : (1 - w.killedMat a) *ᵥ w.hitValue a = alive a := by
    rw [hitValue, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (w.killed_unit ha),
      Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at hm
  exact hm

theorem hit_on (w : FiniteWalk V D) {a : Finset V} (ha : a.Nonempty) {x : V}
    (hx : x ∈ a) : w.hitValue a x = 0 := by
  simpa [alive, w.killed_apply, hx] using congrFun (w.hit_kernel ha) x

theorem hit_off (w : FiniteWalk V D) {a : Finset V} (ha : a.Nonempty) {x : V}
    (hx : x ∉ a) : w.hitValue a x = 1 + w.average (w.hitValue a) x := by
  have hfilter (y : V) : (if y ∈ a then 0 else w.hitValue a y) = w.hitValue a y := by
    split_ifs with hy
    · exact (w.hit_on ha hy).symm
    · rfl
  simpa [alive, w.killed_apply, hx, hfilter] using congrFun (w.hit_kernel ha) x

theorem hit_nonneg (w : FiniteWalk V D) {a : Finset V} (ha : a.Nonempty) (x : V) :
    0 ≤ w.hitValue a x := by
  apply neg_nonpos.mp
  refine w.maximum_principle ha (fun y => -w.hitValue a y) 0 ?_ ?_ x
  · intro y hy
    simp [w.hit_on ha hy]
  · intro y hy
    rw [w.average_neg, w.hit_off ha hy]
    linarith

noncomputable def avoid (w : FiniteWalk V D) (a : Finset V) : ℕ → V → ℝ
  | 0 => alive a
  | t + 1 => fun x => if x ∈ a then 0 else w.average (w.avoid a t) x

omit [Fintype V] in
theorem avoid_on (w : FiniteWalk V D) (a : Finset V) (t : ℕ) {x : V} (hx : x ∈ a) :
    w.avoid a t x = 0 := by
  cases t <;> simp [avoid, alive, hx]

omit [Fintype V] in
theorem avoid_nonneg (w : FiniteWalk V D) (a : Finset V) (t : ℕ) (x : V) :
    0 ≤ w.avoid a t x := by
  induction t generalizing x with
  | zero => simp [avoid, alive, ite_nonneg]
  | succ t ih =>
      by_cases hx : x ∈ a
      · simp [avoid, hx]
      · simp only [avoid, hx, if_false]
        rw [← w.average_const 0 x]
        exact w.average_mono ih x

omit [Fintype V] in
theorem avoid_partial_on (w : FiniteWalk V D) (a : Finset V) (t : ℕ) {x : V}
    (hx : x ∈ a) : (∑ j ∈ Finset.range t, w.avoid a j x) = 0 := by
  simp [w.avoid_on a _ hx]

omit [Fintype V] in
theorem avoid_partial_off (w : FiniteWalk V D) (a : Finset V) (t : ℕ) {x : V}
    (hx : x ∉ a) :
    (∑ j ∈ Finset.range (t + 1), w.avoid a j x) =
      1 + w.average (fun y => ∑ j ∈ Finset.range t, w.avoid a j y) x := by
  rw [Finset.sum_range_succ', add_comm]
  simp only [avoid, alive, hx, if_false]
  rw [w.sum_average]

theorem avoid_partial_le (w : FiniteWalk V D) {a : Finset V} (ha : a.Nonempty)
    (t : ℕ) (x : V) : (∑ j ∈ Finset.range t, w.avoid a j x) ≤ w.hitValue a x := by
  induction t generalizing x with
  | zero => simpa using w.hit_nonneg ha x
  | succ t ih =>
      by_cases hx : x ∈ a
      · rw [w.avoid_partial_on a _ hx, w.hit_on ha hx]
      · rw [w.avoid_partial_off a t hx, w.hit_off ha hx]
        exact add_le_add_right (w.average_mono ih x) 1

theorem avoid_summable (w : FiniteWalk V D) {a : Finset V} (ha : a.Nonempty) (x : V) :
    Summable (fun t => w.avoid a t x) :=
  summable_of_sum_range_le (fun t => w.avoid_nonneg a t x) (fun t => w.avoid_partial_le ha t x)

omit [Fintype V] [DecidableEq V] in
theorem tsum_average (w : FiniteWalk V D) (f : ℕ → V → ℝ) (x : V)
    (hs : ∀ y, Summable (fun t => f t y)) :
    (∑' t, w.average (f t) x) = w.average (fun y => ∑' t, f t y) x := by
  unfold average
  rw [Summable.tsum_finsetSum (fun d _ => (hs (w.next x d)).mul_left (w.prob d))]
  exact Finset.sum_congr rfl (fun d _ => ((hs (w.next x d)).tsum_mul_left (w.prob d)))

set_option maxHeartbeats 800000 in
theorem avoid_tsum (w : FiniteWalk V D) {a : Finset V} (ha : a.Nonempty) (x : V) :
    (∑' t, w.avoid a t x) = w.hitValue a x := by
  let k : V → ℝ := fun y => ∑' t, w.avoid a t y
  have hk (y : V) (hy : y ∈ a) : k y = 0 := by
    simp [k, w.avoid_on a _ hy]
  have hk' (y : V) (hy : y ∉ a) : k y = 1 + w.average k y := by
    dsimp [k]
    rw [Summable.tsum_eq_zero_add (w.avoid_summable ha y)]
    simp only [avoid, alive, hy, if_false]
    rw [w.tsum_average (w.avoid a) y (w.avoid_summable ha)]
  have h := congrFun (w.zero_of_harmonic ha (fun y => k y - w.hitValue a y)
    (fun y hy => by rw [hk y hy, w.hit_on ha hy, sub_self])
    (fun y hy => by
      rw [w.average_sub, hk' y hy, w.hit_off ha hy]
      ring)) x
  exact sub_eq_zero.mp h

end ReflectedBox.FiniteWalk

/-! Inclusion–exclusion expands each cover tail into target-avoidance tails. -/

open scoped BigOperators

namespace ReflectedBox.FiniteWalk

variable {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]

noncomputable def coverTail (w : FiniteWalk V D) : ℕ → Finset V → V → ℝ
  | 0, a, x => if (a.erase x).Nonempty then 1 else 0
  | t + 1, a, x => w.average (w.coverTail t (a.erase x)) x

omit [Fintype V] in
theorem coverTail_nonneg (w : FiniteWalk V D) (t : ℕ) (a : Finset V) (x : V) :
    0 ≤ w.coverTail t a x := by
  induction t generalizing a x with
  | zero => simp [coverTail, ite_nonneg]
  | succ t ih =>
      rw [coverTail, ← w.average_const 0 x]
      exact w.average_mono (ih (a.erase x)) x

omit [Fintype V] in
theorem coverTail_mono (w : FiniteWalk V D) (t : ℕ) {a b : Finset V} (h : a ⊆ b) (x : V) :
    w.coverTail t a x ≤ w.coverTail t b x := by
  have herase {a b : Finset V} (h : a ⊆ b) (x : V) : a.erase x ⊆ b.erase x :=
    fun y hy => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, h (Finset.mem_erase.mp hy).2⟩
  induction t generalizing a b x with
  | zero =>
      by_cases hn : (a.erase x).Nonempty
      · simp [coverTail, hn, hn.mono (herase h x)]
      · simp [coverTail, hn, ite_nonneg]
  | succ t ih =>
      rw [coverTail, coverTail]
      exact w.average_mono (ih (herase h x)) x

omit [Fintype V] in
theorem coverTail_erase (w : FiniteWalk V D) (t : ℕ) (a : Finset V) (x : V) :
    w.coverTail t a x = w.coverTail t (a.erase x) x := by
  cases t <;> simp [coverTail]

noncomputable def sign (a : Finset V) : ℝ :=
  (-1) ^ (a.card - 1)

omit [Fintype V] in
theorem alternating_sum (a : Finset V) :
    (∑ b ∈ a.powerset.erase ∅, sign b) = if a.Nonempty then 1 else 0 := by
  classical
  have hprod := Finset.prod_sub (fun _ : V => (1 : ℝ)) (fun _ => 1) a
  simp only [sub_self, Finset.prod_const, one_pow, mul_one] at hprod
  have hsplit := Finset.sum_erase_add
    (s := a.powerset) (f := fun b : Finset V => (-1 : ℝ) ^ b.card)
    (Finset.empty_mem_powerset a)
  have hneg (b : Finset V) (hb : b ∈ a.powerset.erase ∅) : (-1 : ℝ) ^ b.card = -sign b := by
    have hc : 0 < b.card := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hb))
    unfold sign
    rw [show b.card = (b.card - 1) + 1 by omega, pow_succ]
    rw [show b.card - 1 + 1 - 1 = b.card - 1 by omega]
    ring
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hsplit
  simp only [Finset.card_empty, pow_zero, ← hprod] at hsplit
  by_cases ha : a.Nonempty
  · rw [if_pos ha]
    have p : (0 : ℝ) ^ a.card = 0 := zero_pow (Finset.card_ne_zero.mpr ha)
    linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

omit [Fintype V] in
theorem powerset_filter_erase (a : Finset V) (x : V) :
    (a.powerset.erase ∅).filter (fun b => x ∉ b) = (a.erase x).powerset.erase ∅ := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hne, hba⟩, hx⟩
    exact ⟨hne, fun y hy => Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hy), hba hy⟩⟩
  · rintro ⟨hne, hba⟩
    exact ⟨⟨hne, fun y hy => Finset.mem_of_mem_erase (hba hy)⟩,
      fun hx => Finset.notMem_erase x a (hba hx)⟩

omit [Fintype V] in
theorem sum_over_erase (a : Finset V) (x : V) (f : Finset V → ℝ) :
    (∑ b ∈ a.powerset.erase ∅, if x ∈ b then 0 else f b) =
      ∑ b ∈ (a.erase x).powerset.erase ∅, f b := by
  classical
  rw [← powerset_filter_erase, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : x ∈ b <;> simp [h]

omit [Fintype V] in
theorem coverTail_alternating (w : FiniteWalk V D) (t : ℕ) (a : Finset V) (x : V) :
    w.coverTail t a x = ∑ b ∈ a.powerset.erase ∅, sign b * w.avoid b t x := by
  induction t generalizing a x with
  | zero =>
      simp only [coverTail, avoid, alive, mul_ite, mul_zero, mul_one]
      rw [sum_over_erase, alternating_sum]
  | succ t ih =>
      simp only [coverTail, avoid, mul_ite, mul_zero]
      rw [sum_over_erase]
      rw [show w.coverTail t (a.erase x) =
        (fun y => ∑ b ∈ (a.erase x).powerset.erase ∅, sign b * w.avoid b t y) from
          funext (ih (a.erase x))]
      rw [← w.sum_average]
      apply Finset.sum_congr rfl
      intro b _
      rw [w.average_scale]

noncomputable def coverValue (w : FiniteWalk V D) (a : Finset V) (x : V) : ℝ :=
  ∑' t, w.coverTail t a x

theorem cover_summable (w : FiniteWalk V D) (a : Finset V) (x : V) :
    Summable (fun t => w.coverTail t a x) := by
  simp_rw [w.coverTail_alternating]
  exact summable_sum fun b hb =>
    (w.avoid_summable (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hb)) x).mul_left _

theorem cover_alternating (w : FiniteWalk V D) (a : Finset V) (x : V) :
    w.coverValue a x = ∑ b ∈ a.powerset.erase ∅, sign b * w.hitValue b x := by
  have hb' (b : Finset V) (hb : b ∈ a.powerset.erase ∅) : b.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hb)
  simp_rw [coverValue, w.coverTail_alternating]
  rw [Summable.tsum_finsetSum (fun b hb => (w.avoid_summable (hb' b hb) x).mul_left _)]
  exact Finset.sum_congr rfl (fun b hb => by
    rw [(w.avoid_summable (hb' b hb) x).tsum_mul_left, w.avoid_tsum (hb' b hb)])

omit [Fintype V] in
theorem cover_erase (w : FiniteWalk V D) (a : Finset V) (x : V) :
    w.coverValue a x = w.coverValue (a.erase x) x :=
  tsum_congr fun t => w.coverTail_erase t a x

theorem cover_off (w : FiniteWalk V D) {a : Finset V} (ha : a.Nonempty) {x : V}
    (hx : x ∉ a) : w.coverValue a x = 1 + w.average (w.coverValue a) x := by
  unfold coverValue
  rw [Summable.tsum_eq_zero_add (w.cover_summable a x)]
  simp only [coverTail, Finset.erase_eq_of_notMem hx, ha, if_true]
  rw [w.tsum_average (fun t => w.coverTail t a) x (w.cover_summable a)]

theorem cover_mono (w : FiniteWalk V D) {a b : Finset V} (h : a ⊆ b) (x : V) :
    w.coverValue a x ≤ w.coverValue b x :=
  Summable.tsum_le_tsum (fun t => w.coverTail_mono t h x) (w.cover_summable a x) (w.cover_summable b x)

theorem cover_empty (w : FiniteWalk V D) (x : V) : w.coverValue ∅ x = 0 := by
  classical
  rw [w.cover_alternating]
  simp

theorem cover_singleton (w : FiniteWalk V D) (x y : V) :
    w.coverValue {y} x = w.hitValue {y} x := by
  classical
  rw [w.cover_alternating]
  have h : ({y} : Finset V).powerset.erase ∅ = {{y}} := by
    ext b
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, hb⟩
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have e : z = y := Finset.mem_singleton.mp (hb hz)
      subst z
      exact Finset.Subset.antisymm hb (Finset.singleton_subset_iff.mpr hz)
    · rintro rfl
      exact ⟨Finset.singleton_ne_empty y, Finset.Subset.rfl⟩
  rw [h, Finset.sum_singleton]
  simp [sign]

end ReflectedBox.FiniteWalk

/-! Splitting a direction history at its first step gives the cover-tail recurrence. -/

open OMA.S_mo_67799
open scoped BigOperators

namespace ReflectedBox

variable {n : ℕ} {length : Fin n → ℕ}

theorem position_cons (r : Reflection) (x : Vertex length) (d : Direction n)
    (t : ℕ) (p : Fin t → Direction n) :
    position r x (t + 1) (Fin.cons (α := fun _ => Direction n) d p) = position r (step r x d) t p := by
  induction t with
  | zero => simp [position]
  | succ t ih =>
      rw [position]
      have hp : (fun i : Fin (t + 1) => Fin.cons (α := fun _ => Direction n) d p i.castSucc) =
          Fin.cons (α := fun _ => Direction n) d (fun i : Fin t => p i.castSucc) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
      have hlast : Fin.last (t + 1) = (Fin.last t).succ := by ext; rfl
      rw [hp, ih, hlast, Fin.cons_succ]
      rfl

theorem visited_zero (r : Reflection) (x : Vertex length) (p : Fin 0 → Direction n) :
    visited r x 0 p = {x} := by
  classical
  ext y
  simp [visited, position]

theorem visited_cons (r : Reflection) (x : Vertex length) (d : Direction n)
    (t : ℕ) (p : Fin t → Direction n) :
    visited r x (t + 1) (Fin.cons (α := fun _ => Direction n) d p) =
      insert x (visited r (step r x d) t p) := by
  classical
  let h := Fin.cons (α := fun _ => Direction n) d p
  change (Finset.univ.image (fun j : Fin (t + 2) =>
    position r x j.val (fun i => h ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩))) =
    insert x (visited r (step r x d) t p)
  have hs (j : Fin (t + 1)) :
      (fun i : Fin (j.val + 1) =>
        h ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.succ.isLt)⟩) =
      Fin.cons (α := fun _ => Direction n) d
        (fun i : Fin j.val => p ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.isLt)⟩) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [h]
    · let k' : Fin t := ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩
      change h k'.succ = Fin.cons (α := fun _ => Direction n) d _ k.succ
      rw [Fin.cons_succ]
      exact Fin.cons_succ (α := fun _ => Direction n) d p k'
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, visited]
  constructor
  · rintro ⟨j, hj⟩
    refine Fin.cases ?_ (fun k => ?_) j hj
    · intro hx
      exact Or.inl hx.symm
    · intro hk
      right
      refine ⟨k, ?_⟩
      change position r x (k.val + 1)
        (fun i => h ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.succ.isLt)⟩) = y at hk
      rwa [hs k, position_cons] at hk
  · rintro (rfl | ⟨j, hj⟩)
    · exact ⟨0, rfl⟩
    · refine ⟨j.succ, ?_⟩
      change position r x (j.val + 1)
        (fun i => h ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ j.succ.isLt)⟩) = y
      rwa [hs j, position_cons]

noncomputable def pathTail (r : Reflection) (p : Direction n → ℝ) (x : Vertex length)
    (t : ℕ) (a : Finset (Vertex length)) : ℝ := by
  classical
  exact ∑ path : Fin t → Direction n,
    if a ⊆ visited r x t path then 0 else ∏ j, p (path j)

theorem erased_subset_insert {V : Type*} [DecidableEq V] (a b : Finset V) (x : V) :
    a ⊆ insert x b ↔ a.erase x ⊆ b := by
  constructor
  · intro h y hy
    obtain ⟨hne, hya⟩ := Finset.mem_erase.mp hy
    exact (Finset.mem_insert.mp (h hya)).resolve_left hne
  · intro h y hy
    by_cases he : y = x
    · subst y
      exact Finset.mem_insert_self x b
    · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨he, hy⟩))

theorem pathTail_succ (r : Reflection) (p : Direction n → ℝ) (x : Vertex length)
    (t : ℕ) (a : Finset (Vertex length)) :
    pathTail r p x (t + 1) a =
      ∑ d, p d * pathTail r p (step r x d) t (a.erase x) := by
  classical
  unfold pathTail
  let weight (h : Fin (t + 1) → Direction n) :=
    if a ⊆ visited r x (t + 1) h then 0 else ∏ j, p (h j)
  change (∑ h, weight h) = _
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => Direction n)) _ weight (fun _ => rfl),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  have he : (Fin.consEquiv (fun _ : Fin (t + 1) => Direction n)) (d, h) =
      Fin.cons (α := fun _ => Direction n) d h := rfl
  rw [he]
  simp only [weight, visited_cons, erased_subset_insert, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, mul_ite, mul_zero]

theorem pathTail_zero (r : Reflection) (p : Direction n → ℝ) (x : Vertex length)
    (a : Finset (Vertex length)) :
    pathTail r p x 0 a = if (a.erase x).Nonempty then 1 else 0 := by
  classical
  unfold pathTail
  simp only [visited_zero, Finset.univ_eq_empty, Finset.prod_empty, Fintype.sum_unique]
  simp only [show ({x} : Finset (Vertex length)) = insert x ∅ by simp,
    erased_subset_insert, Finset.subset_empty, ← Finset.not_nonempty_iff_eq_empty, ite_not]

end ReflectedBox

/-! The sum of the losses from dropping one target is harmonic off the target set. -/

open OMA.S_mo_67799
open scoped BigOperators

namespace ReflectedBox.FiniteWalk

variable {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]

noncomputable def coverDrop (w : FiniteWalk V D) (a : Finset V) (x : V) : ℝ :=
  ∑ y ∈ a, (w.coverValue a x - w.coverValue (a.erase y) x)

omit [Fintype V] in
theorem coverDrop_erase (w : FiniteWalk V D) (a : Finset V) {x : V} (hx : x ∈ a) :
    w.coverDrop a x = w.coverDrop (a.erase x) x := by
  classical
  unfold coverDrop
  rw [← Finset.sum_erase_add (s := a) (f := fun y => w.coverValue a x - w.coverValue (a.erase y) x) hx]
  have he := w.cover_erase a x
  rw [sub_eq_zero.mpr he, add_zero]
  apply Finset.sum_congr rfl
  intro y _
  have h : (a.erase y).erase x = (a.erase x).erase y := by
    ext z
    simp only [Finset.mem_erase]
    tauto
  rw [he, w.cover_erase (a.erase y) x, h]

theorem coverDrop_harmonic (w : FiniteWalk V D) {a : Finset V} (ha : 2 ≤ a.card)
    {x : V} (hx : x ∉ a) : w.coverDrop a x = w.average (w.coverDrop a) x := by
  classical
  have hna : a.Nonempty := Finset.card_pos.mp (by omega)
  unfold coverDrop
  rw [← w.sum_average]
  apply Finset.sum_congr rfl
  intro y hy
  have hnb : (a.erase y).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hy]; omega)
  have hx' : x ∉ a.erase y := fun h => hx (Finset.mem_of_mem_erase h)
  rw [w.cover_off hna hx, w.cover_off hnb hx', w.average_sub]
  ring

theorem coverDrop_le (w : FiniteWalk V D) (H : ℝ) (hH : 0 ≤ H)
    (ht : ∀ x y, w.hitValue {y} x ≤ H) (a : Finset V) (x : V) :
    w.coverDrop a x ≤ H := by
  classical
  induction h : a.card using Nat.strong_induction_on generalizing a x with
  | h m ih =>
    rcases m with _ | m
    · have ha : a = ∅ := Finset.card_eq_zero.mp h
      simpa [coverDrop, ha] using hH
    rcases m with _ | m
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h
      subst a
      simpa [coverDrop, w.cover_singleton, w.cover_empty] using ht x y
    · have hna : a.Nonempty := Finset.card_pos.mp (by omega)
      refine w.maximum_principle hna (w.coverDrop a) H ?_ ?_ x
      · intro y hy
        rw [w.coverDrop_erase a hy]
        have hc := Finset.card_erase_of_mem hy
        exact ih (a.erase y).card (by omega) (a.erase y) y rfl
      · intro y hy
        exact (w.coverDrop_harmonic (by omega) hy).le

theorem harmonic_succ (n : ℕ) : harmonic (n + 1) = harmonic n + 1 / ((n : ℝ) + 1) := by
  simp only [harmonic, Finset.sum_range_succ]

theorem cover_le_harmonic (w : FiniteWalk V D) (H : ℝ) (hH : 0 ≤ H)
    (ht : ∀ x y, w.hitValue {y} x ≤ H) (a : Finset V) (x : V) :
    w.coverValue a x ≤ H * harmonic a.card := by
  classical
  induction h : a.card using Nat.strong_induction_on generalizing a x with
  | h m ih =>
    cases m with
    | zero =>
      have ha : a = ∅ := Finset.card_eq_zero.mp h
      simp [ha, w.cover_empty, harmonic]
    | succ m =>
      have hc (y : V) (hy : y ∈ a) : (a.erase y).card = m := by
        rw [Finset.card_erase_of_mem hy, h, Nat.succ_sub_one]
      have hsum : (∑ y ∈ a, w.coverValue (a.erase y) x) ≤ (a.card : ℝ) * (H * harmonic m) := by
        have hsum' := Finset.sum_le_sum (s := a) (g := fun _ => H * harmonic m)
          (f := fun y => w.coverValue (a.erase y) x)
          (fun y hy => by
            exact ih m (Nat.lt_succ_self m) (a.erase y) x (hc y hy))
        simpa using hsum'
      have hdrop := w.coverDrop_le H hH ht a x
      simp only [coverDrop, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hdrop
      have hbound : (a.card : ℝ) * w.coverValue a x ≤ H + (a.card : ℝ) * (H * harmonic m) := by
        linarith
      simp only [h, Nat.cast_succ] at hbound
      rw [harmonic_succ]
      have hpos : 0 < (m : ℝ) + 1 := by positivity
      apply le_of_mul_le_mul_left ?_ hpos
      calc
        ((m : ℝ) + 1) * w.coverValue a x ≤ H + ((m : ℝ) + 1) * (H * harmonic m) := hbound
        _ = ((m : ℝ) + 1) * (H * (harmonic m + 1 / ((m : ℝ) + 1))) := by
          field_simp [hpos.ne']
          ring

theorem full_cover_le (w : FiniteWalk V D) (H : ℝ) (hH : 0 ≤ H)
    (ht : ∀ x y, w.hitValue {y} x ≤ H) (x : V) :
    w.coverValue Finset.univ x ≤ H * harmonic (Fintype.card V - 1) := by
  rw [w.cover_erase Finset.univ x]
  have h := w.cover_le_harmonic H hH ht (Finset.univ.erase x) x
  rwa [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at h

end ReflectedBox.FiniteWalk

/-! A potential-level cut bounds every positive edge current by one. -/

open scoped BigOperators

namespace ReflectedBox.FiniteWalk

variable {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]

structure Reversible (w : FiniteWalk V D) (p : V → ℝ) : Prop where
  pos : ∀ x, 0 < p x
  normalized : (∑ x, p x) = 1
  balance : ∀ x y, p x * w.row x y = p y * w.row y x

noncomputable def conductance (w : FiniteWalk V D) (p : V → ℝ) (x y : V) : ℝ :=
  p x * w.row x y

noncomputable def laplace (w : FiniteWalk V D) (p : V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  p x * (f x - w.average f x)

omit [DecidableEq V] in
theorem laplace_sum_edges (w : FiniteWalk V D) (p : V → ℝ) (f : V → ℝ) (x : V) :
    w.laplace p f x = ∑ y, w.conductance p x y * (f x - f y) := by
  unfold laplace conductance
  rw [w.average_as_row]
  simp only [mul_sub, Finset.sum_sub_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, w.row_sum, one_mul]

theorem laplace_cut {w : FiniteWalk V D} {p : V → ℝ} (rev : w.Reversible p)
    (f : V → ℝ) (s : Finset V) :
    (∑ x ∈ s, w.laplace p f x) =
      ∑ x ∈ s, ∑ y ∈ Finset.univ \ s, w.conductance p x y * (f x - f y) := by
  classical
  let c x y := w.conductance p x y * (f x - f y)
  have hswap (x y : V) : c x y = -c y x := by
    dsimp [c, conductance]
    rw [rev.balance x y]
    ring
  have hzero : (∑ x ∈ s, ∑ y ∈ s, c x y) = 0 := by
    have h := calc
      (∑ x ∈ s, ∑ y ∈ s, c x y) = ∑ x ∈ s, ∑ y ∈ s, c y x := Finset.sum_comm
      _ = -(∑ x ∈ s, ∑ y ∈ s, c x y) := by simp_rw [← Finset.sum_neg_distrib, ← hswap]
    linarith
  simp_rw [w.laplace_sum_edges]
  change (∑ x ∈ s, ∑ y, c x y) = _
  have hsplit (x : V) : (∑ y, c x y) =
      (∑ y ∈ Finset.univ \ s, c x y) + (∑ y ∈ s, c x y) :=
    (Finset.sum_sdiff (Finset.subset_univ s)).symm
  simp_rw [hsplit, Finset.sum_add_distrib, hzero, add_zero]
  rfl

theorem laplace_total {w : FiniteWalk V D} {p : V → ℝ} (rev : w.Reversible p)
    (f : V → ℝ) : (∑ x, w.laplace p f x) = 0 := by
  classical
  simpa using w.laplace_cut rev f Finset.univ

theorem laplace_hit {w : FiniteWalk V D} {p : V → ℝ} (rev : w.Reversible p)
    (target x : V) : w.laplace p (w.hitValue {target}) x = p x - if x = target then 1 else 0 := by
  have hnon : ({target} : Finset V).Nonempty := Finset.singleton_nonempty target
  have ho (z : V) (hz : z ≠ target) : w.laplace p (w.hitValue {target}) z = p z := by
    have h := w.hit_off hnon (show z ∉ ({target} : Finset V) by simpa using hz)
    unfold laplace
    rw [h]
    ring
  by_cases h : x = target
  · subst x
    rw [if_pos rfl]
    have htot := w.laplace_total rev (w.hitValue {target})
    have hπ := rev.normalized
    rw [← Finset.sum_erase_add (s := Finset.univ) (f := fun z => w.laplace p (w.hitValue {target}) z)
      (Finset.mem_univ target)] at htot
    rw [← Finset.sum_erase_add (s := Finset.univ) (f := p) (Finset.mem_univ target)] at hπ
    have hsum : (∑ z ∈ Finset.univ.erase target, w.laplace p (w.hitValue {target}) z) =
        ∑ z ∈ Finset.univ.erase target, p z :=
      Finset.sum_congr rfl (fun z hz => ho z (Finset.ne_of_mem_erase hz))
    rw [hsum] at htot
    linarith
  · rw [if_neg h, sub_zero, ho x h]

theorem laplace_hit_sub {w : FiniteWalk V D} {p : V → ℝ} (rev : w.Reversible p)
    (x y v : V) :
    w.laplace p (fun z => w.hitValue {y} z - w.hitValue {x} z) v =
      (if v = x then 1 else 0) - (if v = y then 1 else 0) := by
  have h : w.laplace p (fun z => w.hitValue {y} z - w.hitValue {x} z) v =
    w.laplace p (w.hitValue {y}) v - w.laplace p (w.hitValue {x}) v := by
    simp only [laplace, w.average_sub]
    ring
  rw [h, w.laplace_hit rev, w.laplace_hit rev]
  ring

theorem current_le_one {w : FiniteWalk V D} {p : V → ℝ} (rev : w.Reversible p)
    (f : V → ℝ) (x y : V)
    (hf : ∀ v, w.laplace p f v = (if v = x then 1 else 0) - (if v = y then 1 else 0))
    {u v : V} (hdrop : f v < f u) :
    w.conductance p u v * (f u - f v) ≤ 1 := by
  classical
  let s := Finset.univ.filter (fun z => f u ≤ f z)
  let c a b := w.conductance p a b * (f a - f b)
  have hus : u ∈ s := by simp [s]
  have hvs : v ∈ Finset.univ \ s := by simp [s, hdrop]
  have hn (a : V) (ha : a ∈ s) (b : V) (hb : b ∈ Finset.univ \ s) : 0 ≤ c a b := by
    have hfa : f u ≤ f a := (Finset.mem_filter.mp ha).2
    have hfb : f b < f u := by simpa [s, Finset.mem_sdiff, not_le] using hb
    exact mul_nonneg (mul_nonneg (rev.pos a).le (w.row_nonneg a b)) (sub_nonneg.mpr (hfb.le.trans hfa))
  have hcut : (∑ a ∈ s, ∑ b ∈ Finset.univ \ s, c a b) ≤ 1 := by
    rw [← w.laplace_cut rev, Finset.sum_congr rfl (fun a _ => hf a), Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  exact (Finset.single_le_sum (hn u hus) hvs).trans
    ((Finset.single_le_sum (fun a ha => Finset.sum_nonneg (hn a ha)) hus).trans hcut)

theorem potential_step {w : FiniteWalk V D} {p : V → ℝ} (rev : w.Reversible p)
    (f : V → ℝ) (x y : V)
    (hf : ∀ v, w.laplace p f v = (if v = x then 1 else 0) - (if v = y then 1 else 0))
    {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (hp : ∀ a, l ≤ p a) (hd : ∀ d, δ ≤ w.prob d)
    (a : V) (d : D) : f a - f (w.next a d) ≤ 1 / (δ * l) := by
  by_cases he : f (w.next a d) < f a
  · have hcurrent := w.current_le_one rev f x y hf he
    have hlo : δ * l ≤ w.conductance p a (w.next a d) := by
      unfold conductance
      rw [mul_comm δ l]
      exact mul_le_mul (hp a) ((hd d).trans (w.prob_le_row a d))
        hδ.le (rev.pos a).le
    apply (le_div_iff₀ (mul_pos hδ hl)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr he.le)).trans hcurrent
  · exact (sub_nonpos.mpr (le_of_not_gt he)).trans (by positivity)

omit [Fintype V] [DecidableEq V] in
theorem path_telescope (w : FiniteWalk V D) (f : V → ℝ) (C : ℝ)
    (hstep : ∀ a d, f a - f (w.next a d) ≤ C) (path : List D) (a : V) :
    f a - f (path.foldl w.next a) ≤ (path.length : ℝ) * C := by
  induction path generalizing a with
  | nil => simp
  | cons d path ih =>
      have hp := ih (w.next a d)
      have hd := hstep a d
      simp only [List.foldl_cons, List.length_cons, Nat.cast_succ]
      linarith

theorem hit_le_length {w : FiniteWalk V D} {p : V → ℝ} (rev : w.Reversible p)
    {l δ : ℝ} (hl : 0 < l) (hδ : 0 < δ) (hp : ∀ a, l ≤ p a) (hd : ∀ d, δ ≤ w.prob d)
    (path : List D) (x y : V) (hpath : path.foldl w.next x = y) :
    w.hitValue {y} x ≤ (path.length : ℝ) / (δ * l) := by
  let f z := w.hitValue {y} z - w.hitValue {x} z
  have h := w.path_telescope f (1 / (δ * l))
    (w.potential_step rev f x y (w.laplace_hit_sub rev x y) hl hδ hp hd) path x
  rw [hpath] at h
  have hnx := w.hit_on (Finset.singleton_nonempty x) (Finset.mem_singleton_self x)
  have hny := w.hit_on (Finset.singleton_nonempty y) (Finset.mem_singleton_self y)
  dsimp [f] at h
  rw [hnx, hny, sub_zero, zero_sub, sub_neg_eq_add, mul_one_div] at h
  exact (le_add_of_nonneg_right (w.hit_nonneg (Finset.singleton_nonempty x) y)).trans h

theorem average_hit_at_target {w : FiniteWalk V D} {p : V → ℝ} (rev : w.Reversible p)
    (y : V) : w.average (w.hitValue {y}) y = 1 / p y - 1 := by
  have h := w.laplace_hit rev y y
  have hz := w.hit_on (Finset.singleton_nonempty y) (Finset.mem_singleton_self y)
  simp [laplace, hz] at h
  have he : (1 / p y - 1) * p y = 1 - p y := by
    field_simp [(rev.pos y).ne']
  apply (mul_left_inj' (rev.pos y).ne').mp
  rw [he]
  linarith

end ReflectedBox.FiniteWalk

/-! Apply the finite walk results to the reflected box. -/

open OMA.S_mo_67799 Matrix
open scoped BigOperators ENNReal

namespace ReflectedBox

variable {n : ℕ} {length : Fin n → ℕ}
variable (rule : Reflection) (prob : Direction n → ℝ)
variable (hp : ∀ d, 0 < prob d) (hs : (∑ d, prob d) = 1)

theorem pathTail_cover (x : Vertex length) (t : ℕ) (a : Finset (Vertex length)) :
    pathTail rule prob x t a = (boxWalk length rule prob hp hs).coverTail t a x := by
  induction t generalizing a x with
  | zero => rw [pathTail_zero, FiniteWalk.coverTail]
  | succ t ih =>
      rw [pathTail_succ, FiniteWalk.coverTail, FiniteWalk.average]
      apply Finset.sum_congr rfl
      intro d _
      rw [ih]
      rfl

theorem notCovered_tail (x : Vertex length) (t : ℕ) :
    notCovered rule prob x t = (boxWalk length rule prob hp hs).coverTail t Finset.univ x := by
  classical
  rw [← pathTail_cover rule prob hp hs]
  unfold notCovered pathTail
  apply Finset.sum_congr rfl
  intro h _
  by_cases hv : visited rule x t h = Finset.univ
  · simp [hv]
  · have hb : ¬Finset.univ ⊆ visited rule x t h := fun hn =>
      hv (Finset.Subset.antisymm (Finset.subset_univ _) hn)
    simp [hv, hb]

theorem expected_value (x : Vertex length) :
    expectedCover rule prob x = ENNReal.ofReal ((boxWalk length rule prob hp hs).coverValue Finset.univ x) := by
  let w := boxWalk length rule prob hp hs
  simp_rw [expectedCover, notCovered_tail rule prob hp hs]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun t => w.coverTail_nonneg t Finset.univ x) (w.cover_summable Finset.univ x)).symm

theorem box_row (x y : Vertex length) :
    (boxWalk length rule prob hp hs).row x y = transitions rule prob x y := by
  classical
  unfold FiniteWalk.row transitions
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : step rule x d = y <;> simp [boxWalk, h]

theorem box_killed (a : Finset (Vertex length)) :
    (boxWalk length rule prob hp hs).killedMat a = killed rule prob a := by
  classical
  ext x y
  by_cases h : x ∈ a ∨ y ∈ a <;>
    simp [FiniteWalk.killedMat, killed, h, box_row rule prob hp hs]

theorem box_hit (a : Finset (Vertex length)) (ha : a.Nonempty) (x : Vertex length) :
    (boxWalk length rule prob hp hs).hitValue a x = meanHit rule prob x a := by
  classical
  let w := boxWalk length rule prob hp hs
  by_cases hx : x ∈ a
  · rw [w.hit_on ha hx]
    simp [meanHit, hx]
  · simp only [FiniteWalk.hitValue, box_killed, meanHit, hx, if_false, Matrix.mulVec,
      dotProduct, FiniteWalk.alive]
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : y ∈ a <;> simp [hy]

theorem cover_exact (x : Vertex length) :
    (boxWalk length rule prob hp hs).coverValue Finset.univ x = exactCover rule prob x := by
  classical
  rw [FiniteWalk.cover_alternating]
  unfold exactCover
  apply Finset.sum_congr rfl
  intro a ha
  rw [box_hit rule prob hp hs a (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase ha))]
  rfl

theorem box_reversible :
    (boxWalk length rule prob hp hs).Reversible (stationary rule prob) where
  pos := stationary_pos rule hp
  normalized := stationary_sum_one rule hp
  balance := by
    intro x y
    rw [box_row rule prob hp hs, box_row rule prob hp hs]
    exact balanced rule hp x y

theorem box_min_le (x : Vertex length) :
    minMass (length := length) rule prob ≤ stationary rule prob x := by
  unfold minMass
  exact csInf_le (Set.finite_range (stationary (length := length) rule prob)).bddBelow
    (Set.mem_range_self x)

theorem box_hit_bound {δ : ℝ} (hd : 0 < δ) (hδ : ∀ d, δ ≤ prob d) (x y : Vertex length) :
    (boxWalk length rule prob hp hs).hitValue {y} x ≤
      (∑ i, (length i : ℝ)) / (δ * minMass (length := length) rule prob) := by
  let w := boxWalk length rule prob hp hs
  obtain ⟨path, hpath, hlen⟩ := monotone_path rule x y
  have hμ := minMass_pos (length := length) rule hp
  have hb := w.hit_le_length (box_reversible rule prob hp hs) hμ hd
    (box_min_le rule prob) hδ path x y hpath
  refine hb.trans (div_le_div_of_nonneg_right ?_ (mul_pos hd hμ).le)
  exact_mod_cast (show path.length ≤ ∑ i, length i by simpa only [hlen] using distance_le x y)

include hp hs in
theorem box_cover_upper {δ : ℝ} (hd : 0 < δ) (hδ : ∀ d, δ ≤ prob d) (x : Vertex length) :
    expectedCover rule prob x ≤ ENNReal.ofReal
      (((∑ i, (length i : ℝ)) / (δ * minMass (length := length) rule prob)) *
        harmonic (Fintype.card (Vertex length) - 1)) := by
  rw [expected_value rule prob hp hs]
  apply ENNReal.ofReal_le_ofReal
  have hc : 0 ≤ (∑ i, (length i : ℝ)) / (δ * minMass (length := length) rule prob) :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
      (mul_pos hd (minMass_pos rule hp)).le
  exact FiniteWalk.full_cover_le _ _ hc (box_hit_bound rule prob hp hs hd hδ) x

include hp hs in
theorem box_cover_lower :
    ∃ x : Vertex length,
      ENNReal.ofReal (1 / minMass (length := length) rule prob - 1) ≤ expectedCover rule prob x := by
  classical
  let w := boxWalk length rule prob hp hs
  obtain ⟨y, hy⟩ := Set.Nonempty.csInf_mem
    (Set.range_nonempty (stationary (length := length) rule prob))
    (Set.finite_range (stationary (length := length) rule prob))
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (w.hitValue {y})
    (⟨y, Finset.mem_univ y⟩ : (Finset.univ : Finset (Vertex length)).Nonempty)
  refine ⟨x, ?_⟩
  rw [expected_value rule prob hp hs]
  unfold minMass
  rw [← hy]
  apply ENNReal.ofReal_le_ofReal
  rw [← w.average_hit_at_target (box_reversible rule prob hp hs) y]
  have hle := w.average_mono (fun z => hx z (Finset.mem_univ z)) y
  rw [w.average_const] at hle
  rw [← w.cover_singleton x y] at hle
  exact hle.trans (w.cover_mono (Finset.subset_univ _) x)

end ReflectedBox

theorem OMA.solution : type_of% @OMA.S_mo_67799.main := by
  classical
  intro n length rule prob δ _ hd hd' hs
  have hp (d : Direction n) : 0 < prob d := hd.trans_le (hd' d)
  refine ⟨ReflectedBox.minMass_pos rule hp, ReflectedBox.stationary_sum_one rule hp,
    ReflectedBox.balanced rule hp, ?_, ?_, ReflectedBox.box_cover_lower rule prob hp hs⟩
  · intro a ha
    rw [← ReflectedBox.box_killed rule prob hp hs]
    exact ReflectedBox.FiniteWalk.killed_unit _ ha
  · intro x
    exact ⟨(ReflectedBox.expected_value rule prob hp hs x).trans
      (congrArg ENNReal.ofReal (ReflectedBox.cover_exact rule prob hp hs x)),
      ReflectedBox.box_cover_upper rule prob hp hs hd hd' x⟩
