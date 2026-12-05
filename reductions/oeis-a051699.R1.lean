import OMAStatements.S_oeis_a051699
import Mathlib

/-!
A complete interval between consecutive odd primes of gap 2h contributes
exactly h² to the sum of distances. The gap from 2 to 3 contributes zero.
We isolate the truncated second moment and the cost of omitting long gaps
and the unfinished interval at the upper endpoint.
-/

namespace OMA.R_oeis_a051699_R1

open Filter Asymptotics Finset OMA.S_oeis_a051699

/-- Truncated second moment over complete gaps, up to a squared-logarithmic cutoff. -/
def H1 : Prop :=
  let h := fun j => (Nat.nth Nat.Prime (j+1) - Nat.nth Nat.Prime j) / 2
  ∃ C : ℝ, 0 < C ∧
    (fun n : ℕ => ∑ j ∈ range (n.primeCounting - 1),
      if h j ≤ (Nat.log 2 n)^2 then (h j : ℝ)^2 else 0)
      ~[atTop] fun n => C * n * Real.log n

/-- The long complete gaps and the final gap contribute a negligible upper bound. -/
def H2 : Prop :=
  let h := fun j => (Nat.nth Nat.Prime (j+1) - Nat.nth Nat.Prime j) / 2
  (fun n : ℕ => 1 + (h (n.primeCounting - 1) : ℝ)^2 +
    ∑ j ∈ range (n.primeCounting - 1),
      if (Nat.log 2 n)^2 < h j then (h j : ℝ)^2 else 0)
    =o[atTop] fun n => (n : ℝ) * Real.log n

lemma distance_between {p q m : ℕ} (pp : p.Prime) (pq : q.Prime)
    (lower : p ≤ m) (upper : m ≤ q) (gap : ∀ t, p < t → t < q → ¬ t.Prime) :
    a m = min (m-p) (q-m) := by
  let D : Set ℕ := {d | (m+d).Prime ∨ (d ≤ m ∧ (m-d).Prime)}
  have left : m-p ∈ D := Or.inr ⟨by omega, by rwa [show m-(m-p) = p by omega]⟩
  have right : q-m ∈ D := Or.inl (by rwa [show m+(q-m) = q by omega])
  have hit := Nat.sInf_mem (show D.Nonempty from ⟨_, left⟩)
  change sInf D = min (m-p) (q-m)
  apply le_antisymm (le_min (Nat.sInf_le left) (Nat.sInf_le right))
  by_contra! tooSmall
  rcases hit with hi | ⟨hd, lo⟩
  · exact gap (m+sInf D) (by omega) (by omega) hi
  · exact gap (m-sInf D) (by omega) (by omega) lo

lemma first_distance : a 1 = 1 := by
  let D : Set ℕ := {d | (1+d).Prime ∨ (d ≤ 1 ∧ (1-d).Prime)}
  have one : 1 ∈ D := Or.inl Nat.prime_two
  change sInf D = 1
  have hit := Nat.sInf_mem (show D.Nonempty from ⟨1, one⟩)
  have nonzero : sInf D ≠ 0 := by
    intro h
    rw [h] at hit
    exact Nat.not_prime_one (by simpa [D] using hit)
  have := Nat.sInf_le one
  omega

lemma tent_step (g : ℕ) :
    (∑ t ∈ range (g+2), min t (g+2-t)) =
      (∑ t ∈ range g, min t (g-t)) + g+1 := by
  rw [Finset.sum_range_succ' (fun t => min t (g+2-t)) (g+1)]
  simp only [Nat.zero_min, add_zero]
  have shift : (∑ t ∈ range (g+1), min (t+1) (g+2-(t+1))) =
      ∑ t ∈ range (g+1), (min t (g-t) + 1) := by
    apply sum_congr rfl
    intro t ht
    have := mem_range.mp ht
    omega
  rw [shift, sum_add_distrib, sum_range_succ]
  simp [add_assoc]

lemma tent_even (h : ℕ) :
    (∑ t ∈ range (2*h), min t (2*h-t)) = h^2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ, tent_step, ih]
    ring

lemma whole_gap (j : ℕ) :
    (∑ m ∈ Ico (Nat.nth Nat.Prime j) (Nat.nth Nat.Prime (j+1)), a m) =
      ((Nat.nth Nat.Prime (j+1) - Nat.nth Nat.Prime j) / 2)^2 := by
  let p := Nat.nth Nat.Prime j
  let q := Nat.nth Nat.Prime (j+1)
  have lt : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
  have nop : ∀ t, p < t → t < q → ¬ t.Prime := fun _ ha hb hp =>
    (Nat.not_le_of_gt ha) (Nat.le_nth_of_lt_nth_succ hb hp)
  change (∑ m ∈ Ico p q, a m) = ((q-p)/2)^2
  rw [sum_Ico_eq_sum_range]
  have shape : (∑ t ∈ range (q-p), a (p+t)) =
      ∑ t ∈ range (q-p), min t (q-p-t) := by
    apply sum_congr rfl
    intro t ht
    have := mem_range.mp ht
    rw [distance_between (Nat.prime_nth_prime j) (Nat.prime_nth_prime (j+1))
      (show p ≤ p+t by omega) (show p+t ≤ q by omega) nop]
    change min (p+t-p) (q-(p+t)) = min t (q-p-t)
    congr 1 <;> omega
  rw [shape]
  by_cases zero : j = 0
  · subst j
    simp [p, q]
  · have low := Nat.add_two_le_nth_prime j
    change j+2 ≤ p at low
    have op : p = 2 ∨ p % 2 = 1 := (Nat.prime_nth_prime j).eq_two_or_odd
    have oq : q = 2 ∨ q % 2 = 1 := (Nat.prime_nth_prime (j+1)).eq_two_or_odd
    have even : 2*((q-p)/2) = q-p := by omega
    simpa only [even] using tent_even ((q-p)/2)

lemma cumulative (j : ℕ) :
    (∑ m ∈ Ico 1 (Nat.nth Nat.Prime j), a m) =
      1 + ∑ i ∈ range j, ((Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i) / 2)^2 := by
  induction j with
  | zero => simp [first_distance]
  | succ j ih =>
    have lower := Nat.add_two_le_nth_prime j
    have upper := (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)).le
    rw [← sum_Ico_consecutive a (by omega : 1 ≤ Nat.nth Nat.Prime j) upper, ih,
      whole_gap, sum_range_succ, add_assoc]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a051699.main := by
  rintro ⟨C, hC, hShort⟩ hTail
  let h := fun j => (Nat.nth Nat.Prime (j+1) - Nat.nth Nat.Prime j) / 2
  let k := fun n : ℕ => n.primeCounting - 1
  let total := fun n : ℕ => ∑ i ∈ range (k n), (h i : ℝ)^2
  let short := fun n : ℕ => ∑ i ∈ range (k n), if h i ≤ (Nat.log 2 n)^2 then (h i : ℝ)^2 else 0
  let long := fun n : ℕ => ∑ i ∈ range (k n), if (Nat.log 2 n)^2 < h i then (h i : ℝ)^2 else 0
  let S := fun n : ℕ => ∑ m ∈ Icc 1 n, (a m : ℝ)
  have split (n) : short n + long n = total n := by
    dsimp [short, long, total]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    by_cases cond : h i ≤ (Nat.log 2 n)^2 <;> simp [cond, lt_of_not_ge, not_lt_of_ge]
  have endpt (j) : (∑ m ∈ Ico 1 (Nat.nth Nat.Prime j), (a m : ℝ)) =
      1 + ∑ i ∈ range j, (h i : ℝ)^2 := by
    exact_mod_cast cumulative j
  have sandwich (n : ℕ) (hn : 2 ≤ n) :
      1 + total n ≤ S n ∧ S n ≤ 1 + total n + (h (k n) : ℝ)^2 := by
    have cnt : 0 < Nat.count Nat.Prime (n+1) :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr (by simpa using hn)
    have idx : k n + 1 = Nat.count Nat.Prime (n+1) := by
      change Nat.count Nat.Prime (n+1) - 1 + 1 = _
      omega
    have atLeft : Nat.nth Nat.Prime (k n) < n+1 :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mp
        (show k n < Nat.count Nat.Prime (n+1) by omega)
    have atRight := Nat.le_nth_count Nat.infinite_setOfPred_prime (n+1)
    rw [← idx] at atRight
    change n+1 ≤ Nat.nth Nat.Prime (k n+1) at atRight
    constructor
    · change 1 + ∑ i ∈ range (k n), (h i : ℝ)^2 ≤ _
      rw [← endpt]
      exact sum_le_sum_of_subset_of_nonneg (fun m hm => by
        simp only [mem_Ico, mem_Icc] at hm ⊢
        omega) (fun _ _ _ => by positivity)
    · have bound : S n ≤ ∑ m ∈ Ico 1 (Nat.nth Nat.Prime (k n+1)), (a m : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (Icc_subset_Ico_right (by omega)) (fun _ _ _ => by positivity)
      rw [endpt, sum_range_succ] at bound
      simpa only [total, add_assoc] using bound
  have control : (fun n => S n - short n) =O[atTop]
      (fun n => 1 + (h (k n) : ℝ)^2 + long n) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop 2] with n hn
    have bounds := sandwich n hn
    have add := split n
    have nonneg : 0 ≤ long n := by
      apply sum_nonneg
      intro i hi
      split <;> positivity
    have diff : 0 ≤ S n - short n := by linarith [bounds.1]
    have pos : 0 ≤ 1 + (h (k n) : ℝ)^2 + long n := by positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg diff, abs_of_nonneg pos, one_mul]
    linarith [bounds.2]
  have e : (fun n => S n - short n) =o[atTop] (fun n : ℕ => (n : ℝ) * Real.log n) :=
    control.trans_isLittleO hTail
  have err : (fun n => S n - short n) =o[atTop] (fun n : ℕ => C * n * Real.log n) := by
    simpa only [mul_assoc] using e.const_mul_right hC.ne'
  have asym : short ~[atTop] (fun n : ℕ => C * n * Real.log n) := hShort
  refine ⟨C, hC, ?_⟩
  have eq : short + (fun n => S n - short n) = S := by funext n; simp
  simpa only [eq] using asym.add_isLittleO err

end OMA.R_oeis_a051699_R1
