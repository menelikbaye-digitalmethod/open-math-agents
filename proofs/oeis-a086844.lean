import OMAStatements.S_oeis_a086844
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
Credit: @NoahThatsWack

A periodic difference would put an entire arithmetic progression in the
sequence. Its first iterates would all have odd floor. Consecutive floors
along a progression differ by one of two consecutive integers. Only one is
even, so that difference would be constant, making the slope an integer.
-/

open OMA.S_oeis_a086844

private theorem odd_floor_progression {b x : ℝ} (hx : Irrational x)
    (ho : ∀ k : ℕ, Odd ⌊b + k*x⌋) : False := by
  let f (k : ℕ) : ℤ := ⌊b + k*x⌋
  have bounds (k : ℕ) : ⌊x⌋ ≤ f (k+1) - f k ∧ f (k+1) - f k ≤ ⌊x⌋ + 1 := by
    have eq : b + ((k+1 : ℕ) : ℝ)*x = (b + k*x) + x := by push_cast; ring
    dsimp [f]
    rw [eq]
    have hl := Int.le_floor_add (b+k*x) x
    have hu := Int.le_floor_add_floor (b+k*x) x
    omega
  let d := f 1 - f 0
  have step_eq (k : ℕ) : f (k+1) - f k = d := by
    obtain ⟨u, hu⟩ := ho (k+1)
    obtain ⟨v, hv⟩ := ho k
    obtain ⟨s, hs⟩ := ho 1
    obtain ⟨t, ht⟩ := ho 0
    change f (k+1) = _ at hu
    change f k = _ at hv
    change f 1 = _ at hs
    change f 0 = _ at ht
    dsimp [d]
    have := bounds k
    have hb0 : ⌊x⌋ ≤ f 1 - f 0 ∧ f 1 - f 0 ≤ ⌊x⌋ + 1 := bounds 0
    omega
  have linear (k : ℕ) : f k = f 0 + k*d := by
    induction k with
    | zero => simp
    | succ k ih => push_cast; nlinarith [step_eq k]
  have limits (k : ℕ) : (-1 : ℝ) < k*(x-d) ∧ k*(x-d) < 1 := by
    have hk := congrArg (fun j : ℤ => (j : ℝ)) (linear k)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hk
    have h0 : f 0 = ⌊b⌋ := by simp [f]
    rw [h0] at hk
    change (⌊b + k*x⌋ : ℝ) = _ at hk
    constructor <;> nlinarith [Int.floor_le (b+k*x), Int.lt_floor_add_one (b+k*x),
      Int.floor_le b, Int.lt_floor_add_one b]
  rcases lt_or_gt_of_ne (hx.ne_int d) with h | h
  · obtain ⟨k, hk⟩ := exists_lt_nsmul (sub_pos.mpr h) (1 : ℝ)
    rw [nsmul_eq_mul] at hk
    nlinarith [(limits k).1]
  · obtain ⟨k, hk⟩ := exists_lt_nsmul (sub_pos.mpr h) (1 : ℝ)
    rw [nsmul_eq_mul] at hk
    nlinarith [(limits k).2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a086844.main) := by
  intro h
  obtain ⟨p,N,hp,_,hper⟩ := h 2 (by decide)
  have shift (k : ℕ) : a 2 (N + k*p) = a 2 N + k*(4*p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.succ_mul]
      have he := hper (N + k*p) (by omega)
      push_cast at he
      omega
  let start := a 2 N + 4*p
  have hr : Irrational (r 2) := by
    have hs : Real.sqrt 12 = 2 * Real.sqrt 3 := by
      rw [show (12:ℝ) = 4*3 by norm_num, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    have eq : r 2 = 1 + Real.sqrt 3 := by norm_num [r, hs]; ring
    rw [eq]
    simpa using ((by decide : Nat.Prime 3).irrational_sqrt.natCast_add 1)
  apply odd_floor_progression (b := r 2 * start) (x := r 2 * (4*p : ℕ))
    (hr.mul_natCast (by positivity))
  intro k
  have ha : a 2 (N + (k+1)*p) = start + k*(4*p) := by
    rw [shift]; dsimp [start]; ring
  have hm : a 2 (N + (k+1)*p) ≠ 0 := by rw [ha]; dsimp [start]; positivity
  have hg : good 2 (a 2 (N + (k+1)*p)) := Nat.nth_mem_of_ne_zero hm
  have hh := hg.2 1
  simp only [Function.iterate_one, step, ha] at hh
  push_cast at hh ⊢
  convert hh using 2
  ring
