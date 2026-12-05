import OMAStatements.S_mo_361699
import Mathlib

/-!
# Signed square roots and second-order recurrences

* Part 1. With `D n = x (n+2) - (r^2 + 2 s) x (n+1) + s^2 x n` the third-order recurrence gives
  `D (n+1) = -s D n`, and `defect (n+1) = s^2 defect n` is a ring identity.
* Part 2. If `y` satisfies the second-order recurrence then `y^2` satisfies the third-order one
  (`sq_third`), and `(x 2 - r^2 x 1 - s^2 x 0)^2 = 4 r^2 s^2 x 0 x 1` for `x = y^2`. Conversely,
  if the defect vanishes, then `x 2 - r^2 x 1 - s^2 x 0 = ± 2 r s √(x 0) √(x 1)`; start `y` at
  `√(x 0)` and `± √(x 1)` with that sign. Then `y^2` and `x` satisfy the same third-order
  recurrence with the same first three values, so they agree.
* Part 3. If `y^2 = 1, 4, 16, 1, 4, 16, ...` then the third-order recurrence for `y^2` at
  `n = 0, 1, 2` is a nonsingular linear system that forces `r^2 + s = 0` and `s^3 = -1`. The
  relation `(16 - 4 r^2 - s^2)^2 = 16 r^2 s^2` then gives `16 s^2 - 127 s - 248 = 0`, which has
  no common root with `s^3 + 1`.
-/

namespace OMA.B361699

open OMA.S_mo_361699

theorem third_shift {K : Type} [CommRing K] (r s : K) (x : ℕ → K) (hx : third r s x) :
    ∀ n, x (n + 2) = (r ^ 2 + 2 * s) * x (n + 1) - s ^ 2 * x n +
      (-s) ^ n * (x 2 - (r ^ 2 + 2 * s) * x 1 + s ^ 2 * x 0) := by
  intro n
  induction n with
  | zero =>
    show x 2 = (r ^ 2 + 2 * s) * x 1 - s ^ 2 * x 0 +
      (-s) ^ 0 * (x 2 - (r ^ 2 + 2 * s) * x 1 + s ^ 2 * x 0)
    ring
  | succ n ih =>
    have h3 : x (n + 3) = (r ^ 2 + s) * x (n + 2) + s * (r ^ 2 + s) * x (n + 1) - s ^ 3 * x n :=
      hx n
    show x (n + 3) = (r ^ 2 + 2 * s) * x (n + 2) - s ^ 2 * x (n + 1) +
      (-s) ^ (n + 1) * (x 2 - (r ^ 2 + 2 * s) * x 1 + s ^ 2 * x 0)
    linear_combination h3 + (-s) * ih

theorem defect_step {K : Type} [CommRing K] (r s : K) (x : ℕ → K) (hx : third r s x) (n : ℕ) :
    defect r s x (n + 1) = s ^ 2 * defect r s x n := by
  have h3 : x (n + 3) = (r ^ 2 + s) * x (n + 2) + s * (r ^ 2 + s) * x (n + 1) - s ^ 3 * x n :=
    hx n
  show (x (n + 3) - r ^ 2 * x (n + 2) - s ^ 2 * x (n + 1)) ^ 2 -
      4 * r ^ 2 * s ^ 2 * x (n + 1) * x (n + 2) =
    s ^ 2 * ((x (n + 2) - r ^ 2 * x (n + 1) - s ^ 2 * x n) ^ 2 -
      4 * r ^ 2 * s ^ 2 * x n * x (n + 1))
  rw [h3]
  ring

theorem defect_pow {K : Type} [CommRing K] (r s : K) (x : ℕ → K) (hx : third r s x) :
    ∀ n, defect r s x n = (s ^ 2) ^ n * defect r s x 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [defect_step r s x hx, ih]
    ring

/-- The squares of a second-order recurrent sequence satisfy the third-order recurrence. -/
theorem sq_third {K : Type} [CommRing K] (r s : K) (y : ℕ → K) (hy : second r s y) (n : ℕ) :
    y (n + 3) ^ 2 = (r ^ 2 + s) * y (n + 2) ^ 2 + s * (r ^ 2 + s) * y (n + 1) ^ 2 -
      s ^ 3 * y n ^ 2 := by
  have h1 : y (n + 2) = r * y (n + 1) + s * y n := hy n
  have h2 : y (n + 3) = r * y (n + 2) + s * y (n + 1) := hy (n + 1)
  rw [h2, h1]
  ring

theorem third_unique {K : Type} [CommRing K] (r s : K) (x z : ℕ → K) (hx : third r s x)
    (hz : ∀ n, z (n + 3) = (r ^ 2 + s) * z (n + 2) + s * (r ^ 2 + s) * z (n + 1) - s ^ 3 * z n)
    (h0 : z 0 = x 0) (h1 : z 1 = x 1) (h2 : z 2 = x 2) : ∀ n, z n = x n := by
  have key : ∀ n, z n = x n ∧ z (n + 1) = x (n + 1) ∧ z (n + 2) = x (n + 2) := by
    intro n
    induction n with
    | zero => exact ⟨h0, h1, h2⟩
    | succ n ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have h3 : x (n + 3) = (r ^ 2 + s) * x (n + 2) + s * (r ^ 2 + s) * x (n + 1) - s ^ 3 * x n :=
        hx n
      show z (n + 3) = x (n + 3)
      rw [hz n, h3, ih.1, ih.2.1, ih.2.2]
  exact fun n => (key n).1

/-- The sequence with the second-order recurrence and prescribed first two values. -/
def seq {K : Type} [CommRing K] (r s a b : K) : ℕ → K
  | 0 => a
  | 1 => b
  | (n + 2) => r * seq r s a b (n + 1) + s * seq r s a b n

theorem seq_second {K : Type} [CommRing K] (r s a b : K) : second r s (seq r s a b) := by
  intro n
  rw [seq]

theorem seq_zero {K : Type} [CommRing K] (r s a b : K) : seq r s a b 0 = a := by
  rw [seq]

theorem seq_one {K : Type} [CommRing K] (r s a b : K) : seq r s a b 1 = b := by
  rw [seq]

theorem seq_two {K : Type} [CommRing K] (r s a b : K) : seq r s a b 2 = r * b + s * a := by
  have h : seq r s a b 2 = r * seq r s a b 1 + s * seq r s a b 0 := seq_second r s a b 0
  rw [h, seq_one, seq_zero]

/-- Existence of the square root sequence from a vanishing defect. -/
theorem exists_root (r s : ℝ) (x : ℕ → ℝ) (hx : third r s x) (u v : ℝ) (hu : u ^ 2 = x 0)
    (hv : v ^ 2 = x 1) (h : x 2 - r ^ 2 * x 1 - s ^ 2 * x 0 = 2 * r * s * u * v) :
    ∃ y : ℕ → ℝ, second r s y ∧ ∀ n, (y n) ^ 2 = x n := by
  refine ⟨seq r s u v, seq_second r s u v, ?_⟩
  apply third_unique r s x (fun n => seq r s u v n ^ 2) hx
    (fun n => sq_third r s (seq r s u v) (seq_second r s u v) n)
  · show seq r s u v 0 ^ 2 = x 0
    rw [seq_zero, hu]
  · show seq r s u v 1 ^ 2 = x 1
    rw [seq_one, hv]
  · show seq r s u v 2 ^ 2 = x 2
    rw [seq_two]
    linear_combination r ^ 2 * hv + s ^ 2 * hu - h

theorem part2 (r s : ℝ) (x : ℕ → ℝ) (hx : third r s x) (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) :
    (∃ y : ℕ → ℝ, second r s y ∧ ∀ n, (y n) ^ 2 = x n) ↔ defect r s x 0 = 0 := by
  constructor
  · rintro ⟨y, hy, hsq⟩
    have h2 : y 2 = r * y 1 + s * y 0 := hy 0
    show (x 2 - r ^ 2 * x 1 - s ^ 2 * x 0) ^ 2 - 4 * r ^ 2 * s ^ 2 * x 0 * x 1 = 0
    rw [← hsq 0, ← hsq 1, ← hsq 2, h2]
    ring
  · intro hd
    have hd' : (x 2 - r ^ 2 * x 1 - s ^ 2 * x 0) ^ 2 - 4 * r ^ 2 * s ^ 2 * x 0 * x 1 = 0 := hd
    have hu : Real.sqrt (x 0) ^ 2 = x 0 := Real.sq_sqrt h0
    have hv : Real.sqrt (x 1) ^ 2 = x 1 := Real.sq_sqrt h1
    have hw : (x 2 - r ^ 2 * x 1 - s ^ 2 * x 0) ^ 2 =
        (2 * r * s * Real.sqrt (x 0) * Real.sqrt (x 1)) ^ 2 := by
      linear_combination hd' - 4 * r ^ 2 * s ^ 2 * Real.sqrt (x 1) ^ 2 * hu -
        4 * r ^ 2 * s ^ 2 * x 0 * hv
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with h | h
    · exact exists_root r s x hx (Real.sqrt (x 0)) (Real.sqrt (x 1)) hu hv h
    · refine exists_root r s x hx (Real.sqrt (x 0)) (-Real.sqrt (x 1)) hu ?_ ?_
      · rw [neg_sq, hv]
      · rw [h]
        ring

theorem part3 : ¬∃ (r s : ℂ) (y : ℕ → ℂ), second r s y ∧
    ∀ n, (y n) ^ 2 = (periodicRoot n : ℂ) ^ 2 := by
  rintro ⟨r, s, y, hy, hsq⟩
  have x0 : y 0 ^ 2 = 1 := by
    rw [hsq 0, show periodicRoot 0 = 1 by decide]
    norm_num
  have x1 : y 1 ^ 2 = 4 := by
    rw [hsq 1, show periodicRoot 1 = 2 by decide]
    norm_num
  have x2 : y 2 ^ 2 = 16 := by
    rw [hsq 2, show periodicRoot 2 = 4 by decide]
    norm_num
  have x3 : y 3 ^ 2 = 1 := by
    rw [hsq 3, show periodicRoot 3 = 1 by decide]
    norm_num
  have x4 : y 4 ^ 2 = 4 := by
    rw [hsq 4, show periodicRoot 4 = 2 by decide]
    norm_num
  have x5 : y 5 ^ 2 = 16 := by
    rw [hsq 5, show periodicRoot 5 = 4 by decide]
    norm_num
  have T0 : y 3 ^ 2 = (r ^ 2 + s) * y 2 ^ 2 + s * (r ^ 2 + s) * y 1 ^ 2 - s ^ 3 * y 0 ^ 2 :=
    sq_third r s y hy 0
  have T1 : y 4 ^ 2 = (r ^ 2 + s) * y 3 ^ 2 + s * (r ^ 2 + s) * y 2 ^ 2 - s ^ 3 * y 1 ^ 2 :=
    sq_third r s y hy 1
  have T2 : y 5 ^ 2 = (r ^ 2 + s) * y 4 ^ 2 + s * (r ^ 2 + s) * y 3 ^ 2 - s ^ 3 * y 2 ^ 2 :=
    sq_third r s y hy 2
  rw [x3, x2, x1, x0] at T0
  rw [x4, x3, x2, x1] at T1
  rw [x5, x4, x3, x2] at T2
  have hp : r ^ 2 + s = 0 := by
    linear_combination (-4 / 63 : ℂ) * T0 + (1 / 63 : ℂ) * T1
  have ht : s ^ 3 = -1 := by
    linear_combination (-1 / 63 : ℂ) * T0 + (4 / 63 : ℂ) * T2
  have h2 : y 2 = r * y 1 + s * y 0 := hy 0
  have D : (y 2 ^ 2 - r ^ 2 * y 1 ^ 2 - s ^ 2 * y 0 ^ 2) ^ 2 =
      4 * r ^ 2 * s ^ 2 * y 0 ^ 2 * y 1 ^ 2 := by
    rw [h2]
    ring
  rw [x2, x1, x0] at D
  have e1 : 16 * s ^ 2 - 127 * s - 248 = 0 := by
    linear_combination (s + 8) * ht - D +
      (-8 * (16 + 4 * s - s ^ 2) + 16 * (r ^ 2 + s) - 16 * s ^ 2) * hp
  have hfalse : (1 : ℂ) = 0 := by
    linear_combination (-1567 / 5985 + 5104 / 185535 * s) * ht +
      (-944 / 185535 + 8 / 2945 * s - 319 / 185535 * s ^ 2) * e1
  exact one_ne_zero hfalse

end OMA.B361699

open OMA.S_mo_361699 OMA.B361699 in
theorem OMA.solution : type_of% @OMA.S_mo_361699.main := by
  refine ⟨?_, ?_, ?_, part3⟩
  · intro r s x hx n
    exact ⟨third_shift r s x hx n, defect_pow r s x hx n⟩
  · intro r s x hx h0 h1
    exact part2 r s x hx h0 h1
  · intro n
    unfold periodicRoot
    rw [Nat.add_mod_right]
