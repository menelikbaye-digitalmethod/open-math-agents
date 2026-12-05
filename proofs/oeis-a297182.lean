import OMAStatements.S_oeis_a297182
import Mathlib

/-!
# Proof of OMA.S_oeis_a297182.main

In the Cayley graph of Z on the powers of b = 13 the distance from 0 is the digit potential
pot(x) = min(r + pot(q), b - r + pot(q + 1)) for x = b q + r: walks built from multiplication by b
and unit steps give the upper bound, and pot is 1-Lipschitz along every edge (induction on the
exponent), giving the lower bound. The least positive point at distance n is A(n), with
A(n+2) = A(n+1) + b^(n / c), c = (b - 1) / 2: pot(A n) = n and pot(x) < n below A(n). The
recurrence and the generating function follow. The final step accepts either published
formalization of the graph (absolute difference, or SimpleGraph.fromRel).
-/

namespace OMA.P_oeis_a297182

open PowerSeries

/-- The digit potential: the least number of signed powers of 13 summing to `x`. -/
def pot (x : ℤ) : ℤ :=
  if h : x = 0 ∨ x = 1 ∨ x = -1 then |x|
  else min (x % 13 + pot (x / 13)) (13 - x % 13 + pot (x / 13 + 1))
termination_by x.natAbs
decreasing_by all_goals omega

theorem G_zero : pot 0 = 0 := by rw [pot]; simp
theorem G_one : pot 1 = 1 := by rw [pot]; simp
theorem G_neg_one : pot (-1) = 1 := by rw [pot]; simp

theorem G_eq (x : ℤ) : pot x = min (x % 13 + pot (x / 13)) (13 - x % 13 + pot (x / 13 + 1)) := by
  by_cases h : x = 0 ∨ x = 1 ∨ x = -1
  · rcases h with rfl | rfl | rfl
    · norm_num [G_zero, G_one]
    · norm_num [G_zero, G_one]
    · norm_num [G_zero, G_neg_one]
  · rw [pot, dif_neg h]

theorem G_le1 (x : ℤ) : pot x ≤ x % 13 + pot (x / 13) := by rw [G_eq x]; exact min_le_left _ _
theorem G_le2 (x : ℤ) : pot x ≤ 13 - x % 13 + pot (x / 13 + 1) := by rw [G_eq x]; exact min_le_right _ _
theorem G_cases (x : ℤ) : pot x = x % 13 + pot (x / 13) ∨ pot x = 13 - x % 13 + pot (x / 13 + 1) := by
  rw [G_eq x]; exact min_choice _ _

theorem lip1 : ∀ x : ℤ, pot (x + 1) ≤ pot x + 1 ∧ pot (x - 1) ≤ pot x + 1 := by
  intro x
  induction h : x.natAbs using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    subst h
    have hc := G_cases x
    constructor
    · rcases (show x % 13 ≤ 11 ∨ x % 13 = 12 by omega) with hr | hr
      · have e1 : (x + 1) % 13 = x % 13 + 1 := by omega
        have e2 : (x + 1) / 13 = x / 13 := by omega
        have a1 := G_le1 (x + 1)
        have a2 := G_le2 (x + 1)
        rw [e1, e2] at a1 a2
        omega
      · have e1 : (x + 1) % 13 = 0 := by omega
        have e2 : (x + 1) / 13 = x / 13 + 1 := by omega
        have a1 := G_le1 (x + 1)
        rw [e1, e2] at a1
        rcases (show x / 13 = -1 ∨ x / 13 ≠ -1 by omega) with hq | hq
        · have hx : x = -1 := by omega
          subst hx; rw [show (-1 : ℤ) + 1 = 0 by norm_num, G_zero, G_neg_one]; norm_num
        · have := (ih (x / 13).natAbs (by omega) (x / 13) rfl).1
          rw [hr] at hc
          omega
    · rcases (show 1 ≤ x % 13 ∨ x % 13 = 0 by omega) with hr | hr
      · have e1 : (x - 1) % 13 = x % 13 - 1 := by omega
        have e2 : (x - 1) / 13 = x / 13 := by omega
        have a1 := G_le1 (x - 1)
        have a2 := G_le2 (x - 1)
        rw [e1, e2] at a1 a2
        omega
      · rcases (show x = 0 ∨ x ≠ 0 by omega) with hx | hx
        · subst hx; rw [show (0 : ℤ) - 1 = -1 by norm_num, G_zero, G_neg_one]; norm_num
        · have e1 : (x - 1) % 13 = 12 := by omega
          have e2 : (x - 1) / 13 + 1 = x / 13 := by omega
          have a2 := G_le2 (x - 1)
          rw [e1, e2] at a2
          have := (ih (x / 13 + 1).natAbs (by omega) (x / 13 + 1) rfl).2
          rw [show x / 13 + 1 - 1 = x / 13 by ring] at this
          rw [hr] at hc
          omega

theorem lip (k : ℕ) : ∀ x : ℤ, pot (x + 13 ^ k) ≤ pot x + 1 ∧ pot (x - 13 ^ k) ≤ pot x + 1 := by
  induction k with
  | zero => simpa using lip1
  | succ k ih =>
    intro x
    have hc := G_cases x
    set P : ℤ := 13 ^ k with hP
    have hP' : (13 : ℤ) ^ (k + 1) = 13 * P := by rw [pow_succ, hP]; ring
    rw [hP']
    have i1 := ih (x / 13)
    have i2 := ih (x / 13 + 1)
    constructor
    · have e1 : (x + 13 * P) % 13 = x % 13 := by omega
      have e2 : (x + 13 * P) / 13 = x / 13 + P := by omega
      have a1 := G_le1 (x + 13 * P)
      have a2 := G_le2 (x + 13 * P)
      rw [e1, e2] at a1 a2
      rw [show x / 13 + P + 1 = x / 13 + 1 + P by ring] at a2
      omega
    · have e1 : (x - 13 * P) % 13 = x % 13 := by omega
      have e2 : (x - 13 * P) / 13 = x / 13 - P := by omega
      have a1 := G_le1 (x - 13 * P)
      have a2 := G_le2 (x - 13 * P)
      rw [e1, e2] at a1 a2
      rw [show x / 13 - P + 1 = x / 13 + 1 - P by ring] at a2
      omega

section graph

variable (H : SimpleGraph ℤ) (hH : ∀ x y : ℤ, H.Adj x y ↔ ∃ k : ℕ, |x - y| = (13 : ℤ) ^ k)
include hH

theorem G_adj {x y : ℤ} (h : H.Adj x y) : pot y ≤ pot x + 1 := by
  obtain ⟨k, hk⟩ := (hH x y).mp h
  rcases abs_eq (by positivity : (0 : ℤ) ≤ 13 ^ k) |>.mp hk with h1 | h1
  · rw [show y = x - 13 ^ k by linarith]; exact (lip k x).2
  · rw [show y = x + 13 ^ k by linarith]; exact (lip k x).1

theorem G_walk {u v : ℤ} (p : H.Walk u v) : pot v ≤ pot u + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := G_adj H hH h
    simp only [SimpleGraph.Walk.length_cons]
    push_cast
    linarith

theorem adj_succ (y : ℤ) : H.Adj y (y + 1) := (hH _ _).mpr ⟨0, by simp⟩

theorem walk_up (y : ℤ) (p : H.Walk 0 y) (r : ℕ) :
    ∃ q : H.Walk 0 (y + r), q.length = p.length + r := by
  induction r with
  | zero => exact ⟨p.copy rfl (by simp), by simp⟩
  | succ r ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(q.concat (adj_succ H hH (y + r))).copy rfl (by push_cast; ring), ?_⟩
    simp [hq]; ring

theorem walk_down (y : ℤ) (p : H.Walk 0 y) (r : ℕ) :
    ∃ q : H.Walk 0 (y - r), q.length = p.length + r := by
  induction r with
  | zero => exact ⟨p.copy rfl (by simp), by simp⟩
  | succ r ih =>
    obtain ⟨q, hq⟩ := ih
    have hadj : H.Adj (y - r) (y - r - 1) := (hH _ _).mpr ⟨0, by simp⟩
    refine ⟨(q.concat hadj).copy rfl (by push_cast; ring), ?_⟩
    simp [hq]; ring

/-- Multiplication by 13 is a graph homomorphism. -/
def mul7 : H →g H where
  toFun z := 13 * z
  map_rel' := by
    intro u v huv
    obtain ⟨k, hk⟩ := (hH u v).mp huv
    refine (hH _ _).mpr ⟨k + 1, ?_⟩
    rw [show 13 * u - 13 * v = 13 * (u - v) by ring, abs_mul, hk, pow_succ]
    norm_num; ring

theorem mul7_apply (z : ℤ) : mul7 H hH z = 13 * z := rfl

theorem walk_mul (q : ℤ) (p : H.Walk 0 q) :
    ∃ w : H.Walk 0 (13 * q), w.length = p.length :=
  ⟨(p.map (mul7 H hH)).copy (by rw [mul7_apply H hH]; ring) (mul7_apply H hH q), by simp⟩

theorem walk_exists : ∀ x : ℤ, ∃ p : H.Walk 0 x, (p.length : ℤ) ≤ pot x := by
  intro x
  induction h : x.natAbs using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    subst h
    by_cases hs : x = 0 ∨ x = 1 ∨ x = -1
    · rcases hs with rfl | rfl | rfl
      · exact ⟨SimpleGraph.Walk.nil, by simp [G_zero]⟩
      · exact ⟨SimpleGraph.Walk.cons (adj_succ H hH 0) SimpleGraph.Walk.nil |>.copy rfl (by norm_num),
          by simp [G_one]⟩
      · have hadj : H.Adj 0 (-1) := (hH _ _).mpr ⟨0, by simp⟩
        exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp [G_neg_one]⟩
    · rcases G_cases x with hc | hc
      · obtain ⟨p, hp⟩ := ih (x / 13).natAbs (by omega) (x / 13) rfl
        obtain ⟨w, hw⟩ := walk_mul H hH (x / 13) p
        obtain ⟨u, hu⟩ := walk_up H hH (13 * (x / 13)) w (x % 13).toNat
        refine ⟨u.copy rfl (by omega), ?_⟩
        simp only [SimpleGraph.Walk.length_copy, hu, hw]
        push_cast
        omega
      · obtain ⟨p, hp⟩ := ih (x / 13 + 1).natAbs (by omega) (x / 13 + 1) rfl
        obtain ⟨w, hw⟩ := walk_mul H hH (x / 13 + 1) p
        obtain ⟨u, hu⟩ := walk_down H hH (13 * (x / 13 + 1)) w (13 - x % 13).toNat
        refine ⟨u.copy rfl (by omega), ?_⟩
        simp only [SimpleGraph.Walk.length_copy, hu, hw]
        push_cast
        omega

theorem dist_eq (x : ℤ) : (H.dist 0 x : ℤ) = pot x := by
  obtain ⟨p, hp⟩ := walk_exists H hH x
  have hr : H.Reachable 0 x := ⟨p⟩
  apply le_antisymm
  · have := SimpleGraph.dist_le p
    omega
  · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
    have := G_walk H hH q
    rw [G_zero, hq] at this
    linarith

end graph

/-- The claimed values. -/
def A : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => A (n + 1) + 13 ^ (n / 6)

theorem A_small (n : ℕ) (h1 : 1 ≤ n) (h : n ≤ 7) : A n = n := by
  interval_cases n <;> rfl

theorem A_diff (n : ℕ) : (A (n + 2) : ℤ) = A (n + 1) + 13 ^ (n / 6) := by
  rw [A]; push_cast; ring

theorem A_succ (n : ℕ) (h : 1 ≤ n) : (A (n + 1) : ℤ) = A n + 13 ^ ((n - 1) / 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [A_diff m]; simp

theorem A_step (n : ℕ) (h : 8 ≤ n) : (A n : ℤ) = 13 * ((A (n - 6) : ℤ) - 1) + 7 := by
  induction n, h using Nat.le_induction with
  | base => norm_num [A]
  | succ n hn ih =>
    rw [A_succ n (by omega), show n + 1 - 6 = (n - 6) + 1 by omega, A_succ (n - 6) (by omega), ih,
      show (n - 1) / 6 = (n - 6 - 1) / 6 + 1 by omega, pow_succ]
    ring

theorem A_pos (n : ℕ) (h : 1 ≤ n) : 0 < A n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have := A_succ n hn
    have hp : (0 : ℤ) < 13 ^ ((n - 1) / 6) := by positivity
    omega

theorem G_nat_le (x : ℕ) : pot x ≤ x := by
  induction x with
  | zero => simp [G_zero]
  | succ x ih => have := (lip1 x).1; push_cast; linarith

theorem G_A (n : ℕ) (h : 1 ≤ n) : pot (A n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (show n ≤ 7 ∨ 8 ≤ n by omega) with hn | hn
    · rw [A_small n h hn]
      interval_cases n <;> (push_cast; rw [G_eq]; norm_num [G_zero, G_one])
    · have hs := A_step n hn
      have hi := ih (n - 6) (by omega) (by omega)
      have hp := A_pos (n - 6) (by omega)
      set q : ℤ := (A (n - 6) : ℤ) - 1 with hq
      have e1 : (A n : ℤ) % 13 = 7 := by omega
      have e2 : (A n : ℤ) / 13 = q := by omega
      have hc := G_eq (A n)
      rw [e1, e2, show q + 1 = (A (n - 6) : ℤ) by omega, hi] at hc
      have hl := (lip1 q).1
      rw [show q + 1 = (A (n - 6) : ℤ) by omega, hi] at hl
      rw [hc]
      push_cast [Nat.cast_sub (show 6 ≤ n by omega)] at hl ⊢
      omega

theorem G_lt_A (n : ℕ) (h : 1 ≤ n) : ∀ x : ℤ, 0 ≤ x → x < A n → pot x ≤ n - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx0 hx
    rcases (show n ≤ 7 ∨ 8 ≤ n by omega) with hn | hn
    · rw [A_small n h hn] at hx
      lift x to ℕ using hx0
      have := G_nat_le x
      push_cast at hx ⊢
      omega
    · have hs := A_step n hn
      have i := ih (n - 6) (by omega) (by omega)
      rcases (show x % 13 ≤ 6 ∨ 7 ≤ x % 13 by omega) with hr | hr
      · have := i (x / 13) (by omega) (by omega)
        have := G_le1 x
        push_cast [Nat.cast_sub (show 6 ≤ n by omega)] at *
        omega
      · have := i (x / 13 + 1) (by omega) (by omega)
        have := G_le2 x
        push_cast [Nat.cast_sub (show 6 ≤ n by omega)] at *
        omega

theorem sInf_eq (H : SimpleGraph ℤ) (hH : ∀ x y : ℤ, H.Adj x y ↔ ∃ k : ℕ, |x - y| = (13 : ℤ) ^ k)
    (n : ℕ) (h : 1 ≤ n) : sInf {m : ℕ | 0 < m ∧ H.dist 0 (m : ℤ) = n} = A n := by
  have hmem : A n ∈ {m : ℕ | 0 < m ∧ H.dist 0 (m : ℤ) = n} := by
    refine ⟨A_pos n h, ?_⟩
    have := dist_eq H hH (A n)
    rw [G_A n h] at this
    exact_mod_cast this
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    rintro m ⟨hm0, hm⟩
    by_contra hlt
    push_neg at hlt
    have h1 := G_lt_A n h m (by positivity) (by exact_mod_cast hlt)
    have h2 := dist_eq H hH m
    rw [hm] at h2
    omega

theorem recur (a' : ℕ → ℕ) (ha : ∀ n, 1 ≤ n → a' n = A n) : ∀ n > 7,
    (a' n : ℤ) = (a' (n - 1) : ℤ) + 13 * (a' (n - 6) : ℤ) - 13 * (a' (n - 7) : ℤ) := by
  intro n hn
  rw [ha n (by omega), ha (n - 1) (by omega), ha (n - 6) (by omega), ha (n - 7) (by omega)]
  have h1 := A_succ (n - 1) (by omega)
  have h2 := A_succ (n - 7) (by omega)
  rw [show n - 1 + 1 = n by omega] at h1
  rw [show n - 7 + 1 = n - 6 by omega] at h2
  rw [h1, h2, show (n - 1 - 1) / 6 = (n - 7 - 1) / 6 + 1 by omega, pow_succ]
  ring

theorem gfZ (a' : ℕ → ℕ) (ha : ∀ n, 1 ≤ n → a' n = A n) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a' n : ℤ)) *
        ((1 - (X : PowerSeries ℤ)) * (1 - 13 * X ^ 6)) =
      X * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 - 12 * X ^ 6) := by
  set f : ℕ → ℤ := fun n => if n = 0 then (0 : ℤ) else (a' n : ℤ) with hfdef
  have hf : ∀ n, f n = (A n : ℤ) := by
    intro n; rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [hfdef, A]
    · simp [hfdef, Nat.pos_iff_ne_zero.mp h, ha n h]
  rw [show mk f * ((1 - (X : PowerSeries ℤ)) * (1 - 13 * X ^ 6)) =
      mk f - mk f * X ^ 1 - C (13 : ℤ) * (mk f * X ^ 6) + C (13 : ℤ) * (mk f * X ^ 7) by
      simp only [map_ofNat]; ring,
    show (X : PowerSeries ℤ) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 - 12 * X ^ 6) =
      X ^ 1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 - C (12 : ℤ) * X ^ 7 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow, coeff_C_mul, coeff_X_pow]
  simp only [coeff_mk, coeff_mul_X_pow', hf]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> norm_num [A]
  · have hr := recur a' ha n (by omega)
    rw [ha n (by omega), ha (n - 1) (by omega), ha (n - 6) (by omega),
      ha (n - 7) (by omega)] at hr
    have hr' : (A n : ℤ) = (A (n - 1) : ℤ) + 13 * (A (n - 6) : ℤ) - 13 * (A (n - 7) : ℤ) := by
      exact_mod_cast hr
    simp only [show 1 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega, if_true,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, if_false]
    linarith

theorem gfQ (a' : ℕ → ℕ) (ha : ∀ n, 1 ≤ n → a' n = A n) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a' n : ℚ)) *
        ((1 - (X : PowerSeries ℚ)) * (1 - 13 * X ^ 6)) =
      X * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 - 12 * X ^ 6) := by
  set f : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a' n : ℚ) with hfdef
  have hf : ∀ n, f n = (A n : ℚ) := by
    intro n; rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [hfdef, A]
    · simp [hfdef, Nat.pos_iff_ne_zero.mp h, ha n h]
  rw [show mk f * ((1 - (X : PowerSeries ℚ)) * (1 - 13 * X ^ 6)) =
      mk f - mk f * X ^ 1 - C (13 : ℚ) * (mk f * X ^ 6) + C (13 : ℚ) * (mk f * X ^ 7) by
      simp only [map_ofNat]; ring,
    show (X : PowerSeries ℚ) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 - 12 * X ^ 6) =
      X ^ 1 + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 - C (12 : ℚ) * X ^ 7 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow, coeff_C_mul, coeff_X_pow]
  simp only [coeff_mk, coeff_mul_X_pow', hf]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> norm_num [A]
  · have hr := recur a' ha n (by omega)
    rw [ha n (by omega), ha (n - 1) (by omega), ha (n - 6) (by omega),
      ha (n - 7) (by omega)] at hr
    have hr' : (A n : ℚ) = (A (n - 1) : ℚ) + 13 * (A (n - 6) : ℚ) - 13 * (A (n - 7) : ℚ) := by
      exact_mod_cast hr
    simp only [show 1 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega, if_true,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, if_false]
    linarith

theorem fromRel_iff (x y : ℤ) :
    (SimpleGraph.fromRel fun x y : ℤ => ∃ k : ℕ, y - x = (13 : ℤ) ^ k).Adj x y ↔
      ∃ k : ℕ, |x - y| = (13 : ℤ) ^ k := by
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨k, hk⟩ | ⟨k, hk⟩⟩
    · exact ⟨k, by rw [abs_sub_comm, hk, abs_of_pos (by positivity)]⟩
    · exact ⟨k, by rw [hk, abs_of_pos (by positivity)]⟩
  · rintro ⟨k, hk⟩
    have hpos : (0 : ℤ) < (13 : ℤ) ^ k := by positivity
    refine ⟨fun h => by subst h; simp at hk; linarith, ?_⟩
    rcases abs_eq hpos.le |>.mp hk with h1 | h1
    · right; exact ⟨k, h1⟩
    · left; exact ⟨k, by linarith⟩

end OMA.P_oeis_a297182

theorem OMA.solution : type_of% @OMA.S_oeis_a297182.main := by
  first
  | exact ⟨OMA.P_oeis_a297182.gfZ OMA.S_oeis_a297182.a
        (fun n h => OMA.P_oeis_a297182.sInf_eq OMA.S_oeis_a297182.cayleyGraph (fun _ _ => Iff.rfl) n h),
      OMA.P_oeis_a297182.recur OMA.S_oeis_a297182.a
        (fun n h => OMA.P_oeis_a297182.sInf_eq OMA.S_oeis_a297182.cayleyGraph (fun _ _ => Iff.rfl) n h)⟩
  | exact ⟨OMA.P_oeis_a297182.gfQ OMA.S_oeis_a297182.a
        (fun n h => OMA.P_oeis_a297182.sInf_eq OMA.S_oeis_a297182.G OMA.P_oeis_a297182.fromRel_iff n h),
      fun n hn => OMA.P_oeis_a297182.recur OMA.S_oeis_a297182.a
        (fun n h => OMA.P_oeis_a297182.sInf_eq OMA.S_oeis_a297182.G OMA.P_oeis_a297182.fromRel_iff n h) n (by omega)⟩
