import OMAStatements.S_oeis_a216938

/-!
Proof of Barker's g.f. and recurrence for A216938.

The 12 inequalities of `good` say exactly: x0 ≤ x1, x2 ≤ x3 ≤ x4, x5 ≤ x6. So, for fixed
x0 = p, x3 = q, x6 = r, the arrays are the points of a box (`box`), and
a(n) = Sum_{p, q, r} (q + 1 - p)^2 (r + 1 - q)^2 = Sum_{q = 0..n} S(q) S(n - q) with
S(m) = 1^2 + ... + (m + 1)^2 (`a_conv`). Hence Sum_{n >= 0} a(n) x^n is the square of the series
of S, which is (1 + x) / (1 - x)^4 (`s_mul`), and both conjectures follow.
-/

namespace OMA.S_oeis_a216938

open PowerSeries

/-- S(m) = 1^2 + 2^2 + ... + (m + 1)^2. -/
def S (m : ℕ) : ℕ := ∑ t ∈ Finset.range (m + 1), (t + 1) ^ 2

/-- The value sets, cell by cell, of the arrays with x0 = p, x3 = q, x6 = r. -/
def box {n : ℕ} (p q r : Fin (n + 1)) : Fin 7 → Finset (Fin (n + 1)) := fun i =>
  if i = 0 then {p} else if i = 3 then {q} else if i = 6 then {r}
  else if i = 1 ∨ i = 2 then Finset.Icc p q else Finset.Icc q r

lemma mem_box {n : ℕ} (p q r : Fin (n + 1)) (x : Fin 7 → Fin (n + 1)) :
    x ∈ Fintype.piFinset (box p q r) ↔
      x 0 = p ∧ x 3 = q ∧ x 6 = r ∧ (p ≤ x 1 ∧ x 1 ≤ q) ∧ (p ≤ x 2 ∧ x 2 ≤ q) ∧
        (q ≤ x 4 ∧ x 4 ≤ r) ∧ (q ≤ x 5 ∧ x 5 ≤ r) := by
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    simp [box] at h0 h1 h2 h3 h4 h5 h6
    exact ⟨h0, h3, h6, h1, h2, h4, h5⟩
  · rintro ⟨h0, h3, h6, h1, h2, h4, h5⟩ i
    fin_cases i <;> simp [box] <;> assumption

/-- The good arrays with x0 = p, x3 = q, x6 = r are the points of the box. -/
lemma good_fiber {n : ℕ} (p q r : Fin (n + 1)) (x : Fin 7 → Fin (n + 1)) :
    (good (fun i => (x i : ℕ)) ∧ (x 0, x 3, x 6) = (p, q, r)) ↔
      x ∈ Fintype.piFinset (box p q r) := by
  rw [mem_box]
  simp only [good, Prod.mk.injEq, Fin.ext_iff, Fin.le_def]
  constructor
  · rintro ⟨⟨⟨e1, e2, e3, e4⟩, ⟨s1, s2, s3, s4⟩, ⟨t1, t2, t3, t4⟩⟩, a0, a3, a6⟩
    refine ⟨a0, a3, a6, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega
  · rintro ⟨a0, a3, a6, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨f1, f2⟩⟩
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩, a0, a3, a6⟩ <;> omega

lemma card_box {n : ℕ} (p q r : Fin (n + 1)) :
    (Fintype.piFinset (box p q r)).card = ((q : ℕ) + 1 - p) ^ 2 * ((r : ℕ) + 1 - q) ^ 2 := by
  rw [Fintype.card_piFinset, Fin.prod_univ_seven]
  simp [box, Fin.card_Icc]
  ring

/-- The count, split by the values of x0, x3, x6. -/
lemma a_sum (n : ℕ) : a n = ∑ p : Fin (n + 1), ∑ q : Fin (n + 1), ∑ r : Fin (n + 1),
    ((q : ℕ) + 1 - p) ^ 2 * ((r : ℕ) + 1 - q) ^ 2 := by
  unfold a
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : Fin 7 → Fin (n + 1) => (x 0, x 3, x 6)) (t := Finset.univ)
    (by intro x _; simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← card_box]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact good_fiber p q r x

lemma sumU (N q : ℕ) (hq : q < N) : ∑ p ∈ Finset.range N, (q + 1 - p) ^ 2 = S q := by
  obtain ⟨m, rfl⟩ : ∃ m, N = (q + 1) + m := ⟨N - (q + 1), by omega⟩
  rw [Finset.sum_range_add]
  have hz : ∑ x ∈ Finset.range m, (q + 1 - (q + 1 + x)) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have h0 : q + 1 - (q + 1 + x) = 0 := by omega
    simp [h0]
  rw [hz, add_zero, S]
  refine (Finset.sum_congr rfl ?_).trans
    (Finset.sum_range_reflect (fun t => (t + 1) ^ 2) (q + 1))
  intro p hp
  rw [Finset.mem_range] at hp
  show (q + 1 - p) ^ 2 = (q + 1 - 1 - p + 1) ^ 2
  congr 1
  omega

lemma sumV (N q : ℕ) (hq : q < N) : ∑ r ∈ Finset.range N, (r + 1 - q) ^ 2 = S (N - 1 - q) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = q + (m + 1) := ⟨N - 1 - q, by omega⟩
  rw [Finset.sum_range_add]
  have hz : ∑ x ∈ Finset.range q, (x + 1 - q) ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    have h0 : x + 1 - q = 0 := by omega
    simp [h0]
  rw [hz, zero_add, show q + (m + 1) - 1 - q = m by omega, S]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  omega

/-- a(n) is the convolution of S with itself. -/
lemma a_conv (n : ℕ) : a n = ∑ q ∈ Finset.range (n + 1), S q * S (n - q) := by
  rw [a_sum]
  have e : ∀ N : ℕ, ∑ p : Fin N, ∑ q : Fin N, ∑ r : Fin N,
      ((q : ℕ) + 1 - p) ^ 2 * ((r : ℕ) + 1 - q) ^ 2 =
      ∑ p ∈ Finset.range N, ∑ q ∈ Finset.range N, ∑ r ∈ Finset.range N,
        (q + 1 - p) ^ 2 * (r + 1 - q) ^ 2 := by
    intro N
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_range]
  rw [e, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [Finset.mem_range] at hq
  have hr : ∀ p, ∑ r ∈ Finset.range (n + 1), (q + 1 - p) ^ 2 * (r + 1 - q) ^ 2 =
      (q + 1 - p) ^ 2 * S (n - q) := by
    intro p
    rw [← Finset.mul_sum, sumV (n + 1) q hq, Nat.add_sub_cancel]
  simp only [hr]
  rw [← Finset.sum_mul, sumU (n + 1) q hq]

lemma S_succ (m : ℕ) : S (m + 1) = S m + (m + 2) ^ 2 := by
  rw [S, Finset.sum_range_succ]
  rfl

lemma S_vals : S 0 = 1 ∧ S 1 = 5 ∧ S 2 = 14 ∧ S 3 = 30 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [S, Finset.sum_range_succ]

/-- Sum_m S(m) x^m = (1 + x) / (1 - x)^4. -/
lemma s_mul : PowerSeries.mk (fun m => (S m : ℤ)) * (1 - X) ^ 4 = 1 + X := by
  set s : ℤ⟦X⟧ := PowerSeries.mk (fun m => (S m : ℤ)) with hs
  have e1 : s * (1 - X) ^ 4 =
      s - C 4 * (s * X ^ 1) + C 6 * (s * X ^ 2) - C 4 * (s * X ^ 3) + s * X ^ 4 := by
    simp only [map_ofNat]; ring
  have e2 : (1 + X : ℤ⟦X⟧) = 1 + X ^ 1 := by ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k s = (S k : ℤ) := fun k => by rw [hs, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_mul_X_pow', coeff_one, hc]
  obtain ⟨v0, v1, v2, v3⟩ := S_vals
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n <;> simp_all
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 4 := ⟨n - 4, by omega⟩
    simp only [show q + 4 - 1 = q + 3 by omega, show q + 4 - 2 = q + 2 by omega,
      show q + 4 - 3 = q + 1 by omega, show q + 4 - 4 = q by omega,
      show 1 ≤ q + 4 by omega, show 2 ≤ q + 4 by omega, show 3 ≤ q + 4 by omega,
      show 4 ≤ q + 4 by omega, show ¬ q + 4 = 0 by omega, show ¬ q + 4 = 1 by omega,
      if_true, if_false]
    have d3 : (S (q + 4) : ℤ) = S (q + 3) + ((q : ℤ) + 5) ^ 2 := by
      rw [show q + 4 = (q + 3) + 1 from rfl, S_succ]; push_cast; ring
    have d2 : (S (q + 3) : ℤ) = S (q + 2) + ((q : ℤ) + 4) ^ 2 := by
      rw [show q + 3 = (q + 2) + 1 from rfl, S_succ]; push_cast; ring
    have d1 : (S (q + 2) : ℤ) = S (q + 1) + ((q : ℤ) + 3) ^ 2 := by
      rw [show q + 2 = (q + 1) + 1 from rfl, S_succ]; push_cast; ring
    have d0 : (S (q + 1) : ℤ) = S q + ((q : ℤ) + 2) ^ 2 := by
      rw [S_succ]; push_cast; ring
    linear_combination d3 - 3 * d2 + 3 * d1 - d0

/-- The series of a (from n = 0) is the square of the series of S. -/
lemma mk_a : PowerSeries.mk (fun n => (a n : ℤ)) =
    PowerSeries.mk (fun m => (S m : ℤ)) * PowerSeries.mk (fun m => (S m : ℤ)) := by
  ext n
  simp only [coeff_mul, coeff_mk]
  rw [a_conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rfl

/-- Sum_{n >= 0} a(n) x^n = (1 + x)^2 / (1 - x)^8. -/
lemma gfull : PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) ^ 8 = (1 + X) ^ 2 := by
  rw [mk_a]
  have h := s_mul
  calc PowerSeries.mk (fun m => (S m : ℤ)) * PowerSeries.mk (fun m => (S m : ℤ)) * (1 - X) ^ 8
      = (PowerSeries.mk (fun m => (S m : ℤ)) * (1 - X) ^ 4) ^ 2 := by ring
    _ = (1 + X) ^ 2 := by rw [h]

lemma a_zero : a 0 = 1 := by
  rw [a_conv]
  decide +kernel

/-- Barker's g.f., as A(x) (1 - x)^8 = N(x) in Z[[x]]. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 8 =
    X * (5 - 6 * X + 4 * X ^ 2 - X ^ 3) * (2 - 3 * X + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4) := by
  have hA : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) =
      PowerSeries.mk (fun n => (a n : ℤ)) - 1 := by
    ext n
    rw [map_sub, coeff_mk, coeff_mk, coeff_one]
    by_cases h : n = 0
    · subst h
      simp [a_zero]
    · simp [h]
  rw [hA, sub_mul, gfull]
  ring

/-- Barker's recurrence, for n > 8. -/
theorem recurrence (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5)
      - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 9 := ⟨n - 9, by omega⟩
  simp only [show q + 9 - 1 = q + 8 by omega, show q + 9 - 2 = q + 7 by omega,
    show q + 9 - 3 = q + 6 by omega, show q + 9 - 4 = q + 5 by omega,
    show q + 9 - 5 = q + 4 by omega, show q + 9 - 6 = q + 3 by omega,
    show q + 9 - 7 = q + 2 by omega, show q + 9 - 8 = q + 1 by omega]
  have hG := gfull
  set G : ℤ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℤ)) with hGdef
  have e1 : G * (1 - X) ^ 8 =
      G - C 8 * (G * X ^ 1) + C 28 * (G * X ^ 2) - C 56 * (G * X ^ 3) + C 70 * (G * X ^ 4)
        - C 56 * (G * X ^ 5) + C 28 * (G * X ^ 6) - C 8 * (G * X ^ 7) + G * X ^ 8 := by
    simp only [map_ofNat]; ring
  have e2 : ((1 + X) ^ 2 : ℤ⟦X⟧) = 1 + X ^ 1 + X ^ 1 + X ^ 2 := by
    ring
  rw [e1, e2] at hG
  have h := congrArg (coeff (q + 9)) hG
  have hc : ∀ k, coeff k G = (a k : ℤ) := fun k => by rw [hGdef, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_mul_X_pow', coeff_one, hc] at h
  simp only [show q + 9 - 1 = q + 8 by omega, show q + 9 - 2 = q + 7 by omega,
    show q + 9 - 3 = q + 6 by omega, show q + 9 - 4 = q + 5 by omega,
    show q + 9 - 5 = q + 4 by omega, show q + 9 - 6 = q + 3 by omega,
    show q + 9 - 7 = q + 2 by omega, show q + 9 - 8 = q + 1 by omega,
    show 1 ≤ q + 9 by omega, show 2 ≤ q + 9 by omega, show 3 ≤ q + 9 by omega,
    show 4 ≤ q + 9 by omega, show 5 ≤ q + 9 by omega, show 6 ≤ q + 9 by omega,
    show 7 ≤ q + 9 by omega, show 8 ≤ q + 9 by omega, show ¬ q + 9 = 0 by omega,
    show ¬ q + 9 = 1 by omega, show ¬ q + 9 = 2 by omega, if_true, if_false] at h
  linarith

/-- Both of Barker's conjectures. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * (1 - X) ^ 8 =
      X * (5 - 6 * X + 4 * X ^ 2 - X ^ 3) * (2 - 3 * X + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4) ∧
    (∀ n : ℕ, 8 < n →
      (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5)
        - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8)) :=
  ⟨gf, recurrence⟩

end OMA.S_oeis_a216938

theorem OMA.solution : type_of% @OMA.S_oeis_a216938.main :=
  OMA.S_oeis_a216938.conjecture
