import OMAStatements.S_oeis_a236327
import Mathlib

namespace OMA.A236327Proof

open OMA.S_oeis_a236327 PowerSeries

/-! The curve repeats after 10 half circles, for any centers of period 5. -/

lemma start_period (c : ℕ → ℤ) (hc : ∀ k, c (k + 5) = c k) (s : ℤ) (k : ℕ) :
    start c s (k + 10) = start c s k := by
  induction k with
  | zero => simp [start, hc] <;> omega
  | succ k ih =>
    change 2 * c (k + 10) - start c s (k + 10) = 2 * c k - start c s k
    rw [ih, show k + 10 = k + 5 + 5 by omega, hc, hc]

lemma ctr_per (p : Fin 5 → ℤ) (k : ℕ) : ctr p (k + 5) = ctr p k := by
  unfold ctr
  exact congrArg p (Fin.ext (Nat.add_mod_right k 5))

lemma ctr_per10 (p : Fin 5 → ℤ) (k : ℕ) : ctr p (k + 10) = ctr p k := by
  have h := ctr_per p (k + 5)
  rw [show k + 5 + 5 = k + 10 by omega] at h
  rw [h, ctr_per]

lemma radius_per (k : ℕ) : radius (k + 10) = radius k := by
  unfold radius
  rw [start_period (ctr place) (ctr_per place) 0 k, ctr_per10]

lemma radius_mod (q r : ℕ) : radius (10 * q + r) = radius r := by
  induction q with
  | zero => simp
  | succ q ih => rw [show 10 * (q + 1) + r = 10 * q + r + 10 by ring, radius_per, ih]

/-! The half circles of nonzero radius: 8 in every 10, at k = 0, 2, 4, 5, 6, 7, 8, 9 mod 10. -/

/-- Half circle k has nonzero radius. -/
abbrev P : ℕ → Prop := fun k => radius k ≠ 0

lemma count_per (k : ℕ) : Nat.count P (k + 10) = Nat.count P k + 8 := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have h : P (k + 10) ↔ P k := by
      show radius (k + 10) ≠ 0 ↔ radius k ≠ 0
      rw [radius_per]
    have h1 : Nat.count P (k + 10 + 1) = Nat.count P (k + 10) + if P (k + 10) then 1 else 0 :=
      Nat.count_succ P (k + 10)
    have h2 : Nat.count P (k + 1) = Nat.count P k + if P k then 1 else 0 :=
      Nat.count_succ P k
    rw [show k + 1 + 10 = k + 10 + 1 by omega, h1, h2, ih]
    by_cases hk : P k
    · rw [if_pos hk, if_pos (h.mpr hk)]
    · rw [if_neg hk, if_neg (fun x => hk (h.mp x))]

lemma count_mod (q r : ℕ) : Nat.count P (10 * q + r) = 8 * q + Nat.count P r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 10 * (q + 1) + r = 10 * q + r + 10 by ring, count_per, ih]
    ring

/-- Within one period, the j-th half circle of nonzero radius (j = 0, ..., 7). -/
def t (j : ℕ) : ℕ := if j = 0 then 0 else if j = 1 then 2 else if j = 2 then 4 else j + 2

lemma t_facts (j : ℕ) (hj : j < 8) : P (t j) ∧ Nat.count P (t j) = j := by
  interval_cases j <;> decide +kernel

lemma nz_eq (i : ℕ) : nz i = 10 * (i / 8) + t (i % 8) := by
  obtain ⟨hP, hc⟩ := t_facts (i % 8) (Nat.mod_lt _ (by norm_num))
  have hP' : P (10 * (i / 8) + t (i % 8)) := by
    show radius (10 * (i / 8) + t (i % 8)) ≠ 0
    rw [radius_mod]
    exact hP
  have hcount : Nat.count P (10 * (i / 8) + t (i % 8)) = i := by
    rw [count_mod, hc]
    omega
  have h := Nat.nth_count hP'
  rw [hcount] at h
  exact h

/-- The radius of the i-th half circle of nonzero radius, in computable form. -/
def f (i : ℕ) : ℤ := radius (t (i % 8))

lemma rad_nz (i : ℕ) : radius (nz i) = f i := by
  rw [nz_eq, radius_mod]
  rfl


lemma a_eq (n : ℕ) : a n = ∑ i ∈ Finset.range (2 * n), f i := by
  unfold a
  exact Finset.sum_congr rfl (fun i _ => rad_nz i)

/-! Controls: the first listed terms of A236327, from the definition. -/

lemma a0 : a 0 = 0 := by rw [a_eq]; decide +kernel
lemma a1 : a 1 = 2 := by rw [a_eq]; decide +kernel
lemma a2 : a 2 = 8 := by rw [a_eq]; decide +kernel
lemma a3 : a 3 = 19 := by rw [a_eq]; decide +kernel
lemma a4 : a 4 = 30 := by rw [a_eq]; decide +kernel
lemma a5 : a 5 = 32 := by rw [a_eq]; decide +kernel

/-- Any 8 consecutive nonzero radii add up to 30. -/
lemma win (j : ℕ) : ∑ i ∈ Finset.range 8, f (j + i) = 30 := by
  have h : ∀ q : Fin 8,
      ∑ i ∈ Finset.range 8, radius (t ((q.val + i) % 8)) = 30 := by
    decide +kernel
  simpa only [f, Nat.add_mod, Nat.mod_mod] using
    h ⟨j % 8, Nat.mod_lt _ (by decide)⟩

lemma a_step (n : ℕ) : a (n + 4) = a n + 30 := by
  rw [a_eq, a_eq, show 2 * (n + 4) = 2 * n + 8 by ring, Finset.sum_range_add, win]

lemma a_form (n : ℕ) :
    a n = 2 * (n : ℤ) + 9 * ((n / 4 : ℕ) : ℤ) + 9 * (((n + 1) / 4 : ℕ) : ℤ) +
      4 * (((n + 2) / 4 : ℕ) : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 4
    · interval_cases n
      · rw [a0]; decide +kernel
      · rw [a1]; decide +kernel
      · rw [a2]; decide +kernel
      · rw [a3]; decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [a_step, ih m (by omega)]
      push_cast
      omega

/-! The four parts of the statement. -/

lemma part1 : ∀ σ : Equiv.Perm (Fin 5), ∀ s : ℤ, s = form σ 0 + 1 ∨ s = form σ 0 - 1 →
      ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ,
        start (ctr (form σ)) s (k + p) = start (ctr (form σ)) s k ∧
          ctr (form σ) (k + p) = ctr (form σ) k ∧ (k + p) % 2 = k % 2 := by
  intro σ s _
  exact ⟨10, by norm_num, fun k =>
    ⟨start_period _ (ctr_per (form σ)) s k, ctr_per10 (form σ) k, by omega⟩⟩

lemma rec6 (m : ℕ) : a (m + 6) = a (m + 5) + a (m + 2) - a (m + 1) := by
  have := a_step (m + 2)
  have := a_step (m + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

lemma part2 : ∀ n : ℕ, 6 ≤ n → a n = a (n - 1) + a (n - 4) - a (n - 5) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega]
  exact rec6 m

lemma mk_eq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
    PowerSeries.mk (fun n => (a n : ℚ)) := by
  ext n
  simp only [coeff_mk]
  split_ifs with h
  · subst h
    simp [a0]
  · rfl

lemma part3 :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((X - 1) ^ 2 * (X + 1) * (X ^ 2 + 1)) =
      X * (11 * X ^ 3 + 11 * X ^ 2 + 6 * X + 2) := by
  have hD : ((X - 1) ^ 2 * (X + 1) * (X ^ 2 + 1) : PowerSeries ℚ) =
      X ^ 5 - X ^ 4 - X ^ 1 + 1 := by
    ring
  have hN : (X * (11 * X ^ 3 + 11 * X ^ 2 + 6 * X + 2) : PowerSeries ℚ) =
      C (2:ℚ) * X ^ 1 + C (6:ℚ) * X ^ 2 + C (11:ℚ) * X ^ 3 + C (11:ℚ) * X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [mk_eq, hD, hN]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk]
  by_cases hn : n ≤ 5
  · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have hq : (a (m + 6) : ℚ) = a (m + 5) + a (m + 2) - a (m + 1) := by
      exact_mod_cast rec6 m
    have h1 : 1 ≤ m + 6 := by omega
    have h2 : 2 ≤ m + 6 := by omega
    have h3 : 3 ≤ m + 6 := by omega
    have h4 : 4 ≤ m + 6 := by omega
    have h5 : 5 ≤ m + 6 := by omega
    have e1 : m + 6 - 1 = m + 5 := by omega
    have e2 : m + 6 - 2 = m + 4 := by omega
    have e3 : m + 6 - 3 = m + 3 := by omega
    have e4 : m + 6 - 4 = m + 2 := by omega
    have e5 : m + 6 - 5 = m + 1 := by omega
    simp only [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos h5, e1, e2, e3, e4, e5,
      coeff_C, if_neg (show ¬ m + 5 = 0 by omega), if_neg (show ¬ m + 4 = 0 by omega),
      if_neg (show ¬ m + 3 = 0 by omega), if_neg (show ¬ m + 2 = 0 by omega)]
    linarith

end OMA.A236327Proof

open OMA.A236327Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a236327.main :=
  ⟨part1, part2, part3, fun n _ => a_form n⟩
