import OMAStatements.S_oeis_a356378

/-
A356378. Credit to @thehalvo.
Extending the shuffle through a diagonal visit turns it into a remainder
recurrence. Each positive row introduces two even columns. The remaining new entry
occupies the odd column reached from the preceding diagonal.
-/

namespace OMA.R_oeis_a356378_R1

open OMA.S_oeis_a356378

/-- From either new even column, the remainder sequence first reaches a diagonal. -/
def H1 : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℕ), (x 0 = 2 * n ∨ x 0 + 2 = 2 * n) →
    (∀ j, x (j + 1) = (2 * x j + 1) % (2 * (n + j) + 3)) →
    ∃ j, x j = n + j

/-- From a diagonal, the remainder sequence returns to a diagonal in a later row. -/
def H2 : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℕ), x 0 = n →
    (∀ j, x (j + 1) = (2 * x j + 1) % (2 * (n + j) + 3)) →
    ∃ j, 0 < j ∧ x j = n + j

theorem row_step (n j : ℕ) : row (n + 1) j = row n
    (if j < 2 * n then if j % 2 = 0 then n + 1 + j / 2 else j / 2 else j + 1) := by
  rw [row]
  split_ifs <;> rfl

theorem row_injective (n : ℕ) : Function.Injective (row n) := by
  induction n with
  | zero => exact fun _ _ h => Nat.add_right_cancel h
  | succ n ih =>
    intro u v h
    rw [row_step, row_step] at h
    have heq := ih h
    split_ifs at heq <;> omega

theorem expelled (n k j : ℕ) : row (n + k + 1) j ≠ d n := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero, row_step]
    intro h
    have heq := row_injective n h
    split_ifs at heq <;> omega
  | succ k ih =>
    rw [Nat.add_succ, row_step]
    exact ih _

theorem diagonal_injective : Function.Injective d := by
  have apart {i j : ℕ} (h : i < j) : d j ≠ d i := by
    obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
    exact expelled i k (i + k + 1)
  intro i j h
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (apart lt h.symm).elim
  · exact eq
  · exact (apart gt h).elim

theorem row_tail (n p : ℕ) (hp : 2 * n ≤ p + 2) : row n p = n + p + 1 := by
  induction n generalizing p with
  | zero => simp [row]
  | succ n ih =>
    rw [row_step, if_neg (by omega), ih (p + 1) (by omega)]
    omega

theorem follow_remainder (n p : ℕ) (hp : p ≤ 2 * n) (hn : p ≠ n) :
    row (n + 1) ((2 * p + 1) % (2 * n + 3)) = row n p := by
  by_cases h : p < n
  · rw [Nat.mod_eq_of_lt (by omega), row_step, if_pos (by omega), if_neg (by omega)]
    congr 1
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2 * n + 3 ≤ 2 * p + 1),
        Nat.mod_eq_of_lt (by omega), row_step, if_pos (by omega), if_pos (by omega)]
    congr 1
    omega

theorem exists_path (n p : ℕ) : ∃ x : ℕ → ℕ, x 0 = p ∧
    ∀ j, x (j + 1) = (2 * x j + 1) % (2 * (n + j) + 3) :=
  ⟨Nat.rec p (fun j v => (2 * v + 1) % (2 * (n + j) + 3)), rfl, fun _ => rfl⟩

theorem hit_value (n p : ℕ) (hp : p ≤ 2 * n) (x : ℕ → ℕ) (hx : x 0 = p)
    (step : ∀ j, x (j + 1) = (2 * x j + 1) % (2 * (n + j) + 3))
    (hit : ∃ j, x j = n + j) : ∃ r, d r = row n p := by
  by_contra! missing
  have along (j : ℕ) : row (n + j) (x j) = row n p ∧ x j ≤ 2 * (n + j) := by
    induction j with
    | zero => simpa [hx] using hp
    | succ j ih =>
      have off : x j ≠ n + j := by
        intro hj
        exact missing (n + j) (by simpa [d, hj] using ih.1)
      rw [step j, Nat.add_succ]
      refine ⟨(follow_remainder (n + j) (x j) ih.2 off).trans ih.1, ?_⟩
      have hlt := Nat.mod_lt (2 * x j + 1) (show 0 < 2 * (n + j) + 3 by omega)
      omega
  obtain ⟨j, hj⟩ := hit
  exact missing (n + j) (by simpa [d, hj] using (along j).1)

theorem boundary_hit (first : H1) (again : H2) (n p : ℕ) (hp : p ≤ 2 * n)
    (near : 2 * n ≤ p + 2) : ∃ r, d r = row n p := by
  by_cases evenEdge : p = 2 * n ∨ p + 2 = 2 * n
  · obtain ⟨x, hx, step⟩ := exists_path n p
    exact hit_value n p hp x hx step (first n x (by simpa [hx] using evenEdge) step)
  · obtain ⟨s, rfl⟩ : ∃ s, n = s + 1 := ⟨n - 1, by omega⟩
    obtain ⟨x, hx, step⟩ := exists_path s s
    have firstColumn : x 1 = p := by
      rw [show 1 = 0 + 1 by rfl, step 0, hx, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨j, hj, eq⟩ := again s x hx step
    cases j with
    | zero => omega
    | succ j =>
      apply hit_value (s + 1) p hp (fun t => x (t + 1)) firstColumn
      · intro t
        simpa only [Nat.add_succ, Nat.succ_add] using step (t + 1)
      · exact ⟨j, by simpa only [Nat.add_succ, Nat.succ_add] using eq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a356378.main := by
  intro first again m hm
  let n := (m + 1) / 3
  let p := m - n - 1
  have hp : p ≤ 2 * n := by dsimp [p, n]; omega
  have near : 2 * n ≤ p + 2 := by dsimp [p, n]; omega
  have entry : row n p = m := by
    rw [row_tail n p near]
    dsimp [p, n]
    omega
  obtain ⟨r, hr⟩ := boundary_hit first again n p hp near
  exact ⟨r, hr.trans entry, fun j hj => diagonal_injective (hj.trans (hr.trans entry).symm)⟩

end OMA.R_oeis_a356378_R1
