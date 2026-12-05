import OMAStatements.S_oeis_a360377
import Mathlib

def vsem (k : ℕ) : ℕ := Nat.fib k * 106276436867 + Nat.fib (k + 1) * 35256392432

lemma vsem_step (p j r q : ℕ) (h1 : p ∣ vsem r) (h2 : p ∣ Nat.fib (j + 1)) :
    p ∣ vsem (r + (j + 1) * q) := by
  induction q with
  | zero => simpa using h1
  | succ q ih =>
    rw [show r + (j + 1) * (q + 1) = r + (j + 1) * q + j + 1 by ring]
    generalize r + (j + 1) * q = x at ih ⊢
    have e : vsem (x + j + 1) = Nat.fib j * vsem x + Nat.fib (j + 1) * vsem (x + 1) := by
      unfold vsem
      rw [Nat.fib_add x j, show x + j + 1 + 1 = x + 1 + j + 1 by ring, Nat.fib_add (x + 1) j]
      ring
    rw [e]
    exact dvd_add (ih.mul_left _) (h2.mul_right _)

lemma vsem_use (k p m r : ℕ) (hk : k % m = r)
    (h : 1 < p ∧ p ≤ 2521 ∧ 0 < m ∧ p ∣ vsem r ∧ p ∣ Nat.fib m) :
    ∃ p, 1 < p ∧ p ≤ 2521 ∧ p ∣ vsem k := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have := vsem_step p j r (k / (j + 1)) h4 h5
  rw [← hk, Nat.mod_add_div] at this
  exact ⟨p, h1, h2, this⟩

lemma vsem_cover (k : ℕ) : ∃ p, 1 < p ∧ p ≤ 2521 ∧ p ∣ vsem k := by
  have h : ∀ r < 720, r % 3 = 0 ∨ r % 4 = 2 ∨ r % 5 = 3 ∨ r % 8 = 4 ∨ r % 9 = 1 ∨
      r % 10 = 5 ∨ r % 16 = 8 ∨ r % 18 = 13 ∨ r % 15 = 11 ∨ r % 24 = 16 ∨ r % 20 = 17 ∨
      r % 30 = 29 ∨ r % 48 = 32 ∨ r % 36 = 7 ∨ r % 90 = 79 ∨ r % 90 = 61 ∨ r % 60 = 47 := by
    decide +kernel
  rcases h (k % 720) (Nat.mod_lt _ (by norm_num)) with
    h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact vsem_use k 2 3 0 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 3 4 2 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 5 5 3 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 7 8 4 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 17 9 1 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 11 10 5 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 47 16 8 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 19 18 13 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 61 15 11 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 23 24 16 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 41 20 17 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 31 30 29 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 1103 48 32 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 107 36 7 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 181 90 79 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 541 90 61 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])
  · exact vsem_use k 2521 60 47 (by omega) (by norm_num [vsem, Nat.dvd_iff_mod_eq_zero])

lemma vsem_coprime (k : ℕ) : Nat.Coprime (vsem k) (vsem (k + 1)) := by
  induction k with
  | zero =>
    unfold Nat.Coprime vsem
    norm_num
  | succ k ih =>
    have h : vsem (k + 1 + 1) = vsem k + vsem (k + 1) := by
      have a : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have b : Nat.fib (k + 1 + 1 + 1) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) := Nat.fib_add_two
      unfold vsem
      rw [b, a]
      ring
    rw [h, Nat.coprime_add_self_right]
    exact ih.symm

lemma vsem_floor :
    ⌊((vsem 52 + 1 : ℕ) : ℝ) * ((1 + Real.sqrt 5) / 2)⌋₊ = vsem 53 := by
  have s : Real.sqrt (5 * ((vsem 52 + 1 : ℕ) : ℝ) ^ 2)
      = Real.sqrt 5 * ((vsem 52 + 1 : ℕ) : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg _)]
  have l : 2 * (vsem 53 : ℝ) - ((vsem 52 + 1 : ℕ) : ℝ)
      ≤ Real.sqrt (5 * ((vsem 52 + 1 : ℕ) : ℝ) ^ 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by norm_num [vsem]))
  have u : Real.sqrt (5 * ((vsem 52 + 1 : ℕ) : ℝ) ^ 2)
      < 2 * (vsem 53 : ℝ) + 2 - ((vsem 52 + 1 : ℕ) : ℝ) :=
    (Real.sqrt_lt' (by norm_num [vsem])).2 (by norm_num [vsem])
  rw [s] at l u
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

lemma vsem_entry (c : ℕ) : OMA.S_oeis_a360377.entry (vsem 52 + 1) c = vsem (c + 54) := by
  have a : Nat.fib (c + 54) = Nat.fib (c + 1) * Nat.fib 52 + Nat.fib (c + 2) * Nat.fib 53 :=
    Nat.fib_add (c + 1) 52
  have b : Nat.fib (c + 54 + 1) = Nat.fib (c + 1) * Nat.fib 53 + Nat.fib (c + 2) * Nat.fib 54 :=
    Nat.fib_add (c + 1) 53
  unfold OMA.S_oeis_a360377.entry
  rw [vsem_floor, Nat.add_sub_cancel]
  unfold vsem
  rw [a, b]
  simp only [Nat.reduceAdd]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a360377.main) := by
  intro H
  have P : OMA.S_oeis_a360377.IsPrimitive (vsem 52 + 1) := by
    intro c
    rw [vsem_entry, vsem_entry]
    exact vsem_coprime (c + 54)
  obtain ⟨c, hc⟩ := (H (vsem 52 + 1) (Nat.succ_pos _) P).nonempty
  change (OMA.S_oeis_a360377.entry (vsem 52 + 1) c).Prime at hc
  rw [vsem_entry] at hc
  obtain ⟨p, h1, h2, h3⟩ := vsem_cover (c + 54)
  have big : 2521 < vsem (c + 54) := by
    have : 1 ≤ Nat.fib (c + 54 + 1) := Nat.fib_pos.2 (by omega)
    unfold vsem
    omega
  rcases hc.eq_one_or_self_of_dvd p h3 with h | h
  · omega
  · omega
