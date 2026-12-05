import OMAStatements.S_mo_351287
import Mathlib

namespace OMA.Am32Mo351287

/-- Fibonacci numbers mod n via iteration, to keep kernel evaluation cheap. -/
def fibMod (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0 % n, 1 % n)
  | k + 1 => let p := fibMod n k; (p.2, (p.1 + p.2) % n)

lemma fibMod_eq (n : ℕ) : ∀ k, fibMod n k = (Nat.fib k % n, Nat.fib (k + 1) % n) := by
  intro k
  induction k with
  | zero => simp [fibMod]
  | succ k ih =>
    simp only [fibMod, ih]
    rw [Nat.fib_add_two]
    simp [Nat.add_mod]

lemma dvd_iff (n k : ℕ) : n ∣ Nat.fib k ↔ (fibMod n k).1 = 0 := by
  rw [fibMod_eq]; simp [Nat.dvd_iff_mod_eq_zero]

def chk1 : Bool := (List.range 151).all fun n => n == 0 || (List.range (2 * n + 1)).any fun k => 0 < k && (fibMod n k).1 == 0

def chk2 (n : ℕ) : Bool := (fibMod n (2 * n)).1 == 0 && (List.range (2 * n)).all fun k => k == 0 || (fibMod n k).1 != 0

lemma c1 : chk1 = true := by decide +kernel
lemma c2 : ∀ j ∈ ({0, 1, 2, 3} : Finset ℕ), chk2 (6 * 5 ^ j) = true := by decide +kernel

end OMA.Am32Mo351287

open OMA.Am32Mo351287 in
theorem OMA.solution : type_of% @OMA.S_mo_351287.main := by
  refine ⟨fun n h1 h2 => ?_, fun j hj => ?_⟩
  · have h := c1
    simp only [chk1, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k, hk, hk0, hk1⟩ := (by
      have := h n (by omega)
      rcases this with h0 | ⟨k, hk, hk0, hk1⟩
      · omega
      · exact ⟨k, hk, hk0, hk1⟩ : ∃ k, k < 2 * n + 1 ∧ 0 < k ∧ (fibMod n k).1 = 0)
    exact ⟨k, hk0, by omega, (dvd_iff n k).2 hk1⟩
  · have h := c2 j (by simp; omega)
    simp only [chk2, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      bne_iff_ne, ne_eq] at h
    refine ⟨(dvd_iff _ _).2 h.1, fun k hk hk2 hd => ?_⟩
    have := h.2 k hk2
    rcases this with h0 | h0
    · omega
    · exact h0 ((dvd_iff _ _).1 hd)
