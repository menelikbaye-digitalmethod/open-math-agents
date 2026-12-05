import OMAReductions.R_oeis_a144105_R1
import Mathlib

-- The prime table and nth_eq pattern follow the merged proofs/Andrica.andrica_conjecture.R2.H1.lean (credit: @dogaozden).

namespace A144105W

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

lemma table : ∀ i < 51, Nat.Prime (L.getD i 0) ∧ Nat.count Nat.Prime (L.getD i 0) = i := by
  decide +kernel

lemma nth_eq (i : ℕ) (hi : i < 51) : Nat.nth Nat.Prime i = L.getD i 0 := by
  obtain ⟨h1, h2⟩ := table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

lemma ineq : ∀ n < 51, 1 ≤ n → L.getD n 0 ^ n < L.getD (n - 1) 0 ^ (n + 1) := by
  decide +kernel

lemma key (a b n : ℕ) (hn : 1 ≤ n) (ha : 0 < a) (h : a ^ n < b ^ (n + 1)) :
    (a : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) < (b : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
  by_contra hc
  push_neg at hc
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : ((a : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^ (n * (n + 1)) = (a : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (a : ℝ) n]
    congr 1
    push_cast
    field_simp
  have hy : ((b : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ (n * (n + 1)) = (b : ℝ) ^ (n + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (b : ℝ) (n + 1)]
    congr 1
    push_cast
    field_simp
  have := pow_le_pow_left₀ (by positivity) hc (n * (n + 1))
  rw [hx, hy] at this
  have h' : ((a ^ n : ℕ) : ℝ) < ((b ^ (n + 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith

end A144105W

open A144105W OMA.S_oeis_a144105 in
theorem OMA.solution : OMA.R_oeis_a144105_R1.H1 := by
  intro n h1 h2
  have e1 : p (n + 1) = L.getD n 0 := by
    unfold p; rw [show n + 1 - 1 = n by omega]; exact nth_eq n (by omega)
  have e2 : p n = L.getD (n - 1) 0 := by
    unfold p; exact nth_eq (n - 1) (by omega)
  rw [e1, e2]
  have hpos : 0 < L.getD n 0 := (table n (by omega)).1.pos
  have := key _ _ n h1 hpos (ineq n (by omega) h1)
  push_cast
  exact this
