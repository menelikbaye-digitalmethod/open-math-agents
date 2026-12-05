import OMAStatements.S_oeis_a088280
import Mathlib

namespace OMA.R_oeis_a088280_R1

open OMA.S_oeis_a088280

/-- For n ≥ 2, A088279(n) is n, then zeros, then the digit reversal of n. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n →
  a n = n * 10 ^ (n - (Nat.digits 10 n).length) + Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- Only finitely many n ≥ 2 make that closed form equal to 1 or a prime. -/
def H2 : Prop := Set.Finite {n : ℕ | 2 ≤ n ∧
  (n * 10 ^ (n - (Nat.digits 10 n).length) + Nat.ofDigits 10 (Nat.digits 10 n).reverse = 1 ∨
   (n * 10 ^ (n - (Nat.digits 10 n).length) + Nat.ofDigits 10 (Nat.digits 10 n).reverse).Prime)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088280.main := by
  intro h1 h2
  refine ((h2.image a).insert (a 1)).subset ?_
  rintro m ⟨n, hn, rfl, hm⟩
  rcases Nat.lt_or_ge n 2 with h | h
  · left
    have : n = 1 := by omega
    rw [this]
  · right
    refine ⟨n, ⟨h, ?_⟩, rfl⟩
    rw [h1 n h] at hm
    exact hm

end OMA.R_oeis_a088280_R1
