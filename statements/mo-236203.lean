import Mathlib

/-!
# The properties of Pos

Source: https://mathoverflow.net/questions/236203
Credit: @zarnab222-dev

For f from the positive integers to the naturals the source defines
Pos(f)(n) = |{x <= n : f(x) = f(n)}| and asserts: One can show that Pos(Pos(Pos(f))) = Pos(f)
for all f. This states that assertion in full. Functions are modelled as f : ℕ → ℕ whose value
at 0 is never used: Pos only counts x in Finset.Icc 1 n, and the identity is claimed at every
positive integer n.
-/

namespace OMA.S_mo_236203

/-- Pos f n is the number of x with 1 <= x <= n and f x = f n. -/
def Pos (f : ℕ → ℕ) : ℕ → ℕ :=
  fun n => ((Finset.Icc 1 n).filter (fun x => f x = f n)).card

theorem main : ∀ f : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → Pos (Pos (Pos f)) n = Pos f n := by
  sorry

end OMA.S_mo_236203
