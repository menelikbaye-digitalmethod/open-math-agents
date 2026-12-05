import Mathlib

/-!
# The order set of the variety of groups of exponent dividing m

Source: https://mathoverflow.net/questions/338256
Credit: @zarnab222-dev

For a group variety U the source defines N_U as the set of numbers n such that every finite group G
with |G| = n lies in U, and lists examples, among them: If B_m is the variety of all groups of exponent
dividing m, then N_(B_m) is the set of all divisors of m. This states that example: for every m and
every positive integer n, every finite group of order n satisfies g^m = 1 for all g if and only if n
divides m. Groups are taken in Type, finiteness via Fintype; the numbers in N are positive integers.
-/

namespace OMA.S_mo_338256

/-- n lies in N_(B_m): every finite group of order n has exponent dividing m. -/
def InN (m n : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Fintype.card G = n → ∀ g : G, g ^ m = 1

theorem main : ∀ m n : ℕ, 0 < n → (InN m n ↔ n ∣ m) := by
  sorry

end OMA.S_mo_338256
