import FormalConjectures.ErdosProblems.«938»

open Nat

namespace OMA.R_Erdos938_erdos_938_R1

/-- Every powerful number admits Golomb's representation `u^2 * v^3`, and `Nat.nth Powerful`
is strictly increasing; thus finiteness of 3-term arithmetic progressions of consecutive
powerful numbers reduces to a uniform upper bound on triples `a < b < c` of `u^2 * v^3`
numbers satisfying `a + c = 2 * b` with no `u^2 * v^3` number strictly between `a` and `c`
other than `b`. -/
def H1 : Prop :=
  (∃ B : ℕ, ∀ a b c : ℕ, a < b → b < c → a + c = 2 * b →
      (∃ u v : ℕ, u ^ 2 * v ^ 3 = a) →
      (∃ u v : ℕ, u ^ 2 * v ^ 3 = b) →
      (∃ u v : ℕ, u ^ 2 * v ^ 3 = c) →
      (∀ m : ℕ, a < m → m < c → m ≠ b → ∀ u v : ℕ, u ^ 2 * v ^ 3 ≠ m) →
      c ≤ B) →
  {P : Finset ℕ | (P : Set ℕ).IsAPOfLength 3 ∧ ∃ k,
    P = {nth Powerful k, nth Powerful (k + 1), nth Powerful (k + 2)}}.Finite

/-- There exists an upper bound `B` on the largest term `c` of every 3-term arithmetic
progression `a < b < c` (`a + c = 2 * b`) of consecutive numbers of the form `u^2 * v^3`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ a b c : ℕ, a < b → b < c → a + c = 2 * b →
    (∃ u v : ℕ, u ^ 2 * v ^ 3 = a) →
    (∃ u v : ℕ, u ^ 2 * v ^ 3 = b) →
    (∃ u v : ℕ, u ^ 2 * v ^ 3 = c) →
    (∀ m : ℕ, a < m → m < c → m ≠ b → ∀ u v : ℕ, u ^ 2 * v ^ 3 ≠ m) →
    c ≤ B

theorem main : H1 → H2 → type_of% @Erdos938.erdos_938 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos938_erdos_938_R1
