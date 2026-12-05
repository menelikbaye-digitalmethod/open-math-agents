import Mathlib

/-!
# OEIS A390671: Minimum number of hyperoperations to get n using only 1s

Source: https://oeis.org/A390671
Credit: Sudharsan Rajendiran

A390671(n) (n >= 1) is the least number of hyperoperation symbols in an expression built from 1s
and the ternary hyperoperation H_w(y, z) whose value is n; equivalently (the entry's recursive
definition) a(1) = 0 and a(n) = min{a(w) + a(y) + a(z) + 1 | H_w(y, z) = n}.

The entry conjectures: let b(k) = max{n | a(n) = k}; then b(0) = 1, b(1) = 2, b(2) = 3, b(3) = 4
and b(k) = H_(b(k-4))(3, 2) for k >= 4. We state that, for every k, the largest n >= 1 with
a(n) = k exists and equals the value B(k) given by this recurrence. (The entry's second conjecture,
about predicates P and symbol sequences T[P], is not precise enough to formalize and is omitted.)

Conventions: H_w(y, z) is Mathlib's `hyperoperation w y z` (H_0 = successor, H_1 = addition,
H_2 = multiplication, H_3 = exponentiation, as in A054871). `Reach n c` says that some expression
of 1s and hyperoperations with exactly c hyperoperation symbols has value n; it is defined as
membership in every set of (value, count) pairs containing (1, 0) and closed under forming
H_w(y, z) (counts add, plus one). Then a(n) is the least such c.
-/

namespace OMA.S_oeis_a390671

/-- `Reach n c`: the number n is the value of an expression of 1s and hyperoperations H_w(y, z)
using exactly c hyperoperation symbols. -/
def Reach (n c : ℕ) : Prop :=
  ∀ S : ℕ → ℕ → Prop, S 1 0 →
    (∀ w y z c₁ c₂ c₃ : ℕ, S w c₁ → S y c₂ → S z c₃ →
      S (hyperoperation w y z) (c₁ + c₂ + c₃ + 1)) → S n c

/-- A390671(n): the minimum number of hyperoperations needed to get n using only 1s. -/
noncomputable def a (n : ℕ) : ℕ := sInf {c : ℕ | Reach n c}

/-- The conjectured values: B(0..3) = 1, 2, 3, 4 and B(k) = H_(B(k-4))(3, 2) for k >= 4. -/
def B : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | k + 4 => hyperoperation (B k) 3 2

theorem main : ∀ k : ℕ, IsGreatest {n : ℕ | 1 ≤ n ∧ a n = k} (B k) := by
  sorry

end OMA.S_oeis_a390671
