import Mathlib
/-! # Finitistic dimension of Nakayama algebras
https://mathoverflow.net/questions/258066

In the interval model `[a,b)` has top `a mod n` and length `b-a`.
Its projective cover ends at `F a = a+c_a`; its kernel is `[b,F a)`.
PD encodes finite projective dimension of indecomposable modules. Bound expresses an upper bound on the finitistic dimension.
-/
namespace OMA.S_mo_258066
def Kup (n : ℕ) (F : ℕ → ℕ) : Prop :=
  (∀ a, F (a+n) = F a+n) ∧ Monotone F ∧ (∀ a, a+2 ≤ F a) ∧ F (n-1) = F n
inductive PD (F : ℕ → ℕ) : ℕ → ℕ → ℕ → Prop where
| proj (a) : PD F a (F a) 0
| step {a b k} : a < b → b < F a → PD F b (F a) k → PD F a b (k+1)
def Bound (F : ℕ → ℕ) (d : ℕ) := ∀ a b k, PD F a b k → k ≤ d
theorem main : ∀ n, 2 ≤ n → ∀ F G, Kup n F → Kup n G → (∀ a, F a % n = G a % n) → ∀ d, Bound F d ↔ Bound G d := by sorry
end OMA.S_mo_258066
