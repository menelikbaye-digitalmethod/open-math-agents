import Mathlib
/-! # Does the Ackermann function count something?
https://mathoverflow.net/questions/392387

Consecutive intervals in the finite Schreier hierarchy (positions numbered
from zero). A successor-level interval is a concatenation of at most start+1
lower-level intervals. Count the nonempty admissible intervals starting at n
at level n+1, decorating an ordered n-point carrier with the interval.
-/
namespace OMA.S_mo_392387
open CategoryTheory
inductive Blocks (R : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
| nil (a) : Blocks R 0 a a
| cons {t a b c} : R a b → Blocks R t b c → Blocks R (t+1) a c

def admiss : ℕ → ℕ → ℕ → Prop
| 0, a, b => a ≤ b ∧ b ≤ a+1
| k+1, a, b => Blocks (admiss k) (a+1) a b

def reach : ℕ → ℕ → ℕ
| 0, a => a+1
| k+1, a => (reach k)^[a+1] a
abbrev Interval (n : ℕ) := {b : ℕ // n < b ∧ admiss (n+1) n b}
abbrev Shape := (n : ℕ) × Interval n
def carrier : Discrete Shape ⥤ FintypeCat := Discrete.functor (fun x => FintypeCat.of (Fin x.1))
abbrev Fiber (n : ℕ) := {x : Discrete Shape // Nat.card (carrier.obj x) = n}
theorem main : carrier.Faithful ∧ (∀ x y : Discrete Shape, Nonempty (x ≅ y) ↔ x = y) ∧
 (∀ n, Finite (Fiber n) ∧ Nat.card (Fiber n) = reach (n+1) n - n) ∧
 ∀ f : ℕ → ℕ, Nat.Primrec f → ∃ N, ∀ n ≥ N, f n < Nat.card (Fiber n) := by sorry
end OMA.S_mo_392387
