import Mathlib
/-! # Symmetric group action on monotone transposition sequences
https://mathoverflow.net/questions/257853 -/
namespace OMA.S_mo_257853
abbrev G (n : ℕ) := Equiv.Perm (Fin n)
abbrev Letter (n : ℕ) := {ab : Fin n × Fin n // ab.1 < ab.2}
def key {n} (a : Letter n) : ℕ := a.val.2.val
def swap {n} (a : Letter n) : G n := Equiv.swap a.val.1 a.val.2
structure Family (n : ℕ) where
  carrier : Type
  fin : Finite carrier
  bound : carrier → ℕ
  prod : carrier → G n
instance {n} (X : Family n) : Finite X.carrier := X.fin
/-- The singleton language consisting of the empty word. -/
def nilFam (n : ℕ) : Family n := ⟨PUnit, inferInstance, fun _ => n, fun _ => 1⟩
/-- Build an increasing sequence by prepending a smaller upper endpoint.
The stored group value reads the resulting sequence backwards. -/
def strict (n : ℕ) : ℕ → Family n
  | 0 => nilFam n
  | k+1 => let X := strict n k
           { carrier := {z : X.carrier × Letter n // key z.2 < X.bound z.1}
             fin := inferInstance
             bound := fun z => key z.val.2
             prod := fun z => X.prod z.val.1 * swap z.val.2 }
/-- Prepend a transposition to a weakly increasing sequence. -/
def weak (n : ℕ) : ℕ → Family n
  | 0 => nilFam n
  | p+1 => let Y := weak n p
           { carrier := {z : Letter n × Y.carrier // key z.1 ≤ Y.bound z.2}
             fin := inferInstance
             bound := fun z => key z.val.1
             prod := fun z => swap z.val.1 * Y.prod z.val.2 }
def letters (n : ℕ) : (p : ℕ) → (weak n p).carrier → List (Fin n ×ₗ Fin n)
  | 0, _ => []
  | p+1, z => toLex z.val.1.val :: letters n p z.val.2
noncomputable def count {n} (X : Family n) (t : G n) := Nat.card {w : X.carrier // X.prod w = t}
/-- Use the given unique strict presentation theorem, in its fiber-count form:
the strict fiber is a singleton exactly in transposition length k.
Reading a strict word backwards inverts its permutation and preserves cycle type. -/
theorem main : ∀ n : ℕ, (∀ k (t : G n), count (strict n k) t = if k = t.cycleType.sum - t.cycleType.card then 1 else 0) → ∀ p : ℕ, ∃ A : MulAction (G n) (weak n p).carrier, (∀ g w, (weak n p).prod (A.smul g w) = g * (weak n p).prod w * g⁻¹) ∧ (∀ g u v, (weak n p).prod u = (weak n p).prod v → letters n p u < letters n p v → letters n p (A.smul g u) < letters n p (A.smul g v)) := by sorry
end OMA.S_mo_257853
