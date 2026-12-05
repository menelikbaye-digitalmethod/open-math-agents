import Mathlib

/-!
# Do most semigroups have a zero?

Source: https://mathoverflow.net/questions/476254
Credit: @petepp2

It is widely believed (but not proved) that almost all finite semigroups, up to isomorphism, are
`3`-nilpotent; such semigroups have a zero. The question asks for a proof of the weaker statement
(1): asymptotically almost all isomorphism classes of finite semigroups of order `n` contain a zero
element. (For labelled semigroups the corresponding statement follows from Kleitman–Rothschild–
Spencer; the question is about isomorphism classes.)

We state (1). A semigroup of order `n` is an associative operation on `Fin n`; two are isomorphic
if some permutation of `Fin n` transports one onto the other. Isomorphism classes are counted as
the elements of the quotient by this relation (it is an equivalence relation, and having a zero is
invariant under it).
-/

namespace OMA.S_mo_476254

/-- An associative binary operation on `Fin n`. -/
def Assoc {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∀ a b c, op (op a b) c = op a (op b c)

/-- The operation has a (two-sided) zero element. -/
def HasZero {n : ℕ} (op : Fin n → Fin n → Fin n) : Prop :=
  ∃ z, ∀ a, op a z = z ∧ op z a = z

/-- Two operations on `Fin n` are isomorphic. -/
def Iso {n : ℕ} (op op' : Fin n → Fin n → Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ a b, σ (op a b) = op' (σ a) (σ b)

/-- The number of isomorphism classes of semigroups of order `n`. -/
noncomputable def classes (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op} => Iso s.1 t.1)

/-- The number of isomorphism classes of semigroups of order `n` with a zero element. -/
noncomputable def classesWithZero (n : ℕ) : ℕ :=
  Nat.card (Quot fun s t : {op : Fin n → Fin n → Fin n // Assoc op ∧ HasZero op} => Iso s.1 t.1)

/-- MathOverflow 476254, statement (1): the proportion of isomorphism classes of semigroups of
order `n` that have a zero element tends to `1`. -/
theorem main : Filter.Tendsto (fun n => (classesWithZero n : ℝ) / classes n) Filter.atTop
    (nhds 1) := by
  sorry

end OMA.S_mo_476254
