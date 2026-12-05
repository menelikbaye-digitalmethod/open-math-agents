import Mathlib

namespace OMA.S_mo_188137

abbrev Code := Nat.Partrec.Code

/-- Unary primitive recursive definitions use pairing to encode tuples.
The unused minimization tag is another spelling of constant zero. -/
def value : Code → ℕ → ℕ
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun x => x.unpair.1
  | .right => fun x => x.unpair.2
  | .pair f g => fun x => Nat.pair (value f x) (value g x)
  | .comp f g => fun x => value f (value g x)
  | .prec f g => fun x => Nat.rec (value f x.unpair.1)
      (fun k r => value g (Nat.pair x.unpair.1 (Nat.pair k r))) x.unpair.2
  | .rfind' _ => fun _ => 0

def atIndex (i : ℕ) := value (Denumerable.ofNat Code i)

def indexDecidable (P : (ℕ → ℕ) → Prop) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧ ∀ i, d i = true ↔ P (atIndex i)

/-- A halting oracle decision is given by two c.e. unions of finite-prefix cylinders,
one for each answer, on the promised class of primitive recursive oracles. -/
def oracleDecidable (P : (ℕ → ℕ) → Prop) : Prop :=
  ∃ yes no : List ℕ → Part Unit, Partrec yes ∧ Partrec no ∧
    ∀ f : ℕ → ℕ, Primrec f →
      (P f ↔ ∃ k, (yes ((List.range k).map f)).Dom) ∧
      (¬ P f ↔ ∃ k, (no ((List.range k).map f)).Dom)

theorem main : ∀ P : (ℕ → ℕ) → Prop, indexDecidable P → oracleDecidable P := by
  sorry

end OMA.S_mo_188137
