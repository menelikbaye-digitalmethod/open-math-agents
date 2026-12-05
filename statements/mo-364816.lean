import Mathlib

/-!
# Enumerating lattices with prescribed incomparable-pair data

Source: https://mathoverflow.net/questions/364816 (CC BY-SA 4.0).
Formalization credit: @edjez
The question asks for an exhaustive search of lattice structures on a labelled
finite set. For each incomparable ordered pair `(a,b)`, the tuple
`(a,b,a ⊔ b,a ⊓ b)` must belong to the supplied relation `R`. It also asks for
one representative of each isomorphism class.

An order is recorded as an executable Boolean table. Validity says that it is
a partial order, and that every pair has a join and meet with the required data.
With `respectData = false`, isomorphisms can use any permutation of the ground
set. With `respectData = true`, relabelings must also preserve `R`.
-/

namespace OMA.S_mo_364816

abbrev Table (n : ℕ) := Fin n → Fin n → Bool
abbrev Relation (n : ℕ) := Finset (Fin n × Fin n × Fin n × Fin n)

def IsJoin {n : ℕ} (t : Table n) (a b j : Fin n) : Prop :=
  t a j = true ∧ t b j = true ∧
    ∀ z, t a z = true → t b z = true → t j z = true

def IsMeet {n : ℕ} (t : Table n) (a b m : Fin n) : Prop :=
  t m a = true ∧ t m b = true ∧
    ∀ z, t z a = true → t z b = true → t z m = true

instance {n : ℕ} (t : Table n) (a b j : Fin n) : Decidable (IsJoin t a b j) := by
  unfold IsJoin
  infer_instance

instance {n : ℕ} (t : Table n) (a b m : Fin n) : Decidable (IsMeet t a b m) := by
  unfold IsMeet
  infer_instance

def Valid {n : ℕ} (R : Relation n) (t : Table n) : Prop :=
  (∀ a, t a a = true) ∧
  (∀ a b, t a b = true → t b a = true → a = b) ∧
  (∀ a b c, t a b = true → t b c = true → t a c = true) ∧
  ∀ a b, ∃ j m, IsJoin t a b j ∧ IsMeet t a b m ∧
    (t a b = false → t b a = false → (a, b, j, m) ∈ R)

instance {n : ℕ} (R : Relation n) (t : Table n) : Decidable (Valid R t) := by
  unfold Valid
  infer_instance

def Isomorphic {n : ℕ} (R : Relation n) (respectData : Bool) (t u : Table n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    (∀ a b, t a b = u (σ a) (σ b)) ∧
    (respectData = true → ∀ a b j m, (a, b, j, m) ∈ R ↔ (σ a, σ b, σ j, σ m) ∈ R)

instance {n : ℕ} (R : Relation n) (respectData : Bool) (t u : Table n) :
    Decidable (Isomorphic R respectData t u) := by
  unfold Isomorphic
  infer_instance

/-- Enumerate all tuples built from a list of possible values. -/
def tuples {α : Type} (values : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 => values.flatMap fun x => (tuples values n).map (Fin.cons x)

/-- Enumerate the Boolean order tables, then test the lattice and relation conditions. -/
def candidates {n : ℕ} (R : Relation n) : List (Table n) :=
  (tuples (tuples [false, true] n) n).filter fun t => decide (Valid R t)

/-- Return the first valid table in each isomorphism class. -/
def enumerate {n : ℕ} (R : Relation n) (respectData : Bool) : List (Table n) :=
  let valid := candidates R
  (valid.filter fun t =>
    decide (valid.find? (fun u => decide (Isomorphic R respectData t u)) = some t)).dedup

theorem main : ∀ (n : ℕ) (R : Relation n) (respectData : Bool),
    let representatives := enumerate R respectData
    representatives.Nodup ∧
    (∀ t ∈ representatives, Valid R t) ∧
    (∀ t, Valid R t → ∃ u ∈ representatives, Isomorphic R respectData t u) ∧
    (∀ t ∈ representatives, ∀ u ∈ representatives, Isomorphic R respectData t u → t = u) := by
  sorry

end OMA.S_mo_364816
