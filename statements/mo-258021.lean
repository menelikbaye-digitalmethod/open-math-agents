import Mathlib

/-! # Internal characterization of topos validity
Source: https://mathoverflow.net/questions/258021

We present the presheaf topos on the one-object category with endomorphism
monoid `(ℕ,+)` by its right actions. A sieve at the unique object is an
upward-closed predicate on the endomorphisms, and restriction along `k` is
translation by `k`. Thus fixed sieves are precisely arrows `1 ⟶ Ω`, while
arbitrary sieves are the generalized truth values at the representable. -/
namespace OMA.S_mo_258021

structure Sieve where
  holds : ℕ → Prop
  closed : ∀ {n m}, holds n → holds (n + m)

def shift (k : ℕ) (s : Sieve) : Sieve :=
  ⟨fun n => s.holds (k + n), fun {n m} h => by
    rw [← Nat.add_assoc]; exact s.closed h⟩

def topSieve : Sieve := ⟨fun _ => True, fun {_ _} _ => trivial⟩

def imp (s t : Sieve) : Sieve :=
  ⟨fun n => ∀ m, s.holds (n + m) → t.holds (n + m),
    fun {n k} h m => by rw [Nat.add_assoc]; exact h (k + m)⟩

def neg (s : Sieve) : Sieve := imp s ⟨fun _ => False, fun {_ _} h => h⟩

def join (s t : Sieve) : Sieve :=
  ⟨fun n => s.holds n ∨ t.holds n, fun h => h.elim (fun hs => Or.inl (s.closed hs))
    (fun ht => Or.inr (t.closed ht))⟩

def meet (s t : Sieve) : Sieve :=
  ⟨fun n => s.holds n ∧ t.holds n, fun h => ⟨s.closed h.1, t.closed h.2⟩⟩

inductive Formula (n : ℕ) where
  | var : Fin n → Formula n
  | not : Formula n → Formula n
  | or : Formula n → Formula n → Formula n
  | and : Formula n → Formula n → Formula n
  | implies : Formula n → Formula n → Formula n

def eval {n : ℕ} (v : Fin n → Sieve) : Formula n → Sieve
  | .var i => v i
  | .not p => neg (eval v p)
  | .or p q => join (eval v p) (eval v q)
  | .and p q => meet (eval v p) (eval v q)
  | .implies p q => imp (eval v p) (eval v q)

def GlobalValid {n : ℕ} (p : Formula n) : Prop :=
  ∀ v : Fin n → Sieve, (∀ i k, shift k (v i) = v i) → eval v p = topSieve

/-- The sieve interpreting the internal universal closure: at a restriction
`k`, all tuples at every further restriction must satisfy the formula there.
There is just one object, so the range of tuples at any restriction is the same. -/
def internalClosure {n : ℕ} (p : Formula n) : Sieve :=
  ⟨fun k => ∀ m : ℕ, ∀ v : Fin n → Sieve, (eval v p).holds 0,
    fun {_ _} h => h⟩

def InternalValid {n : ℕ} (p : Formula n) : Prop := internalClosure p = topSieve

/-- Does validity on global truth values coincide with truth of the internally
universally quantified propositional formula? -/
theorem main : ∀ (n : ℕ) (p : Formula n), GlobalValid p ↔ InternalValid p := by sorry
end OMA.S_mo_258021
