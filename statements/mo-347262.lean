import Mathlib

/-!
# Output size for the irreducibles of a one-equation monoid
Source: https://mathoverflow.net/questions/347262
Credit: @kieranhiett-maker

For the integer row (1,1,-M), balanced nonnegative triples satisfy
a+b=M*c. An atom is nonzero and admits no decomposition into two
nonzero balanced triples. The exact atom count rules out a total running
time polynomial in the binary input length for explicit enumeration.
-/
namespace OMA.S_mo_347262
abbrev Triple := ℕ × ℕ × ℕ

def Balanced (M : ℕ) (x : Triple) : Prop := x.1 + x.2.1 = M * x.2.2

def Atom (M : ℕ) (x : Triple) : Prop :=
  Balanced M x ∧ x ≠ 0 ∧ ∀ u v : Triple,
    Balanced M u → Balanced M v → u + v = x → u = 0 ∨ v = 0

def generators (M : ℕ) : Finset Triple :=
  (Finset.range (M+1)).image (fun i => (i,M-i,1))

theorem main : ∀ M : ℕ,
    (∀ x : Triple, Atom M x ↔ x ∈ generators M) ∧
    (generators M).card = M+1 := by
  sorry

end OMA.S_mo_347262
