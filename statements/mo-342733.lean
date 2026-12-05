import Mathlib
/-! # The simple reflections of the Weyl group in SO(2n,C)
https://mathoverflow.net/questions/342733

Use the upper triangular Borel in the split basis. The label `(false,i)` denotes
position i in the first half, `(true,i)` its opposite in the reversed second
half. The Gram matrix pairs exactly opposite labels. The standard type D
simple roots are e_i-e_(i+1) and e_(n-1)+e_n (one-based subscripts).
-/
namespace OMA.S_mo_342733
abbrev Label (n : ℕ) := Bool × Fin n
def opp {n} (x : Label n) : Label n := (!x.1,x.2)
def perm {n} (a b : Fin n) (cross : Bool) : Equiv.Perm (Label n) :=
  Equiv.swap (false,a) (cross,b) * Equiv.swap (true,a) (!cross,b)
def rep {n} (a b : Fin n) (c : Bool) : Matrix (Label n) (Label n) ℂ := (perm a b c).permMatrix ℂ
def val {n} (t : Fin n → ℂˣ) (x : Label n) : ℂˣ := if x.1 then (t x.2)⁻¹ else t x.2
/-- Reflection on torus parameters: ordinary swap for a difference root,
inverted swap for a sum root. -/
def reflect {n} (a b : Fin n) (c : Bool) (t : Fin n → ℂˣ) (i : Fin n) : ℂˣ :=
  if i = a then (if c then (t b)⁻¹ else t b) else if i = b then (if c then (t a)⁻¹ else t a) else t i
/-- The displayed permutation matrices have determinant one, preserve the
split Gram pairing on basis vectors, and interchange diagonal eigenvalues
exactly by the specified simple reflection (the conjugation action). -/
theorem main : ∀ (n : ℕ) (a b : Fin n) (c : Bool), b.val = a.val + 1 → (c = true → b.val + 1 = n) →
  (rep a b c).det = 1 ∧ (∀ x, perm a b c (opp x) = opp (perm a b c x)) ∧
  ∀ (t : Fin n → ℂˣ) x, val t (perm a b c x) = val (reflect a b c t) x := by sorry
end OMA.S_mo_342733
