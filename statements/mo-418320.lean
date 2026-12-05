import Mathlib

/-!
Source: https://mathoverflow.net/questions/418320

Does allowing coefficients from the ring of integers of a number field change
the decidability of Hilbert's tenth problem over that ring? The addendum asks
whether parameters from the ring can likewise be removed from a single
Diophantine definition of the rational integers.

Finite polynomial expressions use integer constants and numbered variables.
A shift is the ordinary renaming of all variable indices by a fixed offset.
The natural-number code uses tagged pairing, so parsing and expansion into
integer polynomials are effective. With ring coefficients the first variables
name a fixed integral basis. Integer combinations of these basis elements give
every coefficient, and the remaining variables are unrestricted unknowns.
A decision algorithm is a total computable Boolean function correct on all
polynomial codes. A Diophantine definition distinguishes one free coordinate
and quantifies existentially over the others.
Emil Jeřábek explained both coefficient elimination and the reduction to a
single equation in the MathOverflow comments.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_418320

open scoped NumberField

inductive Expr where
  | c : ℤ → Expr
  | x : ℕ → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | shift : ℕ → Expr → Expr

def Expr.code : Expr → ℕ
  | .c z => Nat.pair 0 (Encodable.encode z)
  | .x i => Nat.pair 1 i
  | .add p q => Nat.pair 2 (Nat.pair p.code q.code)
  | .mul p q => Nat.pair 3 (Nat.pair p.code q.code)
  | .shift n p => Nat.pair 4 (Nat.pair n p.code)

def Expr.eval {R : Type*} [CommRing R] : Expr → (ℕ → R) → R
  | .c z, _ => z
  | .x i, v => v i
  | .add p q, v => p.eval v + q.eval v
  | .mul p q, v => p.eval v * q.eval v
  | .shift n p, v => p.eval (fun i => v (n+i))

def joinVars {R : Type*} {g : ℕ} (b : Fin g → R) (u : ℕ → R) (i : ℕ) : R :=
  if h : i < g then b ⟨i,h⟩ else u (i-g)

def solvable {R : Type*} [CommRing R] {g : ℕ} (b : Fin g → R) (p : Expr) : Prop :=
  ∃ u, p.eval (joinVars b u) = 0

def hasAlgorithm {R : Type*} [CommRing R] {g : ℕ} (b : Fin g → R) : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧ ∀ p : Expr, d p.code = true ↔ solvable b p

def definesIntegers {R : Type*} [CommRing R] {g : ℕ} (b : Fin g → R) : Prop :=
  ∃ p : Expr, ∃ j : ℕ, ∀ a : R,
    (∃ u : ℕ → R, u j = a ∧ p.eval (joinVars b u) = 0) ↔ ∃ z : ℤ, (z : R) = a

theorem main : ∀ (K : Type*) [Field K] [NumberField K],
    let b := Module.finBasis ℤ (𝓞 K)
    let noParameters : Fin 0 → 𝓞 K := Fin.elim0
    (hasAlgorithm noParameters ↔ hasAlgorithm b) ∧
    (definesIntegers b → definesIntegers noParameters) := by
  sorry

end OMA.S_mo_418320

