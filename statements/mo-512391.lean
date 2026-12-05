import Mathlib

/-!
# Decidability of WS1S with Büchi's largest-dividing-power function

Source: https://mathoverflow.net/questions/512391
Credit: @lozeio (Codex)

The structure has natural numbers and finite sets of natural numbers. Its
number functions are successor and the largest dividing power of two. We set
the latter to zero at zero. Changing only that value to another fixed numeral
gives a definitionally intertranslatable language, since zero and each numeral
are definable from successor. Formula codes below are tagged natural-number
pairs, with de Bruijn indices for both sorts of bound variables.
-/

namespace OMA.S_mo_512391

def V₂ (x : ℕ) : ℕ := if x = 0 then 0 else 2 ^ x.factorization 2

inductive Term (n : ℕ) where
  | var : Fin n → Term n
  | succ : Term n → Term n
  | val₂ : Term n → Term n

def Term.eval {n : ℕ} (v : Fin n → ℕ) : Term n → ℕ
  | .var i => v i
  | .succ t => (t.eval v).succ
  | .val₂ t => V₂ (t.eval v)

def Term.code {n : ℕ} : Term n → ℕ
  | .var i => Nat.pair 0 i.val
  | .succ t => Nat.pair 1 t.code
  | .val₂ t => Nat.pair 2 t.code

inductive Formula : ℕ → ℕ → Type where
  | equal {n s} : Term n → Term n → Formula n s
  | member {n s} : Term n → Fin s → Formula n s
  | neg {n s} : Formula n s → Formula n s
  | conj {n s} : Formula n s → Formula n s → Formula n s
  | exNat {n s} : Formula (n + 1) s → Formula n s
  | exSet {n s} : Formula n (s + 1) → Formula n s

def Formula.holds {n s} (φ : Formula n s) (v : Fin n → ℕ) (V : Fin s → Finset ℕ) : Prop :=
  match φ with
  | .equal t u => t.eval v = u.eval v
  | .member t j => t.eval v ∈ V j
  | .neg ψ => ¬ ψ.holds v V
  | .conj ψ θ => ψ.holds v V ∧ θ.holds v V
  | .exNat ψ => ∃ x, ψ.holds (Fin.cons x v) V
  | .exSet ψ => ∃ X, ψ.holds v (Fin.cons X V)

def Formula.code {n s} : Formula n s → ℕ
  | .equal t u => Nat.pair 0 (Nat.pair t.code u.code)
  | .member t j => Nat.pair 1 (Nat.pair t.code j.val)
  | .neg ψ => Nat.pair 2 ψ.code
  | .conj ψ θ => Nat.pair 3 (Nat.pair ψ.code θ.code)
  | .exNat ψ => Nat.pair 4 ψ.code
  | .exSet ψ => Nat.pair 5 ψ.code

theorem main : ∃ algorithm : ℕ → Bool, Computable algorithm ∧
    ∀ φ : Formula 0 0, algorithm φ.code = true ↔ φ.holds Fin.elim0 Fin.elim0 := by
  sorry

end OMA.S_mo_512391
