import Mathlib

namespace OMA.S_oeis_a194894

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def bracket {R : Type*} [CommRing R] (A B : Mat R) := A*B-B*A

def cycle {R : Type*} [CommRing R] (A B C : Mat R) : Prop :=
  bracket A B=C ∧ bracket B C=A ∧ bracket C A=B

def first {R : Type*} [CommRing R] (A : Mat R) : Prop :=
  ∃ B C : Mat R, cycle A B C ∧ A≠B ∧ B≠C ∧ C≠A

/-- Number of distinct first matrices, not the ordered-triple count. -/
noncomputable def b (n : ℕ) := Nat.card {A : Mat (ZMod n) // first A}

def Statement : Prop :=
  (∀ e : ℕ, b (2^e)=0) ∧
  (∀ m e : ℕ, b (m*2^e)=b m) ∧
  (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → b (m*n)=b m+b n+b m*b n) ∧
  (∀ p : ℕ, p.Prime → p≠2 → b p = if p%4=1 then p*(p+1) else p*(p-1)) ∧
  (∀ p e : ℕ, p.Prime → p≠2 → 0 < e → b (p^e)=b p*p^(2*(e-1))) ∧
  (∀ p e : ℕ, p.Prime → p≠2 → 0 < e → ∀ A : Mat (ZMod (p^e)), first A ↔
    Matrix.trace A=0 ∧ 4*Matrix.det A=1) ∧
  (b 43=1806 ∧ b 53=2862)

theorem main : Statement := by sorry
end OMA.S_oeis_a194894
