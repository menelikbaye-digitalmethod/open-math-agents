import Mathlib

/-! Atomicity of finite-rank torsion-free monoid algebras over characteristic-zero fields.
Felix Gotti and Henrick Rabinovitz, https://arxiv.org/abs/2310.18712 -/

namespace OMA.S_arxiv_2310_18712

def AddAtom {M : Type*} [AddCommMonoid M] (x : M) : Prop :=
  ¬ IsAddUnit x ∧ ∀ a b : M, a + b = x → IsAddUnit a ∨ IsAddUnit b

def AddAtomic (M : Type*) [AddCommMonoid M] : Prop :=
  ∀ x : M, IsAddUnit x ∨ x ∈ AddSubmonoid.closure {a : M | AddAtom a}

def AtomicDomain (R : Type*) [CommRing R] : Prop :=
  ∀ x : R, x ≠ 0 → IsUnit x ∨ ∃ s : Multiset R, (∀ a ∈ s, Irreducible a) ∧ s.prod = x

/-- A cancellative commutative monoid is torsion-free and has finite rank exactly
when it embeds additively in some finite-dimensional rational vector space. -/
theorem main : ∀ (M : Type) [AddCommMonoid M],
    (∃ (d : ℕ) (ι : M →+ (Fin d → ℚ)), Function.Injective ι) → AddAtomic M →
    ∀ (F : Type) [Field F] [CharZero F], AtomicDomain (AddMonoidAlgebra F M) := by
  sorry

end OMA.S_arxiv_2310_18712
