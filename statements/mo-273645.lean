import Mathlib
/-! # Splitting variety for bicyclic algebras
https://mathoverflow.net/questions/273645

Use the standard ordered monomial basis x^i y^j u^k v^l, with yx = ζxy
and vu = ζuv. The unknowns T are the images of these monomials; U gives
coordinates of the standard matrix units. -/
namespace OMA.S_mo_273645
abbrev N (p : ℕ) := Fin p × Fin p
abbrev I (p : ℕ) := N p × N p
abbrev M (p : ℕ) (F : Type*) := Matrix (N p) (N p) F
def addIdx {p : ℕ} [NeZero p] (s t : I p) : I p := s + t
def coeff {F : Type*} [Field F] {p : ℕ} (z a b c d : F) (s t : I p) : F :=
  z ^ (s.1.2.val * t.1.1.val + s.2.2.val * t.2.1.val) *
  a ^ ((s.1.1.val + t.1.1.val) / p) * b ^ ((s.1.2.val + t.1.2.val) / p) *
  c ^ ((s.2.1.val + t.2.1.val) / p) * d ^ ((s.2.2.val + t.2.2.val) / p)
theorem main : ∀ (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [NeZero p]
    (z : F) (_ : IsPrimitiveRoot z p) (a b c d : Fˣ)
    (A : Type*) [Ring A] [Algebra F A] (e : Module.Basis (I p) F A),
    (∀ s t, e s * e t = coeff z a b c d s t • e (addIdx s t)) →
    (Nonempty (A ≃ₐ[F] M p F) ↔ ∃ (T : I p → M p F) (U : I p → I p → F),
      (∀ s t, T s * T t = coeff z a b c d s t • T (addIdx s t)) ∧
      (∀ s t, ∑ i, (T s i.1 i.2 * U i t) = if s = t then 1 else 0) ∧
      (∀ i j : I p, ∑ s, (U i s * T s j.1 j.2) = if i = j then 1 else 0)) := by sorry
end OMA.S_mo_273645
