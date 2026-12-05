import Mathlib
/-! # 3264 rational conics
https://mathoverflow.net/questions/264316

Finite-extension version, using the classical generic geometric count on a principal open of the coefficient space. -/
namespace OMA.S_mo_264316
abbrev C (k : Type*) := Fin 6 → k
abbrev P (k : Type*) := Fin 3 → k
def polar {k : Type*} [Field k] (a : C k) (x : P k) : P k := ![a 0*x 0+a 3*x 1+a 4*x 2, a 3*x 0+a 1*x 1+a 5*x 2, a 4*x 0+a 5*x 1+a 2*x 2]
def smooth {k : Type*} [Field k] (a : C k) := ∀ x, polar a x = 0 → x = 0
def same {k I : Type*} [Field k] (a b : I → k) := ∃ t : k, t ≠ 0 ∧ ∀ i, a i = t*b i
def contact {k : Type*} [Field k] (a b : C k) (x : P k) := x ≠ 0 ∧ (∑ i, x i * polar a x i) = 0 ∧ (∑ i, x i * polar b x i) = 0 ∧ same (polar a x) (polar b x)
def config {k : Type*} [Field k] (v : Fin 5 → C k) (s : Fin 3264 → C k) (p : Fin 3264 → Fin 5 → P k) := (∀ j, smooth (v j)) ∧ (∀ j l, j ≠ l → ¬same (v j) (v l)) ∧ (∀ i, smooth (s i)) ∧ (∀ i j, contact (s i) (v j) (p i j)) ∧ (∀ i l, i ≠ l → ¬same (s i) (s l)) ∧ ∀ a, smooth a → (∀ j, ∃ x, contact a (v j) x) → ∃ i, same a (s i)
theorem main : ∀ (F : Type) [Field F] [Infinite F] (h2 : (2:F) ≠ 0), let K := AlgebraicClosure F; ∀ D : MvPolynomial (Fin 5 × Fin 6) F, D ≠ 0 → (∀ v : Fin 5 → C K, MvPolynomial.eval₂ (algebraMap F K) (fun z => v z.1 z.2) D ≠ 0 → ∃ s p, config v s p) → ∃ (v : Fin 5 → C F) (L : IntermediateField F K), FiniteDimensional F L ∧ ∃ (s : Fin 3264 → C L) (p : Fin 3264 → Fin 5 → P L), config (fun j i => algebraMap F K (v j i)) (fun j i => (s j i : K)) (fun j l i => (p j l i : K)) := by sorry
end OMA.S_mo_264316
