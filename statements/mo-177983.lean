import Mathlib

/-! # Components of a Fiber Product
https://mathoverflow.net/questions/177983 -/
namespace OMA.S_mo_177983
open MvPolynomial

def f {R : Type} [CommRing R] (a b : R) : R × R := (a, a*b)
def g {R : Type} [CommRing R] (c d : R) : R × R := (c*d, d)
noncomputable def ev {K : Type} [Field K] (z : K × K) := eval (fun i : Bool => if i then z.1 else z.2)
def dominant {K : Type} [Field K] (h : K → K → K × K) := ∀ p : MvPolynomial Bool K, (∀ a b, ev (h a b) p = 0) → p = 0

/-- Prime ideals over the two fiber equations describe irreducible closed subsets; inclusion in the origin ideal means that the subset contains the origin. -/
theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
  dominant (@f K _) ∧ dominant (@g K _) ∧ f (0:K) 0 = g 0 0 ∧
  (∀ s t : K, ∃ a b c d : K,
    f (TrivSqZeroExt.inr a : TrivSqZeroExt K K) (.inr b) + g (.inr c) (.inr d) = (.inr s, .inr t)) ∧
  (let a : MvPolynomial (Fin 4) K := X 0; let b := (X 1 : MvPolynomial (Fin 4) K); let c := (X 2 : MvPolynomial (Fin 4) K); let d := (X 3 : MvPolynomial (Fin 4) K);
   ∀ P : Ideal (MvPolynomial (Fin 4) K), P.IsPrime → (f a b).1 - (g c d).1 ∈ P → (f a b).2 - (g c d).2 ∈ P → P ≤ RingHom.ker (eval (fun _ => (0:K))) → (f a b).1 ∈ P ∧ (f a b).2 ∈ P) := by sorry
end OMA.S_mo_177983
