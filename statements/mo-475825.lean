import Mathlib

namespace OMA.S_mo_475825

open scoped BigOperators

variable {n : ℕ} {K : Type} [Field K]
abbrev Coeff (n : ℕ) (K : Type) := Fin n → Fin n → K

def delta (i j : Fin n) : K := if i = j then 1 else 0

def tensorMul (m : Fin n → Coeff n K) (X Y : Coeff n K) (i j : Fin n) : K :=
  ∑ a, ∑ b, ∑ c, ∑ d, X a b * Y c d * m a c i * m b d j

def convolution (m D : Fin n → Coeff n K) (f g : Coeff n K) (a i : Fin n) : K :=
  ∑ b, ∑ c, ∑ p, ∑ q, D a b c * f b p * g c q * m p q i

def weakBialgebraLaws (m D : Fin n → Coeff n K) (u ε : Fin n → K) : Prop :=
  let U i j := ∑ a, u a * D a i j
  let εm a b := ∑ x, m a b x * ε x
  (∀ a i j k, (∑ p, D a p k * D p i j) = ∑ p, D a i p * D p j k) ∧
  (∀ a i, (∑ p, D a p i * ε p) = delta a i ∧
          (∑ p, D a i p * ε p) = delta a i) ∧
  (∀ a b i j, (∑ x, m a b x * D x i j) = tensorMul m (D a) (D b) i j) ∧
  (∀ i j k, (∑ p, U p k * D p i j) = (∑ p, ∑ q, U i p * U q k * m p q j) ∧
            (∑ p, U p k * D p i j) = (∑ p, ∑ q, U i p * U q k * m q p j)) ∧
  (∀ a b c, (∑ x, m a b x * εm x c) = (∑ p, ∑ q, D b p q * εm a p * εm q c) ∧
            (∑ x, m a b x * εm x c) = (∑ p, ∑ q, D b p q * εm a q * εm p c))

def antipodeLaws (m D : Fin n → Coeff n K) (u ε : Fin n → K) (S : Coeff n K) : Prop :=
  let U i j := ∑ a, u a * D a i j
  let εm a b := ∑ x, m a b x * ε x
  (∀ a i, convolution m D delta S a i = ∑ p, U p i * εm p a) ∧
  (∀ a i, convolution m D S delta a i = ∑ p, U i p * εm a p) ∧
  (∀ a i, convolution m D (convolution m D S delta) S a i = S a i)

def triangularLaws (m D : Fin n → Coeff n K) (u : Fin n → K) (R : Coeff n K) : Prop :=
  let U i j := ∑ a, u a * D a i j
  let flip (X : Coeff n K) i j := X j i
  let mul := tensorMul m
  (∀ i j, mul (mul (flip U) R) U i j = R i j) ∧
  (∀ i j, mul (mul U (flip R)) (flip U) i j = flip R i j) ∧
  (∀ a i j, mul (flip (D a)) R i j = mul R (D a) i j) ∧
  (∀ i j k, (∑ b, R i b * D b j k) = ∑ p, ∑ q, R p k * R q j * m p q i) ∧
  (∀ i j k, (∑ a, R a k * D a i j) = ∑ p, ∑ q, R i p * R j q * m p q k) ∧
  (∀ i j, mul R (flip R) i j = flip U i j ∧ mul (flip R) R i j = U i j)

theorem main : ∃ (K : Type) (_ : Field K) (H : Type) (_ : Ring H) (_ : Algebra K H),
    IsSemisimpleRing H ∧ ∃ (n : ℕ) (b : Module.Basis (Fin n) K H)
      (D : Fin n → Coeff n K) (ε : Fin n → K) (S : H ≃ₗ[K] H) (R : Coeff n K),
      let m i j k := b.repr (b i * b j) k
      let u i := b.repr 1 i
      weakBialgebraLaws m D u ε ∧
      antipodeLaws m D u ε (fun a i => b.repr (S (b a)) i) ∧
      triangularLaws m D u R ∧
      ∃ i j, (∑ a, u a * D a i j) ≠ u i * u j := by
  sorry

end OMA.S_mo_475825
