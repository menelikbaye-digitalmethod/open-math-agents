import Mathlib

/-! Source: https://mathoverflow.net/questions/292758 -/

namespace OMA.S_mo_292758

open Matrix

/-- The alternating form on one pair of coordinates. -/
def j (K : Type) [Ring K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; -1, 0]

/-- Quaternion conjugation in the split quaternion algebra M₂(K). -/
def quaternionConj {K : Type} [Ring K] (q : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  -(j K) * qᵀ * j K

/-- Quaternionic conjugate transpose. -/
def quaternionAdjoint {K : Type} [Ring K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) K)) :=
  Aᵀ.map quaternionConj

/-- The symplectic form in coordinates grouped into pairs. -/
def symplecticForm (K : Type) [Ring K] (n : ℕ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) K :=
  compRingEquiv (Fin n) (Fin 2) K (diagonal fun _ => j K)

/-- Flattening matrices over split quaternions identifies quaternionic unitary matrices with matrices preserving the standard alternating form. The construction works over every finite field, including characteristic two. -/
theorem main : ∀ (K : Type) [Field K] (n : ℕ)
  (A : Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) K)),
  let e := compRingEquiv (Fin n) (Fin 2) K
  let J := symplecticForm K n
  J * J = -1 ∧ (∀ i, J i i = 0) ∧ Jᵀ = -J ∧
    (A * quaternionAdjoint A = 1 ↔ e A * J * (e A)ᵀ = J) := by sorry

end OMA.S_mo_292758
