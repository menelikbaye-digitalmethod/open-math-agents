import Mathlib

namespace OMA.S_arxiv_1801_02369

/-- The odd differential of the elementary factorization with factors u and v. -/
def differential {R : Type} [Zero R] (u v : R) : Matrix (Fin 2) (Fin 2) R :=
  !![0, v; u, 0]

/-- The identity is null-homotopic when it is the differential of an odd endomorphism. -/
def IsContractible {R : Type} [CommRing R] (u v : R) : Prop :=
  ∃ h : Matrix (Fin 2) (Fin 2) R, h 0 0 = 0 ∧ h 1 1 = 0 ∧
    differential u v * h + h * differential u v = 1

/--
Dmitry Doryn, Calin Iuliu Lazaroiu, and Mehdi Tavakol,
*Elementary matrix factorizations over Bézout domains*, Corollary 2.11
(https://arxiv.org/abs/1801.02369).

The elementary factorization of nonzero W with W = uv is zero in the
homotopy category exactly when its factors generate the unit ideal.
-/
theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsBezout R] (W u v : R),
    W ≠ 0 → u * v = W →
    (IsContractible u v ↔ IsCoprime u v) := by sorry

end OMA.S_arxiv_1801_02369
