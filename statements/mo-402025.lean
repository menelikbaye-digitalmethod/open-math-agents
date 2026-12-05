import Mathlib
/-! # Hecke algebras with modified braid relations
https://mathoverflow.net/questions/402025

A uniform scalar translation converts either skew braid law to the ordinary braid law when the translation parameter solves the indicated quadratic. -/
namespace OMA.S_mo_402025

def skew {A : Type*} [Ring A] (k x y : A) : Prop :=
  x*y*x - y*x*y + k*(y-x) = 0

theorem main : ∀ (R A : Type*) [CommRing R] [IsDomain R] [Ring A] [Algebra R A]
    (n : ℕ) (_ : 0 < n) (G : SimpleGraph (Fin n)) (q : R) (_ : q ≠ 1)
    (T : Fin n → A) (hQ : ∀ i, T i ^ 2 + algebraMap R A (1-q)*T i - algebraMap R A q = 0)
    (hN : ∀ i j, ¬ G.Adj i j → Commute (T i) (T j))
    (k c : R) (_ : k = 1-q ∨ k = -q) (_ : c^2 + c*(q-1) = -k),
    let S := fun i => T i + algebraMap R A c
    (∀ i, (T i + 1)*(T i - algebraMap R A q) = 0) ∧
    (∀ i j, ¬ G.Adj i j → Commute (S i) (S j)) ∧
    (∀ i j, G.Adj i j → (skew (algebraMap R A k) (T i) (T j) ↔
      S i*S j*S i = S j*S i*S j)) := by sorry
end OMA.S_mo_402025
