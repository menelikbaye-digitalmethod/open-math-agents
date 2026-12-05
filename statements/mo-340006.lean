import Mathlib

namespace OMA.S_mo_340006

def pairSums {p : ℕ} (A : Finset (ZMod p)) (v : ZMod p) : Finset (ZMod p) :=
  (A ×ˢ A).image fun (a,b) => v*a + b

def value {p m : ℕ} (v : ZMod p) (a : Fin m × Fin m) : ZMod p :=
  v * (a.1.val : ZMod p) + a.2.val

def intervalSums (p m : ℕ) (v : ZMod p) := Finset.univ.image (value (m := m) v)

def tripleSums (p m : ℕ) (v : ZMod p) : Finset (ZMod p) :=
  Finset.univ.image fun a : Fin m × Fin m × Fin m =>
    v^2 * a.1.val + v * a.2.1.val + a.2.2.val

theorem main : ∀ (p : ℕ) [Fact p.Prime] (v : ZMod p), v ≠ 0 →
    (∀ A : Finset (ZMod p), (pairSums A v).card = A.card^2 ↔
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ c → v*(a-c) ≠ d-b) ∧
    (v^3 = 1 → v ≠ 1 → ∀ m : ℕ, 0 < m → m^2 < p →
      m^2 ≤ 2 * (intervalSums p m v).card ∧
      (3*(m-1)^2 < p → (intervalSums p m v).card = m^2) ∧
      (tripleSums p m v).card ≤ (2*m-1)^2) := by sorry

end OMA.S_mo_340006
