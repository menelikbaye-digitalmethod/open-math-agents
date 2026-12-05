import Mathlib

namespace OMA.S_mo_487472

def R (p : ℕ) [Fact p.Prime] (d : ZMod p) : Set (ZMod p) :=
  {x | x ^ 2 = d}

def S (p : ℕ) [Fact p.Prime] (d : ZMod p) (n : ℕ) (c : Fin n → ZMod p) : Set (ZMod p) :=
  {x0 | ∃ x : Fin n → ZMod p,
    ∀ i : Fin n, x i * x0 + c i * x i - c i * x0 - d = 0}

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (d : ZMod p) (n : ℕ) (c : Fin n → ZMod p),
      S p d n c = R p d ↔
        ∀ y : ZMod p, y ∉ R p d →
          ∃ i : Fin n, y = - c i ∧ (c i) ^ 2 ≠ d := by
  sorry

end OMA.S_mo_487472
