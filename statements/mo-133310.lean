import Mathlib

namespace OMA.S_mo_133310

def sums {p : ℕ} (B C : Finset (ZMod p)) : Finset (ZMod p) :=
  (B ×ˢ C).image (fun t => t.1 + t.2)

def centers {p : ℕ} [NeZero p] (B U : Finset (ZMod p)) : Finset (ZMod p) :=
  Finset.univ.filter fun c => ∀ b ∈ B, b + c ∈ U

def distance {p : ℕ} (A S : Finset (ZMod p)) : ℕ :=
  (S \ A).card + (A \ S).card

theorem main : ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (r : ℕ),
    (∃ B C : Finset (ZMod p), 2 ≤ B.card ∧ 2 ≤ C.card ∧ distance A (sums B C) ≤ r) ↔
    ∃ E ∈ (Finset.univ \ A).powerset, E.card ≤ r ∧
      ∃ B ∈ (A ∪ E).powerset, 2 ≤ B.card ∧
        2 ≤ (centers B (A ∪ E)).card ∧
        E.card + (A \ sums B (centers B (A ∪ E))).card ≤ r := by sorry

end OMA.S_mo_133310
