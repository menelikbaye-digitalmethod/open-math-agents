import Mathlib

namespace OMA.S_mo_514107

def generated (r q : ℕ) : Subgroup (ZMod r)ˣ :=
  Subgroup.closure {u | ∃ p ∈ q.primeFactors, (u : ZMod r) = p}

noncomputable def divisorClasses (r q : ℕ) [NeZero r] : Finset (generated r q) := by
  classical
  letI := Fintype.ofFinite (generated r q)
  exact Finset.univ.filter fun x =>
    ∃ a ∈ q.divisors, (a : ZMod r) = ((x.val : (ZMod r)ˣ) : ZMod r)

theorem main : ∀ (r q : ℕ) [NeZero r], Odd r → 1 < q → q.Coprime r →
    (-1 : (ZMod r)ˣ) ∈ generated r q →
    Nat.card (generated r q) < 2 * (divisorClasses r q).card →
    0 < ((q^2).divisors.filter fun u : ℕ => (u : ZMod r) = -(q : ZMod r)).card := by sorry

end OMA.S_mo_514107
