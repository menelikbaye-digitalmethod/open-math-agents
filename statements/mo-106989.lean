import Mathlib
/-! # Which long-standing open problems follow immediately from the proof of the abc conjecture?
Fermat–Catalan finiteness conditional on ordinary abc.
https://mathoverflow.net/questions/106989 -/
namespace OMA.S_mo_106989
def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p
def ABC : Prop := ∀ e : ℝ, 0 < e → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a+b=c → (c:ℝ) ≤ K * ((rad a * rad b * rad c : ℕ):ℝ)^(1+e)
/-- A uniform box for all six coordinates is equivalent to finiteness. -/
theorem main : ABC → ∃ N : ℕ, ∀ x y z p q r : ℕ, 1<x → 1<y → 1<z → 0<p → 0<q → 0<r → (x^p).Coprime (y^q) → x^p+y^q=z^r → 1/(p:ℝ)+1/(q:ℝ)+1/(r:ℝ)<1 → x≤N ∧ y≤N ∧ z≤N ∧ p≤N ∧ q≤N ∧ r≤N := by sorry
end OMA.S_mo_106989
