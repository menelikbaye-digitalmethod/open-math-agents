import Mathlib
/-! # Tools for computing from group presentations
https://mathoverflow.net/questions/384114 -/
namespace OMA.S_mo_384114
abbrev F (n : ℕ) := FreeGroup (Fin n)
def conjugator (n k : ℕ) : F n := FreeGroup.mk ((Encodable.decode (α := List (Fin n × Bool)) k).getD [])
def stage {n : ℕ} (r : Finset (F n)) : ℕ → Finset (F n)
 | 0 => insert 1 r
 | k+1 => let s := stage r k; s ∪ s.image (fun x => x⁻¹) ∪ (s ×ˢ s).image (fun p => p.1*p.2) ∪ ((Finset.range (k+1)) ×ˢ s).image (fun p => conjugator n p.1 * p.2 * (conjugator n p.1)⁻¹)
def word {n} (a b : F n) (p : ℤ × ℤ) := a^p.1*b^p.2
def valIn {n} (r : Finset (F n)) (x : F n) := PresentedGroup.mk (r : Set (F n)) x
def hits {n : ℕ} (r extra : Finset (F n)) (a b : F n) (k : ℕ) : Finset (ℤ × ℤ) :=
 (((Finset.range (k+1)).image fun j => (Encodable.decode (α := ℤ × ℤ) j).getD (0,0)).filter fun p => p ≠ (0,0) ∧ word a b p ∈ stage (r ∪ extra) k)
theorem main : ∀ {n : ℕ} (r extra : Finset (F n)) (a b : F n)
 (h : Function.Injective (fun p => valIn r (word a b p)))
 (hc : Commute (valIn r a) (valIn r b)) (p : ℤ × ℤ),
 (∃ k, p ∈ hits r extra a b k) ↔ valIn (r ∪ extra) (word a b p) = 1 ∧ valIn r (word a b p) ≠ 1 := by sorry
end OMA.S_mo_384114
