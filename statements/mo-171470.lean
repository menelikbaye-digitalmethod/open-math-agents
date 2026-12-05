import Mathlib
/-! # Can the affine sieve be used to sieve for k-free values?
https://mathoverflow.net/questions/171470

Transfer of an affine-sieve saturation bound (prime factors counted with multiplicity) to a power-free saturation bound. Zariski density in the orbit closure is expressed by testing vanishing polynomials. -/
namespace OMA.S_mo_171470
abbrev G (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℤ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n × Fin n) ℤ
noncomputable def val {n} (f : Poly n) (x : G n) : ℤ := MvPolynomial.eval (fun ij => x.val ij.1 ij.2) f
def denseIn {n} (s t : Set (G n)) := ∀ h : Poly n, (∀ x ∈ s, val h x = 0) → ∀ x ∈ t, val h x = 0

theorem main : ∀ (n : ℕ) (L : Subgroup (G n)) (b : G n) (f : Poly n) (r : ℕ), 0 < r →
  let O := (fun x => b * x) '' (L : Set (G n))
  denseIn {x ∈ O | val f x ≠ 0 ∧ (val f x).natAbs.primeFactorsList.length ≤ r} O →
  ∃ k, 2 ≤ k ∧ k ≤ r+1 ∧ denseIn {x ∈ O | ∀ p : ℕ, p.Prime → ¬ p^k ∣ (val f x).natAbs} O := by sorry
end OMA.S_mo_171470
