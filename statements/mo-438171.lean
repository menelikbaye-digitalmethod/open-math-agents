import Mathlib
/-! # Compatible splitting of the identity of a projective simplicial toric variety
https://mathoverflow.net/questions/438171

We use character coordinates. Each maximal fan cone is specified by its list of
ray pairings on the character lattice; its affine ring has basis the characters
nonnegative on that list. The assertion works without projectivity or simpliciality.
The finite coefficient vector t m is the image of the character m on the torus
(extend inverse-Frobenius-semilinearly on coefficients over a perfect field).
-/
namespace OMA.S_mo_438171
abbrev M (n : ℕ) := Fin n → ℤ
def regular {n : ℕ} (C : Set (M n →+ ℤ)) (m : M n) : Prop := ∀ v ∈ C, 0 ≤ v m
noncomputable def compatible {n p : ℕ} (fan : Set (Set (M n →+ ℤ))) (k : Type*) [Field k] : Prop :=
  ∃ t : M n → M n →₀ k,
    (∀ m a b, t (m + p • a) (b + a) = t m b) ∧
    t 0 = Finsupp.single 0 1 ∧
    (∀ C ∈ fan, ∀ m, regular C m → ∀ b, t m b ≠ 0 → regular C b) ∧
    ∀ m, (t m).sum (fun _ c => c) = 1
/-- A lattice test: for every input exponent one output exponent must survive
all simultaneous translations into affine charts. -/
theorem main : ∀ (n p : ℕ), 0 < n → p.Prime → ∀ (k : Type*) [Field k] [CharP k p] [PerfectRing k p] (fan : Set (Set (M n →+ ℤ))),
    compatible (p := p) fan k ↔ ∀ m : M n, ∃ b : M n, ∀ a C, C ∈ fan → regular C (m + p • a) → regular C (b + a) := by sorry
end OMA.S_mo_438171
