import Mathlib
/-! # Norm of a (1,1) form on a Kähler manifold
https://mathoverflow.net/questions/421838

Pointwise in a complex coordinate coframe, using the complex-bilinear extension of the Riemannian pairing (the inner product on real forms). `H i j` is the inverse metric component g^{i j̄}. The exterior metric on alternating covariant two-tensors is the full contraction divided by 2!.
-/
namespace OMA.S_mo_421838
open scoped ComplexOrder
abbrev Slots (n : ℕ) := Fin n ⊕ Fin n
variable {n : ℕ}
def dz (i : Fin n) : Slots n → ℂ := Sum.elim (fun j => if i = j then 1 else 0) (fun _ => 0)
def dbar (i : Fin n) : Slots n → ℂ := Sum.elim (fun _ => 0) (fun j => if i = j then 1 else 0)
def wedge (u v : Slots n → ℂ) (a b : Slots n) := u a * v b - u b * v a
noncomputable def form (A : Matrix (Fin n) (Fin n) ℂ) (a b : Slots n) : ℂ := ∑ i, ∑ j, Complex.I * A i j * wedge (dz i) (dbar j) a b
def cometric (H : Matrix (Fin n) (Fin n) ℂ) : Slots n → Slots n → ℂ
  | .inl i, .inr j => H i j
  | .inr j, .inl i => H i j
  | _, _ => 0
noncomputable def exteriorPair (H : Matrix (Fin n) (Fin n) ℂ) (X Y : Slots n → Slots n → ℂ) : ℂ := (∑ a, ∑ b, ∑ c, ∑ d, cometric H a c * cometric H b d * X a b * Y c d) / 2

theorem main : ∀ (n : ℕ) (H A B : Matrix (Fin n) (Fin n) ℂ), H.PosDef →
  exteriorPair H (form A) (form B) = ∑ i, ∑ j, ∑ d, ∑ k, H i d * H k j * A i j * B k d := by sorry
end OMA.S_mo_421838
