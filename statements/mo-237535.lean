import Mathlib

/-! Source: Artsem Zhuk, https://mathoverflow.net/questions/237535 (CC BY-SA).
The two weighted counts are obtained by Möbius inversion on the subspace lattice.
For a subspace U, elementary(a,k,U) is the k-th elementary symmetric polynomial
in the weights of its vectors, including the constant 1 when k = 0. -/

namespace OMA.S_mo_237535

open scoped Classical
noncomputable section

abbrev V (p n : ℕ) := Fin n → ZMod p
abbrev Spaces (p n : ℕ) := Submodule (ZMod p) (V p n)
noncomputable local instance spacesFintype (p n : ℕ) [Fact p.Prime] : Fintype (Spaces p n) :=
  Fintype.ofFinite _
noncomputable local instance spacesOrder (p n : ℕ) [Fact p.Prime] : LocallyFiniteOrder (Spaces p n) :=
  Fintype.toLocallyFiniteOrder

def independent {p n : ℕ} [Fact p.Prime] (s : Finset (V p n)) : Prop :=
  LinearIndependent (ZMod p) (fun x : s => (x : V p n))

def elementary {p n : ℕ} [Fact p.Prime] (a : V p n → ℂ) (k : ℕ) (U : Spaces p n) : ℂ :=
  ∑ s : Finset (V p n), if (s : Set (V p n)) ⊆ U ∧ s.card = k then ∏ v ∈ s, a v else 0

def invert {p n : ℕ} [Fact p.Prime] (a : V p n → ℂ) (k : ℕ) (W : Spaces p n) : ℂ :=
  ∑ U ∈ Finset.Iic W, IncidenceAlgebra.mu ℂ U W * elementary a k U

theorem main : ∀ (p n : ℕ) [Fact p.Prime] (a : V p n → ℂ),
    (∑ s : Finset (V p n), if independent s then ∏ v ∈ s, a v else 0) =
      ∑ W : Spaces p n, invert a (Module.finrank (ZMod p) W) W ∧
    (∑ s : Finset (V p n), if independent s ∧ s.card = n then ∏ v ∈ s, a v else 0) =
      invert a n ⊤ := by sorry

end
end OMA.S_mo_237535
