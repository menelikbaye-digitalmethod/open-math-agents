import Mathlib

/-!
# Spectrum of the square-lattice toric code

Source: https://mathoverflow.net/questions/422750

A computational basis configuration assigns a bit to each horizontal and vertical
edge of the periodic square lattice. A star flips its four incident edge bits, and
a plaquette multiplies amplitudes by the sign of its four boundary bits.
The joint excitation labels are the two even subsets of the lattice, each with
four independent states. Thus energy -2N² + 2r has multiplicity four times the
number of pairs of even subsets whose sizes sum to r.
-/

namespace OMA.S_mo_422750

abbrev Site (N : ℕ) := ZMod N × ZMod N
abbrev Bits (N : ℕ) := Site N → ZMod 2
abbrev Config (N : ℕ) := Bits N × Bits N

def gradient {N : ℕ} (a : Bits N) : Config N :=
  (fun p => a p + a (p.1 + 1, p.2), fun p => a p + a (p.1, p.2 + 1))

def flux {N : ℕ} (x : Config N) : Bits N := fun p =>
  x.1 p + x.1 (p.1, p.2 + 1) + x.2 p + x.2 (p.1 + 1, p.2)

noncomputable def signBit (x : ZMod 2) : ℂ := if x = 0 then 1 else -1

noncomputable def hamiltonian {N : ℕ} [NeZero N] (ψ : Config N → ℂ) (x : Config N) : ℂ :=
  -(∑ v : Site N, ψ (x + gradient (Pi.single v 1))) -
    ∑ p : Site N, signBit (flux x p) * ψ x

abbrev EvenBits (N : ℕ) [NeZero N] := {a : Bits N // ∑ p, a p = 0}

def weight {N : ℕ} [NeZero N] (a : Bits N) : ℕ :=
  (Finset.univ.filter fun p => a p = 1).card

theorem main : ∀ (N : ℕ) [NeZero N], 2 ≤ N →
    ∃ b : Module.Basis (EvenBits N × EvenBits N × Fin 4) ℂ (Config N → ℂ),
      ∀ a f h x, hamiltonian (b (a,f,h)) x =
        (-2 * (N : ℂ) ^ 2 + 2 * ((weight a.val : ℂ) + weight f.val)) * b (a,f,h) x := by
  sorry

end OMA.S_mo_422750
