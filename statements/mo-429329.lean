import Mathlib

namespace OMA.S_mo_429329

abbrev Generator (n : ℕ) := Fin (n - 1)

def artinRelators (n : ℕ) : Set (FreeGroup (Generator n)) :=
  {w | ∃ i j : Generator n,
    let a := FreeGroup.of i
    let b := FreeGroup.of j
    (i.val + 2 ≤ j.val ∧ w = a * b * (b * a)⁻¹) ∨
    (i.val + 1 = j.val ∧ w = a * b * a * (b * a * b)⁻¹)}

abbrev BraidGroup (n : ℕ) := PresentedGroup (artinRelators n)
abbrev PairIndex (n : ℕ) := {s : Fin n × Fin n // s.1 < s.2}
abbrev Laurent (p : ℕ) := AddMonoidAlgebra (ZMod p) (ℤ × ℤ)
abbrev Matrices (n p : ℕ) := Matrix (PairIndex n) (PairIndex n) (Laurent p)

/-- A row entry of the basis vector with labels a < b, using zero-based labels. -/
noncomputable def basisEntry {n : ℕ} (p a b : ℕ) (r : PairIndex n) : Laurent p :=
  if r.val.1.val = a ∧ r.val.2.val = b then 1 else 0

/-- The matrix of the i-th Artin generator in the corrected Bigelow convention.
See Bigelow, Braid groups are linear, Theorem 4.1 and its sign correction,
as used by Ito and Wiest (2015), arXiv:1201.0957. -/
noncomputable def generatorMatrix {n : ℕ} (p : ℕ) (g : Generator n) : Matrices n p :=
  fun r s =>
    let i := g.val
    let j := s.val.1.val
    let k := s.val.2.val
    let q : Laurent p := AddMonoidAlgebra.single (1, 0) 1
    let t : Laurent p := AddMonoidAlgebra.single (0, 1) 1
    let e := fun a b => basisEntry p a b r
    if i + 1 = j then
      q * e i k + (q ^ 2 - q) * e i j + (1 - q) * e j k
    else if i = j ∧ i + 1 = k then
      -(t * q ^ 2) * e j k
    else if i = j then
      e (j + 1) k
    else if i + 1 = k then
      q * e j i + (1 - q) * e j k - (q ^ 2 - q) * t * e i k
    else if i = k then
      e j (k + 1)
    else
      e j k

/-- MathOverflow 429329. Is the Lawrence–Krammer–Bigelow representation
faithful over the two-variable Laurent polynomial ring modulo every prime? -/
theorem main :
    ∀ n p : ℕ, 0 < n → p.Prime →
      ∃ ρ : BraidGroup n →* (Matrices n p)ˣ,
        (∀ i : Generator n,
          ↑(ρ (PresentedGroup.of (rels := artinRelators n) i)) = generatorMatrix p i) ∧
        Function.Injective ρ := by
  sorry

end OMA.S_mo_429329
