import Mathlib

/-!
# Socle monomials of strongly stable ideals in three variables

Joachim Jelisiejew, Ritvik Ramkumar, and Alessio Sammartano,
*The Hilbert scheme of points on a threefold: broken Gorenstein structures and linkage*,
Proposition 5.10.
https://arxiv.org/abs/2409.17009

Exponent vectors represent monomials in x, y, and z. A cofinite upward-closed
set represents a cofinite monomial ideal, and strong stability allows the
replacement of a variable factor by one with a smaller index. The last
standard monomial on each ray in the z direction is a socle monomial, and
every socle monomial occurs this way.
-/

namespace OMA.S_arxiv_2409_17009

abbrev Exponent := Fin 3 → ℕ

def mulVar (m : Exponent) (i : Fin 3) : Exponent :=
  m + Pi.single i 1

def zPower (m : Exponent) (γ : ℕ) : Exponent :=
  m + Pi.single 2 γ

def IsSocle (I : Set Exponent) (m : Exponent) : Prop :=
  m ∉ I ∧ ∀ i, mulVar m i ∈ I

theorem main : ∀ (I : Set Exponent), Iᶜ.Finite → IsUpperSet I →
    (∀ (m : Exponent) (i j : Fin 3),
      i < j → mulVar m j ∈ I → mulVar m i ∈ I) →
    (∀ m ∉ I, ∃ γ : ℕ, zPower m γ ∉ I ∧ (∀ δ, zPower m δ ∉ I → δ ≤ γ)) ∧
    (∀ m : Exponent, IsSocle I m ↔
      ∃ (m' : Exponent) (γ : ℕ), m' ∉ I ∧ zPower m' γ = m ∧ m ∉ I ∧
        ∀ δ, zPower m' δ ∉ I → δ ≤ γ) := by
  sorry

end OMA.S_arxiv_2409_17009
