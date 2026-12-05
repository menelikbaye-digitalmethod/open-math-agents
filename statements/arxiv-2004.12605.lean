import Mathlib

/-!
# Commutator of a prime power when the commutator centralizes the base

Claudio Quadrelli, *Galois-theoretic features for 1-smooth pro-p groups*,
equation (3.2) in the proof of Proposition 3.5.
https://arxiv.org/abs/2004.12605

With the paper's right-conjugation convention, if the commutator of x and y
commutes with y, the commutator of x and the pth power of y is the pth power
of their commutator. Here t and z denote the same elements as in equation (3.2).
-/

namespace OMA.S_arxiv_2004_12605

def rightCommutator {G : Type*} [Group G] (x y : G) : G :=
  x⁻¹ * y⁻¹ * x * y

theorem main : ∀ {G : Type*} [Group G] (p : ℕ), p.Prime → ∀ (x y : G),
    let z := rightCommutator x y
    let t := y ^ p
    let conjugates := ((List.range p).map fun i => (y ^ i)⁻¹ * z * y ^ i).prod
    Commute z y → rightCommutator x t = conjugates ∧ conjugates = z ^ p := by
  sorry

end OMA.S_arxiv_2004_12605
