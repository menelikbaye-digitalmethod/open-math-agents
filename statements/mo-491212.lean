import Mathlib

/-!
# Sampling finite preorders

Source: https://mathoverflow.net/questions/491212
Credit: @romechenko

Choose a middle layer of size b with weight proportional to
choose(n,b) * 2^(n-b) * 2^(b*(n-b)). Choose the middle vertices uniformly,
assign the other vertices independently to the bottom or top, and use
independent fair bits for the possible edges between adjacent layers.
All bottom-to-top pairs are comparable. The law is asymptotically
uniform on preorders in total variation. The exact count also follows
by choosing the partition into equivalence classes and then a partial
order on its blocks.
-/

namespace OMA.S_mo_491212

open Filter
open scoped BigOperators

abbrev Rel (n : ℕ) := Fin n → Fin n → Bool

def IsPreorder {n : ℕ} (R : Rel n) : Prop :=
  (∀ x, R x x = true) ∧
  ∀ x y z, R x y = true → R y z = true → R x z = true

def IsPartialOrder {n : ℕ} (R : Rel n) : Prop :=
  IsPreorder R ∧ ∀ x y, R x y = true → R y x = true → x = y

noncomputable def preorderCount (n : ℕ) : ℕ :=
  Nat.card {R : Rel n // IsPreorder R}

noncomputable def partialOrderCount (n : ℕ) : ℕ :=
  Nat.card {R : Rel n // IsPartialOrder R}

abbrev Layering (n : ℕ) := Fin n → Fin 3

def optionalPairs {n : ℕ} (L : Layering n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun xy => (L xy.1).val + 1 = (L xy.2).val

def relationFromLayers {n : ℕ} (L : Layering n)
    (S : Finset (Fin n × Fin n)) : Rel n :=
  fun x y => decide (x = y ∨ ((L x).val = 0 ∧ (L y).val = 2) ∨ (x,y) ∈ S)

def normalizer (n : ℕ) : ℕ :=
  ∑ b ∈ Finset.range (n + 1), n.choose b * 2 ^ (n - b) * 2 ^ (b * (n - b))

noncomputable def samplingMass {n : ℕ} (R : Rel n) : ℝ := by
  classical
  exact (∑ L : Layering n,
      (((optionalPairs L).powerset.filter fun S => relationFromLayers L S = R).card : ℝ)) /
    (normalizer n : ℝ)

noncomputable def uniformMass {n : ℕ} (R : Rel n) : ℝ := by
  classical
  exact if IsPreorder R then (preorderCount n : ℝ)⁻¹ else 0

noncomputable def totalVariation (n : ℕ) : ℝ :=
  (∑ R : Rel n, |samplingMass R - uniformMass R|) / 2

theorem main :
    (∀ n : ℕ, preorderCount n =
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * partialOrderCount k) ∧
    (∀ n : ℕ, (∑ R : Rel n, samplingMass R) = 1) ∧
    Tendsto totalVariation atTop (nhds 0) := by
  sorry

end OMA.S_mo_491212
