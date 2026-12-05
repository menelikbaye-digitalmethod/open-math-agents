import FormalConjectures.Millennium.PvsNP
import Mathlib

/-!
# One-way functions and P versus NP

H1 is the one-way-function existence statement from the catalogue, with its
uniform inversion experiment and the three-field input encoding written out.
H2 turns polynomial-time decision for NP into a machine that finds preimages
on the entire image of each input length. A deterministic machine of that kind
has success probability one in the experiment with no random bits.

The classical search argument is described in Oded Goldreich, Computational
Complexity: A Conceptual Perspective, Theorem 2.6.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4

open ComplexityTheory Turing

/-- Existence of a polynomial-time one-way function against uniform probabilistic inverters. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  ∃ f : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime id id f) ∧
    ∀ (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (TM2ComputableInPolyTime enc id invert) →
      ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        (((Finset.univ.filter fun sample : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
          let y := f (List.ofFn sample.1)
          f (invert (n, y, List.ofFn sample.2)) = y).card : ℚ) /
          (2 : ℚ) ^ (n + coins.eval n)) < 1 / (n : ℚ) ^ k

/-- A decision algorithm for each NP language suffices for uniform inversion
on every image of a polynomial-time function, given the input length in unary. -/
def H2 : Prop :=
  (∀ L : DecisionProblem, L ∈ NP → IsPolyTime L) →
    ∀ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) →
      ∃ invert : ℕ × List Bool × List Bool → List Bool,
        Nonempty (TM2ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool =>
            List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some)
          id invert) ∧ ∀ (n : ℕ) (x : Fin n → Bool),
            f (invert (n, f (List.ofFn x), [])) = f (List.ofFn x)

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_ne_NP := by
  rintro ⟨f, hf, security⟩ search equalClasses
  have decideNP (L : DecisionProblem) (hL : L ∈ NP) : IsPolyTime L := by
    change L ∈ P
    rwa [equalClasses]
  obtain ⟨invert, hi, correct⟩ := search decideNP f hf
  obtain ⟨N, _, negligible⟩ := security invert 0 hi 0
  have bad := negligible N le_rfl
  have allSamples (z : (Fin N → Bool) × (Fin ((0 : Polynomial ℕ).eval N) → Bool)) :
      f (invert (N, f (List.ofFn z.1), List.ofFn z.2)) = f (List.ofFn z.1) := by
    have empty : List.ofFn z.2 = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [empty]
    exact correct N z.1
  rw [Finset.filter_true_of_mem (fun z _ => allSamples z)] at bad
  simp at bad

end OMA.R_ComplexityTheory_P_ne_NP_R4
