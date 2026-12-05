import Mathlib

/-! # What is μ-approximability in Loeb measure?
https://mathoverflow.net/questions/277310

We use the sequence presentation of a hyperfinite interval: points are represented by
sequences `x n ∈ {0,...,n}`, and internal sets by sequences of finite subsets.
Membership and equality to a standard point are interpreted modulo the hyperfilter. -/

namespace OMA.S_mo_277310
open Filter

noncomputable abbrev U : Filter ℕ := (↑(Filter.hyperfilter ℕ))
abbrev Point := (n : ℕ) → Fin (n + 1)
abbrev Internal := (n : ℕ) → Finset (Fin (n + 1))

def stdPoint (k n : ℕ) : Fin (n + 1) :=
  ⟨min k n, Nat.lt_succ_of_le (min_le_right _ _)⟩

def standardPoints : Set Point :=
  {x | ∃ k : ℕ, ∀ᶠ n in U, x n = stdPoint k n}

def carrier (A : Internal) : Set Point :=
  {x | ∀ᶠ n in U, x n ∈ A n}

noncomputable def μ (A : Internal) : Hyperreal :=
  Hyperreal.ofSeq (fun n => ((A n).card : ℝ) / (n + 1 : ℝ))

def bracket (C : Set Point) (ε : Hyperreal) : Prop :=
  ∃ A B : Internal, carrier A ⊆ C ∧ C ⊆ carrier B ∧
    μ (fun n => B n \ A n) < ε

noncomputable def infinitesimal : Hyperreal :=
  Hyperreal.ofSeq (fun n => (1 : ℝ) / (n + 1 : ℝ))

theorem main :
    (∀ ε : ℝ, 0 < ε → bracket standardPoints (Hyperreal.ofReal ε)) ∧
      ¬ (∀ ε : Hyperreal, 0 < ε → bracket standardPoints ε) := by sorry

end OMA.S_mo_277310
