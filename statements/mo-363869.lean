import Mathlib

/-!
# Compressed sensing for partitioning instead of recovery

Source: https://mathoverflow.net/questions/363869
Credit: @ogawa-tdu

We formalize the source's question about the *possibility* of a strict saving
in noiseless real linear measurements, with the support size known as in the
author's comment. We ask for a nontrivial sparse instance with at least two
active coordinates and room for two disjoint supports. The same decoder must
work for every signal in that instance. A coloring of *all* coordinates
encodes a partition, with one active coordinate of each color.
-/

namespace OMA.S_mo_363869

def ExactlySparse {d : ℕ} (k : ℕ) (x : Fin d → ℝ) : Prop :=
  (Function.support x).ncard = k

def AllowsPartition {d m : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) : Prop :=
  ∃ decode : (Fin m → ℝ) → Fin d → Fin k,
    ∀ x : Fin d → ℝ, ExactlySparse k x →
      ∀ c : Fin k, ∃! i : Fin d, x i ≠ 0 ∧ decode (A.mulVec x) i = c

def AllowsRecovery {d m : ℕ} (k : ℕ) (A : Matrix (Fin m) (Fin d) ℝ) : Prop :=
  Set.InjOn A.mulVec {x | ExactlySparse k x}

theorem main :
    ∃ k d m : ℕ, 2 ≤ k ∧ 2 * k ≤ d ∧ m < d ∧
      (∃ A : Matrix (Fin m) (Fin d) ℝ, AllowsPartition k A) ∧
      (∀ r : ℕ, r ≤ m → ∀ B : Matrix (Fin r) (Fin d) ℝ, ¬ AllowsRecovery k B) := by
  sorry

end OMA.S_mo_363869
