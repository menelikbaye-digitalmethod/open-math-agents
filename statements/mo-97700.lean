import Mathlib

/-!
# Leaping and diagnosing a Halton sequence

Source: https://mathoverflow.net/questions/97700/monte-carlo-sampling-high-dimensions-with-the-halton-sequence
Credit: @romechenko

A leaped sequence keeps the rows with indices r + Lk. The digit argument
also applies to fixed permutations of each position's digits that fix zero.
See Kocis and Whiten, "Computational Investigations of Low-Discrepancy Sequences".
-/

namespace OMA.S_mo_97700

open Filter
open scoped BigOperators Topology

def ValidDigitMaps {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ) : Prop :=
  ∀ i j, perm i j 0 = 0 ∧ Set.BijOn (perm i j) (Set.Iio (base i)) (Set.Iio (base i))

noncomputable def halton {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (n : ℕ) (i : Fin d) : ℝ :=
  ∑ j ∈ Finset.range (Nat.digits (base i) n).length,
    (perm i j (n / base i ^ j % base i) : ℝ) / (base i : ℝ) ^ (j + 1)

noncomputable def leaped {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (r L k : ℕ) : Fin d → ℝ :=
  halton base perm (r + L * k)

def InElementaryBox {d : ℕ} (base a e : Fin d → ℕ) (x : Fin d → ℝ) : Prop :=
  ∀ i, (a i : ℝ) / (base i : ℝ) ^ e i ≤ x i ∧
    x i < ((a i : ℝ) + 1) / (base i : ℝ) ^ e i

noncomputable def boxCount {d : ℕ} (x : ℕ → Fin d → ℝ) (N : ℕ) (t : Fin d → ℝ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun k => ∀ i, x k i < t i)).card

noncomputable def starDiscrepancy {d : ℕ} (x : ℕ → Fin d → ℝ) (N : ℕ) : ℝ :=
  sSup {δ : ℝ | ∃ t : Fin d → ℝ, (∀ i, t i ∈ Set.Icc 0 1) ∧
    δ = |(boxCount x N t : ℝ) / N - ∏ i, t i|}

noncomputable def ordinary {d : ℕ} (base : Fin d → ℕ) : ℕ → Fin d → ℝ :=
  leaped base (fun _ _ digit => digit) 1 1

theorem main :
    (∀ (d : ℕ) (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ) (r L : ℕ),
      (∀ i, 2 ≤ base i) → (∀ i j, i ≠ j → Nat.Coprime (base i) (base j)) →
      ValidDigitMaps base perm → 0 < L →
      ((∀ i, Nat.Coprime (base i) L) →
        (∀ (a e : Fin d → ℕ), (∀ i, a i < base i ^ e i) →
          let M := ∏ i, base i ^ e i
          ∃ c : Fin M, ∀ k : ℕ,
            InElementaryBox base a e (leaped base perm r L k) ↔ k % M = c.val) ∧
        (∀ (N : ℕ) (e : Fin d → ℕ), 0 < N →
          starDiscrepancy (leaped base perm r L) N ≤
            (∏ i, (1 + ((base i : ℝ) - 1) * e i)) / N +
              ∑ i, 1 / (base i : ℝ) ^ e i)) ∧
      (∀ i, ¬ Nat.Coprime (base i) L → ∀ N : ℕ, 0 < N →
        1 / (2 * (base i : ℝ)) ≤ starDiscrepancy (leaped base perm r L) N) ∧
      (Tendsto (starDiscrepancy (leaped base perm r L)) atTop (𝓝 0) ↔
        ∀ i, Nat.Coprime (base i) L)) ∧
    (∀ (d N : ℕ) (base : Fin d → ℕ) (i j : Fin d),
      (∀ k, 2 ≤ base k) → 0 < N → i ≠ j → N < base i → N < base j →
      (∀ k < N, (base i : ℝ) * ordinary base k i = (base j : ℝ) * ordinary base k j) ∧
      (1 / 4 : ℝ) - 1 / (2 * (N : ℝ)) ≤ starDiscrepancy (ordinary base) N) ∧
    (boxCount (ordinary (fun i : Fin 2 => if i = 0 then 41 else 43)) 500
      (fun i => if i = 0 then 3 / 4 else 2 / 5) = 190) ∧
    (boxCount (ordinary (fun i : Fin 2 => if i = 0 then 59 else 61)) 1000
      (fun i => if i = 0 then 7 / 10 else 3 / 10) = 297) := by
  sorry

end OMA.S_mo_97700
