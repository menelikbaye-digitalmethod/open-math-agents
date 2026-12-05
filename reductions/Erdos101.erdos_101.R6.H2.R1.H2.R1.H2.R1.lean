import OMAReductions.R_Erdos101_erdos_101_R6_H2_R1_H2_R1

/-!
# Uniform three-halves-power bound for minimum-degree four-partite dual quadruple cores

The target is step `H2` of reduction `R6.H2.R1.H2.R1` of Erdős 101: a minimum-degree four-partite
dual quadruple core `R'` (every active dual line in each part lying in a linear number of
quadruples of `R'`, all four parts linear in `|A|`, with non-degenerate slope cross-ratios,
concurrency determinants, and pairwise-injective coordinates) can only be quadratic in `|A|` up to
an arbitrary threshold: `|R'| < η |A|²` for every `η > 0` once `|A|` is large.

The quadratic conclusion is the small-`η` end of a saving over the trivial count `|R'| ≤ |A|⁴`.
This reduction isolates the saving in a uniform three-halves-power form:

* `H1` — **uniform three-halves-power bound for four-partite cores**: there is a single constant
  `K > 0` such that every minimum-degree four-partite dual quadruple core satisfying the whole
  structural package (for *every* threshold `η > 0`) has `|R'|² ≤ K |A|³`, i.e.
  `|R'| ≤ √K · |A|^{3/2}`. This is the incidence-theoretic content: the non-degenerate projective
  slope cross-ratio structure and the minimum-degree condition force the core to be strictly
  subquadratic, uniformly in the threshold.
* `H2` — the elementary growth fact `K n³ < η² n⁴` for all sufficiently large `n`, i.e. the
  three-halves-power saving eventually beats any prescribed `η > 0`.

Given `H1` and `H2`, `main` proves the target: for a given `η > 0`, once `|A| ≥ N` we get
`|R'|² ≤ K |A|³ < η² |A|⁴`, hence `|R'| < η |A|²` since both sides are nonnegative.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1_H2_R1

open EuclideanGeometry

/-- **Uniform three-halves-power bound for four-partite dual quadruple cores.** There is `K > 0`
such that for every threshold `η > 0` and every minimum-degree four-partite dual quadruple core
with pairwise-injective coordinates, non-degenerate slope cross-ratios, concurrency determinants
and linear active-part sizes, the core has `|R'|² ≤ K |A|³`. -/
def H1 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ η : ℝ, 0 < η →
    ∀ (A A0 A1 A2 A3 : Finset ℝ²),
      A0 ⊆ A → A1 ⊆ A → A2 ⊆ A → A3 ⊆ A →
      Disjoint A0 A1 → Disjoint A0 A2 → Disjoint A0 A3 →
      Disjoint A1 A2 → Disjoint A1 A3 → Disjoint A2 A3 →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      ∀ R' : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        η * (A.card : ℝ) ≤ (R'.image Prod.fst).card →
        η * (A.card : ℝ) ≤ (R'.image (fun r => r.2.1)).card →
        η * (A.card : ℝ) ≤ (R'.image (fun r => r.2.2.1)).card →
        η * (A.card : ℝ) ≤ (R'.image (fun r => r.2.2.2)).card →
        (∀ a ∈ R'.image Prod.fst, (η / 4) * (A.card : ℝ) ≤ (R'.filter (fun r => r.1 = a)).card) →
        (∀ a ∈ R'.image (fun r => r.2.1),
          (η / 4) * (A.card : ℝ) ≤ (R'.filter (fun r => r.2.1 = a)).card) →
        (∀ a ∈ R'.image (fun r => r.2.2.1),
          (η / 4) * (A.card : ℝ) ≤ (R'.filter (fun r => r.2.2.1 = a)).card) →
        (∀ a ∈ R'.image (fun r => r.2.2.2),
          (η / 4) * (A.card : ℝ) ≤ (R'.filter (fun r => r.2.2.2 = a)).card) →
        (∀ r ∈ R', r.1 ∈ A0 ∧ r.2.1 ∈ A1 ∧ r.2.2.1 ∈ A2 ∧ r.2.2.2 ∈ A3 ∧
          ((r.2.2.1 0 - r.1 0) * (r.2.2.2 0 - r.2.1 0)) /
            ((r.2.2.1 0 - r.2.1 0) * (r.2.2.2 0 - r.1 0)) ≠ 0 ∧
          ((r.2.2.1 0 - r.1 0) * (r.2.2.2 0 - r.2.1 0)) /
            ((r.2.2.1 0 - r.2.1 0) * (r.2.2.2 0 - r.1 0)) ≠ 1 ∧
          (r.2.2.1 0 - r.1 0) * (r.2.2.2 1 - r.2.1 1) =
            (r.2.2.2 0 - r.2.1 0) * (r.2.2.1 1 - r.1 1) ∧
          ∃ q : ℝ², q 1 = r.1 0 * q 0 - r.1 1 ∧ q 1 = r.2.1 0 * q 0 - r.2.1 1 ∧
            q 1 = r.2.2.1 0 * q 0 - r.2.2.1 1 ∧ q 1 = r.2.2.2 0 * q 0 - r.2.2.2 1) →
        (∀ r ∈ R', ∀ s ∈ R', (r.1 = s.1 ∧ r.2.1 = s.2.1) ∨ (r.1 = s.1 ∧ r.2.2.1 = s.2.2.1) ∨
          (r.1 = s.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.1 = s.2.1 ∧ r.2.2.1 = s.2.2.1) ∨
          (r.2.1 = s.2.1 ∧ r.2.2.2 = s.2.2.2) ∨ (r.2.2.1 = s.2.2.1 ∧ r.2.2.2 = s.2.2.2) →
          r = s) →
        (R'.card : ℝ) ^ 2 ≤ K * (A.card : ℝ) ^ 3

/-- The growth fact behind the three-halves-power saving: for every `K > 0` and every `c > 0`
there is `N` such that `K n ^ 3 < c ^ 2 n ^ 4` for all `n ≥ N`. -/
def H2 : Prop :=
  ∀ K c : ℝ, 0 < K → 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K * (n : ℝ) ^ 3 < c ^ 2 * (n : ℝ) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1.H2 := by
  intro h1 h2 η hη
  obtain ⟨K, hKpos, hK⟩ := h1
  obtain ⟨N, hN⟩ := h2 K η hKpos hη
  refine ⟨max N 1, ?_⟩
  intro A A0 A1 A2 A3 hAcard h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hno5 R'
    ha1 ha2 ha3 ha4 hd1 hd2 hd3 hd4 hstruct hinj
  have hsq : (R'.card : ℝ) ^ 2 ≤ K * (A.card : ℝ) ^ 3 :=
    hK η hη A A0 A1 A2 A3 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 hno5 R'
      ha1 ha2 ha3 ha4 hd1 hd2 hd3 hd4 hstruct hinj
  have hn : N ≤ A.card := le_trans (le_max_left N 1) hAcard
  have hn1 : 1 ≤ A.card := le_trans (le_max_right N 1) hAcard
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  have hlt : K * (A.card : ℝ) ^ 3 < η ^ 2 * (A.card : ℝ) ^ 4 := hN A.card hn
  have hsq' : (R'.card : ℝ) ^ 2 < (η * (A.card : ℝ) ^ 2) ^ 2 := by
    nlinarith [hsq, hlt]
  by_contra hcon
  push_neg at hcon
  have hmono : (η * (A.card : ℝ) ^ 2) ^ 2 ≤ (R'.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcon 2
  linarith

end OMA.R_Erdos101_erdos_101_R6_H2_R1_H2_R1_H2_R1
