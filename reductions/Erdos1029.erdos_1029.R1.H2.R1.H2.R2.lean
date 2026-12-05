import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1

-- Reduction Erdos1029.erdos_1029.R1.H2.R1.H2.R2 of step Erdos1029.erdos_1029.R1.H2.R1.H2
-- Credit: @Saschadss

/-!
# First-Moment / Per-Subset Double-Counting Alteration Reduction for `k = 4s + 2` (Erdős Problem 1029)

Reduces `Erdos1029.erdos_1029.R1.H2.R1.H2` (general asymmetric-LLL weighted Ramsey graph
distributions for `k = 4s + 2`) to a pure first-moment per-`k`-subset monochromatic probability
bound, eliminating all dependency graphs `Γ`, slack parameters `x`, and conditional LLL bounds:

* `H1` (Weighted Double-Counting + Markov Concentration for `k`-uniform bad-set systems,
  standalone provable theorem): if the weighted sum over all `k`-subsets `S` of the weight of
  samples containing `S ∈ B ω` is strictly less than `(m + 1) * ∑ w`, then the bad-count event
  `{ω | m < (B ω).card}` has probability strictly less than `1`.
* `H2` (Per-`k`-subset monochromatic probability bound on `n + m` vertices for `k = 4s + 2`):
  existence of a weighted finite graph family `(g, w)` on `Fin (n + m)` whose sum of marginal
  monochromatic `k`-clique probabilities is strictly below `m + 1`.
  Lossless: any Ramsey graph on `Fin n` satisfies this with `m = 0, M = 1, w 0 = 1, B 0 = ∅`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2

open SimpleGraph Finset
open scoped BigOperators

/-- Weighted Double-Counting + Markov Concentration for `k`-uniform bad-set systems:
if `B ω` consists of `k`-element subsets of `Fin N` and
`∑_{|S|=k} ∑_{ω : S ∈ B ω} w ω < (m + 1) * ∑_ω w ω`, then there exists `p ∈ [0, 1)` such that
`∑_{ω : m < (B ω).card} w ω ≤ p * ∑_ω w ω`. -/
def H1 : Prop :=
  ∀ (N k m M : ℕ) (w : Fin M → ℝ) (B : Fin M → Finset (Finset (Fin N))),
    (∀ ω, 0 ≤ w ω) → (0 < ∑ ω, w ω) →
    (∀ ω, ∀ S ∈ B ω, S.card = k) →
    (∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
       ∑ ω ∈ Finset.univ.filter (fun ω => S ∈ B ω), w ω) <
      ((m + 1 : ℕ) : ℝ) * (∑ ω, w ω) →
    ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧
      (∑ ω ∈ Finset.univ.filter (fun ω => m < (B ω).card), w ω) ≤
        p * (∑ ω, w ω)

/-- Per-`k`-subset monochromatic probability bound on `n + m` vertices for `k = 4s + 2`:
for every `a` and all sufficiently large `s`, letting `k = 4s + 2` and `n = a * k * 2^(2s + 1)`,
there exist `m, M`, a weighted graph family `(g, w)` on `Fin (n + m)`, and `k`-uniform covers
`B ω` of all monochromatic `k`-cliques of `g ω` with total expected count strictly below `m + 1`. -/
def H2 : Prop :=
  ∀ a : ℕ, ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
    let k := 2 * (2 * s + 1)
    let n := a * (k * 2 ^ (2 * s + 1))
    ∃ (m M : ℕ) (g : Fin M → SimpleGraph (Fin (n + m))) (w : Fin M → ℝ)
      (B : Fin M → Finset (Finset (Fin (n + m)))),
      (∀ ω, 0 ≤ w ω) ∧ (0 < ∑ ω, w ω) ∧
      (∀ ω, ∀ S ∈ B ω, S.card = k) ∧
      (∀ ω, ∀ S : Finset (Fin (n + m)),
        ((g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S) → S ∈ B ω) ∧
      (∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard k,
         ∑ ω ∈ Finset.univ.filter (fun ω => S ∈ B ω), w ω) <
        ((m + 1 : ℕ) : ℝ) * (∑ ω, w ω)

lemma fin1_eq_empty_of_not_mem {i : Fin 1} {S : Finset (Fin 1)} (hiS : i ∉ S) : S = ∅ := by
  ext j
  simp only [Finset.notMem_empty, iff_false]
  intro hj
  exact hiS (Subsingleton.elim j i ▸ hj)

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R1_H2_R1.H2 := by
  intro hMarkov hExp a
  obtain ⟨N, hN⟩ := hExp a
  refine ⟨N, fun s hs => ?_⟩
  let k := 2 * (2 * s + 1)
  let n := a * (k * 2 ^ (2 * s + 1))
  obtain ⟨m, M, g, w, B, hw0, hwpos, hunif, hcov, hsum⟩ := hN s hs
  obtain ⟨p, hp0, hp1, hbad⟩ := hMarkov (n + m) k m M w B hw0 hwpos hunif hsum
  refine ⟨m, M, 1, g, w, Finset.univ,
    (fun _ => Finset.univ.filter (fun ω => m < (B ω).card)),
    (fun _ => ∅), (fun _ => p), (fun _ => p),
    hw0, hwpos, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact Finset.empty_subset _
  · intro _ _
    exact ⟨hp0, hp1⟩
  · intro _ _
    simp
  · intro i _ S _ hiS _
    have hS : S = ∅ := fin1_eq_empty_of_not_mem hiS
    subst hS
    simpa using hbad
  · intro ω havoid
    have hnot : ω ∉ Finset.univ.filter (fun ω => m < (B ω).card) :=
      havoid (0 : Fin 1) (Finset.mem_univ _)
    have hle : (B ω).card ≤ m := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    have hsub : {S : Finset (Fin (n + m)) | (g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S} ⊆
        (B ω : Set (Finset (Fin (n + m)))) := by
      intro S hS
      exact Finset.mem_coe.mpr (hcov ω S hS)
    calc
      {S : Finset (Fin (n + m)) | (g ω).IsNClique k S ∨ (g ω)ᶜ.IsNClique k S}.ncard
          ≤ (B ω : Set (Finset (Fin (n + m)))).ncard :=
        Set.ncard_le_ncard hsub (B ω).finite_toSet
      _ = (B ω).card := Set.ncard_coe_finset (B ω)
      _ ≤ m := hle

end OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2
