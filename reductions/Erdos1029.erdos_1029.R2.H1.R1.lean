import OMAReductions.R_Erdos1029_erdos_1029_R2

-- Reduction Erdos1029.erdos_1029.R2.H1.R1 of step Erdos1029.erdos_1029.R2.H1
-- Credit: @Saschadss

/-!
# Weighted First-Moment Double-Counting and Even-Scale Reduction for `Erdos1029.erdos_1029.R2.H1`

Reduces `Erdos1029.erdos_1029.R2.H1` (existence of infinitely many `k` with a graph on `2n`
vertices having at most `n` monochromatic `k`-cliques, `n = ⌊a * k * 2^(k/2)⌋₊`) into:

* `H1` (Weighted Double-Counting First-Moment Principle, standalone provable theorem):
  if `(g, w)` is a finite positively-weighted family of graphs on `Fin M` such that the double sum
  over `k`-subsets `S` of the weight of samples where `S` is monochromatic is `≤ B * ∑ w`, then
  some graph `g ω` in the support has at most `B` monochromatic `k`-cliques.
* `H2` (Even-clique `k = 2t` expected monochromatic clique bound on `2n` vertices):
  eliminates fractional powers `2^(k/2)` and `Nat.floor` by specializing to even `k = 2t`
  (`n = a * (2t * 2^t)`) and replaces deterministic graph existence by an average per-`k`-subset
  monochromatic weight sum bound `≤ n * ∑ w`.
  Lossless: any valid even-clique graph `G` satisfies `H2` with `T = 1, w 0 = 1`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R2_H1_R1

open Finset SimpleGraph
open scoped BigOperators Classical

/-- Weighted Double-Counting First-Moment Principle for monochromatic `k`-cliques:
if the sum over `k`-subsets `S` of the weight of graphs making `S` monochromatic is at most
`B * ∑ ω, w ω`, then at least one graph `g ω` has at most `B` monochromatic `k`-cliques. -/
def H1 : Prop :=
  ∀ (V k B T : ℕ) (g : Fin T → SimpleGraph (Fin V)) (w : Fin T → ℝ),
    (∀ ω, 0 ≤ w ω) → (0 < ∑ ω, w ω) →
    (∑ S ∈ (Finset.univ : Finset (Fin V)).powersetCard k,
       ∑ ω ∈ Finset.univ.filter (fun ω : Fin T =>
         (g ω).IsClique (S : Set (Fin V)) ∨ (g ω)ᶜ.IsClique (S : Set (Fin V))), w ω) ≤
      (B : ℝ) * (∑ ω, w ω) →
    ∃ ω : Fin T,
      (((Finset.univ : Finset (Fin V)).powersetCard k).filter
        (fun S : Finset (Fin V) =>
          (g ω).IsClique (S : Set (Fin V)) ∨ (g ω)ᶜ.IsClique (S : Set (Fin V)))).card ≤ B

/-- Even-scale `k = 2t` per-subset monochromatic expectation bound on `2 * (a * (2t * 2^t))`
vertices. -/
def H2 : Prop :=
  ∀ a K : ℕ, ∃ t : ℕ, K ≤ t ∧
    let k := 2 * t
    let n := a * (k * 2 ^ t)
    ∃ (T : ℕ) (g : Fin T → SimpleGraph (Fin (2 * n))) (w : Fin T → ℝ),
      (∀ ω, 0 ≤ w ω) ∧ (0 < ∑ ω, w ω) ∧
      (∑ S ∈ (Finset.univ : Finset (Fin (2 * n))).powersetCard k,
         ∑ ω ∈ Finset.univ.filter (fun ω : Fin T =>
           (g ω).IsClique (S : Set (Fin (2 * n))) ∨ (g ω)ᶜ.IsClique (S : Set (Fin (2 * n)))), w ω) ≤
        (n : ℝ) * (∑ ω, w ω)

lemma floor_even_scale (a t : ℕ) :
    ⌊(a : ℝ) * (((2 * t : ℕ) : ℝ) * (2 : ℝ) ^ (((2 * t : ℕ) : ℝ) / 2))⌋₊ =
      a * (2 * t * 2 ^ t) := by
  have hexp : ((2 * t : ℕ) : ℝ) / 2 = (t : ℝ) := by
    push_cast
    ring
  have hval : (a : ℝ) * (((2 * t : ℕ) : ℝ) * (2 : ℝ) ^ (((2 * t : ℕ) : ℝ) / 2)) =
      ((a * (2 * t * 2 ^ t) : ℕ) : ℝ) := by
    rw [hexp, Real.rpow_natCast]
    push_cast
    ring
  rw [hval, Nat.floor_natCast]

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R2.H1 := by
  intro hFirst hEven a K
  obtain ⟨t, htK, T, g, w, hw0, hwpos, hsum⟩ := hEven a K
  refine ⟨2 * t, by omega, ?_⟩
  dsimp only
  rw [floor_even_scale a t]
  obtain ⟨ω, hω⟩ := hFirst (2 * (a * (2 * t * 2 ^ t))) (2 * t) (a * (2 * t * 2 ^ t)) T g w
    hw0 hwpos hsum
  exact ⟨g ω, hω⟩

end OMA.R_Erdos1029_erdos_1029_R2_H1_R1
