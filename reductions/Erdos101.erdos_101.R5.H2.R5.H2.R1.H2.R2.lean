import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1

-- Reduction Erdos101.erdos_101.R5.H2.R5.H2.R1.H2.R2 of step Erdos101.erdos_101.R5.H2.R5.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R5

/-- For each marked point, record the three companions on every incident
four-point line. A random three-coloring makes each triple rainbow with
probability 2/9, even when triples from different indices overlap. -/
def H1 : Prop :=
  ∀ (α ι : Type) (I : Finset ι) (F : ι → Finset (Finset α)) (D : ℕ),
    (∀ i ∈ I, D ≤ (F i).card) →
    (∀ i ∈ I, ∀ T ∈ F i, T.card = 3) →
    ∃ c : α → Fin 3, 2 * (I.card * D) ≤
      9 * ∑ i ∈ I, ((F i).filter (fun T => (T.image c).card = 3)).card

/-- Represent a line through a center by its set of companions. -/
def H2 : Prop :=
  ∀ (V : Finset ℝ²) (p : ℝ²), p ∈ V →
    let Ls := (four_lines_finite V).toFinset.filter (fun L => p ∈ L)
    let companions := fun L : AffineSubspace ℝ ℝ² =>
      (V.filter (fun x => x ∈ L)).erase p
    (Ls.image companions).card = Ls.card ∧
      ∀ T ∈ Ls.image companions, T.card = 3

/-- Uniform sparsity of rainbow companion triples at disjoint focal centers. -/
def H3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (V S : Finset ℝ²),
    N ≤ V.card → S ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ q₁ q₂ q₃ : ℝ², q₁ ∈ V → q₂ ∈ V → q₃ ∈ V →
      ¬ Collinear ℝ ({q₁, q₂, q₃} : Set ℝ²) →
      (∀ p ∈ S, p ∉ line[ℝ, q₁, q₂] ∧ p ∉ line[ℝ, q₂, q₃] ∧ p ∉ line[ℝ, q₃, q₁] ∧
        ∀ q ∈ ({q₁, q₂, q₃} : Finset ℝ²),
          line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (S : Set ℝ²).PairwiseDisjoint (fun p =>
        ({q₁, q₂, q₃} : Finset ℝ²).biUnion (fun q =>
          (V.filter (fun x => x ∈ line[ℝ, q, p])).erase q)) →
      ∀ c : ℝ² → Fin 3,
      (↑(∑ p ∈ S, ((((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).image
        (fun L => (V.filter (fun x => x ∈ L)).erase p)).filter
          (fun T => (T.image c).card = 3)).card) : ℝ) < δ * V.card ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1.H2 := by
  intro hcolor htrip hsparse ε hε
  obtain ⟨N, hN⟩ := hsparse (2 * ε ^ 2 / 9) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro V S D hn hSV h5 a b c ha hb hc habc hf hd hD _ hdeg
  let F := fun p : ℝ² => (((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).image
    (fun L => (V.filter (fun x => x ∈ L)).erase p))
  obtain ⟨col, hcol⟩ := hcolor _ _ S F D
    (fun p hp => (htrip V p (hSV hp)).1.symm ▸ (hdeg p hp).1)
    (fun p hp => (htrip V p (hSV hp)).2)
  have hu := hN V S ((le_max_left _ _).trans hn) hSV h5 a b c ha hb hc habc hf hd col
  have hl : 2 * ((S.card : ℝ) * D) ≤
      9 * (↑(∑ p ∈ S, ((F p).filter (fun T => (T.image col).card = 3)).card) : ℝ) := by
    exact_mod_cast hcol
  change (↑(∑ p ∈ S, ((F p).filter (fun T => (T.image col).card = 3)).card) : ℝ) < _ at hu
  by_contra! hlarge
  have hh := mul_le_mul hlarge hD (by positivity) (by positivity)
  nlinarith only [hh, hl, hu]

end OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2
