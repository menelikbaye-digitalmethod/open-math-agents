import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4

/-!
Three parallel cuts divide the plane into four open strips. A dense set of marked
points of high four-point-line degree gives a quadratic number of distinct lines
by double counting. Projecting in a direction that separates the points lets
ordered hypergraph extraction select common cuts for a quadratic subfamily.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5

/-- Extraction in an ordered linear four-uniform hypergraph. Partition the vertex
order into equally sized consecutive blocks. Edges repeating a block can be charged
to distinct within-block pairs. Among the surviving edges, pigeonhole their four
block indices and place cuts between the selected blocks. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ (P B : Type) (V : Finset P) (A : Finset B) (I : B → P → Prop) (u : P → ℝ),
      N ≤ V.card → Set.InjOn u (V : Set P) →
      (∀ L ∈ A, (V.filter (I L)).card = 4) →
      (∀ p ∈ V, ∀ q ∈ V, p ≠ q → ∀ L ∈ A, ∀ M ∈ A,
        I L p → I L q → I M p → I M q → L = M) →
      δ * (V.card : ℝ) ^ 2 ≤ A.card →
      ∃ a b d : ℝ, a < b ∧ b < d ∧ ε * (V.card : ℝ) ^ 2 ≤
        ((A.filter fun L => ∀ J ∈ [Set.Iio a, Set.Ioo a b, Set.Ioo b d, Set.Ioi d],
          ∃ p ∈ V, I L p ∧ u p ∈ J).card : ℝ)

/-- The geometric case with one incident point in each of four parallel open strips.
The three cuts are common to the whole family of lines. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ t a b d : ℝ, a < b → b < d →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∀ J ∈ [Set.Iio a, Set.Ioo a b, Set.Ioo b d, Set.Ioi d],
          ∃ p ∈ V, p ∈ L ∧ p 0 + t * p 1 ∈ J) →
      (A.card : ℝ) < ε * (V.card : ℝ) ^ 2

lemma separating_projection (V : Finset ℝ²) :
    ∃ t : ℝ, Set.InjOn (fun p : ℝ² => p 0 + t * p 1) (V : Set ℝ²) := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((V ×ˢ V).image
    (fun z : ℝ² × ℝ² => (z.2 0 - z.1 0) / (z.1 1 - z.2 1)))
  refine ⟨t, fun p hp q hq he => ?_⟩
  change p 0 + t * p 1 = q 0 + t * q 1 at he
  by_cases hy : p 1 = q 1
  · rw [hy] at he
    ext i
    fin_cases i
    · exact add_right_cancel he
    · exact hy
  · exfalso
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr hy)).mpr (by linarith)

/-- Count marked incidences in both directions. Each four-point line contributes
at most four incidences, even when the marked set contains all four points. -/
lemma line_density {c : ℝ} (hc : 0 < c) {V W : Finset ℝ²} (hWV : W ⊆ V)
    (hsize : c * (V.card : ℝ) ≤ W.card)
    (hdeg : ∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), c * (V.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) ∧
      (c ^ 2 / 4) * (V.card : ℝ) ^ 2 ≤ A.card := by
  let A := (four_lines_finite V).toFinset
  have hA (L) : L ∈ A ↔ L ∈ linesWithPointsFor 4 (V : Set ℝ²) := Set.Finite.mem_toFinset _
  refine ⟨A, fun L hL => (hA L).mp hL, ?_⟩
  have lower (p) (hp : p ∈ W) : c * (V.card : ℝ) ≤
      ((A.filter fun L => p ∈ L).card : ℝ) := by
    obtain ⟨F, hF, hinc⟩ := hdeg p hp
    apply hF.trans
    exact_mod_cast Finset.card_le_card (show F ⊆ A.filter (fun L => p ∈ L) from
      fun L hL => Finset.mem_filter.mpr ⟨(hA L).mpr (hinc L hL).2, (hinc L hL).1⟩)
  have upper (L) (hL : L ∈ A) : (W.filter fun p => p ∈ L).card ≤ 4 := by
    rw [← four_points ((hA L).mp hL)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ hWV)
  have count : (∑ p ∈ W, (A.filter fun L => p ∈ L).card) =
      ∑ L ∈ A, (W.filter fun p => p ∈ L).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
  have bound : (∑ p ∈ W, (A.filter fun L => p ∈ L).card) ≤ A.card * 4 := by
    rw [count]
    simpa using (Finset.sum_le_sum upper)
  have incidence : (W.card : ℝ) * (c * V.card) ≤ (A.card : ℝ) * 4 := by
    calc
      _ = ∑ _p ∈ W, c * (V.card : ℝ) := by simp
      _ ≤ ∑ p ∈ W, ((A.filter fun L => p ∈ L).card : ℝ) := Finset.sum_le_sum lower
      _ ≤ _ := by exact_mod_cast bound
  have sq := (mul_le_mul_of_nonneg_right hsize (by positivity : 0 ≤ c * (V.card : ℝ))).trans incidence
  linarith only [sq]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R4.H2 := by
  intro extract sparse c hc
  obtain ⟨ε, hε, N₁, hcut⟩ := extract (c ^ 2 / 4) (by positivity)
  obtain ⟨N₂, hstrip⟩ := sparse ε hε
  refine ⟨max N₁ N₂, ?_⟩
  intro V W hn hWV hfive q₁ q₂ q₃ hq₁ hq₂ hq₃ htri s₁ s₂ s₃ hs₁ hs₂ hs₃ hsign hbary hf₁ hf₂ hf₃ hdeg
  by_contra! hsize
  obtain ⟨A, hA, hcount⟩ := line_density hc hWV hsize hdeg
  obtain ⟨t, ht⟩ := separating_projection V
  obtain ⟨a, b, d, hab, hbd, hdense⟩ := hcut ℝ² (AffineSubspace ℝ ℝ²) V A
    (fun L p => p ∈ L) (fun p => p 0 + t * p 1) (le_trans (le_max_left ..) hn) ht
    (fun L hL => four_points (hA L hL))
    (fun p _ q _ hpq L hL M hM hpL hqL hpM hqM =>
      (line_through (hA L hL) hpL hqL hpq).symm.trans (line_through (hA M hM) hpM hqM hpq))
    hcount
  apply hdense.not_gt
  apply hstrip V _ (le_trans (le_max_right ..) hn) hfive t a b d hab hbd
  intro L hL
  obtain ⟨hmem, hwitness⟩ := Finset.mem_filter.mp hL
  exact ⟨hA L hmem, hwitness⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1
