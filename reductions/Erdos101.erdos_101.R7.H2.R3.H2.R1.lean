import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3

/-! Reduce the core bound to counting transversals of four ordered strips.
Two finite hypergraph lemmas account for the losses in density. -/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Retain whole four-element edges while making four label maps injective.
Join vertices with a common label in any coordinate. Mark vertices independently
with probability one half and keep marked vertices having no marked neighbor.
Each edge is independent and has at most 48 external neighbors, so its survival
probability is at least two to the power minus 52. -/
def H1 : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ (α β : Type) (W : Finset α) (A : Finset β)
    (e : β → Finset α) (f : Fin 4 → α → ℝ),
    (∀ i t, (W.filter (fun p => f i p = t)).card ≤ 4) →
    (∀ a ∈ A, e a ⊆ W ∧ (e a).card = 4 ∧ ∀ i, Set.InjOn (f i) (e a : Set α)) →
    ∃ X ⊆ W, (∀ i, Set.InjOn (f i) (X : Set α)) ∧
      ∃ F ⊆ A, (∀ a ∈ F, e a ⊆ X) ∧ κ * (A.card : ℝ) ≤ F.card

/-- In an ordered linear four-uniform hypergraph, four separated blocks capture
quadratically many edges. Partition the order into K nearly equal blocks.
Every edge repeating a block consumes a distinct within-block pair. For K
large compared to the reciprocal density, the remaining edges can be averaged
over the ordered block quadruples. For n smaller than K use singleton blocks. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
    ∀ (α β : Type) (X : Finset α) (A : Finset β) (e : β → Finset α)
      (f : α → ℝ) (n : ℕ), X.card ≤ n → Set.InjOn f (X : Set α) →
      (∀ a ∈ A, e a ⊆ X ∧ (e a).card = 4) →
      (∀ a ∈ A, ∀ b ∈ A, ∀ p ∈ e a, ∀ q ∈ e a, p ≠ q → p ∈ e b → q ∈ e b → a = b) →
      δ * (n : ℝ) ^ 2 ≤ A.card →
      ∃ Y : Fin 4 → Finset α, (∀ i, Y i ⊆ X) ∧
        (∀ i j, i < j → ∀ p ∈ Y i, ∀ q ∈ Y j, f p < f q) ∧
        ∃ G ⊆ A, (∀ a ∈ G, ∀ i, ∃ p ∈ Y i, p ∈ e a) ∧ ε * (n : ℝ) ^ 2 ≤ G.card

/-- Geometric subproblem. Count only lines meeting four separated strips on
points where each of the four intercept maps is one-to-one. The degree
conditions concern the ambient line family before restriction to the strips. -/
def H3 : Prop :=
  ∀ η c ε : ℝ, 0 < η → 0 < c → 0 < ε → ∃ N : ℕ,
    ∀ (U W B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (D : ℕ),
      N ≤ U.card → W ⊆ U → B ⊆ W → NonCollinearFor 5 (U : Set ℝ²) →
      ∀ (m : Fin 4 → ℝ) (C : Fin 4 → Finset ℝ), Function.Injective m →
        (∀ k, η * (U.card : ℝ) ≤ (C k).card ∧ 3 * (C k).card ≤ U.card ∧
          ∀ t ∈ C k, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + t)).card ∧
            (U.filter (fun q => q 1 = m k * q 0 + t)).card ≤ 4) →
        c * (U.card : ℝ) ≤ W.card → c * (W.card : ℝ) ≤ B.card →
        c * (W.card : ℝ) ≤ D → 3 * D ≤ W.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ ∀ k t,
          (U.filter (fun q => q ∈ L ∧ q 1 = m k * q 0 + t)).card ≤ 1) →
        (∀ p ∈ W, c * (W.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ B, D ≤ (A.filter (fun L => p ∈ L)).card ∧
          (A.filter (fun L => p ∈ L)).card < 2 * D) →
        ∀ (X : Finset ℝ²) (Y : Fin 4 → Finset ℝ²), X ⊆ W →
          (∀ k, Set.InjOn (fun p : ℝ² => p 1 - m k * p 0) (X : Set ℝ²)) →
          (∀ i, Y i ⊆ X) →
          (∀ i j, i < j → ∀ p ∈ Y i, ∀ q ∈ Y j,
            p 1 - m 0 * p 0 < q 1 - m 0 * q 0) →
          ((A.filter (fun L => ∀ i, ∃ p ∈ Y i, p ∈ L)).card : ℝ) < ε * (W.card : ℝ) ^ 2

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R7_H2_R3.H2 := by
  rintro ⟨κ, hκ, thin⟩ blocks sparse η c hη hc
  obtain ⟨ε, hε, extract⟩ := blocks (κ * c) (mul_pos hκ hc)
  obtain ⟨N, bound⟩ := sparse η c ε hη hc hε
  refine ⟨N, ?_⟩
  intro U W B A D hN hWU hBW h5 m C hm hC hW hB hD h3D hA hdeg hbucket
  apply lt_of_not_ge
  intro dense
  let f (k : Fin 4) (p : ℝ²) := p 1 - m k * p 0
  let e (L : AffineSubspace ℝ ℝ²) := W.filter (fun p => p ∈ L)
  have fibers (k : Fin 4) (t : ℝ) : (W.filter (fun p => f k p = t)).card ≤ 4 := by
    apply le_trans (Finset.card_le_card (t := U.filter (fun p => p 1 = m k * p 0 + t)) ?_)
      (R_Erdos101_erdos_101_R7_H2_R3.parallel_fiber_le_four h5 (m k) t)
    intro p hp
    obtain ⟨hpW, heq⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hWU hpW, sub_eq_iff_eq_add'.mp heq⟩
  have edges (L) (hL : L ∈ A) : e L ⊆ W ∧ (e L).card = 4 ∧
      ∀ k, Set.InjOn (f k) (e L : Set ℝ²) := by
    refine ⟨Finset.filter_subset _ _, R_Erdos101_erdos_101_R7.four_points (hA L hL).1, ?_⟩
    intro k p hp q hq heq
    obtain ⟨hpW, hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqW, hqL⟩ := Finset.mem_filter.mp hq
    apply Finset.card_le_one.mp ((hA L hL).2 k (f k p)) p _ q _
    · exact Finset.mem_filter.mpr ⟨hWU hpW, hpL, by dsimp [f]; ring⟩
    · exact Finset.mem_filter.mpr ⟨hWU hqW, hqL, sub_eq_iff_eq_add'.mp heq.symm⟩
  obtain ⟨X, hXW, hinj, A₀, source, inside, kept⟩ := thin _ _ W A e f fibers edges
  have pairs (L) (hL : L ∈ A₀) (M) (hM : M ∈ A₀) (p) (hp : p ∈ e L)
      (q) (hq : q ∈ e L) (hne : p ≠ q) (hpM : p ∈ e M) (hqM : q ∈ e M) : L = M := by
    have through := fun (K : AffineSubspace ℝ ℝ²) (hK : K ∈ A₀) (ha : p ∈ e K) (hb : q ∈ e K) =>
      R_Erdos101_erdos_101_R7.line_through (hA K (source hK)).1
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne
    exact (through L hL hp hq).symm.trans (through M hM hpM hqM)
  have density : (κ * c) * (W.card : ℝ) ^ 2 ≤ A₀.card := by
    rw [mul_assoc]
    calc
      κ * (c * (W.card : ℝ) ^ 2) ≤ κ * (A.card : ℝ) := mul_le_mul_of_nonneg_left dense hκ.le
      _ ≤ (A₀.card : ℝ) := kept
  obtain ⟨Y, hYX, horder, G, hG, meets, many⟩ := extract _ _ X A₀ e (f 0) W.card
    (Finset.card_le_card hXW) (hinj 0)
    (fun L hL => ⟨inside L hL, (edges L (source hL)).2.1⟩) pairs density
  have few := bound U W B A D hN hWU hBW h5 m C hm hC hW hB hD h3D hA hdeg hbucket
    X Y hXW hinj hYX horder
  have sub : G ⊆ A.filter (fun L => ∀ i, ∃ p ∈ Y i, p ∈ L) := by
    intro L hL
    refine Finset.mem_filter.mpr ⟨source (hG hL), fun i => ?_⟩
    obtain ⟨p, hp, hpL⟩ := meets L hL i
    exact ⟨p, hp, (Finset.mem_filter.mp hpL).2⟩
  exact few.not_ge (many.trans (Nat.cast_le.mpr (Finset.card_le_card sub)))

end OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1
