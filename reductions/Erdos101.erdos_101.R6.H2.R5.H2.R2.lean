import OMAReductions.R_Erdos101_erdos_101_R6_H2_R5

-- Reduction Erdos101.erdos_101.R6.H2.R5.H2.R2 of step Erdos101.erdos_101.R6.H2.R5.H2
-- Credit: @MattPrig

/-!
# Bipartite `K_{2, 2}` Incidence Graph and Focal-Neighborhood Reduction for `Erdos101.R6.H2.R5.H2`

We reduce `OMA.R_Erdos101_erdos_101_R6_H2_R5.H2` (subquadratic sparsity of balanced `(2, 2)`
dual-hinge concurrency cores `(A, AL, AR, Q')`) by proving unconditionally the exact bipartite
`K_{2, 2}` incidence graph decomposition between `AL` and `AR`:

1. `bipartite_edge_card_eq_four_mul_Q`: defining `E ⊆ AL ×ˢ AR` as the set of pairs `(a, b)`
   meeting at a concurrency vertex `q ∈ Q'`, unique dual intersection (`dual_pair_unique_inter`)
   partitions `E` into `Q'.card` disjoint `2 × 2` blocks, giving `E.card = 4 * Q'.card`.
2. `bipartite_left_deg_eq_two_mul`: every `a ∈ AL` has `E`-degree equal to twice its `Q'`-degree,
   hence at least `2 * δ * A.card`.

This splits `R6.H2.R5.H2` into:
- `H1`: Cauchy-Schwarz focal-neighborhood extraction in dense bipartite graphs `E ⊆ AL ×ˢ AR`,
  exhibiting `a0 ∈ AL` whose neighborhood `N0 ⊆ AR` has size `≥ 2 * δ * n` and receives at least
  `4 * δ^2 * n * |AL|` edges of `E`.
- `H2`: the sharpened `(2, 2)` dual-hinge sparsity core equipped with the exact `K_{2, 2}`
  bipartite graph `E` (`|E| = 4 * |Q'|`) and a dense focal neighborhood `(a0, N0)`.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R5_H2_R2

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R6_H2_R5
open scoped Classical Finset

/-- Cauchy-Schwarz focal-neighborhood extraction: in any bipartite graph `E ⊆ AL ×ˢ AR` with
`|AR| ≤ n`, `2 * δ * n ≤ |AL|`, and minimum left degree `≥ 2 * δ * n`, some `a0 ∈ AL` has
neighborhood `N0 = AR.filter (fun b => (a0, b) ∈ E)` of size `≥ 2 * δ * n` receiving at least
`4 * δ^2 * n * |AL|` edges of `E`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < n →
    ∀ (AL AR : Finset ℝ²) (E : Finset (ℝ² × ℝ²)),
      E ⊆ AL ×ˢ AR →
      AR.card ≤ n →
      2 * δ * (n : ℝ) ≤ (AL.card : ℝ) →
      (∀ a ∈ AL, 2 * δ * (n : ℝ) ≤ ((E.filter (fun e => e.1 = a)).card : ℝ)) →
      ∃ a0 ∈ AL,
        let N0 := AR.filter (fun b => (a0, b) ∈ E)
        2 * δ * (n : ℝ) ≤ (N0.card : ℝ) ∧
        4 * δ ^ 2 * (n : ℝ) * (AL.card : ℝ) ≤ ((E.filter (fun e => e.2 ∈ N0)).card : ℝ)

/-- Sharpened `(2, 2)` dual-hinge sparsity core equipped with the exact `K_{2, 2}` bipartite
incidence graph `E ⊆ AL ×ˢ AR` (`E.card = 4 * Q'.card`) and a focal vertex `a0 ∈ AL` whose
neighborhood `N0 ⊆ AR` receives at least `4 * δ^2 * |A| * |AL|` edges of `E`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ N : ℕ,
    ∀ A AL AR Q' : Finset ℝ²,
      N ≤ A.card →
      AL ⊆ A → AR ⊆ A → Disjoint AL AR →
      2 * δ * (A.card : ℝ) ≤ (AL.card : ℝ) →
      2 * δ * (A.card : ℝ) ≤ (AR.card : ℝ) →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q',
        (AL.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2 ∧
        (AR.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2) →
      (∀ (d : ℕ) (P : MvPolynomial (Fin 2) ℝ), P ≠ 0 → P.totalDegree ≤ d →
        2 * (Q'.filter (fun q => MvPolynomial.eval (fun i => q i) P = 0)).card ≤
          d * (AL ∪ AR).card) →
      ∀ E : Finset (ℝ² × ℝ²),
        E = (AL ×ˢ AR).filter (fun ab =>
          ∃ q ∈ Q', q 1 = ab.1 0 * q 0 - ab.1 1 ∧ q 1 = ab.2 0 * q 0 - ab.2 1) →
        E.card = 4 * Q'.card →
        (∃ a0 ∈ AL,
          let N0 := AR.filter (fun b => (a0, b) ∈ E)
          2 * δ * (A.card : ℝ) ≤ (N0.card : ℝ) ∧
          4 * δ ^ 2 * (A.card : ℝ) * (AL.card : ℝ) ≤ ((E.filter (fun e => e.2 ∈ N0)).card : ℝ)) →
        (Q'.card : ℝ) < δ * (A.card : ℝ) ^ 2

lemma bipartite_edge_card_eq_four_mul_Q {AL AR Q' : Finset ℝ²}
    (hdisj : Disjoint AL AR)
    (hQ' : ∀ q ∈ Q',
      (AL.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2 ∧
      (AR.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2) :
    ((AL ×ˢ AR).filter (fun ab =>
      ∃ q ∈ Q', q 1 = ab.1 0 * q 0 - ab.1 1 ∧ q 1 = ab.2 0 * q 0 - ab.2 1)).card =
      4 * Q'.card := by
  let fib (q : ℝ²) : Finset (ℝ² × ℝ²) :=
    (AL.filter (fun a => q 1 = a 0 * q 0 - a 1)) ×ˢ (AR.filter (fun b => q 1 = b 0 * q 0 - b 1))
  have heq :
      (AL ×ˢ AR).filter (fun ab =>
        ∃ q ∈ Q', q 1 = ab.1 0 * q 0 - ab.1 1 ∧ q 1 = ab.2 0 * q 0 - ab.2 1) =
        Q'.biUnion fib := by
    ext ab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, fib]
    constructor
    · rintro ⟨⟨haL, hbR⟩, q, hqQ, hqa, hqb⟩
      exact ⟨q, hqQ, ⟨haL, hqa⟩, ⟨hbR, hqb⟩⟩
    · rintro ⟨q, hqQ, ⟨haL, hqa⟩, ⟨hbR, hqb⟩⟩
      exact ⟨⟨haL, hbR⟩, q, hqQ, hqa, hqb⟩
  have hpw : Set.PairwiseDisjoint (Q' : Set ℝ²) fib := by
    intro q1 _ q2 _ hne
    refine Finset.disjoint_left.mpr fun ab hab1 hab2 => ?_
    obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp hab1
    obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp hab2
    have hab_ne : ab.1 ≠ ab.2 := fun heq =>
      Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp ha1).1 (heq ▸ (Finset.mem_filter.mp hb1).1)
    exact hne (dual_pair_unique_inter hab_ne
      (Finset.mem_filter.mp ha1).2 (Finset.mem_filter.mp hb1).2
      (Finset.mem_filter.mp ha2).2 (Finset.mem_filter.mp hb2).2)
  have hfib_card : ∀ q ∈ Q', (fib q).card = 4 := by
    intro q hq
    rw [Finset.card_product, (hQ' q hq).1, (hQ' q hq).2]
  rw [heq, Finset.card_biUnion hpw, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul,
    mul_comm]

lemma bipartite_left_deg_eq_two_mul {AL AR Q' : Finset ℝ²}
    (hdisj : Disjoint AL AR)
    (hQ' : ∀ q ∈ Q',
      (AL.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2 ∧
      (AR.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 2)
    {a : ℝ²} (haL : a ∈ AL) :
    (((AL ×ˢ AR).filter (fun ab =>
      ∃ q ∈ Q', q 1 = ab.1 0 * q 0 - ab.1 1 ∧ q 1 = ab.2 0 * q 0 - ab.2 1)).filter
        (fun e => e.1 = a)).card =
      2 * (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card := by
  let Qa := Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)
  let fib (q : ℝ²) : Finset (ℝ² × ℝ²) :=
    (AR.filter (fun b => q 1 = b 0 * q 0 - b 1)).image (fun b => (a, b))
  have heq :
      ((AL ×ˢ AR).filter (fun ab =>
        ∃ q ∈ Q', q 1 = ab.1 0 * q 0 - ab.1 1 ∧ q 1 = ab.2 0 * q 0 - ab.2 1)).filter
          (fun e => e.1 = a) = Qa.biUnion fib := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image, Qa, fib]
    constructor
    · rintro ⟨⟨⟨_, he2R⟩, q, hqQ, hq1, hq2⟩, hea⟩
      subst hea
      exact ⟨q, ⟨hqQ, hq1⟩, e.2, ⟨he2R, hq2⟩, rfl⟩
    · rintro ⟨q, ⟨hqQ, hqa⟩, b, ⟨hbR, hqb⟩, rfl⟩
      exact ⟨⟨⟨haL, hbR⟩, q, hqQ, hqa, hqb⟩, rfl⟩
  have hpw : Set.PairwiseDisjoint (Qa : Set ℝ²) fib := by
    intro q1 hq1 q2 hq2 hne
    refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
    obtain ⟨b1, hb1, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨b2, hb2, hpair⟩ := Finset.mem_image.mp he2
    have hb_eq : b2 = b1 := congrArg Prod.snd hpair
    subst hb_eq
    have hab_ne : a ≠ b2 := fun heq =>
      Finset.disjoint_left.mp hdisj haL (heq ▸ (Finset.mem_filter.mp hb1).1)
    exact hne (dual_pair_unique_inter hab_ne
      (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2 (Finset.mem_filter.mp hb1).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).2 (Finset.mem_filter.mp hb2).2)
  have hfib_card : ∀ q ∈ Qa, (fib q).card = 2 := by
    intro q hq
    have hinj : Function.Injective (fun b : ℝ² => (a, b)) := fun _ _ h => congrArg Prod.snd h
    rw [Finset.card_image_of_injective _ hinj, (hQ' q (Finset.mem_filter.mp hq).1).2]
  rw [heq, Finset.card_biUnion hpw, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul,
    mul_comm]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R5.H2 := by
  intro h1 h2 δ hδ hδ4
  obtain ⟨N0, hN0⟩ := h2 δ hδ hδ4
  refine ⟨max N0 1, ?_⟩
  intro A AL AR Q' hAN hALA hARA hdisj hALlow hARlow _hQL _hQR hA4 hQ' hdeg hzar
  have hApos : 0 < A.card := lt_of_lt_of_le (by omega) ((le_max_right N0 1).trans hAN)
  let E : Finset (ℝ² × ℝ²) := (AL ×ˢ AR).filter (fun ab =>
    ∃ q ∈ Q', q 1 = ab.1 0 * q 0 - ab.1 1 ∧ q 1 = ab.2 0 * q 0 - ab.2 1)
  have hEcard : E.card = 4 * Q'.card := bipartite_edge_card_eq_four_mul_Q hdisj hQ'
  have hEdeg : ∀ a ∈ AL, 2 * δ * (A.card : ℝ) ≤ ((E.filter (fun e => e.1 = a)).card : ℝ) := by
    intro a haL
    have hEq := bipartite_left_deg_eq_two_mul hdisj hQ' haL
    have hda := hdeg a (Finset.mem_union_left AR haL)
    have hEqR : ((E.filter (fun e => e.1 = a)).card : ℝ) =
        2 * ((Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) := by
      exact_mod_cast hEq
    linarith
  have hfocal := h1 δ hδ A.card hApos AL AR E (Finset.filter_subset _ _)
    (Finset.card_le_card hARA) hALlow hEdeg
  exact hN0 A AL AR Q' ((le_max_left N0 1).trans hAN) hALA hARA hdisj hALlow hARlow hA4 hQ' hzar
    E rfl hEcard hfocal

end OMA.R_Erdos101_erdos_101_R6_H2_R5_H2_R2
