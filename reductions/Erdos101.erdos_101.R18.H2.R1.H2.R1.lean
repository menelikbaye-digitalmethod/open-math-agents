import OMAReductions.R_Erdos101_erdos_101_R18_H2_R1

-- Reduction Erdos101.erdos_101.R18.H2.R1.H2.R1 of step Erdos101.erdos_101.R18.H2.R1.H2
-- Credit: @TheBarLab

/-!
# Rainbow Part-Bijection, Unconditional Cauchy–Schwarz Two-Center Pencil Extraction, and Projective Grid-Chart Reduction (`R18.H2.R1.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R18_H2_R1.H2` by proving unconditionally from first principles:

1. **Rainbow `S0 × S1` incidence bijection (`rainbow_sum_deg0_eq_card`)**:
   Each rainbow line `L ∈ L'` meets `S0` and `S1` in a unique point, so
   `∑ v ∈ S1, #{u ∈ S0 | line[ℝ, u, v] ∈ L'} = L'.card`.
2. **Cauchy–Schwarz heavy two-center extraction (`exists_heavy_two_centers_rainbow`)**:
   Assuming `c * |S|² ≤ |L'|` (`c = (3 / 32) * η`), Cauchy–Schwarz over `v ∈ S1` forces
   `∑ uu ∈ S0.offDiag, #{v ∈ S1 | line[ℝ, uu.1, v] ∈ L' ∧ line[ℝ, uu.2, v] ∈ L'} ≥ (c² / 2) * |S|³`,
   yielding distinct centers `u0, u1 ∈ S0 ⊆ S` whose common `L'`-neighbor set `T ⊆ S1 ⊆ S` has size
   `(c² / 2) * |S| ≤ |T|` with `line[ℝ, u0, x] ≠ line[ℝ, u1, x]` for all `x ∈ T`.

This splits `OMA.R_Erdos101_erdos_101_R18_H2_R1.H2` cleanly into:
- `H1`: Projective-to-affine two-center chart theorem sending `(u0, u1)` to infinity along the
  horizontal and vertical directions;
- `H2`: Core affine 3-row/3-column grid-core sparsity.
-/

namespace OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators Finset

/-- Projective-to-affine two-center chart theorem: sending distinct centers `u, v ∈ S` to infinity
along the horizontal and vertical directions maps `S \ line[u, v]` to an affine configuration
`(P, T', L)` with vertical/horizontal cap `≤ 3`, affine-line cap `≤ 4`, 3-row/3-column grid core
`T' ⊆ P`, and `|L₄(S)| ≤ |L| + 4 * |S|`. -/
def H1 : Prop :=
  ∀ S T : Finset ℝ², ∀ u v : ℝ²,
    NonCollinearFor 5 (S : Set ℝ²) →
    u ∈ S → v ∈ S → u ≠ v → T ⊆ S →
    (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
      line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, x] ≠ line[ℝ, v, x]) →
    ∃ P T' L : Finset (ℝ × ℝ),
      P.card ≤ S.card ∧
      S.card ≤ P.card + 4 ∧
      T' ⊆ P ∧
      T.card ≤ T'.card + 4 ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ L.card + 4 * S.card ∧
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) ∧
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) ∧
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) ∧
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3)

/-- Core: subquadratic sparsity of four-point non-vertical affine lines on five-free planar sets
with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column grid core `T' ⊆ P`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ P T' L : Finset (ℝ × ℝ),
      N ≤ P.card → T' ⊆ P →
      η * (P.card : ℝ) ≤ (T'.card : ℝ) →
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) →
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) →
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3) →
      (L.card : ℝ) < η * (P.card : ℝ) ^ 2

lemma four_lines_finite (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  refine ((S.offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet).subset ?_
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩)

lemma card_le_four_lines_ncard {S : Finset ℝ²} {L' : Finset (AffineSubspace ℝ ℝ²)}
    (hL4 : ∀ L ∈ L', L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    L'.card ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard := by
  have hsub : (L' : Set (AffineSubspace ℝ ℝ²)) ⊆ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun L hL => hL4 L (Finset.mem_coe.mp hL)
  rw [← Set.ncard_coe_finset L']
  exact Set.ncard_le_ncard hsub (four_lines_finite S)

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma rainbow_sum_deg0_eq_card {S S0 S1 : Finset ℝ²} {L' : Finset (AffineSubspace ℝ ℝ²)}
    (h01 : Disjoint S0 S1)
    (hL4 : ∀ L ∈ L', L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h0 : ∀ L ∈ L', (S0.filter (fun p => p ∈ L)).card = 1)
    (h1 : ∀ L ∈ L', (S1.filter (fun p => p ∈ L)).card = 1) :
    ∑ v ∈ S1, (S0.filter (fun u => line[ℝ, u, v] ∈ L')).card = L'.card := by
  let E := (S0 ×ˢ S1).filter (fun uv => line[ℝ, uv.1, uv.2] ∈ L')
  have hbij : E.image (fun uv => line[ℝ, uv.1, uv.2]) = L' := by
    ext L
    simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨_, ⟨_, hmem⟩, rfl⟩; exact hmem
    · intro hL
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (h0 L hL)
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (h1 L hL)
      have hu' : u ∈ S0.filter (fun p => p ∈ L) := by rw [hu]; simp
      have hv' : v ∈ S1.filter (fun p => p ∈ L) := by rw [hv]; simp
      obtain ⟨hu0, huL⟩ := Finset.mem_filter.mp hu'
      obtain ⟨hv1, hvL⟩ := Finset.mem_filter.mp hv'
      have huv : u ≠ v := fun h => Finset.disjoint_left.mp h01 hu0 (h ▸ hv1)
      have hline : line[ℝ, u, v] = L := line_through (hL4 L hL) huL hvL huv
      exact ⟨(u, v), ⟨⟨hu0, hv1⟩, hline.symm ▸ hL⟩, hline⟩
  have hinj : Set.InjOn (fun uv : ℝ² × ℝ² => line[ℝ, uv.1, uv.2]) (E : Set (ℝ² × ℝ²)) := by
    rintro ⟨u1, v1⟩ h1' ⟨u2, v2⟩ h2' heq
    dsimp only at heq
    obtain ⟨hp1, hL1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h1')
    obtain ⟨hp2, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h2')
    obtain ⟨hu1, hv1⟩ := Finset.mem_product.mp hp1
    obtain ⟨hu2, hv2⟩ := Finset.mem_product.mp hp2
    have hu1m : u1 ∈ S0.filter (fun p => p ∈ line[ℝ, u1, v1]) :=
      Finset.mem_filter.mpr ⟨hu1, left_mem_affineSpan_pair ℝ u1 v1⟩
    have hu2m : u2 ∈ S0.filter (fun p => p ∈ line[ℝ, u1, v1]) :=
      Finset.mem_filter.mpr ⟨hu2, heq ▸ left_mem_affineSpan_pair ℝ u2 v2⟩
    have hv1m : v1 ∈ S1.filter (fun p => p ∈ line[ℝ, u1, v1]) :=
      Finset.mem_filter.mpr ⟨hv1, right_mem_affineSpan_pair ℝ u1 v1⟩
    have hv2m : v2 ∈ S1.filter (fun p => p ∈ line[ℝ, u1, v1]) :=
      Finset.mem_filter.mpr ⟨hv2, heq ▸ right_mem_affineSpan_pair ℝ u2 v2⟩
    exact Prod.ext
      (Finset.card_le_one.mp (h0 _ hL1).le _ hu1m _ hu2m)
      (Finset.card_le_one.mp (h1 _ hL1).le _ hv1m _ hv2m)
  have hEcard : E.card = L'.card := by
    rw [← hbij, Finset.card_image_of_injOn hinj]
  have hEeq : E = S1.biUnion (fun v => (S0.filter (fun u => line[ℝ, u, v] ∈ L')).map
      ⟨fun u => (u, v), fun _ _ h => (Prod.mk.inj h).1⟩) := by
    ext ⟨u, v⟩
    simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨hu, hv⟩, hmem⟩; exact ⟨v, hv, u, ⟨hu, hmem⟩, rfl⟩
    · rintro ⟨_, hv, _, ⟨hu, hmem⟩, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨⟨hu, hv⟩, hmem⟩
  rw [← hEcard, hEeq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun _ _ => (Finset.card_map _).symm
  · intro v1 _ v2 _ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
    obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hx2
    exact hne (Prod.mk.inj heq).2.symm

lemma pair_double_count {S0 S1 : Finset ℝ²} {L' : Finset (AffineSubspace ℝ ℝ²)} :
    ∑ uu ∈ S0.offDiag, (S1.filter (fun v => line[ℝ, uu.1, v] ∈ L' ∧ line[ℝ, uu.2, v] ∈ L')).card =
      ∑ v ∈ S1, (S0.filter (fun u => line[ℝ, u, v] ∈ L')).card *
        ((S0.filter (fun u => line[ℝ, u, v] ∈ L')).card - 1) := by
  let P := (S0.offDiag ×ˢ S1).filter (fun p => line[ℝ, p.1.1, p.2] ∈ L' ∧ line[ℝ, p.1.2, p.2] ∈ L')
  have hleft : P.card =
      ∑ uu ∈ S0.offDiag, (S1.filter (fun v => line[ℝ, uu.1, v] ∈ L' ∧ line[ℝ, uu.2, v] ∈ L')).card := by
    have heq : P = S0.offDiag.biUnion (fun uu =>
        (S1.filter (fun v => line[ℝ, uu.1, v] ∈ L' ∧ line[ℝ, uu.2, v] ∈ L')).map
          ⟨fun v => (uu, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨uu, v⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨huu, hv⟩, h⟩; exact ⟨uu, huu, v, ⟨hv, h⟩, rfl⟩
      · rintro ⟨_, huu, _, ⟨hv, h⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨⟨huu, hv⟩, h⟩
    rw [heq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ => Finset.card_map _
    · intro u1 _ u2 _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
      exact hne (Prod.mk.inj heq).1.symm
  have hright : P.card = ∑ v ∈ S1, (S0.filter (fun u => line[ℝ, u, v] ∈ L')).offDiag.card := by
    have heq : P = S1.biUnion (fun v =>
        ((S0.filter (fun u => line[ℝ, u, v] ∈ L')).offDiag).map
          ⟨fun uu => (uu, v), fun _ _ h => (Prod.mk.inj h).1⟩) := by
      ext ⟨⟨u1, u2⟩, v⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨⟨hu1, hu2, hne⟩, hv⟩, h1, h2⟩
        exact ⟨v, hv, (u1, u2), ⟨⟨hu1, h1⟩, ⟨hu2, h2⟩, hne⟩, rfl⟩
      · rintro ⟨_, hv, ⟨_, _⟩, ⟨⟨hu1, h1⟩, ⟨hu2, h2⟩, hne⟩, heq⟩
        obtain ⟨heq1, rfl⟩ := Prod.mk.inj heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
        exact ⟨⟨⟨hu1, hu2, hne⟩, hv⟩, h1, h2⟩
    rw [heq, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun _ _ => Finset.card_map _
    · intro v1 _ v2 _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
      exact hne (Prod.mk.inj heq).2.symm
  rw [← hleft, hright]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.offDiag_card]
  generalize (S0.filter (fun u => line[ℝ, u, v] ∈ L')).card = d
  cases d with
  | zero => simp
  | succ m => simp [Nat.mul_succ]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R18_H2_R1.H2 := by
  intro hchart hcore η hη _
  let c : ℝ := (3 / 32 : ℝ) * η
  have hc : 0 < c := by positivity
  let η' : ℝ := min (c / 2) (c ^ 2 / 4)
  have hη' : 0 < η' := lt_min (by positivity) (by positivity)
  have hη'_1 : η' ≤ c / 2 := min_le_left _ _
  have hη'_2 : η' ≤ c ^ 2 / 4 := min_le_right _ _
  obtain ⟨N0, hN0⟩ := hcore η' hη'
  refine ⟨max (N0 + 4) (max (Nat.ceil (8 / c) + 5) (Nat.ceil (16 / c ^ 2) + 5)), ?_⟩
  intro S0 S1 S2 S3 L' S hScard h01 _ _ _ _ _ hNC _ hL'prop
  by_contra hge
  push Not at hge
  have hSpos : 0 < S.card := by omega
  have hSr : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
  have hS0sub : S0 ⊆ S := by
    intro p hp; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have hS1sub : S1 ⊆ S := by
    intro p hp; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
  have hsum_deg := rainbow_sum_deg0_eq_card h01 (fun L hL => (hL'prop L hL).1)
    (fun L hL => (hL'prop L hL).2.1) (fun L hL => (hL'prop L hL).2.2.1)
  have hcs : (∑ v ∈ S1, ((S0.filter (fun u => line[ℝ, u, v] ∈ L')).card : ℝ)) ^ 2 ≤
      (S1.card : ℝ) * ∑ v ∈ S1, ((S0.filter (fun u => line[ℝ, u, v] ∈ L')).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsum_r : (∑ v ∈ S1, ((S0.filter (fun u => line[ℝ, u, v] ∈ L')).card : ℝ)) = (L'.card : ℝ) := by
    rw [← Nat.cast_sum, hsum_deg]
  rw [hsum_r] at hcs
  have hS1_le : (S1.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hS1sub)
  have hL'leS2 : (L'.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have h1 : L'.card ≤ S0.card * S1.card := by
      rw [← hsum_deg]
      calc ∑ v ∈ S1, (S0.filter (fun u => line[ℝ, u, v] ∈ L')).card
          ≤ ∑ _v ∈ S1, S0.card := Finset.sum_le_sum fun _ _ => Finset.card_filter_le _ _
        _ = S1.card * S0.card := by simp
        _ = S0.card * S1.card := Nat.mul_comm _ _
    have h2 : S0.card * S1.card ≤ S.card * S.card :=
      Nat.mul_le_mul (Finset.card_le_card hS0sub) (Finset.card_le_card hS1sub)
    have h3 : (L'.card : ℝ) ≤ ((S.card * S.card : ℕ) : ℝ) := Nat.cast_le.mpr (h1.trans h2)
    simpa [sq] using h3
  have hsq_ge : c ^ 2 * (S.card : ℝ) ^ 3 ≤
      ∑ v ∈ S1, ((S0.filter (fun u => line[ℝ, u, v] ∈ L')).card : ℝ) ^ 2 := by
    have hge_c : c * (S.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := hge
    have h1 : (c * (S.card : ℝ) ^ 2) ^ 2 ≤ (L'.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge_c 2
    have h2 : (S1.card : ℝ) * ∑ v ∈ S1, ((S0.filter (fun u => line[ℝ, u, v] ∈ L')).card : ℝ) ^ 2 ≤
        (S.card : ℝ) * ∑ v ∈ S1, ((S0.filter (fun u => line[ℝ, u, v] ∈ L')).card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hS1_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h3 : (S.card : ℝ) * (c ^ 2 * (S.card : ℝ) ^ 3) = (c * (S.card : ℝ) ^ 2) ^ 2 := by ring
    apply le_of_mul_le_mul_left _ hSr
    linarith
  have h16_le : 16 / c ^ 2 ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (16 / c ^ 2) ≤ S.card))
  have hc2S_ge16 : 16 ≤ c ^ 2 * (S.card : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left h16_le (by positivity : (0 : ℝ) ≤ c ^ 2)
    rwa [mul_div_cancel₀ _ (by positivity)] at hm
  have hpair_ge : (c ^ 2 / 2) * (S.card : ℝ) ^ 3 ≤
      ∑ uu ∈ S0.offDiag, ((S1.filter (fun v => line[ℝ, uu.1, v] ∈ L' ∧ line[ℝ, uu.2, v] ∈ L')).card : ℝ) := by
    rw [← Nat.cast_sum, pair_double_count, Nat.cast_sum]
    have hsub_eq : ∑ v ∈ S1, (((S0.filter (fun u => line[ℝ, u, v] ∈ L')).card *
        ((S0.filter (fun u => line[ℝ, u, v] ∈ L')).card - 1) : ℕ) : ℝ) =
        ∑ v ∈ S1, ((S0.filter (fun u => line[ℝ, u, v] ∈ L')).card : ℝ) ^ 2 -
        ∑ v ∈ S1, ((S0.filter (fun u => line[ℝ, u, v] ∈ L')).card : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      generalize (S0.filter (fun u => line[ℝ, u, v] ∈ L')).card = d
      cases d with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
    rw [hsub_eq, hsum_r]
    have hS2_le : (S.card : ℝ) ^ 2 ≤ (c ^ 2 / 2) * (S.card : ℝ) ^ 3 := by nlinarith
    linarith
  have hS0od_ne : S0.offDiag.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hpair_ge
    have hpos : (0 : ℝ) < (c ^ 2 / 2) * (S.card : ℝ) ^ 3 := by positivity
    linarith
  have hS0od_le : (S0.offDiag.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have h1 : S0.offDiag.card ≤ S0.card * S0.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h2 : S0.card ≤ S.card := Finset.card_le_card hS0sub
    have h3 : (S0.offDiag.card : ℝ) ≤ ((S.card * S.card : ℕ) : ℝ) :=
      Nat.cast_le.mpr (h1.trans (Nat.mul_le_mul h2 h2))
    simpa [sq] using h3
  have hex_uu : ∃ uu ∈ S0.offDiag,
      (c ^ 2 / 2) * (S.card : ℝ) ≤
        ((S1.filter (fun v => line[ℝ, uu.1, v] ∈ L' ∧ line[ℝ, uu.2, v] ∈ L')).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hS0od_ne hall
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hmul : (S0.offDiag.card : ℝ) * ((c ^ 2 / 2) * (S.card : ℝ)) ≤
        (S.card : ℝ) ^ 2 * ((c ^ 2 / 2) * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hS0od_le (by positivity)
    linarith
  obtain ⟨⟨u0, u1⟩, huu_mem, hTcard⟩ := hex_uu
  obtain ⟨hu0, hu1, hu01⟩ := Finset.mem_offDiag.mp huu_mem
  let T := S1.filter (fun v => line[ℝ, u0, v] ∈ L' ∧ line[ℝ, u1, v] ∈ L')
  have hTS : T ⊆ S := (Finset.filter_subset _ _).trans hS1sub
  have hTprop : ∀ x ∈ T, x ≠ u0 ∧ x ≠ u1 ∧
      line[ℝ, u0, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u1, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u0, x] ≠ line[ℝ, u1, x] := by
    intro x hx
    obtain ⟨hx1, hL0, hL1⟩ := Finset.mem_filter.mp hx
    refine ⟨fun h => Finset.disjoint_left.mp h01 hu0 (h ▸ hx1),
      fun h => Finset.disjoint_left.mp h01 hu1 (h ▸ hx1),
      (hL'prop _ hL0).1, (hL'prop _ hL1).1, ?_⟩
    intro heq
    have hm0 : u0 ∈ S0.filter (fun p => p ∈ line[ℝ, u0, x]) :=
      Finset.mem_filter.mpr ⟨hu0, left_mem_affineSpan_pair ℝ u0 x⟩
    have hm1 : u1 ∈ S0.filter (fun p => p ∈ line[ℝ, u0, x]) :=
      Finset.mem_filter.mpr ⟨hu1, heq.symm ▸ left_mem_affineSpan_pair ℝ u1 x⟩
    exact hu01 (Finset.card_le_one.mp (hL'prop _ hL0).2.1.le _ hm0 _ hm1)
  obtain ⟨P, T', L, hPleS, hSleP4, hT'sub, hTleT'4, hL4le, hcol3, hrow3, haff4, hL4, hT'grid⟩ :=
    hchart S T u0 u1 hNC (hS0sub hu0) (hS0sub hu1) hu01 hTS hTprop
  have hPN0 : N0 ≤ P.card := by omega
  have hPleSr : (P.card : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hPleS
  have h8_le : 8 / c ≤ (S.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (8 / c) ≤ S.card))
  have h4S_le : 4 * (S.card : ℝ) ≤ (c / 2) * (S.card : ℝ) ^ 2 := by
    have h8 : 8 ≤ c * (S.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h8_le hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at hm
    nlinarith
  have hT'_ge : η' * (P.card : ℝ) ≤ (T'.card : ℝ) := by
    have hT4r : (T.card : ℝ) ≤ (T'.card : ℝ) + 4 := by exact_mod_cast hTleT'4
    have h4_le : (4 : ℝ) ≤ (c ^ 2 / 4) * (S.card : ℝ) := by linarith
    have h1 : (c ^ 2 / 4) * (S.card : ℝ) ≤ (T'.card : ℝ) := by linarith
    have h2 : η' * (P.card : ℝ) ≤ (c ^ 2 / 4) * (S.card : ℝ) :=
      mul_le_mul hη'_2 hPleSr (Nat.cast_nonneg _) (by positivity)
    exact h2.trans h1
  have hL_ge : η' * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
    have hL'L4 : (L'.card : ℝ) ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) :=
      Nat.cast_le.mpr (card_le_four_lines_ncard (fun L hL => (hL'prop L hL).1))
    have hL4r : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ (L.card : ℝ) + 4 * (S.card : ℝ) := by
      exact_mod_cast hL4le
    have hge_c : c * (S.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := hge
    have h1 : (c / 2) * (S.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by linarith
    have hP2 : (P.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
    have h2 : η' * (P.card : ℝ) ^ 2 ≤ (c / 2) * (S.card : ℝ) ^ 2 :=
      mul_le_mul hη'_1 hP2 (by positivity) (by positivity)
    exact h2.trans h1
  have hlt := hN0 P T' L hPN0 hT'sub hT'_ge hcol3 hrow3 haff4 hL4 hT'grid
  linarith

end OMA.R_Erdos101_erdos_101_R18_H2_R1_H2_R1
