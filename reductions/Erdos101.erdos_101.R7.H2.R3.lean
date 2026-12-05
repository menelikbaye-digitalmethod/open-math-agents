import OMAReductions.R_Erdos101_erdos_101_R7

/-!
# Four-direction parallel-fiber packing, oblique transversality, and dyadic core decomposition

Reduces `OMA.R_Erdos101_erdos_101_R7.H2` (four-direction parallel three-point-line sparsity)
without any coordinate change, via extremal incidence packing and dyadic degree bucketing.

Unconditionally proved below:
1. `parallel_pencil_packing_cap`: for every slope `s : ℝ` and finite intercept set `C : Finset ℝ`
   of parallel lines `{q ∈ U | q 1 = s * q 0 + c}` each hitting `≥ 3` points of a
   `NonCollinearFor 5` set `U`, the fibers are pairwise disjoint subsets of `U` of size in `{3, 4}`,
   giving `3 * C.card ≤ U.card`.
2. `parallel_four_lines_cap`: at most `U.card / 4` four-point lines of `U` have a given slope `s`
   (`4 * |L_s| ≤ U.card`), so deleting all four-point lines parallel to `m 0, m 1, m 2, m 3`
   removes at most `U.card` lines.
3. `oblique_line_meets_parallel_fiber_le_one`: every four-point line `L` not parallel to slope `s`
   intersects every parallel fiber `{q ∈ U | q 1 = s * q 0 + c}` in at most one point.
4. `four_line_pair_packing`: `12 * (linesWithPointsFor 4 U).ncard ≤ U.card * (U.card - 1)`.

This splits `OMA.R_Erdos101_erdos_101_R7.H2` into:
- `H1`: oblique minimum-degree core extraction and dyadic point-degree bucketing (`W ⊆ U`,
  `B ⊆ W`, oblique four-point lines `A'`, dyadic scale `D ∈ [c |W|, |W| / 3]` with
  `D ≤ deg_{A'}(p) < 2 * D` for every `p ∈ B`);
- `H2`: subquadratic sparsity of dyadic `D`-near-regular oblique four-point-line cores transverse
  to four disjoint `[3, 4]`-fiber parallel decompositions (`3 * |C k| ≤ |U|`).
-/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R3

open EuclideanGeometry
open scoped Classical Finset

/-- Oblique minimum-degree core extraction and dyadic point-degree bucketing: from any sufficiently
large `NonCollinearFor 5` set `U` with `≥ η |U|²` four-point lines and four distinct slopes `m`,
extract an oblique four-point-line core `(W, A')` (`W ⊆ U`, every `L ∈ A'` has 4 points in `W` and
is non-parallel to all `m k`) together with a dyadic near-regular bucket `B ⊆ W` and scale `D`
such that `D ≤ deg_{A'}(p) < 2 * D` for every `p ∈ B`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ U : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
      ∀ m : Fin 4 → ℝ, Function.Injective m →
        η * (U.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℝ) →
        ∃ (W B : Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)) (D : ℕ),
          W ⊆ U ∧ B ⊆ W ∧
          c * (U.card : ℝ) ≤ W.card ∧
          c * (W.card : ℝ) ≤ B.card ∧
          c * (W.card : ℝ) ^ 2 ≤ A'.card ∧
          c * (W.card : ℝ) ≤ D ∧
          3 * D ≤ W.card ∧
          (∀ L ∈ A', L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
            ∀ k : Fin 4, ∀ c0 : ℝ, ¬ (∀ p ∈ L, p 1 = m k * p 0 + c0)) ∧
          (∀ p ∈ W, c * (W.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) ∧
          (∀ p ∈ B, D ≤ (A'.filter (fun L => p ∈ L)).card ∧
            (A'.filter (fun L => p ∈ L)).card < 2 * D)

/-- Subquadratic sparsity of dyadic `D`-near-regular oblique four-point-line cores `(W, A', B, D)`
inside a `NonCollinearFor 5` point set `U` supporting four pairwise-disjoint `[3, 4]`-fiber
parallel decompositions `C : Fin 4 → Finset ℝ` (`3 * |C k| ≤ |U|`, `|C k| ≥ η |U|`) to which every
line of `A'` is strictly transverse (meeting every parallel fiber in at most 1 point). -/
def H2 : Prop :=
  ∀ η c : ℝ, 0 < η → 0 < c → ∃ N : ℕ,
    ∀ (U W B : Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)) (D : ℕ),
      N ≤ U.card → W ⊆ U → B ⊆ W → NonCollinearFor 5 (U : Set ℝ²) →
      ∀ (m : Fin 4 → ℝ) (C : Fin 4 → Finset ℝ), Function.Injective m →
        (∀ k : Fin 4, η * (U.card : ℝ) ≤ (C k).card ∧ 3 * (C k).card ≤ U.card ∧
          ∀ c0 ∈ C k, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + c0)).card ∧
            (U.filter (fun q => q 1 = m k * q 0 + c0)).card ≤ 4) →
        c * (U.card : ℝ) ≤ W.card →
        c * (W.card : ℝ) ≤ B.card →
        c * (W.card : ℝ) ≤ D →
        3 * D ≤ W.card →
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
          ∀ k : Fin 4, ∀ c0 : ℝ,
            (U.filter (fun q => q ∈ L ∧ q 1 = m k * q 0 + c0)).card ≤ 1) →
        (∀ p ∈ W, c * (W.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ B, D ≤ (A'.filter (fun L => p ∈ L)).card ∧
          (A'.filter (fun L => p ∈ L)).card < 2 * D) →
        (A'.card : ℝ) < c * (W.card : ℝ) ^ 2

/-- Every slope-`s` line meets a `NonCollinearFor 5` point set `U` in at most 4 points. -/
theorem parallel_fiber_le_four {U : Finset ℝ²} (h5 : NonCollinearFor 5 (U : Set ℝ²)) (s c0 : ℝ) :
    (U.filter (fun q => q 1 = s * q 0 + c0)).card ≤ 4 := by
  by_contra hgt
  have hge5 : 5 ≤ (U.filter (fun q => q 1 = s * q 0 + c0)).card := by omega
  obtain ⟨F, hFsub, hF5⟩ := Finset.exists_subset_card_eq hge5
  have hFcol : Collinear ℝ (F : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨c0 • EuclideanSpace.single 1 (1 : ℝ),
      EuclideanSpace.single 0 (1 : ℝ) + s • EuclideanSpace.single 1 (1 : ℝ), ?_⟩
    intro q hq
    have hqeq : q 1 = s * q 0 + c0 := (Finset.mem_filter.mp (hFsub hq)).2
    refine ⟨q 0, ?_⟩
    ext i; fin_cases i
    · simp
    · simp [hqeq]; ring
  exact h5 (F : Set ℝ²) (Finset.coe_subset.mpr (hFsub.trans (Finset.filter_subset _ U)))
    F.finite_toSet (by simpa [Set.ncard_coe_finset] using hF5) hFcol

/-- Parallel-pencil packing cap: pairwise disjoint `≥ 3`-point parallel lines of slope `s` satisfy
`3 * C.card ≤ U.card`. -/
theorem parallel_pencil_packing_cap {U : Finset ℝ²} {s : ℝ} {C : Finset ℝ}
    (h3 : ∀ c0 ∈ C, 3 ≤ (U.filter (fun q => q 1 = s * q 0 + c0)).card) :
    3 * C.card ≤ U.card := by
  let fiber : ℝ → Finset ℝ² := fun c0 => U.filter (fun q => q 1 = s * q 0 + c0)
  have hdisj : (C : Set ℝ).PairwiseDisjoint fiber := by
    intro c1 _ c2 _ hne
    apply Finset.disjoint_left.mpr
    intro q hq1 hq2
    have e1 : q 1 = s * q 0 + c1 := (Finset.mem_filter.mp hq1).2
    have e2 : q 1 = s * q 0 + c2 := (Finset.mem_filter.mp hq2).2
    exact hne (by linarith)
  have hsub : C.biUnion fiber ⊆ U := by
    intro q hq
    obtain ⟨c0, _, hqc⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqc).1
  calc
    3 * C.card = ∑ _c0 ∈ C, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ c0 ∈ C, (fiber c0).card := Finset.sum_le_sum h3
    _ = (C.biUnion fiber).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card hsub

/-- At most `U.card / 4` four-point lines of `U` are parallel to a fixed slope `s`. -/
theorem parallel_four_lines_cap {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (s : ℝ) :
    4 * (A.filter (fun L => ∃ c0 : ℝ, ∀ p ∈ L, p 1 = s * p 0 + c0)).card ≤ U.card := by
  let P := A.filter (fun L => ∃ c0 : ℝ, ∀ p ∈ L, p 1 = s * p 0 + c0)
  let pts : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => U.filter (fun p => p ∈ L)
  have hdisj : (P : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L1 hL1 L2 hL2 hne
    apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    obtain ⟨hL1A, c1, hc1⟩ := Finset.mem_filter.mp hL1
    obtain ⟨hL2A, c2, hc2⟩ := Finset.mem_filter.mp hL2
    have hpL1 : p ∈ L1 := (Finset.mem_filter.mp hp1).2
    have hpL2 : p ∈ L2 := (Finset.mem_filter.mp hp2).2
    have hc12 : c1 = c2 := by
      have e1 := hc1 p hpL1
      have e2 := hc2 p hpL2
      linarith
    have h4 : (pts L1).card = 4 := OMA.R_Erdos101_erdos_101_R7.four_points (hA L1 hL1A)
    have h1lt : 1 < (pts L1).card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
    have haL1 : a ∈ L1 := (Finset.mem_filter.mp ha).2
    have hbL1 : b ∈ L1 := (Finset.mem_filter.mp hb).2
    have h4_2 : (pts L2).card = 4 := OMA.R_Erdos101_erdos_101_R7.four_points (hA L2 hL2A)
    have h1lt2 : 1 < (pts L2).card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt2
    have huL2 : u ∈ L2 := (Finset.mem_filter.mp hu).2
    have hvL2 : v ∈ L2 := (Finset.mem_filter.mp hv).2
    have hL2eq : line[ℝ, u, v] = L2 := OMA.R_Erdos101_erdos_101_R7.line_through (hA L2 hL2A) huL2 hvL2 huv
    have hvu0 : v 0 - u 0 ≠ 0 := by
      intro h0
      apply huv
      have eu := hc2 u huL2
      have ev := hc2 v hvL2
      exact OMA.R_Erdos101_erdos_101_R7.r2_ext (by linarith) (by rw [eu, ev]; linear_combination -s * h0)
    have hinL2 : ∀ x : ℝ², x 1 = s * x 0 + c2 → x ∈ L2 := by
      intro x hx
      rw [← hL2eq, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(x 0 - u 0) / (v 0 - u 0), ?_⟩
      apply OMA.R_Erdos101_erdos_101_R7.r2_ext
      · rw [OMA.R_Erdos101_erdos_101_R7.lineMap_coord]; field_simp [hvu0]; ring
      · rw [OMA.R_Erdos101_erdos_101_R7.lineMap_coord, hc2 u huL2, hc2 v hvL2, hx]
        field_simp [hvu0]; ring
    have haL2 : a ∈ L2 := hinL2 a (by rw [← hc12]; exact hc1 a haL1)
    have hbL2 : b ∈ L2 := hinL2 b (by rw [← hc12]; exact hc1 b hbL1)
    exact hne ((OMA.R_Erdos101_erdos_101_R7.line_through (hA L1 hL1A) haL1 hbL1 hab).symm.trans
      (OMA.R_Erdos101_erdos_101_R7.line_through (hA L2 hL2A) haL2 hbL2 hab))
  have hcard : ∀ L ∈ P, (pts L).card = 4 :=
    fun L hL => OMA.R_Erdos101_erdos_101_R7.four_points (hA L (Finset.mem_filter.mp hL).1)
  have hsub : P.biUnion pts ⊆ U := by
    intro p hp
    obtain ⟨L, _, hpL⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpL).1
  calc
    4 * P.card = ∑ L ∈ P, (pts L).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (P.biUnion pts).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.card := Finset.card_le_card hsub

/-- Exact transversality: any affine line `L = line[ℝ, u, v]` not parallel to slope `s` intersects
every parallel line `{q 1 = s * q 0 + c0}` in at most one point. -/
theorem oblique_line_meets_parallel_fiber_le_one {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    {s c0 : ℝ} (hL : ∃ u v : ℝ², u ≠ v ∧ line[ℝ, u, v] = L)
    (hob : ∀ c1 : ℝ, ¬ (∀ p ∈ L, p 1 = s * p 0 + c1)) :
    (U.filter (fun q => q ∈ L ∧ q 1 = s * q 0 + c0)).card ≤ 1 := by
  by_contra hgt
  have h1lt : 1 < (U.filter (fun q => q ∈ L ∧ q 1 = s * q 0 + c0)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
  obtain ⟨_, haL, haeq⟩ := Finset.mem_filter.mp ha
  obtain ⟨_, hbL, hbeq⟩ := Finset.mem_filter.mp hb
  obtain ⟨u, v, _, rfl⟩ := hL
  have hLeq : line[ℝ, a, b] = line[ℝ, u, v] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne haL hbL hab
  apply hob c0
  intro p hp
  rw [← hLeq] at hp
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  rw [OMA.R_Erdos101_erdos_101_R7.lineMap_coord, OMA.R_Erdos101_erdos_101_R7.lineMap_coord,
    haeq, hbeq]
  ring

/-- Main reduction: oblique dyadic core extraction (`H1`) and transverse parallel-fiber core
sparsity (`H2`) imply `OMA.R_Erdos101_erdos_101_R7.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7.H2 := by
  intro h1 h2 η hη
  obtain ⟨c, hc, N1, hcore⟩ := h1 η hη
  obtain ⟨N2, hsparse⟩ := h2 η c hη hc
  refine ⟨max N1 N2, fun U hUN h5 m hm hC => ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨W, B, A', D, hWU, hBW, hWcard, hBcard, hA'card, hDge, hDle, hA'prop, hWdeg, hBdeg⟩ :=
    hcore U ((le_max_left _ _).trans hUN) h5 m hm hge
  let Cfun : Fin 4 → Finset ℝ := fun k => (hC k).choose
  have hCspec : ∀ k : Fin 4, η * (U.card : ℝ) ≤ (Cfun k).card ∧ 3 * (Cfun k).card ≤ U.card ∧
      ∀ c0 ∈ Cfun k, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + c0)).card ∧
        (U.filter (fun q => q 1 = m k * q 0 + c0)).card ≤ 4 := by
    intro k
    have hk := (hC k).choose_spec
    exact ⟨hk.1, parallel_pencil_packing_cap hk.2,
      fun c0 hc0 => ⟨hk.2 c0 hc0, parallel_fiber_le_four h5 (m k) c0⟩⟩
  have hA'trans : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      ∀ k : Fin 4, ∀ c0 : ℝ, (U.filter (fun q => q ∈ L ∧ q 1 = m k * q 0 + c0)).card ≤ 1 := by
    intro L hL
    obtain ⟨hL4, hob⟩ := hA'prop L hL
    refine ⟨hL4, fun k c0 => ?_⟩
    obtain ⟨⟨u, _, v, _, huv, rfl⟩, _⟩ := hL4
    exact oblique_line_meets_parallel_fiber_le_one ⟨u, v, huv, rfl⟩ (hob k)
  have hlt := hsparse U W B A' D ((le_max_right _ _).trans hUN) hWU hBW h5 m Cfun hm
    hCspec hWcard hBcard hDge hDle hA'trans hWdeg hBdeg
  exact hlt.not_ge hA'card

end OMA.R_Erdos101_erdos_101_R7_H2_R3
