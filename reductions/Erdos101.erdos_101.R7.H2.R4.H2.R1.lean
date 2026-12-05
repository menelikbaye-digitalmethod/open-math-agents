import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4

/-!
# Reduction of `Erdos101.erdos_101.R7.H2.R4.H2`: 16-packing cutoff, parallel-pencil absorption,
strict 4-pencil transversality, hinge energy, and dyadic degree bucketing

Target `OMA.R_Erdos101_erdos_101_R7_H2_R4.H2` asks for subquadratic sparsity
`(Q.card : ℝ) < ρ * U.card ^ 2` of a minimum-degree rainbow 4-web `Q` of four-point lines
inside a five-free planar set `U ⊆ ℝ²` carrying four distinct `[3, 4]`-fiber parallel pencils
`(m, C)` (`η ≤ 1 / 3`) and satisfying degree-`≤ 3` cubic curve exclusion.

We prove unconditionally:
1. Exact 4-partite pair-packing cutoff (`sixteen_mul_Q_le_W_sq`): applying
   `four_web_card_le_prod` to all 6 pairs `(Ui, Uj)` yields `16 * Q.card ≤ W.card ^ 2 ≤ U.card ^ 2`,
   discharging the regime `1 / 16 < ρ` unconditionally.
2. Parallel-pencil absorption (`parallel_blocks_card_le`): at most `∑ k : Fin 4, (C k).card ≤
   (4 / 3) * U.card` blocks of `Q` coincide with one of the parallel fibers `{q ∈ U | q 1 =
   m k * q 0 + t}` (`t ∈ C k`). Hence for `8 / (3 * ρ) < U.card`, the remaining subfamily `Qtr`
   carries at least `(ρ / 2) * U.card ^ 2` blocks whenever `ρ * U.card ^ 2 ≤ Q.card`.
3. Strict 4-pencil transversality (`transversal_meets_parallel_le_one`): every block `F ∈ Qtr`
   intersects every parallel pencil line `y = m k * x + t` (`k : Fin 4`, `t ∈ C k`) in at most
   `1` point.
4. Star degree cap and Cauchy-Schwarz hinge energy on `W` (`transversal_star_cap`,
   `transversal_hinge_energy`): `3 * deg_{Qtr}(p) ≤ W.card - 1` for every `p ∈ W`, and
   `16 * Qtr.card ^ 2 ≤ W.card * ∑ p ∈ W, deg_{Qtr}(p) ^ 2`.

This splits `R7.H2.R4.H2` into:
- `H1`: dyadic popular-degree shell extraction for dense 4-uniform pair-packed hypergraphs;
- `H2`: subquadratic sparsity `(Q.card : ℝ) < (ρ / 2) * U.card ^ 2` for `0 < ρ ≤ 1 / 16` on
  strictly 4-pencil-transversal rainbow 4-webs equipped with hinge energy, cubic exclusion,
  and a dyadic near-regular popular-degree shell `(B, D)`.
-/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R1

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R7
open OMA.R_Erdos101_erdos_101_R7_H2_R4
open scoped Classical Finset

/-- Dyadic popular-degree shell extraction for dense 4-uniform pair-packed hypergraphs:
given `ρ > 0`, any sufficiently large `W, Q` with 4-point blocks `F ⊆ W`, star degree cap
`3 * deg_Q(p) ≤ |W| - 1`, and `ρ * |W|^2 ≤ |Q|` admits a linear-size subset `B ⊆ W` and
linear scale `D` (`3 * D ≤ |W|`) with `D ≤ deg_Q(p) < 2 * D` for every `p ∈ B`. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (W : Finset ℝ²) (Q : Finset (Finset ℝ²)), N ≤ W.card →
      (∀ F ∈ Q, F ⊆ W ∧ F.card = 4) →
      (∀ p ∈ W, 3 * (Q.filter (fun F => p ∈ F)).card ≤ W.card - 1) →
      ρ * (W.card : ℝ) ^ 2 ≤ Q.card →
      ∃ B : Finset ℝ², ∃ D : ℕ,
        B ⊆ W ∧ c * (W.card : ℝ) ≤ B.card ∧
        c * (W.card : ℝ) ≤ D ∧ 3 * D ≤ W.card ∧
        ∀ p ∈ B,
          D ≤ (Q.filter (fun F => p ∈ F)).card ∧
          (Q.filter (fun F => p ∈ F)).card < 2 * D

/-- Core: subquadratic sparsity `(Q.card : ℝ) < (ρ / 2) * U.card ^ 2` for `0 < ρ ≤ 1 / 16` on
strictly 4-pencil-transversal rainbow 4-webs `Q` equipped with four `[3, 4]`-fiber parallel
pencils, Cauchy-Schwarz hinge energy, dyadic regular degree shell `(B, D)`, and cubic
curve exclusion (`deg P ≤ 3 → ≤ 3` blocks). -/
def H2 : Prop :=
  ∀ η ρ c : ℝ, 0 < η → η ≤ 1 / 3 → 0 < ρ → ρ ≤ 1 / 16 → 0 < c → ∃ N : ℕ,
    ∀ (U U0 U1 U2 U3 B : Finset ℝ²) (Q : Finset (Finset ℝ²)) (D : ℕ),
      let W := U0 ∪ U1 ∪ U2 ∪ U3
      N ≤ W.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
      Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
      ∀ (m : Fin 4 → ℝ) (C : Fin 4 → Finset ℝ), Function.Injective m →
        (∀ k : Fin 4, η * (U.card : ℝ) ≤ (C k).card ∧ 3 * (C k).card ≤ U.card ∧
          ∀ t ∈ C k, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + t)).card ∧
            (U.filter (fun q => q 1 = m k * q 0 + t)).card ≤ 4) →
        ρ * (U.card : ℝ) ≤ U0.card → ρ * (U.card : ℝ) ≤ U1.card →
        ρ * (U.card : ℝ) ≤ U2.card → ρ * (U.card : ℝ) ≤ U3.card →
        (∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
          (F ∩ U0).card = 1 ∧ (F ∩ U1).card = 1 ∧ (F ∩ U2).card = 1 ∧ (F ∩ U3).card = 1 ∧
          (∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L)) ∧
          ∀ k : Fin 4, ∀ t ∈ C k, (F.filter (fun q => q 1 = m k * q 0 + t)).card ≤ 1) →
        16 * Q.card ^ 2 ≤ W.card * ∑ p ∈ W, (Q.filter (fun F => p ∈ F)).card ^ 2 →
        B ⊆ W → c * (W.card : ℝ) ≤ B.card →
        c * (W.card : ℝ) ≤ D → 3 * D ≤ W.card →
        (∀ p ∈ B, D ≤ (Q.filter (fun F => p ∈ F)).card ∧
          (Q.filter (fun F => p ∈ F)).card < 2 * D) →
        (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
          (Q.filter (fun F => ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
        (Q.card : ℝ) < (ρ / 2) * (U.card : ℝ) ^ 2

/-- Exact 4-partite pair-packing cutoff: if `q ≤ n_i * n_j` for all 6 pairs among four
parts, then `16 * q ≤ (n0 + n1 + n2 + n3) ^ 2`. -/
theorem sixteen_mul_Q_le_sum_sq {n0 n1 n2 n3 q : ℕ}
    (h01 : q ≤ n0 * n1) (h02 : q ≤ n0 * n2) (h03 : q ≤ n0 * n3)
    (h12 : q ≤ n1 * n2) (h13 : q ≤ n1 * n3) (h23 : q ≤ n2 * n3) :
    16 * q ≤ (n0 + n1 + n2 + n3) ^ 2 := by
  have hreal : (16 : ℝ) * (q : ℝ) ≤ ((n0 : ℝ) + n1 + n2 + n3) ^ 2 := by
    have r01 : (q : ℝ) ≤ (n0 : ℝ) * n1 := by exact_mod_cast h01
    have r02 : (q : ℝ) ≤ (n0 : ℝ) * n2 := by exact_mod_cast h02
    have r03 : (q : ℝ) ≤ (n0 : ℝ) * n3 := by exact_mod_cast h03
    have r12 : (q : ℝ) ≤ (n1 : ℝ) * n2 := by exact_mod_cast h12
    have r13 : (q : ℝ) ≤ (n1 : ℝ) * n3 := by exact_mod_cast h13
    have r23 : (q : ℝ) ≤ (n2 : ℝ) * n3 := by exact_mod_cast h23
    have hsq :
        3 * ((n0 : ℝ) + n1 + n2 + n3) ^ 2 -
        8 * ((n0 : ℝ) * n1 + n0 * n2 + n0 * n3 + n1 * n2 + n1 * n3 + n2 * n3) =
        ((n0 : ℝ) - n1) ^ 2 + ((n0 : ℝ) - n2) ^ 2 + ((n0 : ℝ) - n3) ^ 2 +
        ((n1 : ℝ) - n2) ^ 2 + ((n1 : ℝ) - n3) ^ 2 + ((n2 : ℝ) - n3) ^ 2 := by ring
    have hnn : (0 : ℝ) ≤
        ((n0 : ℝ) - n1) ^ 2 + ((n0 : ℝ) - n2) ^ 2 + ((n0 : ℝ) - n3) ^ 2 +
        ((n1 : ℝ) - n2) ^ 2 + ((n1 : ℝ) - n3) ^ 2 + ((n2 : ℝ) - n3) ^ 2 := by positivity
    linarith
  exact_mod_cast hreal

/-- Any line spanned by two distinct points on `y = s * x + t` coincides identically with
`{q | q 1 = s * q 0 + t}`. -/
lemma line_eq_parallel_graph {s t : ℝ} {a b : ℝ²} (hab : a ≠ b)
    (ha : a 1 = s * a 0 + t) (hb : b 1 = s * b 0 + t) (q : ℝ²) :
    q ∈ line[ℝ, a, b] ↔ q 1 = s * q 0 + t := by
  have hdx : b 0 - a 0 ≠ 0 := by
    intro h0
    apply hab
    have hx : a 0 = b 0 := (sub_eq_zero.mp h0).symm
    have hy : a 1 = b 1 := by rw [ha, hb, hx]
    ext i; fin_cases i
    · exact hx
    · exact hy
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [ha, hb]
    ring
  · intro hq
    refine ⟨(q 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hdx]
      ring
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [ha, hb, hq]
      field_simp [hdx]
      ring

/-- Strict pencil transversality: a four-point-line block `F = U.filter (· ∈ L)` that does not
equal the parallel fiber `U.filter (q 1 = s * q 0 + t)` meets that fiber in at most `1` point. -/
theorem transversal_meets_parallel_le_one {U F : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (hF : F = U.filter (fun q => q ∈ L))
    {s t : ℝ} (hne : F ≠ U.filter (fun q => q 1 = s * q 0 + t)) :
    (F.filter (fun q => q 1 = s * q 0 + t)).card ≤ 1 := by
  by_contra hgt
  have h1 : 1 < (F.filter (fun q => q 1 = s * q 0 + t)).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  obtain ⟨haF, haG⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbF, hbG⟩ := Finset.mem_filter.mp hb
  have haL : a ∈ L := (Finset.mem_filter.mp (hF ▸ haF)).2
  have hbL : b ∈ L := (Finset.mem_filter.mp (hF ▸ hbF)).2
  have hLeq : line[ℝ, a, b] = L := line_through hL haL hbL hab
  apply hne
  rw [hF]
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hqU, hqL⟩
    exact ⟨hqU, (line_eq_parallel_graph hab haG hbG q).mp (hLeq.symm ▸ hqL)⟩
  · rintro ⟨hqU, hqG⟩
    exact ⟨hqU, hLeq ▸ (line_eq_parallel_graph hab haG hbG q).mpr hqG⟩

/-- Parallel-pencil absorption cap: at most `(4 / 3) * U.card` blocks of `Q` can coincide with a
parallel fiber `U.filter (q 1 = m k * q 0 + t)` (`k : Fin 4`, `t ∈ C k`). -/
theorem parallel_blocks_card_le {U : Finset ℝ²} {Q : Finset (Finset ℝ²)}
    {m : Fin 4 → ℝ} {C : Fin 4 → Finset ℝ}
    (hCcap : ∀ k : Fin 4, 3 * (C k).card ≤ U.card) :
    3 * (Q.filter (fun F => ∃ k : Fin 4, ∃ t ∈ C k,
      F = U.filter (fun q => q 1 = m k * q 0 + t))).card ≤ 4 * U.card := by
  let S := (Finset.univ : Finset (Fin 4)).biUnion
    (fun k => (C k).image (fun t => U.filter (fun q => q 1 = m k * q 0 + t)))
  have hsub : Q.filter (fun F => ∃ k : Fin 4, ∃ t ∈ C k,
      F = U.filter (fun q => q 1 = m k * q 0 + t)) ⊆ S := by
    intro F hF
    obtain ⟨_, k, t, htC, rfl⟩ := Finset.mem_filter.mp hF
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ htC⟩
  have hScard : S.card ≤ ∑ k : Fin 4, (C k).card := by
    calc S.card ≤ ∑ k ∈ (Finset.univ : Finset (Fin 4)),
          ((C k).image (fun t => U.filter (fun q => q 1 = m k * q 0 + t))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin 4)), (C k).card :=
          Finset.sum_le_sum fun k _ => Finset.card_image_le
  have hsum3 : 3 * ∑ k : Fin 4, (C k).card ≤ 4 * U.card := by
    calc 3 * ∑ k : Fin 4, (C k).card = ∑ k : Fin 4, 3 * (C k).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _k : Fin 4, U.card := Finset.sum_le_sum fun k _ => hCcap k
      _ = 4 * U.card := by simp
  calc 3 * (Q.filter (fun F => ∃ k : Fin 4, ∃ t ∈ C k,
        F = U.filter (fun q => q 1 = m k * q 0 + t))).card
      ≤ 3 * S.card := Nat.mul_le_mul_left 3 (Finset.card_le_card hsub)
    _ ≤ 3 * ∑ k : Fin 4, (C k).card := Nat.mul_le_mul_left 3 hScard
    _ ≤ 4 * U.card := hsum3

/-- Star degree cap on `W`: any 4-point-line block family `Q` inside `W ⊆ U` satisfies
`3 * (Q.filter (p ∈ ·)).card ≤ W.card - 1` for every `p ∈ W`. -/
theorem transversal_star_cap {U W : Finset ℝ²} {Q : Finset (Finset ℝ²)}
    (hQ : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
      ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L))
    {p : ℝ²} (hp : p ∈ W) :
    3 * (Q.filter (fun F => p ∈ F)).card ≤ W.card - 1 := by
  let Qp := Q.filter (fun F => p ∈ F)
  let others (F : Finset ℝ²) : Finset ℝ² := F.erase p
  have hsub : Qp.biUnion others ⊆ W.erase p := by
    intro q hq
    obtain ⟨F, hF, hqF⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqF'⟩ := Finset.mem_erase.mp hqF
    exact Finset.mem_erase.mpr ⟨hqp, (hQ F (Finset.mem_filter.mp hF).1).1 hqF'⟩
  have hdisj : Set.PairwiseDisjoint (Qp : Set (Finset ℝ²)) others := by
    intro F1 hF1 F2 hF2 hne
    obtain ⟨h1Q, hp1⟩ := Finset.mem_filter.mp hF1
    obtain ⟨h2Q, hp2⟩ := Finset.mem_filter.mp hF2
    obtain ⟨_, _, L1, hL1, hF1eq⟩ := hQ F1 h1Q
    obtain ⟨_, _, L2, hL2, hF2eq⟩ := hQ F2 h2Q
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
    obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
    exact hne (four_block_unique_of_two_pts hL1 hL2 hF1eq hF2eq hqp.symm hp1 hq1' hp2 hq2')
  have hcard : ∀ F ∈ Qp, (others F).card = 3 := by
    intro F hF
    obtain ⟨hFQ, hpF⟩ := Finset.mem_filter.mp hF
    dsimp only [others]
    rw [Finset.card_erase_of_mem hpF, (hQ F hFQ).2.1]
  calc 3 * Qp.card = ∑ F ∈ Qp, (others F).card := by
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Qp.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (W.erase p).card := Finset.card_le_card hsub
    _ = W.card - 1 := Finset.card_erase_of_mem hp

/-- Cauchy-Schwarz hinge energy for any 4-uniform block family `Q` on `W`:
`16 * Q.card ^ 2 ≤ W.card * ∑ p ∈ W, (Q.filter (p ∈ ·)).card ^ 2`. -/
theorem transversal_hinge_energy {W : Finset ℝ²} {Q : Finset (Finset ℝ²)}
    (hQ : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4) :
    16 * Q.card ^ 2 ≤ W.card * ∑ p ∈ W, (Q.filter (fun F => p ∈ F)).card ^ 2 := by
  let deg (p : ℝ²) : ℕ := (Q.filter (fun F => p ∈ F)).card
  have hdouble : ∑ p ∈ W, deg p = 4 * Q.card := by
    have hcomm : ∑ p ∈ W, deg p = ∑ F ∈ Q, (W.filter (fun p => p ∈ F)).card := by
      simp only [deg, Finset.card_filter]
      exact Finset.sum_comm
    have h4 : ∀ F ∈ Q, (W.filter (fun p => p ∈ F)).card = 4 := by
      intro F hF
      have heq : W.filter (fun p => p ∈ F) = F := by
        ext p
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hp => (hQ F hF).1 hp
      rw [heq, (hQ F hF).2]
    rw [hcomm, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcs_real :
      (∑ p ∈ W, (deg p : ℝ)) ^ 2 ≤ (W.card : ℝ) * ∑ p ∈ W, (deg p : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ p ∈ W, ∑ q ∈ W, ((deg p : ℝ) - (deg q : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp :
        ∑ p ∈ W, ∑ q ∈ W, ((deg p : ℝ) - (deg q : ℝ)) ^ 2 =
        2 * (W.card : ℝ) * ∑ p ∈ W, (deg p : ℝ) ^ 2 - 2 * (∑ p ∈ W, (deg p : ℝ)) ^ 2 := by
      have h1 : ∀ p ∈ W,
          ∑ q ∈ W, ((deg p : ℝ) - (deg q : ℝ)) ^ 2 =
          (W.card : ℝ) * (deg p : ℝ) ^ 2 - 2 * (deg p : ℝ) * (∑ q ∈ W, (deg q : ℝ)) +
            ∑ q ∈ W, (deg q : ℝ) ^ 2 := by
        intro p _
        have hsq : ∀ q ∈ W,
            ((deg p : ℝ) - (deg q : ℝ)) ^ 2 =
            (deg p : ℝ) ^ 2 - 2 * (deg p : ℝ) * (deg q : ℝ) + (deg q : ℝ) ^ 2 := by
          intro q _; ring
        rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid :
          ∑ p ∈ W, 2 * (deg p : ℝ) * (∑ q ∈ W, (deg q : ℝ)) =
          2 * (∑ p ∈ W, (deg p : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [hmid]; ring
    linarith
  have hcs_nat : (∑ p ∈ W, deg p) ^ 2 ≤ W.card * ∑ p ∈ W, deg p ^ 2 := by
    exact_mod_cast hcs_real
  have hsq : 16 * Q.card ^ 2 = (4 * Q.card) ^ 2 := by ring
  rw [hsq, ← hdouble]
  exact hcs_nat

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R4.H2 := by
  intro h1 h2 η ρ hη hη3 hρ
  by_cases hbig : 1 / 16 < ρ
  · refine ⟨1, fun U U0 U1 U2 U3 Q hW1 hWU _ d01 d02 d03 d12 d13 d23 _ _ _ _ _ _ _ _ _ hQ _ _ => ?_⟩
    let W := U0 ∪ U1 ∪ U2 ∪ U3
    change 1 ≤ W.card at hW1
    have hQL : ∀ F ∈ Q, ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L) :=
      fun F hF => (hQ F hF).2.2.2.2.2.2
    have hmem : ∀ (X : Finset ℝ²) (F : Finset ℝ²), (F ∩ X).card = 1 → ∃ x ∈ X, x ∈ F := by
      intro X F hc
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (F ∩ X).card)
      obtain ⟨hxF, hxX⟩ := Finset.mem_inter.mp hx
      exact ⟨x, hxX, hxF⟩
    have h01 := four_web_card_le_prod d01 hQL
      (fun F hF => ⟨hmem U0 F (hQ F hF).2.2.1, hmem U1 F (hQ F hF).2.2.2.1⟩)
    have h02 := four_web_card_le_prod d02 hQL
      (fun F hF => ⟨hmem U0 F (hQ F hF).2.2.1, hmem U2 F (hQ F hF).2.2.2.2.1⟩)
    have h03 := four_web_card_le_prod d03 hQL
      (fun F hF => ⟨hmem U0 F (hQ F hF).2.2.1, hmem U3 F (hQ F hF).2.2.2.2.2.1⟩)
    have h12 := four_web_card_le_prod d12 hQL
      (fun F hF => ⟨hmem U1 F (hQ F hF).2.2.2.1, hmem U2 F (hQ F hF).2.2.2.2.1⟩)
    have h13 := four_web_card_le_prod d13 hQL
      (fun F hF => ⟨hmem U1 F (hQ F hF).2.2.2.1, hmem U3 F (hQ F hF).2.2.2.2.2.1⟩)
    have h23 := four_web_card_le_prod d23 hQL
      (fun F hF => ⟨hmem U2 F (hQ F hF).2.2.2.2.1, hmem U3 F (hQ F hF).2.2.2.2.2.1⟩)
    have h16 := sixteen_mul_Q_le_sum_sq h01 h02 h03 h12 h13 h23
    have hWsum : U0.card + U1.card + U2.card + U3.card = W.card := by
      have d01_2 : Disjoint (U0 ∪ U1) U2 := Finset.disjoint_union_left.mpr ⟨d02, d12⟩
      have d012_3 : Disjoint (U0 ∪ U1 ∪ U2) U3 :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩
      dsimp only [W]
      rw [Finset.card_union_of_disjoint d012_3, Finset.card_union_of_disjoint d01_2,
        Finset.card_union_of_disjoint d01]
    have hWUcard : W.card ≤ U.card := Finset.card_le_card hWU
    have h16U : 16 * Q.card ≤ U.card ^ 2 := by
      calc 16 * Q.card ≤ (U0.card + U1.card + U2.card + U3.card) ^ 2 := h16
        _ = W.card ^ 2 := by rw [hWsum]
        _ ≤ U.card ^ 2 := Nat.pow_le_pow_left hWUcard 2
    have h16R : (16 : ℝ) * (Q.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by exact_mod_cast h16U
    have hUpos : (0 : ℝ) < (U.card : ℝ) ^ 2 := by
      have hUp : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
      positivity
    have hlt : (1 / 16 : ℝ) * (U.card : ℝ) ^ 2 < ρ * (U.card : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hbig hUpos
    linarith
  · have hρ16 : ρ ≤ 1 / 16 := not_lt.mp hbig
    have hρ2 : 0 < ρ / 2 := by linarith
    obtain ⟨c, hc, N1, hbuck⟩ := h1 (ρ / 2) hρ2
    obtain ⟨N2, hcore⟩ := h2 η ρ c hη hη3 hρ hρ16 hc
    obtain ⟨N3, hN3⟩ := exists_nat_gt (8 / (3 * ρ))
    refine ⟨max (max N1 N2) (max N3 1), ?_⟩
    intro U U0 U1 U2 U3 Q W hWN hWU h5 d01 d02 d03 d12 d13 d23 m C hminj hC _ hU0 hU1 hU2 hU3 hQ _ hcub
    by_contra hnotlt
    have hQge : ρ * (U.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := not_lt.mp hnotlt
    have hN1 : N1 ≤ W.card := (le_max_left N1 N2).trans ((le_max_left _ _).trans hWN)
    have hN2 : N2 ≤ W.card := (le_max_right N1 N2).trans ((le_max_left _ _).trans hWN)
    have hN3_le : N3 ≤ W.card := (le_max_left N3 1).trans ((le_max_right _ _).trans hWN)
    have hW1 : 1 ≤ W.card := (le_max_right N3 1).trans ((le_max_right _ _).trans hWN)
    have hWUcard : W.card ≤ U.card := Finset.card_le_card hWU
    let isPar (F : Finset ℝ²) : Prop :=
      ∃ k : Fin 4, ∃ t ∈ C k, F = U.filter (fun q => q 1 = m k * q 0 + t)
    let Qpar := Q.filter isPar
    let Qtr := Q.filter (fun F => ¬ isPar F)
    have hpart : Qpar.card + Qtr.card = Q.card := by
      have hdisj : Disjoint Qpar Qtr := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : Qpar ∪ Qtr = Q := by
        ext F; simp only [Qpar, Qtr, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
          fun h => (em (isPar F)).elim (fun hp => Or.inl ⟨h, hp⟩) (fun hp => Or.inr ⟨h, hp⟩)⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hQpar_cap : 3 * Qpar.card ≤ 4 * U.card :=
      parallel_blocks_card_le (fun k => (hC k).2.1)
    have hQpar_small : (Qpar.card : ℝ) < (ρ / 2) * (U.card : ℝ) ^ 2 := by
      have h3ρ : 0 < 3 * ρ := by linarith
      have hUgt : 8 / (3 * ρ) < (U.card : ℝ) :=
        lt_of_lt_of_le hN3 (by exact_mod_cast (hN3_le.trans hWUcard))
      have h8lt : 8 < 3 * ρ * (U.card : ℝ) := by
        have := (div_lt_iff₀ h3ρ).mp hUgt
        linarith
      have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast (by omega : 0 < U.card)
      have hQparR : (3 : ℝ) * (Qpar.card : ℝ) ≤ 4 * (U.card : ℝ) := by exact_mod_cast hQpar_cap
      have hmul : 8 * (U.card : ℝ) < (3 * ρ * (U.card : ℝ)) * (U.card : ℝ) :=
        mul_lt_mul_of_pos_right h8lt hUpos
      have hsq : (3 * ρ * (U.card : ℝ)) * (U.card : ℝ) = 3 * ρ * (U.card : ℝ) ^ 2 := by ring
      linarith
    have hQtr_ge_U : (ρ / 2) * (U.card : ℝ) ^ 2 ≤ (Qtr.card : ℝ) := by
      have hpartR : (Qpar.card : ℝ) + (Qtr.card : ℝ) = (Q.card : ℝ) := by exact_mod_cast hpart
      linarith
    have hQtr_ge_W : (ρ / 2) * (W.card : ℝ) ^ 2 ≤ (Qtr.card : ℝ) := by
      have hleR : (W.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hWUcard
      have hnn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
      have hsq : (W.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_left hsq (le_of_lt hρ2)).trans hQtr_ge_U
    have hQtr_basic : ∀ F ∈ Qtr, F ⊆ W ∧ F.card = 4 ∧
        ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L) := by
      intro F hF
      have hFQ := (Finset.mem_filter.mp hF).1
      exact ⟨(hQ F hFQ).1, (hQ F hFQ).2.1, (hQ F hFQ).2.2.2.2.2.2⟩
    have hQtr_star : ∀ p ∈ W, 3 * (Qtr.filter (fun F => p ∈ F)).card ≤ W.card - 1 :=
      fun p hp => transversal_star_cap hQtr_basic hp
    obtain ⟨B, D, hBW, hBcard, hDge, hDle, hBdeg⟩ :=
      hbuck W Qtr hN1 (fun F hF => ⟨(hQtr_basic F hF).1, (hQtr_basic F hF).2.1⟩)
        hQtr_star hQtr_ge_W
    have hQtr_full : ∀ F ∈ Qtr, F ⊆ W ∧ F.card = 4 ∧
        (F ∩ U0).card = 1 ∧ (F ∩ U1).card = 1 ∧ (F ∩ U2).card = 1 ∧ (F ∩ U3).card = 1 ∧
        (∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L)) ∧
        ∀ k : Fin 4, ∀ t ∈ C k, (F.filter (fun q => q 1 = m k * q 0 + t)).card ≤ 1 := by
      intro F hF
      obtain ⟨hFQ, hnotpar⟩ := Finset.mem_filter.mp hF
      obtain ⟨hFW, hF4, h0, h1', h2', h3', L, hL, hFL⟩ := hQ F hFQ
      refine ⟨hFW, hF4, h0, h1', h2', h3', ⟨L, hL, hFL⟩, fun k t htC => ?_⟩
      refine transversal_meets_parallel_le_one hL hFL fun heq => ?_
      exact hnotpar ⟨k, t, htC, heq⟩
    have henergy : 16 * Qtr.card ^ 2 ≤
        W.card * ∑ p ∈ W, (Qtr.filter (fun F => p ∈ F)).card ^ 2 :=
      transversal_hinge_energy (fun F hF => ⟨(hQtr_basic F hF).1, (hQtr_basic F hF).2.1⟩)
    have hQtr_cub : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (Qtr.filter (fun F => ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 := by
      intro P hP hPdeg
      refine (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ Q))).trans
        (hcub P hP hPdeg)
    have hQtr_lt := hcore U U0 U1 U2 U3 B Qtr D hN2 hWU h5 d01 d02 d03 d12 d13 d23
      m C hminj hC hU0 hU1 hU2 hU3 hQtr_full henergy hBW hBcard hDge hDle hBdeg hQtr_cub
    linarith

end OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R1
