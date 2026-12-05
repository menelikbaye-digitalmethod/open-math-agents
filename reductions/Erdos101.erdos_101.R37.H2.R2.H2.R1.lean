import OMAReductions.R_Erdos101_erdos_101_R37_H2_R2
import Mathlib

/-!
# Exact 4-Partite Rainbow Identification, `512 < ρ ^ 5` Cutoff, and Minimum-Degree Peeling (`R37.H2.R2.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R37_H2_R2.H2` (upper bound `< (ρ ^ 5 / 512) * n ^ 2` on common
secants `sec 0 1 ∩ sec 2 3` of four x-ordered strips `B : Fin 4 → Finset ℝ²`) by proving
unconditionally:

1. **Pairwise strip disjointness (`blocks_pairwise_disjoint`)**: strict x-coordinate ordering
   `p 0 < q 0` for `i < j` makes `B 0, B 1, B 2, B 3` pairwise disjoint.
2. **Exact 4-point rainbow identification (`secant_inter_rainbow`)**: every common secant
   `L ∈ sec 0 1 ∩ sec 2 3` intersects each of the four disjoint strips `B 0, B 1, B 2, B 3`, and
   `NonCollinearFor 5 (⋃ B i)` forbids a fifth point, forcing `((B i).filter (· ∈ L)).card = 1`
   for every `i : Fin 4` and `L ∈ linesWithPointsFor 4 (⋃ B i)`.
3. **Universal large-`ρ` cutoff (`512 < ρ ^ 5`)**: since `(sec 0 1 ∩ sec 2 3).card ≤ n ^ 2`,
   every `ρ` with `512 < ρ ^ 5` is settled unconditionally with `N = 1`.

In the remaining regime `ρ ^ 5 ≤ 512`, this splits `R37.H2.R2.H2` into:
- `H1`: iterative 4-partite rainbow minimum-degree peeling (`c ↦ c / 4`), extracting sub-strips
  `U i ⊆ B i` and `A' ⊆ A` with `|A'| ≥ (c / 4) * n ^ 2`, `|U i| ≥ (c / 4) * n`, and minimum
  `A'`-degree `(c / 4) * n` on every strip `U i`;
- `H2`: absence of such strictly minimum-degree, x-ordered 4-partite rainbow cores under the
  hereditary four-point-line density cap `(9 * ρ / 8) * |C| ^ 2`.
-/

namespace OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Iterative 4-partite rainbow minimum-degree peeling: from pairwise disjoint sets `B i` of size
at most `n` and a rainbow family `A` of size `≥ c * n ^ 2` (`0 < c ≤ 1`), extract `U i ⊆ B i` and
`A' ⊆ A` with exact 1-point traces on each `U i`, `|A'| ≥ (c / 4) * n ^ 2`, `|U i| ≥ (c / 4) * n`,
and minimum `A'`-degree `(c / 4) * n` on every part `U i`. -/
def H1 : Prop :=
  ∀ (c : ℝ) (n : ℕ) (B : Fin 4 → Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    0 < c → c ≤ 1 → 1 ≤ n →
    (∀ i, (B i).card ≤ n) →
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
    (∀ L ∈ A, ∀ i, ((B i).filter (fun p => p ∈ L)).card = 1) →
    c * (n : ℝ) ^ 2 ≤ (A.card : ℝ) →
    ∃ (U : Fin 4 → Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)),
      (∀ i, U i ⊆ B i) ∧ A' ⊆ A ∧
      (∀ L ∈ A', ∀ i, ((U i).filter (fun p => p ∈ L)).card = 1) ∧
      (c / 4) * (n : ℝ) ^ 2 ≤ (A'.card : ℝ) ∧
      (∀ i, (c / 4) * (n : ℝ) ≤ ((U i).card : ℝ)) ∧
      (∀ i, ∀ p ∈ U i, (c / 4) * (n : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ))

/-- Minimum-degree x-ordered 4-partite rainbow core in `ρ ^ 5 ≤ 512`, equipped with exact 1-point
strip traces, linear strip sizes `(ρ ^ 5 / 2048) * n`, linear minimum degree, and the hereditary
four-point-line density cap `(9 * ρ / 8) * |C| ^ 2`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ^ 5 ≤ 512 → ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (U : Fin 4 → Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)),
      (∀ i, (U i).card ≤ n) →
      (∀ i, (ρ ^ 5 / 2048) * (n : ℝ) ≤ ((U i).card : ℝ)) →
      (∀ i j, i < j → ∀ p ∈ U i, ∀ q ∈ U j, p 0 < q 0) →
      NonCollinearFor 5 ((Finset.univ.biUnion U : Finset ℝ²) : Set ℝ²) →
      (∀ C : Finset ℝ², C ⊆ Finset.univ.biUnion U → M ≤ C.card →
        ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ) ≤ (9 * ρ / 8) * (C.card : ℝ) ^ 2) →
      (∀ L ∈ A', L ∈ linesWithPointsFor 4 ((Finset.univ.biUnion U : Finset ℝ²) : Set ℝ²) ∧
        ∀ i, ((U i).filter (fun p => p ∈ L)).card = 1) →
      (∀ i, ∀ p ∈ U i, (ρ ^ 5 / 2048) * (n : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) →
      (A'.card : ℝ) < (ρ ^ 5 / 2048) * (n : ℝ) ^ 2

lemma blocks_pairwise_disjoint {B : Fin 4 → Finset ℝ²}
    (hord : ∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, p 0 < q 0) :
    ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro p hpi hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact lt_irrefl (p 0) (hord i j hlt p hpi p hpj)
  · exact lt_irrefl (p 0) (hord j i hgt p hpj p hpi)

lemma card_line_le_four {S : Finset ℝ²} (hNC : NonCollinearFor 5 (S : Set ℝ²))
    {a b : ℝ²} : (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  have hge5 : 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge5
  apply hNC (T : Set ℝ²)
    (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset _ _)))
    T.finite_toSet (by simpa using hTcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, fun p hp => ?_⟩
  have hpL : p ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hTsub (Finset.mem_coe.mp hp))).2
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
  refine ⟨r, ?_⟩
  rw [← hr, AffineMap.lineMap_apply]

lemma secant_inter_rainbow {B : Fin 4 → Finset ℝ²}
    (hord : ∀ i j, i < j → ∀ p ∈ B i, ∀ q ∈ B j, p 0 < q 0)
    (hNC : NonCollinearFor 5 ((Finset.univ.biUnion B : Finset ℝ²) : Set ℝ²))
    {L : AffineSubspace ℝ ℝ²}
    (h01 : L ∈ Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B 0) (B 1))
    (h23 : L ∈ Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B 2) (B 3)) :
    L ∈ linesWithPointsFor 4 ((Finset.univ.biUnion B : Finset ℝ²) : Set ℝ²) ∧
    ∀ i : Fin 4, ((B i).filter (fun p => p ∈ L)).card = 1 := by
  obtain ⟨p0, hp0, p1, hp1, rfl⟩ := Finset.mem_image₂.mp h01
  obtain ⟨p2, hp2, p3, hp3, hL23⟩ := Finset.mem_image₂.mp h23
  have hdisj := blocks_pairwise_disjoint hord
  set S := Finset.univ.biUnion B
  have hge1 : ∀ i : Fin 4, 1 ≤ ((B i).filter (fun p => p ∈ line[ℝ, p0, p1])).card := by
    intro i
    fin_cases i
    · exact Finset.card_pos.mpr ⟨p0, Finset.mem_filter.mpr ⟨hp0, left_mem_affineSpan_pair ℝ p0 p1⟩⟩
    · exact Finset.card_pos.mpr ⟨p1, Finset.mem_filter.mpr ⟨hp1, right_mem_affineSpan_pair ℝ p0 p1⟩⟩
    · exact Finset.card_pos.mpr ⟨p2, Finset.mem_filter.mpr ⟨hp2, hL23 ▸ left_mem_affineSpan_pair ℝ p2 p3⟩⟩
    · exact Finset.card_pos.mpr ⟨p3, Finset.mem_filter.mpr ⟨hp3, hL23 ▸ right_mem_affineSpan_pair ℝ p2 p3⟩⟩
  have hflt_union : S.filter (fun p => p ∈ line[ℝ, p0, p1]) =
      Finset.univ.biUnion (fun i : Fin 4 => (B i).filter (fun p => p ∈ line[ℝ, p0, p1])) := by
    ext p; simp [S, Finset.mem_filter, Finset.mem_biUnion]
  have hdisj_flt : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
      (fun i => (B i).filter (fun p => p ∈ line[ℝ, p0, p1])) := fun i _ j _ hij =>
    (hdisj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_eq : (S.filter (fun p => p ∈ line[ℝ, p0, p1])).card =
      ∑ i : Fin 4, ((B i).filter (fun p => p ∈ line[ℝ, p0, p1])).card := by
    rw [hflt_union, Finset.card_biUnion hdisj_flt]
  have hle4 : (S.filter (fun p => p ∈ line[ℝ, p0, p1])).card ≤ 4 := card_line_le_four hNC
  have hcard_each : ∀ i : Fin 4, ((B i).filter (fun p => p ∈ line[ℝ, p0, p1])).card = 1 := by
    have h4 : ∑ i : Fin 4, ((B i).filter (fun p => p ∈ line[ℝ, p0, p1])).card ≤ 4 := by omega
    rw [Fin.sum_univ_four] at h4
    have h0 := hge1 0; have h1 := hge1 1; have h2 := hge1 2; have h3 := hge1 3
    have hc0 : ((B 0).filter (fun p => p ∈ line[ℝ, p0, p1])).card = 1 := by omega
    have hc1 : ((B 1).filter (fun p => p ∈ line[ℝ, p0, p1])).card = 1 := by omega
    have hc2 : ((B 2).filter (fun p => p ∈ line[ℝ, p0, p1])).card = 1 := by omega
    have hc3 : ((B 3).filter (fun p => p ∈ line[ℝ, p0, p1])).card = 1 := by omega
    intro i; fin_cases i <;> assumption
  have hcard4 : (S.filter (fun p => p ∈ line[ℝ, p0, p1])).card = 4 := by
    rw [hsum_eq, Finset.sum_congr rfl fun i _ => hcard_each i]; decide
  have hp01_ne : p0 ≠ p1 := fun h =>
    Finset.disjoint_left.mp (hdisj 0 1 (by decide)) hp0 (h ▸ hp1)
  have hmem4 : line[ℝ, p0, p1] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    refine ⟨⟨p0, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hp0⟩),
      p1, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, hp1⟩), hp01_ne, rfl⟩, ?_⟩
    have he : ((S.filter (fun p => p ∈ line[ℝ, p0, p1]) : Finset ℝ²) : Set ℝ²) =
        (line[ℝ, p0, p1] : Set ℝ²) ∩ S := by
      ext p; simp [and_comm]
    rw [← he, Set.ncard_coe_finset, hcard4]
  exact ⟨hmem4, hcard_each⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R37_H2_R2.H2 := by
  intro hpeel hcore ρ hρ M
  by_cases hbig : 512 < ρ ^ 5
  · refine ⟨1, fun n hn B hBcard _ _ _ => ?_⟩
    dsimp only
    set sec01 := Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B 0) (B 1)
    set sec23 := Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B 2) (B 3)
    have hle_nat : (sec01 ∩ sec23).card ≤ n * n := by
      calc (sec01 ∩ sec23).card
          ≤ sec01.card := Finset.card_le_card Finset.inter_subset_left
        _ ≤ (B 0).card * (B 1).card := Finset.card_image₂_le _ _ _
        _ ≤ n * n := Nat.mul_le_mul (hBcard 0) (hBcard 1)
    have hle_real : ((sec01 ∩ sec23).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : ((sec01 ∩ sec23).card : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr hle_nat
      simpa [sq] using this
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    nlinarith
  · have hle512 : ρ ^ 5 ≤ 512 := le_of_not_gt hbig
    obtain ⟨N0, hN0⟩ := hcore ρ hρ hle512 M
    refine ⟨max 1 N0, fun n hn B hBcard hord hNC hhered => ?_⟩
    dsimp only
    set A := Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B 0) (B 1) ∩
      Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) (B 2) (B 3)
    by_contra hnotlt
    have hAge : (ρ ^ 5 / 512) * (n : ℝ) ^ 2 ≤ (A.card : ℝ) := le_of_not_gt hnotlt
    have hdisj := blocks_pairwise_disjoint hord
    have hrain : ∀ L ∈ A, L ∈ linesWithPointsFor 4 ((Finset.univ.biUnion B : Finset ℝ²) : Set ℝ²) ∧
        ∀ i : Fin 4, ((B i).filter (fun p => p ∈ L)).card = 1 := fun L hL =>
      secant_inter_rainbow hord hNC (Finset.mem_inter.mp hL).1 (Finset.mem_inter.mp hL).2
    obtain ⟨U, A', hUB, hA'A, hUtrace, hA'card, hUcard, hUdeg⟩ :=
      hpeel (ρ ^ 5 / 512) n B A (by positivity) (by linarith) ((le_max_left _ _).trans hn)
        hBcard hdisj (fun L hL => (hrain L hL).2) hAge
    have hdiv4 : (ρ ^ 5 / 512) / 4 = ρ ^ 5 / 2048 := by ring
    rw [hdiv4] at hA'card hUcard hUdeg
    have hUsubS : Finset.univ.biUnion U ⊆ Finset.univ.biUnion B := by
      intro p hp
      obtain ⟨i, hi, hpU⟩ := Finset.mem_biUnion.mp hp
      exact Finset.mem_biUnion.mpr ⟨i, hi, hUB i hpU⟩
    have hNC_U : NonCollinearFor 5 ((Finset.univ.biUnion U : Finset ℝ²) : Set ℝ²) :=
      fun T hTU hTfin hT5 => hNC T (hTU.trans (Finset.coe_subset.mpr hUsubS)) hTfin hT5
    have hhered_U : ∀ C : Finset ℝ², C ⊆ Finset.univ.biUnion U → M ≤ C.card →
        ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ) ≤ (9 * ρ / 8) * (C.card : ℝ) ^ 2 :=
      fun C hCU hCM => hhered C (hCU.trans hUsubS) hCM
    have hUord : ∀ i j, i < j → ∀ p ∈ U i, ∀ q ∈ U j, p 0 < q 0 :=
      fun i j hij p hp q hq => hord i j hij p (hUB i hp) q (hUB j hq)
    have hA'rain : ∀ L ∈ A', L ∈ linesWithPointsFor 4 ((Finset.univ.biUnion U : Finset ℝ²) : Set ℝ²) ∧
        ∀ i : Fin 4, ((U i).filter (fun p => p ∈ L)).card = 1 := by
      intro L hL
      refine ⟨?_, hUtrace L hL⟩
      have hLB := (hrain L (hA'A hL)).1
      have hUdisj := blocks_pairwise_disjoint hUord
      have hflt : (Finset.univ.biUnion U).filter (fun p => p ∈ L) =
          Finset.univ.biUnion (fun i : Fin 4 => (U i).filter (fun p => p ∈ L)) := by
        ext p; simp [Finset.mem_filter, Finset.mem_biUnion]
      have hdisj_f : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
          (fun i => (U i).filter (fun p => p ∈ L)) := fun i _ j _ hij =>
        (hUdisj i j hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard4 : ((Finset.univ.biUnion U).filter (fun p => p ∈ L)).card = 4 := by
        rw [hflt, Finset.card_biUnion hdisj_f, Finset.sum_congr rfl fun i _ => hUtrace L hL i]
        decide
      have hgt1 : 1 < ((Finset.univ.biUnion U).filter (fun p => p ∈ L)).card := by omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt1
      obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hLB
      have hLeq : line[ℝ, p, q] = line[ℝ, a, b] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hpq
      refine ⟨⟨p, Finset.mem_coe.mpr (Finset.mem_filter.mp hp).1,
        q, Finset.mem_coe.mpr (Finset.mem_filter.mp hq).1, hpq, hLeq⟩, ?_⟩
      have he : (((Finset.univ.biUnion U).filter (fun r => r ∈ line[ℝ, a, b]) : Finset ℝ²) : Set ℝ²) =
          (line[ℝ, a, b] : Set ℝ²) ∩ (Finset.univ.biUnion U : Finset ℝ²) := by
        ext r; simp [and_comm]
      rw [← he, Set.ncard_coe_finset, hcard4]
    have hlt := hN0 n ((le_max_right _ _).trans hn) U A'
      (fun i => (Finset.card_le_card (hUB i)).trans (hBcard i))
      hUcard hUord hNC_U hhered_U hA'rain hUdeg
    exact not_le_of_gt hlt hA'card

end OMA.R_Erdos101_erdos_101_R37_H2_R2_H2_R1
