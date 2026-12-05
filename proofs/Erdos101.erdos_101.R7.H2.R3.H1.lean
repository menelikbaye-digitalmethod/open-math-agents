import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R7.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R7.H2.R3
-- Credit: @futurum-dev
-- four_lines_finite, four_points, line_through, line_mem_four_of_subset are copied from the merged reduction
-- Erdos101.erdos_101.R5 and pencil_bound from the merged reduction Erdos101.erdos_101.R1; uses
-- parallel_four_lines_cap of the reduction file.

/-! With n = |U|: at most n / 4 four-point lines have each of the four slopes (lemma of the reduction), so at least
eta n^2 - n four-point lines G are oblique. Choose A' inside G maximizing |A'| - (eta / 4) n |V(A')|: then
|A'| >= (eta / 2) n^2 and every point of W = V(A') lies on at least (eta / 4) n lines of A', each of which keeps its
four points in W. Degrees in W lie in [m, |W| / 3] with m = ceil((eta / 4) n), hence in one of K + 1 dyadic windows
[m 2^j, m 2^(j+1)), K = ceil(4 / eta); B is the most popular window and D = m 2^j. -/

namespace OMA101Obl

open EuclideanGeometry
open scoped Classical

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma line_mem_four_of_subset {V S : Finset ℝ²} (hVS : V ⊆ S)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ V) :
    L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
  have hcardS : (S.filter (fun p => p ∈ L)).card = 4 := four_points hL
  have hflt : V.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpV, hpL⟩
      exact ⟨hVS hpV, hpL⟩
    · rintro ⟨hpS, hpL⟩
      exact ⟨hsub (Finset.mem_filter.mpr ⟨hpS, hpL⟩), hpL⟩
  have hgt : 1 < (S.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp hgt
  have hpV : p ∈ V := hsub hp
  have hqV : q ∈ V := hsub hq
  have hpL : p ∈ L := (Finset.mem_filter.mp hp).2
  have hqL : q ∈ L := (Finset.mem_filter.mp hq).2
  refine ⟨⟨p, hpV, q, hqV, hne, line_through hL hpL hqL hne⟩, ?_⟩
  have he : ((V.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ V := by
    ext r
    simp [and_comm]
  rw [← he, Set.ncard_coe_finset, hflt, hcardS]

/-- Distinct lines through p use disjoint triples among the other points. -/
lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : (others L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc
    3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
      simp [Finset.sum_congr rfl hcard, mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp


lemma coreL (T : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ A' ⊆ G, (G.card : ℝ) ≤ (A'.card : ℝ) + θ * (T.card : ℝ) ∧
      ∀ p ∈ T, (∃ F ∈ A', p ∈ F) → θ ≤ ((A'.filter (fun F => p ∈ F)).card : ℝ) := by
  let V : Finset (AffineSubspace ℝ ℝ²) → Finset ℝ² :=
    fun L' => T.filter (fun p => ∃ F ∈ L', p ∈ F)
  let f : Finset (AffineSubspace ℝ ℝ²) → ℝ :=
    fun L' => (L'.card : ℝ) - θ * ((V L').card : ℝ)
  obtain ⟨Ls, hLs, hmax⟩ := Finset.exists_max_image G.powerset f
    ⟨G, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  rw [Finset.mem_powerset] at hLs
  refine ⟨Ls, hLs, ?_, ?_⟩
  · have h1 : (G.card : ℝ) - θ * ((V G).card : ℝ)
        ≤ (Ls.card : ℝ) - θ * ((V Ls).card : ℝ) :=
      hmax G (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    have hV' : ((V G).card : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have a : θ * ((V G).card : ℝ) ≤ θ * (T.card : ℝ) := mul_le_mul_of_nonneg_left hV' hθ
    have b : (0 : ℝ) ≤ θ * ((V Ls).card : ℝ) := mul_nonneg hθ (Nat.cast_nonneg _)
    linarith
  · intro p hpT hex
    have hpV : p ∈ V Ls := Finset.mem_filter.mpr ⟨hpT, hex⟩
    have h2 : ((Ls.filter (fun F => ¬ p ∈ F)).card : ℝ)
        - θ * ((V (Ls.filter (fun F => ¬ p ∈ F))).card : ℝ)
        ≤ (Ls.card : ℝ) - θ * ((V Ls).card : ℝ) :=
      hmax _ (Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hLs))
    have hVsub : V (Ls.filter (fun F => ¬ p ∈ F)) ⊆ (V Ls).erase p := by
      intro q hq
      obtain ⟨hqT, F, hF, hqF⟩ := Finset.mem_filter.mp hq
      obtain ⟨hLs', hpF⟩ := Finset.mem_filter.mp hF
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqT, F, hLs', hqF⟩⟩
      rintro rfl
      exact hpF hqF
    have hVc : (V (Ls.filter (fun F => ¬ p ∈ F))).card + 1 ≤ (V Ls).card := by
      have h3 := Finset.card_le_card hVsub
      rw [Finset.card_erase_of_mem hpV] at h3
      have h4 : 0 < (V Ls).card := Finset.card_pos.mpr ⟨p, hpV⟩
      omega
    have hsplit : (Ls.filter (fun F => p ∈ F)).card + (Ls.filter (fun F => ¬ p ∈ F)).card
        = Ls.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun x _ h1 h2 => h2 h1))]
      congr 1
      ext F
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hVc' : ((V (Ls.filter (fun F => ¬ p ∈ F))).card : ℝ) + 1 ≤ ((V Ls).card : ℝ) := by
      exact_mod_cast hVc
    have hsplit' : ((Ls.filter (fun F => p ∈ F)).card : ℝ)
        + ((Ls.filter (fun F => ¬ p ∈ F)).card : ℝ) = (Ls.card : ℝ) := by
      exact_mod_cast hsplit
    have hT : θ * (((V (Ls.filter (fun F => ¬ p ∈ F))).card : ℝ) + 1)
        ≤ θ * ((V Ls).card : ℝ) := mul_le_mul_of_nonneg_left hVc' hθ
    linarith

lemma dyadic (T1 : Finset ℝ²) (deg : ℝ² → ℕ) (m K : ℕ) (hm : 0 < m)
    (hlow : ∀ a ∈ T1, m ≤ deg a) (hK : ∀ a ∈ T1, ∀ j : ℕ, m * 2 ^ j ≤ deg a → j ≤ K) :
    ∃ (j0 : ℕ) (T' : Finset ℝ²), T' ⊆ T1 ∧ T1.card / (K + 1) ≤ T'.card ∧
      ∀ a ∈ T', m * 2 ^ j0 ≤ deg a ∧ deg a < 2 * (m * 2 ^ j0) := by
  have hwin : ∀ a ∈ T1, m * 2 ^ Nat.log 2 (deg a / m) ≤ deg a ∧
      deg a < 2 * (m * 2 ^ Nat.log 2 (deg a / m)) := by
    intro a ha
    have ht : deg a / m ≠ 0 := (Nat.div_pos (hlow a ha) hm).ne'
    have e1 := Nat.pow_log_le_self 2 ht
    have e2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (deg a / m)
    have e3 := Nat.div_mul_le_self (deg a) m
    have e4 := Nat.lt_mul_div_succ (deg a) hm
    constructor
    · calc m * 2 ^ Nat.log 2 (deg a / m) ≤ m * (deg a / m) := Nat.mul_le_mul_left _ e1
        _ ≤ deg a := by rw [mul_comm]; exact e3
    · calc deg a < m * (deg a / m + 1) := e4
        _ ≤ m * 2 ^ (Nat.log 2 (deg a / m) + 1) := Nat.mul_le_mul_left _ e2
        _ = 2 * (m * 2 ^ Nat.log 2 (deg a / m)) := by rw [pow_succ]; ring
  have hmaps : ∀ a ∈ T1, Nat.log 2 (deg a / m) ∈ Finset.range (K + 1) := fun a ha =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hK a ha _ (hwin a ha).1))
  obtain ⟨j0, -, hB⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (n := T1.card / (K + 1)) (by rw [Finset.card_range]; exact Nat.mul_div_le _ _)
  refine ⟨j0, T1.filter (fun a => Nat.log 2 (deg a / m) = j0), Finset.filter_subset _ _, hB, ?_⟩
  intro a ha
  obtain ⟨haT, hj⟩ := Finset.mem_filter.mp ha
  have w := hwin a haT
  rw [hj] at w
  exact w

end OMA101Obl

open EuclideanGeometry OMA101Obl in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3.H1 := by
  intro η hη
  have hk1 : (0 : ℝ) < 2 * ((⌈4 / η⌉₊ : ℝ) + 1) := by positivity
  have hK0 : (0 : ℝ) ≤ (⌈4 / η⌉₊ : ℝ) := Nat.cast_nonneg _
  have hcpos : 0 < min (η / 4) (1 / (2 * ((⌈4 / η⌉₊ : ℝ) + 1))) :=
    lt_min (by positivity) (by positivity)
  refine ⟨min (η / 4) (1 / (2 * ((⌈4 / η⌉₊ : ℝ) + 1))), hcpos,
    ⌈4 * ((⌈4 / η⌉₊ : ℝ) + 1) / η⌉₊ + 1, ?_⟩
  intro U hN hnc m _ hdense
  have hc1 : min (η / 4) (1 / (2 * ((⌈4 / η⌉₊ : ℝ) + 1))) ≤ η / 4 := min_le_left _ _
  have hc2 : min (η / 4) (1 / (2 * ((⌈4 / η⌉₊ : ℝ) + 1))) ≤ 1 / (2 * ((⌈4 / η⌉₊ : ℝ) + 1)) :=
    min_le_right _ _
  have hnpos : 0 < U.card := by omega
  have hnposR : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hnpos
  have hbig : 4 * ((⌈4 / η⌉₊ : ℝ) + 1) ≤ η * (U.card : ℝ) := by
    have ha : 4 * ((⌈4 / η⌉₊ : ℝ) + 1) / η ≤ (⌈4 * ((⌈4 / η⌉₊ : ℝ) + 1) / η⌉₊ : ℝ) := Nat.le_ceil _
    have hb : ((⌈4 * ((⌈4 / η⌉₊ : ℝ) + 1) / η⌉₊ + 1 : ℕ) : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hN
    push_cast at hb
    have hd : 4 * ((⌈4 / η⌉₊ : ℝ) + 1) / η ≤ (U.card : ℝ) := by linarith
    rw [div_le_iff₀ hη] at hd
    linarith
  have hfin := four_lines_finite U
  have hF : ∀ L ∈ hfin.toFinset, L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun L hL => hfin.mem_toFinset.mp hL
  -- oblique lines
  have hbad : ∀ k : Fin 4, 4 * (hfin.toFinset.filter
      (fun L => ∃ c0 : ℝ, ∀ p ∈ L, p 1 = m k * p 0 + c0)).card ≤ U.card :=
    fun k => OMA.R_Erdos101_erdos_101_R7_H2_R3.parallel_four_lines_cap hF (m k)
  have hcover : hfin.toFinset ⊆
      hfin.toFinset.filter (fun L => ∀ k : Fin 4, ∀ c0 : ℝ, ¬ (∀ p ∈ L, p 1 = m k * p 0 + c0)) ∪
      (Finset.univ : Finset (Fin 4)).biUnion (fun k => hfin.toFinset.filter
        (fun L => ∃ c0 : ℝ, ∀ p ∈ L, p 1 = m k * p 0 + c0)) := by
    intro L hL
    by_cases h : ∀ k : Fin 4, ∀ c0 : ℝ, ¬ (∀ p ∈ L, p 1 = m k * p 0 + c0)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, h⟩)
    · push Not at h
      obtain ⟨k, c0, hk⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hL, c0, hk⟩⟩)
  have hbadsum : ((Finset.univ : Finset (Fin 4)).biUnion (fun k => hfin.toFinset.filter
        (fun L => ∃ c0 : ℝ, ∀ p ∈ L, p 1 = m k * p 0 + c0))).card ≤ U.card := by
    have e1 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin 4)))
      (t := fun k => hfin.toFinset.filter (fun L => ∃ c0 : ℝ, ∀ p ∈ L, p 1 = m k * p 0 + c0))
    have e2 : ∑ k : Fin 4, 4 * (hfin.toFinset.filter
        (fun L => ∃ c0 : ℝ, ∀ p ∈ L, p 1 = m k * p 0 + c0)).card ≤ ∑ _k : Fin 4, U.card :=
      Finset.sum_le_sum (fun k _ => hbad k)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e2
    omega
  have hGsize : hfin.toFinset.card ≤ (hfin.toFinset.filter
      (fun L => ∀ k : Fin 4, ∀ c0 : ℝ, ¬ (∀ p ∈ L, p 1 = m k * p 0 + c0))).card + U.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left hbadsum _))
  have hGsizeR : (hfin.toFinset.card : ℝ) ≤ ((hfin.toFinset.filter
      (fun L => ∀ k : Fin 4, ∀ c0 : ℝ, ¬ (∀ p ∈ L, p 1 = m k * p 0 + c0))).card : ℝ) +
      (U.card : ℝ) := by exact_mod_cast hGsize
  rw [Set.ncard_eq_toFinset_card _ hfin] at hdense
  obtain ⟨A', hA'G, hsize, hdeg⟩ := coreL U (hfin.toFinset.filter
      (fun L => ∀ k : Fin 4, ∀ c0 : ℝ, ¬ (∀ p ∈ L, p 1 = m k * p 0 + c0)))
    (η / 4 * (U.card : ℝ)) (by positivity)
  have hA'F : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun L hL => hF L (Finset.mem_filter.mp (hA'G hL)).1
  have hA'size : η / 2 * (U.card : ℝ) ^ 2 ≤ (A'.card : ℝ) := by
    have h4 : (U.card : ℝ) ≤ η / 4 * (U.card : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hWmem : ∀ L ∈ A', ∀ p ∈ U, p ∈ L → p ∈ U.filter (fun p => ∃ L ∈ A', p ∈ L) :=
    fun L hL p hpU hpL => Finset.mem_filter.mpr ⟨hpU, L, hL, hpL⟩
  have hA'W : ∀ L ∈ A', L ∈ linesWithPointsFor 4
      ((U.filter (fun p => ∃ L ∈ A', p ∈ L) : Finset ℝ²) : Set ℝ²) :=
    fun L hL => line_mem_four_of_subset (Finset.filter_subset _ _) (hA'F L hL)
      (fun p hp => hWmem L hL p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  have hWle : ((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ U)
  have hW0 : (0 : ℝ) ≤ ((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card : ℝ) := Nat.cast_nonneg _
  have hdeg' : ∀ p ∈ U.filter (fun p => ∃ L ∈ A', p ∈ L),
      η / 4 * (U.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ) := by
    intro p hp
    obtain ⟨hpU, hex⟩ := Finset.mem_filter.mp hp
    exact hdeg p hpU hex
  have hup : ∀ p ∈ U.filter (fun p => ∃ L ∈ A', p ∈ L),
      3 * (A'.filter (fun L => p ∈ L)).card ≤ (U.filter (fun p => ∃ L ∈ A', p ∈ L)).card - 1 :=
    fun p hp => pencil_bound hA'W hp
  -- W is large
  have hA'pos : 0 < A'.card := by
    have : (0 : ℝ) < (A'.card : ℝ) := by
      have : (0 : ℝ) < η / 2 * (U.card : ℝ) ^ 2 := by positivity
      linarith
    exact_mod_cast this
  obtain ⟨L0, hL0⟩ := Finset.card_pos.mp hA'pos
  have h4 := four_points (hA'F L0 hL0)
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < (U.filter (fun p => p ∈ L0)).card)
  have hp0W := hWmem L0 hL0 p0 (Finset.mem_filter.mp hp0).1 (Finset.mem_filter.mp hp0).2
  have hWbig : η / 4 * (U.card : ℝ) ≤ ((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card : ℝ) := by
    have u := hup p0 hp0W
    have uR : ((A'.filter (fun L => p0 ∈ L)).card : ℝ) ≤
        ((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card : ℝ) := by
      have : (A'.filter (fun L => p0 ∈ L)).card ≤ (U.filter (fun p => ∃ L ∈ A', p ∈ L)).card := by
        omega
      exact_mod_cast this
    exact (hdeg' p0 hp0W).trans uR
  have hm1 : η / 4 * (U.card : ℝ) ≤ (⌈η / 4 * (U.card : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hmpos : 0 < ⌈η / 4 * (U.card : ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hlow : ∀ p ∈ U.filter (fun p => ∃ L ∈ A', p ∈ L),
      ⌈η / 4 * (U.card : ℝ)⌉₊ ≤ (A'.filter (fun L => p ∈ L)).card :=
    fun p hp => Nat.ceil_le.mpr (hdeg' p hp)
  have hKb : ∀ p ∈ U.filter (fun p => ∃ L ∈ A', p ∈ L), ∀ j : ℕ,
      ⌈η / 4 * (U.card : ℝ)⌉₊ * 2 ^ j ≤ (A'.filter (fun L => p ∈ L)).card → j ≤ ⌈4 / η⌉₊ := by
    intro p hp j w
    have u := hup p hp
    have wR : (⌈η / 4 * (U.card : ℝ)⌉₊ : ℝ) * (2 : ℝ) ^ j ≤
        ((A'.filter (fun L => p ∈ L)).card : ℝ) := by exact_mod_cast w
    have uR : ((A'.filter (fun L => p ∈ L)).card : ℝ) ≤ (U.card : ℝ) := by
      have : (A'.filter (fun L => p ∈ L)).card ≤ (U.filter (fun p => ∃ L ∈ A', p ∈ L)).card := by
        omega
      have hR : ((A'.filter (fun L => p ∈ L)).card : ℝ) ≤
          ((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card : ℝ) := by exact_mod_cast this
      linarith
    have hp2 : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
    have h1 : (2 : ℝ) ^ j * (η / 4) * (U.card : ℝ) ≤ 1 * (U.card : ℝ) := by
      have := mul_le_mul_of_nonneg_right hm1 hp2
      nlinarith
    have h2 : (2 : ℝ) ^ j * (η / 4) ≤ 1 := le_of_mul_le_mul_right h1 hnposR
    have h3 : (2 : ℝ) ^ j ≤ 4 / η := by
      rw [le_div_iff₀ hη]
      linarith
    have h4' : (2 : ℝ) ^ j ≤ (⌈4 / η⌉₊ : ℝ) := h3.trans (Nat.le_ceil _)
    have h5 : 2 ^ j ≤ ⌈4 / η⌉₊ := by exact_mod_cast h4'
    have h6 := Nat.lt_two_pow_self (n := j)
    omega
  obtain ⟨j0, Bs, hBsub, hBcard, hBdeg⟩ := dyadic (U.filter (fun p => ∃ L ∈ A', p ∈ L))
    (fun p => (A'.filter (fun L => p ∈ L)).card) ⌈η / 4 * (U.card : ℝ)⌉₊ ⌈4 / η⌉₊ hmpos hlow hKb
  have hWbig2 : (⌈4 / η⌉₊ : ℝ) + 1 ≤ ((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card : ℝ) := by
    linarith
  have hWbig' : ⌈4 / η⌉₊ + 1 ≤ (U.filter (fun p => ∃ L ∈ A', p ∈ L)).card := by
    exact_mod_cast hWbig2
  have hq1 : 1 ≤ (U.filter (fun p => ∃ L ∈ A', p ∈ L)).card / (⌈4 / η⌉₊ + 1) :=
    Nat.div_pos hWbig' (Nat.succ_pos _)
  have hlt := Nat.lt_mul_div_succ (U.filter (fun p => ∃ L ∈ A', p ∈ L)).card
    (Nat.succ_pos ⌈4 / η⌉₊)
  have hBR : ((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card : ℝ) ≤
      2 * ((⌈4 / η⌉₊ : ℝ) + 1) * (Bs.card : ℝ) := by
    have hq1R : (1 : ℝ) ≤ (((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card /
        (⌈4 / η⌉₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hq1
    have hltR : ((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card : ℝ) < ((⌈4 / η⌉₊ : ℝ) + 1) *
        ((((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card / (⌈4 / η⌉₊ + 1) : ℕ) : ℝ) + 1) := by
      exact_mod_cast hlt
    have hBR' : (((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card / (⌈4 / η⌉₊ + 1) : ℕ) : ℝ) ≤
        (Bs.card : ℝ) := by exact_mod_cast hBcard
    nlinarith
  have hBpos : 0 < Bs.card := lt_of_lt_of_le hq1 hBcard
  have hDR : η / 4 * (U.card : ℝ) ≤ ((⌈η / 4 * (U.card : ℝ)⌉₊ * 2 ^ j0 : ℕ) : ℝ) := by
    have : ⌈η / 4 * (U.card : ℝ)⌉₊ ≤ ⌈η / 4 * (U.card : ℝ)⌉₊ * 2 ^ j0 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hR : (⌈η / 4 * (U.card : ℝ)⌉₊ : ℝ) ≤ ((⌈η / 4 * (U.card : ℝ)⌉₊ * 2 ^ j0 : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  have hcW : min (η / 4) (1 / (2 * ((⌈4 / η⌉₊ : ℝ) + 1))) *
      ((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card : ℝ) ≤ η / 4 * (U.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hc1 hW0).trans (mul_le_mul_of_nonneg_left hWle (by positivity))
  refine ⟨U.filter (fun p => ∃ L ∈ A', p ∈ L), Bs, A', ⌈η / 4 * (U.card : ℝ)⌉₊ * 2 ^ j0,
    Finset.filter_subset _ _, hBsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hBdeg⟩
  · exact (mul_le_mul_of_nonneg_right hc1 hnposR.le).trans hWbig
  · have h1 := mul_le_mul_of_nonneg_right hc2 hW0
    have e : 1 / (2 * ((⌈4 / η⌉₊ : ℝ) + 1)) * ((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card : ℝ) ≤
        (Bs.card : ℝ) := by
      rw [one_div, inv_mul_le_iff₀ hk1]
      exact hBR
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hc1
      (sq_nonneg ((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card : ℝ))
    have h2 : ((U.filter (fun p => ∃ L ∈ A', p ∈ L)).card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ hW0 hWle 2
    nlinarith
  · exact hcW.trans hDR
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp hBpos
    have w := (hBdeg p hp).1
    have u := hup p (hBsub hp)
    omega
  · intro L hL
    exact ⟨hA'W L hL, (Finset.mem_filter.mp (hA'G hL)).2⟩
  · intro p hp
    exact hcW.trans (hdeg' p hp)
