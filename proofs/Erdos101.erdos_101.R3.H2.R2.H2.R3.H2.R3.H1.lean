import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3
import Mathlib
-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3
-- Credit: @futurum-dev
-- four_lines_finite, four_points, line_through and line_mem_four_of_subset are copied from the merged reduction
-- Erdos101.erdos_101.R5.
/-! Choose L inside A maximizing 2 m |L| - |T| |V(L)|, V(L) the points of T on lines of L: then
2 m |L| >= 2 m |A| - |T|^2 >= |T|^2 and every point of U = V(L) lies on at least |T| / (2 m) lines of L (removing its
lines cannot increase the functional). Every line of L keeps its four points in U. Finally the lines of L through a
point p of U carry pairwise distinct further points of U, so |T| <= 2 m deg(p) <= 2 m |U|. -/
namespace OMA101Core
open EuclideanGeometry
open scoped Classical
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
  obtain ⟨p, hp, q, hq, hne⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (S.filter (fun p => p ∈ L)).card)
  refine ⟨⟨p, hsub hp, q, hsub hq, hne,
    line_through hL (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hne⟩, ?_⟩
  have he : ((V.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ V := by
    ext r
    simp [and_comm]
  rw [← he, Set.ncard_coe_finset, hflt, hcardS]
lemma core (T : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)) (m : ℕ) :
    ∃ A' ⊆ G, m * G.card ≤ m * A'.card + T.card * T.card ∧
      ∀ p ∈ T, (∃ L ∈ A', p ∈ L) → T.card ≤ m * (A'.filter (fun L => p ∈ L)).card := by
  let V : Finset (AffineSubspace ℝ ℝ²) → Finset ℝ² :=
    fun L' => T.filter (fun p => ∃ L ∈ L', p ∈ L)
  let f : Finset (AffineSubspace ℝ ℝ²) → ℤ :=
    fun L' => (m : ℤ) * (L'.card : ℤ) - (T.card : ℤ) * ((V L').card : ℤ)
  obtain ⟨Ls, hLs, hmax⟩ := Finset.exists_max_image G.powerset f ⟨G, Finset.mem_powerset_self _⟩
  rw [Finset.mem_powerset] at hLs
  refine ⟨Ls, hLs, ?_, ?_⟩
  · have h1 : (m : ℤ) * (G.card : ℤ) - (T.card : ℤ) * ((V G).card : ℤ)
        ≤ (m : ℤ) * (Ls.card : ℤ) - (T.card : ℤ) * ((V Ls).card : ℤ) :=
      hmax G (Finset.mem_powerset_self _)
    have hV' : ((V G).card : ℤ) ≤ (T.card : ℤ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have a : (T.card : ℤ) * ((V G).card : ℤ) ≤ (T.card : ℤ) * (T.card : ℤ) :=
      mul_le_mul_of_nonneg_left hV' (Nat.cast_nonneg _)
    have b : (0 : ℤ) ≤ (T.card : ℤ) * ((V Ls).card : ℤ) := by positivity
    have hgoal : (m : ℤ) * (G.card : ℤ) ≤ (m : ℤ) * (Ls.card : ℤ) + (T.card : ℤ) * (T.card : ℤ) := by
      linarith
    exact_mod_cast hgoal
  · intro p hpT hex
    have hpV : p ∈ V Ls := Finset.mem_filter.mpr ⟨hpT, hex⟩
    have h2 : (m : ℤ) * ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ)
        - (T.card : ℤ) * ((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ)
        ≤ (m : ℤ) * (Ls.card : ℤ) - (T.card : ℤ) * ((V Ls).card : ℤ) :=
      hmax _ (Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hLs))
    have hVsub : V (Ls.filter (fun L => ¬ p ∈ L)) ⊆ (V Ls).erase p := by
      intro q hq
      obtain ⟨hqT, L, hL, hqL⟩ := Finset.mem_filter.mp hq
      obtain ⟨hLs', hpL⟩ := Finset.mem_filter.mp hL
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hqT, L, hLs', hqL⟩⟩
      rintro rfl
      exact hpL hqL
    have hVc : (V (Ls.filter (fun L => ¬ p ∈ L))).card + 1 ≤ (V Ls).card := by
      have h3 := Finset.card_le_card hVsub
      rw [Finset.card_erase_of_mem hpV] at h3
      have h4 : 0 < (V Ls).card := Finset.card_pos.mpr ⟨p, hpV⟩
      omega
    have hsplit : (Ls.filter (fun L => p ∈ L)).card + (Ls.filter (fun L => ¬ p ∈ L)).card
        = Ls.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun x _ h1 h2 => h2 h1))]
      congr 1
      ext L
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hVc' : ((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ) + 1 ≤ ((V Ls).card : ℤ) := by
      exact_mod_cast hVc
    have hsplit' : ((Ls.filter (fun L => p ∈ L)).card : ℤ)
        + ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ) = (Ls.card : ℤ) := by
      exact_mod_cast hsplit
    have hT : (T.card : ℤ) * (((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ) + 1)
        ≤ (T.card : ℤ) * ((V Ls).card : ℤ) :=
      mul_le_mul_of_nonneg_left hVc' (Nat.cast_nonneg _)
    have e : (m : ℤ) * (Ls.card : ℤ) = (m : ℤ) * ((Ls.filter (fun L => p ∈ L)).card : ℤ)
        + (m : ℤ) * ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ) := by
      rw [← hsplit']
      ring
    have hfin : (T.card : ℤ) ≤ (m : ℤ) * ((Ls.filter (fun L => p ∈ L)).card : ℤ) := by
      linarith
    exact_mod_cast hfin
end OMA101Core
open EuclideanGeometry OMA101Core in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3.H1 := by
  intro m hm T A hA hdense
  obtain ⟨A', hA'A, hsize, hdeg⟩ := core T A (2 * m)
  have hLsize : T.card ^ 2 ≤ 2 * m * A'.card := by
    have e : 2 * m * A.card = 2 * (m * A.card) := by ring
    rw [sq] at hdense ⊢
    omega
  have hUmem : ∀ L ∈ A', ∀ p ∈ T, p ∈ L → p ∈ T.filter (fun p => ∃ L ∈ A', p ∈ L) :=
    fun L hL p hpT hpL => Finset.mem_filter.mpr ⟨hpT, L, hL, hpL⟩
  refine ⟨T.filter (fun p => ∃ L ∈ A', p ∈ L), A', Finset.filter_subset _ _, hA'A, ?_, hLsize,
    ?_, ?_⟩
  · by_cases hT : T.card = 0
    · rw [hT]
      exact Nat.zero_le _
    · have hA'pos : 0 < A'.card := by
        rcases Nat.eq_zero_or_pos A'.card with h | h
        · rw [h, sq] at hLsize
          have : 0 < T.card * T.card := Nat.mul_pos (Nat.pos_of_ne_zero hT) (Nat.pos_of_ne_zero hT)
          omega
        · exact h
      obtain ⟨L0, hL0⟩ := Finset.card_pos.mp hA'pos
      have h4 := four_points (hA L0 (hA'A hL0))
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (T.filter (fun p => p ∈ L0)).card)
      obtain ⟨hpT, hpL0⟩ := Finset.mem_filter.mp hp
      have hd := hdeg p hpT ⟨L0, hL0, hpL0⟩
      have key : ∀ L : AffineSubspace ℝ ℝ², ∃ q : ℝ², L ∈ A'.filter (fun L => p ∈ L) →
          (q ∈ T ∧ q ∈ L ∧ q ≠ p) := by
        intro L
        by_cases hL : L ∈ A'.filter (fun L => p ∈ L)
        · have h4' := four_points (hA L (hA'A (Finset.mem_filter.mp hL).1))
          obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne
            (by omega : 1 < (T.filter (fun p => p ∈ L)).card) p
          exact ⟨q, fun _ => ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2, hqp⟩⟩
        · exact ⟨p, fun h => absurd h hL⟩
      choose f hf using key
      have hle : (A'.filter (fun L => p ∈ L)).card ≤ (T.filter (fun p => ∃ L ∈ A', p ∈ L)).card := by
        apply Finset.card_le_card_of_injOn f
        · intro L hL
          have h := hf L hL
          exact hUmem L (Finset.mem_filter.mp hL).1 (f L) h.1 h.2.1
        · intro L1 h1 L2 h2 h12
          have g1 := hf L1 h1
          have g2 := hf L2 h2
          have m1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
          have m2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
          rw [← line_through (hA L1 (hA'A m1.1)) m1.2 g1.2.1 (Ne.symm g1.2.2),
            ← line_through (hA L2 (hA'A m2.1)) m2.2 g2.2.1 (Ne.symm g2.2.2), h12]
      exact hd.trans (Nat.mul_le_mul_left _ hle)
  · intro L hL
    exact line_mem_four_of_subset (Finset.filter_subset _ _) (hA L (hA'A hL))
      (fun p hp => hUmem L hL p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2)
  · intro p hp
    obtain ⟨hpT, hex⟩ := Finset.mem_filter.mp hp
    exact hdeg p hpT hex