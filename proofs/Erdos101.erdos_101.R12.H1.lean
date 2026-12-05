import OMAReductions.R_Erdos101_erdos_101_R12
import Mathlib

-- Step Erdos101.erdos_101.R12.H1: hypothesis H1 of reduction Erdos101.erdos_101.R12
-- Credit: @futurum-dev
-- Uses four_block_unique_of_two_common and collinear_four_canonical_order of the reduction file.

/-! Take eta = delta / 2 and N = 1. Choose a subfamily L' of the blocks maximizing |L'| - (delta / 2) |S| |V(L')|,
V(L') the points of S on blocks of L': then |L'| >= (delta / 2) |S|^2 and every point of S' = V(L') lies on at least
(delta / 2) |S| blocks of L' (removing its blocks cannot increase the functional). Two blocks with two common points
coincide, so the blocks through a point p of S' carry pairwise distinct further points of S' and
|S'| >= deg(p) >= (delta / 2) |S|. Q' consists of one canonically ordered quadruple for every block of L'. -/

namespace OMA101Chi

open EuclideanGeometry
open scoped Classical

lemma coreR (T : Finset ℝ²) (G : Finset (Finset ℝ²)) (θ : ℝ) (hθ : 0 ≤ θ) :
    ∃ A' ⊆ G, (G.card : ℝ) ≤ (A'.card : ℝ) + θ * (T.card : ℝ) ∧
      ∀ p ∈ T, (∃ F ∈ A', p ∈ F) → θ ≤ ((A'.filter (fun F => p ∈ F)).card : ℝ) := by
  let V : Finset (Finset ℝ²) → Finset ℝ² :=
    fun L' => T.filter (fun p => ∃ F ∈ L', p ∈ F)
  let f : Finset (Finset ℝ²) → ℝ :=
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

end OMA101Chi

open EuclideanGeometry OMA101Chi in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12.H1 := by
  intro δ hδ
  refine ⟨δ / 2, by positivity, 1, ?_⟩
  intro S L hN h5 hL hdense
  have hSpos : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hN
  obtain ⟨L', hL'L, hsize, hdeg⟩ := coreR S L (δ / 2 * (S.card : ℝ)) (by positivity)
  have hL'size : δ / 2 * (S.card : ℝ) ^ 2 ≤ (L'.card : ℝ) := by nlinarith
  -- canonical orderings
  have key : ∀ F : Finset ℝ², ∃ q : ℝ² × ℝ² × ℝ² × ℝ², F ∈ L →
      (F = ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∧
        (q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
          q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
          ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
            q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
            q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2)) := by
    intro F
    by_cases hF : F ∈ L
    · obtain ⟨p0, p1, p2, p3, hFeq, h01, h02, h03, h12, h13, h23, t1, t2, ht1, ht12, ht2, e1, e2⟩ :=
        OMA.R_Erdos101_erdos_101_R12.collinear_four_canonical_order (hL F hF).2.1 (hL F hF).2.2
      exact ⟨(p0, p1, p2, p3), fun _ => ⟨hFeq, h01, h02, h03, h12, h13, h23, t1, t2, ht1, ht12, ht2,
        e1, e2⟩⟩
    · exact ⟨(0, 0, 0, 0), fun h => absurd h hF⟩
  choose ord hord using key
  have hordinj : Set.InjOn ord (L' : Set (Finset ℝ²)) := by
    intro F1 h1 F2 h2 h12
    rw [(hord F1 (hL'L (Finset.mem_coe.mp h1))).1, (hord F2 (hL'L (Finset.mem_coe.mp h2))).1, h12]
  have huniq : ∀ F1 ∈ L', ∀ F2 ∈ L', ∀ u v : ℝ², u ≠ v → u ∈ F1 → v ∈ F1 → u ∈ F2 → v ∈ F2 →
      F1 = F2 := by
    intro F1 h1 F2 h2 u v huv hu1 hv1 hu2 hv2
    have g1 := hL F1 (hL'L h1)
    have g2 := hL F2 (hL'L h2)
    exact OMA.R_Erdos101_erdos_101_R12.four_block_unique_of_two_common h5 g1.1 g1.2.1 g1.2.2
      g2.1 g2.2.1 g2.2.2 huv hu1 hv1 hu2 hv2
  have hS'mem : ∀ F ∈ L', ∀ p ∈ F, p ∈ S.filter (fun p => ∃ F ∈ L', p ∈ F) :=
    fun F hF p hp => Finset.mem_filter.mpr ⟨(hL F (hL'L hF)).1 hp, F, hF, hp⟩
  have hS'le : ((S.filter (fun p => ∃ F ∈ L', p ∈ F)).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
  have hS'0 : (0 : ℝ) ≤ ((S.filter (fun p => ∃ F ∈ L', p ∈ F)).card : ℝ) := Nat.cast_nonneg _
  have hdeg' : ∀ p ∈ S.filter (fun p => ∃ F ∈ L', p ∈ F),
      δ / 2 * (S.card : ℝ) ≤ ((L'.filter (fun F => p ∈ F)).card : ℝ) := by
    intro p hp
    obtain ⟨hpS, hex⟩ := Finset.mem_filter.mp hp
    exact hdeg p hpS hex
  refine ⟨S.filter (fun p => ∃ F ∈ L', p ∈ F), L'.image ord, Finset.filter_subset _ _, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- the core is large
    have hL'pos : 0 < L'.card := by
      have : (0 : ℝ) < (L'.card : ℝ) := by
        have : (0 : ℝ) < δ / 2 * (S.card : ℝ) ^ 2 := by positivity
        linarith
      exact_mod_cast this
    obtain ⟨F0, hF0⟩ := Finset.card_pos.mp hL'pos
    have h4 := (hL F0 (hL'L hF0)).2.1
    obtain ⟨p, hpF0⟩ := Finset.card_pos.mp (by omega : 0 < F0.card)
    have hpS' := hS'mem F0 hF0 p hpF0
    have keyq : ∀ F : Finset ℝ², ∃ q : ℝ², F ∈ L'.filter (fun F => p ∈ F) → (q ∈ F ∧ q ≠ p) := by
      intro F
      by_cases hF : F ∈ L'.filter (fun F => p ∈ F)
      · have h4' := (hL F (hL'L (Finset.mem_filter.mp hF).1)).2.1
        obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < F.card) p
        exact ⟨q, fun _ => ⟨hq, hqp⟩⟩
      · exact ⟨p, fun h => absurd h hF⟩
    choose f hf using keyq
    have hle : (L'.filter (fun F => p ∈ F)).card ≤
        (S.filter (fun p => ∃ F ∈ L', p ∈ F)).card := by
      apply Finset.card_le_card_of_injOn f
      · intro F hF
        exact hS'mem F (Finset.mem_filter.mp hF).1 (f F) (hf F hF).1
      · intro F1 h1 F2 h2 h12
        have g1 := hf F1 h1
        have g2 := hf F2 h2
        have m1 := Finset.mem_filter.mp (Finset.mem_coe.mp h1)
        have m2 := Finset.mem_filter.mp (Finset.mem_coe.mp h2)
        exact huniq F1 m1.1 F2 m2.1 p (f F1) (Ne.symm g1.2) m1.2 g1.1 m2.2 (h12 ▸ g2.1)
    have hle' : ((L'.filter (fun F => p ∈ F)).card : ℝ) ≤
        ((S.filter (fun p => ∃ F ∈ L', p ∈ F)).card : ℝ) := by exact_mod_cast hle
    exact (hdeg' p hpS').trans hle'
  · rw [Finset.card_image_of_injOn hordinj]
    have : ((S.filter (fun p => ∃ F ∈ L', p ∈ F)).card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ hS'0 hS'le 2
    nlinarith
  · intro q hq
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hq
    have h := hord F (hL'L hF)
    have hm : ∀ x ∈ ({(ord F).1, (ord F).2.1, (ord F).2.2.1, (ord F).2.2.2} : Finset ℝ²),
        x ∈ S.filter (fun p => ∃ F ∈ L', p ∈ F) := by
      intro x hx
      rw [← h.1] at hx
      exact hS'mem F hF x hx
    exact ⟨hm _ (by simp), hm _ (by simp), hm _ (by simp), hm _ (by simp), h.2⟩
  · intro q hq r hr h2
    obtain ⟨F1, hF1, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨F2, hF2, rfl⟩ := Finset.mem_image.mp hr
    rw [← (hord F1 (hL'L hF1)).1, ← (hord F2 (hL'L hF2)).1] at h2
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (F1 ∩ F2).card)
    have hu' := Finset.mem_inter.mp hu
    have hv' := Finset.mem_inter.mp hv
    rw [huniq F1 hF1 F2 hF2 u v huv hu'.1 hv'.1 hu'.2 hv'.2]
  · intro p hp
    have hsub : (L'.filter (fun F => p ∈ F)).image ord ⊆ (L'.image ord).filter (fun q =>
        p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) := by
      intro q hq
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hFL', hpF⟩ := Finset.mem_filter.mp hF
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hFL', ?_⟩
      rw [(hord F (hL'L hFL')).1] at hpF
      simpa using hpF
    have hcard : (L'.filter (fun F => p ∈ F)).card ≤ ((L'.image ord).filter (fun q =>
        p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card := by
      rw [← Finset.card_image_of_injOn (hordinj.mono (by
        intro F hF
        exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hF)).1))]
      exact Finset.card_le_card hsub
    have hcard' : ((L'.filter (fun F => p ∈ F)).card : ℝ) ≤ (((L'.image ord).filter (fun q =>
        p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card : ℝ) := by exact_mod_cast hcard
    have := hdeg' p hp
    nlinarith
