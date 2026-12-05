import OMAReductions.R_Erdos101_erdos_101_R10
import Mathlib

-- Step Erdos101.erdos_101.R10.H1: hypothesis H1 of reduction Erdos101.erdos_101.R10
-- Credit: @futurum-dev
-- Uses north_plane_unique_of_two_sphere_pts from the reduction file.

/-! Take eta = delta / 2 and N = 0. For a subset X of U let C(X) be the circles of C with all four points in X, and
choose X maximizing |C(X)| - (delta / 2) |U| |X|. Comparing with U gives |C(X)| >= (delta / 2) |U|^2. Removing a
point u of X loses only the circles through u, so maximality gives deg(u) >= (delta / 2) |U|. Two points determine
at most one canonical circle, so deg(u) <= |X|, hence |X| >= (delta / 2) |U|. -/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10.H1 := by
  intro δ hδ
  refine ⟨δ / 2, by positivity, 0, ?_⟩
  intro U C _ hU hcap hC hdense
  let Cf : Finset (Fin 3 → ℝ) → Finset (Fin 3 → ℝ) := fun X =>
    C.filter (fun n => (X.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4)
  let f : Finset (Fin 3 → ℝ) → ℝ := fun X =>
    ((Cf X).card : ℝ) - δ / 2 * (U.card : ℝ) * (X.card : ℝ)
  obtain ⟨Us, hUs, hmax⟩ := Finset.exists_max_image U.powerset f
    ⟨U, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  rw [Finset.mem_powerset] at hUs
  have hCU : Cf U = C := Finset.filter_true_of_mem (fun n hn => (hC n hn).2)
  have h1 : ((Cf U).card : ℝ) - δ / 2 * (U.card : ℝ) * (U.card : ℝ)
      ≤ ((Cf Us).card : ℝ) - δ / 2 * (U.card : ℝ) * (Us.card : ℝ) :=
    hmax U (Finset.mem_powerset.mpr (Finset.Subset.refl _))
  rw [hCU] at h1
  have hUsU : (Us.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card hUs
  have hUn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
  have hUsn : (0 : ℝ) ≤ (Us.card : ℝ) := Nat.cast_nonneg _
  have hCs : δ / 2 * (U.card : ℝ) ^ 2 ≤ ((Cf Us).card : ℝ) := by
    nlinarith [mul_nonneg (mul_nonneg hδ.le hUn) hUsn]
  have hdeg : ∀ u ∈ Us, δ / 2 * (U.card : ℝ)
      ≤ (((Cf Us).filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card : ℝ) := by
    intro u hu
    have h2 : ((Cf (Us.erase u)).card : ℝ) - δ / 2 * (U.card : ℝ) * ((Us.erase u).card : ℝ)
        ≤ ((Cf Us).card : ℝ) - δ / 2 * (U.card : ℝ) * (Us.card : ℝ) :=
      hmax _ (Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hUs))
    have hsub : (Cf Us).filter (fun n => ¬ (n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)) ⊆ Cf (Us.erase u) := by
      intro n hn
      obtain ⟨hnC, hnu⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnC', h4⟩ := Finset.mem_filter.mp hnC
      refine Finset.mem_filter.mpr ⟨hnC', ?_⟩
      rw [← h4]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hv⟩, hinc⟩
        exact ⟨hv, hinc⟩
      · rintro ⟨hv, hinc⟩
        exact ⟨⟨fun hvu => hnu (hvu ▸ hinc), hv⟩, hinc⟩
    have hsplit : ((Cf Us).filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card
        + ((Cf Us).filter (fun n => ¬ (n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0))).card = (Cf Us).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun x _ h1 h2 => h2 h1))]
      congr 1
      ext n
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hc1 := Finset.card_le_card hsub
    have he : ((Us.erase u).card : ℝ) = (Us.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hu, Nat.cast_sub (Finset.card_pos.mpr ⟨u, hu⟩)]
      simp
    rw [he] at h2
    have hc1' : (((Cf Us).filter (fun n => ¬ (n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0))).card : ℝ)
        ≤ ((Cf (Us.erase u)).card : ℝ) := by exact_mod_cast hc1
    have hsplit' : (((Cf Us).filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card : ℝ)
        + (((Cf Us).filter (fun n => ¬ (n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0))).card : ℝ) = ((Cf Us).card : ℝ) := by
      exact_mod_cast hsplit
    nlinarith
  have hdegle : ∀ u ∈ Us, ((Cf Us).filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ Us.card := by
    intro u hu
    refine Finset.card_le_card_of_forall_subsingleton
      (fun n v => (n 0 * v 0 + n 1 * v 1 + n 2 * (1 - v 2) = 0) ∧ v ≠ u) ?_ ?_
    · intro n hn
      obtain ⟨hnC, hnu⟩ := Finset.mem_filter.mp hn
      obtain ⟨hnC', h4⟩ := Finset.mem_filter.mp hnC
      obtain ⟨v, hv, hvu⟩ := Finset.exists_mem_ne
        (by omega : 1 < (Us.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card) u
      obtain ⟨hvU, hvinc⟩ := Finset.mem_filter.mp hv
      exact ⟨v, hvU, hvinc, hvu⟩
    · intro v hv n1 hn1 n2 hn2
      obtain ⟨hn1s, hn1inc, hvu⟩ := hn1
      obtain ⟨hn2s, hn2inc, _⟩ := hn2
      have a1 := Finset.mem_filter.mp hn1s
      have a2 := Finset.mem_filter.mp hn2s
      exact OMA.R_Erdos101_erdos_101_R10.north_plane_unique_of_two_sphere_pts
        (hU u (hUs hu)) (hU v (hUs hv)) (Ne.symm hvu)
        (hC n1 (Finset.mem_filter.mp a1.1).1).1 (hC n2 (Finset.mem_filter.mp a2.1).1).1
        a1.2 hn1inc a2.2 hn2inc
  by_cases hne : Us.Nonempty
  · obtain ⟨u0, hu0⟩ := hne
    have hlow : δ / 2 * (U.card : ℝ) ≤ (Us.card : ℝ) :=
      (hdeg u0 hu0).trans (by exact_mod_cast hdegle u0 hu0)
    refine ⟨Us, Cf Us, hUs, Finset.filter_subset _ _, hlow, ?_, ?_, ?_⟩
    · have hsq : (Us.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 := by nlinarith
      nlinarith
    · intro n hn
      obtain ⟨hnC, h4⟩ := Finset.mem_filter.mp hn
      exact ⟨(hC n hnC).1, h4⟩
    · intro u hu
      exact le_trans (by nlinarith) (hdeg u hu)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hC0 : Cf Us = ∅ := by
      rw [hne]
      exact Finset.filter_eq_empty_iff.mpr (fun n _ => by simp)
    have hz : ((Cf Us).card : ℝ) = 0 := by
      rw [hC0]
      simp
    have hsq0 : (U.card : ℝ) ^ 2 ≤ 0 := by
      by_contra hh
      have hh' : 0 < (U.card : ℝ) ^ 2 := not_le.mp hh
      nlinarith [mul_pos (half_pos hδ) hh']
    have hU0 : (U.card : ℝ) = 0 :=
      (pow_eq_zero_iff (two_ne_zero)).mp (le_antisymm hsq0 (sq_nonneg _))
    refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, ?_, ?_, ?_, ?_⟩
    · rw [hU0]
      simp
    · simp
    · intro n hn
      exact absurd hn (Finset.notMem_empty n)
    · intro u hu
      exact absurd hu (Finset.notMem_empty u)
