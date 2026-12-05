import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R8.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R8.H2.R1
-- Credit: @futurum-dev

/-! Minimum-degree core by an extremal choice. For a subfamily L' of L4 let V(L') be the set of points of T \ B on
some line of L', and choose L' maximizing f(L') = 2 s |L'| - |T| |V(L')|. Comparing with L4 gives
2 s |L'| >= 2 s |L4| - |T|^2 >= |T|^2. Removing all lines through a point p of V(L') loses deg(p) lines and at least
the point p, so maximality gives |T| <= 2 s deg(p). The role classes U' i are the points of V(L') of role i; every
line of L' carries its four role points. -/

open EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1.H1 := by
  intro s hs T B hBT W c L4 hL4 hlines
  let V : Finset (AffineSubspace ℝ ℝ²) → Finset ℝ² :=
    fun L' => (T \ B).filter (fun p => ∃ L ∈ L', p ∈ L)
  let f : Finset (AffineSubspace ℝ ℝ²) → ℤ :=
    fun L' => 2 * (s : ℤ) * (L'.card : ℤ) - (T.card : ℤ) * ((V L').card : ℤ)
  obtain ⟨Ls, hLs, hmax⟩ := Finset.exists_max_image L4.powerset f
    ⟨L4, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  rw [Finset.mem_powerset] at hLs
  refine ⟨fun i => (V Ls).filter (fun p => ∀ j : Fin 4, c (W p j) = ⟨4 * i.1 + j.1, by omega⟩),
    ?_, ?_, Ls, hLs, ?_, ?_, ?_⟩
  · intro i p hp
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  · intro i p hp
    exact (Finset.mem_filter.mp hp).2
  · have h1 : 2 * (s : ℤ) * (L4.card : ℤ) - (T.card : ℤ) * ((V L4).card : ℤ)
        ≤ 2 * (s : ℤ) * (Ls.card : ℤ) - (T.card : ℤ) * ((V Ls).card : ℤ) :=
      hmax L4 (Finset.mem_powerset.mpr (Finset.Subset.refl _))
    have hV : (V L4).card ≤ T.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_le_card Finset.sdiff_subset)
    have hV' : ((V L4).card : ℤ) ≤ (T.card : ℤ) := by exact_mod_cast hV
    have a : (T.card : ℤ) * ((V L4).card : ℤ) ≤ (T.card : ℤ) * (T.card : ℤ) :=
      mul_le_mul_of_nonneg_left hV' (Nat.cast_nonneg _)
    have b : (0 : ℤ) ≤ (T.card : ℤ) * ((V Ls).card : ℤ) := by positivity
    have hL4' : (T.card : ℤ) * (T.card : ℤ) ≤ (s : ℤ) * (L4.card : ℤ) := by
      have : ((T.card ^ 2 : ℕ) : ℤ) ≤ ((s * L4.card : ℕ) : ℤ) := by exact_mod_cast hL4
      push_cast at this
      nlinarith
    have hgoal : (T.card : ℤ) * (T.card : ℤ) ≤ 2 * (s : ℤ) * (Ls.card : ℤ) := by linarith
    have hgoal' : ((T.card ^ 2 : ℕ) : ℤ) ≤ ((2 * s * Ls.card : ℕ) : ℤ) := by
      push_cast
      nlinarith
    exact_mod_cast hgoal'
  · intro L hL i
    obtain ⟨-, -, p, -, hp, hrole⟩ := hlines L (hLs hL)
    exact ⟨p i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hp i).1, L, hL, (hp i).2⟩,
      fun j => hrole i j⟩, (hp i).2⟩
  · intro i p hp
    have hpV : p ∈ V Ls := (Finset.mem_filter.mp hp).1
    have h2 : 2 * (s : ℤ) * ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ)
        - (T.card : ℤ) * ((V (Ls.filter (fun L => ¬ p ∈ L))).card : ℤ)
        ≤ 2 * (s : ℤ) * (Ls.card : ℤ) - (T.card : ℤ) * ((V Ls).card : ℤ) :=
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
    have e : 2 * (s : ℤ) * (Ls.card : ℤ) = 2 * (s : ℤ) * ((Ls.filter (fun L => p ∈ L)).card : ℤ)
        + 2 * (s : ℤ) * ((Ls.filter (fun L => ¬ p ∈ L)).card : ℤ) := by
      rw [← hsplit']
      ring
    have hfin : (T.card : ℤ) ≤ 2 * (s : ℤ) * ((Ls.filter (fun L => p ∈ L)).card : ℤ) := by
      linarith
    have hfin' : ((T.card : ℕ) : ℤ) ≤ ((2 * s * (Ls.filter (fun L => p ∈ L)).card : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hfin'
