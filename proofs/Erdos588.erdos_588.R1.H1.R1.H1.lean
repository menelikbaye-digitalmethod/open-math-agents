import OMAReductions.R_Erdos588_erdos_588_R1_H1_R1
import Mathlib

-- Step Erdos588.erdos_588.R1.H1.R1.H1: hypothesis H1 of reduction Erdos588.erdos_588.R1.H1.R1
-- Credit: @MykhailoDmytriakha
-- Adapted from proofs/Erdos101.erdos_101.R2.H1.R3.H1.lean (Apache-2.0; added in commit c7d1350eb9); about 88% of
-- its long lines are shared with that file. Changes: four-point lines become k-point lines (k ≥ 4); the third
-- point on a line is found from k ≥ 4 > 2.

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Filter Asymptotics
open scoped Classical

namespace Erdos588R1H1R1Proof

theorem extract588_coeffs {S : Finset ℝ²} (T : Finset (S × S × S)) (hT : ExplicitDisjoint T)
    (hr : ∀ e ∈ T, ∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧
      AffineMap.lineMap (e.1 : ℝ²) (e.2.1 : ℝ²) r = (e.2.2 : ℝ²)) :
    ∃ a b d : S → S → ℝˣ,
      ∀ e ∈ T, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2 := by
  let rho : S × S × S → ℝ := fun e =>
    if h : ∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧
      AffineMap.lineMap (e.1 : ℝ²) (e.2.1 : ℝ²) r = (e.2.2 : ℝ²) then Classical.choose h else 2
  have hrho : ∀ e, rho e ≠ 0 ∧ rho e ≠ 1 := by
    intro e
    by_cases h : ∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧
        AffineMap.lineMap (e.1 : ℝ²) (e.2.1 : ℝ²) r = (e.2.2 : ℝ²)
    · have hs := Classical.choose_spec h
      simp only [rho, dif_pos h]
      exact ⟨hs.1, hs.2.1⟩
    · simp only [rho, dif_neg h]
      norm_num
  have hrhoT : ∀ e ∈ T, AffineMap.lineMap (e.1 : ℝ²) (e.2.1 : ℝ²) (rho e) = (e.2.2 : ℝ²) := by
    intro e he
    have h := hr e he
    have hs := Classical.choose_spec h
    simp only [rho, dif_pos h]
    exact hs.2.2
  let au : S × S × S → ℝˣ := fun e => Units.mk0 (1 - rho e) (sub_ne_zero.mpr (hrho e).2.symm)
  let bu : S × S × S → ℝˣ := fun e => Units.mk0 (rho e) (hrho e).1
  have uniq1 : ∀ e ∈ T, ∀ e' ∈ T, e'.1 = e.1 → e'.2.2 = e.2.2 → e' = e := by
    rintro ⟨x, y, z⟩ he ⟨x', y', z'⟩ he' h1 h2
    simp only at h1 h2
    subst h1 h2
    have := hT.inj₁ he' he
    subst this
    rfl
  have uniq2 : ∀ e ∈ T, ∀ e' ∈ T, e'.2.1 = e.2.1 → e'.2.2 = e.2.2 → e' = e := by
    rintro ⟨x, y, z⟩ he ⟨x', y', z'⟩ he' h1 h2
    simp only at h1 h2
    subst h1 h2
    have := hT.inj₀ he' he
    subst this
    rfl
  have uniq3 : ∀ e ∈ T, ∀ e' ∈ T, e'.1 = e.1 → e'.2.1 = e.2.1 → e' = e := by
    rintro ⟨x, y, z⟩ he ⟨x', y', z'⟩ he' h1 h2
    simp only at h1 h2
    subst h1 h2
    have := hT.inj₂ he' he
    subst this
    rfl
  refine ⟨fun u w => if h : ∃ e ∈ T, e.1 = u ∧ e.2.2 = w then au (Classical.choose h) else 1,
    fun v w => if h : ∃ e ∈ T, e.2.1 = v ∧ e.2.2 = w then bu (Classical.choose h) else 1,
    fun u v => if h : ∃ e ∈ T, e.1 = u ∧ e.2.1 = v then
      bu (Classical.choose h) / au (Classical.choose h) else 1, ?_⟩
  intro e he
  have h1 : ∃ e' ∈ T, e'.1 = e.1 ∧ e'.2.2 = e.2.2 := ⟨e, he, rfl, rfl⟩
  have h2 : ∃ e' ∈ T, e'.2.1 = e.2.1 ∧ e'.2.2 = e.2.2 := ⟨e, he, rfl, rfl⟩
  have h3 : ∃ e' ∈ T, e'.1 = e.1 ∧ e'.2.1 = e.2.1 := ⟨e, he, rfl, rfl⟩
  have c1 : Classical.choose h1 = e := by
    obtain ⟨hm, ha, hb⟩ := Classical.choose_spec h1
    exact uniq1 e he _ hm ha hb
  have c2 : Classical.choose h2 = e := by
    obtain ⟨hm, ha, hb⟩ := Classical.choose_spec h2
    exact uniq2 e he _ hm ha hb
  have c3 : Classical.choose h3 = e := by
    obtain ⟨hm, ha, hb⟩ := Classical.choose_spec h3
    exact uniq3 e he _ hm ha hb
  simp only [dif_pos h1, dif_pos h2, dif_pos h3, c1, c2, c3]
  refine ⟨?_, ?_, by simp⟩
  · simp [au, bu]
  · have := hrhoT e he
    rw [AffineMap.lineMap_apply_module] at this
    simpa [au, bu] using this


theorem extract588_exists_triple (k : ℕ) (hk : 4 ≤ k) (S : Finset ℝ²) :
    ∀ L ∈ linesWithPointsFor k (S : Set ℝ²), ∃ e : S × S × S,
      e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = L ∧ (e.2.2 : ℝ²) ∈ L := by
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, h4⟩
  have hz : ∃ z ∈ (S : Set ℝ²), z ∈ line[ℝ, p, q] ∧ z ≠ p ∧ z ≠ q := by
    by_contra hne
    push Not at hne
    have hsub : ((line[ℝ, p, q] : Set ℝ²) ∩ (S : Set ℝ²)) ⊆ {p, q} := by
      rintro z ⟨hzL, hzS⟩
      by_cases h : z = p
      · simp [h]
      · simp [hne z hzS hzL h]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [h4, Set.ncard_pair hpq] at hle
    omega
  obtain ⟨z, hzS, hzL, hzp, hzq⟩ := hz
  refine ⟨(⟨p, hp⟩, ⟨q, hq⟩, ⟨z, hzS⟩), ?_, ?_, ?_, rfl, hzL⟩
  · intro h
    exact hpq (congrArg Subtype.val h)
  · intro h
    exact hzp (congrArg Subtype.val h).symm
  · intro h
    exact hzq (congrArg Subtype.val h).symm

theorem extract588_finite (k : ℕ) (S : Finset ℝ²) : (linesWithPointsFor k (S : Set ℝ²)).Finite := by
  apply ((S.finite_toSet.prod S.finite_toSet).image
    (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).subset
  rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

end Erdos588R1H1R1Proof

open Erdos588R1H1R1Proof

theorem OMA.solution : OMA.R_Erdos588_erdos_588_R1_H1_R1.H1 := by
  intro k hk δ hδ
  refine ⟨δ, hδ, 0, fun S _ _ hL => ?_⟩
  have hfin := extract588_finite k S
  choose f hf using extract588_exists_triple k hk S
  let T : Finset (S × S × S) :=
    hfin.toFinset.attach.image (fun L => f L.1 (hfin.mem_toFinset.mp L.2))
  have hmemT : ∀ e ∈ T, ∃ L hL, f L hL = e := by
    intro e he
    simp only [T, Finset.mem_image, Finset.mem_attach, true_and] at he
    obtain ⟨L, rfl⟩ := he
    exact ⟨L.1, _, rfl⟩
  have hpts : ∀ L hL, ((f L hL).1 : ℝ²) ∈ L ∧ ((f L hL).2.1 : ℝ²) ∈ L ∧
      ((f L hL).2.2 : ℝ²) ∈ L := by
    intro L hL
    obtain ⟨_, _, _, hl, hz⟩ := hf L hL
    refine ⟨?_, ?_, hz⟩
    · have h0 := left_mem_affineSpan_pair ℝ ((f L hL).1 : ℝ²) ((f L hL).2.1 : ℝ²)
      rw [hl] at h0
      exact h0
    · have h0 := right_mem_affineSpan_pair ℝ ((f L hL).1 : ℝ²) ((f L hL).2.1 : ℝ²)
      rw [hl] at h0
      exact h0
  have hsame : ∀ L hL L' hL', ∀ u v : ℝ², u ≠ v → u ∈ L → v ∈ L → u ∈ L' → v ∈ L' →
      f L hL = f L' hL' := by
    intro L hL L' hL' u v huv hu hv hu' hv'
    have e1 : line[ℝ, u, v] = L := by
      rw [← (hf L hL).2.2.2.1] at hu hv ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hu hv huv
    have e2 : line[ℝ, u, v] = L' := by
      rw [← (hf L' hL').2.2.2.1] at hu' hv' ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hu' hv' huv
    have : L = L' := e1.symm.trans e2
    subst this
    rfl
  have hED : ExplicitDisjoint T := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b c a' h h'
      obtain ⟨L, hL, hfe⟩ := hmemT _ h
      obtain ⟨L', hL', hfe'⟩ := hmemT _ h'
      have p1 := hpts L hL
      have p2 := hpts L' hL'
      have d1 := (hf L hL).2.2.1
      rw [hfe] at p1 d1
      rw [hfe'] at p2
      have := hsame L hL L' hL' (b : ℝ²) (c : ℝ²) (fun h => d1 (Subtype.ext h))
        p1.2.1 p1.2.2 p2.2.1 p2.2.2
      rw [hfe, hfe'] at this
      exact (Prod.mk.inj this).1
    · intro a b c b' h h'
      obtain ⟨L, hL, hfe⟩ := hmemT _ h
      obtain ⟨L', hL', hfe'⟩ := hmemT _ h'
      have p1 := hpts L hL
      have p2 := hpts L' hL'
      have d1 := (hf L hL).2.1
      rw [hfe] at p1 d1
      rw [hfe'] at p2
      have := hsame L hL L' hL' (a : ℝ²) (c : ℝ²) (fun h => d1 (Subtype.ext h))
        p1.1 p1.2.2 p2.1 p2.2.2
      rw [hfe, hfe'] at this
      exact (Prod.mk.inj (Prod.mk.inj this).2).1
    · intro a b c c' h h'
      obtain ⟨L, hL, hfe⟩ := hmemT _ h
      obtain ⟨L', hL', hfe'⟩ := hmemT _ h'
      have p1 := hpts L hL
      have p2 := hpts L' hL'
      have d1 := (hf L hL).1
      rw [hfe] at p1 d1
      rw [hfe'] at p2
      have := hsame L hL L' hL' (a : ℝ²) (b : ℝ²) (fun h => d1 (Subtype.ext h))
        p1.1 p1.2.1 p2.1 p2.2.1
      rw [hfe, hfe'] at this
      exact (Prod.mk.inj (Prod.mk.inj this).2).2
  have hinj : Function.Injective
      (fun L : hfin.toFinset => f L.1 (hfin.mem_toFinset.mp L.2)) := by
    intro L L' h
    apply Subtype.ext
    have := congrArg (fun e : S × S × S => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) h
    simp only at this
    rwa [(hf L.1 _).2.2.2.1, (hf L'.1 _).2.2.2.1] at this
  have hcard : T.card = (linesWithPointsFor k (S : Set ℝ²)).ncard := by
    simp only [T]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach,
      Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨a, b, d, habd⟩ := extract588_coeffs T hED (by
    intro e he
    obtain ⟨L, hL, rfl⟩ := hmemT e he
    obtain ⟨h12, h13, h23, hl, hz⟩ := hf L hL
    have hz' : ((f L hL).2.2 : ℝ²) ∈ line[ℝ, ((f L hL).1 : ℝ²), ((f L hL).2.1 : ℝ²)] := by
      rw [hl]; exact hz
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz'
    refine ⟨r, ?_, ?_, hr⟩
    · rintro rfl
      rw [AffineMap.lineMap_apply_zero] at hr
      exact h13 (Subtype.ext hr)
    · rintro rfl
      rw [AffineMap.lineMap_apply_one] at hr
      exact h23 (Subtype.ext hr))
  refine ⟨T, hED, ?_, ?_, ?_, a, b, d, habd⟩
  · rw [hcard]; exact hL
  · intro e he e' he' h
    obtain ⟨L, hL, rfl⟩ := hmemT e he
    obtain ⟨L', hL', rfl⟩ := hmemT e' he'
    simp only at h
    rw [(hf L hL).2.2.2.1, (hf L' hL').2.2.2.1] at h
    subst h
    rfl
  · intro e he
    obtain ⟨L, hL, rfl⟩ := hmemT e he
    obtain ⟨h12, h13, h23, hl, _⟩ := hf L hL
    exact ⟨h12, h13, h23, by rw [hl]; exact hL⟩
