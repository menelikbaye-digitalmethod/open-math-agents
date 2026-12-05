import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1

-- Step Erdos101.erdos_101.R12.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R12.H2.R1.H3.R1
-- Credit: @tarnhold

/-! Generic horizontal shear and affine point-line duality for four-point collinear tuples. -/

open EuclideanGeometry
open scoped Classical

private lemma exists_inj_shear (S : Finset ℝ²) :
    ∃ s : ℝ, Set.InjOn (fun p : ℝ² => p 0 + s * p 1) (S : Set ℝ²) := by
  let Bad : Finset ℝ := S.offDiag.image (fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  obtain ⟨s, _, hs⟩ := Set.infinite_univ.exists_notMem_finset Bad
  refine ⟨s, fun p hp q hq heq => ?_⟩
  dsimp only at heq
  by_contra hpq
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at heq; linarith
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    have hsval : s = -(p 0 - q 0) / (p 1 - q 1) := by
      apply (eq_div_iff hne).mpr
      linarith
    apply hs
    rw [hsval]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1.H1 := by
  intro S Q hnc hQ huniq
  obtain ⟨s, hsinj⟩ := exists_inj_shear S
  let xs : ℝ² → ℝ := fun p => p 0 + s * p 1
  let dual : ℝ² → ℝ × ℝ := fun p => (xs p, -p 1)
  have hdual_inj : Set.InjOn dual (S : Set ℝ²) := by
    intro p hp q hq heq
    exact hsinj hp hq (Prod.mk.inj heq).1
  let L : Finset (ℝ × ℝ) := S.image dual
  have hL_card : L.card = S.card := Finset.card_image_of_injOn hdual_inj
  have hfst_inj : Set.InjOn Prod.fst (L : Set (ℝ × ℝ)) := by
    intro l1 hl1 l2 hl2 hfst
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hl1
    obtain ⟨p2, hp2, rfl⟩ := Finset.mem_image.mp hl2
    have hp12 : p1 = p2 := hsinj hp1 hp2 hfst
    rw [hp12]
  have hcap : ∀ z : ℝ × ℝ, (L.filter (fun l => z.2 = l.1 * z.1 + l.2)).card ≤ 4 := by
    intro z
    by_contra! hgt
    obtain ⟨L5, hL5sub, hL5card⟩ := Finset.exists_subset_card_eq (show 5 ≤ (L.filter (fun l => z.2 = l.1 * z.1 + l.2)).card by omega)
    let G : Finset ℝ² := S.filter (fun p => dual p ∈ L5)
    have hG_image : G.image dual = L5 := by
      ext l
      simp only [G, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨_, hpL5⟩, rfl⟩
        exact hpL5
      · intro hl
        have hlL : l ∈ L := (Finset.mem_filter.mp (hL5sub hl)).1
        obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hlL
        exact ⟨p, ⟨hpS, hl⟩, rfl⟩
    have hG_card : G.card = 5 := by
      have hinjG : Set.InjOn dual (G : Set ℝ²) := hdual_inj.mono (Finset.filter_subset _ S)
      rw [← Finset.card_image_of_injOn hinjG, hG_image, hL5card]
    apply hnc G (Finset.filter_subset _ S) hG_card
    intro a ha b hb c hc
    have ha_eq : z.2 = xs a * z.1 + (-a 1) :=
      (Finset.mem_filter.mp (hL5sub (Finset.mem_filter.mp ha).2)).2
    have hb_eq : z.2 = xs b * z.1 + (-b 1) :=
      (Finset.mem_filter.mp (hL5sub (Finset.mem_filter.mp hb).2)).2
    have hc_eq : z.2 = xs c * z.1 + (-c 1) :=
      (Finset.mem_filter.mp (hL5sub (Finset.mem_filter.mp hc).2)).2
    have hba : b 1 - a 1 = (xs b - xs a) * z.1 := by linarith
    have hca : c 1 - a 1 = (xs c - xs a) * z.1 := by linarith
    have hshear : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) =
        (xs b - xs a) * (c 1 - a 1) - (b 1 - a 1) * (xs c - xs a) := by
      dsimp [xs]; ring
    rw [hshear, hba, hca]
    ring
  let dualQ : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ × ℝ := fun q =>
    let m : ℝ := (q.2.2.2 1 - q.1 1) / (xs q.2.2.2 - xs q.1)
    (m, xs q.1 * m - q.1 1)
  have hdualQ_hits : ∀ q ∈ Q,
      ∀ p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²),
        dual p ∈ L.filter (fun l => (dualQ q).2 = l.1 * (dualQ q).1 + l.2) := by
    intro q hq p hp
    obtain ⟨h1S, h2S, h3S, h4S, h12, h13, h14, h23, h24, h34, t, u, _, _, _, hp2, hp3⟩ := hQ q hq
    have hden : xs q.2.2.2 - xs q.1 ≠ 0 :=
      sub_ne_zero.mpr (fun heq => h14 (hsinj h1S h4S heq.symm))
    let m : ℝ := (q.2.2.2 1 - q.1 1) / (xs q.2.2.2 - xs q.1)
    have hm_mul : (xs q.2.2.2 - xs q.1) * m = q.2.2.2 1 - q.1 1 :=
      mul_div_cancel₀ _ hden
    have hhit : ∀ r ∈ S, r 1 - q.1 1 = (xs r - xs q.1) * m →
        dual r ∈ L.filter (fun l => (dualQ q).2 = l.1 * (dualQ q).1 + l.2) := by
      intro r hr hrel
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r, hr, rfl⟩, ?_⟩
      change xs q.1 * m - q.1 1 = xs r * m + (-r 1)
      linarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hhit q.1 h1S (by ring)
    · refine hhit q.2.1 h2S ?_
      have hx2 : xs q.2.1 = (1 - t) * xs q.1 + t * xs q.2.2.2 := by
        dsimp [xs]; rw [hp2]; simp; ring
      have hy2 : q.2.1 1 = (1 - t) * q.1 1 + t * q.2.2.2 1 := by
        rw [hp2]; simp
      calc
        q.2.1 1 - q.1 1 = t * (q.2.2.2 1 - q.1 1) := by linarith
        _ = t * ((xs q.2.2.2 - xs q.1) * m) := by rw [← hm_mul]
        _ = (xs q.2.1 - xs q.1) * m := by rw [hx2]; ring
    · refine hhit q.2.2.1 h3S ?_
      have hx3 : xs q.2.2.1 = (1 - u) * xs q.1 + u * xs q.2.2.2 := by
        dsimp [xs]; rw [hp3]; simp; ring
      have hy3 : q.2.2.1 1 = (1 - u) * q.1 1 + u * q.2.2.2 1 := by
        rw [hp3]; simp
      calc
        q.2.2.1 1 - q.1 1 = u * (q.2.2.2 1 - q.1 1) := by linarith
        _ = u * ((xs q.2.2.2 - xs q.1) * m) := by rw [← hm_mul]
        _ = (xs q.2.2.1 - xs q.1) * m := by rw [hx3]; ring
    · exact hhit q.2.2.2 h4S hm_mul.symm
  have hfour_card : ∀ q ∈ Q, ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²).card = 4 := by
    intro q hq
    obtain ⟨_, _, _, _, h12, h13, h14, h23, h24, h34, _⟩ := hQ q hq
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
  have hfour_sub : ∀ q ∈ Q, ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ⊆ S := by
    intro q hq p hp
    obtain ⟨h1S, h2S, h3S, h4S, _⟩ := hQ q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hdualQ_card4 : ∀ q ∈ Q,
      (L.filter (fun l => (dualQ q).2 = l.1 * (dualQ q).1 + l.2)).card = 4 := by
    intro q hq
    have hsub : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²).image dual ⊆
        L.filter (fun l => (dualQ q).2 = l.1 * (dualQ q).1 + l.2) := by
      intro l hl
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
      exact hdualQ_hits q hq p hp
    have himg : (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²).image dual).card = 4 := by
      rw [Finset.card_image_of_injOn (hdual_inj.mono (hfour_sub q hq)), hfour_card q hq]
    have hge4 : 4 ≤ (L.filter (fun l => (dualQ q).2 = l.1 * (dualQ q).1 + l.2)).card :=
      himg ▸ Finset.card_le_card hsub
    have hle4 := hcap (dualQ q)
    omega
  have hdualQ_inj : Set.InjOn dualQ (Q : Set _) := by
    intro q hq r hr heq
    have hq_img : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²).image dual =
        L.filter (fun l => (dualQ q).2 = l.1 * (dualQ q).1 + l.2) := by
      apply Finset.eq_of_subset_of_card_le
      · intro l hl
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
        exact hdualQ_hits q hq p hp
      · rw [Finset.card_image_of_injOn (hdual_inj.mono (hfour_sub q hq)),
          hfour_card q hq, hdualQ_card4 q hq]
    have hr_img : ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²).image dual =
        L.filter (fun l => (dualQ q).2 = l.1 * (dualQ q).1 + l.2) := by
      rw [heq]
      apply Finset.eq_of_subset_of_card_le
      · intro l hl
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
        exact hdualQ_hits r hr p hp
      · rw [Finset.card_image_of_injOn (hdual_inj.mono (hfour_sub r hr)),
          hfour_card r hr, hdualQ_card4 r hr]
    have hset_eq : ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) = {r.1, r.2.1, r.2.2.1, r.2.2.2} := by
      ext p
      constructor
      · intro hp
        have hmem : dual p ∈ ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²).image dual := by
          rw [hr_img, ← hq_img]
          exact Finset.mem_image_of_mem dual hp
        obtain ⟨p', hp', hdp⟩ := Finset.mem_image.mp hmem
        have hpp' : p' = p := hdual_inj (hfour_sub r hr hp') (hfour_sub q hq hp) hdp
        rwa [← hpp']
      · intro hp
        have hmem : dual p ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²).image dual := by
          rw [hq_img, ← hr_img]
          exact Finset.mem_image_of_mem dual hp
        obtain ⟨p', hp', hdp⟩ := Finset.mem_image.mp hmem
        have hpp' : p' = p := hdual_inj (hfour_sub q hq hp') (hfour_sub r hr hp) hdp
        rwa [← hpp']
    apply huniq q hq r hr
    rw [hset_eq, Finset.inter_self, hfour_card r hr]
    decide
  let P : Finset (ℝ × ℝ) := Q.image dualQ
  refine ⟨L, P, hL_card, Finset.card_image_of_injOn hdualQ_inj, hfst_inj, hcap, ?_⟩
  intro z hz
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
  exact hdualQ_card4 q hq
