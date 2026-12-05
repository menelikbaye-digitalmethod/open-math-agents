import OMAReductions.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R2

/-!
# Step Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R2.H1

Katona's intersecting shadow theorem for 3-uniform families: an intersecting family `F` of 3-sets
has at least `|F|` pairs in its 2-shadow.

Double count (pair, edge) incidences: `∑_{p ∈ ∂F} deg p = 3 |F|`. If every pair has degree at most 3
we are done. Otherwise take a pair `{x, y}` of maximum degree `d ≥ 4`. Then every edge meets
`{x, y}` (an edge avoiding it would contain the `d ≥ 4` third points of the edges through
`{x, y}`). Split `F` into edges through both, through `x` only and through `y` only. The
shadow contains `{x, y}`, the `d` pairs `{x, z}`, the `d` pairs `{y, z}` and the links
`C` (of `x`) and `D` (of `y`), so `|∂F| - |F| ≥ d + 1 - |C ∩ D|`. Finally `C ∩ D` is a
pairwise intersecting family of pairs in which every point has degree at most `d` (by maximality
of `d`), so it has at most `d + 1` members.
-/

-- Step Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R2.H1: hypothesis H1 of reduction Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R2
-- Credit: @SulkBash

open Finset

namespace Katona3Shadow

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The 2-shadow of a family, written as in the statement. -/
abbrev shadow2 (F : Finset (Finset α)) : Finset (Finset α) :=
  (univ.powersetCard 2).filter fun p => ∃ e ∈ F, p ⊆ e

lemma mem_shadow2 {F : Finset (Finset α)} {p : Finset α} :
    p ∈ shadow2 F ↔ p.card = 2 ∧ ∃ e ∈ F, p ⊆ e := by
  simp [shadow2, mem_powersetCard]

/-- Double counting of (pair, edge) incidences. -/
lemma sum_deg (F : Finset (Finset α)) (h3 : ∀ e ∈ F, e.card = 3) :
    ∑ p ∈ shadow2 F, (F.filter (p ⊆ ·)).card = 3 * F.card := by
  have h1 : ∀ e ∈ F, ((shadow2 F).filter (· ⊆ e)).card = 3 := by
    intro e he
    have : (shadow2 F).filter (· ⊆ e) = e.powersetCard 2 := by
      ext p
      rw [mem_filter, mem_shadow2, mem_powersetCard]
      constructor
      · rintro ⟨⟨hc, -⟩, hs⟩; exact ⟨hs, hc⟩
      · rintro ⟨hs, hc⟩; exact ⟨⟨hc, e, he, hs⟩, hs⟩
    rw [this, card_powersetCard, h3 e he]; rfl
  calc ∑ p ∈ shadow2 F, (F.filter (p ⊆ ·)).card
      = ∑ p ∈ shadow2 F, ∑ e ∈ F, if p ⊆ e then 1 else 0 :=
        sum_congr rfl (fun p _ => card_filter _ _)
    _ = ∑ e ∈ F, ∑ p ∈ shadow2 F, if p ⊆ e then 1 else 0 := sum_comm
    _ = ∑ e ∈ F, ((shadow2 F).filter (· ⊆ e)).card :=
        sum_congr rfl (fun e _ => (card_filter _ _).symm)
    _ = ∑ _e ∈ F, 3 := sum_congr rfl h1
    _ = 3 * F.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- A pairwise intersecting family of 2-sets in which every point lies in at most `d` members
has at most `d + 1` members. -/
lemma inter_bound (H : Finset (Finset α)) (d : ℕ) (h2 : ∀ q ∈ H, q.card = 2)
    (hI : ∀ q1 ∈ H, ∀ q2 ∈ H, ¬ Disjoint q1 q2) (hdeg : ∀ w, (H.filter (w ∈ ·)).card ≤ d) :
    H.card ≤ d + 1 := by
  rcases H.eq_empty_or_nonempty with hH | ⟨q0, hq0⟩
  · simp [hH]
  obtain ⟨a, b, hab, hq0eq⟩ := card_eq_two.mp (h2 q0 hq0)
  have hsplit : (H.filter (a ∈ ·)).card + (H.filter (fun q => ¬ a ∈ q)).card = H.card :=
    card_filter_add_card_filter_not _
  have hYb : H.filter (fun q => ¬ a ∈ q) ⊆ H.filter (b ∈ ·) := by
    intro q hq
    obtain ⟨hqH, haq⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨hqH, ?_⟩
    obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.mp (hI _ hq0 q hqH)
    rw [hq0eq, mem_insert, mem_singleton] at hz1
    rcases hz1 with h | h
    · rw [h] at hz2; exact absurd hz2 haq
    · rw [h] at hz2; exact hz2
  have hYd := (card_le_card hYb).trans (hdeg b)
  have hXd := hdeg a
  by_cases hX1 : (H.filter (a ∈ ·)).card ≤ 1
  · omega
  push_neg at hX1
  obtain ⟨q1, hq1X, hq1ne⟩ := exists_mem_ne hX1 q0
  obtain ⟨hq1H, haq1⟩ := mem_filter.mp hq1X
  have hc1 : (q1.erase a).card = 1 := by rw [card_erase_of_mem haq1, h2 q1 hq1H]
  obtain ⟨c, hc⟩ := card_eq_one.mp hc1
  have hq1eq : q1 = {a, c} := by rw [← insert_erase haq1, hc]
  have hcb : c ≠ b := by
    intro h; apply hq1ne; rw [hq1eq, h, hq0eq]
  have hY1 : H.filter (fun q => ¬ a ∈ q) ⊆ {{b, c}} := by
    intro q hq
    obtain ⟨hqH, haq⟩ := mem_filter.mp hq
    have hbq : b ∈ q := (mem_filter.mp (hYb hq)).2
    obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.mp (hI _ hq1H q hqH)
    rw [hq1eq, mem_insert, mem_singleton] at hz1
    have hcq : c ∈ q := by
      rcases hz1 with h | h
      · rw [h] at hz2; exact absurd hz2 haq
      · rw [h] at hz2; exact hz2
    rw [mem_singleton]
    symm
    apply eq_of_subset_of_card_le
    · intro t ht
      rw [mem_insert, mem_singleton] at ht
      rcases ht with h | h
      · rw [h]; exact hbq
      · rw [h]; exact hcq
    · exact (h2 q hqH).trans_le (card_pair_eq_two_iff.mpr hcb.symm).ge
  have := card_le_card hY1
  rw [card_singleton] at this
  omega

/-- Katona's intersecting shadow theorem for 3-uniform families: an intersecting family of
3-sets has at least as many 2-sets in its shadow as it has members. -/
theorem katona3 (F : Finset (Finset α)) (h3 : ∀ e ∈ F, e.card = 3)
    (hI : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A B) :
    F.card ≤ (shadow2 F).card := by
  have hsum := sum_deg F h3
  by_cases hlow : ∀ p ∈ shadow2 F, (F.filter (p ⊆ ·)).card ≤ 3
  · have h := sum_le_sum hlow
    rw [hsum, sum_const, smul_eq_mul] at h
    omega
  push_neg at hlow
  obtain ⟨p1, hp1S, hp1⟩ := hlow
  obtain ⟨p0, hp0S, hmax⟩ :=
    (shadow2 F).exists_max_image (fun p => (F.filter (p ⊆ ·)).card) ⟨p1, hp1S⟩
  have hd4 : 4 ≤ (F.filter (p0 ⊆ ·)).card := by have := hmax p1 hp1S; omega
  obtain ⟨hp0c, -⟩ := mem_shadow2.mp hp0S
  obtain ⟨x, y, hxy, hp0eq⟩ := card_eq_two.mp hp0c
  subst hp0eq
  -- (i) every edge meets `{x, y}`
  have hmeet : ∀ e ∈ F, x ∈ e ∨ y ∈ e := by
    intro e he
    by_contra hne
    push_neg at hne
    have hsub : (F.filter (({x, y} : Finset α) ⊆ ·)).image (fun f => f \ {x, y}) ⊆
        e.powersetCard 1 := by
      intro q hq
      obtain ⟨f, hf, hfq⟩ := mem_image.mp hq
      obtain ⟨hfF, hpf⟩ := mem_filter.mp hf
      rw [← hfq, mem_powersetCard]
      have hcard : (f \ {x, y}).card = 1 := by
        rw [card_sdiff_of_subset hpf, h3 f hfF, card_pair_eq_two_iff.mpr hxy]
      refine ⟨?_, hcard⟩
      have hne' : f ≠ e := by
        intro h; rw [h] at hpf; exact hne.1 (hpf (mem_insert_self x {y}))
      obtain ⟨z, hzf, hze⟩ := not_disjoint_iff.mp (hI f hfF e he hne')
      obtain ⟨w, hw⟩ := card_eq_one.mp hcard
      have hzw : z ∈ f \ {x, y} := by
        rw [mem_sdiff, mem_insert, mem_singleton]
        refine ⟨hzf, ?_⟩
        rintro (h | h)
        · rw [h] at hze; exact hne.1 hze
        · rw [h] at hze; exact hne.2 hze
      rw [hw, mem_singleton] at hzw
      rw [hw, singleton_subset_iff, ← hzw]
      exact hze
    have hinj : Set.InjOn (fun f => f \ {x, y})
        ((F.filter (({x, y} : Finset α) ⊆ ·) : Finset (Finset α)) : Set (Finset α)) := by
      intro f hf g hg hfg
      have hpf := (mem_filter.mp hf).2
      have hpg := (mem_filter.mp hg).2
      simp only at hfg
      rw [← sdiff_union_of_subset hpf, ← sdiff_union_of_subset hpg, hfg]
    have := card_le_card hsub
    rw [card_image_of_injOn hinj, card_powersetCard, h3 e he] at this
    norm_num at this
    omega
  -- notation
  set d := (F.filter (({x, y} : Finset α) ⊆ ·)).card with hd
  set E0 := F.filter (({x, y} : Finset α) ⊆ ·) with hE0
  set Fx := F.filter (fun e => x ∈ e ∧ ¬ y ∈ e) with hFx
  set Fy := F.filter (fun e => y ∈ e ∧ ¬ x ∈ e) with hFy
  have hxy2 : ({x, y} : Finset α).card = 2 := card_pair_eq_two_iff.mpr hxy
  -- (ii) `|F| ≤ d + |Fx| + |Fy|`
  have hFcard : F.card ≤ d + Fx.card + Fy.card := by
    have hsub : F ⊆ E0 ∪ Fx ∪ Fy := by
      intro e he
      rw [mem_union, mem_union, hE0, hFx, hFy, mem_filter, mem_filter, mem_filter]
      by_cases hx : x ∈ e <;> by_cases hy : y ∈ e
      · left; left; refine ⟨he, ?_⟩
        intro t ht; rw [mem_insert, mem_singleton] at ht
        rcases ht with h | h
        · rw [h]; exact hx
        · rw [h]; exact hy
      · left; right; exact ⟨he, hx, hy⟩
      · right; exact ⟨he, hy, hx⟩
      · exact absurd (hmeet e he) (by tauto)
    calc F.card ≤ (E0 ∪ Fx ∪ Fy).card := card_le_card hsub
      _ ≤ (E0 ∪ Fx).card + Fy.card := card_union_le _ _
      _ ≤ d + Fx.card + Fy.card := by have := card_union_le E0 Fx; omega
  -- the four kinds of shadow pairs
  set A := E0.image (fun f => f.erase y) with hA
  set B := E0.image (fun f => f.erase x) with hB
  set C := Fx.image (fun f => f.erase x) with hC
  set D := Fy.image (fun f => f.erase y) with hD
  have hxE0 : ∀ f ∈ E0, x ∈ f := fun f hf => (mem_filter.mp hf).2 (mem_insert_self x {y})
  have hyE0 : ∀ f ∈ E0, y ∈ f := fun f hf => (mem_filter.mp hf).2 (by simp)
  have hAc : A.card = d :=
    card_image_of_injOn ((erase_injOn' y).mono (fun f hf => hyE0 f hf))
  have hBc : B.card = d :=
    card_image_of_injOn ((erase_injOn' x).mono (fun f hf => hxE0 f hf))
  have hCc : C.card = Fx.card :=
    card_image_of_injOn ((erase_injOn' x).mono (fun f hf => (mem_filter.mp hf).2.1))
  have hDc : D.card = Fy.card :=
    card_image_of_injOn ((erase_injOn' y).mono (fun f hf => (mem_filter.mp hf).2.1))
  -- membership facts for `C` and `D`
  have hCmem : ∀ q ∈ C, insert x q ∈ F ∧ ¬ x ∈ q ∧ ¬ y ∈ q ∧ q.card = 2 := by
    intro q hq
    obtain ⟨f, hf, hfq⟩ := mem_image.mp hq
    obtain ⟨hfF, hxf, hyf⟩ := mem_filter.mp hf
    rw [← hfq, insert_erase hxf, card_erase_of_mem hxf, h3 f hfF]
    exact ⟨hfF, notMem_erase x f, fun h => hyf (mem_erase.mp h).2, rfl⟩
  have hDmem : ∀ q ∈ D, insert y q ∈ F ∧ ¬ y ∈ q ∧ ¬ x ∈ q ∧ q.card = 2 := by
    intro q hq
    obtain ⟨f, hf, hfq⟩ := mem_image.mp hq
    obtain ⟨hfF, hyf, hxf⟩ := mem_filter.mp hf
    rw [← hfq, insert_erase hyf, card_erase_of_mem hyf, h3 f hfF]
    exact ⟨hfF, notMem_erase y f, fun h => hxf (mem_erase.mp h).2, rfl⟩
  -- (iii) `|C ∩ D| ≤ d + 1`
  have hH : (C ∩ D).card ≤ d + 1 := by
    apply inter_bound (C ∩ D) d
    · intro q hq; exact (hCmem q (mem_inter.mp hq).1).2.2.2
    · intro q1 hq1 q2 hq2
      obtain ⟨hF1, hx1, hy1, -⟩ := hCmem q1 (mem_inter.mp hq1).1
      obtain ⟨hF2, hy2, hx2, -⟩ := hDmem q2 (mem_inter.mp hq2).2
      have hne : insert x q1 ≠ insert y q2 := by
        intro h
        have : x ∈ insert y q2 := h ▸ mem_insert_self x q1
        rw [mem_insert] at this
        rcases this with h' | h'
        · exact hxy h'
        · exact hx2 h'
      obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.mp (hI _ hF1 _ hF2 hne)
      rw [mem_insert] at hz1 hz2
      rw [not_disjoint_iff]
      refine ⟨z, ?_, ?_⟩
      · rcases hz1 with h | h
        · exfalso; rw [h] at hz2
          rcases hz2 with h' | h'
          · exact hxy h'
          · exact hx2 h'
        · exact h
      · rcases hz2 with h | h
        · exfalso; rw [h] at hz1
          rcases hz1 with h' | h'
          · exact hxy h'.symm
          · exact hy1 h'
        · exact h
    · intro w
      rcases ((C ∩ D).filter (w ∈ ·)).eq_empty_or_nonempty with he | ⟨q, hq⟩
      · rw [he, card_empty]; exact Nat.zero_le _
      obtain ⟨hqCD, hwq⟩ := mem_filter.mp hq
      obtain ⟨hFq, hxq, -, -⟩ := hCmem q (mem_inter.mp hqCD).1
      have hwx : w ≠ x := fun h => hxq (h ▸ hwq)
      have hxw : ({x, w} : Finset α) ∈ shadow2 F := by
        rw [mem_shadow2]
        refine ⟨card_pair_eq_two_iff.mpr hwx.symm, insert x q, hFq, ?_⟩
        intro t ht; rw [mem_insert, mem_singleton] at ht
        rcases ht with h | h
        · rw [h]; exact mem_insert_self x q
        · rw [h]; exact mem_insert_of_mem hwq
      have hbound := hmax _ hxw
      have himg : ((C ∩ D).filter (w ∈ ·)).image (insert x) ⊆
          F.filter (({x, w} : Finset α) ⊆ ·) := by
        intro f hf
        obtain ⟨r, hr, hrf⟩ := mem_image.mp hf
        obtain ⟨hrCD, hwr⟩ := mem_filter.mp hr
        rw [← hrf, mem_filter]
        refine ⟨(hCmem r (mem_inter.mp hrCD).1).1, ?_⟩
        intro t ht; rw [mem_insert, mem_singleton] at ht
        rcases ht with h | h
        · rw [h]; exact mem_insert_self x r
        · rw [h]; exact mem_insert_of_mem hwr
      have hinj : Set.InjOn (insert x)
          (((C ∩ D).filter (w ∈ ·) : Finset (Finset α)) : Set (Finset α)) := by
        intro r1 hr1 r2 hr2 h
        have h1 := (hCmem r1 (mem_inter.mp (mem_filter.mp hr1).1).1).2.1
        have h2 := (hCmem r2 (mem_inter.mp (mem_filter.mp hr2).1).1).2.1
        rw [← erase_insert h1, ← erase_insert h2, h]
      have := card_le_card himg
      rw [card_image_of_injOn hinj] at this
      exact this.trans hbound
  -- (iv) the shadow has at least `1 + 2d + |C ∪ D|` pairs
  have hsplitx := card_filter_add_card_filter_not (s := shadow2 F) (fun p => x ∈ p)
  have hsplit1 := card_filter_add_card_filter_not (s := (shadow2 F).filter (fun p => x ∈ p))
    (fun p => y ∈ p)
  have hsplit2 := card_filter_add_card_filter_not
    (s := (shadow2 F).filter (fun p => ¬ x ∈ p)) (fun p => y ∈ p)
  have h1 : 1 ≤ (((shadow2 F).filter (fun p => x ∈ p)).filter (fun p => y ∈ p)).card := by
    apply card_pos.mpr
    refine ⟨{x, y}, ?_⟩
    rw [mem_filter, mem_filter]
    exact ⟨⟨hp0S, mem_insert_self x {y}⟩, by simp⟩
  have hAsub : A ⊆ ((shadow2 F).filter (fun p => x ∈ p)).filter (fun p => ¬ y ∈ p) := by
    intro q hq
    obtain ⟨f, hf, hfq⟩ := mem_image.mp hq
    have hfF := (mem_filter.mp hf).1
    rw [← hfq, mem_filter, mem_filter, mem_shadow2, card_erase_of_mem (hyE0 f hf), h3 f hfF]
    exact ⟨⟨⟨rfl, f, hfF, erase_subset y f⟩, mem_erase.mpr ⟨hxy, hxE0 f hf⟩⟩, notMem_erase y f⟩
  have hBsub : B ⊆ ((shadow2 F).filter (fun p => ¬ x ∈ p)).filter (fun p => y ∈ p) := by
    intro q hq
    obtain ⟨f, hf, hfq⟩ := mem_image.mp hq
    have hfF := (mem_filter.mp hf).1
    rw [← hfq, mem_filter, mem_filter, mem_shadow2, card_erase_of_mem (hxE0 f hf), h3 f hfF]
    exact ⟨⟨⟨rfl, f, hfF, erase_subset x f⟩, notMem_erase x f⟩,
      mem_erase.mpr ⟨fun h => hxy h.symm, hyE0 f hf⟩⟩
  have hCDsub : C ∪ D ⊆ ((shadow2 F).filter (fun p => ¬ x ∈ p)).filter (fun p => ¬ y ∈ p) := by
    intro q hq
    rw [mem_filter, mem_filter, mem_shadow2]
    rcases mem_union.mp hq with hqC | hqD
    · obtain ⟨hF, hx, hy, hc⟩ := hCmem q hqC
      exact ⟨⟨⟨hc, insert x q, hF, subset_insert x q⟩, hx⟩, hy⟩
    · obtain ⟨hF, hy, hx, hc⟩ := hDmem q hqD
      exact ⟨⟨⟨hc, insert y q, hF, subset_insert y q⟩, hx⟩, hy⟩
  have hA' := card_le_card hAsub
  have hB' := card_le_card hBsub
  have hCD' := card_le_card hCDsub
  have hunion := card_union_add_card_inter C D
  omega

end Katona3Shadow

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R2.H1 := by
  intro n F h3 _ hI
  convert Katona3Shadow.katona3 F h3 hI using 2
