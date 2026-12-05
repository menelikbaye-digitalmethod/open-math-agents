import OMAStatements.S_oeis_a387171

open OMA.S_oeis_a387171
open scoped BigOperators

namespace OMA_Proof_a387171

/-! ## Section 1: Basic properties of `normRect` and `PlacedRect` -/

private lemma normRect_comm (a b : ℕ) : normRect a b = normRect b a := by
  unfold normRect; simp [min_comm, max_comm]

private lemma normRect_eq_iff (a b c d : ℕ) :
    normRect a b = normRect c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold normRect
  simp only [Prod.mk.injEq]
  constructor
  · intro ⟨h1, h2⟩
    rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
    · rw [min_eq_left hab, min_eq_left hcd] at h1
      rw [max_eq_right hab, max_eq_right hcd] at h2
      exact Or.inl ⟨h1, h2⟩
    · rw [min_eq_left hab, min_eq_right hdc] at h1
      rw [max_eq_right hab, max_eq_left hdc] at h2
      exact Or.inr ⟨h1, h2⟩
    · rw [min_eq_right hba, min_eq_left hcd] at h1
      rw [max_eq_left hba, max_eq_right hcd] at h2
      exact Or.inr ⟨h2, h1⟩
    · rw [min_eq_right hba, min_eq_right hdc] at h1
      rw [max_eq_left hba, max_eq_left hdc] at h2
      exact Or.inl ⟨h2, h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨min_comm _ _, max_comm _ _⟩

private lemma normRect_le (a b : ℕ) : (normRect a b).1 ≤ (normRect a b).2 := by
  unfold normRect; exact le_trans (min_le_left a b) (le_max_left a b)

private lemma normRect_sum (a b : ℕ) : (normRect a b).1 + (normRect a b).2 = a + b := by
  unfold normRect; exact min_add_max a b

private lemma normRect_mem_Icc {n a b : ℕ} (ha1 : 1 ≤ a) (han : a ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    normRect a b ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n := by
  unfold normRect
  simp only [Finset.mem_product, Finset.mem_Icc]
  omega

private def CoversBox (x0 y0 W H : ℕ) {k : ℕ} (p : Fin k → PlacedRect) : Prop :=
  (∀ i, 1 ≤ (p i).w ∧ 1 ≤ (p i).h ∧
    x0 ≤ (p i).x ∧ (p i).x + (p i).w ≤ x0 + W ∧
    y0 ≤ (p i).y ∧ (p i).y + (p i).h ≤ y0 + H) ∧
  ∀ u, x0 ≤ u → u < x0 + W → ∀ v, y0 ≤ v → v < y0 + H →
    ∃! i : Fin k, (p i).x ≤ u ∧ u < (p i).x + (p i).w ∧ (p i).y ≤ v ∧ v < (p i).y + (p i).h

/-! ## Section 2: Guillotine theorem for 2, 3, and 4 rectangles -/

private lemma tiling_2_guillotine {x0 y0 W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H)
    {p : Fin 2 → PlacedRect} (hcov : CoversBox x0 y0 W H p) :
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = W ∧
      Finset.univ.image (fun i => normRect (p i).w (p i).h) = {normRect a H, normRect b H}) ∨
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = H ∧
      Finset.univ.image (fun i => normRect (p i).w (p i).h) = {normRect W a, normRect W b}) := by
  rcases hcov with ⟨hb, hu⟩
  have hdisj : ∀ (i j : Fin 2) u v,
      (p i).x ≤ u → u < (p i).x + (p i).w → (p i).y ≤ v → v < (p i).y + (p i).h →
      (p j).x ≤ u → u < (p j).x + (p j).w → (p j).y ≤ v → v < (p j).y + (p j).h → i = j := by
    intro i j u v hi1 hi2 hi3 hi4 hj1 hj2 hj3 hj4
    have hbi := hb i
    have h1 := hu u (by omega) (by omega) v (by omega) (by omega)
    rcases h1 with ⟨m, _, hm⟩
    exact (hm i ⟨hi1, hi2, hi3, hi4⟩).trans (hm j ⟨hj1, hj2, hj3, hj4⟩).symm
  -- Find which rectangle covers (x0, y0)
  rcases hu x0 (le_refl _) (by omega) y0 (le_refl _) (by omega) with ⟨i0, hi0, _⟩
  let i1 : Fin 2 := ⟨1 - i0.1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
  have hall : ∀ j : Fin 2, j = i0 ∨ j = i1 := fun j => by
    have := j.isLt; have := i0.isLt; by_cases h : j.1 = i0.1
    · left; exact Fin.ext h
    · right; exact Fin.ext (by dsimp [i1]; omega)
  have himg : Finset.univ.image (fun i => normRect (p i).w (p i).h) =
      {normRect (p i0).w (p i0).h, normRect (p i1).w (p i1).h} := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩; rcases hall j with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
    · rintro (rfl | rfl); exact ⟨i0, rfl⟩; exact ⟨i1, rfl⟩
  have h0 := hb i0
  have h1 := hb i1
  have hx0 : (p i0).x = x0 := by omega
  have hy0 : (p i0).y = y0 := by omega
  -- Cannot cover entire box since i1 covers ((p i1).x, (p i1).y)
  have hnotfull : (p i0).w < W ∨ (p i0).h < H := by
    by_contra h
    push_neg at h
    have heq := hdisj i0 i1 (p i1).x (p i1).y (by omega) (by omega) (by omega) (by omega)
      (le_refl _) (by omega) (le_refl _) (by omega)
    exact hne heq
  -- Cannot have both (p i0).w < W and (p i0).h < H
  have hfull_side : (p i0).w = W ∨ (p i0).h = H := by
    by_contra h
    push_neg at h
    have hw : (p i0).w < W := by omega
    have hh : (p i0).h < H := by omega
    -- (x0 + (p i0).w, y0) and (x0, y0 + (p i0).h) must both belong to i1
    rcases hu (x0 + (p i0).w) (by omega) (by omega) y0 (le_refl _) (by omega) with ⟨ja, hja, _⟩
    have hja1 : ja = i1 := by
      rcases hall ja with rfl | rfl
      · omega
      · rfl
    subst hja1
    rcases hu x0 (le_refl _) (by omega) (y0 + (p i0).h) (by omega) (by omega) with ⟨jb, hjb, _⟩
    have hjb1 : jb = i1 := by
      rcases hall jb with rfl | rfl
      · omega
      · rfl
    subst hjb1
    -- Then i1 also covers (x0, y0)!
    have heq := hdisj i0 i1 x0 y0 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    exact hne heq
  rcases hfull_side with hwW | hhH
  · right
    have hhlt : (p i0).h < H := by omega
    -- (x0, y0 + (p i0).h), (x0 + W - 1, y0 + (p i0).h), (x0, y0 + H - 1) all belong to i1
    have hcover1 : ∀ u v, x0 ≤ u → u < x0 + W → y0 + (p i0).h ≤ v → v < y0 + H →
        (p i1).x ≤ u ∧ u < (p i1).x + (p i1).w ∧ (p i1).y ≤ v ∧ v < (p i1).y + (p i1).h := by
      intro u v hu1 hu2 hv1 hv2
      rcases hu u hu1 hu2 v (by omega) hv2 with ⟨j, hj, _⟩
      rcases hall j with rfl | rfl
      · omega
      · exact hj
    have c1 := hcover1 x0 (y0 + (p i0).h) (le_refl _) (by omega) (le_refl _) (by omega)
    have c2 := hcover1 (x0 + W - 1) (y0 + (p i0).h) (by omega) (by omega) (le_refl _) (by omega)
    have c3 := hcover1 x0 (y0 + H - 1) (le_refl _) (by omega) (by omega) (by omega)
    -- Also (p i1).y ≥ y0 + (p i0).h because otherwise i1 overlaps i0 at ((p i1).x, (p i1).y)
    have hy1 : y0 + (p i0).h ≤ (p i1).y := by
      by_contra hlt
      exact hne (hdisj i0 i1 (p i1).x (p i1).y (by omega) (by omega) (by omega) (by omega)
        (le_refl _) (by omega) (le_refl _) (by omega))
    have hw1 : (p i1).w = W := by omega
    have hh1 : (p i1).h = H - (p i0).h := by omega
    refine ⟨(p i0).h, (p i1).h, h0.2.1, h1.2.1, by omega, ?_⟩
    rw [himg, hwW, hw1]
  · left
    have hwlt : (p i0).w < W := by omega
    have hcover1 : ∀ u v, x0 + (p i0).w ≤ u → u < x0 + W → y0 ≤ v → v < y0 + H →
        (p i1).x ≤ u ∧ u < (p i1).x + (p i1).w ∧ (p i1).y ≤ v ∧ v < (p i1).y + (p i1).h := by
      intro u v hu1 hu2 hv1 hv2
      rcases hu u (by omega) hu2 v hv1 hv2 with ⟨j, hj, _⟩
      rcases hall j with rfl | rfl
      · omega
      · exact hj
    have c1 := hcover1 (x0 + (p i0).w) y0 (le_refl _) (by omega) (le_refl _) (by omega)
    have c2 := hcover1 (x0 + W - 1) y0 (by omega) (by omega) (le_refl _) (by omega)
    have c3 := hcover1 (x0 + (p i0).w) (y0 + H - 1) (le_refl _) (by omega) (by omega) (by omega)
    have hx1 : x0 + (p i0).w ≤ (p i1).x := by
      by_contra hlt
      exact hne (hdisj i0 i1 (p i1).x (p i1).y (by omega) (by omega) (by omega) (by omega)
        (le_refl _) (by omega) (le_refl _) (by omega))
    have hh1 : (p i1).h = H := by omega
    have hw1 : (p i1).w = W - (p i0).w := by omega
    refine ⟨(p i0).w, (p i1).w, h0.1, h1.1, by omega, ?_⟩
    rw [himg, hhH, hh1]

private lemma tiling_3_guillotine {x0 y0 W H : ℕ} (hW : 1 ≤ W) (hH : 1 ≤ H)
    {p : Fin 3 → PlacedRect} (hcov : CoversBox x0 y0 W H p) :
    (∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = W ∧
      Finset.univ.image (fun i => normRect (p i).w (p i).h) =
        {normRect a H, normRect b H, normRect c H}) ∨
    (∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = H ∧
      Finset.univ.image (fun i => normRect (p i).w (p i).h) =
        {normRect W a, normRect W b, normRect W c}) ∨
    (∃ a b c : ℕ, 1 ≤ a ∧ a < W ∧ 1 ≤ b ∧ 1 ≤ c ∧ b + c = H ∧
      Finset.univ.image (fun i => normRect (p i).w (p i).h) =
        {normRect a H, normRect (W - a) b, normRect (W - a) c}) ∨
    (∃ a b c : ℕ, 1 ≤ a ∧ a < H ∧ 1 ≤ b ∧ 1 ≤ c ∧ b + c = W ∧
      Finset.univ.image (fun i => normRect (p i).w (p i).h) =
        {normRect W a, normRect b (H - a), normRect c (H - a)}) := by
  rcases hcov with ⟨hb, hu⟩
  have hdisj : ∀ (i j : Fin 3) u v,
      (p i).x ≤ u → u < (p i).x + (p i).w → (p i).y ≤ v → v < (p i).y + (p i).h →
      (p j).x ≤ u → u < (p j).x + (p j).w → (p j).y ≤ v → v < (p j).y + (p j).h → i = j := by
    intro i j u v hi1 hi2 hi3 hi4 hj1 hj2 hj3 hj4
    have hbi := hb i
    rcases hu u (by omega) (by omega) v (by omega) (by omega) with ⟨m, _, hm⟩
    exact (hm i ⟨hi1, hi2, hi3, hi4⟩).trans (hm j ⟨hj1, hj2, hj3, hj4⟩).symm
  -- Helper: once one rectangle i0 covers a full vertical strip of width a < W (either left or right),
  -- apply tiling_2_guillotine to the remaining (W - a) × H box!
  have hstripV : ∀ (i0 : Fin 3) (rx : ℕ),
      (p i0).h = H → (p i0).w < W →
      (rx = x0 + (p i0).w ∧ (p i0).x = x0 ∨ rx = x0 ∧ (p i0).x = x0 + (W - (p i0).w)) →
      (∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = W ∧
        Finset.univ.image (fun i => normRect (p i).w (p i).h) =
          {normRect a H, normRect b H, normRect c H}) ∨
      (∃ a b c : ℕ, 1 ≤ a ∧ a < W ∧ 1 ≤ b ∧ 1 ≤ c ∧ b + c = H ∧
        Finset.univ.image (fun i => normRect (p i).w (p i).h) =
          {normRect a H, normRect (W - a) b, normRect (W - a) c}) := by
    intro i0 rx hh0 hw0 hpos
    -- Pick the other two indices j1, j2 : Fin 3
    let rem : Fin 2 → Fin 3 := fun k =>
      if k.1 = 0 then (if i0.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
      else (if i0.1 = 2 then ⟨1, by omega⟩ else ⟨2, by omega⟩)
    have hrem_ne : ∀ k : Fin 2, rem k ≠ i0 := by
      intro ⟨k, hk⟩; fin_cases i0 <;> interval_cases k <;> simp [rem]
    have hrem_inj : Function.Injective rem := by
      intro ⟨a, ha⟩ ⟨b, hb⟩ h; fin_cases i0 <;> interval_cases a <;> interval_cases b <;> simp [rem] at h ⊢
    have hrem_cover : ∀ j : Fin 3, j = i0 ∨ j = rem 0 ∨ j = rem 1 := by
      intro j; fin_cases i0 <;> fin_cases j <;> simp [rem]
    have hcov2 : CoversBox rx y0 (W - (p i0).w) H (fun k => p (rem k)) := by
      constructor
      · intro k
        have hk := hb (rem k)
        have h0 := hb i0
        have hno_ov : (p (rem k)).x + (p (rem k)).w ≤ (p i0).x ∨ (p i0).x + (p i0).w ≤ (p (rem k)).x := by
          by_contra h
          push_neg at h
          let u := max (p (rem k)).x (p i0).x
          have := hdisj (rem k) i0 u (p (rem k)).y (le_max_left _ _) (by omega)
            (le_refl _) (by omega) (le_max_right _ _) (by omega) (by omega) (by omega)
          exact hrem_ne k this
        dsimp only
        rcases hpos with ⟨hrx, hx0⟩ | ⟨hrx, hx0⟩ <;> refine ⟨hk.1, hk.2.1, by omega, by omega, hk.2.2.2.2.1, hk.2.2.2.2.2⟩
      · intro u hu1 hu2 v hv1 hv2
        have h0 := hb i0
        rcases hu u (by omega) (by omega) v hv1 hv2 with ⟨j, hj, hju⟩
        have hjne : j ≠ i0 := by
          rintro rfl
          rcases hpos with ⟨hrx, hx0⟩ | ⟨hrx, hx0⟩ <;> omega
        have hjrem : ∃ k : Fin 2, rem k = j := by
          rcases hrem_cover j with rfl | rfl | rfl
          · exact absurd rfl hjne
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        rcases hjrem with ⟨k, rfl⟩
        refine ⟨k, hj, fun k' hk' => hrem_inj (hju (rem k') hk')⟩
    have himg3 : Finset.univ.image (fun i => normRect (p i).w (p i).h) =
        insert (normRect (p i0).w H) (Finset.univ.image (fun k => normRect (p (rem k)).w (p (rem k)).h)) := by
      ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩
        rcases hrem_cover j with rfl | rfl | rfl
        · left; rw [hh0]
        · right; exact ⟨0, rfl⟩
        · right; exact ⟨1, rfl⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨i0, by rw [hh0]⟩
        · exact ⟨rem k, rfl⟩
    rcases tiling_2_guillotine (by omega : 1 ≤ W - (p i0).w) hH hcov2 with
      ⟨b, c, hb1, hc1, hbc, himg2⟩ | ⟨b, c, hb1, hc1, hbc, himg2⟩
    · left
      refine ⟨(p i0).w, b, c, (hb i0).1, hb1, hc1, by omega, ?_⟩
      rw [himg3, himg2]
    · right
      refine ⟨(p i0).w, b, c, (hb i0).1, hw0, hb1, hc1, hbc, ?_⟩
      rw [himg3, himg2]
  have hstripH : ∀ (i0 : Fin 3) (ry : ℕ),
      (p i0).w = W → (p i0).h < H →
      (ry = y0 + (p i0).h ∧ (p i0).y = y0 ∨ ry = y0 ∧ (p i0).y = y0 + (H - (p i0).h)) →
      (∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ a + b + c = H ∧
        Finset.univ.image (fun i => normRect (p i).w (p i).h) =
          {normRect W a, normRect W b, normRect W c}) ∨
      (∃ a b c : ℕ, 1 ≤ a ∧ a < H ∧ 1 ≤ b ∧ 1 ≤ c ∧ b + c = W ∧
        Finset.univ.image (fun i => normRect (p i).w (p i).h) =
          {normRect W a, normRect b (H - a), normRect c (H - a)}) := by
    intro i0 ry hw0 hh0 hpos
    let rem : Fin 2 → Fin 3 := fun k =>
      if k.1 = 0 then (if i0.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
      else (if i0.1 = 2 then ⟨1, by omega⟩ else ⟨2, by omega⟩)
    have hrem_ne : ∀ k : Fin 2, rem k ≠ i0 := by
      intro ⟨k, hk⟩; fin_cases i0 <;> interval_cases k <;> simp [rem]
    have hrem_inj : Function.Injective rem := by
      intro ⟨a, ha⟩ ⟨b, hb⟩ h; fin_cases i0 <;> interval_cases a <;> interval_cases b <;> simp [rem] at h ⊢
    have hrem_cover : ∀ j : Fin 3, j = i0 ∨ j = rem 0 ∨ j = rem 1 := by
      intro j; fin_cases i0 <;> fin_cases j <;> simp [rem]
    have hcov2 : CoversBox x0 ry W (H - (p i0).h) (fun k => p (rem k)) := by
      constructor
      · intro k
        have hk := hb (rem k)
        have h0 := hb i0
        have hno_ov : (p (rem k)).y + (p (rem k)).h ≤ (p i0).y ∨ (p i0).y + (p i0).h ≤ (p (rem k)).y := by
          by_contra h
          push_neg at h
          let v := max (p (rem k)).y (p i0).y
          have := hdisj (rem k) i0 (p (rem k)).x v (le_refl _) (by omega)
            (le_max_left _ _) (by omega) (by omega) (by omega) (le_max_right _ _) (by omega)
          exact hrem_ne k this
        dsimp only
        rcases hpos with ⟨hry, hy0⟩ | ⟨hry, hy0⟩ <;> refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, by omega, by omega⟩
      · intro u hu1 hu2 v hv1 hv2
        have h0 := hb i0
        rcases hu u hu1 hu2 v (by omega) (by omega) with ⟨j, hj, hju⟩
        have hjne : j ≠ i0 := by
          rintro rfl
          rcases hpos with ⟨hry, hy0⟩ | ⟨hry, hy0⟩ <;> omega
        have hjrem : ∃ k : Fin 2, rem k = j := by
          rcases hrem_cover j with rfl | rfl | rfl
          · exact absurd rfl hjne
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        rcases hjrem with ⟨k, rfl⟩
        refine ⟨k, hj, fun k' hk' => hrem_inj (hju (rem k') hk')⟩
    have himg3 : Finset.univ.image (fun i => normRect (p i).w (p i).h) =
        insert (normRect W (p i0).h) (Finset.univ.image (fun k => normRect (p (rem k)).w (p (rem k)).h)) := by
      ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩
        rcases hrem_cover j with rfl | rfl | rfl
        · left; rw [hw0]
        · right; exact ⟨0, rfl⟩
        · right; exact ⟨1, rfl⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨i0, by rw [hw0]⟩
        · exact ⟨rem k, rfl⟩
    rcases tiling_2_guillotine hW (by omega : 1 ≤ H - (p i0).h) hcov2 with
      ⟨b, c, hb1, hc1, hbc, himg2⟩ | ⟨b, c, hb1, hc1, hbc, himg2⟩
    · right
      refine ⟨(p i0).h, b, c, (hb i0).2.1, hh0, hb1, hc1, hbc, ?_⟩
      rw [himg3, himg2]
    · left
      refine ⟨(p i0).h, b, c, (hb i0).2.1, hb1, hc1, by omega, ?_⟩
      rw [himg3, himg2]
  -- Pigeonhole on the 4 corners of [x0, x0+W) × [y0, y0+H) covered by 3 rectangles!
  rcases hu x0 (le_refl _) (by omega) y0 (le_refl _) (by omega) with ⟨iBL, hBL, _⟩
  rcases hu (x0 + W - 1) (by omega) (by omega) y0 (le_refl _) (by omega) with ⟨iBR, hBR, _⟩
  rcases hu x0 (le_refl _) (by omega) (y0 + H - 1) (by omega) (by omega) with ⟨iTL, hTL, _⟩
  rcases hu (x0 + W - 1) (by omega) (by omega) (y0 + H - 1) (by omega) (by omega) with ⟨iTR, hTR, _⟩
  -- No rectangle can cover opposite corners (else covers all of box, colliding with another rectangle)
  have hnot_opp1 : iBL ≠ iTR := by
    intro h; subst h
    have h0 := hb iBL
    let j : Fin 3 := ⟨(iBL.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
    have hne : iBL ≠ j := by intro he; have := congrArg Fin.val he; dsimp [j] at this; omega
    have hj := hb j
    exact hne (hdisj iBL j (p j).x (p j).y (by omega) (by omega) (by omega) (by omega)
      (le_refl _) (by omega) (le_refl _) (by omega))
  have hnot_opp2 : iBR ≠ iTL := by
    intro h; subst h
    have h0 := hb iBR
    let j : Fin 3 := ⟨(iBR.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩
    have hne : iBR ≠ j := by intro he; have := congrArg Fin.val he; dsimp [j] at this; omega
    have hj := hb j
    exact hne (hdisj iBR j (p j).x (p j).y (by omega) (by omega) (by omega) (by omega)
      (le_refl _) (by omega) (le_refl _) (by omega))
  have hadj : iBL = iBR ∨ iTL = iTR ∨ iBL = iTL ∨ iBR = iTR := by
    have h1 := iBL.isLt; have h2 := iBR.isLt; have h3 := iTL.isLt; have h4 := iTR.isLt
    by_contra hc; push_neg at hc
    have : iBL.1 ≠ iBR.1 ∧ iTL.1 ≠ iTR.1 ∧ iBL.1 ≠ iTL.1 ∧ iBR.1 ≠ iTR.1 ∧
        iBL.1 ≠ iTR.1 ∧ iBR.1 ≠ iTL.1 :=
      ⟨fun h => hc.1 (Fin.ext h), fun h => hc.2.1 (Fin.ext h),
       fun h => hc.2.2.1 (Fin.ext h), fun h => hc.2.2.2 (Fin.ext h),
       fun h => hnot_opp1 (Fin.ext h), fun h => hnot_opp2 (Fin.ext h)⟩
    omega
  rcases hadj with h | h | h | h
  · -- Bottom strip
    rw [← h] at hBR
    have h0 := hb iBL
    have hw : (p iBL).w = W := by omega
    have hh : (p iBL).h < H := by
      by_contra hge
      exact hnot_opp1 (hdisj iBL iTR (x0 + W - 1) (y0 + H - 1) (by omega) (by omega) (by omega) (by omega)
        hTR.1 hTR.2.1 hTR.2.2.1 hTR.2.2.2)
    rcases hstripH iBL (y0 + (p iBL).h) hw hh (Or.inl ⟨rfl, by omega⟩) with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr h2))
  · -- Top strip
    rw [← h] at hTR
    have h0 := hb iTL
    have hw : (p iTL).w = W := by omega
    have hh : (p iTL).h < H := by
      by_contra hge
      exact hnot_opp2 (hdisj iBR iTL (x0 + W - 1) y0 hBR.1 hBR.2.1 hBR.2.2.1 hBR.2.2.2
        (by omega) (by omega) (by omega) (by omega))
    rcases hstripH iTL y0 hw hh (Or.inr ⟨rfl, by omega⟩) with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inr h2))
  · -- Left strip
    rw [← h] at hTL
    have h0 := hb iBL
    have hh : (p iBL).h = H := by omega
    have hw : (p iBL).w < W := by
      by_contra hge
      exact hnot_opp1 (hdisj iBL iTR (x0 + W - 1) (y0 + H - 1) (by omega) (by omega) (by omega) (by omega)
        hTR.1 hTR.2.1 hTR.2.2.1 hTR.2.2.2)
    rcases hstripV iBL (x0 + (p iBL).w) hh hw (Or.inl ⟨rfl, by omega⟩) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))
  · -- Right strip
    rw [← h] at hTR
    have h0 := hb iBR
    have hh : (p iBR).h = H := by omega
    have hw : (p iBR).w < W := by
      by_contra hge
      exact hnot_opp2 (hdisj iBR iTL x0 (y0 + H - 1) (by omega) (by omega) (by omega) (by omega)
        hTL.1 hTL.2.1 hTL.2.2.1 hTL.2.2.2)
    rcases hstripV iBR x0 hh hw (Or.inr ⟨rfl, by omega⟩) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h2))

/-! ## Section 3: The 5 guillotine topologies and equivalence with `CanFillSquare` -/

private noncomputable def validSets (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  letI := Classical.decPred (CanFillSquare n)
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).powersetCard 4).filter
    (fun S => (∀ r ∈ S, r.1 ≤ r.2) ∧ CanFillSquare n S)

private def isT1 (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ a b c d : ℕ, 1 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ a + b + c + d = n ∧
    S = {normRect a n, normRect b n, normRect c n, normRect d n}

private def isT2 (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ a b c d : ℕ, 1 ≤ a ∧ a < n ∧ 1 ≤ b ∧ b < c ∧ c < d ∧ b + c + d = n ∧
    S = {normRect a n, normRect (n - a) b, normRect (n - a) c, normRect (n - a) d}

private def isT3 (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ a b d : ℕ, 1 ≤ a ∧ a < b ∧ a + b < n ∧ 1 ≤ d ∧ d < n - d ∧
    S = {normRect a n, normRect b n, normRect (n - a - b) d, normRect (n - a - b) (n - d)}

private def isT4 (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ a b c : ℕ, 1 ≤ a ∧ a < n ∧ 1 ≤ b ∧ b < n ∧ 1 ≤ c ∧ c < n - a - c ∧
    ¬ (a = b ∧ (c = a ∨ n - a - c = a)) ∧
    S = {normRect a n, normRect (n - a) b, normRect c (n - b), normRect (n - a - c) (n - b)}

private def isT5 (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ n - a ∧ 1 ≤ b ∧ b < n - b ∧ 1 ≤ c ∧ c < n - c ∧
    (a = n - a → b < c) ∧ (b = c → a < b) ∧
    S = {normRect a b, normRect a (n - b), normRect (n - a) c, normRect (n - a) (n - c)}

private lemma canFillSquare_of_guillotine {n : ℕ} {S : Finset (ℕ × ℕ)}
    (h : isT1 n S ∨ isT2 n S ∨ isT3 n S ∨ isT4 n S ∨ isT5 n S) :
    S ∈ validSets n := by
  have hmem_base : ∀ (r0 r1 r2 r3 : ℕ × ℕ),
      r0 ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n → r1 ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n →
      r2 ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n → r3 ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n →
      r0.1 ≤ r0.2 → r1.1 ≤ r1.2 → r2.1 ≤ r2.2 → r3.1 ≤ r3.2 →
      ({r0, r1, r2, r3} : Finset (ℕ × ℕ)).card = 4 →
      CanFillSquare n {r0, r1, r2, r3} →
      {r0, r1, r2, r3} ∈ validSets n := by
    intro r0 r1 r2 r3 m0 m1 m2 m3 l0 l1 l2 l3 hcard hfill
    unfold validSets
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, hcard⟩, ?_, hfill⟩
    · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    · intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ∀ (r0 r1 r2 r3 : ℕ × ℕ),
      r0 ≠ r1 → r0 ≠ r2 → r0 ≠ r3 → r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
      ({r0, r1, r2, r3} : Finset (ℕ × ℕ)).card = 4 := by
    intro r0 r1 r2 r3 h01 h02 h03 h12 h13 h23
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [h01, h02, h03, h12, h13, h23]
  have himg4 : ∀ (p : Fin 4 → PlacedRect),
      Finset.univ.image (fun i => normRect (p i).w (p i).h) =
        {normRect (p 0).w (p 0).h, normRect (p 1).w (p 1).h,
         normRect (p 2).w (p 2).h, normRect (p 3).w (p 3).h} := by
    intro p; ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩
  rcases h with h1 | h2 | h3 | h4 | h5
  · rcases h1 with ⟨a, b, c, d, ha, hab, hbc, hcd, hsum, rfl⟩
    apply hmem_base _ _ _ _ (normRect_mem_Icc ha (by omega) (by omega) (le_refl _))
      (normRect_mem_Icc (by omega) (by omega) (by omega) (le_refl _))
      (normRect_mem_Icc (by omega) (by omega) (by omega) (le_refl _))
      (normRect_mem_Icc (by omega) (by omega) (by omega) (le_refl _))
      (normRect_le _ _) (normRect_le _ _) (normRect_le _ _) (normRect_le _ _)
    · apply hcard4 <;> (intro he; rw [normRect_eq_iff] at he; omega)
    · let p : Fin 4 → PlacedRect := fun i => match i with
        | 0 => ⟨0, 0, a, n⟩
        | 1 => ⟨a, 0, b, n⟩
        | 2 => ⟨a + b, 0, c, n⟩
        | 3 => ⟨a + b + c, 0, d, n⟩
      refine ⟨p, ?_, himg4 p, ?_⟩
      · intro i; fin_cases i <;> dsimp [p] <;> omega
      · intro u hu v hv
        by_cases h1 : u < a
        · exact ⟨0, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
        · by_cases h2 : u < a + b
          · exact ⟨1, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
          · by_cases h3 : u < a + b + c
            · exact ⟨2, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
            · exact ⟨3, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
  · rcases h2 with ⟨a, b, c, d, ha, han, hb, hbc, hcd, hsum, rfl⟩
    apply hmem_base _ _ _ _ (normRect_mem_Icc ha (by omega) (by omega) (le_refl _))
      (normRect_mem_Icc (by omega) (by omega) hb (by omega))
      (normRect_mem_Icc (by omega) (by omega) (by omega) (by omega))
      (normRect_mem_Icc (by omega) (by omega) (by omega) (by omega))
      (normRect_le _ _) (normRect_le _ _) (normRect_le _ _) (normRect_le _ _)
    · apply hcard4 <;> (intro he; rw [normRect_eq_iff] at he; omega)
    · let p : Fin 4 → PlacedRect := fun i => match i with
        | 0 => ⟨0, 0, a, n⟩
        | 1 => ⟨a, 0, n - a, b⟩
        | 2 => ⟨a, b, n - a, c⟩
        | 3 => ⟨a, b + c, n - a, d⟩
      refine ⟨p, ?_, himg4 p, ?_⟩
      · intro i; fin_cases i <;> dsimp [p] <;> omega
      · intro u hu v hv
        by_cases h1 : u < a
        · exact ⟨0, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
        · by_cases h2 : v < b
          · exact ⟨1, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
          · by_cases h3 : v < b + c
            · exact ⟨2, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
            · exact ⟨3, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
  · rcases h3 with ⟨a, b, d, ha, hab, habn, hd, hdn, rfl⟩
    apply hmem_base _ _ _ _ (normRect_mem_Icc ha (by omega) (by omega) (le_refl _))
      (normRect_mem_Icc (by omega) (by omega) (by omega) (le_refl _))
      (normRect_mem_Icc (by omega) (by omega) hd (by omega))
      (normRect_mem_Icc (by omega) (by omega) (by omega) (by omega))
      (normRect_le _ _) (normRect_le _ _) (normRect_le _ _) (normRect_le _ _)
    · apply hcard4 <;> (intro he; rw [normRect_eq_iff] at he; omega)
    · let p : Fin 4 → PlacedRect := fun i => match i with
        | 0 => ⟨0, 0, a, n⟩
        | 1 => ⟨a, 0, b, n⟩
        | 2 => ⟨a + b, 0, n - a - b, d⟩
        | 3 => ⟨a + b, d, n - a - b, n - d⟩
      refine ⟨p, ?_, himg4 p, ?_⟩
      · intro i; fin_cases i <;> dsimp [p] <;> omega
      · intro u hu v hv
        by_cases h1 : u < a
        · exact ⟨0, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
        · by_cases h2 : u < a + b
          · exact ⟨1, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
          · by_cases h3 : v < d
            · exact ⟨2, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
            · exact ⟨3, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
  · rcases h4 with ⟨a, b, c, ha, han, hb, hbn, hc, hcd, hbad, rfl⟩
    apply hmem_base _ _ _ _ (normRect_mem_Icc ha (by omega) (by omega) (le_refl _))
      (normRect_mem_Icc (by omega) (by omega) hb (by omega))
      (normRect_mem_Icc hc (by omega) (by omega) (by omega))
      (normRect_mem_Icc (by omega) (by omega) (by omega) (by omega))
      (normRect_le _ _) (normRect_le _ _) (normRect_le _ _) (normRect_le _ _)
    · apply hcard4 <;> (intro he; rw [normRect_eq_iff] at he; omega)
    · let p : Fin 4 → PlacedRect := fun i => match i with
        | 0 => ⟨0, 0, a, n⟩
        | 1 => ⟨a, 0, n - a, b⟩
        | 2 => ⟨a, b, c, n - b⟩
        | 3 => ⟨a + c, b, n - a - c, n - b⟩
      refine ⟨p, ?_, himg4 p, ?_⟩
      · intro i; fin_cases i <;> dsimp [p] <;> omega
      · intro u hu v hv
        by_cases h1 : u < a
        · exact ⟨0, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
        · by_cases h2 : v < b
          · exact ⟨1, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
          · by_cases h3 : u < a + c
            · exact ⟨2, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
            · exact ⟨3, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
  · rcases h5 with ⟨a, b, c, ha, han, hb, hbn, hc, hcn, hsym1, hsym2, rfl⟩
    apply hmem_base _ _ _ _ (normRect_mem_Icc ha (by omega) hb (by omega))
      (normRect_mem_Icc ha (by omega) (by omega) (by omega))
      (normRect_mem_Icc (by omega) (by omega) hc (by omega))
      (normRect_mem_Icc (by omega) (by omega) (by omega) (by omega))
      (normRect_le _ _) (normRect_le _ _) (normRect_le _ _) (normRect_le _ _)
    · apply hcard4 <;> (intro he; rw [normRect_eq_iff] at he; omega)
    · let p : Fin 4 → PlacedRect := fun i => match i with
        | 0 => ⟨0, 0, a, b⟩
        | 1 => ⟨0, b, a, n - b⟩
        | 2 => ⟨a, 0, n - a, c⟩
        | 3 => ⟨a, c, n - a, n - c⟩
      refine ⟨p, ?_, himg4 p, ?_⟩
      · intro i; fin_cases i <;> dsimp [p] <;> omega
      · intro u hu v hv
        by_cases h1 : u < a
        · by_cases h2 : v < b
          · exact ⟨0, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
          · exact ⟨1, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
        · by_cases h2 : v < c
          · exact ⟨2, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩
          · exact ⟨3, by dsimp [p]; omega, fun j hj => by fin_cases j <;> dsimp [p] at hj <;> first | rfl | omega⟩

private lemma card_four_le3 {α : Type*} [DecidableEq α] (r0 r1 r2 r3 : α)
    (hor : r0 = r1 ∨ r0 = r2 ∨ r0 = r3 ∨ r1 = r2 ∨ r1 = r3 ∨ r2 = r3) :
    ({r0, r1, r2, r3} : Finset α).card ≤ 3 := by
  have hle3 : ∀ (a b c : α), ({a, b, c} : Finset α).card ≤ 3 := fun a b c =>
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
  rcases hor with rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_trans (Finset.card_le_card (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)) (hle3 r0 r2 r3)
  · exact le_trans (Finset.card_le_card (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)) (hle3 r0 r1 r3)
  · exact le_trans (Finset.card_le_card (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)) (hle3 r0 r1 r2)
  · exact le_trans (Finset.card_le_card (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)) (hle3 r0 r1 r3)
  · exact le_trans (Finset.card_le_card (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)) (hle3 r0 r1 r2)
  · exact le_trans (Finset.card_le_card (by intro x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)) (hle3 r0 r1 r2)

private lemma sort3_distinct {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x1 x2 x3 : ℕ, x1 < x2 ∧ x2 < x3 ∧
      ({x1, x2, x3} : Finset ℕ) = {a, b, c} ∧ x1 + x2 + x3 = a + b + c := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;>
  rcases lt_or_gt_of_ne hac with h2 | h2 <;>
  rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, h1, h3, rfl, by omega⟩
  · exact ⟨a, c, b, h2, h3, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, by omega⟩
  · omega
  · exact ⟨c, a, b, h2, h1, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, by omega⟩
  · exact ⟨b, a, c, h1, h2, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, by omega⟩
  · omega
  · exact ⟨b, c, a, h3, h2, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, by omega⟩
  · exact ⟨c, b, a, h3, h1, by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, by omega⟩

private lemma sort4_distinct {a b c d : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ x1 x2 x3 x4 : ℕ, x1 < x2 ∧ x2 < x3 ∧ x3 < x4 ∧
      ({x1, x2, x3, x4} : Finset ℕ) = {a, b, c, d} ∧ x1 + x2 + x3 + x4 = a + b + c + d := by
  rcases sort3_distinct hbc hbd hcd with ⟨y1, y2, y3, h12, h23, hset, hsum⟩
  have ha1 : a ≠ y1 := by
    intro h; subst h; have : a ∈ ({b, c, d} : Finset ℕ) := by rw [← hset]; simp
    simp at this; tauto
  have ha2 : a ≠ y2 := by
    intro h; subst h; have : a ∈ ({b, c, d} : Finset ℕ) := by rw [← hset]; simp
    simp at this; tauto
  have ha3 : a ≠ y3 := by
    intro h; subst h; have : a ∈ ({b, c, d} : Finset ℕ) := by rw [← hset]; simp
    simp at this; tauto
  have hins : ∀ (u1 u2 u3 u4 : ℕ), ({u1, u2, u3, u4} : Finset ℕ) = {a, y1, y2, y3} →
      ({u1, u2, u3, u4} : Finset ℕ) = {a, b, c, d} := by
    intro u1 u2 u3 u4 hu; rw [hu]
    change insert a ({y1, y2, y3} : Finset ℕ) = insert a {b, c, d}
    rw [hset]
  rcases lt_or_gt_of_ne ha1 with h1 | h1
  · exact ⟨a, y1, y2, y3, h1, h12, h23, hins _ _ _ _ rfl, by omega⟩
  · rcases lt_or_gt_of_ne ha2 with h2 | h2
    · exact ⟨y1, a, y2, y3, h1, h2, h23,
        hins _ _ _ _ (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto), by omega⟩
    · rcases lt_or_gt_of_ne ha3 with h3 | h3
      · exact ⟨y1, y2, a, y3, h12, h2, h3,
          hins _ _ _ _ (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto), by omega⟩
      · exact ⟨y1, y2, y3, a, h12, h23, h3,
          hins _ _ _ _ (by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto), by omega⟩

set_option maxHeartbeats 2000000 in
private lemma guillotine_of_mem_validSets {n : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ∈ validSets n) :
    isT1 n S ∨ isT2 n S ∨ isT3 n S ∨ isT4 n S ∨ isT5 n S := by
  unfold validSets at hS
  simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
  rcases hS with ⟨⟨_, hcard⟩, _, p, hb, himg, hu⟩
  have hn : 1 ≤ n := by have := hb 0; omega
  have hdisj : ∀ (i j : Fin 4) u v,
      (p i).x ≤ u → u < (p i).x + (p i).w → (p i).y ≤ v → v < (p i).y + (p i).h →
      (p j).x ≤ u → u < (p j).x + (p j).w → (p j).y ≤ v → v < (p j).y + (p j).h → i = j := by
    intro i j u v hi1 hi2 hi3 hi4 hj1 hj2 hj3 hj4
    have hbi := hb i
    rcases hu u (by omega) v (by omega) with ⟨m, _, hm⟩
    exact (hm i ⟨hi1, hi2, hi3, hi4⟩).trans (hm j ⟨hj1, hj2, hj3, hj4⟩).symm
  have hp_inj : Function.Injective (fun i => normRect (p i).w (p i).h) := by
    have hcard_img : (Finset.univ.image (fun i => normRect (p i).w (p i).h)).card = (Finset.univ : Finset (Fin 4)).card := by
      rw [himg, hcard]; decide
    intro i j hij
    exact Finset.card_image_iff.mp hcard_img (Finset.mem_univ i) (Finset.mem_univ j) hij
  -- Helper: sort 4 distinct positive numbers summing to n -> isT1
  have mkT1 : ∀ a b c d : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → a + b + c + d = n →
      S = {normRect a n, normRect b n, normRect c n, normRect d n} → isT1 n S := by
    intro a b c d ha hb' hc hd hsum heq
    have hc4 : ({normRect a n, normRect b n, normRect c n, normRect d n} : Finset (ℕ × ℕ)).card = 4 := by
      rw [← heq]; exact hcard
    have hab : a ≠ b := fun h => by have := card_four_le3 (normRect a n) (normRect b n) (normRect c n) (normRect d n) (Or.inl (by rw [h])); omega
    have hac : a ≠ c := fun h => by have := card_four_le3 (normRect a n) (normRect b n) (normRect c n) (normRect d n) (Or.inr (Or.inl (by rw [h]))); omega
    have had : a ≠ d := fun h => by have := card_four_le3 (normRect a n) (normRect b n) (normRect c n) (normRect d n) (Or.inr (Or.inr (Or.inl (by rw [h])))); omega
    have hbc : b ≠ c := fun h => by have := card_four_le3 (normRect a n) (normRect b n) (normRect c n) (normRect d n) (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]))))); omega
    have hbd : b ≠ d := fun h => by have := card_four_le3 (normRect a n) (normRect b n) (normRect c n) (normRect d n) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h])))))); omega
    have hcd : c ≠ d := fun h => by have := card_four_le3 (normRect a n) (normRect b n) (normRect c n) (normRect d n) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h])))))); omega
    rcases sort4_distinct hab hac had hbc hbd hcd with ⟨x1, x2, x3, x4, h12, h23, h34, hset, hsumL⟩
    have hposL : 1 ≤ x1 := by
      have : x1 ∈ ({a, b, c, d} : Finset ℕ) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> omega
    refine ⟨x1, x2, x3, x4, hposL, h12, h23, h34, by omega, ?_⟩
    rw [heq]
    have himg_eq : ({x1, x2, x3, x4} : Finset ℕ).image (fun x => normRect x n) =
        ({a, b, c, d} : Finset ℕ).image (fun x => normRect x n) := by rw [hset]
    simpa [Finset.image_insert, Finset.image_singleton] using himg_eq.symm
  -- Helper: sort 3 distinct positive numbers summing to n -> isT2
  have mkT2 : ∀ a b c d : ℕ, 1 ≤ a → a < n → 1 ≤ b → 1 ≤ c → 1 ≤ d → b + c + d = n →
      S = {normRect a n, normRect (n - a) b, normRect (n - a) c, normRect (n - a) d} → isT2 n S := by
    intro a b c d ha han hb' hc hd hsum heq
    have hc4 : ({normRect a n, normRect (n - a) b, normRect (n - a) c, normRect (n - a) d} : Finset (ℕ × ℕ)).card = 4 := by
      rw [← heq]; exact hcard
    have hbc : b ≠ c := fun h => by have := card_four_le3 (normRect a n) (normRect (n - a) b) (normRect (n - a) c) (normRect (n - a) d) (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]))))); omega
    have hbd : b ≠ d := fun h => by have := card_four_le3 (normRect a n) (normRect (n - a) b) (normRect (n - a) c) (normRect (n - a) d) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h])))))); omega
    have hcd : c ≠ d := fun h => by have := card_four_le3 (normRect a n) (normRect (n - a) b) (normRect (n - a) c) (normRect (n - a) d) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h])))))); omega
    rcases sort3_distinct hbc hbd hcd with ⟨x1, x2, x3, h12, h23, hset, hsumL⟩
    have hposL : 1 ≤ x1 := by
      have : x1 ∈ ({b, c, d} : Finset ℕ) := by rw [← hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> omega
    refine ⟨a, x1, x2, x3, ha, han, hposL, h12, h23, by omega, ?_⟩
    rw [heq]
    have himg_eq : ({x1, x2, x3} : Finset ℕ).image (fun x => normRect (n - a) x) =
        ({b, c, d} : Finset ℕ).image (fun x => normRect (n - a) x) := by rw [hset]
    have h3 : ({normRect (n - a) b, normRect (n - a) c, normRect (n - a) d} : Finset (ℕ × ℕ)) =
        {normRect (n - a) x1, normRect (n - a) x2, normRect (n - a) x3} := by
      simpa [Finset.image_insert, Finset.image_singleton] using himg_eq.symm
    change insert (normRect a n) {normRect (n - a) b, normRect (n - a) c, normRect (n - a) d} =
      insert (normRect a n) {normRect (n - a) x1, normRect (n - a) x2, normRect (n - a) x3}
    rw [h3]
  -- Helper: normalize T3
  have mkT3 : ∀ a b c d e : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c = n → 1 ≤ d → 1 ≤ e → d + e = n →
      S = {normRect a n, normRect b n, normRect c d, normRect c e} → isT3 n S := by
    intro a b c d e ha hb' hc hsum1 hd he hsum2 heq
    have hc4 : ({normRect a n, normRect b n, normRect c d, normRect c e} : Finset (ℕ × ℕ)).card = 4 := by
      rw [← heq]; exact hcard
    have hab : a ≠ b := fun h => by
      have := card_four_le3 (normRect a n) (normRect b n) (normRect c d) (normRect c e) (Or.inl (by rw [h])); omega
    have hde : d ≠ e := fun h => by
      have := card_four_le3 (normRect a n) (normRect b n) (normRect c d) (normRect c e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h])))))); omega
    refine ⟨min a b, max a b, min d e, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [heq]
    have hc_eq : n - min a b - max a b = c := by omega
    have hmax_de : n - min d e = max d e := by omega
    rw [hc_eq, hmax_de]
    rcases le_total a b with h1 | h1 <;> rcases le_total d e with h2 | h2
    · rw [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2]
    · rw [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  -- Helper: normalize T4
  have mkT4 : ∀ a b c d : ℕ, 1 ≤ a → a < n → 1 ≤ b → b < n → 1 ≤ c → 1 ≤ d → c + d = n - a →
      S = {normRect a n, normRect (n - a) b, normRect c (n - b), normRect d (n - b)} → isT4 n S := by
    intro a b c d ha han hb' hbn hc hd hsum heq
    have hc4 : ({normRect a n, normRect (n - a) b, normRect c (n - b), normRect d (n - b)} : Finset (ℕ × ℕ)).card = 4 := by
      rw [← heq]; exact hcard
    have hcd : c ≠ d := fun h => by
      have := card_four_le3 (normRect a n) (normRect (n - a) b) (normRect c (n - b)) (normRect d (n - b))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h])))))); omega
    have hnbad : ¬ (a = b ∧ (min c d = a ∨ n - a - min c d = a)) := by
      rintro ⟨rfl, hm | hm⟩
      · have heq' : normRect (n - a) a = normRect (min c d) (n - a) := by
          rw [hm, normRect_comm]
        rcases le_total c d with h1 | h1
        · rw [min_eq_left h1] at heq'
          have := card_four_le3 (normRect a n) (normRect (n - a) a) (normRect c (n - a)) (normRect d (n - a))
            (Or.inr (Or.inr (Or.inr (Or.inl heq')))); omega
        · rw [min_eq_right h1] at heq'
          have := card_four_le3 (normRect a n) (normRect (n - a) a) (normRect c (n - a)) (normRect d (n - a))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq'))))); omega
      · have hmax : max c d = a := by omega
        have heq' : normRect (n - a) a = normRect (max c d) (n - a) := by
          rw [hmax, normRect_comm]
        rcases le_total c d with h1 | h1
        · rw [max_eq_right h1] at heq'
          have := card_four_le3 (normRect a n) (normRect (n - a) a) (normRect c (n - a)) (normRect d (n - a))
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl heq'))))); omega
        · rw [max_eq_left h1] at heq'
          have := card_four_le3 (normRect a n) (normRect (n - a) a) (normRect c (n - a)) (normRect d (n - a))
            (Or.inr (Or.inr (Or.inr (Or.inl heq')))); omega
    refine ⟨a, b, min c d, ha, han, hb', hbn, by omega, by omega, hnbad, ?_⟩
    rw [heq]
    have hmax : n - a - min c d = max c d := by omega
    rw [hmax]
    rcases le_total c d with h1 | h1
    · rw [min_eq_left h1, max_eq_right h1]
    · rw [min_eq_right h1, max_eq_left h1]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  -- Helper: normalize T5
  have mkT5 : ∀ a b c : ℕ, 1 ≤ a → a < n → 1 ≤ b → b < n → 1 ≤ c → c < n →
      S = {normRect a b, normRect a (n - b), normRect (n - a) c, normRect (n - a) (n - c)} →
      isT5 n S := by
    intro a b c ha han hb' hbn hc hcn heq
    have hc4 : ({normRect a b, normRect a (n - b), normRect (n - a) c, normRect (n - a) (n - c)} : Finset (ℕ × ℕ)).card = 4 := by
      rw [← heq]; exact hcard
    have hb_ne : b ≠ n - b := fun h => by
      have := card_four_le3 (normRect a b) (normRect a (n - b)) (normRect (n - a) c) (normRect (n - a) (n - c))
        (Or.inl (by rw [← h]))
      omega
    have hc_ne : c ≠ n - c := fun h => by
      have := card_four_le3 (normRect a b) (normRect a (n - b)) (normRect (n - a) c) (normRect (n - a) (n - c))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [← h]))))))
      omega
    let b0 := min b (n - b)
    let c0 := min c (n - c)
    have hS0 : S = {normRect a b0, normRect a (n - b0), normRect (n - a) c0, normRect (n - a) (n - c0)} := by
      rw [heq]
      have hbmax : n - b0 = max b (n - b) := by omega
      have hcmax : n - c0 = max c (n - c) := by omega
      rw [hbmax, hcmax]
      rcases le_total b (n - b) with h1 | h1 <;> rcases le_total c (n - c) with h2 | h2 <;>
        (simp only [b0, c0, min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2];
         try (ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto))
    let a1 := min a (n - a)
    let b1 := if a ≤ n - a then b0 else c0
    let c1 := if a ≤ n - a then c0 else b0
    have hS1 : S = {normRect a1 b1, normRect a1 (n - b1), normRect (n - a1) c1, normRect (n - a1) (n - c1)} := by
      rw [hS0]
      by_cases hle : a ≤ n - a
      · simp only [a1, b1, c1, min_eq_left hle, hle, ↓reduceIte]
      · simp only [a1, b1, c1, min_eq_right (by omega : n - a ≤ a), hle, ↓reduceIte,
          show n - (n - a) = a by omega]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have ha1_le : a1 ≤ n - a1 := by omega
    have hb1_lt : b1 < n - b1 := by dsimp [b1, b0, c0]; split_ifs <;> omega
    have hc1_lt : c1 < n - c1 := by dsimp [c1, b0, c0]; split_ifs <;> omega
    have ha1_pos : 1 ≤ a1 := by omega
    have hb1_pos : 1 ≤ b1 := by dsimp [b1, b0, c0]; split_ifs <;> omega
    have hc1_pos : 1 ≤ c1 := by dsimp [c1, b0, c0]; split_ifs <;> omega
    by_cases haeq : a1 = n - a1
    · have hbc_ne : b1 ≠ c1 := by
        intro h
        have hS' : S = {normRect a1 b1, normRect a1 (n - b1), normRect a1 b1, normRect a1 (n - b1)} := by
          rw [hS1, ← haeq, ← h]
        have := card_four_le3 (normRect a1 b1) (normRect a1 (n - b1)) (normRect a1 b1) (normRect a1 (n - b1))
          (Or.inr (Or.inl rfl))
        rw [← hS'] at this; omega
      refine ⟨a1, min b1 c1, max b1 c1, ha1_pos, ha1_le, by omega, by omega, by omega, by omega,
        fun _ => by omega, fun h => by omega, ?_⟩
      rw [hS1, ← haeq]
      rcases le_total b1 c1 with h1 | h1
      · rw [min_eq_left h1, max_eq_right h1]
      · rw [min_eq_right h1, max_eq_left h1]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · by_cases hbc : b1 = c1
      · have hab_ne : a1 ≠ b1 := by
          intro h
          have hS' : S = {normRect a1 a1, normRect a1 (n - a1), normRect (n - a1) a1, normRect (n - a1) (n - a1)} := by
            rw [hS1, ← hbc, ← h]
          have := card_four_le3 (normRect a1 a1) (normRect a1 (n - a1)) (normRect (n - a1) a1) (normRect (n - a1) (n - a1))
            (Or.inr (Or.inr (Or.inr (Or.inl (normRect_comm _ _)))))
          rw [← hS'] at this; omega
        by_cases hlt : a1 < b1
        · exact ⟨a1, b1, c1, ha1_pos, ha1_le, hb1_pos, hb1_lt, hc1_pos, hc1_lt,
            fun h => absurd h haeq, fun _ => hlt, hS1⟩
        · refine ⟨b1, a1, a1, hb1_pos, by omega, ha1_pos, by omega, ha1_pos, by omega,
            fun h => by omega, fun _ => by omega, ?_⟩
          rw [hS1, ← hbc]
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          have e1 : normRect a1 b1 = normRect b1 a1 := normRect_comm _ _
          have e2 : normRect a1 (n - b1) = normRect (n - b1) a1 := normRect_comm _ _
          have e3 : normRect (n - a1) b1 = normRect b1 (n - a1) := normRect_comm _ _
          have e4 : normRect (n - a1) (n - b1) = normRect (n - b1) (n - a1) := normRect_comm _ _
          rw [e1, e2, e3, e4]; tauto
      · exact ⟨a1, b1, c1, ha1_pos, ha1_le, hb1_pos, hb1_lt, hc1_pos, hc1_lt,
          fun h => absurd h haeq, fun h => absurd h hbc, hS1⟩
  -- Helper: if one rectangle i0 covers a full vertical strip of width a < n, use tiling_3_guillotine!
  have hfullV : ∀ (i0 : Fin 4) (rx : ℕ),
      (p i0).h = n → (p i0).w < n →
      (rx = (p i0).w ∧ (p i0).x = 0 ∨ rx = 0 ∧ (p i0).x = n - (p i0).w) →
      isT1 n S ∨ isT2 n S ∨ isT3 n S ∨ isT4 n S := by
    intro i0 rx hh0 hw0 hpos
    let rem : Fin 3 → Fin 4 := fun k =>
      if k.1 < i0.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
    have hrem_ne : ∀ k : Fin 3, rem k ≠ i0 := by
      intro ⟨k, hk⟩; fin_cases i0 <;> interval_cases k <;> simp [rem]
    have hrem_inj : Function.Injective rem := by
      intro ⟨a, ha⟩ ⟨b, hb⟩ h; fin_cases i0 <;> interval_cases a <;> interval_cases b <;> simp [rem] at h ⊢
    have hrem_cover : ∀ j : Fin 4, j = i0 ∨ j = rem 0 ∨ j = rem 1 ∨ j = rem 2 := by
      intro j; fin_cases i0 <;> fin_cases j <;> simp [rem]
    have hcov3 : CoversBox rx 0 (n - (p i0).w) n (fun k => p (rem k)) := by
      constructor
      · intro k
        have hk := hb (rem k)
        have h0 := hb i0
        have hno_ov : (p (rem k)).x + (p (rem k)).w ≤ (p i0).x ∨ (p i0).x + (p i0).w ≤ (p (rem k)).x := by
          by_contra h; push_neg at h
          let u := max (p (rem k)).x (p i0).x
          exact hrem_ne k (hdisj (rem k) i0 u (p (rem k)).y (le_max_left _ _) (by omega)
            (le_refl _) (by omega) (le_max_right _ _) (by omega) (by omega) (by omega))
        dsimp only
        rcases hpos with ⟨hrx, hx0⟩ | ⟨hrx, hx0⟩ <;> refine ⟨hk.1, hk.2.1, by omega, by omega, by omega, by omega⟩
      · intro u hu1 hu2 v hv1 hv2
        have h0 := hb i0
        rcases hu u (by omega) v (by omega) with ⟨j, hj, hju⟩
        have hjne : j ≠ i0 := by rintro rfl; rcases hpos with ⟨hrx, hx0⟩ | ⟨hrx, hx0⟩ <;> omega
        have hjrem : ∃ k : Fin 3, rem k = j := by
          rcases hrem_cover j with rfl | rfl | rfl | rfl
          · exact absurd rfl hjne
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        rcases hjrem with ⟨k, rfl⟩
        refine ⟨k, hj, fun k' hk' => hrem_inj (hju (rem k') hk')⟩
    have himg4 : S = insert (normRect (p i0).w n) (Finset.univ.image (fun k => normRect (p (rem k)).w (p (rem k)).h)) := by
      rw [← himg]; ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩
        rcases hrem_cover j with rfl | rfl | rfl | rfl
        · left; rw [hh0]
        · right; exact ⟨0, rfl⟩
        · right; exact ⟨1, rfl⟩
        · right; exact ⟨2, rfl⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨i0, by rw [hh0]⟩
        · exact ⟨rem k, rfl⟩
    rcases tiling_3_guillotine (by omega : 1 ≤ n - (p i0).w) hn hcov3 with
      ⟨b, c, d, hb1, hc1, hd1, hsum, himg3⟩ |
      ⟨b, c, d, hb1, hc1, hd1, hsum, himg3⟩ |
      ⟨b, d, e, hb1, hblt, hd1, he1, hsum, himg3⟩ |
      ⟨b, c, d, hb1, hblt, hc1, hd1, hsum, himg3⟩
    · left; exact mkT1 (p i0).w b c d (hb i0).1 hb1 hc1 hd1 (by omega) (by rw [himg4, himg3])
    · right; left; exact mkT2 (p i0).w b c d (hb i0).1 hw0 hb1 hc1 hd1 hsum (by rw [himg4, himg3])
    · right; right; left
      exact mkT3 (p i0).w b (n - (p i0).w - b) d e (hb i0).1 hb1 (by omega) (by omega) hd1 he1 hsum
        (by rw [himg4, himg3])
    · right; right; right
      exact mkT4 (p i0).w b c d (hb i0).1 hw0 hb1 hblt hc1 hd1 hsum (by rw [himg4, himg3])
  -- Helper: symmetric horizontal strip
  have hfullH : ∀ (i0 : Fin 4) (ry : ℕ),
      (p i0).w = n → (p i0).h < n →
      (ry = (p i0).h ∧ (p i0).y = 0 ∨ ry = 0 ∧ (p i0).y = n - (p i0).h) →
      isT1 n S ∨ isT2 n S ∨ isT3 n S ∨ isT4 n S := by
    intro i0 ry hw0 hh0 hpos
    let rem : Fin 3 → Fin 4 := fun k =>
      if k.1 < i0.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
    have hrem_ne : ∀ k : Fin 3, rem k ≠ i0 := by
      intro ⟨k, hk⟩; fin_cases i0 <;> interval_cases k <;> simp [rem]
    have hrem_inj : Function.Injective rem := by
      intro ⟨a, ha⟩ ⟨b, hb⟩ h; fin_cases i0 <;> interval_cases a <;> interval_cases b <;> simp [rem] at h ⊢
    have hrem_cover : ∀ j : Fin 4, j = i0 ∨ j = rem 0 ∨ j = rem 1 ∨ j = rem 2 := by
      intro j; fin_cases i0 <;> fin_cases j <;> simp [rem]
    have hcov3 : CoversBox 0 ry n (n - (p i0).h) (fun k => p (rem k)) := by
      constructor
      · intro k
        have hk := hb (rem k)
        have h0 := hb i0
        have hno_ov : (p (rem k)).y + (p (rem k)).h ≤ (p i0).y ∨ (p i0).y + (p i0).h ≤ (p (rem k)).y := by
          by_contra h; push_neg at h
          let v := max (p (rem k)).y (p i0).y
          exact hrem_ne k (hdisj (rem k) i0 (p (rem k)).x v (le_refl _) (by omega)
            (le_max_left _ _) (by omega) (by omega) (by omega) (le_max_right _ _) (by omega))
        dsimp only
        rcases hpos with ⟨hry, hy0⟩ | ⟨hry, hy0⟩ <;> refine ⟨hk.1, hk.2.1, by omega, by omega, by omega, by omega⟩
      · intro u hu1 hu2 v hv1 hv2
        have h0 := hb i0
        rcases hu u (by omega) v (by omega) with ⟨j, hj, hju⟩
        have hjne : j ≠ i0 := by rintro rfl; rcases hpos with ⟨hry, hy0⟩ | ⟨hry, hy0⟩ <;> omega
        have hjrem : ∃ k : Fin 3, rem k = j := by
          rcases hrem_cover j with rfl | rfl | rfl | rfl
          · exact absurd rfl hjne
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        rcases hjrem with ⟨k, rfl⟩
        refine ⟨k, hj, fun k' hk' => hrem_inj (hju (rem k') hk')⟩
    have himg4 : S = insert (normRect (p i0).h n) (Finset.univ.image (fun k => normRect (p (rem k)).w (p (rem k)).h)) := by
      rw [← himg]; ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩
        rcases hrem_cover j with rfl | rfl | rfl | rfl
        · left; rw [hw0, normRect_comm]
        · right; exact ⟨0, rfl⟩
        · right; exact ⟨1, rfl⟩
        · right; exact ⟨2, rfl⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · exact ⟨i0, by rw [hw0, normRect_comm]⟩
        · exact ⟨rem k, rfl⟩
    rcases tiling_3_guillotine hn (by omega : 1 ≤ n - (p i0).h) hcov3 with
      ⟨b, c, d, hb1, hc1, hd1, hsum, himg3⟩ |
      ⟨b, c, d, hb1, hc1, hd1, hsum, himg3⟩ |
      ⟨b, c, d, hb1, hblt, hc1, hd1, hsum, himg3⟩ |
      ⟨b, d, e, hb1, hblt, hd1, he1, hsum, himg3⟩
    · right; left
      apply mkT2 (p i0).h b c d (hb i0).2.1 hh0 hb1 hc1 hd1 hsum
      rw [himg4, himg3]
      simp only [normRect_comm]
    · left
      apply mkT1 (p i0).h b c d (hb i0).2.1 hb1 hc1 hd1 (by omega)
      rw [himg4, himg3]
      simp only [normRect_comm]
    · right; right; right
      apply mkT4 (p i0).h b c d (hb i0).2.1 hh0 hb1 hblt hc1 hd1 hsum
      rw [himg4, himg3]
      have e1 : normRect b (n - (p i0).h) = normRect (n - (p i0).h) b := normRect_comm _ _
      have e2 : normRect (n - b) c = normRect c (n - b) := normRect_comm _ _
      have e3 : normRect (n - b) d = normRect d (n - b) := normRect_comm _ _
      rw [e1, e2, e3]
    · right; right; left
      apply mkT3 (p i0).h b (n - (p i0).h - b) d e (hb i0).2.1 hb1 (by omega) (by omega) hd1 he1 hsum
      rw [himg4, himg3]
      have e1 : normRect n b = normRect b n := normRect_comm _ _
      have e2 : normRect d (n - (p i0).h - b) = normRect (n - (p i0).h - b) d := normRect_comm _ _
      have e3 : normRect e (n - (p i0).h - b) = normRect (n - (p i0).h - b) e := normRect_comm _ _
      rw [e1, e2, e3]
  -- Look at the 4 corners of [0, n) × [0, n)!
  rcases hu 0 (by omega) 0 (by omega) with ⟨iBL, hBL, _⟩
  rcases hu (n - 1) (by omega) 0 (by omega) with ⟨iBR, hBR, _⟩
  rcases hu 0 (by omega) (n - 1) (by omega) with ⟨iTL, hTL, _⟩
  rcases hu (n - 1) (by omega) (n - 1) (by omega) with ⟨iTR, hTR, _⟩
  have hnot_opp1 : iBL ≠ iTR := by
    intro h; subst h
    have h0 := hb iBL
    let j : Fin 4 := ⟨(iBL.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
    have hne : iBL ≠ j := by intro he; have := congrArg Fin.val he; dsimp [j] at this; omega
    have hj := hb j
    exact hne (hdisj iBL j (p j).x (p j).y (by omega) (by omega) (by omega) (by omega)
      (le_refl _) (by omega) (le_refl _) (by omega))
  have hnot_opp2 : iBR ≠ iTL := by
    intro h; subst h
    have h0 := hb iBR
    let j : Fin 4 := ⟨(iBR.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩
    have hne : iBR ≠ j := by intro he; have := congrArg Fin.val he; dsimp [j] at this; omega
    have hj := hb j
    exact hne (hdisj iBR j (p j).x (p j).y (by omega) (by omega) (by omega) (by omega)
      (le_refl _) (by omega) (le_refl _) (by omega))
  by_cases h1 : iBL = iBR
  · rw [← h1] at hBR
    have h0 := hb iBL
    have hw : (p iBL).w = n := by omega
    have hh : (p iBL).h < n := by
      by_contra hge
      exact hnot_opp1 (hdisj iBL iTR (n - 1) (n - 1) (by omega) (by omega) (by omega) (by omega)
        hTR.1 hTR.2.1 hTR.2.2.1 hTR.2.2.2)
    rcases hfullH iBL (p iBL).h hw hh (Or.inl ⟨rfl, by omega⟩) with ha | hb | hc | hd
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
  · by_cases h2 : iTL = iTR
    · rw [← h2] at hTR
      have h0 := hb iTL
      have hw : (p iTL).w = n := by omega
      have hh : (p iTL).h < n := by
        by_contra hge
        exact hnot_opp2 (hdisj iBR iTL (n - 1) 0 hBR.1 hBR.2.1 hBR.2.2.1 hBR.2.2.2
          (by omega) (by omega) (by omega) (by omega))
      rcases hfullH iTL 0 hw hh (Or.inr ⟨rfl, by omega⟩) with ha | hb | hc | hd
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
    · by_cases h3 : iBL = iTL
      · rw [← h3] at hTL
        have h0 := hb iBL
        have hh : (p iBL).h = n := by omega
        have hw : (p iBL).w < n := by
          by_contra hge
          exact hnot_opp1 (hdisj iBL iTR (n - 1) (n - 1) (by omega) (by omega) (by omega) (by omega)
            hTR.1 hTR.2.1 hTR.2.2.1 hTR.2.2.2)
        rcases hfullV iBL (p iBL).w hh hw (Or.inl ⟨rfl, by omega⟩) with ha | hb | hc | hd
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb)
        · exact Or.inr (Or.inr (Or.inl hc))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
      · by_cases h4 : iBR = iTR
        · rw [← h4] at hTR
          have h0 := hb iBR
          have hh : (p iBR).h = n := by omega
          have hw : (p iBR).w < n := by
            by_contra hge
            exact hnot_opp2 (hdisj iBR iTL 0 (n - 1) (by omega) (by omega) (by omega) (by omega)
              hTL.1 hTL.2.1 hTL.2.2.1 hTL.2.2.2)
          rcases hfullV iBR 0 hh hw (Or.inr ⟨rfl, by omega⟩) with ha | hb | hc | hd
          · exact Or.inl ha
          · exact Or.inr (Or.inl hb)
          · exact Or.inr (Or.inr (Or.inl hc))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
        · -- Case B: all 4 corner rectangles are distinct!
          right; right; right; right
          have hall4 : ∀ j : Fin 4, j = iBL ∨ j = iBR ∨ j = iTL ∨ j = iTR := by
            intro j
            have hb1 := iBL.isLt; have hb2 := iBR.isLt; have hb3 := iTL.isLt; have hb4 := iTR.isLt; have hj := j.isLt
            have hne1 : iBL.1 ≠ iBR.1 := fun h => h1 (Fin.ext h)
            have hne2 : iTL.1 ≠ iTR.1 := fun h => h2 (Fin.ext h)
            have hne3 : iBL.1 ≠ iTL.1 := fun h => h3 (Fin.ext h)
            have hne4 : iBR.1 ≠ iTR.1 := fun h => h4 (Fin.ext h)
            have hne5 : iBL.1 ≠ iTR.1 := fun h => hnot_opp1 (Fin.ext h)
            have hne6 : iBR.1 ≠ iTL.1 := fun h => hnot_opp2 (Fin.ext h)
            have : j.1 = iBL.1 ∨ j.1 = iBR.1 ∨ j.1 = iTL.1 ∨ j.1 = iTR.1 := by omega
            rcases this with h | h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
            · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
          have bBL := hb iBL; have bBR := hb iBR; have bTL := hb iTL; have bTR := hb iTR
          -- Bottom edge y=0 is covered only by iBL and iBR
          have hTL_y : 0 < (p iTL).y := by
            by_contra hy0
            exact h3 (hdisj iBL iTL 0 0 hBL.1 hBL.2.1 hBL.2.2.1 hBL.2.2.2 (by omega) (by omega) (by omega) (by omega))
          have hTR_y : 0 < (p iTR).y := by
            by_contra hy0
            exact h4 (hdisj iBR iTR (n - 1) 0 hBR.1 hBR.2.1 hBR.2.2.1 hBR.2.2.2 (by omega) (by omega) (by omega) (by omega))
          have hBL_y : (p iBL).y + (p iBL).h < n := by
            by_contra hyn
            exact h3 (hdisj iBL iTL 0 (n - 1) (by omega) (by omega) (by omega) (by omega) hTL.1 hTL.2.1 hTL.2.2.1 hTL.2.2.2)
          have hBR_y : (p iBR).y + (p iBR).h < n := by
            by_contra hyn
            exact h4 (hdisj iBR iTR (n - 1) (n - 1) (by omega) (by omega) (by omega) (by omega) hTR.1 hTR.2.1 hTR.2.2.1 hTR.2.2.2)
          have hBL_x : (p iBL).w < n := by
            by_contra hxn
            exact h1 (hdisj iBL iBR (n - 1) 0 (by omega) (by omega) (by omega) (by omega) hBR.1 hBR.2.1 hBR.2.2.1 hBR.2.2.2)
          have hTL_x : (p iTL).w < n := by
            by_contra hxn
            exact h2 (hdisj iTL iTR (n - 1) (n - 1) (by omega) (by omega) (by omega) (by omega) hTR.1 hTR.2.1 hTR.2.2.1 hTR.2.2.2)
          have hBR_x : 0 < (p iBR).x := by
            by_contra hx0
            exact h1 (hdisj iBL iBR 0 0 hBL.1 hBL.2.1 hBL.2.2.1 hBL.2.2.2 (by omega) (by omega) (by omega) (by omega))
          have hTR_x : 0 < (p iTR).x := by
            by_contra hx0
            exact h2 (hdisj iTL iTR 0 (n - 1) hTL.1 hTL.2.1 hTL.2.2.1 hTL.2.2.2 (by omega) (by omega) (by omega) (by omega))
          -- Cell ((p iBL).w, 0) must be in iBR, and no overlap at ((p iBR).x, 0) -> (p iBL).w = (p iBR).x
          have hmeet_bot : (p iBL).w = (p iBR).x := by
            have hle : (p iBL).w ≤ (p iBR).x := by
              by_contra hgt
              exact h1 (hdisj iBL iBR (p iBR).x 0 (by omega) (by omega) (by omega) (by omega)
                (le_refl _) (by omega) (by omega) (by omega))
            rcases hu (p iBL).w (by omega) 0 (by omega) with ⟨j, hj, _⟩
            rcases hall4 j with rfl | rfl | rfl | rfl <;> omega
          have hmeet_top : (p iTL).w = (p iTR).x := by
            have hle : (p iTL).w ≤ (p iTR).x := by
              by_contra hgt
              exact h2 (hdisj iTL iTR (p iTR).x (n - 1) (by omega) (by omega) (by omega) (by omega)
                (le_refl _) (by omega) (by omega) (by omega))
            rcases hu (p iTL).w (by omega) (n - 1) (by omega) with ⟨j, hj, _⟩
            rcases hall4 j with rfl | rfl | rfl | rfl <;> omega
          have hmeet_left : (p iBL).h = (p iTL).y := by
            have hle : (p iBL).h ≤ (p iTL).y := by
              by_contra hgt
              exact h3 (hdisj iBL iTL 0 (p iTL).y (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (le_refl _) (by omega))
            rcases hu 0 (by omega) (p iBL).h (by omega) with ⟨j, hj, _⟩
            rcases hall4 j with rfl | rfl | rfl | rfl <;> omega
          have hmeet_right : (p iBR).h = (p iTR).y := by
            have hle : (p iBR).h ≤ (p iTR).y := by
              by_contra hgt
              exact h4 (hdisj iBR iTR (n - 1) (p iTR).y (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (le_refl _) (by omega))
            rcases hu (n - 1) (by omega) (p iBR).h (by omega) with ⟨j, hj, _⟩
            rcases hall4 j with rfl | rfl | rfl | rfl <;> omega
          have hcut : (p iBL).w = (p iTL).w ∨ (p iBL).h = (p iBR).h := by
            by_contra hnc
            push_neg at hnc
            rcases lt_or_gt_of_ne hnc.1 with hlt1 | hgt1 <;>
            rcases lt_or_gt_of_ne hnc.2 with hlt2 | hgt2
            · -- (a, d) is in BOTH iBR and iTL!
              exact hnot_opp2 (hdisj iBR iTL (p iBL).w (p iBL).h (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega))
            · -- (a, e) is in NONE of the 4!
              rcases hu (p iBL).w (by omega) (p iBR).h (by omega) with ⟨j, hj, _⟩
              rcases hall4 j with rfl | rfl | rfl | rfl <;> omega
            · -- (c, d) is in NONE of the 4!
              rcases hu (p iTL).w (by omega) (p iBL).h (by omega) with ⟨j, hj, _⟩
              rcases hall4 j with rfl | rfl | rfl | rfl <;> omega
            · -- (c, e) is in BOTH iBL and iTR!
              exact hnot_opp1 (hdisj iBL iTR (p iTL).w (p iBR).h (by omega) (by omega) (by omega) (by omega)
                (by omega) (by omega) (by omega) (by omega))
          have himgB : S = {normRect (p iBL).w (p iBL).h, normRect (p iTL).w (p iTL).h,
              normRect (p iBR).w (p iBR).h, normRect (p iTR).w (p iTR).h} := by
            rw [← himg]; ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨j, rfl⟩; rcases hall4 j with rfl | rfl | rfl | rfl <;> simp
            · rintro (rfl | rfl | rfl | rfl)
              · exact ⟨iBL, rfl⟩
              · exact ⟨iTL, rfl⟩
              · exact ⟨iBR, rfl⟩
              · exact ⟨iTR, rfl⟩
          rcases hcut with hw_eq | hh_eq
          · apply mkT5 (p iBL).w (p iBL).h (p iBR).h bBL.1 (by omega) bBL.2.1 (by omega) bBR.2.1 (by omega)
            rw [himgB]
            have hwTL : (p iTL).w = (p iBL).w := hw_eq.symm
            have hhTL : (p iTL).h = n - (p iBL).h := by omega
            have hwBR : (p iBR).w = n - (p iBL).w := by omega
            have hwTR : (p iTR).w = n - (p iBL).w := by omega
            have hhTR : (p iTR).h = n - (p iBR).h := by omega
            rw [hwTL, hhTL, hwBR, hwTR, hhTR]
          · apply mkT5 (p iBL).h (p iBL).w (p iTL).w bBL.2.1 (by omega) bBL.1 (by omega) bTL.1 (by omega)
            rw [himgB]
            have hhBR : (p iBR).h = (p iBL).h := hh_eq.symm
            have hwBR : (p iBR).w = n - (p iBL).w := by omega
            have hhTL : (p iTL).h = n - (p iBL).h := by omega
            have hhTR : (p iTR).h = n - (p iBL).h := by omega
            have hwTR : (p iTR).w = n - (p iTL).w := by omega
            rw [hhBR, hwBR, hhTL, hhTR, hwTR]
            have e1 : normRect (p iBL).w (p iBL).h = normRect (p iBL).h (p iBL).w := normRect_comm _ _
            have e2 : normRect (n - (p iBL).w) (p iBL).h = normRect (p iBL).h (n - (p iBL).w) := normRect_comm _ _
            have e3 : normRect (p iTL).w (n - (p iBL).h) = normRect (n - (p iBL).h) (p iTL).w := normRect_comm _ _
            have e4 : normRect (n - (p iTL).w) (n - (p iBL).h) = normRect (n - (p iBL).h) (n - (p iTL).w) := normRect_comm _ _
            rw [e1, e2, e3, e4]; ext x; simp; tauto

/-! ## Section 4: Exact disjoint decomposition and parameter bijections -/

private def paramT1 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Ico 1 n ×ˢ Finset.Ico 1 n ×ˢ Finset.Ico 1 n).filter
    (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.1 + t.2.1 + t.2.2 + t.2.2 < n)

private def mapT1 (n : ℕ) (t : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {normRect t.1 n, normRect t.2.1 n, normRect t.2.2 n, normRect (n - t.1 - t.2.1 - t.2.2) n}

private def paramT2m4 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Ico 1 n ×ˢ Finset.Ico 1 n ×ˢ Finset.Ico 1 n).filter
    (fun t => t.2.1 < t.2.2 ∧ t.2.1 + t.2.2 + t.2.2 < n ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.1 ≠ n - t.2.1 - t.2.2)

private def mapT2 (n : ℕ) (t : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {normRect t.1 n, normRect (n - t.1) t.2.1, normRect (n - t.1) t.2.2,
   normRect (n - t.1) (n - t.2.1 - t.2.2)}

private def paramT3 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Ico 1 n ×ˢ Finset.Ico 1 n ×ˢ Finset.Ico 1 n).filter
    (fun t => t.1 < t.2.1 ∧ t.1 + t.2.1 < n ∧ t.2.2 < n - t.2.2)

private def mapT3 (n : ℕ) (t : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {normRect t.1 n, normRect t.2.1 n,
   normRect (n - t.1 - t.2.1) t.2.2, normRect (n - t.1 - t.2.1) (n - t.2.2)}

private def paramT4 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Ico 1 n ×ˢ Finset.Ico 1 n ×ˢ Finset.Ico 1 n).filter
    (fun t => t.2.2 < n - t.1 - t.2.2 ∧
      ¬ (t.1 = t.2.1 ∧ (t.2.2 = t.1 ∨ n - t.1 - t.2.2 = t.1)))

private def mapT4 (n : ℕ) (t : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {normRect t.1 n, normRect (n - t.1) t.2.1,
   normRect t.2.2 (n - t.2.1), normRect (n - t.1 - t.2.2) (n - t.2.1)}

private def paramT5 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Ico 1 n ×ˢ Finset.Ico 1 n ×ˢ Finset.Ico 1 n).filter
    (fun t => t.1 ≤ n - t.1 ∧ t.2.1 < n - t.2.1 ∧ t.2.2 < n - t.2.2 ∧
      (t.1 = n - t.1 → t.2.1 < t.2.2) ∧ (t.2.1 = t.2.2 → t.1 < t.2.1))

private def mapT5 (n : ℕ) (t : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {normRect t.1 t.2.1, normRect t.1 (n - t.2.1),
   normRect (n - t.1) t.2.2, normRect (n - t.1) (n - t.2.2)}

private def sideNCount (n : ℕ) (S : Finset (ℕ × ℕ)) : ℕ :=
  (S.filter (fun r => r.2 = n)).card

private lemma sideN_mem_iff {n a b : ℕ} (ha : a < n) (hb : b ≤ n) :
    (normRect a b).2 = n ↔ b = n := by
  unfold normRect; dsimp only; omega

private lemma otherSide_normRect (s x : ℕ) :
    (if (normRect s x).1 = s then (normRect s x).2 else (normRect s x).1) = x := by
  unfold normRect; dsimp only
  rcases le_total s x with h | h
  · rw [min_eq_left h, max_eq_right h]; simp
  · rw [min_eq_right h, max_eq_left h]; split_ifs with h' <;> omega

private lemma card_T1 (n : ℕ) : ((paramT1 n).image (mapT1 n)).card = (paramT1 n).card := by
  apply Finset.card_image_of_injOn
  intro t1 ht1 t2 ht2 heq
  rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
  simp only [Finset.mem_coe, paramT1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht1 ht2
  have h1 : ∀ x ∈ ({a1, b1, c1, n - a1 - b1 - c1} : Finset ℕ),
      x ∈ ({a2, b2, c2, n - a2 - b2 - c2} : Finset ℕ) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hmem : normRect x n ∈ mapT1 n (a1, b1, c1) := by
      unfold mapT1; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    rw [heq] at hmem
    unfold mapT1 at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff] at hmem ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have h2 : ∀ x ∈ ({a2, b2, c2, n - a2 - b2 - c2} : Finset ℕ),
      x ∈ ({a1, b1, c1, n - a1 - b1 - c1} : Finset ℕ) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hmem : normRect x n ∈ mapT1 n (a2, b2, c2) := by
      unfold mapT1; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx with rfl | rfl | rfl | rfl <;> simp
    rw [← heq] at hmem
    unfold mapT1 at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff] at hmem ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hset : ({a1, b1, c1, n - a1 - b1 - c1} : Finset ℕ) = {a2, b2, c2, n - a2 - b2 - c2} :=
    Finset.Subset.antisymm h1 h2
  have ha : a1 = a2 := by
    have hle1 : a1 ≤ a2 := by
      have : a2 ∈ ({a1, b1, c1, n - a1 - b1 - c1} : Finset ℕ) := by rw [hset]; simp
      simp at this; omega
    have hle2 : a2 ≤ a1 := by
      have : a1 ∈ ({a2, b2, c2, n - a2 - b2 - c2} : Finset ℕ) := by rw [← hset]; simp
      simp at this; omega
    omega
  subst ha
  have hb : b1 = b2 := by
    have hle1 : b1 ≤ b2 := by
      have : b2 ∈ ({a1, b1, c1, n - a1 - b1 - c1} : Finset ℕ) := by rw [hset]; simp
      simp at this; omega
    have hle2 : b2 ≤ b1 := by
      have : b1 ∈ ({a1, b2, c2, n - a1 - b2 - c2} : Finset ℕ) := by rw [← hset]; simp
      simp at this; omega
    omega
  subst hb
  have hc : c1 = c2 := by
    have hle1 : c1 ≤ c2 := by
      have : c2 ∈ ({a1, b1, c1, n - a1 - b1 - c1} : Finset ℕ) := by rw [hset]; simp
      simp at this; omega
    have hle2 : c2 ≤ c1 := by
      have : c1 ∈ ({a1, b1, c2, n - a1 - b1 - c2} : Finset ℕ) := by rw [← hset]; simp
      simp at this; omega
    omega
  subst hc; rfl

private lemma card_T2m4 (n : ℕ) : ((paramT2m4 n).image (mapT2 n)).card = (paramT2m4 n).card := by
  apply Finset.card_image_of_injOn
  intro t1 ht1 t2 ht2 heq
  rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
  simp only [Finset.mem_coe, paramT2m4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht1 ht2
  -- Unique rectangle with side n recovers a1 = a2
  have ha : a1 = a2 := by
    have hmem : normRect a1 n ∈ mapT2 n (a2, b2, c2) := by rw [← heq]; simp [mapT2]
    unfold mapT2 at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff] at hmem
    omega
  subst ha
  -- Remaining 3 rectangles recover {b, c, n-b-c}
  have h1 : ∀ x ∈ ({b1, c1, n - b1 - c1} : Finset ℕ),
      x ∈ ({b2, c2, n - b2 - c2} : Finset ℕ) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hmem : normRect (n - a1) x ∈ mapT2 n (a1, b2, c2) := by
      rw [← heq]; unfold mapT2; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx with rfl | rfl | rfl <;> simp
    unfold mapT2 at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff] at hmem ⊢
    rcases hx with rfl | rfl | rfl <;> omega
  have h2 : ∀ x ∈ ({b2, c2, n - b2 - c2} : Finset ℕ),
      x ∈ ({b1, c1, n - b1 - c1} : Finset ℕ) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hmem : normRect (n - a1) x ∈ mapT2 n (a1, b1, c1) := by
      rw [heq]; unfold mapT2; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hx with rfl | rfl | rfl <;> simp
    unfold mapT2 at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff] at hmem ⊢
    rcases hx with rfl | rfl | rfl <;> omega
  have hset : ({b1, c1, n - b1 - c1} : Finset ℕ) = {b2, c2, n - b2 - c2} :=
    Finset.Subset.antisymm h1 h2
  have hb : b1 = b2 := by
    have hle1 : b1 ≤ b2 := by
      have : b2 ∈ ({b1, c1, n - b1 - c1} : Finset ℕ) := by rw [hset]; simp
      simp at this; omega
    have hle2 : b2 ≤ b1 := by
      have : b1 ∈ ({b2, c2, n - b2 - c2} : Finset ℕ) := by rw [← hset]; simp
      simp at this; omega
    omega
  subst hb
  have hc : c1 = c2 := by
    have hle1 : c1 ≤ c2 := by
      have : c2 ∈ ({b1, c1, n - b1 - c1} : Finset ℕ) := by rw [hset]; simp
      simp at this; omega
    have hle2 : c2 ≤ c1 := by
      have : c1 ∈ ({b1, c2, n - b1 - c2} : Finset ℕ) := by rw [← hset]; simp
      simp at this; omega
    omega
  subst hc; rfl

private lemma card_T3 (n : ℕ) : ((paramT3 n).image (mapT3 n)).card = (paramT3 n).card := by
  apply Finset.card_image_of_injOn
  intro t1 ht1 t2 ht2 heq
  rcases t1 with ⟨a1, b1, d1⟩; rcases t2 with ⟨a2, b2, d2⟩
  simp only [Finset.mem_coe, paramT3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht1 ht2
  have ha1_in : normRect a1 n ∈ mapT3 n (a2, b2, d2) := by rw [← heq]; simp [mapT3]
  have hb1_in : normRect b1 n ∈ mapT3 n (a2, b2, d2) := by rw [← heq]; simp [mapT3]
  unfold mapT3 at ha1_in hb1_in
  simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff] at ha1_in hb1_in
  have hab : a1 = a2 ∧ b1 = b2 := by omega
  rcases hab with ⟨rfl, rfl⟩
  have hd1_in : normRect (n - a1 - b1) d1 ∈ mapT3 n (a1, b1, d2) := by rw [← heq]; simp [mapT3]
  unfold mapT3 at hd1_in
  simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff] at hd1_in
  have hd : d1 = d2 := by omega
  subst hd; rfl

private lemma card_T4 (n : ℕ) : ((paramT4 n).image (mapT4 n)).card = (paramT4 n).card := by
  apply Finset.card_image_of_injOn
  intro t1 ht1 t2 ht2 heq
  rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
  simp only [Finset.mem_coe, paramT4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht1 ht2
  have ha : a1 = a2 := by
    have hmem : normRect a1 n ∈ mapT4 n (a2, b2, c2) := by rw [← heq]; simp [mapT4]
    unfold mapT4 at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff] at hmem
    omega
  subst ha
  -- Sum of all 8 side lengths of mapT4 n (a, b, c) equals 5*n - a - b!
  have hsum_map : ∀ b c : ℕ, 1 ≤ b → b < n → 1 ≤ c → c < n - a1 - c →
      ¬ (a1 = b ∧ (c = a1 ∨ n - a1 - c = a1)) →
      ∑ r ∈ mapT4 n (a1, b, c), (r.1 + r.2) = 5 * n - a1 - b := by
    intro b c hb1 hbn hc1 hcd hnbad
    unfold mapT4
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [normRect_sum]; omega
    · simp only [Finset.mem_singleton, normRect_eq_iff]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff]; omega
  have hsb := congrArg (fun S => ∑ r ∈ S, (r.1 + r.2)) heq
  rw [hsum_map b1 c1 ht1.1.2.1.1 ht1.1.2.1.2 ht1.1.2.2.1 ht1.2.1 ht1.2.2,
      hsum_map b2 c2 ht2.1.2.1.1 ht2.1.2.1.2 ht2.1.2.2.1 ht2.2.1 ht2.2.2] at hsb
  have hb : b1 = b2 := by omega
  subst hb
  have hc1_in : normRect c1 (n - b1) ∈ mapT4 n (a1, b1, c2) := by rw [← heq]; simp [mapT4]
  unfold mapT4 at hc1_in
  simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff] at hc1_in
  have hc : c1 = c2 := by omega
  subst hc; rfl

set_option maxHeartbeats 800000 in
private lemma card_T5 (n : ℕ) : ((paramT5 n).image (mapT5 n)).card = (paramT5 n).card := by
  apply Finset.card_image_of_injOn
  intro t1 ht1 t2 ht2 heq
  rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
  simp only [Finset.mem_coe, paramT5, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht1 ht2
  have h1_in : normRect a1 b1 ∈ mapT5 n (a2, b2, c2) := by rw [← heq]; simp [mapT5]
  have h2_in : normRect a1 (n - b1) ∈ mapT5 n (a2, b2, c2) := by rw [← heq]; simp [mapT5]
  have h3_in : normRect (n - a1) c1 ∈ mapT5 n (a2, b2, c2) := by rw [← heq]; simp [mapT5]
  have h4_in : normRect (n - a1) (n - c1) ∈ mapT5 n (a2, b2, c2) := by rw [← heq]; simp [mapT5]
  unfold mapT5 at h1_in h2_in h3_in h4_in
  simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff] at h1_in h2_in h3_in h4_in
  have heq_t : a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
    rcases h1_in with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
    rcases h2_in with (⟨h3, h4⟩ | ⟨h3, h4⟩) | (⟨h3, h4⟩ | ⟨h3, h4⟩) | (⟨h3, h4⟩ | ⟨h3, h4⟩) | (⟨h3, h4⟩ | ⟨h3, h4⟩) <;>
      omega
  rcases heq_t with ⟨rfl, rfl, rfl⟩
  rfl

private lemma validSets_eq_union (n : ℕ) :
    validSets n =
      (paramT1 n).image (mapT1 n) ∪
      (paramT2m4 n).image (mapT2 n) ∪
      (paramT3 n).image (mapT3 n) ∪
      (paramT4 n).image (mapT4 n) ∪
      (paramT5 n).image (mapT5 n) := by
  ext S
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · intro hS
    rcases guillotine_of_mem_validSets hS with h1 | h2 | h3 | h4 | h5
    · rcases h1 with ⟨a, b, c, d, ha, hab, hbc, hcd, hsum, rfl⟩
      left; left; left; left
      refine ⟨(a, b, c), ?_, ?_⟩
      · simp only [paramT1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
      · unfold mapT1
        have hsub : n - a - b - c = d := by omega
        rw [hsub]
    · rcases h2 with ⟨a, b, c, d, ha, han, hb, hbc, hcd, hsum, rfl⟩
      by_cases hmem : a = b ∨ a = c ∨ a = d
      · -- Falls in T4!
        left; right
        rcases hmem with rfl | rfl | rfl
        · refine ⟨(a, a, c), ?_, ?_⟩
          · simp only [paramT4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
          · unfold mapT4
            have h1 : n - a - c = d := by omega
            rw [h1]
            have e1 : normRect c (n - a) = normRect (n - a) c := normRect_comm _ _
            have e2 : normRect d (n - a) = normRect (n - a) d := normRect_comm _ _
            rw [e1, e2]
        · refine ⟨(a, a, b), ?_, ?_⟩
          · simp only [paramT4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
          · unfold mapT4
            have h1 : n - a - b = d := by omega
            rw [h1]
            have e1 : normRect b (n - a) = normRect (n - a) b := normRect_comm _ _
            have e2 : normRect d (n - a) = normRect (n - a) d := normRect_comm _ _
            rw [e1, e2]; ext x; simp; tauto
        · refine ⟨(a, a, b), ?_, ?_⟩
          · simp only [paramT4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
          · unfold mapT4
            have h1 : n - a - b = c := by omega
            rw [h1]
            have e1 : normRect b (n - a) = normRect (n - a) b := normRect_comm _ _
            have e2 : normRect c (n - a) = normRect (n - a) c := normRect_comm _ _
            rw [e1, e2]; ext x; simp; tauto
      · left; left; left; right
        refine ⟨(a, b, c), ?_, ?_⟩
        · simp only [paramT2m4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
        · unfold mapT2
          have hsub : n - b - c = d := by omega
          rw [hsub]
    · rcases h3 with ⟨a, b, d, ha, hab, habn, hd, hdn, rfl⟩
      left; left; right
      refine ⟨(a, b, d), ?_, rfl⟩
      simp only [paramT3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
    · rcases h4 with ⟨a, b, c, ha, han, hb, hbn, hc, hcd, hnbad, rfl⟩
      left; right
      refine ⟨(a, b, c), ?_, rfl⟩
      simp only [paramT4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
    · rcases h5 with ⟨a, b, c, ha, han, hb, hbn, hc, hcn, hs1, hs2, rfl⟩
      right
      refine ⟨(a, b, c), ?_, rfl⟩
      simp only [paramT5, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      refine ⟨⟨⟨ha, by omega⟩, ⟨hb, by omega⟩, ⟨hc, by omega⟩⟩, han, hbn, hcn, hs1, hs2⟩
  · intro hor
    apply canFillSquare_of_guillotine
    rcases hor with ((((⟨⟨a, b, c⟩, ht, rfl⟩ | ⟨⟨a, b, c⟩, ht, rfl⟩) | ⟨⟨a, b, d⟩, ht, rfl⟩) |
        ⟨⟨a, b, c⟩, ht, rfl⟩) | ⟨⟨a, b, c⟩, ht, rfl⟩)
    · simp only [paramT1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
      left; exact ⟨a, b, c, n - a - b - c, ht.1.1.1, ht.2.1, ht.2.2.1, by omega, by omega, rfl⟩
    · simp only [paramT2m4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
      right; left; exact ⟨a, b, c, n - b - c, ht.1.1.1, ht.1.1.2, ht.1.2.1.1, ht.2.1, by omega, by omega, rfl⟩
    · simp only [paramT3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
      right; right; left; exact ⟨a, b, d, ht.1.1.1, ht.2.1, ht.2.2.1, ht.1.2.2.1, ht.2.2.2, rfl⟩
    · simp only [paramT4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
      right; right; right; left; exact ⟨a, b, c, ht.1.1.1, ht.1.1.2, ht.1.2.1.1, ht.1.2.1.2,
        ht.1.2.2.1, ht.2.1, ht.2.2, rfl⟩
    · simp only [paramT5, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
      right; right; right; right; exact ⟨a, b, c, ht.1.1.1, ht.2.1, ht.1.2.1.1, ht.2.2.1,
        ht.1.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2, rfl⟩

private lemma sideNCount_T1 {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ paramT1 n) :
    sideNCount n (mapT1 n t) = 4 := by
  simp only [paramT1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
  rcases t with ⟨a, b, c⟩; dsimp only at ht
  unfold sideNCount mapT1
  have hf : ({normRect a n, normRect b n, normRect c n, normRect (n - a - b - c) n} : Finset (ℕ × ℕ)).filter
      (fun r => r.2 = n) = {normRect a n, normRect b n, normRect c n, normRect (n - a - b - c) n} := by
    rw [Finset.filter_eq_self]
    intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (unfold normRect; dsimp only; omega)
  rw [hf]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    (simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff]; omega)

private lemma sideNCount_T2 {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ paramT2m4 n) :
    sideNCount n (mapT2 n t) = 1 := by
  simp only [paramT2m4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
  rcases t with ⟨a, b, c⟩; dsimp only at ht
  unfold sideNCount mapT2
  have hf : ({normRect a n, normRect (n - a) b, normRect (n - a) c, normRect (n - a) (n - b - c)} : Finset (ℕ × ℕ)).filter
      (fun r => r.2 = n) = {normRect a n} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h2⟩
      · rfl
      · unfold normRect at h2; dsimp only at h2; omega
      · unfold normRect at h2; dsimp only at h2; omega
      · unfold normRect at h2; dsimp only at h2; omega
    · rintro rfl; exact ⟨Or.inl rfl, by unfold normRect; dsimp only; omega⟩
  rw [hf, Finset.card_singleton]

private lemma sideNCount_T3 {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ paramT3 n) :
    sideNCount n (mapT3 n t) = 2 := by
  simp only [paramT3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
  rcases t with ⟨a, b, d⟩; dsimp only at ht
  unfold sideNCount mapT3
  have hf : ({normRect a n, normRect b n, normRect (n - a - b) d, normRect (n - a - b) (n - d)} : Finset (ℕ × ℕ)).filter
      (fun r => r.2 = n) = {normRect a n, normRect b n} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h2⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · unfold normRect at h2; dsimp only at h2; omega
      · unfold normRect at h2; dsimp only at h2; omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by unfold normRect; dsimp only; omega⟩
      · exact ⟨Or.inr (Or.inl rfl), by unfold normRect; dsimp only; omega⟩
  rw [hf, Finset.card_insert_of_notMem, Finset.card_singleton]
  simp only [Finset.mem_singleton, normRect_eq_iff]; omega

private lemma sideNCount_T4 {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ paramT4 n) :
    sideNCount n (mapT4 n t) = 1 := by
  simp only [paramT4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
  rcases t with ⟨a, b, c⟩; dsimp only at ht
  unfold sideNCount mapT4
  have hf : ({normRect a n, normRect (n - a) b, normRect c (n - b), normRect (n - a - c) (n - b)} : Finset (ℕ × ℕ)).filter
      (fun r => r.2 = n) = {normRect a n} := by
    ext r; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h2⟩
      · rfl
      · unfold normRect at h2; dsimp only at h2; omega
      · unfold normRect at h2; dsimp only at h2; omega
      · unfold normRect at h2; dsimp only at h2; omega
    · rintro rfl; exact ⟨Or.inl rfl, by unfold normRect; dsimp only; omega⟩
  rw [hf, Finset.card_singleton]

private lemma sideNCount_T5 {n : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ paramT5 n) :
    sideNCount n (mapT5 n t) = 0 := by
  simp only [paramT5, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
  rcases t with ⟨a, b, c⟩; dsimp only at ht
  unfold sideNCount mapT5
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro r hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> (unfold normRect; dsimp only; omega)

private lemma disj_T2m4_T4 (n : ℕ) :
    Disjoint ((paramT2m4 n).image (mapT2 n)) ((paramT4 n).image (mapT4 n)) := by
  rw [Finset.disjoint_left]
  intro S hS1 hS2
  rcases Finset.mem_image.mp hS1 with ⟨⟨a1, b1, c1⟩, ht1, rfl⟩
  rcases Finset.mem_image.mp hS2 with ⟨⟨a2, b2, c2⟩, ht2, heq⟩
  simp only [paramT2m4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht1
  simp only [paramT4, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht2
  -- Unique side-n rect gives a1 = a2
  have ha : a1 = a2 := by
    have hmem : normRect a2 n ∈ mapT2 n (a1, b1, c1) := by rw [← heq]; simp [mapT4]
    unfold mapT2 at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff] at hmem
    omega
  subst ha
  -- All 3 non-side-n rects in mapT4 (a1, b2, c2) belong to mapT2 (a1, b1, c1)
  have m1 : normRect (n - a1) b2 ∈ mapT2 n (a1, b1, c1) := by rw [← heq]; simp [mapT4]
  have m2 : normRect c2 (n - b2) ∈ mapT2 n (a1, b1, c1) := by rw [← heq]; simp [mapT4]
  have m3 : normRect (n - a1 - c2) (n - b2) ∈ mapT2 n (a1, b1, c1) := by rw [← heq]; simp [mapT4]
  unfold mapT2 at m1 m2 m3
  simp only [Finset.mem_insert, Finset.mem_singleton, normRect_eq_iff] at m1 m2 m3
  -- From m1: b2 ∈ {b1, c1, n - b1 - c1}; from m2, m3: either n-b2 = n-a1 (so b2 = a1, contradicting ht1!)
  -- or both c2 = n-a1 (impossible since c2 < n-a1-c2!)
  omega

private lemma a387171_eq_sum_cards (n : ℕ) :
    a387171 n =
      (paramT1 n).card + (paramT2m4 n).card + (paramT3 n).card + (paramT4 n).card + (paramT5 n).card := by
  change (validSets n).card = _
  rw [validSets_eq_union]
  have d1 : Disjoint ((paramT1 n).image (mapT1 n)) ((paramT2m4 n).image (mapT2 n)) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    rcases Finset.mem_image.mp h1 with ⟨t1, ht1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨t2, ht2, heq⟩
    have := sideNCount_T1 ht1; rw [← heq, sideNCount_T2 ht2] at this; omega
  have d2 : Disjoint ((paramT1 n).image (mapT1 n) ∪ (paramT2m4 n).image (mapT2 n))
      ((paramT3 n).image (mapT3 n)) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    rcases Finset.mem_image.mp h2 with ⟨t3, ht3, rfl⟩
    have h3 := sideNCount_T3 ht3
    rcases Finset.mem_union.mp h1 with ha | hb
    · rcases Finset.mem_image.mp ha with ⟨t1, ht1, heq⟩; rw [← heq, sideNCount_T1 ht1] at h3; omega
    · rcases Finset.mem_image.mp hb with ⟨t2, ht2, heq⟩; rw [← heq, sideNCount_T2 ht2] at h3; omega
  have d3 : Disjoint ((paramT1 n).image (mapT1 n) ∪ (paramT2m4 n).image (mapT2 n) ∪
      (paramT3 n).image (mapT3 n)) ((paramT4 n).image (mapT4 n)) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    rcases Finset.mem_image.mp h2 with ⟨t4, ht4, rfl⟩
    have h4 := sideNCount_T4 ht4
    rcases Finset.mem_union.mp h1 with hab | hc
    · rcases Finset.mem_union.mp hab with ha | hb
      · rcases Finset.mem_image.mp ha with ⟨t1, ht1, heq⟩; rw [← heq, sideNCount_T1 ht1] at h4; omega
      · exact Finset.disjoint_left.mp (disj_T2m4_T4 n) hb (Finset.mem_image_of_mem _ ht4)
    · rcases Finset.mem_image.mp hc with ⟨t3, ht3, heq⟩; rw [← heq, sideNCount_T3 ht3] at h4; omega
  have d4 : Disjoint ((paramT1 n).image (mapT1 n) ∪ (paramT2m4 n).image (mapT2 n) ∪
      (paramT3 n).image (mapT3 n) ∪ (paramT4 n).image (mapT4 n)) ((paramT5 n).image (mapT5 n)) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    rcases Finset.mem_image.mp h2 with ⟨t5, ht5, rfl⟩
    have h5 := sideNCount_T5 ht5
    rcases Finset.mem_union.mp h1 with habc | hd
    · rcases Finset.mem_union.mp habc with hab | hc
      · rcases Finset.mem_union.mp hab with ha | hb
        · rcases Finset.mem_image.mp ha with ⟨t1, ht1, heq⟩; rw [← heq, sideNCount_T1 ht1] at h5; omega
        · rcases Finset.mem_image.mp hb with ⟨t2, ht2, heq⟩; rw [← heq, sideNCount_T2 ht2] at h5; omega
      · rcases Finset.mem_image.mp hc with ⟨t3, ht3, heq⟩; rw [← heq, sideNCount_T3 ht3] at h5; omega
    · rcases Finset.mem_image.mp hd with ⟨t4, ht4, heq⟩; rw [← heq, sideNCount_T4 ht4] at h5; omega
  rw [Finset.card_union_of_disjoint d4, Finset.card_union_of_disjoint d3,
      Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1,
      card_T1, card_T2m4, card_T3, card_T4, card_T5]

/-! ## Section 5: Exact closed-form evaluation of each of the 5 parameter sets -/

private def paramP3 (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 n ×ˢ Finset.Ico 1 n).filter (fun p => p.1 < p.2 ∧ p.1 + p.2 + p.2 < n)

private lemma card_pair_lt (n : ℕ) :
    ((Finset.Ico 1 n).filter (fun c => c < n - c)).card = (n - 1) / 2 := by
  have heq : (Finset.Ico 1 n).filter (fun c => c < n - c) = Finset.Ico 1 ((n - 1) / 2 + 1) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [heq, Nat.card_Ico]; omega

private lemma card_paramP3_step (n : ℕ) :
    (paramP3 (n + 3)).card = (paramP3 n).card + (n - 1) / 2 := by
  -- Split paramP3 (n + 3) into b = 1 (gives (c - 1) < (n - (c - 1)), count (n-1)/2) and b ≥ 2 (shift by -1 -> paramP3 n)
  let S1 := (paramP3 (n + 3)).filter (fun p => p.1 = 1)
  let S2 := (paramP3 (n + 3)).filter (fun p => p.1 ≠ 1)
  have hsplit : (paramP3 (n + 3)).card = S1.card + S2.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
  have hS1 : S1.card = (n - 1) / 2 := by
    rw [← card_pair_lt n]
    apply Finset.card_bij (fun p _ => p.2 - 1)
    · intro ⟨b, c⟩ hp
      simp only [S1, paramP3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢
      omega
    · intro ⟨b1, c1⟩ h1 ⟨b2, c2⟩ h2 heq
      simp only [S1, paramP3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1 h2
      ext <;> dsimp only at heq ⊢ <;> omega
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx
      refine ⟨(1, x + 1), ?_, by omega⟩
      simp only [S1, paramP3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega⟩, trivial⟩
  have hS2 : S2.card = (paramP3 n).card := by
    apply Finset.card_bij (fun p _ => (p.1 - 1, p.2 - 1))
    · intro ⟨b, c⟩ hp
      simp only [S2, paramP3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢
      omega
    · intro ⟨b1, c1⟩ h1 ⟨b2, c2⟩ h2 heq
      simp only [S2, paramP3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1 h2
      simp only [Prod.mk.injEq] at heq
      ext <;> dsimp only <;> omega
    · intro ⟨b, c⟩ hp
      simp only [paramP3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      refine ⟨(b + 1, c + 1), ?_, by ext <;> dsimp only <;> omega⟩
      simp only [S2, paramP3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
  rw [hsplit, hS1, hS2, add_comm]

private def c6Val (r : ℕ) : ℤ :=
  match r with
  | 0 => 12
  | 1 => 5
  | 2 => 8
  | 3 => 9
  | 4 => 8
  | _ => 5

private lemma card_paramP3_formula (n : ℕ) (hn : 1 ≤ n) :
    12 * ((paramP3 n).card : ℤ) = (n : ℤ) ^ 2 - 6 * (n : ℤ) + c6Val (n % 6) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n ≤ 6
    · interval_cases n <;> decide
    · have hm : 1 ≤ n - 6 := by omega
      have hrec1 := card_paramP3_step (n - 6)
      have hrec2 := card_paramP3_step (n - 3)
      have hsub1 : n - 6 + 3 = n - 3 := by omega
      have hsub2 : n - 3 + 3 = n := by omega
      rw [hsub1] at hrec1
      rw [hsub2] at hrec2
      have hstep : (paramP3 n).card = (paramP3 (n - 6)).card + (n - 6) := by
        have hdiv : (n - 6 - 1) / 2 + (n - 3 - 1) / 2 = n - 6 := by omega
        omega
      have hih := ih (n - 6) (by omega) hm
      have hmod : (n - 6) % 6 = n % 6 := by omega
      rw [hmod] at hih
      have hcast : ((n - 6 : ℕ) : ℤ) = (n : ℤ) - 6 := by omega
      have hstepZ : ((paramP3 n).card : ℤ) = ((paramP3 (n - 6)).card : ℤ) + ((n - 6 : ℕ) : ℤ) := by
        exact_mod_cast hstep
      rw [hcast] at hih hstepZ
      linarith [hih, hstepZ]

private lemma card_paramT1_step (n : ℕ) :
    (paramT1 (n + 4)).card = (paramT1 n).card + (paramP3 n).card := by
  let S1 := (paramT1 (n + 4)).filter (fun t => t.1 = 1)
  let S2 := (paramT1 (n + 4)).filter (fun t => t.1 ≠ 1)
  have hsplit : (paramT1 (n + 4)).card = S1.card + S2.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext t; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
  have hS1 : S1.card = (paramP3 n).card := by
    apply Finset.card_bij (fun t _ => (t.2.1 - 1, t.2.2 - 1))
    · intro ⟨a, b, c⟩ ht
      simp only [S1, paramT1, paramP3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht ⊢
      omega
    · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 heq
      simp only [S1, paramT1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1 h2
      simp only [Prod.mk.injEq] at heq
      ext <;> dsimp only <;> omega
    · intro ⟨b, c⟩ hp
      simp only [paramP3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      refine ⟨(1, b + 1, c + 1), ?_, by ext <;> dsimp only <;> omega⟩
      simp only [S1, paramT1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega, by omega⟩, trivial⟩
  have hS2 : S2.card = (paramT1 n).card := by
    apply Finset.card_bij (fun t _ => (t.1 - 1, t.2.1 - 1, t.2.2 - 1))
    · intro ⟨a, b, c⟩ ht
      simp only [S2, paramT1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht ⊢
      omega
    · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 heq
      simp only [S2, paramT1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1 h2
      simp only [Prod.mk.injEq] at heq
      ext <;> dsimp only <;> omega
    · intro ⟨a, b, c⟩ ht
      simp only [paramT1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
      refine ⟨(a + 1, b + 1, c + 1), ?_, by ext <;> dsimp only <;> omega⟩
      simp only [S2, paramT1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
  rw [hsplit, hS1, hS2, add_comm]

private def d12Val (r : ℕ) : ℤ :=
  match r with
  | 0 => -144
  | 1 => -49
  | 2 => -92
  | 3 => -81
  | 4 => -112
  | 5 => -65
  | 6 => -108
  | 7 => -49
  | 8 => -128
  | 9 => -81
  | 10 => -76
  | _ => -65

private lemma card_paramT1_formula (n : ℕ) (hn : 1 ≤ n) :
    144 * ((paramT1 n).card : ℤ) =
      (n : ℤ) ^ 3 - 15 * (n : ℤ) ^ 2 + (if n % 2 = 0 then 72 else 63) * (n : ℤ) + d12Val (n % 12) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n ≤ 4
    · interval_cases n <;> decide
    · have hm : 1 ≤ n - 4 := by omega
      have h1 := card_paramT1_step (n - 4)
      have hs1 : n - 4 + 4 = n := by omega
      rw [hs1] at h1
      have hstep : ((paramT1 n).card : ℤ) =
          ((paramT1 (n - 4)).card : ℤ) + ((paramP3 (n - 4)).card : ℤ) := by
        exact_mod_cast h1
      have hih := ih (n - 4) (by omega) hm
      have hp1 := card_paramP3_formula (n - 4) hm
      have hc4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
      rw [hc4] at hih hp1
      have hr : n % 12 < 12 := Nat.mod_lt n (by decide)
      have hm2_0 : n % 2 = n % 12 % 2 := by omega
      have hm2_1 : (n - 4) % 2 = n % 12 % 2 := by omega
      have hm6_1 : (n - 4) % 6 = (n % 12 + 2) % 6 := by omega
      have hm12_1 : (n - 4) % 12 = (n % 12 + 8) % 12 := by omega
      rw [hm2_0]
      rw [hm2_1, hm12_1] at hih
      rw [hm6_1] at hp1
      set r := n % 12
      interval_cases r <;>
        (simp only [c6Val, d12Val] at hp1 hih ⊢; norm_num at hp1 hih ⊢; linarith)

private lemma card_paramT2m4_formula (n : ℕ) (hn : 1 ≤ n) :
    ((paramT2m4 n).card : ℤ) = ((n : ℤ) - 4) * ((paramP3 n).card : ℤ) := by
  by_cases hn4 : n ≤ 5
  · interval_cases n <;> decide
  · have hnat : (paramT2m4 n).card = (n - 4) * (paramP3 n).card := by
      have hbi : paramT2m4 n = (paramP3 n).biUnion (fun p =>
          ((Finset.Ico 1 n).filter (fun a => a ≠ p.1 ∧ a ≠ p.2 ∧ a ≠ n - p.1 - p.2)).image
            (fun a => (a, p.1, p.2))) := by
        ext ⟨a, b, c⟩
        simp only [paramT2m4, paramP3, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_product, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨ha, hb, hc⟩, h1, h2, h3, h4, h5⟩
          exact ⟨(b, c), ⟨⟨hb, hc⟩, h1, h2⟩, a, ⟨ha, h3, h4, h5⟩, rfl⟩
        · rintro ⟨⟨b', c'⟩, ⟨⟨hb, hc⟩, h1, h2⟩, a', ⟨ha, h3, h4, h5⟩, heq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          exact ⟨⟨ha, hb, hc⟩, h1, h2, h3, h4, h5⟩
      rw [hbi, Finset.card_biUnion]
      · have hconst : ∀ p ∈ paramP3 n,
            (((Finset.Ico 1 n).filter (fun a => a ≠ p.1 ∧ a ≠ p.2 ∧ a ≠ n - p.1 - p.2)).image
              (fun a => (a, p.1, p.2))).card = n - 4 := by
          intro ⟨b, c⟩ hp
          simp only [paramP3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
          rw [Finset.card_image_of_injective _ (fun a1 a2 h => by simpa using h)]
          have hsub : ({b, c, n - b - c} : Finset ℕ) ⊆ Finset.Ico 1 n := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [Finset.mem_Ico]; rcases hx with rfl | rfl | rfl <;> omega
          have hfilt : (Finset.Ico 1 n).filter (fun a => a ≠ b ∧ a ≠ c ∧ a ≠ n - b - c) =
              Finset.Ico 1 n \ {b, c, n - b - c} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
              Finset.mem_singleton, not_or]
          rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Ico]
          have hc3 : ({b, c, n - b - c} : Finset ℕ).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
              (simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
          rw [hc3]; omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro p1 _ p2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_image.mp ht1 with ⟨a1, _, rfl⟩
        rcases Finset.mem_image.mp ht2 with ⟨a2, _, heq⟩
        simp only [Prod.mk.injEq] at heq
        exact hne (Prod.ext heq.2.1.symm heq.2.2.symm)
    have hcast : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
    rw [← hcast]; exact_mod_cast hnat

private def paramP2 (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 n ×ˢ Finset.Ico 1 n).filter (fun p => p.1 < p.2 ∧ p.1 + p.2 < n)

private lemma card_paramP2_step (n : ℕ) (hn : 1 ≤ n) :
    (paramP2 (n + 2)).card = (paramP2 n).card + (n - 1) := by
  let S1 := (paramP2 (n + 2)).filter (fun p => p.1 = 1)
  let S2 := (paramP2 (n + 2)).filter (fun p => p.1 ≠ 1)
  have hsplit : (paramP2 (n + 2)).card = S1.card + S2.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
  have hS1 : S1.card = n - 1 := by
    have hbij : S1.card = (Finset.Ico 2 (n + 1)).card := by
      apply Finset.card_bij (fun p _ => p.2)
      · intro ⟨a, b⟩ hp
        simp only [S1, paramP2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢
        omega
      · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        simp only [S1, paramP2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1 h2
        ext <;> dsimp only at heq ⊢ <;> omega
      · intro b hb
        simp only [Finset.mem_Ico] at hb
        refine ⟨(1, b), ?_, rfl⟩
        simp only [S1, paramP2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
        exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega⟩, trivial⟩
    rw [hbij, Nat.card_Ico]; omega
  have hS2 : S2.card = (paramP2 n).card := by
    apply Finset.card_bij (fun p _ => (p.1 - 1, p.2 - 1))
    · intro ⟨a, b⟩ hp
      simp only [S2, paramP2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢
      omega
    · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      simp only [S2, paramP2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1 h2
      simp only [Prod.mk.injEq] at heq
      ext <;> dsimp only <;> omega
    · intro ⟨a, b⟩ hp
      simp only [paramP2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      refine ⟨(a + 1, b + 1), ?_, by ext <;> dsimp only <;> omega⟩
      simp only [S2, paramP2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
  rw [hsplit, hS1, hS2, add_comm]

private lemma card_paramP2 (n : ℕ) :
    (paramP2 n).card = ((n - 2) / 2) * ((n - 1) / 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n ≤ 3
    · interval_cases n <;> decide
    · have hst := card_paramP2_step (n - 2) (by omega)
      have hs : n - 2 + 2 = n := by omega
      rw [hs] at hst
      rw [hst, ih (n - 2) (by omega)]
      have hd1 : (n - 2) / 2 = (n - 4) / 2 + 1 := by omega
      have hd2 : (n - 1) / 2 = (n - 3) / 2 + 1 := by omega
      have hd3 : (n - 4) / 2 + (n - 3) / 2 = n - 4 := by omega
      have hd4 : n - 2 - 2 = n - 4 := by omega
      have hd5 : n - 2 - 1 = n - 3 := by omega
      have hd6 : n - 4 + 1 = n - 3 := by omega
      rw [hd4, hd5, hd1, hd2]
      nlinarith

private lemma card_paramT3_formula (n : ℕ) :
    (paramT3 n).card = ((n - 2) / 2) * ((n - 1) / 2) ^ 2 := by
  have hbij : (paramT3 n).card =
      ((paramP2 n) ×ˢ ((Finset.Ico 1 n).filter (fun d => d < n - d))).card := by
    apply Finset.card_bij (fun t _ => ((t.1, t.2.1), t.2.2))
    · intro ⟨a, b, d⟩ ht
      simp only [paramT3, paramP2, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at ht ⊢
      omega
    · intro ⟨a1, b1, d1⟩ _ ⟨a2, b2, d2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> dsimp only <;> omega
    · intro ⟨⟨a, b⟩, d⟩ hp
      simp only [paramP2, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hp
      refine ⟨(a, b, d), ?_, rfl⟩
      simp only [paramT3, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
  rw [hbij, Finset.card_product, card_paramP2, card_pair_lt]; ring

private lemma card_paramT4_formula (n : ℕ) (hn : 1 ≤ n) :
    ((paramT4 n).card : ℤ) =
      ((n : ℤ) - 1) * ((((n - 2) / 2 : ℕ) : ℤ) * (((n - 1) / 2 : ℕ) : ℤ)) -
      ((((n - 1) / 2 : ℕ) : ℤ) - if n % 3 = 0 then 1 else 0) := by
  let All := (Finset.Ico 1 n ×ˢ Finset.Ico 1 n ×ˢ Finset.Ico 1 n).filter
    (fun t => t.2.2 < n - t.1 - t.2.2)
  let Bad := All.filter (fun t => t.1 = t.2.1 ∧ (t.2.2 = t.1 ∨ n - t.1 - t.2.2 = t.1))
  have hsub : Bad ⊆ All := Finset.filter_subset _ _
  have hsdiff : paramT4 n = All \ Bad := by
    ext t; simp only [paramT4, All, Bad, Finset.mem_sdiff, Finset.mem_filter]; tauto
  have hAll : All.card = (n - 1) * (((n - 2) / 2) * ((n - 1) / 2)) := by
    rw [← card_paramP2 n]
    have hbij : All.card = (Finset.Ico 1 n ×ˢ paramP2 n).card := by
      apply Finset.card_bij (fun t _ => (t.2.1, (t.2.2, t.1 + t.2.2)))
      · intro ⟨a, b, c⟩ ht
        simp only [All, paramP2, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at ht ⊢
        omega
      · intro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        ext <;> dsimp only <;> omega
      · intro ⟨b, ⟨u, v⟩⟩ hp
        simp only [paramP2, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hp
        refine ⟨(v - u, b, u), ?_, by ext <;> dsimp only <;> omega⟩
        simp only [All, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
    rw [hbij, Finset.card_product, Nat.card_Ico]
  have hBad : Bad.card = (n - 1) / 2 - (if n % 3 = 0 then 1 else 0) := by
    have hbij : Bad.card = ((Finset.Ico 1 ((n - 1) / 2 + 1)).filter (fun a => 3 * a ≠ n)).card := by
      apply Finset.card_bij (fun t _ => t.1)
      · intro ⟨a, b, c⟩ ht
        simp only [Bad, All, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht ⊢
        omega
      · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 heq
        simp only [Bad, All, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1 h2
        dsimp only at heq
        ext <;> dsimp only <;> omega
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_Ico] at ha
        by_cases h3 : 3 * a < n
        · refine ⟨(a, a, a), ?_, rfl⟩
          simp only [Bad, All, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
          exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, trivial, Or.inl trivial⟩
        · refine ⟨(a, a, n - 2 * a), ?_, rfl⟩
          simp only [Bad, All, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
          exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩, trivial, Or.inr (by omega)⟩
    rw [hbij]
    split_ifs with h3
    · have hmem : n / 3 ∈ Finset.Ico 1 ((n - 1) / 2 + 1) := by
        simp only [Finset.mem_Ico]; omega
      have hf : (Finset.Ico 1 ((n - 1) / 2 + 1)).filter (fun a => 3 * a ≠ n) =
          (Finset.Ico 1 ((n - 1) / 2 + 1)).erase (n / 3) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico]; omega
      rw [hf, Finset.card_erase_of_mem hmem, Nat.card_Ico]; omega
    · have hf : (Finset.Ico 1 ((n - 1) / 2 + 1)).filter (fun a => 3 * a ≠ n) =
          Finset.Ico 1 ((n - 1) / 2 + 1) := by
        rw [Finset.filter_eq_self]; intro a _; omega
      rw [hf, Nat.card_Ico]; omega
  have hle : Bad.card ≤ All.card := Finset.card_le_card hsub
  have hcard : (paramT4 n).card = All.card - Bad.card := by
    rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hcardZ : ((paramT4 n).card : ℤ) = (All.card : ℤ) - (Bad.card : ℤ) := by
    rw [hcard, Nat.cast_sub hle]
  rw [hcardZ, hAll, hBad]
  have hc1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hc2 : (((n - 1) / 2 - if n % 3 = 0 then 1 else 0 : ℕ) : ℤ) =
      (((n - 1) / 2 : ℕ) : ℤ) - if n % 3 = 0 then 1 else 0 := by
    split_ifs with h3 <;> omega
  rw [Nat.cast_mul, Nat.cast_mul, hc1, hc2]

private lemma two_mul_card_strict_pairs (m : ℕ) :
    2 * ((Finset.Ico 1 (m + 1) ×ˢ Finset.Ico 1 (m + 1)).filter (fun p => p.1 < p.2)).card =
      m * (m - 1) := by
  let S := Finset.Ico 1 (m + 1) ×ˢ Finset.Ico 1 (m + 1)
  let A := S.filter (fun p => p.1 < p.2)
  let B := S.filter (fun p => p.2 < p.1)
  let D := S.filter (fun p => p.1 = p.2)
  have hAB : A.card = B.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro ⟨x, y⟩ hp
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢; omega
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
      simp only [Prod.mk.injEq] at heq; ext <;> dsimp only <;> omega
    · intro ⟨x, y⟩ hp
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      exact ⟨(y, x), by simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega, rfl⟩
  have hD : D.card = m := by
    have hbij : D.card = (Finset.Ico 1 (m + 1)).card := by
      apply Finset.card_bij (fun p _ => p.1)
      · intro ⟨x, y⟩ hp
        simp only [D, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢; omega
      · intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
        simp only [D, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1 h2
        ext <;> dsimp only at heq ⊢ <;> omega
      · intro x hx
        simp only [Finset.mem_Ico] at hx
        exact ⟨(x, x), by simp only [D, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; exact ⟨⟨⟨hx.1, hx.2⟩, ⟨hx.1, hx.2⟩⟩, trivial⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  have hS : S.card = m * m := by
    simp only [S, Finset.card_product, Nat.card_Ico]; simp
  have hunion : S = A ∪ B ∪ D := by
    ext ⟨x, y⟩
    simp only [A, B, D, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; rcases lt_trichotomy x y with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl (Or.inr ⟨hx, h⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hd1 : Disjoint A B := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hd2 : Disjoint (A ∪ B) D := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [A, B, D, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have htot : S.card = A.card + B.card + D.card := by
    rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rw [hS, hAB, hD] at htot
  change 2 * A.card = m * (m - 1)
  cases m with
  | zero => omega
  | succ k => simp only [Nat.add_sub_cancel]; nlinarith

private lemma two_mul_card_paramT5 (n : ℕ) :
    let m := (n - 1) / 2
    2 * (paramT5 n).card =
      2 * m * m * (m - 1) + m * (m - 1) + (if n % 2 = 0 then m * (m - 1) else 0) := by
  intro m
  let S1 := (paramT5 n).filter (fun t => t.1 < n - t.1 ∧ t.2.1 ≠ t.2.2)
  let S2 := (paramT5 n).filter (fun t => t.1 < n - t.1 ∧ t.2.1 = t.2.2)
  let S3 := (paramT5 n).filter (fun t => t.1 = n - t.1)
  have hunion : paramT5 n = S1 ∪ S2 ∪ S3 := by
    ext t
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ht
      have hle : t.1 ≤ n - t.1 := by
        simp only [paramT5, Finset.mem_filter] at ht; exact ht.2.1
      by_cases heq : t.1 = n - t.1
      · exact Or.inr ⟨ht, heq⟩
      · by_cases hbc : t.2.1 = t.2.2
        · exact Or.inl (Or.inr ⟨ht, lt_of_le_of_ne hle heq, hbc⟩)
        · exact Or.inl (Or.inl ⟨ht, lt_of_le_of_ne hle heq, hbc⟩)
    · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht
  have hd1 : Disjoint S1 S2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1.2 h2.2)
  have hd2 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro t h1 h2
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hsplit : (paramT5 n).card = S1.card + S2.card + S3.card := by
    rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hS1 : S1.card = m * (m * (m - 1)) := by
    let P := (Finset.Ico 1 (m + 1) ×ˢ Finset.Ico 1 (m + 1)).filter (fun p => p.1 ≠ p.2)
    have hbij : S1.card = (Finset.Ico 1 (m + 1) ×ˢ P).card := by
      apply Finset.card_bij (fun t _ => (t.1, (t.2.1, t.2.2)))
      · intro ⟨a, b, c⟩ ht
        simp only [S1, paramT5, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht ⊢
        omega
      · intro ⟨a1, b1, c1⟩ _ ⟨a2, b2, c2⟩ _ heq
        simp only [Prod.mk.injEq] at heq; ext <;> dsimp only <;> omega
      · intro ⟨a, ⟨b, c⟩⟩ hp
        simp only [P, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at hp
        refine ⟨(a, b, c), ?_, rfl⟩
        simp only [S1, paramT5, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
    have hP : P.card = m * (m - 1) := by
      have htot := two_mul_card_strict_pairs m
      let PA := (Finset.Ico 1 (m + 1) ×ˢ Finset.Ico 1 (m + 1)).filter (fun p => p.1 < p.2)
      let PB := (Finset.Ico 1 (m + 1) ×ˢ Finset.Ico 1 (m + 1)).filter (fun p => p.2 < p.1)
      have hP_eq : P = PA ∪ PB := by
        ext p; simp only [P, PA, PB, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hp, hne⟩; rcases lt_or_gt_of_ne hne with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
        · rintro (⟨hp, h⟩ | ⟨hp, h⟩) <;> exact ⟨hp, by omega⟩
      have hPA_PB : PA.card = PB.card := by
        apply Finset.card_bij (fun p _ => (p.2, p.1))
        · intro ⟨x, y⟩ hp
          simp only [PA, PB, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp ⊢; omega
        · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
          simp only [Prod.mk.injEq] at heq; ext <;> dsimp only <;> omega
        · intro ⟨x, y⟩ hp
          simp only [PA, PB, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
          exact ⟨(y, x), by simp only [PA, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega, rfl⟩
      rw [hP_eq, Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)),
        ← hPA_PB]
      have hpa2 : 2 * PA.card = m * (m - 1) := htot
      omega
    rw [hbij, Finset.card_product, Nat.card_Ico, hP]; simp
  have hS2 : 2 * S2.card = m * (m - 1) := by
    rw [← two_mul_card_strict_pairs m]; congr 1
    apply Finset.card_bij (fun t _ => (t.1, t.2.1))
    · intro ⟨a, b, c⟩ ht
      simp only [S2, paramT5, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht ⊢
      omega
    · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 heq
      simp only [S2, paramT5, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1 h2
      simp only [Prod.mk.injEq] at heq; ext <;> dsimp only <;> omega
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
      refine ⟨(a, b, b), ?_, rfl⟩
      simp only [S2, paramT5, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        by omega, by omega, by omega, fun h => by omega, fun _ => by omega⟩, by omega, trivial⟩
  have hS3 : 2 * S3.card = if n % 2 = 0 then m * (m - 1) else 0 := by
    split_ifs with hev
    · rw [← two_mul_card_strict_pairs m]; congr 1
      apply Finset.card_bij (fun t _ => (t.2.1, t.2.2))
      · intro ⟨a, b, c⟩ ht
        simp only [S3, paramT5, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht ⊢
        omega
      · intro ⟨a1, b1, c1⟩ h1 ⟨a2, b2, c2⟩ h2 heq
        simp only [S3, paramT5, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1 h2
        simp only [Prod.mk.injEq] at heq; ext <;> dsimp only <;> omega
      · intro ⟨b, c⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
        refine ⟨(n / 2, b, c), ?_, rfl⟩
        simp only [S3, paramT5, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]; omega
    · have hempty : S3 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨a, b, c⟩ ht
        simp only [S3, paramT5, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at ht
        omega
      rw [hempty, Finset.card_empty]
  have hassoc : 2 * (m * (m * (m - 1))) = 2 * m * m * (m - 1) := by ring
  omega

/-! ## Section 6: Proof of all five Kotesovec conjectures -/

private def kotesovecRHS (n : ℕ) : ℤ :=
  -720 + 1421 * (n : ℤ) - 840 * (n : ℤ) ^ 2 + 139 * (n : ℤ) ^ 3
  - 36 * ((n / 4 : ℕ) : ℤ)
  + (-144 + 96 * (n : ℤ)) * ((n / 3 : ℕ) : ℤ)
  + (-486 + 522 * (n : ℤ) - 108 * (n : ℤ) ^ 2) * ((n / 2 : ℕ) : ℤ)
  - 36 * (((n + 1) / 4 : ℕ) : ℤ)
  + (-96 + 48 * (n : ℤ)) * (((n + 1) / 3 : ℕ) : ℤ)

private lemma kotesovecRHS_add_12_mul (q c : ℕ) :
    kotesovecRHS (12 * q + c) =
      -720 + 1421 * (12 * (q : ℤ) + (c : ℤ)) - 840 * (12 * (q : ℤ) + (c : ℤ)) ^ 2
      + 139 * (12 * (q : ℤ) + (c : ℤ)) ^ 3
      - 36 * (3 * (q : ℤ) + ((c / 4 : ℕ) : ℤ))
      + (-144 + 96 * (12 * (q : ℤ) + (c : ℤ))) * (4 * (q : ℤ) + ((c / 3 : ℕ) : ℤ))
      + (-486 + 522 * (12 * (q : ℤ) + (c : ℤ)) - 108 * (12 * (q : ℤ) + (c : ℤ)) ^ 2) *
          (6 * (q : ℤ) + ((c / 2 : ℕ) : ℤ))
      - 36 * (3 * (q : ℤ) + (((c + 1) / 4 : ℕ) : ℤ))
      + (-96 + 48 * (12 * (q : ℤ) + (c : ℤ))) * (4 * (q : ℤ) + (((c + 1) / 3 : ℕ) : ℤ)) := by
  unfold kotesovecRHS
  have h1 : ((12 * q + c : ℕ) : ℤ) = 12 * (q : ℤ) + (c : ℤ) := by push_cast; ring
  have h2 : (((12 * q + c) / 2 : ℕ) : ℤ) = 6 * (q : ℤ) + ((c / 2 : ℕ) : ℤ) := by omega
  have h3 : (((12 * q + c) / 3 : ℕ) : ℤ) = 4 * (q : ℤ) + ((c / 3 : ℕ) : ℤ) := by omega
  have h4 : (((12 * q + c) / 4 : ℕ) : ℤ) = 3 * (q : ℤ) + ((c / 4 : ℕ) : ℤ) := by omega
  have h5 : (((12 * q + c + 1) / 3 : ℕ) : ℤ) = 4 * (q : ℤ) + (((c + 1) / 3 : ℕ) : ℤ) := by omega
  have h6 : (((12 * q + c + 1) / 4 : ℕ) : ℤ) = 3 * (q : ℤ) + (((c + 1) / 4 : ℕ) : ℤ) := by omega
  rw [h1, h2, h3, h4, h5, h6]

private lemma a387171_zero : a387171 0 = 0 := by
  unfold a387171
  have h0 : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
  rw [h0]
  simp

private lemma a387171_closed_form (n : ℕ) (hn : 1 ≤ n) :
    144 * (a387171 n : ℤ) = kotesovecRHS n := by
  have hsum : (a387171 n : ℤ) =
      ((paramT1 n).card : ℤ) + ((paramT2m4 n).card : ℤ) + ((paramT3 n).card : ℤ) +
      ((paramT4 n).card : ℤ) + ((paramT5 n).card : ℤ) := by
    exact_mod_cast a387171_eq_sum_cards n
  have hP3 := card_paramP3_formula n hn
  have hT1 := card_paramT1_formula n hn
  have hT2 := card_paramT2m4_formula n hn
  have hT3 : ((paramT3 n).card : ℤ) =
      (((n - 2) / 2 : ℕ) : ℤ) * (((n - 1) / 2 : ℕ) : ℤ) ^ 2 := by
    exact_mod_cast card_paramT3_formula n
  have hT4 := card_paramT4_formula n hn
  have hT5 : 2 * ((paramT5 n).card : ℤ) =
      2 * (((n - 1) / 2 : ℕ) : ℤ) ^ 2 * ((((n - 1) / 2 - 1 : ℕ) : ℤ)) +
      (((n - 1) / 2 : ℕ) : ℤ) * ((((n - 1) / 2 - 1 : ℕ) : ℤ)) +
      (if n % 2 = 0 then (((n - 1) / 2 : ℕ) : ℤ) * ((((n - 1) / 2 - 1 : ℕ) : ℤ)) else 0) := by
    have h := two_mul_card_paramT5 n
    dsimp only at h
    generalize hm : (n - 1) / 2 = m at h ⊢
    generalize hm1 : m - 1 = m1 at h ⊢
    split_ifs at h ⊢ with hev
    · have hz : (2 * (paramT5 n).card : ℤ) =
          ((2 * m * m * m1 + m * m1 + m * m1 : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at hz; linarith
    · have hz : (2 * (paramT5 n).card : ℤ) =
          ((2 * m * m * m1 + m * m1 + 0 : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at hz; linarith
  by_cases hn2 : n ≤ 2
  · interval_cases n
    · have h2 : (paramT1 1).card = 0 := by decide
      have h3 : (paramT2m4 1).card = 0 := by decide
      have h4 : (paramT3 1).card = 0 := by decide
      have h5 : (paramT4 1).card = 0 := by decide
      have h6 : (paramT5 1).card = 0 := by decide
      rw [hsum, h2, h3, h4, h5, h6]; unfold kotesovecRHS; norm_num
    · have h2 : (paramT1 2).card = 0 := by decide
      have h3 : (paramT2m4 2).card = 0 := by decide
      have h4 : (paramT3 2).card = 0 := by decide
      have h5 : (paramT4 2).card = 0 := by decide
      have h6 : (paramT5 2).card = 0 := by decide
      rw [hsum, h2, h3, h4, h5, h6]; unfold kotesovecRHS; norm_num
  · have hge3 : 3 ≤ n := by omega
    have hm_sub : ((((n - 1) / 2 - 1 : ℕ) : ℤ)) = (((n - 1) / 2 : ℕ) : ℤ) - 1 := by omega
    rw [hm_sub] at hT5
    set q : ℕ := (n - 3) / 12
    set r : ℕ := (n - 3) % 12
    have hqr : n = 12 * q + (r + 3) := by omega
    have hrlt : r < 12 := Nat.mod_lt (n - 3) (by decide)
    have hT2_144 : 144 * ((paramT2m4 n).card : ℤ) =
        12 * ((n : ℤ) - 4) * ((n : ℤ) ^ 2 - 6 * (n : ℤ) + c6Val (n % 6)) := by
      rw [hT2]; linear_combination 12 * ((n : ℤ) - 4) * hP3
    have hK : kotesovecRHS n = kotesovecRHS (12 * q + (r + 3)) := congrArg kotesovecRHS hqr
    rw [hK, kotesovecRHS_add_12_mul]
    have hn_eq : (n : ℤ) = 12 * (q : ℤ) + ((r + 3 : ℕ) : ℤ) := by omega
    have hdm1 : (((n - 1) / 2 : ℕ) : ℤ) = 6 * (q : ℤ) + (((r + 2) / 2 : ℕ) : ℤ) := by omega
    have hdm2 : (((n - 2) / 2 : ℕ) : ℤ) = 6 * (q : ℤ) + (((r + 1) / 2 : ℕ) : ℤ) := by omega
    have hm2 : n % 2 = (r + 3) % 2 := by omega
    have hm3 : n % 3 = (r + 3) % 3 := by omega
    have hm6 : n % 6 = (r + 3) % 6 := by omega
    have hm12 : n % 12 = (r + 3) % 12 := by omega
    rw [hm2, hm12] at hT1
    rw [hm6] at hT2_144
    rw [hm3] at hT4
    rw [hm2] at hT5
    rw [hdm1] at hT3 hT4 hT5
    rw [hdm2] at hT3 hT4
    rw [hn_eq] at hT1 hT2_144 hT4
    interval_cases r <;>
      (simp only [c6Val, d12Val] at hT1 hT2_144 hT4 hT5 ⊢;
       norm_num at hT1 hT2_144 hT3 hT4 hT5 ⊢;
       linear_combination 144 * hsum + hT1 + hT2_144 + 144 * hT3 + 144 * hT4 + 72 * hT5)

set_option maxHeartbeats 800000 in
private lemma kotesovecRHS_rec_aux (q r : ℕ) (hr : r < 12) :
    kotesovecRHS (12 * q + (r + 13)) + kotesovecRHS (12 * q + (r + 12))
    - kotesovecRHS (12 * q + (r + 11)) - 3 * kotesovecRHS (12 * q + (r + 10))
    - 3 * kotesovecRHS (12 * q + (r + 9)) + kotesovecRHS (12 * q + (r + 8))
    + 4 * kotesovecRHS (12 * q + (r + 7)) + 4 * kotesovecRHS (12 * q + (r + 6))
    + kotesovecRHS (12 * q + (r + 5)) - 3 * kotesovecRHS (12 * q + (r + 4))
    - 3 * kotesovecRHS (12 * q + (r + 3)) - kotesovecRHS (12 * q + (r + 2))
    + kotesovecRHS (12 * q + (r + 1)) + kotesovecRHS (12 * q + r) = 0 := by
  interval_cases r <;> (simp only [kotesovecRHS_add_12_mul]; norm_num; ring)

set_option maxHeartbeats 1200000 in
private lemma a387171_recurrence (n : ℕ) (hn : 14 ≤ n) :
    (a387171 n : ℤ) =
      -(a387171 (n - 1) : ℤ) + (a387171 (n - 2) : ℤ) + 3 * (a387171 (n - 3) : ℤ)
      + 3 * (a387171 (n - 4) : ℤ) - (a387171 (n - 5) : ℤ) - 4 * (a387171 (n - 6) : ℤ)
      - 4 * (a387171 (n - 7) : ℤ) - (a387171 (n - 8) : ℤ) + 3 * (a387171 (n - 9) : ℤ)
      + 3 * (a387171 (n - 10) : ℤ) + (a387171 (n - 11) : ℤ) - (a387171 (n - 12) : ℤ)
      - (a387171 (n - 13) : ℤ) := by
  suffices h144 :
      144 * (a387171 n : ℤ) =
        144 * (-(a387171 (n - 1) : ℤ) + (a387171 (n - 2) : ℤ) + 3 * (a387171 (n - 3) : ℤ)
        + 3 * (a387171 (n - 4) : ℤ) - (a387171 (n - 5) : ℤ) - 4 * (a387171 (n - 6) : ℤ)
        - 4 * (a387171 (n - 7) : ℤ) - (a387171 (n - 8) : ℤ) + 3 * (a387171 (n - 9) : ℤ)
        + 3 * (a387171 (n - 10) : ℤ) + (a387171 (n - 11) : ℤ) - (a387171 (n - 12) : ℤ)
        - (a387171 (n - 13) : ℤ)) by linarith
  obtain ⟨q, r, hm, hrlt⟩ : ∃ q r : ℕ, 12 * q + r = n - 13 ∧ r < 12 :=
    ⟨(n - 13) / 12, (n - 13) % 12, Nat.div_add_mod (n - 13) 12, Nat.mod_lt _ (by decide)⟩
  have hsub : ∀ k ≤ 13, 12 * q + (r + (13 - k)) = n - k := fun k hk => by omega
  have hcomb := kotesovecRHS_rec_aux q r hrlt
  rw [hsub 0 (by decide), hsub 1 (by decide), hsub 2 (by decide), hsub 3 (by decide),
    hsub 4 (by decide), hsub 5 (by decide), hsub 6 (by decide), hsub 7 (by decide),
    hsub 8 (by decide), hsub 9 (by decide), hsub 10 (by decide), hsub 11 (by decide),
    hsub 12 (by decide), hm] at hcomb
  have hcf : ∀ k ≤ 13, 144 * (a387171 (n - k) : ℤ) = kotesovecRHS (n - k) :=
    fun k hk => a387171_closed_form (n - k) (by omega)
  have h0 := hcf 0 (by decide)
  have h1 := hcf 1 (by decide)
  have h2 := hcf 2 (by decide)
  have h3 := hcf 3 (by decide)
  have h4 := hcf 4 (by decide)
  have h5 := hcf 5 (by decide)
  have h6 := hcf 6 (by decide)
  have h7 := hcf 7 (by decide)
  have h8 := hcf 8 (by decide)
  have h9 := hcf 9 (by decide)
  have h10 := hcf 10 (by decide)
  have h11 := hcf 11 (by decide)
  have h12 := hcf 12 (by decide)
  have h13 := hcf 13 (by decide)
  simp only [Nat.sub_zero] at h0 hcomb
  linear_combination h0 + h1 - h2 - 3 * h3 - 3 * h4 + h5 + 4 * h6 + 4 * h7 + h8 - 3 * h9 - 3 * h10 - h11 + h12 + h13 + hcomb

private lemma a387171_6n3 (n : ℕ) (hn : 1 ≤ n) :
    (a387171 (6 * n + 3) : ℤ) =
      (a387171 (6 * n - 3) : ℤ) - 3 * (a387171 (6 * n - 1) : ℤ)
      + 3 * (a387171 (6 * n + 1) : ℤ) + 30 := by
  have h1 := a387171_closed_form (6 * n + 3) (by omega)
  have h2 := a387171_closed_form (6 * n - 3) (by omega)
  have h3 := a387171_closed_form (6 * n - 1) (by omega)
  have h4 := a387171_closed_form (6 * n + 1) (by omega)
  set q := (n - 1) / 2
  set r := (n - 1) % 2
  have hrlt : r < 2 := Nat.mod_lt (n - 1) (by decide)
  have e1 : 6 * n + 3 = 12 * q + (6 * r + 9) := by omega
  have e2 : 6 * n - 3 = 12 * q + (6 * r + 3) := by omega
  have e3 : 6 * n - 1 = 12 * q + (6 * r + 5) := by omega
  have e4 : 6 * n + 1 = 12 * q + (6 * r + 7) := by omega
  have hcomb :
      kotesovecRHS (6 * n + 3) =
        kotesovecRHS (6 * n - 3) - 3 * kotesovecRHS (6 * n - 1)
        + 3 * kotesovecRHS (6 * n + 1) + 4320 := by
    rw [e1, e2, e3, e4]
    simp only [kotesovecRHS_add_12_mul]
    interval_cases r <;> (norm_num; ring)
  linarith

private lemma coeff_X_pow_mul_mk (f : ℕ → ℤ) (j k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℤ) ^ j * PowerSeries.mk f) =
      if j ≤ k then f (k - j) else 0 := by
  induction j generalizing k with
  | zero => simp [PowerSeries.coeff_mk]
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    cases k with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, ih k]
      simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]

private lemma a387171_gf :
    (((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 2 : PowerSeries ℤ) *
        PowerSeries.mk (fun n => (a387171 n : ℤ)) =
      PowerSeries.X ^ 4 *
        (3 + 18 * PowerSeries.X + 47 * PowerSeries.X ^ 2 + 86 * PowerSeries.X ^ 3
          + 105 * PowerSeries.X ^ 4 + 107 * PowerSeries.X ^ 5 + 77 * PowerSeries.X ^ 6
          + 45 * PowerSeries.X ^ 7 + 17 * PowerSeries.X ^ 8 + 5 * PowerSeries.X ^ 9)) := by
  let A : PowerSeries ℤ := PowerSeries.mk (fun n => (a387171 n : ℤ))
  have hP :
      ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 2 : PowerSeries ℤ) * A =
      A + PowerSeries.X ^ 1 * A - PowerSeries.X ^ 2 * A
      - PowerSeries.C 3 * (PowerSeries.X ^ 3 * A)
      - PowerSeries.C 3 * (PowerSeries.X ^ 4 * A)
      + PowerSeries.X ^ 5 * A
      + PowerSeries.C 4 * (PowerSeries.X ^ 6 * A)
      + PowerSeries.C 4 * (PowerSeries.X ^ 7 * A)
      + PowerSeries.X ^ 8 * A
      - PowerSeries.C 3 * (PowerSeries.X ^ 9 * A)
      - PowerSeries.C 3 * (PowerSeries.X ^ 10 * A)
      - PowerSeries.X ^ 11 * A + PowerSeries.X ^ 12 * A + PowerSeries.X ^ 13 * A := by
    simp only [map_ofNat]; ring
  have hQ :
      (PowerSeries.X ^ 4 *
        (3 + 18 * PowerSeries.X + 47 * PowerSeries.X ^ 2 + 86 * PowerSeries.X ^ 3
          + 105 * PowerSeries.X ^ 4 + 107 * PowerSeries.X ^ 5 + 77 * PowerSeries.X ^ 6
          + 45 * PowerSeries.X ^ 7 + 17 * PowerSeries.X ^ 8 + 5 * PowerSeries.X ^ 9) : PowerSeries ℤ) =
      PowerSeries.C 3 * PowerSeries.X ^ 4 + PowerSeries.C 18 * PowerSeries.X ^ 5
      + PowerSeries.C 47 * PowerSeries.X ^ 6 + PowerSeries.C 86 * PowerSeries.X ^ 7
      + PowerSeries.C 105 * PowerSeries.X ^ 8 + PowerSeries.C 107 * PowerSeries.X ^ 9
      + PowerSeries.C 77 * PowerSeries.X ^ 10 + PowerSeries.C 45 * PowerSeries.X ^ 11
      + PowerSeries.C 17 * PowerSeries.X ^ 12 + PowerSeries.C 5 * PowerSeries.X ^ 13 := by
    simp only [map_ofNat]; ring
  change ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) ^ 2 : PowerSeries ℤ) * A = _
  rw [hP, hQ]
  ext k
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    coeff_X_pow_mul_mk, PowerSeries.coeff_mk, A]
  by_cases hk : 14 ≤ k
  · have hrec := a387171_recurrence k hk
    have h0 : k ≠ 4 := by omega
    have h1 : k ≠ 5 := by omega
    have h2 : k ≠ 6 := by omega
    have h3 : k ≠ 7 := by omega
    have h4 : k ≠ 8 := by omega
    have h5 : k ≠ 9 := by omega
    have h6 : k ≠ 10 := by omega
    have h7 : k ≠ 11 := by omega
    have h8 : k ≠ 12 := by omega
    have h9 : k ≠ 13 := by omega
    have l1 : 1 ≤ k := by omega
    have l2 : 2 ≤ k := by omega
    have l3 : 3 ≤ k := by omega
    have l4 : 4 ≤ k := by omega
    have l5 : 5 ≤ k := by omega
    have l6 : 6 ≤ k := by omega
    have l7 : 7 ≤ k := by omega
    have l8 : 8 ≤ k := by omega
    have l9 : 9 ≤ k := by omega
    have l10 : 10 ≤ k := by omega
    have l11 : 11 ≤ k := by omega
    have l12 : 12 ≤ k := by omega
    have l13 : 13 ≤ k := by omega
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, l1, l2, l3, l4, l5, l6, l7, l8, l9,
      l10, l11, l12, l13, ↓reduceIte, mul_zero, add_zero]
    linarith
  · have hval : ∀ m : ℕ, 1 ≤ m → ∀ v : ℤ, kotesovecRHS m = 144 * v → (a387171 m : ℤ) = v := by
      intro m hm v hv; have := a387171_closed_form m hm; linarith
    have ha0 : (a387171 0 : ℤ) = 0 := by exact_mod_cast a387171_zero
    have ha1 : (a387171 1 : ℤ) = 0 := hval 1 (by omega) 0 (by decide)
    have ha2 : (a387171 2 : ℤ) = 0 := hval 2 (by omega) 0 (by decide)
    have ha3 : (a387171 3 : ℤ) = 0 := hval 3 (by omega) 0 (by decide)
    have ha4 : (a387171 4 : ℤ) = 3 := hval 4 (by omega) 3 (by decide)
    have ha5 : (a387171 5 : ℤ) = 15 := hval 5 (by omega) 15 (by decide)
    have ha6 : (a387171 6 : ℤ) = 35 := hval 6 (by omega) 35 (by decide)
    have ha7 : (a387171 7 : ℤ) = 75 := hval 7 (by omega) 75 (by decide)
    have ha8 : (a387171 8 : ℤ) = 119 := hval 8 (by omega) 119 (by decide)
    have ha9 : (a387171 9 : ℤ) = 210 := hval 9 (by omega) 210 (by decide)
    have ha10 : (a387171 10 : ℤ) = 289 := hval 10 (by omega) 289 (by decide)
    have ha11 : (a387171 11 : ℤ) = 441 := hval 11 (by omega) 441 (by decide)
    have ha12 : (a387171 12 : ℤ) = 574 := hval 12 (by omega) 574 (by decide)
    have ha13 : (a387171 13 : ℤ) = 804 := hval 13 (by omega) 804 (by decide)
    interval_cases k <;>
      (simp only [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13]; norm_num)

private lemma a387171_asymp :
    Filter.Tendsto
      (fun n : ℕ => (a387171 n : ℝ) / (85 * (n : ℝ) ^ 3 / 144))
      Filter.atTop (nhds 1) := by
  -- From closed form: |144 * a(n) - 85 * n^3| ≤ 2000 * n^2 for n ≥ 1
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |144 * (a387171 n : ℝ) - 85 * (n : ℝ) ^ 3| ≤ 2000 * (n : ℝ) ^ 2 := by
    intro n hn
    have hcf := a387171_closed_form n hn
    unfold kotesovecRHS at hcf
    have hR : 144 * (a387171 n : ℝ) =
        -720 + 1421 * (n : ℝ) - 840 * (n : ℝ) ^ 2 + 139 * (n : ℝ) ^ 3
        - 36 * ((n / 4 : ℕ) : ℝ)
        + (-144 + 96 * (n : ℝ)) * ((n / 3 : ℕ) : ℝ)
        + (-486 + 522 * (n : ℝ) - 108 * (n : ℝ) ^ 2) * ((n / 2 : ℕ) : ℝ)
        - 36 * (((n + 1) / 4 : ℕ) : ℝ)
        + (-96 + 48 * (n : ℝ)) * (((n + 1) / 3 : ℕ) : ℝ) := by
      have h' := congrArg (Int.cast : ℤ → ℝ) hcf
      push_cast at h'
      exact h'
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hd2_lo : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n / 2) + 1 := by omega
      have h' : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hd2_hi : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have : 2 * (n / 2) ≤ n := by omega
      have h' : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      linarith
    have hd3_lo : (0 : ℝ) ≤ ((n / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hd3_hi : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : n / 3 ≤ n := Nat.div_le_self _ _; exact_mod_cast this
    have hd4_lo : (0 : ℝ) ≤ ((n / 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hd4_hi : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : n / 4 ≤ n := Nat.div_le_self _ _; exact_mod_cast this
    have hdp3_lo : (0 : ℝ) ≤ (((n + 1) / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hdp3_hi : (((n + 1) / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : (n + 1) / 3 ≤ n := by omega
      exact_mod_cast this
    have hdp4_lo : (0 : ℝ) ≤ (((n + 1) / 4 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hdp4_hi : (((n + 1) / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : (n + 1) / 4 ≤ n := by omega
      exact_mod_cast this
    rw [hR, abs_le]
    constructor <;> nlinarith
  have hlow : Filter.Tendsto (fun n : ℕ => 1 - (2000 : ℝ) / (85 * (n : ℝ))) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (2000 : ℝ) / (85 * (n : ℝ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (2000 / 85 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (2000 / 85 : ℝ)
      exact h1.congr (fun n => by ring)
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - (2000 : ℝ) / (85 * (n : ℝ))) Filter.atTop (nhds ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub h0
    simpa using h1
  have hhigh : Filter.Tendsto (fun n : ℕ => 1 + (2000 : ℝ) / (85 * (n : ℝ))) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (2000 : ℝ) / (85 * (n : ℝ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (2000 / 85 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (2000 / 85 : ℝ)
      exact h1.congr (fun n => by ring)
    have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + (2000 : ℝ) / (85 * (n : ℝ))) Filter.atTop (nhds ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add h0
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hb := (abs_le.mp (hbound n hn)).1
    have hpos3 : (0 : ℝ) < 85 * (n : ℝ) ^ 3 := by positivity
    rw [show (a387171 n : ℝ) / (85 * (n : ℝ) ^ 3 / 144) =
        (144 * (a387171 n : ℝ)) / (85 * (n : ℝ) ^ 3) by ring]
    rw [le_div_iff₀ hpos3]
    have hmul : (1 - 2000 / (85 * (n : ℝ))) * (85 * (n : ℝ) ^ 3) =
        85 * (n : ℝ) ^ 3 - 2000 * (n : ℝ) ^ 2 := by field_simp
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hb := (abs_le.mp (hbound n hn)).2
    have hpos3 : (0 : ℝ) < 85 * (n : ℝ) ^ 3 := by positivity
    rw [show (a387171 n : ℝ) / (85 * (n : ℝ) ^ 3 / 144) =
        (144 * (a387171 n : ℝ)) / (85 * (n : ℝ) ^ 3) by ring]
    rw [div_le_iff₀ hpos3]
    have hmul : (1 + 2000 / (85 * (n : ℝ))) * (85 * (n : ℝ) ^ 3) =
        85 * (n : ℝ) ^ 3 + 2000 * (n : ℝ) ^ 2 := by field_simp
    linarith

end OMA_Proof_a387171

theorem OMA.solution : type_of% @OMA.S_oeis_a387171.main :=
  ⟨OMA_Proof_a387171.a387171_closed_form,
   OMA_Proof_a387171.a387171_recurrence,
   OMA_Proof_a387171.a387171_gf,
   OMA_Proof_a387171.a387171_6n3,
   OMA_Proof_a387171.a387171_asymp⟩
