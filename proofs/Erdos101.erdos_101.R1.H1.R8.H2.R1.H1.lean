import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R1

/-!
Extract separated coordinate blocks with a specified point of each line in a
common marked block. Each bad line is encoded by an incident pair whose first
coordinates occupy the same block. The second point is distinguished within
its vertical fiber by one of four labels. Pigeonholing the surviving block
patterns and their marked blocks gives the required subfamily.

This argument adapts the unmarked block extraction in PR #79066.
-/

open OMA.R_Erdos101_erdos_101_R1 (four_points line_through)

open Finset
open scoped BigOperators

private theorem blockExtraction :
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ (α β : Type) (X T : Finset α) (A : Finset β) (e : β → Finset α)
      (f : α → ℝ) (n : ℕ), N ≤ n → X.card ≤ n →
      (∀ r : ℝ, (X.filter fun x => f x = r).card ≤ 4) →
      (∀ a ∈ A, e a ⊆ X ∧ (e a).card = 4 ∧ ∃ x ∈ e a, x ∈ T) →
      (∀ a ∈ A, ∀ b ∈ A, ∀ p ∈ e a, ∀ q ∈ e a, p ≠ q → p ∈ e b → q ∈ e b → a = b) →
      δ * (n : ℝ) ^ 2 ≤ A.card →
      ∃ (Y : Fin 4 → Finset α) (k : Fin 4), (∀ i, Y i ⊆ X) ∧ Y k ⊆ T ∧
        (∀ i j, i < j → ∀ p ∈ Y i, ∀ q ∈ Y j, f p < f q) ∧
        ∃ G ⊆ A, (∀ a ∈ G, ∀ i, ∃ p ∈ Y i, p ∈ e a) ∧ ε * (n : ℝ) ^ 2 ≤ G.card := by
  classical
  intro δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (16 / δ)
  have hKpos : 0 < K := by
    by_contra! h
    have : K = 0 := by omega
    subst K
    exact (not_lt_of_ge (by positivity : (0 : ℝ) ≤ 16 / δ)) (by simpa using hK)
  refine ⟨δ / (2 * ((2 : ℝ)^K * K)), by positivity, K, ?_⟩
  intro α β X T A e f n hKn hn hf he hlinear hdense
  let F := X.image f
  let order := F.orderIsoOfFin (k := F.card) rfl
  let rank (x : α) : ℕ :=
    if h : f x ∈ F then (order.symm ⟨f x, h⟩).val else 0
  have hm {x : α} (hx : x ∈ X) : f x ∈ F := mem_image_of_mem _ hx
  have rankLt {x y : α} (hx : x ∈ X) (hy : y ∈ X) : rank x < rank y ↔ f x < f y := by
    rw [show rank x = (order.symm ⟨f x, hm hx⟩).val by simp [rank, hm hx],
      show rank y = (order.symm ⟨f y, hm hy⟩).val by simp [rank, hm hy]]
    exact order.symm.lt_iff_lt
  let fiber (r : ℝ) := X.filter fun x => f x = r
  let code (r : ℝ) (x : α) : ℕ :=
    if h : x ∈ fiber r then (Fintype.equivFin (↥(fiber r)) ⟨x, h⟩).val else 0
  have codeBound {r x} (hx : x ∈ fiber r) : code r x < 4 := by
    have h := (Fintype.equivFin (↥(fiber r)) ⟨x, hx⟩).isLt
    have hcard : Fintype.card (↥(fiber r)) ≤ 4 := by simpa only [Fintype.card_coe] using hf r
    simpa only [code, dif_pos hx] using h.trans_le hcard
  have codeInj {r x y} (hx : x ∈ fiber r) (hy : y ∈ fiber r)
      (h : code r x = code r y) : x = y := by
    simp only [code, dif_pos hx, dif_pos hy] at h
    exact congrArg Subtype.val ((Fintype.equivFin (↥(fiber r))).injective (Fin.ext h))
  have rankBound {x : α} (hx : x ∈ X) : rank x < n := by
    have h := (order.symm ⟨f x, hm hx⟩).isLt
    exact (show rank x < F.card by simpa only [rank, dif_pos (hm hx)] using h).trans_le
      (Finset.card_image_le.trans hn)
  let w := n / K + 1
  let block (x : α) := rank x / w
  have hwidth : 0 < w := by simp [w]
  have blockBound {x : α} (hx : x ∈ X) : block x < K := by
    change rank x / w < K
    apply (Nat.div_lt_iff_lt_mul hwidth).2
    apply (rankBound hx).trans_le
    dsimp [w]
    have := Nat.mod_add_div n K
    have := Nat.mod_lt n hKpos
    rw [Nat.mul_add, Nat.mul_one]
    omega
  let bad := A.filter fun a => ∃ x ∈ e a, ∃ y ∈ e a,
    x ≠ y ∧ rank x ≤ rank y ∧ block x = block y
  let good := A \ bad
  have hbad : bad.card ≤ X.card * (w * 4) := by
    have hex (a : β) (ha : a ∈ bad) :
        ∃ xy : α × α, xy.1 ∈ e a ∧ xy.2 ∈ e a ∧ xy.1 ≠ xy.2 ∧
          rank xy.1 ≤ rank xy.2 ∧ block xy.1 = block xy.2 := by
      obtain ⟨x, hx, y, hy, h⟩ := (mem_filter.mp ha).2
      exact ⟨(x,y), hx, hy, h⟩
    by_cases hbempty : bad = ∅
    · simp [hbempty]
    obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hbempty
    let pair (a : β) := if h : a ∈ bad then Classical.choose (hex a h)
      else Classical.choose (hex a₀ ha₀)
    have hp {a} (ha : a ∈ bad) : (pair a).1 ∈ e a ∧ (pair a).2 ∈ e a ∧
        (pair a).1 ≠ (pair a).2 ∧ rank (pair a).1 ≤ rank (pair a).2 ∧
          block (pair a).1 = block (pair a).2 := by
      simpa only [pair, dif_pos ha] using Classical.choose_spec (hex a ha)
    let encode (a : β) :=
      ((pair a).1, rank (pair a).2 - rank (pair a).1, code (f (pair a).2) (pair a).2)
    calc
      bad.card ≤ (X ×ˢ (range w ×ˢ range 4)).card := by
        apply card_le_card_of_injOn encode
        · intro a ha
          have hA := (mem_filter.mp ha).1
          obtain ⟨h₁, h₂, _, _, hs⟩ := hp ha
          have h₃ := Nat.mod_add_div (rank (pair a).1) w
          have h₄ := Nat.mod_add_div (rank (pair a).2) w
          have h₅ := Nat.mod_lt (rank (pair a).2) hwidth
          change rank (pair a).1 / w = rank (pair a).2 / w at hs
          rw [hs] at h₃
          exact mem_product.mpr ⟨(he a hA).1 h₁, mem_product.mpr
            ⟨mem_range.mpr (by change rank (pair a).2 - rank (pair a).1 < w; omega), mem_range.mpr (codeBound (mem_filter.mpr
              ⟨(he a hA).1 h₂, rfl⟩))⟩⟩
        · intro a ha b hb heq
          have hA := (mem_filter.mp ha).1
          have hB := (mem_filter.mp hb).1
          obtain ⟨ha₁, ha₂, ha₃, ha₄, _⟩ := hp ha
          obtain ⟨hb₁, hb₂, _, hb₄, _⟩ := hp hb
          have h₁ := congrArg Prod.fst heq
          have h₂ := congrArg (fun p : α × ℕ × ℕ => p.2.1) heq
          have h₃ := congrArg (fun p : α × ℕ × ℕ => p.2.2) heq
          change (pair a).1 = (pair b).1 at h₁
          dsimp only [encode] at h₂ h₃
          rw [h₁] at ha₄ h₂
          have hr : rank (pair a).2 = rank (pair b).2 := by omega
          have hx := (he a hA).1 ha₂
          have hy := (he b hB).1 hb₂
          have hcoord : f (pair a).2 = f (pair b).2 := by
            rcases lt_trichotomy (f (pair a).2) (f (pair b).2) with h | h | h
            · exact False.elim ((ne_of_lt ((rankLt hx hy).2 h)) hr)
            · exact h
            · exact False.elim ((ne_of_gt ((rankLt hy hx).2 h)) hr)
          have hys : (pair b).2 ∈ fiber (f (pair a).2) :=
            mem_filter.mpr ⟨hy, hcoord.symm⟩
          have hxy := codeInj (mem_filter.mpr ⟨hx, rfl⟩) hys (by rwa [← hcoord] at h₃)
          exact hlinear a hA b hB _ ha₁ _ ha₂ ha₃ (h₁ ▸ hb₁) (hxy ▸ hb₂)
      _ = X.card * (w * 4) := by simp
  have hgood : δ * (n : ℝ)^2 / 2 ≤ good.card := by
    have hpart : bad.card + good.card = A.card :=
      by
        simpa only [good, add_comm] using
          (Finset.card_sdiff_add_card_eq_card (s := bad) (t := A) (Finset.filter_subset _ _))
    have hbad' : (bad.card : ℝ) * K ≤ 8 * (n : ℝ)^2 := by
      have hwK : w * K ≤ 2 * n := by
        have h := Nat.div_mul_le_self n K
        dsimp [w]
        rw [Nat.add_mul, one_mul]
        omega
      have hc : bad.card * K ≤ 8 * n^2 := calc
        bad.card * K ≤ (X.card * (w * 4)) * K := Nat.mul_le_mul_right _ hbad
        _ = (4 * X.card) * (w * K) := by ring
        _ ≤ (4 * n) * (2 * n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hwK
        _ = 8 * n^2 := by ring
      exact_mod_cast hc
    have hδK := (div_lt_iff₀ hδ).mp hK
    have hbadhalf : (bad.card : ℝ) ≤ δ * (n : ℝ)^2 / 2 := by
      have hmult := mul_le_mul_of_nonneg_left hδK.le (Nat.cast_nonneg bad.card)
      nlinarith [mul_le_mul_of_nonneg_left hbad' hδ.le]
    have hp' : (bad.card : ℝ) + good.card = A.card := by exact_mod_cast hpart
    linarith
  have goodSub : good ⊆ A := Finset.sdiff_subset
  have blockInj {a} (ha : a ∈ good) : Set.InjOn block (e a : Set α) := by
    intro x hx y hy hxy
    have hA := goodSub ha
    by_contra hne
    have hnB := (mem_sdiff.mp ha).2
    rcases le_total (rank x) (rank y) with hlt | hlt
    · exact hnB (mem_filter.mpr ⟨hA, x, hx, y, hy, hne, hlt, hxy⟩)
    · exact hnB (mem_filter.mpr ⟨hA, y, hy, x, hx, fun h => hne h.symm, hlt, hxy.symm⟩)
  let pattern (a : β) := (e a).image block
  let mark (a : β) := if h : a ∈ A then block (Classical.choose ((he a h).2.2)) else 0
  let patterns := (range K).powerset ×ˢ range K
  let signature (a : β) := (pattern a, mark a)
  have mark_spec {a} (ha : a ∈ A) :
      ∃ x ∈ e a, x ∈ T ∧ block x = mark a := by
    have hx := Classical.choose_spec ((he a ha).2.2)
    exact ⟨_, hx.1, hx.2, by simp only [mark, dif_pos ha]⟩
  have hPatSub {a} (ha : a ∈ good) : signature a ∈ patterns := by
    apply mem_product.mpr
    constructor
    · apply mem_powerset.mpr
      intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (blockBound ((he a (goodSub ha)).1 hx))
    · obtain ⟨x, hx, _, heq⟩ := mark_spec (goodSub ha)
      apply mem_range.mpr
      change mark a < K
      exact heq ▸ blockBound ((he a (goodSub ha)).1 hx)
  have hPatCard {a} (ha : a ∈ good) : (pattern a).card = 4 :=
    (card_image_of_injOn (blockInj ha)).trans (he a (goodSub ha)).2.1
  have havg : ∃ p ∈ patterns, δ * (n : ℝ)^2 / (2 * ((2 : ℝ)^K * K)) ≤
      ((good.filter fun a => signature a = p).card : ℝ) := by
    by_contra! h
    have hn' : patterns.Nonempty := ⟨(∅, 0), mem_product.mpr ⟨mem_powerset.mpr (empty_subset _), mem_range.mpr hKpos⟩⟩
    have hs : (good.card : ℝ) = ∑ p ∈ patterns, ((good.filter fun a => signature a = p).card : ℝ) := by
      exact_mod_cast (card_eq_sum_card_fiberwise (fun a ha => hPatSub ha) :
        good.card = ∑ p ∈ patterns, (good.filter fun a => signature a = p).card)
    have hlt := sum_lt_sum_of_nonempty hn' h
    rw [← hs, sum_const, nsmul_eq_mul] at hlt
    have hp : (patterns.card : ℝ) = (2 : ℝ)^K * K := by
      exact_mod_cast (by simp [patterns] : patterns.card = 2^K * K)
    rw [hp] at hlt
    rw [show ((2 : ℝ)^K * K) * (δ * (n : ℝ)^2 / (2 * ((2 : ℝ)^K * K))) = δ * (n : ℝ)^2 / 2 by
      field_simp] at hlt
    exact (not_lt_of_ge hgood) hlt
  obtain ⟨p, hp, havg⟩ := havg
  let G := good.filter fun a => signature a = p
  have hGpos : 0 < G.card := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hKpos.trans_le hKn
    have hx : 0 < δ * (n : ℝ)^2 / (2 * ((2 : ℝ)^K * K)) := by positivity
    exact_mod_cast hx.trans_le havg
  obtain ⟨a₀, ha₀⟩ := card_pos.mp hGpos
  have hp4 : p.1.card = 4 := by
    have h := mem_filter.mp ha₀
    exact congrArg Prod.fst h.2 ▸ hPatCard h.1
  let index := p.1.orderEmbOfFin hp4
  have hmark : p.2 ∈ p.1 := by
    obtain ⟨ha, heq⟩ := mem_filter.mp ha₀
    obtain ⟨x, hx, _, hxb⟩ := mark_spec (goodSub ha)
    exact congrArg Prod.fst heq ▸ congrArg Prod.snd heq ▸ mem_image.mpr ⟨x, hx, hxb⟩
  let k : Fin 4 := (p.1.orderIsoOfFin hp4).symm ⟨p.2, hmark⟩
  have hk : index k = p.2 := congrArg Subtype.val ((p.1.orderIsoOfFin hp4).apply_symm_apply ⟨p.2, hmark⟩)
  let Y (i : Fin 4) := X.filter fun x => block x = index i ∧ (i = k → x ∈ T)
  refine ⟨Y, k, fun _ => filter_subset _ _, ?_, ?_, G,
    (filter_subset _ _).trans goodSub, ?_, ?_⟩
  · intro x hx
    exact (mem_filter.mp hx).2.2 rfl
  · intro i j hij x hx y hy
    obtain ⟨hx, hxi, _⟩ := mem_filter.mp hx
    obtain ⟨hy, hyj, _⟩ := mem_filter.mp hy
    have hb : block x < block y := hxi ▸ hyj ▸ index.strictMono hij
    apply (rankLt hx hy).1
    contrapose! hb
    exact Nat.div_le_div_right hb
  · intro a ha i
    obtain ⟨ha, heq⟩ := mem_filter.mp ha
    by_cases hik : i = k
    · subst i
      obtain ⟨x, hx, hxT, hxB⟩ := mark_spec (goodSub ha)
      have hxb : block x = index k := hxB.trans ((congrArg Prod.snd heq).trans hk.symm)
      exact ⟨x, mem_filter.mpr ⟨(he a (goodSub ha)).1 hx, hxb, fun _ => hxT⟩, hx⟩
    · have hpatt : pattern a = p.1 := congrArg Prod.fst heq
      have hi : index i ∈ pattern a := hpatt.symm ▸ Finset.orderEmbOfFin_mem p.1 hp4 i
      obtain ⟨x, hx, hxi⟩ := mem_image.mp hi
      exact ⟨x, mem_filter.mpr ⟨(he a (goodSub ha)).1 hx, hxi,
        fun he => (hik he).elim⟩, hx⟩
  · rw [div_mul_eq_mul_div]
    exact havg
open EuclideanGeometry

private theorem verticalFiberCard (S : Finset ℝ²)
    (hS : NonCollinearFor 5 (S : Set ℝ²)) (r : ℝ) :
    (S.filter fun p => p 0 = r).card ≤ 4 := by
  classical
  by_contra! h
  obtain ⟨U, hU, hUcard⟩ := Finset.exists_subset_card_eq (show 5 ≤
    (S.filter fun p => p 0 = r).card by omega)
  apply hS (U : Set ℝ²) (fun p hp => (Finset.mem_filter.mp (hU hp)).1)
    U.finite_toSet (by simpa using hUcard)
  apply (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) (U : Set ℝ²)).2
  refine ⟨!₂[r, 0], !₂[0, 1], ?_⟩
  intro p hp
  have hr := (Finset.mem_filter.mp (hU hp)).2
  refine ⟨p 1, ?_⟩
  ext i
  fin_cases i
  · change p 0 = p 1 * 0 + r
    simp [hr]
  · change p 1 = p 1 * 1 + 0
    ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R1.H1 := by
  classical
  intro δ hδ
  obtain ⟨β, hβ, N, h⟩ := blockExtraction δ hδ
  refine ⟨β, hβ, N, ?_⟩
  intro S T C hN hTS hS hC hCd
  let edge (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have he (L : AffineSubspace ℝ ℝ²) (hL : L ∈ C) :
      edge L ⊆ S ∧ (edge L).card = 4 ∧ ∃ x ∈ edge L, x ∈ T := by
    obtain ⟨hfour, p, hpT, hpL⟩ := hC L hL
    exact ⟨Finset.filter_subset _ _, four_points hfour,
      p, Finset.mem_filter.mpr ⟨hTS hpT, hpL⟩, hpT⟩
  have hlinear : ∀ L ∈ C, ∀ M ∈ C, ∀ p ∈ edge L, ∀ q ∈ edge L,
      p ≠ q → p ∈ edge M → q ∈ edge M → L = M := by
    intro L hL M hM p hp q hq hpq hpM hqM
    exact (line_through (hC L hL).1 (Finset.mem_filter.mp hp).2
      (Finset.mem_filter.mp hq).2 hpq).symm.trans
      (line_through (hC M hM).1 (Finset.mem_filter.mp hpM).2 (Finset.mem_filter.mp hqM).2 hpq)
  obtain ⟨Y, k, hY, hYT, horder, B, hBC, hhit, hdense⟩ :=
    h ℝ² (AffineSubspace ℝ ℝ²) S T C edge (fun p => p 0) S.card hN le_rfl
      (verticalFiberCard S hS) he hlinear hCd
  refine ⟨Y, k, B, hY, hYT, horder, hBC, hdense, ?_⟩
  intro L hL i
  obtain ⟨p, hp, hpL⟩ := hhit L hL i
  exact ⟨p, hp, (Finset.mem_filter.mp hpL).2⟩
