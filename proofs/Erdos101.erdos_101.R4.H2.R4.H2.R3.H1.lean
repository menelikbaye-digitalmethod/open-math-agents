import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4_H2_R3

/-!
# Non-collinear triple common-neighborhood extraction via cubic tangent averaging

Given `d > 0`, pick `b = d ^ 6 / 4` and `N = ⌈20 / d ^ 6⌉₊ + 1`. Double counting the relation `R`
between `B` (`|B| ≥ d n`) and `Y` (`|Y| ≤ n`) gives `∑ w ∈ Y, cw w ≥ d ^ 2 * n ^ 2`, where
`cw w = |{p ∈ B | R p w}|`. Applying the cubic tangent inequality
`x ^ 3 ≥ 3 * a ^ 2 * x - 2 * a ^ 3` at `a = d ^ 2 * n / 2` yields
`∑ w ∈ Y, (cw w) ^ 3 ≥ (d ^ 6 / 2) * n ^ 4`. Switching the order of summation expresses this sum as
`∑ t ∈ B ×ˢ (B ×ˢ B), |{w ∈ Y | R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w}|`. Since `NonCollinearFor 5 V`
bounds the number of collinear triples in `B ×ˢ (B ×ˢ B)` by `5 * n ^ 2` (at most `4` third points
for any `u ≠ v`, plus `≤ n ^ 2` degenerate triples with `u = v`), collinear triples contribute at
most `5 * n ^ 3 ≤ (d ^ 6 / 4) * n ^ 4`. Averaging over the remaining non-collinear triples gives a
non-collinear triple `(u, v, r)` with at least `(d ^ 6 / 4) * n` common `R`-neighbors in `Y`.
-/

namespace TripleBookExtraction

open EuclideanGeometry Finset
open scoped Classical BigOperators

lemma collinear_mem_line {u v r : ℝ²} (huv : u ≠ v)
    (hcol : Collinear ℝ ({u, v, r} : Set ℝ²)) :
    r ∈ line[ℝ, u, v] := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p, dir, hs⟩ := hcol
  obtain ⟨tu, htu⟩ := hs u (by simp)
  obtain ⟨tv, htv⟩ := hs v (by simp)
  obtain ⟨tr, htr⟩ := hs r (by simp)
  have hne : tv ≠ tu := by
    intro h
    apply huv
    rw [htu, htv, h]
  have hden : tv - tu ≠ 0 := sub_ne_zero.mpr hne
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(tr - tu) / (tv - tu), ?_⟩
  ext i
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
  rw [htu, htv, htr]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hden]
  ring

lemma collinear_third_le_four {V B : Finset ℝ²} (hBV : B ⊆ V)
    (h5 : NonCollinearFor 5 (V : Set ℝ²)) {u v : ℝ²} (huv : u ≠ v) :
    (B.filter (fun r => Collinear ℝ ({u, v, r} : Set ℝ²))).card ≤ 4 := by
  let Lset : Finset ℝ² := V.filter (fun r => r ∈ line[ℝ, u, v])
  have hsub : B.filter (fun r => Collinear ℝ ({u, v, r} : Set ℝ²)) ⊆ Lset := by
    intro r hr
    obtain ⟨hrB, hcol⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hBV hrB, collinear_mem_line huv hcol⟩
  have hL_le4 : Lset.card ≤ 4 := by
    by_contra hlt
    have h5c : 5 ≤ Lset.card := by omega
    obtain ⟨A, hAL, hA5⟩ := Finset.exists_subset_card_eq h5c
    have hAcol : Collinear ℝ (A : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨u, v - u, fun x hx => ?_⟩
      have hxL : x ∈ line[ℝ, u, v] := (Finset.mem_filter.mp (hAL (Finset.mem_coe.mp hx))).2
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
      exact ⟨t, by rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub]⟩
    exact h5 (A : Set ℝ²) (Finset.coe_subset.mpr (hAL.trans (Finset.filter_subset _ _)))
      A.finite_toSet (by rw [Set.ncard_coe_finset, hA5]) hAcol
  exact (Finset.card_le_card hsub).trans hL_le4

lemma cubic_tangent_ineq (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) :
    3 * a ^ 2 * x - 2 * a ^ 3 ≤ x ^ 3 := by
  nlinarith [sq_nonneg (x - a)]

lemma pigeonhole_sum {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ) (t : ℝ)
    (hS : S.Nonempty) (hsum : (S.card : ℝ) * t ≤ ∑ x ∈ S, f x) :
    ∃ x ∈ S, t ≤ f x := by
  by_contra hno
  push Not at hno
  have hlt : ∑ x ∈ S, f x < ∑ _x ∈ S, t := Finset.sum_lt_sum_of_nonempty hS hno
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

lemma triples_card_sum (B Y : Finset ℝ²) (R : ℝ² → ℝ² → Prop) :
    ∑ w ∈ Y, ((B.filter (fun p => R p w)).card : ℝ) ^ 3 =
      ∑ t ∈ B ×ˢ (B ×ˢ B), ((Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card : ℝ) := by
  have hnat : ∑ w ∈ Y, (B.filter (fun p => R p w)).card ^ 3 =
      ∑ t ∈ B ×ˢ (B ×ˢ B), (Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card := by
    calc ∑ w ∈ Y, (B.filter (fun p => R p w)).card ^ 3
        = ∑ w ∈ Y, ((B.filter (fun p => R p w)) ×ˢ
            ((B.filter (fun p => R p w)) ×ˢ (B.filter (fun p => R p w)))).card := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.card_product, Finset.card_product]
              ring
      _ = ∑ w ∈ Y, ((B ×ˢ (B ×ˢ B)).filter (fun t => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card := by
            refine Finset.sum_congr rfl fun w _ => congrArg Finset.card ?_
            ext t
            simp only [Finset.mem_product, Finset.mem_filter]
            tauto
      _ = ∑ w ∈ Y, ∑ t ∈ B ×ˢ (B ×ˢ B),
            if R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w then 1 else 0 := by
              refine Finset.sum_congr rfl fun w _ => Finset.card_filter _ _
      _ = ∑ t ∈ B ×ˢ (B ×ˢ B), ∑ w ∈ Y,
            if R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w then 1 else 0 := Finset.sum_comm
      _ = ∑ t ∈ B ×ˢ (B ×ˢ B),
            (Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card := by
              refine Finset.sum_congr rfl fun t _ => (Finset.card_filter _ _).symm
  exact_mod_cast hnat

end TripleBookExtraction

open EuclideanGeometry Finset TripleBookExtraction
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R3.H1 := by
  intro d hd
  let b : ℝ := d ^ 6 / 4
  have hb : 0 < b := div_pos (pow_pos hd 6) (by norm_num)
  refine ⟨b, hb, Nat.ceil (20 / d ^ 6) + 1, ?_⟩
  intro V B Y R hN h5 hBV hYV hB_ge hdeg
  set n : ℕ := V.card
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hd6_pos : (0 : ℝ) < d ^ 6 := pow_pos hd 6
  have h20 : 20 ≤ d ^ 6 * (n : ℝ) := by
    have h1 : 20 / d ^ 6 ≤ (Nat.ceil (20 / d ^ 6) : ℝ) := Nat.le_ceil (20 / d ^ 6)
    have h2 : (Nat.ceil (20 / d ^ 6) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_succ _) hN)
    rw [mul_comm]
    exact (div_le_iff₀ hd6_pos).mp (h1.trans h2)
  let cw (w : ℝ²) : ℕ := (B.filter (fun p => R p w)).card
  have hsum_deg : d ^ 2 * (n : ℝ) ^ 2 ≤ ∑ w ∈ Y, (cw w : ℝ) := by
    have hnat : ∑ w ∈ Y, cw w = ∑ p ∈ B, (Y.filter (fun w => R p w)).card := by
      calc ∑ w ∈ Y, cw w
          = ∑ w ∈ Y, ∑ p ∈ B, if R p w then 1 else 0 := by
              refine Finset.sum_congr rfl fun w _ => Finset.card_filter _ _
        _ = ∑ p ∈ B, ∑ w ∈ Y, if R p w then 1 else 0 := Finset.sum_comm
        _ = ∑ p ∈ B, (Y.filter (fun w => R p w)).card := by
              refine Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm
    have hR : ∑ w ∈ Y, (cw w : ℝ) = ∑ p ∈ B, ((Y.filter (fun w => R p w)).card : ℝ) := by
      exact_mod_cast hnat
    have hlow : (B.card : ℝ) * (d * (n : ℝ)) ≤ ∑ p ∈ B, ((Y.filter (fun w => R p w)).card : ℝ) := by
      calc (B.card : ℝ) * (d * (n : ℝ))
          = ∑ _p ∈ B, (d * (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ B, ((Y.filter (fun w => R p w)).card : ℝ) :=
              Finset.sum_le_sum fun p hp => hdeg p hp
    have hmul : (d * (n : ℝ)) * (d * (n : ℝ)) ≤ (B.card : ℝ) * (d * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hB_ge (mul_nonneg hd.le hn_real_pos.le)
    nlinarith
  have hY_le : (Y.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast Finset.card_le_card hYV
  have hcube_sum : (d ^ 6 / 2) * (n : ℝ) ^ 4 ≤ ∑ w ∈ Y, (cw w : ℝ) ^ 3 := by
    let a : ℝ := d ^ 2 * (n : ℝ) / 2
    have ha : 0 ≤ a := div_nonneg (mul_nonneg (pow_nonneg hd.le 2) hn_real_pos.le) zero_le_two
    have hineq : ∑ w ∈ Y, (3 * a ^ 2 * (cw w : ℝ) - 2 * a ^ 3) ≤ ∑ w ∈ Y, (cw w : ℝ) ^ 3 :=
      Finset.sum_le_sum fun w _ => cubic_tangent_ineq (cw w : ℝ) a (Nat.cast_nonneg _) ha
    have hlin : ∑ w ∈ Y, (3 * a ^ 2 * (cw w : ℝ) - 2 * a ^ 3) =
        3 * a ^ 2 * (∑ w ∈ Y, (cw w : ℝ)) - 2 * a ^ 3 * (Y.card : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have ha_nonneg : 0 ≤ 3 * a ^ 2 := mul_nonneg (by norm_num) (sq_nonneg a)
    have h2a_nonneg : 0 ≤ 2 * a ^ 3 := mul_nonneg zero_le_two (pow_nonneg ha 3)
    have ht1 : 3 * a ^ 2 * (d ^ 2 * (n : ℝ) ^ 2) ≤ 3 * a ^ 2 * ∑ w ∈ Y, (cw w : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_deg ha_nonneg
    have ht2 : 2 * a ^ 3 * (Y.card : ℝ) ≤ 2 * a ^ 3 * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hY_le h2a_nonneg
    have hcalc : (d ^ 6 / 2) * (n : ℝ) ^ 4 =
        3 * a ^ 2 * (d ^ 2 * (n : ℝ) ^ 2) - 2 * a ^ 3 * (n : ℝ) := by
      dsimp only [a]
      ring
    linarith
  have htrip_eq : ∑ w ∈ Y, (cw w : ℝ) ^ 3 =
      ∑ t ∈ B ×ˢ (B ×ˢ B), ((Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card : ℝ) :=
    triples_card_sum B Y R
  let TriCol : Finset (ℝ² × ℝ² × ℝ²) :=
    (B ×ˢ (B ×ˢ B)).filter (fun t => Collinear ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²))
  let TriNon : Finset (ℝ² × ℝ² × ℝ²) :=
    (B ×ˢ (B ×ˢ B)).filter (fun t => ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²))
  have hB_le : B.card ≤ n := Finset.card_le_card hBV
  have hTriCol_le : TriCol.card ≤ 5 * n ^ 2 := by
    let TriSame : Finset (ℝ² × ℝ² × ℝ²) := TriCol.filter (fun t => t.1 = t.2.1)
    let TriDiff : Finset (ℝ² × ℝ² × ℝ²) := TriCol.filter (fun t => t.1 ≠ t.2.1)
    have hsplit : TriCol ⊆ TriSame ∪ TriDiff := by
      intro t ht
      by_cases h : t.1 = t.2.1
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ht, h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ht, h⟩))
    have hSame_le : TriSame.card ≤ B.card ^ 2 := by
      have hle : TriSame.card ≤ (B ×ˢ B).card := by
        refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.2)) ?_ ?_
        · intro t ht
          have htB := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).1).1
          obtain ⟨ht1, ht23⟩ := Finset.mem_product.mp htB
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ht1, (Finset.mem_product.mp ht23).2⟩)
        · intro t₁ ht₁ t₂ ht₂ hEq
          have hs₁ : t₁.1 = t₁.2.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
          have hs₂ : t₂.1 = t₂.2.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
          have h1 : t₁.1 = t₂.1 := (Prod.mk.inj hEq).1
          have h3 : t₁.2.2 = t₂.2.2 := (Prod.mk.inj hEq).2
          have h2 : t₁.2.1 = t₂.2.1 := hs₁.symm.trans (h1.trans hs₂)
          exact Prod.ext h1 (Prod.ext h2 h3)
      simpa [Finset.card_product, pow_two] using hle
    have hDiff_le : TriDiff.card ≤ 4 * B.card ^ 2 := by
      let Fiber (u v : ℝ²) : Finset (ℝ² × ℝ² × ℝ²) :=
        if _h : u ≠ v then
          (B.filter (fun r => Collinear ℝ ({u, v, r} : Set ℝ²))).image (fun r => (u, v, r))
        else ∅
      have hsubD : TriDiff ⊆ B.biUnion (fun u => B.biUnion (fun v => Fiber u v)) := by
        intro t ht
        obtain ⟨htCol, hne⟩ := Finset.mem_filter.mp ht
        obtain ⟨htB, hcol⟩ := Finset.mem_filter.mp htCol
        obtain ⟨ht1, ht23⟩ := Finset.mem_product.mp htB
        obtain ⟨ht2, ht3⟩ := Finset.mem_product.mp ht23
        refine Finset.mem_biUnion.mpr ⟨t.1, ht1, Finset.mem_biUnion.mpr ⟨t.2.1, ht2, ?_⟩⟩
        dsimp only [Fiber]
        rw [dif_pos hne]
        exact Finset.mem_image.mpr ⟨t.2.2, Finset.mem_filter.mpr ⟨ht3, hcol⟩, rfl⟩
      have hFib_le : ∀ u v : ℝ², (Fiber u v).card ≤ 4 := by
        intro u v
        dsimp only [Fiber]
        split_ifs with huv
        · exact Finset.card_image_le.trans (collinear_third_le_four hBV h5 huv)
        · simp
      calc TriDiff.card
          ≤ (B.biUnion (fun u => B.biUnion (fun v => Fiber u v))).card := Finset.card_le_card hsubD
        _ ≤ ∑ u ∈ B, (B.biUnion (fun v => Fiber u v)).card := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ B, ∑ v ∈ B, (Fiber u v).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ B, ∑ _v ∈ B, 4 :=
              Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hFib_le u v
        _ = 4 * B.card ^ 2 := by simp [Finset.sum_const]; ring
    have hcard_split : TriCol.card ≤ TriSame.card + TriDiff.card :=
      (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have hB2 : B.card ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hB_le 2
    omega
  have hTriCol_sum : ∑ t ∈ TriCol, ((Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card : ℝ) ≤
      (d ^ 6 / 4) * (n : ℝ) ^ 4 := by
    have h1 : ∑ t ∈ TriCol, ((Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card : ℝ) ≤
        ∑ _t ∈ TriCol, (n : ℝ) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have : (Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card ≤ n :=
        (Finset.card_filter_le _ _).trans (Finset.card_le_card hYV)
      exact_mod_cast this
    have h2 : ∑ _t ∈ TriCol, (n : ℝ) = (TriCol.card : ℝ) * (n : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (TriCol.card : ℝ) * (n : ℝ) ≤ 5 * (n : ℝ) ^ 3 := by
      have hc : (TriCol.card : ℝ) ≤ 5 * (n : ℝ) ^ 2 := by exact_mod_cast hTriCol_le
      nlinarith [hn_real_pos]
    have h4 : 5 * (n : ℝ) ^ 3 ≤ (d ^ 6 / 4) * (n : ℝ) ^ 4 := by
      have hn3 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := pow_nonneg hn_real_pos.le 3
      nlinarith
    linarith
  have hTriNon_sum : (d ^ 6 / 4) * (n : ℝ) ^ 4 ≤
      ∑ t ∈ TriNon, ((Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card : ℝ) := by
    have hsplit : ∑ t ∈ B ×ˢ (B ×ˢ B),
          ((Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card : ℝ) =
        ∑ t ∈ TriCol, ((Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card : ℝ) +
        ∑ t ∈ TriNon, ((Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card : ℝ) :=
      (Finset.sum_filter_add_sum_filter_not (B ×ˢ (B ×ˢ B))
        (fun t => Collinear ℝ ({t.1, t.2.1, t.2.2} : Set ℝ²)) _).symm
    linarith
  have hTriNon_ne : TriNon.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    rw [hem, Finset.sum_empty] at hTriNon_sum
    have hpos : (0 : ℝ) < (d ^ 6 / 4) * (n : ℝ) ^ 4 := mul_pos hb (pow_pos hn_real_pos 4)
    linarith
  have hTriNon_card : (TriNon.card : ℝ) ≤ (n : ℝ) ^ 3 := by
    have hnat : TriNon.card ≤ n ^ 3 := by
      calc TriNon.card ≤ (B ×ˢ (B ×ˢ B)).card := Finset.card_filter_le _ _
        _ = B.card ^ 3 := by rw [Finset.card_product, Finset.card_product]; ring
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hB_le 3
    exact_mod_cast hnat
  have hTriNon_avg : (TriNon.card : ℝ) * (b * (n : ℝ)) ≤
      ∑ t ∈ TriNon, ((Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card : ℝ) := by
    have hbn_nonneg : 0 ≤ b * (n : ℝ) := mul_nonneg hb.le hn_real_pos.le
    have h1 : (TriNon.card : ℝ) * (b * (n : ℝ)) ≤ (n : ℝ) ^ 3 * (b * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hTriNon_card hbn_nonneg
    have h2 : (n : ℝ) ^ 3 * (b * (n : ℝ)) = (d ^ 6 / 4) * (n : ℝ) ^ 4 := by
      dsimp only [b]
      ring
    linarith
  obtain ⟨t, htNon, hWt⟩ := pigeonhole_sum TriNon
    (fun t => ((Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w)).card : ℝ))
    (b * (n : ℝ)) hTriNon_ne hTriNon_avg
  obtain ⟨htB, htnc⟩ := Finset.mem_filter.mp htNon
  obtain ⟨huB, hvhrB⟩ := Finset.mem_product.mp htB
  obtain ⟨hvB, hrB⟩ := Finset.mem_product.mp hvhrB
  exact ⟨t.1, huB, t.2.1, hvB, t.2.2, hrB, htnc,
    Y.filter (fun w => R t.1 w ∧ R t.2.1 w ∧ R t.2.2 w), Finset.filter_subset _ _,
    hWt, fun w hw => (Finset.mem_filter.mp hw).2⟩
