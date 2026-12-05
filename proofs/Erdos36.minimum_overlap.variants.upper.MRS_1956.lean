import FormalConjectures.ErdosProblems.«36»

/-! Shorter proof of the Motzkin–Ralston–Selfridge upper bound (`≤ 2 / 5`) for Erdős Problem 36
by defining expanded blocks directly as filters of `Icc 1 (30 * b)`. -/

open Filter Finset Erdos36
open scoped Topology BigOperators

private def ones36 : Finset ℤ := {4, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 21, 22, 25}
private def zeros36 : Finset ℤ := {0, 1, 2, 3, 5, 6, 11, 13, 20, 23, 24, 26, 27, 28, 29}

private lemma wp36 : Disjoint ones36 zeros36 ∧ ones36 ∪ zeros36 = Ico 0 30 ∧ ones36.card = 15 ∧ zeros36.card = 15 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private lemma fo36 : ∀ k ∈ Icc (-29 : ℤ) 29, Overlap ones36 zeros36 k ≤ 6 := by decide +kernel

private lemma wo36 (k : ℤ) : Overlap ones36 zeros36 k ≤ 6 := by
  by_cases hk : k ∈ Icc (-29 : ℤ) 29
  · exact fo36 k hk
  have hem : ((ones36 ×ˢ zeros36).filter fun p => p.1 - p.2 = k) = ∅ := filter_eq_empty_iff.2 fun p hp hk' => by
    obtain ⟨hx, hy⟩ := mem_product.1 hp
    have h1 := mem_Ico.1 (wp36.2.1 ▸ mem_union_left _ hx)
    have h2 := mem_Ico.1 (wp36.2.1 ▸ mem_union_right _ hy)
    exact hk (mem_Icc.2 (by omega))
  simp [Overlap, product_eq_sprod, hem]

private lemma ext_ov (A B C D : Finset ℤ) (k : ℤ) :
    Overlap (A ∪ C) (B ∪ D) k ≤ Overlap A B k + C.card + D.card := by
  let cut (X Y : Finset ℤ) := (X ×ˢ Y).filter fun p => p.1 - p.2 = k
  have hsub : cut (A ∪ C) (B ∪ D) ⊆ (cut A B ∪ cut C (B ∪ D)) ∪ cut (A ∪ C) D := fun p hp => by
    obtain ⟨hm, hk⟩ := mem_filter.1 hp; obtain ⟨ha, hb⟩ := mem_product.1 hm
    rcases mem_union.1 ha with ha' | hc
    · rcases mem_union.1 hb with hb' | hd
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_product.2 ⟨ha', hb'⟩, hk⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨mem_product.2 ⟨ha, hd⟩, hk⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_product.2 ⟨hc, hb⟩, hk⟩))
  have hC : (cut C (B ∪ D)).card ≤ C.card := card_le_card_of_injOn Prod.fst
    (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1)
    fun p hp q hq h => Prod.ext h (by have := (mem_filter.1 hp).2; have := (mem_filter.1 hq).2; omega)
  have hD : (cut (A ∪ C) D).card ≤ D.card := card_le_card_of_injOn Prod.snd
    (fun p hp => (mem_product.1 (mem_filter.1 hp).1).2)
    fun p hp q hq h => Prod.ext (by have := (mem_filter.1 hp).2; have := (mem_filter.1 hq).2; omega) h
  simpa only [Overlap, product_eq_sprod] using (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left hC _)) hD))

theorem OMA.solution : type_of% @Erdos36.minimum_overlap.variants.upper.MRS_1956 := by
  have hfb {n : ℕ} (hn : 15 ≤ n) : 5 * M n ≤ 2 * n + 140 := by
    let b := n / 15; let s := n % 15; let B : ℤ := b; let S : ℤ := s
    have hb : 0 < B := by dsimp [B, b]; omega
    have hs : s < 15 := Nat.mod_lt _ (by decide)
    have hnZ : (n : ℤ) = 15 * B + S := by dsimp [B, S]; exact_mod_cast (show n = 15 * b + s by dsimp [b, s]; omega)
    let blk (X : Finset ℤ) := (Icc 1 (30 * B)).filter fun z => (z - 1) / B ∈ X
    have hmem {X : Finset ℤ} (hX : X ⊆ Ico 0 30) {z : ℤ} : z ∈ blk X ↔ (z - 1) / B ∈ X := by
      simp only [blk, mem_filter, mem_Icc, and_iff_right_iff_imp]
      intro hz; have h := mem_Ico.1 (hX hz)
      rw [Int.le_ediv_iff_mul_le hb, zero_mul] at h
      have h2 := (Int.ediv_lt_iff_lt_mul hb).1 h.2; omega
    have hcard {X : Finset ℤ} (hX : X ⊆ Ico 0 30) : (blk X).card = X.card * b := by
      have hbi : blk X = (X ×ˢ Ico 0 B).image fun p => 1 + B * p.1 + p.2 := by
        ext z; rw [hmem hX, mem_image]
        refine ⟨fun hz => ⟨((z - 1) / B, (z - 1) % B),
          mem_product.2 ⟨hz, mem_Ico.2 ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩⟩,
          by dsimp only; have := Int.emod_add_mul_ediv (z - 1) B; omega⟩, ?_⟩
        rintro ⟨⟨x, r⟩, hp, rfl⟩
        obtain ⟨hx, hr⟩ := mem_product.1 hp; have hr' := mem_Ico.1 hr
        rwa [show 1 + B * x + r - 1 = r + B * x by omega, Int.add_mul_ediv_left _ _ hb.ne',
          Int.ediv_eq_zero_of_lt hr'.1 hr'.2, zero_add]
      rw [hbi, card_image_of_injOn fun p hp q hq h => ?_, card_product, Int.card_Ico, sub_zero]
      · simp [B]
      · have hp' := mem_Ico.1 (mem_product.1 (mem_coe.1 hp)).2
        have hq' := mem_Ico.1 (mem_product.1 (mem_coe.1 hq)).2
        have h' : p.2 + B * p.1 = q.2 + B * q.1 := by omega
        have h1 := congrArg (· / B) h'; have h2 := congrArg (· % B) h'
        rw [Int.add_mul_ediv_left _ _ hb.ne', Int.add_mul_ediv_left _ _ hb.ne',
          Int.ediv_eq_zero_of_lt hp'.1 hp'.2, Int.ediv_eq_zero_of_lt hq'.1 hq'.2, zero_add, zero_add] at h1
        rw [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt hp'.1 hp'.2, Int.emod_eq_of_lt hq'.1 hq'.2] at h2
        exact Prod.ext h1 h2
    have h1sub : ones36 ⊆ Ico 0 30 := wp36.2.1 ▸ subset_union_left
    have h0sub : zeros36 ⊆ Ico 0 30 := wp36.2.1 ▸ subset_union_right
    let A := blk ones36; let C := blk zeros36
    let P := Ioc (30 * B) (30 * B + S); let Q := Ioc (30 * B + S) (30 * B + 2 * S)
    have hcP : P.card = s := by simp [P, Int.card_Ioc, show 30 * B + S - 30 * B = S by omega, S]
    have hcQ : Q.card = s := by simp [Q, Int.card_Ioc, show 30 * B + 2 * S - (30 * B + S) = S by omega, S]
    have hdisAC : Disjoint A C := disjoint_left.2 fun z h1 h2 =>
      disjoint_left.1 wp36.1 ((hmem h1sub).1 h1) ((hmem h0sub).1 h2)
    have hU : A ∪ C = Icc 1 (30 * B) := by
      ext z; rw [mem_union, hmem h1sub, hmem h0sub, ← mem_union, wp36.2.1, mem_Ico, mem_Icc,
        Int.le_ediv_iff_mul_le hb, Int.ediv_lt_iff_lt_mul hb, zero_mul]; omega
    have hPart : Disjoint (A ∪ P) (C ∪ Q) := disjoint_left.2 fun z h1 h2 => by
      rcases mem_union.1 h1 with ha | hp <;> rcases mem_union.1 h2 with hc | hq
      · exact disjoint_left.1 hdisAC ha hc
      · have := mem_Icc.1 (mem_filter.1 ha).1; have := mem_Ioc.1 hq; omega
      · have := mem_Icc.1 (mem_filter.1 hc).1; have := mem_Ioc.1 hp; omega
      · have := mem_Ioc.1 hp; have := mem_Ioc.1 hq; omega
    have hFull : (A ∪ P) ∪ (C ∪ Q) = Icc (1 : ℤ) (2 * n) := by
      ext z; rw [show (A ∪ P) ∪ (C ∪ Q) = (A ∪ C) ∪ (P ∪ Q) by ac_rfl, hU]
      simp only [P, Q, mem_union, mem_Icc, mem_Ioc]; omega
    have hEq : (A ∪ P).card = (C ∪ Q).card := by
      have hAP : Disjoint A P := disjoint_left.2 fun z ha hp => by
        have := mem_Icc.1 (mem_filter.1 ha).1; have := mem_Ioc.1 hp; omega
      have hCQ : Disjoint C Q := disjoint_left.2 fun z hc hq => by
        have := mem_Icc.1 (mem_filter.1 hc).1; have := mem_Ioc.1 hq; omega
      rw [card_union_of_disjoint hAP, card_union_of_disjoint hCQ, hcard h1sub, hcard h0sub,
        wp36.2.2.1, wp36.2.2.2, hcP, hcQ]
    have hMin : M n ≤ MaxOverlap (A ∪ P) (C ∪ Q) := Nat.sInf_le ⟨A ∪ P, C ∪ Q, hPart, hFull, hEq, rfl⟩
    have hMax : MaxOverlap (A ∪ P) (C ∪ Q) ≤ 6 * b + s + s := ciSup_le fun k => by
      refine (ext_ov A C P Q k).trans ?_
      rw [hcP, hcQ]
      have hov : Overlap A C k ≤ 6 * b := by
        let pairs := (A ×ˢ C).filter fun p => p.1 - p.2 = k
        change pairs.card ≤ 6 * b
        rw [card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => (p.1 - 1) % B) (t := Ico 0 B)
          fun _ _ => mem_Ico.2 ⟨Int.emod_nonneg _ hb.ne', Int.emod_lt_of_pos _ hb⟩]
        calc _ ≤ ∑ _r ∈ Ico 0 B, 6 := sum_le_sum fun r _ => by
              refine (card_le_card_of_injOn (fun p : ℤ × ℤ => ((p.1 - 1) / B, (p.2 - 1) / B)) ?_ ?_).trans
                (wo36 (-((r - k) / B)))
              · intro p hp
                obtain ⟨hp', hr⟩ := mem_filter.1 (mem_coe.1 hp)
                obtain ⟨hm, hk⟩ := mem_filter.1 hp'; obtain ⟨ha, hc⟩ := mem_product.1 hm
                refine mem_filter.2 ⟨mem_product.2 ⟨(hmem h1sub).1 ha, (hmem h0sub).1 hc⟩, ?_⟩
                have := Int.emod_add_mul_ediv (p.1 - 1) B
                have hR : p.2 - 1 = (r - k) + B * ((p.1 - 1) / B) := by omega
                change (p.1 - 1) / B - (p.2 - 1) / B = -((r - k) / B)
                rw [hR, Int.add_mul_ediv_left _ _ hb.ne']; omega
              · intro p hp q hq hpq
                obtain ⟨hp', hrp⟩ := mem_filter.1 (mem_coe.1 hp); obtain ⟨hq', hrq⟩ := mem_filter.1 (mem_coe.1 hq)
                have := (mem_filter.1 hp').2; have := (mem_filter.1 hq').2
                have hpE := Int.emod_add_mul_ediv (p.1 - 1) B; have hqE := Int.emod_add_mul_ediv (q.1 - 1) B
                have hD : (p.1 - 1) / B = (q.1 - 1) / B := congrArg Prod.fst hpq
                rw [hD] at hpE; exact Prod.ext (by omega) (by omega)
          _ = 6 * b := by simp [Int.card_Ico, B, Nat.mul_comm]
      omega
    have := hMin.trans hMax; omega
  have hAp : ∀ y : ℝ, 2 / 5 < y → ∀ᶠ n in atTop, MinOverlapQuotient n ≤ y := fun y hy => by
    obtain ⟨N, hN⟩ := exists_nat_gt (28 / (y - 2 / 5))
    filter_upwards [eventually_ge_atTop (max 15 N)] with n hn
    have h1 : 5 * (M n : ℝ) ≤ 2 * (n : ℝ) + 140 := by exact_mod_cast hfb ((le_max_left ..).trans hn)
    have h2 : 28 < (n : ℝ) * (y - 2 / 5) := (div_lt_iff₀ (sub_pos.2 hy)).1 (hN.trans_le (by exact_mod_cast (le_max_right ..).trans hn))
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (le_max_left ..).trans hn; omega)
    exact (div_le_iff₀ hn0).2 (by linarith)
  exact (limsup_le_iff' (IsCoboundedUnder.of_frequently_ge (Frequently.of_forall fun _ => by unfold MinOverlapQuotient; positivity))
    (isBoundedUnder_of_eventually_le (hAp 1 (by norm_num)))).2 hAp
