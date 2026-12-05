import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2_H2_R1

/-! Ordered-bin counting by @sn31122 (#76355), adapted in the proof for #86018.H1.
The generic shear follows DPS0340 and #88460. The three adjacent cuts use the
assembly of #88482. -/
open EuclideanGeometry Finset
open scoped Classical
namespace ThreeCuts
private theorem cut :
∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α β : Type) (V : Finset α) (x : α → ℝ) (A : Finset β) (e : β → α × α),
      N ≤ V.card → Set.InjOn x (V : Set α) → c * (V.card : ℝ)^2 ≤ A.card →
      Set.InjOn e (A : Set β) →
      (∀ a ∈ A, (e a).1 ∈ V ∧ (e a).2 ∈ V ∧ x (e a).1 < x (e a).2) →
      ∃ t : ℝ, δ * (V.card : ℝ)^2 ≤
        (A.filter fun a => x (e a).1 < t ∧ t < x (e a).2).card := by
  classical
  intro δ hδ
  let m : ℕ := Nat.ceil (8 / δ) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : (8 : ℝ) / δ ≤ (m : ℝ) := by
    have h1 : 8 / δ ≤ (Nat.ceil (8 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 / δ) : ℝ) ≤ (m : ℝ) := by
      dsimp only [m]; push_cast; linarith
    exact h1.trans h2
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h8_le : (8 : ℝ) ≤ δ * (m : ℝ) := by
    have h := (div_le_iff₀ hδ).mp hm_ge
    linarith
  let ε : ℝ := δ / (2 * (2 : ℝ) ^ m)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨ε, hε_pos, 4 * m, ?_⟩
  intro P B V u A e hN hu hdense he hEnds
  set n : ℕ := V.card with hn_def
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let rk : P → ℕ := fun p => (V.filter (fun q => u q < u p)).card
  have hrk_lt : ∀ p ∈ V, rk p < n := by
    intro p hp
    dsimp only [rk]
    rw [hn_def]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ V, ?_⟩
    intro heq
    have : p ∈ V.filter (fun q => u q < u p) := by rw [heq]; exact hp
    exact lt_irrefl (u p) (Finset.mem_filter.mp this).2
  have hrk_mono : ∀ p ∈ V, ∀ q ∈ V, u p < u q → rk p < rk q := by
    intro p hp q hq hpq
    dsimp only [rk]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, ?_⟩
    · have hxf := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxf.1, hxf.2.trans hpq⟩
    · intro heq
      have hpmem : p ∈ V.filter (fun x => u x < u q) := Finset.mem_filter.mpr ⟨hp, hpq⟩
      rw [← heq] at hpmem
      exact lt_irrefl (u p) (Finset.mem_filter.mp hpmem).2
  have hrk_lt_iff : ∀ p ∈ V, ∀ q ∈ V, rk p < rk q ↔ u p < u q := by
    intro p hp q hq
    refine ⟨fun hlt => ?_, hrk_mono p hp q hq⟩
    rcases lt_trichotomy (u p) (u q) with h | h | h
    · exact h
    · exfalso
      have hpq : p = q := hu hp hq h
      subst hpq
      exact lt_irrefl _ hlt
    · exfalso
      exact lt_asymm hlt (hrk_mono q hq p hp h)
  have hrk_inj : Set.InjOn rk (V : Set P) := by
    intro p hp q hq heq
    rcases lt_trichotomy (u p) (u q) with h | h | h
    · exact absurd heq (ne_of_lt (hrk_mono p hp q hq h))
    · exact hu hp hq h
    · exact absurd heq (ne_of_gt (hrk_mono q hq p hp h))
  let blk : P → Fin m := fun p =>
    if hp : p ∈ V then
      ⟨(rk p * m) / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr
        (by rw [Nat.mul_comm m n]; exact Nat.mul_lt_mul_of_pos_right (hrk_lt p hp) hm_pos)⟩
    else ⟨0, hm_pos⟩
  have hblk_val : ∀ p ∈ V, (blk p).val = (rk p * m) / n := by
    intro p hp
    simp [blk, hp]
  have hblk_lt_u : ∀ p ∈ V, ∀ q ∈ V, blk p < blk q → u p < u q := by
    intro p hp q hq hlt
    rw [← hrk_lt_iff p hp q hq]
    have hv : (rk p * m) / n < (rk q * m) / n := by
      simpa [Fin.lt_def, hblk_val p hp, hblk_val q hq] using hlt
    by_contra hge
    push Not at hge
    have hdiv : (rk q * m) / n ≤ (rk p * m) / n :=
      Nat.div_le_div_right (Nat.mul_le_mul_right m hge)
    omega
  let blkSet : Fin m → Finset P := fun r => V.filter (fun p => blk p = r)
  have hblk_card : ∀ r : Fin m, (blkSet r).card ≤ n / m + 1 := by
    intro r
    by_cases hne : (blkSet r).Nonempty
    · have himg_ne : ((blkSet r).image rk).Nonempty := hne.image rk
      let k0 : ℕ := ((blkSet r).image rk).min' himg_ne
      have hk0_mem : k0 ∈ (blkSet r).image rk := Finset.min'_mem _ himg_ne
      obtain ⟨p0, hp0, hrk0⟩ := Finset.mem_image.mp hk0_mem
      have hp0V : p0 ∈ V := (Finset.mem_filter.mp hp0).1
      have hp0b : (rk p0 * m) / n = r.val := by
        rw [← hblk_val p0 hp0V, (Finset.mem_filter.mp hp0).2]
      have hsub : (blkSet r).image rk ⊆ Finset.Icc k0 (k0 + n / m) := by
        intro k hk
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
        have hpV : p ∈ V := (Finset.mem_filter.mp hp).1
        have hpb : (rk p * m) / n = r.val := by
          rw [← hblk_val p hpV, (Finset.mem_filter.mp hp).2]
        have hle : k0 ≤ rk p := Finset.min'_le _ _ hk
        have hlo : r.val * n ≤ k0 * m := by
          rw [← hrk0]
          have := Nat.div_mul_le_self (rk p0 * m) n
          rw [hp0b] at this
          exact this
        have hhi : rk p * m < (r.val + 1) * n := by
          have := Nat.lt_mul_div_succ (rk p * m) hn_pos
          rw [hpb] at this
          linarith
        have hdiff : (rk p - k0) * m < n := by
          have h1 : rk p * m - k0 * m < n := by
            have : (r.val + 1) * n = r.val * n + n := by ring
            omega
          rwa [Nat.sub_mul]
        have hquot : rk p - k0 ≤ n / m := by
          have hlt' : rk p - k0 < n / m + 1 := by
            by_contra hge
            push Not at hge
            have hmul : (n / m + 1) * m ≤ (rk p - k0) * m := Nat.mul_le_mul_right m hge
            have hlt2 : n < (n / m + 1) * m := by
              have := Nat.lt_mul_div_succ n hm_pos
              linarith
            omega
          omega
        exact Finset.mem_Icc.mpr ⟨hle, by omega⟩
      have hinj_r : Set.InjOn rk (blkSet r : Set P) :=
        hrk_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ V))
      calc
        (blkSet r).card = ((blkSet r).image rk).card := (Finset.card_image_of_injOn hinj_r).symm
        _ ≤ (Finset.Icc k0 (k0 + n / m)).card := Finset.card_le_card hsub
        _ = n / m + 1 := by rw [Nat.card_Icc, Nat.add_assoc]; exact Nat.add_sub_cancel_left k0 (n / m + 1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  let pairs : Finset (P × P) := (V ×ˢ V).filter (fun z => z.1 ≠ z.2 ∧ blk z.1 = blk z.2)
  have hpairs_le : pairs.card ≤ m * (n / m + 1) ^ 2 := by
    have hsub : pairs ⊆ Finset.univ.biUnion (fun r : Fin m => blkSet r ×ˢ blkSet r) := by
      intro z hz
      have hzf := Finset.mem_filter.mp hz
      have hzp := Finset.mem_product.mp hzf.1
      refine Finset.mem_biUnion.mpr ⟨blk z.1, Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨hzp.1, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hzp.2, hzf.2.2.symm⟩
    calc
      pairs.card ≤ (Finset.univ.biUnion (fun r : Fin m => blkSet r ×ˢ blkSet r)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ r : Fin m, (blkSet r ×ˢ blkSet r).card := Finset.card_biUnion_le
      _ = ∑ r : Fin m, (blkSet r).card * (blkSet r).card := by
        refine Finset.sum_congr rfl fun r _ => Finset.card_product _ _
      _ ≤ ∑ _r : Fin m, (n / m + 1) ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [sq]
        exact Nat.mul_le_mul (hblk_card r) (hblk_card r)
      _ = m * (n / m + 1) ^ 2 := by simp
  let φ (a : B) : Finset (Fin m) := {blk (e a).1, blk (e a).2}
  let good := A.filter fun a => blk (e a).1 ≠ blk (e a).2
  let bad := A.filter fun a => ¬ blk (e a).1 ≠ blk (e a).2
  have hbad_le_pairs : bad.card ≤ pairs.card := by
    apply Finset.card_le_card_of_injOn e
    · intro a ha
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp ha
      obtain ⟨h1,h2,h3⟩ := hEnds a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1,h2⟩,fun h => h3.ne (congrArg u h),not_not.mp hb⟩
    · exact he.mono (Finset.coe_subset.mpr (Finset.filter_subset ..))
  have hbad_real : (bad.card : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
    have h1 : (bad.card : ℝ) ≤ (m : ℝ) * ((n / m : ℕ) + 1 : ℝ) ^ 2 := by
      have hnat : bad.card ≤ m * (n / m + 1) ^ 2 := hbad_le_pairs.trans hpairs_le
      exact_mod_cast hnat
    have hdiv_le : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_real_pos]
      exact_mod_cast Nat.div_mul_le_self n m
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / (4 * (m : ℝ)) := by
      rw [one_le_div (by positivity)]
      exact_mod_cast hN
    have hsum_le : ((n / m : ℕ) + 1 : ℝ) ≤ (5 / 4 : ℝ) * ((n : ℝ) / (m : ℝ)) := by
      have : (n : ℝ) / (4 * (m : ℝ)) = (1 / 4 : ℝ) * ((n : ℝ) / (m : ℝ)) := by ring
      linarith
    have hsq_le : ((n / m : ℕ) + 1 : ℝ) ^ 2 ≤ (25 / 16 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ((n / m : ℕ) + 1 : ℝ) := by positivity
      have hsq := pow_le_pow_left₀ hnn hsum_le 2
      have hring : ((5 / 4 : ℝ) * ((n : ℝ) / (m : ℝ))) ^ 2 =
          (25 / 16 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2 := by ring
      linarith
    have h2 : (m : ℝ) * ((n / m : ℕ) + 1 : ℝ) ^ 2 ≤ (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsq_le hm_real_pos.le
      have hsimp : (m : ℝ) * ((25 / 16 : ℝ) * ((n : ℝ) / (m : ℝ)) ^ 2) =
          (25 / 16 : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) := by
        field_simp [hm_real_pos.ne']
      have hnn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 / (m : ℝ) := by positivity
      have : (25 / 16 : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) ≤ (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) := by
        have : (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) = (2 : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ)) := by ring
        nlinarith
      linarith
    have h3 : (2 : ℝ) * (n : ℝ) ^ 2 / (m : ℝ) ≤ (δ / 2) * (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hm_real_pos]
      have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact h1.trans (h2.trans h3)
  have hgood_real : (δ / 2) * (n : ℝ) ^ 2 ≤ (good.card : ℝ) := by
    have hsplit : good.card + bad.card = A.card := Finset.card_filter_add_card_filter_not _
    have hsplitR : (good.card : ℝ) + (bad.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsplit
    linarith
  have hex_S : ∃ S ∈ (Finset.univ : Finset (Fin m)).powerset,
      ε * (n : ℝ) ^ 2 ≤ ((good.filter (fun L => φ L = S)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hsum_eq : ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        (good.filter (fun L => φ L = S)).card = good.card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by
        rw [Finset.filter_true_of_mem]
        intro L _
        exact Finset.mem_powerset.mpr (Finset.subset_univ _))
    have hsumR : ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        ((good.filter (fun L => φ L = S)).card : ℝ) = (good.card : ℝ) := by
      exact_mod_cast hsum_eq
    have hneP : ((Finset.univ : Finset (Fin m)).powerset).Nonempty :=
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    have hlt : ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        ((good.filter (fun L => φ L = S)).card : ℝ) <
        ∑ _S ∈ (Finset.univ : Finset (Fin m)).powerset, ε * (n : ℝ) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hneP hall
    have hcardP : ((Finset.univ : Finset (Fin m)).powerset.card : ℝ) = (2 : ℝ) ^ m := by
      rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
      push_cast; rfl
    have hrhs : ∑ _S ∈ (Finset.univ : Finset (Fin m)).powerset, ε * (n : ℝ) ^ 2 =
        (δ / 2) * (n : ℝ) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcardP]
      dsimp only [ε]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    linarith
  obtain ⟨S, _, hS_card_ge⟩ := hex_S
  have hfib_pos : 0 < (good.filter (fun L => φ L = S)).card := by
    have hposR : (0 : ℝ) < ((good.filter (fun L => φ L = S)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hS_card_ge
    exact_mod_cast hposR
  obtain ⟨L0, hL0⟩ := Finset.card_pos.mp hfib_pos
  have hL0f := Finset.mem_filter.mp hL0
  have hS_card : S.card = 2 := by
    rw [← hL0f.2]
    exact Finset.card_pair_eq_two_iff.mpr (Finset.mem_filter.mp hL0f.1).2
  let r : Fin 2 ↪o Fin m := S.orderEmbOfFin hS_card
  have hr (i : Fin 2) := S.orderEmbOfFin_mem hS_card i
  have edge (a : B) (ha : a ∈ good.filter (fun L => φ L = S)) :
      blk (e a).1 = r 0 ∧ blk (e a).2 = r 1 := by
    obtain ⟨hg,hφ⟩ := Finset.mem_filter.mp ha
    obtain ⟨hA,hne⟩ := Finset.mem_filter.mp hg
    obtain ⟨h1,h2,h3⟩ := hEnds a hA
    have hlt : blk (e a).1 < blk (e a).2 := lt_of_not_ge fun hh =>
      h3.asymm (hblk_lt_u _ h2 _ h1 (lt_of_le_of_ne hh (Ne.symm hne)))
    have rlt := r.strictMono (show (0 : Fin 2) < 1 by decide)
    have hmem (i : Fin 2) : r i = blk (e a).1 ∨ r i = blk (e a).2 := by
      have h : r i ∈ φ a := hφ.symm ▸ hr i
      simpa [φ] using h
    rcases hmem 0 with h | h <;> rcases hmem 1 with k | k
    · exact (rlt.ne (h.trans k.symm)).elim
    · exact ⟨h.symm,k.symm⟩
    · exact ((by simpa [h,k] using rlt : blk (e a).2 < blk (e a).1).asymm hlt).elim
    · exact (rlt.ne (h.trans k.symm)).elim
  let X := (blkSet (r 0)).image u
  let Y := (blkSet (r 1)).image u
  have ends := hEnds L0 (Finset.mem_filter.mp hL0f.1).1
  have nzX : X.Nonempty := ⟨_,Finset.mem_image_of_mem u (Finset.mem_filter.mpr ⟨ends.1,(edge L0 hL0).1⟩)⟩
  have nzY : Y.Nonempty := ⟨_,Finset.mem_image_of_mem u (Finset.mem_filter.mpr ⟨ends.2.1,(edge L0 hL0).2⟩)⟩
  have gap : X.max' nzX < Y.min' nzY := by
    obtain ⟨p,hp,hp'⟩ := Finset.mem_image.mp (X.max'_mem nzX)
    obtain ⟨q,hq,hq'⟩ := Finset.mem_image.mp (Y.min'_mem nzY)
    rw [← hp',← hq']
    apply hblk_lt_u _ (Finset.mem_filter.mp hp).1 _ (Finset.mem_filter.mp hq).1
    rw [(Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hq).2]
    exact r.strictMono (by decide)
  refine ⟨(X.max' nzX + Y.min' nzY)/2,hS_card_ge.trans ?_⟩
  exact_mod_cast Finset.card_le_card (show good.filter (fun L => φ L = S) ⊆ A.filter _ from by
    intro a ha
    have hA := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    have h1 := X.le_max' (u (e a).1) (Finset.mem_image_of_mem u (Finset.mem_filter.mpr ⟨(hEnds a hA).1,(edge a ha).1⟩))
    have h2 := Y.min'_le (u (e a).2) (Finset.mem_image_of_mem u (Finset.mem_filter.mpr ⟨(hEnds a hA).2.1,(edge a ha).2⟩))
    exact Finset.mem_filter.mpr ⟨hA,by linarith,by linarith⟩)

private theorem cutFamily :
  ∀ c : ℝ, 0 < c → ∃ d : ℝ, 0 < d ∧ ∃ M : ℕ,
    ∀ (α β : Type) (V : Finset α) (T : Finset β) (x : α → ℝ) (a b : β → α),
      M ≤ V.card → Set.InjOn x (V : Set α) → c * (V.card : ℝ)^2 ≤ T.card →
      (∀ q ∈ T, a q ∈ V ∧ b q ∈ V ∧ x (a q) < x (b q)) →
      Set.InjOn (fun q => (a q, b q)) (T : Set β) →
      ∃ u : ℝ, ∃ R ⊆ T, d * (V.card : ℝ)^2 ≤ R.card ∧
        ∀ q ∈ R, x (a q) < u ∧ u < x (b q) := by
  classical
  intro c hc
  obtain ⟨d, hd, M, sweep⟩ := cut c hc
  refine ⟨d, hd, M, ?_⟩
  intro α β V T x a b hN hx hdense hmem hinj
  obtain ⟨u, hu⟩ := sweep α β V x T (fun q => (a q, b q)) hN hx hdense hinj hmem
  exact ⟨u, _, Finset.filter_subset _ _, hu, fun q hq => (Finset.mem_filter.mp hq).2⟩

private lemma exists_good_shear (S : Finset ℝ²) :
    ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1 := by
  let bad : Finset ℝ := (S ×ˢ S).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hpq heq => ?_⟩
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at heq; linarith
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    have ht_eq : t = (q 0 - p 0) / (p 1 - q 1) := by
      rw [eq_div_iff hsub]
      linarith
    apply ht
    rw [ht_eq]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

private theorem orientFamily :
  ∀ (A B : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      (∀ q ∈ Q, q.1 ∈ A ∧ q.2.2.2 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ B ∧
        q.1 ≠ q.2.2.2 ∧ ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
          q.2.1 = (1-s) • q.1 + s • q.2.2.2 ∧
          q.2.2.1 = (1-t) • q.1 + t • q.2.2.2) →
      ∃ (f : ℝ² →ₗ[ℝ] ℝ) (T : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        Set.InjOn f ((A ∪ B : Finset ℝ²) : Set ℝ²) ∧ T ⊆ Q ∧
        (Q.card : ℝ) / 2 ≤ T.card ∧ ∀ q ∈ T,
          f q.1 < f q.2.1 ∧ f q.2.1 < f q.2.2.1 ∧ f q.2.2.1 < f q.2.2.2 := by
  classical
  intro A B Q geom
  let S := A ∪ B
  obtain ⟨k, hk⟩ := exists_good_shear S
  let f : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0 + k • PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1
  have inj : Set.InjOn f (S : Set ℝ²) := by
    intro p hp q hq he
    exact Classical.byContradiction (fun hn => hk p hp q hq hn he)
  let τ := ℝ² × ℝ² × ℝ² × ℝ²
  have orderQ (g : ℝ² →ₗ[ℝ] ℝ) (q : τ) (hq : q ∈ Q) (h : g q.1 < g q.2.2.2) :
      g q.1 < g q.2.1 ∧ g q.2.1 < g q.2.2.1 ∧ g q.2.2.1 < g q.2.2.2 := by
    obtain ⟨_, _, _, _, _, s, t, hs, hst, ht, ex, ey⟩ := geom q hq
    rw [ex, ey]
    simp only [map_add, map_smul, smul_eq_mul]
    constructor
    · nlinarith [mul_pos hs (sub_pos.mpr h)]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr hst) (sub_pos.mpr h)]
    · nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h)]
  let pos := Q.filter (fun q => f q.1 < f q.2.2.2)
  let negs := Q.filter (fun q => ¬ f q.1 < f q.2.2.2)
  have cards : pos.card + negs.card = Q.card := Finset.card_filter_add_card_filter_not _
  by_cases h : Q.card ≤ 2 * pos.card
  · refine ⟨f, pos, inj, Finset.filter_subset _ _, ?_, ?_⟩
    · have : (Q.card : ℝ) ≤ 2 * (pos.card : ℝ) := by exact_mod_cast h
      linarith
    · intro q hq
      exact orderQ f q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  · refine ⟨-f, negs, ?_, Finset.filter_subset _ _, ?_, ?_⟩
    · intro p hp q hq eq
      apply inj hp hq
      exact neg_injective (show -f p = -f q from eq)
    · have hn : Q.card ≤ 2 * negs.card := by omega
      have : (Q.card : ℝ) ≤ 2 * (negs.card : ℝ) := by exact_mod_cast hn
      linarith
    · intro q hq
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hq
      obtain ⟨ha, hb, _, _, hne, _⟩ := geom q hm
      have neq : f q.1 ≠ f q.2.2.2 := fun e => hne (inj (Finset.mem_union_left _ ha) (Finset.mem_union_left _ hb) e)
      apply orderQ (-f) q hm
      exact neg_lt_neg (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm neq))

private lemma pair_unique {S T : Finset ℝ²} {a b : ℝ²} (hne : a ≠ b)
    (ha : a ∈ S ∩ T) (hb : b ∈ S ∩ T) : 2 ≤ (S ∩ T).card := by
  have h : ({a,b} : Finset ℝ²) ⊆ S ∩ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hb
  simpa [Finset.card_pair hne] using Finset.card_le_card h

theorem result : OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R1.H1 := by
  intro ε hε
  obtain ⟨d, hd, M, first⟩ := cutFamily (ε / 2) (by positivity)
  obtain ⟨e, he, N, second⟩ := cutFamily d hd
  obtain ⟨δ, hδ, K, third⟩ := cutFamily e he
  refine ⟨δ, hδ, max M (max N K), ?_⟩
  intro A B Q hn disj dense geom pack
  obtain ⟨f,T,inj,sub,half,ord⟩ := orientFamily A B Q geom
  rw [← Finset.card_union_of_disjoint disj] at hn dense ⊢
  have size : ε / 2 * ((A ∪ B).card : ℝ)^2 ≤ T.card := by linarith
  let τ := ℝ² × ℝ² × ℝ² × ℝ²
  obtain ⟨u,U,su,ds,sep0⟩ := first ℝ² τ (A ∪ B) T f
    (fun q => q.1) (fun q => q.2.1) (by omega) inj size (by
      intro q h
      have g := geom q (sub h)
      have o := ord q h
      exact ⟨Finset.mem_union_left _ g.1, Finset.mem_union_right _ g.2.2.1, o.1⟩) (by
      intro q h r k eq
      obtain ⟨ea, eb⟩ := Prod.mk.inj eq
      apply pack q (sub h) r (sub k)
      apply pair_unique (a := q.1) (b := q.2.1)
      · exact fun z => (ord q h).1.ne (congrArg f z)
      · apply Finset.mem_inter.mpr
        exact ⟨by simp, by rw [ea]; simp⟩
      · apply Finset.mem_inter.mpr
        exact ⟨by simp, by rw [eb]; simp⟩)
  obtain ⟨v,W,sw,es,sep1⟩ := second ℝ² τ (A ∪ B) U f
    (fun q => q.2.1) (fun q => q.2.2.1) (by omega) inj ds (by
      intro q h
      have g := geom q (sub (su h))
      have o := ord q (su h)
      exact ⟨Finset.mem_union_right _ g.2.2.1, Finset.mem_union_right _ g.2.2.2.1, o.2.1⟩) (by
      intro q h r k eq
      obtain ⟨ea, eb⟩ := Prod.mk.inj eq
      apply pack q (sub (su h)) r (sub (su k))
      apply pair_unique (a := q.2.1) (b := q.2.2.1)
      · exact fun z => (ord q (su h)).2.1.ne (congrArg f z)
      · apply Finset.mem_inter.mpr
        exact ⟨by simp, by rw [ea]; simp⟩
      · apply Finset.mem_inter.mpr
        exact ⟨by simp, by rw [eb]; simp⟩)
  obtain ⟨w,R,sr,fs,sep2⟩ := third ℝ² τ (A ∪ B) W f
    (fun q => q.2.2.1) (fun q => q.2.2.2) (by omega) inj es (by
      intro q h
      have g := geom q (sub (su (sw h)))
      have o := ord q (su (sw h))
      exact ⟨Finset.mem_union_right _ g.2.2.2.1, Finset.mem_union_left _ g.2.1, o.2.2⟩) (by
      intro q h r k eq
      obtain ⟨ea, eb⟩ := Prod.mk.inj eq
      apply pack q (sub (su (sw h))) r (sub (su (sw k)))
      apply pair_unique (a := q.2.2.1) (b := q.2.2.2)
      · exact fun z => (ord q (su (sw h))).2.2.ne (congrArg f z)
      · apply Finset.mem_inter.mpr
        exact ⟨by simp, by rw [ea]; simp⟩
      · apply Finset.mem_inter.mpr
        exact ⟨by simp, by rw [eb]; simp⟩)
  refine ⟨f,u,v,w,R,sr.trans (sw.trans (su.trans sub)),fs,?_⟩
  intro q h
  obtain ⟨a,b⟩ := sep0 q (sw (sr h))
  obtain ⟨c,d'⟩ := sep1 q (sr h)
  exact ⟨a,b,c,d',sep2 q h⟩

end ThreeCuts

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R1.H1 := ThreeCuts.result
