import OMAReductions.R_Erdos101_erdos_101_R18

open EuclideanGeometry Finset
open scoped Classical

private lemma lsymm (a b : ℝ²) : line[ℝ, a, b] = line[ℝ, b, a] := by rw [Set.pair_comm]

private lemma fib4 {S : Finset ℝ²} (s : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hg : ∀ x ∈ s, x ∈ S ∧ x ∈ L) : s.card ≤ 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := hL.2
  rw [show ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ↑(S.filter fun p => p ∈ L) by ext; simp [and_comm],
    Set.ncard_coe_finset] at h2
  exact (card_le_card fun y hy => mem_filter.mpr (hg y hy)).trans_eq h2

private lemma core {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hR : ∀ x y, R x y → R y x) (θ : ℝ) :
    ∀ k : ℕ, ∀ T : Finset α, T.card = k → ∃ T' ⊆ T,
      (((T ×ˢ T).filter fun p => R p.1 p.2).card : ℝ) ≤
        ((T' ×ˢ T').filter fun p => R p.1 p.2).card + 2 * θ * (T.card - T'.card) ∧
      ∀ v ∈ T', θ ≤ ((T'.filter fun a => R v a).card : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro T hT
    exact ⟨T, Subset.rfl, by simp, fun v hv => by simp [card_eq_zero.mp hT] at hv⟩
  | succ k ih =>
    intro T hT
    by_cases hall : ∀ v ∈ T, θ ≤ ((T.filter fun a => R v a).card : ℝ)
    · exact ⟨T, Subset.rfl, by simp, hall⟩
    push Not at hall
    obtain ⟨v, hvT, hv⟩ := hall
    have hT1 : (T.erase v).card = k := by rw [card_erase_of_mem hvT, hT]; rfl
    obtain ⟨T', hT'1, hE, hmin⟩ := ih (T.erase v) hT1
    refine ⟨T', hT'1.trans (erase_subset _ _), ?_, hmin⟩
    have hsub : (T ×ˢ T).filter (fun p => R p.1 p.2) ⊆
        ((T.erase v ×ˢ T.erase v).filter (fun p => R p.1 p.2) ∪
          (T.filter fun a => R v a).image fun a => (v, a)) ∪
          (T.filter fun a => R v a).image fun a => (a, v) := by
      rintro ⟨x, y⟩ hp
      obtain ⟨hxy, hr⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      by_cases h1 : x = v
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, h1 ▸ hr⟩, h1 ▸ rfl⟩))
      by_cases h2 : y = v
      · exact mem_union_right _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hR _ _ (h2 ▸ hr)⟩, h2 ▸ rfl⟩)
      exact mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨h1, hx⟩, mem_erase.mpr ⟨h2, hy⟩⟩, hr⟩))
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have u2 := card_union_le ((T.erase v ×ˢ T.erase v).filter fun p => R p.1 p.2)
      ((T.filter fun a => R v a).image fun a => (v, a))
    have i1 := card_image_le (s := T.filter fun a => R v a) (f := fun a => (v, a))
    have i2 := card_image_le (s := T.filter fun a => R v a) (f := fun a => (a, v))
    have keyR : (((T ×ˢ T).filter fun p => R p.1 p.2).card : ℝ) ≤
        ((T.erase v ×ˢ T.erase v).filter fun p => R p.1 p.2).card +
          2 * ((T.filter fun a => R v a).card : ℝ) := by exact_mod_cast (by omega :
      ((T ×ˢ T).filter fun p => R p.1 p.2).card ≤
        ((T.erase v ×ˢ T.erase v).filter fun p => R p.1 p.2).card + 2 * (T.filter fun a => R v a).card)
    have hTc : (T.card : ℝ) = (T.erase v).card + 1 := by rw [hT, hT1]; push_cast; ring
    nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18.H1 := by
  intro δ hδ
  refine ⟨δ ^ 3 / 128, by positivity, ⌈32 / δ⌉₊ + 1, ?_⟩
  intro S hN hL
  set n := S.card
  set L4 := linesWithPointsFor 4 (S : Set ℝ²)
  have hRs : ∀ x y : ℝ², (x ≠ y ∧ line[ℝ, x, y] ∈ L4) → (y ≠ x ∧ line[ℝ, y, x] ∈ L4) :=
    fun x y h => ⟨h.1.symm, lsymm x y ▸ h.2⟩
  have hA : δ * (n : ℝ) ^ 2 ≤ (((S ×ˢ S).filter fun ab : ℝ² × ℝ² =>
      ab.1 ≠ ab.2 ∧ line[ℝ, ab.1, ab.2] ∈ L4).card : ℝ) := by
    have h1 : L4 ⊆ ↑(((S ×ˢ S).filter fun ab : ℝ² × ℝ² =>
        ab.1 ≠ ab.2 ∧ line[ℝ, ab.1, ab.2] ∈ L4).image fun ab => line[ℝ, ab.1, ab.2]) := by
      intro L hLm
      have ⟨⟨p, hp, q, hq, hpq, he⟩, _⟩ := hLm
      rw [coe_image]
      exact ⟨(p, q), mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, hpq, he ▸ hLm⟩), he⟩
    have h2 := Set.ncard_le_ncard h1 (finite_toSet _)
    rw [Set.ncard_coe_finset] at h2
    have h2R : (L4.ncard : ℝ) ≤ (((S ×ˢ S).filter fun ab : ℝ² × ℝ² =>
        ab.1 ≠ ab.2 ∧ line[ℝ, ab.1, ab.2] ∈ L4).card : ℝ) := by exact_mod_cast h2.trans card_image_le
    linarith
  set θ : ℝ := δ * n / 4 with hθ
  obtain ⟨T, hTS, hE, hmin⟩ := core (fun x y : ℝ² => x ≠ y ∧ line[ℝ, x, y] ∈ L4) hRs θ n S rfl
  set E := (T ×ˢ T).filter fun p : ℝ² × ℝ² => p.1 ≠ p.2 ∧ line[ℝ, p.1, p.2] ∈ L4
  change (((S ×ˢ S).filter fun ab : ℝ² × ℝ² => ab.1 ≠ ab.2 ∧ line[ℝ, ab.1, ab.2] ∈ L4).card : ℝ) ≤
      E.card + 2 * θ * (n - T.card) at hE
  have hnN : (⌈32 / δ⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hN
  have hn32 : 32 ≤ δ * n := by
    have h1 : 32 / δ ≤ n := by linarith [Nat.le_ceil (32 / δ)]
    rwa [div_le_iff₀ hδ, mul_comm] at h1
  have hθ0 : 0 ≤ θ := by positivity
  have hEbig : δ * (n : ℝ) ^ 2 / 2 ≤ E.card := by
    have : 2 * θ * ((n : ℝ) - T.card) ≤ 2 * θ * n :=
      mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg T.card : (0 : ℝ) ≤ T.card)]) (by positivity)
    linarith [show 2 * θ * (n : ℝ) = δ * (n : ℝ) ^ 2 / 2 by rw [hθ]; ring]
  set Nbr : ℝ² × ℝ² → Finset ℝ² := fun e =>
    (T.filter fun x => e.1 ≠ x ∧ line[ℝ, e.1, x] ∈ L4).filter fun x =>
      line[ℝ, e.1, x] ≠ line[ℝ, e.1, e.2]
  have hBig : ∀ e ∈ E, δ * n / 8 ≤ ((Nbr e).card : ℝ) := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    have hdeg := hmin e.1 (mem_product.mp he1).1
    set F := T.filter fun x => e.1 ≠ x ∧ line[ℝ, e.1, x] ∈ L4
    have hsp := card_filter_add_card_filter_not (s := F) fun x => line[ℝ, e.1, x] ≠ line[ℝ, e.1, e.2]
    change (Nbr e).card + (F.filter fun x => ¬ line[ℝ, e.1, x] ≠ line[ℝ, e.1, e.2]).card = F.card at hsp
    have hbad : (F.filter fun x => ¬ line[ℝ, e.1, x] ≠ line[ℝ, e.1, e.2]).card ≤ 4 :=
      fib4 _ (line[ℝ, e.1, e.2]) he2.2 fun x hx => by
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        exact ⟨hTS (mem_filter.mp hx1).1, not_not.mp hx2 ▸ right_mem_affineSpan_pair ℝ _ _⟩
    have hle : (F.card : ℝ) ≤ (Nbr e).card + 4 := by exact_mod_cast (by omega : F.card ≤ (Nbr e).card + 4)
    rw [hθ] at hdeg; linarith
  have hswap : ∀ e ∈ E, e.swap ∈ E := fun ⟨b, c⟩ he => by
    obtain ⟨hp, hr⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hp).2, (mem_product.mp hp).1⟩, hRs b c hr⟩
  set P : ℝ² × ℝ² → Finset (ℝ² × ℝ² × ℝ² × ℝ²) := fun e =>
    (Nbr e ×ˢ Nbr e.swap).image fun xy => (xy.1, e.1, e.2, xy.2)
  have hPc : ∀ e, (P e).card = (Nbr e).card * (Nbr e.swap).card := fun e => by
    rw [card_image_of_injective _ fun x y h => ?_, card_product]
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.2.2
  have hdisj : (E : Set (ℝ² × ℝ²)).PairwiseDisjoint P := fun e _ e' _ hne =>
    disjoint_left.mpr fun q h1 h2 => hne <| by
      obtain ⟨_, -, rfl⟩ := mem_image.mp h1
      obtain ⟨_, -, he⟩ := mem_image.mp h2
      simp only [Prod.mk.injEq] at he
      exact Prod.ext he.2.1.symm he.2.2.1.symm
  have hsubP : E.biUnion P ⊆ (S ×ˢ S ×ˢ S ×ˢ S).filter fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ line[ℝ, a, b] ∈ L4 ∧ line[ℝ, b, c'] ∈ L4 ∧ line[ℝ, c', d] ∈ L4 ∧
        line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧ line[ℝ, b, c'] ≠ line[ℝ, c', d] := by
    intro q hq
    obtain ⟨⟨b, c⟩, he, hqe⟩ := mem_biUnion.mp hq
    obtain ⟨⟨a, d⟩, had, rfl⟩ := mem_image.mp hqe
    obtain ⟨ha, hd⟩ := mem_product.mp had
    obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
    obtain ⟨haT, hba, hbaL⟩ := mem_filter.mp ha1
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    obtain ⟨hdT, hcd, hcdL⟩ := mem_filter.mp hd1
    obtain ⟨he1, hbc, hbcL⟩ := mem_filter.mp he
    obtain ⟨hbT, hcT⟩ := mem_product.mp he1
    exact mem_filter.mpr ⟨by simp only [mem_product]; exact ⟨hTS haT, hTS hbT, hTS hcT, hTS hdT⟩,
      hba.symm, hbc, hcd, lsymm b a ▸ hbaL, hbcL, hcdL, lsymm a b ▸ ha2,
      fun h => hd2 (h.symm.trans (lsymm b c))⟩
  have hcount : (E.card : ℝ) * ((δ * n / 8) * (δ * n / 8)) ≤ ((E.biUnion P).card : ℝ) := by
    rw [card_biUnion hdisj, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he => by
      rw [hPc e, Nat.cast_mul]
      exact mul_le_mul (hBig e he) (hBig e.swap (hswap e he)) (by linarith) (Nat.cast_nonneg _)
  refine le_trans ?_ (hcount.trans (by exact_mod_cast card_le_card hsubP))
  calc δ ^ 3 / 128 * (n : ℝ) ^ 4 = (δ * (n : ℝ) ^ 2 / 2) * ((δ * n / 8) * (δ * n / 8)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hEbig (by positivity)
