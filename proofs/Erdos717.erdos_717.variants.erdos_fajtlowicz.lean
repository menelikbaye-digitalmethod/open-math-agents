import FormalConjectures.ErdosProblems.«717»

open SimpleGraph Finset Erdos717
open scoped Classical

theorem OMA.solution : type_of% @Erdos717.erdos_717.variants.erdos_fajtlowicz := by
  let pairs {n : ℕ} (S : Finset (Fin n)) : Finset (Sym2 (Fin n)) := S.offDiag.image (Function.uncurry Sym2.mk)
  have hcp {n : ℕ} (S : Finset (Fin n)) : (pairs S).card = S.card.choose 2 := by
    dsimp [pairs]; convert Sym2.card_image_offDiag S
  have hps {n : ℕ} (S : Finset (Fin n)) : pairs S ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := fun e he => by
    simp only [pairs, mem_image, mem_offDiag] at he; obtain ⟨⟨_, _⟩, ⟨-, -, h⟩, rfl⟩ := he; simpa using h
  have hct (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    simpa using card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  let kk (n : ℕ) : ℕ := 2 * (Nat.log 2 n + 1) + 3
  let rr (n : ℕ) : ℕ := 4 * Nat.sqrt n + 5
  have cInd {n : ℕ} (S : Finset (Fin n)) :
      (univ.filter fun G : SimpleGraph (Fin n) => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y).card ≤
        2 ^ (n.choose 2 - S.card.choose 2) := by
    rw [← card_image_of_injOn (f := fun G : SimpleGraph (Fin n) => G.edgeFinset) (fun _ _ _ _ h => edgeFinset_inj.mp h)]
    refine (card_le_card (t := ((⊤ : SimpleGraph (Fin n)).edgeFinset \ pairs S).powerset) fun s hs => ?_).trans_eq ?_
    · simp only [mem_image, mem_filter, mem_univ, true_and] at hs; obtain ⟨G, hG, rfl⟩ := hs
      refine mem_powerset.mpr fun e he => mem_sdiff.mpr ⟨edgeFinset_mono le_top he, fun hp => ?_⟩
      simp only [pairs, mem_image, mem_offDiag] at hp; obtain ⟨⟨x, y⟩, ⟨hx, hy, -⟩, rfl⟩ := hp
      exact hG x hx y hy (by simpa using he)
    · rw [card_powerset, card_sdiff_of_subset (hps S), hct, hcp]
  have cDen {n : ℕ} (S : Finset (Fin n)) (a : ℕ) :
      (univ.filter fun G : SimpleGraph (Fin n) => (pairs S \ G.edgeFinset).card ≤ a).card ≤
        (∑ j ∈ range (a + 1), (S.card.choose 2).choose j) * 2 ^ (n.choose 2 - S.card.choose 2) := by
    set E := (⊤ : SimpleGraph (Fin n)).edgeFinset; set T := pairs S
    rw [← card_image_of_injOn (f := fun G : SimpleGraph (Fin n) => G.edgeFinset) (fun _ _ _ _ h => edgeFinset_inj.mp h)]
    have hkey : ((univ.filter fun G : SimpleGraph (Fin n) => (T \ G.edgeFinset).card ≤ a).image (·.edgeFinset)).card ≤
        ((T.powerset.filter fun t => t.card ≤ a) ×ˢ (E \ T).powerset).card :=
      card_le_card_of_injOn (fun s => (T \ s, s \ T))
        (fun s hs => by
          simp only [coe_image, coe_filter, mem_univ, true_and, Set.mem_image, Set.mem_ofPred_eq] at hs
          obtain ⟨G, hG, rfl⟩ := hs
          simp only [coe_product, coe_filter, coe_powerset, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
          exact ⟨⟨mem_powerset.mpr sdiff_subset, hG⟩, sdiff_subset_sdiff (edgeFinset_mono le_top) le_rfl⟩)
        fun s _ t _ h => by
          simp only [Prod.mk.injEq] at h; ext e
          by_cases he : e ∈ T
          · have := congrArg (e ∈ ·) h.1; simp only [mem_sdiff, he, true_and, eq_iff_iff] at this; exact not_iff_not.mp this
          · simpa [mem_sdiff, he] using congrArg (e ∈ ·) h.2
    have hsub : (T.powerset.filter fun t => t.card ≤ a).card ≤ ∑ j ∈ range (a + 1), (S.card.choose 2).choose j := by
      refine (card_le_card (t := (range (a + 1)).biUnion fun j => T.powersetCard j) fun t ht => by
        simp only [mem_filter, mem_powerset] at ht
        simp only [mem_biUnion, mem_range, mem_powersetCard]; exact ⟨t.card, by omega, ht.1, rfl⟩).trans ?_
      exact card_biUnion_le.trans (le_of_eq (by simp [card_powersetCard, T, hcp]))
    refine hkey.trans ?_
    rw [card_product, card_powerset, card_sdiff_of_subset (hps S), hct, hcp]
    exact Nat.mul_le_mul_right _ hsub
  have subDen {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℕ) (hr : r ≤ cliqueSubdivisionNumber G) :
      ∃ S : Finset (Fin n), S.card = r ∧ (pairs S \ G.edgeFinset).card ≤ n := by
    have hsig : ContainsCliqueSubdivision G (cliqueSubdivisionNumber G) :=
      Nat.findGreatest_spec (m := 0) (Nat.zero_le _) ⟨⟨⟨Fin.elim0, fun a => a.elim0⟩,
        fun e => e.1.1.elim0, fun e => e.1.1.elim0, fun e => e.1.1.elim0, fun e => e.1.1.elim0⟩⟩
    obtain ⟨D⟩ := hsig
    set m := cliqueSubdivisionNumber G; set b := D.branch
    let ι : Fin r → Fin m := Fin.castLE hr
    let S : Finset (Fin n) := univ.image (b ∘ ι)
    refine ⟨S, by rw [card_image_of_injective _ (b.injective.comp (Fin.castLE_injective hr))]; simp, ?_⟩
    let P : Finset (CliqueEdge m) := univ.filter fun e => e.1.1.val < r ∧ e.1.2.val < r ∧ ¬ G.Adj (b e.1.1) (b e.1.2)
    have hint (e : CliqueEdge m) (he : e ∈ P) : (D.path e).getVert 1 ∈ walkInteriorSet (D.path e) := by
      simp only [P, mem_filter, mem_univ, true_and] at he
      have h0 : (D.path e).length ≠ 0 := fun h => (ne_of_lt e.2) (b.injective (Walk.eq_of_length_eq_zero h))
      have h1 : (D.path e).length ≠ 1 := fun h => he.2.2 (Walk.adj_of_length_eq_one h)
      refine ⟨(D.path e).getVert_mem_support 1, fun h => ?_, fun h => ?_⟩
      · have := (D.path_isPath e).getVert_injOn (show 1 ∈ {i | i ≤ (D.path e).length} by simp; omega)
          (show 0 ∈ {i | i ≤ (D.path e).length} by simp) (by rw [h, Walk.getVert_zero]); omega
      · have := (D.path_isPath e).getVert_injOn (show 1 ∈ {i | i ≤ (D.path e).length} by simp; omega)
          (show (D.path e).length ∈ {i | i ≤ (D.path e).length} by simp) (by rw [h, Walk.getVert_length]); omega
    have hP : P.card ≤ n := by
      simpa using card_le_card_of_injOn (fun e => (D.path e).getVert 1) (fun _ _ => mem_coe.mpr (mem_univ _))
        fun e he e' he' hee => by
          dsimp only at hee; by_contra hne; exact Set.disjoint_left.mp (D.interior_pairwise hne) (hint e he) (hee ▸ hint e' he')
    refine (card_le_card (t := P.image fun e => s(b e.1.1, b e.1.2)) fun z hz => ?_).trans (card_image_le.trans hP)
    obtain ⟨hz, hzG⟩ := mem_sdiff.mp hz
    simp only [pairs, mem_image, mem_offDiag] at hz; obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩ := hz
    simp only [S, mem_image, mem_univ, true_and, Function.comp_apply] at hx hy
    obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
    have hnadj : ¬ G.Adj (b (ι i)) (b (ι j)) := fun h => hzG (by simpa using h)
    rcases lt_or_gt_of_ne (show i ≠ j from fun h => hxy (by rw [h])) with h | h
    · exact mem_image.mpr ⟨⟨(ι i, ι j), by simpa [ι] using h⟩, by simp [P, ι, hnadj], rfl⟩
    · exact mem_image.mpr ⟨⟨(ι j, ι i), by simpa [ι] using h⟩,
        by simp only [P, mem_filter, mem_univ, true_and]; exact ⟨by simp [ι], by simp [ι], fun h' => hnadj h'.symm⟩, by simp [Sym2.eq_swap]⟩
  have powEv : ∀ᶠ n : ℕ in Filter.atTop, n ^ (rr n + 1) ≤ 12 ^ n := by
    have h := tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound (c := 1 / 20) (by norm_num))
    filter_upwards [h, Filter.eventually_ge_atTop 1] with n hn hn1
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx),
      abs_of_nonneg (Real.sqrt_nonneg _)] at hn
    set q := Real.sqrt (n : ℝ)
    have hq2 : q ^ 2 = n := Real.sq_sqrt (by linarith)
    have hq1 : 1 ≤ q := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx
    have hs : (Nat.sqrt n : ℝ) ≤ q := Real.nat_sqrt_le_real_sqrt
    have hl2 := Real.log_two_gt_d9
    have hl12 : Real.log 2 ≤ Real.log 12 := Real.log_le_log (by norm_num) (by norm_num)
    have key : ((rr n + 1 : ℕ) : ℝ) * Real.log n ≤ (n : ℝ) * Real.log 12 := by
      have hr : ((rr n + 1 : ℕ) : ℝ) ≤ 4 * q + 6 := by dsimp [rr]; push_cast; linarith
      calc _ ≤ (4 * q + 6) * (1 / 20 * q) := mul_le_mul hr hn (Real.log_nonneg hx) (by positivity)
        _ ≤ (n : ℝ) * Real.log 2 := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hl12 (by linarith)
    have hR : (n : ℝ) ^ (rr n + 1) ≤ (12 : ℝ) ^ n := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]; exact_mod_cast key
    exact_mod_cast hR
  refine ⟨1 / 100, by norm_num, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat 2) (Filter.Eventually.of_forall fun _ => by positivity) ?_⟩
  filter_upwards [powEv, Filter.eventually_ge_atTop 8] with n hp hn
  set P : SimpleGraph (Fin n) → Prop := fun G =>
    ¬ ((1 / 100 : ℝ) * (Real.sqrt n / Real.log n) * (cliqueSubdivisionNumber G : ℝ) < (G.chromaticNumber.toNat : ℝ))
  have hgood (G : SimpleGraph (Fin n)) (h1 : ∀ S : Finset (Fin n), S.card = kk n → ¬ ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
      (h2 : ∀ S : Finset (Fin n), S.card = rr n → ¬ (pairs S \ G.edgeFinset).card ≤ n) : ¬ P G := by
    dsimp [P]; push Not
    have hχ : n ≤ (kk n - 1) * G.chromaticNumber.toNat := by
      obtain ⟨C⟩ := colorable_chromaticNumber_of_fintype G
      simpa using card_le_mul_card_image_of_maps_to (s := (univ : Finset (Fin n)))
        (t := (univ : Finset (Fin G.chromaticNumber.toNat))) (f := C) (fun _ _ => mem_univ _) (kk n - 1) fun c _ => by
          by_contra hc; push Not at hc
          obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (s := univ.filter fun a => C a = c) (n := kk n) (by omega)
          exact h1 T hTc fun x hx y hy hxy => C.valid hxy ((mem_filter.mp (hT hx)).2.trans (mem_filter.mp (hT hy)).2.symm)
    have hσ : cliqueSubdivisionNumber G ≤ 4 * Nat.sqrt n + 4 := by
      by_contra hc; push Not at hc; obtain ⟨S, hS, hS'⟩ := subDen G (rr n) (by dsimp [rr]; omega); exact h2 S hS hS'
    have hx : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have hl2 := Real.log_two_gt_d9
    have hlog8 : (2 : ℝ) ≤ Real.log n := by
      have := Real.log_le_log (by norm_num) hx
      have h8 : Real.log 8 = 3 * Real.log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith
    have hL : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
      have := Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0) : (2 : ℝ) ^ Nat.log 2 n ≤ n)
      rwa [Real.log_pow] at this
    have hkb : ((kk n - 1 : ℕ) : ℝ) ≤ 5 * Real.log n := by
      rw [show kk n - 1 = 2 * Nat.log 2 n + 4 by dsimp [kk]; omega]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
    set ℓ := Real.log (n : ℝ); set χ : ℝ := (G.chromaticNumber.toNat : ℝ); set q := Real.sqrt (n : ℝ)
    have hχ2 : (n : ℝ) ≤ 5 * ℓ * χ := (by dsimp [χ]; exact_mod_cast hχ : (n : ℝ) ≤ ((kk n - 1 : ℕ) : ℝ) * χ).trans
      (mul_le_mul_of_nonneg_right hkb (by positivity))
    have hq2 : q ^ 2 = n := Real.sq_sqrt (by linarith)
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq1 : 1 ≤ q := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hs : (Nat.sqrt n : ℝ) ≤ q := Real.nat_sqrt_le_real_sqrt
    have hσr : (cliqueSubdivisionNumber G : ℝ) ≤ 4 * q + 4 := by
      have : (cliqueSubdivisionNumber G : ℝ) ≤ 4 * (Nat.sqrt n : ℝ) + 4 := by exact_mod_cast hσ
      linarith
    rw [show (1 / 100 : ℝ) * (q / ℓ) * (cliqueSubdivisionNumber G : ℝ) = q * (cliqueSubdivisionNumber G : ℝ) / (100 * ℓ) by field_simp,
      div_lt_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hσr hq0
    nlinarith
  have hsub : univ.filter P ⊆
      ((powersetCard (kk n) univ).biUnion fun S => univ.filter fun G : SimpleGraph (Fin n) => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∪
      ((powersetCard (rr n) univ).biUnion fun S => univ.filter fun G : SimpleGraph (Fin n) => (pairs S \ G.edgeFinset).card ≤ n) := by
    intro G hG; simp only [mem_filter, mem_univ, true_and] at hG; by_contra hc
    simp only [mem_union, mem_biUnion, mem_powersetCard, subset_univ, true_and, mem_filter, mem_univ, not_or, not_exists, not_and] at hc
    exact hgood G hc.1 hc.2 hG
  have hcard : Nat.card {G : SimpleGraph (Fin n) // P G} ≤
      n.choose (kk n) * 2 ^ (n.choose 2 - (kk n).choose 2) +
      n.choose (rr n) * ((∑ j ∈ range (n + 1), ((rr n).choose 2).choose j) * 2 ^ (n.choose 2 - (rr n).choose 2)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 2 ^ (n.choose 2 - (kk n).choose 2))
        fun S hS => by have := cInd S; rwa [(mem_powersetCard.mp hS).2] at this).trans_eq ?_)
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
    · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => (∑ j ∈ range (n + 1), ((rr n).choose 2).choose j) * 2 ^ (n.choose 2 - (rr n).choose 2))
        fun S hS => by have := cDen S n; rwa [(mem_powersetCard.mp hS).2] at this).trans_eq ?_)
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  have t1 : n * (n.choose (kk n) * 2 ^ (n.choose 2 - (kk n).choose 2)) ≤ 2 ^ n.choose 2 := by
    by_cases hk : n < kk n
    · simp [Nat.choose_eq_zero_of_lt hk]
    push Not at hk
    have hc : (kk n).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hk
    have hL : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hck : (kk n).choose 2 = kk n * (Nat.log 2 n + 2) := by
      rw [Nat.choose_two_right, show kk n - 1 = 2 * (Nat.log 2 n + 2) by dsimp [kk]; omega,
        show kk n * (2 * (Nat.log 2 n + 2)) = 2 * (kk n * (Nat.log 2 n + 2)) by ring]
      exact Nat.mul_div_cancel_left _ (by decide)
    have key : n * n.choose (kk n) ≤ 2 ^ (kk n).choose 2 := calc
      _ ≤ 2 ^ kk n * n ^ kk n := Nat.mul_le_mul (hL.le.trans (Nat.pow_le_pow_right (by decide) (by dsimp [kk]; omega))) (Nat.choose_le_pow n (kk n))
      _ = (2 * n) ^ kk n := by rw [mul_pow]
      _ ≤ (2 ^ (Nat.log 2 n + 2)) ^ kk n := Nat.pow_le_pow_left (by rw [pow_succ]; linarith) _
      _ = _ := by rw [hck, ← pow_mul, mul_comm]
    calc _ = (n * n.choose (kk n)) * 2 ^ (n.choose 2 - (kk n).choose 2) := by ring
      _ ≤ 2 ^ (kk n).choose 2 * 2 ^ (n.choose 2 - (kk n).choose 2) := Nat.mul_le_mul_right _ key
      _ = _ := by rw [← pow_add]; congr 1; omega
  have t2 : n * (n.choose (rr n) * ((∑ j ∈ range (n + 1), ((rr n).choose 2).choose j) * 2 ^ (n.choose 2 - (rr n).choose 2))) ≤ 2 ^ n.choose 2 := by
    by_cases hk : n < rr n
    · simp [Nat.choose_eq_zero_of_lt hk]
    push Not at hk
    have h8 : 8 * n ≤ (rr n).choose 2 := by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide)]
      have h := Nat.lt_succ_sqrt n; rw [show rr n - 1 = 4 * Nat.sqrt n + 4 from rfl]; dsimp [rr]; nlinarith
    have hc : (rr n).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hk
    set M := (rr n).choose 2; set A := ∑ j ∈ range (n + 1), M.choose j
    have hA : A * 8 ^ (M - n) ≤ 9 ^ M := by
      have h9 : (9 : ℕ) ^ M = ∑ j ∈ range (M + 1), 1 ^ j * 8 ^ (M - j) * M.choose j := by
        rw [show (9 : ℕ) = 1 + 8 by rfl, add_pow]; simp only [Nat.cast_id]
      rw [h9, sum_mul]
      refine (sum_le_sum fun j hj => ?_).trans (sum_le_sum_of_subset (range_subset_range.mpr (by omega)))
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [one_pow, one_mul, mul_comm]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hj' M))
    have h1 : n * n.choose (rr n) ≤ n ^ (rr n + 1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
    have key : n * n.choose (rr n) * A ≤ 2 ^ M := by
      refine Nat.le_of_mul_le_mul_right (c := 8 ^ M) ?_ (by positivity)
      have e8 : 8 ^ M = 8 ^ (M - n) * 8 ^ n := by rw [← pow_add]; congr 1; omega
      have e9 : 9 ^ M = (9 ^ 8) ^ n * 9 ^ (M - 8 * n) := by rw [← pow_mul, ← pow_add]; congr 1; omega
      have e16 : 2 ^ M * 8 ^ M = (16 ^ 8) ^ n * 16 ^ (M - 8 * n) := by rw [← mul_pow, ← pow_mul, ← pow_add]; congr 1; omega
      calc _ = n * n.choose (rr n) * (A * 8 ^ (M - n)) * 8 ^ n := by rw [e8]; ring
        _ ≤ 12 ^ n * 9 ^ M * 8 ^ n := Nat.mul_le_mul (Nat.mul_le_mul (h1.trans hp) hA) le_rfl
        _ = (12 * 8 * 9 ^ 8) ^ n * 9 ^ (M - 8 * n) := by rw [e9, mul_pow, mul_pow]; ring
        _ ≤ (16 ^ 8) ^ n * 16 ^ (M - 8 * n) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) n) (Nat.pow_le_pow_left (by decide) _)
        _ = _ := e16.symm
    calc _ = (n * n.choose (rr n) * A) * 2 ^ (n.choose 2 - M) := by ring
      _ ≤ 2 ^ M * 2 ^ (n.choose 2 - M) := Nat.mul_le_mul_right _ key
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hnat : Nat.card {G : SimpleGraph (Fin n) // P G} * n ≤ 2 * 2 ^ n.choose 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)]
  exact_mod_cast hnat
