import FormalConjectures.ErdosProblems.«626»

/-!
Odd case `m = 2k+1`, `D = ⌈n ^ (1/(k+1))⌉`. Colour `T` by strong induction: a vertex with at most
`D + k` neighbours in `T` is recoloured greedily; otherwise the endpoints of the length-`k` paths
to a fixed vertex form an independent set of size `D ^ k` that gets one new colour.
Reused from the incumbent (credit @senamakel): the overall peeling argument, the layer of path
endpoints and its growth/independence via uniqueness of short paths, the choice of `D`, and the
final real estimate with `n ^ ε`. New: Mathlib's `exists_isCycle_length_le_add_of_ne` replaces the
two-paths lemma, slack `D + k` replaces the at-most-one-back-neighbour argument, a single induction
with colour bound `D + k + |T| / D ^ k`, and no restricted graph.
-/

open SimpleGraph Filter

lemma key {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k D : ℕ) (hD : 0 < D)
    (hg : ((2 * k + 1 : ℕ) : ℕ∞) < G.egirth) (T : Finset V) :
    ∃ c : V → ℕ, (∀ x, c x ≤ D + k + T.card / D ^ k) ∧
      ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c x ≠ c y := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  by_cases hsp : ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ D + k
  · obtain ⟨v, hv, hdv⟩ := hsp
    obtain ⟨c, hc1, hc2⟩ := ih _ (Finset.erase_ssubset hv)
    obtain ⟨col, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (((Finset.card_image_le (f := c)).trans hdv).trans_lt
        (by simp : D + k < (Finset.range (D + k + 1)).card))
    have : (T.erase v).card / D ^ k ≤ T.card / D ^ k := Nat.div_le_div_right Finset.card_erase_le
    refine ⟨fun x => if x = v then col else c x, fun x => ?_, fun x hx y hy h => ?_⟩ <;> dsimp only <;> split_ifs <;> grind [Adj.symm, Adj.ne]
  · simp only [not_exists, not_and, not_le] at hsp
    rcases T.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨0, by simp, by simp⟩
    obtain ⟨I, hIT, hIc, hI⟩ : ∃ I ⊆ T, D ^ k ≤ I.card ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
      have hu : ∀ x (P Q : G.Walk x v), P.IsPath → Q.IsPath →
          P.length + Q.length ≤ 2 * k + 1 → P = Q := by
        intro x P Q hP hQ hl
        by_contra hne
        obtain ⟨w, -, -, c, hc, hcl⟩ := hP.exists_isCycle_length_le_add_of_ne hQ hne
        have : 2 * k + 1 < c.length := by exact_mod_cast hg.trans_le (egirth_le_length hc)
        omega
      let S (j : ℕ) := T.filter fun x => ∃ p : G.Walk x v, p.IsPath ∧ p.length = j
      have size : ∀ j ≤ k, D ^ j ≤ (S j).card := by
        intro j hj
        induction j with
        | zero => exact Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, .nil, .nil, rfl⟩⟩
        | succ j ih =>
        let E (x : V) := T.filter fun y =>
          G.Adj x y ∧ ∃ p : G.Walk x v, p.IsPath ∧ p.length = j ∧ y ∉ p.support
        calc D ^ (j + 1) ≤ (S j).card • D := by
              rw [pow_succ, smul_eq_mul]; exact Nat.mul_le_mul_right D (ih (by omega))
        _ ≤ ∑ x ∈ S j, (E x).card := Finset.card_nsmul_le_sum _ _ _ fun x hx => by
          obtain ⟨hxT, p, hp, hl⟩ := Finset.mem_filter.1 hx
          have h1 := hsp x hxT
          have h2 := Finset.le_card_sdiff p.support.toFinset (T.filter (G.Adj x))
          have h3 : p.support.toFinset.card ≤ j + 1 :=
            (List.toFinset_card_le _).trans (by simp [hl])
          have h4 : (T.filter (G.Adj x) \ p.support.toFinset).card ≤ (E x).card :=
            Finset.card_le_card fun y hy => by
              simp only [Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset] at hy
              exact Finset.mem_filter.2 ⟨hy.1.1, hy.1.2, p, hp, hl, hy.2⟩
          omega
        _ = ((S j).biUnion E).card := (Finset.card_biUnion fun a _ b _ hab =>
          Finset.disjoint_left.2 fun y ha hb => hab (by
            simp only [E, Finset.mem_filter] at ha hb
            obtain ⟨-, hay, pa, hpa, hla, hya⟩ := ha
            obtain ⟨-, hby, pb, hpb, hlb, hyb⟩ := hb
            exact (Walk.cons.inj (hu _ (.cons hay.symm pa) (.cons hby.symm pb) (hpa.cons hya)
              (hpb.cons hyb) (by simp only [Walk.length_cons, hla, hlb]; omega))).1)).symm
        _ ≤ _ := Finset.card_le_card fun y hy => by
          simp only [Finset.mem_biUnion, E, Finset.mem_filter] at hy
          obtain ⟨x, -, hyT, hxy, p, hp, hl, hyp⟩ := hy
          exact Finset.mem_filter.2 ⟨hyT, .cons hxy.symm p, hp.cons hyp, by simp [hl]⟩
      refine ⟨S k, Finset.filter_subset _ _, size k le_rfl, fun x hx y hy h => ?_⟩
      obtain ⟨-, px, hpx, hlx⟩ := Finset.mem_filter.1 hx
      obtain ⟨-, py, hpy, hly⟩ := Finset.mem_filter.1 hy
      by_cases hxy : x ∈ py.support
      · have h1 := Walk.length_dropUntil_lt_length hxy h.ne
        have := congrArg Walk.length (hu _ _ _ (hpy.dropUntil hxy) hpx (by omega))
        omega
      · have := congrArg Walk.length
          (hu _ _ _ (hpy.cons hxy (h := h)) hpx (by simp only [Walk.length_cons]; omega))
        simp only [Walk.length_cons] at this
        omega
    obtain ⟨c, hc1, hc2⟩ :=
      ih _ (Finset.sdiff_ssubset hIT (Finset.card_pos.1 ((pow_pos hD k).trans_le hIc)))
    have h3 := Finset.card_sdiff_add_card_eq_card hIT
    have h4 : (T \ I).card / D ^ k + 1 ≤ T.card / D ^ k := by
      rw [← Nat.add_div_right _ (pow_pos hD k)]
      exact Nat.div_le_div_right (by omega)
    refine ⟨fun x => if x ∈ I then D + k + T.card / D ^ k else c x, fun x => ?_,
      fun x hx y hy h => ?_⟩ <;> dsimp only <;> split_ifs <;> grind

theorem OMA.solution : type_of% @Erdos626.erdos_626.variants.h_upper_odd := by
  intro m hm ε hε
  obtain ⟨k, rfl⟩ := hm
  have hev : ∀ᶠ n : ℕ in atTop, (k + 5 : ℝ) ≤ (n : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hexp : (2 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ := by
    push_cast; field_simp; ring
  rw [hexp, Real.rpow_add (by positivity)]
  set a := (n : ℝ) ^ ((k + 1 : ℕ) : ℝ)⁻¹
  have ha : 1 ≤ a := Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)
  have hD : n ≤ ⌈a⌉₊ ^ (k + 1) := by
    have := pow_le_pow_left₀ (by linarith) (Nat.le_ceil a) (k + 1)
    rw [Real.rpow_inv_natCast_pow n.cast_nonneg (by omega)] at this
    exact_mod_cast this
  have hh : Erdos626.h (2 * k + 1) n ≤ 2 * ⌈a⌉₊ + k + 1 := csSup_le' <| by
    rintro c ⟨G, hG, hc⟩
    obtain ⟨col, h1, h2⟩ := key G k ⌈a⌉₊ (Nat.ceil_pos.2 (by linarith)) hG Finset.univ
    have : n / ⌈a⌉₊ ^ k ≤ ⌈a⌉₊ := Nat.div_le_of_le_mul (by rw [← pow_succ]; exact hD)
    have := ((colorable_iff_exists_bdd_nat_coloring (2 * ⌈a⌉₊ + k + 1)).2
      ⟨Coloring.mk col fun h => h2 _ (by simp) _ (by simp) h,
        fun x => (h1 x).trans_lt (by simp; omega)⟩).chromaticNumber_le
    exact_mod_cast hc ▸ this
  have : (Erdos626.h (2 * k + 1) n : ℝ) ≤ 2 * ⌈a⌉₊ + k + 1 := by exact_mod_cast hh
  have := Nat.ceil_lt_add_one (by linarith : 0 ≤ a)
  nlinarith [mul_le_mul_of_nonneg_left hn (by linarith : (0 : ℝ) ≤ a), (k.cast_nonneg : (0 : ℝ) ≤ k)]
