import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R2

/-!
# Irreducible factor localization for four-point lines on a plane curve

Given `F ≠ 0` of degree `≤ d` vanishing on a five-free set `S ⊆ ℝ²`, prime factorization of `F`
produces at most `d` irreducible factors `C` covering all points of `S`. Any degree-1 factor
vanishes on at most `4` points of `S` by `NonCollinearFor 5`, so at most `4 * d` points lie on
linear factors, and by `pencil_bound` at most `4 * d * |S|` four-point lines pass through those
points. On every remaining four-point line, each of the `4` points vanishes on some nonlinear
irreducible factor in `C_nl` (`|C_nl| ≤ d`). Pigeonholing over `C_nl ^ 4` yields a 4-tuple
`G : Fin 4 → C_nl` capturing at least `|A_nl| / d ^ 4` lines.
-/

namespace FactorLocalization

open EuclideanGeometry MvPolynomial Finset
open scoped Classical BigOperators

lemma irreducible_degree_pos {F : MvPolynomial (Fin 2) ℝ} (h : Irreducible F) :
    0 < F.totalDegree := by
  by_contra! hdeg
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hdeg)
  have hc : F.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact h.ne_zero he
  exact h.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map C)

lemma count_factors_le_degree (s : Multiset (MvPolynomial (Fin 2) ℝ))
    (hs : ∀ F ∈ s, Irreducible F) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons F s ih =>
    have hF := hs F (by simp)
    have hr : ∀ G ∈ s, Irreducible G := fun G hG => hs G (by simp [hG])
    have hn : s.prod ≠ 0 := fun he => (hr 0 (Multiset.prod_eq_zero_iff.mp he)).ne_zero rfl
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hF.ne_zero hn]
    have hpos := irreducible_degree_pos hF
    have hih := ih hr
    omega

lemma component_cover {F : MvPolynomial (Fin 2) ℝ} (hF : F ≠ 0) :
    ∃ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ F.totalDegree ∧
      (∀ G ∈ C, Irreducible G ∧ G ∣ F ∧ 1 ≤ G.totalDegree) ∧
      ∀ p : ℝ², eval (fun i => p i) F = 0 → ∃ G ∈ C, eval (fun i => p i) G = 0 := by
  obtain ⟨s, hprime, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors F hF
  have hirr : ∀ G ∈ s, Irreducible G := fun G hG => (hprime G hG).irreducible
  refine ⟨s.toFinset, (Multiset.toFinset_card_le _).trans ((count_factors_le_degree s hirr).trans
    (totalDegree_le_of_dvd_of_isDomain hassoc.dvd hF)), ?_, ?_⟩
  · intro G hG
    have hm := Multiset.mem_toFinset.mp hG
    exact ⟨hirr G hm, (Multiset.dvd_prod hm).trans hassoc.dvd,
      irreducible_degree_pos (hirr G hm)⟩
  · intro p hp
    let e := eval (fun i => p i)
    have hz : e s.prod = 0 := (Associated.map e hassoc).eq_zero_iff.mpr hp
    rw [← Multiset.prod_hom s e] at hz
    obtain ⟨G, hG, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact ⟨G, Multiset.mem_toFinset.mpr hG, he⟩

lemma linear_factor_card_le_four {S : Finset ℝ²} (h5 : NonCollinearFor 5 (S : Set ℝ²))
    {G : MvPolynomial (Fin 2) ℝ} (hdeg1 : G.totalDegree = 1) :
    (S.filter (fun p => eval (fun i => p i) G = 0)).card ≤ 4 := by
  let s0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let s1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hsup_sub : G.support ⊆ ({0, s0, s1} : Finset (Fin 2 →₀ ℕ)) := by
    intro m hm
    have hdeg := (MvPolynomial.le_totalDegree hm).trans hdeg1.le
    have hsum : m 0 + m 1 ≤ 1 := by
      have hfin : m.sum (fun _ e => e) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : m 0 = 0 <;> by_cases h1 : m 1 = 0
    · left
      ext i
      fin_cases i <;> simp [h0, h1]
    · right; right
      have hm1 : m 1 = 1 := by omega
      ext i
      fin_cases i <;> simp [s1, h0, hm1]
    · right; left
      have hm0 : m 0 = 1 := by omega
      ext i
      fin_cases i <;> simp [s0, hm0, h1]
    · omega
  have hne0s0 : (0 : Fin 2 →₀ ℕ) ≠ s0 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp [s0] at this
  have hne0s1 : (0 : Fin 2 →₀ ℕ) ≠ s1 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
    simp [s1] at this
  have hnes0s1 : s0 ≠ s1 := by
    intro h
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
    simp [s0, s1] at this
  let c0 : ℝ := G.coeff 0
  let c1 : ℝ := G.coeff s0
  let c2 : ℝ := G.coeff s1
  have heval : ∀ p : ℝ², eval (fun i => p i) G = c0 + c1 * p 0 + c2 * p 1 := by
    intro p
    rw [MvPolynomial.eval_eq']
    have hsum_eq : ∑ d ∈ G.support, G.coeff d * ∏ i : Fin 2, p i ^ d i =
        ∑ d ∈ ({0, s0, s1} : Finset (Fin 2 →₀ ℕ)), G.coeff d * ∏ i : Fin 2, p i ^ d i := by
      refine Finset.sum_subset hsup_sub fun d _ hdnot => ?_
      rw [MvPolynomial.notMem_support_iff.mp hdnot, zero_mul]
    rw [hsum_eq, Finset.sum_insert (by simp [hne0s0, hne0s1]),
      Finset.sum_insert (by simp [hnes0s1]), Finset.sum_singleton]
    simp only [Fin.prod_univ_two, Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one,
      s0, s1, Finsupp.single_eq_same, pow_one,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    dsimp [c0, c1, c2]
    ring
  have hnz : c1 ≠ 0 ∨ c2 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hdeg0 : G.totalDegree ≤ 0 := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun m hm => ?_
      have hm_in := hsup_sub hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
      rcases hm_in with rfl | rfl | rfl
      · simp
      · exact False.elim ((MvPolynomial.mem_support_iff.mp hm) hboth.1)
      · exact False.elim ((MvPolynomial.mem_support_iff.mp hm) hboth.2)
    omega
  let Lset : Finset ℝ² := S.filter (fun p => eval (fun i => p i) G = 0)
  by_contra hlt
  have h5c : 5 ≤ Lset.card := by dsimp only [Lset]; omega
  obtain ⟨T, hTL, hT5⟩ := Finset.exists_subset_card_eq h5c
  have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p0, hp0⟩ := hT_ne
  have hT_van : ∀ p ∈ T, c0 + c1 * p 0 + c2 * p 1 = 0 := fun p hp => by
    rw [← heval p]
    exact (Finset.mem_filter.mp (hTL hp)).2
  have hp0_van := hT_van p0 hp0
  let dir : ℝ² := (-c2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    c1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hdir0 : dir 0 = -c2 := by
    simp [dir, PiLp.add_apply, PiLp.smul_apply]
  have hdir1 : dir 1 = c1 := by
    simp [dir, PiLp.add_apply, PiLp.smul_apply]
  have hTcol : Collinear ℝ (T : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p0, dir, fun p hp => ?_⟩
    have hpT : p ∈ T := Finset.mem_coe.mp hp
    have hp_van := hT_van p hpT
    rcases hnz with hc1 | hc2
    · refine ⟨(p 1 - p0 1) / c1, ?_⟩
      ext i
      fin_cases i
      · change p 0 = (((p 1 - p0 1) / c1) • dir +ᵥ p0) 0
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir0]
        field_simp [hc1]
        linarith
      · change p 1 = (((p 1 - p0 1) / c1) • dir +ᵥ p0) 1
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir1]
        field_simp [hc1]
        linarith
    · refine ⟨(p0 0 - p 0) / c2, ?_⟩
      ext i
      fin_cases i
      · change p 0 = (((p0 0 - p 0) / c2) • dir +ᵥ p0) 0
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir0]
        field_simp [hc2]
        linarith
      · change p 1 = (((p0 0 - p 0) / c2) • dir +ᵥ p0) 1
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir1]
        field_simp [hc2]
        linarith
  exact h5 (T : Set ℝ²) (Finset.coe_subset.mpr (hTL.trans (Finset.filter_subset _ _)))
    T.finite_toSet (by rw [Set.ncard_coe_finset, hT5]) hTcol

end FactorLocalization

open EuclideanGeometry MvPolynomial Finset FactorLocalization
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R2.H1 := by
  intro S F d h5 hF hFd hvan A hA
  obtain ⟨C, hC_card, hC_spec, hC_cov⟩ := component_cover hF
  have hCd : C.card ≤ d := hC_card.trans hFd
  let C_lin : Finset (MvPolynomial (Fin 2) ℝ) := C.filter (fun G => G.totalDegree = 1)
  let C_nl : Finset (MvPolynomial (Fin 2) ℝ) := C.filter (fun G => 2 ≤ G.totalDegree)
  have hClin_le : C_lin.card ≤ d := (Finset.card_filter_le _ _).trans hCd
  have hCnl_le : C_nl.card ≤ d := (Finset.card_filter_le _ _).trans hCd
  let S_lin : Finset ℝ² := S.filter (fun p => ∃ G ∈ C_lin, eval (fun i => p i) G = 0)
  have hSlin_le : S_lin.card ≤ 4 * d := by
    have hsub : S_lin ⊆ C_lin.biUnion (fun G => S.filter (fun p => eval (fun i => p i) G = 0)) := by
      intro p hp
      obtain ⟨hpS, G, hG, hpG⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_biUnion.mpr ⟨G, hG, Finset.mem_filter.mpr ⟨hpS, hpG⟩⟩
    calc S_lin.card
        ≤ (C_lin.biUnion (fun G => S.filter (fun p => eval (fun i => p i) G = 0))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ G ∈ C_lin, (S.filter (fun p => eval (fun i => p i) G = 0)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _G ∈ C_lin, 4 := Finset.sum_le_sum fun G hG =>
            linear_factor_card_le_four h5 (Finset.mem_filter.mp hG).2
      _ = 4 * C_lin.card := by simp [Finset.sum_const]; ring
      _ ≤ 4 * d := Nat.mul_le_mul_left 4 hClin_le
  let A_lin : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => ∃ p ∈ S_lin, p ∈ L)
  let A_nl : Finset (AffineSubspace ℝ ℝ²) := A.filter (fun L => ¬ ∃ p ∈ S_lin, p ∈ L)
  have hA_split : A.card ≤ A_lin.card + A_nl.card := by
    have hsub : A ⊆ A_lin ∪ A_nl := by
      intro L hL
      by_cases h : ∃ p ∈ S_lin, p ∈ L
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hL, h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hL, h⟩))
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hAlin_le : A_lin.card ≤ 4 * d * S.card := by
    have hsub : A_lin ⊆ S_lin.biUnion (fun p => A.filter (fun L => p ∈ L)) := by
      intro L hL
      obtain ⟨hLA, p, hpS, hpL⟩ := Finset.mem_filter.mp hL
      exact Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_filter.mpr ⟨hLA, hpL⟩⟩
    calc A_lin.card
        ≤ (S_lin.biUnion (fun p => A.filter (fun L => p ∈ L))).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ S_lin, (A.filter (fun L => p ∈ L)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S_lin, S.card := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
            have hpen := OMA.R_Erdos101_erdos_101_R5.pencil_bound hA hpS
            omega
      _ = S_lin.card * S.card := by simp [Finset.sum_const]
      _ ≤ 4 * d * S.card := Nat.mul_le_mul_right S.card hSlin_le
  by_cases hAnl : A_nl.Nonempty
  · let AllTuples : Finset (Fin 4 → MvPolynomial (Fin 2) ℝ) :=
      Fintype.piFinset (fun _ : Fin 4 => C_nl)
    let classOf (G : Fin 4 → MvPolynomial (Fin 2) ℝ) : Finset (AffineSubspace ℝ ℝ²) :=
      A_nl.filter (fun L => ∃ e : Fin 4 ≃ ↥(S.filter (fun p => p ∈ L)),
        ∀ j, eval (fun i => (e j).val i) (G j) = 0)
    have hAnl_sub : A_nl ⊆ AllTuples.biUnion classOf := by
      intro L hL
      obtain ⟨hLA, hno⟩ := Finset.mem_filter.mp hL
      have h4 := OMA.R_Erdos101_erdos_101_R5.four_points (hA L hLA)
      let e : Fin 4 ≃ ↥(S.filter (fun p => p ∈ L)) :=
        (Fintype.equivFinOfCardEq (by simp [h4])).symm
      have hpick : ∀ j : Fin 4, ∃ g ∈ C_nl, eval (fun i => (e j).val i) g = 0 := by
        intro j
        have hemem := Finset.mem_filter.mp (e j).property
        obtain ⟨g, hgC, hge⟩ := hC_cov (e j).val (hvan _ hemem.1)
        obtain ⟨_, _, hdeg1⟩ := hC_spec g hgC
        have hnotlin : g.totalDegree ≠ 1 := by
          intro heq1
          apply hno
          exact ⟨(e j).val, Finset.mem_filter.mpr ⟨hemem.1, g, Finset.mem_filter.mpr ⟨hgC, heq1⟩, hge⟩,
            hemem.2⟩
        exact ⟨g, Finset.mem_filter.mpr ⟨hgC, by omega⟩, hge⟩
      let G : Fin 4 → MvPolynomial (Fin 2) ℝ := fun j => Classical.choose (hpick j)
      have hG_mem : G ∈ AllTuples := Fintype.mem_piFinset.mpr fun j => (Classical.choose_spec (hpick j)).1
      have hL_class : L ∈ classOf G :=
        Finset.mem_filter.mpr ⟨hL, e, fun j => (Classical.choose_spec (hpick j)).2⟩
      exact Finset.mem_biUnion.mpr ⟨G, hG_mem, hL_class⟩
    have hAT_ne : AllTuples.Nonempty := by
      obtain ⟨L, hL⟩ := hAnl
      obtain ⟨G, hG, _⟩ := Finset.mem_biUnion.mp (hAnl_sub hL)
      exact ⟨G, hG⟩
    obtain ⟨G₀, hG₀_mem, hG₀_max⟩ :=
      Finset.exists_max_image AllTuples (fun G => (classOf G).card) hAT_ne
    let B : Finset (AffineSubspace ℝ ℝ²) := classOf G₀
    have hAnl_le : A_nl.card ≤ d ^ 4 * B.card := by
      have hAT_card : AllTuples.card ≤ d ^ 4 := by
        calc AllTuples.card
            = ∏ _j : Fin 4, C_nl.card := Fintype.card_piFinset _
          _ = C_nl.card ^ 4 := by simp
          _ ≤ d ^ 4 := Nat.pow_le_pow_left hCnl_le 4
      calc A_nl.card
          ≤ (AllTuples.biUnion classOf).card := Finset.card_le_card hAnl_sub
        _ ≤ ∑ G ∈ AllTuples, (classOf G).card := Finset.card_biUnion_le
        _ ≤ ∑ _G ∈ AllTuples, B.card := Finset.sum_le_sum fun G hG => hG₀_max G hG
        _ = AllTuples.card * B.card := by simp [Finset.sum_const]
        _ ≤ d ^ 4 * B.card := Nat.mul_le_mul_right B.card hAT_card
    have hBA : B ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    refine ⟨B, hBA, by omega, fun _ => ⟨G₀, fun j => ?_, fun L hL => (Finset.mem_filter.mp hL).2⟩⟩
    have hj := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hG₀_mem j)
    exact ⟨(hC_spec (G₀ j) hj.1).1, (hC_spec (G₀ j) hj.1).2.1, hj.2⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hAnl
    have hAnl0 : A_nl.card = 0 := by rw [hAnl]; rfl
    exact ⟨∅, Finset.empty_subset A, by omega,
      fun hne => False.elim (Finset.notMem_empty _ hne.choose_spec)⟩
