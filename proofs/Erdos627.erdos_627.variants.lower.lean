import FormalConjectures.ErdosProblems.«627»

/-!
# Erdős’s lower bound for the chromatic-to-clique ratio

Counting graphs as subsets of 2-element vertex sets yields a graph on `n` vertices with clique and
independence numbers below `2 ⌊log₂ n⌋`, giving `χ(G) / ω(G) ≥ n / (2 log₂ n)^2` for all `n ≥ 32`.
-/

open Filter SimpleGraph Finset
open scoped Nat

theorem OMA.solution : type_of% @Erdos627.erdos_627.variants.lower := by
  classical
  intro ε hε
  filter_upwards [eventually_ge_atTop 32] with n hn
  let t := Nat.log 2 n
  have ht : 5 ≤ t := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 hn
  let k := 2 * t
  have h4 : ∀ j ≥ 9, 4 ^ j ≤ j ! := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ', Nat.factorial_succ]; gcongr; omega
  have hlt : 2 * n.choose k < 2 ^ k.choose 2 := by
    refine Nat.lt_of_mul_lt_mul_left (a := 4 ^ k) ?_
    calc _ ≤ 2 * (k ! * n.choose k) := by nlinarith [h4 k (by omega)]
      _ ≤ 2 * (2 ^ (t + 1)) ^ k := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]; gcongr
        exact (Nat.descFactorial_le_pow n k).trans
          (by gcongr; exact (Nat.lt_pow_succ_log_self (by decide) n).le)
      _ < 2 ^ (2 * k + k.choose 2) := by
        rw [← pow_mul, ← pow_succ']
        refine Nat.pow_lt_pow_right (by decide) ?_
        rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
        dsimp [k]; zify [show 1 ≤ 2 * t by omega]; nlinarith
      _ = _ := by rw [pow_add, pow_mul]; rfl
  let e (s : Finset (Fin n)) := s.powersetCard 2
  let U := e univ
  let f s := (U \ e s).powerset
  let g s := f s ∪ (f s).image (e s ∪ ·)
  have hbad : #((univ.powersetCard k).biUnion g) < #U.powerset := by
    rw [card_powerset]
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ k.choose 2) <|
      (Nat.mul_le_mul_right _ card_biUnion_le).trans_lt ?_
    rw [sum_mul]
    refine (sum_le_card_nsmul (univ.powersetCard k) _ (2 * 2 ^ #U) fun s hs => ?_).trans_lt ?_
    · have : #(g s) ≤ #(f s) + #(f s) :=
        (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
      have : #(f s) * 2 ^ k.choose 2 = 2 ^ #U := by
        rw [← (mem_powersetCard.mp hs).2, ← card_powersetCard, card_powerset, ← pow_add,
          card_sdiff_add_card_eq_card (powersetCard_mono (subset_univ s))]
      nlinarith
    · simp [card_powersetCard]
      linarith [mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos #U)]
  obtain ⟨E, hEU, hEbad⟩ := exists_mem_notMem_of_card_lt_card hbad
  rw [mem_powerset] at hEU
  let G : SimpleGraph (Fin n) :=
    { Adj u v := ({u, v} : Finset (Fin n)) ∈ E
      symm := ⟨fun _ _ h => by rwa [pair_comm]⟩
      loopless := ⟨fun u h => by simpa using (mem_powersetCard.mp (hEU h)).2⟩ }
  have hpair {s' : Finset (Fin n)} (hk : k ≤ #s') (P : Finset (Fin n) → Prop)
      (hP : Set.Pairwise (s' : Set (Fin n)) fun u v => P {u, v})
      (hg : ∀ s, (∀ x ∈ e s, P x) → E ∈ g s) : False := by
    obtain ⟨s, hst, hsc⟩ := exists_subset_card_eq hk
    refine hEbad (mem_biUnion.mpr ⟨s, by simp [hsc], hg s fun x hx => ?_⟩)
    obtain ⟨hxs, hx2⟩ := mem_powersetCard.mp hx
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hx2
    exact hP (hst (hxs (by simp))) (hst (hxs (by simp))) huv
  have hc : G.cliqueNum < k := by_contra fun hk =>
    let ⟨_, ht', htc⟩ := G.exists_isNClique_cliqueNum
    hpair (htc.symm ▸ not_lt.mp hk) (· ∈ E) ht' fun s hs => by
      simp [g, f]; exact Or.inr ⟨E \ e s, sdiff_subset_sdiff hEU le_rfl, union_sdiff_of_subset hs⟩
  have hi : G.indepNum < k := by_contra fun hk =>
    let ⟨_, ht', htc⟩ := G.exists_isNIndepSet_indepNum
    hpair (htc.symm ▸ not_lt.mp hk) (· ∉ E) ht' fun s hs => by
      simp [g, f, subset_sdiff, hEU, disjoint_right.mpr hs]
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hω : 0 < G.cliqueNum := by simpa using Gᶜ.indepNum_pos
  have hnc := ENat.toNat_le_toNat G.card_div_indepNum_le_chromaticNumber
    (ne_top_of_le_ne_top (by simp) G.chromaticNumber_le_card)
  rw [ENat.toNat_natCast, Nat.ceil_le, Nat.card_fin,
    div_le_iff₀ (by exact_mod_cast G.indepNum_pos)] at hnc
  have htl : (t : ℝ) ≤ Real.logb 2 n := by simpa [Nat.log2_eq_log_two] using Real.log2_le_logb n
  have hk0 : 0 < k := by omega
  calc _ ≤ (1 / 4 : ℝ) * ((n : ℝ) / Real.logb 2 n ^ 2) := by gcongr; linarith
    _ = (n : ℝ) / (2 * Real.logb 2 n) ^ 2 := by ring
    _ ≤ (n : ℝ) / (k : ℝ) ^ 2 := by gcongr; push_cast [k]; linarith
    _ ≤ _ := le_ciSup_of_le (Set.finite_range _).bddAbove G <| by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (show n * G.cliqueNum ≤ G.chromaticNumber.toNat * k ^ 2 by
        nlinarith [(by exact_mod_cast hnc : n ≤ G.chromaticNumber.toNat * G.indepNum).trans
          (Nat.mul_le_mul_left _ hi.le), hc.le])
