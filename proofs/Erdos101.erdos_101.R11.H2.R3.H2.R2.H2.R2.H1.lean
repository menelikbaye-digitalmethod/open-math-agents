import OMAReductions.R_Erdos101_erdos_101_R11_H2_R3_H2_R2_H2_R2

/-!
# A large minimum-degree core

Delete low-degree vertices and their incident edges, using a fixed degree
threshold. Distinct surviving edges have distinct supports, which bounds their
number by the cardinality of the powerset of the remaining vertices.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R2_H2_R2.H1 := by
  intro δ hδ M
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ M / (δ / 2))
  refine ⟨N, ?_⟩
  intro L V I inst hn hf hlin hdense
  classical
  let T : ℝ := δ * (L.card : ℝ) / 2
  have hnR : (N : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast hn
  have hδ2 : 0 < δ / 2 := by positivity
  have ht : (2 : ℝ) ^ M < T := by
    have h := (div_lt_iff₀ hδ2).mp (lt_of_lt_of_le hN hnR)
    calc
      (2 : ℝ) ^ M < (L.card : ℝ) * (δ / 2) := h
      _ = T := by dsimp [T]; ring
  have htpos : 0 < T := lt_trans (by positivity) ht
  have hn1 : (1 : ℝ) ≤ (L.card : ℝ) := by
    have hn0 : L.card ≠ 0 := by
      intro hz
      simp [T, hz] at htpos
    exact_mod_cast (show 1 ≤ L.card by omega)
  have hTn : T ≤ T * (L.card : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hn1 htpos.le
  have hinit : T * (L.card : ℝ) + T ≤ (V.card : ℝ) := by
    calc
      T * (L.card : ℝ) + T ≤ T * (L.card : ℝ) + T * (L.card : ℝ) := by
        linarith only [hTn]
      _ = δ * (L.card : ℝ) ^ 2 := by dsimp [T]; ring
      _ ≤ (V.card : ℝ) := hdense
  have hsize : ∀ A B : Finset (ℝ × ℝ), A ⊆ L → B ⊆ V →
      (∀ p ∈ B, (A.filter (I p)).card = 4) →
      T * (A.card : ℝ) + T ≤ (B.card : ℝ) → M ≤ A.card := by
    intro A B hAL hBV hfour hmass
    by_contra hsmall
    have hc : B.card ≤ A.powerset.card := by
      apply Finset.card_le_card_of_injOn (fun p => A.filter (I p))
      · intro p hp
        exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      · intro p hp q hq heq
        change A.filter (I p) = A.filter (I q) at heq
        by_contra hpq
        have hs : A.filter (I p) ⊆ L.filter (fun l => I p l ∧ I q l) := by
          intro l hl
          have hpl := Finset.mem_filter.mp hl
          have hql : l ∈ A.filter (I q) := by
            rw [← heq]
            exact hl
          exact Finset.mem_filter.mpr ⟨hAL hpl.1, hpl.2, (Finset.mem_filter.mp hql).2⟩
        have hle := Finset.card_le_card hs
        have hlin' := hlin p (hBV hp) q (hBV hq) hpq
        rw [hfour p hp] at hle
        omega
    rw [Finset.card_powerset] at hc
    have hsmall' : A.card ≤ M := by omega
    have hbound : B.card ≤ 2 ^ M :=
      hc.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hsmall')
    have hboundR : (B.card : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast hbound
    have hnon : 0 ≤ T * (A.card : ℝ) := mul_nonneg htpos.le (by positivity)
    linarith only [hmass, hboundR, ht, hnon]
  let Q : Finset (ℝ × ℝ) → Prop := fun A =>
    ∀ B : Finset (ℝ × ℝ), A ⊆ L → B ⊆ V →
      (∀ p ∈ B, (A.filter (I p)).card = 4) →
      T * (A.card : ℝ) + T ≤ (B.card : ℝ) →
      ∃ A₀ ⊆ L, ∃ B₀ ⊆ V, M ≤ A₀.card ∧
        (∀ p ∈ B₀, (A₀.filter (I p)).card = 4) ∧
        ∀ l ∈ A₀, δ * (A₀.card : ℝ) / 2 ≤ (B₀.filter (fun p => I p l)).card
  have hQ : ∀ A : Finset (ℝ × ℝ), Q A := by
    intro A
    refine Finset.strongInductionOn (p := Q) A ?_
    intro A ih B hAL hBV hfour hmass
    by_cases hgood : ∀ l ∈ A, T ≤ ((B.filter (fun p => I p l)).card : ℝ)
    · refine ⟨A, hAL, B, hBV, hsize A B hAL hBV hfour hmass, hfour, ?_⟩
      intro l hl
      have hAcard : (A.card : ℝ) ≤ (L.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hAL)
      have hthreshold : δ * (A.card : ℝ) / 2 ≤ T := by
        dsimp [T]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAcard hδ.le) (by norm_num)
      exact hthreshold.trans (hgood l hl)
    · push_neg at hgood
      obtain ⟨l, hl, hlow⟩ := hgood
      let B' := B.filter (fun p => ¬ I p l)
      have hA' : A.erase l ⊆ L := (Finset.erase_subset l A).trans hAL
      have hB' : B' ⊆ V := (Finset.filter_subset _ _).trans hBV
      have hf' : ∀ p ∈ B', ((A.erase l).filter (I p)).card = 4 := by
        intro p hp
        change p ∈ B.filter (fun q => ¬ I q l) at hp
        have hp' := Finset.mem_filter.mp hp
        have heq : (A.erase l).filter (I p) = A.filter (I p) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hx⟩, hi⟩
            exact ⟨hx, hi⟩
          · rintro ⟨hx, hi⟩
            refine ⟨⟨?_, hx⟩, hi⟩
            intro he
            subst x
            exact hp'.2 hi
        rw [heq]
        exact hfour p hp'.1
      have hcA : ((A.erase l).card : ℝ) + 1 = (A.card : ℝ) := by
        exact_mod_cast (Finset.card_erase_add_one hl)
      have hcB : ((B.filter (fun p => I p l)).card : ℝ) +
          (B'.card : ℝ) = (B.card : ℝ) := by
        dsimp [B']
        exact_mod_cast (Finset.card_filter_add_card_filter_not (s := B) (fun p => I p l))
      have hrel : T * ((A.erase l).card : ℝ) + T = T * (A.card : ℝ) := by
        calc
          T * ((A.erase l).card : ℝ) + T = T * (((A.erase l).card : ℝ) + 1) := by ring
          _ = T * (A.card : ℝ) := by rw [hcA]
      have hmass' : T * ((A.erase l).card : ℝ) + T ≤ (B'.card : ℝ) := by
        rw [hrel]
        linarith only [hcB, hlow, hmass]
      exact ih (A.erase l) (Finset.erase_ssubset hl) B' hA' hB' hf' hmass'
  exact hQ L V (by intro x hx; exact hx) (by intro x hx; exact hx) hf hinit
