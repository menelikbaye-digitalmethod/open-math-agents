import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1
/- References:
prod_eq_two_mul, repository reduction: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.lean
-/

open Finset

private lemma erdos1052_card_budget (T : Finset ℕ)
    (hT : ∀ q ∈ T, 0 < q ∧ q ≤ 1330424)
    (hW : (∏ q ∈ T, (1 + (q : ℚ)) / q) ≤ 4398379319617 / 4398046511104) :
    T.card ≤ 101 := by
  classical
  have lower (s : Finset ℕ) (hs : s ⊆ T) :
      1 + (s.card : ℚ) / 1330424 ≤ ∏ q ∈ s, (1 + (q : ℚ)) / q := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert q s hqs ih =>
      have hq := hT q (hs (mem_insert_self q s))
      have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.1
      have hqle : (q : ℚ) ≤ 1330424 := by exact_mod_cast hq.2
      have hterm : (1 + 1 / 1330424 : ℚ) ≤ (1 + (q : ℚ)) / q := by
        apply (le_div_iff₀ hqpos).2
        linarith
      have hs' := ih (fun x hx => hs (mem_insert_of_mem hx))
      have hnonneg : (0 : ℚ) ≤ 1 + (s.card : ℚ) / 1330424 := by positivity
      have hmul := mul_le_mul hterm hs' hnonneg (by positivity : 0 ≤ (1 + (q : ℚ)) / q)
      rw [card_insert_of_notMem hqs, Nat.cast_add, Nat.cast_one, prod_insert hqs]
      refine le_trans ?_ hmul
      have hcard : (0 : ℚ) ≤ (s.card : ℚ) := by positivity
      nlinarith
  have h := (lower T Subset.rfl).trans hW
  have h' : (T.card : ℚ) ≤ 101 := by linarith
  exact_mod_cast h'

private lemma erdos1052_supplier_capacity (n : ℕ) (U F W : Finset ℕ)
    (hF : F.card ≤ 9) (hWp : ∀ q ∈ W, 0 < q)
    (hW : (∏ q ∈ W, (1 + (q : ℚ)) / q) ≤ 4398379319617 / 4398046511104)
    (hprod : (∏ r ∈ U, (r + 1)) ∣ 2 * n)
    (hsmall : ∀ r ∈ U, 166303 ∣ r + 1 → r + 1 < 8 * 166303 ^ 2)
    (hsimple : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 166303 → q ≤ 1330424 → q ∣ n →
        (¬ q ^ 2 ∣ n) ∧ (q ∈ W ∨ q ∈ F)) :
    (∑ r ∈ U, (r + 1).factorization 166303) ≤ 278 := by
  classical
  have hz : Nat.Prime 166303 := by norm_num
  let V := U.filter (fun r => 166303 ∣ r + 1)
  let A := (range 8).image (fun j => 166303 ^ 2 * j - 1)
  let B := (range 21).image (fun j => 166303 * 2 ^ j - 1)
  let D := V \ (A ∪ B)
  let T := W.filter (fun q => 0 < q ∧ q ≤ 1330424)
  have hT : T.card ≤ 101 := by
    apply erdos1052_card_budget T (fun q hq => (mem_filter.mp hq).2)
    refine le_trans (prod_le_prod_of_subset_of_one_le (filter_subset _ _) ?_ ?_) hW
    · intro q hq
      have hqpos : (0 : ℚ) < q := by exact_mod_cast (mem_filter.mp hq).2.1
      positivity
    · intro q hq _
      have hqpos : (0 : ℚ) < q := by exact_mod_cast hWp q hq
      apply (le_div_iff₀ hqpos).2
      linarith
  have hchoice : ∀ r ∈ D, ∃ q : ℕ,
      q.Prime ∧ q ≠ 2 ∧ q ≠ 166303 ∧ q ≤ 1330424 ∧ q ∣ r + 1 := by
    intro r hr
    have hrV := mem_filter.mp (mem_sdiff.mp hr).1
    have hrsmall := hsmall r hrV.1 hrV.2
    obtain ⟨k, hk⟩ := hrV.2
    have hklt : k < 1330424 := by
      rw [hk] at hrsmall
      norm_num at hrsmall
      omega
    have hk0 : k ≠ 0 := by
      intro he
      simp [he] at hk
    have hznd : ¬ 166303 ∣ k := by
      rintro ⟨j, hj⟩
      have he : r + 1 = 166303 ^ 2 * j := by rw [hk, hj]; ring
      have hjlt : j < 8 := by
        rw [he] at hrsmall
        norm_num at hrsmall
        omega
      exact (mem_sdiff.mp hr).2
        (mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hjlt, by omega⟩))
    by_contra h
    have hpow : k = 2 ^ k.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd hk0 fun {q} hq hqk => by
        by_contra hq2
        have hqz : q ≠ 166303 := fun he => hznd (he ▸ hqk)
        have hql := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hqk
        exact h ⟨q, hq, hq2, hqz, by omega, hqk.trans ⟨166303, by rw [hk, Nat.mul_comm]⟩⟩
    have hjlt : k.primeFactorsList.length < 21 := by
      by_contra! hge
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      rw [← hpow] at hp
      norm_num at hp
      omega
    exact (mem_sdiff.mp hr).2 (mem_union_right _ (mem_image.mpr
      ⟨k.primeFactorsList.length, mem_range.mpr hjlt, by
        have he : r + 1 = 166303 * 2 ^ k.primeFactorsList.length := hk.trans (congrArg _ hpow)
        omega⟩))
  have hcop {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : q.Coprime 2 :=
    hq.coprime_iff_not_dvd.mpr fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
  have hD : D.card ≤ (T ∪ F).card := by
    let supplier (r : ℕ) : ℕ := if hr : r ∈ D then (hchoice r hr).choose else 2
    have hspec (r : ℕ) (hr : r ∈ D) :
        (supplier r).Prime ∧ supplier r ≠ 2 ∧ supplier r ≠ 166303 ∧
          supplier r ≤ 1330424 ∧ supplier r ∣ r + 1 := by
      simpa only [supplier, dif_pos hr] using (hchoice r hr).choose_spec
    have hDU : D ⊆ U := fun _ hr => (mem_filter.mp (mem_sdiff.mp hr).1).1
    apply card_le_card_of_injOn supplier
    · intro r hr
      obtain ⟨hp, h2, hz', hle, hd⟩ := hspec r hr
      have hdn := (hcop hp h2).dvd_of_dvd_mul_left
        (hd.trans ((dvd_prod_of_mem (fun x => x + 1) (hDU hr)).trans hprod))
      rcases (hsimple _ hp h2 hz' hle hdn).2 with hw | hf
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, hp.pos, hle⟩)
      · exact mem_union_right _ hf
    · intro r hr s hs he
      by_contra hne
      obtain ⟨hp, h2, hz', hle, hd⟩ := hspec r hr
      have hd' := (hspec s hs).2.2.2.2
      rw [← he] at hd'
      have hpair : ({r, s} : Finset ℕ) ⊆ U := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hDU hr
        · exact hDU hs
      have hdiv := (prod_dvd_prod_of_subset _ _ (fun x => x + 1) hpair).trans hprod
      rw [prod_pair hne] at hdiv
      have hsq : supplier r ^ 2 ∣ 2 * n := by
        rw [pow_two]
        exact (mul_dvd_mul hd hd').trans hdiv
      have hsqn := ((hcop hp h2).pow_left 2).dvd_of_dvd_mul_left hsq
      exact (hsimple _ hp h2 hz' hle ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hsqn)).1 hsqn
  have hV : V.card ≤ 139 := by
    have hsub : V ⊆ (A ∪ B) ∪ D := by
      intro r hr
      by_cases h : r ∈ A ∪ B
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hr, h⟩)
    have hVA := card_le_card hsub
    have hAB := card_union_le A B
    have hABD := card_union_le (A ∪ B) D
    have hTF := card_union_le T F
    have hA : A.card ≤ 8 := card_image_le.trans_eq (card_range 8)
    have hB : B.card ≤ 21 := card_image_le.trans_eq (card_range 21)
    omega
  have hfactor : ∀ r ∈ V, (r + 1).factorization 166303 ≤ 2 := by
    intro r hr
    have hm := mem_filter.mp hr
    by_contra! hge
    have hdiv := (hz.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).2
      (show 3 ≤ (r + 1).factorization 166303 by omega)
    have hle := Nat.le_of_dvd (Nat.succ_pos r) hdiv
    have hlt := hsmall r hm.1 hm.2
    norm_num at hle hlt
    omega
  calc
    (∑ r ∈ U, (r + 1).factorization 166303) =
        ∑ r ∈ V, (r + 1).factorization 166303 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro r hr hnot
      exact Nat.factorization_eq_zero_of_not_dvd fun hd => hnot (mem_filter.mpr ⟨hr, hd⟩)
    _ ≤ ∑ _r ∈ V, 2 := sum_le_sum hfactor
    _ ≤ 278 := by simp; omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  classical
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1.H1
  dsimp only
  intro n S hn hs hS hw hsum
  let U := n.primeFactors.filter
    (fun r => r ∉ ({2, 59649589127497217, 5704689200685129054721, 166303, 201891841} : Finset ℕ))
  let F : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191}
  let W := (n.primeFactors.erase 2 \ S) \ F
  change (∏ q ∈ W, (1 + (q : ℚ)) / q) ≤ _ at hw
  change 511 ≤ ∑ r ∈ U, (r + 1).factorization 166303 at hsum
  change ∃ r ∈ U, 166303 ∣ r + 1 ∧ 8 * 166303 ^ 2 ≤ r + 1
  by_contra h
  have hsmall : ∀ r ∈ U, 166303 ∣ r + 1 → r + 1 < 8 * 166303 ^ 2 :=
    fun r hr hd => Nat.lt_of_not_ge (fun hl => h ⟨r, hr, hd, hl⟩)
  have hprod : (∏ r ∈ U, (r + 1)) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    have he (r : ℕ) (hr : r ∈ U) : n.factorization r = 1 := by
      have hm := mem_filter.mp hr
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hm.1
      have hne : r ≠ 2 := fun hr2 => hm.2 (hr2 ▸ mem_insert_self _ _)
      have hout : r ∉ S := by
        intro hmem
        apply hm.2
        rw [hS] at hmem
        simp only [mem_insert, mem_singleton] at hmem ⊢
        tauto
      have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
      have hsq : ¬ r ^ 2 ∣ n := fun hd2 => hout ((hs r).mpr ⟨hp, hne, hd2⟩)
      rw [hp.pow_dvd_iff_le_factorization hn.2.ne'] at hsq
      omega
    calc
      (∏ r ∈ U, (r + 1)) = ∏ r ∈ U, (1 + r ^ n.factorization r) := by
        apply prod_congr rfl
        intro r hr
        rw [he r hr, pow_one, add_comm]
      _ ∣ _ := prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  have hsimple (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (hz : q ≠ 166303)
      (hle : q ≤ 1330424) (hd : q ∣ n) : (¬ q ^ 2 ∣ n) ∧ (q ∈ W ∨ q ∈ F) := by
    have hout : q ∉ S := by
      rw [hS]
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hz, by omega, by omega⟩
    refine ⟨fun hsq => hout ((hs q).mpr ⟨hp, h2, hsq⟩), ?_⟩
    by_cases hf : q ∈ F
    · exact Or.inr hf
    · exact Or.inl (mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩⟩, hout⟩, hf⟩)
  have hWp : ∀ q ∈ W, 0 < q := by
    intro q hq
    exact (Nat.prime_of_mem_primeFactors (mem_of_mem_erase
      (mem_sdiff.mp (mem_sdiff.mp hq).1).1)).pos
  have hcap := erdos1052_supplier_capacity n U F W (by decide) hWp hw hprod hsmall hsimple
  omega
