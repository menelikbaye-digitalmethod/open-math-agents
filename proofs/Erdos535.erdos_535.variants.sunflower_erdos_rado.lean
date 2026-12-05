import FormalConjectures.ErdosProblems.«535»

/-! Short proof of the Erdős–Rado sunflower bound for Erdős Problem 535. -/

open ArithmeticFunction Erdos535 Finset
open scoped ArithmeticFunction.Omega BigOperators

private lemma sum_fact_le (C : ℕ) (hC : 2 ≤ C) :
    ∀ n, ∑ j ∈ range (n + 1), C ^ j * j.factorial ≤ 2 * C ^ n * n.factorial
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ]
    have h1 : 2 * C ^ n * n.factorial ≤ C ^ (n + 1) * (n + 1).factorial := by
      calc 2 * C ^ n * n.factorial ≤ C * C ^ n * (n + 1).factorial :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (Nat.factorial_le (Nat.le_succ n))
        _ = C ^ (n + 1) * (n + 1).factorial := by rw [pow_succ]; ring
    have h2 := sum_fact_le C hC n
    linarith

theorem OMA.solution : type_of% @Erdos535.erdos_535.variants.sunflower_erdos_rado := by
  classical
  intro r hr
  refine ⟨((2 * r : ℕ) : ℝ), by positivity, ?_⟩
  suffices ∀ k (A : Finset ℕ), AllBigOmega k A → NoConstantPairwiseGcdCoprimeSubsets r A →
      A.card ≤ (2 * r) ^ k * k.factorial from fun k A hA hbad => by exact_mod_cast this k A hA hbad
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hA hbad
    rcases k with _ | n
    · have hsub : A ⊆ {1} := fun a ha => mem_singleton.2 <| by
        have := cardFactors_eq_zero_iff_eq_zero_or_one.mp (hA a ha).2
        have := (hA a ha).1; omega
      simpa using card_le_card hsub
    · let fam := A.powerset.filter fun C : Finset ℕ => (C : Set ℕ).Pairwise Nat.Coprime
      obtain ⟨C, hC, hmax⟩ := exists_max_image fam Finset.card ⟨∅, by simp [fam]⟩
      have ⟨hCA, hcop⟩ := mem_filter.mp hC
      rw [mem_powerset] at hCA
      have hCr : C.card < r := by
        by_contra h
        obtain ⟨S, hSC, hSr⟩ := exists_subset_card_eq (Nat.le_of_not_gt h)
        exact hbad S (hSC.trans hCA) hSr ⟨1, by decide,
          fun a ha b hb hab => hcop (hSC ha) (hSC hb) hab,
          fun a _ => ⟨a, by simp, by simp⟩⟩
      let P := C.biUnion Nat.primeFactors
      have hP : ∀ p ∈ P, p.Prime := fun p hp =>
        let ⟨_, _, h⟩ := mem_biUnion.mp hp; Nat.prime_of_mem_primeFactors h
      have hPcard : P.card ≤ (n + 1) * (r - 1) := by
        calc P.card ≤ C.card * (n + 1) := card_biUnion_le_card_mul _ _ _ fun a ha => by
              rw [← Nat.toFinset_factors, List.card_toFinset]
              exact a.primeFactorsList.dedup_sublist.length_le.trans_eq (hA a (hCA ha)).2
          _ ≤ (r - 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = (n + 1) * (r - 1) := Nat.mul_comm _ _
      have hcover : ∀ a ∈ A, ∃ p ∈ P, p ∣ a := by
        intro a ha
        by_contra hno
        have hc : ∀ b ∈ C, Nat.Coprime a b := fun b hb => by
          by_contra hnc
          obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
          exact hno ⟨p, mem_biUnion.mpr ⟨b, hb, hp.mem_primeFactors hpb (by have := (hA b (hCA hb)).1; omega)⟩, hpa⟩
        have hins : insert a C ∈ fam := mem_filter.mpr
          ⟨mem_powerset.mpr (insert_subset ha hCA),
            by rw [coe_insert]; exact hcop.insert fun b hb _ => ⟨hc b hb, (hc b hb).symm⟩⟩
        have haC : a ∈ C := by
          by_contra hnC; have := hmax _ hins; rw [card_insert_of_notMem hnC] at this; omega
        have h1 : a = 1 := by simpa using hc a haC
        have hΩ := (hA a ha).2; simp [h1] at hΩ
      have hsub : A ⊆ P.biUnion fun p => (range (n + 1)).biUnion fun j =>
          A.filter fun a => a.factorization p = j + 1 := fun a ha => by
        obtain ⟨p, hp, hpa⟩ := hcover a ha
        have hpos := (hP p hp).factorization_pos_of_dvd (by have := (hA a ha).1; omega) hpa
        have hle : a.factorization p ≤ n + 1 := by
          rw [← Nat.primeFactorsList_count_eq]
          exact List.count_le_length.trans_eq (hA a ha).2
        exact mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨a.factorization p - 1,
          mem_range.mpr (by omega), mem_filter.mpr ⟨ha, by omega⟩⟩⟩
      have hfiber : ∀ p ∈ P, ∀ j ∈ range (n + 1),
          (A.filter fun a => a.factorization p = j + 1).card ≤ (2 * r) ^ (n - j) * (n - j).factorial := by
        intro p hp j hj
        set e := j + 1; set q := p ^ e
        have hp' := hP p hp; have hq0 : q ≠ 0 := pow_ne_zero e hp'.ne_zero
        let S := A.filter fun a => a.factorization p = e
        let B := S.image fun a => a / q
        have hspec : ∀ a ∈ S, 1 ≤ a / q ∧ q * (a / q) = a ∧ Ω (a / q) = n - j ∧ Nat.Coprime (a / q) q := by
          intro a ha
          obtain ⟨haA, he⟩ := mem_filter.mp ha
          have ha0 : a ≠ 0 := by have := (hA a haA).1; omega
          have hdvd : q ∣ a := (hp'.pow_dvd_iff_le_factorization ha0).2 (by omega)
          have hpos : 0 < a / q := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_ne_zero hq0)
          have hmul : q * (a / q) = a := Nat.mul_div_cancel' hdvd
          have hΩ := cardFactors_mul hq0 hpos.ne'
          rw [hmul, cardFactors_apply_prime_pow hp', (hA a haA).2] at hΩ
          have hcop' : Nat.Coprime p (a / q) := by simpa only [he] using Nat.coprime_ordCompl hp' ha0
          exact ⟨hpos, hmul, by omega, hcop'.symm.pow_right e⟩
        have hcard : B.card = S.card := card_image_of_injOn fun a ha b hb hab => by
          rw [← (hspec a ha).2.1, ← (hspec b hb).2.1, hab]
        rw [← hcard]
        refine ih (n - j) (by omega) B ?_ ?_
        · intro b hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
          exact ⟨(hspec a ha).1, (hspec a ha).2.2.1⟩
        · intro T hTB hTc; rintro ⟨d, hd, hpair, hquot⟩
          have hinj : Function.Injective (q * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq0) h
          refine hbad (T.image (q * ·)) (fun x hx => ?_) (by rw [card_image_of_injective T hinj, hTc])
            ⟨q * d, Nat.mul_pos (Nat.pos_of_ne_zero hq0) hd, ?_, ?_⟩
          · obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
            obtain ⟨a, ha, rfl⟩ := mem_image.mp (hTB hb)
            rw [(hspec a ha).2.1]; exact (mem_filter.mp ha).1
          · intro x hx y hy hxy
            obtain ⟨b, hb, rfl⟩ := mem_image.mp hx; obtain ⟨c, hc, rfl⟩ := mem_image.mp hy
            rw [Nat.gcd_mul_left, hpair hb hc fun h => hxy (congrArg (q * ·) h)]
          · intro x hx
            obtain ⟨b, hb, rfl⟩ := mem_image.mp hx
            obtain ⟨c, hbc, hcd⟩ := hquot b hb
            obtain ⟨a, ha, rfl⟩ := mem_image.mp (hTB hb)
            exact ⟨c, by rw [hbc, Nat.mul_assoc],
              Nat.coprime_mul_iff_right.2 ⟨(hspec a ha).2.2.2.of_dvd_left ⟨d, by linarith⟩, hcd⟩⟩
      calc A.card ≤ ∑ p ∈ P, ∑ j ∈ range (n + 1), (A.filter fun a => a.factorization p = j + 1).card :=
            (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
        _ ≤ ∑ p ∈ P, ∑ j ∈ range (n + 1), (2 * r) ^ (n - j) * (n - j).factorial :=
            sum_le_sum fun p hp => sum_le_sum fun j hj => hfiber p hp j hj
        _ = P.card * ∑ j ∈ range (n + 1), (2 * r) ^ j * j.factorial := by
            simp only [show ∑ j ∈ range (n + 1), (2 * r) ^ (n - j) * (n - j).factorial =
                ∑ j ∈ range (n + 1), (2 * r) ^ j * j.factorial from by
                simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun j => (2 * r) ^ j * j.factorial) (n + 1),
              sum_const, smul_eq_mul]
        _ ≤ (n + 1) * (r - 1) * (2 * (2 * r) ^ n * n.factorial) :=
            Nat.mul_le_mul hPcard (sum_fact_le (2 * r) (by omega) n)
        _ ≤ (n + 1) * r * (2 * (2 * r) ^ n * n.factorial) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le r 1))
        _ = (2 * r) ^ (n + 1) * (n + 1).factorial := by
            rw [pow_succ, Nat.factorial_succ]; ring
