import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R1

/-! A shifted parent with a nontrivial core divisor spends at least one prime factor
of the core. It determines its unique support prime after the power of two and
the core divisor have been removed. -/

private theorem core_parent_count {c : ℕ} {S X : Finset ℕ} (hc : Odd c)
    (support : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ c)
    (balance : (∏ s ∈ S, ordCompl[2] (1+s)) ∣ c * ∏ s ∈ S, s)
    (sub : X ⊆ S)
    (witness : ∀ q ∈ X, ∃ s ∈ S, ∃ j k : ℕ,
      1 < k ∧ k ∣ c ∧ 1+s = 2^j*k*q) :
    X.card ≤ ∑ p ∈ c.primeFactors, c.factorization p := by
  classical
  let parents := fun p : ℕ => S.filter (fun s => p ∣ ordCompl[2] (1+s))
  let B := c.primeFactors.biUnion parents
  choose s hs j k hk hkc he using fun x : X => witness x x.property
  have not_even : ¬ 2 ∣ c := by obtain ⟨u, hu⟩ := hc; omega
  have mem (x : X) : s x ∈ B := by
    let p := (k x).minFac
    have hpk : p ∣ k x := Nat.minFac_dvd _
    have hpc := hpk.trans (hkc x)
    have hprime : p.Prime := Nat.minFac_prime (by have := hk x; omega)
    have hdiv : p ∣ 1 + s x := by
      rw [he x]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpk _) _
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hprime, hpc, hc.pos.ne'⟩,
      Finset.mem_filter.mpr ⟨hs x, Nat.dvd_ordCompl_of_dvd_not_dvd hdiv
        (fun heven => not_even (heven.trans hpc))⟩⟩
  let f : X → B := fun x => ⟨s x, mem x⟩
  have inj : Function.Injective f := by
    intro x y h
    have same : s x = s y := congrArg Subtype.val h
    have hx := support x (sub x.property)
    have hxy : (x : ℕ) ∣ 2^(j y)*k y*(y : ℕ) := by
      rw [← he y, ← same, he x]
      exact dvd_mul_left _ _
    rcases hx.1.dvd_mul.mp hxy with hmul | hy
    · rcases hx.1.dvd_mul.mp hmul with hpow | hcore
      · have hle := Nat.le_of_dvd (by decide : 0 < 2) (hx.1.dvd_of_dvd_pow hpow)
        have hge := hx.2.1
        omega
      · exact (hx.2.2 (hcore.trans (hkc y))).elim
    · exact Subtype.ext (((support y (sub y.property)).1.dvd_iff_eq hx.1.ne_one).mp hy).symm
  calc
    X.card ≤ B.card := Finset.card_le_card_of_injective (f := f) inj
    _ ≤ ∑ p ∈ c.primeFactors, (parents p).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      have budget := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget hc.pos.ne'
        (fun q hq => (support q hq).1)
        (fun q (_ : q ∈ S) => (Nat.ordCompl_pos 2 (by omega : 1+q ≠ 0)).ne')
        balance (Nat.prime_of_mem_primeFactors hp)
      have outside : p ∉ S := fun h => (support p h).2.2 (Nat.dvd_of_mem_primeFactors hp)
      simpa only [if_neg outside, Nat.add_zero] using budget

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R1.H2 := by
  classical
  intro c hc _
  refine ⟨0, ∑ p ∈ c.primeFactors, c.factorization p, ?_⟩
  intro a S b u _ _ hinterval support balance E
  apply core_parent_count hc (S := S)
    (fun p hp => ⟨(support p hp).1, (Finset.mem_Icc.mp (hinterval hp)).1,
      fun hpc => (support p hp).2 (dvd_mul_of_dvd_right hpc _)⟩)
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.odd_demands_divide balance)
  · intro q hq
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  · intro q hq
    obtain ⟨_, s, hs, j, k, hk, hkc, _, _, he, _⟩ := Finset.mem_filter.mp hq
    exact ⟨s, hs, j, k, hk, hkc, he⟩
