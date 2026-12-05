import OMAStatements.S_oeis_a261312

namespace OMA.R_oeis_a261312_R1

open OMA.S_oeis_a261312 Finset Filter Topology

private theorem three_le_of_fibPrime {k : ℕ} (h : (Nat.fib k).Prime) : 3 ≤ k := by
  by_contra! hk
  interval_cases k <;> norm_num [Nat.fib] at h

private theorem no_proper_fibPrime_divisor {k d : ℕ} (h : (Nat.fib k).Prime)
    (hd : d ∣ k) (hle : 3 ≤ d) : d=k := by
  have hp := h.eq_one_or_self_of_dvd _ (Nat.fib_dvd d k hd)
  have htwo : Nat.fib 3=2 := by decide
  have hpos := Nat.fib_mono hle
  rw [htwo] at hpos
  rcases hp with h' | h'
  · omega
  · apply Nat.fib_strictMonoOn.injOn (show d∈Set.Ici 2 by simpa using (by omega : 2≤d))
      (show k∈Set.Ici 2 by simpa using (by have := three_le_of_fibPrime h; omega : 2≤k))
    exact h'

private theorem fibPrime_dvd_iff {k n : ℕ} (h : (Nat.fib k).Prime) :
    Nat.fib k ∣ Nat.fib n ↔ k ∣ n := by
  refine ⟨fun hd => ?_, Nat.fib_dvd k n⟩
  have he : Nat.fib (k.gcd n)=Nat.fib k := by rw [Nat.fib_gcd,Nat.gcd_eq_left hd]
  have hh := three_le_of_fibPrime (he ▸ h : (Nat.fib (k.gcd n)).Prime)
  have hg := no_proper_fibPrime_divisor h (Nat.gcd_dvd_left k n) hh
  exact hg ▸ Nat.gcd_dvd_right k n

private theorem isTerm_iff {n : ℕ} :
    IsTerm n ↔ 0<n ∧ ∀ k : ℕ, (Nat.fib k).Prime → ¬ k ∣ n := by
  constructor
  · rintro ⟨h,ha⟩
    exact ⟨h,fun k hp hd => ha k hp ((fibPrime_dvd_iff hp).mpr hd)⟩
  · rintro ⟨h,ha⟩
    exact ⟨h,fun k hp hd => ha k hp ((fibPrime_dvd_iff hp).mp hd)⟩

private theorem divisor_count (N m : ℕ) (hm : m > 0) :
    ((Icc 1 N).filter (m ∣ ·)).card = N/m := by
  classical
  rw [← (show (Icc 1 (N/m)).card = N/m by simp)]
  symm
  apply Finset.card_bij (fun i hi => i*m)
  · intro i hi
    have h := mem_Icc.mp hi
    have hpos : 0 < i*m := Nat.mul_pos (by omega) hm
    have hle : i*m ≤ N := (Nat.le_div_iff_mul_le hm).mp h.2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hle⟩, dvd_mul_left _ _⟩
  · intro a ha b hb h
    exact Nat.eq_of_mul_eq_mul_right hm h
  · intro j hj
    obtain ⟨hh,k,hk⟩ := mem_filter.mp hj
    have h := mem_Icc.mp hh
    refine ⟨k,mem_Icc.mpr ⟨?_,?_⟩,by rw [hk,mul_comm]⟩
    · by_contra! h'
      interval_cases k
      simp at hk
      omega
    · apply (Nat.le_div_iff_mul_le hm).mpr
      rw [mul_comm,← hk]
      exact h.2

private theorem proportion_finset (N : ℕ) :
    proportion N = (by
      classical
      exact (((Icc 1 N).filter IsTerm).card : ℝ) / N) := by
  classical
  unfold proportion
  congr 2
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq,Finset.mem_coe,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hn,ht⟩
    exact ⟨⟨by have := ht.1; omega,hn⟩,ht⟩
  · rintro ⟨⟨hn,hN⟩,ht⟩
    exact ⟨hN,ht⟩

private theorem sieve_upper (N : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, (Nat.fib k).Prime) :
    proportion N ≤ (((Icc 1 N).filter (fun n => ∀ k ∈ s, ¬ k ∣ n)).card : ℝ)/N := by
  classical
  rw [proportion_finset]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show (Icc 1 N).filter IsTerm ⊆
      (Icc 1 N).filter (fun n => ∀ k ∈ s, ¬ k ∣ n) from
    fun n hn => by
      obtain ⟨hN,h⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hN,fun k hk => (isTerm_iff.mp h).2 k (hs k hk)⟩)

private theorem sieve_lower (N M : ℕ) (hN : 0 < N) :
    let s := (range M).filter (fun k => (Nat.fib k).Prime)
    let t := (range (N+1)).filter (fun k => (Nat.fib k).Prime)
    (((Icc 1 N).filter (fun n => ∀ k ∈ s, ¬ k ∣ n)).card : ℝ)/N ≤
      proportion N + ∑ k ∈ t \ s, 1/(k:ℝ) := by
  classical
  intro s t
  let A := (Icc 1 N).filter IsTerm
  let B := (Icc 1 N).filter (fun n => ∀ k ∈ s, ¬ k ∣ n)
  let bad (k : ℕ) := (Icc 1 N).filter (k ∣ ·)
  have hIncl : B ⊆ A ∪ (t \ s).biUnion bad := by
    intro n hn
    obtain ⟨hn,hs⟩ := mem_filter.mp hn
    have hpos : 0 < n := by have := (mem_Icc.mp hn).1; omega
    by_cases h : ∀ k, (Nat.fib k).Prime → ¬ k ∣ n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,isTerm_iff.mpr ⟨hpos,h⟩⟩)
    · push Not at h
      obtain ⟨k,hp,hk⟩ := h
      have hkn := Nat.le_of_dvd hpos hk
      have hkt : k ∈ t := mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hn).2; omega),hp⟩
      have hks : k ∉ s := fun h' => hs k h' hk
      exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_sdiff.mpr ⟨hkt,hks⟩,mem_filter.mpr ⟨hn,hk⟩⟩)
  have hcard : B.card ≤ A.card + ∑ k ∈ t \ s, (bad k).card := by
    exact (card_le_card hIncl).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hcast : (B.card:ℝ) ≤ (A.card:ℝ) + ∑ k ∈ t \ s, ((bad k).card:ℝ) := by exact_mod_cast hcard
  have hnr : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  rw [proportion_finset]
  change (B.card:ℝ)/N ≤ (A.card:ℝ)/N + _
  apply (div_le_div_of_nonneg_right hcast hnr.le).trans
  rw [add_div,sum_div]
  refine add_le_add le_rfl ?_
  apply sum_le_sum
  intro k hk
  have hp := (mem_filter.mp (mem_sdiff.mp hk).1).2
  have hk3 := three_le_of_fibPrime hp
  have hkp : (0:ℝ) < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  change ((Icc 1 N).filter (k ∣ ·)).card / (N:ℝ) ≤ _
  rw [divisor_count _ _ (by omega)]
  apply (div_le_div_iff₀ hnr hkp).mpr
  simpa using (show ((N/k:ℕ):ℝ)*(k:ℝ) ≤ (N:ℝ) by exact_mod_cast Nat.div_mul_le_self N k)

private theorem exp_lower (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2) :
    Real.exp (-(2*x)) ≤ 1-x := by
  rw [Real.exp_neg,inv_eq_one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*x)) (show 0 ≤ 1-x by linarith)
  nlinarith [mul_nonneg hx (show 0 ≤ 1-2*x by linarith)]

private theorem sieve_exp_bounds (s : Finset ℕ) (hs : ∀ k ∈ s, (Nat.fib k).Prime) :
    Real.exp (-(2 * ∑ k ∈ s, 1/(k:ℝ))) ≤ (∏ k ∈ s, (1 - 1/(k:ℝ))) ∧
      (∏ k ∈ s, (1 - 1/(k:ℝ))) ≤ Real.exp (-(∑ k ∈ s, 1/(k:ℝ))) := by
  have hsmall (k : ℕ) (hk : k ∈ s) : (1:ℝ)/(k:ℝ) ≤ 1/2 := by
    have hne : (0:ℝ)<(k:ℝ) := by exact_mod_cast (by have := three_le_of_fibPrime (hs k hk); omega : 0 < k)
    apply (div_le_div_iff₀ hne (by norm_num : (0:ℝ)<2)).mpr
    have hkr : (3:ℝ) ≤ (k:ℝ) := by exact_mod_cast three_le_of_fibPrime (hs k hk)
    linarith
  constructor
  · rw [mul_sum,← sum_neg_distrib,Real.exp_sum]
    exact prod_le_prod (fun _ _ => (Real.exp_pos _).le) (fun k hk => exp_lower _ (by positivity) (hsmall k hk))
  · rw [← sum_neg_distrib,Real.exp_sum]
    exact prod_le_prod (fun k hk => by have := hsmall k hk; linarith)
      (fun k _ => by simpa [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(1/(k:ℝ))))

/-- The reciprocal indices of the prime Fibonacci numbers are summable. -/
def H1 : Prop :=
  Summable (fun k : ℕ => if (Nat.fib k).Prime then (1 : ℝ)/(k:ℝ) else 0)

/-- The density of avoiding divisibility by any index in a finite collection. -/
def H2 : Prop :=
  ∀ s : Finset ℕ, (∀ k ∈ s, (Nat.fib k).Prime) →
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun n => ∀ k ∈ s, ¬ k ∣ n)).card : ℝ) / (N:ℝ))
      atTop (𝓝 (∏ k ∈ s, (1 - 1/(k:ℝ))))

theorem exact_density (finiteLimit : H2) :
    let q := fun M : ℕ => ∏ k ∈ (range M).filter (fun k => (Nat.fib k).Prime), (1 - 1/(k:ℝ))
    let d := ⨅ M : ℕ, q M
    Tendsto proportion atTop (𝓝 d) ∧
      (0 < d ↔ Summable (fun k : ℕ => if (Nat.fib k).Prime then 1/(k:ℝ) else 0)) := by
  classical
  intro q d
  let f := fun k : ℕ => if (Nat.fib k).Prime then (1:ℝ)/(k:ℝ) else 0
  let s := fun M : ℕ => (range M).filter (fun k => (Nat.fib k).Prime)
  let P := fun M N : ℕ => (((Icc 1 N).filter (fun n => ∀ k ∈ s M, ¬ k ∣ n)).card : ℝ)/N
  have hP (M : ℕ) : Tendsto (P M) atTop (𝓝 (q M)) :=
    finiteLimit _ (fun k hk => (mem_filter.mp hk).2)
  have hPup (M N : ℕ) : proportion N ≤ P M N :=
    sieve_upper _ _ (fun k hk => (mem_filter.mp hk).2)
  have hf (k : ℕ) : 0 ≤ f k := by dsimp [f]; split <;> positivity
  have hsum (M : ℕ) : (∑ k ∈ s M, 1/(k:ℝ)) = ∑ k ∈ range M, f k := by
    dsimp [s,f]
    rw [sum_filter]
  have hbound (M : ℕ) :
      Real.exp (-(2 * ∑ k ∈ range M, f k)) ≤ q M ∧
      q M ≤ Real.exp (-(∑ k ∈ range M, f k)) := by
    rw [← hsum]
    exact sieve_exp_bounds _ (fun k hk => (mem_filter.mp hk).2)
  have hq0 (M : ℕ) : 0 ≤ q M := (Real.exp_pos _).le.trans (hbound M).1
  have hbdd : BddBelow (Set.range q) :=
    ⟨0,fun _ ⟨M,hM⟩ => hM ▸ hq0 M⟩
  have hdle (M : ℕ) : d ≤ q M := ciInf_le hbdd M
  have hd0 : 0 ≤ d := le_ciInf hq0
  have hant : Antitone q := by
    intro a b hab
    change (∏ k ∈ s b, (1 - 1/(k:ℝ))) ≤ ∏ k ∈ s a, (1 - 1/(k:ℝ))
    refine prod_le_prod_of_subset_of_le_one (filter_subset_filter _ (range_mono hab)) ?_ ?_
    · intro k hk
      have hp := (mem_filter.mp hk).2
      have hk3 : (3:ℝ) ≤ (k:ℝ) := by exact_mod_cast three_le_of_fibPrime hp
      have h := (div_le_iff₀ (show (0:ℝ)<(k:ℝ) by linarith)).mpr (show (1:ℝ) ≤ 1 * (k:ℝ) by linarith)
      linarith
    · intro k hk _
      have hx : (0:ℝ) ≤ 1/(k:ℝ) := by positivity
      linarith
  have hqt : Tendsto q atTop (𝓝 d) := tendsto_atTop_ciInf hant hbdd
  have hpos : 0 < d ↔ Summable f := by
    constructor
    · intro hd
      apply summable_of_sum_range_le hf (c := -Real.log d)
      intro M
      have h := (Real.log_le_iff_le_exp hd).mpr ((hdle M).trans (hbound M).2)
      linarith
    · intro hs
      have hlo (M : ℕ) : Real.exp (-(2 * ∑' k, f k)) ≤ q M := by
        apply le_trans _ (hbound M).1
        apply Real.exp_le_exp.mpr
        have h := hs.sum_le_tsum (range M) (fun k _ => hf k)
        linarith
      exact (Real.exp_pos _).trans_le (le_ciInf hlo)
  refine ⟨tendsto_order.mpr ⟨?_,?_⟩,hpos⟩
  · intro a ha
    by_cases ha0 : a < 0
    · exact Eventually.of_forall (fun N => ha0.trans_le (by unfold proportion; positivity))
    have hd : 0 < d := by linarith
    have hs := hpos.mp hd
    let ε := (d-a)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨M,hM⟩ := ((tendsto_order.mp hs.hasSum.tendsto_sum_nat).1
      ((∑' k, f k)-ε) (by linarith)).exists
    have hlarge := (tendsto_order.mp (hP M)).1 (d-ε) (by linarith [hdle M])
    filter_upwards [hlarge,eventually_ge_atTop (max M 1)] with N hN hNM
    have hMNL : s M ⊆ s (N+1) := filter_subset_filter _ (range_mono (by omega))
    have hsmall : (∑ k ∈ s (N+1) \ s M, 1/(k:ℝ)) < ε := by
      have hs' := sum_sdiff (f := fun k : ℕ => (1:ℝ)/(k:ℝ)) hMNL
      rw [hsum M,hsum (N+1)] at hs'
      have hle := hs.sum_le_tsum (range (N+1)) (fun k _ => hf k)
      linarith
    have hL := sieve_lower N M (by omega)
    change P M N ≤ proportion N + ∑ k ∈ s (N+1) \ s M, 1/(k:ℝ) at hL
    dsimp [ε] at hN hsmall
    linarith
  · intro a ha
    obtain ⟨M,hM⟩ := ((tendsto_order.mp hqt).2 a ha).exists
    filter_upwards [(tendsto_order.mp (hP M)).2 a hM] with N hN
    exact (hPup M N).trans_lt hN


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261312.main := by
  intro h₁ h₂
  obtain ⟨hLim, hPos⟩ := exact_density h₂
  exact ⟨_,hPos.mpr h₁,hLim⟩

end OMA.R_oeis_a261312_R1
