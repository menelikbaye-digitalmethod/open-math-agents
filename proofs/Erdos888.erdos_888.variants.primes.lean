import FormalConjectures.ErdosProblems.«888»

theorem OMA.solution : type_of% @Erdos888.erdos_888.variants.primes := by
  refine Asymptotics.IsBigO.of_bound 4 (Filter.eventually_atTop.mpr ⟨100, fun n hn => ?_⟩)
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_ge n
  rw [div_le_iff₀ hl] at hpi
  have hs : Real.log ((n : ℝ) + 1) ≤ (n + 1) / 8 - 1 + 3 * Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1) / 8 by positivity)
    rw [Real.log_div (by positivity) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h1
    push_cast at h1; linarith
  have hl2 := Real.log_two_gt_d9
  have hu2 := Real.log_two_lt_d9
  have hc : (n : ℝ) / Real.log n ≤ 4 * (Nat.primeCounting n : ℝ) := by
    rw [div_le_iff₀ hl]; nlinarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  refine hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by norm_num))
  let P := (Finset.range (n + 1)).filter Nat.Prime
  have hsub : P ⊆ Finset.Ioc 0 n := fun q hq => by
    rw [Finset.mem_filter, Finset.mem_range] at hq
    exact Finset.mem_Ioc.mpr ⟨hq.2.pos, by omega⟩
  have hcard : P.card = Nat.primeCounting n := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  classical
  apply Nat.le_findGreatest
  · have h := Finset.card_le_card hsub; rw [hcard, Nat.card_Ioc] at h; omega
  · refine ⟨P, ⟨hsub, fun a ha b hb c hc' d hd hab hbc hcd ⟨s, hs⟩ => ?_⟩, hcard⟩
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hc'' := (Finset.mem_filter.mp hc').2
    have hd' := (Finset.mem_filter.mp hd).2
    obtain ⟨t, rfl⟩ : a ∣ s := (ha'.dvd_mul.mp ⟨b * c * d, by rw [← hs]; ring⟩).elim id id
    have h3 : a ∣ b * c * d :=
      ⟨t * t, Nat.eq_of_mul_eq_mul_left ha'.pos (by rw [show a * (b * c * d) = a * b * c * d by ring, hs]; ring)⟩
    have hab' : a = b := by
      rcases ha'.dvd_mul.mp h3 with h | h
      · rcases ha'.dvd_mul.mp h with h | h
        · exact (Nat.prime_dvd_prime_iff_eq ha' hb').mp h
        · have := (Nat.prime_dvd_prime_iff_eq ha' hc'').mp h; omega
      · have := (Nat.prime_dvd_prime_iff_eq ha' hd').mp h; omega
    subst hab'
    have h4 : c * d = t * t :=
      Nat.eq_of_mul_eq_mul_left (mul_pos ha'.pos ha'.pos)
        (by rw [show a * a * (c * d) = a * a * c * d by ring, hs]; ring)
    obtain ⟨u, rfl⟩ : c ∣ t := (hc''.dvd_mul.mp ⟨d, h4.symm⟩).elim id id
    have hcd' : c = d :=
      (Nat.prime_dvd_prime_iff_eq hc'' hd').mp
        ⟨u * u, Nat.eq_of_mul_eq_mul_left hc''.pos (by rw [h4]; ring)⟩
    rw [hcd']
