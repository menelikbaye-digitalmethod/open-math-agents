import FormalConjectures.ErdosProblems.«955»
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.ZMod.QuotientRing

open Filter Finset ArithmeticFunction
open scoped Topology Function ArithmeticFunction.sigma Classical

theorem OMA.solution : type_of% @Erdos955.erdos_955.variants.pollack_primes := by
  let allow (p : ℕ) := (range (p ^ 2)).filter fun r => ¬p ∣ r ∨ r = 0
  have callow {p : ℕ} (hp : p.Prime) : (allow p).card = p ^ 2 - (p - 1) := by
    let f : ℕ ↪ ℕ := ⟨(p * ·), fun _ _ h => mul_left_cancel₀ hp.ne_zero h⟩
    let bad := (Ico 1 p).map f
    have hbad : bad ⊆ range (p ^ 2) := fun _ hr => by
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hr
      exact mem_range.mpr (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (mem_Ico.mp hk).2 hp.pos)
    have heq : allow p = range (p ^ 2) \ bad := by
      ext r; simp only [allow, mem_filter, Finset.mem_sdiff]
      refine and_congr_right fun hr => ⟨?_, fun hb => ?_⟩
      · rintro (h | rfl) hb
        · obtain ⟨x, _, e⟩ := mem_map.mp hb; exact h ⟨x, e.symm⟩
        · obtain ⟨x, hx, e⟩ := mem_map.mp hb; have := (mem_Ico.mp hx).1; change p * x = 0 at e; nlinarith [hp.pos]
      · by_cases hd : p ∣ r
        · right; obtain ⟨x, rfl⟩ := hd; by_contra hm; apply hb
          have hx : 0 < x := by cases x <;> simp_all
          have hx' : x < p := by have h := mem_range.mp hr; rw [sq] at h; exact Nat.lt_of_mul_lt_mul_left h
          exact mem_map.mpr ⟨x, mem_Ico.mpr ⟨hx, hx'⟩, rfl⟩
        · exact Or.inl hd
    rw [heq, card_sdiff_of_subset hbad, card_range]; simp [bad, Nat.card_Ico]
  have hsieve {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) (ε : ℝ) (hε : 0 < ε) :
      ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ (p : ZMod q) = a) ∧
        ∀ᶠ N : ℕ in atTop, ∀ A ⊆ range N, (∀ n ∈ A, ∀ p ∈ P, p ∣ n → p ^ 2 ∣ n) → (A.card : ℝ) ≤ ε * N := by
    let recp (n : ℕ) : ℝ := if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0
    have hr0 (n : ℕ) : 0 ≤ recp n := by dsimp only [recp]; split_ifs <;> positivity
    have hdiv : ¬Summable recp := fun hs => by
      let R := vonMangoldt.residueClass a
      let d (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
      let F (k n : ℕ) : ℝ := d k * (R n / (n : ℝ) ^ (1 + d k))
      let G (n : ℕ) : ℝ := (if n.Prime then 0 else R n / (n : ℝ)) + recp n
      have hd (k : ℕ) : 0 < d k := by positivity
      have hd1 (k : ℕ) : d k ≤ 1 := (div_le_one₀ (by positivity : 0 < (k : ℝ) + 1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hdlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have hG : Summable G := by
        convert (vonMangoldt.summable_residueClass_non_primes_div a).add hs using 1
        funext n; dsimp only [G, R]; split_ifs <;> simp_all
      have hdom (k n : ℕ) : ‖F k n‖ ≤ G n := by
        have hF0 : 0 ≤ F k n := mul_nonneg (hd k).le (div_nonneg (vonMangoldt.residueClass_nonneg a n) (by positivity))
        rw [Real.norm_eq_abs, abs_of_nonneg hF0]
        rcases n.eq_zero_or_pos with rfl | hn; · simp [F, G, R, recp]
        have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
        by_cases hp : n.Prime
        · by_cases he : (n : ZMod q) = a
          · have hR : R n = Real.log n := by simp [R, vonMangoldt.residueClass, Set.indicator_of_mem, he, vonMangoldt_apply_prime hp]
            simp only [F, G, hp, if_true, zero_add, recp, he, and_self, hR]
            rw [Real.rpow_add hn', Real.rpow_one, Real.rpow_def_of_pos hn',
              show d k * (Real.log n / ((n : ℝ) * Real.exp (Real.log n * d k))) =
                (Real.log n * d k / Real.exp (Real.log n * d k)) * (n : ℝ)⁻¹ by ring]
            have haux : Real.log n * d k / Real.exp (Real.log n * d k) ≤ 1 :=
              (div_le_one₀ (Real.exp_pos _)).mpr (by linarith [Real.add_one_le_exp (Real.log n * d k)])
            simpa only [one_mul] using mul_le_mul_of_nonneg_right haux (inv_nonneg.mpr hn'.le)
          · have hR : R n = 0 := by simp [R, vonMangoldt.residueClass, Set.indicator_of_notMem, he]
            simp [F, G, recp, hp, he, hR]
        · simp only [G, hp, if_false, recp, false_and, add_zero]
          refine (mul_le_mul_of_nonneg_right (hd1 k) (div_nonneg (vonMangoldt.residueClass_nonneg a n) (by positivity))).trans ?_
          rw [one_mul]
          refine div_le_div_of_nonneg_left (vonMangoldt.residueClass_nonneg a n) hn' ?_
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith [hd k] : (1 : ℝ) ≤ 1 + d k)
      have hpt (n : ℕ) : Tendsto (fun k => F k n) atTop (𝓝 0) := by
        rcases n.eq_zero_or_pos with rfl | hn; · simp [F, R]
        have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
        have hp : Tendsto (fun k => (n : ℝ) ^ (1 + d k)) atTop (𝓝 (n : ℝ)) := by
          simp_rw [Real.rpow_def_of_pos hn']
          have harg : Tendsto (fun k => Real.log n * (1 + d k)) atTop (𝓝 (Real.log n)) := by
            simpa only [add_zero, mul_one] using (((tendsto_const_nhds (x := (1 : ℝ))).add hdlim).const_mul (Real.log n))
          simpa only [Function.comp_def, Real.exp_log hn'] using Real.continuous_exp.continuousAt.tendsto.comp harg
        simpa only [F, Pi.div_apply, Pi.mul_apply, zero_mul] using hdlim.mul ((tendsto_const_nhds (x := R n)).div hp hn'.ne')
      have hflim : Tendsto (fun k => ∑' n, F k n) atTop (𝓝 0) := by
        simpa using tendsto_tsum_of_dominated_convergence hG hpt (Eventually.of_forall hdom)
      obtain ⟨C, hC⟩ := vonMangoldt.LSeries_residueClass_lower_bound ha
      have hlo (k : ℕ) : (q.totient : ℝ)⁻¹ - d k * C ≤ ∑' n, F k n := by
        have hb := mul_le_mul_of_nonneg_left (hC (show 1 + d k ∈ Set.Ioc 1 2 from ⟨by linarith [hd k], by linarith [hd1 k]⟩)) (hd k).le
        rwa [show 1 + d k - 1 = d k by ring,
          show d k * ((q.totient : ℝ)⁻¹ / d k - C) = (q.totient : ℝ)⁻¹ - d k * C by field_simp [(hd k).ne'], ← tsum_mul_left] at hb
      have hl : Tendsto (fun k => (q.totient : ℝ)⁻¹ - d k * C) atTop (𝓝 ((q.totient : ℝ)⁻¹)) := by
        simpa using tendsto_const_nhds.sub (hdlim.mul_const C)
      exact (not_le_of_gt (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero))) (le_of_tendsto_of_tendsto' hl hflim hlo)
    obtain ⟨K, hK⟩ := (tendsto_atTop.mp ((not_summable_iff_tendsto_nat_atTop_of_nonneg hr0).mp hdiv) (-2 * Real.log (ε / 2))).exists
    let P := (range K).filter fun p : ℕ => p.Prime ∧ (p : ZMod q) = a
    have hP (p) (hp : p ∈ P) : p.Prime ∧ (p : ZMod q) = a := (mem_filter.mp hp).2
    refine ⟨P, hP, ?_⟩
    have hbig : -Real.log (ε / 2) ≤ ∑ p ∈ P, 1 / (2 * (p : ℝ)) := by
      have heq : ∑ p ∈ range K, recp p = ∑ p ∈ P, (p : ℝ)⁻¹ := by simp only [recp, P, sum_filter]
      have hhalf : (∑ p ∈ P, (p : ℝ)⁻¹) / 2 = ∑ p ∈ P, 1 / (2 * (p : ℝ)) := by
        rw [sum_div]; exact sum_congr rfl fun p _ => by rw [one_div, mul_inv]; ring
      rw [heq] at hK; rw [← hhalf]; linarith
    have hsmall : 2 * ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) ≤ ε := by
      have hle : ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) ≤ Real.exp (-(∑ p ∈ P, 1 / (2 * (p : ℝ)))) := by
        rw [← sum_neg_distrib, Real.exp_sum]
        refine prod_le_prod (fun p hp => by have : (2 : ℝ) ≤ p := (by exact_mod_cast (hP p hp).1.two_le); exact sub_nonneg.mpr ((div_le_one₀ (by linarith)).mpr (by linarith)))
          fun p _ => by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (2 * (p : ℝ))))
      calc _ ≤ 2 * Real.exp (-(∑ p ∈ P, 1 / (2 * (p : ℝ)))) := by gcongr
        _ ≤ 2 * Real.exp (Real.log (ε / 2)) := by gcongr; linarith
        _ = ε := by rw [Real.exp_log (by positivity : 0 < ε / 2)]; ring
    let sqp (p : ↥P) := p.1 ^ 2
    let M := ∏ p : ↥P, sqp p
    let K' := ∏ p : ↥P, (p.1 ^ 2 - (p.1 - 1))
    have hM : 0 < M := prod_pos fun p _ => pow_pos (hP _ p.2).1.pos _
    have hMp : (0 : ℝ) < M := by exact_mod_cast hM
    have hcop : Pairwise (Nat.Coprime on sqp) := fun a b hab =>
      (((Nat.coprime_primes (hP _ a.2).1 (hP _ b.2).1).mpr fun h => hab (Subtype.ext h)).pow_left _).pow_right _
    let iso := ZMod.prodEquivPi sqp hcop
    filter_upwards [eventually_ge_atTop M] with N hN A hA hgood
    let tag : ↥A → Fin (N / M + 1) × ((p : ↥P) → ↥(allow p.1)) := fun a =>
      (⟨a.1 / M, Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hA a.2)).le)⟩, fun p =>
        ⟨a.1 % sqp p, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos (hP _ p.2).1.pos _)),
          if hloc : p.1 ∣ a.1 % sqp p then Or.inr <| Nat.mod_eq_zero_of_dvd <| hgood a.1 a.2 p.1 p.2 <| by
            rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd a.1 (show p.1 ∣ sqp p from ⟨p.1, sq p.1⟩)]; exact Nat.mod_eq_zero_of_dvd hloc
          else Or.inl hloc⟩⟩)
    have htinj : Function.Injective tag := fun a b hab => by
      have hq : a.1 / M = b.1 / M := congrArg (fun x => x.1.1) hab
      have hr : a.1 % M = b.1 % M := (ZMod.natCast_eq_natCast_iff' _ _ _).mp <| iso.injective <| funext fun p => by
        change ZMod.prodEquivPi sqp hcop (a.1 : ZMod M) p = ZMod.prodEquivPi sqp hcop (b.1 : ZMod M) p
        simp only [ZMod.prodEquivPi_apply, map_natCast]
        exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (congrArg (fun x => (x.2 p).1) hab)
      exact Subtype.ext (by rw [← Nat.div_add_mod a.1 M, hq, hr, Nat.div_add_mod])
    have hcN : A.card ≤ (N / M + 1) * K' := by
      have hc := Fintype.card_le_of_injective tag htinj
      change Fintype.card ↥A ≤ Fintype.card (Fin (N / M + 1) × ((p : ↥P) → ↥(allow p.1))) at hc
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi] at hc
      have hl (p : ↥P) : (allow p.1).card = p.1 ^ 2 - (p.1 - 1) := callow (hP _ p.2).1
      simpa only [Fintype.card_coe, hl, K'] using hc
    have hprod : (K' : ℝ) / M ≤ ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) := by
      calc (K' : ℝ) / M = ∏ p : ↥P, (((p.1 ^ 2 - (p.1 - 1) : ℕ) : ℝ) / (p.1 : ℝ) ^ 2) := by dsimp only [K', M, sqp]; push_cast; rw [prod_div_distrib]
        _ ≤ ∏ p : ↥P, (1 - 1 / (2 * (p.1 : ℝ))) := prod_le_prod (fun _ _ => by positivity) fun p _ => by
            have hp := (hP _ p.2).1; have hc2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast hp.two_le
            have h2 : p.1 - 1 ≤ p.1 ^ 2 := (Nat.sub_le ..).trans (Nat.le_self_pow (by decide) _)
            rw [Nat.cast_sub h2, Nat.cast_sub hp.pos]; push_cast; field_simp; nlinarith
        _ = _ := prod_attach P fun p => (1 : ℝ) - 1 / (2 * p)
    have hNp : (0 : ℝ) < N := by exact_mod_cast hM.trans_le hN
    have hNM : (1 : ℝ) ≤ (N : ℝ) / M := (le_div_iff₀ hMp).mpr (by rw [one_mul]; exact_mod_cast hN)
    have hdivN : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := (le_div_iff₀ hMp).mpr (by exact_mod_cast Nat.div_mul_le_self N M)
    have hcR : (A.card : ℝ) ≤ (((N / M : ℕ) : ℝ) + 1) * K' := by exact_mod_cast hcN
    have hrat : (A.card : ℝ) / N ≤ ε := calc
      (A.card : ℝ) / N ≤ (((N / M : ℕ) : ℝ) + 1) * K' / N := by gcongr
      _ ≤ ((N : ℝ) / M + (N : ℝ) / M) * K' / N := by gcongr
      _ = 2 * ((K' : ℝ) / M) := by field_simp; ring
      _ ≤ 2 * ∏ p ∈ P, (1 - 1 / (2 * (p : ℝ))) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ ≤ ε := hsmall
    exact (div_le_iff₀ hNp).mp hrat
  rw [Set.HasDensity, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hp, hps⟩ := hsieve (-1 : ZMod 4) isUnit_one.neg (ε / 4) (by positivity)
  let η := ε / (4 * (P.card + 1)); let T := P.sup fun q => q ^ 2 + 1
  let badS (N q : ℕ) := (range N).filter fun n => ¬q ^ 2 ∣ σ 1 n
  have hbadS : ∀ᶠ N : ℕ in atTop, ∀ q ∈ P, ((badS N q).card : ℝ) ≤ η * N := (eventually_all_finset P).mpr fun q hq => by
    let : NeZero (q ^ 2) := ⟨pow_ne_zero _ (hp q hq).1.ne_zero⟩
    obtain ⟨Q, hQ, hQa⟩ := hsieve (-1 : ZMod (q ^ 2)) isUnit_one.neg η (by positivity)
    filter_upwards [hQa] with N hN
    refine hN _ (filter_subset _ _) fun n hn p hpQ hpn => by_contra fun hp2 => (mem_filter.mp hn).2 ?_
    obtain ⟨m, rfl⟩ := hpn
    have hco : p.Coprime m := (Nat.Prime.coprime_iff_not_dvd (hQ p hpQ).1).mpr fun ⟨l, hl⟩ => hp2 ⟨l, by rw [hl]; ring⟩
    have hpl : q ^ 2 ∣ p + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [(hQ p hpQ).2, neg_add_cancel])
    have hσ : σ 1 p = p + 1 := by simpa [(hQ p hpQ).1.divisors, (hQ p hpQ).1.ne_one, (hQ p hpQ).1.ne_one.symm, add_comm] using sigma_one_apply p
    rw [isMultiplicative_sigma.map_mul_of_coprime hco, hσ]; exact dvd_mul_of_dvd_left hpl _
  filter_upwards [eventually_ge_atTop (1 : ℕ), hps, hbadS, tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * (T : ℝ) / ε)] with N hN hs hσ hT
  let A := (range N).filter fun n => Nat.Prime (Erdos955.s n)
  let B := A.filter fun n : ℕ => T ≤ n ∧ ∀ q ∈ P, q ^ 2 ∣ σ 1 n
  have hBm (n : ℕ) : n ∈ B ↔ n ∈ A ∧ T ≤ n ∧ ∀ q ∈ P, q ^ 2 ∣ σ 1 n := by simp [B]
  let C := P.biUnion (badS N)
  have hcov : A ⊆ B ∪ (range T ∪ C) := fun n hn => by
    by_cases hsm : n < T; · exact mem_union_right _ (mem_union_left _ (mem_range.mpr hsm))
    by_cases hg : ∀ q ∈ P, q ^ 2 ∣ σ 1 n; · exact mem_union_left _ ((hBm n).mpr ⟨hn, Nat.le_of_not_gt hsm, hg⟩)
    push_neg at hg; obtain ⟨q, hq, hnq⟩ := hg
    exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨(mem_filter.mp hn).1, hnq⟩⟩))
  have hB : (B.card : ℝ) ≤ ε / 4 * N := hs B (fun n hn => (filter_subset _ _) ((hBm n).mp hn).1) fun n hn q hq hqn => by
    obtain ⟨hna, hnT, hnq⟩ := (hBm n).mp hn
    have hqT : q ^ 2 + 1 ≤ T := le_sup (f := fun q : ℕ => q ^ 2 + 1) hq
    have hqs : q ∣ Erdos955.s n := Nat.dvd_sub (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) (hnq q hq)) hqn
    have heq := (Nat.prime_dvd_prime_iff_eq (hp q hq).1 (mem_filter.mp hna).2).mp hqs
    obtain ⟨m, hm⟩ := hqn
    have hqm : q < m := by by_contra! hle; have := Nat.mul_le_mul_left q hle; rw [sq] at hqT; omega
    have hprop : m ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨q, by rw [hm, mul_comm]⟩,
      by rw [hm]; simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (hp q hq).1.one_lt ((hp q hq).1.pos.trans hqm)⟩
    have hsp : Erdos955.s n = ∑ d ∈ n.properDivisors, d := by
      rw [Erdos955.s, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; exact Nat.add_sub_cancel _ _
    have hle : m ≤ Erdos955.s n := hsp ▸ single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hprop
    omega
  have hC : (C.card : ℝ) ≤ ε / 4 * N := calc
    _ ≤ ∑ q ∈ P, ((badS N q).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ ∈ P, η * N := sum_le_sum hσ
    _ = (P.card : ℝ) * (η * N) := by simp
    _ ≤ ((P.card : ℝ) + 1) * (η * N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by dsimp only [η]; field_simp
  have hT' : (T : ℝ) ≤ ε / 4 * N := by have := (div_le_iff₀ hε).mp hT; linarith
  have hA : (A.card : ℝ) ≤ (3 * ε / 4) * N := by
    have hcnt : (A.card : ℝ) ≤ (B.card : ℝ) + (T : ℝ) + (C.card : ℝ) := by
      exact_mod_cast (by have := (card_le_card hcov).trans (card_union_le _ _); have := card_union_le (range T) C; rw [card_range] at this; omega : A.card ≤ B.card + T + C.card)
    linarith
  have hset : (A : Set ℕ) = {n | Nat.Prime (Erdos955.s n)} ∩ Set.Iio N := by ext; simp [A, and_comm]
  have hpd : ({n | Nat.Prime (Erdos955.s n)} : Set ℕ).partialDensity Set.univ N = (A.card : ℝ) / N := by
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio, ← hset, Set.ncard_coe_finset]
  rw [Real.dist_eq, hpd, sub_zero, abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr hA).trans_lt (by linarith)
