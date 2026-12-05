import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3
import Mathlib

/-!
In the 607 branch, if 223 divides n, 3967 does not divide n, and the
2-adic exponent is at least 20, there are at most 16 repeated odd primes.
The admissibility product controls the contribution from smooth odd parts.
An explicit check of small successors sharpens the finite path weights.
The path bounds build on Dugongue's 607-family reduction and
mattdorman's refinement (PR #42729), including the mod-3 leaf estimate.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

theorem one_le_prod_one_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb]
    have hab := ha b (Finset.mem_insert_self b s)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    nlinarith

-- prod (1 + c * a) is at most 1 + c * (prod (1 + a) - 1) for 0 ≤ c ≤ 1 and nonnegative a.
theorem prod_one_add_mul_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ) (c : ℚ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (1 + c * a i) ≤ 1 + c * (∏ i ∈ s, (1 + a i) - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    have hab := ha b (Finset.mem_insert_self b s)
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hQ := one_le_prod_one_add s a (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have h0 : 0 ≤ 1 + c * a b := by nlinarith
    calc (1 + c * a b) * ∏ i ∈ s, (1 + c * a i) ≤ (1 + c * a b) * (1 + c * (∏ i ∈ s, (1 + a i) - 1)) :=
          mul_le_mul_of_nonneg_left ih' h0
      _ ≤ 1 + c * ((1 + a b) * ∏ i ∈ s, (1 + a i) - 1) := by
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hc0 hab) (by linarith : (0 : ℚ) ≤ ∏ i ∈ s, (1 + a i) - 1))
            (by linarith : (0 : ℚ) ≤ 1 - c)]

-- A finite geometric sum with ratio 1/z is at most z/(z-1).
theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0

theorem mersenne_small7 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 131071) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  have hk17 : k < 17 := by
    by_contra h
    have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

-- The Mersenne leaves: weights at 3, 7, 31, 127, then 8191, then the tail from 131071 on.

theorem kk_bound {N Z : Finset ℕ} (hZ : Z ⊆ N) (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hY : ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097) :
    ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ 1 + 1 / (2097 * 2100) := by
  have h1 : ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ N, (1 + 1 / 8400 * (4 / (z : ℚ))) := by
    calc ∏ z ∈ Z, (1 + 1 / (z : ℚ) ^ 2) ≤ ∏ z ∈ Z, (1 + 1 / 8400 * (4 / (z : ℚ))) :=
          Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => by
            have hq : (2100 : ℚ) ≤ z := by exact_mod_cast hNb z (hZ hz)
            have hw : 1 / (z : ℚ) ≤ 1 / 2100 := one_div_le_one_div_of_le (by norm_num) hq
            have e1 : 1 / (z : ℚ) ^ 2 = (1 / (z : ℚ)) * (1 / (z : ℚ)) := by ring
            have e2 : (1 : ℚ) / 8400 * (4 / (z : ℚ)) = 1 / 2100 * (1 / (z : ℚ)) := by ring
            rw [e1, e2]
            have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℚ) ≤ 1 / (z : ℚ))
            linarith)
      _ ≤ ∏ z ∈ N, (1 + 1 / 8400 * (4 / (z : ℚ))) :=
          Finset.prod_le_prod_of_subset_of_one_le hZ (fun z _ => by positivity)
            (fun z _ _ => by
              have : (0 : ℚ) ≤ 1 / 8400 * (4 / (z : ℚ)) := by positivity
              linarith)
  have h2 := prod_one_add_mul_le N (fun z => 4 / (z : ℚ)) (1 / 8400) (by norm_num) (by norm_num)
    (fun z _ => by positivity)
  have h3 := h1.trans h2
  nlinarith

-- Admissibility gives the product of 1 + 4/z over N.
theorem adm_hY {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ∏ z ∈ N, (1 + 4 / (z : ℚ)) ≤ 2101 / 2097 := by
  rcases N.eq_empty_or_nonempty with rfl | hne
  · norm_num
  have hc : (1 : ℚ) ≤ N.card := by exact_mod_cast Finset.card_pos.mpr hne
  refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans hΛ
  have hq : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hN z hz).2.2
  have hz0 : (0 : ℚ) < z := by linarith
  rw [le_div_iff₀ (by linarith)]
  have hw : (z : ℚ) * (1 / (z : ℚ)) = 1 := by field_simp
  have e : (1 + 4 / (z : ℚ)) * ((z : ℚ) - 2 - N.card) =
      (z : ℚ) + 2 - N.card - 4 * (2 + N.card) * (1 / (z : ℚ)) := by
    field_simp
    ring
  rw [e]
  have : 0 ≤ 4 * (2 + (N.card : ℚ)) * (1 / (z : ℚ)) := by positivity
  linarith

theorem setup7 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h2 : 2 ∣ n) :
    ∃ (K K' : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (∀ c : ℕ, c.Prime → c ∣ K → c ∈ S) ∧ K ≤ K' ∧
      ((K' : ℚ) / K ≤ ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)) ∧
      ((2 ^ padicValNat 2 n + 1) * K' * ∏ p ∈ P, (p + 1) =
        2 ^ (padicValNat 2 n + 1) * K * ∏ p ∈ P, p) ∧
      (∀ q, q ∈ P ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrN
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hrN ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have E := kernel_balance h h2 hs
  rw [hfac] at E
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S), p.Prime ∧ p ≠ 2 :=
    fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hMmem : ∀ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S),
      z.Prime ∧ z ∈ S ∧ 2 ≤ n.factorization z := fun z hz => by
    obtain ⟨h1, hzN⟩ := Finset.mem_filter.mp hz
    have hzpf := Finset.mem_of_mem_erase h1
    have hzp := Nat.prime_of_mem_primeFactors hzpf
    exact ⟨hzp, hzN, (hzp.pow_dvd_iff_le_factorization hn0).mp ((hS z).mp hzN).2.2⟩
  have hK : ∀ c : ℕ, c.Prime →
      c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z ^ n.factorization z →
      c ∈ S := fun c hc hd => by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨hzp, hzN, _⟩ := hMmem z hz
    rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
    exact hzN
  have hratio : ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S),
        (1 + z ^ n.factorization z) : ℕ) : ℚ) /
      ((∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z ^ n.factorization z : ℕ) : ℚ) ≤
      ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    refine (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun z hz => (hMmem z hz).2.1)
        (fun z _ => by positivity)
        (fun z _ _ => by
          have : (0 : ℚ) ≤ 1 / (z : ℚ) ^ 2 := by positivity
          linarith))
    · positivity
    · obtain ⟨hzp, hzN, he⟩ := hMmem z hz
      have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
      have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ hz1 he
      have hz2 : (0 : ℚ) < (z : ℚ) ^ 2 := by positivity
      rw [div_le_iff₀ (by linarith)]
      have h1 : 1 ≤ (z : ℚ) ^ n.factorization z / (z : ℚ) ^ 2 := by
        rw [le_div_iff₀ hz2]
        linarith
      have e : (1 + 1 / (z : ℚ) ^ 2) * (z : ℚ) ^ n.factorization z =
          (z : ℚ) ^ n.factorization z + (z : ℚ) ^ n.factorization z / (z : ℚ) ^ 2 := by ring
      rw [e]
      linarith
  have hK1 : ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z ^ n.factorization z ≤
      ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), (1 + z ^ n.factorization z) :=
    Finset.prod_le_prod' fun z _ => Nat.le_add_left _ _
  refine ⟨_, _, _, hP, hK, hK1, hratio, E, fun q => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hq2, hqp, hqn, _⟩, hqN⟩
    exact ⟨hqp, hq2, hqn, hqN⟩
  · rintro ⟨hqp, hq2, hqn, hqN⟩
    exact ⟨⟨hq2, hqp, hqn, hn0⟩, hqN⟩

theorem quad_tail : ∀ (n : ℕ) (Q : Finset ℕ) (X : ℕ), Q.card = n → 4 ≤ X → (∀ q ∈ Q, X ≤ q + 1) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1) →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
  intro n
  induction n with
  | zero =>
    intro Q X hQ hX _ _
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q X hcard hX hge hq4
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have hXq : X ≤ q + 1 := hge q hqQ
    have ih' := ih (Q.erase q) (4 * (q + 1)) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hq4 q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hq4 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    have hXq' : (X : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hXq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) *
            (3 * ((4 * (q + 1) : ℕ) : ℚ) / (3 * ((4 * (q + 1) : ℕ) : ℚ) - 8)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ 3 * ((q : ℚ) + 1) / (3 * ((q : ℚ) + 1) - 8) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem fiber3 {u : ℕ} (hu : 3 ≤ u) (_ : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
  have hq4 : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨h3, k, hk, he⟩ := hQ q hq
    obtain ⟨h3', k', hk', he'⟩ := hQ q' hq'
    have hkk : k < k' := by
      by_contra hcon
      have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    by_cases h1 : k' = k + 1
    · subst h1
      rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 2) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      have e : 2 ^ (k + 2) * u = 4 * (2 ^ k * u) := by ring
      omega
  have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  by_cases h1 : u % 3 = 1
  · have hge : ∀ q ∈ Q, 2 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨_, k, hk, he⟩ := hQ q hq
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have : 2 ^ 1 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    have h := quad_tail Q.card Q (2 * u) rfl (by omega) hge hq4
    rw [if_pos h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 4) ≠ 0 := by linarith
    have hB : (3 * ((2 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 4 / (3 * (u : ℚ) - 4) = 3 * (u : ℚ) / (3 * (u : ℚ) - 4) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring
  · have hge : ∀ q ∈ Q, 4 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨h3, k, hk, he⟩ := hQ q hq
      by_cases hk1 : k = 1
      · subst hk1
        omega
      · have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
    have h := quad_tail Q.card Q (4 * u) rfl (by omega) hge hq4
    rw [if_neg h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 2) ≠ 0 := by linarith
    have hB : (3 * ((4 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 2 / (3 * (u : ℚ) - 2) = 3 * (u : ℚ) / (3 * (u : ℚ) - 2) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring

theorem nleaf3 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (L : Finset ℕ)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤
      (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    split_ifs
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod
    (g := fun u : ℕ => 1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber3 (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U
    (fun u : ℕ => (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) hx0
  have hP0 : (0 : ℚ) ≤
      ∏ u ∈ U, (1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤
      1 - ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

theorem xw_le {u c : ℕ} (hc : 2 ≤ c) (hu : c ≤ u) :
    (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have huq : (c : ℚ) ≤ u := by exact_mod_cast hu
  have h1 : 4 / (3 * (u : ℚ) - 4) ≤
      4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
    have e : 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) =
        4 * (c : ℚ) / ((3 * (c : ℚ) - 4) * u) := by
      field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith
  split_ifs
  · exact h1
  · refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

theorem mersenne_bound11 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h1, by omega⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q < 8191))
    (fun q => q < 131071) β
  have hmid : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q ≤
      β 8191 := by
    have hsub : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071) ⊆ {8191} := by
      intro q hq
      obtain ⟨hqL2, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, _⟩ := hmemT q hqL2
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small7 (hLp q hqL) hk hlt
      rw [Finset.mem_singleton]
      omega
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (hmemT i (Finset.mem_filter.mp hi).1).1).1.le)
      (fun i hi _ => by rw [Finset.mem_singleton.mp hi]; exact h8)
    rwa [Finset.prod_singleton] at h
  have htail : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
      32768 / 32767 := by
    have hmemT2 : ∀ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
        q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨(hmemT q h1).1, by omega⟩
    have hle : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT2 q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT2 q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT2 q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT2 q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT2 q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnnA : (0 : ℚ) ≤
      ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hnnB : (0 : ℚ) ≤
      ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hM : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  rw [← hsplit, ← hsplit2]
  exact mul_le_mul hsmall (mul_le_mul hmid htail hnnB (by linarith))
    (mul_nonneg hnnA hnnB) hM

theorem masterU {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf3 (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    refine mersenne_bound11 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

private def smoothCost : ℚ := 4 / 3 * (31512 / 31508) * (4 / (2097 * 20))

private theorem sum_smooth {N U : Finset ℕ}
    (hn : ∀ z ∈ N, z.Prime ∧ N.card + 3 ≤ z)
    (hmin : ∀ z ∈ N, 10504 ≤ z)
    (hc : 17 ≤ N.card)
    (hadm : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097)
    (hu : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      smoothCost := by
  have hUge : ∀ u ∈ U, 10504 ≤ u := by
    intro u um
    obtain ⟨h0, h1, hr⟩ := hu u um
    exact (hmin _ (hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero h0))
  have hweight : ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4)
      else 2 / (3 * (u : ℚ) - 2)) ≤ ∑ u ∈ U, 4 / 3 * (31512 / 31508) * (1 / (u : ℚ)) := by
    refine Finset.sum_le_sum fun u um => ?_
    have h := xw_le (c := 10504) (by decide) (hUge u um)
    norm_num at h ⊢
    exact h
  rw [← Finset.mul_sum] at hweight
  have h1U : 1 ∉ U := fun hm => (hu 1 hm).2.1 rfl
  have hs := smooth_recip N (fun z hz => (hn z hz).1) (insert 1 U) (fun u um => by
    rcases Finset.mem_insert.mp um with rfl | um
    · exact ⟨one_ne_zero, fun r hr hd => (hr.not_dvd_one hd).elim⟩
    · exact ⟨(hu u um).1, (hu u um).2.2⟩)
  rw [Finset.sum_insert h1U] at hs
  let y : ℕ → ℚ := fun z => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)) - 1
  have hs20 : (20 : ℚ) ≤ (N.card : ℚ) + 3 := by exact_mod_cast (by omega : 20 ≤ N.card + 3)
  have posDen (z : ℕ) (zm : z ∈ N) : (0 : ℚ) < z - 2 - (N.card : ℚ) := by
    have h := (hn z zm).2
    have h' : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast h
    linarith
  have ratio (z : ℕ) (zm : z ∈ N) :
      y z = ((N.card : ℚ) + 3) / ((z : ℚ) - 2 - (N.card : ℚ)) := by
    dsimp [y]
    field_simp [(posDen z zm).ne']
    <;> ring
  have hy (z : ℕ) (zm : z ∈ N) : 0 ≤ y z := by
    rw [ratio z zm]
    exact div_nonneg (by positivity) (posDen z zm).le
  have cmp :
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ ∏ z ∈ N, (1 + 1 / 20 * y z) := by
    refine Finset.prod_le_prod (fun z zm => ?_) (fun z zm => ?_)
    · have hz : (10504 : ℚ) ≤ z := by exact_mod_cast hmin z zm
      exact div_nonneg (by linarith) (by linarith)
    · have hz : (10504 : ℚ) ≤ z := by exact_mod_cast hmin z zm
      have den := posDen z zm
      have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
      have eq : (z : ℚ) / ((z : ℚ) - 1) = 1 + 1 / ((z : ℚ) - 1) := by
        field_simp [hz1]
        <;> ring
      rw [eq, ratio z zm, ← mul_div_assoc]
      have hc' : (1 : ℚ) ≤ 1 / 20 * ((N.card : ℚ) + 3) := by linarith
      have hs0 : (0 : ℚ) ≤ N.card := Nat.cast_nonneg _
      have hed : (z : ℚ) - 2 - (N.card : ℚ) ≤ (z : ℚ) - 1 := by linarith
      exact add_le_add_right ((one_div_le_one_div_of_le den hed).trans
        (div_le_div_of_nonneg_right hc' den.le)) 1
  have prodBound := prod_one_add_mul_le N y (1 / 20) (by norm_num) (by norm_num) hy
  have hw : ∏ z ∈ N, (1 + y z) =
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    apply Finset.prod_congr rfl
    intro z _
    dsimp [y]
    ring
  rw [hw] at prodBound
  simp only [Nat.cast_one, div_one] at hs
  have sm := hs.trans (cmp.trans prodBound)
  have hmass : ∑ u ∈ U, 1 / (u : ℚ) ≤ 4 / (2097 * 20) := by linarith
  exact hweight.trans (mul_le_mul_of_nonneg_left hmass (by norm_num : (0 : ℚ) ≤ 4 / 3 * (31512 / 31508)))

private theorem min_repeated {N : Finset ℕ} (hc : 17 ≤ N.card)
    (had1 : ∀ z ∈ N, N.card + 3 ≤ z)
    (had2 : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ N, 10504 ≤ z := by
  intro z zm
  have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3.cardinal_bound zm had1 had2
  omega


private def cases : List (ℕ × ℕ × List ℕ) := [
  (31, 130001, [37633, 63487]),
  (223, 400001, []),
  (607, 150001, [19423, 37633]),
  (8191, 130001, [16381]),
  (16381, 400001, []),
  (19423, 150001, []),
  (37633, 400001, [])]

private def corePrimes : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}

private theorem support_shape {t : ℕ} (h0 : t ≠ 0) (hsmall : t < 2223)
    (h : ∀ r ∈ t.primeFactors, r ∈ ({2, 31, 223, 607} : Finset ℕ)) :
    ∃ a ∈ List.range 12, ∃ b ∈ List.range 3, ∃ c ∈ List.range 2, ∃ d ∈ List.range 2,
      t = 2 ^ a * 31 ^ b * 223 ^ c * 607 ^ d := by
  have small_exp {p e : ℕ} (hp : p.Prime) (high : t < p ^ e) : t.factorization p < e := by
    by_contra! he
    exact high.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) ((hp.pow_dvd_iff_le_factorization h0).mpr he))
  refine ⟨_, List.mem_range.mpr (small_exp (p := 2) (e := 12) (by norm_num) (hsmall.trans (by norm_num))),
    _, List.mem_range.mpr (small_exp (p := 31) (e := 3) (by norm_num) (hsmall.trans (by norm_num))),
    _, List.mem_range.mpr (small_exp (p := 223) (e := 2) (by norm_num) (hsmall.trans (by norm_num))),
    _, List.mem_range.mpr (small_exp (p := 607) (e := 2) (by norm_num) (hsmall.trans (by norm_num))), ?_⟩
  have total := Nat.prod_factorization_pow_eq_self h0
  rw [Finsupp.prod, Nat.support_factorization] at total
  have extend : (∏ p ∈ t.primeFactors, p ^ t.factorization p) =
      ∏ p ∈ ({2, 31, 223, 607} : Finset ℕ), p ^ t.factorization p := by
    refine Finset.prod_subset (fun r rm => h r rm) fun p _ pm => ?_
    have z : t.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using pm)
    rw [z, pow_zero]
  rw [extend, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton] at total
  simpa only [mul_assoc] using total.symm

private def trialDivisor (p : ℕ) : ℕ :=
  if p = 4855 then 5 else
  if p = 7135 then 5 else
  if p = 13825 then 5 else
  if p = 15871 then 59 else
  if p = 28543 then 17 else
  if p = 32761 then 181 else
  if p = 38845 then 5 else
  if p = 55303 then 29 else
  if p = 65527 then 7 else
  if p = 75265 then 5 else
  if p = 77695 then 5 else
  if p = 99457 then 271 else
  if p = 114175 then 5 else
  if p = 131047 then 7 else
  if p = 221215 then 5 else
  if p = 270721 then 11 else
  if p = 301063 then 7 else
  if p = 397831 then 7 else
  1

private def classify (c b : ℕ) (allowed : List ℕ) (t : ℕ) : Prop :=
  let p := 2 * c * t - 1
  p < b → 2223 ≤ p → p % 3 = 1 → p ≠ 3967 →
  (¬ 31 * 31 ∣ p + 1) → p ∈ allowed ∨
    (1 < trialDivisor p ∧ trialDivisor p < p ∧ trialDivisor p ∣ p)

private instance (c b : ℕ) (allowed : List ℕ) (t : ℕ) : Decidable (classify c b allowed t) := by
  unfold classify
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
private theorem table {row : ℕ × ℕ × List ℕ} (hr : row ∈ cases) :
    ∀ a ∈ List.range 12, ∀ b ∈ List.range 3, ∀ c ∈ List.range 2, ∀ d ∈ List.range 2,
      classify row.1 row.2.1 row.2.2 (2 ^ a * 31 ^ b * 223 ^ c * 607 ^ d) := by
  have verify : ∀ r ∈ cases,
      ∀ a ∈ List.range 12, ∀ b ∈ List.range 3, ∀ c ∈ List.range 2, ∀ d ∈ List.range 2,
        classify r.1 r.2.1 r.2.2 (2 ^ a * 31 ^ b * 223 ^ c * 607 ^ d) := by decide +kernel
  exact verify _ hr

private theorem case_data {row : ℕ × ℕ × List ℕ} (hr : row ∈ cases) :
    Odd row.1 ∧ 0 < row.1 ∧ row.2.1 < 2 * row.1 * 2223 ∧
      ∀ q ∈ corePrimes, ¬ row.1 ∣ q + 1 := by
  have verify : ∀ r ∈ cases, Odd r.1 ∧ 0 < r.1 ∧ r.2.1 < 2 * r.1 * 2223 ∧
      ∀ q ∈ corePrimes, ¬ r.1 ∣ q + 1 := by decide +kernel
  exact verify _ hr

private theorem core_gap {K K' m : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (base : corePrimes ⊆ P) {p : ℕ} (hp : p ∈ P) (outside : p ∉ corePrimes) : 2223 ≤ p := by
  have h := S_abund hP (K_pos hN hK) hKK E (Finset.insert_subset hp base)
  rw [Finset.prod_insert outside, Finset.prod_insert outside] at h
  have e1 : ∏ q ∈ corePrimes, (q + 1) = 16735272960 := by decide
  have e2 : ∏ q ∈ corePrimes, q = 8371401045 := by decide
  rw [e1, e2] at h
  omega

private theorem test_parent {K K' m : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (base : corePrimes ⊆ P) (hmin : ∀ z ∈ N, 10504 ≤ z)
    (missing : 3967 ∉ P)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223)
    (T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607)
    (row : ℕ × ℕ × List ℕ) (hr : row ∈ cases) {p : ℕ} (hp : p ∈ P)
    (hd : row.1 ∣ p + 1) : p ∈ row.2.2 ∨ row.2.1 ≤ p := by
  by_cases large : row.2.1 ≤ p
  · exact Or.inr large
  left
  obtain ⟨ho, hpos, hbd, hbase⟩ := case_data hr
  have gap : 2223 ≤ p := core_gap hP hN hK hKK E base hp (fun hm => hbase p hm hd)
  obtain ⟨edge, _, _, _, _, noSquare, _, _⟩ := facts hP hK E
  have p2 : 2 ∣ p + 1 := by
    rcases (hP p hp).1.eq_two_or_odd with h | h
    · omega
    · omega
  have hprod : 2 * row.1 ∣ p + 1 := (Nat.coprime_two_left.mpr ho).mul_dvd_of_dvd_of_dvd p2 hd
  obtain ⟨t, ht⟩ := hprod
  have hlt : t < 2223 := by
    by_contra! hm
    have hh := Nat.mul_le_mul_left (2 * row.1) hm
    omega
  have td : t ∣ p + 1 := by
    rw [ht]
    exact dvd_mul_left t (2 * row.1)
  have primes : ∀ r ∈ t.primeFactors, r ∈ ({2, 31, 223, 607} : Finset ℕ) := by
    intro r rm
    by_cases r2 : r = 2
    · simp [r2]
    have rq := Nat.prime_of_mem_primeFactors rm
    have rd := Nat.dvd_of_mem_primeFactors rm
    have rlt := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp rm).2.2) rd).trans_lt hlt
    have rdiv := rd.trans td
    have rN : r ∉ N := fun hm => (hmin r hm).not_gt (by omega)
    have rP := edge r rq r2 rN p hp rdiv
    have rb : r ∈ corePrimes := by
      by_contra hh
      exact (core_gap hP hN hK hKK E base rP hh).not_gt rlt
    simp only [corePrimes, Finset.mem_insert, Finset.mem_singleton] at rb
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases rb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have := T3 p hp rdiv
      omega
    · have := T5 p hp rdiv
      omega
    · have := T7 p hp rdiv
      omega
    · have := T19 p hp rdiv
      omega
    all_goals simp
  have mod3 : p % 3 = 1 := by
    have hnd : ¬ 3 ∣ p := by
      intro div
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp div
      omega
    by_contra hm
    have d3 : 3 ∣ p + 1 := by omega
    have := T3 p hp d3
    omega
  have sq : ¬ 31 * 31 ∣ p + 1 :=
    noSquare 31 (by decide) (by decide) (fun hz => by have := hmin 31 hz; omega) p hp
  have eq : 2 * row.1 * t - 1 = p := by omega
  have t0 : t ≠ 0 := by
    rintro rfl
    simp at ht
  obtain ⟨a, ha, b, hb, c, hc, d, hd, shape⟩ := support_shape t0 hlt primes
  have final := table hr a ha b hb c hc d hd
  rw [← shape] at final
  unfold classify at final
  simp only [eq] at final
  rcases final (by omega) gap mod3 (fun h => missing (h ▸ hp)) sq with mem | ⟨small, big, div⟩
  · exact mem
  · have h := (hP p hp).1.eq_one_or_self_of_dvd _ div
    omega


private def weight (p : ℕ) : ℚ :=
  if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * 150002 / 150000)))) else
  if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * 150002 / 150000))) else
  if p = 7 then 8 / 7 * (224 / 223 * 400002 / 400000) else
  if p = 19 then 20 / 19 * (608 / 607 * (19424 / 19423 * 150002 / 150000)) else
  if p = 31 then 32 / 31 * (37634 / 37633 * 400002 / 400000) else
  if p = 127 then 1 else
  if p = 223 then 224 / 223 * 400002 / 400000 else
  if p = 607 then 608 / 607 * (19424 / 19423 * 150002 / 150000) else
  if p = 8191 then 8192 / 8191 * (16382 / 16381 * 400002 / 400000) else
  if p = 16381 then 16382 / 16381 * 400002 / 400000 else
  if p = 19423 then 19424 / 19423 * 150002 / 150000 else
  if p = 37633 then 37634 / 37633 * 400002 / 400000 else
  ((p : ℚ) + 1) / ((p : ℚ) - 1)


private theorem weight_range {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h127 : 127 ∉ P) {p : ℕ} (hp : p ∈ P) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases e3 : p = 3
  · subst p; norm_num [weight]
  by_cases e5 : p = 5
  · subst p; norm_num [weight]
  by_cases e7 : p = 7
  · subst p; norm_num [weight]
  by_cases e19 : p = 19
  · subst p; norm_num [weight]
  by_cases e31 : p = 31
  · subst p; norm_num [weight]
  by_cases e127 : p = 127
  · subst p; exact absurd hp h127
  by_cases e223 : p = 223
  · subst p; norm_num [weight]
  by_cases e607 : p = 607
  · subst p; norm_num [weight]
  by_cases e8191 : p = 8191
  · subst p; norm_num [weight]
  by_cases e16381 : p = 16381
  · subst p; norm_num [weight]
  by_cases e19423 : p = 19423
  · subst p; norm_num [weight]
  by_cases e37633 : p = 37633
  · subst p; norm_num [weight]
  rw [show weight p = ((p : ℚ) + 1) / ((p : ℚ) - 1) from by simp [weight, e3, e5, e7, e19, e31, e127, e223, e607, e8191, e16381, e19423, e37633]]
  exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩

private theorem weight_step {K K' m : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (base : corePrimes ⊆ P) (hmin : ∀ z ∈ N, 10504 ≤ z)
    (missing : 3967 ∉ P) (h127 : 127 ∉ P)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223)
    (T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607)
    {p : ℕ} (hp : p ∈ P) {c : ℕ} (hc : c ∈ P) (hd : c ∣ p + 1)
    (hnw : weight c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1)) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have hB := fun p hp => weight_range hP h127 (p := p) hp
  have test_edge := test_parent hP hN hK hKK E base hmin missing T3 T5 T7 T19
  by_cases eC3 : c = 3
  · subst c
    obtain rfl := T3 p hp hd
    norm_num [weight]
  by_cases eC5 : c = 5
  · subst c
    obtain rfl := T5 p hp hd
    norm_num [weight]
  by_cases eC7 : c = 7
  · subst c
    obtain rfl := T7 p hp hd
    norm_num [weight]
  by_cases eC19 : c = 19
  · subst c
    obtain rfl := T19 p hp hd
    norm_num [weight]
  by_cases eC31 : c = 31
  · subst c
    rcases test_edge (31, 130001, [37633, 63487]) (by decide) hp hd with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num [weight]
      · exact step_ge (t := 63487) (by decide) le_rfl
          (hB _ hp).2 (by norm_num [weight])
    · exact step_ge (t := 130001) (by decide) h (hB _ hp).2 (by norm_num [weight])
  by_cases eC127 : c = 127
  · subst c
    exact absurd hc h127
  by_cases eC223 : c = 223
  · subst c
    rcases test_edge (223, 400001, []) (by decide) hp hd with h | h
    · exact (List.not_mem_nil h).elim
    · exact step_ge (t := 400001) (by decide) h (hB _ hp).2 (by norm_num [weight])
  by_cases eC607 : c = 607
  · subst c
    rcases test_edge (607, 150001, [19423, 37633]) (by decide) hp hd with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · norm_num [weight]
      · exact step_ge (t := 37633) (by decide) le_rfl
          (hB _ hp).2 (by norm_num [weight])
    · exact step_ge (t := 150001) (by decide) h (hB _ hp).2 (by norm_num [weight])
  by_cases eC8191 : c = 8191
  · subst c
    rcases test_edge (8191, 130001, [16381]) (by decide) hp hd with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      subst p
      norm_num [weight]
    · exact step_ge (t := 130001) (by decide) h (hB _ hp).2 (by norm_num [weight])
  by_cases eC16381 : c = 16381
  · subst c
    rcases test_edge (16381, 400001, []) (by decide) hp hd with h | h
    · exact (List.not_mem_nil h).elim
    · exact step_ge (t := 400001) (by decide) h (hB _ hp).2 (by norm_num [weight])
  by_cases eC19423 : c = 19423
  · subst c
    rcases test_edge (19423, 150001, []) (by decide) hp hd with h | h
    · exact (List.not_mem_nil h).elim
    · exact step_ge (t := 150001) (by decide) h (hB _ hp).2 (by norm_num [weight])
  by_cases eC37633 : c = 37633
  · subst c
    rcases test_edge (37633, 400001, []) (by decide) hp hd with h | h
    · exact (List.not_mem_nil h).elim
    · exact step_ge (t := 400001) (by decide) h (hB _ hp).2 (by norm_num [weight])
  exact (hnw (by simp [weight, eC3, eC5, eC7, eC19, eC31, eC127, eC223, eC607, eC8191, eC16381, eC19423, eC37633])).elim

set_option maxHeartbeats 2000000 in
/-- A positive thick 607-and-223 branch with enough repeated primes forces 3967. -/
theorem force_3967 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (bound : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (ha : 20 ≤ padicValNat 2 n) (hc : 17 ≤ S.card)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n) : 3967 ∣ n := by
  by_contra missing
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by norm_num : 1 ≤ 20).trans ha)
  have hN : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((rep z).mp hz).1, hadm z hz⟩
  have low := min_repeated hc (fun z hz => (hadm z hz).2) bound
  have low2100 : ∀ z ∈ S, 2100 ≤ z := fun z hz => (by norm_num : 2100 ≤ 10504).trans (low z hz)
  obtain ⟨K, K', P, hP, hK, hKK, hKr0, E, hmem⟩ := setup7 hn rep h2
  have hKr := hKr0.trans (kk_bound (N := S) (Z := S) subset_rfl low2100 (adm_hY hN bound))
  have ordinary {p : ℕ} (pr : p.Prime) (p2 : p ≠ 2) (div : p ∣ n) (pSmall : p < 10504) :
      p ∈ P := (hmem p).mpr ⟨pr, p2, div, fun hz => (low p hz).not_gt pSmall⟩
  have a3 := ordinary (p := 3) (by norm_num) (by norm_num) h3 (by norm_num)
  have a5 := ordinary (p := 5) (by norm_num) (by norm_num) h5 (by norm_num)
  have a7 := ordinary (p := 7) (by norm_num) (by norm_num) h7 (by norm_num)
  have a19 := ordinary (p := 19) (by norm_num) (by norm_num) h19 (by norm_num)
  have a31 := ordinary (p := 31) (by norm_num) (by norm_num) h31 (by norm_num)
  have a223 := ordinary (p := 223) (by norm_num) (by norm_num) h223 (by norm_num)
  have a607 := ordinary (p := 607) (by norm_num) (by norm_num) h607 (by norm_num)
  have base : corePrimes ⊆ P := by
    intro p hp
    simp only [corePrimes, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a3
    · exact a5
    · exact a7
    · exact a19
    · exact a31
    · exact a223
    · exact a607
  have missingP : 3967 ∉ P := fun hp => missing ((hmem 3967).mp hp).2.2.1
  have no127 : 127 ∉ P := by
    intro hp
    have outside127 : 127 ∉ corePrimes := by simp [corePrimes]
    exact (by norm_num : ¬ (2223 : ℕ) ≤ 127)
      (core_gap (K := K) (K' := K') (m := padicValNat 2 n) (N := S) (P := P)
        hP hN hK hKK E base hp outside127)
  obtain ⟨_, _, uniqueParent, _, _, _, _, _⟩ := facts hP hK E
  have outside {p : ℕ} (hp : p < 10504) : p ∉ S := fun hz => (low p hz).not_gt hp
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    uniqueParent 3 (by norm_num) (by norm_num) (outside (p := 3) (by norm_num)) p hp 5 a5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    uniqueParent 5 (by norm_num) (by norm_num) (outside (p := 5) (by norm_num)) p hp 19 a19 hd (by norm_num)
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    uniqueParent 7 (by norm_num) (by norm_num) (outside (p := 7) (by norm_num)) p hp 223 a223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    uniqueParent 19 (by norm_num) (by norm_num) (outside (p := 19) (by norm_num)) p hp 607 a607 hd (by norm_num)
  refine masterU hP hN hK hKr low2100 smoothCost (by norm_num [smoothCost])
    (fun U hu => sum_smooth (N := S) (U := U) (fun z hz => ⟨(hN z hz).1, (hN z hz).2.2⟩)
      low hc bound hu) E ha T3 weight (fun p hp => weight_range hP no127 hp) ?_ ?_ ?_ ?_
  · intro p hp c hc hd _ hnw
    exact weight_step hP hN hK hKK E base low missingP no127 T3 T5 T7 T19 hp hc hd hnw
  · norm_num [weight]
  · norm_num [weight]
  · norm_num [weight, smoothCost]


/-- With 223 present and 3967 absent, only repeated supports of size at most
16 remain. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n →
    2 ≤ S.card →
    (∀ k t p : ℕ, 1 < k → Odd t → padicValNat 2 n = 2 ^ k * t →
      p.Prime → p ∣ Nat.fermatNumber k → p % 3 = 2 →
      p ∈ S ∧ 2101 * (S.card + 3) ≤ 4 * (p + 1)) →
    (padicValNat 2 n % 8192 = 4096 →
      ({114689, 26017793, 63766529, 190274191361, 1256132134125569} : Finset ℕ) ⊆ S) →
    223 ∣ n → ¬ 3967 ∣ n → S.card ≤ 16 →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1500000 in/-- The complementary support cases. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n →
    2 ≤ S.card →
    (∀ k t p : ℕ, 1 < k → Odd t → padicValNat 2 n = 2 ^ k * t →
      p.Prime → p ∣ Nat.fermatNumber k → p % 3 = 2 →
      p ∈ S ∧ 2101 * (S.card + 3) ≤ 4 * (p + 1)) →
    (padicValNat 2 n % 8192 = 4096 →
      ({114689, 26017793, 63766529, 190274191361, 1256132134125569} : Finset ℕ) ⊆ S) →
    (¬ 223 ∣ n ∨ 3967 ∣ n) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 19 (max A B), ?_⟩
  intro n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h607 hcard hfermat hF12
  by_cases small : padicValNat 2 n ≤ 19
  · exact small.trans (le_max_left _ _)
  by_cases relevant : 223 ∣ n ∧ ¬ 3967 ∣ n
  · have smallSupport : S.card ≤ 16 := by
      by_contra! tooMany
      exact relevant.2 (force_3967 hn hS hadm hprod
        (Nat.succ_le_of_lt (lt_of_not_ge small)) (Nat.succ_le_of_lt tooMany)
        h3 h5 h7 h19 h31 relevant.1 h607)
    exact (hA n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall
      h607 hcard hfermat hF12 relevant.1 relevant.2 smallSupport).trans
      ((le_max_left A B).trans (le_max_right _ _))
  · have h : ¬ 223 ∣ n ∨ 3967 ∣ n := by
      by_cases h223 : 223 ∣ n
      · exact Or.inr (Classical.byContradiction fun hno => relevant ⟨h223, hno⟩)
      · exact Or.inl h223
    exact (hB n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall
      h607 hcard hfermat hF12 h).trans ((le_max_right A B).trans (le_max_right _ _))


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1
