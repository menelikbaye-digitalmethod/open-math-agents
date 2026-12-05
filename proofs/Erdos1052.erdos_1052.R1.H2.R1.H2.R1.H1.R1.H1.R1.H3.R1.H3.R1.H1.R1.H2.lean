import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1

/-! The least repeated odd prime 7927 cannot have odd valuation in the physical
hypotheses of H2. This specializes the Graham forest of the registered C7/C11/C16
modules and uses the component collision from @Pixelstorm44 in PR 41991. -/
namespace OMA.OddMinimum7927
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
def weight (u : ℕ) : ℚ :=
  if u = 7927 then 1/300000 else
    if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem fiber_bound {u : ℕ} (hu : 3≤u) (h3 : u%3≠0) (Q : Finset ℕ)
    (hQ : ∀q∈Q, q.Prime ∧ (q+1)%3=2 ∧ ∃k, 1≤k ∧ q+1=2^k*u) :
    ∏q∈Q, (((q:ℚ)+1)/((q:ℚ)-1)) ≤ 1+weight u := by
  by_cases special : u=7927
  · subst u
    have comp : ∀k∈Finset.range 7, 1≤k →
        ∃d∈({3,5,29,83}:Finset ℕ), 1<d ∧ d<2^k*7927-1 ∧ d∣2^k*7927-1 := by decide +kernel
    have miss : ∀k∈Finset.range 7, 1≤k → ¬ Nat.Prime (2^k*7927-1) := by
      intro k hk hk1 hp
      obtain ⟨d,_,one,lt,hit⟩ := comp k hk hk1
      rcases (Nat.dvd_prime hp).mp hit with h|h <;> omega
    have tail := fiber3 (u:=64*7927) (by decide) (by decide) Q (by
      intro q hq
      obtain ⟨prime,res,k,hk,e⟩ := hQ q hq
      have hk7 : 7≤k := by
        by_contra! lt
        have ep : q=2^k*7927-1 := by omega
        exact miss k (mem_range.mpr lt) hk (ep ▸ prime)
      refine ⟨res,k-6,by omega,?_⟩
      calc q+1=2^((k-6)+6)*7927 := by rwa [show k-6+6=k by omega]
           _ = 2^(k-6)*(64*7927) := by rw [pow_add]; ring)
    exact tail.trans (by norm_num [weight])
  · simpa [weight,special] using fiber3 hu h3 Q (fun q hq => (hQ q hq).2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem reciprocal_cap {N : Finset ℕ} (pr : ∀z∈N,z.Prime ∧ 7927≤z)
    (geom : ∀z∈N,N.card+3≤z)
    (adm : (∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))))≤2101/2097) :
    (∏z∈N,((z:ℚ)/(z-1))) ≤ 1+1/3130 := by
  by_cases card : N.card≤2
  · calc (∏z∈N,((z:ℚ)/(z-1))) ≤ ∏_z∈N,(7927/7926:ℚ) := by
           apply prod_le_prod
           · intro z hz
             have h : (7927:ℚ)≤z := by exact_mod_cast (pr z hz).2
             exact div_nonneg (by linarith) (by linarith)
           · intro z hz
             have h : (7927:ℚ)≤z := by exact_mod_cast (pr z hz).2
             rw [div_le_iff₀ (by linarith)]
             linarith
         _ = (7927/7926:ℚ)^N.card := prod_const _
         _ ≤ (7927/7926:ℚ)^2 := pow_le_pow_right₀ (by norm_num) card
         _ ≤ _ := by norm_num
  · have total : (∏z∈N,(1+6/(z:ℚ)))≤2101/2097 := by
      refine (prod_le_prod (fun z hz => by positivity) (fun z hz => ?_)).trans adm
      have g : (N.card:ℚ)+3≤z := by exact_mod_cast geom z hz
      have cnt : (3:ℚ)≤N.card := by exact_mod_cast (by omega : 3≤N.card)
      have zp : (0:ℚ)<z := by exact_mod_cast (pr z hz).1.pos
      rw [le_div_iff₀ (by linarith)]
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr cnt) zp.le]
    have scaled := prod_one_add_mul_le N (fun z => 6/(z:ℚ)) (167/1000)
      (by norm_num) (by norm_num) (fun _ _ => by positivity)
    have pre : (∏z∈N,((z:ℚ)/(z-1))) ≤ ∏z∈N,(1+(167/1000)*(6/(z:ℚ))) := by
      apply prod_le_prod
      · intro z hz
        have h : (7927:ℚ)≤z := by exact_mod_cast (pr z hz).2
        exact div_nonneg (by linarith) (by linarith)
      · intro z hz
        have h : (7927:ℚ)≤z := by exact_mod_cast (pr z hz).2
        have zp : (0:ℚ)<z := by linarith
        rw [div_le_iff₀ (by linarith)]
        field_simp
        linarith
    linarith

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem weighted_mass {N : Finset ℕ} (member : 7927∈N) (pr : ∀z∈N,z.Prime ∧ 7927≤z)
    (geom : ∀z∈N,N.card+3≤z)
    (adm : (∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))))≤2101/2097)
    (U : Finset ℕ) (smooth : ∀u∈U,u≠0 ∧ u≠1 ∧ ∀r,r.Prime → r∣u → r∈N) :
    ∑u∈U,weight u ≤ 1/3800 := by
  let T := U.erase 7927
  have only (u : ℕ) (hu : u∈T) : u≠7927 ∧ u∈U := mem_erase.mp hu
  have low (u : ℕ) (hu : u∈T) : 7927≤u := by
    obtain ⟨nz,one,fac⟩ := smooth u (only u hu).2
    exact (pr _ (fac _ (Nat.minFac_prime one) (Nat.minFac_dvd u))).2.trans
      (Nat.minFac_le (Nat.pos_of_ne_zero nz))
  have one : 1∉T := fun h => (smooth 1 (only 1 h).2).2.1 rfl
  have absent : 7927∉T := by simp [T]
  have recips := smooth_recip N (fun z hz => (pr z hz).1) (insert 1 (insert 7927 T)) (by
    intro u hu
    rcases mem_insert.mp hu with rfl | rest
    · exact ⟨one_ne_zero,fun _ rp h => (rp.not_dvd_one h).elim⟩
    rcases mem_insert.mp rest with rfl | h
    · refine ⟨by decide, fun r rp hits => ?_⟩
      have eq := (Nat.prime_dvd_prime_iff_eq rp (pr 7927 member).1).mp hits
      exact eq ▸ member
    · exact ⟨(smooth u (only u h).2).1,(smooth u (only u h).2).2.2⟩)
  have cap := reciprocal_cap pr geom adm
  rw [sum_insert (by simp [one]), sum_insert absent] at recips
  norm_num only [Nat.cast_one,div_one,Nat.cast_ofNat] at recips
  have mass : (∑u∈T,1/(u:ℚ)) ≤ 1/3130-1/7927 := by linarith
  have each : (∑u∈T,weight u) ≤ ∑u∈T,4/3*(3*(7927:ℚ)/(3*7927-4))*(1/(u:ℚ)) := by
    apply sum_le_sum
    intro u hu
    rw [weight,if_neg (only u hu).1]
    exact xw_le (c:=7927) (by decide) (low u hu)
  rw [←mul_sum] at each
  have both : (∑u∈U,weight u) ≤ 1/300000 + ∑u∈T,weight u := by
    by_cases h : 7927∈U
    · rw [← Finset.add_sum_erase U weight h]
      change weight 7927 + _ ≤ _
      simp [weight,T]
    · simp [T,Finset.erase_eq_of_notMem h]
  linarith

end OMA.OddMinimum7927

namespace OMA.OddMinimum7927
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem nleaf7927 {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, weight u ≤ D)
    (L : Finset ℕ) (hprime : ∀q∈L,q.Prime)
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
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ weight u := fun u hu' => by
    have huq : (3 : ℚ) ≤ u := by exact_mod_cast (h3 u hu').1
    unfold weight
    split_ifs
    · norm_num
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (by linarith)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + weight u)
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber_bound (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨hprime q hqL, (hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => weight u) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + weight u) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, weight u := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem master7927 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, weight u ≤ D)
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
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf7927 (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _
      (fun q hq => (hP q (hLP _ (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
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
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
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

end OMA.OddMinimum7927

namespace OMA.OddMinimum7927
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem excluded_model {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (large : ∀z∈N,z.Prime ∧ 7927≤z) (geom : ∀z∈N,N.card+3≤z)
    (adm : (∏z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ))))≤2101/2097)
    (member : 7927∈N)
    (hK : ∀c : ℕ,c.Prime → c∣K → c∈N) (hKr : (K':ℚ)/K≤1+1/(2097*2100))
    (E : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*(∏p∈P,p)) (hm : 20 ≤ m)
    (T3 : ∀p∈P,3∣p+1 → p=5) (T5 : ∀p∈P,5∣p+1 → p=19)
    (T7 : ∀p∈P,7∣p+1 → p=223) (T31 : ∀p∈P,31∣p+1 → p=991)
    (T223 : ∀p∈P,223∣p+1 → p=1783) (h127 : 127∉P)
    (donor19 : ∀p∈P,19∣p+1 → 65000≤p) (free991 : ∀p∈P,¬991∣p+1) : False := by
  have hN : ∀z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z := fun z hz =>
    ⟨(large z hz).1,by have := (large z hz).2; omega,geom z hz⟩
  have hNb : ∀z∈N,2100≤z := fun z hz => le_trans (by decide) (large z hz).2
  obtain ⟨_,_,_,_,_,S4b,_,_⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * ((20 / 19 * (65001 / 64999)))) else
      if p = 5 then 6 / 5 * ((20 / 19 * (65001 / 64999))) else
      if p = 19 then (20 / 19 * (65001 / 64999)) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991) else
      if p = 991 then 992 / 991 else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * ((20 / 19 * (65001 / 64999)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * ((20 / 19 * (65001 / 64999))) := by rw [hβ]; norm_num
  have b19 : β 19 = (20 / 19 * (65001 / 64999)) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master7927 hP hN hK hKr hNb (1/3800) (by norm_num) (weighted_mass member large geom adm) E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := donor19 p hp hd
      rw [b19]
      exact step_ge (t := 65000) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      exact (free991 p hp hd).elim
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num


end OMA.OddMinimum7927

namespace OMA.OddMinimum7927
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem donor19_floor {p : ℕ} (hp : p.Prime) (low : 1899≤p) (hd : 19∣p+1)
    (hsq : ¬19*19∣p+1)
    (gap : ∀r : ℕ, r.Prime → r≠2 → r<1783 → r∣p+1 → r=19) :
    65000≤p := by
  by_contra! top
  obtain ⟨e,m,odd,form⟩ := split_odd hp (by omega) (by decide) hd
  have positive : 1≤2^e := Nat.one_le_two_pow
  by_cases unit : m=1
  · subst m
    rw [mul_one] at form
    have e11 : e<11 := by
      by_contra! large
      have h := Nat.pow_le_pow_right (by decide : 0<2) large
      change 2048≤2^e at h
      omega
    have tab : ∀ k∈Finset.range 11, 1899≤38*2^k-1 →
        ∃d∈({3,11,71,167}:Finset ℕ), 1<d ∧ d<38*2^k-1 ∧ d∣38*2^k-1 := by decide +kernel
    have eq : 38*2^e-1=p := by omega
    have hit := tab e (mem_range.mpr e11)
    rw [eq] at hit
    obtain ⟨d,_,one,lt,div⟩ := hit low
    rcases (Nat.dvd_prime hp).mp div with h|h <;> omega
  · obtain ⟨r,k,rp,r2,rfl,hk⟩ := odd_prime_factor odd unit
    have div : r∣p+1 := ⟨2*19*2^e*k,by rw [form]; ring⟩
    have rle : r≤2^e*(r*k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ positive)
    have rsmall : r<1783 := by
      generalize 2^e*(r*k)=j at rle form
      omega
    have eq := gap r rp r2 rsmall div
    subst r
    exact hsq ⟨2*2^e*k,by rw [form]; ring⟩

end OMA.OddMinimum7927

namespace OMA.OddMinimum7927
open Finset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem collision {n z p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hp : p ∈ n.primeFactors) (hne : z ≠ p)
    (he : n.factorization p = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqs : ¬ q^2 ∣ n) (hqp : q ∣ p+1) : ¬ q ∣ z^n.factorization z+1 := by
  intro hd
  have sub : ({z,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({z,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne, he, pow_one, prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hd : q ∣ 1+z^n.factorization z)
      (by simpa [Nat.add_comm] using hqp : q ∣ 1+p)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

/- An odd exponent at the repeated minimum 7927 consumes the simple prime 991.
The statement uses the original unitary balance and only the indicated branch data. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem impossible_minimum {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (geom : ∀z∈S,S.card+3≤z)
    (adm : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hm : 20≤padicValNat 2 n) (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (zm : 7927∈S) (lo : ∀z∈S,7927≤z) (odd : Odd (n.factorization 7927)) :
    False := by
  have h2 : 2∣n := dvd_of_one_le_padicValNat ((by decide : 1≤20).trans hm)
  have sp (z : ℕ) (hz : z∈S) := ((hS z).mp hz).1
  have large (z : ℕ) (hz : z∈S) := And.intro (sp z hz) (lo z hz)
  have ad (z : ℕ) (hz : z∈S) : z.Prime ∧ 128≤z ∧ S.card+3≤z :=
    ⟨sp z hz,(by decide : 128≤7927).trans (lo z hz),geom z hz⟩
  have low (z : ℕ) (hz : z∈S) : 2100≤z := (by decide : 2100≤7927).trans (lo z hz)
  obtain ⟨K,K',P,pr,pK,_,ratio,E,mem⟩ := setup7 hn hS h2
  have upper := ratio.trans (kk_bound subset_rfl low (adm_hY ad adm))
  have ns (q : ℕ) (hq : q<2100) : q∉S := fun h => (not_le_of_gt hq) (low q h)
  have inside {p : ℕ} (pp : p.Prime) (pd : p∣n) (lt : p<2100) (p2 : p≠2) : p∈P :=
    (mem p).mpr ⟨pp,p2,pd,ns p lt⟩
  obtain ⟨closure,_,uniq,_,_,nosquare,_,_⟩ := facts pr pK E
  have h127 : 127∉P := by
    intro mem127
    have all := small 127 (pr 127 mem127).1 ((mem 127).mp mem127).2.2.1 (by decide)
    clear * - all
    omega
  have zpow : 7927^2∣n := ((hS 7927).mp zm).2.2
  have zmem : 7927∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨sp 7927 zm, (dvd_pow_self 7927 (by decide : 2≠0)).trans zpow,hn.2.ne'⟩
  have root : 7927+1 ∣ 7927^n.factorization 7927+1 := by
    simpa using odd.nat_add_dvd_pow_add_pow 7927 1
  have consumed (q : ℕ) (qp : q.Prime) (q2 : q≠2) (lt : q<2100) (hit : q∣7927+1) (p : ℕ) (hp : p∈P) :
      ¬q∣p+1 := by
    intro edge
    obtain ⟨pp,p2,pd,out⟩ := (mem p).mp hp
    have pn : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,pd,hn.2.ne'⟩
    have ps : ¬p^2∣n := fun h => out ((hS p).mpr ⟨pp,p2,h⟩)
    have hp0 := pp.factorization_pos_of_dvd hn.2.ne' pd
    have hp1 := (pp.pow_dvd_iff_le_factorization hn.2.ne').not.mp ps
    have qs : ¬q^2∣n := fun h => ns q lt ((hS q).mpr ⟨qp,q2,h⟩)
    exact collision hn zmem pn (fun eq => out (eq ▸ zm)) (by clear * - hp0 hp1; omega) qp q2 qs edge (hit.trans root)
  have fixed (q t : ℕ) (qp : q.Prime) (tp : t.Prime) (q2 : q≠2) (t2 : t≠2)
      (ql : q<2100) (tl : t<2100) (tn : t∣n) (edge : q∣t+1) :
      ∀p∈P,q∣p+1 → p=t :=
    fun p hp h => uniq q qp q2 (ns q ql) p hp t (inside tp tn tl t2) h edge
  have t3 := fixed 3 5 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h5 (by decide)
  have t5 := fixed 5 19 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h19 (by decide)
  have t7 := fixed 7 223 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h223 (by decide)
  have t31 := fixed 31 991 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h991 (by decide)
  have t223 := fixed 223 1783 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) h1783 (by decide)
  have free991 := consumed 991 (by norm_num) (by decide) (by decide) (by decide)
  apply excluded_model pr large geom adm zm pK upper E hm t3 t5 t7 t31 t223 h127 _ free991
  intro p hp hd
  have p1899 : 1899≤p := by
    by_contra! lowP
    have options := small p (pr _ hp).1 ((mem p).mp hp).2.2.1 lowP
    clear * - options hd
    rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hd
  apply donor19_floor (pr _ hp).1 p1899 hd (nosquare 19 (by decide) (by decide) (ns _ (by decide)) p hp)
  intro r rp r2 rsmall hit
  have rm := closure r rp r2 (ns r (rsmall.trans (by decide : 1783<2100))) p hp hit
  have options := small r rp ((mem r).mp rm).2.2.1 (rsmall.trans (by decide : 1783<1899))
  have different (d : ℕ) (dlt : d<1899) (equal : p=d) : False :=
    (Nat.not_le_of_gt dlt) (equal ▸ p1899)
  rcases options with h|h|h|h|h|h|h|h|h
  · exact (r2 h).elim
  · exact (different 5 (by decide) (t3 p hp (h ▸ hit))).elim
  · exact (different 19 (by decide) (t5 p hp (h ▸ hit))).elim
  · exact (different 223 (by decide) (t7 p hp (h ▸ hit))).elim
  · exact h
  · exact (different 991 (by decide) (t31 p hp (h ▸ hit))).elim
  · exact (different 1783 (by decide) (t223 p hp (h ▸ hit))).elim
  · exact (free991 p hp (h ▸ hit)).elim
  · exact (Nat.lt_irrefl 1783 (h ▸ rsmall)).elim

end OMA.OddMinimum7927

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n _ hn _ S reps geo adm _ _ d5 _ d19 _ _ _ _ small d223 d991 d1783 ha _ _ _ _ mem low odd
  exact (OMA.OddMinimum7927.impossible_minimum hn reps (fun p hp => (geo p hp).2) adm
    ((by decide : 20≤48).trans ha) d5 d19 d223 d991 d1783 small mem low odd).elim
