import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2

/-!
This branch contradicts the forced factor 5. We specialize the path-weight
proof of `ThreeSevenSmall.small_mem` from @jakubkrcmar's merged sibling
reduction. The master product and the 3-adic budget are due to @adammcarter.
The smaller Mersenne weights also apply when 7 is present.
-/
namespace SoleThreeSevenFive
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

private def B (q : ℕ) : ℚ := ((q : ℚ) + 1) / (q - 1 : ℚ)
private def beta (q : ℕ) : ℚ :=
  if q = 3 then 1 else if q = 5 then 4/3 else if q = 7 then 64/51 else if q = 11 then 8/7 else
  if q = 13 then 56/51 else if q = 17 then 12/11 else if q = 23 then 18/17 else B q

private theorem shape {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) :
    1 + 1/(p : ℚ) ≤ beta p ∧ beta p ≤ B p := by
  unfold beta
  split_ifs with h h h h h h h
  all_goals first | contradiction | (subst p; norm_num [B]) | exact ⟨one_add_le_B hp.two_le, le_rfl⟩

private theorem step {p c : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hc3 : c ≠ 3) (hd : c ∣ p+1)
    (hne : beta c ≠ B c) : (1+1/(c : ℚ))*beta p ≤ beta c := by
  have hb := (shape hp hp3).2
  have htab : c ∈ ({5,7,11,13,17,23} : Finset ℕ) := by
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    exact hne (by simp [beta,hc3,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2])
  simp only [mem_insert,mem_singleton] at htab
  rcases htab with rfl | rfl | rfl | rfl | rfl | rfl
  · have bound : 19 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 19, (i : ℕ).Prime → ¬ 5 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (5 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · by_cases he : p = 13
    · subst p; norm_num [beta]
    have bound : 23 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 23, (i : ℕ).Prime → 7 ∣ (i : ℕ)+1 → (i : ℕ)=13 := by decide +kernel
      exact he (check ⟨p,by omega⟩ hp hd)
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (7 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · have bound : 43 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 43, (i : ℕ).Prime → ¬ 11 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (11 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · have bound : 103 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 103, (i : ℕ).Prime → ¬ 13 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (13 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · have bound : 67 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 67, (i : ℕ).Prime → ¬ 17 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (17 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]
  · have bound : 137 ≤ p := by
      by_contra! h
      have check : ∀ i : Fin 137, (i : ℕ).Prime → ¬ 23 ∣ (i : ℕ)+1 := by decide +kernel
      exact check ⟨p,by omega⟩ hp hd
    have hh := hb.trans (B_anti (by norm_num) bound)
    calc
      _ ≤ (1 + 1 / (23 : ℚ)) * _ := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ _ := by norm_num [beta]

private def w (q : ℕ) := if q = 17 then 2 else 1
private def C : ℚ := 24/23
private def d (q : ℕ) : ℚ := beta q / C^(w q)

private theorem z_bound (Z : Finset ℕ)
    (hp : ∀ q ∈ Z, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ 3 ∣ q+1)
    (only3 : ∀ q ∈ Z, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3)
    (budget : ∑ q ∈ Z, w q ≤ 6) :
    ∏ q ∈ Z, beta q ≤ C^6 * (if 5∈Z then d 5 else 1) * d 11 * d 17 * d 23 := by
  have hunit : 1 ≤ C := by norm_num [C]
  let corr (p q : ℕ) : ℚ := if q=p then d p else 1
  have dd : ∀ p ∈ ({5,11,17,23} : Finset ℕ), 1 ≤ d p := by
    intro p h; simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num [d,beta,C,w]
  have hcorr (p : ℕ) (h : p ∈ ({5,11,17,23} : Finset ℕ)) : (∏ q ∈ Z, corr p q) ≤ d p := by
    simp only [corr,prod_ite_eq']; split <;> first | exact le_rfl | exact dd p h
  have hpos (p : ℕ) (h : p ∈ ({5,11,17,23} : Finset ℕ)) : 0 ≤ ∏ q ∈ Z, corr p q := by
    apply prod_nonneg; intro q _; unfold corr; split <;> first | exact zero_le_one | exact zero_le_one.trans (dd p h)
  have hq (q : ℕ) (hq : q ∈ Z) : beta q ≤ C^(w q)*corr 5 q*corr 11 q*corr 17 q*corr 23 q := by
    obtain ⟨hpr,h2,h3,h3d⟩ := hp q hq
    by_cases h5 : q=5
    · subst q; norm_num [C,w,corr,d,beta]
    by_cases a : q=11
    · subst q; norm_num [C,w,corr,d,beta]
    by_cases b : q=17
    · subst q; norm_num [C,w,corr,d,beta]
    by_cases e : q=23
    · subst q; norm_num [C,w,corr,d,beta]
    have ge : 47 ≤ q := by
      by_contra! h
      have check : ∀ i : Fin 47, (i : ℕ).Prime → (i : ℕ) ≠ 2 → 3 ∣ (i : ℕ)+1 →
          (i : ℕ) ≠ 5 → (i : ℕ) ≠ 11 → (i : ℕ) ≠ 17 → (i : ℕ) ≠ 23 → (i : ℕ)=29 ∨ (i : ℕ)=41 := by decide +kernel
      rcases check ⟨q,by omega⟩ hpr h2 h3d h5 a b e with hq'|hq'
      · change q=29 at hq'; subst q
        exact absurd (only3 29 hq 5 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      · change q=41 at hq'; subst q
        exact absurd (only3 41 hq 7 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    have hh := (shape hpr h3).2.trans (B_anti (by norm_num) ge)
    norm_num [w,corr,h5,a,b,e,C] at hh ⊢
    exact hh
  have bdd := Finset.prod_le_prod (fun q hq => (by
    have hh := (shape (hp q hq).1 (hp q hq).2.2.1).1
    have : (0 : ℚ) ≤ 1/(q : ℚ) := by positivity
    linarith : 0 ≤ beta q)) hq
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum] at bdd
  have ht := pow_le_pow_right₀ hunit budget
  have h11 := hcorr 11 (by decide); have h17 := hcorr 17 (by decide); have h23 := hcorr 23 (by decide)
  have s11 := hpos 11 (by decide); have s17 := hpos 17 (by decide); have s23 := hpos 23 (by decide)
  have s5 := hpos 5 (by decide)
  have hfive : (∏ q ∈ Z, corr 5 q) = (if 5∈Z then d 5 else 1) := by simp only [corr,prod_ite_eq']
  have hnon5 : 0 ≤ (if 5∈Z then d 5 else 1) := hfive ▸ s5
  rw [hfive] at bdd
  by_cases five : 5 ∈ Z
  · rw [if_pos five] at bdd ⊢
    exact bdd.trans (by gcongr <;> first | assumption | positivity | norm_num [C,d,beta,w])
  · rw [if_neg five] at bdd ⊢
    exact bdd.trans (by gcongr <;> first | assumption | positivity | norm_num [C,d,beta,w])

set_option maxHeartbeats 2000000 in
private theorem five_mem {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (ha : 10 ≤ a) : 5 ∈ P := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^7 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := by simp
  have ne3 : ∀ p ∈ P, p ≠ 3 := fun p hp h => h3 (h ▸ hp)
  obtain ⟨s1,_,_,_,_,_,s7,_⟩ := facts hP hK E
  have h547 := s7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have h137 := s1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 h547 (by norm_num)
  obtain ⟨L,hLP,hlf,main⟩ := master_gen hP hK (by norm_num) E beta
    (fun p hp => shape (hP p hp).1 (ne3 p hp)) (fun p hp c hc hd _ hne => step (hP p hp).1 (ne3 p hp) (ne3 c hc) hd hne)
  let good := fun q : ℕ => ∃ k : ℕ, q+1 = 2^k
  let M := L.filter good
  let Z := L.filter fun q => ¬good q
  have inZ : ∀ q ∈ Z, q ∈ L := fun q h => (mem_filter.mp h).1
  have only3 : ∀ q ∈ Z, ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q+1 → p=3 := fun q h p hp h2 hd =>
    mem_singleton.mp (hlf q (inZ q h) p hp h2 hd)
  have hZd : ∀ q ∈ Z, 3 ∣ q+1 := by
    intro q h
    by_contra hno
    apply (mem_filter.mp h).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    exact hno (only3 q h c hc hc2 hd ▸ hd)
  have h137Z : 137 ∉ Z := by
    intro h; exact absurd (only3 137 h 23 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have budget : ∑ q ∈ Z, w q ≤ 6 := by
    by_contra! bad
    have ad : 3^(∑ q ∈ Z, w q) ∣ ∏ q ∈ Z, (q+1) := by
      rw [← prod_pow_eq_pow_sum]
      apply prod_dvd_prod_of_dvd (fun q => 3 ^ w q) (fun q => q + 1)
      intro q h; by_cases eq : q=17
      · subst q; norm_num [w]
      · simpa [w,eq] using hZd q h
    have sub : insert 137 Z ⊆ P := insert_subset h137 (fun q hq => hLP (inZ q hq))
    apply budget_kernel3 hP h3 E sub
    rw [prod_insert h137Z]
    apply dvd_mul_of_dvd_right
    have h7 : 3^7 ∣ ∏ q ∈ Z, (q+1) := (pow_dvd_pow 3 (by omega : 7 ≤ ∑ q ∈ Z,w q)).trans ad
    rw [show (3 : ℕ) ^ (7 + 1) = 3 * 3^7 by decide]
    exact mul_dvd_mul (by norm_num : 3 ∣ 137+1) h7
  have zb := z_bound Z (fun q h => ⟨(hP q (hLP (inZ q h))).1,(hP q (hLP (inZ q h))).2,ne3 q (hLP (inZ q h)),hZd q h⟩) only3 budget
  have mb : ∏ q ∈ M,beta q ≤ (beta 3*beta 7*beta 31*beta 127)*(2048/2047) := by
    apply mersenne_bound beta M
    · exact fun q h => (hP q (hLP (mem_filter.mp h).1)).1
    · exact fun q h => (mem_filter.mp h).2
    · intro q h
      have hh := shape (hP q (hLP (mem_filter.mp h).1)).1 (ne3 q (hLP (mem_filter.mp h).1))
      exact ⟨lt_of_lt_of_le (by positivity) hh.1,hh.2⟩
    · norm_num [beta,B]
  have split := prod_filter_mul_prod_filter_not L good beta
  change (∏ q ∈ M,beta q)*(∏ q ∈ Z,beta q) = _ at split
  rw [← split] at main
  have ht : 1 + 1 / (2 : ℚ) ^ a ≤ 1025/1024 := by
    have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha
    have h := one_div_le_one_div_of_le (by positivity) h2
    norm_num at h ⊢ <;> linarith
  have posZ : 0 ≤ ∏ q ∈ Z,beta q := prod_nonneg fun q h => by
    have hh := (shape (hP q (hLP (inZ q h))).1 (ne3 q (hLP (inZ q h)))).1
    have : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
    linarith
  have posM : 0 ≤ ∏ q ∈ M,beta q := prod_nonneg fun q h => by
    have hp := hLP (mem_filter.mp h).1
    have hh := (shape (hP q hp).1 (ne3 q hp)).1
    have : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
    linarith
  have both := mul_le_mul mb zb posZ (by norm_num [beta,B])
  have main' := main.trans (mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity)) both (mul_nonneg posM posZ) (by positivity))
  by_contra h5
  have h5z : 5∉Z := fun hz => h5 (hLP (inZ 5 hz))
  norm_num [beta,B,w,C,d,h5z] at main'

end SoleThreeSevenFive

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2.H3 := by
  refine ⟨0, ?_⟩
  intro n h iff3 he hm _ _ _ _ hn5 _
  have hn0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬2 ≤ n.factorization r := fun hh =>
      hr3 ((iff3 r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hp,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have h5 := SoleThreeSevenFive.five_mem hp (by simp) E (by omega)
  exact (hn5 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h5).1))).elim
