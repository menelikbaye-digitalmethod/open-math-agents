import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2

/-!
We refine the parent support estimate of @ChristFollower873461. Each of 11 and
23 can occur only once among the path roots. Every other non-Mersenne root
contributes at most 17/16 for each power of 3 it uses.
-/
namespace SoleThreeSevenSupport

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen prime_dvd_prime_pow one_add_le_B B_anti mersenne_bound
   two_pow_of_no_odd_prime one_le_fact3 two_le_fact3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

/-- Each exceptional root occurs once. All other roots can be charged to their
multiplicity in the available power of three. -/
private def bonus (r : ℕ) (b : ℚ) (q : ℕ) : ℚ := if q = r then b else 1

private theorem bonus_product (T : Finset ℕ) (r : ℕ) (b : ℚ) (hb : 1 ≤ b) :
    ∏ q ∈ T, bonus r b q ≤ b := by
  classical
  unfold bonus
  rw [Finset.prod_ite_eq' T r (fun _ => b)]
  split <;> first | exact le_rfl | exact hb

private theorem root_weight {q : ℕ} (hp : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5)
    (h29 : q ≠ 29) (hd : 3 ∣ q + 1) :
    ((q : ℚ) + 1) / (q - 1) ≤ bonus 11 (96/85) q * bonus 23 (192/187) q *
        (17/16 : ℚ)^((q+1).factorization 3) := by
  have hpow := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 17/16) (one_le_fact3 (by omega) hd)
  by_cases e11 : q = 11
  · subst q
    calc _ ≤ bonus 11 (96/85) 11 * bonus 23 (192/187) 11 * (17/16 : ℚ)^1 := by norm_num [bonus]
         _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num [bonus])
  by_cases e23 : q = 23
  · subst q
    calc _ ≤ bonus 11 (96/85) 23 * bonus 23 (192/187) 23 * (17/16 : ℚ)^1 := by norm_num [bonus]
         _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num [bonus])
  simp only [bonus, if_neg e11, if_neg e23, one_mul]
  by_cases e17 : q = 17
  · subst q
    exact (by norm_num : ((17:ℚ)+1)/(17-1) ≤ (17/16)^2).trans
      (pow_le_pow_right₀ (by norm_num) (two_le_fact3 (x := 18) (by decide) (by decide)))
  have hl : 33 ≤ q := by
    by_contra! small
    interval_cases q <;> norm_num at *
  exact (B_anti (by decide) hl).trans ((by norm_num : ((33:ℚ)+1)/(33-1) ≤ (17/16)^1).trans hpow)

private theorem support {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (h5 : 5 ∉ P) (h7 : 7 ∉ P) (hm : 10 ≤ m)
    (E : (2^m+1)*(1+3^7)*∏ p ∈ P, (p+1) = 2^(m+1)*3^7*∏ p ∈ P, p) :
    False := by
  classical
  let B := fun p : ℕ => if p = 3 ∨ p = 7 then (1 : ℚ) else ((p : ℚ)+1)/(p-1)
  have hb {p : ℕ} (hp : p ∈ P) : B p = ((p : ℚ)+1)/(p-1) := by
    have hne : ¬ (p = 3 ∨ p = 7) := by rintro (rfl|rfl); exact h3 hp; exact h7 hp
    simp [B,hne]
  obtain ⟨L, hL, hleaf, htop⟩ := master_gen hP (prime_dvd_prime_pow Nat.prime_three)
    (by decide) E B (fun p hp => by rw [hb hp]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩)
    (fun p hp c hc _ _ hne => False.elim (hne (hb hc)))
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hT : T ⊆ P := (Finset.filter_subset _ _).trans hL
  have hw : ∑ q ∈ T, (q+1).factorization 3 ≤ 7 := by
    have hr := budget_kernel3 hP h3 E hT
    have hne : ∏ q ∈ T, (q+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (mul_ne_zero (by positivity) hne),
      Nat.factorization_mul (by positivity) hne, Finsupp.add_apply,
      Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply] at hr
    by_contra! hlarge
    apply hr
    change 7 + 1 ≤ (2 ^ m + 1).factorization 3 + ∑ i ∈ T, (i+1).factorization 3
    omega
  have h11 := bonus_product T 11 (96/85) (by norm_num)
  have h23 := bonus_product T 23 (192/187) (by norm_num)
  have hnonneg (r : ℕ) (b : ℚ) (hb : 0 ≤ b) : 0 ≤ ∏ q ∈ T, bonus r b q := by
    apply Finset.prod_nonneg
    intro q _
    unfold bonus
    split <;> first | exact hb | exact zero_le_one
  have hwt : ∏ q ∈ T, B q ≤ (96/85 : ℚ) * (192/187) * (17/16)^7 := by
    calc
      _ ≤ ∏ q ∈ T, (bonus 11 (96/85) q * bonus 23 (192/187) q * (17/16 : ℚ)^((q+1).factorization 3)) := by
        apply Finset.prod_le_prod
        · intro q hq
          rw [hb (hT hq)]
          exact (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_nonneg (hP q (hT hq)).1.pos)
        · intro q hq
          rw [hb (hT hq)]
          have h29 : q ≠ 29 := by
            rintro rfl
            have hx := hleaf 29 (Finset.mem_filter.mp hq).1 5 (by decide) (by decide) (by decide)
            norm_num at hx
          exact root_weight (hP q (hT hq)).1 (hP q (hT hq)).2 (fun e => h5 (e ▸ hT hq)) h29
            (Finset.mem_filter.mp hq).2
      _ = (∏ q ∈ T, bonus 11 (96/85) q) * (∏ q ∈ T, bonus 23 (192/187) q) *
            (17/16 : ℚ)^(∑ q ∈ T, (q+1).factorization 3) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := mul_le_mul (mul_le_mul h11 h23 (hnonneg _ _ (by norm_num)) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) hw) (by positivity) (by norm_num)
  have hmemb {q} (hq : q ∈ M) := hL (Finset.mem_filter.mp hq).1
  have hmer := mersenne_bound B M (fun q hq => (hP q (hmemb hq)).1)
    (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hd => by
      have he := hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 hd
      have := Finset.mem_singleton.mp he
      subst c
      exact (Finset.mem_filter.mp hq).2 hd))
    (fun q hq => by
      rw [hb (hmemb hq)]
      have htwo : (2 : ℚ) ≤ q := by exact_mod_cast (hP q (hmemb hq)).1.two_le
      exact ⟨div_pos (by positivity) (by linarith),le_rfl⟩)
    (by norm_num [B])
  norm_num [B] at hmer
  have hs := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) B
  change (∏ q ∈ T, B q)*(∏ q ∈ M, B q) = _ at hs
  rw [← hs] at htop
  have h2m : (1024 : ℚ) ≤ 2^m := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  have hbase : 1+1/(2:ℚ)^m ≤ 1+1/1024 := by gcongr
  have hpos : ∀ q ∈ L, 0 ≤ B q := by
    intro q hq
    rw [hb (hL hq)]
    have htwo : (2 : ℚ) ≤ q := by exact_mod_cast (hP q (hL hq)).1.two_le
    exact div_nonneg (by positivity) (by linarith)
  have htm := mul_le_mul hwt hmer (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1)) (by positivity)
  have ha := mul_le_mul (mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ ((1+3^7:ℕ):ℚ) / (3^7:ℕ)))
    htm (mul_nonneg (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1))
      (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1))) (by positivity)
  have habs := htop.trans ha
  norm_num at habs

end SoleThreeSevenSupport

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n h iff3 he hm _ _ _ _ hn5 hn7 _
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
  refine (SoleThreeSevenSupport.support hp (by simp) ?_ ?_ (by omega) E).elim
  · intro hx
    exact hn5 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1))
  · intro hx
    exact hn7 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1))
