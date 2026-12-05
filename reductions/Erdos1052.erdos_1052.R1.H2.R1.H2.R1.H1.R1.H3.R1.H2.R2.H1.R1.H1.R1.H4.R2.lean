import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1

/-!
# Two bounded prime witnesses in the high 607 branch of Erdős 1052

Each binary witness r in the given interval has a further repeated prime s
below 1500000, distinct from r and 65537. There are at least three and at
most fifteen repeated odd primes. H1 covers the case in which all companions
below 1500000 are at least 6000 and divide the binary component. H2 has a
companion below 6000 or outside the binary component. Both residual bounds may depend on the fixed pair:
finite suprema recover a uniform bound for the original step.

The proof refines the merged 607 path estimate, using the Mersenne bound
through exponent 19 from the sibling H3.R1.H1.R3. The sharper 19423 and
37633 chain estimates are shared with the 4673 proof by borisgith.
For small r, a finite sieve and modular order certificates force a composite
first leaf in the residue-one class. This is complementary to the modular
classification proposed in note 351271.
-/

namespace High607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
theorem admissible_weight {u : ℕ} (h : 3≤u) :
    0 ≤ (if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) := by
  have q : (3:ℚ) ≤ u := by exact_mod_cast h
  split_ifs <;> apply div_nonneg (by norm_num) <;> linarith

theorem weight_comparison (u : ℕ) (h : 3≤u) :
    (if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) ≤ (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) := by
  have uq : (3:ℚ) ≤ u := by exact_mod_cast h
  by_cases cut : (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime)
  · rw [if_pos cut,if_pos cut.2.2.1]
    apply div_le_div_of_nonneg_left (by norm_num) <;> linarith
  · rw [if_neg cut]

theorem fiber_improved {u : ℕ} (hu : 3≤u) (hm : u%3≠0) (Q : Finset ℕ)
    (prime : ∀ q ∈ Q, q.Prime)
    (data : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k, 1 ≤ k ∧ q+1=2^k*u) :
    ∏ q ∈ Q, (((q:ℚ)+1)/(q-1)) ≤ 1 + (if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) := by
  by_cases cut : (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime)
  · rw [if_pos cut]
    have modU := cut.2.2.1
    have res : (4*u)%3=1 := by omega
    have cond (q : ℕ) (hq : q ∈ Q) : (q+1)%3=2 ∧ ∃ k,1 ≤ k ∧ q+1=2^k*(4*u) := by
      obtain ⟨m,k,low,eq⟩ := data q hq
      refine ⟨m,?_⟩
      have enough : 3≤k := by
        by_contra! small
        obtain alt : k=1 ∨ k=2 := by omega
        rcases alt with rfl|rfl
        · apply cut.2.2.2
          have qeq : 2*u-1=q := by clear * - eq; omega
          rw [qeq]
          exact prime q hq
        · norm_num at eq
          clear * - eq m modU
          omega
      refine ⟨k-2,by omega,?_⟩
      change q+1=2^(k-2)*(2^2*u)
      rwa [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : 2≤k)]
    have b := fiber3 (show 3≤4*u by omega) (show (4*u)%3≠0 by omega) Q cond
    simpa only [res,if_pos rfl,if_true,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using b
  · rw [if_neg cut]
    exact fiber3 hu hm Q data

lemma euler_bound {S : Finset ℕ} (adm : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : (∏ z ∈ S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∏ z ∈ S, (z:ℚ)/(z-1)) - 1 ≤ 4/(2097*((S.card:ℚ)+3)) := by
  let k : ℚ := S.card+3
  let g := fun z : ℕ => k/((z:ℚ)-2-S.card)
  have ck : 1 ≤ k := by dsimp [k]; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have zz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast adm z hz
    linarith
  have idg {z : ℕ} (hz : z ∈ S) : 1+g z = ((z:ℚ)+1)/(z-2-S.card) := by
    dsimp [g,k]; field_simp [(pos z hz).ne']; ring
  have ref := prod_one_add_mul_le S g (1/k) (by positivity) (by rw [div_le_one (by positivity)]; exact ck)
    (fun z hz => div_nonneg (by positivity) (pos z hz).le)
  have upper : ∏ z ∈ S, (z:ℚ)/(z-1) ≤ ∏ z ∈ S, (1+1/k*g z) := by
    apply prod_le_prod
    · intro z hz; exact div_nonneg (by positivity) (by have := pos z hz; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith)
    · intro z hz
      have h := pos z hz
      have h' : (0:ℚ)<z-1 := by have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
      have e : 1/k*g z = 1/((z:ℚ)-2-S.card) := by dsimp [g]; field_simp
      rw [e,show (z:ℚ)/(z-1) = 1+1/(z-1) by field_simp; ring]
      apply add_le_add_right
      apply one_div_le_one_div_of_le h
      have := Nat.cast_nonneg (α:=ℚ) S.card
      linarith
  rw [prod_congr rfl (fun _ h => idg h)] at ref
  have kp : (0:ℚ) ≤ 1/k := by positivity
  have zz := mul_le_mul_of_nonneg_left (sub_le_sub_right hX 1) kp
  change _ ≤ 4/(2097*k)
  have norm : 1/k*((2101:ℚ)/2097-1) = 4/(2097*k) := by ring
  linarith only [upper,ref,zz,norm]

theorem nleaf_adjusted {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, ((if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))) ≤ D)
    (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime)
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
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ ((if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))) := fun u hu' => admissible_weight (h3 u hu').1
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + ((if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber_improved (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => prime q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => ((if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + ((if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, ((if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

lemma discounted_sum {S B : Finset ℕ} (pr : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (incl : B ⊆ S) (U : Finset ℕ)
    (sm : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑ u ∈ U, (if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))) ≤
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - ∑ z ∈ B, (c/z - (if (6000 ≤ z ∧ z < 12500 ∧ z%3=1 ∧ ¬ (2*z-1).Prime) then 4/(3*(4*(z:ℚ))-4) else (if z%3=1 then 4/(3*(z:ℚ)-4) else 2/(3*(z:ℚ)-2)))) := by
  intro c
  let V := U∪B
  let w := fun u : ℕ => (if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))
  have vsm (u : ℕ) (h : u ∈ V) : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have p := (pr u (incl h)).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr d => (Nat.prime_dvd_prime_iff_eq hr p).mp d ▸ incl h⟩
  have big {u : ℕ} (h : u ∈ V) : 2622 ≤ u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u ∈ V) : 0 ≤ w u := admissible_weight (by have := big h; omega)
  have fee {u : ℕ} (h : u ∈ V) : w u ≤ c*(1/u) := by
    have est := xw_le (c:=2622) (by decide) (big h)
    apply (weight_comparison u (by have := big h; omega)).trans
    norm_num [c] at est ⊢
    exact est
  have marked : B ⊆ V := subset_union_right
  have fees : (∑ u ∈ V,w u)+(∑ z ∈ B,(c/z-(if (6000 ≤ z ∧ z < 12500 ∧ z%3=1 ∧ ¬ (2*z-1).Prime) then 4/(3*(4*(z:ℚ))-4) else (if z%3=1 then 4/(3*(z:ℚ)-4) else 2/(3*(z:ℚ)-2))))) ≤ ∑ u ∈ V,c*(1/u) := by
    let saving := fun u : ℕ => c*(1/u)-w u
    have sub := sum_le_sum_of_subset_of_nonneg (f:=saving) marked (fun i hi _ => sub_nonneg.mpr (fee hi))
    have bes : (∑ u ∈ B,saving u) = ∑ z ∈ B,(c/z-(if (6000 ≤ z ∧ z < 12500 ∧ z%3=1 ∧ ¬ (2*z-1).Prime) then 4/(3*(4*(z:ℚ))-4) else (if z%3=1 then 4/(3*(z:ℚ)-4) else 2/(3*(z:ℚ)-2)))) := by
      apply sum_congr rfl
      intro z hz
      simp [saving,w,div_eq_mul_inv]
    rw [bes,show (∑ u ∈ V,saving u) = (∑ u ∈ V,c*(1/u)) - ∑ u ∈ V,w u from sum_sub_distrib ..] at sub
    linarith
  have one : 1 ∉ V := fun h => (vsm 1 h).2.1 rfl
  have e := smooth_recip S (fun z h => (pr z h).1) (insert 1 V) (fun u h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero,fun r p d => (p.not_dvd_one d).elim⟩
    · exact ⟨(vsm u h).1,(vsm u h).2.2⟩)
  rw [sum_insert one] at e
  norm_num only [Nat.cast_one,div_one] at e
  have e' := mul_le_mul_of_nonneg_left (show (∑ u ∈ V,1/(u:ℚ)) ≤ (∏ z ∈ S,(z:ℚ)/(z-1))-1 by linarith) (show 0 ≤ c by norm_num [c])
  rw [mul_sum] at e'
  have up := sum_le_sum_of_subset_of_nonneg (f:=w) (show U ⊆ V from subset_union_left) (fun i h _ => non h)
  change (∑ u ∈ U,w u) ≤ _
  linarith

theorem not_prime_of_mul {p a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : p = a * b) : ¬ p.Prime := by
  rw [h]
  exact Nat.not_prime_mul ha hb

theorem mersenne_small19 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 2147483647) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 := by
  have hk31 : k < 31 := by
    by_contra h
    have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases h17 : k < 17
  · have hq17 : q < 131071 := by
      have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases mersenne_small7 hq hk hq17 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · have hklo : 17 ≤ k := by omega
    interval_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 87381) (by decide) (by decide) (by omega))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 349525) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 299593) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 1398101) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 47) (b := 178481) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 5592405) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 31) (b := 1082401) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 22369621) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 19173961) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 89478485) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 233) (b := 2304167) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 357913941) (by decide) (by decide) (by omega))

theorem mersenne_bound19 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287) :
    ∏ q ∈ L, β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 2147483647) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 2147483647), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have hsub : L.filter (fun q => q < 2147483647) ⊆
        ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small19 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2
      · exact h8
      · exact h17
      · exact h19)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β q =
        (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 2147483647), q ∈ L ∧ 2147483647 ≤ q := fun q hq => by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hq
    exact ⟨ha, by omega⟩
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤ 536870912 / 536870911 := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 2147483647 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnnT : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hM : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hmul := mul_le_mul hsmall htail hnnT hM
  rw [hsplit] at hmul
  linarith

theorem master_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, ((if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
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
    refine nleaf_adjusted (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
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
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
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
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem child_eight {p c : ℕ} (hc : c=19423 ∨ c=37633) (hp : p.Prime)
    (d : c ∣ p+1) (no3 : ¬3 ∣ p+1) : 8*c-1 ≤ p := by
  obtain ⟨k,eq⟩ := d
  by_contra! small
  have pv : p=c*k-1 := by omega
  have pp : (c*k-1).Prime := pv ▸ hp
  rw [eq] at no3
  rcases hc with rfl | rfl
  · have cap : k≤7 := by omega
    interval_cases k <;> try norm_num at pp <;> try norm_num at no3
  · have cap : k≤7 := by omega
    interval_cases k <;> try norm_num at pp <;> try norm_num at no3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem window607 (k : ℕ) (lo : 33 ≤ k) (hi : k ≤ 52) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r<53 ∧ r∣k ∧ r≠223 ∧ r≠607 := by
  let L : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 43, 47]
  have good : L.all (fun r => decide (r.Prime ∧ r≠2 ∧ r<53 ∧ r≠223 ∧ r≠607)) = true := by decide +kernel
  have scan : (List.range' 33 20).all (fun t => L.any (fun r => t%r==0)) = true := by decide +kernel
  have mem : k ∈ List.range' 33 20 := List.mem_range'.mpr ⟨k-33,by omega,by omega⟩
  obtain ⟨r,rin,d⟩ := List.any_eq_true.mp (List.all_eq_true.mp scan _ mem)
  obtain ⟨rp,n2,lt,n223,n607⟩ := of_decide_eq_true (List.all_eq_true.mp good _ rin)
  exact ⟨r,rp,n2,lt,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp d),n223,n607⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem window31 (k : ℕ) (lo : 1215 ≤ k) (hi : k ≤ 1612) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r<1613 ∧ r∣k ∧ r≠223 ∧ r≠607 := by
  let L : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 79, 83, 89, 97, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609]
  have good : L.all (fun r => decide (r.Prime ∧ r≠2 ∧ r<1613 ∧ r≠223 ∧ r≠607)) = true := by decide +kernel
  have scan : (List.range' 1215 398).all (fun t => L.any (fun r => t%r==0)) = true := by decide +kernel
  have mem : k ∈ List.range' 1215 398 := List.mem_range'.mpr ⟨k-1215,by omega,by omega⟩
  obtain ⟨r,rin,d⟩ := List.any_eq_true.mp (List.all_eq_true.mp scan _ mem)
  obtain ⟨rp,n2,lt,n223,n607⟩ := of_decide_eq_true (List.all_eq_true.mp good _ rin)
  exact ⟨r,rp,n2,lt,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp d),n223,n607⟩


set_option maxHeartbeats 1800000 in
theorem node_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2))) ≤
        130 / 1000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h
    omega
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382)))) else
      if p = 19 then 20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))) else
      if p = 607 then 608 / 607 * (19424 / 19423 * (155384 / 155382)) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (50001 / 49999) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 19423 then 19424/19423*(155384/155382) else
      if p = 37633 then 37634/37633*(301064/301062) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19423 * (155384 / 155382)) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (50001 / 49999) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b19423 : β 19423 = 19424/19423*(155384/155382) := by rw [hβ]; norm_num
  have b37633 : β 37633 = 37634/37633*(301064/301062) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 8191 → c ≠ 16381 → c ≠ 19423 → c ≠ 37633 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e8191, if_neg e16381, if_neg e19423, if_neg e37633, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381; · subst e16381; rw [b16381]; norm_num
    by_cases e19423 : p = 19423; · subst e19423; rw [b19423]; norm_num
    by_cases e37633 : p = 37633; · subst e37633; rw [b37633]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_adjusted hP hN hK hKr hNb (130 / 1000000)
    (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ p := T607c (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      by_cases eqp : p=19423
      · subst p; rw [b607,b19423]; norm_num
      · have stronger : 32000 ≤ p := by
          by_contra! lt
          obtain ⟨k,eq⟩ := hd
          have range : 33 ≤ k ∧ k ≤ 52 := by clear * - eq lt eqp hge; omega
          obtain ⟨r,rp,r2,rl,rd,_⟩ := window607 k range.1 range.2
          have rp1 : r ∣ p+1 := eq ▸ rd.trans (dvd_mul_left k 607)
          have mn := hmin r rp r2 (big_notMem hNb (lt_trans rl (by decide))) rp1
          clear * - mn rl
          omega
        rw [b607]
        exact step_ge (t:=32000) (by norm_num) stronger (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 37633 ≤ p := T31c (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := gap 991 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
        (fun h => h3967 (h ▸ hp))
      by_cases eqp : p=37633
      · subst p; rw [b31,b37633]; norm_num
      · have stronger : 50000 ≤ p := by
          by_contra! lt
          obtain ⟨k,eq⟩ := hd
          have range : 1215 ≤ k ∧ k ≤ 1612 := by clear * - eq lt eqp hge; omega
          obtain ⟨r,rp,r2,rl,rd,r223,r607⟩ := window31 k range.1 range.2
          have rp1 : r ∣ p+1 := eq ▸ rd.trans (dvd_mul_left k 31)
          have out := big_notMem hNb (lt_trans rl (by decide))
          have rP := S1 r rp r2 out p hp rp1
          have mn := hmin r rp r2 out rp1
          have n31 : r≠31 := by
            rintro rfl
            have sq : 31*31 ∣ p+1 := eq ▸ (Nat.mul_dvd_mul_left 31 rd)
            exact S4b 31 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp sq
          have wide := gap r rP (by clear * - mn; omega) (by clear * - mn; omega)
            (by clear * - mn; omega) (by clear * - mn; omega) n31 r223 r607
          clear * - wide rl
          omega
        rw [b31]
        exact step_ge (t:=50000) (by norm_num) stronger (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e19423 : c = 19423
    · subst e19423
      have bound := child_eight (Or.inl rfl) (hP p hp).1 hd (by
        intro three
        have eq := T3 p hp three
        subst p
        norm_num at hd)
      rw [b19423]
      exact step_ge (t:=155383) (by norm_num) bound (hB p hp).2 (by norm_num)
    by_cases e37633 : c = 37633
    · subst e37633
      have bound := child_eight (Or.inr rfl) (hP p hp).1 hd (by
        intro three
        have eq := T3 p hp three
        subst p
        norm_num at hd)
      rw [b37633]
      exact step_ge (t:=301063) (by norm_num) bound (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · rw [b3, b7, b31, b127, b8191, hβ 131071, hβ 524287]; norm_num





end High607

namespace High607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


-- Elementary order obstructions from the merged parent; apply to the three surviving moduli.
theorem root_power {p a : ℕ} (root : p ∣ 2^a+1) :
    (2 : ZMod p)^a = -1 := by
  have zero := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr root
  push_cast at zero
  exact eq_neg_of_add_eq_zero_left zero

theorem two_nonzero {p : ℕ} (large : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro zero
  have divides : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
  exact (not_le_of_gt large) (Nat.le_of_dvd (by decide) divides)

theorem neg_one_different {p : ℕ} (large : 2 < p) : (-1 : ZMod p) ≠ 1 := by
  intro equal
  apply two_nonzero large
  linear_combination -equal

theorem excludes_root_of_odd_power {p a t : ℕ} (large : 2 < p) (phase : a % 32 = 16)
    (oddT : Odd t) (fixed : (2 : ZMod p)^(16*t) = 1) : ¬ p ∣ 2^a+1 := by
  intro root
  have split : a = 16 * (a/16) := by omega
  have product : a * t = (16*t) * (a/16) := by
    calc
      _ = (16 * (a/16)) * t := congrArg (· * t) split
      _ = (16*t) * (a/16) := by ac_rfl
  have left : (2 : ZMod p)^(a*t) = -1 := by
    rw [pow_mul, root_power root, oddT.neg_one_pow]
  have right : (2 : ZMod p)^((16*t)*(a/16)) = 1 := by rw [pow_mul, fixed, one_pow]
  exact neg_one_different large (left.symm.trans (product ▸ right))

theorem half_power_eq_one {p a : ℕ} (phase : a % 32 = 16) (root : p ∣ 2^a+1) :
    ((2 : ZMod p)^32)^(a/16) = 1 := by
  have split : 32 * (a/16) = a * 2 := by omega
  rw [← pow_mul, split, pow_mul, root_power root]
  norm_num

theorem excludes_root_of_half_power_neg {p a t : ℕ}
    (large : 2 < p) (phase : a % 32 = 16) (negative : ((2 : ZMod p)^32)^t = -1) :
    ¬ p ∣ 2^a+1 := by
  intro root
  have oddK : Odd (a/16) := ⟨a/32, by omega⟩
  let g : ZMod p := (2 : ZMod p)^32
  have left : g^(t*(a/16)) = -1 := by rw [pow_mul, negative, oddK.neg_one_pow]
  have right : g^(t*(a/16)) = 1 := by
    rw [mul_comm, pow_mul, half_power_eq_one phase root, one_pow]
  exact neg_one_different large (left.symm.trans right)



set_option maxRecDepth 80000 in
set_option maxHeartbeats 2000000 in
theorem small_base_witness {r a : ℕ} (pr : r.Prime) (lo : 6000 ≤ r) (hi : r < 12500)
    (dv : 64 ∣ r-1) (res : r%3=1) (phase : a%32=16) (root : r ∣ 2^a+1) :
    ¬ (2*r-1).Prime := by
  intro other
  obtain ⟨k,eq⟩ := dv
  have repr : r=64*k+1 := by omega
  have mem : k ∈ List.range' 94 102 :=
    List.mem_range'.mpr ⟨k-94,by clear * - lo hi repr; omega,by clear * - lo repr; omega⟩
  let wheel : ℕ := 35375166993717494840635767087951744212057570647889977422429870
  have wdiv : wheel ∣ Nat.factorial 157 := by decide +kernel
  have good (p : ℕ) (prime : p.Prime) (big : 157 < p) : Nat.gcd p wheel = 1 :=
    prime.coprime_iff_not_dvd.mpr (fun d => (not_le_of_gt big) (prime.dvd_factorial.mp (d.trans wdiv)))
  have g1 := good r pr (by omega)
  have g2 := good (2*r-1) other (by omega)
  have scan : (List.range' 94 102).all (fun k =>
      let p := 64*k+1
      decide (Nat.gcd p wheel=1 → p%3=1 → Nat.gcd (2*p-1) wheel=1 → p=7297 ∨ p=7681 ∨ p=10177)) = true := by decide +kernel
  have t := List.all_eq_true.mp scan k mem
  have e : r=7297 ∨ r=7681 ∨ r=10177 := by
    rw [repr] at g1 res g2 ⊢
    exact (of_decide_eq_true t) g1 res g2
  rcases e with rfl|rfl|rfl
  · exact excludes_root_of_half_power_neg (p:=7297) (t:=57) (by decide) phase (by reduce_mod_char) root
  · exact excludes_root_of_half_power_neg (p:=7681) (t:=60) (by decide) phase (by reduce_mod_char) root
  · exact excludes_root_of_odd_power (p:=10177) (t:=159) (by decide) phase (by decide) (by reduce_mod_char) root

theorem witness_min {r : ℕ} (pr : r.Prime) (lo : 6000 ≤ r) (dv : 64 ∣ r-1) : 6300 ≤ r := by
  by_contra! hi
  obtain ⟨k,eq⟩ := dv
  have repr : r=64*k+1 := by omega
  have low : 94≤k := by omega
  have high : k≤98 := by omega
  subst r
  interval_cases k <;> norm_num at pr

theorem weight_cap {r a : ℕ} (pr : r.Prime) (lo : 6000 ≤ r) (dv : 64 ∣ r-1)
    (phase : a%32=16) (root : r ∣ 2^a+1) : (if (6000 ≤ r ∧ r < 12500 ∧ r%3=1 ∧ ¬ (2*r-1).Prime) then 4/(3*(4*(r:ℚ))-4) else (if r%3=1 then 4/(3*(r:ℚ)-4) else 2/(3*(r:ℚ)-2))) ≤ 107/1000000 := by
  have min := witness_min pr lo dv
  have rq : (6300:ℚ) ≤ r := by exact_mod_cast min
  by_cases res : r%3=1
  · by_cases hi : r < 12500
    · have cut : (6000 ≤ r ∧ r < 12500 ∧ r%3=1 ∧ ¬ (2*r-1).Prime) := ⟨lo,hi,res,small_base_witness pr lo hi dv res phase root⟩
      rw [if_pos cut]
      apply (div_le_iff₀ (by linarith)).mpr
      linarith
    · rw [if_neg (show ¬(6000 ≤ r ∧ r < 12500 ∧ r%3=1 ∧ ¬ (2*r-1).Prime) from fun h => hi h.2.1),if_pos res]
      have big : (12500:ℚ) ≤ r := by exact_mod_cast Nat.le_of_not_gt hi
      apply (div_le_iff₀ (by linarith)).mpr
      linarith
  · rw [if_neg (show ¬(6000 ≤ r ∧ r < 12500 ∧ r%3=1 ∧ ¬ (2*r-1).Prime) from fun h => res h.2.2.1),if_neg res]
    apply (div_le_iff₀ (by linarith)).mpr
    linarith

-- Uniform error after accounting for the two known members explicitly.
theorem tail_error {x : ℚ} (hx : 6300 ≤ x) :
    (4/3*(7866/7862):ℚ) *
        ((1500000/1499999)^13 * (x/(x-1)*(65537/65536)) - 1 - 1/x - 1/65537)
        ≤ 12/1000000 := by
  let b : ℚ := (1500000/1499999)^13
  have pos : 0<x := by linarith
  have pos' : 0<x-1 := by linarith
  have fx : x/(x-1) ≤ 6300/6299 := by
    apply (div_le_div_iff₀ pos' (by norm_num)).mpr
    linarith
  have d1 : 1/(x*(x-1)) ≤ (1/(6300*6299):ℚ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact mul_le_mul hx (by linarith) (by norm_num) pos.le
  have d2 : 1/((x-1)*65536) ≤ (1/(6299*65536):ℚ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have id : b*(x/(x-1)*(65537/65536))-1-1/x-1/65537 =
      (b-1)*(x/(x-1)*(65537/65536)) + 1/(x*(x-1)) + 1/(65537*65536) + 1/((x-1)*65536) := by
    field_simp
    ring
  have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right fx (by norm_num : (0:ℚ) ≤ 65537/65536))
    (by norm_num [b] : 0 ≤ b-1)
  change (4/3*(7866/7862):ℚ) * (b*_-1-1/x-1/65537) ≤ _
  rw [id]
  norm_num [b] at t d1 d2 ⊢
  linarith only [t,d1,d2]

end High607

namespace High607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


theorem kernel_lower_bound {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z := by
  intro z hz
  have h1le : ∀ w ∈ S, w ∉ ({z} : Finset ℕ) →
      (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw _
    have hwq : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hw).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have h0le : ∀ w ∈ ({z} : Finset ℕ),
      (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    exact div_nonneg (by positivity) (by linarith)
  have hsub : ∏ w ∈ ({z} : Finset ℕ), (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz) h0le h1le
  rw [Finset.prod_singleton] at hsub
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := hsub.trans hadm2
  have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
  have hmul := (div_le_iff₀ (by linarith : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ))).mp hle
  have hlin : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
  exact_mod_cast hlin





set_option maxHeartbeats 1500000 in
theorem support_constraints {n r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hadm2 : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<2100 →
        q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h607 : 607 ∣ n) (h223 : 223 ∣ n) (hn3967 : ¬3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (two : 2 ≤ S.card) (phase : padicValNat 2 n % 32 = 16) (fermat : 65537^2 ∣ n)
    (mr : r ∈ S) (ne : r ≠ 65537) (lo : 6000 ≤ r) (sd : r ∣ 2^padicValNat 2 n+1) (multiple : 64 ∣ r-1) :
    S.card ≤ 15 ∧ ∃ s ∈ S, s ≠ 65537 ∧ s ≠ r ∧ s < 1500000 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1≤48) h48)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card+3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1,hadm1 p hp⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K,K',P,hP,hK,hKK1,hKr0,E,hmem⟩ := setup7 h hS h2
  have hKr : (K':ℚ)/K ≤ 1+1/(2097*2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨parent,seed,unique,_,_,_,_,_⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hd : q ∣ n) (hlt : q<2100) (hne : q≠2) : q ∈ P :=
    (hmem q).mpr ⟨hq,hne,hd,big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) h19 (by decide) (by decide)
  have T3 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p=5 :=
    unique 3 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 (p : ℕ) (hp : p ∈ P) (hd : 5 ∣ p+1) : p=19 :=
    unique 5 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have hs (p : ℕ) (hp : p ∈ P) (lt : p<152) : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 := by
    obtain ⟨prime,ne,d,_⟩ := (hmem p).mp hp
    have listed := small p prime d (lt_trans lt (by decide))
    clear * - listed ne lt
    omega
  have mF : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num,by decide,fermat⟩
  have lower (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2622 ≤ p := by
    have floor := kernel_lower_bound hadm1 hadm2 p hp
    refine ⟨(hNS p hp).1,?_⟩
    clear * - two floor
    omega
  let c : ℚ := 4/3*(7866/7862)
  let w (u : ℕ) : ℚ := (if (6000 ≤ u ∧ u < 12500 ∧ u%3=1 ∧ ¬ (2*u-1).Prime) then 4/(3*(4*(u:ℚ))-4) else (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)))
  have need (B : Finset ℕ) (inc : B ⊆ S) :
      130/1000000 < c*((∏ z ∈ S,(z:ℚ)/(z-1))-1)-(∑ z ∈ B,(c/z-w z)) := by
    by_contra! bound
    have sb (U : Finset ℕ) (sm : ∀ u ∈ U, u≠0 ∧ u≠1 ∧ ∀ d : ℕ, d.Prime → d ∣ u → d ∈ S) :
        ∑ u ∈ U, w u ≤ 130/1000000 := (discounted_sum lower inc U sm).trans bound
    exact node_adjusted hP hNS hK hKr hKK1 hNb sb E (le_trans (by decide : 20≤48) h48) T3 T5 hs
      (mem 3 (by norm_num) h3 (by decide) (by decide)) m5 (mem 7 (by norm_num) h7 (by decide) (by decide))
      m19 (mem 31 (by norm_num) h31 (by decide) (by decide)) (mem 223 (by norm_num) h223 (by decide) (by decide))
      (mem 607 (by norm_num) h607 (by decide) (by decide)) (fun hp => hn3967 ((hmem 3967).mp hp).2.2.1)
  have wf : w 65537 = 2/196609 := by norm_num [w]
  have cardLim : S.card ≤ 15 := by
    by_contra! ge
    have hlow := need {65537} (Finset.singleton_subset_iff.mpr mF)
    rw [Finset.sum_singleton,wf] at hlow
    have estimate := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
    have gq : (16:ℚ) ≤ S.card := by exact_mod_cast ge
    have bd : 4/(2097*((S.card:ℚ)+3)) ≤ (4/(2097*19):ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have up := mul_le_mul_of_nonneg_left (estimate.trans bd) (show 0≤c by norm_num [c])
    norm_num [c] at hlow up
    linarith only [hlow,up]
  refine ⟨cardLim,?_⟩
  by_contra missing
  let T : Finset ℕ := {r,65537}
  have incl : T ⊆ S := by simp [T,Finset.insert_subset_iff,mr,mF]
  have cardT : T.card=2 := by simp [T,ne]
  have tailCount : (S \ T).card ≤ 13 := by
    rw [Finset.card_sdiff_of_subset incl,cardT]
    clear * - cardLim
    omega
  have far (s : ℕ) (mem : s ∈ S \ T) : 1500000 ≤ s := by
    obtain ⟨ins,outs⟩ := Finset.mem_sdiff.mp mem
    by_contra! lt
    apply missing
    exact ⟨s,ins,(fun eq => outs (by simp [T,eq])),(fun eq => outs (by simp [T,eq])),lt⟩
  let f (z : ℕ) : ℚ := (z:ℚ)/(z-1)
  have posf (z : ℕ) (mem : z ∈ S) : 0 ≤ f z := by
    have sz : (2622:ℚ) ≤ z := by exact_mod_cast (lower z mem).2
    apply div_nonneg (by positivity) (by linarith)
  have tail : ∏ z ∈ S \ T, f z ≤ (1500000/1499999:ℚ)^13 := by
    calc
      _ ≤ ∏ _z ∈ S \ T, (1500000/1499999:ℚ) := by
        apply Finset.prod_le_prod (fun z hz => posf z (Finset.mem_sdiff.mp hz).1)
        intro z hz
        have zq : (1500000:ℚ) ≤ z := by exact_mod_cast far z hz
        apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
        linarith
      _ = (1500000/1499999:ℚ)^(S \ T).card := by simp only [Finset.prod_const]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) tailCount
  have known : ∏ z ∈ T,f z = f r*(65537/65536) := by
    simp only [T,Finset.prod_insert (show r ∉ ({65537}:Finset ℕ) by simp [ne]),Finset.prod_singleton]
    norm_num [f]
  have total := mul_le_mul_of_nonneg_right tail (Finset.prod_nonneg (fun z hz => posf z (incl hz)))
  rw [Finset.prod_sdiff incl,known] at total
  have upper := mul_le_mul_of_nonneg_left (sub_le_sub_right total 1) (show 0≤c by norm_num [c])
  have low := need T incl
  rw [show (∑ z ∈ T,(c/z-w z)) = (c/r-w r)+(c/65537-w 65537) by
    simp [T,Finset.sum_insert,ne] <;> ring] at low
  have pr := ((hS r).mp mr).1
  have rq : (6300:ℚ) ≤ r := by exact_mod_cast witness_min pr lo multiple
  have err := tail_error rq
  have wr : w r ≤ 107/1000000 := weight_cap pr lo multiple phase sd
  apply low.not_ge
  calc
    _ ≤ c*((1500000/1499999)^13*(f r*(65537/65536))-1)-((c/r-w r)+(c/65537-w 65537)) :=
      sub_le_sub_right upper _
    _ = c*((1500000/1499999)^13*(f r*(65537/65536))-1-1/r-1/65537)+w r+w 65537 := by ring
    _ ≤ 12/1000000+107/1000000+11/1000000 := add_le_add (add_le_add err wr) (by rw [wf]; norm_num)
    _ = _ := by norm_num

end High607

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H4_R2

def H1 : Prop :=
  ∀ r s : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 15 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    r ∈ S → r ≠ 65537 → 6000 ≤ r → r < 2000000 → r ∣ 2^padicValNat 2 n+1 → 64 ∣ r-1 →
    s ∈ S → s ≠ 65537 → s ≠ r → s < 1500000 →
    (∀ v ∈ S, v ≠ 65537 → v ≠ r → v < 1500000 → 6000 ≤ v ∧ v ∣ 2^padicValNat 2 n+1) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r s : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    607 ∣ n → 223 ∣ n → ¬ 3967 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    3 ≤ S.card → S.card ≤ 15 → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n → 80 ≤ padicValNat 2 n →
    r ∈ S → r ≠ 65537 → 6000 ≤ r → r < 2000000 → r ∣ 2^padicValNat 2 n+1 → 64 ∣ r-1 →
    s ∈ S → s ≠ 65537 → s ≠ r → s < 1500000 →
    ¬ (6000 ≤ s ∧ s ∣ 2^padicValNat 2 n+1) → padicValNat 2 n ≤ A

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1.H4 := by
  classical
  intro binary other
  let C (r s : ℕ) := max (Classical.choose (binary r s)) (Classical.choose (other r s))
  let M (r : ℕ) := (Finset.range 1500000).sup (C r)
  refine ⟨(Finset.range 2000000).sup M,?_⟩
  intro n h hsq S hs adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 small h607 h223 h3967 h48 thick
    two cap phase fermat no3 no7 h80 supplied
  obtain ⟨r,mr,ne,lo,hi,root,congr64⟩ := supplied
  obtain ⟨limit,extra⟩ := High607.support_constraints h hs adm prod h3 h5 h7 h19 h31 small h607 h223
    h3967 h48 two phase fermat mr ne lo root congr64
  obtain ⟨s,ms,sF,sr,smallS⟩ := extra
  have mF : 65537 ∈ S := (hs 65537).mpr ⟨by norm_num,by decide,fermat⟩
  have sub : ({s,r,65537}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,ms,mr,mF]
  have three : 3 ≤ S.card := by simpa [sr,sF,ne] using Finset.card_le_card sub
  have bound (v : ℕ) (lt : v < 1500000) : C r v ≤ (Finset.range 2000000).sup M :=
    (Finset.le_sup (f:=C r) (Finset.mem_range.mpr lt)).trans (Finset.le_sup (f:=M) (Finset.mem_range.mpr hi))
  by_cases mixed : ∃ v ∈ S, v ≠ 65537 ∧ v ≠ r ∧ v < 1500000 ∧ ¬ (6000 ≤ v ∧ v ∣ 2^padicValNat 2 n+1)
  · obtain ⟨v,mv,vF,vr,vlt,absent⟩ := mixed
    have localB := Classical.choose_spec (other r v) n h hsq S hs adm prod h4 h3 h5 h7 h19 univ h16 h64 h31
      small h607 h223 h3967 h48 thick three limit phase fermat no3 no7 h80 mr ne lo hi root congr64 mv vF vr vlt absent
    exact (localB.trans (le_max_right _ _)).trans (bound v vlt)
  · have supplied (v : ℕ) (mv : v ∈ S) (vF : v ≠ 65537) (vr : v ≠ r) (vlt : v < 1500000) :
        6000 ≤ v ∧ v ∣ 2^padicValNat 2 n+1 := by
          by_contra outside
          exact mixed ⟨v,mv,vF,vr,vlt,outside⟩
    have localB := Classical.choose_spec (binary r s) n h hsq S hs adm prod h4 h3 h5 h7 h19 univ h16 h64 h31
      small h607 h223 h3967 h48 thick three limit phase fermat no3 no7 h80 mr ne lo hi root congr64 ms sF sr smallS supplied
    exact (localB.trans (le_max_left _ _)).trans (bound s smallS)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H4_R2
