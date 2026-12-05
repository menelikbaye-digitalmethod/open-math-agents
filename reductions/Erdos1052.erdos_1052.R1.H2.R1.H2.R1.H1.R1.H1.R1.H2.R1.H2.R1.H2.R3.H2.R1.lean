import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3
/-!
# Residue-mass obstruction and Fermat-six kernel reduction

The admissibility product and lower thin-kernel band force at most 54
repeated primes. A weighted smooth-reciprocal bound eliminates the whole
residue-two mass band above 1/74991, hence also 65537 in the repeated set.
This excludes a = 16 mod 32. The remaining valuations divide into
a = 64 mod 128 (two different forced repeated-prime branches from F6)
and 128 | a. No claim of a full solution.
-/
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18
open scoped BigOperators

namespace LTS1052S4B


lemma prod_affine_ge {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℚ)
    (c : ℚ) (hc : 1 ≤ c) (hx : ∀ z ∈ S, 0 ≤ x z) :
    1 + c * ((∏ z ∈ S, (1 + x z)) - 1) ≤ ∏ z ∈ S, (1 + c*x z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ z ∈ s, 0 ≤ x z := fun z hz => hx z (Finset.mem_insert_of_mem hz)
    have hP : 1 ≤ ∏ z ∈ s, (1 + x z) :=
      Finset.one_le_prod fun z hz => by linarith [hxs z hz]
    have hnon : 0 ≤ 1 + c*x a := by nlinarith
    have hih := mul_le_mul_of_nonneg_left (ih hxs) hnon
    have hcross : 0 ≤ c*x a*(c-1)*((∏ z ∈ s, (1+x z))-1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hxa) (by linarith)) (by linarith)
    nlinarith

lemma cardinality_band (S : Finset ℕ)
    (hmin : ∀ z ∈ S, S.card + 3 ≤ z)
    (hY : (6001/6000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hA : (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) :
    S.card ≤ 54 := by
  by_contra! hc
  let c : ℚ := ((S.card:ℚ)+3)/5
  have hcard : (55:ℚ) ≤ S.card := by exact_mod_cast hc
  have hc1 : 1 ≤ c := by dsimp [c]; linarith
  have hp := prod_affine_ge S (fun z => 5/(z:ℚ)) c hc1 (fun z hz => by positivity)
  have hcmp : (∏ z ∈ S, (1+c*(5/(z:ℚ)))) ≤ ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) := by
    refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
    · exact add_nonneg zero_le_one (mul_nonneg (by linarith) (by positivity))
    · have hz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast hmin z hz
      have hden : 0 < (z:ℚ)-2-(S.card:ℚ) := by linarith
      have hz0 : 0 < (z:ℚ) := by linarith
      dsimp [c]
      have he : (1:ℚ) + ((S.card:ℚ)+3)/5*(5/(z:ℚ)) = 1+((S.card:ℚ)+3)/(z:ℚ) := by field_simp
      rw [he, le_div_iff₀ hden]
      have haux : (((S.card:ℚ)+3)/(z:ℚ))*z = (S.card:ℚ)+3 := div_mul_cancel₀ _ hz0.ne'
      have hq : 0 ≤ ((S.card:ℚ)+3)/(z:ℚ) := by positivity
      have hk : 0 ≤ (S.card:ℚ)+2 := by positivity
      nlinarith [mul_nonneg hq hk]
  have hb := hp.trans (hcmp.trans hA)
  have hl : 0 < c * ((∏ z ∈ S, (1+5/(z:ℚ))) - 6001/6000) :=
    mul_pos (by linarith) (by linarith)
  dsimp [c] at hb hl
  nlinarith

lemma one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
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

lemma reciprocal_mass_lower (S : Finset ℕ)
    (hY : (6001/6000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ))) :
    (1/6001:ℚ) < ∑ z ∈ S, 5/(z:ℚ) := by
  have hprod := one_sub_sum_mul_prod_le S (fun z => 5/(z:ℚ)) (fun z hz => by positivity)
  by_contra! hsum
  have h₀ : (0:ℚ) < 1 - ∑ z ∈ S, 5/(z:ℚ) := by linarith
  have hh := mul_lt_mul_of_pos_left hY h₀
  nlinarith

theorem small_kernel_witness (S : Finset ℕ)
    (hmin : ∀ z ∈ S, S.card + 3 ≤ z)
    (hY : (6001/6000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hA : (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) :
    S.card ≤ 54 ∧ ∃ z ∈ S, z < 1620270 := by
  have hc := cardinality_band S hmin hY hA
  refine ⟨hc, ?_⟩
  have hl := reciprocal_mass_lower S hY
  by_contra! hbig
  have hsum : (∑ z ∈ S, 5/(z:ℚ)) ≤ ∑ _z ∈ S, (5/1620270:ℚ) := by
    apply Finset.sum_le_sum
    intro z hz
    have hz' : (1620270:ℚ) ≤ z := by exact_mod_cast hbig z hz
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hz'
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hc' : (S.card:ℚ) ≤ 54 := by exact_mod_cast hc
  linarith




lemma weight_residue_mass {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 25000 ≤ z)
    (hY : ∏ z ∈ N, (1+5/(z:ℚ)) ≤ 5001/5000)
    (hM : (1/74991:ℚ) ≤ ∑ z ∈ N.filter (fun z => z%3=2), 1/(z:ℚ))
    (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (90000 / 89996) * (1 / 29999) := by
  let T := N.filter (fun z => z%3=2)
  let W := U ∪ T
  let C : ℚ := 4/3 * (75000/74996)
  let f : ℕ → ℚ := fun u => if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
  have hW : ∀ u ∈ W, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hU u hu
    · have huN := (Finset.mem_filter.mp hu).1
      have hlo := (hN u huN).2
      refine ⟨by omega, by omega, fun r hr hd => ?_⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hr (hN u huN).1).mp hd]
  have hWge : ∀ u ∈ W, 25000 ≤ u := by
    intro u hu
    obtain ⟨h0,h1,hr⟩ := hW u hu
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    exact ((hN _ hmem).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero h0))
  have h1W : 1 ∉ W := fun h => (hW 1 h).2.1 rfl
  have hsm := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 W) (fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · refine ⟨one_ne_zero, fun r hr hd => ?_⟩
      exact False.elim (hr.not_dvd_one hd)
    · exact ⟨(hW u hu).1,(hW u hu).2.2⟩)
  rw [Finset.sum_insert h1W, Nat.cast_one, div_one] at hsm
  have hrec := prod_recip_25000 (fun z hz => (hN z hz).2) hY
  have hsum : (∑ u ∈ W, 1/(u:ℚ)) ≤ 1/24999 := by linarith
  have hsub : U ⊆ W := Finset.subset_union_left
  have htW : T ⊆ W := Finset.subset_union_right
  have hUW : (∑ u ∈ U, f u) ≤ ∑ u ∈ W, f u := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => ?_)
    have h := hWge u hu
    have hq : (25000:ℚ) ≤ u := by exact_mod_cast h
    dsimp [f]
    split_ifs <;> apply div_nonneg <;> linarith
  have hC : (0:ℚ) ≤ C := by norm_num [C]
  have hTweight : (∑ u ∈ T, f u) ≤ C/2 * ∑ u ∈ T, 1/(u:ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    have hz3 := (Finset.mem_filter.mp hz).2
    have hzlo := (hN z (Finset.mem_filter.mp hz).1).2
    have hzq : (25000:ℚ) ≤ z := by exact_mod_cast hzlo
    have hz0 : (0:ℚ) < z := by linarith
    dsimp [f,C]
    rw [if_neg (by omega : z%3 ≠ 1)]
    rw [show (4/3*(75000/74996)/2:ℚ)= 50000/74996 by norm_num]
    rw [show (50000/74996:ℚ)*(1/(z:ℚ)) = (50000/74996)/(z:ℚ) by ring]
    rw [div_le_div_iff₀ (by linarith) hz0]
    linarith
  have hrest : (∑ u ∈ W \ T, f u) ≤ C * ∑ u ∈ W \ T, 1/(u:ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hh := xw_le (c := 25000) (by norm_num) (hWge u (Finset.mem_sdiff.mp hu).1)
    dsimp [C,f]
    norm_num at hh ⊢
    exact hh
  have hs1 := Finset.sum_sdiff (f := fun u : ℕ => 1/(u:ℚ)) htW
  have hs2 := Finset.sum_sdiff (f := f) htW
  have hbound : (∑ u ∈ W, f u) ≤ C*(1/24999 - 1/(2*74991)) := by
    have hs3 : (∑ u ∈ W \ T, 1/(u:ℚ)) ≤ 1/24999 - ∑ u ∈ T, 1/(u:ℚ) := by linarith
    have hs4 := mul_le_mul_of_nonneg_left hs3 hC
    have hs5 := mul_le_mul_of_nonneg_left hM (show 0 ≤ C/2 by positivity)
    change C/2 * (1/74991:ℚ) ≤ C/2 * ∑ z ∈ T, 1/(z:ℚ) at hs5
    linarith
  refine hUW.trans (hbound.trans ?_)
  norm_num [C]

-- Component divisor technique adapted from @jaredsaintaubin PR #39881.


lemma component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

lemma force_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hs : ¬ p^2 ∣ n) : n.factorization p = 1 := by
  have h0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have ha := hp.factorization_pos_of_dvd h0 hd
  have hb : ¬ 2 ≤ n.factorization p := fun hh => hs ((hp.pow_dvd_iff_le_factorization h0).mpr hh)
  omega

lemma odd_multiple_fermat {d a : ℕ} (h : a % (2*d) = d) : 2^d+1 ∣ 2^a+1 := by
  have he : a = d * (2 * (a / (2*d)) + 1) := by
    have hr := Nat.div_add_mod a (2*d)
    rw [h] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1
    (show Odd (2 * (a / (2*d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

lemma fermat_component {n d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (hq : q.Coprime 2) (hd : q ∣ 2^d+1)
    (ha : padicValNat 2 n % (2*d) = d) : q ∣ n := by
  apply component_divisor hn Nat.prime_two h2 hq
  rw [Nat.factorization_def n Nat.prime_two]
  exact hd.trans (odd_multiple_fermat ha)

theorem fermat4_repeated {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (ha : padicValNat 2 n % 32 = 16)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (h11 : ¬ 11 ∣ n) : 65537 ∈ S := by
  have hd : 65537 ∣ n := fermat_component (d:=16) hn h2 (by norm_num) (by norm_num) ha
  have hp : Nat.Prime 65537 := by norm_num
  apply (hS 65537).mpr
  refine ⟨hp,by norm_num,?_⟩
  by_contra hs
  have he := force_simple hn hp hd hs
  apply h11
  apply component_divisor hn hp hd (by norm_num)
  rw [he]
  norm_num

theorem fermat6_factors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (ha : padicValNat 2 n % 128 = 64) :
    274177 ∣ n ∧ 67280421310721 ∣ n := by
  exact ⟨fermat_component (d:=64) hn h2 (by norm_num) (by norm_num) ha,
    fermat_component (d:=64) hn h2 (by norm_num) (by norm_num) ha⟩

lemma valuation_split {a : ℕ} (h16 : 16 ∣ a) (h32 : a%64 ≠ 32)
    (hnot : a%32 ≠ 16) : 64 ∣ a := by omega


lemma fermat_chain {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hF : 274177 ∣ n) (hnot : ¬13709 ∣ n) :
    274177 ∈ S ∨ 137089 ∈ S := by
  have hp : Nat.Prime 274177 := by norm_num
  have hq : Nat.Prime 137089 := by norm_num
  by_cases hs : 274177^2 ∣ n
  · exact Or.inl ((hS 274177).mpr ⟨hp,by norm_num,hs⟩)
  right
  have hdiv : 137089 ∣ n := component_divisor hn hp hF (by norm_num)
    (by rw [force_simple hn hp hF hs]; norm_num)
  apply (hS 137089).mpr
  refine ⟨hq,by norm_num,?_⟩
  by_contra hqs
  exact hnot (component_divisor hn hq hdiv (by norm_num)
    (by rw [force_simple hn hq hdiv hqs]; norm_num))

lemma valuation_split128 {a : ℕ} (hd : 64 ∣ a) (he : a % 128 ≠ 64) : 128 ∣ a := by omega
end LTS1052S4B

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3_H2_R1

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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    6001 / 6000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n → (∃ z ∈ S, z % 3 = 1) →
    ¬ 524287 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    S.card ≤ 54 → (∃ z ∈ S, z < 1620270) →
    (∑ z ∈ S.filter (fun z => z % 3 = 2), 1 / (z : ℚ)) < 1 / 74991 →
    padicValNat 2 n % 128 = 64 → 274177 ∈ S → 67280421310721 ∣ n →
    padicValNat 2 n ≤ A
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    6001 / 6000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n → (∃ z ∈ S, z % 3 = 1) →
    ¬ 524287 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    S.card ≤ 54 → (∃ z ∈ S, z < 1620270) →
    (∑ z ∈ S.filter (fun z => z % 3 = 2), 1 / (z : ℚ)) < 1 / 74991 →
    padicValNat 2 n % 128 = 64 → 274177 ∉ S → 137089 ∈ S →
    67280421310721 ∣ n →
    padicValNat 2 n ≤ A
def H3 : Prop :=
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
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    6001 / 6000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 19423 ∣ n →
    63463 ∣ n → ¬ 63463 ^ 2 ∣ n → 131071 ∣ n → ¬ 131071 ^ 2 ∣ n → (∃ z ∈ S, z % 3 = 1) →
    ¬ 524287 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933) →
    S.card ≤ 54 → (∃ z ∈ S, z < 1620270) →
    (∑ z ∈ S.filter (fun z => z % 3 = 2), 1 / (z : ℚ)) < 1 / 74991 →
    128 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

open LTS1052S4B
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3.H2 := by
  rintro ⟨A1,hA1⟩ ⟨A2,hA2⟩ ⟨A3,hA3⟩
  refine ⟨max A1 (max A2 A3), fun n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
    h3967 hm64 hy6000 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hex1 hn524 hgap2 => ?_⟩
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) hm64)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hPN : ∀ p ∈ P, p ∉ S := fun p hp => ((hmem p).mp hp).2.2.2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m7933 := mem 7933 (by norm_num) h7933 (by norm_num) (by norm_num)
  have m63463 : 63463 ∈ P := (hmem 63463).mpr ⟨by norm_num, by norm_num, h63, fun hx =>
    h63n ((hS 63463).mp hx).2.2⟩

  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have h127 : 127 ∉ P := fun hx => by
    rcases hgap2 127 (by norm_num) ((hmem 127).mp hx).2.2.1 (by norm_num) with
      e | e | e | e | e | e | e | e | e | e <;> norm_num at e
  have n8191 : 8191 ∉ P := fun hx => hn8191 ((hmem 8191).mp hx).2.2.1
  have n19423 : 19423 ∉ P := fun hx => hn19423 ((hmem 19423).mp hx).2.2.1
  have hmass : (∑ z ∈ S.filter (fun z => z % 3 = 2), 1 / (z : ℚ)) < 1 / 74991 := by
    by_contra! hM
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3.node_thin6000 hP hPN hNS hK hKr hKK1 hNb hge
      (weight_residue_mass (fun z hz => ⟨(hNS z hz).1,hge z hz⟩) hthin hM) E
      (le_trans (by norm_num) hm64) T3 T5 h127 m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 n8191 n19423
  have hcard := small_kernel_witness S (fun z hz => (hadm1 z hz).2) hy6000 hadm2
  have hn11 : ¬ 11 ∣ n := by
    intro hd
    rcases hgap2 11 (by norm_num) hd (by norm_num) with
      e | e | e | e | e | e | e | e | e | e <;> norm_num at e
  have hn13709 : ¬ 13709 ∣ n := by
    intro hd
    rcases hgap2 13709 (by norm_num) hd (by norm_num) with
      e | e | e | e | e | e | e | e | e | e <;> norm_num at e
  have hn16 : padicValNat 2 n % 32 ≠ 16 := by
    intro he
    have hF := fermat4_repeated h h2 he hS hn11
    have hF' : 65537 ∈ S.filter (fun z => z % 3 = 2) := Finset.mem_filter.mpr ⟨hF, by norm_num⟩
    have hf : (1/65537:ℚ) ≤ ∑ z ∈ S.filter (fun z => z % 3 = 2), 1/(z:ℚ) := by
      exact Finset.single_le_sum (f := fun z : ℕ => 1/(z:ℚ)) (fun z _ => by positivity) hF'
    exact (not_lt_of_ge ((show (1/74991:ℚ) ≤ 1/65537 by norm_num).trans hf)) hmass
  have hd64 := valuation_split h16 h64 hn16
  by_cases he : padicValNat 2 n % 128 = 64
  · obtain ⟨hF,hFbig⟩ := fermat6_factors h h2 he
    by_cases hFr : 274177 ∈ S
    · exact (hA1 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 hm64
        hy6000 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hex1 hn524 hgap2
        hcard.1 hcard.2 hmass he hFr hFbig).trans (le_max_left _ _)
    · have hFr2 : 137089 ∈ S := (fermat_chain h hS hF hn13709).resolve_left hFr
      exact (hA2 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 hm64
        hy6000 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hex1 hn524 hgap2
        hcard.1 hcard.2 hmass he hFr hFr2 hFbig).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hd128 := valuation_split128 hd64 he
    exact (hA3 n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 hm64
      hy6000 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n hex1 hn524 hgap2
      hcard.1 hcard.2 hmass hd128).trans ((le_max_right _ _).trans (le_max_right _ _))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3_H2_R1
