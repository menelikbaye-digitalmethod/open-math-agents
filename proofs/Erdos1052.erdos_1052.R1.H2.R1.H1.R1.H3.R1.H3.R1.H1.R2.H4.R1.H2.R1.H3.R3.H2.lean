import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H2_R1_H3_R3
import Mathlib

/-!
In the dyadic height-one branch at `6700417`, the repeated primes have reciprocal sum at
most `1 / 385`. This sharpens the contribution of the simple-prime chains enough to
contradict the unitary-divisor product formula.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (exists_prime_mod3 kernel_balance mersenne_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_anti master_gen one_add_pow_dvd_of_odd_mul
    prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (dvd_of_dvd_two_mul dvd_two_mul_of_src le_fact_of_sq two_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H2_R1_H3_R3
  (small_factor_eq)

private theorem sum_add_one_le_prod {T : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ i ∈ T, 0 ≤ f i) :
    1 + ∑ i ∈ T, f i ≤ ∏ i ∈ T, (1 + f i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    have a := hf j (Finset.mem_insert_self _ _)
    have rest : ∀ i ∈ T, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    calc
      1 + (f j + ∑ i ∈ T, f i) ≤ (1 + f j) * (1 + ∑ i ∈ T, f i) := by
        nlinarith [mul_nonneg a (Finset.sum_nonneg rest)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih rest) (by linarith)

private theorem one_sub_sum_le_product {T : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ i ∈ T, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ T, f i ≤ ∏ i ∈ T, (1 - f i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    have a := hf j (Finset.mem_insert_self _ _)
    have rest : ∀ i ∈ T, 0 ≤ f i ∧ f i ≤ 1 :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    calc
      1 - (f j + ∑ i ∈ T, f i) ≤ (1 - f j) * (1 - ∑ i ∈ T, f i) := by
        nlinarith [mul_nonneg a.1 (Finset.sum_nonneg fun i hi => (rest i hi).1)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih rest) (by linarith [a.2])

set_option maxHeartbeats 800000 in
private theorem sparse_sum {S : Finset ℕ} (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hw : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55) :
    ((S.card : ℚ) + 3) * (∑ z ∈ S, 1 / (z : ℚ)) ≤ 1 / 55 := by
  let c : ℚ := S.card
  have hc : 0 ≤ c := by positivity
  have term (z : ℕ) (hz : z ∈ S) :
      1 + (c + 3) * (1 / (z : ℚ)) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - c) := by
    have hz' : c + 3 ≤ (z : ℚ) := by
      change (S.card : ℚ) + 3 ≤ (z : ℚ)
      exact_mod_cast hbig z hz
    have den : 0 < (z : ℚ) - 2 - c := by linarith
    have hz0 : 0 < (z : ℚ) := by linarith
    have hnum : 0 ≤ c + 3 := by linarith
    have hdenle : (z : ℚ) - 2 - c ≤ z := by linarith
    calc
      1 + (c + 3) * (1 / (z : ℚ)) = 1 + (c + 3) / (z : ℚ) := by ring
      _ ≤ 1 + (c + 3) / ((z : ℚ) - 2 - c) :=
        add_le_add_right (div_le_div_of_nonneg_left hnum den hdenle) _
      _ = ((z : ℚ) + 1) / ((z : ℚ) - 2 - c) := by field_simp; ring
  have bound := (sum_add_one_le_prod (T := S) (f := fun z => (c + 3) * (1 / (z : ℚ)))
    (fun z _ => mul_nonneg (by linarith) (by positivity))).trans
      ((Finset.prod_le_prod (fun z _ => by positivity) term).trans hw)
  rw [← Finset.mul_sum] at bound
  linarith

private theorem simple_exponent {n p : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpS : p ∉ S) :
    n.factorization p = 1 := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have pos := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have lt : ¬ 2 ≤ n.factorization p := fun h =>
    hpS ((hS p).mpr ⟨prime, hp2, (prime.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem sparse_floor {S : Finset ℕ} (hc : 2 ≤ S.card)
    (hs : ((S.card : ℚ) + 3) * (∑ z ∈ S, 1 / (z : ℚ)) ≤ 1 / 55)
    {p : ℕ} (hp : p ∈ S) (hp0 : 0 < p) : 275 ≤ p := by
  have hcard : (2 : ℚ) ≤ S.card := by exact_mod_cast hc
  have hpos : (0 : ℚ) < p := by exact_mod_cast hp0
  have total := Finset.single_le_sum (f := fun z : ℕ => 1 / (z : ℚ))
    (fun z _ => by positivity) hp
  have step := (mul_le_mul_of_nonneg_left total (by linarith : 0 ≤ (S.card : ℚ) + 3)).trans hs
  have h : (5 : ℚ) / p ≤ 1 / 55 := by
    calc
      (5 : ℚ) / p ≤ ((S.card : ℚ) + 3) / p := div_le_div_of_nonneg_right (by linarith) hpos.le
      _ = _ := by ring
      _ ≤ _ := step
  have := (div_le_iff₀ hpos).mp h
  have : (275 : ℚ) ≤ p := by linarith
  exact_mod_cast this

private theorem sparse_reciprocal {S : Finset ℕ} (h641 : 641 ∈ S)
    (h670 : 6700417 ∈ S) {r : ℕ} (hr : r ∈ S) (hrBig : 1024 < r)
    (hr670 : r ≠ 6700417)
    (hs : ((S.card : ℚ) + 3) * (∑ z ∈ S, 1 / (z : ℚ)) ≤ 1 / 55) :
    (∑ z ∈ S, 1 / (z : ℚ)) ≤ 1 / 385 := by
  let t : ℚ := ∑ z ∈ S, 1 / (z : ℚ)
  by_cases hc : 4 ≤ S.card
  · have hc' : (4 : ℚ) ≤ S.card := by exact_mod_cast hc
    have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ => by positivity
    change ((S.card : ℚ) + 3) * t ≤ 1 / 55 at hs
    change t ≤ 1 / 385
    nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (S.card : ℚ) - 4) ht]
  · have hr641 : r ≠ 641 := by omega
    have sub : ({641, 6700417, r} : Finset ℕ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have nea : 641 ∉ ({6700417, r} : Finset ℕ) := by simp [Ne.symm hr641]
    have neb : 6700417 ∉ ({r} : Finset ℕ) := by simp [Ne.symm hr670]
    have eq := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_insert_of_notMem nea, Finset.card_insert_of_notMem neb,
        Finset.card_singleton]
      omega)
    rw [← eq, Finset.sum_insert nea, Finset.sum_insert neb, Finset.sum_singleton]
    have hrq : (1024 : ℚ) ≤ r := by exact_mod_cast hrBig.le
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1024) hrq
    linarith

-- Deleting the least prime factor embeds the positive S-smooth integers other than 1
-- into pairs consisting of a prime in S and a smaller S-smooth integer.
private theorem smooth_reciprocals {S U : Finset ℕ}
    (hU : ∀ u ∈ U, 1 < u ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S)
    (hS : (∑ p ∈ S, 1 / (p : ℚ)) ≤ 1 / 385) :
    (∑ u ∈ U, 1 / (u : ℚ)) ≤ 1 / 384 := by
  classical
  let M := U.sup id + 1
  let V := (Finset.Icc 1 M).filter (fun v => ∀ p : ℕ, p.Prime → p ∣ v → p ∈ S)
  have memV {v : ℕ} : v ∈ V ↔ 1 ≤ v ∧ v ≤ M ∧ (∀ p : ℕ, p.Prime → p ∣ v → p ∈ S) := by
    simp only [V, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  have h1 : 1 ∈ V := memV.mpr ⟨le_rfl, by dsimp [M]; omega,
    fun p hp hd => (hp.ne_one (Nat.dvd_one.mp hd)).elim⟩
  have sub : U ⊆ V.erase 1 := fun u hu => by
    obtain ⟨hu1, hfac⟩ := hU u hu
    have hle : u ≤ U.sup id := Finset.le_sup (f := id) hu
    exact Finset.mem_erase.mpr ⟨by omega, memV.mpr ⟨by omega, by dsimp [M]; omega, hfac⟩⟩
  let g (u : ℕ) := (u.minFac, u / u.minFac)
  have back (u : ℕ) : (g u).1 * (g u).2 = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have inj : Set.InjOn g (V.erase 1 : Set ℕ) := fun u _ v _ h => by
    rw [← back u, ← back v, h]
  have maps : (V.erase 1).image g ⊆ S ×ˢ V := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hu1, huV⟩ := Finset.mem_erase.mp hu
    obtain ⟨huPos, huMax, huFac⟩ := memV.mp huV
    have hprime := Nat.minFac_prime hu1
    have hd := Nat.minFac_dvd u
    have hle := Nat.le_of_dvd (by omega) hd
    refine Finset.mem_product.mpr ⟨huFac _ hprime hd, memV.mpr ⟨?_, ?_, ?_⟩⟩
    · exact Nat.div_pos hle hprime.pos
    · exact (Nat.div_le_self _ _).trans huMax
    · intro p hp hpd
      exact huFac p hp (hpd.trans (Nat.div_dvd_of_dvd hd))
  let F : ℚ := ∑ u ∈ V, 1 / (u : ℚ)
  let G : ℚ := ∑ u ∈ V.erase 1, 1 / (u : ℚ)
  have hFG : G + 1 = F := by
    simpa [F, G] using Finset.sum_erase_add V (fun u : ℕ => 1 / (u : ℚ)) h1
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => by positivity
  have hG : G ≤ (1 / 385) * F := calc
    G = ∑ x ∈ (V.erase 1).image g, ((1 / (x.1 : ℚ)) * (1 / (x.2 : ℚ))) := by
      rw [Finset.sum_image inj]
      apply Finset.sum_congr rfl
      intro u _
      rw [one_div_mul_one_div, ← Nat.cast_mul, back]
    _ ≤ ∑ x ∈ S ×ˢ V, ((1 / (x.1 : ℚ)) * (1 / (x.2 : ℚ))) :=
      Finset.sum_le_sum_of_subset_of_nonneg maps (fun _ _ _ => by positivity)
    _ = (∑ p ∈ S, 1 / (p : ℚ)) * F := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp only [F, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right hS hF
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    (show G ≤ 1 / 384 by linarith)

private theorem half_power_sum (T : Finset ℕ) {k : ℕ} (hk : ∀ j ∈ T, k ≤ j) :
    (∑ j ∈ T, (1 / 2 : ℚ) ^ j) ≤ 2 * (1 / 2 : ℚ) ^ k := by
  have sub : T ⊆ Finset.Ico k (T.sup id + 1) := by
    intro j hj
    have := Finset.le_sup (f := id) hj
    exact Finset.mem_Ico.mpr ⟨hk j hj, by simpa using Nat.lt_succ_of_le this⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  calc
    _ ≤ (1 / 2 : ℚ) ^ k / (1 - 1 / 2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by ring

private theorem leaf_fiber_sum (T : Finset ℕ) (u k : ℕ)
    (hT : ∀ p ∈ T, k ≤ (p + 1).factorization 2 ∧
      p + 1 = 2 ^ (p + 1).factorization 2 * u) :
    (∑ p ∈ T, 2 / ((p : ℚ) + 1)) ≤ (2 / (u : ℚ)) * (2 * (1 / 2 : ℚ) ^ k) := by
  let f (p : ℕ) := (p + 1).factorization 2
  have hinj : Set.InjOn f (T : Set ℕ) := fun p hp q hq h => by
    have eq1 := (hT p hp).2
    have eq2 := (hT q hq).2
    change (p + 1).factorization 2 = (q + 1).factorization 2 at h
    rw [h, ← eq2] at eq1
    exact Nat.add_right_cancel eq1
  have eq : (∑ p ∈ T, 2 / ((p : ℚ) + 1)) =
      (2 / (u : ℚ)) * ∑ j ∈ T.image f, (1 / 2 : ℚ) ^ j := by
    rw [Finset.mul_sum, Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro p hp
    have he : (p : ℚ) + 1 = (2 : ℚ) ^ f p * (u : ℚ) := by
      exact_mod_cast (hT p hp).2
    rw [he, div_pow, one_pow, div_mul_div_comm]
    rw [mul_one, mul_comm (u : ℚ)]
  rw [eq]
  refine mul_le_mul_of_nonneg_left (half_power_sum _ ?_) (by positivity)
  intro j hj
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
  exact (hT p hp).1

private theorem small_leaf_sum {S L : Finset ℕ} (hs : (∑ z ∈ S, 1 / (z : ℚ)) ≤ 1 / 385)
    (h641 : 641 ∈ S)
    (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧
      (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ S) :
    (∑ p ∈ L, 2 / ((p : ℚ) + 1)) ≤ 29 / 10000 := by
  let part (p : ℕ) := (p + 1) / 2 ^ (p + 1).factorization 2
  let U := insert 641 (L.image part)
  have hU641 : 641 ∈ U := Finset.mem_insert_self _ _
  have info (p : ℕ) (hp : p ∈ L) :
      1 ≤ (p + 1).factorization 2 ∧ p + 1 = 2 ^ (p + 1).factorization 2 * part p := by
    obtain ⟨hpr, hp2, _, _⟩ := hL p hp
    have odd := hpr.eq_two_or_odd.resolve_left hp2
    exact ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega),
      (Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2).symm⟩
  have smooth : ∀ u ∈ U, 1 < u ∧ ∀ c : ℕ, c.Prime → c ∣ u → c ∈ S := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · refine ⟨by decide, fun c hc hd => ?_⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 641)).mp hd]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨_, _, hp1, hsrc⟩ := hL p hp
      have hpos : 0 < part p := Nat.ordCompl_pos 2 (by omega : p + 1 ≠ 0)
      change part p ≠ 1 at hp1
      refine ⟨by omega, fun c hc hd => hsrc c hc ?_ (hd.trans (Nat.ordCompl_dvd _ 2))⟩
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : p + 1 ≠ 0) hd
  have bound := smooth_reciprocals smooth hs
  have erase := Finset.sum_erase_add U (fun u : ℕ => 1 / (u : ℚ)) hU641
  have maps : ∀ p ∈ L, part p ∈ U :=
    fun _ hp => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)
  -- The odd part 641 can only occur with binary exponent at least 3.
  have fiber (u : ℕ) :
      (∑ p ∈ L.filter (fun p => part p = u), 2 / ((p : ℚ) + 1)) ≤
        if u = 641 then 1 / (2 * 641) else 2 / (u : ℚ) := by
    by_cases h : u = 641
    · subst u
      rw [if_pos rfl]
      have b := leaf_fiber_sum (L.filter (fun p => part p = 641)) 641 3 (fun p hp => by
        obtain ⟨hpL, heq⟩ := Finset.mem_filter.mp hp
        obtain ⟨lo, eq⟩ := info p hpL
        rw [heq] at eq
        refine ⟨?_, eq⟩
        by_contra! hlt
        have pp := (hL p hpL).1
        have cases : (p + 1).factorization 2 = 1 ∨ (p + 1).factorization 2 = 2 := by omega
        rcases cases with h1 | h2
        · rw [h1] at eq
          norm_num at eq
          have : p = 1281 := by omega
          subst p
          norm_num at pp
        · rw [h2] at eq
          norm_num at eq
          have : p = 2563 := by omega
          subst p
          norm_num at pp)
      norm_num at b ⊢
      exact b
    · rw [if_neg h]
      have b := leaf_fiber_sum (L.filter (fun p => part p = u)) u 1 (fun p hp => by
        obtain ⟨hpL, eq⟩ := Finset.mem_filter.mp hp
        exact ⟨(info p hpL).1, eq ▸ (info p hpL).2⟩)
      simpa using b
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine (Finset.sum_le_sum fun u _ => fiber u).trans ?_
  rw [← Finset.sum_erase_add U _ hU641, if_pos rfl]
  have eq : (∑ u ∈ U.erase 641, if u = 641 then (1 / (2 * 641) : ℚ) else 2 / (u : ℚ)) =
      2 * ∑ u ∈ U.erase 641, 1 / (u : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u hu => by rw [if_neg (Finset.ne_of_mem_erase hu)]; ring
  rw [eq]
  linarith

private theorem reciprocal_product {T : Finset ℕ} {f : ℕ → ℚ} {b : ℚ}
    (hf : ∀ i ∈ T, 0 ≤ f i ∧ f i ≤ 1) (hs : (∑ i ∈ T, f i) ≤ b) (hb : b < 1) :
    (∏ i ∈ T, (1 / (1 - f i))) ≤ 1 / (1 - b) := by
  calc
    (∏ i ∈ T, (1 / (1 - f i))) = 1 / ∏ i ∈ T, (1 - f i) := by
      simpa only [Finset.prod_const_one] using
        Finset.prod_div_distrib (s := T) (fun _ => (1 : ℚ)) (fun i => 1 - f i)
    _ ≤ _ := one_div_le_one_div_of_le (by linarith)
      ((sub_le_sub_left hs 1).trans (one_sub_sum_le_product hf))

private def simpleRatio (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def pathRatio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private theorem simple_product_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T : Finset ℕ} (hT : ∀ p ∈ T, p ∈ n.primeFactors ∧ n.factorization p = 1) :
    (∏ p ∈ T, simpleRatio p) ≤ 2 := by
  have eq := (prod_eq_two_mul hn).trans
    (congrArg (fun m : ℕ => 2 * m) (prod_primeFactors_pow_self hn.2.ne').symm)
  have eqQ := congrArg (fun m : ℕ => (m : ℚ)) eq
  push_cast at eqQ
  let g (p : ℕ) : ℚ := (p : ℚ) ^ n.factorization p
  have hg (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < g p := by
    have pos : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    exact pow_pos pos _
  calc
    (∏ p ∈ T, simpleRatio p) = ∏ p ∈ T, (1 + 1 / g p) := by
      exact Finset.prod_congr rfl fun p hp => by simp [simpleRatio, g, (hT p hp).2]
    _ ≤ ∏ p ∈ n.primeFactors, (1 + 1 / g p) := by
      exact Finset.prod_le_prod_of_subset_of_one_le (fun p hp => (hT p hp).1)
        (fun p hp => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
    _ = (∏ p ∈ n.primeFactors, (1 + g p)) / (∏ p ∈ n.primeFactors, g p) := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun p hp => by field_simp [(hg p hp).ne']; ring
    _ = 2 := (div_eq_iff (Finset.prod_pos hg).ne').mpr eqQ

set_option maxHeartbeats 1200000 in
private theorem repeated_ratio {n : ℕ} {S : Finset ℕ} (hn0 : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 275 ≤ p) (hrecip : (∑ p ∈ S, 1 / (p : ℚ)) ≤ 1 / 385) :
    (↑(∏ p ∈ S, (1 + p ^ n.factorization p)) : ℚ) / ↑(∏ p ∈ S, p ^ n.factorization p) ≤
      100000 / 99999 := by
  let t (p : ℕ) : ℚ := 1 / (p : ℚ) ^ 2
  have sum : (∑ p ∈ S, t p) ≤ 1 / 100000 := by
    calc
      (∑ p ∈ S, t p) ≤ ∑ p ∈ S, (1 / 275) * (1 / (p : ℚ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have h : (275 : ℚ) ≤ p := by exact_mod_cast hmin p hp
        dsimp [t]
        rw [pow_two, ← one_div_mul_one_div]
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) h) (by positivity)
      _ = (1 / 275) * ∑ p ∈ S, 1 / (p : ℚ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 275) * (1 / 385 : ℚ) := mul_le_mul_of_nonneg_left hrecip (by norm_num)
      _ ≤ _ := by norm_num
  push_cast
  rw [← Finset.prod_div_distrib]
  calc
    (∏ p ∈ S, (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) ≤
        ∏ p ∈ S, (1 / (1 - t p)) := by
      apply Finset.prod_le_prod (fun p hp => by positivity)
      intro p hp
      have h : (275 : ℚ) ≤ p := by exact_mod_cast hmin p hp
      have p0 : (0 : ℚ) < p := by linarith
      have e : 2 ≤ n.factorization p :=
        ((hS p).mp hp).1.pow_dvd_iff_le_factorization hn0 |>.mp ((hS p).mp hp).2.2
      have hpow : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ n.factorization p :=
        pow_le_pow_right₀ (by linarith) e
      have ht0 : 0 ≤ t p := by dsimp [t]; positivity
      have ht1 : t p < 1 := by
        dsimp [t]
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      have hden : 0 < (p : ℚ) ^ n.factorization p := pow_pos p0 _
      calc
        (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p =
          1 + 1 / (p : ℚ) ^ n.factorization p := by rw [add_div, div_self hden.ne', add_comm]
        _ ≤ 1 + t p := add_le_add_right (one_div_le_one_div_of_le (pow_pos p0 _) hpow) _
        _ ≤ _ := by
          rw [le_div_iff₀ (sub_pos.mpr ht1)]
          nlinarith [sq_nonneg (t p)]
    _ ≤ 1 / (1 - (1 / 100000 : ℚ)) := by
      apply reciprocal_product (fun p hp => ?_) sum (by norm_num)
      have h : (275 : ℚ) ≤ p := by exact_mod_cast hmin p hp
      have h0 : (0 : ℚ) < p := by linarith
      dsimp [t]
      refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
      nlinarith
    _ = _ := by norm_num

-- The simple-prime path argument is Graham's, formalized by @adammcarter in
-- proofs/Erdos1052.erdos_1052.R1.H1.lean.
set_option maxHeartbeats 1000000 in
private theorem height_pressure {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 275 ≤ p) (hrecip : (∑ p ∈ S, 1 / (p : ℚ)) ≤ 1 / 385)
    (h641 : 641 ∈ S) (ha : 32 ≤ n.factorization 2)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → simpleRatio p ≤ β p ∧ β p ≤ pathRatio p)
    (hstep : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ∀ c ∈ n.primeFactors, c ≠ 2 → c ∉ S →
      c ∣ p + 1 → β c ≠ pathRatio c → simpleRatio c * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    (2 : ℚ) ≤ (1000001 / 1000000) * (1003 / 1000) *
      ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  have memP {p : ℕ} : p ∈ P ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, and_left_comm, and_comm]
  have pData (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 :=
    ⟨Nat.prime_of_mem_primeFactors (memP.mp hp).1, (memP.mp hp).2.1⟩
  have e := kernel_balance (N := S) hn (Nat.dvd_of_factorization_pos (p := 2) (by omega))
    (fun p hp => simple_exponent hn.2.ne' hS hp)
  have S_eq : (n.primeFactors.erase 2).filter (fun p => p ∈ S) = S := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · exact And.right
    · intro hp
      obtain ⟨hpp, hp2, hpd⟩ := (hS p).mp hp
      exact ⟨⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpd,
        hn.2.ne'⟩⟩, hp⟩
  rw [S_eq] at e
  change (2 ^ n.factorization 2 + 1) * (∏ z ∈ S, (1 + z ^ n.factorization z)) *
      (∏ p ∈ P, (p + 1)) = 2 ^ (n.factorization 2 + 1) *
      (∏ z ∈ S, z ^ n.factorization z) * (∏ p ∈ P, p) at e
  have Kpos : 0 < ∏ z ∈ S, z ^ n.factorization z :=
    Finset.prod_pos fun z hz => pow_pos ((hS z).mp hz).1.pos _
  have Kpr (c : ℕ) (hc : c.Prime) (hd : c ∣ ∏ z ∈ S, z ^ n.factorization z) : c ∈ S := by
    obtain ⟨z, hz, hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    have ceq := (Nat.prime_dvd_prime_iff_eq hc ((hS z).mp hz).1).mp (hc.dvd_of_dvd_pow hcz)
    exact ceq ▸ hz
  have bounds (p : ℕ) (hp : p ∈ P) : simpleRatio p ≤ β p ∧ β p ≤ pathRatio p := by
    obtain ⟨hp, hp2, hpS⟩ := memP.mp hp
    exact hB p hp hp2 hpS
  obtain ⟨L, hLP, hL, hbal⟩ := master_gen pData Kpr Kpos e β bounds
    (fun p hp c hc hd _ hne => by
      obtain ⟨hp, hp2, hpS⟩ := memP.mp hp
      obtain ⟨hc, hc2, hcS⟩ := memP.mp hc
      exact hstep p hp hp2 hpS c hc hc2 hcS hd hne)
  let oddPart (p : ℕ) := (p + 1) / 2 ^ (p + 1).factorization 2
  let T := L.filter (fun p => oddPart p ≠ 1)
  let M := L.filter (fun p => ¬ oddPart p ≠ 1)
  have βpos (p : ℕ) (hp : p ∈ L) : 0 < β p :=
    (by unfold simpleRatio; positivity : 0 < simpleRatio p).trans_le (bounds p (hLP hp)).1
  have small : (∏ p ∈ T, β p) ≤ 10000 / 9971 := by
    have ht (p : ℕ) (hp : p ∈ T) := Finset.mem_filter.mp hp
    have hs := small_leaf_sum hrecip h641 (L := T) (fun p hp => by
      obtain ⟨hpL, hodd⟩ := ht p hp
      exact ⟨(pData p (hLP hpL)).1, (pData p (hLP hpL)).2, hodd, hL p hpL⟩)
    calc
      (∏ p ∈ T, β p) ≤ ∏ p ∈ T, pathRatio p :=
        Finset.prod_le_prod (fun p hp => (βpos p (ht p hp).1).le)
          (fun p hp => (bounds p (hLP (ht p hp).1)).2)
      _ = ∏ p ∈ T, (1 / (1 - 2 / ((p : ℚ) + 1))) := by
        apply Finset.prod_congr rfl
        intro p hp
        have h : (2 : ℚ) ≤ p := by exact_mod_cast (pData p (hLP (ht p hp).1)).1.two_le
        have h0 : (p : ℚ) + 1 ≠ 0 := by linarith
        have h1' : (p : ℚ) - 1 ≠ 0 := by linarith
        unfold pathRatio
        field_simp
        rw [show (p : ℚ) + 1 - 2 = (p : ℚ) - 1 by ring, div_self h1']
      _ ≤ 1 / (1 - (29 / 10000 : ℚ)) :=
        reciprocal_product (fun p hp => by
          have h : (2 : ℚ) ≤ p := by exact_mod_cast (pData p (hLP (ht p hp).1)).1.two_le
          have h0 : 0 < (p : ℚ) + 1 := by linarith
          exact ⟨by positivity, (div_le_iff₀ h0).mpr (by linarith)⟩) hs (by norm_num)
      _ = _ := by norm_num
  have large : (∏ p ∈ M, β p) ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β M (fun p hp => (pData p (hLP (Finset.mem_filter.mp hp).1)).1)
      (fun p hp => ?_) (fun p hp => ⟨βpos p (Finset.mem_filter.mp hp).1,
        (bounds p (hLP (Finset.mem_filter.mp hp).1)).2⟩) h1
    have hodd : oddPart p = 1 := not_not.mp (Finset.mem_filter.mp hp).2
    have eq := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    change 2 ^ (p + 1).factorization 2 * oddPart p = p + 1 at eq
    rw [hodd, mul_one] at eq
    exact ⟨_, eq.symm⟩
  have R := repeated_ratio hn.2.ne' hS hmin hrecip
  have R0 : (0 : ℚ) ≤ (↑(∏ p ∈ S, (1 + p ^ n.factorization p)) : ℚ) /
      ↑(∏ p ∈ S, p ^ n.factorization p) := by positivity
  have B : (1 + 1 / (2 : ℚ) ^ n.factorization 2) ≤ 1000001 / 1000000 := by
    have hp : (2 : ℚ) ^ 32 ≤ (2 : ℚ) ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) ha
    have h := one_div_le_one_div_of_le (by positivity) hp
    norm_num at h ⊢
    linarith
  have C : (100000 / 99999 : ℚ) * (10000 / 9971) ≤ 1003 / 1000 := by norm_num
  have hM0 : 0 ≤ ∏ p ∈ M, β p :=
    Finset.prod_nonneg fun p hp => (βpos p (Finset.mem_filter.mp hp).1).le
  have hT0 : 0 ≤ ∏ p ∈ T, β p :=
    Finset.prod_nonneg fun p hp => (βpos p (Finset.mem_filter.mp hp).1).le
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => oddPart p ≠ 1) β] at hbal
  change (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
    ((↑(∏ p ∈ S, (1 + p ^ n.factorization p)) : ℚ) / ↑(∏ p ∈ S, p ^ n.factorization p)) *
    ((∏ p ∈ T, β p) * ∏ p ∈ M, β p) at hbal
  calc
    2 ≤ _ := hbal
    _ ≤ (1000001 / 1000000) * ((100000 / 99999) * (10000 / 9971)) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) := by
      calc
        _ = ((1 + 1 / (2 : ℚ) ^ n.factorization 2) *
          (((↑(∏ p ∈ S, (1 + p ^ n.factorization p)) : ℚ) /
            ↑(∏ p ∈ S, p ^ n.factorization p)) * (∏ p ∈ T, β p))) *
            (∏ p ∈ M, β p) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul B (mul_le_mul R small hT0 (by norm_num))
          (mul_nonneg R0 hT0) (by norm_num)) large hM0 (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left C (by norm_num))
      (hM0.trans large)

private def weight103 (n : ℕ) : ℚ :=
  simpleRatio 103 * (if 823 ∣ n then simpleRatio 823 * pathRatio 6583 else pathRatio 1441)

private def weight13 (n : ℕ) : ℚ :=
  simpleRatio 13 * (if 103 ∣ n then weight103 n else pathRatio 1117)

private def heightWeight (n p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then simpleRatio 5
  else if p = 7 then simpleRatio 7 * (if 13 ∣ n then weight13 n else pathRatio 97)
  else if p = 13 then weight13 n
  else if p = 31 then if 13 ∣ n then 1 else simpleRatio 31 * (simpleRatio 61 * pathRatio 487)
  else if p = 61 then simpleRatio 61 * pathRatio 487
  else if p = 103 then weight103 n
  else if p = 127 then if 13 ∣ n ∧ 103 ∣ n then 1 else simpleRatio 127 * pathRatio 1777
  else if p = 823 then simpleRatio 823 * pathRatio 6583
  else pathRatio p

private theorem height_weight_bounds {n p : ℕ} (hp : p.Prime) (hd : p ∣ n)
    (no31 : 13 ∣ n → ¬ 31 ∣ n) (no127 : 13 ∣ n → 103 ∣ n → ¬ 127 ∣ n) :
    simpleRatio p ≤ heightWeight n p ∧ heightWeight n p ≤ pathRatio p := by
  have ordinary : simpleRatio p ≤ pathRatio p := by
    have h : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    unfold simpleRatio pathRatio
    have e : 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ) := by
      field_simp [show (p : ℚ) ≠ 0 by linarith]
    rw [e]
    exact div_le_div_of_nonneg_left (by linarith : 0 ≤ (p : ℚ) + 1)
      (by linarith : 0 < (p : ℚ) - 1) (by linarith)
  unfold heightWeight weight13 weight103
  split_ifs <;> try subst p
  all_goals first
    | exact ⟨ordinary, le_rfl⟩
    | exact False.elim (no31 (by assumption) hd)
    | exact False.elim (no127 (by tauto) (by tauto) hd)
    | norm_num [simpleRatio, pathRatio]

private theorem parent_index {p c : ℕ} (hp2 : p % 2 = 1) (hp3 : p % 3 = 1)
    (hc : c % 6 = 1) (hd : c ∣ p + 1) : ∃ k : ℕ, p + 1 = c * (6 * k + 2) := by
  obtain ⟨j, hj⟩ := hd
  have h : (p + 1) % 6 = 2 := by omega
  rw [hj, Nat.mul_mod, hc, one_mul, Nat.mod_mod] at h
  have eq : j = 6 * (j / 6) + 2 := by omega
  exact ⟨j / 6, hj.trans (congrArg (c * ·) eq)⟩

private theorem parent_of_thirteen {p k : ℕ}
    (hk : p + 1 = 13 * (6 * k + 2)) (hp : p.Prime) (h103 : p ≠ 103)
    (h5 : ¬ 5 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1)
    (h17 : ¬ 17 ∣ p + 1) (h169 : ¬ 169 ∣ p + 1) :
    1117 ≤ p := by
  by_contra! h
  have kle : k ≤ 13 := by omega
  have eq : p = 13 * (6 * k + 2) - 1 := by omega
  interval_cases k <;> norm_num at eq <;> subst p <;> norm_num at *

set_option maxHeartbeats 1200000 in
private theorem height_weight_step {n p c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p = 3 ∨ p = 5 ∨ p % 3 = 1)
    (hpn : p ∣ n) (hcn : c ∣ n) (hd : c ∣ p + 1)
    (h5 : ¬ 5 ∣ p + 1) (h7 : 13 ∣ n → p ≠ 13 → ¬ 7 ∣ p + 1)
    (h11 : ¬ 11 ∣ p + 1) (h17 : ¬ 17 ∣ p + 1) (h169 : ¬ 169 ∣ p + 1)
    (no31 : 13 ∣ n → ¬ 31 ∣ n) (no127 : 13 ∣ n → 103 ∣ n → ¬ 127 ∣ n)
    (hne : heightWeight n c ≠ pathRatio c) :
    simpleRatio c * heightWeight n p ≤ heightWeight n c := by
  have bound := (height_weight_bounds hp hpn no31 no127).2
  have reduce {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ p)
      (h : simpleRatio c * pathRatio m ≤ heightWeight n c) :
      simpleRatio c * heightWeight n p ≤ heightWeight n c :=
    (mul_le_mul_of_nonneg_left (bound.trans (B_anti hm hm'))
      (by unfold simpleRatio; positivity)).trans h
  have idx (hc : 7 ≤ c) (hmod : c % 6 = 1) :
      ∃ k : ℕ, p + 1 = c * (6 * k + 2) := by
    have hcp : c ≤ p + 1 := Nat.le_of_dvd (by omega) hd
    have h3 : p % 3 = 1 := by omega
    exact parent_index (hp.eq_two_or_odd.resolve_left hp2) h3 hmod hd
  by_cases c3 : c = 3
  · subst c
    have p5 : p = 5 := by
      have h := Nat.mod_eq_zero_of_dvd hd
      clear * - hp3 h
      omega
    subst p
    norm_num [heightWeight, simpleRatio]
  by_cases c5 : c = 5
  · subst c
    exact (h5 hd).elim
  by_cases c7 : c = 7
  · subst c
    obtain ⟨k, hk⟩ := idx (by decide) (by decide)
    by_cases p13 : p = 13
    · subst p
      simp [heightWeight, hpn]
    · have h97 : 97 ≤ p := by
        have h55 : p ≠ 55 := fun eq => (by norm_num : ¬ Nat.Prime 55) (eq ▸ hp)
        clear * - hk p13 h55
        omega
      apply reduce (by decide : 2 ≤ 97) h97
      simp [heightWeight, weight13, weight103]
      split_ifs <;> norm_num [simpleRatio, pathRatio]
  by_cases c13 : c = 13
  · subst c
    obtain ⟨k, hk⟩ := idx (by decide) (by decide)
    by_cases p103 : p = 103
    · subst p
      simp [heightWeight, weight13, hpn]
    · have h1117 := parent_of_thirteen hk hp p103 h5
        (h7 hcn (by omega)) h11 h17 h169
      apply reduce (by decide : 2 ≤ 1117) h1117
      simp [heightWeight, weight13, weight103]
      split_ifs <;> norm_num [simpleRatio, pathRatio]
  by_cases c31 : c = 31
  · subst c
    obtain ⟨k, hk⟩ := idx (by decide) (by decide)
    have no13 : ¬ 13 ∣ n := fun h => no31 h hcn
    by_cases p61 : p = 61
    · subst p
      simp [heightWeight, no13]
    · have h433 : 433 ≤ p := by
        have h247 : p ≠ 247 := fun eq => (by norm_num : ¬ Nat.Prime 247) (eq ▸ hp)
        clear * - hk p61 h247
        omega
      apply reduce (by decide : 2 ≤ 433) h433
      norm_num [heightWeight, no13, simpleRatio, pathRatio]
  by_cases c61 : c = 61
  · subst c
    obtain ⟨k, hk⟩ := idx (by decide) (by decide)
    have h487 : 487 ≤ p := by
      have h121 : p ≠ 121 := fun eq => (by norm_num : ¬ Nat.Prime 121) (eq ▸ hp)
      clear * - hk h121
      omega
    apply reduce (by decide : 2 ≤ 487) h487
    simp [heightWeight]
  by_cases c103 : c = 103
  · subst c
    obtain ⟨k, hk⟩ := idx (by decide) (by decide)
    by_cases p823 : p = 823
    · subst p
      simp [heightWeight, weight103, hpn]
    · have h1441 : 1441 ≤ p := by
        have h205 : p ≠ 205 := fun eq => (by norm_num : ¬ Nat.Prime 205) (eq ▸ hp)
        clear * - hk p823 h205
        omega
      apply reduce (by decide : 2 ≤ 1441) h1441
      simp [heightWeight, weight103]
      split_ifs <;> norm_num [simpleRatio, pathRatio]
  by_cases c127 : c = 127
  · subst c
    obtain ⟨k, hk⟩ := idx (by decide) (by decide)
    have h1777 : 1777 ≤ p := by
      have h253 : p ≠ 253 := fun eq => (by norm_num : ¬ Nat.Prime 253) (eq ▸ hp)
      have h1015 : p ≠ 1015 := fun eq => (by norm_num : ¬ Nat.Prime 1015) (eq ▸ hp)
      clear * - hk h253 h1015
      omega
    have notBoth : ¬ (13 ∣ n ∧ 103 ∣ n) := fun h => no127 h.1 h.2 hcn
    apply reduce (by decide : 2 ≤ 1777) h1777
    simp [heightWeight, notBoth]
  by_cases c823 : c = 823
  · subst c
    obtain ⟨k, hk⟩ := idx (by decide) (by decide)
    have h6583 : 6583 ≤ p := by
      have h1645 : p ≠ 1645 := fun eq => (by norm_num : ¬ Nat.Prime 1645) (eq ▸ hp)
      clear * - hk h1645
      omega
    apply reduce (by decide : 2 ≤ 6583) h6583
    simp [heightWeight]
  · exact (hne (by simp [heightWeight, c3, c5, c7, c13, c31, c61, c103, c127, c823])).elim

set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H2_R1_H3_R3.H2 := by
  refine ⟨0, ?_⟩
  intro n hn S hS hc hbig hw witness factor3 even2 data supplier euler mod72 a64 div670
    heightOne div5 extra
  exfalso
  obtain ⟨q, _, _, _, hqone, unique, _, _, _, _, h641, _⟩ := data
  have eq5 : 5 = q :=
    small_factor_eq hn hS hc hbig hw unique (by norm_num) (by decide) (by decide)
      (by decide) div5
  subst q
  have h641S : 641 ∈ S := h641.resolve_left (by decide)
  have hn0 := hn.2.ne'
  have p670 : Nat.Prime 6700417 := by norm_num
  have m670 : 6700417 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨p670, div670, hn0⟩
  have h670S : 6700417 ∈ S :=
    (hS _).mpr ⟨p670, by decide,
      (p670.pow_dvd_iff_le_factorization hn0).mpr (by clear * - heightOne; omega)⟩
  have cap := sparse_sum hbig hw
  obtain ⟨r, hrp, hrdiv, hr3⟩ := exists_prime_mod3 4489558797389 (by decide)
  have hrBig : 1024 < r := by
    by_contra! h
    have := Nat.eq_one_of_dvd_coprimes
      (by decide +kernel : (4489558797389 : ℕ).Coprime (Nat.factorial 1024))
      hrdiv (Nat.dvd_factorial hrp.pos h)
    exact hrp.ne_one this
  have hrn := hrdiv.trans extra
  have hrm : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn0⟩
  have hrPos := hrp.factorization_pos_of_dvd hn0 hrn
  have hr5 : r ≠ 5 := (show 5 < r from (by decide : 5 ≤ 1024).trans_lt hrBig).ne'
  have hrEven : n.factorization r % 2 ≠ 1 :=
    fun h => hr5 (unique r hrm hr3 h)
  have hrS : r ∈ S :=
    (hS r).mpr ⟨hrp, by clear * - hrBig; omega,
      (hrp.pow_dvd_iff_le_factorization hn0).mpr (by clear * - hrPos hrEven; omega)⟩
  have hr670 : r ≠ 6700417 := fun e => (by decide : 6700417 % 3 ≠ 2) (e ▸ hr3)
  have hrecip := sparse_reciprocal h641S h670S hrS hrBig hr670 cap
  have hmin (p : ℕ) (hp : p ∈ S) : 275 ≤ p :=
    sparse_floor hc cap hp ((hS p).mp hp).1.pos
  have notS {p : ℕ} (h : p < 275) : p ∉ S := fun hp => (not_le_of_gt h) (hmin p hp)
  have mem {p : ℕ} (pp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp, hd, hn0⟩
  have sm {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (hlt : p < 275) (hd : p ∣ n) :
      p ∈ n.primeFactors ∧ n.factorization p = 1 :=
    ⟨mem pp hd, simple_exponent hn0 hS (mem pp hd) p2 (notS hlt)⟩
  have m3 : 3 ∈ n.primeFactors :=
    mem (by decide) (Nat.dvd_of_factorization_pos (by rw [factor3]; decide))
  have m5 : 5 ∈ n.primeFactors := mem (by decide) div5
  have shift_dvd (p c : ℕ) (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (pS : p ∉ S)
      (hd : c ∣ p + 1) : c ∣ 2 * n :=
    dvd_two_mul_of_src hn hp (by simpa [simple_exponent hn0 hS hp p2 pS, Nat.add_comm] using hd)
  have div7_of_div13 (d13 : 13 ∣ n) : 7 ∣ n :=
    dvd_of_dvd_two_mul (by decide)
      (shift_dvd 13 7 (mem (by decide) d13) (by decide) (notS (by decide)) (by decide))
  have no31 (d13 : 13 ∣ n) (d31 : 31 ∣ n) : False := by
    have h := simple_product_le hn (T := {3, 5, 7, 13, 31}) (fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨m3, factor3⟩
      · exact ⟨m5, hqone⟩
      · exact sm (by decide) (by decide) (by decide) (div7_of_div13 d13)
      · exact sm (by decide) (by decide) (by decide) d13
      · exact sm (by decide) (by decide) (by decide) d31)
    norm_num [Finset.prod_insert, simpleRatio] at h
  have no127 (d13 : 13 ∣ n) (d103 : 103 ∣ n) (d127 : 127 ∣ n) : False := by
    have h := simple_product_le hn (T := {3, 5, 7, 13, 103, 127}) (fun p hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨m3, factor3⟩
      · exact ⟨m5, hqone⟩
      · exact sm (by decide) (by decide) (by decide) (div7_of_div13 d13)
      · exact sm (by decide) (by decide) (by decide) d13
      · exact sm (by decide) (by decide) (by decide) d103
      · exact sm (by decide) (by decide) (by decide) d127)
    norm_num [Finset.prod_insert, simpleRatio] at h
  have fiveSource : 5 ∣ 1 + 6700417 ^ n.factorization 6700417 :=
    (by decide : 5 ∣ 1 + 6700417 ^ 2).trans
      (one_add_pow_dvd_of_odd_mul (z := 6700417) (e0 := 2) heightOne)
  have ha : 32 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    clear * - a64
    omega
  have rootWeights : 1 ≤ heightWeight n 3 ∧ 1 ≤ heightWeight n 7 ∧
      1 ≤ heightWeight n 31 ∧ 1 ≤ heightWeight n 127 := by
    by_cases h13 : 13 ∣ n <;> by_cases h103 : 103 ∣ n <;> by_cases h823 : 823 ∣ n <;>
      norm_num [heightWeight, weight13, weight103, simpleRatio, pathRatio, h13, h103, h823]
  have pressure := height_pressure hn hS hmin hrecip h641S ha (heightWeight n)
    (fun p hp _ _ => height_weight_bounds (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) no31 no127) (by
      intro p hp p2 pS c hcp _ _ hd hne
      have pp := Nat.prime_of_mem_primeFactors hp
      have pe := simple_exponent hn0 hS hp p2 pS
      have pmod : p = 3 ∨ p = 5 ∨ p % 3 = 1 := by
        by_cases h0 : p % 3 = 0
        · exact Or.inl (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm)
        by_cases h2 : p % 3 = 2
        · exact Or.inr (Or.inl (unique p hp h2 (by simp [pe])))
        exact Or.inr (Or.inr (by clear * - h0 h2; omega))
      have lift_p (d : ℕ) (h : d ∣ p + 1) : d ∣ 1 + p ^ n.factorization p := by
        simpa [pe, Nat.add_comm] using h
      have h5 (h : 5 ∣ p + 1) : False := by
        have ne : 6700417 ≠ p := fun e => pS (e ▸ h670S)
        have two := le_fact_of_sq hn0 (by decide : Nat.Prime 5) (by decide)
          (two_src hn m670 hp ne fiveSource (lift_p 5 h))
        clear * - two hqone
        omega
      have h7 (d13 : 13 ∣ n) (ne : p ≠ 13) (h : 7 ∣ p + 1) : False := by
        obtain ⟨m13, e13⟩ := sm (by decide : Nat.Prime 13) (by decide) (by decide) d13
        have s13 : 7 ∣ 1 + 13 ^ n.factorization 13 := by rw [e13]; decide
        have two := le_fact_of_sq hn0 (by decide : Nat.Prime 7) (by decide)
          (two_src hn hp m13 ne (lift_p 7 h) s13)
        have e7 := (sm (by decide : Nat.Prime 7) (by decide) (by decide) (div7_of_div13 d13)).2
        clear * - two e7
        omega
      have h11 (h : 11 ∣ p + 1) : False := by
        have d := dvd_of_dvd_two_mul (by decide : Nat.Coprime 11 2) (shift_dvd p 11 hp p2 pS h)
        have eq := small_factor_eq hn hS hc hbig hw unique (by decide : Nat.Prime 11)
          (by decide) (by decide) (by decide) d
        exact (by decide : (11 : ℕ) ≠ 5) eq
      have h17 (h : 17 ∣ p + 1) : False := by
        have d := dvd_of_dvd_two_mul (by decide : Nat.Coprime 17 2) (shift_dvd p 17 hp p2 pS h)
        have eq := small_factor_eq hn hS hc hbig hw unique (by decide : Nat.Prime 17)
          (by decide) (by decide) (by decide) d
        exact (by decide : (17 : ℕ) ≠ 5) eq
      have h169 (h : 169 ∣ p + 1) : False := by
        have d := dvd_of_dvd_two_mul (by decide : Nat.Coprime 169 2)
          (shift_dvd p 169 hp p2 pS h)
        exact notS (by decide : 13 < 275) ((hS 13).mpr ⟨by decide, by decide, d⟩)
      exact height_weight_step pp p2 pmod (Nat.dvd_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hcp) hd h5 h7 h11 h17 h169 no31 no127 hne) rootWeights
  by_cases h13 : 13 ∣ n <;> by_cases h103 : 103 ∣ n <;> by_cases h823 : 823 ∣ n <;>
    norm_num [heightWeight, weight13, weight103, simpleRatio, pathRatio, h13, h103, h823] at pressure
