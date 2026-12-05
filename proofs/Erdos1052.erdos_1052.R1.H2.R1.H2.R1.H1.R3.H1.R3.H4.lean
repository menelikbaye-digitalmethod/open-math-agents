import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3
-- Credit: @i-kacba for the complete ancestor proof reproduced below.
-- Adaptation: @bgross0. The child adds three hypotheses; the ancestor bound applies directly.
-- H1 := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →     3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →     (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →     S.card ≤ K

/-! Rational weight and mixed-leaf bounds for the sparse `19`-core cardinality step. -/

open scoped BigOperators
namespace SparseCard

theorem one_add_sum_le {S : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ z ∈ S, 0 ≤ f z) :
    1 + ∑ z ∈ S, f z ≤ ∏ z ∈ S, (1 + f z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    have h := ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))
    have hz' := hf z (Finset.mem_insert_self z S)
    have hs : 0 ≤ ∑ p ∈ S, f p :=
      Finset.sum_nonneg (fun p hp => hf p (Finset.mem_insert_of_mem hp))
    rw [Finset.sum_insert hz, Finset.prod_insert hz]
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + f z by linarith),
      mul_nonneg hz' hs]

theorem reciprocal_sum {S : Finset ℕ}
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ((S.card : ℚ)+3) * (∑ z ∈ S, 1 / (z : ℚ)) ≤ 4/2097 := by
  let k : ℚ := S.card
  have h := one_add_sum_le (S := S) (f := fun z => (k+3) * (1/(z:ℚ))) (by
    intro z hz; dsimp [k]; positivity)
  have hprod : ∏ z ∈ S, (1+(k+3)*(1/(z:ℚ))) ≤ 2101/2097 := by
    refine le_trans (Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)) hp
    · dsimp [k]; positivity
    · obtain ⟨h128,hk⟩ := hadm z hz
      have h1 : k+3 ≤ (z:ℚ) := by dsimp [k]; exact_mod_cast hk
      have h2 : (0:ℚ) < z := by exact_mod_cast (show 0 < z by omega)
      have hd : 0 < (z:ℚ)-2-k := by linarith
      change 1+(k+3)*(1/(z:ℚ)) ≤ ((z:ℚ)+1)/((z:ℚ)-2-k)
      field_simp
      nlinarith [sq_nonneg k, show 0 ≤ k by dsimp [k]; positivity]
  rw [← Finset.mul_sum] at h
  dsimp [k] at h hprod
  linarith

theorem prod_one_sub_ge {S : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ z ∈ S, 0 ≤ f z ∧ f z ≤ 1) :
    1 - ∑ z ∈ S, f z ≤ ∏ z ∈ S, (1 - f z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert z S hz ih =>
    have hfS := fun p (hp : p ∈ S) => hf p (Finset.mem_insert_of_mem hp)
    obtain ⟨hz0, hz1⟩ := hf z (Finset.mem_insert_self z S)
    have hsum : 0 ≤ ∑ p ∈ S, f p := Finset.sum_nonneg (fun p hp => (hfS p hp).1)
    have h := mul_le_mul_of_nonneg_left (ih hfS) (sub_nonneg.mpr hz1)
    rw [Finset.sum_insert hz, Finset.prod_insert hz]
    nlinarith [mul_nonneg hz0 hsum]

theorem prod_one_add_le {S : Finset ℕ} {f : ℕ → ℚ}
    (hf : ∀ z ∈ S, 0 ≤ f z) (hsum : ∑ z ∈ S, f z < 1) :
    (∏ z ∈ S, (1 + f z)) ≤ 1 / (1 - ∑ z ∈ S, f z) := by
  have hsmall (z) (hz : z ∈ S) : f z ≤ 1 :=
    (Finset.single_le_sum (f := f) hf hz).trans hsum.le
  have h := prod_one_sub_ge (S := S) (f := f) (fun z hz => ⟨hf z hz, hsmall z hz⟩)
  have hprod : (∏ z ∈ S, (1 + f z)) * (∏ z ∈ S, (1 - f z)) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_one (fun z hz => mul_nonneg (by linarith [hf z hz])
      (sub_nonneg.mpr (hsmall z hz))) (fun z _ => by nlinarith [sq_nonneg (f z)])
  exact (le_div_iff₀ (by linarith)).mpr
    ((mul_le_mul_of_nonneg_left h (Finset.prod_nonneg (fun z hz => by linarith [hf z hz]))).trans hprod)

/-- The exact unitary weight is in the search window once both corrections are small. -/
theorem weight_window {S : Finset ℕ} {f : ℕ → ℚ} {k d P : ℚ}
    (hk : (2:ℚ)^44 < k) (hd : 0 < d) (hdk : d ≤ 1/k)
    (hf : ∀ z ∈ S, 0 ≤ f z) (hs : ∑ z ∈ S, f z ≤ 1/k)
    (hP : (1+d) * (∏ z ∈ S, (1+f z)) * P = 2) :
    2-1/(2:ℚ)^40 < P ∧ P < 2 := by
  have hk1 : 1 < k := by norm_num at hk; linarith
  have hki : 1/k < 1 := (div_lt_one (by linarith)).mpr hk1
  have hpos : 0 < ∏ z ∈ S, (1 + f z) := Finset.prod_pos (fun z hz => by linarith [hf z hz])
  have hge : 1 ≤ ∏ z ∈ S, (1 + f z) := Finset.one_le_prod (fun z hz => by linarith [hf z hz])
  have hPpos : 0 < P := pos_of_mul_pos_right (by rw [hP]; norm_num) (by positivity)
  have hprod := prod_one_add_le hf (hs.trans_lt hki)
  have hprod' : (∏ z ∈ S, (1 + f z)) ≤ 1 / (1 - 1/k) :=
    hprod.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hmul := mul_le_mul (show 1+d ≤ 1 + 1/k by linarith) hprod' hpos.le (by positivity)
  have hbound := mul_le_mul_of_nonneg_right hmul hPpos.le
  rw [hP] at hbound
  constructor
  · have hR : 2 ≤ ((k+1)/(k-1))*P := by
      have he : (1+1/k) * (1/(1-1/k)) = (k+1)/(k-1) := by
        field_simp [show k ≠ 0 by linarith, show k-1 ≠ 0 by linarith]
      rwa [he] at hbound
    have hR' : 2*(k-1) ≤ (k+1)*P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hR
      exact hR
    by_contra! hc
    have := mul_le_mul_of_nonneg_left hc (show 0 ≤ k+1 by linarith)
    norm_num at hk this ⊢
    linarith
  · have h1 : 1 < (1+d) * (∏ z ∈ S, (1 + f z)) :=
      lt_of_lt_of_le (by linarith : 1 < (1+d)*1) (mul_le_mul_of_nonneg_left hge (by linarith))
    nlinarith [mul_lt_mul_of_pos_right h1 hPpos]

/-- For a finite set of S-smooth integers greater than one, take out its least
prime factor. The resulting pairs lie in S times the same bounded smooth set. -/
theorem smooth_reciprocals {S U : Finset ℕ}
    (hU : ∀ v ∈ U, 1 < v ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ S)
    (hσ : ∑ z ∈ S, 1/(z:ℚ) < 1) :
    ∑ v ∈ U, 1/(v:ℚ) ≤ (∑ z ∈ S, 1/(z:ℚ)) / (1 - ∑ z ∈ S, 1/(z:ℚ)) := by
  classical
  let B := (U.sup id) + 1
  let V := (Finset.Icc 1 B).filter (fun v => ∀ r : ℕ, r.Prime → r ∣ v → r ∈ S)
  have hV : ∀ v, v ∈ V ↔ (1 ≤ v ∧ v ≤ B) ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ S := by
    intro v; simp [V]
  have h1 : 1 ∈ V := (hV 1).mpr ⟨⟨by omega, by dsimp [B]; omega⟩,
    fun r hr h => False.elim (hr.not_dvd_one h)⟩
  let split := fun (v : ℕ) => (v.minFac, v / v.minFac)
  have hmul (v : ℕ) : (split v).1 * (split v).2 = v :=
    Nat.mul_div_cancel' (Nat.minFac_dvd v)
  have himg : (V.erase 1).image split ⊆ S ×ˢ V := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hv
    obtain ⟨⟨hv1,hb⟩,hsm⟩ := (hV v).mp hmem
    refine Finset.mem_product.mpr ⟨hsm _ (Nat.minFac_prime hne) (Nat.minFac_dvd v), (hV _).mpr ?_⟩
    refine ⟨⟨?_, (Nat.div_le_self _ _).trans hb⟩, fun r hr hd => hsm r hr ?_⟩
    · change 1 ≤ v / v.minFac
      exact Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos v)
    · exact hd.trans ⟨(split v).1, (hmul v).symm.trans (Nat.mul_comm _ _)⟩
  let w := fun (t : ℕ × ℕ) => 1/(t.1:ℚ) * (1/(t.2:ℚ))
  have hrw (v : ℕ) : w (split v) = 1/(v:ℚ) := by
    dsimp [w]; rw [one_div_mul_one_div, ← Nat.cast_mul, hmul]
  have hmass : (∑ v ∈ V.erase 1, 1/(v:ℚ)) ≤ (∑ z ∈ S, 1/(z:ℚ)) * (∑ v ∈ V, 1/(v:ℚ)) := by
    calc
      _ = ∑ t ∈ (V.erase 1).image split, w t := by
        rw [Finset.sum_image (fun a _ b _ hab => by simpa only [hmul] using congrArg (fun t : ℕ × ℕ => t.1 * t.2) hab)]
        simp only [hrw]
      _ ≤ ∑ t ∈ S ×ˢ V, w t := Finset.sum_le_sum_of_subset_of_nonneg himg (fun t _ _ => by dsimp [w]; positivity)
      _ = _ := by simp only [Finset.sum_product, w, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
  have hUsub : U ⊆ V.erase 1 := by
    intro v hv
    have hb : v ≤ U.sup id := Finset.le_sup (f := id) hv
    have hs := hU v hv
    exact Finset.mem_erase.mpr ⟨by omega, (hV v).mpr ⟨⟨by omega, by dsimp [B]; omega⟩, hs.2⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hUsub (fun v _ _ => by positivity)).trans ?_
  have he := Finset.sum_erase_add V (fun v => 1/(v:ℚ)) h1
  simp only [Nat.cast_one, div_one] at he
  apply (le_div_iff₀ (by linarith)).mpr
  rw [← he] at hmass
  linarith only [hmass]

/-- Total weight of all mixed leaves. The grouping by odd part and the per-fiber
estimate are from `nleaf_bound` in the merged Graham reduction by Adam Carter. -/
theorem mixed_leaf_weight {N L : Finset ℕ} {k : ℚ}
    (hk : (2:ℚ)^44 < k) (hσ : ∑ z ∈ N, 1/(z:ℚ) ≤ 1/k)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - 2 / (k-1)) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have h3 : ∀ u ∈ L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2), 3 ≤ u ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    refine ⟨by omega, h0, hne1, fun r hr hrd => ?_⟩
    exact hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
  refine (Finset.prod_le_prod (g := fun u : ℕ => (u : ℚ) / ((u : ℚ) - 2))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.fiber_bound (h3 u hu').1 _ (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨_, hk, by rw [← hqu]; exact he⟩)
  · let U := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    have hk3 : 3 < k := by norm_num at hk; linarith
    have hk0 : 0 < k := by linarith
    have hki : 1/k < 1 := (div_lt_one hk0).mpr (by linarith)
    let σ := ∑ z ∈ N, 1/(z:ℚ)
    have hss : σ < 1 := hσ.trans_lt hki
    have hs := smooth_reciprocals (S := N) (U := U) (fun v hv => ⟨by have := (h3 v hv).1; omega, (h3 v hv).2.2.2⟩) hss
    have hfrac : σ / (1 - σ) ≤ 1/(k-1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have hsk := (le_div_iff₀ hk0).mp hσ
      dsimp [σ]; linarith
    have htotal : (∑ v ∈ U, 2/(v:ℚ)) ≤ 2/(k-1) := by
      simp_rw [show ∀ x : ℚ, 2 / x = 2 * (1/x) by intro x; ring, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.trans hfrac) (by norm_num)
    have hden : 0 < 1-2/(k-1) := by
      have := (div_lt_one (show 0 < k-1 by linarith)).mpr (show 2 < k-1 by linarith); linarith
    have hlow := prod_one_sub_ge (S := U) (f := fun v => 2/(v:ℚ)) (by
      intro v hv; have hv3 : (3:ℚ) ≤ v := by exact_mod_cast (h3 v hv).1
      exact ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩)
    have hrewrite : (∏ v ∈ U, ((v:ℚ)/((v:ℚ)-2))) = 1/(∏ v ∈ U, (1-2/(v:ℚ))) := by
      rw [one_div, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro v hv
      have hv3 : (3:ℚ) ≤ v := by exact_mod_cast (h3 v hv).1
      rw [← one_div]; field_simp [show (v:ℚ) ≠ 0 by linarith, show (v:ℚ)-2 ≠ 0 by linarith]
    rw [hrewrite]
    exact one_div_le_one_div_of_le hden (by linarith)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

theorem abundancy_identity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + 1/(p:ℚ)^n.factorization p)) = 2 := by
  have hn : (n:ℚ) ≠ 0 := by exact_mod_cast h.2.ne'
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p:ℚ)^n.factorization p)) = 2*n := by
    exact_mod_cast prod_eq_two_mul h
  have hden : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self h.2.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p) / (p:ℚ)^n.factorization p := by
      refine Finset.prod_congr rfl ?_
      intro p hp
      have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp
      ring
    _ = 2 := by rw [Finset.prod_div_distrib, hnum, hden]; field_simp

theorem small_reciprocal_sum {S : Finset ℕ}
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hk : 2 ^ 44 < S.card) : ∑ z ∈ S, 1/(z:ℚ) ≤ 1/(S.card:ℚ) := by
  have h := reciprocal_sum hSz hprod
  have hσ : 0 ≤ ∑ z ∈ S, 1/(z:ℚ) := Finset.sum_nonneg (fun z _ => by positivity)
  apply (le_div_iff₀ (by exact_mod_cast (show 0 < S.card by omega))).mpr
  linarith

theorem simple_weight_window {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hSz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hk : 2^44 < S.card) :
    let P := (n.primeFactors.erase 2) \ S
    2 - 1/(2:ℚ)^40 < ∏ p ∈ P, (1+1/(p:ℚ)) ∧ (∏ p ∈ P, (1+1/(p:ℚ))) < 2 := by
  classical
  let P := (n.primeFactors.erase 2) \ S
  let f := fun p : ℕ => 1/(p:ℚ)^n.factorization p
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpr,h2,hd⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hpr,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hd,h.2.ne'⟩⟩
  have hbudget := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h
  rw [Finset.filter_ne'] at hbudget
  have hfac := Nat.factorization_def n Nat.prime_two
  have hk2 : S.card ≤ 2^n.factorization 2 := by
    have := Finset.card_le_card hsub
    have := (n.factorization 2).lt_two_pow_self
    omega
  have hkq : 0 < (S.card:ℚ) := by exact_mod_cast (show 0 < S.card by omega)
  have h2pf : 2 ∈ n.primeFactors := by
    have := Finset.card_le_card hsub
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), h.2.ne'⟩
  have hfs : ∀ p ∈ P, n.factorization p = 1 := by
    intro p hp
    obtain ⟨hm,hnS⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2,hpf⟩ := Finset.mem_erase.mp hm
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpos := hpr.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hpf)
    by_contra he
    exact hnS ((hS p).mpr ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩)
  have hwt : (∏ p ∈ P, (1+f p)) = ∏ p ∈ P, (1+1/(p:ℚ)) :=
    Finset.prod_congr rfl (fun p hp => by simp [f,hfs p hp])
  have hid := abundancy_identity h
  change (∏ p ∈ n.primeFactors, (1+f p)) = 2 at hid
  rw [← Finset.mul_prod_erase _ _ h2pf, ← Finset.prod_sdiff hsub] at hid
  change (1+f 2) * ((∏ p ∈ P, (1+f p)) * ∏ z ∈ S, (1+f z)) = 2 at hid
  rw [hwt, mul_comm (∏ p ∈ P, _), ← mul_assoc] at hid
  apply weight_window (S := S) (k := S.card) (d := f 2) (f := f) (by exact_mod_cast hk) _ _ _ _ hid
  · dsimp [f]; positivity
  · apply one_div_le_one_div_of_le hkq
    exact_mod_cast hk2
  · intro z hz; dsimp [f]; positivity
  · refine (Finset.sum_le_sum (g := fun z : ℕ => 1/(z:ℚ)) (fun z hz => ?_)).trans (small_reciprocal_sum hSz hprod hk)
    obtain ⟨hzp, _, hd⟩ := (hS z).mp hz
    have hpow := (hzp.pow_dvd_iff_le_factorization h.2.ne').mp hd
    have hzq : (1:ℚ) ≤ z := by exact_mod_cast hzp.one_lt.le
    apply one_div_le_one_div_of_le (by linarith)
    simpa only [pow_one] using pow_le_pow_right₀ hzq (show 1 ≤ n.factorization z by omega)

end SparseCard

/- Weight bounds for the unseen primes in a partially determined simple support. -/

namespace SparseCard

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open scoped BigOperators

def chainWeight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

theorem mersenne_tail {L : Finset ℕ}
    (hL : ∀ p ∈ L, 2^40 < p ∧ ∃ b : ℕ, p+1 = 2^b) :
    ∏ p ∈ L, chainWeight p ≤ (2:ℚ)^41 / (2^41-4) := by
  have h := tail_bound L.card L (2^41-1) rfl (by decide) (fun p hp => by
    obtain ⟨hh,b,hb⟩ := hL p hp
    have hb' : 41 ≤ b := by
      by_contra! hsmall
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ 40 by omega)
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb'
    omega) (fun p hp q hq hlt => by
    obtain ⟨_,i,hi⟩ := hL p hp
    obtain ⟨_,j,hj⟩ := hL q hq
    have hij : i < j := by
      by_contra! hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
      omega
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
    rw [pow_succ] at hh
    omega)
  simpa only [chainWeight, show (((2^41-1 : ℕ):ℚ)+1) / (((2^41-1 : ℕ):ℚ)-3) = (2:ℚ)^41/(2^41-4) by norm_num] using h

theorem leaf_tail {L S : Finset ℕ}
    (hk : 2^44 < S.card) (hσ : ∑ z ∈ S, 1/(z:ℚ) ≤ 1/(S.card:ℚ))
    (hL : ∀ p ∈ L, 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S)
    (hsmall : ∀ p ∈ L, (∃ j : ℕ, p+1=2^j) → 2^40 < p) :
    ∏ p ∈ L, chainWeight p ≤ 1/(1-(4/((2:ℚ)^41-2) + 2*10^12/(10^12-1)^2)) := by
  let mixed := fun p : ℕ => (p+1)/2^(p+1).factorization 2 ≠ 1
  have hmix := mixed_leaf_weight (N := S) (L := L.filter mixed) (by exact_mod_cast hk) hσ (fun p hp => by
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hp
    exact ⟨(hL p hp).1,hm,(hL p hp).2⟩)
  have hm := mersenne_tail (L := L.filter (fun p => ¬ mixed p)) (fun p hp => by
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hp
    have hodd : (p+1)/2^(p+1).factorization 2 = 1 := not_not.mp hm
    have he := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
    rw [hodd, mul_one] at he
    exact ⟨hsmall p hp ⟨_,he.symm⟩,_,he.symm⟩)
  have hsmallmix : 2/((S.card:ℚ)-1) ≤ 2/(2^44:ℚ) := by
    have hh : (2:ℚ)^44+1 ≤ S.card := by exact_mod_cast hk
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  have hbudget := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1-2/(2^44:ℚ))
    (by linarith : 1-2/(2^44:ℚ) ≤ 1-2/((S.card:ℚ)-1))
  have hmpos : 0 ≤ ∏ p ∈ L.filter (fun p => ¬mixed p), chainWeight p := by
    apply Finset.prod_nonneg
    intro p hp
    have := (hL p (Finset.mem_filter.mp hp).1).1
    have hp1 : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    exact div_nonneg (by positivity) (by linarith)
  rw [← Finset.prod_filter_mul_prod_filter_not L mixed]
  refine (mul_le_mul (hmix.trans hbudget) hm hmpos (by norm_num)).trans ?_
  norm_num

/-- A partial search configuration consists of known primes K, possible attachment points T,
and a lower bound Y on each unknown parent at an attachment point. -/
theorem partial_weight_of_leaf_bound {P S K T : Finset ℕ} {Y : ℕ → ℕ} {C : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : K ⊆ P) (hY : ∀ t ∈ T, 2 ≤ Y t)
    (hchild : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → r ∈ P)
    (huniq : ∀ t ∈ P, ∀ p ∈ P, ∀ q ∈ P, t ∣ p+1 → t ∣ q+1 → p=q)
    (hattach : ∀ p ∈ P \ K, ∀ c ∈ K, c ∣ p+1 → c ∈ T ∧ Y c ≤ p)
    (hbound : ∀ F ⊆ P \ K, (∀ p ∈ F, 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S) →
      (∏ p ∈ F, chainWeight p) ≤ C) :
    (∏ p ∈ P, (1+1/(p:ℚ))) ≤ (∏ p ∈ K, (1+1/(p:ℚ))) * (∏ t ∈ T, chainWeight (Y t)) * C := by
  classical
  let R := P \ K
  obtain ⟨g,hg⟩ := exists_child S
  have hRP {p} (hp : p ∈ R) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hdouble {p} (hp : p ∈ R) (hgp : g p ∈ P) : 2 * g p ≤ p+1 :=
    two_mul_le (hP _ hgp).1 (hP _ hgp).2 (hP _ (hRP hp)).1 (hP _ (hRP hp)).2 (hg p).1
  have hinj {p q} (hp : p ∈ R) (hq : q ∈ R) (hgp : g p ∈ P) (he : g p = g q) : p=q :=
    huniq _ hgp _ (hRP hp) _ (hRP hq) (hg p).1 (he ▸ (hg q).1)
  let L := R.filter (fun p => g p ∉ R)
  have hpath : (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ p ∈ L, chainWeight p :=
    path_bound g chainWeight R.card R rfl (fun p hp => (hP _ (hRP hp)).1.pos)
      (fun p hp hgp => by have := hdouble hp (hRP hgp); have := (hP _ (hRP hgp)).1.two_le; omega)
      (fun _ hp _ hq hgp he => hinj hp hq (hRP hgp) he)
      (fun _ hp => one_add_le_B (hP _ (hRP hp)).1.two_le)
      (fun _ hp hgp => B_step (hP _ (hRP hgp)).1.two_le (hdouble hp (hRP hgp)))
  let A := L.filter (fun p => g p ∈ K)
  let F := L.filter (fun p => g p ∉ K)
  have hAL {p} (hp : p ∈ A) : p ∈ R ∧ g p ∈ K := by
    obtain ⟨hl,hc⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp hl).1,hc⟩
  have hopen {p} (hp : p ∈ A) : g p ∈ T ∧ Y (g p) ≤ p :=
    hattach _ (hAL hp).1 _ (hAL hp).2 (hg p).1
  have hweight {p} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
    (show (1:ℚ) ≤ 1+1/(p:ℚ) by linarith [show (0:ℚ) ≤ 1/(p:ℚ) by positivity]).trans (one_add_le_B hp)
  have ha : (∏ p ∈ A, chainWeight p) ≤ ∏ t ∈ T, chainWeight (Y t) := calc
    _ ≤ ∏ p ∈ A, chainWeight (Y (g p)) := Finset.prod_le_prod
      (fun p hp => (hweight (hP _ (hRP (hAL hp).1)).1.two_le).trans' zero_le_one)
      (fun p hp => B_anti (hY _ (hopen hp).1) (hopen hp).2)
    _ = ∏ t ∈ A.image g, chainWeight (Y t) := by
      rw [Finset.prod_image (fun p hp q hq he =>
        hinj (hAL hp).1 (hAL hq).1 (hK (hAL hp).2) he)]
    _ ≤ _ := by
      have ht : A.image g ⊆ T := fun t ht => by
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht; exact (hopen hp).1
      exact Finset.prod_le_prod_of_subset_of_one_le ht (fun t ht' => zero_le_one.trans (hweight (hY _ (ht ht'))))
        (fun t ht' _ => hweight (hY _ ht'))
  have hFR {p} (hp : p ∈ F) : p ∈ R ∧ g p = 1 := by
    obtain ⟨hl,hgK⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,hnr⟩ := Finset.mem_filter.mp hl
    refine ⟨hr, by_contra (fun h => ?_)⟩
    obtain ⟨hpr,h2,hs⟩ := (hg p).2.2.1 h
    exact hnr (Finset.mem_sdiff.mpr ⟨hchild _ (hRP hr) _ hpr h2 hs (hg p).1,hgK⟩)
  have hf := hbound F (fun p hp => (hFR hp).1) (fun p hp => by
    have hpm := hP _ (hRP (hFR hp).1)
    exact ⟨even_iff_two_dvd.mp ((hpm.1.odd_of_ne_two hpm.2).add_one), (hg p).2.1 (hFR hp).2⟩)
  have hf0 : 0 ≤ ∏ p ∈ F, chainWeight p := Finset.prod_nonneg (fun p hp =>
    zero_le_one.trans (hweight (hP _ (hRP (hFR hp).1)).1.two_le))
  have ht0 : 0 ≤ ∏ t ∈ T, chainWeight (Y t) := Finset.prod_nonneg (fun t ht => zero_le_one.trans (hweight (hY _ ht)))
  have hsplit : (∏ p ∈ A, chainWeight p) * (∏ p ∈ F, chainWeight p) = ∏ p ∈ L, chainWeight p :=
    Finset.prod_filter_mul_prod_filter_not L (fun p => g p ∈ K) chainWeight
  rw [← hsplit] at hpath
  have h := hpath.trans (mul_le_mul ha hf hf0 ht0)
  have hK0 : 0 ≤ ∏ p ∈ K, (1+1/(p:ℚ)) := Finset.prod_nonneg (fun p hp => by positivity)
  have hfull := mul_le_mul_of_nonneg_right h hK0
  rw [Finset.prod_sdiff hK] at hfull
  calc
    _ ≤ ((∏ t ∈ T, chainWeight (Y t)) * C) *
        (∏ p ∈ K, (1+1/(p:ℚ))) := hfull
    _ = _ := by ring

theorem partial_weight {P S K T : Finset ℕ} {Y : ℕ → ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : K ⊆ P) (hY : ∀ t ∈ T, 2 ≤ Y t)
    (hchild : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → r ∈ P)
    (huniq : ∀ t ∈ P, ∀ p ∈ P, ∀ q ∈ P, t ∣ p+1 → t ∣ q+1 → p=q)
    (hattach : ∀ p ∈ P \ K, ∀ c ∈ K, c ∣ p+1 → c ∈ T ∧ Y c ≤ p)
    (hmer : ∀ p ∈ P \ K, (∃ j : ℕ, p+1=2^j) → 2^40 < p)
    (hk : 2^44 < S.card) (hσ : ∑ z ∈ S, 1/(z:ℚ) ≤ 1/(S.card:ℚ)) :
    (∏ p ∈ P, (1+1/(p:ℚ))) ≤ (∏ p ∈ K, (1+1/(p:ℚ))) *
      (∏ t ∈ T, chainWeight (Y t)) / (1-(4/((2:ℚ)^41-2) + 2*10^12/(10^12-1)^2)) := by
  rw [div_eq_mul_inv]
  apply partial_weight_of_leaf_bound hP hK hY hchild huniq hattach
  intro F hFK hF
  simpa only [one_div] using leaf_tail hk hσ hF (fun p hp => hmer p (hFK hp))

/-- A horizon-dependent bound assuming every unseen leaf exceeds N. -/
theorem leaf_tail_at {L S : Finset ℕ} {N : ℕ}
    (hN : 4 ≤ N) (hk : 2^44 < S.card) (hσ : ∑ z ∈ S, 1/(z:ℚ) ≤ 1/(S.card:ℚ))
    (hL : ∀ p ∈ L, 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S)
    (hmin : ∀ p ∈ L, N < p) :
    ∏ p ∈ L, chainWeight p ≤ (((N:ℚ)+2)/((N:ℚ)-2)) / (1-2/(2^44:ℚ)) := by
  let mixed := fun p : ℕ => (p+1)/2^(p+1).factorization 2 ≠ 1
  have hmix := mixed_leaf_weight (N := S) (L := L.filter mixed) (by exact_mod_cast hk) hσ (fun p hp => by
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hp
    exact ⟨(hL p hp).1,hm,(hL p hp).2⟩)
  let M := L.filter (fun p => ¬ mixed p)
  have hpow (p) (hp : p ∈ M) : ∃ j : ℕ, p+1=2^j := by
    have eq : (p+1)/2^(p+1).factorization 2 = 1 := not_not.mp (Finset.mem_filter.mp hp).2
    exact ⟨_, by simpa only [eq,mul_one] using (Nat.ordProj_mul_ordCompl_eq_self (p+1) 2).symm⟩
  have hm := tail_bound M.card M (N+1) rfl (by omega) (fun p hp => hmin p (Finset.mem_filter.mp hp).1)
    (fun p hp q hq hpq => by
      obtain ⟨i,hi⟩ := hpow p hp
      obtain ⟨j,hj⟩ := hpow q hq
      have hij : i<j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
      rw [pow_succ] at hh; omega)
  have hh : (2:ℚ)^44+1 ≤ S.card := by exact_mod_cast hk
  have hsmallmix : 2/((S.card:ℚ)-1) ≤ 2/(2^44:ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hbudget := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1-2/(2^44:ℚ))
    (by linarith : 1-2/(2^44:ℚ) ≤ 1-2/((S.card:ℚ)-1))
  have hm0 : 0 ≤ ∏ p ∈ M, chainWeight p := Finset.prod_nonneg (fun p hp => by
    have hn := hmin p (Finset.mem_filter.mp hp).1
    have hp1 : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    exact div_nonneg (by positivity) (by linarith))
  rw [← Finset.prod_filter_mul_prod_filter_not L mixed]
  have h := mul_le_mul (hmix.trans hbudget) hm hm0 (by norm_num)
  simp only [Nat.cast_add,Nat.cast_one,show ∀ x:ℚ, x+1+1=x+2 by intro;ring,
    show ∀ x:ℚ, x+1-3=x-2 by intro;ring] at h
  exact h.trans_eq (by ring)

end SparseCard

/- Reduce the original `19`-core cardinality step to a condition on finite sets below `2^40`. -/
namespace SparseCard
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3 (factorization_eq_one_of_notMem)

abbrev horizon : ℕ := 2^40
def weight (X : Finset ℕ) : ℚ := ∏ p ∈ X, (1+1/(p:ℚ))
def tops (K : Finset ℕ) := K.filter (fun t => ∀ p ∈ K, ¬ t ∣ p+1)

/-- Only the values of `Y` on `tops K` enter the finite certificate. -/
structure Candidate (X : Finset ℕ) : Prop where
  bounded : ∀ p ∈ X, p ≤ horizon
  oddPrime : ∀ p ∈ X, p.Prime ∧ p ≠ 2
  seed : 3 ∈ X ∧ 5 ∈ X ∧ 7 ∈ X ∧ 19 ∈ X
  residue : ∀ p ∈ X, p ≠ 3 → p ≠ 5 → p%3=1
  closed : ∀ p ∈ X, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ X ∧ ¬ r*r ∣ p+1
  uniqueParent : ∀ r ∈ X, ∀ p ∈ X, ∀ q ∈ X, r ∣ p+1 → r ∣ q+1 → p=q
  weight_lt : weight X < 2
  extensions : ∀ K ⊆ X, (∀ p ∈ X, (∃ j : ℕ, p+1=2^j) → p ∈ K) →
    ∀ Y : ℕ → ℕ, (∀ t ∈ tops K, 2 ≤ Y t ∧ Y t ≤ horizon+1) →
    (∀ p ∈ X \ K, ∀ t ∈ tops K, t ∣ p+1 → Y t ≤ p) →
    2-1/(2:ℚ)^40 < weight K * (∏ t ∈ tops K, chainWeight (Y t)) /
      (1-(4/((2:ℚ)^41-2) + 2*10^12/(10^12-1)^2))

  gap : ∀ K ⊆ X, ∀ N : ℕ, 4 ≤ N → N ≤ horizon → (∀ p ∈ X \ K, N < p) →
    2-1/(2:ℚ)^40 < weight K * (((N:ℚ)+2)/N)^(tops K).card *
      (((N:ℚ)+2)/((N:ℚ)-2)) * (2^44/(2^44-2))

/-- Every counterexample to the claimed cardinal bound supplies a finite candidate. -/
theorem H1_of_no_candidate (no_candidate : ∀ X, ¬ Candidate X) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.H1 := by
  classical
  refine ⟨2^44, ?_⟩
  intro n h _ S hS hSz hprod ha _ h3 h5 h7 h19 _ hres
  by_contra! hk
  let P := (n.primeFactors.erase 2) \ S
  let X := P.filter (fun p => p ≤ horizon)
  have hP {p} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p.Prime ∧ p ≠ 2 ∧ p ∉ S := by
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2,hpf⟩ := Finset.mem_erase.mp he
    exact ⟨hpf,Nat.prime_of_mem_primeFactors hpf,hp2,hn⟩
  have hXP : X ⊆ P := Finset.filter_subset _ _
  have hσ := small_reciprocal_sum hSz hprod hk
  have hwind := simple_weight_window h hS hSz hprod hk
  change 2-1/(2:ℚ)^40 < weight P ∧ weight P < 2 at hwind
  have hlow {p : ℕ} (hp : p ≤ horizon+1) : p ∉ S := by
    intro hm; have := (hSz p hm).2; norm_num [horizon] at hp hk; omega
  have he : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro p hp hp2 hn
    exact factorization_eq_one_of_notMem h.2 hS (Nat.prime_of_mem_primeFactors hp) hp2
      (Nat.dvd_of_mem_primeFactors hp) hn
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by rw [Nat.factorization_def n Nat.prime_two]; omega)
  have hbal := kernel_balance h h2 he
  have hPS : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S) = P := by ext p; simp [P]
  rw [hPS] at hbal
  have hcK : ∀ c : ℕ, c.Prime → c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z^n.factorization z → c ∈ S := by
    intro c hc hd
    obtain ⟨z,hz,hcz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    obtain ⟨he,hzS⟩ := Finset.mem_filter.mp hz
    have hzp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase he)
    rwa [(Nat.prime_dvd_prime_iff_eq hc hzp).mp (hc.dvd_of_dvd_pow hcz)]
  obtain ⟨hc,_,hu,_,_,hsquare,_,_⟩ := facts (fun p (hp : p ∈ P) => ⟨(hP hp).2.1,(hP hp).2.2.1⟩) hcK hbal
  have huniq : ∀ t ∈ P, ∀ p ∈ P, ∀ q ∈ P, t ∣ p+1 → t ∣ q+1 → p=q := fun t ht =>
    hu t (hP ht).2.1 (hP ht).2.2.1 (hP ht).2.2.2
  have hin {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hb : p ≤ horizon) (hd : p ∣ n) : p ∈ X := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
      ⟨hp2,Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,hlow (by omega)⟩,hb⟩
  apply no_candidate X
  refine ⟨(fun p hp => (Finset.mem_filter.mp hp).2),
    (fun p hp => ⟨(hP (hXP hp)).2.1,(hP (hXP hp)).2.2.1⟩),
    ⟨hin (by decide) (by decide) (by decide) h3,hin (by decide) (by decide) (by decide) h5,
    hin (by decide) (by decide) (by decide) h7,hin (by decide) (by decide) (by decide) h19⟩,
    (fun p hp h3 h5 => hres p (hP (hXP hp)).1 (hP (hXP hp)).2.2.1 h3 h5 (hP (hXP hp)).2.2.2), ?_,
    (fun t ht p hp q hq => huniq t (hXP ht) p (hXP hp) q (hXP hq)), ?_, ?_, ?_⟩
  · intro p hp r hr hr2 hd
    have hpP := hP (hXP hp)
    have h2r := two_mul_le hr hr2 hpP.2.1 hpP.2.2.1 hd
    have hpH : p ≤ horizon := (Finset.mem_filter.mp hp).2
    have hrH : r ≤ horizon := by omega
    have hrS := hlow (show r ≤ horizon+1 by omega)
    exact ⟨Finset.mem_filter.mpr ⟨hc r hr hr2 hrS p (hXP hp) hd,hrH⟩,hsquare r hr hr2 hrS p (hXP hp)⟩
  · refine lt_of_le_of_lt (Finset.prod_le_prod_of_subset_of_one_le hXP (fun p _ => by positivity)
      (fun p _ _ => by linarith [show (0:ℚ) ≤ 1/(p:ℚ) by positivity])) hwind.2
  · intro K hK hm Y hY hfloor
    have hKP := hK.trans hXP
    refine lt_of_lt_of_le hwind.1 (partial_weight (P := P) (T := tops K)
      (fun p hp => ⟨(hP hp).2.1,(hP hp).2.2.1⟩) hKP (fun t ht => (hY t ht).1)
      (fun p hp r hr hr2 hrN hd => hc r hr hr2 hrN p hp hd) huniq ?_ ?_ hk hσ)
    · intro p hp t ht hd
      obtain ⟨hpP,hpK⟩ := Finset.mem_sdiff.mp hp
      have htT : t ∈ tops K := Finset.mem_filter.mpr ⟨ht,fun q hq hd' =>
        hpK ((huniq t (hKP ht) p hpP q (hKP hq) hd hd').symm ▸ hq)⟩
      refine ⟨htT,?_⟩
      by_cases hb : p ≤ horizon
      · exact hfloor p (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hpP,hb⟩,hpK⟩) t htT hd
      · exact (hY t htT).2.trans (by omega)
    · intro p hp hmer
      obtain ⟨hpP,hpK⟩ := Finset.mem_sdiff.mp hp
      by_contra! hb
      exact hpK (hm p (Finset.mem_filter.mpr ⟨hpP,hb⟩) hmer)

  · intro K hK N h4 hNH hgap
    have hKP := hK.trans hXP
    have hmiss (p) (hp : p ∈ P \ K) : N < p := by
      obtain ⟨hpP, hpK⟩ := Finset.mem_sdiff.mp hp
      by_cases hb : p ≤ horizon
      · exact hgap p (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hpP,hb⟩,hpK⟩)
      · omega
    have hbound := partial_weight_of_leaf_bound (S := S) (T := tops K) (Y := fun _ => N+1)
      (C := (((N:ℚ)+2)/((N:ℚ)-2))/(1-2/(2^44:ℚ)))
      (fun p (hp : p ∈ P) => ⟨(hP hp).2.1,(hP hp).2.2.1⟩) hKP (fun _ _ => by omega)
      (fun p hp r hr hr2 hrN hd => hc r hr hr2 hrN p hp hd) huniq
      (fun p hp t ht hd => by
        obtain ⟨hpP,hpK⟩ := Finset.mem_sdiff.mp hp
        exact ⟨Finset.mem_filter.mpr ⟨ht,fun q hq hd' => hpK ((huniq t (hKP ht) p hpP q (hKP hq) hd hd').symm ▸ hq)⟩,hmiss p hp⟩)
      (fun F hF hleaf => leaf_tail_at h4 hk hσ hleaf (fun p hp => hmiss p (hF hp)))
    have chain : chainWeight (N+1) = ((N:ℚ)+2)/N := by simp [chainWeight]; ring
    rw [chain,Finset.prod_const] at hbound
    refine hwind.1.trans_le (hbound.trans_eq ?_)
    dsimp [weight]; norm_num; ring

theorem Candidate.least_shift {X K : Finset ℕ} (c : Candidate X) (hK : K ⊆ X) {p : ℕ}
    (hp : p ∈ X \ K) (hmin : ∀ t ∈ X \ K, p ≤ t) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ U ⊆ tops K, p+1 = 2^j * ∏ t ∈ U, t := by
  classical
  let n := p+1
  have hpx := (Finset.mem_sdiff.mp hp).1
  have hpo := c.oddPrime p hpx
  have hn0 : n ≠ 0 := by dsimp [n]; omega
  have h2d : 2 ∣ n := even_iff_two_dvd.mp ((hpo.1.odd_of_ne_two hpo.2).add_one)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2d,hn0⟩
  let U := n.primeFactors.erase 2
  have ht {t} (hm : t ∈ U) : t ∈ tops K ∧ n.factorization t = 1 := by
    obtain ⟨ht2,hpf⟩ := Finset.mem_erase.mp hm
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd : t ∣ n := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨htX,hsq⟩ := c.closed p hpx t hpr ht2 hd
    have hh := two_mul_le hpr ht2 hpo.1 hpo.2 hd
    have htK : t ∈ K := by
      by_contra hnot
      have := hmin t (Finset.mem_sdiff.mpr ⟨htX,hnot⟩)
      have := hpr.two_le
      omega
    refine ⟨Finset.mem_filter.mpr ⟨htK,fun q hq hdq =>
      (Finset.mem_sdiff.mp hp).2 ((c.uniqueParent t htX p hpx q (hK hq) hd hdq).symm ▸ hq)⟩,?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn0 hd
    have hsq' : ¬ t^2 ∣ n := by simpa only [pow_two] using hsq
    have hlt : ¬ 2 ≤ n.factorization t := fun h => hsq' ((hpr.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  refine ⟨n.factorization 2, Nat.prime_two.factorization_pos_of_dvd hn0 h2d, U, fun t h => (ht h).1, ?_⟩
  have hself := prod_primeFactors_pow_self hn0
  rw [← Finset.mul_prod_erase _ _ h2mem] at hself
  have hprod : (∏ t ∈ U, t^n.factorization t) = ∏ t ∈ U, t :=
    Finset.prod_congr rfl (fun t hm => by rw [(ht hm).2,pow_one])
  exact hself.symm.trans (congrArg (fun a => 2^n.factorization 2 * a) hprod)

end SparseCard

/-
# Kernel-evaluable least-unseen search (core Lean only)

The search uses integer arithmetic and a base-two Fermat filter.

A node is `(num, den, tops, H)`: the known set `K = X ∩ [1, H]` has weight `num/den`, and
`tops` lists its primes whose parent is unseen. The least unseen prime `p > H` has
`p + 1 = 2^j * ∏ g` for a subset `g` of `tops`. Candidates are discarded only by
`p % 3 ≠ 1` or by a failed Fermat test to base 2 (sound for every odd prime). The envelope
for "every unseen prime exceeds `N`" is

  `L * ((N+2)/N)^|tops| * ((N+2)/(N-2)) * 2^44/(2^44-2)`.

`closed` checks every successor; it has no ordering, cutoff or sorting.
-/

namespace LeastSimple

/-- `low = FN / FD = 2 - 2^-40`. -/
def FN : Nat := 2 ^ 41 - 1
def FD : Nat := 2 ^ 40

/-- `b^e % m` by square-and-multiply, structural on fuel. -/
def powModAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | f+1, b, e, m, acc =>
    cond (Nat.beq e 0) acc
      (powModAux f (b * b % m) (e / 2) m (cond (Nat.beq (e % 2) 1) (acc * b % m) acc))

def powMod (b e m : Nat) : Nat := powModAux (e + 1) (b % m) e m (1 % m)

/-- Candidate filter: `p % 3 = 1` and Fermat to base 2. -/
def keep (p : Nat) : Bool := Nat.beq (p % 3) 1 && Nat.beq (powMod 2 (p - 1) p) 1

/-- `upper(N) < low`, cross-multiplied; requires `2 < N`. -/
def upperLt (num den T N : Nat) : Bool :=
  Nat.blt 2 N &&
    Nat.blt (num * (N + 2) ^ T * (N + 2) * 2 ^ 44 * FD) (FN * den * N ^ T * (N - 2) * (2 ^ 44 - 2))

/-- Candidates `p = w - 1`, `w = 2^i * v`, `D + 1 < w ≤ N + 1`, that pass `keep`. -/
def emit (D N : Nat) (g : List Nat) : Nat → Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, _, acc => acc
  | f+1, w, acc =>
    cond (Nat.blt (N + 1) w) acc <|
    cond (Nat.ble w (D + 1)) (emit D N g f (2 * w) acc) <|
    emit D N g f (2 * w) (cond (keep (w - 1)) ((w - 1, g) :: acc) acc)

/-- All subsets `g` of `ts` extending the product `v` (an element is skipped once
`2 * v * t > N + 1`, since it cannot yield a candidate). -/
def subsets (D N : Nat) : List Nat → Nat → List Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | [], _, _, acc => acc
  | t :: rest, v, g, acc =>
    subsets D N rest v g <|
      cond (Nat.blt (N + 1) (2 * (v * t))) acc
        (subsets D N rest (v * t) (t :: g) (emit D N (t :: g) (N + 2) (2 * (v * t)) acc))

def successors (tops : List Nat) (D N : Nat) : List (Nat × List Nat) :=
  subsets D N tops 1 [] (emit D N [] (N + 2) 2 [])

/-- `(tops \ g) ++ [p]` (order is irrelevant). -/
def update (tops g : List Nat) (p : Nat) : List Nat :=
  p :: tops.filter (fun t => !g.contains t)

/-- First of `N, 2N, 4N, …` (at most 64 doublings) with `upperLt`, and `N ≤ 2^40 - 8`. -/
def findN (num den T : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f+1, N =>
    cond (upperLt num den T N) (cond (Nat.ble N (2 ^ 40 - 8)) (some N) none)
      (findN num den T f (2 * N))

def all (rec : Nat → Nat → List Nat → Nat → Bool) (num den : Nat) (tops : List Nat) :
    List (Nat × List Nat) → Bool
  | [] => true
  | (p, g) :: rest => rec (num * (p + 1)) (den * p) (update tops g p) p && all rec num den tops rest

def closed : Nat → Nat → Nat → List Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | f+1, num, den, tops, H =>
    cond (Nat.ble (2 * den) num) true <|
    cond (Nat.ble (FN * den) (num * FD)) false <|
    let D := Nat.max H (num / (2 * den - num))
    match findN num den tops.length 64 D with
    | none => false
    | some N => all (closed f) num den tops (successors tops D N)

/-- The root: `K = {3, 5, 7}`, tops `5, 7`, every prime up to `7` known. -/
def root : Bool := closed 64 (4 * 6 * 8) (3 * 5 * 7) [5, 7] 7

end LeastSimple

/-
# Soundness of the least-unseen kernel certificate

`LeastSimple.root = true` is checked by `decide +kernel`. Together with
`Candidate.gap` (envelope when no unseen prime is `≤ N`) and `Candidate.least_shift`
(the least unseen prime is `2^j * ∏ U - 1` with `U ⊆ tops K`), it refutes every candidate.
-/

namespace LeastSimple

/- ## Modular exponentiation and the Fermat filter -/

theorem powModAux_eq {m : ℕ} (hm : 0 < m) :
    ∀ f b e acc, e < f → acc < m → powModAux f b e m acc = acc * b ^ e % m := by
  intro f
  induction f with
  | zero => intro b e acc he _; omega
  | succ f ih =>
    intro b e acc he hacc
    rw [powModAux]
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0; simp [Nat.mod_eq_of_lt hacc]
    · have hb : Nat.beq e 0 = false := by
        cases h : Nat.beq e 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) (by omega)
      rw [hb, cond_false]
      have hacc' : cond (Nat.beq (e % 2) 1) (acc * b % m) acc < m := by
        cases Nat.beq (e % 2) 1 <;> simp [Nat.mod_lt _ hm, hacc]
      rw [ih _ _ _ (by omega) hacc']
      have hsplit : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have h1 : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] :=
        Nat.ModEq.pow _ (Nat.mod_modEq _ _)
      have h2 : cond (Nat.beq (e % 2) 1) (acc * b % m) acc ≡ acc * b ^ (e % 2) [MOD m] := by
        rcases Nat.mod_two_eq_zero_or_one e with h | h
        · rw [h]
          simp only [show Nat.beq 0 1 = false from rfl, cond_false, pow_zero, mul_one]
          exact Nat.ModEq.refl _
        · rw [h]
          simp only [show Nat.beq 1 1 = true from rfl, cond_true, pow_one]
          exact Nat.mod_modEq _ _
      have key := Nat.ModEq.mul h2 h1
      rw [mul_assoc, ← hsplit] at key
      exact key

theorem powMod_eq {b e m : ℕ} (hm : 1 < m) : powMod b e m = b ^ e % m := by
  rw [powMod, powModAux_eq (by omega) _ _ _ _ (by omega) (Nat.mod_lt _ (by omega)),
    Nat.mod_eq_of_lt hm, one_mul, ← Nat.pow_mod]

theorem keep_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p % 3 = 1) : keep p = true := by
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2)
  have hf : 2 ^ (p - 1) % p = 1 % p := by
    have := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp] at this
  unfold keep
  rw [h3, powMod_eq hp.one_lt, hf, Nat.mod_eq_of_lt hp.one_lt]
  rfl

/- ## Boolean comparisons -/

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by simp [Nat.ble_eq]
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by simp [Nat.blt_eq]
theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hc : Nat.ble a b
  · rfl
  · exact absurd (ble_iff.mp hc) h
theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (blt_iff.mp hc) h

/- ## Completeness of the candidate enumeration -/

theorem emit_acc {D N : ℕ} {g : List ℕ} {x : ℕ × List ℕ} :
    ∀ f w acc, x ∈ acc → x ∈ emit D N g f w acc := by
  intro f
  induction f with
  | zero => intro w acc h; simpa [emit] using h
  | succ f ih =>
    intro w acc h
    rw [emit]
    cases Nat.blt (N + 1) w <;> cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false]
    · exact ih _ _ (by cases keep (w - 1) <;> simp [h])
    · exact ih _ _ h
    · exact h
    · exact h

theorem emit_mem {D N : ℕ} {g : List ℕ} :
    ∀ f w acc, 1 ≤ w → N + 1 < f + w → ∀ i, D + 1 < 2 ^ i * w → 2 ^ i * w ≤ N + 1 →
      keep (2 ^ i * w - 1) = true → (2 ^ i * w - 1, g) ∈ emit D N g f w acc := by
  intro f
  induction f with
  | zero =>
    intro w acc hw hf i _ hle _
    have : w ≤ 2 ^ i * w := Nat.le_mul_of_pos_left w (by positivity)
    omega
  | succ f ih =>
    intro w acc hw hf i hlo hhi hk
    have hwle : w ≤ N + 1 := (Nat.le_mul_of_pos_left w (by positivity)).trans hhi
    rw [emit]
    have hb1 : Nat.blt (N + 1) w = false := blt_false (by omega)
    rw [hb1, cond_false]
    rcases i with _ | i
    · simp only [pow_zero, one_mul] at hlo hhi hk ⊢
      have hb2 : Nat.ble w (D + 1) = false := ble_false (by omega)
      rw [hb2, cond_false]
      exact emit_acc _ _ _ (by simp [hk])
    · have e : 2 ^ (i + 1) * w = 2 ^ i * (2 * w) := by ring
      rw [e] at hlo hhi hk ⊢
      cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false] <;>
        exact ih _ _ (by omega) (by omega) i hlo hhi hk

theorem subsets_acc {D N : ℕ} {x : ℕ × List ℕ} :
    ∀ (ts : List ℕ) v g acc, x ∈ acc → x ∈ subsets D N ts v g acc := by
  intro ts
  induction ts with
  | nil => intro v g acc h; simpa [subsets] using h
  | cons t rest ih =>
    intro v g acc h
    rw [subsets]
    apply ih
    cases Nat.blt (N + 1) (2 * (v * t))
    · exact ih _ _ _ (emit_acc _ _ _ h)
    · exact h

theorem subsets_mem {D N : ℕ} :
    ∀ (ts : List ℕ) v g acc, (∀ t ∈ ts, 1 ≤ t) → 1 ≤ v →
      ∀ s : List ℕ, s.Sublist ts → s ≠ [] → ∀ i, D + 1 < 2 ^ i * (2 * (v * s.prod)) →
      2 ^ i * (2 * (v * s.prod)) ≤ N + 1 → keep (2 ^ i * (2 * (v * s.prod)) - 1) = true →
      (2 ^ i * (2 * (v * s.prod)) - 1, s.reverse ++ g) ∈ subsets D N ts v g acc := by
  intro ts
  induction ts with
  | nil => intro v g acc _ _ s hs hne; exact absurd (List.sublist_nil.mp hs) hne
  | cons t rest ih =>
    intro v g acc hpos hv s hs hne i hlo hhi hk
    have hpos' : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ht : 1 ≤ t := hpos t (List.mem_cons_self ..)
    rw [subsets]
    cases hs with
    | cons _ hs' =>
      -- `s` avoids `t`
      exact ih _ _ _ hpos' hv s hs' hne i hlo hhi hk
    | cons_cons _ hs' =>
      -- `s = t :: s'`
      rename_i s'
      apply subsets_acc
      have hprod : 1 ≤ s'.prod := Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero (by
        intro h0; have := hpos' 0 (hs'.subset h0); omega))
      have hbig : 2 * (v * t) ≤ N + 1 := by
        have : 2 * (v * t) ≤ 2 ^ i * (2 * (v * (t :: s').prod)) := by
          rw [List.prod_cons]
          calc 2 * (v * t) ≤ 2 * (v * (t * s'.prod)) := by
                apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left
                exact Nat.le_mul_of_pos_right t hprod
            _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
        omega
      have hb : Nat.blt (N + 1) (2 * (v * t)) = false := blt_false (by omega)
      rw [hb, cond_false]
      have hrev : (t :: s').reverse ++ g = s'.reverse ++ (t :: g) := by simp
      have hp : v * (t :: s').prod = v * t * s'.prod := by rw [List.prod_cons]; ring
      have hvt : 1 ≤ v * t := Nat.mul_pos (by omega) (by omega)
      rw [hrev, hp]
      rw [hp] at hlo hhi hk
      rcases s' with _ | ⟨a, s''⟩
      · simp only [List.prod_nil, mul_one, List.reverse_nil, List.nil_append] at hlo hhi hk ⊢
        exact subsets_acc _ _ _ _ (emit_mem _ _ _ (by omega) (by omega) i hlo hhi hk)
      · exact ih (v * t) (t :: g) _ hpos' hvt (a :: s'') hs' (by simp) i hlo hhi hk

theorem successors_mem {ts : List ℕ} (hnd : ts.Nodup) (hpos : ∀ t ∈ ts, 1 ≤ t) {D N p j : ℕ}
    {U : Finset ℕ} (hU : U ⊆ ts.toFinset) (hj : 1 ≤ j) (hp : p + 1 = 2 ^ j * ∏ t ∈ U, t)
    (hlo : D < p) (hhi : p ≤ N) (hk : keep p = true) :
    ∃ g : List ℕ, (p, g) ∈ successors ts D N ∧ ∀ t, t ∈ g ↔ t ∈ U := by
  classical
  let s := ts.filter (· ∈ U)
  have hs : s.Sublist ts := List.filter_sublist
  have hsU : ∀ t, t ∈ s ↔ t ∈ U := by
    intro t
    simp only [s, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hU h), h⟩⟩
  have hsnd : s.Nodup := hnd.filter _
  have hUs : U = s.toFinset := by ext t; simp [hsU]
  have hprod : ∏ t ∈ U, t = s.prod := by rw [hUs, List.prod_toFinset _ hsnd]; simp
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hw : p + 1 = 2 ^ i * (2 * (1 * s.prod)) := by rw [hp, hprod]; ring
  have hk' : keep (2 ^ i * (2 * (1 * s.prod)) - 1) = true := by rw [← hw]; simpa using hk
  by_cases hne : s = []
  · refine ⟨[], ?_, ?_⟩
    · apply subsets_acc
      rw [hne, List.prod_nil, mul_one, mul_one] at hw hk'
      have := emit_mem (D := D) (N := N) (g := []) (N + 2) 2 [] (by norm_num) (by omega) i
        (by omega) (by omega) hk'
      rwa [← hw, Nat.add_sub_cancel] at this
    · intro t; rw [← hsU, hne]
  · refine ⟨s.reverse ++ [], ?_, ?_⟩
    · have := subsets_mem (D := D) (N := N) ts 1 [] (emit D N [] (N + 2) 2 []) hpos le_rfl s hs hne
        i (by rw [← hw]; omega) (by rw [← hw]; omega) hk'
      rw [← hw, Nat.add_sub_cancel] at this
      exact this
    · intro t; simp [hsU]

theorem all_mem {rec : ℕ → ℕ → List ℕ → ℕ → Bool} {num den : ℕ} {ts : List ℕ} :
    ∀ L : List (ℕ × List ℕ), all rec num den ts L = true → ∀ p g, (p, g) ∈ L →
      rec (num * (p + 1)) (den * p) (update ts g p) p = true := by
  intro L
  induction L with
  | nil => intro _ p g h; simp at h
  | cons x rest ih =>
    intro h p g hm
    obtain ⟨q, g'⟩ := x
    simp only [all, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm
    · cases he; exact h.1
    · exact ih h.2 p g hm

theorem findN_spec {num den T : ℕ} : ∀ f N0 N, findN num den T f N0 = some N →
    upperLt num den T N = true ∧ N ≤ 2 ^ 40 - 8 ∧ N0 ≤ N := by
  intro f
  induction f with
  | zero => intro N0 N h; simp [findN] at h
  | succ f ih =>
    intro N0 N h
    rw [findN] at h
    cases hu : upperLt num den T N0 <;> rw [hu] at h <;> simp only [cond_true, cond_false] at h
    · obtain ⟨a, b, c⟩ := ih _ _ h; exact ⟨a, b, by omega⟩
    · cases hb : Nat.ble N0 (2 ^ 40 - 8) <;> rw [hb] at h <;> simp only [cond_true, cond_false] at h
      · simp at h
      · cases h; exact ⟨hu, ble_iff.mp hb, le_rfl⟩

theorem upperLt_spec {num den T N : ℕ} (hden : 0 < den) (h : upperLt num den T N = true) :
    2 < N ∧ (num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T * (((N : ℚ) + 2) / ((N : ℚ) - 2)) *
      (2 ^ 44 / (2 ^ 44 - 2)) < 2 - 1 / (2 : ℚ) ^ 40 := by
  simp only [upperLt, Bool.and_eq_true] at h
  obtain ⟨h2, h⟩ := h
  have hN := blt_iff.mp h2
  have h' := blt_iff.mp h
  refine ⟨hN, ?_⟩
  simp only [FN, FD] at h'
  have hc : ((num * (N + 2) ^ T * (N + 2) * 2 ^ 44 * 2 ^ 40 : ℕ) : ℚ) <
      (((2 ^ 41 - 1) * den * N ^ T * (N - 2) * (2 ^ 44 - 2) : ℕ) : ℚ) := by exact_mod_cast h'
  have hN2 : ((N - 2 : ℕ) : ℚ) = (N : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  push_cast [hN2] at hc
  have hNq : (2 : ℚ) < N := by exact_mod_cast hN
  have hdq : (0 : ℚ) < den := by exact_mod_cast hden
  have hY : (0 : ℚ) < den * (N : ℚ) ^ T * ((N : ℚ) - 2) * (2 ^ 44 - 2) := by
    have : (0 : ℚ) < (N : ℚ) - 2 := by linarith
    positivity
  have e : (num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T * (((N : ℚ) + 2) / ((N : ℚ) - 2)) *
      (2 ^ 44 / (2 ^ 44 - 2)) =
      (num * ((N : ℚ) + 2) ^ T * ((N : ℚ) + 2) * 2 ^ 44) /
        (den * (N : ℚ) ^ T * ((N : ℚ) - 2) * (2 ^ 44 - 2)) := by
    have : (N : ℚ) - 2 ≠ 0 := by linarith
    have : (N : ℚ) ≠ 0 := by linarith
    rw [div_pow]
    field_simp
  rw [e, div_lt_iff₀ hY]
  nlinarith [hc]

end LeastSimple

namespace SparseCard
open LeastSimple

theorem weight_insert {K : Finset ℕ} {p : ℕ} (hp : p ∉ K) :
    weight (insert p K) = (1 + 1 / (p : ℚ)) * weight K := by
  unfold weight; rw [Finset.prod_insert hp]

theorem weight_mono {K X : Finset ℕ} (h : K ⊆ X) : weight K ≤ weight X := by
  unfold weight
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro i _; positivity
  · intro i _ _
    have : (0 : ℚ) ≤ 1 / (i : ℚ) := by positivity
    linarith

theorem tops_insert {X K U : Finset ℕ} (c : Candidate X) {H p j : ℕ}
    (hK : K = X.filter (· ≤ H)) (hpX : p ∈ X) (hHp : H < p) (hU : U ⊆ tops K)
    (hshift : p + 1 = 2 ^ j * ∏ t ∈ U, t) :
    tops (insert p K) = insert p ((tops K).filter (· ∉ U)) := by
  have hKX : ∀ x ∈ K, x ∈ X ∧ x ≤ H := fun x hx => by rw [hK] at hx; exact Finset.mem_filter.mp hx
  ext t
  simp only [tops, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨ht, hno⟩
    rcases ht with ht | htK
    · exact Or.inl ht
    · right
      refine ⟨⟨htK, fun q hq => hno q (Or.inr hq)⟩, fun htU => hno p (Or.inl rfl) ?_⟩
      rw [hshift]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ htU) _
  · rintro (ht | ⟨⟨htK, hno⟩, htU⟩)
    · subst ht
      refine ⟨Or.inl rfl, ?_⟩
      have hto := c.oddPrime t hpX
      rintro q (hq | hq) hdvd
      · subst hq
        have := (Nat.dvd_add_right (dvd_refl q)).mp hdvd
        exact hto.1.one_lt.ne' (Nat.dvd_one.mp this)
      · obtain ⟨hqX, hqH⟩ := hKX q hq
        have hqo := c.oddPrime q hqX
        obtain ⟨a, ha⟩ := hqo.1.odd_of_ne_two hqo.2
        obtain ⟨b, hb⟩ := hto.1.odd_of_ne_two hto.2
        obtain ⟨k, hk⟩ := hdvd
        rcases k with _ | _ | k
        · omega
        · omega
        · nlinarith
    · refine ⟨Or.inr htK, ?_⟩
      obtain ⟨htX, _⟩ := hKX t htK
      have hto := c.oddPrime t htX
      rintro q (hq | hq) hdvd
      · subst hq
        rw [hshift] at hdvd
        rcases (Nat.Prime.dvd_mul hto.1).mp hdvd with h2 | hU'
        · exact hto.2 ((Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_two).mp (hto.1.dvd_of_dvd_pow h2))
        · obtain ⟨u, hu, htu⟩ := (Prime.dvd_finsetProd_iff hto.1.prime _).mp hU'
          have huK := (Finset.mem_filter.mp (hU hu)).1
          have hup := (c.oddPrime u (hKX u huK).1).1
          have := (Nat.prime_dvd_prime_iff_eq hto.1 hup).mp htu
          exact htU (this ▸ hu)
      · exact hno q hq hdvd

theorem closed_sound {X : Finset ℕ} (c : Candidate X) : ∀ f num den (ts : List ℕ) H,
    closed f num den ts H = true → 7 ≤ H → 0 < den →
    (num : ℚ) / den = weight (X.filter (· ≤ H)) → ts.Nodup →
    (∀ t, t ∈ ts ↔ t ∈ tops (X.filter (· ≤ H))) → False := by
  intro f
  induction f with
  | zero => intro num den ts H h; simp [closed] at h
  | succ f ih =>
    intro num den ts H hcl hH hden hw hnd hts
    classical
    set K := X.filter (· ≤ H) with hKdef
    have hKX : K ⊆ X := Finset.filter_subset _ _
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    rw [closed] at hcl
    by_cases h1 : 2 * den ≤ num
    · have : (2 : ℚ) ≤ weight K := by
        rw [← hw, le_div_iff₀ hdq]; exact_mod_cast (by omega : 2 * den ≤ num)
      linarith [c.weight_lt, weight_mono hKX]
    rw [ble_false h1, cond_false] at hcl
    by_cases h2 : FN * den ≤ num * FD
    · rw [ble_iff.mpr h2, cond_true] at hcl; exact absurd hcl (by simp)
    rw [ble_false h2, cond_false] at hcl
    dsimp only at hcl
    generalize hD : Nat.max H (num / (2 * den - num)) = D at hcl
    cases hN : findN num den ts.length 64 D with
    | none => rw [hN] at hcl; simp at hcl
    | some N =>
      rw [hN] at hcl
      obtain ⟨hup, hNle, hDN⟩ := findN_spec _ _ _ hN
      obtain ⟨_, hupq⟩ := upperLt_spec hden hup
      have hcard : (tops K).card = ts.length := by
        rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext t; simp [hts]
      have hHD : H ≤ D := by rw [← hD]; exact Nat.le_max_left _ _
      by_cases hex : ∃ p ∈ X \ K, p ≤ N
      · have hne : (X \ K).Nonempty := let ⟨p, hp, _⟩ := hex; ⟨p, hp⟩
        set p := (X \ K).min' hne with hpdef
        have hpmem := Finset.min'_mem _ hne
        have hpmin : ∀ t ∈ X \ K, p ≤ t := fun t ht => Finset.min'_le _ _ ht
        have hpN : p ≤ N := let ⟨q, hq, hqN⟩ := hex; (hpmin q hq).trans hqN
        have hpX := (Finset.mem_sdiff.mp hpmem).1
        have hpK := (Finset.mem_sdiff.mp hpmem).2
        have hHp : H < p := by
          by_contra h; exact hpK (Finset.mem_filter.mpr ⟨hpX, by omega⟩)
        have hpD : D < p := by
          rw [← hD]
          refine Nat.max_lt.mpr ⟨hHp, ?_⟩
          by_contra hle
          push Not at hle
          have hmul : p * (2 * den - num) ≤ num := (Nat.le_div_iff_mul_le (by omega)).mp hle
          have hins := weight_mono (Finset.insert_subset hpX hKX)
          rw [weight_insert hpK, ← hw] at hins
          have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
          have hmq : (p : ℚ) * (2 * den - num) ≤ num := by
            have := hmul
            rw [show p * (2 * den - num) = p * (2 * den) - p * num by
              rw [Nat.mul_sub]] at this
            have hle2 : p * num ≤ p * (2 * den) := Nat.mul_le_mul_left _ (by omega)
            have : ((p * (2 * den) - p * num : ℕ) : ℚ) ≤ num := by exact_mod_cast this
            rw [Nat.cast_sub hle2] at this
            push_cast at this
            linarith
          have : (2 : ℚ) ≤ (1 + 1 / (p : ℚ)) * (num / den) := by
            rw [show (1 + 1 / (p : ℚ)) * (num / den) = (num * (p + 1)) / (den * p) by
              field_simp]
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          linarith [c.weight_lt]
        obtain ⟨j, hj, U, hU, hshift⟩ := c.least_shift hKX hpmem hpmin
        have hp3 : p % 3 = 1 := c.residue p hpX (by omega) (by omega)
        have hkeep := keep_of_prime (c.oddPrime p hpX).1 (c.oddPrime p hpX).2 hp3
        have hUts : U ⊆ ts.toFinset := fun u hu => List.mem_toFinset.mpr ((hts u).mpr (hU hu))
        have hpos : ∀ t ∈ ts, 1 ≤ t := fun t ht => by
          have := (Finset.mem_filter.mp ((hts t).mp ht)).1
          exact (c.oddPrime t (hKX this)).1.one_lt.le
        obtain ⟨g, hg, hgU⟩ := successors_mem hnd hpos hUts hj hshift hpD hpN hkeep
        have hchild := all_mem _ hcl p g hg
        have hK' : X.filter (· ≤ p) = insert p K := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, hKdef]
          constructor
          · rintro ⟨hxX, hxp⟩
            by_cases hxH : x ≤ H
            · exact Or.inr ⟨hxX, hxH⟩
            · left
              have := hpmin x (Finset.mem_sdiff.mpr ⟨hxX, fun h => hxH (Finset.mem_filter.mp h).2⟩)
              omega
          · rintro (rfl | ⟨hxX, hxH⟩)
            · exact ⟨hpX, le_rfl⟩
            · exact ⟨hxX, by omega⟩
        refine ih _ _ _ _ hchild (by omega) (Nat.mul_pos hden (by omega)) ?_ ?_ ?_
        · rw [hK', weight_insert hpK, ← hw, ← hpdef]
          have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
          push_cast
          field_simp
        · simp only [update]
          refine List.nodup_cons.mpr ⟨?_, hnd.filter _⟩
          intro hm
          have := (Finset.mem_filter.mp ((hts p).mp (List.mem_of_mem_filter hm))).1
          exact hpK this
        · intro t
          rw [hK', tops_insert c hKdef hpX hHp hU hshift]
          simp [update, hts, hgU]
          exact Iff.rfl
      · push Not at hex
        have hgap := c.gap K hKX N (by omega) (by simp only [horizon]; omega) (fun p hp => hex p hp)
        rw [hcard, ← hw] at hgap
        linarith

theorem root_closed : LeastSimple.root = true := by decide +kernel

theorem no_candidate (X : Finset ℕ) : ¬ Candidate X := by
  intro c
  have hK : X.filter (· ≤ 7) = {3, 5, 7} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hx7⟩
      obtain ⟨hp, h2⟩ := c.oddPrime x hx
      interval_cases x <;> simp_all <;> norm_num at hp
    · rintro (rfl | rfl | rfl)
      · exact ⟨c.seed.1, by norm_num⟩
      · exact ⟨c.seed.2.1, by norm_num⟩
      · exact ⟨c.seed.2.2.1, by norm_num⟩
  have htops : tops ({3, 5, 7} : Finset ℕ) = {5, 7} := by decide
  refine closed_sound c 64 (4 * 6 * 8) (3 * 5 * 7) [5, 7] 7 root_closed le_rfl (by norm_num) ?_
    (by decide) ?_
  · rw [hK]; simp [weight]; norm_num
  · intro t; rw [hK, htops]; simp

end SparseCard

theorem SparseCard.ancestor_solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.H1 :=
  SparseCard.H1_of_no_candidate SparseCard.no_candidate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H1_R3.H4 := by
  obtain ⟨K, hK⟩ := SparseCard.ancestor_solution
  refine ⟨K, ?_⟩
  intro n hn _ _ _
  exact hK n hn
