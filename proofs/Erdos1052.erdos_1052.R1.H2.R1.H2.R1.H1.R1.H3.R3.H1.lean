import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3
import Mathlib

-- Credit: @i-kacba
-- Uses the Graham path estimates of Adam Carter and the singleton 65537 exponent bound discussed in board note #231056.

/- Rational weight and mixed-leaf bounds for the sparse `19`-core cardinality step. -/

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
    (hk : (2:ℚ)^40 < k) (hσ : ∑ z ∈ N, 1/(z:ℚ) ≤ 1/k)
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
    {k : ℕ} (hk : 2^44 < k) (hk2 : k ≤ 2^n.factorization 2)
    (h2pf : 2 ∈ n.primeFactors) (hσ : ∑ z ∈ S, 1/(z:ℚ)^n.factorization z ≤ 1/(k:ℚ)) :
    let P := (n.primeFactors.erase 2) \ S
    2 - 1/(2:ℚ)^40 < ∏ p ∈ P, (1+1/(p:ℚ)) ∧ (∏ p ∈ P, (1+1/(p:ℚ))) < 2 := by
  classical
  let P := (n.primeFactors.erase 2) \ S
  let f := fun p : ℕ => 1/(p:ℚ)^n.factorization p
  have hsub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpr,h2,hd⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hpr,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hd,h.2.ne'⟩⟩
  have hkq : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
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
  apply weight_window (S := S) (k := k) (d := f 2) (f := f) (by exact_mod_cast hk) _ _ _ _ hid
  · dsimp [f]; positivity
  · apply one_div_le_one_div_of_le hkq
    exact_mod_cast hk2
  · intro z hz; dsimp [f]; positivity
  · exact hσ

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
    {k : ℕ} (hk : 2^40 < k) (hσ : ∑ z ∈ S, 1/(z:ℚ) ≤ 1/(k:ℚ))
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
  have hsmallmix : 2/((k:ℚ)-1) ≤ 2/(2^40:ℚ) := by
    have hh : (2:ℚ)^40+1 ≤ k := by exact_mod_cast hk
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  have hbudget := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1-2/(2^40:ℚ))
    (by linarith : 1-2/(2^40:ℚ) ≤ 1-2/((k:ℚ)-1))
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
    {k : ℕ} (hk : 2^40 < k) (hσ : ∑ z ∈ S, 1/(z:ℚ) ≤ 1/(k:ℚ)) :
    (∏ p ∈ P, (1+1/(p:ℚ))) ≤ (∏ p ∈ K, (1+1/(p:ℚ))) *
      (∏ t ∈ T, chainWeight (Y t)) / (1-(4/((2:ℚ)^41-2) + 2*10^12/(10^12-1)^2)) := by
  rw [div_eq_mul_inv]
  apply partial_weight_of_leaf_bound hP hK hY hchild huniq hattach
  intro F hFK hF
  simpa only [one_div] using leaf_tail hk hσ hF (fun p hp => hmer p (hFK hp))

/-- A horizon-dependent bound assuming every unseen leaf exceeds N. -/
theorem leaf_tail_at {L S : Finset ℕ} {N : ℕ}
    (hN : 4 ≤ N) {k : ℕ} (hk : 2^40 < k) (hσ : ∑ z ∈ S, 1/(z:ℚ) ≤ 1/(k:ℚ))
    (hL : ∀ p ∈ L, 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S)
    (hmin : ∀ p ∈ L, N < p) :
    ∏ p ∈ L, chainWeight p ≤ (((N:ℚ)+2)/((N:ℚ)-2)) / (1-2/(2^40:ℚ)) := by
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
  have hh : (2:ℚ)^40+1 ≤ k := by exact_mod_cast hk
  have hsmallmix : 2/((k:ℚ)-1) ≤ 2/(2^40:ℚ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hbudget := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1-2/(2^40:ℚ))
    (by linarith : 1-2/(2^40:ℚ) ≤ 1-2/((k:ℚ)-1))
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

/- Reduce the large singleton core to a condition on finite sets below `2^40`. -/
namespace SparseCard
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1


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
      (((N:ℚ)+2)/((N:ℚ)-2)) * (2^40/(2^40-2))

/-- Every counterexample to the claimed cardinal bound supplies a finite candidate. -/
theorem no_very_large (no_candidate : ∀ X, ¬ Candidate X)
    {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : 2^40 + 1 < z)
    (hS : ∀ p : ℕ, p ∈ ({z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : 45 ≤ padicValNat 2 n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) : False := by
  classical
  let S : Finset ℕ := {z}
  let k : ℕ := 2^40+1
  have hk : 2^40 < k := by decide
  let P := (n.primeFactors.erase 2) \ S
  let X := P.filter (fun p => p ≤ horizon)
  have hP {p} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p.Prime ∧ p ≠ 2 ∧ p ∉ S := by
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2,hpf⟩ := Finset.mem_erase.mp he
    exact ⟨hpf,Nat.prime_of_mem_primeFactors hpf,hp2,hn⟩
  have hXP : X ⊆ P := Finset.filter_subset _ _
  have hσ : ∑ t ∈ S, 1/(t:ℚ) ≤ 1/(k:ℚ) := by
    simp only [S,Finset.sum_singleton]; apply one_div_le_one_div_of_le
    · norm_num [k]
    · exact_mod_cast (show k ≤ z by dsimp [k]; omega)
  have hf := Nat.factorization_def n Nat.prime_two
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), h.2.ne'⟩
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 45 ≤ n.factorization 2 by omega)
  have hzp := (hS z).1 (Finset.mem_singleton_self z)
  have he2 := (hzp.1.pow_dvd_iff_le_factorization h.2.ne').1 hzp.2.2
  have hzsq : 2^44 + 1 ≤ z^2 := (show 2^44+1 ≤ (2^40+1)^2 by decide).trans (Nat.pow_le_pow_left hz.le 2)
  have hmass : ∑ t ∈ S, 1/(t:ℚ)^n.factorization t ≤ 1/((2:ℚ)^44+1) := by
    simp only [S, Finset.sum_singleton]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast hzsq.trans (Nat.pow_le_pow_right hzp.1.pos he2)
  have hwind := simple_weight_window (k:=2^44+1) h hS (by decide)
    (show 2^44+1 ≤ 2^n.factorization 2 by omega) h2pf (by norm_cast; exact_mod_cast hmass)
  change 2-1/(2:ℚ)^40 < weight P ∧ weight P < 2 at hwind
  have hlow {p : ℕ} (hp : p ≤ horizon+1) : p ∉ S := by
    intro hm; have heq : p=z := by simpa [S] using hm
    norm_num [horizon] at hp hz; omega
  have he : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hp := Nat.prime_of_mem_primeFactors hr
    have hp0 := hp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra ne
    exact hrS ((hS r).2 ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization h.2.ne').2 (by omega)⟩)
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
  have hres (p : ℕ) (hp : p ∈ X) (hne3 : p ≠ 3) (hne5 : p ≠ 5) : p%3=1 := by
    have h3P := hXP (hin (p:=3) (by decide) (by decide) (by decide) h3)
    have h5P := hXP (hin (p:=5) (by decide) (by decide) (by decide) h5)
    have hpp := (hP (hXP hp)).2.1
    have hnot0 : ¬ 3 ∣ p := fun hd => hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp hd).symm
    have hnot2 : ¬ 3 ∣ p+1 := fun hd => hne5 (huniq 3 h3P p (hXP hp) 5 h5P hd (by decide))
    omega
  apply no_candidate X
  refine ⟨(fun p hp => (Finset.mem_filter.mp hp).2),
    (fun p hp => ⟨(hP (hXP hp)).2.1,(hP (hXP hp)).2.2.1⟩),
    ⟨hin (by decide) (by decide) (by decide) h3,hin (by decide) (by decide) (by decide) h5,
    hin (by decide) (by decide) (by decide) h7,hin (by decide) (by decide) (by decide) h19⟩,
    hres, ?_,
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
      (C := (((N:ℚ)+2)/((N:ℚ)-2))/(1-2/(2^40:ℚ)))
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

  `L * ((N+2)/N)^|tops| * ((N+2)/(N-2)) * 2^40/(2^40-2)`.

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
    Nat.blt (num * (N + 2) ^ T * (N + 2) * 2 ^ 40 * FD) (FN * den * N ^ T * (N - 2) * (2 ^ 40 - 2))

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
      (2 ^ 40 / (2 ^ 40 - 2)) < 2 - 1 / (2 : ℚ) ^ 40 := by
  simp only [upperLt, Bool.and_eq_true] at h
  obtain ⟨h2, h⟩ := h
  have hN := blt_iff.mp h2
  have h' := blt_iff.mp h
  refine ⟨hN, ?_⟩
  simp only [FN, FD] at h'
  have hc : ((num * (N + 2) ^ T * (N + 2) * 2 ^ 40 * 2 ^ 40 : ℕ) : ℚ) <
      (((2 ^ 41 - 1) * den * N ^ T * (N - 2) * (2 ^ 40 - 2) : ℕ) : ℚ) := by exact_mod_cast h'
  have hN2 : ((N - 2 : ℕ) : ℚ) = (N : ℚ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  push_cast [hN2] at hc
  have hNq : (2 : ℚ) < N := by exact_mod_cast hN
  have hdq : (0 : ℚ) < den := by exact_mod_cast hden
  have hY : (0 : ℚ) < den * (N : ℚ) ^ T * ((N : ℚ) - 2) * (2 ^ 40 - 2) := by
    have : (0 : ℚ) < (N : ℚ) - 2 := by linarith
    positivity
  have e : (num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T * (((N : ℚ) + 2) / ((N : ℚ) - 2)) *
      (2 ^ 40 / (2 ^ 40 - 2)) =
      (num * ((N : ℚ) + 2) ^ T * ((N : ℚ) + 2) * 2 ^ 40) /
        (den * (N : ℚ) ^ T * ((N : ℚ) - 2) * (2 ^ 40 - 2)) := by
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

theorem exclude_very_large {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : 2^40 + 1 < z)
    (hS : ∀ p : ℕ, p ∈ ({z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : 45 ≤ padicValNat 2 n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) : False :=
  SparseCard.no_very_large SparseCard.no_candidate h hz hS ha h3 h5 h7 h19

/- Kernel certificate for the possible high-index Fermat factor below the singleton cutoff. -/

namespace SingletonSieve

def square (q : Nat) : Nat → Nat → Nat
  | 0, x => x % q
  | n+1, x => (square q n x)^2 % q

def avoids (q : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, x => (x+1 != q) && avoids q n (x*x % q)

def row (i : Nat) : Bool :=
  let q := 1 + 4194304*(3*i+1)
  q > 2^40+1 || q == 167772161 || avoids q 19 (square q 20 2)

def allRows : Nat → Nat → Bool
  | 0, i => row i
  | n+1, i => allRows n i && allRows n (i+2^n)

private theorem joinRows {d i : Nat} (left : allRows d i = true) (right : allRows d (i+2^d) = true) : allRows (d+1) i = true := by simp [allRows,left,right]

private theorem block0 : allRows 10 0 = true := by decide +kernel

private theorem block1 : allRows 10 1024 = true := by decide +kernel

private theorem block2 : allRows 10 2048 = true := by decide +kernel

private theorem block3 : allRows 10 3072 = true := by decide +kernel

private theorem block4 : allRows 10 4096 = true := by decide +kernel

private theorem block5 : allRows 10 5120 = true := by decide +kernel

private theorem block6 : allRows 10 6144 = true := by decide +kernel

private theorem block7 : allRows 10 7168 = true := by decide +kernel

private theorem block8 : allRows 10 8192 = true := by decide +kernel

private theorem block9 : allRows 10 9216 = true := by decide +kernel

private theorem block10 : allRows 10 10240 = true := by decide +kernel

private theorem block11 : allRows 10 11264 = true := by decide +kernel

private theorem block12 : allRows 10 12288 = true := by decide +kernel

private theorem block13 : allRows 10 13312 = true := by decide +kernel

private theorem block14 : allRows 10 14336 = true := by decide +kernel

private theorem block15 : allRows 10 15360 = true := by decide +kernel

private theorem block16 : allRows 10 16384 = true := by decide +kernel

private theorem block17 : allRows 10 17408 = true := by decide +kernel

private theorem block18 : allRows 10 18432 = true := by decide +kernel

private theorem block19 : allRows 10 19456 = true := by decide +kernel

private theorem block20 : allRows 10 20480 = true := by decide +kernel

private theorem block21 : allRows 10 21504 = true := by decide +kernel

private theorem block22 : allRows 10 22528 = true := by decide +kernel

private theorem block23 : allRows 10 23552 = true := by decide +kernel

private theorem block24 : allRows 10 24576 = true := by decide +kernel

private theorem block25 : allRows 10 25600 = true := by decide +kernel

private theorem block26 : allRows 10 26624 = true := by decide +kernel

private theorem block27 : allRows 10 27648 = true := by decide +kernel

private theorem block28 : allRows 10 28672 = true := by decide +kernel

private theorem block29 : allRows 10 29696 = true := by decide +kernel

private theorem block30 : allRows 10 30720 = true := by decide +kernel

private theorem block31 : allRows 10 31744 = true := by decide +kernel

private theorem block32 : allRows 10 32768 = true := by decide +kernel

private theorem block33 : allRows 10 33792 = true := by decide +kernel

private theorem block34 : allRows 10 34816 = true := by decide +kernel

private theorem block35 : allRows 10 35840 = true := by decide +kernel

private theorem block36 : allRows 10 36864 = true := by decide +kernel

private theorem block37 : allRows 10 37888 = true := by decide +kernel

private theorem block38 : allRows 10 38912 = true := by decide +kernel

private theorem block39 : allRows 10 39936 = true := by decide +kernel

private theorem block40 : allRows 10 40960 = true := by decide +kernel

private theorem block41 : allRows 10 41984 = true := by decide +kernel

private theorem block42 : allRows 10 43008 = true := by decide +kernel

private theorem block43 : allRows 10 44032 = true := by decide +kernel

private theorem block44 : allRows 10 45056 = true := by decide +kernel

private theorem block45 : allRows 10 46080 = true := by decide +kernel

private theorem block46 : allRows 10 47104 = true := by decide +kernel

private theorem block47 : allRows 10 48128 = true := by decide +kernel

private theorem block48 : allRows 10 49152 = true := by decide +kernel

private theorem block49 : allRows 10 50176 = true := by decide +kernel

private theorem block50 : allRows 10 51200 = true := by decide +kernel

private theorem block51 : allRows 10 52224 = true := by decide +kernel

private theorem block52 : allRows 10 53248 = true := by decide +kernel

private theorem block53 : allRows 10 54272 = true := by decide +kernel

private theorem block54 : allRows 10 55296 = true := by decide +kernel

private theorem block55 : allRows 10 56320 = true := by decide +kernel

private theorem block56 : allRows 10 57344 = true := by decide +kernel

private theorem block57 : allRows 10 58368 = true := by decide +kernel

private theorem block58 : allRows 10 59392 = true := by decide +kernel

private theorem block59 : allRows 10 60416 = true := by decide +kernel

private theorem block60 : allRows 10 61440 = true := by decide +kernel

private theorem block61 : allRows 10 62464 = true := by decide +kernel

private theorem block62 : allRows 10 63488 = true := by decide +kernel

private theorem block63 : allRows 10 64512 = true := by decide +kernel

private theorem block64 : allRows 10 65536 = true := by decide +kernel

private theorem block65 : allRows 10 66560 = true := by decide +kernel

private theorem block66 : allRows 10 67584 = true := by decide +kernel

private theorem block67 : allRows 10 68608 = true := by decide +kernel

private theorem block68 : allRows 10 69632 = true := by decide +kernel

private theorem block69 : allRows 10 70656 = true := by decide +kernel

private theorem block70 : allRows 10 71680 = true := by decide +kernel

private theorem block71 : allRows 10 72704 = true := by decide +kernel

private theorem block72 : allRows 10 73728 = true := by decide +kernel

private theorem block73 : allRows 10 74752 = true := by decide +kernel

private theorem block74 : allRows 10 75776 = true := by decide +kernel

private theorem block75 : allRows 10 76800 = true := by decide +kernel

private theorem block76 : allRows 10 77824 = true := by decide +kernel

private theorem block77 : allRows 10 78848 = true := by decide +kernel

private theorem block78 : allRows 10 79872 = true := by decide +kernel

private theorem block79 : allRows 10 80896 = true := by decide +kernel

private theorem block80 : allRows 10 81920 = true := by decide +kernel

private theorem block81 : allRows 10 82944 = true := by decide +kernel

private theorem block82 : allRows 10 83968 = true := by decide +kernel

private theorem block83 : allRows 10 84992 = true := by decide +kernel

private theorem block84 : allRows 10 86016 = true := by decide +kernel

private theorem block85 : allRows 10 87040 = true := by decide +kernel

private theorem block86 : allRows 10 88064 = true := by decide +kernel

private theorem block87 : allRows 10 89088 = true := by decide +kernel

private theorem block88 : allRows 10 90112 = true := by decide +kernel

private theorem block89 : allRows 10 91136 = true := by decide +kernel

private theorem block90 : allRows 10 92160 = true := by decide +kernel

private theorem block91 : allRows 10 93184 = true := by decide +kernel

private theorem block92 : allRows 10 94208 = true := by decide +kernel

private theorem block93 : allRows 10 95232 = true := by decide +kernel

private theorem block94 : allRows 10 96256 = true := by decide +kernel

private theorem block95 : allRows 10 97280 = true := by decide +kernel

private theorem block96 : allRows 10 98304 = true := by decide +kernel

private theorem block97 : allRows 10 99328 = true := by decide +kernel

private theorem block98 : allRows 10 100352 = true := by decide +kernel

private theorem block99 : allRows 10 101376 = true := by decide +kernel

private theorem block100 : allRows 10 102400 = true := by decide +kernel

private theorem block101 : allRows 10 103424 = true := by decide +kernel

private theorem block102 : allRows 10 104448 = true := by decide +kernel

private theorem block103 : allRows 10 105472 = true := by decide +kernel

private theorem block104 : allRows 10 106496 = true := by decide +kernel

private theorem block105 : allRows 10 107520 = true := by decide +kernel

private theorem block106 : allRows 10 108544 = true := by decide +kernel

private theorem block107 : allRows 10 109568 = true := by decide +kernel

private theorem block108 : allRows 10 110592 = true := by decide +kernel

private theorem block109 : allRows 10 111616 = true := by decide +kernel

private theorem block110 : allRows 10 112640 = true := by decide +kernel

private theorem block111 : allRows 10 113664 = true := by decide +kernel

private theorem block112 : allRows 10 114688 = true := by decide +kernel

private theorem block113 : allRows 10 115712 = true := by decide +kernel

private theorem block114 : allRows 10 116736 = true := by decide +kernel

private theorem block115 : allRows 10 117760 = true := by decide +kernel

private theorem block116 : allRows 10 118784 = true := by decide +kernel

private theorem block117 : allRows 10 119808 = true := by decide +kernel

private theorem block118 : allRows 10 120832 = true := by decide +kernel

private theorem block119 : allRows 10 121856 = true := by decide +kernel

private theorem block120 : allRows 10 122880 = true := by decide +kernel

private theorem block121 : allRows 10 123904 = true := by decide +kernel

private theorem block122 : allRows 10 124928 = true := by decide +kernel

private theorem block123 : allRows 10 125952 = true := by decide +kernel

private theorem block124 : allRows 10 126976 = true := by decide +kernel

private theorem block125 : allRows 10 128000 = true := by decide +kernel

private theorem block126 : allRows 10 129024 = true := by decide +kernel

private theorem block127 : allRows 10 130048 = true := by decide +kernel

theorem rows_ok : allRows 17 0 = true :=
  (@joinRows 16 0 (@joinRows 15 0 (@joinRows 14 0 (@joinRows 13 0 (@joinRows 12 0 (@joinRows 11 0 (@joinRows 10 0 block0 block1) (@joinRows 10 2048 block2 block3)) (@joinRows 11 4096 (@joinRows 10 4096 block4 block5) (@joinRows 10 6144 block6 block7))) (@joinRows 12 8192 (@joinRows 11 8192 (@joinRows 10 8192 block8 block9) (@joinRows 10 10240 block10 block11)) (@joinRows 11 12288 (@joinRows 10 12288 block12 block13) (@joinRows 10 14336 block14 block15)))) (@joinRows 13 16384 (@joinRows 12 16384 (@joinRows 11 16384 (@joinRows 10 16384 block16 block17) (@joinRows 10 18432 block18 block19)) (@joinRows 11 20480 (@joinRows 10 20480 block20 block21) (@joinRows 10 22528 block22 block23))) (@joinRows 12 24576 (@joinRows 11 24576 (@joinRows 10 24576 block24 block25) (@joinRows 10 26624 block26 block27)) (@joinRows 11 28672 (@joinRows 10 28672 block28 block29) (@joinRows 10 30720 block30 block31))))) (@joinRows 14 32768 (@joinRows 13 32768 (@joinRows 12 32768 (@joinRows 11 32768 (@joinRows 10 32768 block32 block33) (@joinRows 10 34816 block34 block35)) (@joinRows 11 36864 (@joinRows 10 36864 block36 block37) (@joinRows 10 38912 block38 block39))) (@joinRows 12 40960 (@joinRows 11 40960 (@joinRows 10 40960 block40 block41) (@joinRows 10 43008 block42 block43)) (@joinRows 11 45056 (@joinRows 10 45056 block44 block45) (@joinRows 10 47104 block46 block47)))) (@joinRows 13 49152 (@joinRows 12 49152 (@joinRows 11 49152 (@joinRows 10 49152 block48 block49) (@joinRows 10 51200 block50 block51)) (@joinRows 11 53248 (@joinRows 10 53248 block52 block53) (@joinRows 10 55296 block54 block55))) (@joinRows 12 57344 (@joinRows 11 57344 (@joinRows 10 57344 block56 block57) (@joinRows 10 59392 block58 block59)) (@joinRows 11 61440 (@joinRows 10 61440 block60 block61) (@joinRows 10 63488 block62 block63)))))) (@joinRows 15 65536 (@joinRows 14 65536 (@joinRows 13 65536 (@joinRows 12 65536 (@joinRows 11 65536 (@joinRows 10 65536 block64 block65) (@joinRows 10 67584 block66 block67)) (@joinRows 11 69632 (@joinRows 10 69632 block68 block69) (@joinRows 10 71680 block70 block71))) (@joinRows 12 73728 (@joinRows 11 73728 (@joinRows 10 73728 block72 block73) (@joinRows 10 75776 block74 block75)) (@joinRows 11 77824 (@joinRows 10 77824 block76 block77) (@joinRows 10 79872 block78 block79)))) (@joinRows 13 81920 (@joinRows 12 81920 (@joinRows 11 81920 (@joinRows 10 81920 block80 block81) (@joinRows 10 83968 block82 block83)) (@joinRows 11 86016 (@joinRows 10 86016 block84 block85) (@joinRows 10 88064 block86 block87))) (@joinRows 12 90112 (@joinRows 11 90112 (@joinRows 10 90112 block88 block89) (@joinRows 10 92160 block90 block91)) (@joinRows 11 94208 (@joinRows 10 94208 block92 block93) (@joinRows 10 96256 block94 block95))))) (@joinRows 14 98304 (@joinRows 13 98304 (@joinRows 12 98304 (@joinRows 11 98304 (@joinRows 10 98304 block96 block97) (@joinRows 10 100352 block98 block99)) (@joinRows 11 102400 (@joinRows 10 102400 block100 block101) (@joinRows 10 104448 block102 block103))) (@joinRows 12 106496 (@joinRows 11 106496 (@joinRows 10 106496 block104 block105) (@joinRows 10 108544 block106 block107)) (@joinRows 11 110592 (@joinRows 10 110592 block108 block109) (@joinRows 10 112640 block110 block111)))) (@joinRows 13 114688 (@joinRows 12 114688 (@joinRows 11 114688 (@joinRows 10 114688 block112 block113) (@joinRows 10 116736 block114 block115)) (@joinRows 11 118784 (@joinRows 10 118784 block116 block117) (@joinRows 10 120832 block118 block119))) (@joinRows 12 122880 (@joinRows 11 122880 (@joinRows 10 122880 block120 block121) (@joinRows 10 124928 block122 block123)) (@joinRows 11 126976 (@joinRows 10 126976 block124 block125) (@joinRows 10 129024 block126 block127)))))))

end SingletonSieve

/- Soundness of the finite Fermat-factor table. -/

namespace SingletonSieve

theorem row_ok {a j d : ℕ} (h : allRows d a = true) (hlo : a ≤ j) (hhi : j < a+2^d) : row j = true := by
  induction d generalizing a with
  | zero => have : j=a := by simp at hhi; omega
            simpa [this, allRows] using h
  | succ d ih =>
    simp only [allRows, Bool.and_eq_true] at h
    rw [pow_succ] at hhi
    by_cases hj : j<a+2^d
    · exact ih h.1 hlo hj
    · exact ih h.2 (by omega) (by omega)

theorem square_residue (q j x : ℕ) : square q j x = x^(2^j) % q := by
  induction j with
  | zero => simp [square]
  | succ j ih => rw [square, ih, ← Nat.pow_mod, ← pow_mul, pow_succ 2 j]

theorem avoids_spec {q x d : ℕ} (h : avoids q d x = true) {j : ℕ} (hj : j<d) (hx : x<q) :
    (x^(2^j))%q+1 ≠ q := by
  induction d generalizing x j with
  | zero => omega
  | succ d ih =>
    simp only [avoids, Bool.and_eq_true, bne_iff_ne] at h
    cases j with
    | zero => simpa [Nat.mod_eq_of_lt hx] using h.1
    | succ j =>
      have aux := ih h.2 (show j<d by omega) (Nat.mod_lt (x*x) (by omega))
      rw [← Nat.pow_mod,← pow_two,← pow_mul] at aux
      simpa [pow_succ',Nat.mul_comm] using aux

private theorem third_index {t : ℕ} (h : (t+1)%3=2) : 3*(t/3)+1=t := by omega

private theorem index_of_base {q t : ℕ} (hp : 1<q) (hq : q≤2^40+1)
    (ht : q-1=4194304*t) (hr : q%3=2) :
    q=1+4194304*(3*(t/3)+1) ∧ t/3<2^17 := by
  have hq' : q = 4194304*t+1 := by omega
  have hmod : (t+1)%3=2 := by
    rw [hq', Nat.add_mod, Nat.mul_mod] at hr
    simpa only [show 4194304%3=1 by decide, show 1%3=1 by decide,one_mul, Nat.mod_add_mod] using hr
  have ht' := third_index hmod
  constructor
  · rw [ht', Nat.add_comm]; exact hq'
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0<3)).2
    apply Nat.lt_of_mul_lt_mul_left (a:=4194304)
    rw [←Nat.succ_lt_succ_iff]
    change 4194304*t+1 < 4194304*(2^17*3)+1
    rw [←hq']
    exact lt_of_le_of_lt hq (by decide)

theorem only_base {q s : ℕ} (hmax : q ≤ 2^40+1) (hpos : 1<q)
    (hstep : 4194304 ∣ q-1) (h3 : q%3=2) (hs : 20 ≤ s) (hs' : s ≤ 38)
    (hd : q ∣ Nat.fermatNumber s) : q=167772161 := by
  obtain ⟨t, ht⟩ := hstep
  let i := t/3
  obtain ⟨heq,hi⟩ := index_of_base hpos hmax ht h3
  have hr := row_ok rows_ok (Nat.zero_le i) hi
  clear ht h3
  by_contra hn
  change q = 1+4194304*(3*i+1) at heq
  unfold row at hr
  rw [← heq] at hr
  have havoid : avoids q 19 (square q 20 2) = true := by
    have hx : ¬1099511627777 < q := not_lt.mpr hmax
    simpa [hn, hx] using hr
  have hx : square q 20 2 < q := by rw [square_residue]; exact Nat.mod_lt _ (by omega)
  have hj := avoids_spec havoid (show s-20<19 by omega) hx
  rw [square_residue,← Nat.pow_mod,← pow_mul,← pow_add,show 20+(s-20)=s by omega] at hj
  change q ∣ 2^(2^s)+1 at hd
  have hm := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod] at hm
  have hlt := Nat.mod_lt (2^(2^s)) (show 0<q by omega)
  rw [Nat.mod_eq_of_lt (show 1<q from hpos)] at hm
  rw [Nat.mod_eq_of_lt (show 2^(2^s)%q + 1 < q by omega)] at hm
  omega

end SingletonSieve

/- Reduction of the exact step to two fixed prime bases. -/

namespace SingletonStep
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem reduce_to_two (cutoff : ℕ)
    (exclude : ∀ n z : ℕ, (z=65537 ∨ z=167772161) → Erdos1052.IsUnitaryPerfect n →
      (∀ p : ℕ, p ∈ ({z} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → cutoff ≤ padicValNat 2 n →
      Even (n.factorization z) → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 607 ∣ n →
      (∀ p : ℕ, p.Prime → p ∣ n → p < 152 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31) → False) : H1 := by
  refine ⟨max 45 cutoff, ?_⟩
  intro n hn _ S hS hadm hprod _ h3 h5 h7 h19 hN _ _ h31 hsmall h607 hcard hcases
  by_contra! hgt
  have ha : 45 ≤ padicValNat 2 n := by omega
  have hcut : cutoff ≤ padicValNat 2 n := by omega
  obtain ⟨⟨z,hz,_,hmod⟩,heven⟩ := hN S (fun _ h => h) (fun t ht => ⟨((hS t).1 ht).1,hadm t ht⟩) hprod
  have hsing : S={z} := by
    ext p; simp only [Finset.mem_singleton]
    exact ⟨fun hp => Finset.card_le_one_iff.mp hcard hp hz, fun h => h ▸ hz⟩
  have he := heven z hz hmod
  have hpr := ((hS z).1 hz).1
  by_cases hmax : 2^40+1 < z
  · exact exclude_very_large hn hmax (hsing ▸ hS) ha h3 h5 h7 h19
  apply exclude n z _ hn (hsing ▸ hS) hcut he h3 h5 h7 h19 h31 h607 hsmall
  rcases hcases with ⟨_,hs⟩ | ⟨hhigh,hcong⟩
  · left; simpa [hs] using hz
  right
  obtain ⟨s,t,ht,hae⟩ := Nat.exists_eq_two_pow_mul_odd (show padicValNat 2 n ≠ 0 by omega)
  have hd20 : 2^20 ∣ 2^s := (ht.coprime_two_left.pow_left 20).dvd_of_dvd_mul_right (hae ▸ hhigh)
  have hs : 20 ≤ s := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).1 hd20
  have hs2 : 1 < s := by omega
  obtain ⟨P,hseed,_,hthree,_,_⟩ := prime_support hn hS hadm hprod
    (dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)) h5 h19 hsmall
  obtain ⟨p,hp,hd,hp3⟩ := exists_prime_mod3 _ (fermat_two_mod_three (by omega : 1 ≤ s))
  have hbig := fermat_factor_large hs2 hp hd
  have hpS : p ∈ S := by
    by_contra hh
    have hm := hseed p hp (by omega) (hd.trans (fermat_dvd_seed hae ht)) hh
    exact hbig.ne' (hthree p hm (by omega))
  have hpz := Finset.card_le_one_iff.mp hcard hpS hz
  subst p
  obtain ⟨b,hb⟩ := Nat.fermat_primeFactors_one_lt s z hs2 hp hd
  have hbpos : 1 ≤ b := by
    by_contra! h
    have hb0 : b=0 := by omega
    have hz1 : z=1 := by simpa [hb0] using hb
    exact hp.ne_one hz1
  have hpow := Nat.mul_le_mul_right (2^(s+2)) hbpos
  have hs' : s ≤ 38 := by
    by_contra! h
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (show 41 ≤ s+2 by omega)
    simp only [one_mul] at hpow
    omega
  exact SingletonSieve.only_base (by omega) hpr.one_lt (hcong z hz) hmod hs hs' hd

end SingletonStep

/- Fixed-base consequences of the exact singleton hypotheses. -/

namespace FixedSupport
open SparseCard
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def bits (q : ℕ) : ℕ := if q=65537 then 75 else 53
def seed : Finset ℕ := {3,5,7,19,31,607}

structure Data (q : ℕ) (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠q
  seed_mem : seed ⊆ P
  small : ∀ p ∈ P, p < 152 → p ∈ seed
  residue : ∀ p ∈ P, p ≠ 3 → p ≠ 5 → p%3=1
  closed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r≠2 → r≠q → r ∣ p+1 → r ∈ P ∧ ¬ r*r ∣ p+1
  unique : ∀ t ∈ P, ∀ p ∈ P, ∀ u ∈ P, t ∣ p+1 → t ∣ u+1 → p=u
  window : 2-1/(2:ℚ)^(bits q) < weight P ∧ weight P < 2

private theorem window_of_bounds {P d w D W b : ℚ}
    (hd : 0<d) (hw : 0<w) (hD : d ≤ D) (hW : w ≤ W)
    (hfloor : (2-b)*((1+D)*(1+W)) < 2) (hid : ((1+d)*(1+w))*P=2) :
    2-b<P ∧ P<2 := by
  have hp : 0<P := pos_of_mul_pos_right (by rw [hid]; norm_num) (by positivity)
  have hc : (1+d)*(1+w) ≤ (1+D)*(1+W) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hweight := mul_le_mul_of_nonneg_right hc hp.le
  have hc1 : 1 < (1+d)*(1+w) := by nlinarith [mul_pos hd hw]
  rw [hid] at hweight
  constructor
  · have := lt_of_lt_of_le hfloor hweight
    rw [mul_comm _ P] at this
    exact lt_of_mul_lt_mul_right this (by nlinarith : 0 ≤ (1+D)*(1+W))
  · nlinarith [mul_lt_mul_of_pos_right hc1 hp]

private theorem exponent_ge_two {x : ℕ} (h : 0<x) (h1 : x≠1) : 2≤x := by omega
private theorem mod_three {x : ℕ} (h : ¬3 ∣ x) (h' : ¬3 ∣ x+1) : x%3=1 := by omega
private theorem even_low {x : ℕ} (h : Even x) (h2 : 2≤x) (h6 : x<6) : x=2 ∨ x=4 := by
  obtain ⟨u,hu⟩ := h
  omega

theorem extract {n q : ℕ} (hq : q=65537 ∨ q=167772161) (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p ∈ ({q} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : 100 ≤ padicValNat 2 n) (hev : Even (n.factorization q))
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n) (h607 : 607 ∣ n)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 152 → p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31) :
    ∃ P, Data q P := by
  classical
  let S : Finset ℕ := {q}
  let P := (n.primeFactors.erase 2) \ S
  have hqprops := (hS q).1 (Finset.mem_singleton_self q)
  have hqmem := Nat.mem_primeFactors.mpr ⟨hqprops.1,(dvd_pow_self q two_ne_zero).trans hqprops.2.2,h.2.ne'⟩
  have he2 := (hqprops.1.pow_dvd_iff_le_factorization h.2.ne').1 hqprops.2.2
  have ha' : 100 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (ne_of_gt ((by decide : 0<100).trans_le ha'))
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,h.2.ne'⟩
  have mem {p} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p.Prime ∧ p≠2 ∧ p≠q := by
    obtain ⟨he,hs⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp2,hp'⟩ := Finset.mem_erase.mp he
    exact ⟨hp',Nat.prime_of_mem_primeFactors hp',hp2,by simpa [S] using hs⟩
  have hin (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hp2,Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,by simpa [S] using hpq⟩
  have he : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrS
    have hp := Nat.prime_of_mem_primeFactors hr
    have hp0 := hp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra ne
    exact hrS ((hS r).2 ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization h.2.ne').2 (exponent_ge_two hp0 ne)⟩)
  have hqer : q ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hqprops.2.1,hqmem⟩
  have hbal := kernel_balance h h2 he
  have hPS : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S) = P := by ext p; simp [P]
  have hSS : (n.primeFactors.erase 2).filter (fun r => r ∈ S) = {q} := by
    ext r; simp only [S,Finset.mem_filter,Finset.mem_singleton]
    exact ⟨And.right, fun hr => ⟨hr ▸ hqer,hr⟩⟩
  rw [hPS,hSS,Finset.prod_singleton,Finset.prod_singleton] at hbal
  have hK : ∀ c : ℕ, c.Prime → c ∣ q^n.factorization q → c ∈ S := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hqprops.1).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨hc,_,hu,_,_,hsq,hseed,hcoll⟩ := facts (fun p (hp : p ∈ P) => ⟨(mem hp).2.1,(mem hp).2.2.1⟩) hK hbal
  have huniq : ∀ t ∈ P, ∀ p ∈ P, ∀ u ∈ P, t ∣ p+1 → t ∣ u+1 → p=u :=
    fun t ht => hu t (mem ht).2.1 (mem ht).2.2.1 (by simpa [S] using (mem ht).2.2.2)
  have hlarge : 607<q := by rcases hq with rfl | rfl <;> decide
  have hseeds : seed ⊆ P := by
    intro t ht
    simp only [seed,Finset.mem_insert,Finset.mem_singleton] at ht
    have hs {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hle : p ≤ 607) (hd : p ∣ n) : p ∈ P :=
      hin p hp hp2 (ne_of_lt (lt_of_le_of_lt hle hlarge)) hd
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hs (by decide) (by decide) (by decide) h3
    · exact hs (by decide) (by decide) (by decide) h5
    · exact hs (by decide) (by decide) (by decide) h7
    · exact hs (by decide) (by decide) (by decide) h19
    · exact hs (by decide) (by decide) (by decide) h31
    · exact hs (by norm_num1) (by decide) (by decide) h607
  have hres (p : ℕ) (hp : p ∈ P) (hn3 : p≠3) (hn5 : p≠5) : p%3=1 := by
    have hnot0 : ¬ 3 ∣ p := fun hd => hn3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (mem hp).2.1).mp hd).symm
    have hnot2 : ¬ 3 ∣ p+1 := fun hd => hn5 (huniq 3 (hseeds (by decide)) p hp 5 (hseeds (by decide)) hd (by decide))
    exact mod_three hnot0 hnot2
  refine ⟨P,fun p hp => (mem hp).2,hseeds,?_,hres,?_,huniq,?_⟩
  · intro p hp hl
    rcases hsmall p (mem hp).2.1 (Nat.dvd_of_mem_primeFactors (mem hp).1) hl with hh|rfl|rfl|rfl|rfl|rfl
    · exact ((mem hp).2.2.1 hh).elim
    all_goals decide
  · intro p hp r hr hr2 hrq hd
    have hrS : r ∉ S := by simpa [S] using hrq
    exact ⟨hc r hr hr2 hrS p hp hd,hsq r hr hr2 hrS p hp⟩
  · let f := fun p : ℕ => 1/(p:ℚ)^n.factorization p
    have hid := SparseCard.abundancy_identity h
    change (∏ p ∈ n.primeFactors, (1+f p))=2 at hid
    have hsub : S ⊆ n.primeFactors.erase 2 := by simpa [S] using hqer
    rw [← Finset.mul_prod_erase _ _ h2mem, ← Finset.prod_sdiff hsub] at hid
    have hwt : (∏ p ∈ P, (1+f p)) = weight P := by
      refine Finset.prod_congr rfl (fun p hp => ?_)
      simp [f,he p (mem hp).1 (mem hp).2.2.1 (Finset.mem_sdiff.mp hp).2]
    change (1+f 2)*((∏ p ∈ P,(1+f p))*∏ z ∈ ({q}:Finset ℕ),(1+f z))=2 at hid
    rw [Finset.prod_singleton,hwt,mul_comm (weight P),←mul_assoc] at hid
    have hd (p : ℕ) (hp : 0<p) (k : ℕ) (hk : k≤n.factorization p) : f p ≤ 1/(p:ℚ)^k := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.pow_le_pow_right hp hk
    rcases hq with rfl|rfl
    · have h6 : 6 ≤ n.factorization 65537 := by
        by_contra! hl
        rcases even_low hev he2 hl with hh|hh
        · have hdiv : 5 ∣ 1+65537^n.factorization 65537 := by rw [hh]; decide
          exact hcoll 5 (by decide) (by decide) (by decide) hdiv 19 (hseeds (by decide)) (by decide)
        · have hdiv : 17 ∣ 1+65537^n.factorization 65537 := by rw [hh]; decide
          have hm := hseed 17 (by decide) (by decide) (by decide) hdiv
          have hh' := hsmall 17 (by decide) (Nat.dvd_of_mem_primeFactors (mem hm).1) (by decide)
          norm_num at hh'
      apply window_of_bounds (d:=f 2) (w:=f 65537) (by dsimp [f]; positivity)
        (by dsimp [f]; positivity) (hd 2 (by decide) 100 ha') (hd 65537 (by decide) 6 h6) _ hid
      norm_num [bits]
    · apply window_of_bounds (d:=f 2) (w:=f 167772161) (by dsimp [f]; positivity)
        (by dsimp [f]; positivity) (hd 2 (by decide) 100 ha') (hd 167772161 (by decide) 2 he2) _ hid
      norm_num [bits]

end FixedSupport

/- Shift factorization and the partial-product bound for both fixed bases. -/

namespace FixedSupport
open SparseCard
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem Data.least_shift {q p : ℕ} {X K : Finset ℕ} (c : Data q X)
    (hK : K ⊆ X) (hp : p ∈ X \ K) (hmin : ∀ t ∈ X \ K, p ≤ t) :
    ∃ j v : ℕ, 1 ≤ j ∧ ∃ U ⊆ tops K, p+1=2^j*q^v*∏ t ∈ U,t := by
  classical
  let n := p+1
  have hpx := (Finset.mem_sdiff.mp hp).1
  have hpo := c.prime p hpx
  have hn : n≠0 := by dsimp [n]; omega
  have h2d : 2 ∣ n := even_iff_two_dvd.mp ((hpo.1.odd_of_ne_two hpo.2.1).add_one)
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2d,hn⟩
  let A := n.primeFactors.erase 2
  let U := A.erase q
  have ht {t} (hm : t ∈ U) : t ∈ tops K ∧ n.factorization t = 1 := by
    obtain ⟨htq,hA⟩ := Finset.mem_erase.mp hm
    obtain ⟨ht2,hpf⟩ := Finset.mem_erase.mp hA
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hd := Nat.dvd_of_mem_primeFactors hpf
    obtain ⟨htX,hsq⟩ := c.closed p hpx t hpr ht2 htq hd
    have hh := two_mul_le hpr ht2 hpo.1 hpo.2.1 hd
    have htK : t ∈ K := by
      by_contra hnot
      have := hmin t (Finset.mem_sdiff.mpr ⟨htX,hnot⟩)
      have := hpr.two_le
      omega
    refine ⟨Finset.mem_filter.mpr ⟨htK,fun u hu hdu =>
      (Finset.mem_sdiff.mp hp).2 ((c.unique t htX p hpx u (hK hu) hd hdu).symm ▸ hu)⟩,?_⟩
    have hpos := hpr.factorization_pos_of_dvd hn hd
    have hsq' : ¬t^2 ∣ n := by simpa only [pow_two] using hsq
    have hlt : ¬2 ≤ n.factorization t := fun h => hsq' ((hpr.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  have hprod : (∏ t ∈ U,t^n.factorization t) = ∏ t ∈ U,t :=
    Finset.prod_congr rfl (fun t hm => by rw [(ht hm).2,pow_one])
  have hself := prod_primeFactors_pow_self hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hself
  change 2^n.factorization 2 * (∏ t ∈ A,t^n.factorization t) = n at hself
  by_cases hqA : q ∈ A
  · refine ⟨_,n.factorization q,Nat.prime_two.factorization_pos_of_dvd hn h2d,U,fun t hm => (ht hm).1,?_⟩
    rw [←Finset.mul_prod_erase _ _ hqA] at hself
    change 2^n.factorization 2 * (q^n.factorization q * ∏ t ∈ U,t^n.factorization t) = n at hself
    simpa only [←mul_assoc,hprod] using hself.symm
  · refine ⟨_,0,Nat.prime_two.factorization_pos_of_dvd hn h2d,U,fun t hm => (ht hm).1,?_⟩
    have hu : U=A := Finset.erase_eq_of_notMem hqA
    rw [←hu,hprod] at hself
    simpa using hself.symm

theorem Data.gap_of_tail {q : ℕ} {P K : Finset ℕ} (c : Data q P) (hK : K ⊆ P)
    {N : ℕ} (hN : 4 ≤ N) (hmiss : ∀ p ∈ P \ K, N < p) {C : ℚ}
    (tail : ∀ F : Finset ℕ, (∀ p ∈ F, N<p) →
      (∀ p ∈ F, 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r≠2 → r ∣ p+1 → r=q) →
      (∏ p ∈ F, chainWeight p) ≤ C) :
    2-1/(2:ℚ)^(bits q) < weight K * (((N:ℚ)+2)/N)^(tops K).card * C := by
  have hbound := partial_weight_of_leaf_bound (S:=({q}:Finset ℕ)) (T:=tops K) (Y:=fun _ => N+1)
    (C:=C) (fun p (hp : p ∈ P) => ⟨(c.prime p hp).1,(c.prime p hp).2.1⟩)
    hK (fun _ _ => by omega)
    (fun p hp r hr hr2 hrq hd => (c.closed p hp r hr hr2 (by simpa using hrq) hd).1)
    c.unique
    (fun p hp t ht hd => by
      obtain ⟨hpP,hpK⟩ := Finset.mem_sdiff.mp hp
      exact ⟨Finset.mem_filter.mpr ⟨ht,fun u hu hdu =>
        hpK ((c.unique t (hK ht) p hpP u (hK hu) hd hdu).symm ▸ hu)⟩,hmiss p hp⟩)
    (fun F hF hleaf => tail F (fun p hp => hmiss p (hF hp))
      (fun p hp => ⟨(hleaf p hp).1,fun r hr hr2 hd => Finset.mem_singleton.mp ((hleaf p hp).2 r hr hr2 hd)⟩))
  have chain : chainWeight (N+1) = ((N:ℚ)+2)/N := by simp [chainWeight]; ring
  rw [chain,Finset.prod_const] at hbound
  exact c.window.1.trans_le hbound

end FixedSupport
namespace FixedSupport

/-- Seeding the search with 607 before reaching that prime in numerical order is valid. -/
theorem seed_closed {p r : ℕ} (hp : p ∈ seed) (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : r ∣ p+1) : r ∈ seed := by
  have reduce {a k u : ℕ} (hk : a=2^k*u) (hu : u.Prime) (ha : r ∣ a) : r=u := by
    rw [hk] at ha
    rcases hr.dvd_mul.mp ha with hx | hx
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hx))).elim
    · exact (Nat.prime_dvd_prime_iff_eq hr hu).mp hx
  have pure {a k : ℕ} (hk : a=2^k) (ha : r ∣ a) : False := by
    rw [hk] at ha
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow ha))
  simp only [seed,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (pure (k:=2) rfl hd).elim
  · have hh := reduce (k:=1) (u:=3) rfl (by decide) hd
    subst r; decide
  · exact (pure (k:=3) rfl hd).elim
  · have hh := reduce (k:=2) (u:=5) rfl (by decide) hd
    subst r; decide
  · exact (pure (k:=5) rfl hd).elim
  · have hh := reduce (k:=5) (u:=19) rfl (by decide) hd
    subst r; decide

theorem seed_tops : SparseCard.tops seed = {7,31,607} := by decide +kernel

theorem Data.seed_union {q : ℕ} {X : Finset ℕ} (c : Data q X) :
    seed ∪ X.filter (· ≤ 151) = seed := by
  apply Finset.union_eq_left.mpr
  intro p hp
  obtain ⟨hx,hle⟩ := Finset.mem_filter.mp hp
  exact c.small p hx (by omega)

end FixedSupport

/- The two remaining certificates needed by the exact singleton step. -/
namespace FixedSupport
open SparseCard
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3 (H1)

def tailBound (q N : ℕ) : ℚ :=
  (((N:ℚ)+2)/((N:ℚ)-2))^8 * (((q:ℚ)^8+2)/((q:ℚ)^8-4))

def LeafBound (q : ℕ) : Prop := ∀ N : ℕ, 4≤N → N≤2^110 → ∀ F : Finset ℕ,
  (∀ p ∈ F, N<p) →
  (∀ p ∈ F, 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r≠2 → r ∣ p+1 → r=q) →
  (∏ p ∈ F, chainWeight p) ≤ tailBound q N

def Gap (q : ℕ) (X : Finset ℕ) : Prop := ∀ K ⊆ X, ∀ N : ℕ, 4≤N → N≤2^110 →
  (∀ p ∈ X \ K, N<p) →
  2-1/(2:ℚ)^(bits q) < weight K * (((N:ℚ)+2)/N)^(tops K).card * tailBound q N

theorem H1_of_certificates
    (leaf : ∀ q : ℕ, (q=65537 ∨ q=167772161) → LeafBound q)
    (finite : ∀ q : ℕ, (q=65537 ∨ q=167772161) → ∀ X : Finset ℕ, Data q X → Gap q X → False) : H1 := by
  apply SingletonStep.reduce_to_two 100
  intro n q hq hn hs ha he h3 h5 h7 h19 h31 h607 hsmall
  obtain ⟨X,c⟩ := extract hq hn hs ha he h3 h5 h7 h19 h31 h607 hsmall
  apply finite q hq X c
  intro K hK N h4 hN hmiss
  exact c.gap_of_tail hK h4 hmiss (leaf q hq N h4 hN)

end FixedSupport

/- Fixed-singleton leaf bound.

A leaf for the single repeated prime `q` is a prime `p` with `p + 1 = 2^h q^v`, `h ≥ 1`. For a finite
set `F` of such numbers above `N`:

  `∏ p ∈ F, chainWeight p ≤ ((N+2)/(N-2))^8 * (q^8+2)/(q^8-4)`.

* `v ≤ 7`: for fixed `v` the shifts `2^h q^v` at least double, so Graham's `tail_bound` gives
  `(N+2)/(N-2)` per value of `v`.
* `v ≥ 8`: `chainWeight p = 1/(1 - 2/(p+1))`, `∏ (1 - g) ≥ 1 - ∑ g`, and
  `∑ 2/(2^h q^v) ≤ 2/(q^7 (q-1))` over the box `h ≥ 1`, `v ≥ 8`; then
  `1/(1 - 2/(q^7 (q-1))) ≤ (q^8+2)/(q^8-4)` for `q ≥ 2`.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (tail_bound)

namespace FixedLeaf

open SparseCard

/-- Leaf form: if `2 ∣ p+1` and every odd prime factor of `p+1` is `q`, then `p+1 = 2^h q^v`, `h ≥ 1`. -/
theorem leaf_form_exists {p q : ℕ} (h2 : 2 ∣ p+1)
    (hq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r = q) :
    ∃ h v : ℕ, 1 ≤ h ∧ p+1 = 2^h * q^v := by
  have hm : p+1 ≠ 0 := by omega
  set c := ordCompl[2] (p+1) with hc
  have he : 2^(p+1).factorization 2 * c = p+1 := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at he; omega
  have hcq : c = q ^ c.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hc0
    intro d hd hdc
    have hd2 : d ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two hm hdc
    exact hq d hd hd2 (hdc.trans (Dvd.intro_left _ he))
  refine ⟨(p+1).factorization 2, c.primeFactorsList.length,
    (Nat.prime_two.dvd_iff_one_le_factorization hm).mp h2, ?_⟩
  rw [← hcq, he]

theorem factorization_two_pow_mul {q h v : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (2^h * q^v).factorization 2 = h ∧ (2^h * q^v).factorization q = v := by
  have h2 : (2:ℕ)^h ≠ 0 := by positivity
  have hq0 : q^v ≠ 0 := pow_ne_zero _ hq.ne_zero
  rw [Nat.factorization_mul h2 hq0, Nat.factorization_pow, Nat.factorization_pow,
    Nat.prime_two.factorization, hq.factorization]
  simp [hq2, Ne.symm hq2]

/-- Canonical leaf form with the exponents read off the factorization. -/
theorem leaf_form {p q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h2 : 2 ∣ p+1)
    (hr : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r = q) :
    1 ≤ (p+1).factorization 2 ∧
      p+1 = 2^(p+1).factorization 2 * q^(p+1).factorization q := by
  obtain ⟨h, v, h1, e⟩ := leaf_form_exists h2 hr
  obtain ⟨f2, fq⟩ := factorization_two_pow_mul (h := h) (v := v) hq hq2
  rw [e, f2, fq]
  exact ⟨h1, rfl⟩

/-- The leaf hypothesis on a single number, as in `FixedSupport.LeafBound`. -/
abbrev IsLeaf (q p : ℕ) : Prop := 2 ∣ p+1 ∧ ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r = q

/-- Equal `q`-exponent and `p < p'` force `2 p + 1 ≤ p'` (the shifts double). -/
theorem fiber_double {q p p' : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hp : IsLeaf q p) (hp' : IsLeaf q p')
    (hv : (p+1).factorization q = (p'+1).factorization q) (hlt : p < p') : 2*p+1 ≤ p' := by
  obtain ⟨_, e⟩ := leaf_form hq hq2 hp.1 hp.2
  obtain ⟨_, e'⟩ := leaf_form hq hq2 hp'.1 hp'.2
  rw [hv] at e
  set Q := q ^ (p'+1).factorization q
  set h := (p+1).factorization 2
  set h' := (p'+1).factorization 2
  have hQ : 0 < Q := pow_pos hq.pos _
  have hhh : h < h' := by
    by_contra hge
    rw [not_lt] at hge
    have h1 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by norm_num : 0 < 2) hge)
    omega
  have h2 := Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by norm_num : 0 < 2) hhh)
  have h3 : 2*(p+1) ≤ p'+1 := by
    calc 2*(p+1) = 2^(h+1) * Q := by rw [e, pow_succ]; ring
      _ ≤ 2^h' * Q := h2
      _ = p'+1 := e'.symm
  omega

theorem chainWeight_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ chainWeight p := by
  have : (1:ℚ) ≤ p := by exact_mod_cast hp
  exact div_nonneg (by positivity) (by linarith)

/-- Leaves with `q`-exponent at most `7`: one Graham tail per exponent. -/
theorem low_bound {q N : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hN : 4 ≤ N) {F : Finset ℕ}
    (hmin : ∀ p ∈ F, N < p) (hform : ∀ p ∈ F, IsLeaf q p)
    (hlow : ∀ p ∈ F, (p+1).factorization q < 8) :
    ∏ p ∈ F, chainWeight p ≤ (((N:ℚ)+2)/((N:ℚ)-2))^8 := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun p => (p+1).factorization q)
    (t := Finset.range 8) (fun p hp => Finset.mem_range.mpr (hlow p hp))]
  calc _ ≤ ∏ v ∈ Finset.range 8, (((N:ℚ)+2)/((N:ℚ)-2)) := by
        apply Finset.prod_le_prod
        · intro v _
          exact Finset.prod_nonneg (fun p hp =>
            chainWeight_nonneg (by have := hmin p (Finset.mem_filter.mp hp).1; omega))
        · intro v _
          set G := F.filter (fun p => (p+1).factorization q = v)
          have hG (p) (hp : p ∈ G) := Finset.mem_filter.mp hp
          have h := tail_bound G.card G (N+1) rfl (by omega)
            (fun p hp => hmin p (hG p hp).1)
            (fun p hp p' hp' hlt => fiber_double hq hq2 (hform p (hG p hp).1) (hform p' (hG p' hp').1)
              ((hG p hp).2.trans (hG p' hp').2.symm) hlt)
          have eq : (((N+1:ℕ):ℚ)+1)/(((N+1:ℕ):ℚ)-3) = ((N:ℚ)+2)/((N:ℚ)-2) := by
            push_cast; ring
          rw [eq] at h
          exact h
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

theorem one_div_one_sub_two_div {D : ℚ} (hD : 2 < D) : 1/(1 - 2/D) = D/(D-2) := by
  have h0 : D ≠ 0 := by intro h; rw [h] at hD; norm_num at hD
  rw [show 1 - 2/D = (D-2)/D by field_simp, one_div_div]

/-- Leaves with `q`-exponent at least `8`: a geometric bound over the exponent box. -/
theorem high_bound {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) {F : Finset ℕ}
    (hform : ∀ p ∈ F, IsLeaf q p) (hhigh : ∀ p ∈ F, 8 ≤ (p+1).factorization q) :
    ∏ p ∈ F, chainWeight p ≤ ((q:ℚ)^8+2)/((q:ℚ)^8-4) := by
  classical
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hx : (3:ℚ) ≤ (q:ℚ) := by exact_mod_cast hq3
  have hle (p) (hp : p ∈ F) := leaf_form hq hq2 (hform p hp).1 (hform p hp).2
  have hcast (p) (hp : p ∈ F) :
      ((p:ℚ)+1) = 2^((p+1).factorization 2) * (q:ℚ)^((p+1).factorization q) := by
    have := congrArg (fun n : ℕ => (n:ℚ)) (hle p hp).2
    push_cast at this
    exact this
  have hp2 (p) (hp : p ∈ F) : 2 ≤ p := by
    obtain ⟨h1, h⟩ := hle p hp
    have a1 : 2 ≤ 2^((p+1).factorization 2) :=
      (show 2 = 2^1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) h1
    have a2 : 2 ≤ q^((p+1).factorization q) :=
      hq.two_le.trans (Nat.le_self_pow (by have := hhigh p hp; omega) q)
    have a3 := Nat.mul_le_mul a1 a2
    omega
  let g := fun p : ℕ => (2:ℚ)/((p:ℚ)+1)
  have hg (p) (hp : p ∈ F) : 0 ≤ g p ∧ g p ≤ 1 := by
    have : (2:ℚ) ≤ p := by exact_mod_cast hp2 p hp
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have hchain (p) (hp : p ∈ F) : chainWeight p = 1/(1 - g p) := by
    have : (2:ℚ) ≤ p := by exact_mod_cast hp2 p hp
    simp only [chainWeight, g]
    rw [one_div_one_sub_two_div (by linarith)]
    congr 1
    ring
  -- the sum of the weights, over the exponent box
  set M := F.sup id
  let w := fun t : ℕ × ℕ => 2 * (1/2:ℚ)^t.1 * (1/(q:ℚ))^t.2
  let φ := fun p : ℕ => ((p+1).factorization 2, (p+1).factorization q)
  have hgw (p) (hp : p ∈ F) : g p = w (φ p) := by
    simp only [g, w, φ]
    rw [hcast p hp, one_div_pow, one_div_pow]
    have : (q:ℚ) ≠ 0 := by positivity
    field_simp
  have hinj : Set.InjOn φ F := by
    intro p hp p' hp' he
    have h := (hle p hp).2
    have h' := (hle p' hp').2
    simp only [φ, Prod.mk.injEq] at he
    have : p+1 = p'+1 := by rw [h, h', he.1, he.2]
    omega
  have hbox : F.image φ ⊆ (Finset.Ico 1 (M+1)) ×ˢ (Finset.Ico 8 (M+1)) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    have hpM : p ≤ M := Finset.le_sup (f := id) hp
    have h := (hle p hp).2
    have hqv : 1 ≤ q^((p+1).factorization q) := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hq.ne_zero)
    have h2v : 1 ≤ 2^((p+1).factorization 2) := Nat.one_le_two_pow
    have ha : 2^((p+1).factorization 2) ≤ p+1 := by
      calc _ ≤ 2^((p+1).factorization 2) * q^((p+1).factorization q) := Nat.le_mul_of_pos_right _ hqv
        _ = p+1 := h.symm
    have hb : q^((p+1).factorization q) ≤ p+1 := by
      calc _ ≤ 2^((p+1).factorization 2) * q^((p+1).factorization q) := Nat.le_mul_of_pos_left _ h2v
        _ = p+1 := h.symm
    have ha' : (p+1).factorization 2 < 2^((p+1).factorization 2) := Nat.lt_two_pow_self
    have hb' : (p+1).factorization q < q^((p+1).factorization q) := Nat.lt_pow_self hq.one_lt
    simp only [Finset.mem_product, Finset.mem_Ico, φ]
    exact ⟨⟨(hle p hp).1, by omega⟩, ⟨hhigh p hp, by omega⟩⟩
  have hxm : (0:ℚ) < (q:ℚ) - 1 := by linarith
  have hD : (0:ℚ) < (q:ℚ)^7 * ((q:ℚ)-1) := mul_pos (by positivity) hxm
  have hsum : ∑ p ∈ F, g p ≤ 2/((q:ℚ)^7*((q:ℚ)-1)) := by
    have hx0 : (0:ℚ) ≤ 1/(q:ℚ) := by positivity
    have hx1 : 1/(q:ℚ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    calc ∑ p ∈ F, g p = ∑ p ∈ F, w (φ p) := Finset.sum_congr rfl hgw
      _ = ∑ t ∈ F.image φ, w t := (Finset.sum_image hinj).symm
      _ ≤ ∑ t ∈ (Finset.Ico 1 (M+1)) ×ˢ (Finset.Ico 8 (M+1)), w t :=
          Finset.sum_le_sum_of_subset_of_nonneg hbox (fun t _ _ => by simp only [w]; positivity)
      _ = 2 * ((∑ h ∈ Finset.Ico 1 (M+1), (1/2:ℚ)^h) * (∑ v ∈ Finset.Ico 8 (M+1), (1/(q:ℚ))^v)) := by
          rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_product]
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          simp only [w]
          ring
      _ ≤ 2 * (((1/2:ℚ)^1/(1-1/2)) * ((1/(q:ℚ))^8/(1-1/(q:ℚ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))
            (geom_sum_Ico_le_of_lt_one hx0 hx1)
            (Finset.sum_nonneg (fun v _ => by positivity)) (by norm_num)
      _ = 2/((q:ℚ)^7*((q:ℚ)-1)) := by
          have : (q:ℚ) ≠ 0 := by positivity
          have : (q:ℚ) - 1 ≠ 0 := hxm.ne'
          field_simp
          ring
  have h7 : (3:ℚ)^7 ≤ (q:ℚ)^7 := pow_le_pow_left₀ (by norm_num) hx 7
  have hX : 2/((q:ℚ)^7*((q:ℚ)-1)) < 1 := by
    rw [div_lt_one hD]
    nlinarith
  have hprod : 1 - 2/((q:ℚ)^7*((q:ℚ)-1)) ≤ ∏ p ∈ F, (1 - g p) :=
    (by linarith : 1 - 2/((q:ℚ)^7*((q:ℚ)-1)) ≤ 1 - ∑ p ∈ F, g p).trans (prod_one_sub_ge hg)
  have hpos : 0 < 1 - 2/((q:ℚ)^7*((q:ℚ)-1)) := by linarith
  calc ∏ p ∈ F, chainWeight p = ∏ p ∈ F, 1/(1 - g p) := Finset.prod_congr rfl hchain
    _ = 1/∏ p ∈ F, (1 - g p) := by rw [Finset.prod_div_distrib, Finset.prod_const_one]
    _ ≤ 1/(1 - 2/((q:ℚ)^7*((q:ℚ)-1))) := one_div_le_one_div_of_le hpos hprod
    _ = (q:ℚ)^7*((q:ℚ)-1)/((q:ℚ)^7*((q:ℚ)-1) - 2) := one_div_one_sub_two_div (by nlinarith)
    _ ≤ ((q:ℚ)^8+2)/((q:ℚ)^8-4) := by
        have hd1 : 0 < (q:ℚ)^7*((q:ℚ)-1) - 2 := by nlinarith
        have hd2 : 0 < (q:ℚ)^8 - 4 := by nlinarith
        rw [div_le_div_iff₀ hd1 hd2]
        nlinarith [mul_le_mul_of_nonneg_left (show (6:ℚ) ≤ 4*(q:ℚ)-6 by linarith)
          (by positivity : (0:ℚ) ≤ (q:ℚ)^7)]

/-- The fixed-singleton leaf bound (`FixedSupport.LeafBound` shape), for every odd prime `q`. -/
theorem leaf_bound {q N : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hN : 4 ≤ N) {F : Finset ℕ}
    (hmin : ∀ p ∈ F, N < p) (hform : ∀ p ∈ F, IsLeaf q p) :
    ∏ p ∈ F, chainWeight p ≤ (((N:ℚ)+2)/((N:ℚ)-2))^8 * (((q:ℚ)^8+2)/((q:ℚ)^8-4)) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not F (fun p => (p+1).factorization q < 8)]
  have hlo := low_bound hq hq2 hN (F := F.filter (fun p => (p+1).factorization q < 8))
    (fun p hp => hmin p (Finset.mem_filter.mp hp).1) (fun p hp => hform p (Finset.mem_filter.mp hp).1)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have hhi := high_bound hq hq2 (F := F.filter (fun p => ¬ (p+1).factorization q < 8))
    (fun p hp => hform p (Finset.mem_filter.mp hp).1)
    (fun p hp => not_lt.mp (Finset.mem_filter.mp hp).2)
  have hN' : (4:ℚ) ≤ N := by exact_mod_cast hN
  exact mul_le_mul hlo hhi
    (Finset.prod_nonneg (fun p hp => chainWeight_nonneg (by
      have := hmin p (Finset.mem_filter.mp hp).1; omega)))
    (pow_nonneg (div_nonneg (by linarith) (by linarith)) 8)

end FixedLeaf

/- `FixedSupport.LeafBound` (../e1052_singleton_step/FixedObligations.lean) from `FixedLeaf.leaf_bound`. -/

namespace FixedLeaf

theorem leafBound_of_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : FixedSupport.LeafBound q := by
  intro N hN _ F hmin hform
  exact leaf_bound hq hq2 hN hmin hform

/-- The `leaf` hypothesis of `FixedSupport.H1_of_certificates`. -/
theorem leafBound_cores : ∀ q : ℕ, (q = 65537 ∨ q = 167772161) → FixedSupport.LeafBound q := by
  rintro q (rfl | rfl)
  · exact leafBound_of_prime (by norm_num) (by norm_num)
  · exact leafBound_of_prime (by norm_num) (by norm_num)

end FixedLeaf

/- The exact singleton step reduced to its two finite searches. -/

theorem SingletonStep.H1_of_finite
    (finite : ∀ q : ℕ, (q = 65537 ∨ q = 167772161) → ∀ X : Finset ℕ,
      FixedSupport.Data q X → FixedSupport.Gap q X → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3.H1 :=
  FixedSupport.H1_of_certificates FixedLeaf.leafBound_cores finite

/-
# Kernel-evaluable least-unseen search for the two fixed bases (core Lean only)

An exact transcription of `fixed_spec.py` (no-break variant of
`../e1052_singleton_step/fixed_step.py`).

A node is `(num, den, tops, H)`: `K = (X ∩ [1, H]) ∪ seed` has weight `num/den`, and `tops` lists
its primes whose supplier is unseen. The least unseen prime `p` has `p + 1 = 2^j q^v ∏ U` with
`U ⊆ tops`. Candidates are dropped only by `p % 3 ≠ 1`, `p = q`, `p ∈ seed`, or a failed Fermat
test to base 2, 3 or 5 (sound for primes above 5). The envelope for "every unseen prime exceeds N" is
`L ((N+2)/N)^|tops| ((N+2)/(N-2))^8 (q^8+2)/(q^8-4)`, below `2 - 2^-bits`.
-/

namespace FixedCheck

def powModAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | f+1, b, e, m, acc =>
    cond (Nat.beq e 0) acc
      (powModAux f (b * b % m) (e / 2) m (cond (Nat.beq (e % 2) 1) (acc * b % m) acc))

def powMod (b e m : Nat) : Nat := powModAux (e + 1) (b % m) e m (1 % m)

def seedL : List Nat := [3, 5, 7, 19, 31, 607]

def keep (q p : Nat) : Bool :=
  Nat.beq (p % 3) 1 && !Nat.beq p q && !seedL.contains p &&
    Nat.beq (powMod 2 (p - 1) p) 1 && Nat.beq (powMod 3 (p - 1) p) 1 &&
    Nat.beq (powMod 5 (p - 1) p) 1

/-- `upper(N) < 2 - 2^-bits`, cross-multiplied; requires `2 < N`. -/
def upperLt (q bits num den T N : Nat) : Bool :=
  Nat.blt 2 N &&
    Nat.blt (num * (N + 2) ^ T * (N + 2) ^ 8 * (q ^ 8 + 2) * 2 ^ bits)
      ((2 ^ (bits + 1) - 1) * den * N ^ T * (N - 2) ^ 8 * (q ^ 8 - 4))

/-- Candidates `w - 1`, `w = 2^i * w0`, `D + 1 < w ≤ N + 1`. -/
def emitW (q D N : Nat) (g : List Nat) : Nat → Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, _, acc => acc
  | f+1, w, acc =>
    cond (Nat.blt (N + 1) w) acc <|
    cond (Nat.ble w (D + 1)) (emitW q D N g f (2 * w) acc) <|
    emitW q D N g f (2 * w) (cond (keep q (w - 1)) ((w - 1, g) :: acc) acc)

/-- Odd parts `v, q v, q^2 v, …` with `2 v ≤ N + 1`. -/
def emitV (q D N : Nat) (g : List Nat) : Nat → Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | 0, _, acc => acc
  | f+1, v, acc =>
    cond (Nat.blt (N + 1) (2 * v)) acc (emitV q D N g f (q * v) (emitW q D N g (N + 2) (2 * v) acc))

def subsets (q D N : Nat) : List Nat → Nat → List Nat → List (Nat × List Nat) → List (Nat × List Nat)
  | [], _, _, acc => acc
  | t :: rest, v, g, acc =>
    subsets q D N rest v g <|
      cond (Nat.blt (N + 1) (2 * (v * t))) acc
        (subsets q D N rest (v * t) (t :: g) (emitV q D N (t :: g) (N + 2) (v * t) acc))

def successors (q : Nat) (tops : List Nat) (D N : Nat) : List (Nat × List Nat) :=
  subsets q D N tops 1 [] (emitV q D N [] (N + 2) 1 [])

def update (tops g : List Nat) (p : Nat) : List Nat :=
  p :: tops.filter (fun t => !g.contains t)

def findN (q bits num den T : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f+1, N =>
    cond (upperLt q bits num den T N) (cond (Nat.ble N (2 ^ 110)) (some N) none)
      (findN q bits num den T f (2 * N))

def all (rec : Nat → Nat → List Nat → Nat → Bool) (num den : Nat) (tops : List Nat) :
    List (Nat × List Nat) → Bool
  | [] => true
  | (p, g) :: rest => rec (num * (p + 1)) (den * p) (update tops g p) p && all rec num den tops rest

/-- States refuted separately (by their own kernel check); `[]` for a self-contained run. -/
abbrev Frontier := List (Nat × Nat × List Nat × Nat)

def closed (q bits : Nat) (fr : Frontier) : Nat → Nat → Nat → List Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | f+1, num, den, tops, H =>
    cond (fr.contains (num, den, tops, H)) true <|
    cond (Nat.ble (2 * den) num) true <|
    cond (Nat.ble ((2 ^ (bits + 1) - 1) * den) (num * 2 ^ bits)) false <|
    let D := Nat.max H (num / (2 * den - num))
    match findN q bits num den tops.length 128 D with
    | none => false
    | some N => all (closed q bits fr f) num den tops (successors q tops D N)

def num0 : Nat := 4 * 6 * 8 * 20 * 32 * 608
def den0 : Nat := 3 * 5 * 7 * 19 * 31 * 607

/-- The root: `K = seed`, tops `7, 31, 607`, every prime up to `151` known. -/
def root (q bits : Nat) (fr : Frontier) : Bool := closed q bits fr 64 num0 den0 [7, 31, 607] 151

end FixedCheck

/-
# Soundness of the fixed-base kernel certificate

`FixedCheck.closed q bits fr f num den tops H = true`, for a state satisfying `Inv`, refutes every
`X` with `FixedSupport.Data q X` and `FixedSupport.Gap q X`, provided every state in the frontier
`fr` is refuted separately (`fr = []` for a self-contained check).
-/

namespace FixedCheck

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

theorem fermat_base {p b : ℕ} (hp : p.Prime) (hb : 0 < b) (hbp : b < p) :
    Nat.beq (powMod b (p - 1) p) 1 = true := by
  have hnd : ¬ p ∣ b := fun h => absurd (Nat.le_of_dvd hb h) (by omega)
  have hcop : Nat.Coprime b p := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
  have hf := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at hf
  unfold Nat.ModEq at hf
  rw [powMod_eq hp.one_lt, hf, Nat.mod_eq_of_lt hp.one_lt]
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
theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

theorem keep_of_prime {q p : ℕ} (hp : p.Prime) (h5 : 5 < p) (h3 : p % 3 = 1) (hq : p ≠ q)
    (hs : p ∉ FixedSupport.seed) : keep q p = true := by
  have hseed : seedL.contains p = false := by
    simp only [FixedSupport.seed, Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
    simp [seedL, a1, a2, a3, a4, a5, a6]
  unfold keep
  rw [h3, hseed, beq_false hq, fermat_base hp (by norm_num) (by omega),
    fermat_base hp (by norm_num) (by omega), fermat_base hp (by norm_num) (by omega)]
  rfl

/- ## Completeness of the candidate enumeration -/

theorem emitW_acc {q D N : ℕ} {g : List ℕ} {x : ℕ × List ℕ} :
    ∀ f w acc, x ∈ acc → x ∈ emitW q D N g f w acc := by
  intro f
  induction f with
  | zero => intro w acc h; simpa [emitW] using h
  | succ f ih =>
    intro w acc h
    rw [emitW]
    cases Nat.blt (N + 1) w <;> cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false]
    · exact ih _ _ (by cases keep q (w - 1) <;> simp [h])
    · exact ih _ _ h
    · exact h
    · exact h

theorem emitW_mem {q D N : ℕ} {g : List ℕ} :
    ∀ f w acc, 1 ≤ w → N + 1 < f + w → ∀ i, D + 1 < 2 ^ i * w → 2 ^ i * w ≤ N + 1 →
      keep q (2 ^ i * w - 1) = true → (2 ^ i * w - 1, g) ∈ emitW q D N g f w acc := by
  intro f
  induction f with
  | zero =>
    intro w acc hw hf i _ hle _
    have : w ≤ 2 ^ i * w := Nat.le_mul_of_pos_left w (by positivity)
    omega
  | succ f ih =>
    intro w acc hw hf i hlo hhi hk
    have hwle : w ≤ N + 1 := (Nat.le_mul_of_pos_left w (by positivity)).trans hhi
    rw [emitW]
    rw [blt_false (by omega), cond_false]
    rcases i with _ | i
    · simp only [pow_zero, one_mul] at hlo hhi hk ⊢
      rw [ble_false (by omega), cond_false]
      exact emitW_acc _ _ _ (by simp [hk])
    · have e : 2 ^ (i + 1) * w = 2 ^ i * (2 * w) := by ring
      rw [e] at hlo hhi hk ⊢
      cases Nat.ble w (D + 1) <;> simp only [cond_true, cond_false] <;>
        exact ih _ _ (by omega) (by omega) i hlo hhi hk

theorem emitV_acc {q D N : ℕ} {g : List ℕ} {x : ℕ × List ℕ} :
    ∀ f v acc, x ∈ acc → x ∈ emitV q D N g f v acc := by
  intro f
  induction f with
  | zero => intro v acc h; simpa [emitV] using h
  | succ f ih =>
    intro v acc h
    rw [emitV]
    cases Nat.blt (N + 1) (2 * v) <;> simp only [cond_true, cond_false]
    · exact ih _ _ (emitW_acc _ _ _ h)
    · exact h

theorem emitV_mem {q D N : ℕ} {g : List ℕ} (hq : 2 ≤ q) :
    ∀ f v acc, 1 ≤ v → ∀ k i, k < f → D + 1 < 2 ^ i * (2 * (q ^ k * v)) →
      2 ^ i * (2 * (q ^ k * v)) ≤ N + 1 → keep q (2 ^ i * (2 * (q ^ k * v)) - 1) = true →
      (2 ^ i * (2 * (q ^ k * v)) - 1, g) ∈ emitV q D N g f v acc := by
  intro f
  induction f with
  | zero => intro v acc _ k i hk; omega
  | succ f ih =>
    intro v acc hv k i hk hlo hhi hkp
    rw [emitV]
    have h2v : 2 * v ≤ N + 1 := by
      have a : v ≤ q ^ k * v := Nat.le_mul_of_pos_left v (by positivity)
      have b : 2 * (q ^ k * v) ≤ 2 ^ i * (2 * (q ^ k * v)) := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    rw [blt_false (by omega), cond_false]
    rcases k with _ | k
    · simp only [pow_zero, one_mul] at hlo hhi hkp ⊢
      exact emitV_acc _ _ _ (emitW_mem _ _ _ (by omega) (by omega) i hlo hhi hkp)
    · have e : q ^ (k + 1) * v = q ^ k * (q * v) := by ring
      rw [e] at hlo hhi hkp ⊢
      exact ih _ _ (Nat.mul_pos (by omega) hv) k i (by omega) hlo hhi hkp

theorem subsets_acc {q D N : ℕ} {x : ℕ × List ℕ} :
    ∀ (ts : List ℕ) v g acc, x ∈ acc → x ∈ subsets q D N ts v g acc := by
  intro ts
  induction ts with
  | nil => intro v g acc h; simpa [subsets] using h
  | cons t rest ih =>
    intro v g acc h
    rw [subsets]
    apply ih
    cases Nat.blt (N + 1) (2 * (v * t))
    · exact ih _ _ _ (emitV_acc _ _ _ h)
    · exact h

theorem subsets_mem {q D N : ℕ} (hq : 2 ≤ q) :
    ∀ (ts : List ℕ) v g acc, (∀ t ∈ ts, 1 ≤ t) → 1 ≤ v →
      ∀ s : List ℕ, s.Sublist ts → s ≠ [] → ∀ k i, k < N + 2 →
      D + 1 < 2 ^ i * (2 * (q ^ k * (v * s.prod))) →
      2 ^ i * (2 * (q ^ k * (v * s.prod))) ≤ N + 1 →
      keep q (2 ^ i * (2 * (q ^ k * (v * s.prod))) - 1) = true →
      (2 ^ i * (2 * (q ^ k * (v * s.prod))) - 1, s.reverse ++ g) ∈ subsets q D N ts v g acc := by
  intro ts
  induction ts with
  | nil => intro v g acc _ _ s hs hne; exact absurd (List.sublist_nil.mp hs) hne
  | cons t rest ih =>
    intro v g acc hpos hv s hs hne k i hk hlo hhi hkp
    have hpos' : ∀ x ∈ rest, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    have ht : 1 ≤ t := hpos t (List.mem_cons_self ..)
    rw [subsets]
    cases hs with
    | cons _ hs' => exact ih _ _ _ hpos' hv s hs' hne k i hk hlo hhi hkp
    | cons_cons _ hs' =>
      rename_i s'
      apply subsets_acc
      have hprod : 1 ≤ s'.prod := Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero (by
        intro h0; have := hpos' 0 (hs'.subset h0); omega))
      have hp : v * (t :: s').prod = v * t * s'.prod := by rw [List.prod_cons]; ring
      rw [hp] at hlo hhi hkp
      have hbig : 2 * (v * t) ≤ N + 1 := by
        have a : v * t ≤ v * t * s'.prod := Nat.le_mul_of_pos_right _ hprod
        have b : v * t * s'.prod ≤ q ^ k * (v * t * s'.prod) := Nat.le_mul_of_pos_left _ (by positivity)
        have c : 2 * (q ^ k * (v * t * s'.prod)) ≤ 2 ^ i * (2 * (q ^ k * (v * t * s'.prod))) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        omega
      rw [blt_false (by omega), cond_false]
      have hrev : (t :: s').reverse ++ g = s'.reverse ++ (t :: g) := by simp
      have hvt : 1 ≤ v * t := Nat.mul_pos (by omega) (by omega)
      rw [hrev, hp]
      rcases s' with _ | ⟨a, s''⟩
      · simp only [List.prod_nil, mul_one, List.reverse_nil, List.nil_append] at hlo hhi hkp ⊢
        exact subsets_acc _ _ _ _ (emitV_mem hq _ _ _ hvt k i (by omega) hlo hhi hkp)
      · exact ih (v * t) (t :: g) _ hpos' hvt (a :: s'') hs' (by simp) k i hk hlo hhi hkp

theorem successors_mem {q : ℕ} (hq : 2 ≤ q) {ts : List ℕ} (hnd : ts.Nodup) (hpos : ∀ t ∈ ts, 1 ≤ t)
    {D N p j v : ℕ} {U : Finset ℕ} (hU : U ⊆ ts.toFinset) (hj : 1 ≤ j)
    (hp : p + 1 = 2 ^ j * q ^ v * ∏ t ∈ U, t) (hlo : D < p) (hhi : p ≤ N) (hk : keep q p = true) :
    ∃ g : List ℕ, (p, g) ∈ successors q ts D N ∧ ∀ t, t ∈ g ↔ t ∈ U := by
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
  have hsp : 1 ≤ s.prod := Nat.one_le_iff_ne_zero.mpr (List.prod_ne_zero (by
    intro h0; have := hpos 0 (hs.subset h0); omega))
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hw : p + 1 = 2 ^ i * (2 * (q ^ v * (1 * s.prod))) := by rw [hp, hprod]; ring
  have hk' : keep q (2 ^ i * (2 * (q ^ v * (1 * s.prod))) - 1) = true := by rw [← hw]; simpa using hk
  have hv : v < N + 2 := by
    have a : v < 2 ^ v := Nat.lt_two_pow_self
    have b : 2 ^ v ≤ q ^ v := Nat.pow_le_pow_left hq v
    have c : q ^ v ≤ 2 ^ i * (2 * (q ^ v * (1 * s.prod))) := by
      calc q ^ v ≤ q ^ v * (1 * s.prod) := Nat.le_mul_of_pos_right _ (by omega)
        _ ≤ 2 * (q ^ v * (1 * s.prod)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  by_cases hne : s = []
  · refine ⟨[], ?_, ?_⟩
    · apply subsets_acc
      rw [hne, List.prod_nil, mul_one, mul_one] at hw hk'
      have := emitV_mem (D := D) (N := N) (g := []) hq (N + 2) 1 [] le_rfl v i hv
        (by rw [mul_one, ← hw]; omega) (by rw [mul_one, ← hw]; omega) (by rwa [mul_one])
      rwa [mul_one, ← hw, Nat.add_sub_cancel] at this
    · intro t; rw [← hsU, hne]
  · refine ⟨s.reverse ++ [], ?_, ?_⟩
    · have := subsets_mem (D := D) (N := N) hq ts 1 [] (emitV q D N [] (N + 2) 1 []) hpos le_rfl
        s hs hne v i hv (by rw [← hw]; omega) (by rw [← hw]; omega) hk'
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

theorem findN_spec {q b num den T : ℕ} : ∀ f N0 N, findN q b num den T f N0 = some N →
    upperLt q b num den T N = true ∧ N ≤ 2 ^ 110 ∧ N0 ≤ N := by
  intro f
  induction f with
  | zero => intro N0 N h; simp [findN] at h
  | succ f ih =>
    intro N0 N h
    rw [findN] at h
    cases hu : upperLt q b num den T N0 <;> rw [hu] at h <;> simp only [cond_true, cond_false] at h
    · obtain ⟨a, b, c⟩ := ih _ _ h; exact ⟨a, b, by omega⟩
    · cases hb : Nat.ble N0 (2 ^ 110) <;> rw [hb] at h <;> simp only [cond_true, cond_false] at h
      · simp at h
      · cases h; exact ⟨hu, ble_iff.mp hb, le_rfl⟩

theorem upperLt_spec {q b num den T N : ℕ} (hq : 2 ≤ q) (hden : 0 < den)
    (h : upperLt q b num den T N = true) :
    2 < N ∧ (num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T *
      ((((N : ℚ) + 2) / ((N : ℚ) - 2)) ^ 8 * (((q : ℚ) ^ 8 + 2) / ((q : ℚ) ^ 8 - 4))) <
      2 - 1 / (2 : ℚ) ^ b := by
  simp only [upperLt, Bool.and_eq_true] at h
  obtain ⟨h2, h⟩ := h
  have hN := blt_iff.mp h2
  have h' := blt_iff.mp h
  refine ⟨hN, ?_⟩
  have hq8 : 4 ≤ q ^ 8 := le_trans (by norm_num) (Nat.pow_le_pow_left hq 8)
  have hb1 : 1 ≤ 2 ^ (b + 1) := Nat.one_le_two_pow
  have hc : ((num * (N + 2) ^ T * (N + 2) ^ 8 * (q ^ 8 + 2) * 2 ^ b : ℕ) : ℚ) <
      (((2 ^ (b + 1) - 1) * den * N ^ T * (N - 2) ^ 8 * (q ^ 8 - 4) : ℕ) : ℚ) := by
    exact_mod_cast h'
  push_cast [Nat.cast_sub hb1, Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_sub hq8] at hc
  have hNq : (2 : ℚ) < N := by exact_mod_cast hN
  have hdq : (0 : ℚ) < den := by exact_mod_cast hden
  have hq8q : (4 : ℚ) < (q : ℚ) ^ 8 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 2) this 8]
  have hY : (0 : ℚ) < den * (N : ℚ) ^ T * ((N : ℚ) - 2) ^ 8 * ((q : ℚ) ^ 8 - 4) := by
    have : (0 : ℚ) < (N : ℚ) - 2 := by linarith
    have : (0 : ℚ) < (q : ℚ) ^ 8 - 4 := by linarith
    positivity
  have e : (num : ℚ) / den * (((N : ℚ) + 2) / N) ^ T *
      ((((N : ℚ) + 2) / ((N : ℚ) - 2)) ^ 8 * (((q : ℚ) ^ 8 + 2) / ((q : ℚ) ^ 8 - 4))) =
      (num * ((N : ℚ) + 2) ^ T * ((N : ℚ) + 2) ^ 8 * ((q : ℚ) ^ 8 + 2)) /
        (den * (N : ℚ) ^ T * ((N : ℚ) - 2) ^ 8 * ((q : ℚ) ^ 8 - 4)) := by
    have : (N : ℚ) - 2 ≠ 0 := by linarith
    have : (N : ℚ) ≠ 0 := by linarith
    have : (q : ℚ) ^ 8 - 4 ≠ 0 := by linarith
    rw [div_pow, div_pow]
    field_simp
  have h2b : (0 : ℚ) < 2 ^ b := by positivity
  rw [e, div_lt_iff₀ hY, show (2 : ℚ) - 1 / 2 ^ b = (2 * 2 ^ b - 1) / 2 ^ b by field_simp,
    div_mul_eq_mul_div, lt_div_iff₀ h2b]
  rw [pow_succ (2 : ℚ) b] at hc
  linarith

end FixedCheck

namespace FixedCert
open FixedCheck SparseCard FixedSupport

/-- The known set of a node: all primes of `X` up to `H`, and the seed. -/
def Kset (X : Finset ℕ) (H : ℕ) : Finset ℕ := X.filter (· ≤ H) ∪ seed

/-- Node invariant. -/
def Inv (X : Finset ℕ) (s : ℕ × ℕ × List ℕ × ℕ) : Prop :=
  151 ≤ s.2.2.2 ∧ 0 < s.2.1 ∧ (s.1 : ℚ) / s.2.1 = weight (Kset X s.2.2.2) ∧ s.2.2.1.Nodup ∧
    ∀ t, t ∈ s.2.2.1 ↔ t ∈ tops (Kset X s.2.2.2)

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

theorem seed_le {x : ℕ} (hx : x ∈ seed) : x ≤ 607 := by
  simp only [seed, Finset.mem_insert, Finset.mem_singleton] at hx
  omega

theorem Kset_sub {q : ℕ} {X : Finset ℕ} (c : Data q X) (H : ℕ) : Kset X H ⊆ X :=
  Finset.union_subset (Finset.filter_subset _ _) c.seed_mem

theorem mem_Kset {X : Finset ℕ} {H x : ℕ} : x ∈ Kset X H ↔ (x ∈ X ∧ x ≤ H) ∨ x ∈ seed := by
  simp [Kset, Finset.mem_union, Finset.mem_filter]

/-- An odd prime above 151 never divides `x + 1` for a seed prime `x`. -/
theorem not_dvd_seed_succ {p x : ℕ} (hp : p.Prime) (h151 : 151 < p) (hx : x ∈ seed) :
    ¬ p ∣ x + 1 := by
  intro h
  simp only [seed, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (have := Nat.le_of_dvd (by norm_num) h; omega)
    | (rw [show 607 + 1 = 2 ^ 5 * 19 by norm_num] at h
       rcases hp.dvd_mul.mp h with h2 | h19
       · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2); omega
       · have := Nat.le_of_dvd (by norm_num) h19; omega)

theorem tops_insert {q : ℕ} (hqp : q.Prime) {X U : Finset ℕ} (c : Data q X) {H p j v : ℕ}
    (h151 : 151 ≤ H) (hpX : p ∈ X) (hHp : H < p) (hU : U ⊆ tops (Kset X H))
    (hshift : p + 1 = 2 ^ j * q ^ v * ∏ t ∈ U, t) :
    tops (insert p (Kset X H)) = insert p ((tops (Kset X H)).filter (· ∉ U)) := by
  have hKX := Kset_sub c H
  have hpo := c.prime p hpX
  ext t
  simp only [tops, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨ht, hno⟩
    rcases ht with ht | htK
    · exact Or.inl ht
    · right
      refine ⟨⟨htK, fun r hr => hno r (Or.inr hr)⟩, fun htU => hno p (Or.inl rfl) ?_⟩
      rw [hshift]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ htU) _
  · rintro (ht | ⟨⟨htK, hno⟩, htU⟩)
    · subst ht
      refine ⟨Or.inl rfl, ?_⟩
      rintro r (hr | hr) hdvd
      · subst hr
        have := (Nat.dvd_add_right (dvd_refl r)).mp hdvd
        exact hpo.1.one_lt.ne' (Nat.dvd_one.mp this)
      · rcases mem_Kset.mp hr with ⟨hrX, hrH⟩ | hrs
        · have hro := c.prime r hrX
          obtain ⟨a, ha⟩ := hro.1.odd_of_ne_two hro.2.1
          obtain ⟨b, hb⟩ := hpo.1.odd_of_ne_two hpo.2.1
          obtain ⟨k, hk⟩ := hdvd
          rcases k with _ | _ | k
          · omega
          · omega
          · nlinarith
        · exact not_dvd_seed_succ hpo.1 (by omega) hrs hdvd
    · refine ⟨Or.inr htK, ?_⟩
      have htX := hKX htK
      have hto := c.prime t htX
      rintro r (hr | hr) hdvd
      · subst hr
        rw [hshift] at hdvd
        rcases (Nat.Prime.dvd_mul hto.1).mp hdvd with h2q | hU'
        · rcases (Nat.Prime.dvd_mul hto.1).mp h2q with h2 | hq'
          · exact hto.2.1 ((Nat.prime_dvd_prime_iff_eq hto.1 Nat.prime_two).mp
              (hto.1.dvd_of_dvd_pow h2))
          · exact hto.2.2 ((Nat.prime_dvd_prime_iff_eq hto.1 hqp).mp (hto.1.dvd_of_dvd_pow hq'))
        · obtain ⟨u, hu, htu⟩ := (Prime.dvd_finsetProd_iff hto.1.prime _).mp hU'
          have huK := (Finset.mem_filter.mp (hU hu)).1
          have hup := (c.prime u (hKX huK)).1
          have := (Nat.prime_dvd_prime_iff_eq hto.1 hup).mp htu
          exact htU (this ▸ hu)
      · exact hno r hr hdvd

theorem closed_sound {q : ℕ} (hq : q = 65537 ∨ q = 167772161) {X : Finset ℕ} (c : Data q X)
    (gap : Gap q X) (fr : Frontier) (hfr : ∀ s ∈ fr, Inv X s → False) :
    ∀ f num den (ts : List ℕ) H, closed q (bits q) fr f num den ts H = true →
      Inv X (num, den, ts, H) → False := by
  have hqp : q.Prime := by rcases hq with rfl | rfl <;> norm_num
  have hq2 : 2 ≤ q := hqp.two_le
  intro f
  induction f with
  | zero => intro num den ts H h; simp [closed] at h
  | succ f ih =>
    intro num den ts H hcl hI
    classical
    obtain ⟨hH, hden, hw, hnd, hts⟩ := hI
    simp only at hH hden hw hnd hts
    set K := Kset X H with hKdef
    have hKX : K ⊆ X := Kset_sub c H
    have hdq : (0 : ℚ) < den := by exact_mod_cast hden
    rw [closed] at hcl
    by_cases h0 : fr.contains (num, den, ts, H) = true
    · exact hfr _ (List.contains_iff_mem.mp h0) ⟨hH, hden, hw, hnd, hts⟩
    rw [Bool.not_eq_true] at h0
    rw [h0, cond_false] at hcl
    by_cases h1 : 2 * den ≤ num
    · have : (2 : ℚ) ≤ weight K := by
        rw [← hw, le_div_iff₀ hdq]; exact_mod_cast (by omega : 2 * den ≤ num)
      linarith [c.window.2, weight_mono hKX]
    rw [ble_false h1, cond_false] at hcl
    by_cases h2 : (2 ^ (bits q + 1) - 1) * den ≤ num * 2 ^ bits q
    · rw [ble_iff.mpr h2, cond_true] at hcl; exact absurd hcl (by simp)
    rw [ble_false h2, cond_false] at hcl
    dsimp only at hcl
    generalize hD : Nat.max H (num / (2 * den - num)) = D at hcl
    cases hN : findN q (bits q) num den ts.length 128 D with
    | none => rw [hN] at hcl; simp at hcl
    | some N =>
      rw [hN] at hcl
      obtain ⟨hup, hNle, hDN⟩ := findN_spec _ _ _ hN
      obtain ⟨_, hupq⟩ := upperLt_spec hq2 hden hup
      have hcard : (tops K).card = ts.length := by
        rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext t; simp [hts]
      have hHD : H ≤ D := by rw [← hD]; exact Nat.le_max_left _ _
      by_cases hex : ∃ p ∈ X \ K, p ≤ N
      · have hne : (X \ K).Nonempty := let ⟨p, hp, _⟩ := hex; ⟨p, hp⟩
        set p := (X \ K).min' hne with hpdef
        have hpmem := Finset.min'_mem _ hne
        have hpmin : ∀ t ∈ X \ K, p ≤ t := fun t ht => Finset.min'_le _ _ ht
        have hpN : p ≤ N := let ⟨r, hr, hrN⟩ := hex; (hpmin r hr).trans hrN
        have hpX := (Finset.mem_sdiff.mp hpmem).1
        have hpK := (Finset.mem_sdiff.mp hpmem).2
        have hHp : H < p := by
          by_contra h; exact hpK (mem_Kset.mpr (Or.inl ⟨hpX, by omega⟩))
        have hps : p ∉ seed := fun h => hpK (mem_Kset.mpr (Or.inr h))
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
          linarith [c.window.2]
        obtain ⟨j, v, hj, U, hU, hshift⟩ := c.least_shift hKX hpmem hpmin
        have hpo := c.prime p hpX
        have hp3 : p % 3 = 1 := c.residue p hpX (by omega) (by omega)
        have hkeep := keep_of_prime hpo.1 (by omega) hp3 hpo.2.2 hps
        have hUts : U ⊆ ts.toFinset := fun u hu => List.mem_toFinset.mpr ((hts u).mpr (hU hu))
        have hpos : ∀ t ∈ ts, 1 ≤ t := fun t ht => by
          have := (Finset.mem_filter.mp ((hts t).mp ht)).1
          exact (c.prime t (hKX this)).1.one_lt.le
        obtain ⟨g, hg, hgU⟩ := successors_mem hq2 hnd hpos hUts hj hshift hpD hpN hkeep
        have hchild := all_mem _ hcl p g hg
        have hK' : Kset X p = insert p K := by
          ext x
          simp only [mem_Kset, Finset.mem_insert, hKdef]
          constructor
          · rintro (⟨hxX, hxp⟩ | hxs)
            · by_cases hxH : x ≤ H
              · exact Or.inr (Or.inl ⟨hxX, hxH⟩)
              · by_cases hxs : x ∈ seed
                · exact Or.inr (Or.inr hxs)
                · left
                  have := hpmin x (Finset.mem_sdiff.mpr ⟨hxX, fun h =>
                    (mem_Kset.mp h).elim (fun h' => hxH h'.2) hxs⟩)
                  omega
            · exact Or.inr (Or.inr hxs)
          · rintro (rfl | (⟨hxX, hxH⟩ | hxs))
            · exact Or.inl ⟨hpX, le_rfl⟩
            · exact Or.inl ⟨hxX, by omega⟩
            · exact Or.inr hxs
        refine ih _ _ _ _ hchild ⟨by simp only; omega, Nat.mul_pos hden (by omega), ?_, ?_, ?_⟩
        · simp only
          rw [hK', weight_insert hpK, ← hw, ← hpdef]
          have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
          push_cast
          field_simp
        · simp only [update]
          refine List.nodup_cons.mpr ⟨?_, hnd.filter _⟩
          intro hm
          have := (Finset.mem_filter.mp ((hts p).mp (List.mem_of_mem_filter hm))).1
          exact hpK this
        · intro t
          simp only
          rw [hK', tops_insert hqp c hH hpX hHp hU hshift]
          simp [update, hts, hgU]
          exact Iff.rfl
      · push Not at hex
        have hgap := gap K hKX N (by omega) hNle (fun p hp => hex p hp)
        unfold tailBound at hgap
        rw [hcard, ← hw] at hgap
        linarith

theorem root_inv {q : ℕ} {X : Finset ℕ} (c : Data q X) :
    Inv X (num0, den0, [7, 31, 607], 151) := by
  have hK : Kset X 151 = seed := by
    rw [Kset, Finset.union_comm]; exact c.seed_union
  refine ⟨le_rfl, by decide, ?_, by decide, ?_⟩
  · simp only
    rw [hK]; simp [weight, seed, num0, den0]; norm_num
  · intro t; simp only; rw [hK, seed_tops]; simp

/-- The finite certificate for one base, from a root check and a refuted frontier. -/
theorem refute {q : ℕ} (hq : q = 65537 ∨ q = 167772161) {X : Finset ℕ} (c : Data q X)
    (gap : Gap q X) (fr : Frontier) (hroot : root q (bits q) fr = true)
    (hfr : ∀ s ∈ fr, closed q (bits q) [] 64 s.1 s.2.1 s.2.2.1 s.2.2.2 = true) : False :=
  closed_sound hq c gap fr
    (fun s hs hI => closed_sound hq c gap [] (by simp) 64 _ _ _ _ (hfr s hs) hI)
    64 _ _ _ _ hroot (root_inv c)

end FixedCert

/- Frontier of the q = 65537 top check; generated by gen.py. -/

namespace FixedFront

def F65537 (s : Nat × Nat × List Nat × Nat) : Bool :=
  FixedCheck.closed 65537 75 [] 64 s.1 s.2.1 s.2.2.1 s.2.2.2

/-- 1 states, 1495 nodes. -/
def fr0 : FixedCheck.Frontier := [
  (309733041399101809063369967135103229599358004346197209251840, 154866520896360336118560003421858105262443098991674499648545, [116917561, 16248703, 1048573, 16381, 607], 116917561)]

/-- 2 states, 1497 nodes. -/
def fr1 : FixedCheck.Frontier := [
  (27318791215172108448155822145279098880, 13659426237053579703624099740378236605, [155383, 131071, 126943, 8191, 223], 155383),
  (413268555050290591120010635725011536752039248896152846119414801618782126080, 206634281556567404651440839248233677701794241341475120329476387670494904335, [519962623, 33554167, 33548287, 1048573, 262147, 223, 607], 519962623)]

/-- 2 states, 1490 nodes. -/
def fr2 : FixedCheck.Frontier := [
  (7752694503178301616707516438512957265528236277760, 3876349510431586133269012908977906949884898565065, [524287, 262147, 262111, 155383, 131071, 3967, 223], 524287),
  (1271000150935713216628157628297174330553502025598717674835987943073210116585761470243315842476669038817311615237097967855981607217156796910123489863478395535360, 635500075467865653215205760164401272240201713422500416565283676005052619768262405342924193974069993781292009255002950463272683289690489201316227264455940072085, [70369817919487, 4398113619967, 4259499997183, 274881314803, 34360131583, 17180131327, 4295032831, 2147483647, 116916223, 16381, 607], 70369817919487)]

/-- 3 states, 1500 nodes. -/
def fr3 : FixedCheck.Frontier := [
  (14041144048011961396347650954379404037170956837786138705920, 7020572239946192444012064445309261296850708958991907377165, [19886533, 4194271, 1048573, 262147, 3967, 223], 19886533),
  (268845960355125980361953957432243088419799574174247378058297172941943944338519014681951014440660602483465703391683250316688728697303038574990725516096605558501656166343464502001551702457363278735312158720, 134422980177563023482570662418247658828784399229146015316298079231922285387646673625332883733218161604227276204194733390455839245056438594473792331042249869238231963019795382103503086044691010139801688315, [4503805788946447, 562956395855863, 83426717723911, 4398113619967, 4259499997183, 274881314803, 4295032831, 2147483647, 116916223, 16381], 4503805788946447),
  (74113351680, 37202055765, [991, 7, 607], 991)]

/-- 3 states, 1500 nodes. -/
def fr4 : FixedCheck.Frontier := [
  (3507495898575484856016663688575302690764009843457988414712511786506872305685930936975133079144684991723601920, 1753747949294983779058228348426219559618091763420139154062679333513646861179174732218385755040295028692821345, [34360786951, 17180131327, 4295032831, 2147483647, 2079833983, 116916223, 1048573, 262147, 16381, 607], 34360786951),
  (1210793041829126697281943755391043612356764678160920637761443875047007868249723046792024183106010772600663240305020308925608086501334335391476125728385338292325119385477246798762548162199416065039357087025667867976663040, 605396520914563364197325072989475618747078114704101545135351445039850927398063413209866051124457347547449119904741932636261329883954510620852760574727159475132120823822271538037746005707722266810119507593377901182805765, [4503805788946447, 4503668346847231, 562956395855863, 83426717723911, 4398113619967, 4259499997183, 274881314803, 4295032831, 2147483647, 116916223, 16381], 4503805788946447),
  (2769618688720830169224314880, 1384837552984865206353901845, [262111, 19423, 3967, 223], 262111)]

/-- 3 states, 1500 nodes. -/
def fr5 : FixedCheck.Frontier := [
  (2421505256396442191077629338593952605090025372602463925648300039555496225767828278215323723067924392910684683744864487301513447347170688937635304437137077472505411339949879602911647084247675523531112117762755351459921920, 1210752628198221261060387375319400674824846100775332340772696239705845107641602509476254411191052211476685599234055232392171320762165369975762544344204592703795896849940482334247682029545325920159863782091914346187238485, [9007310923464703, 4503668346847231, 562956395855863, 83426717723911, 4398113619967, 4259499997183, 4295032831, 2147483647, 116916223, 16381], 9007310923464703),
  (6445006850860770400789093676687214315259777097632109684363889150312274194727737384303124387504899580592181884195362657456221058078779317726405622374525512651464683767392731539024639615303680, 3222503425430385226692641399554068237896842824244769789435949118925989530714893259327516269782373184631726360717868773462513786296402886676473389592303301438682151100881719944524085148557205, [72059793061183231, 70369817919487, 70369549481983, 4398113619967, 4259499997183, 274881314803, 17180131327, 2147483647, 116916223, 16381, 607], 72059793061183231),
  (2769999084402042589434347520, 1385027755425462720946684065, [262147, 19423, 8191, 3967, 223], 262147)]

/-- 3 states, 1495 nodes. -/
def fr6 : FixedCheck.Frontier := [
  (7751718555155059108950896611080435721683012157440, 3875861535204871595840475190415378140552047658395, [524221, 262147, 155383, 131071, 3967, 223], 524221),
  (92925523343801161401323288900103425959873710616427612487652634999736238080, 46462762270341923782392901792969147742554377838031108473335197430369976335, [116916223, 33554167, 33548287, 1048573, 262147, 3967, 607], 116916223),
  (46089471756905073144385216391266959360, 23044847954827006548759818478475338945, [262147, 131071, 126943, 19423, 8191, 223], 262147)]

/-- 4 states, 1499 nodes. -/
def fr7 : FixedCheck.Frontier := [
  (7640711997821078520612151638949526032905578331971912876916623532154581247193240581551440969236347449100504483626230717509748959738601037982254191469852378721579314078069983387466930721914880, 3820355998910539299779722958656627852461102913360450296722651572064686878501285027125042664693603329866975382687992550741471762892194005086800653809616298769192484413717587251605166740269355, [85428633071127361, 70369817919487, 4398113619967, 4259499997183, 274881314803, 17180131327, 4295032831, 2147483647, 116916223, 16381], 85428633071127361),
  (55083781903991508760354723010119901911761076507980039824223778754726461440, 27541891144903161471044277870328771846416580395133798886807726112255828495, [69304831, 33554167, 33548287, 1048573, 262147, 3967], 69304831),
  (92926586792020580512514862881833697529232077091082188914492322186568663040, 46463293994463029862718647876150426979736710847176873348267372775224914345, [116917561, 33554167, 33548287, 1048573, 3967, 607], 116917561),
  (121016941718292738312619859865189860756382997983186250140281575448809446932744466895258083057991680, 60508470861708361727885777490950882633013052763770343284147341297646266483380057145593601597965655, [20367540223, 4295032831, 2147483647, 2079833983, 116916223, 1048573, 262147, 16381], 20367540223)]

/-- 5 states, 1500 nodes. -/
def fr8 : FixedCheck.Frontier := [
  (46083142427735105863943641907425443840, 23041683262778752049430223428883983285, [262111, 131071, 126943, 19423, 223], 262111),
  (268841858091327571360602174483482830503683647185453368478149374310671136550999851146075260041708346027109427241569100477793792052395345694501513199718835087155533410862091773055670794346437624013814497280, 134420929045663818980931207026192494959254976111636072448905256455541961957365075335030749591893693583173918197422155462182485909171150987002224459112180597184755954641991662577515331311877720411317538395, [4503737066323951, 562956395855863, 83426717723911, 4398113619967, 4259499997183, 274881314803, 2147483647, 116916223, 16381], 4503737066323951),
  (1210774566593507385368231805659016225065913403680255231046341558025154618396560172619667676669752152481964230767284827454262449317681481910188864770118799713240715089805972172409351989364228963570186859184311183039528960, 605387283296753708238180657706469259910769289353786094425934847148794939674206563323383702014837482995053379506689562242442432059105473515861559149959380649294433986189587585353557807236217234901782370766002114041934245, [4503737066323951, 4503668346847231, 562956395855863, 83426717723911, 4398113619967, 4259499997183, 274881314803, 2147483647, 116916223, 16381], 4503737066323951),
  (7044086237574233491127915620038119081583765907830449457767729418896153583252317436641280, 3522043119237505769965761824497298394661953953357336623573281437545469839335332297012745, [5091943327, 2147483647, 2079833983, 116916223, 1048573, 16381], 5091943327),
  (853427693859682835588358237758699303129518409847087505549788500557415055360, 426713855678262830621143657700485562951886380621146301010347459674822656015, [1073758207, 33554167, 33548287, 1048573, 262147, 3967, 223, 607], 1073758207)]

/-- 9 states, 1500 nodes. -/
def fr9 : FixedCheck.Frontier := [
  (3242262371831867588093716066538785187708522956062720, 1621131220092548347091853707663282856030335238135795, [19886533, 1048573, 262147, 126943, 223], 19886533),
  (332574589476958088982679339495064263701474431691861359637743209021440, 166287294794921343569895335053221844829443135521556349734186540885545, [1073758207, 116916223, 16248703, 1048573, 262147, 16381, 607], 1073758207),
  (665137126759735672671229654722443085932843564060054132511839323422720, 332568563647609525531555671817501851643017062919010064060879980363305, [2147477503, 116916223, 16248703, 262147, 16381, 607], 2147477503),
  (1383374800255014054878723494960323217628960386287781601677762707202140253716480, 691687400351796727915035625102435725212571272107806307952825164043974425193815, [2147477503, 2079833983, 116916223, 262147, 16381, 607], 2147477503),
  (23691353470604451167939253090991464817504776370574422179840, 11845677342285787687603412842885651319974440113739816376335, [33554167, 1048573, 262147, 16381, 3967, 223, 607], 33554167),
  (526861737677291520, 263449757251770495, [7933, 223, 607], 7933),
  (842920985123743267298059466003728400554563644644290283438080, 421460495377664984913689813516229246637948190829688206337335, [318184543, 16248703, 1048573, 262147, 223], 318184543),
  (56415163217441847471854931810409512960, 28207759464995192791772266880733349545, [262147, 155383, 131071, 8191, 3967, 223], 262147),
  (225629663567909997780533742568168488960, 112815865860741549195509610616578630045, [1048447, 155383, 131071, 3967, 223], 1048447)]

/-- 12 states, 1499 nodes. -/
def fr10 : FixedCheck.Frontier := [
  (2421512183843389230739656670756039712709452700721400333303417622007004686550710819012238608975964022309779447565948348323620058241407864213074673591238709675662404569190661528328098386406887997819117933488045461088501760, 1210756091921694780892259111625194544210788318775109771567201270301133638011669768108072426474670170895967129713316007214227938900906207729116456995021582567549539408780691540802344518877146959569129439847858137749007445, [9007336691597311, 4503668346847231, 562956395855863, 83426717723911, 4398113619967, 4259499997183, 274881314803, 2147483647, 116916223, 16381], 9007336691597311),
  (2844554657161679195033525368515701154541857524340346123714560, 1422277341228525177125293681897522851293640708198009011411415, [1073758207, 16248703, 1048573, 262147, 16381, 223, 607], 1073758207),
  (326076787032709171473861065881455330947235840, 163038520816342869802873727897313969637934205, [2031103, 524287, 262147, 131071, 16381, 223, 607], 2031103),
  (12890013704722685195326720448482261428683892285400591179680349659147832818483055440306933795595675277624647891840389294533538827376724195344094561333508408406237018433375152469595972876369920, 6445006852361342694979403386171760512940038026812325189300386871671155098259742137354663992280105607567166592146860036262673958508899840332823097209986612844323556310398334815203005259188885, [144119586155921407, 70369817919487, 70369549481983, 4398113619967, 4259499997183, 274881314803, 17180131327, 4295032831, 2147483647, 116916223, 16381, 607], 144119586155921407),
  (2421549133750817011247675845806412688387107433906162775724674177795160219528322919711372106261669652048676812079582860544384135891220135319461659085263638260091826725258612576215034449483526290138984270116550021994250240, 1210774566875408671150845510147772774300549375221339332813285960152309163637520280464771916266636463015100054404002494118703739985768392318362329603581057463565489012549419908689521465488330070518510174367866669908372565, [9007474134745087, 4503668346847231, 562956395855863, 83426717723911, 4398113619967, 4259499997183, 274881314803, 4295032831, 2147483647, 116916223, 16381], 9007474134745087),
  (1238691134646423384563210945099383415641961731503635803668480, 619345572083001845588863823641256859174384982303584024315735, [467579263, 16248703, 1048573, 262147, 607], 467579263),
  (7640741144711430467562058089450893977062292871613708554597314652526985248476486624400126941320663388772676015430704360694142866006211826102797045300535755341166271847869030880229069862993920, 3820370572355715273254997355382815385595290635079955692705966518238962711295372632305204464767616716767385602151609814952805513040937143877109573592260843088230343577238071984779589419856885, [85428958954239007, 70369817919487, 70369549481983, 4259499997183, 274881314803, 17180131327, 4295032831, 2147483647, 116916223, 16381], 85428958954239007),
  (363019460768016651940569399951360, 181512042907279267462012268725995, [262111, 131071, 19423, 3967, 223], 262111),
  (665139029737764173507144763817340787217597032374317593579783601520640, 332569515136624985039689511335562519648709551282570152260711329211945, [2147483647, 116916223, 16248703, 1048573, 262147, 16381, 607], 2147483647),
  (12887260181751125149252223139886374246275073137214205027691775117791614480297161776137455768608925254241051435131622581679777643929004122571798718374085771575761491670044411657576489964011520, 6443630090875562671911813483633254027752569800415237518878563627663466021712043999222167280778559514638353535609205022909419206871354807551681957676350047269485212993247283935752337133800085, [144088799796789247, 70369817919487, 70369549481983, 4398113619967, 4259499997183, 274881314803, 17180131327, 4295032831, 2147483647, 116916223, 607], 144088799796789247),
  (1641872292486408386547548160, 820950717426766943618880285, [155383, 8191, 3967, 223], 155383),
  (208425836297394626221891953623040, 104213946922306076123811520018755, [155383, 126943, 8191, 223], 155383)]

/-- 28 states, 1498 nodes. -/
def fr11 : FixedCheck.Frontier := [
  (284043451204274004838558662857673979692318720, 142021826144936977114256752202073236815156035, [1769281, 524287, 262147, 131071, 16381, 607], 1769281),
  (394276749073069192694176632458130720547931053370323026663016255979520, 197138374632180435301507868652321261402685835593856141065841609188905, [1272971263, 116916223, 16248703, 1048573, 262147, 16381], 1272971263),
  (537673973726685156529335257596095384446048702860561213942093648372949782894496753814485576984840026350968939341049863995850525929077428596624103291011306007268617938502098104903090815345402453368042946560, 268836986863342674710170742595358065561481798227336111081113795446979830874798243943420300020605533121094515160450317319673218665800332281465439645640893026668690983148815684107554346250521739424657003435, [9007310923464703, 562956395855863, 83426717723911, 4398113619967, 4259499997183, 4295032831, 2147483647, 116916223, 16381], 9007310923464703),
  (843085005063922861441549641484339284156100038736061461954560, 421542505348560437084903379321385419222913582829534752357665, [318246457, 16248703, 1048573, 16381, 223], 318246457),
  (61243655496954684768028919893818848341915972675772650779903511860986511360, 30621828007397509150169446753403505261083928294451762520848821393619092015, [77055007, 33554167, 33548287, 1048573, 262147, 223], 77055007),
  (5469648548197417479749530893139565127205152400343040, 2734824387756527420320732806804580397009643021998505, [33548287, 1048573, 262147, 126943, 223, 607], 33548287),
  (252943668980970817807607720938444190135622738987833581484739190884516495360, 126471836803773531260162073295520150179479188929946189994707625438864452265, [318246457, 33554167, 33548287, 1048573, 3967, 223], 318246457),
  (29570008373724228714126739899142605404897280, 14785069198598006446156069649530142021659785, [524221, 155383, 131071, 3967, 223], 524221),
  (2766799733636104873639489910626032223641056615759279487964097020752025186467840, 1383399867588744605457900430610270834513737892056726549114531272820430977959255, [4295032831, 2079833983, 116916223, 1048573, 262147, 16381, 607], 4295032831),
  (363069319990744526282338798141440, 181536972931370824297202827083615, [262147, 131071, 19423, 8191, 3967, 223], 262147),
  (25779634043447392982923598923104001861245634216275177183927594954358984133912309728426849359237016494328666989323641692678944736285182320401317764668898700072055456918982376130962408362475520, 12889817021723696730809405266404382706364571110716203325626278593056120086041836852332514351886659320389266742243282775122342392581313488982244164125808935396854015703618101597517177327848085, [288234774198222847, 70369817919487, 70369549481983, 4398113619967, 4259499997183, 274881314803, 17180131327, 4295032831, 2147483647, 116916223, 16381, 607], 288234774198222847),
  (137095356088320, 68570145959595, [8191, 223, 31, 607], 8191),
  (112828604807002728715549531138959605760, 56414765710169998677154064269661852445, [524287, 155383, 131071, 8191, 3967, 223], 524287),
  (853407931844340805109533652196859637733011366479515466478830367363542548480, 426703974670380034222623963670426275243888228200069845217885869409895018735, [1073733343, 33548287, 1048573, 262147, 3967, 223, 607], 1073733343),
  (5509807888993878007530434711019297650672013516854214399098880, 2754903970236172204042841880197764066672758345401317928994135, [2079833983, 1048573, 262147, 16381, 223, 607], 2079833983),
  (357693324452876969234200264510414153559111159397637808790342692716091435042790096958050132486509754943278289605380143070239508216429217340220878495307293187137661951425904640, 178846662226440394586047434034128978867081952434381428837714653648424359915561548330055762979811067821896169076896558176658281202884432658939572312524780506596487399301051755, [281427731283967, 70369549481983, 4398113619967, 4259499997183, 274881314803, 17180131327, 4295032831, 2147483647, 116916223, 607], 281427731283967),
  (69056821680837954109440, 34530751652923359693195, [126943, 8191, 223, 607], 126943),
  (1330298357907832355930717357980257054805897726767445438550972836085760, 665149179644279620109419296189214557378322196621559168511062487442985, [4295032831, 116916223, 16248703, 1048573, 262147, 16381, 607], 4295032831),
  (3372301427328590364791259701118389869894626885746182041108480, 1686150728904237996993008135854006003963075642580894364555735, [1272971263, 16248703, 1048573, 262147, 16381, 223], 1272971263),
  (477546321516776553813081429729534098911435330397178047439090561938863610401103455167964957935375021306947108022254896798715634972010510878457247383172754078865919048183330465775213682360320, 238773160758388760199437573651945457896976221906746530958545844964949708273807291295037745188160776722956983414551578641697233397185677490092534952891851727831238615373413819584050074928365, [4503668346847231, 83426717723911, 70369549481983, 4398113619967, 4259499997183, 274881314803, 4295032831, 2147483647, 116916223, 16381], 4503668346847231),
  (7042715829375336361242593553805730596981001916400834192583133927815333646984704730071040, 3521357915137835016714295684830730418398828980153350557638932388897704509736226622555305, [5090952703, 2147483647, 2079833983, 116916223, 1048573, 262147], 5090952703),
  (12887456822735282962030748251255108741415738729122369194752871589638264013773601610359885938229428875863165106123775661600666146132839037939026870331825066480753526684915127069077024769310720, 6443728411367641578303242839077864599320047389630972230568656854342938358850597317264441144511148290300937098204480410551331658942332168786417707576663869210919660217938785742646707424334485, [144090998383843327, 70369817919487, 70369549481983, 4398113619967, 4259499997183, 274881314803, 17180131327, 2147483647, 116916223, 607], 144090998383843327),
  (359995655375839069608446764713584268342596689468133143299333987347610992640, 179997831148438512468961247606711656764936962668838739440122602920082055695, [452936191, 33554167, 33548287, 1048573, 262147, 607], 452936191),
  (2824831730100995923159362413872263121847020305776640, 1412415884331675703312452972707285129244639405739305, [17326207, 1048573, 262147, 126943, 16381], 17326207),
  (537683716307842478264217603926926256700184167510977803940630896315767836067234757349171969494579649491322713504657017951829120158275537056947745164499661012312572699924784155612057078360186149356773048320, 268841858153921335579900310688436793293054439849037570912986142410347238570186531045177946010036705007200955819237987272301449523980814669142721996214372212564959202376798852919047471203571738859839411115, [9007474134745087, 562956395855863, 83426717723911, 4398113619967, 4259499997183, 274881314803, 4295032831, 2147483647, 116916223, 16381], 9007474134745087),
  (673355346501831103703214705163666367572869120, 336678021618245468039271761984298659766278685, [4194271, 524287, 262147, 16381, 3967, 223, 607], 4194271),
  (4240338748648522193348450177222001313166461366398581302967790801731184272867689278868309984632559658317299036737732379916883806126080, 2120169374324819152195333573111173907105525110010873893140138119722814846647784199759876349794339360131443634872367695009097378740885, [4398113619967, 274881314803, 34360131583, 17180131327, 4295032831, 2147483647, 2079833983, 116916223, 16381, 607], 4398113619967),
  (29573731263173099229090118705894980184965120, 14786930655058368523267528939785337806211395, [524287, 262111, 155383, 131071, 3967, 223], 524287)]

/-- 19 states, 375 nodes. -/
def fr12 : FixedCheck.Frontier := [
  (92177536996216820226450082897235804160, 46089080552866852500427771252863469845, [524287, 131071, 126943, 19423, 8191, 223], 524287),
  (1289861657756958720, 645025165145737845, [19423, 3967, 223], 19423),
  (612408447819520678067780997611520, 306205781815545211997914455653505, [524287, 131071, 16381, 3967, 223, 607], 524287),
  (351586474820977065002011428126720, 175795433488557743890183361909835, [262111, 126943, 19423, 223], 262111),
  (23766628741097163194215643320521542573560992415141087218658844652601963003295349111521280, 11883314373710245583794189082196497937770281214503759882859304868567819465383181640792745, [17180131327, 2147483647, 2079833983, 116916223, 1048573, 262147, 16381, 607], 17180131327),
  (71302430452410451230720, 35653641003444992463915, [131071, 8191, 3967, 223, 607], 131071),
  (726127560154216191599839952240640, 363069098358057179209785267819915, [524287, 131071, 19423, 8191, 3967, 223], 524287),
  (2769418194002043543482386119664878174296370889495087837899978178560, 1384709156103977302800957681141932319242327721562305762897800366505, [116916223, 33548287, 4194271, 1048573, 262147, 3967, 607], 116916223),
  (90699202560, 45535916895, [1213, 7, 31], 1213),
  (537675511905434905982526637073699765930372507192757433406594668502499156354618802957388597039638621396543736323099091167209178203023677477908697958611885691191999560988694827013029011956242614931087687680, 268837755952717549437127728831661926596273071357067184238055766180954349779825824099384251971986738233386076580583557954288037734592279684530772347777336040225773591651628504479078186855199010305101255595, [9007336691597311, 562956395855863, 83426717723911, 4398113619967, 4259499997183, 274881314803, 2147483647, 116916223, 16381], 9007336691597311),
  (51559268074890391563375075843614846863892427406859385113688064983733182980689015025733806534876005787715547792865378289399991243084166973345465171483211498497201826800720210463282577088184320, 25779634037445196305102603405674889238938752084910700031259014044362339027075540666367894575818005498302042720302069520300942262341535827666827159488097821841083725568666458262585954019969685, [576469548262227967, 70369817919487, 70369549481983, 4398113619967, 4259499997183, 274881314803, 17180131327, 2147483647, 116916223, 16381, 607], 576469548262227967),
  (5689006230305006024409663236493534771810998309867192875745280, 2844503141771946614556267968197209480869195226388814014808535, [2147477503, 16248703, 262147, 16381, 223, 607], 2147477503),
  (621942113938730566928598529589567815680, 310971892906638672717183008347172387715, [2031103, 262147, 131071, 16381, 223, 607], 2031103),
  (12233392824200397597745783189115612869696837555026174935040, 6116696554787171758234023953635781573707384365100155896535, [17326207, 4194271, 1048573, 262147, 16381, 3967], 17326207),
  (5539913636430482418822021120, 2770018527043031480722549365, [524287, 19423, 8191, 3967, 223], 524287),
  (204156122713043698970592813041082722583553424708468427689484620567204554192482005271772167804026880, 102078061362884914978351853724645614466172447274595511691720448207936536969500180283044262411175255, [34360131583, 4295032831, 2147483647, 2079833983, 116916223, 1048573, 16381, 607], 34360131583),
  (1191362311212281641398347245389290542327573638021120, 595681261734880484400209406919321120984606901221185, [7077127, 1048573, 262147, 131071, 16381, 607], 7077127),
  (32424591360, 16254783195, [433, 607], 433),
  (14088226216646462948133687007379469084132346089834609318091717484501358928711207920599040, 7044113109915707615428449029421384853523691217117007184821688377997104919255988244923305, [10183925503, 2147483647, 2079833983, 116916223, 1048573, 262147, 16381], 10183925503)]

def fr65537 : FixedCheck.Frontier :=
  fr0 ++ (fr1 ++ (fr2 ++ (fr3 ++ (fr4 ++ (fr5 ++ (fr6 ++ (fr7 ++ (fr8 ++ (fr9 ++ (fr10 ++ (fr11 ++ (fr12))))))))))))

end FixedFront

/-- The whole q = 167772161 search (1106 nodes) in one kernel evaluation. -/
theorem FixedFront.root167772161 : FixedCheck.root 167772161 53 [] = true := by
  decide +kernel

/-- The q = 65537 search down to the frontier (793 nodes); frontier states hold by the chunks. -/
theorem FixedFront.root65537 : FixedCheck.root 65537 75 FixedFront.fr65537 = true := by
  decide +kernel

/-- 1 frontier states, 1495 nodes. -/
theorem FixedFront.chunk0 : FixedFront.fr0.all FixedFront.F65537 = true := by
  decide +kernel

/-- 2 frontier states, 1497 nodes. -/
theorem FixedFront.chunk1 : FixedFront.fr1.all FixedFront.F65537 = true := by
  decide +kernel

/-- 2 frontier states, 1490 nodes. -/
theorem FixedFront.chunk2 : FixedFront.fr2.all FixedFront.F65537 = true := by
  decide +kernel

/-- 3 frontier states, 1500 nodes. -/
theorem FixedFront.chunk3 : FixedFront.fr3.all FixedFront.F65537 = true := by
  decide +kernel

/-- 3 frontier states, 1500 nodes. -/
theorem FixedFront.chunk4 : FixedFront.fr4.all FixedFront.F65537 = true := by
  decide +kernel

/-- 3 frontier states, 1500 nodes. -/
theorem FixedFront.chunk5 : FixedFront.fr5.all FixedFront.F65537 = true := by
  decide +kernel

/-- 3 frontier states, 1495 nodes. -/
theorem FixedFront.chunk6 : FixedFront.fr6.all FixedFront.F65537 = true := by
  decide +kernel

/-- 4 frontier states, 1499 nodes. -/
theorem FixedFront.chunk7 : FixedFront.fr7.all FixedFront.F65537 = true := by
  decide +kernel

/-- 5 frontier states, 1500 nodes. -/
theorem FixedFront.chunk8 : FixedFront.fr8.all FixedFront.F65537 = true := by
  decide +kernel

/-- 9 frontier states, 1500 nodes. -/
theorem FixedFront.chunk9 : FixedFront.fr9.all FixedFront.F65537 = true := by
  decide +kernel

/-- 12 frontier states, 1499 nodes. -/
theorem FixedFront.chunk10 : FixedFront.fr10.all FixedFront.F65537 = true := by
  decide +kernel

/-- 28 frontier states, 1498 nodes. -/
theorem FixedFront.chunk11 : FixedFront.fr11.all FixedFront.F65537 = true := by
  decide +kernel

/-- 19 frontier states, 375 nodes. -/
theorem FixedFront.chunk12 : FixedFront.fr12.all FixedFront.F65537 = true := by
  decide +kernel

/-
# No finite candidate for the two fixed bases

The `finite` hypothesis of `H1_of_certificates` (`FixedObligations.lean`), from the kernel checks
`Root167772161`, `Root65537` and `Chunk65537_*` and the soundness theorem `FixedCert.refute`.
-/

namespace FixedCert
open FixedSupport

theorem bits_65537 : bits 65537 = 75 := by decide
theorem bits_167772161 : bits 167772161 = 53 := by decide

theorem front65537 : ∀ s ∈ FixedFront.fr65537,
    FixedCheck.closed 65537 (bits 65537) [] 64 s.1 s.2.1 s.2.2.1 s.2.2.2 = true := by
  have hall : FixedFront.fr65537.all FixedFront.F65537 = true := by
    simp only [FixedFront.fr65537, List.all_append, FixedFront.chunk0, FixedFront.chunk1,
      FixedFront.chunk2, FixedFront.chunk3, FixedFront.chunk4, FixedFront.chunk5,
      FixedFront.chunk6, FixedFront.chunk7, FixedFront.chunk8, FixedFront.chunk9,
      FixedFront.chunk10, FixedFront.chunk11, FixedFront.chunk12, Bool.and_self]
  intro s hs
  rw [bits_65537]
  exact List.all_eq_true.mp hall s hs

theorem finite : ∀ q : ℕ, (q = 65537 ∨ q = 167772161) → ∀ X : Finset ℕ, Data q X → Gap q X → False := by
  rintro q hq X c gap
  rcases hq with rfl | rfl
  · exact refute (Or.inl rfl) c gap FixedFront.fr65537
      (by rw [bits_65537]; exact FixedFront.root65537) front65537
  · exact refute (Or.inr rfl) c gap []
      (by rw [bits_167772161]; exact FixedFront.root167772161) (by simp)

end FixedCert

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R3.H1 := by
  exact SingletonStep.H1_of_finite FixedCert.finite
