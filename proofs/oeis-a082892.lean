import OMAStatements.S_oeis_a082892

-- Problem: oeis-a082892
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a082892.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open Finset Filter
open scoped Classical

namespace A082892

theorem small_product (ε : ℝ) (hε : 0 < ε) :
    ∃ z : ℕ, ∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ)) ≤ ε := by
  classical
  let f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => 1 / (n : ℝ))
  have hf (n : ℕ) : 0 ≤ f n := by
    by_cases h : n.Prime <;> simp [f, h]
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).mp not_summable_one_div_on_primes
  obtain ⟨z, hz⟩ := ((tendsto_atTop.1 h) (-Real.log ε)).exists
  have heq : ∑ p ∈ range z, f p = ∑ p ∈ z.primesBelow, (1 / (p : ℝ)) := by
    simp [Nat.primesBelow, sum_filter, f, Set.indicator]
    apply sum_congr rfl
    intro i hi
    by_cases hp : i.Prime <;> simp [hp]
  rw [heq] at hz
  refine ⟨z, le_trans (Finset.prod_le_prod (g := fun p : ℕ => Real.exp (-(1/(p:ℝ)))) ?_ ?_) ?_⟩
  · intro p hp
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hp')
  · intro p hp
    linarith [Real.add_one_le_exp (-(1 / (p:ℝ)))]
  · rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Real.exp_log hε]
    exact Real.exp_le_exp.mpr (by linarith)

private theorem sieve_one (R : Finset ℕ) (p : ℕ) (hp : 0 < p) :
    ∃ a : ℕ, a < p ∧ ((R.filter (fun n => n % p ≠ a)).card : ℝ) ≤
      R.card * (1 - 1 / (p : ℝ)) := by
  classical
  have hr : (range p).Nonempty := ⟨0, mem_range.mpr hp⟩
  obtain ⟨a, ha, hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (M := ℝ) (s := R) (t := range p) (f := fun n => n % p) (b := (R.card:ℝ) / p)
    (fun n _ => mem_range.mpr (Nat.mod_lt _ hp)) hr (by
      rw [card_range, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ (by positivity)])
  have hc := R.card_filter_add_card_filter_not (fun n => n % p = a)
  have hd : ((R.filter (fun n => n % p = a)).card : ℝ) +
      ((R.filter (fun n => n % p ≠ a)).card : ℝ) = R.card := by exact_mod_cast hc
  refine ⟨a, mem_range.mp ha, ?_⟩
  rw [mul_sub, mul_one, mul_one_div]
  linarith

private theorem sieve_many (R T : Finset ℕ) (hT : ∀ p ∈ T, 0 < p) :
    ∃ a : ℕ → ℕ, ((R.filter (fun n => ∀ p ∈ T, n % p ≠ a p)).card : ℝ) ≤
      R.card * ∏ p ∈ T, (1 - 1 / (p:ℝ)) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert p T hnot ih =>
    obtain ⟨a, ha⟩ := ih (fun q hq => hT q (mem_insert_of_mem hq))
    let U := R.filter (fun n => ∀ q ∈ T, n % q ≠ a q)
    have hp := hT p (mem_insert_self ..)
    obtain ⟨b, _, hb⟩ := sieve_one U p hp
    let a' := Function.update a p b
    have heq : R.filter (fun n => ∀ q ∈ insert p T, n % q ≠ a' q) =
        U.filter (fun n => n % p ≠ b) := by
      ext n
      simp only [U, mem_filter, forall_mem_insert, a', Function.update_self]
      constructor
      · rintro ⟨hn, h, ht⟩
        refine ⟨⟨hn, fun q hq => ?_⟩, h⟩
        simpa [Function.update_of_ne (show q ≠ p from fun e => hnot (e ▸ hq))] using ht q hq
      · rintro ⟨⟨hn, ht⟩, h⟩
        refine ⟨hn, h, fun q hq => ?_⟩
        simpa [Function.update_of_ne (show q ≠ p from fun e => hnot (e ▸ hq))] using ht q hq
    refine ⟨a', ?_⟩
    rw [heq, prod_insert hnot]
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
    calc
      _ ≤ _ := hb
      _ ≤ (R.card * ∏ q ∈ T, (1 - 1 / (q:ℝ))) * (1 - 1 / (p:ℝ)) :=
        mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hp'))
      _ = _ := by ring

private theorem rough_card (A y : ℕ) :
    (Nat.roughNumbersUpTo (A * (16*y)) (y+1)).card ≤ 16*A * Nat.primeCounting (A*(16*y)) := by
  let L := A*(16*y)
  let S := (L+1).primesBelow \ (y+1).primesBelow
  have hc : S.card ≤ Nat.primeCounting L := by
    calc
      _ ≤ (L+1).primesBelow.card := card_le_card sdiff_subset
      _ = _ := Nat.primesLE_card_eq_primeCounting L
  calc
    _ ≤ ∑ p ∈ S, L / p := Nat.roughNumbersUpTo_card_le .. 
    _ ≤ ∑ _p ∈ S, (16*A) := by
      apply sum_le_sum
      intro p hp
      have hs := mem_sdiff.mp hp
      have hprime := Nat.prime_of_mem_primesBelow hs.1
      have hy : y < p := by
        by_contra! h
        exact hs.2 (Nat.mem_primesBelow.mpr ⟨by omega, hprime⟩)
      exact Nat.div_le_of_le_mul (by dsimp [L]; nlinarith)
    _ = 16*A*S.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hc

set_option maxHeartbeats 800000 in
private theorem survivors_card (A z y : ℕ) :
    (((Finset.Icc 1 (A*(16*y))).filter
        (fun n => ∀ p, p.Prime → z ≤ p → p ≤ y → ¬ p ∣ n)).card : ℝ) ≤
      (2:ℝ)^z * Real.sqrt (A*(16*y):ℕ) + 16*(A:ℝ)*(Nat.primeCounting (A*(16*y)):ℝ) := by
  classical
  let L := A*(16*y)
  let R := (Finset.Icc 1 L).filter (fun n => ∀ p, p.Prime → z ≤ p → p ≤ y → ¬ p ∣ n)
  have hsub : R ⊆ Nat.smoothNumbersUpTo L z ∪ Nat.roughNumbersUpTo L (y+1) := by
    intro n hn
    obtain ⟨hi, h⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnL⟩ := mem_Icc.mp hi
    by_cases hs : n ∈ Nat.smoothNumbers (y+1)
    · apply mem_union_left
      apply Nat.mem_smoothNumbersUpTo.mpr
      refine ⟨hnL, Nat.mem_smoothNumbers'.mpr (fun p hp hd => ?_)⟩
      have := Nat.mem_smoothNumbers'.mp hs p hp hd
      by_contra! hz
      exact h p hp hz (by omega) hd
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hs⟩
  have hpr : z.primesBelow.card ≤ z := by
    rw [Nat.primesBelow_eq_filter_range]
    simpa only [card_range] using
      (card_le_card (filter_subset Nat.Prime (range z)))
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hpr
  have hr : R.card ≤ 2 ^ z * L.sqrt + 16*A * Nat.primeCounting L :=
    (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add
      ((Nat.smoothNumbersUpTo_card_le L z).trans (Nat.mul_le_mul_right _ hp)) (rough_card A y)))
  change (R.card : ℝ) ≤ _
  have hr' : (R.card:ℝ) ≤ (2:ℝ)^z * (L.sqrt:ℝ) + 16*(A:ℝ)*Nat.primeCounting L := by
    exact_mod_cast hr
  exact hr'.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.nat_sqrt_le_real_sqrt (a := L))
    (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) z)) le_rfl)


theorem cover_of_counts (A z y : ℕ) (hz : z ≤ y)
    (hpr : ∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ)) ≤ 1 / (4096 * (A : ℝ)^2))
    (hcount : ((2:ℝ)^z * Real.sqrt (A*(16*y):ℕ) + 16*(A:ℝ)*(Nat.primeCounting (A*(16*y)):ℝ))
      / (4096*(A:ℝ)^2) ≤ (Nat.primeCounting (16*y):ℝ) - Nat.primeCounting y)
    (hA : 0 < A) :
    ∃ c : ℕ → ℕ, ∀ n, 1 ≤ n → n ≤ A*(16*y) →
      ∃ p, p.Prime ∧ p ≤ 16*y ∧ n ≡ c p [MOD p] := by
  classical
  let L := A*(16*y)
  let T := z.primesBelow
  let R := (Finset.Icc 1 L).filter (fun n => ∀ p, p.Prime → z ≤ p → p ≤ y → ¬ p ∣ n)
  obtain ⟨a, ha⟩ := sieve_many R T (fun _ hp => (Nat.prime_of_mem_primesBelow hp).pos)
  let V := R.filter (fun n => ∀ p ∈ T, n % p ≠ a p)
  let B := (16*y).primesLE \ y.primesLE
  have hsub : y.primesLE ⊆ (16*y).primesLE := by
    intro p hp
    obtain ⟨hp', h⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, h⟩
  have hB : (B.card:ℝ) = (Nat.primeCounting (16*y):ℝ) - Nat.primeCounting y := by
    have h := card_le_card hsub
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at h
    simp [B, card_sdiff_of_subset hsub, Nat.cast_sub h]
  have hv : (V.card:ℝ) ≤ B.card := by
    rw [hB]
    refine ha.trans ((mul_le_mul_of_nonneg_left hpr (by positivity)).trans ?_)
    rw [mul_one_div]
    exact (div_le_div_of_nonneg_right (survivors_card A z y) (by positivity)).trans hcount
  have hv' : Fintype.card V ≤ Fintype.card B := by
    simp only [Fintype.card_coe]
    exact_mod_cast hv
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hv'
  let b (p : ℕ) := if h : ∃ v : V, (e v : ℕ) = p then (h.choose : ℕ) else 0
  let c (p : ℕ) := if p < z then a p else if p ≤ y then 0 else b p
  refine ⟨c, fun n hn1 hnL => ?_⟩
  by_cases hmid : ∃ p, p.Prime ∧ z ≤ p ∧ p ≤ y ∧ p ∣ n
  · obtain ⟨p, hp, hpz, hpy, hd⟩ := hmid
    exact ⟨p, hp, by omega, by simpa [c, not_lt.mpr hpz, hpy] using
      (Nat.modEq_zero_iff_dvd.mpr hd : n ≡ 0 [MOD p])⟩
  have hnR : n ∈ R := mem_filter.mpr ⟨mem_Icc.mpr ⟨hn1, hnL⟩,
    fun p hp hpz hpy hd => hmid ⟨p, hp, hpz, hpy, hd⟩⟩
  by_cases hsmall : ∃ p ∈ T, n % p = a p
  · obtain ⟨p, hp, heq⟩ := hsmall
    obtain ⟨hpz, hpp⟩ := Nat.mem_primesBelow.mp hp
    refine ⟨p, hpp, by omega, ?_⟩
    change n % p = c p % p
    rw [show c p = a p by simp [c, hpz], ← heq, Nat.mod_mod]
  have hnV : n ∈ V := mem_filter.mpr ⟨hnR, fun p hp h => hsmall ⟨p, hp, h⟩⟩
  let v : V := ⟨n, hnV⟩
  let q := (e v : ℕ)
  have hqB : q ∈ B := (e v).property
  obtain ⟨hmem, hnon⟩ := mem_sdiff.mp hqB
  obtain ⟨hqx, hqp⟩ := Nat.mem_primesLE.mp hmem
  have hqy : y < q := by
    by_contra! h
    exact hnon (Nat.mem_primesLE.mpr ⟨h, hqp⟩)
  have hex : ∃ v' : V, (e v' : ℕ) = q := ⟨v, rfl⟩
  have hval : hex.choose = v := e.injective (Subtype.ext hex.choose_spec)
  have hcv : c q = n := by
    simp only [c, if_neg (show ¬ q < z by omega), if_neg (not_le.mpr hqy), b, dif_pos hex, hval, v]
  exact ⟨q, hqp, hqx, by rw [hcv]⟩

end A082892

namespace A082892

open Finset
open OMA.S_oeis_a082892

theorem log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num

theorem prime_upper (n : ℕ) (hn : 1 < n) :
    (Nat.primeCounting n : ℝ)*Real.log n ≤ 4*Real.log 2*n + Real.sqrt n * Real.log n := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hd := Real.log_pos hn'
  have h := Chebyshev.pi_le_log4_mul_div hn'
  rw [Nat.floor_natCast, Real.log_sqrt (by positivity), log_four_eq] at h
  have h' : (Nat.primeCounting n : ℝ) - Real.sqrt n ≤ (2*Real.log 2*n)/(Real.log n/2) := by
    linarith
  have hh := (le_div_iff₀ (by positivity : 0 < Real.log n/2)).1 h'
  linarith

theorem prime_difference (y : ℕ) (hy : 16 ≤ y) :
    4*Real.log 2*y - (Real.sqrt y + 2)*Real.log y ≤
      ((Nat.primeCounting (16*y) : ℝ)-Nat.primeCounting y)*Real.log y := by
  let n := 16*y
  have hn : 1 < n := by dsimp [n]; omega
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hy' : (16:ℝ) ≤ y := by exact_mod_cast hy
  have hlog := Real.log_pos hn'
  have hlow := (div_le_iff₀ hlog).1 (Chebyshev.pi_ge n)
  have herr : Real.log ((n:ℝ)+1) ≤ 2*Real.log n := by
    have ht : (n:ℝ)+1 ≤ (n:ℝ)^2 := by
      have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      nlinarith [sq_nonneg ((n:ℝ)-2)]
    simpa [Real.log_pow] using Real.log_le_log (by positivity) ht
  have hlog' : Real.log n ≤ 2*Real.log y := by
    dsimp [n]
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<16) hy']
  have ht := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ (Nat.primeCounting n:ℝ) by positivity)
  have hval : (n:ℝ) = 16*(y:ℝ) := by simp [n]
  rw [hval] at hlow
  change (16:ℝ)*y*Real.log 2 - Real.log (16*y+1) ≤ _ at hlow
  rw [hval] at herr
  have hfix : Real.log (16*(y:ℝ)) = Real.log n := by rw [hval]
  rw [hfix] at herr
  rw [hfix] at hlow
  have hu := prime_upper y (by omega)
  change _ ≤ ((Nat.primeCounting n:ℝ)-Nat.primeCounting y)*_ 
  linarith

set_option maxHeartbeats 1600000 in
theorem counts_at (A z : ℕ) (hA : 0 < A) :
    ∃ y : ℕ, z ≤ y ∧ 3 ≤ 16*y ∧
      ((2:ℝ)^z * Real.sqrt (A*(16*y):ℕ) + 16*(A:ℝ)*Nat.primeCounting (A*(16*y))) /
        (4096*(A:ℝ)^2) ≤ (Nat.primeCounting (16*y):ℝ) - Nat.primeCounting y := by
  let w : ℕ := 32*2^z*A
  let y := w^4
  let L := A*(16*y)
  have hpow : 1 ≤ (2:ℕ)^z := Nat.one_le_pow _ _ (by decide)
  have hw32 : 32 ≤ w := by dsimp [w]; nlinarith
  have hzw : z ≤ w := by
    have hh : z < 2^z := Nat.lt_two_pow_self
    dsimp [w]
    nlinarith
  have hwy : w ≤ y := by dsimp [y]; exact Nat.le_self_pow (by decide) _
  have hy : 16 ≤ y := by omega
  refine ⟨y, hzw.trans hwy, by omega, ?_⟩
  change ((2:ℝ)^z * Real.sqrt L + 16*(A:ℝ)*Nat.primeCounting L) / _ ≤ _
  have hw : (32:ℝ) ≤ w := by exact_mod_cast hw32
  have ha : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hy' : (16:ℝ) ≤ y := by exact_mod_cast hy
  have hwp : 0 < (w:ℝ) := by linarith
  have ha' : 0 < (A:ℝ) := by linarith
  have hypos : 0 < (y:ℝ) := by linarith
  have hd := Real.log_pos (by linarith : (1:ℝ) < y)
  have hyw : (y:ℝ) = (w:ℝ)^4 := by simp [y]
  have hwval : (w:ℝ) = 32*(2:ℝ)^z*A := by simp [w]
  have hL : (L:ℝ) = 16*(A:ℝ)*y := by simp [L]; ring
  have hs : Real.sqrt y = (w:ℝ)^2 := by
    rw [hyw, show (w:ℝ)^4 = ((w:ℝ)^2)^2 by ring, Real.sqrt_sq (by positivity)]
  have hlog : Real.log y ≤ 4*(w:ℝ) := by
    rw [hyw, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hwp]
  have hsL : Real.sqrt L ≤ 4*(A:ℝ)*w^2 := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    rw [hL,hyw]
    nlinarith [mul_nonneg (mul_nonneg ha'.le (sub_nonneg.mpr ha)) (sq_nonneg ((w:ℝ)^2))]
  have hsLd : Real.sqrt L * Real.log y ≤ 16*(A:ℝ)*w^3 := by
    calc
      _ ≤ (4*(A:ℝ)*w^2) * (4*w) := mul_le_mul hsL hlog hd.le (by positivity)
      _ = _ := by ring
  have hsmooth : (2:ℝ)^z * Real.sqrt L * Real.log y ≤ (y:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hsLd (show 0 ≤ (2:ℝ)^z by positivity)
    have he : (2:ℝ)^z * (16*(A:ℝ)*w^3) = (w:ℝ)^4/2 := by
      calc
        _ = (32*(2:ℝ)^z*A)*w^3/2 := by ring
        _ = _ := by rw [← hwval]; ring
    rw [he] at h
    nlinarith [hyw]
  have hsLd' : Real.sqrt L * Real.log y ≤ (A:ℝ)*y := by
    calc
      _ ≤ 16*(A:ℝ)*w^3 := hsLd
      _ ≤ _ := by
        rw [hyw]
        nlinarith only [mul_nonneg (show 0 ≤ (A:ℝ)*w^3 by positivity) (show 0 ≤ (w:ℝ)-16 by linarith)]
  have ht : y ≤ L := by dsimp [L]; nlinarith
  have ht' : (y:ℝ) ≤ L := by exact_mod_cast ht
  have hu := prime_upper L (by omega)
  have hratio := Real.log_le_log hypos ht'
  have hpi : (Nat.primeCounting L:ℝ)*Real.log y ≤ 65*(A:ℝ)*y := by
    have h' := mul_le_mul_of_nonneg_right hratio (show 0 ≤ Real.sqrt L by positivity)
    have hdiff : ((Nat.primeCounting L:ℝ) - Real.sqrt L)*Real.log y ≤ 4*Real.log 2*L := by
      by_cases hc : 0 ≤ (Nat.primeCounting L:ℝ) - Real.sqrt L
      · have hm := mul_le_mul_of_nonneg_left hratio hc
        linarith
      · have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) hd.le
        exact hm.trans (by positivity)
    have hmain : 4*Real.log 2*L ≤ 64*(A:ℝ)*y := by
      rw [hL]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ 1-Real.log 2 by linarith [Real.log_two_lt_d9])
        (show 0 ≤ (A:ℝ)*y by positivity)]
    linarith
  have herr : (Real.sqrt y + 2)*Real.log y ≤ (y:ℝ) := by
    rw [hs]
    calc
      _ ≤ ((w:ℝ)^2+2)*(4*w) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ _ := by rw [hyw]; nlinarith only [mul_nonneg (show 0 ≤ (w:ℝ)-8 by linarith) (show 0 ≤ (w:ℝ)^3 by positivity),
                              mul_nonneg hwp.le (show 0 ≤ (w:ℝ)^2-2 by nlinarith)]
  have hdown := prime_difference y hy
  have hlower : (y:ℝ) ≤ ((Nat.primeCounting (16*y):ℝ)-Nat.primeCounting y)*Real.log y := by
    nlinarith [mul_nonneg (show 0 ≤ Real.log 2 - 1/2 by linarith [Real.log_two_gt_d9]) hypos.le]
  apply (div_le_iff₀ (by positivity)).2
  apply le_of_mul_le_mul_right (a := Real.log y) _ hd
  have hmul := mul_le_mul_of_nonneg_left hpi (show 0 ≤ 16*(A:ℝ) by positivity)
  have hden := mul_le_mul_of_nonneg_right hlower (show 0 ≤ 4096*(A:ℝ)^2 by positivity)
  have hay : (y:ℝ) ≤ (A:ℝ)^2*y := by
    apply le_mul_of_one_le_left hypos.le
    nlinarith [sq_nonneg ((A:ℝ)-1)]
  nlinarith

end A082892

namespace A082892

open Finset
open OMA.S_oeis_a082892

theorem interval_of_cover (x L : ℕ) (hx : 3 ≤ x) (c : ℕ → ℕ)
    (hc : ∀ n, 1 ≤ n → n ≤ L → ∃ p, p.Prime ∧ p ≤ x ∧ n ≡ c p [MOD p]) :
    ∃ N : ℕ, 3 ≤ N ∧ N < 2 * 4^x ∧ ∀ n, 1 ≤ n → n ≤ L → ¬ (N+n).Prime := by
  classical
  let r (p : ℕ) := p - c p % p
  have hs : ∀ p ∈ x.primesLE, id p ≠ 0 := fun _ h => (Nat.prime_of_mem_primesLE h).ne_zero
  have pp : Set.Pairwise (x.primesLE : Set ℕ) (fun p q => Nat.Coprime (id p) (id q)) :=
    fun _ hp _ hq h => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).2 h
  let k := Nat.chineseRemainderOfFinset r id x.primesLE hs pp
  have hk : k.val < primorial x := Nat.chineseRemainderOfFinset_lt_prod r id hs pp
  have hpBound : primorial x ≤ 4^x := primorial_le_four_pow x
  have hxP : x ≤ primorial x := le_primorial_self
  refine ⟨k.val + primorial x, by omega, by omega, ?_⟩
  intro n h1 hn hprime
  obtain ⟨p, hp, hpx, hnc⟩ := hc n h1 hn
  have hkmod : k.val ≡ r p [MOD p] := k.property p (Nat.mem_primesLE.2 ⟨hpx,hp⟩)
  have hPmod := Nat.modEq_zero_iff_dvd.2 (hp.dvd_primorial_iff.2 hpx)
  have hsum := (hkmod.add hPmod).add (hnc.trans (Nat.mod_modEq (c p) p).symm)
  have hr : r p + 0 + c p % p = p := by
    dsimp [r]
    have := Nat.mod_lt (c p) hp.pos
    omega
  rw [hr] at hsum
  have hd := Nat.modEq_zero_iff_dvd.1 (hsum.trans (Nat.modEq_zero_iff_dvd.2 (dvd_refl p)))
  rcases hprime.eq_one_or_self_of_dvd p hd with h | h
  · exact hp.ne_one h
  · omega

theorem gap_of_interval (N L : ℕ) (hN : 3 ≤ N)
    (hn : ∀ n, 1 ≤ n → n ≤ L → ¬ (N+n).Prime) :
    ∃ p q : ℕ, 3 ≤ p ∧ p ≤ N ∧ N+L < q ∧ p.Prime ∧ q.Prime ∧
      ∀ m, p < m → m < q → ¬ m.Prime := by
  classical
  have h3 : 3 ∈ N.primesLE := Nat.mem_primesLE.2 ⟨hN,Nat.prime_three⟩
  let p := N.primesLE.max' ⟨3,h3⟩
  have hp := Nat.mem_primesLE.1 (N.primesLE.max'_mem ⟨3,h3⟩)
  have hp3 : 3 ≤ p := Finset.le_max' _ _ h3
  have hex : ∃ q : ℕ, p < q ∧ q.Prime := by
    obtain ⟨q,hq,hp'⟩ := Nat.exists_infinite_primes (p+1)
    exact ⟨q,by omega,hp'⟩
  let q := Nat.find hex
  obtain ⟨hpq,hq⟩ : p < q ∧ q.Prime := Nat.find_spec hex
  have hqN : N < q := by
    by_contra! h
    have : q ≤ p := Finset.le_max' _ _ (Nat.mem_primesLE.2 ⟨h,hq⟩)
    omega
  refine ⟨p,q,hp3,hp.1,?_,hp.2,hq,?_⟩
  · by_contra! h
    have hf := hn (q-N) (by omega) (by omega)
    rw [Nat.add_sub_of_le hqN.le] at hf
    exact hf hq
  · intro m hm hmq hm'
    exact Nat.find_min hex hmq ⟨hm,hm'⟩

theorem term_of_interval (M x L N : ℕ) (hx : 3 ≤ x)
    (hL : 2*(M+1)*x ≤ L) (hN : 3 ≤ N) (hbound : N < 2*4^x)
    (hn : ∀ n, 1 ≤ n → n ≤ L → ¬ (N+n).Prime) :
    ∃ n : ℕ, 1 ≤ n ∧ M < a n := by
  obtain ⟨p,q,h3,hpN,hqL,hp,hq,hbetween⟩ := gap_of_interval N L hN hn
  obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
  let n := j-i
  have he : p + 2*n = q := by dsimp [n]; omega
  have hn1 : 1 ≤ n := by omega
  let G : Set ℕ := {t | t.Prime ∧ (t+2*n).Prime ∧
    ∀ m, t < m → m < t+2*n → ¬ m.Prime}
  have hpG : p ∈ G := ⟨hp,he ▸ hq,he ▸ hbetween⟩
  have hg : gapStart n ∈ G := Nat.sInf_mem ⟨p,hpG⟩
  have hgp : gapStart n ≤ p := Nat.sInf_le hpG
  have hg2 : 2 ≤ gapStart n := hg.1.two_le
  have hpos : 0 < Real.log (gapStart n) := Real.log_pos (by exact_mod_cast (by omega : 1 < gapStart n))
  have hbn : (gapStart n : ℝ) ≤ 2*4^x := by exact_mod_cast (by omega : gapStart n ≤ 2*4^x)
  have hlog := Real.log_le_log (by positivity : 0 < (gapStart n : ℝ)) hbn
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
  have hfour : Real.log 4 = 2 * Real.log 2 := by
    convert Real.log_pow (2:ℝ) 2 using 1 <;> norm_num
  have hlt := Real.log_two_lt_d9
  rw [hfour] at hlog
  have hx' : (3:ℝ) ≤ x := by exact_mod_cast hx
  have hlog' : Real.log (gapStart n) ≤ 2*x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hlt)) (sub_nonneg.mpr hx')]
  have hgap : 2*(M+1)*x ≤ 2*n := by omega
  refine ⟨n,hn1,Nat.lt_of_succ_le (Nat.le_floor ?_)⟩
  apply (le_div_iff₀ hpos).2
  have hreal : 2*((M:ℝ)+1)*x ≤ 2*(n:ℝ) := by exact_mod_cast hgap
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ (M:ℝ)+1 by positivity) (sub_nonneg.mpr hlog')]

end A082892

theorem OMA.solution : type_of% @OMA.S_oeis_a082892.main := by
  intro M
  let A := 2*(M+1)
  have hA : 0 < A := by dsimp [A]; omega
  obtain ⟨z,hz⟩ := A082892.small_product (1/(4096*(A:ℝ)^2)) (by positivity)
  obtain ⟨y,hzy,hx,hcount⟩ := A082892.counts_at A z hA
  obtain ⟨c,hc⟩ := A082892.cover_of_counts A z y hzy hz hcount hA
  obtain ⟨N,hN,hbound,hn⟩ := A082892.interval_of_cover (16*y) (A*(16*y)) hx c hc
  exact A082892.term_of_interval M (16*y) (A*(16*y)) N hx le_rfl hN hbound hn
