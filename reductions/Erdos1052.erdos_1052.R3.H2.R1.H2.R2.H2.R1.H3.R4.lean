import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
For a unitary perfect n, write a for the exponent of 2. The product of the
unitary abundancy factors outside two small sets tends uniformly to one as
a increases. For simple odd primes the cutoff is a fixed power of a strictly below one
(the power depends on the desired count). For the
remaining odd prime powers one may use any cutoff tending to infinity.
Products below two with boundedly many abundancy factors stay a positive
distance below two.
-/

-- Credit: @donghanee

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R4

open Finset Filter
open scoped BigOperators Topology

/-- Products of at most k factors cannot approach a fixed target strictly from below. -/
theorem finite_length_gap (k : ℕ) (t : ℝ) :
    ∃ u < t, ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.card ≤ k →
      (∏ p ∈ s, (1 + (f p : ℝ)⁻¹)) < t → (∏ p ∈ s, (1 + (f p : ℝ)⁻¹)) ≤ u := by
  classical
  let w := fun m : ℕ => (1 : ℝ) + (m : ℝ)⁻¹
  change ∃ u < t, ∀ (s : Finset ℕ) (f : ℕ → ℕ), s.card ≤ k →
    (∏ p ∈ s, w (f p)) < t → (∏ p ∈ s, w (f p)) ≤ u
  have hw (m : ℕ) : 1 ≤ w m := by dsimp [w]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) m)]
  induction k generalizing t with
  | zero =>
    by_cases ht : 1 < t
    · refine ⟨1, ht, ?_⟩
      intro s f h _
      have := Finset.card_eq_zero.mp (by omega : s.card = 0)
      simp [this]
    · refine ⟨t-1, by linarith, ?_⟩
      intro s f _ h
      exact False.elim (ht (lt_of_le_of_lt (Finset.one_le_prod fun p _ => hw (f p)) h))
  | succ k ih =>
    by_cases ht : 1 < t
    · have htend : Tendsto (fun m : ℕ => w m ^ (k+1)) atTop (𝓝 1) := by
        simpa [w] using (tendsto_const_nhds (x := (1:ℝ))).add
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))) |>.pow (k+1)
      obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds ht))
      choose u hu hbound using fun m : ℕ => ih (t / w m)
      let vals := (range (M+1)).image (fun m => u m * w m)
      have hv : vals.Nonempty := ⟨_, mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩⟩
      refine ⟨max (w (M+1) ^ (k+1)) (vals.max' hv), max_lt (hM _ (by omega)) ?_, ?_⟩
      · obtain ⟨m, _, he⟩ := mem_image.mp (max'_mem vals hv)
        rw [← he]
        exact (lt_div_iff₀ (lt_of_lt_of_le zero_lt_one (hw m))).mp (hu m)
      · intro s f hk hprod
        by_cases hsmall : ∃ p ∈ s, f p ≤ M
        · obtain ⟨p, hp, hm⟩ := hsmall
          have hsplit := Finset.prod_erase_mul s (fun p => w (f p)) hp
          have hpos := lt_of_lt_of_le zero_lt_one (hw (f p))
          have hrest := hbound (f p) (s.erase p) f
            (by rw [card_erase_of_mem hp]; omega) ((lt_div_iff₀ hpos).mpr (hsplit ▸ hprod))
          apply le_trans _ (le_max_right ..)
          rw [← hsplit]
          refine (mul_le_mul_of_nonneg_right hrest hpos.le).trans (le_max' vals _ ?_)
          exact mem_image.mpr ⟨f p, mem_range.mpr (by omega), rfl⟩
        · apply le_trans _ (le_max_left ..)
          calc
            _ ≤ ∏ _p ∈ s, w (M+1) := by
              apply Finset.prod_le_prod (fun p _ => zero_le_one.trans (hw (f p)))
              intro p hp
              have hle : M+1 ≤ f p := by by_contra! h; exact hsmall ⟨p,hp,by omega⟩
              apply add_le_add_right
              exact inv_anti₀ (by positivity) (by exact_mod_cast hle)
            _ = w (M+1) ^ s.card := by simp
            _ ≤ _ := pow_le_pow_right₀ (hw _) hk
    · refine ⟨t-1, by linarith, ?_⟩
      intro s f _ h
      exact False.elim (ht (lt_of_le_of_lt (Finset.one_le_prod fun p _ => hw (f p)) h))

/-- Chebyshev bounds the sum of 1/p in one dyadic interval by C/(j+1). -/
private theorem dyadic_shell : ∃ C : ℝ, 0 < C ∧ ∃ J : ℕ, ∀ j ≥ J, ∀ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ 2^j < p ∧ p ≤ 2^(j+1)) → (∑ p ∈ s, (p:ℝ)⁻¹) ≤ C/(j+1) := by
  classical
  let C := 2*(Real.log 4 + 1)/Real.log 2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨x, hx⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε:=1) (by norm_num))
  obtain ⟨N,hN⟩ := exists_nat_ge x
  refine ⟨C, by dsimp [C]; positivity, N, ?_⟩
  intro j hj s hs
  have hge : N ≤ 2^(j+1) := by have := Nat.lt_two_pow_self (n:=j+1); omega
  have hcnt : s.card ≤ Nat.primeCounting (2^(j+1)) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card (fun p hp => Nat.mem_primesLE.mpr ⟨(hs p hp).2.2, (hs p hp).1⟩)
  have hπ := hx ((2^(j+1) : ℕ):ℝ) (hN.trans (by exact_mod_cast hge))
  rw [Nat.floor_natCast] at hπ
  push_cast at hπ
  rw [Real.log_pow, pow_succ] at hπ
  push_cast at hπ
  calc
    _ ≤ ∑ _p ∈ s, ((2:ℝ)^j)⁻¹ := by
      refine Finset.sum_le_sum fun p hp => inv_anti₀ (by positivity) ?_
      exact_mod_cast (hs p hp).2.1.le
    _ = (s.card : ℝ) / (2:ℝ)^j := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply le_trans (div_le_div_of_nonneg_right ((show (s.card:ℝ) ≤ Nat.primeCounting (2^(j+1)) by exact_mod_cast hcnt).trans hπ) (by positivity))
      dsimp [C]
      exact le_of_eq (by field_simp; ring)

/-- Sum the shell bounds from j through j+k−1. -/
private theorem dyadic_block {C : ℝ} (hC : 0 < C) {J j : ℕ} (hj : J ≤ j)
    (hshell : ∀ i ≥ J, ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ 2^i < p ∧ p ≤ 2^(i+1)) → (∑ p ∈ s, (p:ℝ)⁻¹) ≤ C/(i+1)) :
    ∀ k : ℕ, ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 2^j < p ∧ p ≤ 2^(j+k)) →
      (∑ p ∈ s, (p:ℝ)⁻¹) ≤ k * (C/(j+1)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro s hs
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
      (hs p hp).2.1.not_ge (by simpa using (hs p hp).2.2)
    simp [he]
  | succ k ih =>
    intro s hs
    have hlow := ih (s.filter (· ≤ 2^(j+k))) (fun p hp => by
      obtain ⟨hm, hb⟩ := mem_filter.mp hp
      exact ⟨(hs p hm).1, (hs p hm).2.1, hb⟩)
    have hhigh := hshell (j+k) (by omega) (s.filter (fun p => ¬p ≤ 2^(j+k))) (fun p hp => by
      obtain ⟨hm, hb⟩ := mem_filter.mp hp
      exact ⟨(hs p hm).1, lt_of_not_ge hb, (hs p hm).2.2⟩)
    have he := Finset.sum_filter_add_sum_filter_not s (fun p => p ≤ 2^(j+k)) (fun p => (p:ℝ)⁻¹)
    have hmon : C / ((j+k:ℕ)+1:ℝ) ≤ C / ((j:ℝ)+1) := by
      apply div_le_div_of_nonneg_left hC.le (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    push_cast
    linarith

/-- For any prescribed error, a fixed power saving in the simple-prime cutoff
is possible. The number of admissible primes in the set is at most a+1. -/
theorem simple_power_tail (ε : ℝ) (hε : 0 < ε) : ∃ d A : ℕ, 0 < d ∧
    ∀ a ≥ A, ∀ s : Finset ℕ, s.card ≤ a+1 →
      (∀ p ∈ s, p.Prime ∧ a^d < p^(d+1)) → (∑ p ∈ s, (p:ℝ)⁻¹) ≤ ε := by
  classical
  obtain ⟨C,hC,J,hshell⟩ := dyadic_shell
  obtain ⟨d,hd⟩ := exists_nat_gt ((2*C+1)/ε)
  have hd' : (0:ℝ) < d := (by positivity : (0:ℝ)<(2*C+1)/ε).trans hd
  have hd0 : 0 < d := by exact_mod_cast hd'
  let m := max J (2*(d+1))
  refine ⟨d, 2^((d+1)*m), hd0, ?_⟩
  intro a ha s hcard hs
  have ha0 : 0 < a := (pow_pos (by decide : 0 < 2) _).trans_le ha
  let b := Nat.log 2 a / (d+1)
  have hdb : (d+1)*b ≤ Nat.log 2 a := Nat.mul_div_le ..
  have hmb : m ≤ b := (Nat.le_div_iff_mul_le (by omega)).2
    ((Nat.mul_comm m (d+1)) ▸ Nat.le_log_of_pow_le (by decide) ha)
  have hJ : J ≤ b := le_trans (le_max_left ..) hmb
  have hbd : 2*(d+1) ≤ b := le_trans (le_max_right ..) hmb
  have hb0 : 0 < b := by omega
  have hJ' : J ≤ d*b := hJ.trans (by simpa using Nat.mul_le_mul_right b hd0)
  have hcut : 2^((d+1)*b) ≤ a := (Nat.pow_le_pow_right (by decide) hdb).trans (Nat.pow_log_le_self 2 ha0.ne')
  have hlow (p : ℕ) (hp : p ∈ s) : 2^(d*b) < p := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h (d+1)
    have hbase := Nat.pow_le_pow_left hcut d
    rw [← pow_mul] at hh hbase
    rw [show d*b*(d+1) = (d+1)*b*d by ring] at hh
    exact (hs p hp).2.not_ge (hh.trans hbase)
  let top := (d+2)*b
  have hmid := dyadic_block hC hJ' hshell (2*b) (s.filter (· ≤ 2^top)) (fun p hp => by
    obtain ⟨hm,hb⟩ := mem_filter.mp hp
    exact ⟨(hs p hm).1, hlow p hm, by simpa [top, add_mul] using hb⟩)
  have hmid' : (∑ p ∈ s.filter (· ≤ 2^top), (p:ℝ)⁻¹) ≤ 2*C/d := by
    apply hmid.trans
    push_cast
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hd']
    nlinarith
  have hupper : a+1 ≤ 2^((d+1)*(b+1)) := by
    apply Nat.succ_le_of_lt
    apply lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a)
    apply Nat.pow_le_pow_right (by decide)
    dsimp [b]
    have hmod := Nat.mod_lt (Nat.log 2 a) (show 0 < d+1 by omega)
    have hrec := Nat.mod_add_div (Nat.log 2 a) (d+1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hfar : (∑ p ∈ s.filter (fun p => ¬p ≤ 2^top), (p:ℝ)⁻¹) ≤ 1/d := by
    have hcount := (Finset.card_filter_le s (fun p => ¬p ≤ 2^top)).trans (hcard.trans hupper)
    have hexp : (d+1)*(b+1)+d ≤ top := by dsimp [top]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_add]; omega
    have hnat : 2^((d+1)*(b+1)) * d ≤ 2^top := by
      calc
        _ ≤ 2^((d+1)*(b+1)) * 2^d := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le)
        _ = 2^((d+1)*(b+1)+d) := (pow_add ..).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp
    calc
      _ ≤ ∑ _p ∈ s.filter (fun p => ¬p ≤ 2^top), ((2:ℝ)^top)⁻¹ := by
        refine sum_le_sum fun p hp => inv_anti₀ (by positivity) ?_
        exact_mod_cast (lt_of_not_ge (mem_filter.mp hp).2).le
      _ = _ := by rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
      _ ≤ 1/d := by
        apply (div_le_div_iff₀ (by positivity) hd').mpr
        rw [one_mul]
        exact_mod_cast (Nat.mul_le_mul_right d hcount).trans hnat
  have he := Finset.sum_filter_add_sum_filter_not s (fun p => p ≤ 2^top) (fun p => (p:ℝ)⁻¹)
  rw [← he]
  calc
    _ ≤ 2*C/d + 1/d := add_le_add hmid' hfar
    _ = (2*C+1)/d := (add_div ..).symm
    _ ≤ ε := (div_le_iff₀ hd').mpr (by linarith [(div_lt_iff₀ hε).mp hd])

/-- Repeated prime powers larger than B² have total reciprocal weight at most 3/B.
Only their distinct bases and the fact that each exponent is at least two are used. -/
theorem repeated_tail (B : ℕ) (hB : 0 < B) (s : Finset ℕ) (e : ℕ → ℕ)
    (hs : ∀ p ∈ s, 0 < p ∧ 2 ≤ e p ∧ B^2 < p ^ e p) :
    (∑ p ∈ s, ((p ^ e p : ℕ) : ℝ)⁻¹) ≤ 3 / B := by
  classical
  have hB' : (0:ℝ) < B := by positivity
  have hlow : (∑ p ∈ s.filter (· ≤ B), ((p ^ e p : ℕ) : ℝ)⁻¹) ≤ 1/(B:ℝ) := by
    have hcnt : (s.filter (· ≤ B)).card ≤ B := by
      calc
        _ ≤ (Finset.Ioc 0 B).card := by
          apply Finset.card_le_card
          intro p hp
          exact Finset.mem_Ioc.mpr ⟨(hs p (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
        _ = _ := by simp
    calc
      _ ≤ ∑ _p ∈ s.filter (· ≤ B), ((B:ℝ)^2)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        apply inv_anti₀ (by positivity)
        exact_mod_cast (hs p (mem_filter.mp hp).1).2.2.le
      _ ≤ (B:ℝ) * ((B:ℝ)^2)⁻¹ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (by positivity)
      _ = _ := by field_simp
  have hhigh : (∑ p ∈ s.filter (fun p => ¬p ≤ B), ((p ^ e p : ℕ) : ℝ)⁻¹) ≤ 2/((B:ℝ)+1) := by
    let N := s.sup id + 1
    calc
      _ ≤ ∑ p ∈ s.filter (fun p => ¬p ≤ B), ((p:ℝ)^2)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        have h := hs p (mem_filter.mp hp).1
        have hpos : (0:ℝ) < p := by exact_mod_cast h.1
        apply inv_anti₀ (by positivity)
        exact_mod_cast Nat.pow_le_pow_right h.1 h.2.1
      _ ≤ ∑ p ∈ Finset.Ioo B N, ((p:ℝ)^2)⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hm,hn⟩ := mem_filter.mp hp
          exact mem_Ioo.mpr ⟨by omega, Nat.lt_succ_of_le (Finset.le_sup (f:=id) hm)⟩
        · intros; positivity
      _ ≤ _ := sum_Ioo_inv_sq_le B N
  have he := Finset.sum_filter_add_sum_filter_not s (fun p => p ≤ B) (fun p => ((p ^ e p : ℕ) : ℝ)⁻¹)
  have hmono : 2/((B:ℝ)+1) ≤ 2/(B:ℝ) := by gcongr; linarith
  rw [← he]
  calc
    _ ≤ 1/(B:ℝ) + 2/B := add_le_add hlow (hhigh.trans hmono)
    _ = _ := by ring

/-- The product formula gives a real Euler product of two, and at most a+1
odd prime factors, since each contributes a factor two on the numerator side. -/
theorem component_data {n : ℕ} (hn : n ≠ 0) (heven : 2 ∣ n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2*n) :
    (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℝ)⁻¹)) = 2 ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hpow : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn⟩
  constructor
  · calc
      _ = ∏ p ∈ n.primeFactors, (((1 + p ^ n.factorization p : ℕ) : ℝ) / (p ^ n.factorization p : ℕ)) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpos := (Nat.prime_of_mem_primeFactors hp).pos
        push_cast
        field_simp
        ring
      _ = 2 := by
        rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, hprod, hpow]
        push_cast
        field_simp
  · have hd : 2^(n.primeFactors.erase 2).card ∣ 2*n := by
      rw [← hprod]
      apply dvd_trans (b := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p))
      · rw [← Finset.prod_const]
        apply Finset.prod_dvd_prod_of_dvd
        intro p h
        obtain ⟨hp2,hp⟩ := mem_erase.mp h
        have ho := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
        obtain ⟨v,hv⟩ := ho.pow (n:=n.factorization p)
        exact ⟨v+1,by omega⟩
      · rw [← Finset.mul_prod_erase n.primeFactors _ h2]
        exact dvd_mul_left ..
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) hn)).mp hd
    rwa [Nat.factorization_mul (by decide) hn, Finsupp.add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_def n Nat.prime_two, add_comm] at hle

/-- Separate a proper subproduct from the binary factor and the other odd factors. -/
private theorem truncated_product {s t : Finset ℕ} {v : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (hv : ∀ p ∈ s, 0 ≤ v p) (hsub : t ⊆ s)
    (htotal : (1+x) * (∏ p ∈ s, (1+v p)) = 2) :
    (∏ p ∈ t, (1+v p)) < 2 ∧
      2 ≤ (∏ p ∈ t, (1+v p)) * Real.exp (x + ∑ p ∈ s \ t, v p) := by
  classical
  have hs1 := Finset.one_le_prod (f := fun p => 1+v p) (s := s)
    (fun p hp => by linarith [hv p hp])
  have ht1 := Finset.one_le_prod (f := fun p => 1+v p) (s := t)
    (fun p hp => by linarith [hv p (hsub hp)])
  constructor
  · have hle := Finset.prod_le_prod_of_subset_of_one_le (f := fun p => 1+v p) hsub
      (fun p hp => by linarith [hv p (hsub hp)]) (fun p hp _ => by linarith [hv p hp])
    exact hle.trans_lt (by nlinarith [mul_pos hx (lt_of_lt_of_le zero_lt_one hs1)])
  · have he (y : ℝ) : 1+y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    have hrest : (∏ p ∈ s \ t, (1+v p)) ≤ Real.exp (∑ p ∈ s \ t, v p) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod (fun p hp => by linarith [hv p (mem_sdiff.mp hp).1]) (fun p _ => he _)
    rw [← htotal, ← Finset.prod_sdiff hsub, Real.exp_add]
    calc
      _ = (∏ p ∈ t, (1+v p)) * ((1+x) * ∏ p ∈ s \ t, (1+v p)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (he x) hrest (Finset.prod_nonneg (fun p hp => by linarith [hv p (mem_sdiff.mp hp).1]))
          (Real.exp_pos _).le) (by linarith)

/-- For every k, all sufficiently large binary exponents force more than k
odd components in the union of the two indicated sets. The threshold T for
repeated components depends on k alone. -/
theorem many_small_components (k : ℕ) : ∃ d T A : ℕ, 0 < d ∧ ∀ n : ℕ,
    0 < n → 2 ∣ n → (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2*n →
    A ≤ padicValNat 2 n →
    let a := padicValNat 2 n
    let s := n.primeFactors.erase 2
    k < (s.filter (fun p => n.factorization p = 1 ∧ p^(d+1) ≤ a^d)).card +
      (s.filter (fun p => 2 ≤ n.factorization p ∧ p ^ n.factorization p ≤ T)).card := by
  classical
  obtain ⟨u, hu, hgap⟩ := finite_length_gap k 2
  let U := max 1 u
  have hU1 : 1 ≤ U := le_max_left ..
  have hU : 0 < U := zero_lt_one.trans_le hU1
  have hU2 : U < 2 := max_lt (by norm_num) hu
  let ε := Real.log (2/U) / 4
  have hε : 0 < ε := by
    apply div_pos (Real.log_pos ?_) (by norm_num)
    exact (one_lt_div hU).mpr hU2
  obtain ⟨d, M, hd, hM⟩ := simple_power_tail ε hε
  obtain ⟨B,hB⟩ := exists_nat_gt (3/ε)
  have hB0 : 0 < B := by exact_mod_cast ((show (0:ℝ) < 3/ε by positivity).trans hB)
  have hB' : (0:ℝ) < B := by exact_mod_cast hB0
  have htailB : 3/(B:ℝ) ≤ ε := (div_le_iff₀ hB').mpr (by nlinarith [(div_lt_iff₀ hε).mp hB])
  refine ⟨d, B^2, max M B, hd, ?_⟩
  intro n hn heven hprod ha
  let a := padicValNat 2 n
  let s := n.primeFactors.erase 2
  let e := n.factorization
  let v := fun p : ℕ => ((p ^ e p : ℕ) : ℝ)⁻¹
  let f := fun p : ℕ => p ^ e p
  let small := s.filter (fun p => e p = 1 ∧ p^(d+1) ≤ a^d)
  let rep := s.filter (fun p => 2 ≤ e p ∧ f p ≤ B^2)
  let t := small ∪ rep
  change k < small.card + rep.card
  by_contra! hfew
  have hsub : t ⊆ s := Finset.union_subset (filter_subset ..) (filter_subset ..)
  have hmem (p : ℕ) (hp : p ∈ s) : p.Prime ∧ 0 < e p := by
    have h := Nat.mem_primeFactors.mp (mem_erase.mp hp).2
    exact ⟨h.1, h.1.factorization_pos_of_dvd hn.ne' h.2.1⟩
  obtain ⟨hfull,hcard⟩ := component_data hn.ne' heven hprod
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn.ne'⟩
  have hbin : e 2 = a := Nat.factorization_def n Nat.prime_two
  have hpositive : 0 < v 2 := by dsimp [v]; positivity
  have heq : (1+v 2) * (∏ p ∈ s, (1+v p)) = 2 :=
    (Finset.mul_prod_erase n.primeFactors (fun p => 1+v p) h2).trans hfull
  have ⟨hlt, hup⟩ := truncated_product hpositive (fun p _ => by dsimp [v]; positivity) hsub heq
  have hsmallProd : (∏ p ∈ t, (1+v p)) ≤ U :=
    (hgap t f ((Finset.card_union_le ..).trans hfew) hlt).trans (le_max_right ..)
  let r := s \ t
  let ones := r.filter (fun p => e p = 1)
  let high := r.filter (fun p => ¬ e p = 1)
  have hsimple : (∑ p ∈ ones, v p) ≤ ε := by
    have h1 : (∑ p ∈ ones, v p) = ∑ p ∈ ones, (p:ℝ)⁻¹ := by
      apply sum_congr rfl
      intro p hp
      simp only [v, (mem_filter.mp hp).2, pow_one]
    rw [h1]
    apply hM a (by dsimp [a]; omega) ones
      ((Finset.card_le_card (show ones ⊆ s from fun p hp => (mem_sdiff.mp (mem_filter.mp hp).1).1)).trans hcard)
    intro p hp
    obtain ⟨hr,he⟩ := mem_filter.mp hp
    obtain ⟨hs,hnt⟩ := mem_sdiff.mp hr
    refine ⟨(hmem p hs).1, ?_⟩
    by_contra! h
    exact hnt (Finset.mem_union_left rep (mem_filter.mpr ⟨hs,he,h⟩))
  have hrepeat : (∑ p ∈ high, v p) ≤ ε := by
    apply le_trans (repeated_tail B hB0 high e ?_) htailB
    intro p hp
    obtain ⟨hr,he⟩ := mem_filter.mp hp
    obtain ⟨hs,hnt⟩ := mem_sdiff.mp hr
    obtain ⟨hprime,hpos⟩ := hmem p hs
    have hge : 2 ≤ e p := by omega
    refine ⟨hprime.pos,hge,?_⟩
    by_contra! h
    exact hnt (Finset.mem_union_right small (mem_filter.mpr ⟨hs,hge,h⟩))
  have hbinary : v 2 ≤ ε := by
    have hab : B ≤ a := by dsimp [a]; omega
    have hp : B ≤ 2 ^ a := hab.trans (Nat.le_of_lt (Nat.lt_two_pow_self))
    calc
      v 2 = (((2^a : ℕ) : ℝ))⁻¹ := by simp only [v, hbin]
      _ ≤ (B:ℝ)⁻¹ := inv_anti₀ hB' (by exact_mod_cast hp)
      _ ≤ 3/(B:ℝ) := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hB']
      _ ≤ _ := htailB
  have hsum := Finset.sum_filter_add_sum_filter_not r (fun p => e p = 1) v
  change (∑ p ∈ ones, v p) + (∑ p ∈ high, v p) = ∑ p ∈ r, v p at hsum
  have harg : v 2 + ∑ p ∈ r, v p ≤ 3*ε := by linarith
  have hltlog : 3*ε < Real.log (2/U) := by dsimp [ε] at hε ⊢; linarith
  apply (lt_irrefl (2:ℝ))
  calc
    2 ≤ _ := hup
    _ ≤ U * Real.exp (3*ε) := mul_le_mul hsmallProd (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le hU.le
    _ < U * Real.exp (Real.log (2/U)) := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hltlog) hU
    _ = 2 := by rw [Real.exp_log (by positivity)]; field_simp

/-- An eventual uniform bound on the number of simple odd primes below the moving cutoff. -/
def H1 : Prop := ∃ K : ℕ, ∀ d : ℕ, 0 < d → ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card →
    A ≤ padicValNat 2 n →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧
      p^(d+1) ≤ (padicValNat 2 n)^d)).card ≤ K

/-- A uniform local bound on repeated odd components. The starting binary exponent
may depend on the fixed component cutoff T. -/
def H2 : Prop := ∃ J : ℕ, ∀ T : ℕ, ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → 7 ≤ n.primeFactors.card → A ≤ padicValNat 2 n →
    ((n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p ∧
      p ^ n.factorization p ≤ T)).card ≤ J

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1.H3 := by
  rintro ⟨K, hK⟩ ⟨J, hJ⟩ hprod _
  obtain ⟨d, T, M, hd, hM⟩ := many_small_components (K+J)
  obtain ⟨A, hA⟩ := hK d hd
  obtain ⟨B, hB⟩ := hJ T
  refine ⟨max A (max B M), ?_⟩
  intro n hn h7
  by_contra! h
  obtain ⟨hn0,h2,hp⟩ := hprod n hn
  have htotal := hM n hn0 h2 hp (by omega)
  dsimp only at htotal
  have hs := hA n hn h7 (by omega)
  have hr := hB n hn h7 (by omega)
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R1_H3_R4
