import FormalConjectures.ErdosProblems.«1060»
import Mathlib
/-!
# Odd exponents, fourth powers, and fibers of squares of squarefree numbers

The weighted distance argument for a fixed exponent profile is adapted from
the author's reduction of part (ii), PR 148233. The harmonic estimate gives
a uniform count for squares of squarefree integers. Separating odd exponents
from higher even exponents reduces the general assertion to two estimates.
The first concerns targets with large two-adic valuation. The second concerns
odd targets with many prime factors occurring to fourth or higher powers.
In particular the full weak growth estimate holds for fourth-power-free targets.
-/

namespace OMA.R_Erdos1060_erdos_1060_parts_i_R2

open Finset ArithmeticFunction Filter Asymptotics
open scoped ArithmeticFunction.sigma BigOperators

theorem self_le_sigma (a : ℕ) (ha : a ≠ 0) : a ≤ σ 1 a := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _, ha⟩)

theorem coprime_collision {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hne : a ≠ b) (he : a * σ 1 a = b * σ 1 b) :
    ∃ m : ℕ, 2 ≤ m ∧ σ 1 a = b*m ∧ σ 1 b = a*m ∧ σ 1 (a*b) = (a*b)*m^2 := by
  have hd : b ∣ a * σ 1 a := he ▸ dvd_mul_right _ _
  obtain ⟨m, hm⟩ := hab.symm.dvd_of_dvd_mul_left hd
  have hm' : σ 1 b = a*m := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [← he, hm]
    ring
  refine ⟨m, ?_, hm, hm', ?_⟩
  · have h1 := self_le_sigma a ha.ne'
    have h2 := self_le_sigma b hb.ne'
    by_contra! h
    interval_cases m <;> simp_all
    omega
  · rw [isMultiplicative_sigma.map_mul_of_coprime hab, hm, hm']
    ring

theorem product_rank_bound {X J D : Type*} [Fintype X] [Fintype J] [Fintype D]
    (A : D → X → J → ℝ) (B : D → J → X → ℝ)
    (hdiag : ∀ x, ∏ d, (∑ j, A d x j * B d j x) = 1)
    (hoff : ∀ x y, x ≠ y → ∏ d, (∑ j, A d x j * B d j y) = 0) :
    Fintype.card X ≤ Fintype.card J ^ Fintype.card D := by
  classical
  let M : Matrix X (D → J) ℝ := fun x f => ∏ d, A d x (f d)
  let N : Matrix (D → J) X ℝ := fun f y => ∏ d, B d (f d) y
  have hid : M*N = 1 := by
    ext x y
    rw [Matrix.mul_apply]
    change ∑ f : D → J, (∏ d, A d x (f d)) * (∏ d, B d (f d) y) = _
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (d : D) (j : J) => A d x j * B d j y)]
    by_cases h : x = y
    · subst y
      simp [hdiag]
    · simp [h, hoff x y h]
  have h := (Matrix.rank_mul_le_left M N).trans M.rank_le_card_width
  simpa [hid, Fintype.card_fun] using h

theorem weighted_distance_bound {X I D : Type*} [Fintype X] [Fintype I] [Fintype D]
    (c : X → I → Bool) (w : I → ℝ) (v : D → ℝ) (hv : ∀ d, v d ≠ 0)
    (hit : ∀ x y, x ≠ y → ∃ d, (∑ i, if c x i = c y i then 0 else w i) = v d) :
    Fintype.card X ≤ (Fintype.card I + 1) ^ Fintype.card D := by
  classical
  let t : X → ℝ := fun x => ∑ i, if c x i then w i else 0
  let u : X → I → ℝ := fun x i => if c x i then -w i else w i
  let z : I → X → ℝ := fun i y => if c y i then 1 else 0
  let A : D → X → Option I → ℝ := fun d x j => match j with
    | none => 1 - t x / v d
    | some i => -u x i / v d
  let B : D → Option I → X → ℝ := fun _ j y => match j with
    | none => 1
    | some i => z i y
  have hd (x y : X) :
      (∑ i, if c x i = c y i then (0:ℝ) else w i) = t x + ∑ i, u x i * z i y := by
    unfold t
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : c x i <;> cases k : c y i <;> simp [h, k, u, z]
  have hf (d : D) (x y : X) : (∑ j, A d x j * B d j y) =
      1 - (∑ i, if c x i = c y i then 0 else w i) / v d := by
    rw [Fintype.sum_option, hd]
    simp only [A, B, mul_one]
    simp_rw [neg_div, neg_mul, div_mul_eq_mul_div]
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, add_div]
    ring
  have hh := product_rank_bound A B (by intro x; simp [hf])
    (by
      intro x y hxy
      obtain ⟨d, h⟩ := hit x y hxy
      apply Finset.prod_eq_zero (Finset.mem_univ d)
      rw [hf, h, div_self (hv d), sub_self])
  simpa using hh


section Blocks
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (q : I → ℕ) (hq : ∀ i, 0 < q i)
variable (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))

include hc in
omit [Fintype I] [DecidableEq I] in
private theorem sigma_blocks (s : Finset I) :
    σ 1 (∏ i ∈ s, q i) = ∏ i ∈ s, σ 1 (q i) :=
  isMultiplicative_sigma.map_prod q s (fun i _ j _ hij => hc i j hij)

include hq in
omit [Fintype I] [DecidableEq I] in
private theorem blocks_pos (s : Finset I) : 0 < ∏ i ∈ s, q i :=
  Finset.prod_pos fun i _ => hq i

include hq hc in
omit [Fintype I] in
private theorem difference_collision (s t : Finset I)
    (hne : (∏ i ∈ s, q i) ≠ ∏ i ∈ t, q i)
    (he : (∏ i ∈ s, q i) * σ 1 (∏ i ∈ s, q i) =
          (∏ i ∈ t, q i) * σ 1 (∏ i ∈ t, q i)) :
    ∃ m : ℕ, 2 ≤ m ∧
      ((∏ i ∈ (s \ t) ∪ (t \ s), q i) * m) ∣
        ((∏ i ∈ s, q i) * σ 1 (∏ i ∈ s, q i)) ∧
      (∏ i ∈ (s \ t) ∪ (t \ s), σ 1 (q i)) =
        (∏ i ∈ (s \ t) ∪ (t \ s), q i) * m^2 := by
  let a := ∏ i ∈ s \ t, q i
  let b := ∏ i ∈ t \ s, q i
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hab : a.Coprime b := by
    apply Nat.Coprime.prod_left
    intro i hi
    apply Nat.Coprime.prod_right
    intro j hj
    exact hc i j (fun h => (Finset.disjoint_left.mp hd) hi (h ▸ hj))
  have cancel (f : I → ℕ) (hf : ∀ i, 0 < f i)
      (h : (∏ i ∈ s, f i) = ∏ i ∈ t, f i) :
      (∏ i ∈ s \ t, f i) = ∏ i ∈ t \ s, f i := by
    rw [← Finset.prod_inter_mul_prod_sdiff s t f,
      ← Finset.prod_inter_mul_prod_sdiff t s f, Finset.inter_comm t s] at h
    exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ => hf i) h
  have hne' : a ≠ b := by
    intro h
    apply hne
    rw [← Finset.prod_inter_mul_prod_sdiff s t q,
      ← Finset.prod_inter_mul_prod_sdiff t s q, Finset.inter_comm t s]
    exact congrArg _ h
  have hh : a * σ 1 a = b * σ 1 b := by
    unfold a b
    simp only [sigma_blocks q hc, ← Finset.prod_mul_distrib] at he ⊢
    exact cancel _ (fun i => Nat.mul_pos (hq i) (sigma_pos_iff.mpr (hq i))) he
  obtain ⟨m, hm, hma, _, heq⟩ := coprime_collision
    (blocks_pos q hq _) (blocks_pos q hq _) hab hne' hh
  refine ⟨m, hm, ?_, ?_⟩
  · rw [Finset.prod_union hd]
    change a*b*m ∣ (∏ i ∈ s, q i) * σ 1 (∏ i ∈ s, q i)
    rw [mul_assoc, ← hma]
    apply Nat.mul_dvd_mul
    · exact Finset.prod_dvd_prod_of_subset _ _ q Finset.sdiff_subset
    · rw [sigma_blocks q hc (s \ t), sigma_blocks q hc s]
      exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
  · rw [← sigma_blocks q hc, Finset.prod_union hd]
    exact heq

include hq in
omit [Fintype I] [DecidableEq I] in
private theorem blocks_log (s : Finset I) :
    (∑ i ∈ s, Real.log ((σ 1 (q i) : ℝ) / q i)) =
    Real.log (((∏ i ∈ s, σ 1 (q i) : ℕ) : ℝ) / ((∏ i ∈ s, q i : ℕ) : ℝ)) := by
  have hpos (i : I) : (0:ℝ) < (σ 1 (q i) : ℕ) := by
    exact_mod_cast (sigma_pos_iff.mpr (hq i) : 0 < σ 1 (q i))
  have hpos' (i : I) : (0:ℝ) < (q i : ℝ) := by exact_mod_cast hq i
  push_cast
  rw [← Finset.prod_div_distrib, Real.log_prod]
  exact fun i _ => (div_pos (hpos i) (hpos' i)).ne'

include hq hc in
theorem profile_distance (s t : Finset I)
    (hne : (∏ i ∈ s, q i) ≠ ∏ i ∈ t, q i)
    (he : (∏ i ∈ s, q i) * σ 1 (∏ i ∈ s, q i) =
          (∏ i ∈ t, q i) * σ 1 (∏ i ∈ t, q i)) :
    ∃ m : ℕ, 2 ≤ m ∧
      ((∏ i ∈ (s \ t) ∪ (t \ s), q i) * m) ∣ ((∏ i ∈ s, q i) * σ 1 (∏ i ∈ s, q i)) ∧
      (∏ i, q i) * m^2 ≤ σ 1 (∏ i, q i) ∧
      σ 1 (∏ i ∈ (s \ t) ∪ (t \ s), q i) =
        (∏ i ∈ (s \ t) ∪ (t \ s), q i) * m^2 ∧
      (∑ i, if decide (i ∈ s) = decide (i ∈ t) then 0
            else Real.log ((σ 1 (q i) : ℝ) / q i)) = 2 * Real.log (m : ℝ) := by
  obtain ⟨m, hm, hdiv, hR⟩ := difference_collision q hq hc s t hne he
  let R := (s \ t) ∪ (t \ s)
  change (∏ i ∈ R, σ 1 (q i)) = (∏ i ∈ R, q i) * m^2 at hR
  have hpos := blocks_pos q hq R
  refine ⟨m, hm, hdiv, ?_, (sigma_blocks q hc R).trans hR, ?_⟩
  · rw [sigma_blocks q hc, ← Finset.prod_sdiff (s₁ := R) (s₂ := univ) (f := q) (Finset.subset_univ _),
      ← Finset.prod_sdiff (s₁ := R) (s₂ := univ) (f := fun i => σ 1 (q i)) (Finset.subset_univ _), hR, mul_assoc]
    exact Nat.mul_le_mul_right _ (Finset.prod_le_prod' (fun i _ => self_le_sigma _ (hq i).ne'))
  · have hid : (∑ i, if decide (i ∈ s) = decide (i ∈ t) then (0:ℝ)
           else Real.log ((σ 1 (q i) : ℝ) / q i)) =
        ∑ i ∈ R, Real.log ((σ 1 (q i) : ℝ) / q i) := by
      simp_rw [← ite_not (decide (_ ∈ s) = decide (_ ∈ t))]
      rw [← Finset.sum_filter]
      congr 1
      ext i
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht, R]
    rw [hid, blocks_log q hq R, hR]
    have hp : ((∏ i ∈ R, q i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp, Nat.cast_pow, Real.log_pow]
    norm_num

end Blocks


/-- Abundancy is a sum of reciprocals and is bounded by a harmonic number. -/
theorem abundancy_le_log {P : ℕ} (hp : 0 < P) :
    (σ 1 P : ℝ) / P ≤ 1 + Real.log P := by
  have hpre : ∑ d ∈ P.divisors, (P / d : ℕ) = σ 1 P := by
    simpa only [sigma_one_apply] using Nat.sum_div_divisors P (fun x => x)
  rw [← hpre, Nat.cast_sum, Finset.sum_div]
  apply le_trans _ (harmonic_le_one_add_log P)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  calc (∑ i ∈ P.divisors, ((P / i : ℕ) : ℝ) / P) = ∑ i ∈ P.divisors, (i : ℝ)⁻¹ := by
         apply Finset.sum_congr rfl
         intro i hi
         rw [Nat.cast_div (Nat.dvd_of_mem_divisors hi) (by exact_mod_cast (Nat.pos_of_mem_divisors hi).ne')]
         field_simp [show (P : ℝ) ≠ 0 by exact_mod_cast hp.ne', show (i : ℝ) ≠ 0 by exact_mod_cast (Nat.pos_of_mem_divisors hi).ne']
       _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
         (fun _ hi => Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi, Nat.le_of_dvd hp (Nat.dvd_of_mem_divisors hi)⟩)
         (fun _ _ _ => by positivity)

/-- In a single profile all pairwise distances are indexed by small natural multipliers. -/
theorem bounded_profile {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (q : I → ℕ) (hq : ∀ i, 0 < q i) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (s : X → Finset I) (inj : Function.Injective fun x => ∏ i ∈ s x, q i)
    (he : ∀ x y, (∏ i ∈ s x, q i) * σ 1 (∏ i ∈ s x, q i) =
                  (∏ i ∈ s y, q i) * σ 1 (∏ i ∈ s y, q i)) :
    Fintype.card X ≤ (Fintype.card I + 1)^⌈Real.sqrt (1 + Real.log (∏ i, q i : ℕ))⌉₊ := by
  classical
  let P := ∏ i, q i
  let B := ⌈Real.sqrt (1 + Real.log (P : ℝ))⌉₊
  have hP : 0 < P := Finset.prod_pos fun i _ => hq i
  have hh := weighted_distance_bound (X := X) (I := I) (D := Fin B)
    (fun x i => decide (i ∈ s x)) (fun i => Real.log ((σ 1 (q i) : ℝ) / q i))
    (fun d => 2 * Real.log ((d.val : ℝ) + 2))
    (fun d => (mul_pos (by norm_num) (Real.log_pos (by have := Nat.cast_nonneg (α := ℝ) d.val; linarith : (1 : ℝ) < d.val + 2))).ne')
    (by
      intro x y hxy
      obtain ⟨m, hm, _, hbound, _, hdist⟩ := profile_distance q hq hc (s x) (s y)
        (inj.ne hxy) (he x y)
      have hreal : (P : ℝ) * (m : ℝ)^2 ≤ (σ 1 P : ℝ) := by exact_mod_cast hbound
      have hsq : (m : ℝ)^2 ≤ 1 + Real.log P :=
        (le_div_iff₀' (by exact_mod_cast hP : (0:ℝ) < P)).mpr hreal |>.trans (abundancy_le_log hP)
      have hs : (m : ℝ) ≤ Real.sqrt (1 + Real.log P) := Real.le_sqrt_of_sq_le hsq
      have hB : m ≤ B := by exact_mod_cast hs.trans (Nat.le_ceil _)
      refine ⟨⟨m-2, by omega⟩, ?_⟩
      have hcast : ((m-2 : ℕ) : ℝ) + 2 = m := by exact_mod_cast (show m-2+2 = m by omega)
      simpa only [hcast] using hdist)
  simpa [P, B] using hh

/-- For a common target, bound a fiber of squares of squarefree numbers. -/
theorem square_tail_count (n : ℕ) (hn : n ≠ 0) (F : Finset ℕ)
    (he : ∀ k ∈ F, k * σ 1 k = n)
    (hs : ∀ k ∈ F, k = ∏ p ∈ k.primeFactors, p^2) :
    F.card ≤ (n.primeFactors.card + 1)^⌈Real.sqrt (1 + 2 * Real.log n)⌉₊ := by
  classical
  let I := ↥n.primeFactors
  let q : I → ℕ := fun i => i.val^2
  let S : ↥F → Finset I := fun k => univ.filter (fun i => i.val ∈ k.val.primeFactors)
  have hval (k : ↥F) : (∏ i ∈ S k, q i) = k.val := by
    have hdiv : k.val ∣ n := ⟨_, (he k k.property).symm⟩
    have hsub := Nat.primeFactors_mono hdiv hn
    change (∏ i ∈ univ.filter (fun p : ↥n.primeFactors => p.val ∈ k.val.primeFactors),
        i.val ^ 2) = k.val
    rw [Finset.prod_filter, Finset.prod_coe_sort n.primeFactors
        (fun i : ℕ => if i ∈ k.val.primeFactors then i ^ 2 else 1),
      ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    exact (hs k k.property).symm
  have hP : (∏ i, q i) ≤ n^2 := by
    change (∏ i : ↥n.primeFactors, i.val^2) ≤ _
    rw [Finset.prod_pow, Finset.prod_coe_sort n.primeFactors (fun p => p)]
    exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) n.prod_primeFactors_dvd) _
  have hq (i : I) : 0 < q i := pow_pos (Nat.prime_of_mem_primeFactors i.property).pos _
  have hlog : Real.log ((∏ i, q i : ℕ) : ℝ) ≤ 2 * Real.log n := by
    have h := Real.log_le_log (by exact_mod_cast Finset.prod_pos (s := univ) (fun i _ => hq i))
      (show ((∏ i, q i : ℕ) : ℝ) ≤ (n : ℝ)^2 by exact_mod_cast hP)
    simpa [Real.log_pow] using h
  have h := bounded_profile q hq (fun i j hij =>
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.property)
      (Nat.prime_of_mem_primeFactors j.property)).mpr (Subtype.val_injective.ne hij)).pow 2 2) S
    (by intro k l h; exact Subtype.ext (by simpa only [hval] using h))
    (by intro k l; simp only [hval, he _ k.property, he _ l.property])
  apply (show F.card ≤ (n.primeFactors.card+1)^⌈Real.sqrt (1+Real.log (∏ i, q i : ℕ))⌉₊ by simpa [I] using h).trans
  apply Nat.pow_le_pow_right (by omega)
  exact Nat.ceil_mono (Real.sqrt_le_sqrt (by linarith))


private theorem prime_count_log {t : ℕ} (ht : 0 < t) :
    (t.primeFactors.card : ℝ) ≤ 2 * Real.log t := by
  have hN : 2 ^ t.primeFactors.card ≤ t := calc
    _ = ∏ _p ∈ t.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ t.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ t := Nat.le_of_dvd ht t.prod_primeFactors_dvd
  have hr : (2 : ℝ) ^ t.primeFactors.card ≤ (t : ℝ) := by exact_mod_cast hN
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hh
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg t.primeFactors.card : (0:ℝ) ≤ _)]

theorem tail_exponent_negligible :
    (fun n : ℕ => 6 * Real.log (Real.log n) / Real.sqrt (Real.log n)) =o[atTop]
      (fun n : ℕ => 1 / Real.log (Real.log n)) := by
  have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp hL
  apply (isLittleO_iff_tendsto' _).mpr
  · convert h.const_mul 6 using 1
    · ext n
      simp only [Function.comp_apply, Real.sqrt_eq_rpow, Real.rpow_two, div_eq_mul_inv, inv_inv, one_mul]
      ring
    · simp
  · filter_upwards [hL.eventually_gt_atTop 1] with n hn
    intro h
    exact (one_div_ne_zero (Real.log_pos hn).ne' h).elim

/-- A uniform bound even when the square-tail target t is smaller than n. -/
theorem square_tail_uniform {n t : ℕ} (ht : 0 < t) (htn : t ≤ n) (hn : 4 ≤ Real.log n)
    (F : Finset ℕ) (he : ∀ k ∈ F, k * σ 1 k = t)
    (hs : ∀ k ∈ F, k = ∏ p ∈ k.primeFactors, p^2) :
    (F.card : ℝ) ≤ (n : ℝ) ^ (6 * Real.log (Real.log n) / Real.sqrt (Real.log n)) := by
  let L := Real.log (n : ℝ)
  have hL : 4 ≤ L := hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (ht.trans_le htn)
  have hL' : 0 < L := by linarith
  have hlog : Real.log (t : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast htn)
  have hlt : 0 ≤ Real.log (t:ℝ) := Real.log_nonneg (show 1 ≤ (t:ℝ) by exact_mod_cast ht)
  let B := ⌈Real.sqrt (1 + 2*Real.log t)⌉₊
  let d := (t.primeFactors.card : ℝ) + 1
  have hd : 1 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) t.primeFactors.card]
  have hroot := Real.sq_sqrt hL'.le
  have hrpos := Real.sqrt_pos.mpr hL'
  have hB : (B : ℝ) ≤ 3 * Real.sqrt L := by
    have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg (1+2*Real.log t))
    have h1 := Real.sq_sqrt (show 0 ≤ 1+2*Real.log (t:ℝ) by linarith)
    have h2 : Real.sqrt (1+2*Real.log (t:ℝ)) ≤ 2*Real.sqrt L := by
      nlinarith [Real.sqrt_nonneg (1+2*Real.log (t:ℝ)), Real.sqrt_nonneg L,
        sq_nonneg (Real.sqrt (1+2*Real.log (t:ℝ)) - 2*Real.sqrt L)]
    change (⌈_⌉₊ : ℝ) ≤ _
    nlinarith [sq_nonneg (Real.sqrt L - 1)]
  have hdL : d ≤ L^2 := by
    dsimp [d]
    nlinarith [prime_count_log ht, sq_nonneg (L-2)]
  have hld : Real.log d ≤ 2*Real.log L := by
    simpa [Real.log_pow] using Real.log_le_log (by linarith : 0 < d) hdL
  have hF : (F.card : ℝ) ≤ d ^ B := by
    dsimp [d, B]
    exact_mod_cast square_tail_count t ht.ne' F he hs
  apply hF.trans
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < d), Real.rpow_def_of_pos hn']
  apply Real.exp_le_exp.mpr
  change Real.log d * B ≤ L * (6 * Real.log L / Real.sqrt L)
  calc Real.log d * B ≤ (2*Real.log L)*(3*Real.sqrt L) :=
         mul_le_mul hld hB (Nat.cast_nonneg _) (by have := Real.log_nonneg (show 1 ≤ L by linarith); linarith)
       _ = L * (6 * Real.log L / Real.sqrt L) := by field_simp; nlinarith only [congrArg (· * (6*Real.log L)) hroot]


/-- Split into a chosen set of full prime powers and its complementary product. -/
theorem prime_power_split (k : ℕ) (hk : k ≠ 0) (P : ℕ → Prop) [DecidablePred P] :
    let c := ∏ p ∈ k.primeFactors with P p, p ^ k.factorization p
    ∃ u : ℕ, k = c*u ∧ c.Coprime u ∧
      k * σ 1 k = (c * σ 1 c) * (u * σ 1 u) ∧
      ∀ p ∈ u.primeFactors, ¬P p ∧ u.factorization p = k.factorization p := by
  classical
  let c := ∏ p ∈ k.primeFactors with P p, p ^ k.factorization p
  let u := ∏ p ∈ k.primeFactors with ¬P p, p ^ k.factorization p
  have he : k = c*u := by
    unfold c u
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization hk
  have hcu : c.Coprime u := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hp', hP⟩ := mem_filter.mp hp
    obtain ⟨hq', hQ⟩ := mem_filter.mp hq
    apply Nat.Coprime.pow
    apply (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp')
      (Nat.prime_of_mem_primeFactors hq')).mpr
    rintro rfl
    exact hQ hP
  have hs := (congrArg (σ 1) he).trans (isMultiplicative_sigma.map_mul_of_coprime hcu)
  refine ⟨u, he, hcu, ?_, ?_⟩
  · change k * σ 1 k = (c * σ 1 c) * (u * σ 1 u)
    calc k * σ 1 k = (c*u) * (σ 1 c * σ 1 u) := congrArg₂ (·*·) he hs
         _ = _ := by ring
  · intro p hp
    have hpu := Nat.dvd_of_mem_primeFactors hp
    have hpk : p ∈ k.primeFactors :=
      Nat.primeFactors_mono (show u ∣ k from he ▸ dvd_mul_left _ _) hk hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    constructor
    · intro hP
      have hpc : p ∣ c :=
        (dvd_pow_self p (hprime.factorization_pos_of_dvd hk (Nat.dvd_of_mem_primeFactors hpk)).ne').trans
          (Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨hpk, hP⟩))
      exact hprime.not_dvd_one (by simpa [hcu] using Nat.dvd_gcd hpc hpu)
    · exact ((congrArg (fun a : ℕ => a.factorization p) he).trans
        (Nat.factorization_eq_of_coprime_right hcu
          (by simpa only [Nat.primeFactors, List.mem_toFinset] using hp))).symm

private theorem odd_sigma_prime_even {p e : ℕ} (hp : p.Prime) (ho : Odd p) (he : Even e) :
    Odd (σ 1 (p^e)) := by
  obtain ⟨j, rfl⟩ := he
  rw [sigma_one_apply_prime_pow hp]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show j+1+(j+1)+1 = (j+j+1)+1+1 by omega, sum_range_succ, sum_range_succ]
    exact (ih.add_odd ho.pow).add_odd ho.pow

/-- Removing the power of two and all odd exponents leaves an odd square at an odd target. -/
theorem odd_tail (u : ℕ) (hu : u ≠ 0)
    (h : ∀ p ∈ u.primeFactors, p ≠ 2 ∧ Even (u.factorization p)) : Odd (u * σ 1 u) := by
  let q : ↥u.primeFactors → ℕ := fun p => p.val ^ u.factorization p
  have hprod : u = ∏ i, q i := Nat.prod_primeFactors_coe_pow_factorization hu
  have hσ : σ 1 u = ∏ i, σ 1 (q i) := (congrArg (σ 1) hprod).trans
    (isMultiplicative_sigma.map_prod q univ
      (fun i _ j _ hij => Nat.pairwise_coprime_pow_primeFactors_factorization hij))
  have hpi (i : ↥u.primeFactors) : Odd i.val :=
    (Nat.prime_of_mem_primeFactors i.property).odd_of_ne_two (h i i.property).1
  apply Odd.mul
  · rw [hprod]
    exact Nat.coprime_two_left.mp (Nat.Coprime.prod_right
      (fun i _ => (Nat.coprime_two_left.mpr (hpi i)).pow_right _))
  · rw [hσ]
    exact Nat.coprime_two_left.mp (Nat.Coprime.prod_right
      (fun i _ => Nat.coprime_two_left.mpr (odd_sigma_prime_even
        (Nat.prime_of_mem_primeFactors i.property) (hpi i) (h i i.property).2)))

private theorem split_witness (k c u n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hk : k ≠ 0) (hkn : k * σ 1 k = n)
    (hc : (∏ p ∈ k.primeFactors with P p, p ^ k.factorization p) = c)
    (hku : k = c*u) :
    u ≠ 0 ∧ u * σ 1 u = n/(c * σ 1 c) ∧ (u * σ 1 u) ∣ n ∧
    ∀ p ∈ u.primeFactors, ¬P p ∧ u.factorization p = k.factorization p := by
  have hc0 : c ≠ 0 := fun h => hk (by simpa [h] using hku)
  obtain ⟨v, hv, _, hprod, hpr⟩ := prime_power_split k hk P
  rw [hc] at hv hprod
  have hvu : v = u := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc0) (hv.symm.trans hku)
  subst v
  refine ⟨fun h => hk (by simpa [h] using hku), ?_, (hkn.symm.trans hprod) ▸ dvd_mul_left _ _, hpr⟩
  rw [← hkn, hprod, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (sigma_pos 1 _ hc0))]

private theorem count_by_factors (S : Finset ℕ) (C : ℕ → ℕ) (a b : ℝ)
    (hb : 0 ≤ b) (hc : ((S.image C).card : ℝ) ≤ a) (hdiv : ∀ k ∈ S, C k ∣ k)
    (h : ∀ c ∈ S.image C, ∀ U : Finset ℕ,
      (∀ u ∈ U, ∃ k ∈ S, C k = c ∧ k = c*u) → (U.card : ℝ) ≤ b) :
    (S.card : ℝ) ≤ a*b := by
  classical
  have hpt (c : ℕ) (hc : c ∈ S.image C) : ((S.filter fun k => C k = c).card : ℝ) ≤ b := by
    let T := S.filter (fun k => C k = c)
    have hT (k : ℕ) (hk : k ∈ T) : c ∣ k := (mem_filter.mp hk).2 ▸ hdiv k (mem_filter.mp hk).1
    have hU := h c hc (T.image (·/c)) (by
      intro u hu
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hu
      exact ⟨k, (mem_filter.mp hk).1, (mem_filter.mp hk).2, (Nat.mul_div_cancel' (hT k hk)).symm⟩)
    have hi : Set.InjOn (·/c) T := by
      intro k hk l hl he
      calc k = k / c * c := (Nat.div_mul_cancel (hT k hk)).symm
           _ = l / c * c := congrArg (· * c) he
           _ = l := Nat.div_mul_cancel (hT l hl)
    rwa [Finset.card_image_of_injOn hi] at hU
  calc (S.card : ℝ) = ∑ c ∈ S.image C, ((S.filter fun k => C k = c).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_image C S
       _ ≤ ∑ _c ∈ S.image C, b := Finset.sum_le_sum hpt
       _ = ((S.image C).card : ℝ) * b := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_right hc hb

private theorem prime_block_dvd (k : ℕ) (hk : k ≠ 0) (P : ℕ → Prop) [DecidablePred P] :
    (∏ p ∈ k.primeFactors with P p, p ^ k.factorization p) ∣ k := by
  obtain ⟨u, h, _⟩ := prime_power_split k hk P
  exact ⟨u, h⟩


/-- Each odd prime at odd exponent costs at least one factor of 2 in the target. -/
theorem two_pow_odd_blocks_dvd (k : ℕ) (hk : k ≠ 0) :
    2 ^ (k.primeFactors.filter (fun p => p ≠ 2 ∧ Odd (k.factorization p))).card ∣ k * σ 1 k := by
  classical
  let S := k.primeFactors.filter (fun p => p ≠ 2 ∧ Odd (k.factorization p))
  have heven (p : ℕ) (hp : p ∈ S) : 2 ∣ σ 1 (p ^ k.factorization p) := by
    obtain ⟨hp', hne, ⟨j, hj⟩⟩ := mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp'
    have ho := hprime.odd_of_ne_two hne
    have hbase := odd_sigma_prime_even hprime ho (even_two_mul j)
    rw [sigma_one_apply_prime_pow hprime] at hbase ⊢
    rw [hj, sum_range_succ]
    exact even_iff_two_dvd.mp (hbase.add_odd ho.pow)
  have hdiv : 2^S.card ∣ ∏ p ∈ k.primeFactors, σ 1 (p ^ k.factorization p) := by
    rw [← Finset.prod_const (s := S) (b := 2)]
    exact (Finset.prod_dvd_prod_of_dvd _ _ heven).trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..))
  have hs : σ 1 k = ∏ p ∈ k.primeFactors, σ 1 (p ^ k.factorization p) := by
    calc σ 1 k = σ 1 (∏ p ∈ k.primeFactors, p ^ k.factorization p) :=
           congrArg (σ 1) (Nat.prod_primeFactors_pow_factorization hk)
         _ = _ := isMultiplicative_sigma.map_prod _ _ (by
           intro p hp q hq hne
           exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
             (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _)
  exact (hs ▸ hdiv).trans (dvd_mul_left _ _)

open scoped Pointwise in
private theorem prod_mem_set_pow {I : Type*} (s : Finset I) (q : I → ℕ) (M : Finset ℕ)
    (h : ∀ i ∈ s, q i ∈ M) : (∏ i ∈ s, q i) ∈ M^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact Finset.mul_mem_mul (h a (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))


private theorem dyadic_height {a n : ℕ} (h : 2^a ≤ n) : (a:ℝ) ≤ 2 * Real.log n := by
  have hr : (2 : ℝ)^a ≤ (n:ℝ) := by exact_mod_cast h
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hh
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) a)]

open scoped Pointwise in
/-- Signatures using at most roughly sqrt(log N) full prime powers have
negligible logarithmic size, uniformly for divisors of a smaller target. -/
theorem sparse_signature (N t : ℕ) (ht : 0 < t) (htN : t ≤ N) (hL : 4 ≤ Real.log N)
    (F : Finset ℕ) (hF : ∀ k ∈ F, k ∣ t) (S : ℕ → Finset ℕ)
    (hS : ∀ k ∈ F, S k ⊆ k.primeFactors)
    (hsmall : ∀ k ∈ F, ((S k).card : ℝ) ≤ Real.sqrt (Real.log N) + 1) :
    ((F.image (fun k => ∏ p ∈ S k, p ^ k.factorization p)).card : ℝ) ≤
      (N : ℝ)^(6 * Real.log (Real.log N) / Real.sqrt (Real.log N)) := by
  classical
  let L := Real.log (N:ℝ)
  let M := insert 1 ((t.primeFactors ×ˢ Finset.range (Nat.log 2 N + 1)).image (fun pe => pe.1 ^ pe.2))
  let B := ⌊Real.sqrt L + 1⌋₊
  have h1 : 1 ∈ M := Finset.mem_insert_self ..
  have hLL : 4 ≤ L := hL
  have hn' : 0 < (N : ℝ) := by exact_mod_cast ht.trans_le htN
  have hM : 0 < M.card := Finset.card_pos.mpr ⟨1, h1⟩
  have hcard : M.card ≤ t.primeFactors.card * (Nat.log 2 N + 1)+1 := calc
    _ ≤ _ := Finset.card_insert_le _ _
    _ ≤ _ := Nat.succ_le_succ (Finset.card_image_le.trans (by simp))
  have hlogt : Real.log (t:ℝ) ≤ L := Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast htN)
  have hcard' : (M.card : ℝ) ≤ L^4 := by
    have h : (M.card : ℝ) ≤ (t.primeFactors.card : ℝ) * ((Nat.log 2 N : ℕ) + (1:ℝ)) + 1 := by exact_mod_cast hcard
    have hbase : (Nat.log 2 N : ℝ) ≤ 2*L := dyadic_height (Nat.pow_log_le_self 2 (ht.trans_le htN).ne')
    have hpc : (t.primeFactors.card : ℝ) ≤ 2*L := (prime_count_log ht).trans (by linarith)
    calc (M.card : ℝ) ≤ _ := h
         _ ≤ (2*L)*(2*L + 1)+1 := by gcongr
         _ ≤ L^4 := by nlinarith [sq_nonneg (L^2-4), sq_nonneg (L-3)]
  have hnat : (F.image (fun k => ∏ p ∈ S k, p ^ k.factorization p)).card ≤ M.card^B := by
    apply le_trans _ Finset.card_pow_le
    apply Finset.card_le_card
    intro v hv
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    apply Finset.pow_subset_pow_right h1 (Nat.le_floor (hsmall k hk))
    apply prod_mem_set_pow
    intro p hp
    have hpk := hS k hk hp
    have hprime := Nat.prime_of_mem_primeFactors hpk
    have hkdiv := hF k hk
    have hk0 : k ≠ 0 := ne_zero_of_dvd_ne_zero ht.ne' hkdiv
    have hpow : 2 ^ k.factorization p ≤ N := calc
      _ ≤ p ^ k.factorization p := Nat.pow_le_pow_left hprime.two_le _
      _ ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.ordProj_dvd k p)
      _ ≤ N := (Nat.le_of_dvd ht hkdiv).trans htN
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨(p,k.factorization p), Finset.mem_product.mpr
      ⟨Nat.primeFactors_mono hkdiv ht.ne' hpk, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hpow))⟩, rfl⟩
  apply le_trans (by exact_mod_cast hnat : _ ≤ (M.card : ℝ)^B)
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by exact_mod_cast hM), Real.rpow_def_of_pos hn']
  apply Real.exp_le_exp.mpr
  have hrpos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hroot := Real.sq_sqrt (show 0 ≤ L by linarith)
  have hb : (B : ℝ) ≤ (3/2 : ℝ)*Real.sqrt L := by
    have hfloor := Nat.floor_le (show 0 ≤ Real.sqrt L + 1 by positivity)
    change (⌊_⌋₊ : ℝ) ≤ _
    have hr2 : 2 ≤ Real.sqrt L := (Real.le_sqrt_of_sq_le (by nlinarith : (2:ℝ)^2 ≤ L))
    linarith
  have hld : Real.log (M.card : ℝ) ≤ 4*Real.log L := by
    simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast hM) hcard'
  change Real.log (M.card:ℝ) * B ≤ L * (6 * Real.log L / Real.sqrt L)
  calc Real.log (M.card:ℝ) * B ≤ (4*Real.log L)*((3/2)*Real.sqrt L) :=
         mul_le_mul hld hb (Nat.cast_nonneg _) (by have := Real.log_nonneg (show 1 ≤ L by linarith); linarith)
       _ = _ := by field_simp; nlinarith only [congrArg (· * (12*Real.log L)) hroot]

/-- Bound the number of odd-exponent signatures when the target has small two-adic valuation. -/
theorem few_odd_signatures (n : ℕ) (hn : 0 < n) (hL : 4 ≤ Real.log n)
    (h₂ : (n.factorization 2 : ℝ) ≤ Real.sqrt (Real.log n)) (F : Finset ℕ)
    (he : ∀ k ∈ F, k * σ 1 k = n) :
    ((F.image (fun k => ∏ p ∈ k.primeFactors with p = 2 ∨ Odd (k.factorization p),
        p ^ k.factorization p)).card : ℝ) ≤ (n : ℝ)^(6*Real.log (Real.log n)/Real.sqrt (Real.log n)) := by
  apply sparse_signature n n hn le_rfl hL F (fun k hk => ⟨_, (he k hk).symm⟩) _
    (fun _ _ => Finset.filter_subset ..)
  intro k hk
  have heq := he k hk
  have hk0 : k ≠ 0 := by intro h; rw [h, zero_mul] at heq; exact hn.ne' heq.symm
  let J := k.primeFactors.filter (fun p => p ≠ 2 ∧ Odd (k.factorization p))
  have hJ : J.card ≤ n.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp (heq ▸ two_pow_odd_blocks_dvd k hk0)
  have ht : k.primeFactors.filter (fun p => p = 2 ∨ Odd (k.factorization p)) ⊆ insert 2 J := by
    intro p hp
    obtain ⟨hpk, h⟩ := Finset.mem_filter.mp hp
    by_cases h2 : p = 2
    · exact mem_insert.mpr (Or.inl h2)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hpk, h2, h.resolve_left h2⟩))
  have hc := (Finset.card_le_card ht).trans (Finset.card_insert_le 2 J)
  apply (by exact_mod_cast hc : _ ≤ (J.card : ℝ)+1).trans
  have hJ' : (J.card : ℝ) ≤ n.factorization 2 := by exact_mod_cast hJ
  linarith

/-- Bound the high even-exponent signature when few primes occur at least four times. -/
theorem few_fourth_signatures (N t : ℕ) (ht : 0 < t) (htN : t ≤ N) (hL : 4 ≤ Real.log N)
    (hsmall : ((t.primeFactors.filter fun p => 4 ≤ t.factorization p).card : ℝ) ≤ Real.sqrt (Real.log N))
    (F : Finset ℕ) (hd : ∀ k ∈ F, k ∣ t) :
    ((F.image (fun k => ∏ p ∈ k.primeFactors with 4 ≤ k.factorization p,
        p ^ k.factorization p)).card : ℝ) ≤ (N : ℝ)^(6*Real.log (Real.log N)/Real.sqrt (Real.log N)) := by
  apply sparse_signature N t ht htN hL F hd _ (fun _ _ => Finset.filter_subset ..)
  intro k hk
  have hkt := hd k hk
  have hk0 := ne_zero_of_dvd_ne_zero ht.ne' hkt
  have hsub : k.primeFactors.filter (fun p => 4 ≤ k.factorization p) ⊆
      t.primeFactors.filter (fun p => 4 ≤ t.factorization p) := by
    intro p hp
    obtain ⟨hpk, h4⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.primeFactors_mono hkt ht.ne' hpk,
      h4.trans ((Nat.factorization_le_iff_dvd hk0 ht.ne').mpr hkt p)⟩
  have hc : ((k.primeFactors.filter (fun p => 4 ≤ k.factorization p)).card:ℝ) ≤
      (t.primeFactors.filter (fun p => 4 ≤ t.factorization p)).card := by exact_mod_cast Finset.card_le_card hsub
  linarith

private theorem even_fiber_bound (n t : ℕ) (ht : 0 < t) (htn : t ≤ n)
    (hL : 4 ≤ Real.log n) (g : ℝ)
    (hfour : (((t.divisors.filter (fun k => k * σ 1 k = t)).image
        (fun k => ∏ p ∈ k.primeFactors with 4 ≤ k.factorization p,
          p ^ k.factorization p)).card : ℝ) ≤ (n : ℝ)^g)
    (F : Finset ℕ) (he : ∀ k ∈ F, k * σ 1 k = t)
    (hev : ∀ k ∈ F, ∀ p ∈ k.primeFactors, Even (k.factorization p)) :
    (F.card : ℝ) ≤ (n : ℝ)^g * (n : ℝ)^(6 * Real.log (Real.log n) / Real.sqrt (Real.log n)) := by
  classical
  let B := fun k : ℕ => ∏ p ∈ k.primeFactors with 4 ≤ k.factorization p, p ^ k.factorization p
  have hn : 0 < (n : ℝ) := by exact_mod_cast ht.trans_le htn
  have hk0 (k : ℕ) (hk : k ∈ F) : k ≠ 0 := by
    intro hz
    have h := he k hk
    rw [hz, zero_mul] at h
    omega
  apply count_by_factors F B _ _ (Real.rpow_nonneg hn.le _)
  · apply le_trans _ hfour
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    apply Finset.image_subset_image
    intro k hk
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_, (he k hk).symm⟩, ht.ne'⟩, he k hk⟩
  · exact fun k hk => prime_block_dvd k (hk0 k hk) _
  · intro b _ U hU
    by_cases hnon : U.Nonempty
    · let z := t / (b * σ 1 b)
      have hP (u : ℕ) (hu : u ∈ U) : u ≠ 0 ∧ u * σ 1 u = z ∧
          ∀ p ∈ u.primeFactors, u.factorization p = 2 := by
        obtain ⟨k, hk, hc, hku⟩ := hU u hu
        obtain ⟨h0, heq, _, hpr⟩ := split_witness k b u t (fun p => 4 ≤ k.factorization p)
          (hk0 k hk) (he k hk) hc hku
        refine ⟨h0, heq, ?_⟩
        intro p hp
        obtain ⟨hsmall, hfac⟩ := hpr p hp
        have hkdiv : u ∣ k := hku ▸ dvd_mul_left _ _
        have hpk := Nat.primeFactors_mono hkdiv (hk0 k hk) hp
        obtain ⟨j, hj⟩ := hev k hk p hpk
        have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd h0
          (Nat.dvd_of_mem_primeFactors hp)
        omega
      obtain ⟨u, hu⟩ := hnon
      have hp := hP u hu
      have hz : 0 < z := hp.2.1 ▸ Nat.mul_pos (Nat.pos_of_ne_zero hp.1) (sigma_pos 1 _ hp.1)
      apply square_tail_uniform hz ((Nat.div_le_self ..).trans htn) hL U (fun u hu => (hP u hu).2.1)
      intro v hv
      have h := hP v hv
      calc v = ∏ p ∈ v.primeFactors, p ^ v.factorization p := Nat.prod_primeFactors_pow_factorization h.1
           _ = _ := Finset.prod_congr rfl (fun p hp => congrArg (p ^ ·) (h.2.2 p hp))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hnon]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg hn.le _


private theorem local_bound (n : ℕ) (hn : 0 < n) (hL : 4 ≤ Real.log n) (α β : ℝ)
    (h1 : ((((Finset.Iic n).filter (fun k => k * σ 1 k = n)).image
      (fun k => ∏ p ∈ k.primeFactors with p = 2 ∨ Odd (k.factorization p),
        p ^ k.factorization p)).card : ℝ) ≤ (n : ℝ)^α)
    (h2 : ∀ t : ℕ, t ∣ n → Odd t → (((t.divisors.filter (fun k => k * σ 1 k = t)).image
        (fun k => ∏ p ∈ k.primeFactors with 4 ≤ k.factorization p,
          p ^ k.factorization p)).card : ℝ) ≤ (n : ℝ)^β) :
    ((#{k ≤ n | k * σ 1 k = n} : ℕ) : ℝ) ≤
      (n : ℝ)^(α + (β + 6 * Real.log (Real.log n) / Real.sqrt (Real.log n))) := by
  classical
  let F := (Finset.Iic n).filter (fun k => k * σ 1 k = n)
  let A := fun k : ℕ => ∏ p ∈ k.primeFactors with p = 2 ∨ Odd (k.factorization p), p ^ k.factorization p
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have he (k : ℕ) (hk : k ∈ F) : k * σ 1 k = n := (mem_filter.mp hk).2
  have hk0 (k : ℕ) (hk : k ∈ F) : k ≠ 0 := by
    intro hz
    have h := he k hk
    rw [hz, zero_mul] at h
    omega
  change (F.card : ℝ) ≤ _
  rw [Real.rpow_add hn', Real.rpow_add hn']
  apply count_by_factors F A _ _ (mul_nonneg (Real.rpow_nonneg hn'.le _) (Real.rpow_nonneg hn'.le _)) h1
  · exact fun k hk => prime_block_dvd k (hk0 k hk) _
  · intro a _ U hU
    by_cases hnon : U.Nonempty
    · let t := n / (a * σ 1 a)
      have hP (u : ℕ) (hu : u ∈ U) : u ≠ 0 ∧ u * σ 1 u = t ∧ t ∣ n ∧
          ∀ p ∈ u.primeFactors, p ≠ 2 ∧ Even (u.factorization p) := by
        obtain ⟨k, hk, hc, hku⟩ := hU u hu
        obtain ⟨h0, heq, hdvd, hpr⟩ := split_witness k a u n (fun p => p = 2 ∨ Odd (k.factorization p))
          (hk0 k hk) (he k hk) hc hku
        have hut : u * σ 1 u = t := heq
        refine ⟨h0, heq, hut ▸ hdvd, ?_⟩
        intro p hp
        obtain ⟨hnot, hfac⟩ := hpr p hp
        refine ⟨fun h => hnot (Or.inl h), ?_⟩
        rw [hfac, ← Nat.not_odd_iff_even]
        exact fun h => hnot (Or.inr h)
      obtain ⟨u, hu⟩ := hnon
      have hp := hP u hu
      have ht : 0 < t := hp.2.1 ▸ Nat.mul_pos (Nat.pos_of_ne_zero hp.1) (sigma_pos 1 _ hp.1)
      have hod : Odd t := hp.2.1 ▸ odd_tail u hp.1 hp.2.2.2
      exact even_fiber_bound n t ht (Nat.div_le_self ..) hL β (h2 t hp.2.2.1 hod) U
        (fun u hu => (hP u hu).2.1) (fun u hu p hp => ((hP u hu).2.2.2 p hp).2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hnon]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact (mul_nonneg (Real.rpow_nonneg hn'.le β) (Real.rpow_nonneg hn'.le _))

/-- A uniform unconditional estimate on targets with few exceptional prime powers. -/
theorem sparse_target_bound (n : ℕ) (hn : 0 < n) (hL : 4 ≤ Real.log n)
    (h₂ : (n.factorization 2 : ℝ) ≤ Real.sqrt (Real.log n))
    (h₄ : ((n.primeFactors.filter (fun p => p ≠ 2 ∧ 4 ≤ n.factorization p)).card : ℝ) ≤
      Real.sqrt (Real.log n)) :
    ((#{k ≤ n | k * σ 1 k = n} : ℕ) : ℝ) ≤ (n : ℝ)^
      (18 * Real.log (Real.log n) / Real.sqrt (Real.log n)) := by
  classical
  let e := 6 * Real.log (Real.log n) / Real.sqrt (Real.log n)
  have h := local_bound n hn hL e e
    (few_odd_signatures n hn hL h₂ _ (fun _ hk => (mem_filter.mp hk).2)) (by
      intro t htn ho
      have ht0 := ne_zero_of_dvd_ne_zero hn.ne' htn
      have hsub : t.primeFactors.filter (fun p => 4 ≤ t.factorization p) ⊆
          n.primeFactors.filter (fun p => p ≠ 2 ∧ 4 ≤ n.factorization p) := by
        intro p hp
        obtain ⟨hp, h4⟩ := mem_filter.mp hp
        have hne : p ≠ 2 := by
          rintro rfl
          exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hp))
        exact mem_filter.mpr ⟨Nat.primeFactors_mono htn hn.ne' hp, hne,
          h4.trans ((Nat.factorization_le_iff_dvd ht0 hn.ne').mpr htn p)⟩
      have hc : ((t.primeFactors.filter (fun p => 4 ≤ t.factorization p)).card:ℝ) ≤
          (n.primeFactors.filter (fun p => p ≠ 2 ∧ 4 ≤ n.factorization p)).card := by
        exact_mod_cast Finset.card_le_card hsub
      exact few_fourth_signatures n t (Nat.pos_of_ne_zero ht0) (Nat.le_of_dvd hn htn)
        hL (hc.trans h₄) _ (fun _ hk => Nat.dvd_of_mem_divisors (mem_filter.mp hk).1))
  convert h using 2
  dsimp [e]
  ring

/-- Erdős's first growth assertion holds on all fourth-power-free targets. -/
theorem fourth_power_free_weak :
    ∃ h : ℕ → ℝ, h =o[atTop] (fun n : ℕ => 1 / Real.log (Real.log n)) ∧
      ∀ᶠ n : ℕ in atTop, (∀ p : ℕ, p.Prime → ¬ p^4 ∣ n) →
        ((#{k ≤ n | k * σ 1 k = n} : ℕ) : ℝ) ≤ (n : ℝ)^h n := by
  classical
  refine ⟨fun n => 18 * Real.log (Real.log n) / Real.sqrt (Real.log n), ?_, ?_⟩
  · have heq : (fun n : ℕ => 18 * Real.log (Real.log n) / Real.sqrt (Real.log n)) =
          (fun n : ℕ => 3 * (6 * Real.log (Real.log n) / Real.sqrt (Real.log n))) := by
      funext n
      ring
    rw [heq]
    exact tail_exponent_negligible.const_mul_left (3:ℝ)
  · have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually_ge_atTop 9, eventually_ge_atTop 1] with n hL hn
    intro hfree
    have h₂ : n.factorization 2 < 4 := by
      by_contra! h
      exact hfree 2 Nat.prime_two ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr h)
    have hroot : (3:ℝ) ≤ Real.sqrt (Real.log n) := Real.le_sqrt_of_sq_le (by linarith)
    apply sparse_target_bound n hn (by linarith) (le_trans (by exact_mod_cast (show n.factorization 2 ≤ 3 by omega)) hroot)
    have hempty : n.primeFactors.filter (fun p => p ≠ 2 ∧ 4 ≤ n.factorization p) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp, _, h4⟩ := mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      exact hfree p hpr ((hpr.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mpr h4)
    simp [hempty, Real.sqrt_nonneg]

/-- Count the distinct products of the full two-part and the odd-prime powers
whose exponent is odd, for targets with large two-adic valuation. -/
def H1 : Prop :=
  ∃ f : ℕ → ℝ, f =o[atTop] (fun n : ℕ => 1 / Real.log (Real.log n)) ∧ ∀ᶠ n : ℕ in atTop,
    Real.sqrt (Real.log n) < (n.factorization 2 : ℝ) →
    ((((Finset.Iic n).filter (fun k => k * σ 1 k = n)).image
      (fun k => ∏ p ∈ k.primeFactors with p = 2 ∨ Odd (k.factorization p),
        p ^ k.factorization p)).card : ℝ) ≤ (n : ℝ) ^ f n

/-- At an odd target t up to N, count the realized products of complete
prime powers with exponent at least four, when many such primes divide t. -/
def H2 : Prop :=
  ∃ g : ℕ → ℝ, g =o[atTop] (fun n : ℕ => 1 / Real.log (Real.log n)) ∧ ∀ᶠ N : ℕ in atTop,
    ∀ t : ℕ, t ≤ N → Odd t →
      Real.sqrt (Real.log N) < ((t.primeFactors.filter fun p => 4 ≤ t.factorization p).card : ℝ) →
      (((t.divisors.filter (fun k => k * σ 1 k = t)).image
        (fun k => ∏ p ∈ k.primeFactors with 4 ≤ k.factorization p,
          p ^ k.factorization p)).card : ℝ) ≤ (N : ℝ) ^ g N

theorem main : H1 → H2 → type_of% @Erdos1060.erdos_1060.parts.i := by
  classical
  rintro ⟨f, hf, hF⟩ ⟨g, hg, hG⟩
  let e := fun n : ℕ => 6 * Real.log (Real.log n) / Real.sqrt (Real.log n)
  have he : e =o[atTop] (fun n : ℕ => 1 / Real.log (Real.log n)) := tail_exponent_negligible
  have hf' : (fun n : ℕ => |f n|) =o[atTop] (fun n : ℕ => 1 / Real.log (Real.log n)) := by simpa only [Real.norm_eq_abs] using hf.norm_left
  have hg' : (fun n : ℕ => |g n|) =o[atTop] (fun n : ℕ => 1 / Real.log (Real.log n)) := by simpa only [Real.norm_eq_abs] using hg.norm_left
  refine ⟨fun n => (|f n|+e n) + ((|g n|+e n) + e n), (hf'.add he).add ((hg'.add he).add he), ?_⟩
  have hlim : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hF, hG, hlim.eventually_ge_atTop 4, eventually_ge_atTop 1] with n h1 h2 hL hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have he0 : 0 ≤ e n := by
    dsimp [e]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (Real.sqrt_nonneg _)
  apply local_bound n hn hL (|f n|+e n) (|g n|+e n)
  · by_cases h : Real.sqrt (Real.log n) < (n.factorization 2 : ℝ)
    · exact (h1 h).trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith [le_abs_self (f n)]))
    · apply (few_odd_signatures n hn hL (le_of_not_gt h) _ (fun _ hk => (mem_filter.mp hk).2)).trans
      exact Real.rpow_le_rpow_of_exponent_le hn' (by change e n ≤ _; linarith [abs_nonneg (f n)])
  · intro t htn ho
    have ht : 0 < t := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega : n ≠ 0) htn)
    have htle := Nat.le_of_dvd hn htn
    by_cases h : Real.sqrt (Real.log n) < ((t.primeFactors.filter fun p => 4 ≤ t.factorization p).card : ℝ)
    · exact (h2 t htle ho h).trans (Real.rpow_le_rpow_of_exponent_le hn' (by linarith [le_abs_self (g n)]))
    · apply (few_fourth_signatures n t ht htle hL (le_of_not_gt h) _
          (fun _ hk => Nat.dvd_of_mem_divisors (mem_filter.mp hk).1)).trans
      exact Real.rpow_le_rpow_of_exponent_le hn' (by change e n ≤ _; linarith [abs_nonneg (g n)])

end OMA.R_Erdos1060_erdos_1060_parts_i_R2
