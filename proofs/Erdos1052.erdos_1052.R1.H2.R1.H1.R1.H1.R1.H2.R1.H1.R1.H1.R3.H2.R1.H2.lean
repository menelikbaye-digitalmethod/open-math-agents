import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R1
import Mathlib

/-!
The four stages of the divisor chain must each attain the binary allowance bound.
A reciprocal-sum estimate then forces each stage to contain one of 11, 23, or 31.
-/

-- Credit: @proxical
-- The rooted-support and divisor-chain calculation below adapts the merged
-- parent reduction in lefttosolve2/open-math-agents#50118.

open Finset Function Relation
open scoped BigOperators

namespace Erdos1052FourGroups

private def weight (p : ℕ) : ℚ := 1 / ((p : ℚ) - 1)

private theorem weight_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ weight p :=
  div_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hp))

private theorem geometric_bound (J : Finset ℕ) :
    (∑ j ∈ J, (1 / 4 : ℚ) ^ j) ≤ 4 / 3 := by
  let n := ∑ j ∈ J, (j + 1)
  have hsub : J ⊆ range n := by
    intro j hj
    exact mem_range.mpr (Nat.lt_of_succ_le (single_le_sum (fun k _ => Nat.zero_le (k + 1)) hj))
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  rw [geom_sum_eq (by norm_num : (1 / 4 : ℚ) ≠ 1)]
  have h := pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 4) n
  norm_num
  linarith

private theorem mersenne_form {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (h7 : p ≠ 7) (h31 : p ≠ 31) (h3 : ¬ 3 ∣ p + 1)
    (hchild : ∀ q, q.Prime → 3 < q → ¬ q ∣ p + 1) :
    ∃ j : ℕ, p + 1 = 128 * 4 ^ j := by
  have h2 : 2 ∣ p + 1 := ((hp.odd_of_ne_two (by omega)).add_one).two_dvd
  have hpf : (p + 1).primeFactors = {2} := by
    ext q
    simp only [mem_singleton, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hd, _⟩
      by_contra hne
      have hq2 := hq.two_le
      by_cases heq : q = 3
      · exact h3 (heq ▸ hd)
      · exact hchild q hq (by omega) hd
    · rintro rfl
      exact ⟨Nat.prime_two, h2, Nat.succ_ne_zero p⟩
  let e := (p + 1).factorization 2
  have heq : 2 ^ e = p + 1 := by
    have h := Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero p)
    change (∏ q ∈ (p + 1).primeFactors, q ^ (p + 1).factorization q) = p + 1 at h
    simpa only [hpf, prod_singleton] using h
  have hprime : e.Prime := Nat.Prime.of_mersenne (by
    rwa [mersenne, heq, Nat.add_sub_cancel])
  have he7 : 7 ≤ e := by
    by_contra! hlt
    have small_prime (m : Fin 7) : m.val.Prime → m.val = 2 ∨ m.val = 3 ∨ m.val = 5 := by
      decide +revert
    have hs : e = 2 ∨ e = 3 ∨ e = 5 := small_prime ⟨e, hlt⟩ hprime
    rcases hs with h | h | h
    · have hsmall : 4 = p + 1 := by simpa only [h, show (2:ℕ)^2 = 4 by decide] using heq
      omega
    · exact h7 (Nat.succ.inj (by simpa only [h, show (2:ℕ)^3 = 7 + 1 by decide] using heq.symm : p + 1 = 7 + 1))
    · exact h31 (Nat.succ.inj (by simpa only [h, show (2:ℕ)^5 = 31 + 1 by decide] using heq.symm : p + 1 = 31 + 1))
  obtain ⟨k, hk⟩ := hprime.odd_of_ne_two (by omega)
  have he : e = 7 + 2 * (k - 3) := by omega
  refine ⟨k - 3, ?_⟩
  rw [← heq, he, pow_add, pow_mul]
  rfl

private theorem small_ternary (p : Fin 47) :
    p.val.Prime → 3 < p.val → 3 ∣ p.val + 1 →
      p.val = 5 ∨ p.val = 11 ∨ p.val = 17 ∨ p.val = 23 ∨ p.val = 29 ∨ p.val = 41 := by
  decide +revert

private theorem weight_sum_bound (S : Finset ℕ)
    (hPrime : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hClosed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p + 1 → q ∈ S)
    (hUnique : ∀ p ∈ S, ∀ p' ∈ S, ∀ q ∈ S, q ∣ p + 1 → q ∣ p' + 1 → p = p')
    (h5 : 5 ∉ S) (h7 : 7 ∉ S) (h11 : 11 ∉ S) (h17 : 17 ∉ S)
    (h23 : 23 ∉ S) (h31 : 31 ∉ S) :
    (∑ p ∈ S, weight p) ≤ ((∑ p ∈ S, (p + 1).factorization 3 : ℕ) : ℚ) / 23 + 4 / 189 := by
  classical
  -- Vertices with a successor divisible by three are charged directly.
  -- The remaining vertices either have a child or have a power-of-two successor.
  let B := S.filter (fun p => 3 ∣ p + 1)
  let C := (S \ B).filter (fun p => ∃ q ∈ S, q ∣ p + 1)
  let M := (S \ B) \ C
  have hB : B ⊆ S := filter_subset _ _
  have hC : C ⊆ S \ B := filter_subset _ _
  have hCS : C ⊆ S := hC.trans sdiff_subset
  have hTernary (p : ℕ) (hp : p ∈ B) : 47 ≤ p := by
    obtain ⟨hpS, hd⟩ := mem_filter.mp hp
    by_contra! hsmall
    rcases small_ternary ⟨p, hsmall⟩ (hPrime p hpS).1 (hPrime p hpS).2 hd with
      h | h | h | h | h | h
    · exact h5 (h ▸ hpS)
    · exact h11 (h ▸ hpS)
    · exact h17 (h ▸ hpS)
    · exact h23 (h ▸ hpS)
    · exact h5 (hClosed 29 (h ▸ hpS) 5 Nat.prime_five (by decide) (by decide))
    · exact h7 (hClosed 41 (h ▸ hpS) 7 (by norm_num) (by decide) (by decide))
  have hBsum : (∑ p ∈ B, weight p) ≤
      ((∑ p ∈ S, (p + 1).factorization 3 : ℕ) : ℚ) / 46 := by
    calc
      _ ≤ ∑ p ∈ B, ((p + 1).factorization 3 : ℚ) / 46 := by
        apply sum_le_sum
        intro p hp
        have h46 : (46 : ℚ) ≤ (p : ℚ) - 1 := by
          have h := hTernary p hp
          have h' : (47 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h
          linarith
        have hfac0 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) (mem_filter.mp hp).2
        have hv : (1 : ℚ) ≤ ((p + 1).factorization 3 : ℚ) := by exact_mod_cast hfac0
        exact (one_div_le_one_div_of_le (by norm_num) h46).trans
          (div_le_div_of_nonneg_right hv (by norm_num))
      _ = ((∑ p ∈ B, (p + 1).factorization 3 : ℕ) : ℚ) / 46 := by
        rw [Nat.cast_sum, sum_div]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast (sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => Nat.zero_le _))
  have hMform (p : ℕ) (hp : p ∈ M) : ∃ j : ℕ, p + 1 = 128 * 4 ^ j := by
    obtain ⟨hpS, hpB⟩ := mem_sdiff.mp (mem_sdiff.mp hp).1
    have hno3 : ¬ 3 ∣ p + 1 := fun hd => hpB (mem_filter.mpr ⟨hpS, hd⟩)
    refine mersenne_form (hPrime p hpS).1 (hPrime p hpS).2
      (fun h => h7 (h ▸ hpS)) (fun h => h31 (h ▸ hpS)) hno3 ?_
    intro q hq hq3 hd
    exact (mem_sdiff.mp hp).2
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hpS, hpB⟩, q, hClosed p hpS q hq hq3 hd, hd⟩)
  let j (p : ℕ) : ℕ := if hp : p ∈ M then Classical.choose (hMform p hp) else 0
  have hj (p : ℕ) (hp : p ∈ M) : p + 1 = 128 * 4 ^ j p := by
    simp only [j, dif_pos hp]
    exact Classical.choose_spec (hMform p hp)
  have hjInj : Set.InjOn j (M : Set ℕ) := by
    intro p hp q hq h
    have hpw := hj p hp
    rw [h, ← hj q hq] at hpw
    omega
  have hMsum : (∑ p ∈ M, weight p) ≤ 2 / 189 := by
    calc
      _ ≤ ∑ p ∈ M, (1 / 126 : ℚ) * (1 / 4 : ℚ) ^ j p := by
        apply sum_le_sum
        intro p hp
        have hpow := hj p hp
        have hpw : (p : ℚ) + 1 = 128 * (4 : ℚ) ^ j p := by exact_mod_cast hpow
        have hp1 : (1 : ℚ) ≤ (4 : ℚ) ^ j p := one_le_pow₀ (by norm_num)
        have hden : 126 * (4 : ℚ) ^ j p ≤ (p : ℚ) - 1 := by linarith
        calc
          _ ≤ 1 / (126 * (4 : ℚ) ^ j p) :=
            one_div_le_one_div_of_le (by positivity) hden
          _ = _ := by rw [div_pow, one_pow, one_div_mul_one_div]
      _ = (1 / 126 : ℚ) * ∑ t ∈ M.image j, (1 / 4 : ℚ) ^ t := by
        rw [mul_sum, sum_image hjInj]
      _ ≤ _ := by
        have hg := geometric_bound (M.image j)
        linarith
  have hChild (p : ℕ) (hp : p ∈ C) : ∃ q ∈ S, q ∣ p + 1 := (mem_filter.mp hp).2
  let f (p : ℕ) := if hp : p ∈ C then Classical.choose (hChild p hp) else 0
  have hf (p : ℕ) (hp : p ∈ C) : f p ∈ S ∧ f p ∣ p + 1 := by
    simp only [f, dif_pos hp]
    exact Classical.choose_spec (hChild p hp)
  have hfInj : Set.InjOn f (C : Set ℕ) := by
    intro p hp q hq he
    exact hUnique p (hCS hp) q (hCS hq) (f p) (hf p hp).1 (hf p hp).2
      (he ▸ (hf q hq).2)
  have hCsum : (∑ p ∈ C, weight p) ≤ (1/2 : ℚ) * ∑ p ∈ S, weight p := by
    calc
      _ ≤ ∑ p ∈ C, (1/2 : ℚ) * weight (f p) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hr, hdiv⟩ := hf p hp
        let r := f p
        have hr4 := (hPrime r hr).2
        have hoP := ((hPrime p (hCS hp)).1.odd_of_ne_two (by have := (hPrime p (hCS hp)).2; omega))
        have hoR := ((hPrime r hr).1.odd_of_ne_two (by omega))
        obtain ⟨k, hk⟩ := hdiv
        have hk2 : 2 ≤ k := by
          by_contra! he
          interval_cases k
          · simp at hk
          · have heP := Nat.odd_iff.mp hoP
            have heR := Nat.odd_iff.mp hoR
            simp only [mul_one] at hk
            change p + 1 = r at hk
            omega
        have hLe := Nat.mul_le_mul_left r hk2
        change p + 1 = r * k at hk
        rw [← hk, mul_comm r 2] at hLe
        have hDen : 2 * ((r : ℚ) - 1) ≤ (p : ℚ) - 1 := by
          have hNat : 2 * r ≤ p + 1 := hLe
          have hRat : 2 * (r : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hNat
          linarith
        calc
          _ ≤ (1 : ℚ) / (2 * ((r : ℚ) - 1)) :=
            one_div_le_one_div_of_le (by
              have hrQ : (3 : ℚ) < r := by exact_mod_cast hr4
              linarith) hDen
          _ = _ := by simp only [weight, r, one_div_mul_one_div]
      _ = (1/2 : ℚ) * ∑ p ∈ C.image f, weight p := by rw [mul_sum, sum_image hfInj]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (fun p hp => (hf p hp).1))
          (fun p hp _ => weight_nonneg (Nat.one_le_of_lt (hPrime p hp).1.pos))) (by norm_num)
  have hsplit₁ := sum_sdiff (f := weight) hB
  have hsplit₂ := sum_sdiff (f := weight) hC
  change (∑ p ∈ M, weight p) + (∑ p ∈ C, weight p) = ∑ p ∈ S \ B, weight p at hsplit₂
  linarith

private theorem prod_mul_sum_bound (S : Finset ℕ)
    (f w : ℕ → ℚ) (hf : ∀ p ∈ S, 0 ≤ f p)
    (hw : ∀ p ∈ S, 0 ≤ w p ∧ f p * (1 - w p) ≤ 1)
    (hs : ∑ p ∈ S, w p ≤ 1) :
    (∏ p ∈ S, f p) * (1 - ∑ p ∈ S, w p) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpS := mem_insert_self p S
    have hs0 : 0 ≤ ∑ q ∈ S, w q := sum_nonneg (fun q hq => (hw q (mem_insert_of_mem hq)).1)
    rw [sum_insert hp] at hs
    have hsw : ∑ q ∈ S, w q ≤ 1 := by linarith [(hw p hpS).1]
    have hpr : 0 ≤ ∏ q ∈ S, f q := prod_nonneg (fun q hq => hf q (mem_insert_of_mem hq))
    have hi := ih (fun q hq => hf q (mem_insert_of_mem hq))
      (fun q hq => hw q (mem_insert_of_mem hq)) hsw
    rw [prod_insert hp, sum_insert hp]
    calc
      _ ≤ (f p * ∏ q ∈ S, f q) * ((1 - w p) * (1 - ∑ q ∈ S, w q)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hf p hpS) hpr)
        nlinarith [mul_nonneg (hw p hpS).1 hs0]
      _ = (f p * (1 - w p)) * ((∏ q ∈ S, f q) * (1 - ∑ q ∈ S, w q)) := by ring
      _ ≤ 1 * 1 := mul_le_mul (hw p hpS).2 hi (mul_nonneg hpr (sub_nonneg.mpr hsw)) (by norm_num)
      _ = 1 := by norm_num

private theorem quotient_eq (S : Finset ℕ) (e x : ℕ)
    (hx : 0 < x)
    (hPrime : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hEq : x * ∏ p ∈ S, (p + 1) = 2 ^ e * 9 * ∏ p ∈ S, p) :
    (∏ p ∈ S, (((p : ℚ) + 1) / (p : ℚ))) = (2 : ℚ) ^ e * 9 / (x : ℚ) := by
  have h : (x : ℚ) * (∏ p ∈ S, ((p : ℚ) + 1)) =
      (2 : ℚ) ^ e * 9 * ∏ p ∈ S, (p : ℚ) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) hEq
    push_cast at h
    exact h
  have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hp0 : (∏ p ∈ S, (p : ℚ)) ≠ 0 := ne_of_gt
    (prod_pos (fun p hp => by exact_mod_cast (hPrime p hp).1.pos))
  rw [prod_div_distrib]
  apply (div_eq_div_iff hp0 hxq).mpr
  simpa only [mul_comm (x : ℚ), mul_comm (∏ p ∈ S, (p : ℚ))] using h

private theorem region_has_small (S : Finset ℕ) {e x : ℕ}
    (hx : 0 < x)
    (hPrime : ∀ p ∈ S, p.Prime ∧ 3 < p)
    (hClosed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → 3 < q → q ∣ p + 1 → q ∈ S)
    (hUnique : ∀ p ∈ S, ∀ p' ∈ S, ∀ q ∈ S, q ∣ p + 1 → q ∣ p' + 1 → p = p')
    (h7 : 7 ∉ S) (h17 : 17 ∉ S)
    (hEq : x * ∏ p ∈ S, (p + 1) = 2 ^ e * 9 * ∏ p ∈ S, p)
    (hLower : 256 * 2 ^ e ≤ 33 * x)
    (hUpper : (x ≤ 8 * 2 ^ e ∧ (∑ p ∈ S, (p + 1).factorization 3) ≤ 2) ∨
      (4*x ≤ 33*2^e ∧ (∑ p ∈ S, (p + 1).factorization 3) ≤ 1)) :
    1 ≤ (S ∩ ({11, 23, 31} : Finset ℕ)).card := by
  classical
  let f : ℕ → ℚ := fun p => ((p : ℚ) + 1) / (p : ℚ)
  have hf (p : ℕ) (hp : p ∈ S) : 1 ≤ f p := by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (hPrime p hp).1.pos
    exact (le_div_iff₀ hp0).mpr (by linarith)
  have hq := quotient_eq S e x hx hPrime hEq
  change (∏ p ∈ S, f p) = _ at hq
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx
  have hlq : (256 : ℚ) * 2 ^ e ≤ 33 * x := by exact_mod_cast hLower
  have h5 : 5 ∉ S := by
    intro hmem
    have hs : f 5 ≤ ∏ p ∈ S, f p := by
      rw [← Finset.mul_prod_erase S f hmem]
      conv_lhs => rw [← mul_one (f 5)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num [f])
      exact Finset.one_le_prod (fun p hp => hf p (mem_of_mem_erase hp))
    rw [hq] at hs
    have hv := (le_div_iff₀ hxq).mp hs
    norm_num [f] at hv
    linarith
  by_contra! hn
  have hempty : S ∩ ({11, 23, 31} : Finset ℕ) = ∅ := card_eq_zero.mp (by omega)
  have h11 : 11 ∉ S := fun hp => by
    have hm : 11 ∈ S ∩ ({11, 23, 31} : Finset ℕ) := mem_inter.mpr ⟨hp, by simp⟩
    simp [hempty] at hm
  have h23 : 23 ∉ S := fun hp => by
    have hm : 23 ∈ S ∩ ({11, 23, 31} : Finset ℕ) := mem_inter.mpr ⟨hp, by simp⟩
    simp [hempty] at hm
  have h31 : 31 ∉ S := fun hp => by
    have hm : 31 ∈ S ∩ ({11, 23, 31} : Finset ℕ) := mem_inter.mpr ⟨hp, by simp⟩
    simp [hempty] at hm
  have hW := weight_sum_bound S hPrime hClosed hUnique h5 h7 h11 h17 h23 h31
  have hcalc (C : ℚ) (hbound : ∑ p ∈ S, weight p ≤ C) (hc : C ≤ 1) :
      (∏ p ∈ S, f p) * (1 - C) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hbound 1)
      (prod_nonneg (fun p hp => (by norm_num : (0 : ℚ) ≤ 1).trans (hf p hp)))).trans ?_
    apply prod_mul_sum_bound S f weight (fun p hp => (by norm_num : (0 : ℚ) ≤ 1).trans (hf p hp))
      (fun p hp => ⟨weight_nonneg (Nat.one_le_of_lt (hPrime p hp).1.pos), ?_⟩) (hbound.trans hc)
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (hPrime p hp).1.pos
    have hp3 : (3 : ℚ) < p := by exact_mod_cast (hPrime p hp).2
    have hs : (p : ℚ) - 1 ≠ 0 := by linarith
    have heq : f p * (1 - weight p) = 1 - 2 / ((p : ℚ) * ((p : ℚ) - 1)) := by
      dsimp [f, weight]
      field_simp
      ring
    rw [heq]
    have : 0 ≤ (2 : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) :=
      div_nonneg (by norm_num) (mul_nonneg hp0.le (by linarith))
    linarith
  rcases hUpper with ⟨hxU, hβ⟩ | ⟨hxU, hβ⟩
  · have hPor : (9 / 8 : ℚ) ≤ ∏ p ∈ S, f p := by
      rw [hq, le_div_iff₀ hxq]
      have huq : (x : ℚ) ≤ 8 * 2 ^ e := by exact_mod_cast hxU
      linarith
    have hCap : ((∑ p ∈ S, (p + 1).factorization 3 : ℕ) : ℚ) ≤ 2 := by exact_mod_cast hβ
    have hc : ∑ p ∈ S, weight p ≤ (2 / 23 + 4 / 189 : ℚ) :=
      hW.trans (add_le_add_left (div_le_div_of_nonneg_right hCap (show (0 : ℚ) ≤ 23 by norm_num)) _)
    have hh := hcalc _ hc (by norm_num)
    norm_num at hh
    linarith
  · have hPor : (12 / 11 : ℚ) ≤ ∏ p ∈ S, f p := by
      rw [hq, le_div_iff₀ hxq]
      have huq : (4 : ℚ) * x ≤ 33 * 2 ^ e := by exact_mod_cast hxU
      linarith
    have hCap : ((∑ p ∈ S, (p + 1).factorization 3 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast hβ
    have hc : ∑ p ∈ S, weight p ≤ (1 / 23 + 4 / 189 : ℚ) :=
      hW.trans (add_le_add_left (div_le_div_of_nonneg_right hCap (show (0 : ℚ) ≤ 23 by norm_num)) _)
    have hh := hcalc _ hc (by norm_num)
    norm_num at hh
    linarith

private theorem odd_dvd_of_odd {a p : ℕ} (ha : Odd a) (hp : p ∣ a) : Odd p := by
  obtain ⟨k,hk⟩ := hp
  exact (Nat.odd_mul.mp (hk ▸ ha)).1

set_option maxHeartbeats 6000000 in
/-- Four saturated stages require four distinct primes from a set of three. -/
private theorem four_stages_impossible {a p : ℕ} (hOdd : Odd a) (hp : p.Prime)
    (hFive : 5 ≤ p) (hDvd : p ∣ a) :
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun S : Finset ℕ => S ∪ S.biUnion
      (fun q => (q+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} →
    (2^a+1)*8192*(∏ q ∈ Q, (q+1)) = 2^(a+1)*6561*(∏ q ∈ Q, q) →
    padicValNat 3 a + (a.primeFactorsList.filter (fun q => q%3=2)).length = 4 →
    (∀ q : ℕ, q.Prime → q ∣ a → q%3 ≠ 1) → False := by
  dsimp only
  intro hDisjoint hBalance hMultiplicity hMod
  let binaryAllowance (b : ℕ) : ℕ :=
    3*b/2 + if b = 7 then 1 else 0

  have allowance_gap {b : ℕ} (hb : b ≤ 8) :
      33*3^b < 32*2^(binaryAllowance b+1) := by
    interval_cases b <;> decide

  have seed_quotient_near_binary {d e x : ℕ} (hd : 5 ≤ d)
      (hx : (2^d+1)*x = 2^(d+e)+1) : 32*2^e ≤ 33*x := by
    have hdPow : 32 ≤ (2:ℕ)^d := by
      calc
        32 = (2:ℕ)^5 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd
    have hSmall : 32*((2:ℕ)^d+1) ≤ 33*2^d := by omega
    apply Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (2:ℕ)^d+1)
    calc
      _ = (32*((2:ℕ)^d+1))*2^e := by ac_rfl
      _ ≤ (33*2^d)*2^e := Nat.mul_le_mul_right _ hSmall
      _ = 33*2^(d+e) := by
        rw [pow_add]
        ac_rfl
      _ ≤ 33*(2^(d+e)+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = _ := by rw [← hx]; ac_rfl

  have seed_stage_allowance {e alpha beta x : ℕ} (hb : beta ≤ 8)
      (hNear : 32*2^e ≤ 33*x) (hCost : x ≤ 2^alpha*3^beta) :
      e ≤ alpha+binaryAllowance beta := by
    by_contra! hn
    have hPow : (2:ℕ)^(alpha+(binaryAllowance beta+1)) ≤ 2^e :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hGap : 33*(2^alpha*3^beta) < 32*2^e := by
      calc
        _ = 2^alpha*(33*3^beta) := by ac_rfl
        _ < 2^alpha*(32*2^(binaryAllowance beta+1)) :=
          Nat.mul_lt_mul_of_pos_left (allowance_gap hb) (by positivity)
        _ = 32*2^(alpha+(binaryAllowance beta+1)) := by
          rw [pow_add (2:ℕ) alpha (binaryAllowance beta+1)]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hPow
    exact (not_lt_of_ge (hNear.trans (Nat.mul_le_mul_left _ hCost))) hGap

  have allowance_with_indicator {b : ℕ} (hb : b ≤ 8) :
      binaryAllowance b + (if 0 < b then 1 else 0) ≤ 2*b := by
    interval_cases b <;> decide

  have allowance_strict {b : ℕ} (hb3 : 3 ≤ b) (hb8 : b ≤ 8) :
      binaryAllowance b + 1 < 2*b := by
    interval_cases b <;> decide

  let RootPath (children : ℕ → Finset ℕ) :=
    ReflTransGen (fun p q => q ∈ children p)

  let RootedSupport (Q roots : Finset ℕ) (children : ℕ → Finset ℕ) : Prop :=
    roots ⊆ Q ∧
    (∀ {p q : ℕ}, p ∈ Q → q ∈ children p → q ∈ Q) ∧
    (∀ {p r : ℕ}, p ∈ Q → r ∈ roots → r ∉ children p) ∧
    (∀ {p q t : ℕ}, p ∈ Q → q ∈ Q → t ∈ children p → t ∈ children q → p = q) ∧
    (∀ {p : ℕ}, p ∈ Q → ∃ r ∈ roots, RootPath children r p)

  have iterate_from_roots (roots : Finset ℕ) (children : ℕ → Finset ℕ) (n : ℕ) :
      ∀ p ∈ (fun S : Finset ℕ => S ∪ S.biUnion children)^[n] roots,
        ∃ r ∈ roots, RootPath children r p := by
    induction n with
    | zero =>
      intro p hp
      exact ⟨p,hp,.refl⟩
    | succ n ih =>
      intro p hp
      rw [iterate_succ_apply'] at hp
      rcases mem_union.mp hp with hOld | hNew
      · exact ih p hOld
      · obtain ⟨q,hq,hEdge⟩ := mem_biUnion.mp hNew
        obtain ⟨r,hr,hPath⟩ := ih q hq
        exact ⟨r,hr,hPath.tail hEdge⟩

  have path_mem {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r p : ℕ} (hr : r ∈ roots) (hPath : RootPath children r p) : p ∈ Q := by
    induction hPath with
    | refl => exact forest.1 hr
    | tail _ edge ih => exact forest.2.1 ih edge

  have root_unique {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r s p : ℕ} (hr : r ∈ roots) (hs : s ∈ roots)
      (hR : RootPath children r p) (hS : RootPath children s p) : r = s := by
    induction hR with
    | refl =>
      rcases hS.cases_tail with hEq | ⟨prev,hPrev,hEdge⟩
      · exact hEq
      · exact (forest.2.2.1 ((path_mem forest) hs hPrev) hr hEdge).elim
    | @tail prev t hPrev hEdge ih =>
      rcases hS.cases_tail with hEq | ⟨other,hOther,hLast⟩
      · subst t
        exact (forest.2.2.1 ((path_mem forest) hr hPrev) hs hEdge).elim
      · have hEq := forest.2.2.2.1 ((path_mem forest) hr hPrev)
          ((path_mem forest) hs hOther) hEdge hLast
        subst other
        exact ih hOther

  let rootOf {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (p : ℕ) : ℕ :=
    if hp : p ∈ Q then Classical.choose (forest.2.2.2.2 hp) else p

  have root_spec {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {p : ℕ} (hp : p ∈ Q) :
      (rootOf forest) p ∈ roots ∧ RootPath children ((rootOf forest) p) p := by
    simp only [rootOf, dif_pos hp]
    exact Classical.choose_spec (forest.2.2.2.2 hp)

  have root_self {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {r : ℕ} (hr : r ∈ roots) : (rootOf forest) r = r := by
    obtain ⟨hRoot,hPath⟩ := (root_spec forest) (forest.1 hr)
    exact (root_unique forest) hRoot hr hPath .refl

  have root_edge {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {p t : ℕ} (hp : p ∈ Q) (hEdge : t ∈ children p) :
      (rootOf forest) t = (rootOf forest) p := by
    obtain ⟨hRootP,hPathP⟩ := (root_spec forest) hp
    obtain ⟨hRootT,hPathT⟩ := (root_spec forest) (forest.2.1 hp hEdge)
    exact (root_unique forest) hRootT hRootP hPathT (hPathP.tail hEdge)

  let region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (R : Finset ℕ) : Finset ℕ :=
    Q.filter (fun p => (rootOf forest) p ∈ R)

  have region_mono {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R S : Finset ℕ} (hRS : R ⊆ S) : (region forest) R ⊆ (region forest) S := by
    intro p hp
    obtain ⟨hpQ,hpR⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpQ,hRS hpR⟩

  have region_all {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) : (region forest) roots = Q := by
    ext p
    exact ⟨fun hp => (mem_filter.mp hp).1, fun hp => mem_filter.mpr ⟨hp,((root_spec forest) hp).1⟩⟩

  have region_sdiff {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) (R S : Finset ℕ) :
      (region forest) (R \ S) = (region forest) R \ (region forest) S := by
    ext p
    by_cases hp : p ∈ Q <;> simp [region,hp]

  have root_in_region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R : Finset ℕ} (hR : R ⊆ roots) : R ⊆ (region forest) R := by
    intro r hr
    exact mem_filter.mpr ⟨forest.1 (hR hr),by rwa [(root_self forest) (hR hr)]⟩

  have children_region {Q roots : Finset ℕ} {children : ℕ → Finset ℕ}
      (forest : RootedSupport Q roots children) {R : Finset ℕ} (hR : R ⊆ roots) :
      ((region forest) R).biUnion children = (region forest) R \ R := by
    ext t
    constructor
    · intro ht
      obtain ⟨p,hp,hChild⟩ := mem_biUnion.mp ht
      obtain ⟨hpQ,hpRoot⟩ := mem_filter.mp hp
      have htRoot : (rootOf forest) t ∈ R := by rwa [(root_edge forest) hpQ hChild]
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨forest.2.1 hpQ hChild,htRoot⟩,
        fun htr => forest.2.2.1 hpQ (hR htr) hChild⟩
    · intro ht
      obtain ⟨htRegion,htNotRoot⟩ := mem_sdiff.mp ht
      obtain ⟨htQ,htRoot⟩ := mem_filter.mp htRegion
      rcases ((root_spec forest) htQ).2.cases_tail with hEq | ⟨prev,hPrev,hEdge⟩
      · exact (htNotRoot (hEq ▸ htRoot)).elim
      · have hp := (path_mem forest) (hR htRoot) hPrev
        have hpRoot : (rootOf forest) prev ∈ R := by
          rwa [← (root_edge forest) hp hEdge]
        exact mem_biUnion.mpr ⟨prev,mem_filter.mpr ⟨hp,hpRoot⟩,hEdge⟩

  let largePrimeFactors (x : ℕ) := x.primeFactors.filter (3 < ·)

  let seed (a : ℕ) : ℕ := 2^a+1

  let children (p : ℕ) := largePrimeFactors (p+1)

  let support (a : ℕ) :=
    (fun S : Finset ℕ => S ∪ S.biUnion children)^[a+1] (largePrimeFactors (seed a))

  let Balanced (a : ℕ) (Q : Finset ℕ) : Prop :=
    seed a*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p)

  let SimpleAboveThree (x : ℕ) : Prop :=
    ∀ p : ℕ, p.Prime → 3 < p → ¬ p*p ∣ x

  let shiftCharge (S : Finset ℕ) (p : ℕ) : ℕ :=
    ∑ q ∈ S, (q+1).factorization p

  have mem_largePrimeFactors {x p : ℕ} (hx : x ≠ 0) :
      p ∈ largePrimeFactors x ↔ p.Prime ∧ 3 < p ∧ p ∣ x := by
    simp only [largePrimeFactors, mem_filter, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hp,hd,_⟩,hl⟩ => ⟨hp,hl,hd⟩, fun ⟨hp,hl,hd⟩ => ⟨⟨hp,hd,hx⟩,hl⟩⟩

  have balance_forest {a : ℕ} (hBalance : Balanced a (support a)) :
      RootedSupport (support a) (largePrimeFactors (seed a)) children ∧
      SimpleAboveThree (seed a) ∧ ∀ p ∈ support a, SimpleAboveThree (p+1) := by
    have hPrime (p : ℕ) (hp : p ∈ support a) : p.Prime ∧ p ≠ 2 :=
      ⟨(OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).1, by
        have hLarge := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).2
        omega⟩
    have hK : ∀ p : ℕ, p.Prime → p ∣ 6561 → p ∈ ({3} : Finset ℕ) := by
      intro p hp hd
      have hThree : p ∣ 3 := hp.dvd_of_dvd_pow (n := 8) hd
      exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hThree)
    obtain ⟨hClosed,hRoot,hUnique,hNoParent,hSimple,hSimpleShift,_⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts (m := a) (K := 6561) (K' := 8192) hPrime hK (by
        dsimp only [Balanced,seed] at hBalance
        exact hBalance)
    have hSmall (p : ℕ) (hp : 3 < p) : p ≠ 2 ∧ p ∉ ({3} : Finset ℕ) := by simp; omega
    have hFacts (p : ℕ) (hp : p ∈ largePrimeFactors (seed a)) := 
      (mem_largePrimeFactors (Nat.succ_ne_zero _)).mp hp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro r hr
      obtain ⟨hP,hLarge,hDvd⟩ := hFacts r hr
      exact hRoot r hP (hSmall r hLarge).1 (hSmall r hLarge).2 hDvd
    · intro p q hp hq
      obtain ⟨hP,hLarge,hDvd⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hq
      exact hClosed q hP (hSmall q hLarge).1 (hSmall q hLarge).2 p hp hDvd
    · intro p r hp hr hChild
      obtain ⟨hP,hLarge,hDvd⟩ := hFacts r hr
      exact hNoParent r hP (hSmall r hLarge).1 (hSmall r hLarge).2 hDvd p hp
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hChild).2.2
    · intro p q t hp hq ht ht'
      obtain ⟨hP,hLarge,hDvd⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp ht
      exact hUnique t hP (hSmall t hLarge).1 (hSmall t hLarge).2 p hp q hq hDvd
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp ht').2.2
    · intro p hp
      exact iterate_from_roots _ _ _ p hp
    · intro r hr hl
      exact hSimple r hr (hSmall r hl).1 (hSmall r hl).2
    · intro p hp r hr hl
      exact hSimpleShift r hr (hSmall r hl).1 (hSmall r hl).2 p hp

  have odd_simple_factorization {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x) :
      x = 3^(x.factorization 3) * ∏ r ∈ largePrimeFactors x, r := by
    have hPred : x-1+1 = x := Nat.sub_add_cancel hOdd.pos
    have hTwo : x.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hOdd.not_two_dvd_nat
    have hFactor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.factor_successor (p := x-1) (fun r hr => by
      obtain ⟨hP,hLarge,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hr
      rw [hPred]
      exact hSimple r hP hLarge)
    rw [hPred,hTwo,pow_zero,one_mul] at hFactor
    simpa only [largePrimeFactors,hPred] using hFactor

  have region_balance {Q roots : Finset ℕ}
      (forest : RootedSupport Q roots children)
      (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      x * (∏ p ∈ S, (p+1)) =
        2^(shiftCharge S 2) * 3^(x.factorization 3+shiftCharge S 3) * ∏ p ∈ S, p := by
    intro S
    let R := largePrimeFactors x
    have hSub : S ⊆ Q := filter_subset _ _
    have hRSub : R ⊆ S := (root_in_region forest) hRoots
    have hDisjoint : (S : Set ℕ).PairwiseDisjoint children := by
      intro p hp q hq hn
      exact disjoint_left.mpr (fun t ht ht' => hn (forest.2.2.2.1
        (hSub hp) (hSub hq) ht ht'))
    have hChildProduct : (∏ p ∈ S, ∏ q ∈ children p, q) = ∏ p ∈ S \ R, p := by
      rw [← prod_biUnion hDisjoint, (children_region forest) hRoots]
    have hTerms := prod_congr (s₁ := S) (s₂ := S) rfl (fun p hp =>
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.factor_successor (p := p) (fun r hr => by
        obtain ⟨hP,hLarge,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.child_iff.mp hr
        exact hSimpleShift p (hSub hp) r hP hLarge))
    rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,hChildProduct] at hTerms
    calc
      _ = (3^(x.factorization 3) * ∏ r ∈ R, r) *
          (2^(shiftCharge S 2) * 3^(shiftCharge S 3) * ∏ p ∈ S \ R, p) := by
        exact congrArg₂ Nat.mul (odd_simple_factorization hOdd hSimple) hTerms
      _ = 2^(shiftCharge S 2) * (3^(x.factorization 3)*3^(shiftCharge S 3)) *
          ((∏ p ∈ S \ R, p)*(∏ r ∈ R, r)) := by ac_rfl
      _ = _ := by rw [← pow_add, prod_sdiff hRSub]

  have region_cost {Q roots : Finset ℕ}
      (forest : RootedSupport Q roots children)
      (hPrimes : ∀ p ∈ Q, p.Prime) (hSimpleShift : ∀ p ∈ Q, SimpleAboveThree (p+1))
      {x : ℕ} (hOdd : Odd x) (hSimple : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ roots) :
      let S := (region forest) (largePrimeFactors x)
      x ≤ 2^(shiftCharge S 2) * 3^(x.factorization 3+shiftCharge S 3) := by
    intro S
    have hSub : S ⊆ Q := filter_subset _ _
    have hPositive : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hPrimes p (hSub hp)).pos
    apply Nat.le_of_mul_le_mul_right ?_ hPositive
    calc
      _ ≤ x*(∏ p ∈ S, (p+1)) := Nat.mul_le_mul_left _ (prod_le_prod' fun p _ => Nat.le_succ p)
      _ = _ := region_balance forest hSimpleShift hOdd hSimple hRoots

  have seedOdd {a : ℕ} (ha : a ≠ 0) : Odd (seed a) :=
    (Even.pow_of_ne_zero (by decide : Even 2) ha).add_one

  have total_charges {a : ℕ} (ha : a ≠ 0) (hBalance : Balanced a (support a)) :
      shiftCharge (support a) 2+12 = a ∧
        (seed a).factorization 3+shiftCharge (support a) 3 = 8 := by
    let Q := support a
    change seed a*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) at hBalance
    obtain ⟨forest,hSimple,hSimpleShift⟩ := balance_forest hBalance
    have hProduct := region_balance forest hSimpleShift (seedOdd ha) hSimple (Subset.refl _)
    dsimp only at hProduct
    rw [(region_all forest)] at hProduct
    have hPos : 0 < ∏ p ∈ Q, p :=
      prod_pos fun p hp => (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a p hp).1.pos
    have hEq : 2^(shiftCharge Q 2+13)*3^((seed a).factorization 3+shiftCharge Q 3) =
        2^(a+1)*3^8 := by
      apply Nat.eq_of_mul_eq_mul_right hPos
      rw [pow_add (2:ℕ) (shiftCharge Q 2) 13, show (2:ℕ)^13 = 8192 by decide]
      calc
        _ = (2^(shiftCharge Q 2)*3^((seed a).factorization 3+shiftCharge Q 3)*
            ∏ p ∈ Q, p)*8192 := by ac_rfl
        _ = (seed a*8192)*(∏ p ∈ Q, (p+1)) := by rw [← hProduct]; ac_rfl
        _ = _ := hBalance
    have hTwo := congrArg (padicValNat 2) hEq
    have hThree := congrArg (padicValNat 3) hEq
    rw [padicValNat_mul_pow_left _ _ (by decide : 2 ≠ 3),
        padicValNat_mul_pow_left _ _ (by decide : 2 ≠ 3)] at hTwo
    rw [padicValNat_mul_pow_right _ _ (by decide : 3 ≠ 2),
        padicValNat_mul_pow_right _ _ (by decide : 3 ≠ 2)] at hThree
    change shiftCharge (support a) 2+13 = a+1 at hTwo
    exact ⟨by omega,hThree⟩

  have seed_dvd_of_odd {d a : ℕ} (hOdd : Odd a) (hDiv : d ∣ a) : seed d ∣ seed a := by
    obtain ⟨k,hk⟩ := hDiv
    have hProd : Odd (d*k) := hk ▸ hOdd
    rw [hk]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.old_seed (Nat.odd_mul.mp hProd).2

  have large_factors_mono {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hDiv : m ∣ n) :
      largePrimeFactors m ⊆ largePrimeFactors n := by
    intro p hp
    obtain ⟨hP,hLarge,hDvd⟩ := (mem_largePrimeFactors hm).mp hp
    exact (mem_largePrimeFactors hn).mpr ⟨hP,hLarge,hDvd.trans hDiv⟩

  have large_factors_quotient {y x z : ℕ} (hy : y ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0)
      (hProd : z = y*x) (hSimple : SimpleAboveThree z) :
      largePrimeFactors x = largePrimeFactors z \ largePrimeFactors y := by
    ext p
    rw [mem_sdiff,mem_largePrimeFactors hx,mem_largePrimeFactors hy,mem_largePrimeFactors hz]
    constructor
    · intro h
      refine ⟨⟨h.1,h.2.1,?_⟩,?_⟩
      · rw [hProd]
        exact h.2.2.mul_left _
      · intro hp
        apply hSimple p h.1 h.2.1
        rw [hProd]
        exact Nat.mul_dvd_mul hp.2.2 h.2.2
    · rintro ⟨⟨hP,hLarge,hDvd⟩,hn⟩
      rw [hProd] at hDvd
      exact ⟨hP,hLarge,(hP.dvd_mul.mp hDvd).resolve_left (fun hp => hn ⟨hP,hLarge,hp⟩)⟩

  let SeedForest (a : ℕ) :=
    RootedSupport (support a) (largePrimeFactors (seed a)) children

  let prefixSupport {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    (region forest) (largePrimeFactors (seed d))

  let prefixAlpha {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    shiftCharge (prefixSupport forest d) 2

  let prefixBeta {a : ℕ} (forest : SeedForest a) (d : ℕ) :=
    (seed d).factorization 3 + shiftCharge (prefixSupport forest d) 3

  have prefixBeta_le_eight {a d : ℕ} (forest : SeedForest a)
      (hSeedDiv : seed d ∣ seed a)
      (hTotal : (seed a).factorization 3 + shiftCharge (support a) 3 = 8) :
      prefixBeta forest d ≤ 8 := by
    have hSeed : (seed d).factorization 3 ≤ (seed a).factorization 3 :=
      (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)).mpr hSeedDiv 3
    have hShift : shiftCharge (prefixSupport forest d) 3 ≤ shiftCharge (support a) 3 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    rw [← hTotal]
    exact Nat.add_le_add hSeed hShift

  have is_seed_divisible_by_three {d : ℕ} (hd : Odd d) : 3 ∣ seed d := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.seed_mod_three d hd
    change 2^d%3=2 at h
    change 3 ∣ 2^d+1
    omega

  have quotient_by_three_factor {d x : ℕ} (hd : Odd d)
      (hProduct : seed (d*3) = seed d*x) : 3 ∣ x := by
    obtain ⟨w,hw,hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.quotient_mod_three (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.seed_mod_three d hd) 1
    have hSame : seed d*w = seed d*x := by
      calc
        _ = (2^d)^3+1 := hw
        _ = seed (d*3) := by simp only [seed,pow_mul]
        _ = _ := hProduct
    have hEq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < seed d) hSame
    rw [← hEq]
    omega


  obtain ⟨forest,hSimple,hSimpleShift⟩ := balance_forest hBalance
  obtain ⟨hTwo,hThree⟩ := total_charges hOdd.pos.ne' hBalance
  have hPrimes (q : ℕ) (hq : q ∈ support a) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support a q hq
  have hNo7 : 7 ∉ support a := fun h => disjoint_left.mp hDisjoint h (by simp)
  have hNo17 : 17 ∉ support a := fun h => disjoint_left.mp hDisjoint h (by simp)
  let small : Finset ℕ := {11, 23, 31}
  let prefixSmall (d : ℕ) := (prefixSupport forest d ∩ small).card

  -- The binary bound is strict when a stage spends three or more units of
  -- ternary charge. At charge two the reciprocal estimate applies.
  have stage_result {e x : ℕ} (hOddX : Odd x) (hSimpleX : SimpleAboveThree x)
      (hRoots : largePrimeFactors x ⊆ largePrimeFactors (seed a))
      (hNear : 32*2^e ≤ 33*x) (hUpper : x ≤ 2^e ∨ (32*x ≤ 33*2^e ∧ 3 ∣ x)) :
      let S := (region forest) (largePrimeFactors x)
      let alpha := shiftCharge S 2
      let beta := x.factorization 3 + shiftCharge S 3
      0 < beta → beta ≤ 8 →
        e+1 ≤ alpha+2*beta ∧ (e+1 = alpha+2*beta → beta ≤ 1+(S ∩ small).card) := by
    intro S alpha beta hPos hBeta
    have hCost : x ≤ 2^alpha*3^beta :=
      region_cost forest (fun q hq => (hPrimes q hq).1) hSimpleShift hOddX hSimpleX hRoots
    have hBound := seed_stage_allowance hBeta hNear hCost
    have hAllowance := allowance_with_indicator hBeta
    rw [if_pos hPos] at hAllowance
    refine ⟨by omega, ?_⟩
    intro hSat
    have hBetaLe : beta ≤ 2 := by
      by_contra! hLarge
      have hStrict := allowance_strict hLarge hBeta
      omega
    by_cases hOne : beta ≤ 1
    · omega
    have hBetaEq : beta = 2 := by omega
    have hE : e = alpha+3 := by omega
    have hPow : 2^e = 8*2^alpha := by
      rw [hE, pow_add, mul_comm]
      rfl
    have hBalanceS : x * (∏ q ∈ S, (q+1)) = 2^alpha * 3^beta * ∏ q ∈ S, q :=
      region_balance forest hSimpleShift hOddX hSimpleX hRoots
    rw [hBetaEq] at hBalanceS
    have hSub : S ⊆ support a := filter_subset _ _
    have hClosed (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r.Prime) (hr3 : 3 < r)
        (hrd : r ∣ q+1) : r ∈ S := by
      have hChild : r ∈ children q :=
        (mem_largePrimeFactors (Nat.succ_ne_zero q)).mpr ⟨hr, hr3, hrd⟩
      obtain ⟨hqQ,hqR⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨forest.2.1 hqQ hChild, by rwa [(root_edge forest) hqQ hChild]⟩
    have hUnique (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r ∈ S) (t : ℕ) (ht : t ∈ S)
        (htq : t ∣ q+1) (htr : t ∣ r+1) : q = r := by
      obtain ⟨htPrime,htLarge⟩ := hPrimes t (hSub ht)
      exact forest.2.2.2.1 (hSub hq) (hSub hr)
        ((mem_largePrimeFactors (Nat.succ_ne_zero q)).mpr ⟨htPrime, htLarge, htq⟩)
        ((mem_largePrimeFactors (Nat.succ_ne_zero r)).mpr ⟨htPrime, htLarge, htr⟩)
    have hLower : 256*2^alpha ≤ 33*x := by rw [hPow] at hNear; omega
    have hUpper' :
        (x ≤ 8*2^alpha ∧ shiftCharge S 3 ≤ 2) ∨
          (4*x ≤ 33*2^alpha ∧ shiftCharge S 3 ≤ 1) := by
      change x.factorization 3 + shiftCharge S 3 = 2 at hBetaEq
      rcases hUpper with h | ⟨h,h3⟩
      · rw [hPow] at h
        exact Or.inl ⟨h, by omega⟩
      · rw [hPow] at h
        have hPositive := Nat.prime_three.factorization_pos_of_dvd hOddX.pos.ne' h3
        exact Or.inr ⟨by omega, by omega⟩
    have hSmall : 1 ≤ (S ∩ small).card :=
      region_has_small S hOddX.pos (fun q hq => hPrimes q (hSub hq)) hClosed hUnique
        (fun h => hNo7 (hSub h)) (fun h => hNo17 (hSub h)) hBalanceS hLower hUpper'
    omega

  have initial_prefix {d : ℕ} (hOddD : Odd d) (hLarge : 5 ≤ d) (hDvdA : d ∣ a) :
      d+1 ≤ prefixAlpha forest d+2*prefixBeta forest d ∧
      (d+1 = prefixAlpha forest d+2*prefixBeta forest d →
        prefixBeta forest d ≤ 1 + prefixSmall d) := by
    have hDiv := seed_dvd_of_odd hOdd hDvdA
    have hRoots := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDiv
    have hSimpleD : SimpleAboveThree (seed d) :=
      fun q hq hl h => hSimple q hq hl (h.trans hDiv)
    have hNear : 32*2^d ≤ 33*seed d := by
      change 32*2^d ≤ 33*(2^d+1)
      omega
    have hPow : 32 ≤ (2:ℕ)^d := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hLarge
    have hUpper : 32*seed d ≤ 33*2^d := by
      change 32*(2^d+1) ≤ 33*2^d
      omega
    have hThreeD := is_seed_divisible_by_three hOddD
    have hCharge := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) hThreeD
    have hBetaPos : 0 < prefixBeta forest d := Nat.lt_of_lt_of_le hCharge (Nat.le_add_right _ _)
    exact stage_result (seedOdd hOddD.pos.ne') hSimpleD hRoots hNear
      (Or.inr ⟨hUpper,hThreeD⟩) hBetaPos (prefixBeta_le_eight forest hDiv hThree)

  have extend_prefix {d r : ℕ} (hOddD : Odd d) (hOddR : Odd r) (hLarge : 5 ≤ d)
      (hDvd : d*r ∣ a) (hFlag : r=3 ∨ r%3=2) :
      d*r+prefixAlpha forest d+2*prefixBeta forest d+1 ≤
        d+prefixAlpha forest (d*r)+2*prefixBeta forest (d*r) ∧
      (d*r+prefixAlpha forest d+2*prefixBeta forest d+1 =
        d+prefixAlpha forest (d*r)+2*prefixBeta forest (d*r) →
          prefixBeta forest (d*r)+prefixSmall d ≤
            prefixBeta forest d+1+prefixSmall (d*r)) := by
    have hDiv := seed_dvd_of_odd hOdd hDvd
    have hSimpleNew : SimpleAboveThree (seed (d*r)) :=
      fun p hp hl h => hSimple p hp hl (h.trans hDiv)
    obtain ⟨x,hX⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.old_seed (d := d) hOddR
    change seed (d*r) = seed d*x at hX
    have hProductOdd : Odd (seed d*x) := hX ▸ seedOdd (Nat.mul_ne_zero hOddD.pos.ne' hOddR.pos.ne')
    have hOddX := (Nat.odd_mul.mp hProductOdd).2
    have hXpos := hOddX.pos
    have hXdiv : x ∣ seed (d*r) := by rw [hX]; exact dvd_mul_left _ _
    have hDividend : seed d ∣ seed (d*r) := ⟨x,hX⟩
    have hSimpleX : SimpleAboveThree x :=
      fun p hp hLarge hSq => hSimpleNew p hp hLarge (hSq.trans hXdiv)
    have hRootsNew := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDiv
    have hRootsX := large_factors_mono hXpos.ne' (Nat.succ_ne_zero _) (hXdiv.trans hDiv)
    have hRootsOld := large_factors_mono (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) hDividend
    let S := (region forest) (largePrimeFactors x)
    let alpha := shiftCharge S 2
    let beta := x.factorization 3 + shiftCharge S 3
    have hXroots : largePrimeFactors x = largePrimeFactors (seed (d*r)) \ largePrimeFactors (seed d) :=
      large_factors_quotient (Nat.succ_ne_zero _) hXpos.ne' (Nat.succ_ne_zero _) hX hSimpleNew
    have hSupport : S = prefixSupport forest (d*r) \ prefixSupport forest d := by
      change (region forest) (largePrimeFactors x) = _
      rw [hXroots,(region_sdiff forest)]
    have hSub : prefixSupport forest d ⊆ prefixSupport forest (d*r) := (region_mono forest) hRootsOld
    have hSum (p : ℕ) :
        shiftCharge S p + shiftCharge (prefixSupport forest d) p =
          shiftCharge (prefixSupport forest (d*r)) p := by
      dsimp only [shiftCharge]
      rw [hSupport, sum_sdiff hSub]
    have hFact : (seed (d*r)).factorization 3 = (seed d).factorization 3 + x.factorization 3 := by
      rw [hX, Nat.factorization_mul (Nat.succ_ne_zero _) hXpos.ne', Finsupp.add_apply]
    have hA : prefixAlpha forest d+alpha = prefixAlpha forest (d*r) := by
      have := hSum 2
      change alpha + prefixAlpha forest d = prefixAlpha forest (d*r) at this
      omega
    have hB : prefixBeta forest d+beta = prefixBeta forest (d*r) := by
      have := hSum 3
      change (seed d).factorization 3 + shiftCharge (prefixSupport forest d) 3 +
        (x.factorization 3 + shiftCharge S 3) =
        (seed (d*r)).factorization 3 + shiftCharge (prefixSupport forest (d*r)) 3
      omega
    have hStageBeta : beta ≤ 8 := by
      have := prefixBeta_le_eight forest hDiv hThree
      omega
    have hIsPositive : 0 < beta := by
      rcases hFlag with rfl | hr
      · exact Nat.lt_of_lt_of_le (Nat.prime_three.factorization_pos_of_dvd hXpos.ne'
          (quotient_by_three_factor hOddD hX)) (Nat.le_add_right _ _)
      · have hGrow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.new_bad_root hOddD hOddR hr hSimpleNew
        let before := (largePrimeFactors (seed d)).filter (fun p => p%3=2)
        let after := (largePrimeFactors (seed (d*r))).filter (fun p => p%3=2)
        change before.card < after.card at hGrow
        have hFresh : ∃ p, p ∈ after ∧ p ∉ before := by
          by_contra! hNo
          exact (not_lt_of_ge (card_le_card hNo)) hGrow
        obtain ⟨p,hp,hpNot⟩ := hFresh
        obtain ⟨hpNew,hpMod⟩ := mem_filter.mp hp
        have hpX : p ∈ largePrimeFactors x := by
          rw [hXroots]
          exact mem_sdiff.mpr ⟨hpNew, fun hOld => hpNot (mem_filter.mpr ⟨hOld,hpMod⟩)⟩
        have hpS : p ∈ S := (root_in_region forest) hRootsX hpX
        have hp3 : 3 ∣ p+1 := by change p%3=2 at hpMod; omega
        have hOne : 0 < (p+1).factorization 3 :=
          Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) hp3
        have hSummand : (p+1).factorization 3 ≤ shiftCharge S 3 :=
          single_le_sum (fun q _ => Nat.zero_le ((q+1).factorization 3)) hpS
        change 0 < x.factorization 3+shiftCharge S 3
        omega
    have hLe : d ≤ d*r := Nat.le_mul_of_pos_right _ hOddR.pos
    let e := d*r-d
    have hE : d+e=d*r := by dsimp [e]; omega
    have hNear : 32*2^e ≤ 33*x := seed_quotient_near_binary hLarge (by
      rw [hE]
      exact hX.symm)

    have hUpper : x ≤ 2^e := by
      apply Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < seed d)
      rw [← hX]
      change 2^(d*r)+1 ≤ (2^d+1)*2^e
      rw [← hE, pow_add, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (by positivity : 0 < (2:ℕ)^e) _
    obtain ⟨hLocal,hSat⟩ := stage_result hOddX hSimpleX hRootsX hNear
      (Or.inl hUpper) hIsPositive hStageBeta
    change e+1 ≤ alpha+2*beta at hLocal
    change (e+1 = alpha+2*beta → beta ≤ 1+(S ∩ small).card) at hSat
    have hSmallAdd : prefixSmall d + (S ∩ small).card = prefixSmall (d*r) := by
      have hSet : S ∩ small =
          (prefixSupport forest (d*r) ∩ small) \ (prefixSupport forest d ∩ small) := by
        rw [hSupport]
        ext q
        by_cases h : q ∈ small <;> simp [h]
      have hSub' : prefixSupport forest d ∩ small ⊆ prefixSupport forest (d*r) ∩ small :=
        inter_subset_inter_right hSub
      rw [hSet, add_comm]
      exact card_sdiff_add_card_eq_card hSub'
    refine ⟨by omega, ?_⟩
    intro hEq
    have hs := hSat (by omega)
    omega

  have prefix_chain (L : List ℕ) :
      ∀ d, Odd d → 5 ≤ d → (∀ q ∈ L, Odd q) → (∀ q ∈ L, q=3 ∨ q%3=2) →
        a = d*L.prod →
        a+L.length+prefixAlpha forest d+2*prefixBeta forest d ≤
          d+prefixAlpha forest a+2*prefixBeta forest a ∧
        (a+L.length+prefixAlpha forest d+2*prefixBeta forest d =
          d+prefixAlpha forest a+2*prefixBeta forest a →
            prefixBeta forest a+prefixSmall d ≤ prefixBeta forest d+L.length+prefixSmall a) := by
    induction L with
    | nil =>
      intro d _ _ _ _ hProd
      simp only [List.prod_nil,Nat.mul_one] at hProd
      subst d
      simp
    | cons q L ih =>
      intro d hd hLarge hOddL hFlag hProd
      have hq := hOddL q List.mem_cons_self
      have hNewProd : a = (d*q)*L.prod := by simpa [List.prod_cons,Nat.mul_assoc] using hProd
      have hDiv : d*q ∣ a := ⟨L.prod,hNewProd⟩
      obtain ⟨hInc,hSat⟩ := extend_prefix hd hq hLarge hDiv (hFlag q List.mem_cons_self)
      have hFiveNew := hLarge.trans (Nat.le_mul_of_pos_right d hq.pos)
      obtain ⟨hNext,hNextSat⟩ := ih (d*q) (Nat.odd_mul.mpr ⟨hd,hq⟩) hFiveNew
        (fun r hr => hOddL r (List.mem_cons_of_mem _ hr))
        (fun r hr => hFlag r (List.mem_cons_of_mem _ hr)) hNewProd
      simp only [List.length_cons]
      refine ⟨by omega, ?_⟩
      intro hEq
      have hStep := hSat (by omega)
      have hRest := hNextSat (by omega)
      omega

  let flagged (q : ℕ) : Bool := decide (q = 3 ∨ q%3 = 2)
  have count_flagged (L : List ℕ) :
      (L.filter flagged).length = L.count 3+(L.filter fun p => p%3=2).length := by
    induction L with
    | nil => rfl
    | cons p L ih =>
      simp [flagged] at ih
      by_cases hEq : p = 3
      · subst p
        simp [flagged]
        omega
      · by_cases hMod : p%3=2 <;> simp [flagged,hEq,hMod] <;> omega

  let L := a.primeFactorsList.erase p
  have hMem := (Nat.mem_primeFactorsList_iff_dvd hOdd.pos.ne' hp).mpr hDvd
  have hPerm : (p::L).Perm a.primeFactorsList := (List.perm_cons_erase hMem).symm
  have hProd : a = p*L.prod := by
    have hEq := hPerm.prod_eq
    rw [Nat.prod_primeFactorsList hOdd.pos.ne',List.prod_cons] at hEq
    exact hEq.symm
  have hOddL (q : ℕ) (hq : q ∈ L) : Odd q :=
    odd_dvd_of_odd hOdd (Nat.dvd_of_mem_primeFactorsList (List.mem_of_mem_erase hq))

  have hFlagAll (q : ℕ) (hq : q ∈ a.primeFactorsList) : q=3 ∨ q%3=2 := by
    obtain ⟨hqPrime,hqDiv⟩ := (Nat.mem_primeFactorsList hOdd.pos.ne').mp hq
    by_cases hz : q%3=0
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqPrime).mp
        (Nat.dvd_of_mod_eq_zero hz)).symm
    · exact Or.inr (by have := hMod q hqPrime hqDiv; omega)
  have hFilter : a.primeFactorsList.filter flagged = a.primeFactorsList :=
    List.filter_eq_self.mpr (fun q hq => by simpa [flagged] using hFlagAll q hq)
  have hCount : (a.primeFactorsList.filter flagged).length = 4 := by
    rw [count_flagged,Nat.primeFactorsList_count_eq,Nat.factorization_def _ Nat.prime_three]
    exact hMultiplicity
  rw [hFilter] at hCount
  have hLength := hPerm.length_eq
  simp only [List.length_cons,hCount] at hLength
  have hOddP := odd_dvd_of_odd hOdd hDvd
  obtain ⟨hStart,hStartSat⟩ := initial_prefix hOddP hFive hDvd
  obtain ⟨hChain,hChainSat⟩ := prefix_chain L p hOddP hFive hOddL
    (fun q hq => hFlagAll q (List.mem_of_mem_erase hq)) hProd
  have hFullA : prefixAlpha forest a = shiftCharge (support a) 2 := by
    change shiftCharge ((region forest) (largePrimeFactors (seed a))) 2 = _
    rw [(region_all forest)]
  have hFullB : prefixBeta forest a = 8 := by
    change (seed a).factorization 3+shiftCharge ((region forest) (largePrimeFactors (seed a))) 3 = _
    rw [(region_all forest),hThree]
  have hSmall : prefixSmall a ≤ 3 :=
    (card_le_card (inter_subset_right (s₁ := prefixSupport forest a) (s₂ := small))).trans (by decide)
  rw [hFullA,hFullB] at hChain hChainSat
  have hInitial := hStartSat (by omega)
  have hFinal := hChainSat (by omega)
  omega

end Erdos1052FourGroups

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro a ha hOdd
  dsimp only
  intro hDisjoint _ hBalance hSieve hCount hMod _
  have h27 : ¬27 ∣ a := by
    intro hDiv
    have hRem := Nat.dvd_iff_mod_eq_zero.mp hDiv
    have hParity := Nat.odd_iff.mp hOdd
    exact hSieve 27 (by decide) (by decide) (by decide) (by omega)
  obtain ⟨p,hPrime,hFive,hDiv⟩ := Erdos1052SeedStages.exists_large_prime_of_not_dvd_27 hOdd ha h27
  exact (Erdos1052FourGroups.four_stages_impossible hOdd hPrime hFive hDiv
    hDisjoint hBalance hCount hMod).elim
