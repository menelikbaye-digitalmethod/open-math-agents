import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2
import Mathlib

/-!
# Split the prime multiplier branch by its least prime after five

In the nine-prime normalization of the parent, the residual prime set has six
units of ternary charge and contains five. The existing path decomposition
bounds its abundance using terminal primes. If the remaining primes all exceed
31, the terminal product is too small for the normalized balance. Finite
divisibility then leaves 19, 23, 29 and 31 as the least residual prime after five.

Each hypothesis gives a uniform bound for a > 40000 in one of these cases.
The lower range is paid directly by 40000 in the assembled bound. In the upper
range the only centered divisors of 8p are 8 and 8p. The former is allowed,
and the latter exceeds the finite sieve cutoffs.
-/

namespace Erdos1052EightPrime

open Finset

private theorem factor_bound_antitone {q r : ℕ} (hq : 1 < q) (hqr : q ≤ r) :
    (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  have hqr' : (q : ℚ) ≤ r := by exact_mod_cast hqr
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [hqr']

private theorem attached_small_table :
    ∀ q : Fin 59, q.val.Prime → 32 ≤ q.val → ¬ 5 ∣ q.val + 1 := by decide +kernel

/-- A terminal attached to five has ratio at most `30 / 29` past 31. -/
theorem attached_to_five {q : ℕ} (hq : q.Prime) (h32 : 32 ≤ q) (h5 : 5 ∣ q + 1) :
    (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 30 / 29 := by
  have h59 : 59 ≤ q := by
    by_contra! h
    exact attached_small_table ⟨q, h⟩ hq h32 h5
  exact (factor_bound_antitone (q := 59) (by decide) h59).trans (by norm_num)

private theorem pure_small_table :
    ∀ q : Fin 141, q.val.Prime → 32 ≤ q.val → q.val ≠ 47 → 3 ∣ q.val + 1 →
      (∀ r ∈ (q.val + 1).primeFactors, r = 2 ∨ r = 3) →
      q.val = 53 ∨ q.val = 71 ∨ q.val = 107 := by decide +kernel

/-- Positive-cost pure terminals other than 47 pay at most `(71 / 70)^v`. -/
theorem pure_terminal_price {q : ℕ} (hq : q.Prime) (h32 : 32 ≤ q)
    (h47 : q ≠ 47) (h3 : 3 ∣ q + 1)
    (hs : ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3) :
    (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (71 / 70 : ℚ) ^ (q + 1).factorization 3 := by
  by_cases h141 : 141 ≤ q
  · have hv := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero q) h3
    calc
      _ ≤ (((141 : ℚ) + 1) / ((141 : ℚ) - 1)) := factor_bound_antitone (by decide) h141
      _ = (71 / 70 : ℚ) ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
  · have ht : q = 53 ∨ q = 71 ∨ q = 107 :=
      pure_small_table ⟨q, by omega⟩ hq h32 h47 h3 hs
    rcases ht with rfl | rfl | rfl <;> decide +kernel

theorem all_terminals_above_31_too_small :
    (6 / 5 : ℚ) * (128 / 125) * (30 / 29) * (24 / 23) * (71 / 70)^4 < ((187353 / 131072 : ℚ) - 1 / 10^20) := by
  norm_num

private theorem second_prime_table :
    ∀ q : Fin 32, q.val.Prime → 5 < q.val → q.val ∉ ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) →
      (∀ r : Fin 33, r.val.Prime → 3 < r.val → r.val ∣ q.val + 1 → r.val = 5) →
      ¬ 25 ∣ q.val + 1 → q.val ∈ ({19, 23, 29, 31} : Finset ℕ) := by decide +kernel

theorem second_prime_choices {q : ℕ} (hq : q.Prime) (h5 : 5 < q) (h31 : q ≤ 31)
    (hfixed : q ∉ ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ))
    (hchild : ∀ r : ℕ, r.Prime → 3 < r → r ∣ q + 1 → r = 5) (hsq : ¬ 25 ∣ q + 1) :
    q ∈ ({19, 23, 29, 31} : Finset ℕ) :=
  second_prime_table ⟨q, by omega⟩ hq h5 hfixed (fun r => hchild r.val) hsq

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

theorem normalized_lower {a C : ℕ} {R : Finset ℕ} (h : (((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    Disjoint R ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ∧
    5 ∈ R ∧ C * 257 = 2 ^ a + 1 ∧
    C * 2 ^ 18 * (∏ q ∈ R, (q + 1)) = 2 ^ (a + 1) * 3 ^ 6 * (∏ q ∈ R, q) ∧
    (∑ q ∈ R, (q + 1).factorization 3) ≤ 6))) (ha : 262 ≤ a) :
    ((187353 / 131072 : ℚ) - 1 / 10^20) ≤ (∏ q ∈ R, ((q : ℚ) + 1) / (q : ℚ)) := by
  obtain ⟨hpr, _, _, hsource, heq, _⟩ := h
  let X : ℚ := (2 : ℚ) ^ a
  let D : ℚ := ∏ q ∈ R, (q : ℚ)
  let U : ℚ := ∏ q ∈ R, ((q : ℚ) + 1)
  have hpD : 0 < D := prod_pos fun q hq => by exact_mod_cast (hpr q hq).1.pos
  have hpX : 0 < X := by dsimp [X]; positivity
  have hs : (C : ℚ) * 257 = X + 1 := by dsimp only [X]; exact_mod_cast hsource
  have he : (C : ℚ) * (262144 : ℚ) * U = X * 1458 * D := by
    have hv := congrArg (fun t : ℕ => (t : ℚ)) heq
    push_cast at hv
    rw [pow_succ] at hv
    dsimp only [X, D, U]
    nlinarith only [hv]
  have he' : (X + 1) * 131072 * U = X * 187353 * D := by
    have hmul := congrArg (fun x : ℚ => x * U) hs
    nlinarith only [hmul, he]
  have hA : (∏ q ∈ R, ((q : ℚ) + 1) / (q : ℚ)) = ((187353 / 131072 : ℚ) * X) / (X + 1) := by
    rw [prod_div_distrib]
    change U / D = _
    apply (div_eq_div_iff hpD.ne' (by positivity : X + 1 ≠ 0)).mpr
    nlinarith only [he']
  rw [hA]
  have hX : (2 : ℚ)^70 ≤ X := pow_le_pow_right₀ (by norm_num) (by omega)
  apply (le_div_iff₀ (by positivity : 0 < X + 1)).mpr
  norm_num at hX ⊢
  linarith

private theorem factor_nonneg {q : ℕ} (hq : 32 ≤ q) : 0 ≤ (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  have hq' : (32 : ℚ) ≤ q := by exact_mod_cast hq
  exact div_nonneg (by linarith) (by linarith)

private theorem price_pure_set (P : Finset ℕ)
    (hP : ∀ q ∈ P, q.Prime ∧ 32 ≤ q ∧ 3 ∣ q + 1 ∧
      ∀ r ∈ (q + 1).primeFactors, r = 2 ∨ r = 3)
    (hcost : (∑ q ∈ P, (q + 1).factorization 3) ≤ 5) :
    (∏ q ∈ P, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ (24/23 : ℚ)*(71/70)^4 := by
  let t : ℚ := 71/70
  let b : ℚ := (24/23)/t
  have hb : 1 ≤ b := by norm_num [b, t]
  have ht : 1 ≤ t := by norm_num [t]
  have hp (q : ℕ) (hq : q ∈ P) : (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ t^(q+1).factorization 3 *
      (if q=47 then b else 1) := by
    obtain ⟨pr, sz, tr, sp⟩ := hP q hq
    by_cases h : q = 47
    · subst q
      decide +kernel
    · simpa [h, t] using pure_terminal_price pr sz h tr sp
  have hprod := prod_le_prod (fun q hq => factor_nonneg (hP q hq).2.1) hp
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_ite_eq'] at hprod
  calc
    _ ≤ t^(∑ q ∈ P, (q + 1).factorization 3) * (if 47 ∈ P then b else 1) := hprod
    _ ≤ t^5 * b := by
      apply mul_le_mul (pow_le_pow_right₀ ht hcost) _ _ (by positivity)
      · split <;> first | exact le_rfl | exact hb
      · split <;> positivity
    _ = _ := by norm_num [b, t]

private theorem amount_if_no_small {a C : ℕ} {R : Finset ℕ} (h : (((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    Disjoint R ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ∧
    5 ∈ R ∧ C * 257 = 2 ^ a + 1 ∧
    C * 2 ^ 18 * (∏ q ∈ R, (q + 1)) = 2 ^ (a + 1) * 3 ^ 6 * (∏ q ∈ R, q) ∧
    (∑ q ∈ R, (q + 1).factorization 3) ≤ 6)))
    (hsize : ∀ q ∈ R.erase 5, 32 ≤ q) :
    (∏ q ∈ R, ((q : ℚ) + 1) / (q : ℚ)) ≤ (6/5 : ℚ)*(128/125)*(30/29)*(24/23)*(71/70)^4 := by
  classical
  have hpkt := h
  obtain ⟨hvalid, _, h5, _, _, hcost⟩ := hpkt
  obtain ⟨_, hclosed, hunique, _, _, _, _⟩ := E11EightMod48.ElevenEight.forest_rules h
  obtain ⟨H, M, hH, hM, hHs, hMs, hU, _, hB⟩ :=
    E11EightMod48.E5RemainderLeaves.multi_remainder (K := ({5} : Finset ℕ))
      (singleton_subset_iff.mpr h5) hvalid hclosed hunique
  have into {T : Finset ℕ} (hT : T ⊆ R \ {5}) : T ⊆ R.erase 5 := by
    intro q hq
    obtain ⟨hin, hout⟩ := mem_sdiff.mp (hT hq)
    exact mem_erase.mpr ⟨by simpa using hout, hin⟩
  have hiH := into hH
  have hiM := into hM
  have hH32 (q : ℕ) (hq : q ∈ H) : 32 ≤ q := hsize q (hiH hq)
  have hM32 (q : ℕ) (hq : q ∈ M) : 32 < q := by
    have hn := hsize q (hiM hq)
    have hp := (hvalid q (mem_erase.mp (hiM hq)).2).1
    by_contra! hz
    have eq : q = 32 := by omega
    subst q
    norm_num at hp
  have hMbound := E11EightMod48.ForestMersenneTail.leaf_bound (b:=5) (by decide) (by decide) M
    (fun q hq => ⟨(hvalid q (mem_erase.mp (hiM hq)).2).1, hM32 q hq, hMs q hq⟩)
  have hMprice : (∏ q ∈ M, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 128/125 := by
    convert hMbound using 1
    norm_num
  let P := H.filter (fun q => 5 ∣ q + 1)
  let Z := H.filter (fun q => ¬ 5 ∣ q + 1)
  have hPcard : P.card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq r hr
    obtain ⟨hqH, hqd⟩ := mem_filter.mp hq
    obtain ⟨hrH, hrd⟩ := mem_filter.mp hr
    exact hU q hqH r hrH 5 (by simp) hqd hrd
  have hPprice : (∏ q ∈ P, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ 30/29 := by
    calc
      _ ≤ ∏ _q ∈ P, (30/29 : ℚ) := prod_le_prod
        (fun q hq => factor_nonneg (hH32 q (mem_filter.mp hq).1))
        (fun q hq => attached_to_five
          (hvalid q (mem_erase.mp (hiH (mem_filter.mp hq).1)).2).1 (hH32 q (mem_filter.mp hq).1)
          (mem_filter.mp hq).2)
      _ = (30/29 : ℚ)^P.card := prod_const _
      _ ≤ (30/29 : ℚ)^1 := pow_le_pow_right₀ (by norm_num) hPcard
      _ = 30/29 := pow_one _
  have hErase : (∑ q ∈ R.erase 5, (q + 1).factorization 3) ≤ 5 := by
    rw [← sum_erase_add _ _ h5, show (5 + 1 : ℕ).factorization 3 = 1 by decide +kernel] at hcost
    omega
  have hZSub : Z ⊆ R.erase 5 := (filter_subset _ _).trans hiH
  have hZcost := (sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q + 1).factorization 3)
    hZSub (fun _ _ _ => Nat.zero_le _)).trans hErase
  have hZprice := price_pure_set Z (fun q hq => by
    obtain ⟨hqH, hn5⟩ := mem_filter.mp hq
    obtain ⟨⟨d, hd, hdiv⟩, hs⟩ := hHs q hqH
    have h3 : 3 ∣ q+1 := by
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hdiv
      · exact (hn5 hdiv).elim
    refine ⟨(hvalid q (mem_erase.mp (hZSub hq)).2).1, hH32 q hqH, h3, fun r hr => ?_⟩
    by_cases h2 : r=2
    · exact Or.inl h2
    · have rd := Nat.dvd_of_mem_primeFactors hr
      have hd' := hs r (Nat.prime_of_mem_primeFactors hr) h2 rd
      simp only [mem_insert, mem_singleton] at hd'
      rcases hd' with rfl | rfl
      · exact Or.inr rfl
      · exact (hn5 rd).elim) hZcost
  have hBand : (∏ q ∈ R, ((q : ℚ) + 1) / (q : ℚ)) ≤ (6/5 : ℚ)*((∏ q ∈ H, (((q : ℚ) + 1) / ((q : ℚ) - 1)))*(∏ q ∈ M, (((q : ℚ) + 1) / ((q : ℚ) - 1)))) := by
    simpa [show (5 : ℚ) + 1 = 6 by norm_num] using hB
  have hHsplit : (∏ q ∈ H, (((q : ℚ) + 1) / ((q : ℚ) - 1))) =
      (∏ q ∈ P, (((q : ℚ) + 1) / ((q : ℚ) - 1)))*(∏ q ∈ Z, (((q : ℚ) + 1) / ((q : ℚ) - 1))) :=
    (prod_filter_mul_prod_filter_not H (fun q => 5 ∣ q+1) (fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 1))).symm
  have hMnon : 0 ≤ ∏ q ∈ M, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    prod_nonneg fun q hq => factor_nonneg (hM32 q hq).le
  have hZnon : 0 ≤ ∏ q ∈ Z, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    prod_nonneg fun q hq => factor_nonneg (hH32 q (mem_filter.mp hq).1)
  rw [hHsplit] at hBand
  calc
    _ ≤ _ := hBand
    _ ≤ (6/5 : ℚ)*(((30/29)*((24/23)*(71/70)^4))*(128/125)) := by gcongr
    _ = _ := by ring

theorem least_residual_prime {a C : ℕ} {R : Finset ℕ} (h : (((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    Disjoint R ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ∧
    5 ∈ R ∧ C * 257 = 2 ^ a + 1 ∧
    C * 2 ^ 18 * (∏ q ∈ R, (q + 1)) = 2 ^ (a + 1) * 3 ^ 6 * (∏ q ∈ R, q) ∧
    (∑ q ∈ R, (q + 1).factorization 3) ≤ 6))) (ha : 262 ≤ a) :
    ∃ q ∈ R.erase 5, (∀ r ∈ R.erase 5, q ≤ r) ∧ q ∈ ({19, 23, 29, 31} : Finset ℕ) := by
  classical
  have hpkt := h
  obtain ⟨hv, hban, h5, _, _, _⟩ := hpkt
  have hlo := normalized_lower h ha
  have hsmall : ∃ q ∈ R.erase 5, q ≤ 31 := by
    by_contra! hn
    have h := amount_if_no_small h (fun q hq => by have := hn q hq; omega)
    exact (not_lt_of_ge (hlo.trans h)) all_terminals_above_31_too_small
  obtain ⟨q0, hq0, h31⟩ := hsmall
  let T := R.erase 5
  have hT : T.Nonempty := ⟨q0, hq0⟩
  let q := T.min' hT
  have hq := T.min'_mem hT
  have hmin (r : ℕ) (hr : r ∈ T) : q ≤ r := T.min'_le r hr
  have hq31 := (hmin q0 hq0).trans h31
  obtain ⟨ne5, hqR⟩ := mem_erase.mp hq
  obtain ⟨pr, ne2, ne3⟩ := hv q hqR
  have hq5 : 5 < q := by
    by_contra! hl
    have tab : ∀ i : Fin 6, i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 := by decide +kernel
    exact (tab ⟨q, by omega⟩ pr).elim ne2 (fun h => h.elim ne3 ne5)
  obtain ⟨_, hclosed, _, _, _, hsquare, _⟩ := E11EightMod48.ElevenEight.forest_rules h
  have hchild (r : ℕ) (hpr : r.Prime) (hr : 3 < r) (hd : r ∣ q+1) : r = 5 := by
    have hrR := hclosed q hqR r hpr (by omega) (by omega) hd
    have hmul := two_mul_le hpr (by omega) pr ne2 hd
    by_contra hn
    have le := hmin r (mem_erase.mpr ⟨hn, hrR⟩)
    omega
  have hno : q ∉ ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) := by
    intro hm
    have sub : ({7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ⊆ ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) :=
      by decide +kernel
    exact Finset.disjoint_left.mp hban hqR (sub hm)
  have h25 : ¬25 ∣ q + 1 := by
    intro hd
    have h5d := (by decide : 5 ∣ 25).trans hd
    exact hsquare q hqR 5 (by decide) (by decide) (by decide) h5d hd
  exact ⟨q, hq, hmin, second_prime_choices pr hq5 hq31 hno hchild h25⟩

end Erdos1052EightPrime

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1

open Finset Erdos1052EightPrime

open private saturated from
  OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n p a : ℕ, a = padicValNat 2 n →
    Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) →
    n.factorization 3 = 11 → a % 16 = 8 → 40000 < a → a % 48 = 8 →
    p.Prime → p % 3 = 1 → a = 8 * p →
    (∃ C : ℕ, ∃ R : Finset ℕ,
      (((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    Disjoint R ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ∧
    5 ∈ R ∧ C * 257 = 2 ^ a + 1 ∧
    C * 2 ^ 18 * (∏ q ∈ R, (q + 1)) = 2 ^ (a + 1) * 3 ^ 6 * (∏ q ∈ R, q) ∧
    (∑ q ∈ R, (q + 1).factorization 3) ≤ 6)) ∧ 19 ∈ R.erase 5 ∧
      ∀ r ∈ R.erase 5, 19 ≤ r) →
    a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n p a : ℕ, a = padicValNat 2 n →
    Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) →
    n.factorization 3 = 11 → a % 16 = 8 → 40000 < a → a % 48 = 8 →
    p.Prime → p % 3 = 1 → a = 8 * p →
    (∃ C : ℕ, ∃ R : Finset ℕ,
      (((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    Disjoint R ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ∧
    5 ∈ R ∧ C * 257 = 2 ^ a + 1 ∧
    C * 2 ^ 18 * (∏ q ∈ R, (q + 1)) = 2 ^ (a + 1) * 3 ^ 6 * (∏ q ∈ R, q) ∧
    (∑ q ∈ R, (q + 1).factorization 3) ≤ 6)) ∧ 23 ∈ R.erase 5 ∧
      ∀ r ∈ R.erase 5, 23 ≤ r) →
    a ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n p a : ℕ, a = padicValNat 2 n →
    Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) →
    n.factorization 3 = 11 → a % 16 = 8 → 40000 < a → a % 48 = 8 →
    p.Prime → p % 3 = 1 → a = 8 * p →
    (∃ C : ℕ, ∃ R : Finset ℕ,
      (((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    Disjoint R ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ∧
    5 ∈ R ∧ C * 257 = 2 ^ a + 1 ∧
    C * 2 ^ 18 * (∏ q ∈ R, (q + 1)) = 2 ^ (a + 1) * 3 ^ 6 * (∏ q ∈ R, q) ∧
    (∑ q ∈ R, (q + 1).factorization 3) ≤ 6)) ∧ 29 ∈ R.erase 5 ∧
      ∀ r ∈ R.erase 5, 29 ≤ r) →
    a ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n p a : ℕ, a = padicValNat 2 n →
    Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 3) →
    n.factorization 3 = 11 → a % 16 = 8 → 40000 < a → a % 48 = 8 →
    p.Prime → p % 3 = 1 → a = 8 * p →
    (∃ C : ℕ, ∃ R : Finset ℕ,
      (((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    Disjoint R ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ∧
    5 ∈ R ∧ C * 257 = 2 ^ a + 1 ∧
    C * 2 ^ 18 * (∏ q ∈ R, (q + 1)) = 2 ^ (a + 1) * 3 ^ 6 * (∏ q ∈ R, q) ∧
    (∑ q ∈ R, (q + 1).factorization 3) ≤ 6)) ∧ 31 ∈ R.erase 5 ∧
      ∀ r ∈ R.erase 5, 31 ≤ r) →
    a ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2.H1 := by
  rintro ⟨A19, b19⟩ ⟨A23, b23⟩ ⟨A29, b29⟩ ⟨A31, b31⟩
  refine ⟨max 40000 (max (max A19 A23) (max A29 A31)), ?_⟩
  intro n p a hv hunit hrepeat he h16 ha _ h48 _ hprime h3 h8
  by_cases hsmall : a ≤ 40000
  · omega
  have hlarge : 40000 < a := by omega
  have h16' : padicValNat 2 n % 16 = 8 := by simpa only [← hv] using h16
  obtain ⟨C, R, hpkt⟩ := saturated hunit hrepeat he h16'
  have hnrm : (((∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ≠ 3) ∧
    Disjoint R ({3, 7, 11, 17, 43, 67, 83, 257, 331, 661} : Finset ℕ) ∧
    5 ∈ R ∧ C * 257 = 2 ^ a + 1 ∧
    C * 2 ^ 18 * (∏ q ∈ R, (q + 1)) = 2 ^ (a + 1) * 3 ^ 6 * (∏ q ∈ R, q) ∧
    (∑ q ∈ R, (q + 1).factorization 3) ≤ 6)) := by rw [hv]; exact hpkt
  obtain ⟨q, hq, hmin, hcases⟩ := least_residual_prime hnrm ha
  simp only [mem_insert, mem_singleton] at hcases
  rcases hcases with rfl | rfl | rfl | rfl
  · exact (b19 n p a hv hunit hrepeat he h16 hlarge h48 hprime h3 h8
      ⟨C, R, hnrm, hq, hmin⟩).trans (by omega)
  · exact (b23 n p a hv hunit hrepeat he h16 hlarge h48 hprime h3 h8
      ⟨C, R, hnrm, hq, hmin⟩).trans (by omega)
  · exact (b29 n p a hv hunit hrepeat he h16 hlarge h48 hprime h3 h8
      ⟨C, R, hnrm, hq, hmin⟩).trans (by omega)
  · exact (b31 n p a hv hunit hrepeat he h16 hlarge h48 hprime h3 h8
      ⟨C, R, hnrm, hq, hmin⟩).trans (by omega)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1
