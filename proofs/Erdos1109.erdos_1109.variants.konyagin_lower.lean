import FormalConjectures.ErdosProblems.«1109»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Konyagin's lower bound for squarefree sums

Mathematical source is S. V. Konyagin, *Problems on the set of squarefree numbers*,
Theorem 3 and Sections 4, 6 and 7. DOI 10.1070/IM2004v068n03ABEH000486.

The proof uses a random choice of signs on opposite residues, quantitative
Chinese remainder counts, and truncated inclusion–exclusion. The greedy
extension checks the sum of a candidate with itself as well as every sum with
an already chosen element.
-/

open Finset Filter Asymptotics Real
open scoped Pointwise BigOperators

namespace SquarefreeSums

theorem card_le_f {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N)
    (hgood : ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) : A.card ≤ Erdos1109.f N :=
  le_csSup ⟨N, by rintro _ ⟨B, hB, -, rfl⟩; simpa using card_le_card hB⟩
    ⟨A, hA, fun n hn => by obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hn; exact hgood a ha b hb, rfl⟩

theorem count_congruence {Q d : ℕ} (S : Finset ℕ)
    (hS : ∀ a ∈ S, a ≤ Q) (hmod : ∀ a ∈ S, ∀ b ∈ S, a ≡ b [MOD d]) :
    S.card ≤ Q / d + 1 := by
  simpa using card_le_card_of_injOn (· / d) (t := range (Q / d + 1))
    (fun a ha => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hS a ha))))
    fun a ha b hb h => by
      simp only at h
      rw [← Nat.mod_add_div a d, ← Nat.mod_add_div b d, (hmod a ha b hb : a % d = b % d), h]

theorem inv_sq_le_sub (k : ℕ) (hk : 1 < k) :
    1 / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
  have h : (1 : ℝ) < k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  have hm : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  field_simp
  nlinarith

theorem sum_inv_sq_ge_three (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ Icc 3 N, (1 / (p : ℝ) ^ 2) ≤ 4 / 9 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [show Icc (3 : ℕ) 3 = {3} by simp]
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega : 3 ≤ n + 1)]
    have hk := inv_sq_le_sub (n + 1) (by omega)
    push_cast at hk ⊢
    rw [show ((n : ℝ) + 1) - 1 = n by ring] at hk
    linarith

noncomputable def primeTail (y X : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE X).filter (y < ·), 1 / (p : ℝ) ^ 2

theorem prime_tail_bound {C : ℝ} (hC : 0 ≤ C) {Y : ℕ} (hY : 2 ≤ Y)
    (hπ : ∀ n : ℕ, Y ≤ n → (Nat.primeCounting n : ℝ) ≤ C * n / log n)
    (X y : ℕ) (hy : Y ≤ y) :
    primeTail y X ≤ 4 * C / ((y : ℝ) * log y) := by
  obtain ⟨k, hk⟩ : ∃ k, X - y = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing y with
  | h k ih =>
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hl := log_pos (show (1 : ℝ) < y by exact_mod_cast (show 1 < y by omega))
  have h0 : 0 ≤ 2 * C / (y * log y) := by positivity
  have hsh : ∑ p ∈ (Nat.primesLE X).filter (fun p => y < p ∧ p ≤ 2 * y), 1 / (p : ℝ) ^ 2
      ≤ 2 * C / (y * log y) := by
    calc
      _ ≤ ∑ _p ∈ (Nat.primesLE X).filter (fun p => y < p ∧ p ≤ 2 * y), 1 / (y : ℝ) ^ 2 := by
        gcongr with p hp
        exact_mod_cast (mem_filter.mp hp).2.1.le
      _ ≤ C * (2 * y) / log (2 * y) * (1 / (y : ℝ) ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        refine le_trans ?_ (by exact_mod_cast hπ (2 * y) (by omega))
        rw [← Nat.primesLE_card_eq_primeCounting]
        exact Nat.cast_le.mpr (card_le_card fun p hp => Nat.mem_primesLE.mpr
          ⟨(mem_filter.mp hp).2.2, (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩)
      _ ≤ C * (2 * y) / log y * (1 / (y : ℝ) ^ 2) := by
        gcongr
        linarith
      _ = _ := by field_simp
  have hsplit : primeTail y X = ∑ p ∈ (Nat.primesLE X).filter (fun p => y < p ∧ p ≤ 2 * y),
      1 / (p : ℝ) ^ 2 + primeTail (2 * y) X := by
    unfold primeTail
    rw [← sum_filter_add_sum_filter_not _ (· ≤ 2 * y), filter_filter, filter_filter]
    congr 2
    exact filter_congr fun p _ => ⟨fun h => by omega, fun h => by omega⟩
  rw [hsplit, show 4 * C / (y * log y) = 2 * C / (y * log y) + 2 * C / (y * log y) by ring]
  gcongr
  by_cases hX : X ≤ 2 * y
  · rw [show primeTail (2 * y) X = 0 from sum_eq_zero fun p hp => by
      have := (mem_filter.mp hp).2; have := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1; omega]
    exact h0
  · refine (ih _ (by omega) (2 * y) (by omega) rfl).trans ?_
    rw [show 4 * C / (((2 * y : ℕ) : ℝ) * log ((2 * y : ℕ) : ℝ)) = 2 * C / (y * log (2 * y)) by
      push_cast; ring]
    gcongr
    linarith

theorem prime_square_le_of_odd_sum {N a b p : ℕ} (ha : a ∈ Icc 1 N) (hb : b ∈ Icc 1 N)
    (hao : Odd a) (hbo : Odd b) (hpo : Odd p) (hd : p * p ∣ a + b) :
    p * p ≤ N := by
  obtain ⟨k, hk⟩ := hd
  simp only [mem_Icc] at ha hb
  rcases Nat.even_or_odd k with ⟨_ | j, rfl⟩ | hk'
  · simp at hk; omega
  · nlinarith [Nat.zero_le (p * p * j)]
  · exact absurd (hk ▸ hao.add_odd hbo) (Nat.not_even_iff_odd.mpr ((hpo.mul hpo).mul hk'))

theorem good_pair_of_sieved {N y a b : ℕ} (hy : 2 ≤ y) (ha : a ∈ Icc 1 N)
    (hb : b ∈ Icc 1 N) (hao : Odd a) (hbo : Odd b)
    (hsmall : ∀ p ∈ Nat.primesLE y, ¬ p * p ∣ a + b)
    (hlarge : ∀ p ∈ (Nat.primesLE (Nat.sqrt N)).filter (y < ·), ¬ p * p ∣ a + b) :
    Squarefree (a + b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hd
  by_cases hpy : p ≤ y
  · exact hsmall _ (Nat.mem_primesLE.mpr ⟨hpy, hp⟩) hd
  · exact hlarge _ (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_sqrt.mpr
      (prime_square_le_of_odd_sum ha hb hao hbo (hp.odd_of_ne_two (by omega)) hd), hp⟩,
      by omega⟩) hd

/-- A pool with enough eligible extensions gives a set of the required size. -/
theorem greedy_bound {N K y : ℕ} (hy : 2 ≤ y) (S : Finset ℕ) (hS : S ⊆ Icc 1 N)
    (hOdd : ∀ a ∈ S, Odd a)
    (hsmall : ∀ a ∈ S, ∀ b ∈ S, ∀ p ∈ Nat.primesLE y, ¬ p * p ∣ a + b)
    (hroom : ∀ A : Finset ℕ, A ⊆ S → A.card < K →
      A.card < (S.filter fun a => ∀ b ∈ insert a A,
        ∀ p ∈ (Nat.primesLE (Nat.sqrt N)).filter (y < ·), ¬ p * p ∣ a + b).card) :
    K ≤ Erdos1109.f N := by
  classical
  obtain ⟨A, hA, hmax⟩ := exists_max_image (S.powerset.filter fun A =>
    ∀ a ∈ A, ∀ b ∈ A, Squarefree (a + b)) card ⟨∅, by simp⟩
  obtain ⟨hAS, hgood⟩ := mem_filter.mp hA
  rw [mem_powerset] at hAS
  refine le_trans ?_ (card_le_f (hAS.trans hS) hgood)
  by_contra! hAcard
  obtain ⟨a, ha, hnot⟩ := not_subset.mp fun h => (hroom A hAS hAcard).not_ge (card_le_card h)
  obtain ⟨has, halarge⟩ := mem_filter.mp ha
  have hpairs (b) (hb : b ∈ insert a A) : Squarefree (a + b) := by
    have hbs := insert_subset has hAS hb
    exact good_pair_of_sieved hy (hS has) (hS hbs) (hOdd _ has) (hOdd _ hbs)
      (hsmall _ has _ hbs) (halarge _ hb)
  have := hmax (insert a A) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset has hAS), by
    simp only [mem_insert, forall_eq_or_imp]
    exact ⟨⟨hpairs a (mem_insert_self _ _), fun c hc => hpairs c (mem_insert_of_mem hc)⟩,
      fun b hb => ⟨by simpa [add_comm] using hpairs b (mem_insert_of_mem hb), hgood b hb⟩⟩⟩)
  rw [card_insert_of_notMem hnot] at this
  omega

theorem exact_of_eventual_card {K : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hK : ∀ᶠ N : ℕ in atTop, c * (log (log N) * (log N) ^ 2) ≤ (K N : ℝ))
    (hbound : ∀ᶠ N in atTop, K N ≤ Erdos1109.f N) :
    type_of% @Erdos1109.erdos_1109.variants.konyagin_lower := by
  refine IsBigO.of_bound c⁻¹ ?_
  have hlog : Tendsto (fun N : ℕ => log (log N)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlog.eventually_ge_atTop 0, hK, hbound] with N hn hscale hf
  have hfc : (K N : ℝ) ≤ (Erdos1109.f N : ℝ) := by exact_mod_cast hf
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (mul_nonneg hn (sq_nonneg _)), abs_of_nonneg (by positivity)]
  simpa [div_eq_inv_mul] using (le_div_iff₀ hc).mpr (by
    simpa [mul_comm] using hscale.trans hfc)

theorem truncated_choose {α : Type*} (T : Finset α) (k : ℕ) :
    0 ≤ (-1) ^ k * (∑ D ∈ T.powerset.filter (fun D => D.card ≤ k), (-1 : ℤ) ^ D.card -
      if T.card = 0 then 1 else 0) := by
  have hmaps : ∀ D ∈ T.powerset.filter (fun D => D.card ≤ k), D.card ∈ range (k + 1) :=
    fun D hD => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2)
  have (j : ℕ) (hj : j ∈ range (k + 1)) : ∑ D ∈ (T.powerset.filter (fun D => D.card ≤ k)).filter
      (fun D => D.card = j), (-1 : ℤ) ^ D.card = (-1) ^ j * T.card.choose j := by
    rw [show (T.powerset.filter (fun D => D.card ≤ k)).filter (fun D => D.card = j) =
        T.powersetCard j by
      ext D; simp only [mem_filter, mem_powersetCard, mem_powerset]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by have := mem_range.mp hj; omega⟩, h.2⟩⟩,
      sum_congr rfl fun D hD => by rw [(mem_powersetCard.mp hD).2], sum_const, card_powersetCard,
      nsmul_eq_mul, mul_comm]
  rw [← sum_fiberwise_of_maps_to hmaps, sum_congr rfl this]
  cases T.card with
  | zero => simp [sum_range_succ', Nat.choose_zero_succ]
  | succ n =>
    rw [Int.alternating_sum_range_choose_eq_choose, if_neg (Nat.add_one_ne_zero n), sub_zero,
      ← mul_assoc, ← mul_pow]
    simp

noncomputable def avoided {α β : Type*} (P : Finset α) (S : Finset β)
    (B : α → β → Prop) : Finset β := by
  classical
  exact S.filter fun b => ∀ p ∈ P, ¬ B p b

noncomputable def truncSieve {α β : Type*} (k : ℕ) (P : Finset α) (S : Finset β)
    (B : α → β → Prop) : ℤ := by
  classical
  exact ∑ D ∈ P.powerset.filter (fun D => D.card ≤ k), (-1 : ℤ) ^ D.card *
    ((S.filter fun b => ∀ p ∈ D, B p b).card : ℤ)

noncomputable def hits {α β : Type*} (P : Finset α) (B : α → β → Prop) (b : β) :
    Finset α := by
  classical
  exact P.filter fun p => B p b

theorem truncSieve_eq {α β : Type*} (k : ℕ) (P : Finset α) (S : Finset β)
    (B : α → β → Prop) :
    truncSieve k P S B =
      ∑ b ∈ S, ∑ D ∈ (hits P B b).powerset.filter (fun D => D.card ≤ k),
        (-1 : ℤ) ^ D.card := by
  classical
  unfold truncSieve
  let R := P.powerset.filter (fun D => D.card ≤ k)
  have hterm (D : Finset α) :
      (-1 : ℤ) ^ D.card * ((S.filter fun b => ∀ p ∈ D, B p b).card : ℤ) =
      ∑ b ∈ S, if (∀ p ∈ D, B p b) then (-1 : ℤ) ^ D.card else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  change (∑ D ∈ R, (-1 : ℤ) ^ D.card * ((S.filter fun b => ∀ p ∈ D, B p b).card : ℤ)) = _
  simp_rw [hterm]
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [← sum_filter]
  congr 1
  ext D
  simp only [R, hits, mem_filter, mem_powerset, subset_iff]
  exact ⟨fun h => ⟨fun p hp => ⟨h.1.1 hp, h.2 p hp⟩, h.1.2⟩,
    fun h => ⟨⟨fun p hp => (h.1 hp).1, h.2⟩, fun p hp => (h.1 hp).2⟩⟩

theorem avoided_card_eq {α β : Type*} (P : Finset α) (S : Finset β) (B : α → β → Prop) :
    ((avoided P S B).card : ℤ) =
      ∑ b ∈ S, (if (hits P B b).card = 0 then (1 : ℤ) else 0) := by
  classical
  have heq (b : β) : (hits P B b).card = 0 ↔ ∀ p ∈ P, ¬ B p b := by
    rw [hits, card_eq_zero, filter_eq_empty_iff]
  simp_rw [heq]
  rw [← sum_filter, sum_const]
  simp [avoided]

theorem bonferroni_lower {α β : Type*} {k : ℕ} (hk : Odd k)
    (P : Finset α) (S : Finset β) (B : α → β → Prop) :
    truncSieve k P S B ≤ ((avoided P S B).card : ℤ) := by
  classical
  rw [truncSieve_eq, avoided_card_eq]
  exact sum_le_sum fun b _ => by
    have := truncated_choose (hits P B b) k
    rw [hk.neg_one_pow] at this
    linarith

theorem bonferroni_upper {α β : Type*} {k : ℕ} (hk : Even k)
    (P : Finset α) (S : Finset β) (B : α → β → Prop) :
    ((avoided P S B).card : ℤ) ≤ truncSieve k P S B := by
  classical
  rw [truncSieve_eq, avoided_card_eq]
  exact sum_le_sum fun b _ => by
    have := truncated_choose (hits P B b) k
    rw [hk.neg_one_pow] at this
    linarith

noncomputable def idealTrunc {α : Type*} (k : ℕ) (P : Finset α) (w : α → ℝ) : ℝ :=
  ∑ D ∈ P.powerset.filter (fun D => D.card ≤ k), (-1 : ℝ) ^ D.card * ∏ p ∈ D, w p

theorem alt_sum_le {α : Type*} (T : Finset (Finset α)) (f : Finset α → ℝ) {E : ℝ}
    (h : ∀ D ∈ T, |f D| ≤ E) : |∑ D ∈ T, (-1 : ℝ) ^ D.card * f D| ≤ E * T.card :=
  (abs_sum_le_sum_abs _ _).trans <| by simpa [abs_mul, mul_comm] using sum_le_sum h

theorem ideal_product_lower {α : Type*} (P : Finset α) (w : α → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1 / 2) :
    exp (-2 * ∑ p ∈ P, w p) ≤ ∏ p ∈ P, (1 - w p) := by
  rw [mul_sum, exp_sum]
  apply prod_le_prod (fun p _ => (exp_pos _).le)
  intro p hp
  obtain ⟨h₀, h₁⟩ := hw p hp
  rw [show -2 * w p = -(2 * w p) by ring, exp_neg, ← one_div]
  apply (div_le_iff₀ (exp_pos _)).mpr
  have h := add_one_le_exp (2 * w p)
  have hp : 1 ≤ (1 - w p) * (2 * w p + 1) := by
    nlinarith [mul_nonneg h₀ (show 0 ≤ 1 - 2 * w p by linarith)]
  exact hp.trans (mul_le_mul_of_nonneg_left h (by linarith))

theorem ideal_trunc_error {α : Type*} (P : Finset α) (k : ℕ) (w : α → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) :
    |∏ p ∈ P, (1 - w p) - idealTrunc k P w| ≤
      exp (2 * ∑ p ∈ P, w p) / (2 : ℝ) ^ (k + 1) := by
  classical
  let F (D : Finset α) := (-1 : ℝ) ^ D.card * ∏ p ∈ D, w p
  let T := P.powerset.filter (fun D => ¬ D.card ≤ k)
  have hp : (∏ p ∈ P, (1 - w p)) - idealTrunc k P w = ∑ D ∈ T, F D := by
    have h :=
      prod_sub (fun _ : α => (1 : ℝ)) w P
    simp only [prod_const_one, mul_one] at h
    rw [h, ← sum_filter_add_sum_filter_not P.powerset (fun D => D.card ≤ k) F]
    exact add_sub_cancel_left _ _
  have hprod (D : Finset α) (hD : D ∈ T) :
      |F D| ≤ (∏ p ∈ D, 2 * w p) / (2 : ℝ) ^ (k + 1) := by
    obtain ⟨hsub, hcard⟩ := mem_filter.mp hD
    replace hsub := mem_powerset.mp hsub
    have hn : 0 ≤ ∏ p ∈ D, w p := prod_nonneg fun p hp => hw p (hsub hp)
    simp only [F, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hn]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [prod_mul_distrib, prod_const, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hn
  rw [hp]
  calc
    |∑ D ∈ T, F D| ≤ ∑ D ∈ T, |F D| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ D ∈ T, (∏ p ∈ D, 2 * w p) / (2 : ℝ) ^ (k + 1) := sum_le_sum hprod
    _ ≤ ∑ D ∈ P.powerset, (∏ p ∈ D, 2 * w p) / (2 : ℝ) ^ (k + 1) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro D hD _
      exact div_nonneg (prod_nonneg fun p hp => by
        exact mul_nonneg (by norm_num) (hw p (mem_powerset.mp hD hp))) (by positivity)
    _ = (∏ p ∈ P, (1 + 2 * w p)) / (2 : ℝ) ^ (k + 1) := by
      rw [← sum_div, prod_one_add]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_sum, exp_sum]
      exact prod_le_prod (fun p hp => by linarith [(hw p hp)])
        (fun p _ => by simpa [add_comm] using add_one_le_exp (2 * w p))

theorem progression_count {N q r : ℕ} (hq : 0 < q) :
    |(((Icc 1 N).filter (fun a => a ≡ r [MOD q])).card : ℝ) - (N : ℝ) / q| ≤ 1 := by
  have h := congrArg (Int.cast (R := ℚ)) (Nat.Ioc_filter_modEq_card 0 N hq r)
  rw [show Ioc 0 N = Icc 1 N by ext; simp; omega] at h
  push_cast at h
  have e : ((N : ℚ) - r) / q - (0 - r) / q = N / q := by ring
  have := Int.floor_le (((N : ℚ) - r) / q)
  have := Int.lt_floor_add_one (((N : ℚ) - r) / q)
  have := Int.floor_le (((0 : ℚ) - r) / q)
  have := Int.lt_floor_add_one (((0 : ℚ) - r) / q)
  have : |((((Icc 1 N).filter (fun a => a ≡ r [MOD q])).card : ℚ)) - N / q| ≤ 1 := by
    rw [h, abs_le, sub_le_iff_le_add]
    exact ⟨by linarith [le_max_left (⌊((N : ℚ) - r) / q⌋ - ⌊((0 : ℚ) - r) / q⌋ : ℚ) 0],
      max_le (by linarith) (by positivity)⟩
  have := (Rat.cast_le (K := ℝ)).mpr this
  push_cast at this
  exact this

theorem modEq_finset_prod {α : Type*} {P : Finset α} {q : α → ℕ} {a b : ℕ}
    (hp : Set.Pairwise (P : Set α) (fun i j => (q i).Coprime (q j))) :
    a ≡ b [MOD ∏ i ∈ P, q i] ↔ ∀ i ∈ P, a ≡ b [MOD q i] := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert i P hi ih =>
    rw [coe_insert, Set.pairwise_insert] at hp
    rw [prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.prod_right fun j hj =>
      (hp.2 j hj (by rintro rfl; exact hi hj)).1), ih hp.1]
    simp

theorem crt_progression_count {α : Type*} (N : ℕ) {P : Finset α} {q : α → ℕ}
    (r : α → ℕ) (hq : ∀ i ∈ P, q i ≠ 0)
    (hp : Set.Pairwise (P : Set α) (fun i j => (q i).Coprime (q j))) :
    ∀ S : Finset ℕ, (∀ a, a ∈ S ↔ a ∈ Icc 1 N ∧ ∀ i ∈ P, a ≡ r i [MOD q i]) →
      |(S.card : ℝ) - (N : ℝ) / (∏ i ∈ P, q i : ℕ)| ≤ 1 := by
  classical
  intro S hS
  let z := Nat.chineseRemainderOfFinset r q P hq hp
  rw [show S = (Icc 1 N).filter fun a => a ≡ (z : ℕ) [MOD ∏ i ∈ P, q i] by
    ext a; rw [hS, mem_filter, modEq_finset_prod hp]
    exact and_congr_right fun _ => forall₂_congr fun i hi =>
      ⟨fun h => h.trans (z.prop i hi).symm, fun h => h.trans (z.prop i hi)⟩]
  exact progression_count (prod_pos fun i hi => Nat.pos_of_ne_zero (hq i hi))

noncomputable def assignments {α : Type*} (U K : Finset α) (f : α → Prop) :
    Finset (Finset α) := by
  classical
  exact U.powerset.filter fun A => ∀ a ∈ K, a ∈ A ↔ f a

theorem mem_assignments_iff {α : Type*} {U K W : Finset α} (f : α → Prop) :
    W ∈ assignments U K f ↔ W ⊆ U ∧ ∀ x ∈ K, x ∈ W ↔ f x := by
  classical
  simp [assignments, mem_powerset]

theorem card_assignments {α : Type*} {U K : Finset α} (hK : K ⊆ U) (f : α → Prop) :
    (assignments U K f).card = 2 ^ (U.card - K.card) := by
  classical
  rw [← card_sdiff_of_subset hK, ← card_powerset]
  refine card_bij' (fun A _ => A \ K) (fun W _ => W ∪ K.filter f) ?_ ?_ ?_ ?_ <;>
    simp only [mem_assignments_iff, mem_powerset, Finset.ext_iff, subset_iff,
      mem_union, mem_filter] <;> grind

theorem large_prime_discard {N : ℕ} (S A P : Finset ℕ) (hS : S ⊆ Icc 1 N) :
    S.card ≤ (S.filter fun a => ∀ b ∈ A, ∀ p ∈ P, ¬ p * p ∣ a + b).card +
      A.card * ∑ p ∈ P, (N / (p * p) + 1) := by
  rw [← card_filter_add_card_filter_not (s := S) (fun a => ∀ b ∈ A, ∀ p ∈ P, ¬ p * p ∣ a + b)]
  gcongr
  calc
    _ ≤ (A.biUnion fun b => P.biUnion fun p => S.filter fun a => p * p ∣ a + b).card :=
      card_le_card fun a ha => by
        obtain ⟨haS, h⟩ := mem_filter.mp ha
        push Not at h
        obtain ⟨b, hb, p, hp, hd⟩ := h
        simp only [mem_biUnion, mem_filter]
        exact ⟨b, hb, p, hp, haS, hd⟩
    _ ≤ ∑ b ∈ A, ∑ p ∈ P, (S.filter fun a => p * p ∣ a + b).card :=
      card_biUnion_le.trans (sum_le_sum fun b _ => card_biUnion_le)
    _ ≤ ∑ _b ∈ A, ∑ p ∈ P, (N / (p * p) + 1) := by
      gcongr with b _ p
      exact count_congruence _ (fun a ha => (mem_Icc.mp (hS (mem_filter.mp ha).1)).2)
        fun a ha c hc => Nat.ModEq.add_right_cancel' b
          ((Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp ha).2).trans
            (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hc).2).symm)
    _ = _ := by simp

noncomputable def logScale (N : ℕ) : ℝ := log (log N) * (log N) ^ 2

theorem scale_tendsto : Tendsto logScale atTop atTop := by
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (tendsto_log_atTop.comp hlog).atTop_mul_atTop₀ (hlog.atTop_mul_atTop₀ hlog) |>.congr'
    (Eventually.of_forall (fun N => by simp [logScale, pow_two]))

theorem card_joint_assignments {α : Type*} [DecidableEq α] {U K L : Finset α}
    (hK : K ⊆ U) (hL : L ⊆ U) (f g : α → Prop)
    (hagree : ∀ x ∈ K, x ∈ L → (f x ↔ g x)) :
    (assignments U K f ∩ assignments U L g).card = 2 ^ (U.card - (K ∪ L).card) := by
  classical
  rw [show assignments U K f ∩ assignments U L g =
      assignments U (K ∪ L) (fun x => if x ∈ K then f x else g x) by
    ext A; simp only [mem_inter, mem_assignments_iff, mem_union]; grind]
  exact card_assignments (union_subset hK hL) _

def signKey (p a : ℕ) : ℕ × ℕ :=
  (p, min (a % (p * p)) (p * p - a % (p * p)))

def signLeft (p a : ℕ) : Prop := 2 * (a % (p * p)) < p * p

theorem key_eq_iff {p a b : ℕ} (hp : p.Prime) :
    signKey p a = signKey p b ↔
      a % (p * p) = b % (p * p) ∨ a % (p * p) + b % (p * p) = p * p := by
  let q := p * p
  let r := a % q
  let s := b % q
  have hr : r < q := Nat.mod_lt _ (Nat.mul_pos hp.pos hp.pos)
  have hs : s < q := Nat.mod_lt _ (Nat.mul_pos hp.pos hp.pos)
  have heq : signKey p a = signKey p b ↔ min r (q - r) = min s (q - s) := by simp [signKey, q, r, s]
  rw [heq]
  change min r (q - r) = min s (q - s) ↔ r = s ∨ r + s = q
  by_cases hrl : r ≤ q - r <;> by_cases hsl : s ≤ q - s <;>
    simp only [min_def, hrl, hsl, if_true, if_false] <;> omega

theorem full_inclusion_exclusion {α β : Type*} (P : Finset α) (S : Finset β)
    (B : α → β → Prop) :
    ((avoided P S B).card : ℤ) = truncSieve P.card P S B := by
  classical
  rw [truncSieve_eq, avoided_card_eq]
  apply sum_congr rfl
  intro b hb
  have hfilter : (hits P B b).powerset.filter (fun D => D.card ≤ P.card) =
      (hits P B b).powerset := by
    apply filter_true_of_mem
    intro D hD
    exact card_le_card ((mem_powerset.mp hD).trans (filter_subset _ _))
  rw [hfilter, sum_powerset_neg_one_pow_card]
  simp only [card_eq_zero]

theorem sieve_count_diff {α β : Type*} (P : Finset α) (S T : Finset β)
    (B : α → β → Prop) {E : ℝ}
    (hterm : ∀ D ∈ P.powerset, ∀ K L : Finset β,
      (∀ b, b ∈ K ↔ b ∈ S ∧ ∀ p ∈ D, B p b) →
      (∀ b, b ∈ L ↔ b ∈ T ∧ ∀ p ∈ D, B p b) →
      |(K.card : ℝ) - L.card| ≤ E) :
    |((avoided P S B).card : ℝ) - (avoided P T B).card| ≤ E * (2 : ℝ) ^ P.card := by
  classical
  have hf : P.powerset.filter (fun D => D.card ≤ P.card) = P.powerset :=
    filter_true_of_mem fun D hD => card_le_card (mem_powerset.mp hD)
  have key (X : Finset β) : ((avoided P X B).card : ℝ) = ∑ D ∈ P.powerset,
      (-1 : ℝ) ^ D.card * (X.filter fun b => ∀ p ∈ D, B p b).card := by
    rw [show ((avoided P X B).card : ℝ) = ((avoided P X B).card : ℤ) by norm_cast,
      full_inclusion_exclusion]
    simp [truncSieve, hf]
  rw [key, key, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact (alt_sum_le _ _ fun D hD => hterm D hD _ _ (fun b => mem_filter)
    (fun b => mem_filter)).trans_eq (by simp)

theorem exists_uniform_errors {α β : Type*} (Ω : Finset α) (J : Finset β) (hΩ : Ω.Nonempty)
    (err : α → β → ℝ) {D E : ℝ} (hE : 0 ≤ E)
    (hmoment : ∀ j ∈ J, ∑ ω ∈ Ω, (err ω j) ^ 2 ≤ (Ω.card : ℝ) * D)
    (hlimit : (J.card : ℝ) * D ≤ E ^ 2) :
    ∃ ω ∈ Ω, ∀ j ∈ J, |err ω j| ≤ E := by
  by_contra! h
  have := sum_lt_sum_of_nonempty hΩ fun ω hω => (show E ^ 2 < ∑ j ∈ J, err ω j ^ 2 by
    obtain ⟨j, hj, he⟩ := h ω hω
    exact (sq_abs (err ω j) ▸ pow_lt_pow_left₀ he hE two_ne_zero).trans_le
      (single_le_sum (fun j _ => sq_nonneg (err ω j)) hj))
  rw [sum_const, nsmul_eq_mul, sum_comm] at this
  have h2 := sum_le_sum hmoment
  rw [sum_const, nsmul_eq_mul] at h2
  nlinarith [mul_le_mul_of_nonneg_left hlimit (Nat.cast_nonneg (α := ℝ) Ω.card)]

theorem sieved_progressions_close {α : Type*} [DecidableEq α]
    (N : ℕ) (P Q : Finset α) (hPQ : Disjoint P Q) (q r s : α → ℕ)
    (hq : ∀ i ∈ P ∪ Q, q i ≠ 0)
    (hp : Set.Pairwise ((P ∪ Q : Finset α) : Set α) (fun i j => (q i).Coprime (q j)))
    (S T : Finset ℕ)
    (hS : ∀ a, a ∈ S ↔ a ∈ Icc 1 N ∧ ∀ i ∈ Q, a ≡ r i [MOD q i])
    (hT : ∀ a, a ∈ T ↔ a ∈ Icc 1 N ∧ ∀ i ∈ Q, a ≡ s i [MOD q i]) :
    |((avoided P S (fun i a => a ≡ 0 [MOD q i])).card : ℝ) -
      (avoided P T (fun i a => a ≡ 0 [MOD q i])).card| ≤ 2 * (2 : ℝ) ^ P.card := by
  apply sieve_count_diff
  intro D hD K L hK hL
  have hDP : D ⊆ P := mem_powerset.mp hD
  have hdis : Disjoint D Q := disjoint_of_subset_left hDP hPQ
  have hsub : D ∪ Q ⊆ P ∪ Q := union_subset_union hDP (fun _ h => h)
  have hdq : ∀ i ∈ D ∪ Q, q i ≠ 0 := fun i hi => hq i (hsub hi)
  have hpair : Set.Pairwise ((D ∪ Q : Finset α) : Set α)
      (fun i j => (q i).Coprime (q j)) := fun i hi j hj hne => hp (hsub hi) (hsub hj) hne
  let lift (t : α → ℕ) (i : α) := if i ∈ Q then t i else 0
  have hf (a : ℕ) (t : α → ℕ) :
      (∀ i ∈ Q, a ≡ t i [MOD q i]) ∧ (∀ i ∈ D, a ≡ 0 [MOD q i]) ↔
        ∀ i ∈ D ∪ Q, a ≡ lift t i [MOD q i] := by
    rw [forall_mem_union, and_comm]
    exact and_congr (forall₂_congr fun i hi => by simp [lift, disjoint_left.mp hdis hi])
      (forall₂_congr fun i hi => by simp [lift, hi])
  have hk := crt_progression_count N (lift r) hdq hpair K (fun a => by
    rw [hK, hS, and_assoc, hf])
  have hl := crt_progression_count N (lift s) hdq hpair L (fun a => by
    rw [hL, hT, and_assoc, hf])
  obtain ⟨hkl, hku⟩ := abs_le.mp hk
  obtain ⟨hll, hlu⟩ := abs_le.mp hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

noncomputable def profileCount {α β : Type*} (T : Finset β) (D V : Finset α)
    (pos neg : α → β → Prop) : ℕ := by
  classical
  exact (T.filter fun b => (∀ p ∈ D, p ∉ V → pos p b) ∧ (∀ p ∈ V, neg p b)).card

open Classical in
theorem profile_expansion {α β : Type*} (P : Finset α) (T : Finset β) (pos neg : α → β → Prop) :
    (∑ b ∈ T, ∏ p ∈ P, (1 + (if pos p b then (1 : ℝ) else 0) -
      (if neg p b then 1 else 0))) =
      ∑ D ∈ P.powerset, ∑ V ∈ D.powerset, (-1 : ℝ) ^ V.card * (profileCount T D V pos neg : ℝ) := by
  let u (p : α) (b : β) : ℝ := if pos p b then 1 else 0
  let v (p : α) (b : β) : ℝ := if neg p b then 1 else 0
  change (∑ b ∈ T, ∏ p ∈ P, (1 + u p b - v p b)) = _
  simp_rw [add_sub_assoc, prod_one_add, prod_sub, sum_comm (s := T) (t := P.powerset)]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun V _ => ?_
  simp only [u, v, prod_boole]
  rw [profileCount, card_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  split_ifs <;> simp_all

noncomputable def profileWeight {α β : Type*} (P : Finset α) (pos neg : α → β → Prop)
    (b : β) : ℝ := by
  classical
  exact ∏ p ∈ P, (1 + (if pos p b then (1 : ℝ) else 0) - (if neg p b then 1 else 0))

open Classical in
/-- The alternating terms cancel after grouping equal and opposite residue profiles. -/
theorem profile_cancel {α β : Type*} (P : Finset α) (T : Finset β) (pos neg : α → β → Prop)
    {E : ℝ} (hE : 0 ≤ E)
    (hclose : ∀ D ∈ P.powerset, D.Nonempty → ∀ V ∈ D.powerset,
      |(profileCount T D V pos neg : ℝ) - profileCount T D ∅ pos neg| ≤ E) :
    |(∑ b ∈ T, profileWeight P pos neg b) - (T.card : ℝ)| ≤ E * (3 : ℝ) ^ P.card := by
  unfold profileWeight
  rw [profile_expansion, ← sum_erase_add _ _ (empty_mem_powerset P)]
  have h0 : ∑ V ∈ (∅ : Finset α).powerset, (-1 : ℝ) ^ V.card *
      (profileCount T ∅ V pos neg : ℝ) = T.card := by simp [profileCount]
  rw [h0, add_sub_cancel_right]
  calc
    _ ≤ ∑ D ∈ P.powerset.erase ∅, E * (2 : ℝ) ^ D.card :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hD => ?_)
    _ ≤ ∑ D ∈ P.powerset, E * (2 : ℝ) ^ D.card :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => mul_nonneg hE (by positivity)
    _ = _ := by
      rw [← mul_sum]
      simp only [← prod_const (b := (2 : ℝ)), ← prod_one_add]
      norm_num
  obtain ⟨hne, hD⟩ := mem_erase.mp hD
  have hn := nonempty_iff_ne_empty.mpr hne
  have : ∑ V ∈ D.powerset, (-1 : ℝ) ^ V.card * (profileCount T D V pos neg : ℝ) =
      ∑ V ∈ D.powerset, (-1 : ℝ) ^ V.card *
        ((profileCount T D V pos neg : ℝ) - profileCount T D ∅ pos neg) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    rw [(by exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty hn :
      ∑ V ∈ D.powerset, (-1 : ℝ) ^ V.card = 0)]
    simp
  rw [this]
  exact (alt_sum_le _ _ (hclose D hD hn)).trans_eq (by simp)

def opposite (p a b : ℕ) : Prop := a % (p * p) + b % (p * p) = p * p

theorem sign_agree_iff_eq {p a b : ℕ} (hp : p.Prime)
    (ha : ¬ p * p ∣ a + a) (hb : ¬ p * p ∣ b + b)
    (hkey : signKey p a = signKey p b) :
    (signLeft p a ↔ signLeft p b) ↔ a ≡ b [MOD p * p] := by
  have noMid (n : ℕ) (h : ¬ p * p ∣ n + n) : 2 * (n % (p * p)) ≠ p * p := fun hmid =>
    h (by rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← two_mul, hmid, Nat.mod_self])
  have := noMid a ha
  have := noMid b hb
  unfold signLeft Nat.ModEq
  rcases (key_eq_iff hp).mp hkey with heq | hsum
  · simp [heq]
  · exact ⟨fun h => by
      by_cases hl : 2 * (a % (p * p)) < p * p <;> [have := h.mp hl; have := mt h.mpr hl] <;> omega,
      fun h => by simp [h]⟩

def keys (P : Finset ℕ) (a : ℕ) : Finset (ℕ × ℕ) := P.image fun p => signKey p a

theorem key_card (P : Finset ℕ) (a : ℕ) : (keys P a).card = P.card :=
  card_image_of_injOn fun _ _ _ _ h => congrArg Prod.fst h

theorem sign_single_count (P : Finset ℕ) (a : ℕ) (U : Finset (ℕ × ℕ))
    (hU : keys P a ⊆ U) :
    ((assignments U (keys P a) (fun i => signLeft i.1 a)).card : ℝ) *
      (2 : ℝ) ^ P.card = (U.powerset.card : ℝ) := by
  rw [card_assignments hU, key_card, card_powerset]
  push_cast
  rw [← pow_add, Nat.sub_add_cancel (key_card P a ▸ card_le_card hU)]

open Classical in
theorem sign_joint_count (P : Finset ℕ) (a b : ℕ) (U : Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, p.Prime)
    (ha : ∀ p ∈ P, ¬ p * p ∣ a + a) (hb : ∀ p ∈ P, ¬ p * p ∣ b + b)
    (hUa : keys P a ⊆ U) (hUb : keys P b ⊆ U) :
    (((assignments U (keys P a) (fun i => signLeft i.1 a)) ∩
        (assignments U (keys P b) (fun i => signLeft i.1 b))).card : ℝ) *
        (2 : ℝ) ^ (2 * P.card) =
      (U.powerset.card : ℝ) * ∏ p ∈ P, (1 +
        (if a ≡ b [MOD p * p] then (1 : ℝ) else 0) -
        (if opposite p a b then 1 else 0)) := by
  let A := assignments U (keys P a) (fun i => signLeft i.1 a)
  let B := assignments U (keys P b) (fun i => signLeft i.1 b)
  let W (p : ℕ) := 1 + (if a ≡ b [MOD p * p] then (1 : ℝ) else 0) -
    (if opposite p a b then 1 else 0)
  have hexc (p : ℕ) (hp : p ∈ P) (hop : opposite p a b) : ¬ a ≡ b [MOD p * p] := by
    intro h
    apply ha p hp
    change a % (p * p) = b % (p * p) at h
    change a % (p * p) + b % (p * p) = p * p at hop
    have hm : a % (p * p) + a % (p * p) = p * p := by omega
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm, Nat.mod_self]
  by_cases hbad : ∃ p ∈ P, opposite p a b
  · obtain ⟨p, hp, hop⟩ := hbad
    have hkey := (key_eq_iff (hP p hp)).mpr (Or.inr hop)
    have hmA : signKey p a ∈ keys P a := mem_image_of_mem _ hp
    have hmB : signKey p a ∈ keys P b := by rw [hkey]; exact mem_image_of_mem _ hp
    have hempty : A ∩ B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      obtain ⟨hA, hB⟩ := mem_inter.mp hω
      have h₁ := ((mem_assignments_iff _).mp hA).2 _ hmA
      have h₂ := ((mem_assignments_iff _).mp hB).2 _ hmB
      exact hexc p hp hop ((sign_agree_iff_eq (hP p hp) (ha p hp) (hb p hp) hkey).mp
        (h₁.symm.trans h₂))
    have hz : ∏ p ∈ P, W p = 0 := prod_eq_zero hp (by simp [W, hop, hexc p hp hop])
    change ((A ∩ B).card : ℝ) * _ = _ * (∏ p ∈ P, W p)
    simp [hempty, hz]
  · have hop (p : ℕ) (hp : p ∈ P) : ¬ opposite p a b := fun h => hbad ⟨p, hp, h⟩
    have heq {p : ℕ} (hp : p ∈ P) (h : signKey p a = signKey p b) :
        a ≡ b [MOD p * p] := ((key_eq_iff (hP p hp)).mp h).resolve_right (hop p hp)
    let C := P.filter (fun p => a ≡ b [MOD p * p])
    have hinter : keys P a ∩ keys P b = keys C a := by
      ext i
      constructor
      · intro hi
        obtain ⟨hi₁, hi₂⟩ := mem_inter.mp hi
        obtain ⟨p, hp, hpi⟩ := mem_image.mp hi₁
        obtain ⟨q, hq, hqi⟩ := mem_image.mp hi₂
        have hpq : p = q := congrArg Prod.fst (hpi.trans hqi.symm)
        subst q
        exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, heq hp (hpi.trans hqi.symm)⟩, hpi⟩
      · intro hi
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
        obtain ⟨hp', hpmod⟩ := mem_filter.mp hp
        have hkey := (key_eq_iff (hP p hp')).mpr (Or.inl hpmod)
        refine mem_inter.mpr ⟨mem_image_of_mem _ hp', ?_⟩
        rw [hkey]
        exact mem_image_of_mem _ hp'
    have hagree : ∀ i ∈ keys P a, i ∈ keys P b → (signLeft i.1 a ↔ signLeft i.1 b) := by
      intro i hi hj
      have hij : i ∈ keys C a := hinter ▸ mem_inter.mpr ⟨hi, hj⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hij
      obtain ⟨hp', hc⟩ := mem_filter.mp hp
      change a % (p * p) = b % (p * p) at hc
      simp [signKey, signLeft, hc]
    have hcard : (keys P a ∪ keys P b).card + C.card = 2 * P.card := by
      have hc := card_union_add_card_inter (keys P a) (keys P b)
      rw [hinter, key_card, key_card, key_card] at hc
      omega
    have hu : (keys P a ∪ keys P b).card ≤ U.card := card_le_card (union_subset hUa hUb)
    have hprod : ∏ p ∈ P, W p = (2 : ℝ) ^ C.card := by
      have he (p : ℕ) (hp : p ∈ P) : W p = if a ≡ b [MOD p * p] then 2 else 1 := by
        by_cases hm : a ≡ b [MOD p * p] <;> norm_num [W, hm, hop p hp]
      rw [prod_congr rfl he, ← prod_filter, prod_const]
    change ((A ∩ B).card : ℝ) * _ = _ * (∏ p ∈ P, W p)
    rw [hprod, card_joint_assignments hUa hUb _ _ hagree, card_powerset]
    push_cast
    rw [← pow_add, ← pow_add]
    congr 1
    omega

noncomputable def frequency {α β : Type*} (T : Finset β) (F : β → Finset α)
    (ω : α) : ℝ := by
  classical
  exact ((T.filter fun b => ω ∈ F b).card : ℝ)

open Classical in
theorem frequency_indicator {α β : Type*} (T : Finset β) (F : β → Finset α) (ω : α) :
    frequency T F ω = ∑ b ∈ T, if ω ∈ F b then (1 : ℝ) else 0 := by
  rw [sum_boole]
  rfl

theorem frequency_mean_sum {α β : Type*} (U : Finset α) (T : Finset β) (F : β → Finset α)
    (hF : ∀ b ∈ T, F b ⊆ U) :
    ∑ ω ∈ U, frequency T F ω = ∑ b ∈ T, ((F b).card : ℝ) := by
  classical
  simp_rw [frequency_indicator]
  rw [sum_comm]
  exact sum_congr rfl fun b hb => by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (hF b hb)]

theorem frequency_square_sum {α β : Type*} [DecidableEq α] (U : Finset α) (T : Finset β)
    (F : β → Finset α) (hF : ∀ b ∈ T, F b ⊆ U) :
    ∑ ω ∈ U, (frequency T F ω) ^ 2 = ∑ b ∈ T, ∑ c ∈ T, ((F b ∩ F c).card : ℝ) := by
  classical
  simp_rw [pow_two, frequency_indicator, sum_mul, mul_sum, ite_zero_mul_ite_zero, mul_one,
    ← mem_inter]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr (inter_subset_left.trans (hF b hb))]

theorem centered_frequency_variance {α β : Type*} [DecidableEq α] (U : Finset α) (T : Finset β)
    (F : β → Finset α) (hF : ∀ b ∈ T, F b ⊆ U) (ρ : ℝ)
    (hsingle : ∀ b ∈ T, ((F b).card : ℝ) = (U.card : ℝ) * ρ) (V : β → β → ℝ) {E : ℝ}
    (hpair : ∀ b ∈ T, ∀ c ∈ T, ((F b ∩ F c).card : ℝ) = (U.card : ℝ) * ρ ^ 2 * V b c)
    (hrow : ∀ b ∈ T, ∑ c ∈ T, V b c ≤ (T.card : ℝ) + E) :
    ∑ ω ∈ U, (frequency T F ω - (T.card : ℝ) * ρ) ^ 2 ≤
      (U.card : ℝ) * ρ ^ 2 * (T.card : ℝ) * E := by
  have h2 : ∑ ω ∈ U, (frequency T F ω) ^ 2 ≤
      ∑ _b ∈ T, (U.card : ℝ) * ρ ^ 2 * ((T.card : ℝ) + E) := by
    rw [frequency_square_sum U T F hF]
    exact sum_le_sum fun b hb => by
      rw [sum_congr rfl (hpair b hb), ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow b hb) (by positivity)
  simp_rw [sub_sq]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, frequency_mean_sum U T F hF,
    sum_congr rfl hsingle, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at *
  linarith

noncomputable def signChoices (U : Finset (ℕ × ℕ)) (P : Finset ℕ) (a : ℕ) :
    Finset (Finset (ℕ × ℕ)) :=
  assignments U (keys P a) (fun i => signLeft i.1 a)

theorem sign_fiber_variance (P T : Finset ℕ) (U : Finset (ℕ × ℕ))
    (hprime : ∀ p ∈ P, p.Prime)
    (hdiag : ∀ a ∈ T, ∀ p ∈ P, ¬ p * p ∣ a + a)
    (hU : ∀ a ∈ T, keys P a ⊆ U)
    {E : ℝ} (hE : 0 ≤ E)
    (hclose : ∀ a ∈ T, ∀ D ∈ P.powerset, D.Nonempty → ∀ V ∈ D.powerset,
      |(profileCount T D V (fun p b => a ≡ b [MOD p * p]) (fun p b => opposite p a b) : ℝ) -
        profileCount T D ∅ (fun p b => a ≡ b [MOD p * p]) (fun p b => opposite p a b)| ≤ E) :
    let ρ := ((2 : ℝ) ^ P.card)⁻¹
    ∑ ω ∈ U.powerset, (frequency T (signChoices U P) ω - (T.card : ℝ) * ρ) ^ 2 ≤
      (U.powerset.card : ℝ) * ρ ^ 2 * (T.card : ℝ) * (E * 3 ^ P.card) := by
  classical
  intro ρ
  refine centered_frequency_variance U.powerset T (signChoices U P)
    (fun a _ ω hω => mem_powerset.mpr ((mem_assignments_iff _).mp hω).1) ρ (fun a ha => ?_)
    (fun a b => profileWeight P (fun p n => a ≡ n [MOD p * p]) (fun p n => opposite p a n) b)
    (fun a ha b hb => ?_) (fun a ha => ?_)
  · rw [← div_eq_mul_inv, eq_div_iff (by positivity)]
    exact sign_single_count P a U (hU a ha)
  · have h := sign_joint_count P a b U hprime (hdiag a ha) (hdiag b hb) (hU a ha) (hU b hb)
    rw [mul_comm 2, pow_mul] at h
    rw [inv_pow, mul_right_comm, ← div_eq_mul_inv, eq_div_iff (by positivity)]
    refine h.trans ?_
    unfold profileWeight
    congr!
  · linarith [(abs_le.mp (profile_cancel P T _ _ hE (hclose a ha))).2]

theorem presieve_profile_close {α : Type*} [DecidableEq α]
    (N a : ℕ) (P B D V : Finset α) (q r : α → ℕ)
    (hPB : Disjoint P B) (hD : D ⊆ P) (hV : V ⊆ D)
    (hq : ∀ i ∈ P ∪ B, q i ≠ 0)
    (hp : Set.Pairwise ((P ∪ B : Finset α) : Set α) (fun i j => (q i).Coprime (q j)))
    (ha : ∀ i ∈ P, 0 < a % q i)
    (S : Finset ℕ) (hS : ∀ b, b ∈ S ↔ b ∈ Icc 1 N ∧
      (∀ i ∈ B, b ≡ r i [MOD q i]) ∧ (∀ i ∈ P, ¬ b ≡ 0 [MOD q i])) :
    |(profileCount S D V (fun i b => a ≡ b [MOD q i])
        (fun i b => a % q i + b % q i = q i) : ℝ) -
      profileCount S D ∅ (fun i b => a ≡ b [MOD q i])
        (fun i b => a % q i + b % q i = q i)| ≤ 2 * (2 : ℝ) ^ P.card := by
  classical
  let f (V' : Finset α) (i : α) := if i ∈ D then
    if i ∈ V' then q i - a % q i else a else r i
  let T (V' : Finset α) := (Icc 1 N).filter fun x => ∀ i ∈ B ∪ D, x ≡ f V' i [MOD q i]
  have hsub : (P \ D) ∪ (B ∪ D) ⊆ P ∪ B :=
    union_subset (sdiff_subset.trans subset_union_left)
      (union_subset subset_union_right (hD.trans subset_union_left))
  have hnD (i : α) (hi : i ∈ B) : i ∉ D := fun h => disjoint_left.mp hPB (hD h) hi
  have key (V' : Finset α) (b : ℕ) (i : α) (hi : i ∈ D) : b ≡ f V' i [MOD q i] ↔
      (i ∉ V' → a ≡ b [MOD q i]) ∧ (i ∈ V' → a % q i + b % q i = q i) ∧ ¬ b ≡ 0 [MOD q i] := by
    have h0 := Nat.pos_of_ne_zero (hq i (mem_union_left _ (hD hi)))
    have h1 := Nat.mod_lt a h0
    have h2 := Nat.mod_lt b h0
    have h3 := ha i (hD hi)
    by_cases hV : i ∈ V' <;>
      simp [f, hi, hV, Nat.ModEq, Nat.mod_eq_of_lt (show q i - a % q i < q i by omega)] <;> omega
  have hA (V' : Finset α) (hV' : V' ⊆ D) :
      profileCount S D V' (fun i b => a ≡ b [MOD q i])
        (fun i b => a % q i + b % q i = q i) =
        (avoided (P \ D) (T V') (fun i b => b ≡ 0 [MOD q i])).card := by
    unfold profileCount
    congr 1
    ext b
    simp only [avoided, T, mem_filter, hS]
    constructor
    · rintro ⟨⟨hb, hB, hP⟩, h1, h2⟩
      refine ⟨⟨hb, fun i hi => ?_⟩, fun i hi => hP i (mem_sdiff.mp hi).1⟩
      rcases mem_union.mp hi with hi | hi
      · simpa [f, hnD i hi] using hB i hi
      · exact (key V' b i hi).2 ⟨h1 i hi, h2 i, hP i (hD hi)⟩
    · rintro ⟨⟨hb, hK⟩, hC⟩
      have k (i) (hi : i ∈ D) := (key V' b i hi).1 (hK i (mem_union_right _ hi))
      refine ⟨⟨hb, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => (k i hi).1,
        fun i hi => (k i (hV' hi)).2.1 hi⟩
      · simpa [f, hnD i hi] using hK i (mem_union_left _ hi)
      · by_cases h : i ∈ D
        · exact (k i h).2.2
        · exact hC i (mem_sdiff.mpr ⟨hi, h⟩)
  rw [hA V hV, hA ∅ (empty_subset _)]
  exact (sieved_progressions_close N (P \ D) (B ∪ D)
    (disjoint_union_right.mpr ⟨hPB.mono_left sdiff_subset, sdiff_disjoint⟩) q (f V) (f ∅)
    (fun i hi => hq i (hsub hi)) (fun i hi j hj hij => hp (hsub hi) (hsub hj) hij)
    (T V) (T ∅) (fun b => mem_filter) (fun b => mem_filter)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset))
      (by norm_num))

def presieveBucket (N d r : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun a => (a ≡ 1 [MOD 4]) ∧ (a ≡ r [MOD d * d]) ∧
    ∀ p ∈ P, ¬ p * p ∣ a

theorem bucket_diagonal {N d r a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (ha : a ∈ presieveBucket N d r P) : ∀ p ∈ P, ¬ p * p ∣ a + a := by
  intro p hp hd
  have hpo : Odd p := (hP p hp).1.odd_of_ne_two (hP p hp).2
  exact (mem_filter.mp ha).2.2.2 p hp
    ((hpo.mul hpo).coprime_two_right.dvd_of_dvd_mul_left (by simpa [two_mul] using hd))

theorem bucket_CRT_data (N d r : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hd : Odd d) (hdP : ∀ p ∈ P, d.Coprime p) :
    ∃ (B : Finset ℕ) (q t : ℕ → ℕ), (∀ p ∈ P, q p = p * p) ∧ ∏ i ∈ B, q i = 4 * (d * d) ∧
      Disjoint P B ∧ (∀ p ∈ P ∪ B, q p ≠ 0) ∧
      Set.Pairwise ((P ∪ B : Finset ℕ) : Set ℕ) (fun i j => (q i).Coprime (q j)) ∧
      (∀ b, b ∈ presieveBucket N d r P ↔ b ∈ Icc 1 N ∧
        (∀ i ∈ B, b ≡ t i [MOD q i]) ∧ (∀ i ∈ P, ¬ b ≡ 0 [MOD q i])) := by
  let m (p : ℕ) := if p = 0 then 2 else if p = 1 then d else p
  have hm (p) (hp : p ∈ P) : m p = p := by
    have := (hP p hp).1.two_le
    simp only [m]
    split_ifs <;> omega
  have hq (p) (hp : p ∈ P) : m p * m p = p * p := by rw [hm p hp]
  have key : ∀ i ∈ P, ∀ j ∈ P ∪ {0, 1}, i ≠ j → (m i).Coprime (m j) := by
    intro i hi j hj hij
    rw [hm i hi]
    rcases mem_union.mp hj with hj | hj
    · rw [hm j hj]
      exact (Nat.coprime_primes (hP i hi).1 (hP j hj).1).mpr hij
    · simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ((hP i hi).1.odd_of_ne_two (hP i hi).2).coprime_two_right
      · exact (hdP i hi).symm
  refine ⟨{0, 1}, fun p => m p * m p, fun p => if p = 0 then 1 else r, hq, by simp [m], ?_,
    fun p _ => by simp only [m]; split_ifs <;> simp [*, hd.pos.ne'], ?_, fun b => ?_⟩
  · exact disjoint_left.mpr fun p hp hB => by
      have := (hP p hp).1.two_le
      simp at hB
      omega
  · intro i hi j hj hij
    suffices hc : (m i).Coprime (m j) by
      have h := hc.mul_right hc
      exact h.mul h
    by_cases hiP : i ∈ P
    · exact key i hiP j hj hij
    by_cases hjP : j ∈ P
    · exact (key j hjP i hi hij.symm).symm
    simp [hiP, hjP] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp_all [m, hd.coprime_two_left, hd.coprime_two_right]
  · simp only [presieveBucket, mem_filter, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, Nat.modEq_zero_iff_dvd]
    simp only [m, ↓reduceIte, one_ne_zero]
    exact and_congr_right fun _ => and_assoc.symm.trans
      (and_congr_right fun _ => forall₂_congr fun p hp => by rw [hq p hp])

theorem bucket_profile_bound (N d r : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hd : Odd d) (hdP : ∀ p ∈ P, d.Coprime p)
    {a : ℕ} (ha : a ∈ presieveBucket N d r P) {D V : Finset ℕ} (hD : D ⊆ P) (hV : V ⊆ D) :
    |(profileCount (presieveBucket N d r P) D V
      (fun p b => a ≡ b [MOD p * p]) (fun p b => opposite p a b) : ℝ) -
      profileCount (presieveBucket N d r P) D ∅
        (fun p b => a ≡ b [MOD p * p]) (fun p b => opposite p a b)| ≤ 2 * (2 : ℝ) ^ P.card := by
  classical
  obtain ⟨B, q, t, hq, -, hPB, hqpos, hpair, hS⟩ := bucket_CRT_data N d r P hP hd hdP
  have hv := presieve_profile_close N a P B D V q t hPB hD hV hqpos hpair (fun p hp => by
    rw [hq p hp]
    exact Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero ((mem_filter.mp ha).2.2.2 p hp))) _ hS
  have heq (W : Finset ℕ) (hW : W ⊆ D) :
      profileCount (presieveBucket N d r P) D W (fun i b => a ≡ b [MOD q i])
        (fun i b => a % q i + b % q i = q i) =
      profileCount (presieveBucket N d r P) D W (fun p b => a ≡ b [MOD p * p])
        (fun p b => opposite p a b) := by
    unfold profileCount
    congr 1
    ext b
    simp only [mem_filter]
    exact and_congr_right fun _ => and_congr
      (forall₂_congr fun p hp => by simp only [hq p (hD hp)])
      (forall₂_congr fun p hp => by simp only [hq p (hD (hW hp)), opposite])
  rwa [heq V hV, heq ∅ (empty_subset _)] at hv

def signUniverse (N : ℕ) (P : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N).biUnion (keys P)

/-- The second moment bounds the deviation in one fixed residue class. -/
theorem bucket_variance (N d r : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hd : Odd d)
    (hdP : ∀ p ∈ P, d.Coprime p) :
    let U := signUniverse N P
    let S := presieveBucket N d r P
    let ρ := ((2 : ℝ) ^ P.card)⁻¹
    ∑ ω ∈ U.powerset, (frequency S (signChoices U P) ω - (S.card : ℝ) * ρ) ^ 2 ≤
      (U.powerset.card : ℝ) * (ρ ^ 2 * N * (2 * (2 : ℝ) ^ P.card * 3 ^ P.card)) := by
  intro U S ρ
  have hsub : S ⊆ Icc 1 N := filter_subset _ _
  have hcard : (S.card : ℝ) ≤ N := by exact_mod_cast (card_le_card hsub).trans (by simp)
  refine (sign_fiber_variance P S U (fun p hp => (hprime p hp).1)
    (fun a ha => bucket_diagonal hprime ha) (fun a ha k hk => mem_biUnion.mpr ⟨a, hsub ha, hk⟩)
    (E := 2 * (2 : ℝ) ^ P.card) (by positivity)
    (fun a ha D hD _ V hV =>
      bucket_profile_bound N d r P hprime hd hdP ha (mem_powerset.mp hD)
        (mem_powerset.mp hV))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hcard
    (by positivity : (0 : ℝ) ≤ U.powerset.card * ρ ^ 2 * (2 * 2 ^ P.card * 3 ^ P.card))]

theorem full_ideal_product {α : Type*} (P : Finset α) (w : α → ℝ) :
    idealTrunc P.card P w = ∏ i ∈ P, (1 - w i) := by
  classical
  unfold idealTrunc
  rw [filter_true_of_mem fun D hD => card_le_card (mem_powerset.mp hD)]
  simpa only [prod_const_one, mul_one] using (prod_sub (fun _ : α => (1 : ℝ)) w P).symm

theorem truncSieve_approx_mass {α β : Type*} (k : ℕ) (P : Finset α) (S : Finset β)
    (B : α → β → Prop) (w : α → ℝ) (mass : ℝ) {E : ℝ}
    (hpoint : ∀ D ∈ P.powerset.filter (fun D => D.card ≤ k),
      ∀ K : Finset β, (∀ b, b ∈ K ↔ b ∈ S ∧ ∀ p ∈ D, B p b) →
        |(K.card : ℝ) - mass * ∏ p ∈ D, w p| ≤ E) :
    |(truncSieve k P S B : ℝ) - mass * idealTrunc k P w| ≤
      E * (P.powerset.filter (fun D => D.card ≤ k)).card := by
  classical
  let T := P.powerset.filter (fun D => D.card ≤ k)
  let K (D : Finset α) := S.filter fun b => ∀ p ∈ D, B p b
  let F (D : Finset α) :=
    (-1 : ℝ) ^ D.card * ((K D).card - mass * ∏ p ∈ D, w p)
  have heq : (truncSieve k P S B : ℝ) - mass * idealTrunc k P w =
      ∑ D ∈ T, F D := by
    simp only [truncSieve, idealTrunc, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast, T, F, K]
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun D _ => by ring
  rw [heq]
  calc
    |∑ D ∈ T, F D| ≤ ∑ D ∈ T, |F D| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _D ∈ T, E := sum_le_sum (by
      intro D hD
      simp only [F, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hpoint D hD (K D) (fun b => mem_filter))
    _ = _ := by simp only [sum_const, nsmul_eq_mul, T, mul_comm]

theorem presieve_density_approx {α : Type*} [DecidableEq α]
    (N : ℕ) (P B : Finset α) (q r : α → ℕ)
    (hPB : Disjoint P B) (hq : ∀ i ∈ P ∪ B, q i ≠ 0)
    (hp : Set.Pairwise ((P ∪ B : Finset α) : Set α) (fun i j => (q i).Coprime (q j)))
    (T : Finset ℕ) (hT : ∀ a, a ∈ T ↔ a ∈ Icc 1 N ∧ ∀ i ∈ B, a ≡ r i [MOD q i]) :
    |((avoided P T (fun i a => a ≡ 0 [MOD q i])).card : ℝ) -
      ((N : ℝ) / (∏ i ∈ B, q i : ℕ)) * ∏ i ∈ P, (1 - 1 / (q i : ℝ))| ≤
      2 * (2 : ℝ) ^ P.card + 1 := by
  classical
  let Z (i : α) (a : ℕ) := a ≡ 0 [MOD q i]
  have hcount : ∀ D ∈ P.powerset.filter (fun D => D.card ≤ P.card),
      ∀ K : Finset ℕ, (∀ b, b ∈ K ↔ b ∈ T ∧ ∀ p ∈ D, Z p b) →
        |(K.card : ℝ) - (N : ℝ) / (∏ i ∈ B, q i : ℕ) * ∏ i ∈ D, 1 / (q i : ℝ)| ≤ 1 := by
    intro D hDm K hK
    have hD := mem_powerset.mp (mem_filter.mp hDm).1
    have hdis := disjoint_of_subset_left hD hPB
    have hsub : D ∪ B ⊆ P ∪ B := union_subset_union hD subset_rfl
    have hk := crt_progression_count N (fun i => if i ∈ D then 0 else r i)
      (fun i hi => hq i (hsub hi)) (fun i hi j hj hne => hp (hsub hi) (hsub hj) hne) K
      fun a => by
        rw [hK, hT, and_assoc, forall_mem_union, and_comm (a := ∀ i ∈ D, _)]
        exact and_congr_right fun _ => and_congr (forall₂_congr fun i hi => by
          simp [disjoint_left.mp hdis.symm hi]) (forall₂_congr fun i hi => by simp [Z, hi])
    convert hk using 3
    simp only [one_div, prod_inv_distrib, prod_union hdis, Nat.cast_mul, Nat.cast_prod]
    ring
  have hs : ((avoided P T Z).card : ℝ) = (truncSieve P.card P T Z : ℝ) := by
    exact_mod_cast full_inclusion_exclusion P T Z
  have h := truncSieve_approx_mass P.card P T Z (fun i => 1 / (q i : ℝ)) _ hcount
  rw [← hs, full_ideal_product, filter_true_of_mem fun D hD => card_le_card (mem_powerset.mp hD),
    card_powerset] at h
  push_cast at h ⊢
  exact h.trans (by linarith [pow_pos (two_pos (α := ℝ)) P.card])

noncomputable def baseCenter (N : ℕ) (P : Finset ℕ) : ℝ :=
  (N : ℝ) / 4 * ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2)

theorem explicit_bucket_centers (N d r : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hd : Odd d) (hdP : ∀ p ∈ P, d.Coprime p) :
    |((presieveBucket N d r P).card : ℝ) - baseCenter N P / (d : ℝ) ^ 2| ≤
      2 * (2 : ℝ) ^ P.card + 1 := by
  classical
  obtain ⟨B, q, t, hq, hBq, hPB, hqpos, hpair, hS⟩ := bucket_CRT_data N d r P hP hd hdP
  have h := presieve_density_approx N P B q t hPB hqpos hpair _ fun a => mem_filter
  have hpool : avoided P ((Icc 1 N).filter fun a => ∀ i ∈ B, a ≡ t i [MOD q i])
      (fun i a => a ≡ 0 [MOD q i]) = presieveBucket N d r P := by
    ext a
    rw [hS]
    simp only [avoided, mem_filter, and_assoc]
  rw [hpool, hBq, prod_congr rfl fun p hp => by rw [hq p hp]] at h
  convert h using 3
  rw [baseCenter]
  push_cast
  simp only [pow_two]
  ring

theorem base_center_lower (N y : ℕ) (hy : 3 ≤ y) (P : Finset ℕ) (hP : P ⊆ Icc 3 y) :
    (N : ℝ) / 4 * exp (-1) ≤ baseCenter N P := by
  have hw (p : ℕ) (hp : p ∈ P) : 0 ≤ 1 / (p : ℝ) ^ 2 ∧ 1 / (p : ℝ) ^ 2 ≤ 1 / 2 := by
    have hp₃R : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (hP hp)).1
    exact ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)⟩
  have hs : (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ 4 / 9 :=
    (sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => by positivity)).trans
      ((sum_inv_sq_ge_three y hy).trans (sub_le_self _ (by positivity)))
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (by linarith)).trans
    (ideal_product_lower P _ hw)) (by positivity)

theorem uniform_multiresidue {α : Type*} (S : Finset ℕ) {P : Finset α} {q : α → ℕ}
    (R : α → Finset ℕ) (hR : ∀ i ∈ P, ∀ r ∈ R i, r < q i)
    (hq : ∀ i ∈ P, q i ≠ 0)
    (hp : Set.Pairwise (P : Set α) (fun i j => (q i).Coprime (q j)))
    {E : ℝ}
    (hunif : ∀ r : ℕ,
      |((S.filter fun a => a ≡ r [MOD ∏ i ∈ P, q i]).card : ℝ) -
        (S.card : ℝ) / (∏ i ∈ P, q i : ℕ)| ≤ E) :
    ∀ T : Finset ℕ, (∀ a, a ∈ T ↔ a ∈ S ∧ ∀ i ∈ P, a % q i ∈ R i) →
      |(T.card : ℝ) - (S.card : ℝ) * ∏ i ∈ P, ((R i).card : ℝ) / (q i : ℝ)| ≤
        E * ∏ i ∈ P, ((R i).card : ℝ) := by
  classical
  intro T hT
  let V := Fintype.piFinset fun i : P => R i
  let f (a : ℕ) (i : P) := a % q i
  let fibers (v : P → ℕ) := S.filter fun a => f a = v
  let m := (S.card : ℝ) / (∏ i ∈ P, q i : ℕ)
  have hcard : V.card = ∏ i ∈ P, (R i).card := by
    rw [Fintype.card_piFinset]
    simpa only [attach_eq_univ] using prod_attach P (fun i => (R i).card)
  have hsum : ∑ v ∈ V, (fibers v).card = T.card := by
    rw [show (∑ v ∈ V, (fibers v).card) = (S.filter fun a => f a ∈ V).card from
      sum_card_fiberwise_eq_card_filter _ _ _]
    congr 1
    ext a
    simp only [hT, mem_filter, V, Fintype.mem_piFinset, f, Subtype.forall]
  have hb (v : P → ℕ) (hv : v ∈ V) : |((fibers v).card : ℝ) - m| ≤ E := by
    let r (i : α) := if hi : i ∈ P then v ⟨i, hi⟩ else 0
    let z := Nat.chineseRemainderOfFinset r q P hq hp
    have heq : fibers v = S.filter fun a => a ≡ (z : ℕ) [MOD ∏ i ∈ P, q i] := by
      ext a
      simp only [fibers, mem_filter, funext_iff]
      apply and_congr_right
      intro _
      rw [modEq_finset_prod hp]
      constructor
      · intro ha i hi
        have hv' := Fintype.mem_piFinset.mp hv (⟨i, hi⟩ : P)
        have hm := Nat.mod_eq_of_lt (hR i hi _ hv')
        have ha' : a ≡ r i [MOD q i] := by simpa [Nat.ModEq, r, hi, hm, f] using ha ⟨i, hi⟩
        exact ha'.trans (z.prop i hi).symm
      · intro ha i
        have hi := i.property
        have hx := (ha i hi).trans (z.prop i hi)
        have hv' := Fintype.mem_piFinset.mp hv i
        have hm := Nat.mod_eq_of_lt (hR i hi (v i) hv')
        simpa [Nat.ModEq, r, hi, hm, f] using hx
    rw [heq]
    exact hunif _
  have hreal : ∑ v ∈ V, ((fibers v).card : ℝ) = T.card := by exact_mod_cast hsum
  have hcast : (V.card : ℝ) = ∏ i ∈ P, ((R i).card : ℝ) := by exact_mod_cast hcard
  rw [prod_div_distrib, ← hcast, ← Nat.cast_prod]
  have hcalc : (S.card : ℝ) * ((V.card : ℝ) / (∏ i ∈ P, q i : ℕ)) = (V.card : ℝ) * m := by
    simp [m, div_eq_mul_inv, mul_comm, mul_assoc]
  rw [hcalc, ← hreal, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hb).trans (by simp [mul_comm]))

theorem trunc_count_bound {α : Type*} (P : Finset α) (k : ℕ) :
    (P.powerset.filter (fun D => D.card ≤ k)).card ≤ (k + 1) * (P.card + 1) ^ k := by
  classical
  calc
    _ ≤ ((range (k + 1)).biUnion P.powersetCard).card := card_le_card fun D hD => by
      simp only [mem_filter, mem_powerset] at hD
      simpa [hD.1] using Nat.lt_succ_of_le hD.2
    _ ≤ ∑ _j ∈ range (k + 1), (P.card + 1) ^ k := card_biUnion_le.trans (sum_le_sum fun j hj =>
      (card_powersetCard j P).trans_le ((Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))))))
    _ = _ := by simp

theorem ideal_sieve_lower {α β : Type*} {k : ℕ} (hk : Odd k) (P : Finset α)
    (S : Finset β) (B : α → β → Prop) (w : α → ℝ) {mass E : ℝ} (hm : 0 ≤ mass)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hpoint : ∀ D ∈ P.powerset.filter (fun D => D.card ≤ k),
      ∀ K : Finset β, (∀ b, b ∈ K ↔ b ∈ S ∧ ∀ p ∈ D, B p b) →
        |(K.card : ℝ) - mass * ∏ p ∈ D, w p| ≤ E) :
    mass * ((∏ p ∈ P, (1 - w p)) - exp (2 * ∑ p ∈ P, w p) / (2 : ℝ) ^ (k + 1)) -
      E * (P.powerset.filter (fun D => D.card ≤ k)).card ≤ (avoided P S B).card := by
  have hb : (truncSieve k P S B : ℝ) ≤ (avoided P S B).card := by
    exact_mod_cast bonferroni_lower hk P S B
  linarith [(abs_le.mp (truncSieve_approx_mass k P S B w mass hpoint)).1,
    mul_le_mul_of_nonneg_left (sub_le_comm.mp (abs_le.mp (ideal_trunc_error P k w hw)).2) hm]

theorem ideal_sieve_upper {α β : Type*} {k : ℕ} (hk : Even k) (P : Finset α)
    (S : Finset β) (B : α → β → Prop) (w : α → ℝ) {mass E : ℝ} (hm : 0 ≤ mass)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hpoint : ∀ D ∈ P.powerset.filter (fun D => D.card ≤ k),
      ∀ K : Finset β, (∀ b, b ∈ K ↔ b ∈ S ∧ ∀ p ∈ D, B p b) →
        |(K.card : ℝ) - mass * ∏ p ∈ D, w p| ≤ E) :
    ((avoided P S B).card : ℝ) ≤
      mass * ((∏ p ∈ P, (1 - w p)) + exp (2 * ∑ p ∈ P, w p) / (2 : ℝ) ^ (k + 1)) +
        E * (P.powerset.filter (fun D => D.card ≤ k)).card := by
  have hb : ((avoided P S B).card : ℝ) ≤ (truncSieve k P S B : ℝ) := by
    exact_mod_cast bonferroni_upper hk P S B
  have h₁ := (abs_le.mp (ideal_trunc_error P k w hw)).1
  linarith [(abs_le.mp (truncSieve_approx_mass k P S B w mass hpoint)).2,
    mul_le_mul_of_nonneg_left (show idealTrunc k P w ≤
      (∏ p ∈ P, (1 - w p)) + exp (2 * ∑ p ∈ P, w p) / (2 : ℝ) ^ (k + 1) by linarith) hm]

noncomputable def selectedPool (N : ℕ) (P : Finset ℕ) (ω : Finset (ℕ × ℕ)) : Finset ℕ := by
  classical
  exact (presieveBucket N 1 0 P).filter (fun a => ω ∈ signChoices (signUniverse N P) P a)

theorem pool_bucket_eq (N d r : ℕ) (P : Finset ℕ) (ω : Finset (ℕ × ℕ)) :
    (((selectedPool N P ω).filter (fun a => a ≡ r [MOD d * d])).card : ℝ) =
      frequency (presieveBucket N d r P) (signChoices (signUniverse N P) P) ω := by
  classical
  unfold frequency
  have heq : (selectedPool N P ω).filter (fun a => a ≡ r [MOD d * d]) =
      (presieveBucket N d r P).filter (fun a => ω ∈ signChoices (signUniverse N P) P a) := by
    ext a
    simp only [selectedPool, presieveBucket, mem_filter, Nat.one_mul, Nat.modEq_one, true_and]
    tauto
  rw [heq]
  congr 2
  ext a
  simp only [mem_filter]


theorem pool_small_sums {N y : ℕ} (ω : Finset (ℕ × ℕ)) :
    let P := (Nat.primesLE y).erase 2
    let S := selectedPool N P ω
    S ⊆ Icc 1 N ∧ (∀ a ∈ S, Odd a) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ p ∈ Nat.primesLE y, ¬ p * p ∣ a + b := by
  intro P S
  refine ⟨fun a ha => (mem_filter.mp (mem_filter.mp ha).1).1, fun a ha => ?_,
    fun a ha b hb p hp hd => ?_⟩
  · have h := (mem_filter.mp (mem_filter.mp ha).1).2.1
    unfold Nat.ModEq at h
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨ha, hsa⟩ := mem_filter.mp ha
  obtain ⟨hb, hsb⟩ := mem_filter.mp hb
  obtain ⟨-, ha4, -, ha'⟩ := mem_filter.mp ha
  obtain ⟨-, hb4, -, -⟩ := mem_filter.mp hb
  unfold Nat.ModEq at ha4 hb4
  by_cases h2 : p = 2
  · subst h2
    omega
  have hpr := (Nat.mem_primesLE.mp hp).2
  have hpP : p ∈ P := mem_erase.mpr ⟨h2, hp⟩
  have ho := hpr.odd_of_ne_two h2
  have h1 := Nat.odd_iff.mp (ho.mul ho)
  have h0 := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero (ha' p hpP))
  have hq := Nat.mul_pos hpr.pos hpr.pos
  have := Nat.mod_lt a hq
  have := Nat.mod_lt b hq
  have hop := Nat.eq_of_dvd_of_lt_two_mul (by omega)
    (Nat.dvd_of_mod_eq_zero ((Nat.add_mod a b _).symm.trans (Nat.mod_eq_zero_of_dvd hd)))
    (by omega)
  have e1 := ((mem_assignments_iff _).mp hsa).2 _ (mem_image_of_mem _ hpP)
  have e2 := ((mem_assignments_iff _).mp hsb).2 _ (mem_image_of_mem _ hpP)
  rw [(key_eq_iff hpr).mpr (Or.inr hop)] at e1
  have e := e1.symm.trans e2
  simp only [signLeft, signKey] at e
  omega

theorem pool_uniform_from_centers (N : ℕ) (P : Finset ℕ) (J : Finset (ℕ × ℕ))
    (hprime : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hJ : ∀ j ∈ J, Odd j.1 ∧ (∀ p ∈ P, j.1.Coprime p))
    (hbase : (1, 0) ∈ J)
    {E M L : ℝ} (hE : 0 ≤ E) (hL : 0 ≤ L)
    (herr : let ρ := ((2 : ℝ) ^ P.card)⁻¹
      (J.card : ℝ) * (ρ ^ 2 * N * (2 * (2 : ℝ) ^ P.card * 3 ^ P.card)) ≤ E ^ 2)
    (hcenter : ∀ j ∈ J, |((presieveBucket N j.1 j.2 P).card : ℝ) -
      M / (j.1 : ℝ) ^ 2| ≤ L) :
    let ρ := ((2 : ℝ) ^ P.card)⁻¹
    ∃ ω ∈ (signUniverse N P).powerset,
      (M * ρ - (E + L * ρ) ≤ ((selectedPool N P ω).card : ℝ)) ∧
      ∀ j ∈ J,
      |(((selectedPool N P ω).filter fun a => a ≡ j.2 [MOD j.1 * j.1]).card : ℝ) -
        ((selectedPool N P ω).card : ℝ) / (j.1 : ℝ) ^ 2| ≤ 2 * (E + L * ρ) := by
  intro ρ
  have hρ : 0 ≤ ρ := by positivity
  obtain ⟨ω, hω, hvar⟩ := exists_uniform_errors _ J ⟨∅, empty_mem_powerset _⟩
    (fun ω (j : ℕ × ℕ) => frequency (presieveBucket N j.1 j.2 P)
      (signChoices (signUniverse N P) P) ω - ((presieveBucket N j.1 j.2 P).card : ℝ) * ρ) hE
    (fun j hj => bucket_variance N j.1 j.2 P hprime (hJ j hj).1 (hJ j hj).2) herr
  have hf (j : ℕ × ℕ) (hj : j ∈ J) :
      |(((selectedPool N P ω).filter fun a => a ≡ j.2 [MOD j.1 * j.1]).card : ℝ) -
        M * ρ / (j.1 : ℝ) ^ 2| ≤ E + L * ρ := by
    rw [pool_bucket_eq, show M * ρ / (j.1 : ℝ) ^ 2 = M / (j.1 : ℝ) ^ 2 * ρ by ring]
    have h1 := abs_le.mp (hvar j hj)
    beta_reduce at h1
    have h2 := abs_le.mp (hcenter j hj)
    have h3 := mul_le_mul_of_nonneg_right h2.1 hρ
    have h4 := mul_le_mul_of_nonneg_right h2.2 hρ
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h0 := hf _ hbase
  simp [Nat.modEq_one] at h0
  refine ⟨ω, hω, by linarith [(abs_le.mp h0).1], fun j hj => ?_⟩
  have hh : (1 : ℝ) ≤ (j.1 : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (hJ j hj).1.pos)
  calc
    _ ≤ _ := abs_sub_le _ (M * ρ / (j.1 : ℝ) ^ 2) _
    _ ≤ (E + L * ρ) + (E + L * ρ) := add_le_add (hf j hj) (by
      rw [← sub_div, abs_div, abs_sub_comm, abs_of_pos (show (0 : ℝ) < (j.1 : ℝ) ^ 2 by linarith)]
      exact div_le_of_le_mul₀ (by positivity) (by positivity)
        (h0.trans (le_mul_of_one_le_right (by positivity) hh)))
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- One sign assignment works simultaneously for every class up to the chosen level. -/
theorem pool_fixed_level (N y D : ℕ) (hy : 3 ≤ y) (hD : 0 < D)
    {E : ℝ} (hE : 0 ≤ E)
    (hvar : let P := (Nat.primesLE y).erase 2
      let t := P.card
      let ρ := ((2 : ℝ) ^ t)⁻¹
      (((D + 1 : ℕ) : ℝ) * (D : ℝ) ^ 2) * (ρ ^ 2 * N * (2 * (2 : ℝ) ^ t * 3 ^ t)) ≤ E ^ 2) :
    let P := (Nat.primesLE y).erase 2
    let ρ := ((2 : ℝ) ^ P.card)⁻¹
    let Λ := E + (2 * (2 : ℝ) ^ P.card + 1) * ρ
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (∀ a ∈ S, Odd a) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ p ∈ Nat.primesLE y, ¬ p * p ∣ a + b) ∧
      ((N : ℝ) / 4 * exp (-1) * ρ - Λ ≤ (S.card : ℝ)) ∧
      ∀ d ≤ D, Odd d → (∀ p ∈ P, d.Coprime p) → ∀ r : ℕ,
        |((S.filter fun a => a ≡ r [MOD d * d]).card : ℝ) -
          (S.card : ℝ) / (d : ℝ) ^ 2| ≤ 2 * Λ := by
  classical
  intro P ρ Λ
  let J := ((range (D + 1)).product (range (D * D))).filter fun j =>
    Odd j.1 ∧ (∀ p ∈ P, j.1.Coprime p) ∧ j.2 < j.1 * j.1
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(Nat.mem_primesLE.mp (mem_erase.mp hp).2).2, (mem_erase.mp hp).1⟩
  have hJ : ∀ j ∈ J, Odd j.1 ∧ (∀ p ∈ P, j.1.Coprime p) := fun j hj =>
    ⟨(mem_filter.mp hj).2.1, (mem_filter.mp hj).2.2.1⟩
  have hJcard : (J.card : ℝ) ≤ ((D + 1 : ℕ) : ℝ) * (D : ℝ) ^ 2 := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans (by simp [sq])
  obtain ⟨ω, -, hsize, huni⟩ :=
    pool_uniform_from_centers N P J hP hJ (by simp [J, hD, Nat.mul_pos hD hD]) hE
      (by positivity) ((mul_le_mul_of_nonneg_right hJcard (by positivity)).trans hvar)
      (fun j hj => explicit_bucket_centers N j.1 j.2 P hP (hJ j hj).1 (hJ j hj).2)
  have ⟨hS, hodd, hsmall⟩ := pool_small_sums (N := N) (y := y) ω
  refine ⟨_, hS, hodd, hsmall, (sub_le_sub_right (mul_le_mul_of_nonneg_right
    (base_center_lower N y hy P fun p hp => mem_Icc.mpr ⟨(hP p hp).1.two_le.lt_of_ne' (hP p hp).2,
      (Nat.mem_primesLE.mp (mem_erase.mp hp).2).1⟩) (by positivity)) _).trans hsize,
    fun d hd hdo hdp r => ?_⟩
  have hr := Nat.mod_lt r (Nat.mul_pos hdo.pos hdo.pos)
  have h := huni (d, r % (d * d)) (mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_range.mpr (by omega), mem_range.mpr (hr.trans_le (Nat.mul_le_mul hd hd))⟩, hdo, hdp, hr⟩)
  rwa [filter_congr fun a _ => show a ≡ r % (d * d) [MOD d * d] ↔ a ≡ r [MOD d * d] by
    simp [Nat.ModEq]] at h
theorem mod_neg_eq_iff_dvd_add {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    a % q = (q - b % q) % q ↔ q ∣ a + b := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod_eq_ite]
  have := Nat.mod_lt a hq
  rcases (b % q).eq_zero_or_pos with h | h
  · rw [h, Nat.sub_zero, Nat.mod_self]
    split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt (by omega : q - b % q < q)]
    have := Nat.mod_lt b hq
    split_ifs <;> omega

def forbiddenResidues (A : Finset ℕ) (p : ℕ) : Finset ℕ :=
  insert 0 (A.image fun b => (p * p - b % (p * p)) % (p * p))

theorem forbidden_card (A : Finset ℕ) (p : ℕ) :
    (forbiddenResidues A p).card ≤ A.card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

theorem mem_forbidden {A : Finset ℕ} {a p : ℕ} (hp : p.Prime) :
    a % (p * p) ∈ forbiddenResidues A p ↔ ∃ b ∈ insert 0 A, p * p ∣ a + b := by
  rw [exists_mem_insert, add_zero, Nat.dvd_iff_mod_eq_zero]
  simp only [forbiddenResidues, mem_insert, mem_image, ← mod_neg_eq_iff_dvd_add (Nat.mul_pos hp.pos hp.pos),
    eq_comm]

theorem mem_avoided_iff {α β : Type*} {P : Finset α} {S : Finset β}
    {B : α → β → Prop} {b : β} :
    b ∈ avoided P S B ↔ b ∈ S ∧ ∀ p ∈ P, ¬ B p b := by
  classical
  simp [avoided]

theorem avoid_union_bound {α β : Type*} [DecidableEq α]
    (P Q : Finset α) (S : Finset β) (B : α → β → Prop) [∀ q, DecidablePred (B q)] :
    (avoided P S B).card ≤ (avoided (P ∪ Q) S B).card +
      ∑ q ∈ Q, (avoided P (S.filter (B q)) B).card := by
  classical
  refine (card_le_card fun b hb => ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  simp only [mem_union, mem_biUnion, mem_avoided_iff, mem_filter] at hb ⊢
  by_cases h : ∃ q ∈ Q, B q b
  · obtain ⟨q, hq, h⟩ := h
    exact .inr ⟨q, hq, ⟨hb.1, h⟩, hb.2⟩
  · push Not at h
    exact .inl ⟨hb.1, fun p hp => hp.elim (hb.2 p) (h p)⟩

noncomputable def forbiddenWeight (A : Finset ℕ) (p : ℕ) : ℝ :=
  ((forbiddenResidues A p).card : ℝ) / (p : ℝ) ^ 2

open Classical in
/-- The lower truncation counts survivors and the upper truncation controls additional primes. -/
theorem medium_prime_sieve (S A P Q : Finset ℕ) {y D z H k K : ℕ} {E : ℝ}
    (hy : 2 ≤ y) (hz : 1 ≤ z) (hH : 1 ≤ H) (hk : Odd k) (hK : A.card < K)
    (hPQ : Disjoint P Q)
    (hP : ∀ p ∈ P, p.Prime ∧ y < p ∧ p ≤ z)
    (hQ : ∀ p ∈ Q, p.Prime ∧ y < p ∧ p ≤ H)
    (hLevel : z ^ (k + 1) * H ≤ D) (hE : 0 ≤ E)
    (hunif : ∀ d ≤ D, Odd d → (∀ p ∈ (Nat.primesLE y).erase 2, d.Coprime p) → ∀ r : ℕ,
      |((S.filter fun a => a ≡ r [MOD d * d]).card : ℝ) - (S.card : ℝ) / (d : ℝ) ^ 2| ≤ E) :
    let w := forbiddenWeight A
    let γ := ∏ p ∈ P, (1 - w p)
    let τ := exp (2 * ∑ p ∈ P, w p) / (2 : ℝ) ^ (k + 1)
    let L := (P.powerset.filter (fun T => T.card ≤ k + 1)).card
    (S.card : ℝ) * (γ - τ - (γ + τ) * ∑ q ∈ Q, w q) -
      ((Q.card : ℝ) + 1) * (E * (K : ℝ) ^ (k + 2) * L) ≤
      (avoided (P ∪ Q) S (fun p a => a % (p * p) ∈ forbiddenResidues A p)).card := by
  intro w γ τ L
  let B (p a : ℕ) := a % (p * p) ∈ forbiddenResidues A p
  have hPQ' (p : ℕ) (hp : p ∈ P ∪ Q) : p.Prime ∧ y < p :=
    (mem_union.1 hp).elim (fun h => ⟨(hP p h).1, (hP p h).2.1⟩) fun h => ⟨(hQ p h).1, (hQ p h).2.1⟩
  have hinter (T : Finset ℕ) (hT : T ⊆ P ∪ Q) (hcard : T.card ≤ k + 2)
      (hprod : ∏ p ∈ T, p ≤ D) (V : Finset ℕ)
      (hV : ∀ a, a ∈ V ↔ a ∈ S ∧ ∀ p ∈ T, B p a) :
      |(V.card : ℝ) - (S.card : ℝ) * ∏ p ∈ T, w p| ≤ E * (K : ℝ) ^ (k + 2) := by
    have hd : Odd (∏ p ∈ T, p) := prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun p hp =>
      (hPQ' p (hT hp)).1.odd_of_ne_two (by have := (hPQ' p (hT hp)).2; omega)
    have hcop : ∀ p ∈ (Nat.primesLE y).erase 2, (∏ p ∈ T, p).Coprime p := fun p hp =>
      Nat.Coprime.prod_left fun q hq => (Nat.coprime_primes (hPQ' q (hT hq)).1
        (Nat.mem_primesLE.1 (mem_erase.1 hp).2).2).2
          (by have := (hPQ' q (hT hq)).2; have := (Nat.mem_primesLE.1 (mem_erase.1 hp).2).1; omega)
    have h := uniform_multiresidue S (forbiddenResidues A) (q := fun p => p * p)
      (fun i hi r hr => by
        have := Nat.mul_pos (hPQ' i (hT hi)).1.pos (hPQ' i (hT hi)).1.pos
        simp only [forbiddenResidues, mem_insert, mem_image] at hr
        obtain rfl | ⟨b, -, rfl⟩ := hr
        exacts [this, Nat.mod_lt _ this])
      (fun p hp => (Nat.mul_pos (hPQ' p (hT hp)).1.pos (hPQ' p (hT hp)).1.pos).ne')
      (fun i hi j hj hne => by
        simpa [pow_two] using ((Nat.coprime_primes (hPQ' i (hT hi)).1 (hPQ' j (hT hj)).1).2 hne).pow 2 2)
      (E := E) (fun r => by simpa [pow_two, prod_mul_distrib] using hunif _ hprod hd hcop r) V hV
    have hX : ∏ p ∈ T, ((forbiddenResidues A p).card : ℝ) ≤ K ^ (k + 2) := by
      refine (prod_le_prod (fun _ _ => by positivity) fun p _ =>
        (show ((forbiddenResidues A p).card : ℝ) ≤ K by exact_mod_cast (forbidden_card A p).trans hK)).trans ?_
      rw [prod_const]
      exact pow_le_pow_right₀ (by exact_mod_cast hK.pos) hcard
    simpa [w, forbiddenWeight, pow_two] using h.trans (mul_le_mul_of_nonneg_left hX hE)
  have hsubprod (T : Finset ℕ) (hT : T ⊆ P) (hc : T.card ≤ k + 1) : ∏ p ∈ T, p ≤ z ^ (k + 1) :=
    (prod_le_pow_card T id z fun p hp => (hP p (hT hp)).2.2).trans (Nat.pow_le_pow_right hz hc)
  have hw (p : ℕ) : 0 ≤ w p := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hlow := ideal_sieve_lower hk P S B w (mass := S.card) (E := E * (K : ℝ) ^ (k + 2)) (Nat.cast_nonneg _)
    (fun p _ => hw p) fun T hT V hV => by
      obtain ⟨hT, hc⟩ := mem_filter.1 hT
      exact hinter T ((mem_powerset.1 hT).trans subset_union_left) (by omega)
        ((hsubprod _ (mem_powerset.1 hT) (by omega)).trans
          ((Nat.le_mul_of_pos_right _ hH).trans hLevel)) V hV
  have hup (q : ℕ) (hq : q ∈ Q) := ideal_sieve_upper (hk.add_odd odd_one) P (S.filter (B q)) B w
    (mass := S.card * w q) (E := E * (K : ℝ) ^ (k + 2)) (mul_nonneg (Nat.cast_nonneg _) (hw q)) (fun p _ => hw p)
    fun T hT V hV => by
      obtain ⟨hT, hc⟩ := mem_filter.1 hT
      replace hT := mem_powerset.1 hT
      have hqT : q ∉ T := fun h => disjoint_left.1 hPQ (hT h) hq
      have h := hinter (insert q T) (insert_subset (mem_union_right _ hq) (hT.trans subset_union_left))
        (by rw [card_insert_of_notMem hqT]; omega)
        (by rw [prod_insert hqT, mul_comm]; exact (Nat.mul_le_mul (hsubprod T hT hc) (hQ q hq).2.2).trans hLevel)
        V (fun a => by simp only [hV, mem_filter, mem_insert, forall_eq_or_imp, and_assoc])
      rwa [prod_insert hqT, ← mul_assoc] at h
  have hτ : exp (2 * ∑ p ∈ P, w p) / 2 ^ (k + 1 + 1) ≤ τ :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hsum := sum_le_sum fun q hq => (hup q hq).trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_right hτ _) (mul_nonneg (Nat.cast_nonneg S.card) (hw q))) _)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum] at hsum
  have hc := Nat.cast_le (α := ℝ).2 (avoid_union_bound P Q S B)
  push_cast at hc
  have hL : ((P.powerset.filter (·.card ≤ k)).card : ℝ) ≤ L := Nat.cast_le.2 <| card_le_card fun D hD => mem_filter.2 ⟨(mem_filter.1 hD).1, (mem_filter.1 hD).2.trans k.le_succ⟩
  have := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ E * (K : ℝ) ^ (k + 2))
  change _ ≤ ((avoided (P ∪ Q) S B).card : ℝ)
  simp only [γ, τ, L] at *
  linarith

theorem forbidden_residue_iff {A : Finset ℕ} {a p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (h : ∃ b ∈ insert a A, p * p ∣ a + b) : a % (p * p) ∈ forbiddenResidues A p := by
  have hpo := hp.odd_of_ne_two hp₂
  rw [exists_mem_insert, ← two_mul, (hpo.mul hpo).coprime_two_right.dvd_mul_left] at h
  rwa [mem_forbidden hp, exists_mem_insert, add_zero]

/-- Large prime squares are bounded by direct counting after the medium-prime sieve. -/
theorem room_of_medium_and_tail {N y K : ℕ} (S A P Q R : Finset ℕ)
    (hS : S ⊆ Icc 1 N) (hA : A.card < K)
    (hy : 2 ≤ y)
    (hallP : P ∪ Q ∪ R = (Nat.primesLE (Nat.sqrt N)).filter (y < ·)) {err γ τ u : ℝ}
    (hγ : 0 ≤ γ) (hτ : τ ≤ γ / 4) (hu : 0 ≤ u ∧ u ≤ 1 / 4)
    (hmed : (S.card : ℝ) * (γ - τ - (γ + τ) * u) - err ≤
      (avoided (P ∪ Q) S (fun p a => a % (p * p) ∈ forbiddenResidues A p)).card)
    (hbudget : (K : ℝ) + err + (K : ℝ) * (∑ p ∈ R, (N / (p * p) + 1) : ℕ) <
      (S.card : ℝ) * (γ / 3)) :
    A.card < (S.filter fun a => ∀ b ∈ insert a A,
      ∀ p ∈ (Nat.primesLE (Nat.sqrt N)).filter (y < ·), ¬ p * p ∣ a + b).card := by
  let B (p a : ℕ) := a % (p * p) ∈ forbiddenResidues A p
  let T := avoided (P ∪ Q) S B
  have hprime (p : ℕ) (hp : p ∈ P ∪ Q ∪ R) : p.Prime ∧ y < p := by
    simp only [hallP, mem_filter, Nat.mem_primesLE] at hp
    exact ⟨hp.1.2, hp.2⟩
  have htail : (T.card : ℝ) ≤ (avoided R T B).card + (K : ℝ) * (∑ p ∈ R, (N / (p * p) + 1) : ℕ) := by
    exact_mod_cast (large_prime_discard T (insert 0 A) R fun a ha => hS (mem_avoided_iff.1 ha).1).trans
      (Nat.add_le_add (card_le_card fun a ha => mem_avoided_iff.2 ⟨(mem_filter.1 ha).1, fun p hp h =>
        let ⟨b, hb, hd⟩ := (mem_forbidden (hprime p (mem_union_right _ hp)).1).1 h
        (mem_filter.1 ha).2 b hb p hp hd⟩) (Nat.mul_le_mul_right _ ((card_insert_le _ _).trans hA)))
  have : γ / 3 ≤ γ - τ - (γ + τ) * u := by
    nlinarith [mul_le_mul_of_nonneg_right hτ hu.1, mul_le_mul_of_nonneg_left hu.2 hγ]
  have : (K : ℝ) < (avoided R T B).card := by
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) S.card)]
  refine hA.trans ((Nat.cast_lt.1 this).trans_le (card_le_card fun a ha => ?_))
  simp only [mem_avoided_iff, T, mem_union] at ha
  refine mem_filter.2 ⟨ha.1.1, fun b hb p hp hd => ?_⟩
  rw [← hallP] at hp
  have h := forbidden_residue_iff (hprime p hp).1 (by have := (hprime p hp).2; omega) ⟨b, hb, hd⟩
  rcases mem_union.1 hp with hp | hp
  exacts [ha.1.2 p (mem_union.1 hp) h, ha.2 p hp h]

theorem tail_of_inv_sq (H M : ℕ) (hH : 0 < H) :
    ∑ p ∈ Icc (H + 1) M, (1 / (p : ℝ) ^ 2) ≤ 1 / (H : ℝ) := by
  by_cases hM : H ≤ M
  · suffices hh : ∑ p ∈ Icc (H + 1) M, (1 / (p : ℝ) ^ 2) ≤
      1 / (H : ℝ) - 1 / (M : ℝ) from hh.trans (sub_le_self _ (by positivity))
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [sum_Icc_succ_top (by omega : H + 1 ≤ m + 1)]
      have h := inv_sq_le_sub (m + 1) (by omega)
      push_cast at h ⊢
      rw [show ((m : ℝ) + 1) - 1 = m by ring] at h
      linarith
  · rw [Icc_eq_empty_of_lt (by omega : M < H + 1), sum_empty]
    positivity

theorem large_tail_cost (N H : ℕ) (hH : 0 < H) (R : Finset ℕ)
    (hR : R ⊆ Icc (H + 1) (Nat.sqrt N)) :
    ((∑ p ∈ R, (N / (p * p) + 1)) : ℕ) ≤
      (N : ℝ) / (H : ℝ) + (Nat.sqrt N : ℝ) := by
  push_cast
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  gcongr
  · calc
      _ ≤ ∑ p ∈ R, (N : ℝ) * (1 / (p : ℝ) ^ 2) := sum_le_sum fun p hp => by
          have : 0 < p := by have := (mem_Icc.1 (hR hp)).1; omega
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          exact_mod_cast (show N / (p * p) * p ^ 2 ≤ N by
            simpa [pow_two] using Nat.div_mul_le_self N (p * p))
      _ ≤ (N : ℝ) * (1 / H) := by
        rw [← mul_sum]
        gcongr
        exact (sum_le_sum_of_subset_of_nonneg hR fun _ _ _ => by positivity).trans (tail_of_inv_sq H _ hH)
      _ = _ := mul_one_div _ _
  · exact_mod_cast (card_le_card hR).trans (by rw [Nat.card_Icc]; omega)

noncomputable def presieveFraction (y : ℕ) : ℝ :=
  ((2 : ℝ) ^ ((Nat.primesLE y).erase 2).card)⁻¹

noncomputable def presieveError (y : ℕ) (E : ℝ) : ℝ :=
  E + (2 * (2 : ℝ) ^ ((Nat.primesLE y).erase 2).card + 1) * presieveFraction y

structure SieveParameters (N : ℕ) where
  y : ℕ
  z : ℕ
  H : ℕ
  D : ℕ
  k : ℕ
  K : ℕ
  E : ℝ
  lambdaBound : ℝ
  m : ℝ
  hy : 3 ≤ y
  hyz : y ≤ z
  hzH : z ≤ H
  hHN : H ≤ Nat.sqrt N
  hD : 0 < D
  hk : Odd k
  hLevel : z ^ (k + 1) * H ≤ D
  hE : 0 ≤ E
  hvar : let t := ((Nat.primesLE y).erase 2).card
    (((D + 1 : ℕ) : ℝ) * (D : ℝ) ^ 2) *
        (presieveFraction y ^ 2 * N * (2 * (2 : ℝ) ^ t * 3 ^ t)) ≤ E ^ 2
  hmass : 0 ≤ m ∧ m ≤ (N : ℝ) / 4 * exp (-1) * presieveFraction y - presieveError y E
  hlocal : 2 * K ≤ y ^ 2
  hlam : (K : ℝ) * primeTail y z ≤ lambdaBound
  htrunc : exp (4 * lambdaBound) / (2 : ℝ) ^ (k + 1) ≤ 1 / 4
  hband : (K : ℝ) * primeTail z H ≤ 1 / 4
  hbudget : (K : ℝ) +
      ((H : ℝ) + 1) * ((2 * presieveError y E) * (K : ℝ) ^ (k + 2) *
        (((k + 2 : ℕ) : ℝ) * ((z + 1 : ℕ) : ℝ) ^ (k + 1))) +
      (K : ℝ) * ((N : ℝ) / H + (Nat.sqrt N : ℝ)) < m * (exp (-2 * lambdaBound) / 3)


set_option maxHeartbeats 1500000 in
theorem finite_certificate_bound (N : ℕ) (params : SieveParameters N) :
    params.K ≤ Erdos1109.f N := by
  classical
  obtain ⟨y, z, H, D, k, K, E, lambdaBound, m, hy, hyz, hzH, hHN, hD, hk, hLevel, hE, hvar, hmass',
    hlocal, hlam, htrunc, hband, hbudget⟩ := params
  dsimp only
  let δ := 2 * presieveError y E
  let P := (Nat.primesLE z).filter (y < ·)
  let Q := (Nat.primesLE H).filter (z < ·)
  let R := (Nat.primesLE (Nat.sqrt N)).filter (H < ·)
  obtain ⟨S, hS, hodd, hsmall, hmass, huni⟩ := pool_fixed_level N y D hy hD hE hvar
  have hdirP : ∀ p ∈ P, p.Prime ∧ y < p ∧ p ≤ z := fun p hp => by
    simp only [P, mem_filter, Nat.mem_primesLE] at hp
    exact ⟨hp.1.2, hp.2, hp.1.1⟩
  have hdirQ : ∀ p ∈ Q, p.Prime ∧ y < p ∧ p ≤ H := fun p hp => by
    simp only [Q, mem_filter, Nat.mem_primesLE] at hp
    exact ⟨hp.1.2, by omega, hp.1.1⟩
  have hsz (X : Finset ℕ) (n : ℕ) (h : ∀ p ∈ X, p.Prime ∧ y < p ∧ p ≤ n) : X.card ≤ n :=
    (card_le_card fun p hp => mem_Icc.2 ⟨(h p hp).1.one_lt.le, (h p hp).2.2⟩).trans (by simp)
  have hall : P ∪ Q ∪ R = (Nat.primesLE (Nat.sqrt N)).filter (y < ·) := by
    ext p
    simp only [P, Q, R, mem_union, mem_filter, Nat.mem_primesLE]
    by_cases p.Prime <;> simp [*] <;> omega
  have hδ : 0 ≤ δ := by dsimp [δ, presieveError, presieveFraction]; positivity
  refine greedy_bound (by omega) S hS hodd hsmall fun A hAS hAK => ?_
  let w := forbiddenWeight A
  let μ := ∑ p ∈ P, w p
  have hw (p : ℕ) : 0 ≤ w p ∧ w p ≤ K * (1 / (p : ℝ) ^ 2) :=
    ⟨div_nonneg (Nat.cast_nonneg _) (sq_nonneg _), by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (forbidden_card A p).trans hAK) (sq_nonneg _)⟩
  have hγ : exp (-2 * μ) ≤ ∏ p ∈ P, (1 - w p) := ideal_product_lower P w fun p hp => ⟨(hw p).1, by
    have := (hdirP p hp).1.pos
    have : (2 : ℝ) * K ≤ (p : ℝ) ^ 2 := by
      exact_mod_cast hlocal.trans (Nat.pow_le_pow_left (hdirP p hp).2.1.le 2)
    exact (hw p).2.trans (by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith)⟩
  have hμ : μ ≤ lambdaBound := (sum_le_sum fun p _ => (hw p).2).trans (by rw [← mul_sum]; exact hlam)
  have h1 : exp (4 * μ) / 2 ^ (k + 1) ≤ 1 / 4 :=
    (div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity)).trans htrunc
  have hτ : exp (2 * μ) / 2 ^ (k + 1) ≤ (∏ p ∈ P, (1 - w p)) / 4 := by
    rw [show exp (2 * μ) = exp (4 * μ) * exp (-2 * μ) by rw [← exp_add]; ring_nf, mul_div_right_comm]
    nlinarith [mul_le_mul_of_nonneg_right h1 (exp_pos (-2 * μ)).le]
  have hγ' : exp (-2 * lambdaBound) ≤ ∏ p ∈ P, (1 - w p) := (exp_le_exp.mpr (by linarith)).trans hγ
  refine room_of_medium_and_tail S A P Q R hS hAK (by omega) hall ((exp_pos _).le.trans hγ') hτ
    ⟨sum_nonneg fun p _ => (hw p).1, (sum_le_sum fun p _ => (hw p).2).trans (by rw [← mul_sum]; exact hband)⟩
    (medium_prime_sieve S A P Q (E := δ) (by omega) (by omega) (by omega) hk hAK
      (disjoint_left.2 fun p hp hq => by simp only [P, Q, mem_filter, Nat.mem_primesLE] at hp hq; omega)
      hdirP hdirQ hLevel hδ huni) ?_
  have hL : ((P.powerset.filter (·.card ≤ k + 1)).card : ℝ) ≤
      ((k + 2 : ℕ) : ℝ) * ((z + 1 : ℕ) : ℝ) ^ (k + 1) := by
    exact_mod_cast (trunc_count_bound P (k + 1)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (hsz P z hdirP)) _))
  have h2 := mul_le_mul (add_le_add_left (show (Q.card : ℝ) ≤ H by exact_mod_cast hsz Q H hdirQ) 1)
    (mul_le_mul_of_nonneg_left hL (mul_nonneg hδ (by positivity : (0 : ℝ) ≤ K ^ (k + 2)))) (by positivity) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left (large_tail_cost N H (by omega) R fun p hp => by
    simp only [R, mem_filter, Nat.mem_primesLE] at hp
    exact mem_Icc.2 ⟨hp.2, hp.1.1⟩) (Nat.cast_nonneg (α := ℝ) K)
  have h4 := mul_le_mul (hmass'.2.trans hmass) (div_le_div_of_nonneg_right hγ' (by norm_num : (0 : ℝ) ≤ 3))
    (by positivity) (Nat.cast_nonneg _)
  show _ < _
  linarith
theorem floor_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith

theorem pow_le_exp_product {x a : ℝ} (hx : 0 ≤ x) (ha : x ≤ exp a) (k : ℕ) :
    x ^ k ≤ exp (k * a) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hx ha k

theorem exp_mul_bound {a b x y : ℝ} (hx : 0 ≤ x) (ha : x ≤ exp a) (hb : y ≤ exp b) :
    x * y ≤ exp (a + b) := by
  rw [exp_add]
  by_cases hy : 0 ≤ y
  · exact mul_le_mul ha hb hy (exp_pos _).le
  · exact (mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_ge hy)).trans (by positivity)

set_option maxHeartbeats 3000000 in
/-- The cutoffs make the variance, truncation and counting errors smaller than the main term. -/
theorem numeric_parameters (N Y₀ : ℕ) (hN : 0 < N) (hY₀ : 3 ≤ Y₀)
    {C c b : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hb : 0 < b) (hb₁ : b ≤ 1)
    (hsmallC : 2 * C * c * log 6 ≤ 1 / 1000)
    (hsmallB : 16 * C * b / c ≤ log 2 / 100000)
    (hπ : ∀ n : ℕ, Y₀ ≤ n → (Nat.primeCounting n : ℝ) ≤ C * n / log n)
    (hgr : let L := log (N : ℝ)
      let l := log L
      4 ≤ L ∧ 10 ≤ l ∧ 20000 ≤ L / l ∧ (Y₀ : ℝ) ≤ c * L * l / 2 ∧
        -2 * log (c / 2) ≤ l ∧ 8 * b / c ^ 2 ≤ l ∧
        32 * exp 1 * L ^ 8 ≤ exp (L / 1000) ∧ 256 * C * b ≤ L) :
    ∃ params : SieveParameters N, params.K = ⌊b * logScale N⌋₊ := by
  let L := log (N : ℝ)
  let l := log L
  let Y : ℕ := ⌊c * L * l⌋₊
  let Z : ℕ := ⌊L⌋₊ ^ 4
  let H : ℕ := ⌊exp (L / 16)⌋₊
  let D : ℕ := ⌊exp (L / 12)⌋₊
  let k : ℕ := 2 * ⌊L / (2500 * l)⌋₊ + 1
  let K : ℕ := ⌊b * logScale N⌋₊
  let E := exp (3 * L / 4)
  let lambdaBound := log 2 * (L / l) / 100000
  let m := exp (99 * L / 100)
  change 4 ≤ L ∧ 10 ≤ l ∧ 20000 ≤ L / l ∧ (Y₀ : ℝ) ≤ c * L * l / 2 ∧
    -2 * log (c / 2) ≤ l ∧ 8 * b / c ^ 2 ≤ l ∧
    32 * exp 1 * L ^ 8 ≤ exp (L / 1000) ∧ 256 * C * b ≤ L at hgr
  obtain ⟨hL, hl, hratio, hY₀', hlogc, hlocal, henvelope, hband⟩ := hgr
  have hL₀ : 0 < L := by linarith
  have hl₀ : 0 < l := by linarith
  have hlL : l ≤ L := (log_le_sub_one_of_pos hL₀).trans (by linarith)
  have hNreal : (N : ℝ) = exp L := (exp_log (by exact_mod_cast hN)).symm
  have hLexp : L = exp l := (exp_log hL₀).symm
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlog2₁ : log 2 ≤ 1 := by have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); norm_num at h; exact h
  have hExp1 : 1 ≤ exp 1 := one_le_exp (by norm_num)
  have hbig : 32 * exp 1 ≤ exp (L / 1000) :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (show 1 ≤ L by linarith))).trans henvelope
  have hs (j : ℕ) (hj : j ≤ 8) : L ^ j ≤ exp (L / 1000) := by
    calc
      L ^ j ≤ L ^ 8 := pow_le_pow_right₀ (by linarith) hj
      _ ≤ 32 * exp 1 * L ^ 8 := le_mul_of_one_le_left (by positivity) (by linarith)
      _ ≤ _ := henvelope
  have hconst (a : ℝ) (ha : a ≤ 32 * exp 1) : a ≤ exp (L / 1000) := ha.trans hbig
  have hYlo : c * L * l / 2 ≤ (Y : ℝ) := floor_half (by
    have h := (show (3 : ℝ) ≤ Y₀ by exact_mod_cast hY₀).trans hY₀'
    linarith)
  have hYhi : (Y : ℝ) ≤ c * L * l := Nat.floor_le (by positivity)
  have hYY : Y₀ ≤ Y := by exact_mod_cast hY₀'.trans hYlo
  have hY₃ : 3 ≤ Y := hY₀.trans hYY
  have hYR : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hlogY : l / 2 ≤ log (Y : ℝ) := by
    have hh : c / 2 * L ≤ (Y : ℝ) :=
      (show c / 2 * L ≤ c * L * l / 2 by
        nlinarith only [mul_nonneg (show 0 ≤ c * L by positivity) (show 0 ≤ l - 1 by linarith)]).trans hYlo
    have h := log_le_log (show 0 < c / 2 * L by positivity) hh
    rw [log_mul (by positivity) hL₀.ne'] at h
    change log (c / 2) + l ≤ _ at h
    linarith
  have hZlo : L ^ 4 / 16 ≤ (Z : ℝ) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ L / 2 by positivity) (floor_half (show 2 ≤ L by linarith)) 4
    norm_num [Z, div_pow] at hh ⊢
    exact hh
  have hZhi : (Z : ℝ) ≤ L ^ 4 := by
    exact_mod_cast pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) ⌊L⌋₊)
      (Nat.floor_le hL₀.le) 4
  have hYZ : Y ≤ Z := by
    have hYlog : (Y : ℝ) ≤ L ^ 2 := hYhi.trans (by
      calc
        c * L * l ≤ 1 * L * l := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc₁ hL₀.le) hl₀.le
        _ ≤ _ := by rw [one_mul, pow_two]; exact mul_le_mul_of_nonneg_left hlL hL₀.le)
    have hsq : 16 ≤ L ^ 2 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hL 2
      norm_num at hh
      exact hh
    have hp : L ^ 2 ≤ L ^ 4 / 16 := by
      apply (le_div_iff₀ (by norm_num)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg L)]
    exact_mod_cast hYlog.trans (hp.trans hZlo)
  have hZH : Z ≤ H := by
    apply Nat.le_floor
    exact hZhi.trans ((hs 4 (by norm_num)).trans (exp_le_exp.mpr (by linarith)))
  have hHhi : (H : ℝ) ≤ exp (L / 16) := Nat.floor_le (by positivity)
  have hHexp : 2 ≤ exp (L / 16) := (hconst 2 (by linarith)).trans (exp_le_exp.mpr (by linarith))
  have hHlo : exp (L / 16) / 2 ≤ (H : ℝ) := floor_half hHexp
  have hDhi : (D : ℝ) ≤ exp (L / 12) := Nat.floor_le (by positivity)
  have hDpos : 0 < D := Nat.le_floor (n := 1) (by
    exact_mod_cast (one_le_exp (show 0 ≤ L / 12 by positivity)))
  have hHN : H ≤ Nat.sqrt N := by
    apply Nat.le_sqrt.mpr
    have h : (H : ℝ) ^ 2 ≤ (N : ℝ) := by
      rw [hNreal]
      exact (pow_le_exp_product (by positivity) hHhi 2).trans (exp_le_exp.mpr (by push_cast; linarith))
    exact_mod_cast (by simpa [pow_two] using h : ((H * H : ℕ) : ℝ) ≤ (N : ℝ))
  have hkOdd : Odd k := ⟨⌊L / (2500 * l)⌋₊, rfl⟩
  have hkhi : (k : ℝ) + 2 ≤ L / (1000 * l) := by
    have hf := Nat.floor_le (show 0 ≤ L / (2500 * l) by positivity)
    have hratio' : (20000 : ℝ) ≤ L / l := hratio
    dsimp [k]
    push_cast
    rw [show L / (2500 * l) = (L / l) / 2500 by ring] at hf ⊢
    rw [show L / (1000 * l) = (L / l) / 1000 by ring]
    linarith
  have hklow : 2 * (L / (2500 * l)) ≤ (k : ℝ) + 1 := by
    have hf := Nat.lt_floor_add_one (L / (2500 * l))
    dsimp [k]
    push_cast
    linarith
  have hkl : ((k : ℝ) + 2) * l ≤ L / 1000 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1000 * l)).mp hkhi
    nlinarith only [h]
  have hkL : (k : ℝ) + 2 ≤ L := by
    have hk := mul_le_mul_of_nonneg_left (show 1 ≤ l by linarith)
      (show (0 : ℝ) ≤ (k : ℝ) + 2 by positivity)
    nlinarith only [hk, hkl, hL₀]
  have hKhi : (K : ℝ) ≤ b * L ^ 2 * l := by
    have hh := Nat.floor_le (show 0 ≤ b * logScale N by
      change 0 ≤ b * (l * L ^ 2); positivity)
    simpa only [K, logScale, ← show log (N : ℝ) = L from rfl,
      ← show log L = l from rfl, mul_assoc, mul_comm, mul_left_comm] using hh
  have hKcube : (K : ℝ) ≤ L ^ 3 := hKhi.trans (by
    calc
      b * L ^ 2 * l ≤ 1 * L ^ 2 * l := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb₁ (sq_nonneg _)) hl₀.le
      _ ≤ _ := by rw [one_mul]; simpa [pow_succ] using mul_le_mul_of_nonneg_left hlL (sq_nonneg L))
  have hLevel : Z ^ (k + 1) * H ≤ D := by
    apply Nat.le_floor
    push_cast
    have hZexp : (Z : ℝ) ≤ exp (4 * l) := by
      exact hZhi.trans (by simpa [hLexp] using (exp_nat_mul l 4).ge)
    have hpow := pow_le_exp_product (Nat.cast_nonneg _) hZexp (k + 1)
    have hprod := exp_mul_bound (by positivity) hpow hHhi
    apply hprod.trans
    apply exp_le_exp.mpr
    push_cast
    nlinarith only [hkl, hl₀, hL₀]
  have hlocal' : 2 * K ≤ Y ^ 2 := by
    have hlower := pow_le_pow_left₀ (show 0 ≤ c * L * l / 2 by positivity) hYlo 2
    have h := (div_le_iff₀ (show 0 < c ^ 2 by positivity)).mp hlocal
    have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ L ^ 2 * l by positivity)
    have he : (2 : ℝ) * K ≤ (Y : ℝ) ^ 2 := by
      nlinarith only [hlower, hmul, mul_le_mul_of_nonneg_left hKhi (show 0 ≤ (2 : ℝ) by norm_num)]
    exact_mod_cast he
  have hμ : (K : ℝ) * primeTail Y Z ≤ lambdaBound := by
    have htail := prime_tail_bound hC (show 2 ≤ Y₀ by omega) hπ Z Y hYY
    have hden : c * L * l ^ 2 / 4 ≤ (Y : ℝ) * log (Y : ℝ) := by
      have h := mul_le_mul hYlo hlogY (by positivity) hYR.le
      nlinarith only [h]
    have hden₀ : 0 < c * L * l ^ 2 / 4 := by positivity
    calc
      _ ≤ (K : ℝ) * (4 * C / ((Y : ℝ) * log (Y : ℝ))) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ (b * L ^ 2 * l) * (4 * C / (c * L * l ^ 2 / 4)) := by
        exact mul_le_mul hKhi (div_le_div_of_nonneg_left (by positivity) hden₀ hden)
          (by positivity) (by positivity)
      _ = (16 * C * b / c) * (L / l) := by field_simp; ring
      _ ≤ lambdaBound := by simpa [lambdaBound, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
        using mul_le_mul_of_nonneg_right hsmallB (show 0 ≤ L / l by positivity)
  have htrunc : exp (4 * lambdaBound) / (2 : ℝ) ^ (k + 1) ≤ 1 / 4 := by
    have hpow : (2 : ℝ) ^ (k + 1) = exp (((k : ℝ) + 1) * log 2) := by
      calc
        (2 : ℝ) ^ (k + 1) = (exp (log 2)) ^ (k + 1) := by rw [exp_log (by norm_num)]
        _ = _ := by rw [← exp_nat_mul, Nat.cast_add, Nat.cast_one]
    rw [hpow, ← exp_sub]
    have hcoeff : 4 * lambdaBound - ((k : ℝ) + 1) * log 2 ≤ -2 * log 2 := by
      have hratio' : (20000 : ℝ) ≤ L / l := hratio
      rw [show L / (2500 * l) = (L / l) / 2500 by ring] at hklow
      have hc' : 2 + (4 / 100000 : ℝ) * (L / l) ≤ (k : ℝ) + 1 := by linarith
      have hh := mul_le_mul_of_nonneg_right hc' hlog2.le
      unfold lambdaBound
      nlinarith only [hh]
    exact (exp_le_exp.mpr hcoeff).trans (by
      rw [show -2 * log (2 : ℝ) = -(2 * log (2 : ℝ)) by ring, exp_neg,
        show 2 * log (2 : ℝ) = (2 : ℕ) * log (2 : ℝ) by norm_num,
        exp_nat_mul, exp_log (by norm_num)]
      norm_num)
  have hband' : (K : ℝ) * primeTail Z H ≤ 1 / 4 := by
    have hZ₀ : Y₀ ≤ Z := hYY.trans hYZ
    have hlogZ : 1 ≤ log (Z : ℝ) := by
      exact (show (1 : ℝ) ≤ l / 2 by linarith).trans
        (hlogY.trans (log_le_log hYR (by exact_mod_cast hYZ)))
    have hden : L ^ 4 / 16 ≤ (Z : ℝ) * log (Z : ℝ) :=
      hZlo.trans (le_mul_of_one_le_right (by positivity) hlogZ)
    have htail := prime_tail_bound hC (show 2 ≤ Y₀ by omega) hπ H Z hZ₀
    calc
      _ ≤ (K : ℝ) * (4 * C / ((Z : ℝ) * log (Z : ℝ))) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ (b * L ^ 2 * l) * (4 * C / (L ^ 4 / 16)) := by
        exact mul_le_mul hKhi (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
          (by positivity) (by positivity)
      _ ≤ (64 * C * b) / L := by
        have hform : (b * L ^ 2 * L) * (4 * C / (L ^ 4 / 16)) = (64 * C * b) / L := by
          field_simp [hL₀.ne'] <;> ring
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlL (show 0 ≤ b * L ^ 2 by positivity))
          (show 0 ≤ 4 * C / (L ^ 4 / 16) by positivity)).trans_eq hform
      _ ≤ _ := by
        apply (div_le_iff₀ hL₀).mpr
        linarith
  let t := ((Nat.primesLE Y).erase 2).card
  let ρ := presieveFraction Y
  let Λ := presieveError Y E
  have ht : (t : ℝ) ≤ 2 * C * c * L := by
    have hcount : (t : ℝ) ≤ Nat.primeCounting Y := by
      exact_mod_cast (show t ≤ Nat.primeCounting Y by
        rw [← Nat.primesLE_card_eq_primeCounting]
        exact card_le_card (erase_subset _ _))
    calc
      _ ≤ C * (Y : ℝ) / log (Y : ℝ) := hcount.trans (hπ Y hYY)
      _ ≤ C * (c * L * l) / (l / 2) := by
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYhi hC) (by linarith)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hlogY)
      _ = _ := by field_simp <;> ring
  have h6 : (6 : ℝ) ^ t ≤ exp (L / 1000) := by
    rw [← exp_log (show (0 : ℝ) < 6 by norm_num), ← exp_nat_mul]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right ht (log_nonneg (by norm_num : (1 : ℝ) ≤ 6))
    have hs' := mul_le_mul_of_nonneg_right hsmallC hL₀.le
    linarith [show 2 * C * c * L * log (6 : ℝ) = (2 * C * c * log 6) * L by ring]
  have h2t : (2 : ℝ) ^ t ≤ exp (L / 1000) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 6) _).trans h6
  have hρ₀ : 0 < ρ := by dsimp [ρ, presieveFraction]; positivity
  have hρ₁ : ρ ≤ 1 := by
    change ((2 : ℝ) ^ t)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hρlo : exp (-L / 1000) ≤ ρ := by
    rw [show -L / 1000 = -(L / 1000) by ring, exp_neg]
    change (exp (L / 1000))⁻¹ ≤ ((2 : ℝ) ^ t)⁻¹
    exact inv_anti₀ (by positivity) h2t
  have hE₃ : 3 ≤ E := (hconst 3 (by linarith)).trans (exp_le_exp.mpr (by linarith))
  have hΛ : Λ ≤ 2 * E := by
    have heq : ((2 * (2 : ℝ) ^ t + 1) * ρ) = 2 + ρ := by
      change (2 * (2 : ℝ) ^ t + 1) * ((2 : ℝ) ^ t)⁻¹ = 2 + ((2 : ℝ) ^ t)⁻¹
      field_simp
    change E + ((2 * (2 : ℝ) ^ t + 1) * ρ) ≤ 2 * E
    rw [heq]
    linarith
  have hΛ₀ : 0 ≤ Λ := by
    dsimp [Λ, presieveError, presieveFraction, E]
    positivity
  have hDterm : (((D + 1 : ℕ) : ℝ) * (D : ℝ) ^ 2) ≤ exp (251 * L / 1000) := by
    have hD1 : ((D + 1 : ℕ) : ℝ) ≤ exp (L / 12 + L / 1000) := by
      have h₁ : (D : ℝ) + 1 ≤ exp (L / 12) * 2 := by
        linarith [one_le_exp (show 0 ≤ L / 12 by positivity)]
      exact (by exact_mod_cast h₁ : ((D + 1 : ℕ) : ℝ) ≤ exp (L / 12) * 2).trans
        (exp_mul_bound (by positivity) le_rfl (hconst 2 (by linarith)))
    have hD2 := pow_le_exp_product (Nat.cast_nonneg _) hDhi 2
    exact (exp_mul_bound (by positivity) hD1 hD2).trans (exp_le_exp.mpr (by norm_num; linarith))
  have hNterm : ρ ^ 2 * (N : ℝ) * (2 * (2 : ℝ) ^ t * 3 ^ t) ≤ exp (1002 * L / 1000) := by
    have hp : ρ^2 * (N : ℝ) ≤ exp L := by
      rw [← hNreal]
      exact mul_le_of_le_one_left (by positivity) (by
        simpa using pow_le_pow_left₀ hρ₀.le hρ₁ 2)
    have hh : 2 * (2 : ℝ) ^ t * 3 ^ t ≤ exp (2 * L / 1000) := by
      rw [mul_assoc, ← mul_pow]
      norm_num
      exact (exp_mul_bound (by norm_num : (0 : ℝ) ≤ 2) (hconst 2 (by linarith)) h6).trans
        (exp_le_exp.mpr (by linarith))
    exact (exp_mul_bound (by positivity) hp hh).trans (exp_le_exp.mpr (by linarith))
  have hvar : (((D + 1 : ℕ) : ℝ) * (D : ℝ) ^ 2) *
      (ρ ^ 2 * N * (2 * (2 : ℝ) ^ t * 3 ^ t)) ≤ E ^ 2 := by
    have hp := exp_mul_bound (by positivity) hDterm hNterm
    refine hp.trans ?_
    change exp _ ≤ exp (3 * L / 4) ^ 2
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr (by norm_num; linarith)
  have hm : m ≤ (N : ℝ) / 4 * exp (-1) * ρ - Λ := by
    have hcoef : 0 ≤ (N : ℝ) / 4 * exp (-1) := by positivity
    have hh := mul_le_mul_of_nonneg_left hρlo hcoef
    have hbase : 2 * m ≤ (N : ℝ) / 4 * exp (-1) * exp (-L / 1000) := by
      have h0 := exp_mul_bound (by positivity : 0 ≤ 8 * exp (1 : ℝ))
        (hconst (8 * exp 1) (by nlinarith [exp_pos (1 : ℝ)])) (le_rfl : m ≤ exp (99 * L / 100))
      have h1 : 8 * exp 1 * m ≤ exp L * exp (-L / 1000) := by
        rw [← exp_add]
        exact h0.trans (exp_le_exp.mpr (by linarith))
      rw [hNreal, exp_neg]
      apply (le_of_mul_le_mul_right ?_ (show 0 < 4 * exp 1 by positivity))
      have he : (exp L / 4 * (exp 1)⁻¹ * exp (-L / 1000)) * (4 * exp 1) =
          exp L * exp (-L / 1000) := by field_simp <;> ring
      rw [he]
      nlinarith only [h1]
    have hΛm : Λ ≤ m := hΛ.trans (by
      exact (exp_mul_bound (by norm_num : (0 : ℝ) ≤ 2)
        (hconst 2 (by linarith)) (le_rfl : E ≤ exp (3 * L / 4))).trans
          (exp_le_exp.mpr (by linarith)))
    linarith [hbase.trans hh]
  have hKexp : (K : ℝ) ≤ exp (L / 1000) := hKcube.trans (hs 3 (by norm_num))
  have hKpow : (K : ℝ) ^ (k + 2) ≤ exp (3 * L / 1000) := by
    have ha : (K : ℝ) ≤ exp (3 * l) := hKcube.trans (by
      simpa [hLexp] using (exp_nat_mul l 3).ge)
    apply (pow_le_exp_product (by positivity) ha (k + 2)).trans
    apply exp_le_exp.mpr
    push_cast
    nlinarith only [hkl]
  have hZpow : ((Z + 1 : ℕ) : ℝ) ^ (k + 1) ≤ exp (5 * L / 1000) := by
    have hZexp : ((Z + 1 : ℕ) : ℝ) ≤ exp (5 * l) := by
      have hk : (Z : ℝ) + 1 ≤ L ^ 5 := by
        nlinarith only [hZhi, mul_le_mul_of_nonneg_right (show 2 ≤ L by linarith) (show 0 ≤ L ^ 4 by positivity),
          one_le_pow₀ (show 1 ≤ L by linarith) (n := 4)]
      exact (by exact_mod_cast hk : ((Z + 1 : ℕ) : ℝ) ≤ L ^ 5).trans
        (by simpa [hLexp] using (exp_nat_mul l 5).ge)
    apply (pow_le_exp_product (by positivity) hZexp (k + 1)).trans
    apply exp_le_exp.mpr
    push_cast
    nlinarith only [hkl, hl₀]
  have hH₁ : (H : ℝ) + 1 ≤ exp (64 * L / 1000) := by
    have h₁ : (H : ℝ) + 1 ≤ 2 * exp (L / 16) := by
      linarith [one_le_exp (show 0 ≤ L / 16 by positivity)]
    exact h₁.trans ((exp_mul_bound (by norm_num : (0 : ℝ) ≤ 2)
      (hconst 2 (by linarith)) (le_rfl : exp (L / 16) ≤ exp (L / 16))).trans
        (exp_le_exp.mpr (by linarith)))
  have hErr : ((H : ℝ) + 1) * ((2 * Λ) * (K : ℝ) ^ (k + 2) *
      (((k + 2 : ℕ) : ℝ) * ((Z + 1 : ℕ) : ℝ) ^ (k + 1))) ≤ exp (95 * L / 100) := by
    have hk₂ : ((k + 2 : ℕ) : ℝ) ≤ exp (L / 1000) := by
      exact (by exact_mod_cast hkL : ((k + 2 : ℕ) : ℝ) ≤ L).trans (by
        simpa using hs 1 (by norm_num))
    have hΛ' : 2 * Λ ≤ exp (751 * L / 1000) := by
      exact (show 2 * Λ ≤ 4 * E by linarith).trans
        ((exp_mul_bound (by norm_num : (0 : ℝ) ≤ 4) (hconst 4 (by linarith))
          (le_rfl : E ≤ exp (3 * L / 4))).trans (exp_le_exp.mpr (by linarith)))
    have h2Λ₀ : 0 ≤ 2 * Λ := mul_nonneg (by norm_num) hΛ₀
    have hpow₀ : 0 ≤ (2 * Λ) * (K : ℝ) ^ (k + 2) := mul_nonneg h2Λ₀ (by positivity)
    exact (exp_mul_bound (by positivity) hH₁
      (exp_mul_bound hpow₀ (exp_mul_bound h2Λ₀ hΛ' hKpow)
        (exp_mul_bound (by positivity) hk₂ hZpow))).trans (exp_le_exp.mpr (by linarith))
  have hTail : (K : ℝ) * ((N : ℝ) / H + (Nat.sqrt N : ℝ)) ≤ exp (95 * L / 100) := by
    have hdiv : (N : ℝ) / H ≤ 2 * exp (15 * L / 16) := by
      calc
        _ ≤ (N : ℝ) / (exp (L / 16) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hHlo
        _ = 2 * (exp L / exp (L / 16)) := by rw [hNreal]; ring
        _ = _ := by rw [← exp_sub]; congr 2; ring
    have hS : (Nat.sqrt N : ℝ) ≤ exp (15 * L / 16) := by
      have hh : ((Nat.sqrt N : ℝ) ^ 2) ≤ (N : ℝ) := by
        exact_mod_cast (show (Nat.sqrt N) ^ 2 ≤ N by simpa [pow_two] using Nat.sqrt_le N)
      have hp : (Nat.sqrt N : ℝ) ≤ exp (L / 2) := by
        have he : exp (L / 2) ^ 2 = (N : ℝ) := by
          rw [← exp_nat_mul, hNreal]; congr 1; norm_num; ring
        apply (sq_le_sq₀ (by positivity) (by positivity)).mp
        rw [he]
        exact hh
      exact hp.trans (exp_le_exp.mpr (by linarith))
    have hh : (N : ℝ) / H + (Nat.sqrt N : ℝ) ≤ exp (15 * L / 16 + L / 1000) :=
      (show (N : ℝ) / H + (Nat.sqrt N : ℝ) ≤ exp (15 * L / 16) * 3 by linarith).trans
        (exp_mul_bound (by positivity) le_rfl (hconst 3 (by linarith)))
    exact (exp_mul_bound (by positivity) hKexp hh).trans (exp_le_exp.mpr (by linarith))
  have hbudget : (K : ℝ) +
      ((H : ℝ) + 1) * ((2 * Λ) * (K : ℝ) ^ (k + 2) *
        (((k + 2 : ℕ) : ℝ) * ((Z + 1 : ℕ) : ℝ) ^ (k + 1))) +
      (K : ℝ) * ((N : ℝ) / H + (Nat.sqrt N : ℝ)) < m * (exp (-2 * lambdaBound) / 3) := by
    have hK' := hKexp.trans (exp_le_exp.mpr (by linarith : L / 1000 ≤ 95 * L / 100))
    have hsum := add_le_add (add_le_add hK' hErr) hTail
    have hsum' : exp (95 * L / 100) + exp (95 * L / 100) + exp (95 * L / 100) <
        m * (exp (-2 * lambdaBound) / 3) := by
      have hlambdaBound : lambdaBound ≤ L / 100000 := by
        have hl' : L / l ≤ L := (div_le_iff₀ hl₀).mpr (le_mul_of_one_le_right hL₀.le (by linarith))
        unfold lambdaBound
        exact div_le_div_of_nonneg_right
          ((mul_le_of_le_one_left (by positivity) hlog2₁).trans hl') (by norm_num)
      have hsum9 := exp_mul_bound (by norm_num : (0 : ℝ) ≤ 9) (hconst 9 (by linarith))
        (le_rfl : exp (95 * L / 100) ≤ exp (95 * L / 100))
      have hh : 9 * exp (95 * L / 100) < exp (99 * L / 100 + -2 * lambdaBound) :=
        hsum9.trans_lt (exp_lt_exp.mpr (by linarith))
      rw [exp_add] at hh
      dsimp [m]
      linarith
    exact hsum.trans_lt hsum'
  exact ⟨{
    y := Y, z := Z, H := H, D := D, k := k, K := K, E := E, lambdaBound := lambdaBound, m := m,
    hy := hY₃, hyz := hYZ, hzH := hZH, hHN := hHN, hD := hDpos, hk := hkOdd,
    hLevel := hLevel, hE := (exp_pos _).le, hvar := hvar, hmass := ⟨by positivity, hm⟩,
    hlocal := hlocal', hlam := hμ, htrunc := htrunc, hband := hband', hbudget := hbudget
  }, rfl⟩

theorem chebyshev_natural_bound :
    ∃ Y₀ ≥ 3, ∀ n ≥ Y₀,
      (Nat.primeCounting n : ℝ) ≤ (log 4 + 1) * n / log n := by
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hev
  refine ⟨max 3 Y, le_max_left _ _, fun n hn => ?_⟩
  simpa using hY n ((le_max_right _ _).trans hn)

set_option maxHeartbeats 1500000 in
theorem asymptotic_growth_inputs (Y₀ : ℕ) {c b C : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      let L := log (N : ℝ)
      let l := log L
      4 ≤ L ∧ 10 ≤ l ∧ 20000 ≤ L / l ∧ (Y₀ : ℝ) ≤ c * L * l / 2 ∧
        -2 * log (c / 2) ≤ l ∧ 8 * b / c ^ 2 ≤ l ∧
        32 * exp 1 * L ^ 8 ≤ exp (L / 1000) ∧ 256 * C * b ≤ L := by
  let L (N : ℕ) := log (N : ℝ)
  let l (N : ℕ) := log (L N)
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp hcast
  have hl : Tendsto l atTop atTop := tendsto_log_atTop.comp hL
  have hlogratio : ∀ᶠ N in atTop, ‖l N‖ ≤ (1 / 20000 : ℝ) * ‖L N‖ :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hL).bound (by norm_num)
  have hrpow : ∀ᶠ N : ℕ in atTop,
      ‖(L N) ^ (8 : ℝ)‖ ≤ (1 / (32 * exp 1) : ℝ) * ‖(N : ℝ) ^ (1 / 1000 : ℝ)‖ :=
    ((isLittleO_log_rpow_rpow_atTop (s := 1 / 1000) 8 (by norm_num)).comp_tendsto hcast).bound
      (by positivity)
  have hprod : Tendsto (fun N : ℕ => c * L N * l N) atTop atTop :=
    (hL.const_mul_atTop hc).atTop_mul_atTop₀ hl
  filter_upwards [hL.eventually_ge_atTop 4, hl.eventually_ge_atTop 10, hlogratio,
    hprod.eventually_ge_atTop (2 * Y₀), hl.eventually_ge_atTop (-2 * log (c / 2)),
    hl.eventually_ge_atTop (8 * b / c ^ 2), hrpow,
    hL.eventually_ge_atTop (256 * C * b), eventually_ge_atTop 1]
    with N hNL hNl hrat hY h₁ h₂ henv h₃ hN
  have hLpos : 0 < L N := by linarith
  have hlpos : 0 < l N := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : (20000 : ℝ) ≤ L N / l N := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlpos.le, abs_of_nonneg hLpos.le] at hrat
    exact (le_div_iff₀ hlpos).mpr (by linarith)
  have henv' : 32 * exp 1 * (L N) ^ 8 ≤ exp (L N / 1000) := by
    have henv'' : (L N) ^ 8 ≤ (1 / (32 * exp 1) : ℝ) * exp (L N / 1000) := by
      have h₁ : ‖(L N) ^ (8 : ℝ)‖ = (L N) ^ 8 := by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
          abs_of_nonneg (pow_nonneg hLpos.le 8)]
      have h₂ : ‖(N : ℝ) ^ (1 / 1000 : ℝ)‖ = exp (L N / 1000) := by
        rw [Real.rpow_def_of_pos hNpos, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        congr 1
        simp only [L]
        ring
      rwa [h₁, h₂] at henv
    have hdiv : (L N) ^ 8 ≤ exp (L N / 1000) / (32 * exp 1) := by
      simpa [div_eq_mul_inv, mul_comm] using henv''
    have hmul := (le_div_iff₀ (show 0 < 32 * exp 1 by positivity)).mp hdiv
    simpa [mul_comm] using hmul
  exact ⟨hNL, hNl, hr, by linarith, h₁, h₂, henv', h₃⟩

theorem exact_by_sieve_parameters : type_of% @Erdos1109.erdos_1109.variants.konyagin_lower := by
  let C := log 4 + 1
  let c : ℝ := 1 / (1 + 2000 * C * log 6)
  let b : ℝ := c * log 2 / (1600000 * (C + 1))
  have hC : 0 ≤ C := by dsimp [C]; linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hlog6 : 0 ≤ log (6 : ℝ) := log_nonneg (by norm_num)
  have hcDen : 1 ≤ 1 + 2000 * C * log 6 := by
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) hC) hlog6]
  have hc : 0 < c := div_pos (by norm_num) (by linarith)
  have hc₁ : c ≤ 1 := (div_le_one (by linarith)).mpr hcDen
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlog2₁ : log 2 ≤ 1 := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hbDen : 1 ≤ 1600000 * (C + 1) := by linarith
  have hb : 0 < b := div_pos (mul_pos hc hlog2) (by linarith)
  have hb₁ : b ≤ 1 := (div_le_one (by linarith : 0 < 1600000 * (C + 1))).mpr
    ((mul_le_mul hc₁ hlog2₁ hlog2.le (by norm_num)).trans (by simpa using hbDen))
  have hsmallC : 2 * C * c * log 6 ≤ 1 / 1000 := by
    calc
      _ = (2 * C * log 6) / (1 + 2000 * C * log 6) := by dsimp [c]; ring
      _ ≤ _ := (div_le_iff₀ (by linarith : 0 < 1 + 2000 * C * log 6)).mpr (by ring_nf; linarith)
  have hsmallB : 16 * C * b / c ≤ log 2 / 100000 := by
    calc
      _ = (log 2 / 100000) * (C / (C + 1)) := by
        dsimp [b]
        have hC₁ : C + 1 ≠ 0 := by linarith
        field_simp [hc.ne', hC₁]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  obtain ⟨Y₀, hY₀, hπ⟩ := chebyshev_natural_bound
  let K (N : ℕ) := ⌊b * logScale N⌋₊
  refine exact_of_eventual_card (K := K) (show 0 < b / 2 by positivity) ?_ ?_
  · filter_upwards [scale_tendsto.eventually_ge_atTop (2 / b)] with N hN
    have h : 2 ≤ b * logScale N := by simpa [mul_comm] using (div_le_iff₀ hb).mp hN
    have h' := floor_half h
    change b / 2 * logScale N ≤ (K N : ℝ)
    simpa [K, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h'
  · filter_upwards [asymptotic_growth_inputs Y₀ (C := C) (b := b) hc, eventually_ge_atTop 1] with N hn hN
    obtain ⟨par, hpar⟩ := numeric_parameters N Y₀ (by omega) hY₀ hC hc hc₁ hb hb₁ hsmallC hsmallB hπ hn
    change ⌊b * logScale N⌋₊ ≤ Erdos1109.f N
    rw [← hpar]
    exact finite_certificate_bound N par

end SquarefreeSums

theorem OMA.solution : type_of% @Erdos1109.erdos_1109.variants.konyagin_lower := by
  exact SquarefreeSums.exact_by_sieve_parameters
