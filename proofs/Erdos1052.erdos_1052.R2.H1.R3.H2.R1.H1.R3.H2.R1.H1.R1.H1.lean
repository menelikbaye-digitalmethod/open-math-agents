import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.PrimeCounting

/-! A finite weighted sieve estimate on a dyadic interval. Even inclusion–exclusion
bounds the weight. The Chinese remainder theorem gives the density of each intersection
of local events, and one incomplete period bounds the counting error. -/

open Finset

namespace OMA.Bonferroni

private def degree (S : Finset ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ T ∈ S.powersetCard k, ∏ x ∈ T, f x

private def partialSum (S : Finset ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ range (m + 1), degree S f k

private theorem degree_insert {a : ℕ} {S : Finset ℕ} (ha : a ∉ S) (f : ℕ → ℝ) (k : ℕ) :
    degree (insert a S) f (k + 1) = degree S f (k + 1) + f a * degree S f k := by
  have hnot {T : Finset ℕ} (hT : T ∈ S.powersetCard k) : a ∉ T :=
    fun h => ha ((mem_powersetCard.mp hT).1 h)
  have disj : Disjoint (S.powersetCard (k + 1)) ((S.powersetCard k).image (insert a)) := by
    refine disjoint_left.mpr fun U hU h => ?_
    obtain ⟨T, _, rfl⟩ := mem_image.mp h
    exact ha ((mem_powersetCard.mp hU).1 (mem_insert_self _ _))
  have inj : Set.InjOn (insert a) (S.powersetCard k : Set (Finset ℕ)) := by
    intro T hT U hU h
    have he := congrArg (fun V : Finset ℕ => V.erase a) h
    rwa [erase_insert (hnot hT), erase_insert (hnot hU)] at he
  unfold degree
  rw [powersetCard_succ_insert ha, sum_union disj, sum_image inj, mul_sum]
  congr 1
  exact sum_congr rfl fun T hT => prod_insert (hnot hT)

private theorem partial_insert {a : ℕ} {S : Finset ℕ} (ha : a ∉ S) (f : ℕ → ℝ) (m : ℕ) :
    partialSum (insert a S) f (m + 1) = partialSum S f (m + 1) + f a * partialSum S f m := by
  calc
    partialSum (insert a S) f (m + 1) =
        (∑ k ∈ range (m + 1), degree (insert a S) f (k + 1)) + 1 := by
      unfold partialSum
      rw [sum_range_succ']
      simp [degree]
    _ = (∑ k ∈ range (m + 1), (degree S f (k + 1) + f a * degree S f k)) + 1 := by
      congr 1
      exact sum_congr rfl fun k _ => degree_insert ha f k
    _ = partialSum S f (m + 1) + f a * partialSum S f m := by
      have hs : (∑ k ∈ range (m + 1), degree S f (k + 1)) + 1 = partialSum S f (m + 1) := by
        conv_rhs =>
          unfold partialSum
          rw [sum_range_succ']
        simp [degree]
      rw [sum_add_distrib, ← mul_sum, add_right_comm, hs]
      rfl

private theorem partial_bounds (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 1) : ∀ m,
    (Even m → (∏ x ∈ S, (1 - w x)) ≤ partialSum S (fun x => -w x) m) ∧
    (Odd m → partialSum S (fun x => -w x) m ≤ ∏ x ∈ S, (1 - w x)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro m
    have he : partialSum ∅ (fun x => -w x) m = 1 := by
      induction m with
      | zero => simp [partialSum, degree]
      | succ m ih =>
        unfold partialSum
        rw [sum_range_succ]
        change partialSum ∅ (fun x => -w x) m + degree ∅ (fun x => -w x) (m + 1) = 1
        have hEmpty : (∅ : Finset ℕ).powersetCard (m + 1) = ∅ := powersetCard_eq_empty.mpr (by simp)
        simp [ih, degree, hEmpty]
    simp [he]
  | insert a S ha ih =>
    have hs : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 1 := fun x hx => hw x (mem_insert_of_mem hx)
    have hwa := (hw a (mem_insert_self _ _)).1
    intro m
    cases m with
    | zero =>
      have hp : (∏ x ∈ insert a S, (1 - w x)) ≤ 1 :=
        Finset.prod_le_one (fun x hx => sub_nonneg.mpr (hw x hx).2) (fun x hx => sub_le_self _ (hw x hx).1)
      simpa [partialSum, degree] using hp
    | succ m =>
      rw [partial_insert ha, prod_insert ha]
      constructor
      · intro hm
        have hprev := (ih hs m).2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hm))
        have hnow := (ih hs (m + 1)).1 hm
        have hmul := mul_le_mul_of_nonneg_left hprev hwa
        nlinarith only [hnow, hmul]
      · intro hm
        have hprev := (ih hs m).1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hm))
        have hnow := (ih hs (m + 1)).2 hm
        have hmul := mul_le_mul_of_nonneg_left hprev hwa
        nlinarith only [hnow, hmul]

/-- For weights between zero and one, the even truncation overestimates the product by no
more than the unsigned coefficient of the next degree. -/
theorem truncation (S : Finset ℕ) (w : ℕ → ℝ) (m : ℕ) (hm : Even m)
    (hw : ∀ q ∈ S, 0 ≤ w q ∧ w q ≤ 1) :
    (∏ q ∈ S, (1 - w q)) ≤ (∑ k ∈ range (m + 1), ∑ T ∈ S.powersetCard k, ∏ q ∈ T, -w q) ∧
    (∑ k ∈ range (m + 1), ∑ T ∈ S.powersetCard k, ∏ q ∈ T, -w q) ≤
      (∏ q ∈ S, (1 - w q)) + (∑ T ∈ S.powersetCard (m + 1), ∏ q ∈ T, w q) := by
  have hod : Odd (m + 1) := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hm)
  have hcoef : degree S (fun x => -w x) (m + 1) = -degree S w (m + 1) := by
    unfold degree
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun T hT => ?_
    rw [prod_neg, (mem_powersetCard.mp hT).2, hod.neg_one_pow, neg_one_mul]
  have hnext : partialSum S (fun x => -w x) (m + 1) =
      partialSum S (fun x => -w x) m - degree S w (m + 1) := by
    unfold partialSum
    rw [sum_range_succ, hcoef, sub_eq_add_neg]
  refine ⟨(partial_bounds S w hw m).1 hm, ?_⟩
  have hlo := (partial_bounds S w hw (m + 1)).2 hod
  rw [hnext] at hlo
  exact sub_le_iff_le_add.mp hlo

end OMA.Bonferroni

namespace OMA.Bonferroni

open scoped BigOperators

private theorem elementary_le_power (S : Finset ℕ) (w : ℕ → ℝ) (k : ℕ)
    (hw : ∀ q ∈ S, 0 ≤ w q) :
    ∑ T ∈ S.powersetCard k, ∏ q ∈ T, w q ≤
      (∑ q ∈ S, w q)^k / k.factorial := by
  classical
  let indicator (T : Finset ℕ) (q : ℕ) : ℕ := if q ∈ T then 1 else 0
  have indicator_sum {T : Finset ℕ} (hTS : T ⊆ S) :
      ∑ q ∈ S, indicator T q = T.card := by
    have hh : S.filter (· ∈ T) = T := by
      ext q
      exact ⟨fun hq => (Finset.mem_filter.mp hq).2,
        fun hq => Finset.mem_filter.mpr ⟨hTS hq, hq⟩⟩
    simpa [indicator, hh] using
      (Finset.sum_filter (s := S) (fun q => q ∈ T) (fun _ => (1:ℕ))).symm
  have indicator_inj : Function.Injective indicator := by
    intro T U h
    ext q
    have hq : indicator T q = indicator U q := congrFun h q
    by_cases h1 : q ∈ T <;> by_cases h2 : q ∈ U <;> simp_all [indicator]
  let term (f : ℕ → ℕ) : ℝ :=
    (Nat.multinomial S f : ℝ) * ∏ q ∈ S, w q ^ f q
  have hle : (∑ T ∈ S.powersetCard k, (k.factorial : ℝ) * ∏ q ∈ T, w q) ≤
      ∑ f ∈ S.piAntidiag k, term f := by
    calc
      _ = ∑ f ∈ (S.powersetCard k).image indicator, term f := by
        rw [Finset.sum_image indicator_inj.injOn]
        apply Finset.sum_congr rfl
        intro T hT
        obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
        have hm : Nat.multinomial S (indicator T) = k.factorial := by
          have H := Nat.multinomial_spec S (indicator T)
          have e : ∏ q ∈ S, (indicator T q).factorial = 1 := by
            apply Finset.prod_eq_one
            intro q _
            by_cases hq : q ∈ T <;> simp [indicator, hq]
          rw [e, one_mul, indicator_sum hTS, hTc] at H
          exact H
        have hp : ∏ q ∈ S, w q ^ indicator T q = ∏ q ∈ T, w q := by
          rw [← Finset.prod_subset hTS (fun q _ hq => by simp [indicator, hq])]
          apply Finset.prod_congr rfl
          intro q hq
          simp [indicator, hq]
        simp only [term, hm, hp]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro f hf
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hf
          obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
          apply Finset.mem_piAntidiag.mpr
          refine ⟨(indicator_sum hTS).trans hTc, ?_⟩
          intro q hq
          by_contra hn
          have hnT : q ∉ T := fun ht => hn (hTS ht)
          exact hq (by simp [indicator, hnT])
        · intro f _ _
          exact mul_nonneg (Nat.cast_nonneg _) <|
            Finset.prod_nonneg fun q hq => pow_nonneg (hw q hq) _
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mpr
  rw [mul_comm, Finset.mul_sum, Finset.sum_pow_eq_sum_piAntidiag]
  exact hle

private theorem sum_event_product (I T : Finset ℕ) (event : ℕ → ℕ → Prop)
    [DecidableRel event] :
    (∑ n ∈ I, ∏ q ∈ T, -(if event q n then (3/4 : ℝ) else 0)) =
      (-(3/4 : ℝ)) ^ T.card * ((I.filter fun n => ∀ q ∈ T, event q n).card : ℝ) := by
  classical
  have hp (n : ℕ) :
      (∏ q ∈ T, -(if event q n then (3/4 : ℝ) else 0)) =
        if ∀ q ∈ T, event q n then (-(3/4 : ℝ)) ^ T.card else 0 := by
    by_cases h : ∀ q ∈ T, event q n
    · rw [if_pos h]
      calc
        _ = ∏ _q ∈ T, (-(3/4 : ℝ)) := by
          apply Finset.prod_congr rfl
          intro q hq
          rw [if_pos (h q hq)]
        _ = _ := by simp
    · rw [if_neg h]
      push Not at h
      obtain ⟨q, hq, hnq⟩ := h
      apply Finset.prod_eq_zero hq
      simp [hnq]
  simp_rw [hp]
  rw [← Finset.sum_filter]
  simp [mul_comm]

private theorem pointwise_weight (S : Finset ℕ) (event : ℕ → ℕ → Prop)
    [DecidableRel event] (n : ℕ) :
    (∏ q ∈ S, (1 - (if event q n then (3/4 : ℝ) else 0))) =
      1 / (4:ℝ)^((S.filter fun q => event q n).card) := by
  classical
  calc
    _ = ∏ q ∈ S, if event q n then (1 / 4 : ℝ) else 1 := by
      refine Finset.prod_congr rfl ?_
      intro q _
      by_cases h : event q n <;> norm_num [h]
    _ = ∏ _q ∈ S.filter (fun q => event q n), (1 / 4 : ℝ) := by
      rw [Finset.prod_filter]
    _ = _ := by simp

private theorem abs_coeff_le_one (k : ℕ) : |(-(3/4:ℝ))^k| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (by norm_num)

private theorem signed_term_le (I T : Finset ℕ) (event : ℕ → ℕ → Prop)
    [DecidableRel event] (L : ℕ) (ρ : ℕ → ℝ) (M : ℝ)
    (h : |((I.filter fun n => ∀ q ∈ T, event q n).card : ℝ) -
      L * ∏ q ∈ T, ρ q| ≤ M) :
    (∑ n ∈ I, ∏ q ∈ T, -(if event q n then (3/4 : ℝ) else 0)) ≤
      L * (∏ q ∈ T, -((3/4:ℝ) * ρ q)) + M := by
  classical
  rw [sum_event_product]
  have hprod : (-(3/4:ℝ)) ^ T.card * (∏ q ∈ T, ρ q) =
      ∏ q ∈ T, -((3/4:ℝ) * ρ q) := by
    rw [Finset.pow_card_mul_prod]
    simp only [neg_mul]
  have E : |(-(3/4:ℝ))^T.card * (((I.filter fun n => ∀ q ∈ T, event q n).card : ℝ) -
          L * (∏ q ∈ T, ρ q))| ≤ M := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_coeff_le_one _)).trans h
  have D := (le_abs_self _).trans E
  rw [mul_sub] at D
  rw [show (-(3/4:ℝ)) ^ T.card * ((L:ℝ) * ∏ q ∈ T, ρ q) =
      L * ((-(3/4:ℝ)) ^ T.card * ∏ q ∈ T, ρ q) by ring, hprod] at D
  linarith

private theorem error_bound (S : Finset ℕ) (Y m : ℕ) (hY : 1 ≤ Y) (hcard : S.card ≤ Y) :
    (∑ k ∈ Finset.range (m+1), ∑ T ∈ S.powersetCard k, (Y:ℝ)^(2*T.card)) ≤
      (m+1:ℕ) * (Y:ℝ)^(3*m) := by
  have hY' : (1:ℝ) ≤ Y := by exact_mod_cast hY
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1), (Y:ℝ)^(3*m) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
      have hC : ((S.powersetCard k).card : ℝ) ≤ (Y:ℝ)^k := by
        exact_mod_cast ((Finset.card_powersetCard k S).le.trans
          ((Nat.choose_le_pow S.card k).trans (Nat.pow_le_pow_left hcard k)))
      calc
        _ = ((S.powersetCard k).card : ℝ) * (Y:ℝ)^(2*k) := by
          calc
            _ = ∑ _T ∈ S.powersetCard k, (Y:ℝ)^(2*k) :=
              Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]
            _ = _ := by simp
        _ ≤ (Y:ℝ)^k * (Y:ℝ)^(2*k) := mul_le_mul_of_nonneg_right hC (by positivity)
        _ = (Y:ℝ)^(3*k) := by rw [← pow_add, show k + 2*k = 3*k by omega]
        _ ≤ _ := pow_le_pow_right₀ hY' (by omega)
    _ = _ := by simp [Nat.cast_add, mul_comm]

theorem assemble (I S : Finset ℕ) (event : ℕ → ℕ → Prop)
    [DecidableRel event] (L Y m : ℕ) (ρ : ℕ → ℝ)
    (hY : 1 ≤ Y) (hcard : S.card ≤ Y)
    (hρ : ∀ q ∈ S, 0 ≤ ρ q ∧ ρ q ≤ 1)
    (hCount : ∀ T ⊆ S, |((I.filter fun n => ∀ q ∈ T, event q n).card : ℝ) -
      L * ∏ q ∈ T, ρ q| ≤ (Y:ℝ)^(2*T.card))
    (hTrunc : ∀ w : ℕ → ℝ, (∀ q ∈ S, 0 ≤ w q ∧ w q ≤ 1) →
      (∏ q ∈ S, (1-w q)) ≤ (∑ k ∈ Finset.range (m+1), ∑ T ∈ S.powersetCard k,
        ∏ q ∈ T, -w q) ∧
      (∑ k ∈ Finset.range (m+1), ∑ T ∈ S.powersetCard k, ∏ q ∈ T, -w q) ≤
        (∏ q ∈ S, (1-w q)) + ∑ T ∈ S.powersetCard (m+1), ∏ q ∈ T,w q) :
    (∑ n ∈ I, 1 / (4:ℝ)^((S.filter fun q => event q n).card)) ≤
      L * ((∏ q ∈ S, (1-(3/4:ℝ)*ρ q)) +
        (∑ q ∈ S, (3/4:ℝ)*ρ q)^(m+1)/(m+1).factorial) +
      (m+1:ℕ) * (Y:ℝ)^(3*m) := by
  classical
  let u (q : ℕ) := (3/4:ℝ)*ρ q
  have hU (q : ℕ) (hq : q ∈ S) : 0 ≤ u q ∧ u q ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := hρ q hq
    constructor
    · dsimp [u]
      positivity
    · dsimp [u]
      linarith
  let a (n q : ℕ) := if event q n then (3/4:ℝ) else 0
  have hA (n q : ℕ) (_ : q ∈ S) : 0 ≤ a n q ∧ a n q ≤ 1 := by
    by_cases h : event q n <;> norm_num [a, h]
  let index := Finset.range (m+1)
  calc
    _ ≤ ∑ n ∈ I, ∑ k ∈ index, ∑ T ∈ S.powersetCard k, ∏ q ∈ T, -a n q := by
      apply Finset.sum_le_sum
      intro n _
      rw [← pointwise_weight S event n]
      exact (hTrunc (a n) (hA n)).1
    _ = ∑ k ∈ index, ∑ T ∈ S.powersetCard k, ∑ n ∈ I, ∏ q ∈ T, -a n q := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ ≤ ∑ k ∈ index, ∑ T ∈ S.powersetCard k,
        ((L * ∏ q ∈ T, -u q) + (Y:ℝ)^(2*T.card)) := by
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro T hT
      have hTS := (Finset.mem_powersetCard.mp hT).1
      exact signed_term_le I T event L ρ _ (hCount T hTS)
    _ = L * (∑ k ∈ index, ∑ T ∈ S.powersetCard k, ∏ q ∈ T, -u q) +
        ∑ k ∈ index, ∑ T ∈ S.powersetCard k, (Y:ℝ)^(2*T.card) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      apply add_le_add _ (error_bound S Y m hY hcard)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hTrunc u hU).2.trans
        (add_le_add (le_refl _) (elementary_le_power S u (m+1) fun q hq => (hU q hq).1))

end OMA.Bonferroni

namespace OMA.Bonferroni

open scoped BigOperators Classical

def good (q n : ℕ) : Prop := q ∣ n ∨ (q ∣ n + 1 ∧ ¬ q ^ 2 ∣ n + 1)

noncomputable def jointCount (T : Finset ℕ) (N L : ℕ) : ℕ :=
  ((Finset.Ico N (N + L)).filter (fun n => ∀ q ∈ T, good q n)).card

private theorem good_mod {q n m : ℕ} (h : n ≡ m [MOD q ^ 2]) : good q n ↔ good q m := by
  have hq : q ∣ q ^ 2 := dvd_pow_self _ (by decide)
  have e := h.of_dvd hq
  have f := e.add_right 1
  have g := h.add_right 1
  unfold Nat.ModEq at e f g
  simp only [good, Nat.dvd_iff_mod_eq_zero, e, f, g]

private theorem localCount (q : ℕ) (hq : 3 ≤ q) : Nat.count (good q) (q ^ 2) = 2 * q - 1 := by
  let A := (Finset.range q).image (fun k => q * k)
  let B := (Finset.range (q - 1)).image (fun k => q * (k + 1) - 1)
  have hpos : 0 < q := by omega
  have memA (n : ℕ) : n ∈ A ↔ n < q ^ 2 ∧ q ∣ n := by
    constructor
    · rintro h
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      exact ⟨by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hk) hpos, ⟨k, rfl⟩⟩
    · rintro ⟨hn, k, rfl⟩
      rw [pow_two] at hn
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hn), rfl⟩
  have memB (n : ℕ) : n ∈ B ↔ n < q ^ 2 ∧ q ∣ n + 1 ∧ ¬ q ^ 2 ∣ n + 1 := by
    constructor
    · rintro h
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
      have hkp : k + 1 < q := by have := Finset.mem_range.mp hk; omega
      have hp : 0 < q * (k + 1) := Nat.mul_pos hpos (by omega)
      have hlt : q * (k + 1) < q ^ 2 := by
        rw [pow_two]
        exact Nat.mul_lt_mul_of_pos_left hkp hpos
      have he : q * (k + 1) - 1 + 1 = q * (k + 1) := by omega
      rw [he]
      exact ⟨by omega, ⟨k + 1, rfl⟩, fun H => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hp H)⟩
    · rintro ⟨hn, ⟨k, hk⟩, hd⟩
      have hlt : n + 1 < q ^ 2 := by
        by_contra! h
        have he : n + 1 = q ^ 2 := by omega
        exact hd (he ▸ dvd_refl _)
      have hkp : 0 < k := by
        by_contra! h
        simp [show k = 0 by omega] at hk
      have hsmall : k < q := by
        rw [hk, pow_two] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [show k - 1 + 1 = k by omega, ← hk]
      omega
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun n ha hb => by
    have h := Nat.dvd_one.mp ((Nat.dvd_add_right (memA n |>.mp ha).2).mp (memB n |>.mp hb).2.1)
    omega
  have cardA : A.card = q := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro x _ y _ e
    exact Nat.eq_of_mul_eq_mul_left hpos e
  have cardB : B.card = q - 1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro x _ y _ e
    have hx : 0 < q * (x + 1) := Nat.mul_pos hpos (by omega)
    have hy : 0 < q * (y + 1) := Nat.mul_pos hpos (by omega)
    change q * (x + 1) - 1 = q * (y + 1) - 1 at e
    have he : x + 1 = y + 1 := Nat.eq_of_mul_eq_mul_left hpos (by omega)
    omega
  have heq : (Finset.range (q ^ 2)).filter (good q) = A ∪ B := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, memA, memB, good]
    tauto
  rw [Nat.count_eq_card_filter_range, heq, Finset.card_union_of_disjoint hAB, cardA, cardB]
  omega

private theorem periodCount (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 3 ≤ q) :
    Nat.count (fun n => ∀ q ∈ T, good q n) (∏ q ∈ T, q ^ 2) = ∏ q ∈ T, (2 * q - 1) := by
  let M := ∏ q ∈ T, q ^ 2
  let A := {n : ℕ // n < M ∧ ∀ q ∈ T, good q n}
  let B (q : T) := {n : ℕ // n < (q : ℕ) ^ 2 ∧ good q n}
  let instA : Fintype A := Nat.CountSet.fintype _ _
  let instB (q : T) : Fintype (B q) := Nat.CountSet.fintype _ _
  have hpos (q : ℕ) (hq : q ∈ T) : 0 < q ^ 2 := pow_pos (hT q hq).1.pos _
  have hc : Set.Pairwise (↑T : Set ℕ) (fun a b => Nat.Coprime (a ^ 2) (b ^ 2)) := fun a ha b hb hab =>
    ((Nat.coprime_primes (hT a ha).1 (hT b hb).1).mpr hab).pow_left 2 |>.pow_right 2
  let f : A → ∀ q : T, B q := fun n q =>
    ⟨n.val % ((q : ℕ) ^ 2), Nat.mod_lt _ (hpos q q.property),
      good_mod (Nat.mod_mod _ _) |>.mpr (n.property.2 q q.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro n m e
      apply Subtype.ext
      have hl : T.toList.Pairwise (fun a b => Nat.Coprime (a ^ 2) (b ^ 2)) :=
        T.nodup_toList.pairwise_of_forall_ne fun a ha b hb hab =>
          hc (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hab
      have h : n.val ≡ m.val [MOD M] := by
        change n.val ≡ m.val [MOD ∏ q ∈ T, q ^ 2]
        rw [← Finset.prod_map_toList T (fun q : ℕ => q ^ 2)]
        apply (Nat.modEq_list_map_prod_iff hl).mpr
        intro q hq
        exact congrArg (fun g : ∀ q : T, B q => (g ⟨q, Finset.mem_toList.mp hq⟩).val) e
      unfold Nat.ModEq at h
      rwa [Nat.mod_eq_of_lt n.property.1, Nat.mod_eq_of_lt m.property.1] at h
    · intro g
      let a (q : ℕ) : ℕ := if h : q ∈ T then (g ⟨q, h⟩).val else 0
      let n := Nat.chineseRemainderOfFinset a (fun q => q ^ 2) T (fun q hq => (hpos q hq).ne') hc
      have hn : n.val < M := Nat.chineseRemainderOfFinset_lt_prod a (fun q => q ^ 2)
        (fun q hq => (hpos q hq).ne') hc
      have hm (q : T) : n.val ≡ (g q).val [MOD (q : ℕ) ^ 2] := by
        simpa [a, q.property] using n.property q q.property
      let x : A := ⟨n.val, hn, fun q hq => (good_mod (hm ⟨q, hq⟩)).mpr (g ⟨q, hq⟩).property.2⟩
      refine ⟨x, funext fun q => Subtype.ext ?_⟩
      change n.val % ((q : ℕ) ^ 2) = (g q).val
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (g q).property.1] using hm q
  calc
    _ = Fintype.card A := Nat.count_eq_card_fintype _ _
    _ = Fintype.card (∀ q : T, B q) := Fintype.card_of_bijective hf
    _ = ∏ q : T, (2 * (q : ℕ) - 1) := by
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro q _
      rw [show Fintype.card (B q) = Nat.count (good q) ((q : ℕ) ^ 2) from (Nat.count_eq_card_fintype _ _).symm]
      exact localCount q (hT q q.property).2
    _ = _ := Finset.prod_coe_sort T (fun q : ℕ => 2 * q - 1)

private def intervalCount (P : ℕ → Prop) [DecidablePred P] (N L : ℕ) : ℕ :=
  ((Finset.Ico N (N + L)).filter P).card

private theorem intervalCount_add (P : ℕ → Prop) [DecidablePred P] (N A B : ℕ) :
    intervalCount P N (A + B) = intervalCount P N A + intervalCount P (N + A) B := by
  have hU : Finset.Ico N (N + (A + B)) = Finset.Ico N (N + A) ∪ Finset.Ico (N + A) (N + A + B) := by
    rw [← Nat.add_assoc, Finset.Ico_union_Ico_eq_Ico (by omega : N ≤ N + A) (by omega)]
  have hDis : Disjoint ((Finset.Ico N (N + A)).filter P) ((Finset.Ico (N + A) (N + A + B)).filter P) :=
    (Finset.Ico_disjoint_Ico_consecutive N (N + A) (N + A + B)).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [intervalCount, hU, Finset.filter_union, Finset.card_union_of_disjoint hDis]
  rfl

private theorem intervalEstimate (P : ℕ → Prop) [DecidablePred P] (N L M : ℕ) (hM : 0 < M)
    (hper : Function.Periodic P M) :
    |(intervalCount P N L : ℝ) - (L : ℝ) * (Nat.count P M : ℝ) / (M : ℝ)| ≤ (Nat.count P M : ℝ) := by
  let K := Nat.count P M
  let k := L / M
  let r := L % M
  have full (j : ℕ) : intervalCount P N (j * M) = j * K := by
    induction j with
    | zero => simp [intervalCount]
    | succ j ih =>
      rw [Nat.succ_mul, intervalCount_add, ih, Nat.succ_mul]
      exact congrArg (j * K + ·) (Nat.filter_Ico_card_eq_of_periodic _ M P hper)
  have hL : L = k * M + r := by
    dsimp [k, r]
    simpa only [Nat.mul_comm (L / M), Nat.add_comm] using (Nat.mod_add_div L M).symm
  have hr : r < M := Nat.mod_lt _ hM
  have hcount : intervalCount P N L = k * K + intervalCount P (N + k * M) r := by
    nth_rw 1 [hL]
    rw [intervalCount_add, full]
  have hle : intervalCount P (N + k * M) r ≤ K := by
    unfold intervalCount
    have key := Finset.card_le_card (Finset.filter_subset_filter (p := P)
      (show Finset.Ico (N+k*M) (N+k*M+r) ⊆ Finset.Ico (N+k*M) (N+k*M+M) from by
        intro x hx
        simp only [Finset.mem_Ico] at hx ⊢
        omega))
    rwa [Nat.filter_Ico_card_eq_of_periodic _ M P hper] at key
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hKr : (0 : ℝ) ≤ K := by positivity
  have hrM : (r : ℝ) ≤ M := by exact_mod_cast hr.le
  have hr0 : (0 : ℝ) ≤ (r : ℝ) * (K : ℝ) / (M : ℝ) := by positivity
  have hrK : (r : ℝ) * (K : ℝ) / (M : ℝ) ≤ (K : ℝ) := by
    apply (div_le_iff₀ hMr).mpr
    rw [mul_comm (K : ℝ)]
    exact mul_le_mul_of_nonneg_right hrM hKr
  have ratio : (L : ℝ) * (K : ℝ) / (M : ℝ) = (k : ℝ) * (K : ℝ) + (r : ℝ) * (K : ℝ) / (M : ℝ) := by
    nth_rw 1 [hL]
    push_cast
    field_simp
  change |(intervalCount P N L : ℝ) - (L : ℝ) * (K : ℝ) / (M : ℝ)| ≤ (K : ℝ)
  rw [hcount, Nat.cast_add, Nat.cast_mul, ratio]
  have hc0 : (0 : ℝ) ≤ intervalCount P (N + k * M) r := by positivity
  have hcK : (intervalCount P (N + k * M) r : ℝ) ≤ K := by exact_mod_cast hle
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem crtCount (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 3 ≤ q) (N L : ℕ) :
    |(jointCount T N L : ℝ) - (L : ℝ) * ∏ q ∈ T, ((2 * q - 1 : ℕ) : ℝ) / (q : ℝ) ^ 2| ≤
      ∏ q ∈ T, ((2 * q - 1 : ℕ) : ℝ) := by
  let M := ∏ q ∈ T, q ^ 2
  have hM : 0 < M := Finset.prod_pos fun q hq => pow_pos (hT q hq).1.pos _
  have hper : Function.Periodic (fun n => ∀ q ∈ T, good q n) M := by
    intro n
    apply propext
    have hmod : n + M ≡ n [MOD M] := Nat.periodic_mod M n
    constructor <;> intro h q hq
    · exact (good_mod (hmod.of_dvd (Finset.dvd_prod_of_mem (fun q : ℕ => q ^ 2) hq))).mp (h q hq)
    · exact (good_mod (hmod.of_dvd (Finset.dvd_prod_of_mem (fun q : ℕ => q ^ 2) hq))).mpr (h q hq)
  have H := intervalEstimate (fun n => ∀ q ∈ T, good q n) N L M hM hper
  rw [show Nat.count (fun n => ∀ q ∈ T, good q n) M = ∏ q ∈ T, (2 * q - 1) from periodCount T hT] at H
  unfold jointCount
  change |(intervalCount (fun n => ∀ q ∈ T, good q n) N L : ℝ) - _| ≤ _
  rw [Finset.prod_div_distrib, ← mul_div_assoc]
  simpa [M, Nat.cast_prod, Nat.cast_pow] using H

end OMA.Bonferroni

namespace OMA.Bonferroni

theorem memSingles {q : ℕ} (n : ℕ) (hp : q.Prime) (hodd : q ≠ 2) :
    q ∈ ((n + 1).primeFactors.erase 2).filter (fun r => (n + 1).factorization r = 1) ↔
      q ∣ n + 1 ∧ ¬q ^ 2 ∣ n + 1 := by
  have hn := Nat.succ_ne_zero n
  constructor
  · intro h
    obtain ⟨hm, hv⟩ := Finset.mem_filter.mp h
    refine ⟨(Nat.mem_primeFactors.mp (Finset.mem_erase.mp hm).2).2.1, ?_⟩
    rw [hp.pow_dvd_iff_le_factorization hn, hv]
    decide
  · rintro ⟨hd, hs⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_erase.mpr ⟨hodd, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩, ?_⟩
    have hlo := (hp.dvd_iff_one_le_factorization hn).mp hd
    rw [hp.pow_dvd_iff_le_factorization hn] at hs
    exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge hs)) hlo

theorem cutoff_one_le (j : ℕ) :
    1 ≤ ⌊Real.exp ((j * Real.log 2) ^ (4/5 : ℝ))⌋₊ := by
  rw [Nat.one_le_floor_iff, Real.one_le_exp_iff]
  exact Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) _

theorem sieveMem {q C : ℕ} {E : Finset ℕ}
    (hq : q ∈ ((C + 1).primesBelow.erase 2) \ E) :
    q.Prime ∧ 3 ≤ q ∧ q ≤ C := by
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1
  obtain ⟨hlt, hp⟩ := Nat.mem_primesBelow.mp hm
  exact ⟨hp, by have := hp.two_le; omega, by omega⟩

theorem sieveCard (C : ℕ) (E : Finset ℕ) :
    (((C + 1).primesBelow.erase 2) \ E).card ≤ C := by
  have hsub : ((C + 1).primesBelow.erase 2) \ E ⊆ Finset.Icc 1 C := by
    intro q hq
    obtain ⟨_, h₁, h₂⟩ := sieveMem hq
    exact Finset.mem_Icc.mpr ⟨by omega, h₂⟩
  simpa using Finset.card_le_card hsub

theorem density_bounds {q : ℕ} (hq : 3 ≤ q) :
    0 ≤ 2 / (q : ℝ) - 1 / (q : ℝ)^2 ∧ 2 / (q : ℝ) - 1 / (q : ℝ)^2 ≤ 1 := by
  have h : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < q := by linarith
  constructor <;> field_simp <;> nlinarith [sq_nonneg ((q : ℝ) - 1)]

end OMA.Bonferroni

open Finset OMA.Bonferroni in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H1_R1.H1 := by
  classical
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H1_R1.H1
  dsimp only
  intro j E
  let Y := ⌊Real.exp ((j * Real.log 2) ^ (4 / 5 : ℝ))⌋₊
  let S := ((Y + 1).primesBelow.erase 2) \ E
  let L : ℕ := 2 ^ j
  let m := 2 * ⌈1000 * Real.log (j + 2 : ℕ)⌉₊
  let ρ (q : ℕ) : ℝ := 2 / q - 1 / (q : ℝ) ^ 2
  have hC (T : Finset ℕ) (hT : T ⊆ S) :
      |(((Ico L (L + L)).filter (fun n => ∀ q ∈ T, good q n)).card : ℝ) -
        L * ∏ q ∈ T, ρ q| ≤ (Y : ℝ)^(2 * T.card) := by
    have hm (q : ℕ) (hq : q ∈ T) := sieveMem (hT hq)
    have hc := crtCount T (fun q hq => ⟨(hm q hq).1, (hm q hq).2.1⟩) L L
    have hρ (q : ℕ) (hq : q ∈ T) : ((2 * q - 1 : ℕ) : ℝ) / (q : ℝ)^2 = ρ q := by
      have h3 := (hm q hq).2.1
      have hpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      simp only [ρ, Nat.cast_sub (show 1 ≤ 2 * q by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp
    rw [prod_congr rfl hρ] at hc
    apply hc.trans
    calc
      _ ≤ ∏ _q ∈ T, (Y : ℝ)^2 := by
        apply prod_le_prod (fun _ _ => by positivity)
        intro q hq
        have ⟨_, h3, hle⟩ := hm q hq
        have hy : (q : ℝ) ≤ Y := by exact_mod_cast hle
        rw [Nat.cast_sub (show 1 ≤ 2 * q by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        exact (show 2 * (q : ℝ) - 1 ≤ (q : ℝ)^2 by nlinarith [sq_nonneg ((q : ℝ) - 1)]).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hy 2)
      _ = _ := by rw [prod_const, ← pow_mul]
  have H := assemble (Ico L (L + L)) S good L Y m ρ (cutoff_one_le j) (sieveCard Y E)
    (fun q hq => density_bounds (sieveMem hq).2.1) hC
    (fun w hw => truncation S w m (even_two_mul _) hw)
  have hfilter (n : ℕ) : (S.filter fun q => good q n) =
      (S.filter fun q => q ∣ n ∨
        q ∈ ((n + 1).primeFactors.erase 2).filter (fun r => (n + 1).factorization r = 1)) := by
    ext q
    rw [mem_filter, mem_filter]
    apply and_congr_right
    intro hq
    obtain ⟨hp, h3, _⟩ := sieveMem hq
    change (q ∣ n ∨ (q ∣ n + 1 ∧ ¬q ^ 2 ∣ n + 1)) ↔ _
    exact or_congr Iff.rfl (memSingles n hp (by omega)).symm
  have hL : L + L = 2 ^ (j + 1) := by simp [L, pow_succ, Nat.mul_two]
  simp only [hfilter, hL, L, Nat.cast_pow, Nat.cast_ofNat] at H
  exact H
