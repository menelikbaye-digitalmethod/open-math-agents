import OMAReductions.R_mse_511808_R1
import Mathlib

/-!
A lower Brun sieve with two successive square-root intervals at each truncation order.
On the logarithmic scale the intervals have endpoints T, T/2, T/4, and so on.
In pair k the upper weight truncates both intervals at degree 2k + 2.
The lower weight also allows one interval to exceed its truncation by one.
The elementary Mertens estimate for the von Mangoldt function bounds the cost of these
extra terms, and the sum of the logarithmic cutoffs bounds the moduli in their support.
-/

namespace ShiftedPrimeBrun
open Finset Filter Real
open scoped BigOperators
noncomputable section

private def signedProd (g : ℕ → ℝ) (t : Finset ℕ) : ℝ :=
  (-1) ^ t.card * ∏ p ∈ t, g p

private def evaluate (s : Finset ℕ) (u : Finset ℕ → ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, u t * signedProd g t

private def density (s : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∏ p ∈ s, (1 - g p)

private def truncate (s : Finset ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  evaluate s (fun t => if t.card ≤ n then 1 else 0) g

private lemma truncate_zero (s : Finset ℕ) (g : ℕ → ℝ) : truncate s g 0 = 1 := by
  simp [truncate, evaluate, signedProd]

private lemma truncate_insert {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (g : ℕ → ℝ) (n : ℕ) :
    truncate (insert a s) g (n + 1) = truncate s g (n + 1) - g a * truncate s g n := by
  unfold truncate evaluate
  rw [sum_powerset_insert ha, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro t ht
  have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
  simp only [signedProd, card_insert_of_notMem hat, Nat.add_le_add_iff_right,
    prod_insert hat, pow_succ]
  ring

private lemma truncate_sign (s : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ s, g p ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ (-1 : ℝ) ^ n * (truncate s g n - density s g) := by
  induction s using Finset.induction_on generalizing n with
  | empty => simp [truncate, evaluate, signedProd, density]
  | @insert a s ha ih =>
    have hgs : ∀ p ∈ s, g p ∈ Set.Icc (0 : ℝ) 1 :=
      fun p hp => hg p (mem_insert_of_mem hp)
    obtain ⟨hga, hga'⟩ := hg a (mem_insert_self _ _)
    cases n with
    | zero =>
      rw [truncate_zero, pow_zero, one_mul, sub_nonneg]
      apply prod_le_one
      · exact fun p hp => sub_nonneg.mpr (hg p hp).2
      · exact fun p hp => sub_le_self _ (hg p hp).1
    | succ n =>
      rw [truncate_insert ha, density, prod_insert ha]
      have h := ih hgs (n + 1)
      have h' := mul_nonneg hga (ih hgs n)
      change 0 ≤ (-1 : ℝ) ^ (n + 1) *
        (truncate s g (n + 1) - g a * truncate s g n - (1 - g a) * density s g)
      rw [show (-1 : ℝ) ^ (n + 1) *
          (truncate s g (n + 1) - g a * truncate s g n - (1 - g a) * density s g) =
          (-1 : ℝ) ^ (n + 1) * (truncate s g (n + 1) - density s g) +
            g a * ((-1 : ℝ) ^ n * (truncate s g n - density s g)) by rw [pow_succ]; ring]
      exact add_nonneg h h'

private def elementary (s : Finset ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard n, ∏ p ∈ t, g p

private lemma elementary_insert {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (g : ℕ → ℝ)
    (n : ℕ) :
    elementary (insert a s) g (n + 1) = elementary s g (n + 1) + g a * elementary s g n := by
  unfold elementary
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · congr 1
    apply sum_congr rfl
    intro t ht
    rw [prod_insert (fun h => ha ((mem_powersetCard.mp ht).1 h))]
  · intro a₁ h₁ a₂ h₂ he
    have hh₁ : a ∉ a₁ := fun h => ha ((mem_powersetCard.mp h₁).1 h)
    have hh₂ : a ∉ a₂ := fun h => ha ((mem_powersetCard.mp h₂).1 h)
    simpa [erase_insert hh₁, erase_insert hh₂] using congrArg (fun t => t.erase a) he
  · rw [disjoint_left]
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht'
    exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))

private lemma elementary_bound (s : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ s, 0 ≤ g p)
    (n : ℕ) :
    (n.factorial : ℝ) * elementary s g n ≤ (∑ p ∈ s, g p) ^ n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp [elementary]
    | succ n =>
      have he : (∅ : Finset ℕ).powersetCard (n + 1) = ∅ :=
        powersetCard_eq_empty.mpr (by simp)
      simp [elementary, he]
  | @insert a s ha ih =>
    have hgs : ∀ p ∈ s, 0 ≤ g p := fun p hp => hg p (mem_insert_of_mem hp)
    have hga := hg a (mem_insert_self _ _)
    cases n with
    | zero => simp [elementary]
    | succ n =>
      rw [elementary_insert ha, sum_insert ha, add_comm (g a)]
      calc
        _ = ((n + 1).factorial : ℝ) * elementary s g (n + 1) +
            (g a * (n + 1)) * ((n.factorial : ℝ) * elementary s g n) := by
              rw [Nat.factorial_succ]
              push_cast
              ring
        _ ≤ (∑ p ∈ s, g p) ^ (n + 1) +
            (g a * (n + 1)) * (∑ p ∈ s, g p) ^ n :=
              add_le_add (ih hgs _) (mul_le_mul_of_nonneg_left (ih hgs _) (by positivity))
        _ ≤ _ := by
          simpa [Nat.cast_add, Nat.cast_one, pow_succ', mul_assoc, mul_left_comm, mul_comm]
            using pow_add_mul_le_add_pow (sum_nonneg hgs)
              (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sum_nonneg hgs)) hga)
              (n + 1)

private lemma truncate_gap (s : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) :
    evaluate s (fun t => if t.card = 2 * k + 1 then 1 else 0) g =
      -elementary s g (2 * k + 1) := by
  simp only [evaluate, ite_mul, one_mul, zero_mul, ← sum_filter]
  rw [← powersetCard_eq_filter, elementary, ← sum_neg_distrib]
  apply sum_congr rfl
  intro t ht
  have hc := (mem_powersetCard.mp ht).2
  simp [signedProd, hc, pow_succ, pow_mul]

private lemma truncate_succ_even (s : Finset ℕ) (g : ℕ → ℝ) (k : ℕ) :
    truncate s g (2 * k + 1) =
      truncate s g (2 * k) + evaluate s (fun t => if t.card = 2 * k + 1 then 1 else 0) g := by
  unfold truncate evaluate
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  by_cases h : t.card ≤ 2 * k
  · simp [h, show t.card ≤ 2 * k + 1 by omega, show t.card ≠ 2 * k + 1 by omega]
  · by_cases h' : t.card = 2 * k + 1
    · simp [h']
    · simp [h, h', show ¬ t.card ≤ 2 * k + 1 by omega]

private lemma sum_powerset_union {s t : Finset ℕ} (h : Disjoint s t)
    (f : Finset ℕ → ℝ) :
    ∑ a ∈ (s ∪ t).powerset, f a = ∑ b ∈ s.powerset, ∑ c ∈ t.powerset, f (b ∪ c) := by
  rw [← sum_product s.powerset t.powerset (fun a => f (a.1 ∪ a.2))]
  have project (b c : Finset ℕ) (hb : b ⊆ s) (hc : c ⊆ t) :
      (b ∪ c) ∩ s = b ∧ (b ∪ c) ∩ t = c := by
    rw [disjoint_left] at h
    constructor <;> ext x <;> simp only [mem_inter, mem_union]
    · exact ⟨fun ⟨hu, hs⟩ => hu.resolve_right (fun hc' => h hs (hc hc')),
        fun hx => ⟨Or.inl hx, hb hx⟩⟩
    · exact ⟨fun ⟨hu, ht⟩ => hu.resolve_left (fun hb' => h (hb hb') ht),
        fun hx => ⟨Or.inr hx, hc hx⟩⟩
  symm
  refine sum_bij (fun a _ => a.1 ∪ a.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp ha₁) (mem_powerset.mp ha₂))
  · intro a ha b hb he
    obtain ⟨ha₁, ha₂⟩ := mem_product.mp ha
    obtain ⟨hb₁, hb₂⟩ := mem_product.mp hb
    have pa := project _ _ (mem_powerset.mp ha₁) (mem_powerset.mp ha₂)
    have pb := project _ _ (mem_powerset.mp hb₁) (mem_powerset.mp hb₂)
    rw [he] at pa
    exact Prod.ext (pa.1.symm.trans pb.1) (pa.2.symm.trans pb.2)
  · intro a ha
    refine ⟨(a ∩ s, a ∩ t), mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩, ?_⟩
    ext x
    have hh := mem_powerset.mp ha
    simp only [mem_union, mem_inter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hx
      exact (mem_union.mp (hh hx)).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)

private def merge (s t : Finset ℕ) (u v : Finset ℕ → ℝ) (a : Finset ℕ) : ℝ :=
  u (a ∩ s) * v (a ∩ t)

private lemma evaluate_merge {s t : Finset ℕ} (h : Disjoint s t)
    (u v : Finset ℕ → ℝ) (g : ℕ → ℝ) :
    evaluate (s ∪ t) (merge s t u v) g = evaluate s u g * evaluate t v g := by
  unfold evaluate
  rw [sum_powerset_union h, sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  apply sum_congr rfl
  intro b hb
  have has := mem_powerset.mp ha
  have hbt := mem_powerset.mp hb
  have hab := h.mono has hbt
  have ea : (a ∪ b) ∩ s = a := by
    ext p
    have hd : p ∈ s → p ∉ t := fun hp => disjoint_left.mp h hp
    have hpa : p ∈ a → p ∈ s := fun hp => has hp
    have hpb : p ∈ b → p ∈ t := fun hp => hbt hp
    simp only [mem_inter, mem_union]
    tauto
  have eb : (a ∪ b) ∩ t = b := by
    ext p
    have hd : p ∈ s → p ∉ t := fun hp => disjoint_left.mp h hp
    have hpa : p ∈ a → p ∈ s := fun hp => has hp
    have hpb : p ∈ b → p ∈ t := fun hp => hbt hp
    simp only [mem_inter, mem_union]
    tauto
  rw [merge, ea, eb, signedProd, card_union_of_disjoint hab, pow_add, prod_union hab]
  unfold signedProd
  ring

private lemma evaluate_add (s : Finset ℕ) (u v : Finset ℕ → ℝ) (g : ℕ → ℝ) :
    evaluate s (fun a => u a + v a) g = evaluate s u g + evaluate s v g := by
  simp only [evaluate, add_mul, sum_add_distrib]

private lemma logWeight_union {s t : Finset ℕ} (h : Disjoint s t) :
    ∑ p ∈ s ∪ t, log (p : ℝ) = (∑ p ∈ s, log (p : ℝ)) + ∑ p ∈ t, log (p : ℝ) :=
  sum_union h

private def frequency (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

private lemma frequency_mem {p : ℕ} (hp : 2 < p) : frequency p ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  have hh : 0 < (p : ℝ) - 1 := by linarith
  exact ⟨div_nonneg zero_le_one hh.le, (div_le_iff₀ hh).mpr (by linarith)⟩

/-- The two weights select disjoint families of subsets carrying the usual
inclusion–exclusion sign. Their logarithmic size bounds are `B` and `B + H`. -/
private structure Sieve (s : Finset ℕ) (B H loss : ℝ) where
  upper : Finset ℕ → ℝ
  extra : Finset ℕ → ℝ
  coefficients : ∀ t ⊆ s, (upper t = 0 ∧ extra t = 0) ∨
    (upper t = 1 ∧ extra t = 0) ∨ (upper t = 0 ∧ extra t = 1)
  upper_level : ∀ t ⊆ s, upper t ≠ 0 → ∑ p ∈ t, log (p : ℝ) ≤ B
  extra_level : ∀ t ⊆ s, extra t ≠ 0 → ∑ p ∈ t, log (p : ℝ) ≤ B + H
  bounds : ∀ g : ℕ → ℝ, (∀ p ∈ s, g p ∈ Set.Icc (0 : ℝ) 1) →
    evaluate s upper g + evaluate s extra g ≤ density s g ∧ density s g ≤ evaluate s upper g
  main_loss : -(evaluate s extra frequency) ≤ loss * evaluate s upper frequency

private def Sieve.weaken {s : Finset ℕ} {B H loss B' loss' : ℝ}
    (w : Sieve s B H loss) (hB : B ≤ B') (hl : loss ≤ loss')
    (hs : ∀ p ∈ s, 2 < p) : Sieve s B' H loss' where
  upper := w.upper
  extra := w.extra
  coefficients := w.coefficients
  upper_level t ht hu := (w.upper_level t ht hu).trans hB
  extra_level t ht he := (w.extra_level t ht he).trans (add_le_add_left hB H)
  bounds := w.bounds
  main_loss := w.main_loss.trans (mul_le_mul_of_nonneg_right hl
    ((prod_nonneg fun p hp => sub_nonneg.mpr (frequency_mem (hs p hp)).2).trans
      (w.bounds _ (fun p hp => frequency_mem (hs p hp))).2))

private def Sieve.exact {s : Finset ℕ} {B H loss : ℝ}
    (hB : ∑ p ∈ s, log (p : ℝ) ≤ B) (hl : 0 ≤ loss)
    (hs : ∀ p ∈ s, 2 < p) : Sieve s B H loss where
  upper := fun _ => 1
  extra := fun _ => 0
  coefficients := by simp
  upper_level t ht _ :=
    (sum_le_sum_of_subset_of_nonneg ht (fun p _ _ => log_natCast_nonneg p)).trans hB
  extra_level := by simp
  bounds := by
    intro g _
    have h := Finset.prod_sub (fun _ => (1 : ℝ)) g s
    simp [density, evaluate, signedProd, h]
  main_loss := by
    simp only [evaluate, zero_mul, sum_const_zero, neg_zero, one_mul]
    have h : ∑ t ∈ s.powerset, signedProd frequency t = density s frequency := by
      simpa [density, signedProd] using (Finset.prod_sub (fun _ => (1 : ℝ)) frequency s).symm
    rw [h]
    exact mul_nonneg hl (prod_nonneg fun p hp => sub_nonneg.mpr (frequency_mem (hs p hp)).2)

private def Sieve.combine {s t : Finset ℕ} {B C H r r' : ℝ}
    (h : Disjoint s t) (u : Sieve s B H r) (v : Sieve t C H r')
    (hs : ∀ p ∈ s, 2 < p) (ht : ∀ p ∈ t, 2 < p) :
    Sieve (s ∪ t) (B + C) H (r + r') where
  upper := merge s t u.upper v.upper
  extra := fun a => merge s t u.extra v.upper a + merge s t u.upper v.extra a
  coefficients a _ := by
    rcases u.coefficients (a ∩ s) inter_subset_right with h₁ | h₁ | h₁ <;>
      rcases v.coefficients (a ∩ t) inter_subset_right with h₂ | h₂ | h₂ <;>
      simp [merge, h₁.1, h₁.2, h₂.1, h₂.2]
  upper_level a ha hu := by
    have eq : a = (a ∩ s) ∪ (a ∩ t) := by
      ext p
      simp only [mem_union, mem_inter]
      have hp := fun (hp : p ∈ a) => mem_union.mp (ha hp)
      tauto
    have hd := h.mono (inter_subset_right (s₁ := a)) (inter_subset_right (s₁ := a))
    have hu₁ := u.upper_level _ inter_subset_right (left_ne_zero_of_mul (by exact hu))
    have hu₂ := v.upper_level _ inter_subset_right (right_ne_zero_of_mul (by exact hu))
    rw [show (∑ p ∈ a, log (p : ℝ)) = _ from congrArg
      (fun z : Finset ℕ => ∑ p ∈ z, log (p : ℝ)) eq, logWeight_union hd]
    exact add_le_add hu₁ hu₂
  extra_level a ha he := by
    have eq : a = (a ∩ s) ∪ (a ∩ t) := by
      ext p
      simp only [mem_union, mem_inter]
      have hp := fun (hp : p ∈ a) => mem_union.mp (ha hp)
      tauto
    have hd := h.mono (inter_subset_right (s₁ := a)) (inter_subset_right (s₁ := a))
    rw [show (∑ p ∈ a, log (p : ℝ)) = _ from congrArg
      (fun z : Finset ℕ => ∑ p ∈ z, log (p : ℝ)) eq, logWeight_union hd]
    by_cases h₁ : merge s t u.extra v.upper a = 0
    · have h₂ : merge s t u.upper v.extra a ≠ 0 := by simpa [h₁] using he
      have ha₁ := u.upper_level _ inter_subset_right (left_ne_zero_of_mul (by exact h₂))
      have ha₂ := v.extra_level _ inter_subset_right (right_ne_zero_of_mul (by exact h₂))
      linarith
    · have ha₁ := u.extra_level _ inter_subset_right (left_ne_zero_of_mul (by exact h₁))
      have ha₂ := v.upper_level _ inter_subset_right (right_ne_zero_of_mul (by exact h₁))
      linarith
  bounds g hg := by
    have hgs := fun p hp => hg p (mem_union_left _ hp)
    have hgt := fun p hp => hg p (mem_union_right _ hp)
    obtain ⟨hs₁, hs₂⟩ := u.bounds g hgs
    obtain ⟨ht₁, ht₂⟩ := v.bounds g hgt
    have ds : 0 ≤ density s g := prod_nonneg fun p hp => sub_nonneg.mpr (hgs p hp).2
    have dt : 0 ≤ density t g := prod_nonneg fun p hp => sub_nonneg.mpr (hgt p hp).2
    have hve : evaluate t v.extra g ≤ 0 := by linarith
    rw [evaluate_merge h, evaluate_add, evaluate_merge h, evaluate_merge h]
    rw [show density (s ∪ t) g = density s g * density t g from prod_union h]
    constructor
    · calc
        _ = (evaluate s u.upper g + evaluate s u.extra g) * evaluate t v.upper g +
              evaluate s u.upper g * evaluate t v.extra g := by ring
        _ ≤ density s g * evaluate t v.upper g + density s g * evaluate t v.extra g :=
          add_le_add (mul_le_mul_of_nonneg_right hs₁ (dt.trans ht₂))
            (mul_le_mul_of_nonpos_right hs₂ hve)
        _ = density s g * (evaluate t v.upper g + evaluate t v.extra g) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ht₁ ds
    · exact mul_le_mul hs₂ ht₂ dt (ds.trans hs₂)
  main_loss := by
    rw [evaluate_add, evaluate_merge h, evaluate_merge h, evaluate_merge h]
    have hu : 0 ≤ evaluate s u.upper frequency :=
      (prod_nonneg fun p hp => sub_nonneg.mpr (frequency_mem (hs p hp)).2).trans
        (u.bounds _ (fun p hp => frequency_mem (hs p hp))).2
    have hv : 0 ≤ evaluate t v.upper frequency :=
      (prod_nonneg fun p hp => sub_nonneg.mpr (frequency_mem (ht p hp)).2).trans
        (v.bounds _ (fun p hp => frequency_mem (ht p hp))).2
    calc
      _ = -(evaluate s u.extra frequency) * evaluate t v.upper frequency +
          evaluate s u.upper frequency * -(evaluate t v.extra frequency) := by ring
      _ ≤ (r * evaluate s u.upper frequency) * evaluate t v.upper frequency +
          evaluate s u.upper frequency * (r' * evaluate t v.upper frequency) :=
        add_le_add (mul_le_mul_of_nonneg_right u.main_loss hv)
          (mul_le_mul_of_nonneg_left v.main_loss hu)
      _ = _ := by ring

private def odds (p : ℕ) : ℝ := 1 / ((p : ℝ) - 2)

private lemma frequency_le_odds {p : ℕ} (hp : 2 < p) : frequency p ≤ odds p := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private lemma density_ge_of_odds {s : Finset ℕ} (hs : ∀ p ∈ s, 2 < p)
    (h : ∑ p ∈ s, odds p ≤ 7 / 8) : 1 / 3 ≤ density s frequency := by
  have hp (p : ℕ) (hp : p ∈ s) : exp (-odds p) ≤ 1 - frequency p := by
    have hr : (2 : ℝ) < p := by exact_mod_cast hs p hp
    have hpos : 0 < 1 - frequency p := by
      unfold frequency
      rw [sub_pos, div_lt_iff₀ (by linarith)]
      linarith
    have hinv : 1 - (1 - frequency p)⁻¹ = -odds p := by
      have h₁ : (p : ℝ) - 1 ≠ 0 := by linarith
      have h₂ : (p : ℝ) - 2 ≠ 0 := by linarith
      have he : 1 - frequency p = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
        unfold frequency
        field_simp
        ring
      rw [he, inv_div]
      unfold odds
      field_simp
      ring
    rw [← log_le_log_iff (exp_pos _) hpos, log_exp, ← hinv]
    exact one_sub_inv_le_log_of_pos hpos
  have hexp : 1 / 3 ≤ exp (-(1 : ℝ)) := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (by norm_num) (exp_pos _)]
    linarith [exp_one_lt_d9]
  calc
    _ ≤ exp (-(1 : ℝ)) := hexp
    _ ≤ exp (-(∑ p ∈ s, odds p)) := exp_le_exp.mpr (by linarith)
    _ = ∏ p ∈ s, exp (-odds p) := by rw [← sum_neg_distrib, exp_sum]
    _ ≤ _ := prod_le_prod (fun p _ => (exp_pos _).le) hp

private lemma factorial_loss (k : ℕ) :
    3 * ((7 / 8 : ℝ) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ))
      ≤ (7 / 20) * (1 / 8 : ℝ) ^ k := by
  induction k with
  | zero => norm_num [Nat.factorial]
  | succ k ih =>
    let n := 2 * (k + 1) + 1
    have he : 2 * (k + 1 + 1) + 1 = n + 2 := by dsimp [n]; omega
    rw [he, pow_succ (1 / 8 : ℝ), pow_add, show n + 2 = (n + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hn : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by dsimp [n]; omega)
    have hratio : (7 / 8 : ℝ) ^ 2 / (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    change 3 * ((7 / 8 : ℝ) ^ n / (n.factorial : ℝ)) ≤ _ at ih
    calc
      _ = (3 * ((7 / 8 : ℝ) ^ n / (n.factorial : ℝ))) *
          ((7 / 8 : ℝ) ^ 2 / (((n : ℝ) + 1 + 1) * ((n : ℝ) + 1))) := by
            have h₀ : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
            field_simp
      _ ≤ ((7 / 20 : ℝ) * (1 / 8 : ℝ) ^ k) * (1 / 8) :=
        mul_le_mul ih hratio (by positivity) (by positivity)
      _ = _ := by ring

private def Sieve.band {s : Finset ℕ} {T H : ℝ} (k : ℕ) (hT : 0 ≤ T) (hTH : T ≤ H)
    (hs : ∀ p ∈ s, 2 < p) (hlog : ∀ p ∈ s, log (p : ℝ) ≤ T)
    (hmass : ∑ p ∈ s, odds p ≤ 7 / 8) :
    Sieve s (2 * ((k : ℝ) + 1) * T) H ((7 / 20) * (1 / 8 : ℝ) ^ k) where
  upper := fun t => if t.card ≤ 2 * (k + 1) then 1 else 0
  extra := fun t => if t.card = 2 * (k + 1) + 1 then 1 else 0
  coefficients t _ := by
    by_cases h : t.card ≤ 2 * (k + 1)
    · simp [h, show t.card ≠ 2 * (k + 1) + 1 by omega]
    · by_cases h' : t.card = 2 * (k + 1) + 1 <;> simp [h, h']
  upper_level t ht hu := by
    have hc : t.card ≤ 2 * (k + 1) := by by_contra h; simp [h] at hu
    calc
      _ ≤ ∑ _ ∈ t, T := sum_le_sum fun p hp => hlog p (ht hp)
      _ = (t.card : ℝ) * T := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hT
  extra_level t ht he := by
    have hc : t.card = 2 * (k + 1) + 1 := by by_contra h; simp [h] at he
    calc
      _ ≤ ∑ _ ∈ t, T := sum_le_sum fun p hp => hlog p (ht hp)
      _ = (t.card : ℝ) * T := by simp
      _ ≤ _ := by rw [hc]; push_cast; linarith
  bounds g hg := by
    change truncate s g (2 * (k + 1)) + _ ≤ _ ∧ _ ≤ truncate s g (2 * (k + 1))
    rw [← truncate_succ_even]
    have h₁ := truncate_sign s g hg (2 * (k + 1) + 1)
    have h₂ := truncate_sign s g hg (2 * (k + 1))
    simp [pow_succ, pow_mul] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  main_loss := by
    rw [truncate_gap, neg_neg]
    let n := 2 * (k + 1) + 1
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hnon p (hp : p ∈ s) := (frequency_mem (hs p hp)).1
    have hsm : ∑ p ∈ s, frequency p ≤ 7 / 8 :=
      (sum_le_sum fun p hp => frequency_le_odds (hs p hp)).trans hmass
    have h₁ : elementary s frequency n ≤ (7 / 8 : ℝ) ^ n / (n.factorial : ℝ) := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact (elementary_bound s frequency hnon n).trans
        (pow_le_pow_left₀ (sum_nonneg hnon) hsm _)
    have h₂ : (1 / 3 : ℝ) ≤ truncate s frequency (2 * (k + 1)) := by
      apply (density_ge_of_odds hs hmass).trans
      simpa [pow_mul, sub_nonneg] using
        (truncate_sign s frequency (fun p hp => frequency_mem (hs p hp)) (2 * (k + 1)))
    have h₃ := factorial_loss k
    change elementary s frequency n ≤
      (7 / 20) * (1 / 8 : ℝ) ^ k * truncate s frequency (2 * (k + 1))
    calc
      _ ≤ (7 / 8 : ℝ) ^ n / (n.factorial : ℝ) := h₁
      _ ≤ ((7 / 20 : ℝ) * (1 / 8 : ℝ) ^ k) * (1 / 3) := by
        change 3 * ((7 / 8 : ℝ) ^ n / (n.factorial : ℝ)) ≤ _ at h₃
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

open scoped ArithmeticFunction.vonMangoldt

private lemma log_factorial_eq_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ i ∈ Ioc 0 n, log (i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), ih,
      sum_Ioc_succ_top (Nat.zero_le n)]
    exact add_comm _ _

private lemma log_factorial_eq_vonMangoldt_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum]
  calc
    _ = ∑ i ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n, if d ∣ i then Λ d else 0 := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_Ioc.mp hi
      rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hi'.1, (Nat.le_of_dvd hi'.1 hd).trans hi'.2⟩, hd⟩
      · exact fun ⟨_, hd⟩ => ⟨hd, hi'.1.ne'⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

private def mangoldtSum (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)

private lemma mangoldtSum_bounds {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) - 1 ≤ mangoldtSum n ∧ mangoldtSum n ≤ log (n : ℝ) + 7 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : (n : ℝ) * log (n : ℝ) - n ≤ log (n.factorial : ℝ) := by
    have h := Stirling.le_log_factorial_stirling hn.ne'
    have hπ : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.pi_gt_three])
    linarith [log_natCast_nonneg n]
  have h₂ : log (n.factorial : ℝ) ≤ (n : ℝ) * log (n : ℝ) := by
    rw [log_factorial_eq_sum]
    calc
      _ ≤ ∑ _ ∈ Ioc 0 n, log (n : ℝ) := sum_le_sum fun d hd =>
        log_le_log (by exact_mod_cast (mem_Ioc.mp hd).1) (by exact_mod_cast (mem_Ioc.mp hd).2)
      _ = _ := by simp
  have hψ : ∑ d ∈ Ioc 0 n, Λ d ≤ 7 * (n : ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) hnR.le
    simp only [Chebyshev.psi, Nat.floor_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]) hnR.le)
  have he : (n : ℝ) * mangoldtSum n = ∑ d ∈ Ioc 0 n, Λ d * ((n : ℝ) / d) := by
    rw [mangoldtSum, mul_sum]
    apply sum_congr rfl
    intro d hd
    ring
  have hl : log (n.factorial : ℝ) ≤ (n : ℝ) * mangoldtSum n := by
    rw [he, log_factorial_eq_vonMangoldt_sum]
    exact sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  have hu : (n : ℝ) * mangoldtSum n ≤ log (n.factorial : ℝ) + ∑ d ∈ Ioc 0 n, Λ d := by
    rw [he, log_factorial_eq_vonMangoldt_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    rw [← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    have hdpos := (mem_Ioc.mp hd).1
    rw [div_le_iff₀ (by exact_mod_cast hdpos)]
    have h := (Nat.lt_mul_div_succ n hdpos).le
    exact_mod_cast (by simpa [mul_comm] using h : n ≤ (n / d + 1) * d)
  constructor <;> apply le_of_mul_le_mul_left _ hnR <;> linarith

private def logPrimes (T : ℝ) : Finset ℕ :=
  (Ioc 2 ⌊exp T⌋₊).filter Nat.Prime

private lemma mem_logPrimes {p : ℕ} {T : ℝ} :
    p ∈ logPrimes T ↔ p.Prime ∧ 2 < p ∧ log (p : ℝ) ≤ T := by
  simp only [logPrimes, mem_filter, mem_Ioc]
  constructor
  · intro ⟨⟨hp, hpl⟩, hpr⟩
    exact ⟨hpr, hp, (log_le_iff_le_exp (by positivity : 0 < (p : ℝ))).mpr
      ((Nat.le_floor_iff (exp_pos _).le).mp hpl)⟩
  · intro ⟨hpr, hp, hpl⟩
    exact ⟨⟨hp, (Nat.le_floor_iff (exp_pos _).le).mpr
      ((log_le_iff_le_exp (by positivity : 0 < (p : ℝ))).mp hpl)⟩, hpr⟩

private lemma logPrimes_mono : Monotone logPrimes := fun _ _ h _ hp =>
  let ⟨h₁, h₂, h₃⟩ := mem_logPrimes.mp hp
  mem_logPrimes.mpr ⟨h₁, h₂, h₃.trans h⟩

private lemma mangoldtSum_exp_bounds {T : ℝ} (hT : 0 ≤ T) :
    T - 2 ≤ mangoldtSum ⌊exp T⌋₊ ∧ mangoldtSum ⌊exp T⌋₊ ≤ T + 7 := by
  let n := ⌊exp T⌋₊
  have hn : 0 < n := (Nat.le_floor_iff (exp_pos _).le).mpr (by simpa using one_le_exp hT)
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog₁ : log (n : ℝ) ≤ T :=
    (log_le_iff_le_exp hnp).2 (Nat.floor_le (exp_pos _).le)
  have hlog₂ : T ≤ log (n : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (exp T)
    change exp T < (n : ℝ) + 1 at h
    have h' : (n : ℝ) + 1 ≤ 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hh := log_le_log (exp_pos _) (h.le.trans h')
    rw [log_exp, log_mul (by norm_num) hnp.ne'] at hh
    linarith [log_two_lt_d9]
  obtain ⟨hl, hu⟩ := mangoldtSum_bounds hn
  exact ⟨by linarith, by linarith⟩

private lemma weighted_window {s : Finset ℕ} {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B)
    (hs : ∀ p ∈ s, p.Prime ∧ A < log (p : ℝ) ∧ log (p : ℝ) ≤ B) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ≤ B - A + 10 := by
  let lo := Ioc 0 ⌊exp A⌋₊
  let hi := Ioc 0 ⌊exp B⌋₊
  have hsub : lo ⊆ hi := Ioc_subset_Ioc_right (Nat.floor_mono (exp_le_exp.mpr hAB))
  have hs' : s ⊆ hi \ lo := by
    intro p hp
    obtain ⟨hpr, hlo, hhi⟩ := hs p hp
    have hpr' : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    refine mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨hpr.pos, ?_⟩, ?_⟩
    · exact (Nat.le_floor_iff (exp_pos _).le).mpr ((log_le_iff_le_exp hpr').mp hhi)
    · intro hp'
      exact (not_le.mpr hlo) ((log_le_iff_le_exp hpr').mpr
        ((Nat.le_floor_iff (exp_pos _).le).mp (mem_Ioc.mp hp').2))
  have h₁ : ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ≤ ∑ d ∈ hi \ lo, Λ d / (d : ℝ) := by
    have he : ∑ p ∈ s, log (p : ℝ) / (p : ℝ) = ∑ p ∈ s, Λ p / (p : ℝ) := by
      exact sum_congr rfl fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (hs p hp).1]
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg hs' (fun d _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
  have h₂ := sum_sdiff (f := fun d : ℕ => Λ d / (d : ℝ)) hsub
  change (∑ d ∈ hi \ lo, Λ d / (d : ℝ)) + mangoldtSum ⌊exp A⌋₊ = mangoldtSum ⌊exp B⌋₊ at h₂
  linarith [(mangoldtSum_exp_bounds hA).1, (mangoldtSum_exp_bounds (hA.trans hAB)).2]

private lemma odds_window {s : Finset ℕ} {A B : ℝ} (hA : 5000 ≤ A) (hAB : A ≤ B)
    (hs : ∀ p ∈ s, p.Prime ∧ A < log (p : ℝ) ∧ log (p : ℝ) ≤ B) :
    ∑ p ∈ s, odds p ≤ (101 / 100) * (B - A + 10) / A := by
  have hAp : 0 < A := by linarith
  rw [le_div_iff₀ hAp, mul_comm, mul_sum]
  calc
    _ ≤ ∑ p ∈ s, (101 / 100 : ℝ) * (log (p : ℝ) / (p : ℝ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpr, hlo, _⟩ := hs p hp
      have hpos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
      have hlarge : (202 : ℝ) ≤ p := by linarith [log_le_sub_one_of_pos hpos]
      have hden : 0 < (p : ℝ) - 2 := by linarith
      have hh : odds p ≤ (101 / 100 : ℝ) / p := by
        unfold odds
        rw [div_le_div_iff₀ hden hpos]
        linarith
      calc
        _ ≤ A * ((101 / 100 : ℝ) / p) := mul_le_mul_of_nonneg_left hh hAp.le
        _ ≤ log (p : ℝ) * ((101 / 100 : ℝ) / p) :=
          mul_le_mul_of_nonneg_right hlo.le (by positivity)
        _ = _ := by ring
    _ = (101 / 100 : ℝ) * (∑ p ∈ s, log (p : ℝ) / (p : ℝ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_window hAp.le hAB hs) (by positivity)

private def bandPrimes (T : ℝ) : Finset ℕ :=
  logPrimes T \ logPrimes (T / 2)

private lemma bandPrimes_mass {T : ℝ} (hT : 10000 ≤ T) :
    ∑ p ∈ bandPrimes T, odds p ≤ 7 / 8 := by
  let s := bandPrimes T
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ T / 2 < log (p : ℝ) ∧ log (p : ℝ) ≤ T := by
    obtain ⟨hp₁, hp₂⟩ := mem_sdiff.mp hp
    obtain ⟨hpr, htwo, hlog⟩ := mem_logPrimes.mp hp₁
    exact ⟨hpr, lt_of_not_ge (fun h => hp₂ (mem_logPrimes.mpr ⟨hpr, htwo, h⟩)), hlog⟩
  let lo := s.filter (fun p : ℕ => log (p : ℝ) ≤ 3 * T / 4)
  let hi := s.filter (fun p : ℕ => ¬ log (p : ℝ) ≤ 3 * T / 4)
  have hlo : ∑ p ∈ lo, odds p ≤ (101 / 100 : ℝ) * (3 * T / 4 - T / 2 + 10) / (T / 2) := by
    apply odds_window (A := T / 2) (B := 3 * T / 4) (by linarith) (by linarith)
    intro p hp
    exact ⟨(hs p (mem_filter.mp hp).1).1, (hs p (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩
  have hhi : ∑ p ∈ hi, odds p ≤ (101 / 100 : ℝ) * (T - 3 * T / 4 + 10) / (3 * T / 4) := by
    apply odds_window (A := 3 * T / 4) (B := T) (by linarith) (by linarith)
    intro p hp
    exact ⟨(hs p (mem_filter.mp hp).1).1, lt_of_not_ge (mem_filter.mp hp).2,
      (hs p (mem_filter.mp hp).1).2.2⟩
  have hlo' : (101 / 100 : ℝ) * (3 * T / 4 - T / 2 + 10) / (T / 2) ≤ 13 / 25 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hhi' : (101 / 100 : ℝ) * (T - 3 * T / 4 + 10) / (3 * T / 4) ≤ 7 / 20 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have he : (∑ p ∈ lo, odds p) + (∑ p ∈ hi, odds p) = ∑ p ∈ s, odds p :=
    sum_filter_add_sum_filter_not s _ _
  change (∑ p ∈ s, odds p) ≤ _
  linarith

private def bottomWeight : ℝ := ∑ p ∈ logPrimes 20000, log (p : ℝ)

private lemma logPrimes_gt_two (T : ℝ) : ∀ p ∈ logPrimes T, 2 < p :=
  fun _ hp => (mem_logPrimes.mp hp).2.1

private def halfSieve {T H : ℝ} (k : ℕ) (hT : 10000 ≤ T) (hTH : T ≤ H) :
    Sieve (bandPrimes T) (2 * ((k : ℝ) + 1) * T) H ((7 / 20) * (1 / 8 : ℝ) ^ k) :=
  Sieve.band k (by linarith) hTH
    (fun p hp => (mem_logPrimes.mp (mem_sdiff.mp hp).1).2.1)
    (fun p hp => (mem_logPrimes.mp (mem_sdiff.mp hp).1).2.2)
    (bandPrimes_mass hT)

private lemma half_disjoint (T : ℝ) : Disjoint (bandPrimes T) (logPrimes (T / 2)) :=
  disjoint_sdiff_self_left

private lemma half_union {T : ℝ} (hT : 0 ≤ T) :
    bandPrimes T ∪ logPrimes (T / 2) = logPrimes T :=
  sdiff_union_of_subset (logPrimes_mono (by linarith))

/-- The two upper cutoffs spend `3 * (k + 1) * T` in logarithmic size.
The remaining intervals start at `T / 4`, and the lowest primes are sifted exactly. -/
private lemma layered (n k : ℕ) {T H : ℝ} (hT : 0 ≤ T) (hTH : T ≤ H) (hn : T ≤ n) :
    Nonempty (Sieve (logPrimes T) ((4 * ((k : ℝ) + 1) + 3 / 2) * T + bottomWeight) H
      ((4 / 5) * (1 / 8 : ℝ) ^ k)) := by
  induction n generalizing k T with
  | zero =>
    have hsmall : T ≤ 20000 := by norm_num at hn; linarith
    have hB : ∑ p ∈ logPrimes T, log (p : ℝ) ≤ bottomWeight :=
      sum_le_sum_of_subset_of_nonneg (logPrimes_mono hsmall) fun p _ _ => log_natCast_nonneg p
    exact ⟨Sieve.exact (hB.trans (le_add_of_nonneg_left (by positivity)))
      (by positivity) (logPrimes_gt_two T)⟩
  | succ n ih =>
    by_cases hsmall : T ≤ 20000
    · have hB : ∑ p ∈ logPrimes T, log (p : ℝ) ≤ bottomWeight :=
        sum_le_sum_of_subset_of_nonneg (logPrimes_mono hsmall) fun p _ _ => log_natCast_nonneg p
      refine ⟨Sieve.exact (hB.trans ?_) (by positivity) (logPrimes_gt_two T)⟩
      exact le_add_of_nonneg_left (by positivity)
    · push Not at hsmall
      have hquarter : T / 2 / 2 ≤ n := by
        push_cast at hn
        linarith
      obtain ⟨tail⟩ := ih (k + 1) (T := T / 2 / 2) (by linarith) (by linarith) hquarter
      let middle := halfSieve k (T := T / 2) (H := H) (by linarith) (by linarith)
      have w₁ := middle.combine (half_disjoint (T / 2)) tail
        (fun p hp => logPrimes_gt_two _ p (mem_sdiff.mp hp).1) (logPrimes_gt_two _)
      rw [half_union (T := T / 2) (by linarith)] at w₁
      let top := halfSieve k (T := T) (H := H) (by linarith) hTH
      have w₂ := top.combine (half_disjoint T) w₁
        (fun p hp => logPrimes_gt_two _ p (mem_sdiff.mp hp).1) (logPrimes_gt_two _)
      rw [half_union hT] at w₂
      refine ⟨w₂.weaken ?_ ?_ (logPrimes_gt_two _)⟩
      · push_cast
        nlinarith
      · rw [pow_succ (1 / 8 : ℝ)]
        linarith

private def coefficientsOf {s : Finset ℕ} {B H r : ℝ} (w : Sieve s B H r)
    (t : Finset ℕ) : ℝ := w.upper t + w.extra t

private lemma Sieve.coefficient_bound {s : Finset ℕ} {B H r : ℝ} (w : Sieve s B H r)
    {t : Finset ℕ} (ht : t ⊆ s) :
    |coefficientsOf w t * (-1 : ℝ) ^ t.card| ≤ 1 := by
  rcases w.coefficients t ht with h | h | h <;> simp [coefficientsOf, h.1, h.2, abs_pow]

private lemma Sieve.coefficient_level {s : Finset ℕ} {B H r : ℝ} (w : Sieve s B H r)
    (hH : 0 ≤ H) {t : Finset ℕ} (ht : t ⊆ s) (h : coefficientsOf w t ≠ 0) :
    ∑ p ∈ t, log (p : ℝ) ≤ B + H := by
  by_cases hu : w.upper t = 0
  · have he : w.extra t ≠ 0 := by simpa [coefficientsOf, hu] using h
    exact w.extra_level t ht he
  · exact (w.upper_level t ht hu).trans (le_add_of_nonneg_right hH)

private lemma Sieve.main_lower {s : Finset ℕ} {B H : ℝ} (w : Sieve s B H (4 / 5))
    (hs : ∀ p ∈ s, 2 < p) :
    (1 / 5 : ℝ) * density s frequency ≤ evaluate s (coefficientsOf w) frequency := by
  have h := (w.bounds _ (fun p hp => frequency_mem (hs p hp))).2
  have hr := w.main_loss
  unfold coefficientsOf
  rw [evaluate_add]
  linarith

private def modulus (t : Finset ℕ) : ℕ := ∏ p ∈ t, p

private lemma modulus_factors {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (modulus t).primeFactors = t :=
  Nat.primeFactors_prod ht

private lemma modulus_squarefree {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    Squarefree (modulus t) := by
  refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (ht p hp).squarefree)
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (ht p hp) (ht q hq)).mpr hpq

private lemma modulus_odd {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime ∧ 2 < p) :
    Odd (modulus t) := by
  have hn := (modulus_squarefree (fun p hp => (ht p hp).1)).ne_zero
  have he := modulus_factors (fun p hp => (ht p hp).1)
  apply Nat.not_even_iff_odd.mp
  rw [even_iff_two_dvd]
  intro hd
  have hh : 2 ∈ (modulus t).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn⟩
  rw [he] at hh
  exact (lt_irrefl 2) (ht 2 hh).2

private lemma modulus_dvd_iff {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    modulus t ∣ m ↔ ∀ p ∈ t, p ∣ m := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun q => q) hp).trans h
  · intro h
    have hh : t ⊆ m.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨ht p hp, h p hp, hm⟩
    exact (prod_dvd_prod_of_subset _ _ (fun p => p) hh).trans (Nat.prod_primeFactors_dvd m)

private lemma modulus_totient {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    ∏ p ∈ t, frequency p = 1 / ((modulus t).totient : ℝ) := by
  have hs := modulus_squarefree ht
  have hφ : (modulus t).totient = ∏ p ∈ t, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul, modulus_factors ht]
  rw [hφ, Nat.cast_prod]
  calc
    _ = ∏ p ∈ t, 1 / (((p - 1 : ℕ) : ℝ)) := by
      exact prod_congr rfl fun p hp => by
        simp [frequency, Nat.cast_sub (ht p hp).one_lt.le]
    _ = _ := by rw [prod_div_distrib]; simp

private lemma modulus_log {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    log (modulus t : ℝ) = ∑ p ∈ t, log (p : ℝ) := by
  unfold modulus
  rw [Nat.cast_prod, log_prod]
  exact fun p hp => by exact_mod_cast (ht p hp).ne_zero

private def divisibleCount (x d : ℕ) : ℝ :=
  (((range (x + 1)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card : ℝ)

private def remainder (x d : ℕ) : ℝ :=
  divisibleCount x d - (x.primeCounting : ℝ) / (d.totient : ℝ)

private def eligible (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter (fun d => Squarefree d ∧ Odd d ∧ d ^ 3 ≤ x)

private def selected (s : Finset ℕ) (x : ℕ) : Finset ℕ :=
  x.primesLE.filter (fun p => ∀ q ∈ s, ¬q ∣ p + 2)

private def divIndicator (p q : ℕ) : ℝ := if q ∣ p + 2 then 1 else 0

private lemma divIndicator_mem (p q : ℕ) : divIndicator p q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold divIndicator
  split_ifs <;> norm_num

private lemma indicator_prod {t : Finset ℕ} (ht : ∀ q ∈ t, q.Prime) (p : ℕ) :
    ∏ q ∈ t, divIndicator p q = if modulus t ∣ p + 2 then 1 else 0 := by
  have hnon : p + 2 ≠ 0 := by omega
  simp only [modulus_dvd_iff ht hnon]
  split_ifs with h
  · exact prod_eq_one fun q hq => if_pos (h q hq)
  · push Not at h
    obtain ⟨q, hq, hn⟩ := h
    exact prod_eq_zero hq (if_neg hn)

private lemma density_indicator (s : Finset ℕ) (p : ℕ) :
    density s (divIndicator p) = if ∀ q ∈ s, ¬q ∣ p + 2 then 1 else 0 := by
  unfold density
  split_ifs with h
  · exact prod_eq_one fun q hq => by simp [divIndicator, h q hq]
  · push Not at h
    obtain ⟨q, hq, hd⟩ := h
    exact prod_eq_zero hq (by simp [divIndicator, hd])

private lemma sum_evaluate_divIndicator {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime)
    (x : ℕ) (c : Finset ℕ → ℝ) :
    ∑ p ∈ x.primesLE, evaluate s c (divIndicator p) =
      ∑ t ∈ s.powerset, (c t * (-1) ^ t.card) * divisibleCount x (modulus t) := by
  unfold evaluate
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  simp only [signedProd, ← mul_assoc, ← mul_sum]
  congr 1
  simp_rw [indicator_prod (fun q hq => hs q (mem_powerset.mp ht hq))]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, divisibleCount,
    Nat.primesLE_eq_filter_range, filter_filter]

private lemma error_le {s : Finset ℕ} {B H r : ℝ} (w : Sieve s B H r)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) (hH : 0 ≤ H) {x : ℕ} (hx : 0 < x)
    (hlevel : 3 * (B + H) ≤ log (x : ℝ)) :
    -(∑ d ∈ eligible x, |remainder x d|) ≤
      ∑ t ∈ s.powerset, (coefficientsOf w t * (-1) ^ t.card) * remainder x (modulus t) := by
  classical
  let support := s.powerset.filter (fun t => coefficientsOf w t ≠ 0)
  have he : (∑ t ∈ s.powerset, (coefficientsOf w t * (-1) ^ t.card) * remainder x (modulus t)) =
      ∑ t ∈ support, (coefficientsOf w t * (-1) ^ t.card) * remainder x (modulus t) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro t ht
    split_ifs with h <;> simp_all
  have hinj : Set.InjOn modulus (support : Set (Finset ℕ)) := by
    intro a ha b hb hab
    have ha' := mem_powerset.mp (mem_filter.mp (mem_coe.mp ha)).1
    have hb' := mem_powerset.mp (mem_filter.mp (mem_coe.mp hb)).1
    rw [← modulus_factors (fun p hp => (hs p (ha' hp)).1),
      ← modulus_factors (fun p hp => (hs p (hb' hp)).1), hab]
  have hsub : support.image modulus ⊆ eligible x := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    have hts := mem_powerset.mp (mem_filter.mp ht).1
    have hp : ∀ p ∈ t, p.Prime ∧ 2 < p := fun p hp => hs p (hts hp)
    have hsq := modulus_squarefree (fun p hp' => (hp p hp').1)
    have hmod : 0 < modulus t := Nat.pos_of_ne_zero hsq.ne_zero
    have hlog := w.coefficient_level hH hts (mem_filter.mp ht).2
    have hlog' : log ((modulus t ^ 3 : ℕ) : ℝ) ≤ log (x : ℝ) := by
      rw [Nat.cast_pow, log_pow, modulus_log (fun p hp' => (hp p hp').1)]
      norm_num
      linarith
    have hpow : modulus t ^ 3 ≤ x := by
      exact_mod_cast (log_le_log_iff (by positivity : 0 < ((modulus t ^ 3 : ℕ) : ℝ))
        (by exact_mod_cast hx : (0 : ℝ) < x)).mp hlog'
    exact mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans hpow)),
        hsq, modulus_odd hp, hpow⟩
  have hsum : ∑ t ∈ support, |remainder x (modulus t)| ≤ ∑ d ∈ eligible x, |remainder x d| := by
    rw [← sum_image (f := fun d => |remainder x d|) hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  rw [he]
  refine (neg_le_neg hsum).trans ?_
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro t ht
  have hcoeff := w.coefficient_bound (mem_powerset.mp (mem_filter.mp ht).1)
  have habs : |(coefficientsOf w t * (-1) ^ t.card) * remainder x (modulus t)| ≤
      |remainder x (modulus t)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hcoeff
  exact (neg_le_neg habs).trans (neg_abs_le _)

private lemma sift_bound {s : Finset ℕ} {B H : ℝ} (w : Sieve s B H (4 / 5))
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) (hH : 0 ≤ H) {x : ℕ} (hx : 0 < x)
    (hlevel : 3 * (B + H) ≤ log (x : ℝ)) :
    (1 / 5 : ℝ) * (x.primeCounting : ℝ) * density s frequency -
      ∑ d ∈ eligible x, |remainder x d| ≤ ((selected s x).card : ℝ) := by
  have hmodel := w.main_lower (fun p hp => (hs p hp).2)
  have herr := error_le w hs hH hx hlevel
  have hpoint : (∑ p ∈ x.primesLE, evaluate s (coefficientsOf w) (divIndicator p)) ≤
      ((selected s x).card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ x.primesLE, density s (divIndicator p) := by
        apply sum_le_sum
        intro p hp
        unfold coefficientsOf
        rw [evaluate_add]
        exact (w.bounds _ (fun q _ => divIndicator_mem p q)).1
      _ = _ := by
        simp_rw [density_indicator]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        rfl
  have he : (∑ p ∈ x.primesLE, evaluate s (coefficientsOf w) (divIndicator p)) =
      (x.primeCounting : ℝ) * evaluate s (coefficientsOf w) frequency +
        ∑ t ∈ s.powerset, (coefficientsOf w t * (-1) ^ t.card) * remainder x (modulus t) := by
    rw [sum_evaluate_divIndicator (fun p hp => (hs p hp).1), evaluate, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    rw [signedProd, modulus_totient (fun p hp => (hs p (mem_powerset.mp ht hp)).1), remainder]
    ring
  rw [he] at hpoint
  have hm := mul_le_mul_of_nonneg_left hmodel (Nat.cast_nonneg x.primeCounting)
  linarith

private def logCutoff (x : ℕ) : ℝ := log ((x + 2 : ℕ) : ℝ) / 21

private def sievingPrimes (x : ℕ) : Finset ℕ :=
  (range (x + 3)).filter (fun q => q.Prime ∧ 2 < q ∧ q ^ 21 ≤ x + 2)

private lemma sievingPrimes_eq (x : ℕ) : sievingPrimes x = logPrimes (logCutoff x) := by
  ext q
  rw [sievingPrimes, mem_filter, mem_logPrimes]
  have he (hq : q.Prime) : q ^ 21 ≤ x + 2 ↔ log (q : ℝ) ≤ logCutoff x := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hlog := log_le_log_iff (pow_pos hq' 21) (by positivity : 0 < ((x + 2 : ℕ) : ℝ))
    rw [log_pow] at hlog
    have hpow : ((q : ℝ) ^ 21 ≤ ((x + 2 : ℕ) : ℝ)) ↔ q ^ 21 ≤ x + 2 := by norm_cast
    rw [hpow] at hlog
    unfold logCutoff
    norm_num at hlog
    push_cast
    constructor
    · intro h
      linarith [hlog.mpr h]
    · intro h
      exact hlog.mp (by linarith)
  constructor
  · intro ⟨_, hq, htwo, hp⟩
    exact ⟨hq, htwo, (he hq).mp hp⟩
  · intro ⟨hq, htwo, hlog⟩
    have hp := (he hq).mpr hlog
    exact ⟨mem_range.mpr (by have := (Nat.le_self_pow (by decide : 21 ≠ 0) q).trans hp; omega),
      hq, htwo, hp⟩

private lemma logCutoff_nonneg (x : ℕ) : 0 ≤ logCutoff x := by
  unfold logCutoff
  exact div_nonneg (log_natCast_nonneg _) (by norm_num)

private lemma selected_le_target (x : ℕ) :
    (selected (sievingPrimes x) x).card ≤
      {p : ℕ | p ≤ x ∧ p.Prime ∧
        ∀ q : ℕ, q.Prime → q ∣ p + 2 → x + 2 < q ^ 21}.ncard + 1 := by
  let target := {p : ℕ | p ≤ x ∧ p.Prime ∧
    ∀ q : ℕ, q.Prime → q ∣ p + 2 → x + 2 < q ^ 21}
  change _ ≤ target.ncard + 1
  have hf : target.Finite := x.primesLE.finite_toSet.subset fun p hp =>
    Nat.mem_primesLE.mpr ⟨hp.1, hp.2.1⟩
  have hsub : (selected (sievingPrimes x) x : Set ℕ) ⊆ insert 2 target := by
    intro p hp
    obtain ⟨hp, hs⟩ := mem_filter.mp (mem_coe.mp hp)
    obtain ⟨hpx, hpp⟩ := Nat.mem_primesLE.mp hp
    rcases hpp.eq_two_or_odd with htwo | hodd
    · exact Or.inl htwo
    · refine Or.inr ⟨hpx, hpp, ?_⟩
      intro q hq hqd
      by_contra! hsmall
      have hqn : q ≠ 2 := by
        rintro rfl
        have hpar := Nat.dvd_iff_mod_eq_zero.mp hqd
        omega
      have hqtwo : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hqn)
      have hqle := (Nat.le_of_dvd (by omega : 0 < p + 2) hqd).trans
        (Nat.add_le_add_right hpx 2)
      exact hs q (mem_filter.mpr ⟨mem_range.mpr (by omega), hq, hqtwo, hsmall⟩) hqd
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard hsub (hf.insert _)).trans (Set.ncard_insert_le _ _)

private lemma density_telescope (m : ℕ) :
    density (Ioc 2 (m + 2)) frequency = 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => norm_num [density]
  | succ m ih =>
    unfold density at ih ⊢
    rw [show (m + 1 + 2 : ℕ) = (m + 2) + 1 by omega,
      prod_Ioc_succ_top (show 2 ≤ m + 2 by omega), ih, frequency]
    push_cast
    have h₁ : (m : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [show (m : ℝ) + 2 + 1 - 1 = (m : ℝ) + 2 by ring]
    field_simp
    ring

private lemma density_ge_inverse {T : ℝ} (hT : 0 ≤ T) :
    1 / exp T ≤ density (logPrimes T) frequency := by
  let n := ⌊exp T⌋₊
  let m := n - 2
  have hn : 1 ≤ n := (Nat.le_floor_iff (exp_pos _).le).mpr (by simpa using one_le_exp hT)
  have he : (m : ℝ) + 1 ≤ exp T := by
    have h : m + 1 ≤ n := by dsimp [m]; omega
    exact (by exact_mod_cast h : (m : ℝ) + 1 ≤ n).trans (Nat.floor_le (exp_pos _).le)
  have hsub : logPrimes T ⊆ Ioc 2 (m + 2) := by
    intro p hp
    have h := mem_Ioc.mp (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨h.1, h.2.trans (by dsimp [m]; omega)⟩
  calc
    _ ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) he
    _ = density (Ioc 2 (m + 2)) frequency := (density_telescope m).symm
    _ ≤ _ := prod_le_prod_of_subset_of_le_one hsub
      (fun p hp => sub_nonneg.mpr (frequency_mem (mem_Ioc.mp hp).1).2)
      (fun p hp _ => sub_le_self _ (frequency_mem (mem_Ioc.mp hp).1).1)

private lemma exp_logCutoff_le_sqrt {x : ℕ} (hx : 2 ≤ x) :
    exp (logCutoff x) ≤ sqrt (x : ℝ) := by
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < x := by linarith
  have h : log ((x + 2 : ℕ) : ℝ) ≤ 2 * log (x : ℝ) := by
    rw [← show log ((x : ℝ) ^ 2) = 2 * log (x : ℝ) by simp [log_pow]]
    apply log_le_log (by positivity)
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (x : ℝ) - 2 by linarith) hx₀.le]
  rw [← log_le_log_iff (exp_pos _) (sqrt_pos_of_pos hx₀), log_exp, log_sqrt hx₀.le]
  unfold logCutoff
  linarith [log_natCast_nonneg x]

private lemma eventually_large_main :
    ∀ᶠ x : ℕ in atTop, 10 ≤ (x.primeCounting : ℝ) * density (logPrimes (logCutoff x)) frequency := by
  let a := log (2 : ℝ) / 4
  have ha : 0 < a := div_pos (log_pos (by norm_num)) (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    OMA.R_mse_511808_R1.tendsto_div_log_sq.eventually_gt_atTop ((10 / a) ^ 2)] with x hx hlarge
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hx₀ : (0 : ℝ) < x := by linarith
  have hlog : 0 < log (x : ℝ) := log_pos (by linarith)
  have haux : 10 * log (x : ℝ) ≤ a * sqrt (x : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, sq_sqrt hx₀.le]
    have h := mul_lt_mul_of_pos_left ((lt_div_iff₀ (sq_pos_of_pos hlog)).mp hlarge) (sq_pos_of_pos ha)
    have he : a ^ 2 * ((10 / a) ^ 2 * log (x : ℝ) ^ 2) = 10 ^ 2 * log (x : ℝ) ^ 2 := by
      field_simp
    rw [he] at h
    exact h.le
  have hsqrt : sqrt (x : ℝ) ≤ x := by
    apply (sq_le_sq₀ (sqrt_nonneg _) hx₀.le).mp
    rw [sq_sqrt hx₀.le]
    nlinarith [mul_nonneg (show 0 ≤ (x : ℝ) - 1 by linarith) hx₀.le]
  have hlog1 : log ((x + 1 : ℕ) : ℝ) ≤ 2 * log (x : ℝ) := by
    rw [← show log ((x : ℝ) ^ 2) = 2 * log (x : ℝ) by simp [log_pow]]
    apply log_le_log (by positivity)
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (x : ℝ) - 2 by linarith) hx₀.le]
  have hlogsmall : log ((x + 1 : ℕ) : ℝ) ≤ 2 * a * x := by
    have h := mul_le_mul_of_nonneg_left hsqrt ha.le
    linarith
  have hpi : 10 * sqrt (x : ℝ) ≤ (x.primeCounting : ℝ) := by
    have h := Chebyshev.pi_ge x
    rw [div_le_iff₀ hlog] at h
    apply le_of_mul_le_mul_right _ hlog
    have ha' : log 2 = 4 * a := by dsimp [a]; ring
    rw [ha'] at h
    push_cast at hlogsmall
    calc
      _ = (10 * log (x : ℝ)) * sqrt (x : ℝ) := by ring
      _ ≤ (a * sqrt (x : ℝ)) * sqrt (x : ℝ) :=
        mul_le_mul_of_nonneg_right haux (sqrt_nonneg _)
      _ = a * x := by rw [mul_assoc, ← pow_two, sq_sqrt hx₀.le]
      _ ≤ _ := by linarith [mul_nonneg ha.le hx₀.le]
      _ ≤ _ := h
  let T := logCutoff x
  have hT := logCutoff_nonneg x
  have hE := exp_logCutoff_le_sqrt hx
  have hπ : 10 * exp T ≤ (x.primeCounting : ℝ) :=
    (mul_le_mul_of_nonneg_left hE (by norm_num : (0 : ℝ) ≤ 10)).trans hpi
  calc
    _ = (10 * exp T) * (1 / exp T) := by field_simp
    _ ≤ (x.primeCounting : ℝ) * (1 / exp T) :=
      mul_le_mul_of_nonneg_right hπ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (density_ge_inverse hT) (Nat.cast_nonneg _)

private lemma eventually_sieve_level :
    ∀ᶠ x : ℕ in atTop, 3 * ((13 / 2) * logCutoff x + bottomWeight) ≤ log (x : ℝ) := by
  have hlog : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    hlog.eventually_gt_atTop (13 + 42 * bottomWeight)] with x hx hlarge
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hp : (0 : ℝ) < x := by linarith
  have h : log ((x + 2 : ℕ) : ℝ) ≤ log (x : ℝ) + 1 := by
    have h₁ : log ((x + 2 : ℕ) : ℝ) ≤ log (2 * (x : ℝ)) := by
      apply log_le_log (by positivity)
      push_cast
      linarith
    rw [log_mul (by norm_num) hp.ne'] at h₁
    linarith [log_two_lt_d9]
  unfold logCutoff
  linarith

private theorem lower_bound : OMA.R_mse_511808_R1.H1 := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_large_main, eventually_sieve_level]
    with x hx hmain hlevel
  let T := logCutoff x
  have hT : 0 ≤ T := logCutoff_nonneg x
  obtain ⟨w⟩ := layered ⌈T⌉₊ 0 hT le_rfl (Nat.le_ceil T)
  norm_num at w
  have hx' : 0 < x := by omega
  have hb := sift_bound w (fun p hp => ⟨(mem_logPrimes.mp hp).1, (mem_logPrimes.mp hp).2.1⟩)
    hT hx' (show 3 * ((11 / 2) * T + bottomWeight + T) ≤ log (x : ℝ) by
      change 3 * ((13 / 2) * T + bottomWeight) ≤ log (x : ℝ) at hlevel
      linarith)
  rw [← sievingPrimes_eq] at hb hmain
  have hc := selected_le_target x
  have hs : ((selected (sievingPrimes x) x).card : ℝ) ≤
      ({p : ℕ | p ≤ x ∧ p.Prime ∧
        ∀ q : ℕ, q.Prime → q ∣ p + 2 → x + 2 < q ^ 21}.ncard : ℝ) + 1 := by
    exact_mod_cast hc
  change (1 / 10 : ℝ) * (x.primeCounting : ℝ) * density (sievingPrimes x) frequency -
    ∑ d ∈ eligible x, |remainder x d| ≤ _
  linarith

end
end ShiftedPrimeBrun

theorem OMA.solution : OMA.R_mse_511808_R1.H1 := ShiftedPrimeBrun.lower_bound
