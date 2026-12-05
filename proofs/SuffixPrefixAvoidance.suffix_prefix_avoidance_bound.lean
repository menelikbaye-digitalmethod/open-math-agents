import FormalConjectures.Other.SuffixPrefixAvoidance

/-!
Proof after D. Zakharov (arXiv:2602.20143), restructured from the incumbent proof (credit: @rorcores).
Words are lists. `S A m` = length-m suffixes of A, `P B j` = length-j prefixes of B (replacing the
incumbent's set `G` and its injection of `B`), `T A m` = one-letter extensions of `S A m` not in `S A (m+1)`.
Cutting a word of `P B (j+1)` at its shortest final segment that is not a suffix of A (via
`Nat.findGreatest`) gives the renewal inequality `|P (j+1)| <= sum |P i| |T (j-i)|` (idea from the incumbent).
Real part `key` (incumbent's argument): pick rho >= 1 with `sum d m rho^(m+1) = 1` by the intermediate value
theorem, show the potential `sum rho^i g_i (1 - P(j-i))` stays <= 1, evaluate its closed form at n,
and use `(rho-1) e n <= rho^(n+1)`. New: one shared step identity for both inductions, only the weaker
`sum d <= 1 - alpha` and `|P 0|, |S 0| <= 1` are needed, so no nonemptiness lemmas.
-/

open Finset SuffixPrefixAvoidance Real

namespace OMAAux

variable {n q : ℕ} {A B : Finset (Fin n → Fin q)}

def S (A : Finset (Fin n → Fin q)) (m : ℕ) := A.image fun a => (List.ofFn a).drop (n - m)

def P (B : Finset (Fin n → Fin q)) (j : ℕ) := B.image fun b => (List.ofFn b).take j

def T (A : Finset (Fin n → Fin q)) (m : ℕ) :=
  (univ ×ˢ S A m).image (fun p : Fin q × List (Fin q) => p.1 :: p.2) \ S A (m + 1)

lemma av (h : IsSuffixPrefixAvoiding A B) {b} (hb : b ∈ B) {k} (hk : k < n) :
    (List.ofFn b).take (k + 1) ∉ S A (k + 1) := fun hm => by
  obtain ⟨a, ha, e⟩ := mem_image.1 hm
  refine h a ha b hb ⟨k, hk⟩ (funext fun t => ?_)
  have := List.getElem_of_eq e (i := t.1) (by have := t.2; simp at this ⊢; omega)
  simpa [wordSuffix, wordPrefix, Nat.sub_sub] using this

lemma cT {m} (hm : m < n) : (T A m).card + (S A (m + 1)).card ≤ (S A m).card * q := by
  rw [T, card_sdiff_add_card_eq_card]
  · exact card_image_le.trans (by simp [mul_comm])
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
    have hl : n - (m + 1) < (List.ofFn a).length := by simp; omega
    exact mem_image.2 ⟨((List.ofFn a)[n - (m + 1)], (List.ofFn a).drop (n - m)),
      mem_product.2 ⟨mem_univ _, mem_image_of_mem _ ha⟩,
      by rw [List.drop_eq_getElem_cons hl, show n - (m + 1) + 1 = n - m by omega]⟩

lemma cP {j} (hj : j < n) : (P B (j + 1)).card ≤ (P B j).card * q := by
  refine (card_le_card fun w hw => ?_).trans ((card_image_le (s := P B j ×ˢ univ)
    (f := fun p : List (Fin q) × Fin q => p.1 ++ [p.2])).trans (by simp))
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hw
  exact mem_image.2 ⟨(_, b ⟨j, hj⟩), mem_product.2 ⟨mem_image_of_mem _ hb, mem_univ _⟩,
    by simp [List.take_succ, hj]⟩

lemma ren (h : IsSuffixPrefixAvoiding A B) (hA : [] ∈ S A 0) {j} (hj : j < n) :
    (P B (j + 1)).card ≤ ∑ i ∈ range (j + 1), (P B i).card * (T A (j - i)).card := by
  refine (card_le_card fun w hw => ?_).trans (card_biUnion_le.trans (sum_le_sum fun i _ =>
    (card_image_le (f := fun p : _ × _ => p.1 ++ p.2)).trans (card_product _ _).le))
  obtain ⟨b, hb, hw⟩ := mem_image.1 hw
  have hl : w.length = j + 1 := by rw [← hw, List.length_take, List.length_ofFn]; omega
  obtain ⟨i, hi, h0, h1⟩ : ∃ i ≤ j, w.drop i ∉ S A (j + 1 - i) ∧
      ∀ k, i < k → k ≤ j → ¬ w.drop k ∉ S A (j + 1 - k) :=
    ⟨_, Nat.findGreatest_le (P := fun k => w.drop k ∉ S A (j + 1 - k)) j,
      Nat.findGreatest_spec (P := fun k => w.drop k ∉ S A (j + 1 - k)) (Nat.zero_le j) (by simpa [← hw] using av h hb hj),
      fun k => Nat.findGreatest_is_greatest⟩
  have h2 : w.drop (i + 1) ∈ S A (j - i) := by
    rcases hi.lt_or_eq with h2 | h2
    · simpa using h1 (i + 1) (by omega) h2
    · rw [h2, Nat.sub_self, List.drop_eq_nil_of_le (by omega)]; exact hA
  exact mem_biUnion.2 ⟨i, mem_range.2 (by omega), mem_image.2 ⟨(w.take i, w.drop i),
    mem_product.2 ⟨mem_image.2 ⟨b, hb, by rw [← hw, List.take_take, min_eq_left (by omega)]⟩,
      mem_sdiff.2 ⟨mem_image.2 ⟨(w[i], w.drop (i + 1)), mem_product.2 ⟨mem_univ _, h2⟩,
        (List.drop_eq_getElem_cons (by omega)).symm⟩, by rwa [← Nat.sub_add_comm hi]⟩⟩,
    List.take_append_drop i w⟩⟩

lemma nq {x y q k : ℕ} (hq : 0 < q) (h : x ≤ y * q) : (x : ℝ) / q ^ (k + 1) ≤ y / q ^ k := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ', ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

lemma key {n : ℕ} (hn : 0 < n) {α : ℝ} {γ d : ℕ → ℝ} (h0 : γ 0 ≤ 1)
    (hm : ∀ j < n, γ (j + 1) ≤ γ j) (hγ : 0 ≤ γ n) (hd : ∀ m, 0 ≤ d m) (hα : 0 ≤ α)
    (hs : ∑ m ∈ range n, d m ≤ 1 - α)
    (hr : ∀ j < n, γ (j + 1) ≤ ∑ i ∈ range (j + 1), γ i * d (j - i)) :
    α * γ n * (exp 1 * n) ≤ 1 := by
  by_cases hx : ∃ m < n, 0 < d m
  swap
  · push_neg at hx
    have := hr (n - 1) (by omega)
    rw [Nat.sub_add_cancel hn, sum_eq_zero fun i hi => by
      rw [le_antisymm (hx _ (by simp at hi; omega)) (hd _), mul_zero]] at this
    rw [le_antisymm this hγ]; simp
  obtain ⟨m0, hm0, hdm⟩ := hx
  have hx1 : (1 : ℝ) ≤ 1 + 1 / d m0 := le_add_of_nonneg_right (one_div_nonneg.2 hdm.le)
  obtain ⟨ρ, ⟨h1, -⟩, hρ⟩ := intermediate_value_Icc hx1
    (f := fun x => ∑ m ∈ range n, d m * x ^ (m + 1)) (Continuous.continuousOn (by fun_prop))
    (⟨by simp; linarith, by
      refine le_trans ?_ (single_le_sum (fun m _ => mul_nonneg (hd m) (pow_nonneg (by linarith) _))
        (mem_range.2 hm0))
      calc (1 : ℝ) ≤ d m0 * (1 + 1 / d m0) := by rw [mul_add, mul_one_div_cancel hdm.ne']; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hx1 m0.succ_ne_zero) hdm.le⟩ : (1 : ℝ) ∈ Set.Icc _ _)
  have hρ : ∑ m ∈ range n, d m * ρ ^ (m + 1) = 1 := hρ
  have hρ0 : 0 < ρ := by linarith
  have st : ∀ (f : ℕ → ℝ) j, ∑ i ∈ range (j + 1 + 1), ρ ^ i * f i *
      (1 - ∑ m ∈ range (j + 1 - i), d m * ρ ^ (m + 1)) = ∑ i ∈ range (j + 1), ρ ^ i * f i *
      (1 - ∑ m ∈ range (j - i), d m * ρ ^ (m + 1)) - ρ ^ (j + 1) * ∑ i ∈ range (j + 1),
      f i * d (j - i) + ρ ^ (j + 1) * f (j + 1) := by
    intro f j
    rw [sum_range_succ, Nat.sub_self, sum_range_zero, mul_sum, ← sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun i hi => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hi)
        rw [show i + k + 1 - i = k + 1 by omega, show i + k - i = k by omega, sum_range_succ]; ring
    · ring
  have hΦ : ∀ j ≤ n, ∑ i ∈ range (j + 1), ρ ^ i * γ i *
      (1 - ∑ m ∈ range (j - i), d m * ρ ^ (m + 1)) ≤ 1 := by
    intro j hj
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      rw [st]
      linarith [ih (by omega), mul_le_mul_of_nonneg_left (hr j hj) (pow_pos hρ0 (j + 1)).le]
  have hH : ∀ j, (ρ - 1) * ∑ i ∈ range (j + 1), ρ ^ i * 1 *
      (1 - ∑ m ∈ range (j - i), d m * ρ ^ (m + 1)) =
      ρ ^ (j + 1) * (1 - ∑ m ∈ range j, d m) - (1 - ∑ m ∈ range j, d m * ρ ^ (m + 1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e3 : ∑ i ∈ range (j + 1), 1 * d (j - i) = ∑ m ∈ range (j + 1), d m := by
        simpa using sum_range_reflect d (j + 1)
      have e2 : ∑ m ∈ range (j + 1), d m * ρ ^ (m + 1) =
        ∑ m ∈ range j, d m * ρ ^ (m + 1) + d j * ρ ^ (j + 1) := sum_range_succ _ _
      rw [st]
      linear_combination ih - (ρ - 1) * ρ ^ (j + 1) * e3 - e2 + ρ ^ (j + 1) * sum_range_succ d j
  have hmo : ∀ i k, i ≤ k → k ≤ n → γ k ≤ γ i := fun i k hik => by
    induction k, hik using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k _ ih => exact fun h => (hm k h).trans (ih (by omega))
  have hlow : γ n * ∑ i ∈ range (n + 1), ρ ^ i * 1 *
      (1 - ∑ m ∈ range (n - i), d m * ρ ^ (m + 1)) ≤ 1 := by
    refine le_trans ?_ (hΦ n le_rfl)
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have := (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.sub_le n i))
      fun m _ _ => mul_nonneg (hd m) (pow_nonneg hρ0.le _)).trans hρ.le
    nlinarith [mul_le_mul_of_nonneg_right (hmo i n (by simp at hi; omega) le_rfl)
      (mul_nonneg (pow_pos hρ0 i).le (sub_nonneg.2 this))]
  have hl := mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ ρ - 1)
  rw [mul_left_comm, hH n, hρ] at hl
  have l1 := one_sub_inv_le_log_of_pos hρ0
  have l2 := add_one_le_exp (n * log ρ - 1)
  rw [exp_sub, exp_nat_mul, exp_log hρ0, le_div_iff₀ (exp_pos 1)] at l2
  have l3 : ρ - 1 ≤ ρ * log ρ := by
    have := mul_le_mul_of_nonneg_left l1 hρ0.le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ hρ0.ne'] at this
  have e2 : α * γ n * ρ ^ (n + 1) ≤ ρ - 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hγ (pow_pos hρ0 (n + 1)).le)]
  have hen : 0 ≤ exp 1 * n := by positivity
  have : α * γ n * (exp 1 * n) * ρ ^ (n + 1) ≤ 1 * ρ ^ (n + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right e2 hen, mul_le_mul_of_nonneg_right l3 hen,
      mul_le_mul_of_nonneg_left l2 hρ0.le, pow_succ ρ n]
  exact le_of_mul_le_mul_right this (pow_pos hρ0 _)

end OMAAux

open OMAAux in
theorem OMA.solution : type_of% @SuffixPrefixAvoidance.suffix_prefix_avoidance_bound := by
  intro n q A B hq hn h
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp; positivity
  have hSn : (S A n).card = A.card := card_image_of_injective _ fun x y e => by simpa using e
  have k := key hn (α := A.card / q ^ n) (γ := fun j => (P B j).card / q ^ j)
    (d := fun m => (T A m).card / q ^ (m + 1)) (by simp [card_le_one, P]; rintro _ _ _ rfl _ _ _ rfl; rfl)
    (fun j hj => nq hq (cP hj)) (div_nonneg (by positivity) (by positivity))
    (fun m => div_nonneg (by positivity) (by positivity)) (by positivity)
    (calc ∑ m ∈ range n, ((T A m).card : ℝ) / q ^ (m + 1)
        ≤ ∑ m ∈ range n, (((S A m).card : ℝ) / q ^ m - (S A (m + 1)).card / q ^ (m + 1)) :=
          sum_le_sum fun m hm => le_sub_iff_add_le.2 (by
            rw [← add_div]; exact_mod_cast nq (k := m) hq (cT (mem_range.1 hm)))
      _ ≤ _ := by
        rw [sum_range_sub', hSn]; gcongr; simp [card_le_one, S, List.drop_eq_nil_of_le]; rintro _ _ _ rfl _ _ _ rfl; rfl)
    (fun j hj => by
      calc ((P B (j + 1)).card : ℝ) / q ^ (j + 1)
          ≤ ((∑ i ∈ range (j + 1), (P B i).card * (T A (j - i)).card : ℕ) : ℝ) / q ^ (j + 1) := by
            gcongr; exact_mod_cast ren h (mem_image.2 ⟨a, ha, by simp⟩) hj
        _ = _ := by
          push_cast; rw [sum_div]
          exact sum_congr rfl fun i hi => by
            rw [div_mul_div_comm, ← pow_add, show i + (j - i + 1) = j + 1 by simp at hi; omega])
  rw [two_mul, pow_add, le_div_iff₀ (by positivity), ← card_image_of_injective B
    (f := fun b => (List.ofFn b).take n) fun x y e => by simpa [List.take_of_length_le] using e]
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_one (by positivity)] at k
  exact k
