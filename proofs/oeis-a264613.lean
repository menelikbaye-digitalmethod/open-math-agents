import OMAStatements.S_oeis_a264613
import Mathlib

namespace OMA.A264613Proof

open OMA.S_oeis_a264613
open Finset

/-! ### Part 1: Bits, Fuel Independence, Binomial Identities, and Top-Bit Decomposition -/

lemma two_pow_pred_le_of_testBit {k t : ℕ} (hb : k.testBit (t - 1) = true) :
    2 ^ (t - 1) ≤ k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
  by_contra hlt
  have hlt' : k < 2 ^ (t - 1) := Nat.lt_of_not_ge hlt
  rw [Nat.div_eq_of_lt hlt'] at hb
  omega

lemma mem_bits_iff (k t : ℕ) : t ∈ bits k ↔ 1 ≤ t ∧ k.testBit (t - 1) = true := by
  unfold bits
  rw [mem_filter, mem_range]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨ht, hb⟩
    have hpow := two_pow_pred_le_of_testBit hb
    have hlt : t - 1 < 2 ^ (t - 1) := Nat.lt_two_pow_self
    exact ⟨by omega, ht, hb⟩

lemma bits_zero : bits 0 = ∅ := by
  ext t
  simp [mem_bits_iff]

lemma sub_lt_of_mem_bits {k t : ℕ} (ht : t ∈ bits k) : k - 2 ^ (t - 1) < k := by
  rw [mem_bits_iff] at ht
  have h1 : 2 ^ (t - 1) ≤ k := two_pow_pred_le_of_testBit ht.2
  have h2 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_two_pow
  omega

lemma Q_eq_P_of_lt : ∀ k fuel : ℕ, k < fuel → ∀ x : ℚ, Q fuel k x = P k x := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro fuel hfuel x
    cases fuel with
    | zero => omega
    | succ f =>
      unfold P
      dsimp only [Q]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : k - 2 ^ (t - 1) < k := sub_lt_of_mem_bits ht
      rw [ih (k - 2 ^ (t - 1)) hlt f (by omega), ih (k - 2 ^ (t - 1)) hlt k (by omega)]

lemma P_eq (k : ℕ) (x : ℚ) :
    P k x = (-1) ^ (bits k).card + ∑ t ∈ bits k, P (k - 2 ^ (t - 1)) (t : ℚ) * binom x t := by
  conv_lhs => unfold P
  dsimp only [Q]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Q_eq_P_of_lt (k - 2 ^ (t - 1)) k (sub_lt_of_mem_bits ht)]

lemma P_zero (x : ℚ) : P 0 x = 1 := by
  rw [P_eq, bits_zero]
  simp

lemma binom_neg_one (t : ℕ) : binom (-1) t = (-1) ^ t := by
  unfold binom
  induction t with
  | zero => simp
  | succ t ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ]
    have ht : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have hs : ((t + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
    have hval : (descPochhammer ℚ t).eval (-1) = (-1) ^ t * (t.factorial : ℚ) := by
      field_simp [ht] at ih ⊢
      exact ih
    rw [hval]
    push_cast
    field_simp [ht, hs]
    ring

lemma binom_natCast (m t : ℕ) : binom (m : ℚ) t = (m.choose t : ℚ) := by
  unfold binom
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have ht : (t.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  push_cast
  field_simp [ht]

lemma descPochhammer_eval_succ_left (n : ℕ) :
    ∀ x : ℚ, (descPochhammer ℚ (n + 1)).eval x = x * (descPochhammer ℚ n).eval (x - 1) := by
  induction n with
  | zero => intro x; simp [descPochhammer_succ_right]
  | succ n ih =>
    intro x
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, ih x, descPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast
    ring

lemma binom_pascal (n : ℕ) (y : ℚ) :
    binom y (n + 1) = binom (y - 1) n + binom (y - 1) (n + 1) := by
  unfold binom
  rw [descPochhammer_eval_succ_left n y, descPochhammer_succ_right,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
    Nat.factorial_succ]
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hns : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  push_cast
  field_simp [hn, hns]
  ring

lemma binom_neg_two (n : ℕ) : binom (-2) n = (-1) ^ n * ((n + 1 : ℕ) : ℚ) := by
  induction n with
  | zero => simp [binom]
  | succ n ih =>
    have hpas := binom_pascal n (-1)
    have hneg1 : (-1 : ℚ) - 1 = -2 := by norm_num
    rw [hneg1, binom_neg_one, ih] at hpas
    have heq : binom (-2) (n + 1) = (-1) ^ (n + 1) - (-1) ^ n * ((n + 1 : ℕ) : ℚ) := by
      linarith
    rw [heq, pow_succ]
    push_cast
    ring

noncomputable def topBit (k : ℕ) : ℕ :=
  if k = 0 then 0 else Nat.log 2 k + 1

lemma topBit_zero : topBit 0 = 0 := if_pos rfl

lemma topBit_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ topBit k := by
  unfold topBit
  rw [if_neg (by omega)]
  omega

lemma two_pow_pred_topBit_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ (topBit k - 1) ≤ k := by
  unfold topBit
  rw [if_neg (by omega), Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 (by omega)

lemma lt_two_pow_topBit (k : ℕ) : k < 2 ^ topBit k := by
  by_cases hk : k = 0
  · subst hk; simp [topBit_zero]
  · unfold topBit
    rw [if_neg hk]
    exact Nat.lt_pow_succ_log_self (by norm_num) k

lemma sub_topBit_lt {k : ℕ} (hk : 1 ≤ k) : k - 2 ^ (topBit k - 1) < 2 ^ (topBit k - 1) := by
  have hL : 1 ≤ topBit k := topBit_pos hk
  have h1 : 2 ^ (topBit k - 1) ≤ k := two_pow_pred_topBit_le hk
  have h2 : k < 2 ^ topBit k := lt_two_pow_topBit k
  have hpow : 2 ^ topBit k = 2 ^ (topBit k - 1) + 2 ^ (topBit k - 1) := by
    have : topBit k = (topBit k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_two]
  omega

lemma testBit_two_pow_add {m u i : ℕ} (hu : u < 2 ^ m) :
    (2 ^ m + u).testBit i =
      if i = m then true else if i < m then u.testBit i else false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with him hilt
  · subst him
    rw [show 2 ^ i + u = u + 2 ^ i * 1 by ring,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hu]
    simp
  · have hdvd : 2 ^ (i + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 hilt
    rcases hdvd with ⟨q, hq⟩
    have hdiv : (2 ^ m + u) / 2 ^ i = 2 * q + u / 2 ^ i := by
      have hpow : 2 ^ (i + 1) * q = 2 ^ i * (2 * q) := by rw [pow_succ]; ring
      rw [hq, hpow, add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      ring_nf
    rw [hdiv, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
      Nat.testBit_eq_decide_div_mod_eq]
  · have hlt1 : 2 ^ m + u < 2 ^ (m + 1) := by rw [pow_succ, mul_two]; omega
    have hle : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt1 hle)]
    simp

lemma mem_bits_lt_of_lt_two_pow {u m t : ℕ} (hu : u < 2 ^ m) (ht : t ∈ bits u) : t ≤ m := by
  rw [mem_bits_iff] at ht
  have h1 : 2 ^ (t - 1) ≤ u := two_pow_pred_le_of_testBit ht.2
  by_contra hgt
  have h2 : 2 ^ m ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma bits_two_pow_add {L u : ℕ} (hL : 1 ≤ L) (hu : u < 2 ^ (L - 1)) :
    bits (2 ^ (L - 1) + u) = insert L (bits u) ∧ L ∉ bits u := by
  have hnot : L ∉ bits u := by
    intro h
    have hle := mem_bits_lt_of_lt_two_pow hu h
    omega
  refine ⟨?_, hnot⟩
  ext t
  simp only [mem_bits_iff, mem_insert]
  rw [testBit_two_pow_add hu]
  constructor
  · rintro ⟨ht, htb⟩
    by_cases heq : t - 1 = L - 1
    · left; omega
    · rw [if_neg heq] at htb
      by_cases hlt : t - 1 < L - 1
      · right; rw [if_pos hlt] at htb; exact ⟨ht, htb⟩
      · rw [if_neg hlt] at htb; exact absurd htb (by decide)
  · rintro (rfl | ⟨ht, htb⟩)
    · refine ⟨hL, by simp⟩
    · have hle : t ≤ L - 1 := mem_bits_lt_of_lt_two_pow hu ((mem_bits_iff u t).mpr ⟨ht, htb⟩)
      refine ⟨ht, ?_⟩
      rw [if_neg (by omega), if_pos (by omega)]
      exact htb

lemma P_top_bit {L u : ℕ} (hL : 1 ≤ L) (hu : u < 2 ^ (L - 1)) :
    ∀ x : ℚ, P (2 ^ (L - 1) + u) x = - P u x + P u (L : ℚ) * binom x L := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro x
    have hbits := bits_two_pow_add hL hu
    rw [P_eq (2 ^ (L - 1) + u), hbits.1, card_insert_of_notMem hbits.2,
      sum_insert hbits.2, Nat.add_sub_cancel_left]
    have hsum : ∑ t ∈ bits u, P (2 ^ (L - 1) + u - 2 ^ (t - 1)) (t : ℚ) * binom x t =
        - ∑ t ∈ bits u, P (u - 2 ^ (t - 1)) (t : ℚ) * binom x t := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htle : t ≤ L - 1 := mem_bits_lt_of_lt_two_pow hu ht
      have hpow : 2 ^ (t - 1) ≤ u :=
        two_pow_pred_le_of_testBit ((mem_bits_iff u t).mp ht).2
      have hsub : 2 ^ (L - 1) + u - 2 ^ (t - 1) = 2 ^ (L - 1) + (u - 2 ^ (t - 1)) := by omega
      have hlt : u - 2 ^ (t - 1) < u := sub_lt_of_mem_bits ht
      rw [hsub, ih _ hlt (lt_trans hlt hu) (t : ℚ), binom_natCast,
        Nat.choose_eq_zero_of_lt (by omega)]
      ring
    rw [hsum, P_eq u x, pow_succ]
    ring

lemma P_all_ones : ∀ n : ℕ, ∀ y : ℚ, P (2 ^ n - 1) y = binom (y - 1) n := by
  intro n
  induction n with
  | zero =>
    intro y
    simp [P_zero, binom]
  | succ n ihn =>
    intro y
    have hpow_sub : 2 ^ (n + 1) - 1 = 2 ^ n + (2 ^ n - 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
    have hlt_n : 2 ^ n - 1 < 2 ^ n := by have := Nat.one_le_two_pow (n := n); omega
    have hP_top := P_top_bit (by omega : 1 ≤ n + 1) hlt_n y
    rw [Nat.add_sub_cancel] at hP_top
    rw [hpow_sub, hP_top, ihn, ihn]
    have h1 : binom (((n + 1 : ℕ) : ℚ) - 1) n = 1 := by
      have : ((n + 1 : ℕ) : ℚ) - 1 = (n : ℚ) := by push_cast; ring
      rw [this, binom_natCast, Nat.choose_self]
      norm_num
    rw [h1, one_mul, binom_pascal n y]
    ring

/-! ### Part 2: Descent-Set Permutations and Combinatorial Bounds for `P u m` -/

def descentSet (m : ℕ) (σ : Equiv.Perm (Fin m)) : Finset ℕ :=
  (Finset.range m).filter (fun t =>
    if h : 1 ≤ t ∧ t < m then σ ⟨t, h.2⟩ < σ ⟨t - 1, by omega⟩ else false)

lemma mem_descentSet {m : ℕ} {σ : Equiv.Perm (Fin m)} {t : ℕ} :
    t ∈ descentSet m σ ↔ ∃ (h1 : 1 ≤ t) (h2 : t < m), σ ⟨t, h2⟩ < σ ⟨t - 1, by omega⟩ := by
  unfold descentSet
  rw [mem_filter, mem_range]
  constructor
  · rintro ⟨_, hd⟩
    by_cases h : 1 ≤ t ∧ t < m
    · rw [dif_pos h] at hd
      exact ⟨h.1, h.2, by simpa using hd⟩
    · rw [dif_neg h] at hd; exact absurd hd (by decide)
  · rintro ⟨h1, h2, hlt⟩
    refine ⟨h2, ?_⟩
    rw [dif_pos ⟨h1, h2⟩]
    simpa using hlt

def A (m u : ℕ) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter (fun σ => descentSet m σ = bits u)

def aCard (m u : ℕ) : ℕ := (A m u).card

lemma mem_A_iff {m u : ℕ} {σ : Equiv.Perm (Fin m)} :
    σ ∈ A m u ↔ descentSet m σ = bits u := by
  simp [A]

lemma aCard_zero (m : ℕ) : aCard m 0 = 1 := by
  have hA : A m 0 = {1} := by
    ext σ
    rw [mem_A_iff, mem_singleton, bits_zero]
    constructor
    · intro h
      have hmono : StrictMono σ := by
        intro i j hij
        have step : ∀ b a : ℕ, a ≤ b → ∀ ha : a < m, ∀ hb : b < m,
            σ ⟨a, ha⟩ ≤ σ ⟨b, hb⟩ := by
          intro b
          induction b with
          | zero =>
            intro a hab ha hb
            have : a = 0 := by omega
            subst this; exact le_rfl
          | succ b ihb =>
            intro a hab ha hb
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact le_rfl
            · have hnot : ¬ σ ⟨b + 1, hb⟩ < σ ⟨b, by omega⟩ := by
                intro hdesc
                have hmem : b + 1 ∈ descentSet m σ :=
                  mem_descentSet.mpr ⟨by omega, hb, hdesc⟩
                rw [h] at hmem
                exact notMem_empty _ hmem
              have hlt' : σ ⟨b, by omega⟩ < σ ⟨b + 1, hb⟩ := by
                have hne : σ ⟨b, by omega⟩ ≠ σ ⟨b + 1, hb⟩ :=
                  σ.injective.ne (by simp [Fin.ext_iff])
                exact lt_of_le_of_ne (not_lt.mp hnot) hne
              exact le_trans (ihb a (by omega) ha (by omega)) hlt'.le
        have h1 : i.1 + 1 ≤ j.1 := hij
        have hlt1 : ¬ σ ⟨i.1 + 1, by omega⟩ < σ i := by
          intro hdesc
          have hmem : i.1 + 1 ∈ descentSet m σ :=
            mem_descentSet.mpr ⟨by omega, by omega, hdesc⟩
          rw [h] at hmem
          exact notMem_empty _ hmem
        have hne : σ i ≠ σ ⟨i.1 + 1, by omega⟩ := σ.injective.ne (by simp [Fin.ext_iff])
        exact lt_of_lt_of_le (lt_of_le_of_ne (not_lt.mp hlt1) hne)
          (step j.1 (i.1 + 1) h1 (by omega) j.isLt)
      have heq : (σ : Fin m → Fin m) = (id : Fin m → Fin m) := by
        have h1 := Finset.orderEmbOfFin_unique (Finset.card_fin m) (fun _ => mem_univ _) hmono
        have h2 := Finset.orderEmbOfFin_unique (Finset.card_fin m) (fun _ => mem_univ _)
          (fun _ _ h => h)
        exact h1.trans h2.symm
      ext i
      exact congrArg Fin.val (congrFun heq i)
    · rintro rfl
      ext t
      simp [mem_descentSet]
  simp [aCard, hA]

noncomputable def mergePerm {m L : ℕ} (hLm : L ≤ m) (s : Finset (Fin m)) (hs : s.card = L)
    (π : Equiv.Perm (Fin L)) : Equiv.Perm (Fin m) :=
  let hsc : sᶜ.card = m - L := by simp [Finset.card_compl, hs]
  let f : Fin m → Fin m := fun i =>
    if hi : i.1 < L then s.orderEmbOfFin hs (π ⟨i.1, hi⟩)
    else (sᶜ).orderEmbOfFin hsc ⟨i.1 - L, by omega⟩
  have hinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi : i.1 < L <;> by_cases hj : j.1 < L
    · rw [dif_pos hi, dif_pos hj] at hij
      have hπ := π.injective ((s.orderEmbOfFin hs).injective hij)
      exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) hπ)
    · rw [dif_pos hi, dif_neg hj] at hij
      have h1 := Finset.orderEmbOfFin_mem s hs (π ⟨i.1, hi⟩)
      have h2 := Finset.orderEmbOfFin_mem sᶜ hsc ⟨j.1 - L, by omega⟩
      rw [← hij] at h2
      exact absurd h1 (mem_compl.mp h2)
    · rw [dif_neg hi, dif_pos hj] at hij
      have h1 := Finset.orderEmbOfFin_mem sᶜ hsc ⟨i.1 - L, by omega⟩
      have h2 := Finset.orderEmbOfFin_mem s hs (π ⟨j.1, hj⟩)
      rw [hij] at h1
      exact absurd h2 (mem_compl.mp h1)
    · rw [dif_neg hi, dif_neg hj] at hij
      have h := (sᶜ.orderEmbOfFin hsc).injective hij
      have hv : i.1 - L = j.1 - L := congrArg (Fin.val : Fin (m - L) → ℕ) h
      exact Fin.ext (by omega)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

lemma aCard_add_eq (m L v : ℕ) (hL : 1 ≤ L) (hLm : L < m) (hv : v < 2 ^ (L - 1)) :
    aCard m (2 ^ (L - 1) + v) + aCard m v = m.choose L * aCard L v := by
  classical
  let S : Finset (Equiv.Perm (Fin m)) := Finset.univ.filter (fun σ =>
    (∀ t, 1 ≤ t → t < L →
      ((∃ h2 : t < m, σ ⟨t, h2⟩ < σ ⟨t - 1, by omega⟩) ↔ t ∈ bits v)) ∧
    (∀ t, L < t → ∀ ht : t < m, σ ⟨t - 1, by omega⟩ < σ ⟨t, ht⟩))
  have hbits := bits_two_pow_add hL hv
  have hS : S = A m (2 ^ (L - 1) + v) ∪ A m v := by
    ext σ
    simp only [S, mem_filter, mem_univ, true_and, mem_union, mem_A_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hdesc : σ ⟨L, hLm⟩ < σ ⟨L - 1, by omega⟩
      · left
        ext t
        rw [mem_descentSet, hbits.1, mem_insert]
        constructor
        · rintro ⟨ht1, htm, hlt⟩
          rcases lt_trichotomy t L with hltL | rfl | hgtL
          · right; exact (h1 t ht1 hltL).mp ⟨htm, hlt⟩
          · left; rfl
          · exact absurd hlt (not_lt.mpr (h2 t hgtL htm).le)
        · rintro (rfl | htv)
          · exact ⟨hL, hLm, hdesc⟩
          · have htv' := mem_bits_lt_of_lt_two_pow hv htv
            have ht1 : 1 ≤ t := ((mem_bits_iff v t).mp htv).1
            obtain ⟨htm, hlt⟩ := (h1 t ht1 (by omega)).mpr htv
            exact ⟨ht1, htm, hlt⟩
      · right
        ext t
        rw [mem_descentSet]
        constructor
        · rintro ⟨ht1, htm, hlt⟩
          rcases lt_trichotomy t L with hltL | rfl | hgtL
          · exact (h1 t ht1 hltL).mp ⟨htm, hlt⟩
          · exact absurd hlt hdesc
          · exact absurd hlt (not_lt.mpr (h2 t hgtL htm).le)
        · intro htv
          have htv' := mem_bits_lt_of_lt_two_pow hv htv
          have ht1 : 1 ≤ t := ((mem_bits_iff v t).mp htv).1
          obtain ⟨htm, hlt⟩ := (h1 t ht1 (by omega)).mpr htv
          exact ⟨ht1, htm, hlt⟩
    · rintro (h | h)
      · constructor
        · intro t ht1 hltL
          have hiff : (∃ h2 : t < m, σ ⟨t, h2⟩ < σ ⟨t - 1, by omega⟩) ↔ t ∈ descentSet m σ :=
            ⟨fun ⟨h2, hlt⟩ => mem_descentSet.mpr ⟨ht1, h2, hlt⟩,
              fun ht => by obtain ⟨_, h2, hlt⟩ := mem_descentSet.mp ht; exact ⟨h2, hlt⟩⟩
          rw [hiff, h, hbits.1, mem_insert]
          exact ⟨fun ht => ht.resolve_left (by omega), fun ht => Or.inr ht⟩
        · intro t hgtL htm
          have hnot : t ∉ descentSet m σ := by
            rw [h, hbits.1, mem_insert]
            rintro (rfl | htv)
            · omega
            · have := mem_bits_lt_of_lt_two_pow hv htv; omega
          have hne : σ ⟨t - 1, by omega⟩ ≠ σ ⟨t, htm⟩ :=
            σ.injective.ne (by simp [Fin.ext_iff]; omega)
          refine lt_of_le_of_ne (not_lt.mp fun hlt => hnot ?_) hne
          exact mem_descentSet.mpr ⟨by omega, htm, hlt⟩
      · constructor
        · intro t ht1 hltL
          have hiff : (∃ h2 : t < m, σ ⟨t, h2⟩ < σ ⟨t - 1, by omega⟩) ↔ t ∈ descentSet m σ :=
            ⟨fun ⟨h2, hlt⟩ => mem_descentSet.mpr ⟨ht1, h2, hlt⟩,
              fun ht => by obtain ⟨_, h2, hlt⟩ := mem_descentSet.mp ht; exact ⟨h2, hlt⟩⟩
          rw [hiff, h]
        · intro t hgtL htm
          have hnot : t ∉ descentSet m σ := by
            rw [h]
            intro htv
            have := mem_bits_lt_of_lt_two_pow hv htv; omega
          have hne : σ ⟨t - 1, by omega⟩ ≠ σ ⟨t, htm⟩ :=
            σ.injective.ne (by simp [Fin.ext_iff]; omega)
          refine lt_of_le_of_ne (not_lt.mp fun hlt => hnot ?_) hne
          exact mem_descentSet.mpr ⟨by omega, htm, hlt⟩
  have hdisj : Disjoint (A m (2 ^ (L - 1) + v)) (A m v) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    rw [mem_A_iff] at h1 h2
    have hL1 : L ∈ bits (2 ^ (L - 1) + v) := by rw [hbits.1]; exact mem_insert_self _ _
    rw [← h1, h2] at hL1
    exact hbits.2 hL1
  have hcard1 : S.card = aCard m (2 ^ (L - 1) + v) + aCard m v := by
    rw [hS, card_union_of_disjoint hdisj]; rfl
  rw [← hcard1]
  symm
  have hprod : ((Finset.univ : Finset (Fin m)).powersetCard L ×ˢ A L v).card = m.choose L * aCard L v := by
    rw [card_product, card_powersetCard, card_fin]; rfl
  rw [← hprod]
  refine Finset.card_bij
    (fun p hp => mergePerm hLm.le p.1 ((mem_powersetCard.mp (mem_product.mp hp).1).2) p.2)
    ?_ ?_ ?_
  · rintro ⟨s, π⟩ hp
    rw [mem_product, mem_powersetCard, mem_A_iff] at hp
    rcases hp with ⟨⟨_, hs⟩, hπ⟩
    simp only [S, mem_filter, mem_univ, true_and]
    constructor
    · intro t ht1 hltL
      simp only [mergePerm, Equiv.ofBijective_apply, dif_pos hltL,
        dif_pos (by omega : t - 1 < L), OrderEmbedding.lt_iff_lt]
      rw [← hπ, mem_descentSet]
      exact ⟨fun ⟨_, hlt⟩ => ⟨ht1, hltL, hlt⟩, fun ⟨_, _, hlt⟩ => ⟨by omega, hlt⟩⟩
    · intro t hgtL htm
      simp only [mergePerm, Equiv.ofBijective_apply, dif_neg (by omega : ¬ (t - 1 < L)),
        dif_neg (by omega : ¬ (t < L))]
      rw [(sᶜ.orderEmbOfFin _).lt_iff_lt, Fin.lt_def]
      dsimp
      omega
  · rintro ⟨s₁, π₁⟩ hp₁ ⟨s₂, π₂⟩ hp₂ heq
    rw [mem_product, mem_powersetCard] at hp₁ hp₂
    have hs1 : s₁.card = L := hp₁.1.2
    have hs2 : s₂.card = L := hp₂.1.2
    have hs_eq : s₁ = s₂ := by
      have himg : ∀ s : Finset (Fin m), ∀ hs : s.card = L, ∀ π : Equiv.Perm (Fin L),
          Finset.univ.image (fun j : Fin L =>
            mergePerm hLm.le s hs π ⟨j.1, lt_trans j.isLt hLm⟩) = s := by
        intro s hs π
        ext x
        simp only [mem_image, mem_univ, true_and, mergePerm, Equiv.ofBijective_apply,
          dif_pos (Fin.isLt _)]
        constructor
        · rintro ⟨j, rfl⟩
          exact Finset.orderEmbOfFin_mem s hs _
        · intro hx
          let q : Fin L := (s.orderIsoOfFin hs).symm ⟨x, hx⟩
          refine ⟨π.symm q, ?_⟩
          have hcoe := Finset.coe_orderIsoOfFin_apply s hs (π (π.symm q))
          rw [← hcoe, Equiv.apply_symm_apply]
          simp [q]
      rw [← himg s₁ hs1 π₁, ← himg s₂ hs2 π₂]
      congr 1
      funext j
      exact congrArg (fun σ : Equiv.Perm (Fin m) => σ ⟨j.1, lt_trans j.isLt hLm⟩) heq
    subst hs_eq
    have hπ_eq : π₁ = π₂ := by
      ext j
      have h := congrArg (fun σ : Equiv.Perm (Fin m) => σ ⟨j.1, lt_trans j.isLt hLm⟩) heq
      simp only [mergePerm, Equiv.ofBijective_apply, dif_pos j.isLt] at h
      exact congrArg Fin.val ((s₁.orderEmbOfFin hs1).injective h)
    exact Prod.ext rfl hπ_eq
  · intro σ hσ
    simp only [S, mem_filter, mem_univ, true_and] at hσ
    rcases hσ with ⟨h1, h2⟩
    let s : Finset (Fin m) := Finset.univ.image (fun j : Fin L => σ ⟨j.1, lt_trans j.isLt hLm⟩)
    have hs : s.card = L := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
        have := σ.injective h; exact congrArg (Fin.val : Fin m → ℕ) this)), card_fin]
    have hmem : ∀ j : Fin L, σ ⟨j.1, lt_trans j.isLt hLm⟩ ∈ s := fun j =>
      mem_image_of_mem _ (mem_univ j)
    let πfun : Fin L → Fin L := fun j =>
      (s.orderIsoOfFin hs).symm ⟨σ ⟨j.1, lt_trans j.isLt hLm⟩, hmem j⟩
    have hπinj : Function.Injective πfun := by
      intro a b hab
      have h1' := congrArg (s.orderIsoOfFin hs) hab
      simp only [πfun, OrderIso.apply_symm_apply, Subtype.mk.injEq] at h1'
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (σ.injective h1'))
    let π : Equiv.Perm (Fin L) := Equiv.ofBijective πfun (Finite.injective_iff_bijective.mp hπinj)
    have hπA : π ∈ A L v := by
      rw [mem_A_iff]
      ext t
      rw [mem_descentSet]
      constructor
      · rintro ⟨ht1, htL, hlt⟩
        have hlt' : σ ⟨t, lt_trans htL hLm⟩ < σ ⟨t - 1, by omega⟩ := by
          simp only [π, Equiv.ofBijective_apply] at hlt
          have := (s.orderIsoOfFin hs).lt_iff_lt.mpr hlt
          simpa [πfun] using this
        exact (h1 t ht1 htL).mp ⟨lt_trans htL hLm, hlt'⟩
      · intro htv
        have htv' := mem_bits_lt_of_lt_two_pow hv htv
        have ht1 : 1 ≤ t := ((mem_bits_iff v t).mp htv).1
        have htL : t < L := by omega
        obtain ⟨_, hlt'⟩ := (h1 t ht1 htL).mpr htv
        refine ⟨ht1, htL, ?_⟩
        simp only [π, Equiv.ofBijective_apply]
        change πfun ⟨t, htL⟩ < πfun ⟨t - 1, by omega⟩
        rw [← (s.orderIsoOfFin hs).lt_iff_lt]
        simpa [πfun] using hlt'
    refine ⟨(s, π), mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hs⟩, hπA⟩, ?_⟩
    ext i
    by_cases hi : i.1 < L
    · simp only [mergePerm, Equiv.ofBijective_apply, dif_pos hi]
      have hcoe := Finset.coe_orderIsoOfFin_apply s hs (π ⟨i.1, hi⟩)
      rw [← hcoe]
      simp only [π, Equiv.ofBijective_apply, πfun, OrderIso.apply_symm_apply]
    · have hi' : L ≤ i.1 := Nat.le_of_not_lt hi
      simp only [mergePerm, Equiv.ofBijective_apply, dif_neg hi]
      let hsc : sᶜ.card = m - L := by simp [Finset.card_compl, hs]
      let tail : Fin (m - L) → Fin m := fun k => σ ⟨L + k.1, by omega⟩
      have htail_mem : ∀ k : Fin (m - L), tail k ∈ sᶜ := by
        intro k
        rw [mem_compl, mem_image]
        rintro ⟨j, _, hj⟩
        have := congrArg Fin.val (σ.injective hj)
        dsimp at this
        omega
      have htail_mono : StrictMono tail := by
        intro a b hab
        have step : ∀ p q : ℕ, p < q → ∀ hp : L + p < m, ∀ hq : L + q < m,
            σ ⟨L + p, hp⟩ < σ ⟨L + q, hq⟩ := by
          intro p q hpq
          induction q with
          | zero => omega
          | succ q ihq =>
            intro hp hq
            have hstep := h2 (L + q + 1) (by omega) hq
            have heq1 : (L + q + 1 - 1) = L + q := by omega
            simp only [heq1] at hstep
            rcases Nat.lt_succ_iff_lt_or_eq.mp hpq with hlt | rfl
            · exact lt_trans (ihq hlt hp (by omega)) hstep
            · exact hstep
        exact step a.1 b.1 hab _ _
      have heq_tail := Finset.orderEmbOfFin_unique hsc htail_mem htail_mono
      have hk := congrFun heq_tail ⟨i.1 - L, by omega⟩
      dsimp only [tail] at hk
      have h_emb : ((sᶜ.orderEmbOfFin (by simp [Finset.card_compl, hs] : sᶜ.card = m - L))
          ⟨i.1 - L, by omega⟩ : Fin m) =
          (sᶜ.orderEmbOfFin hsc ⟨i.1 - L, by omega⟩) := rfl
      rw [h_emb, ← hk]
      exact congrArg (fun idx => (σ idx).1) (Fin.ext (by dsimp; omega))

lemma P_natCast_eq_aCard : ∀ u m : ℕ, u < 2 ^ (m - 1) → P u (m : ℚ) = (aCard m u : ℚ) := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro m hu
    by_cases hu0 : u = 0
    · subst hu0; rw [P_zero, aCard_zero]; norm_num
    · have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
      let L := topBit u
      let v := u - 2 ^ (L - 1)
      have hL : 1 ≤ L := topBit_pos hu1
      have hpow : 2 ^ (L - 1) ≤ u := two_pow_pred_topBit_le hu1
      have hv : v < 2 ^ (L - 1) := sub_topBit_lt hu1
      have huv : u = 2 ^ (L - 1) + v := by omega
      have hvu : v < u := by have := Nat.one_le_two_pow (n := L - 1); omega
      have hm2 : 2 ≤ m := by
        by_contra hm
        have hlt2 : 2 ^ (m - 1) = 1 := by
          have : m - 1 = 0 := by omega
          rw [this, pow_zero]
        omega
      have hLm : L < m := by
        by_contra hge
        have h1 : 2 ^ (m - 1) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hvm : v < 2 ^ (m - 1) := lt_trans hvu hu
      rw [huv, P_top_bit hL hv (m : ℚ), ih v hvu m hvm, ih v hvu L hv, binom_natCast]
      have hadd := aCard_add_eq m L v hL hLm hv
      rw [← huv] at hadd
      have haddQ : (aCard m u : ℚ) + (aCard m v : ℚ) = (m.choose L : ℚ) * (aCard L v : ℚ) := by
        exact_mod_cast hadd
      rw [← huv]
      linarith

noncomputable def gluePerm {m ell : ℕ} (h1 : 1 ≤ ell) (hm : ell < m)
    (σ₀ : Equiv.Perm (Fin ell)) : Equiv.Perm (Fin m) :=
  let f : Fin m → Fin m := fun i =>
    if hi : i.1 < ell then ⟨m - ell + (σ₀ ⟨i.1, hi⟩).1, by omega⟩
    else if i.1 = ell then ⟨0, by omega⟩
    else ⟨i.1 - ell, by omega⟩
  have hinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi : i.1 < ell <;> by_cases hj : j.1 < ell
    · rw [dif_pos hi, dif_pos hj] at hij
      have hv := congrArg Fin.val hij
      dsimp at hv
      have hσ : σ₀ ⟨i.1, hi⟩ = σ₀ ⟨j.1, hj⟩ := Fin.ext (by omega)
      exact Fin.ext (congrArg (Fin.val : Fin ell → ℕ) (σ₀.injective hσ))
    · rw [dif_pos hi, dif_neg hj] at hij
      split_ifs at hij <;>
        exact absurd (congrArg Fin.val hij) (by dsimp; omega)
    · rw [dif_neg hi, dif_pos hj] at hij
      split_ifs at hij <;>
        exact absurd (congrArg Fin.val hij) (by dsimp; omega)
    · rw [dif_neg hi, dif_neg hj] at hij
      by_cases hi2 : i.1 = ell <;> by_cases hj2 : j.1 = ell
      · exact Fin.ext (by omega)
      · rw [if_pos hi2, if_neg hj2] at hij
        exact absurd (congrArg Fin.val hij) (by dsimp; omega)
      · rw [if_neg hi2, if_pos hj2] at hij
        exact absurd (congrArg Fin.val hij) (by dsimp; omega)
      · rw [if_neg hi2, if_neg hj2] at hij
        have hv := congrArg Fin.val hij
        dsimp at hv
        exact Fin.ext (by omega)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

lemma gluePerm_mem {m u : ℕ} (hu : 1 ≤ u) (hum : u < 2 ^ (m - 1))
    {σ₀ : Equiv.Perm (Fin (topBit u))} (hσ₀ : σ₀ ∈ A (topBit u) (u - 2 ^ (topBit u - 1))) :
    gluePerm (topBit_pos hu) (by
      by_contra hge
      have h1 := two_pow_pred_topBit_le hu
      have h2 : 2 ^ (m - 1) ≤ 2 ^ (topBit u - 1) := by
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have : m = 0 := by omega
          subst this; simp at hum; omega
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega) σ₀ ∈ A m u := by
  let ell := topBit u
  let v := u - 2 ^ (ell - 1)
  have hL : 1 ≤ ell := topBit_pos hu
  have hpow : 2 ^ (ell - 1) ≤ u := two_pow_pred_topBit_le hu
  have hm : ell < m := by
    by_contra hge
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have : m = 0 := by omega
      subst this; simp at hum; omega
    have h2 : 2 ^ (m - 1) ≤ 2 ^ (ell - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hv : v < 2 ^ (ell - 1) := sub_topBit_lt hu
  have hbits := bits_two_pow_add hL hv
  have huv : 2 ^ (ell - 1) + v = u := by omega
  rw [huv] at hbits
  rw [mem_A_iff] at hσ₀ ⊢
  ext t
  rw [mem_descentSet, hbits.1, mem_insert]
  constructor
  · rintro ⟨ht1, htm, hlt⟩
    rcases lt_trichotomy t ell with hlt_e | rfl | hgt_e
    · right
      rw [← hσ₀, mem_descentSet]
      refine ⟨ht1, hlt_e, ?_⟩
      simp only [gluePerm, Equiv.ofBijective_apply, Fin.lt_def] at hlt
      rw [dif_pos hlt_e, dif_pos (by omega : t - 1 < ell)] at hlt
      dsimp at hlt
      exact Fin.lt_def.mpr (by omega)
    · left; rfl
    · exfalso
      simp only [gluePerm, Equiv.ofBijective_apply, Fin.lt_def] at hlt
      rw [dif_neg (by omega : ¬ t < ell), if_neg (by omega : t ≠ ell)] at hlt
      by_cases h1e : t - 1 < ell
      · rw [dif_pos h1e] at hlt; dsimp at hlt; omega
      · rw [dif_neg h1e] at hlt
        split_ifs at hlt <;> dsimp at hlt <;> omega
  · rintro (rfl | htv)
    · refine ⟨hL, hm, ?_⟩
      simp only [gluePerm, Equiv.ofBijective_apply, Fin.lt_def]
      rw [dif_neg (lt_irrefl ell), if_pos rfl, dif_pos (by omega : ell - 1 < ell)]
      dsimp
      omega
    · have hle := mem_bits_lt_of_lt_two_pow hv htv
      rw [← hσ₀, mem_descentSet] at htv
      obtain ⟨ht1, hte, hlt⟩ := htv
      refine ⟨ht1, lt_trans hte hm, ?_⟩
      simp only [gluePerm, Equiv.ofBijective_apply, Fin.lt_def]
      rw [dif_pos hte, dif_pos (by omega : t - 1 < ell)]
      have := Fin.lt_def.mp hlt
      dsimp; omega

lemma one_le_aCard : ∀ u m : ℕ, u < 2 ^ (m - 1) → 1 ≤ aCard m u := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro m hum
    by_cases hu0 : u = 0
    · subst hu0; rw [aCard_zero]
    · have hu : 1 ≤ u := Nat.pos_of_ne_zero hu0
      let ell := topBit u
      let v := u - 2 ^ (ell - 1)
      have hv : v < 2 ^ (ell - 1) := sub_topBit_lt hu
      have hvu : v < u := by
        have := two_pow_pred_topBit_le hu
        have := Nat.one_le_two_pow (n := ell - 1)
        omega
      have hih : 1 ≤ aCard ell v := ih v hvu ell hv
      obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hih)
      have hmem := gluePerm_mem hu hum hσ₀
      exact Finset.card_pos.mpr ⟨_, hmem⟩

lemma aCard_lt_aCard_succ {u m : ℕ} (hu : 1 ≤ u) (hum : u < 2 ^ (m - 1)) :
    aCard m u < aCard (m + 1) u := by
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this; simp at hum; omega
  have hum1 : u < 2 ^ ((m + 1) - 1) := by
    have : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.add_sub_cancel]
    omega
  let extend : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) := fun σ =>
    let f : Fin (m + 1) → Fin (m + 1) := fun i =>
      if hi : i.1 < m then ⟨(σ ⟨i.1, hi⟩).1, by omega⟩ else ⟨m, by omega⟩
    have hinj : Function.Injective f := by
      intro i j hij
      dsimp only [f] at hij
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · rw [dif_pos hi, dif_pos hj] at hij
        have h : σ ⟨i.1, hi⟩ = σ ⟨j.1, hj⟩ :=
          Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) hij)
        exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (σ.injective h))
      · rw [dif_pos hi, dif_neg hj] at hij
        have := (σ ⟨i.1, hi⟩).isLt
        exact absurd (congrArg (Fin.val : Fin (m + 1) → ℕ) hij) (by dsimp; omega)
      · rw [dif_neg hi, dif_pos hj] at hij
        have := (σ ⟨j.1, hj⟩).isLt
        exact absurd (congrArg (Fin.val : Fin (m + 1) → ℕ) hij) (by dsimp; omega)
      · exact Fin.ext (by omega)
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have himg : ∀ σ ∈ A m u, extend σ ∈ A (m + 1) u := by
    intro σ hσ
    rw [mem_A_iff] at hσ ⊢
    ext t
    rw [mem_descentSet, ← hσ, mem_descentSet]
    constructor
    · rintro ⟨ht1, htm1, hlt⟩
      by_cases htm : t < m
      · refine ⟨ht1, htm, ?_⟩
        simp only [extend, Equiv.ofBijective_apply, dif_pos htm,
          dif_pos (by omega : t - 1 < m), Fin.lt_def] at hlt
        exact Fin.lt_def.mpr hlt
      · have hte : t = m := by omega
        exfalso
        simp only [extend, Equiv.ofBijective_apply, hte, dif_neg (lt_irrefl m),
          dif_pos (by omega : m - 1 < m), Fin.lt_def] at hlt
        have := (σ ⟨m - 1, by omega⟩).isLt
        omega
    · rintro ⟨ht1, htm, hlt⟩
      refine ⟨ht1, by omega, ?_⟩
      simp only [extend, Equiv.ofBijective_apply, dif_pos htm,
        dif_pos (by omega : t - 1 < m), Fin.lt_def]
      exact Fin.lt_def.mp hlt
  have hinj_ext : Function.Injective extend := by
    intro σ₁ σ₂ h
    ext i
    have := congrArg (fun τ : Equiv.Perm (Fin (m + 1)) => (τ ⟨i.1, by omega⟩).1) h
    simp only [extend, Equiv.ofBijective_apply, dif_pos i.isLt] at this
    exact this
  let ell := topBit u
  let v := u - 2 ^ (ell - 1)
  have hL : 1 ≤ ell := topBit_pos hu
  have hv : v < 2 ^ (ell - 1) := sub_topBit_lt hu
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_aCard v ell hv))
  have hell_lt_m : ell < m := by
    by_contra hge
    have h1 := two_pow_pred_topBit_le hu
    have h2 : 2 ^ (m - 1) ≤ 2 ^ (topBit u - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let τ := gluePerm hL (by omega : ell < m + 1) σ₀
  have hτ_mem : τ ∈ A (m + 1) u := gluePerm_mem hu hum1 hσ₀
  have hτ_not : τ ∉ Finset.image extend (A m u) := by
    rw [mem_image]
    rintro ⟨σ, _, hσ⟩
    have hval := congrArg (fun ρ : Equiv.Perm (Fin (m + 1)) => (ρ ⟨m, by omega⟩).1) hσ
    have he1 : (extend σ ⟨m, by omega⟩).1 = m := by
      simp [extend, Equiv.ofBijective_apply]
    have he2 : (τ ⟨m, by omega⟩).1 = m - ell := by
      have hm_not : ¬ m < ell := by omega
      have hm_ne : m ≠ ell := by omega
      simp only [τ, gluePerm, Equiv.ofBijective_apply, dif_neg hm_not, if_neg hm_ne]
    rw [he1, he2] at hval
    omega
  have hsub : Finset.image extend (A m u) ⊂ A (m + 1) u := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro ρ hρ
      rw [mem_image] at hρ
      rcases hρ with ⟨σ, hσ, rfl⟩
      exact himg σ hσ
    · intro heq
      rw [← heq] at hτ_mem
      exact hτ_not hτ_mem
  have hlt := Finset.card_lt_card hsub
  rwa [Finset.card_image_of_injective _ hinj_ext] at hlt

lemma aCard_mono {u a b : ℕ} (hu : 1 ≤ u) (hua : u < 2 ^ (a - 1)) (hab : a ≤ b) :
    aCard a u ≤ aCard b u := by
  induction hab with
  | refl => exact le_rfl
  | @step b hle ih =>
    have ha1 : 1 ≤ a := by
      by_contra h0
      have : a = 0 := by omega
      subst this; simp at hua; omega
    have hub : u < 2 ^ (b - 1) := by
      have hle' : a ≤ b := hle
      have hsub : a - 1 ≤ b - 1 := Nat.sub_le_sub_right hle' 1
      have hpow : 2 ^ (a - 1) ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by norm_num) hsub
      omega
    exact le_trans ih (aCard_lt_aCard_succ hu hub).le

lemma aCard_add_le (u m r : ℕ) (hm : 1 ≤ m) (hu : u < 2 ^ (m - 1)) :
    aCard (m + r) u ≤ (m + r - 1).choose r * aCard m u := by
  classical
  by_cases hr0 : r = 0
  · subst hr0; simp
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have : NeZero (m + r) := ⟨by omega⟩
  have : NeZero r := ⟨hr0⟩
  let T : Finset (Finset (Fin (m + r))) :=
    ((Finset.univ : Finset (Fin (m + r))).erase 0).powersetCard r
  have hT : T.card = (m + r - 1).choose r := by
    have h0 : (0 : Fin (m + r)) ∈ (Finset.univ : Finset (Fin (m + r))) := Finset.mem_univ _
    simp [T, Finset.card_powersetCard, Finset.card_erase_of_mem h0]
  have hprod : (A m u ×ˢ T).card = (m + r - 1).choose r * aCard m u := by
    rw [card_product, hT, mul_comm]; rfl
  rw [← hprod]
  let tailOf (σ : Equiv.Perm (Fin (m + r))) : Finset (Fin (m + r)) :=
    Finset.univ.image (fun j : Fin r => σ ⟨m + j.1, by omega⟩)
  have htailMono : ∀ σ ∈ A (m + r) u, StrictMono (fun j : Fin r => σ ⟨m + j.1, by omega⟩) := by
    intro σ hσ
    rw [mem_A_iff] at hσ
    have step : ∀ b a : ℕ, a < b → ∀ ha : m - 1 + a < m + r, ∀ hb : m - 1 + b < m + r,
        σ ⟨m - 1 + a, ha⟩ < σ ⟨m - 1 + b, hb⟩ := by
      intro b
      induction b with
      | zero => intro _ hab; omega
      | succ b ihb =>
        intro a hab ha hb
        have hnot : (m - 1 + b + 1) ∉ descentSet (m + r) σ := by
          rw [hσ]
          intro hmem
          have := mem_bits_lt_of_lt_two_pow hu hmem
          omega
        have hne : σ ⟨m - 1 + b, by omega⟩ ≠ σ ⟨m - 1 + b + 1, hb⟩ :=
          σ.injective.ne (by simp [Fin.ext_iff])
        have hstep : σ ⟨m - 1 + b, by omega⟩ < σ ⟨m - 1 + b + 1, hb⟩ :=
          lt_of_le_of_ne (not_lt.mp fun hlt => hnot (mem_descentSet.mpr ⟨by omega, hb, by
            simpa [Nat.add_sub_cancel] using hlt⟩)) hne
        have heq : (⟨m - 1 + (b + 1), hb⟩ : Fin (m + r)) = ⟨m - 1 + b + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
        · exact lt_trans (ihb a hlt ha (by omega)) hstep
        · exact hstep
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    have hlt := step (j.1 + 1) (i.1 + 1) (by omega) (by omega) (by omega)
    have he1 : (⟨m - 1 + (i.1 + 1), by omega⟩ : Fin (m + r)) = ⟨m + i.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have he2 : (⟨m - 1 + (j.1 + 1), by omega⟩ : Fin (m + r)) = ⟨m + j.1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [he1, he2] at hlt
    exact hlt
  have htailCard : ∀ σ ∈ A (m + r) u, (tailOf σ).card = r := by
    intro σ hσ
    rw [Finset.card_image_of_injective _ (htailMono σ hσ).injective, card_fin]
  have htailSub : ∀ σ ∈ A (m + r) u, tailOf σ ⊆ (Finset.univ : Finset (Fin (m + r))).erase 0 := by
    intro σ hσ x hx
    rw [mem_image] at hx
    rcases hx with ⟨j, _, rfl⟩
    rw [mem_erase]
    refine ⟨?_, mem_univ _⟩
    have hj := j.isLt
    have hgt : σ ⟨m - 1, by omega⟩ < σ ⟨m + j.1, by omega⟩ := by
      have h0 : σ ⟨m - 1, by omega⟩ < σ ⟨m, by omega⟩ := by
        have hnot : m ∉ descentSet (m + r) σ := by
          rw [mem_A_iff.mp hσ]
          intro hmem
          have := mem_bits_lt_of_lt_two_pow hu hmem
          omega
        have hne : σ ⟨m - 1, by omega⟩ ≠ σ ⟨m, by omega⟩ :=
          σ.injective.ne (by simp [Fin.ext_iff]; omega)
        exact lt_of_le_of_ne (not_lt.mp fun hlt => hnot (mem_descentSet.mpr ⟨hm, by omega, hlt⟩)) hne
      rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hjpos
      · have hej : (⟨m + j.1, by omega⟩ : Fin (m + r)) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hej]; exact h0
      · have hlt0 : (⟨0, hr⟩ : Fin r) < j := hjpos
        have := htailMono σ hσ hlt0
        exact lt_trans h0 (by simpa using this)
    intro hzero
    rw [hzero] at hgt
    exact absurd hgt (not_lt.mpr (Fin.zero_le _))
  refine Finset.card_le_card_of_injOn
    (fun σ => if hσ : σ ∈ A (m + r) u then
      let s := tailOf σ
      let hsc : sᶜ.card = m := by
        have hc := htailCard σ hσ
        change (tailOf σ)ᶜ.card = m
        rw [Finset.card_compl, Fintype.card_fin, hc]
        omega
      let hmem : ∀ i : Fin m, σ ⟨i.1, by omega⟩ ∈ sᶜ := by
        intro i
        rw [mem_compl, mem_image]
        rintro ⟨j, _, hj⟩
        have := congrArg Fin.val (σ.injective hj)
        dsimp at this; omega
      let pf : Fin m → Fin m := fun i => (sᶜ.orderIsoOfFin hsc).symm ⟨σ ⟨i.1, by omega⟩, hmem i⟩
      have hpinj : Function.Injective pf := by
        intro a b hab
        have h1 := congrArg (sᶜ.orderIsoOfFin hsc) hab
        simp only [pf, OrderIso.apply_symm_apply, Subtype.mk.injEq] at h1
        exact Fin.ext (congrArg (Fin.val : Fin (m + r) → ℕ) (σ.injective h1))
      (Equiv.ofBijective pf (Finite.injective_iff_bijective.mp hpinj), s)
    else (1, ∅)) ?_ ?_
  · intro σ hσ
    rw [Finset.mem_coe] at hσ
    dsimp only
    rw [dif_pos hσ]
    rw [mem_coe, mem_product, mem_A_iff, mem_powersetCard]
    refine ⟨?_, htailSub σ hσ, htailCard σ hσ⟩
    have hsc : (tailOf σ)ᶜ.card = m := by
      have hc := htailCard σ hσ
      rw [Finset.card_compl, Fintype.card_fin, hc]; omega
    ext t
    rw [mem_descentSet, ← mem_A_iff.mp hσ, mem_descentSet]
    constructor
    · rintro ⟨ht1, htm, hlt⟩
      refine ⟨ht1, by omega, ?_⟩
      simp only [Equiv.ofBijective_apply] at hlt
      rw [← ((tailOf σ)ᶜ.orderIsoOfFin hsc).lt_iff_lt] at hlt
      simpa using hlt
    · rintro ⟨ht1, htmr, hlt⟩
      have htm : t < m := by
        have hmem : t ∈ bits u := by
          rw [← mem_A_iff.mp hσ]; exact mem_descentSet.mpr ⟨ht1, htmr, hlt⟩
        have := mem_bits_lt_of_lt_two_pow hu hmem
        omega
      refine ⟨ht1, htm, ?_⟩
      simp only [Equiv.ofBijective_apply]
      rw [← ((tailOf σ)ᶜ.orderIsoOfFin hsc).lt_iff_lt]
      simpa using hlt
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    rw [Finset.mem_coe] at hσ₁ hσ₂
    dsimp only at heq
    rw [dif_pos hσ₁, dif_pos hσ₂] at heq
    have hs_eq : tailOf σ₁ = tailOf σ₂ := (Prod.ext_iff.mp heq).2
    have hp_eq := (Prod.ext_iff.mp heq).1
    ext i
    by_cases hi : i.1 < m
    · have hpi := congrArg (fun π : Equiv.Perm (Fin m) => π ⟨i.1, hi⟩) hp_eq
      simp only [Equiv.ofBijective_apply] at hpi
      have hsc₁ : (tailOf σ₁)ᶜ.card = m := by
        have hc := htailCard σ₁ hσ₁
        rw [Finset.card_compl, Fintype.card_fin, hc]; omega
      have hsc₂ : (tailOf σ₂)ᶜ.card = m := by
        have hc := htailCard σ₂ hσ₂
        rw [Finset.card_compl, Fintype.card_fin, hc]; omega
      have h1 := congrArg (fun x : Fin m => ((tailOf σ₁)ᶜ.orderIsoOfFin hsc₁ x : Fin (m + r))) hpi
      have hs1c : (tailOf σ₁)ᶜ = (tailOf σ₂)ᶜ := by rw [hs_eq]
      simp only [OrderIso.apply_symm_apply] at h1
      have hcoe : ∀ (s₁ s₂ : Finset (Fin (m + r))) (he : s₁ = s₂)
          (h₁ : s₁.card = m) (h₂ : s₂.card = m) (x : Fin m),
          ((s₁.orderIsoOfFin h₁) x : Fin (m + r)) = ((s₂.orderIsoOfFin h₂) x : Fin (m + r)) := by
        rintro s₁ _ rfl h₁ h₂ x; rfl
      rw [hcoe _ _ hs1c _ hsc₂] at h1
      simp only [OrderIso.apply_symm_apply] at h1
      exact congrArg Fin.val h1
    · have him : m ≤ i.1 := Nat.le_of_not_lt hi
      have h1 := Finset.orderEmbOfFin_unique (htailCard σ₁ hσ₁)
        (fun j => mem_image_of_mem _ (mem_univ j)) (htailMono σ₁ hσ₁)
      have h2 := Finset.orderEmbOfFin_unique (htailCard σ₂ hσ₂)
        (fun j => mem_image_of_mem _ (mem_univ j)) (htailMono σ₂ hσ₂)
      have h3 : ((tailOf σ₁).orderEmbOfFin (htailCard σ₁ hσ₁) : Fin r → Fin (m + r)) =
          (tailOf σ₂).orderEmbOfFin (htailCard σ₂ hσ₂) := by
        have : ∀ (s₁ s₂ : Finset (Fin (m + r))) (he : s₁ = s₂)
            (h₁ : s₁.card = r) (h₂ : s₂.card = r),
            (s₁.orderEmbOfFin h₁ : Fin r → Fin (m + r)) = s₂.orderEmbOfFin h₂ := by
          rintro s₁ _ rfl h₁ h₂; rfl
        exact this _ _ hs_eq _ _
      have hj := congrFun (h1.trans (h3.trans h2.symm)) ⟨i.1 - m, by omega⟩
      dsimp only at hj
      have heq_i : (⟨m + (i.1 - m), by omega⟩ : Fin (m + r)) = i := Fin.ext (by dsimp; omega)
      rw [heq_i] at hj
      exact congrArg Fin.val hj

/-! ### Part 3: Characterization of `P k (-1) = 0` -/

noncomputable def S (k : ℕ) : ℚ := (-1) ^ topBit k * P k (-1)

lemma S_zero : S 0 = 1 := by
  unfold S
  rw [topBit_zero, P_zero]
  norm_num

lemma S_two_pow_add {L u : ℕ} (hL : 1 ≤ L) (hu : u < 2 ^ (L - 1)) :
    S (2 ^ (L - 1) + u) =
      (aCard L u : ℚ) - (-1) ^ (L + topBit u) * S u := by
  have htop : topBit (2 ^ (L - 1) + u) = L := by
    have hk : 1 ≤ 2 ^ (L - 1) + u := by have := Nat.one_le_two_pow (n := L - 1); omega
    unfold topBit
    rw [if_neg (by omega)]
    have hpowL : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ, mul_two]
    have hlog : Nat.log 2 (2 ^ (L - 1) + u) = L - 1 := by
      refine le_antisymm ?_ (Nat.le_log_of_pow_le (by norm_num) (by omega))
      exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hL]; omega))
    rw [hlog, Nat.sub_add_cancel hL]
  unfold S
  rw [htop, P_top_bit hL hu (-1), binom_neg_one, P_natCast_eq_aCard u L hu]
  have hpow1 : (-1 : ℚ) ^ L * (-1 : ℚ) ^ L = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hpow2 : (-1 : ℚ) ^ (2 * topBit u) = 1 := by rw [pow_mul]; norm_num
  have hpowL : (-1 : ℚ) ^ L * ((aCard L u : ℚ) * (-1 : ℚ) ^ L) = (aCard L u : ℚ) := by
    calc (-1 : ℚ) ^ L * ((aCard L u : ℚ) * (-1 : ℚ) ^ L)
        = (aCard L u : ℚ) * ((-1 : ℚ) ^ L * (-1 : ℚ) ^ L) := by ring
      _ = (aCard L u : ℚ) := by rw [hpow1, mul_one]
  rw [mul_add, mul_neg, hpowL, add_comm, ← sub_eq_add_neg]
  congr 1
  calc (-1 : ℚ) ^ L * P u (-1)
      = ((-1 : ℚ) ^ L * (-1 : ℚ) ^ topBit u) * ((-1 : ℚ) ^ topBit u * P u (-1)) := by
        rw [mul_assoc, ← mul_assoc ((-1 : ℚ) ^ topBit u) _ _, ← pow_add, ← two_mul, hpow2, one_mul]
    _ = (-1 : ℚ) ^ (L + topBit u) * ((-1 : ℚ) ^ topBit u * P u (-1)) := by
        rw [pow_add]

lemma S_all_ones {n : ℕ} (hn : 1 ≤ n) : S (2 ^ n - 1) = (n + 1 : ℚ) := by
  have htop : topBit (2 ^ n - 1) = n := by
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    unfold topBit
    rw [if_neg (by omega)]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
    have h1 := Nat.one_le_two_pow (n := n - 1)
    have hlog : Nat.log 2 (2 ^ n - 1) = n - 1 := by
      refine le_antisymm ?_ (Nat.le_log_of_pow_le (by norm_num) (by omega))
      exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn]; omega))
    rw [hlog, Nat.sub_add_cancel hn]
  unfold S
  rw [htop, P_all_ones, show (-1 : ℚ) - 1 = -2 by norm_num, binom_neg_two]
  have hpow1 : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [← mul_assoc, hpow1, one_mul]
  push_cast; ring

lemma S_spec : ∀ k : ℕ,
    0 ≤ S k ∧ S k ≤ (aCard (topBit k + 2) k : ℚ) ∧
      (S k = (aCard (topBit k + 2) k : ℚ) ↔ k = 2 ^ topBit k - 1) ∧
      (S k = 0 ↔ (∃ m, k = 2 ^ (2 * m + 1)) ∨ (∃ j ≥ 1, k = 3 * 2 ^ j - 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      rw [S_zero, topBit_zero, aCard_zero]
      refine ⟨by norm_num, by norm_num, by simp, ⟨fun h => by norm_num at h, ?_⟩⟩
      rintro (⟨m, hm⟩ | ⟨j, hj, hj'⟩)
      · have := Nat.one_le_two_pow (n := 2 * m + 1); omega
      · have : 2 ≤ 2 ^ j := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        omega
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let L := topBit k
      let u := k - 2 ^ (L - 1)
      have hL : 1 ≤ L := topBit_pos hk1
      have hpow : 2 ^ (L - 1) ≤ k := two_pow_pred_topBit_le hk1
      have hu : u < 2 ^ (L - 1) := sub_topBit_lt hk1
      have hku : k = 2 ^ (L - 1) + u := by omega
      have huk : u < k := by have := Nat.one_le_two_pow (n := L - 1); omega
      have hk_lt : k < 2 ^ (L + 1) := by
        have hltL : k < 2 ^ L := lt_two_pow_topBit k
        have : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact lt_of_lt_of_le hltL this
      have hP_L2 : (aCard (L + 2) k : ℚ) =
          ((L + 2).choose 2 : ℚ) * (aCard L u : ℚ) - (aCard (L + 2) u : ℚ) := by
        have h1 : k < 2 ^ ((L + 2) - 1) := by
          have : L + 2 - 1 = L + 1 := by omega
          rw [this]; exact hk_lt
        have h2 : u < 2 ^ ((L + 2) - 1) := lt_trans huk h1
        rw [← P_natCast_eq_aCard k (L + 2) h1, hku, P_top_bit hL hu ((L + 2 : ℕ) : ℚ),
          P_natCast_eq_aCard u (L + 2) h2, P_natCast_eq_aCard u L hu, binom_natCast]
        have hch : (L + 2).choose L = (L + 2).choose 2 := by
          rw [← Nat.choose_symm (by omega : L ≤ L + 2)]; simp
        rw [hch]
        ring
      have hP_lo : ((L + 1 : ℕ) : ℚ) * (aCard L u : ℚ) ≤ (aCard (L + 2) k : ℚ) := by
        have hadd := aCard_add_le u L 2 hL hu
        have haddQ : (aCard (L + 2) u : ℚ) ≤ ((L + 1).choose 2 : ℚ) * (aCard L u : ℚ) := by
          exact_mod_cast hadd
        have hpascal : ((L + 2).choose 2 : ℚ) - ((L + 1).choose 2 : ℚ) = (L : ℚ) + 1 := by
          have hnat : (L + 2).choose 2 = (L + 1).choose 2 + (L + 1).choose 1 := by
            rw [Nat.choose_succ_succ, add_comm]
          have hnat1 : (L + 1).choose 1 = L + 1 := Nat.choose_one_right (L + 1)
          rw [hnat, hnat1]
          push_cast; ring
        have hmul := congrArg (· * (aCard L u : ℚ)) hpascal
        have hmul2 : ((L + 2).choose 2 : ℚ) * (aCard L u : ℚ) -
            ((L + 1).choose 2 : ℚ) * (aCard L u : ℚ) = ((L + 1 : ℕ) : ℚ) * (aCard L u : ℚ) := by
          push_cast; linarith
        rw [hP_L2]
        linarith
      have hS := S_two_pow_add hL hu
      rw [← hku] at hS
      by_cases hu0 : u = 0
      · have hkeq : k = 2 ^ (L - 1) := by omega
        have ha1 : aCard L 0 = 1 := aCard_zero L
        have ha2 : aCard (L + 2) 0 = 1 := aCard_zero (L + 2)
        have hS0 : S k = 1 - (-1) ^ L := by
          rw [hS, hu0, ha1, S_zero, topBit_zero, add_zero]
          ring
        have hP_val : (aCard (L + 2) k : ℚ) = ((L + 2).choose 2 : ℚ) - 1 := by
          rw [hP_L2, hu0, ha1, ha2]; ring
        by_cases hL1 : L = 1
        · have hk_eq : k = 1 := by rw [hkeq, hL1]; norm_num
          subst hk_eq
          have hLval : L = 1 := hL1
          have hS1 : S 1 = 2 := by rw [hS0, hLval]; norm_num
          have hP1 : (aCard (topBit 1 + 2) 1 : ℚ) = 2 := by
            change (aCard (L + 2) 1 : ℚ) = 2
            rw [hP_val, hLval]; norm_num
          rw [hS1, hP1]
          refine ⟨by norm_num, by norm_num, ?_, ?_⟩
          · constructor <;> intro _
            · change 1 = 2 ^ L - 1; rw [hLval]; norm_num
            · rfl
          · constructor
            · intro h; norm_num at h
            · rintro (⟨m, hm⟩ | ⟨j, hj, hj'⟩)
              · have : 2 ≤ 2 ^ (2 * m + 1) := by
                  calc 2 = 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
                omega
              · have : 2 ≤ 2 ^ j := by
                  calc 2 = 2 ^ 1 := by norm_num
                    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
                omega
        · have hL2 : 2 ≤ L := by omega
          have hch6 : (6 : ℚ) ≤ ((L + 2).choose 2 : ℚ) := by
            have h1 : 4 ≤ L + 2 := by omega
            have h2 : (4 : ℕ).choose 2 ≤ (L + 2).choose 2 := Nat.choose_le_choose 2 h1
            have h3 : 6 ≤ (L + 2).choose 2 := Nat.le_trans (by decide : 6 ≤ (4 : ℕ).choose 2) h2
            exact_mod_cast h3
          have hne_full : k ≠ 2 ^ L - 1 := by
            intro heq
            have h3 : 2 ^ (L - 1) = 2 ^ L - 1 := hkeq.symm.trans heq
            have hpowL : 2 ^ L = 2 * 2 ^ (L - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ, mul_comm]
            have h2ge : 2 ≤ 2 ^ (L - 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          rcases Nat.even_or_odd L with ⟨m, hm⟩ | ⟨m, hm⟩
          · have hm1 : 1 ≤ m := by omega
            have hpowL : (-1 : ℚ) ^ L = 1 := by
              rw [hm, ← two_mul, pow_mul]; norm_num
            have hSz : S k = 0 := by rw [hS0, hpowL]; norm_num
            have hPpos : 5 ≤ (aCard (L + 2) k : ℚ) := by linarith
            rw [hSz]
            refine ⟨le_rfl, by linarith, ?_, ?_⟩
            · constructor
              · intro h; exfalso; linarith
              · intro h; exact absurd h hne_full
            · constructor
              · intro _; left; refine ⟨m - 1, ?_⟩
                rw [hkeq, hm]
                congr 1; omega
              · intro _; rfl
          · have hpowL : (-1 : ℚ) ^ L = -1 := by
              rw [hm, pow_add, pow_mul]; norm_num
            have hS2 : S k = 2 := by rw [hS0, hpowL]; norm_num
            have hPpos : 5 ≤ (aCard (L + 2) k : ℚ) := by linarith
            rw [hS2]
            refine ⟨by norm_num, by linarith, ?_, ?_⟩
            · constructor
              · intro h; exfalso; linarith
              · intro h; exact absurd h hne_full
            · constructor
              · intro h; norm_num at h
              · rintro (⟨r, hr⟩ | ⟨j, hj, hj'⟩)
                · have hpoweq : 2 ^ (L - 1) = 2 ^ (2 * r + 1) := hkeq.symm.trans hr
                  have hexp := (Nat.pow_right_injective (by norm_num : 1 < 2)) hpoweq
                  omega
                · have hdiv : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
                  have heven : 2 ∣ k := by rw [hkeq]; exact dvd_pow_self 2 (by omega)
                  rcases hdiv with ⟨q, hq⟩
                  rcases heven with ⟨p, hp⟩
                  have h2q : 2 ≤ 2 * q := by
                    rw [← hq]
                    calc 2 = 2 ^ 1 := by norm_num
                      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
                  omega
      · have hu1 : 1 ≤ u := Nat.pos_of_ne_zero hu0
        let ell := topBit u
        have hell1 : 1 ≤ ell := topBit_pos hu1
        have hellL : ell < L := by
          by_contra hge
          have hupow := two_pow_pred_topBit_le hu1
          have h2 : 2 ^ (L - 1) ≤ 2 ^ (topBit u - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        obtain ⟨hSu_nn, hSu_le, hSu_eq, hSu_z⟩ := ih u huk
        have haLu : 1 ≤ aCard L u := one_le_aCard u L hu
        have hstep1 : (aCard (ell + 2) u : ℚ) ≤ ((ell + 1 : ℕ) : ℚ) * (aCard (ell + 1) u : ℚ) := by
          have hue1 : u < 2 ^ ((ell + 1) - 1) := by
            rw [Nat.add_sub_cancel]; exact lt_two_pow_topBit u
          have hle := aCard_add_le u (ell + 1) 1 (by omega) hue1
          have hle' : aCard (ell + 2) u ≤ (ell + 1) * aCard (ell + 1) u := by
            simpa [Nat.choose_one_right] using hle
          exact_mod_cast hle'
        have hmono_el : aCard (ell + 1) u ≤ aCard L u := by
          have hue1 : u < 2 ^ ((ell + 1) - 1) := by
            rw [Nat.add_sub_cancel]; exact lt_two_pow_topBit u
          exact aCard_mono hu1 hue1 (by omega)
        have hstep2 : S u ≤ (L : ℚ) * (aCard L u : ℚ) := by
          have h1 : ((ell : ℚ) + 1) ≤ (L : ℚ) := by exact_mod_cast (by omega : ell + 1 ≤ L)
          have h2 : (aCard (ell + 1) u : ℚ) ≤ (aCard L u : ℚ) := by exact_mod_cast hmono_el
          change S u ≤ (aCard (ell + 2) u : ℚ) at hSu_le
          push_cast at hstep1
          have hmul : ((ell : ℚ) + 1) * (aCard (ell + 1) u : ℚ) ≤ (L : ℚ) * (aCard L u : ℚ) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          linarith
        have hSk_le : S k ≤ (aCard (L + 2) k : ℚ) := by
          push_cast at hP_lo
          have hdist : ((L : ℚ) + 1) * (aCard L u : ℚ) = (L : ℚ) * (aCard L u : ℚ) + (aCard L u : ℚ) := by
            ring
          have hpar : (-1 : ℚ) ^ (L + ell) = 1 ∨ (-1 : ℚ) ^ (L + ell) = -1 := by
            rcases Nat.even_or_odd (L + ell) with ⟨m, hm⟩ | ⟨m, hm⟩
            · left; rw [hm, ← two_mul, pow_mul]; norm_num
            · right; rw [hm, pow_add, pow_mul]; norm_num
          rcases hpar with hp | hp
          · have : S k = (aCard L u : ℚ) - S u := by rw [hS]; rw [hp, one_mul]
            linarith
          · have : S k = (aCard L u : ℚ) + S u := by rw [hS]; rw [hp]; ring
            linarith
        have hSk_nn : 0 ≤ S k := by
          rcases Nat.even_or_odd (L + ell) with ⟨m, hm⟩ | ⟨m, hm⟩
          · have hp : (-1 : ℚ) ^ (L + ell) = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
            have hdiff : ell + 2 ≤ L := by omega
            have hue2 : u < 2 ^ ((ell + 2) - 1) := by
              have : ell + 2 - 1 = ell + 1 := by omega
              rw [this]
              have hlt_e : u < 2 ^ ell := lt_two_pow_topBit u
              have : 2 ^ ell ≤ 2 ^ (ell + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              exact lt_of_lt_of_le hlt_e this
            have hmono_el2 : (aCard (ell + 2) u : ℚ) ≤ (aCard L u : ℚ) := by
              exact_mod_cast aCard_mono hu1 hue2 hdiff
            have : S k = (aCard L u : ℚ) - S u := by rw [hS]; rw [hp, one_mul]
            change S u ≤ (aCard (ell + 2) u : ℚ) at hSu_le
            linarith
          · have hp : (-1 : ℚ) ^ (L + ell) = -1 := by rw [hm, pow_add, pow_mul]; norm_num
            have : S k = (aCard L u : ℚ) + S u := by rw [hS]; rw [hp]; ring
            have : (0 : ℚ) ≤ (aCard L u : ℚ) := by positivity
            linarith
        have hSk_eq : S k = (aCard (L + 2) k : ℚ) ↔ k = 2 ^ L - 1 := by
          constructor
          · intro heq
            change S k = (aCard (L + 2) k : ℚ) at heq
            have hS_bound : S k ≤ (aCard L u : ℚ) + S u := by
              rw [hS]
              rcases Nat.even_or_odd (L + ell) with ⟨m, hm⟩ | ⟨m, hm⟩
              · have hp : (-1 : ℚ) ^ (L + ell) = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
                change (aCard L u : ℚ) - (-1) ^ (L + ell) * S u ≤ _
                rw [hp]; linarith
              · have hp : (-1 : ℚ) ^ (L + ell) = -1 := by
                  rw [hm, pow_add, pow_mul]; norm_num
                change (aCard L u : ℚ) - (-1) ^ (L + ell) * S u ≤ _
                rw [hp]; linarith
            push_cast at hP_lo hstep1
            have hdist : ((L : ℚ) + 1) * (aCard L u : ℚ) = (L : ℚ) * (aCard L u : ℚ) + (aCard L u : ℚ) := by
              ring
            have hL_eq : ell + 1 = L := by
              by_contra hne
              have hlt_L : ell + 1 < L := by omega
              have hlt1 : ((ell : ℚ) + 1) < (L : ℚ) := by exact_mod_cast hlt_L
              have ha_pos : (0 : ℚ) < (aCard L u : ℚ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one haLu
              have h2 : (aCard (ell + 1) u : ℚ) ≤ (aCard L u : ℚ) := by exact_mod_cast hmono_el
              change S u ≤ (aCard (ell + 2) u : ℚ) at hSu_le
              have hlt_Su : S u < (L : ℚ) * (aCard L u : ℚ) := by
                calc S u ≤ ((ell : ℚ) + 1) * (aCard (ell + 1) u : ℚ) := by linarith
                  _ ≤ ((ell : ℚ) + 1) * (aCard L u : ℚ) := mul_le_mul_of_nonneg_left h2 (by positivity)
                  _ < (L : ℚ) * (aCard L u : ℚ) := mul_lt_mul_of_pos_right hlt1 ha_pos
              linarith
            have hSu_top : S u = (aCard (ell + 2) u : ℚ) := by
              have h1 : (aCard (ell + 1) u : ℚ) = (aCard L u : ℚ) := by rw [← hL_eq]
              have h2 : S u = (L : ℚ) * (aCard L u : ℚ) := by linarith
              have h3 : (L : ℚ) * (aCard L u : ℚ) =
                  ((ell : ℚ) + 1) * (aCard (ell + 1) u : ℚ) := by rw [← hL_eq]; push_cast; ring
              change S u ≤ (aCard (ell + 2) u : ℚ) at hSu_le
              linarith
            have hu_full : u = 2 ^ ell - 1 := hSu_eq.mp hSu_top
            have hpowL : 2 ^ L = 2 ^ ell + 2 ^ ell := by
              rw [← hL_eq, pow_succ]; ring
            have h2ell := Nat.one_le_two_pow (n := ell)
            have hLsub : L - 1 = ell := by omega
            have hku' : k = 2 ^ ell + u := by rw [hku, hLsub]
            omega
          · intro hfull
            have hSfull : S k = (L + 1 : ℚ) := by rw [hfull]; exact S_all_ones hL
            have hPfull : (aCard (L + 2) k : ℚ) = (L + 1 : ℚ) := by
              have h1 : k < 2 ^ ((L + 2) - 1) := by
                have : L + 2 - 1 = L + 1 := by omega
                rw [this]; exact hk_lt
              rw [← P_natCast_eq_aCard k (L + 2) h1, hfull, P_all_ones]
              have : ((L + 2 : ℕ) : ℚ) - 1 = ((L + 1 : ℕ) : ℚ) := by push_cast; ring
              rw [this, binom_natCast, show (L + 1).choose L = L + 1 by
                rw [← Nat.choose_symm (by omega : L ≤ L + 1)]; simp]
              push_cast; ring
            rw [hSfull, hPfull]
        have hSk_z : S k = 0 ↔ (∃ m, k = 2 ^ (2 * m + 1)) ∨ (∃ j ≥ 1, k = 3 * 2 ^ j - 1) := by
          have hnot_pow2 : ¬ ∃ m, k = 2 ^ (2 * m + 1) := by
            rintro ⟨m, hm⟩
            have h1 : 2 ^ (L - 1) < 2 ^ (2 * m + 1) := by rw [← hm]; omega
            have h2 : 2 ^ (2 * m + 1) < 2 ^ L := by rw [← hm]; exact lt_two_pow_topBit k
            have hl1 : L - 1 < 2 * m + 1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
            have hl2 : 2 * m + 1 < L := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
            omega
          rcases Nat.even_or_odd (L + ell) with ⟨m, hm⟩ | ⟨m, hm⟩
          · have hp : (-1 : ℚ) ^ (L + ell) = 1 := by rw [hm, ← two_mul, pow_mul]; norm_num
            have hdiff : ell + 2 ≤ L := by omega
            have hSk_eq_sub : S k = (aCard L u : ℚ) - S u := by
              rw [hS]; rw [hp, one_mul]
            have hue2 : u < 2 ^ ((ell + 2) - 1) := by
              have : ell + 2 - 1 = ell + 1 := by omega
              rw [this]
              have hlt_e : u < 2 ^ ell := lt_two_pow_topBit u
              have : 2 ^ ell ≤ 2 ^ (ell + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              exact lt_of_lt_of_le hlt_e this
            constructor
            · intro hz
              right
              have hle1 : aCard (ell + 2) u ≤ aCard L u := aCard_mono hu1 hue2 hdiff
              have heq1 : (aCard L u : ℚ) = S u := by linarith
              have heq_a : aCard (ell + 2) u = aCard L u := by
                have : (aCard (ell + 2) u : ℚ) = (aCard L u : ℚ) := by
                  have hleQ : (aCard (ell + 2) u : ℚ) ≤ (aCard L u : ℚ) := by exact_mod_cast hle1
                  change S u ≤ (aCard (ell + 2) u : ℚ) at hSu_le
                  linarith
                exact_mod_cast this
              have hL_eq : L = ell + 2 := by
                by_contra hne
                have hlt_d : ell + 2 < L := by omega
                have hlt1 : aCard (ell + 2) u < aCard (ell + 3) u := by
                  simpa [show ell + 2 + 1 = ell + 3 by rfl] using aCard_lt_aCard_succ hu1 hue2
                have hue3 : u < 2 ^ ((ell + 3) - 1) := by
                  have hsub3 : ell + 3 - 1 = ell + 2 := by omega
                  rw [hsub3]
                  have hlt_e : u < 2 ^ ell := lt_two_pow_topBit u
                  have : 2 ^ ell ≤ 2 ^ (ell + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
                  exact lt_of_lt_of_le hlt_e this
                have hle2 : aCard (ell + 3) u ≤ aCard L u := aCard_mono hu1 hue3 (by omega)
                omega
              have hSu_top : S u = (aCard (ell + 2) u : ℚ) := by
                have : (aCard (ell + 2) u : ℚ) = (aCard L u : ℚ) := by rw [heq_a]
                linarith
              have hu_full : u = 2 ^ ell - 1 := hSu_eq.mp hSu_top
              refine ⟨ell, hell1, ?_⟩
              have hpow1 : 2 ^ (L - 1) = 2 * 2 ^ ell := by
                rw [show L - 1 = ell + 1 by omega, pow_succ]; ring
              have := Nat.one_le_two_pow (n := ell)
              omega
            · rintro (hpow2 | ⟨j, hj, hkj⟩)
              · exact absurd hpow2 hnot_pow2
              · have hpow_j : 2 ^ (j + 1) ≤ k := by
                  have := Nat.one_le_two_pow (n := j)
                  rw [hkj, pow_succ]; omega
                have hlt_j : k < 2 ^ (j + 2) := by
                  rw [hkj, pow_succ, pow_succ]; omega
                have hL_eq : L = j + 2 := by
                  unfold L topBit
                  rw [if_neg hk0]
                  have hlog : Nat.log 2 k = j + 1 := by
                    refine le_antisymm ?_ (Nat.le_log_of_pow_le (by norm_num) hpow_j)
                    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hk0 hlt_j)
                  rw [hlog]
                have hu_eq : u = 2 ^ j - 1 := by
                  have hpow1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
                  have := Nat.one_le_two_pow (n := j)
                  have hLsub : L - 1 = j + 1 := by omega
                  have hku' : k = 2 ^ (j + 1) + u := by rw [hku, hLsub]
                  omega
                have hell_eq : ell = j := by
                  unfold ell topBit
                  rw [if_neg hu0, hu_eq]
                  have hpow1 : 2 ^ j = 2 * 2 ^ (j - 1) := by
                    conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ, mul_comm]
                  have := Nat.one_le_two_pow (n := j - 1)
                  have hlog : Nat.log 2 (2 ^ j - 1) = j - 1 := by
                    refine le_antisymm ?_ (Nat.le_log_of_pow_le (by norm_num) (by omega))
                    exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by rw [← hu_eq]; exact hu0) (by
                      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hj]; omega))
                  rw [hlog, Nat.sub_add_cancel hj]
                have hSu_top : S u = (aCard (topBit u + 2) u : ℚ) :=
                  hSu_eq.mpr (by rw [show topBit u = j from hell_eq, hu_eq])
                change S u = (aCard (ell + 2) u : ℚ) at hSu_top
                rw [hSk_eq_sub, hL_eq, ← hell_eq, hSu_top, sub_self]
          · have hp : (-1 : ℚ) ^ (L + ell) = -1 := by rw [hm, pow_add, pow_mul]; norm_num
            have hSk_eq_add : S k = (aCard L u : ℚ) + S u := by
              rw [hS]; rw [hp]; ring
            have hpos : 1 ≤ S k := by
              have : (1 : ℚ) ≤ (aCard L u : ℚ) := by exact_mod_cast haLu
              linarith
            refine ⟨fun hz => by exfalso; linarith, ?_⟩
            rintro (hpow2 | ⟨j, hj, hkj⟩)
            · exact absurd hpow2 hnot_pow2
            · exfalso
              have hpow_j : 2 ^ (j + 1) ≤ k := by
                have := Nat.one_le_two_pow (n := j)
                rw [hkj, pow_succ]; omega
              have hlt_j : k < 2 ^ (j + 2) := by
                rw [hkj, pow_succ, pow_succ]; omega
              have hL_eq : L = j + 2 := by
                unfold L topBit
                rw [if_neg hk0]
                have hlog : Nat.log 2 k = j + 1 := by
                  refine le_antisymm ?_ (Nat.le_log_of_pow_le (by norm_num) hpow_j)
                  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hk0 hlt_j)
                rw [hlog]
              have hu_eq : u = 2 ^ j - 1 := by
                have hpow1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
                have := Nat.one_le_two_pow (n := j)
                have hLsub : L - 1 = j + 1 := by omega
                have hku' : k = 2 ^ (j + 1) + u := by rw [hku, hLsub]
                omega
              have hell_eq : ell = j := by
                unfold ell topBit
                rw [if_neg hu0, hu_eq]
                have hpow1 : 2 ^ j = 2 * 2 ^ (j - 1) := by
                  conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ, mul_comm]
                have := Nat.one_le_two_pow (n := j - 1)
                have hlog : Nat.log 2 (2 ^ j - 1) = j - 1 := by
                  refine le_antisymm ?_ (Nat.le_log_of_pow_le (by norm_num) (by omega))
                  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by rw [← hu_eq]; exact hu0) (by
                    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hj]; omega))
                rw [hlog, Nat.sub_add_cancel hj]
              omega
        exact ⟨hSk_nn, hSk_le, hSk_eq, hSk_z⟩

/-! ### Part 4: Sequence Enumeration and Generating Function Identity -/

lemma IsTerm_iff (k : ℕ) :
    IsTerm k ↔ (∃ m, k = 2 ^ (2 * m + 1)) ∨ (∃ j ≥ 1, k = 3 * 2 ^ j - 1) := by
  have hS := (S_spec k).2.2.2
  rw [← hS]
  unfold IsTerm S
  have hpow : (-1 : ℚ) ^ topBit k ≠ 0 := pow_ne_zero _ (by norm_num)
  simp [hpow]

def seq (i : ℕ) : ℕ :=
  match i % 3 with
  | 0 => 3 * 4 ^ (i / 3) - 1
  | 1 => 6 * 4 ^ (i / 3) - 1
  | _ => 8 * 4 ^ (i / 3)

lemma seq_three_mul (q : ℕ) : seq (3 * q) = 3 * 4 ^ q - 1 := by
  dsimp only [seq]
  simp [Nat.mul_mod_right, Nat.mul_div_cancel_left q (by norm_num : 0 < 3)]

lemma seq_three_mul_add_one (q : ℕ) : seq (3 * q + 1) = 6 * 4 ^ q - 1 := by
  dsimp only [seq]
  have hmod : (3 * q + 1) % 3 = 1 := by omega
  have hdiv : (3 * q + 1) / 3 = q := by omega
  rw [hmod, hdiv]
  rfl

lemma seq_three_mul_add_two (q : ℕ) : seq (3 * q + 2) = 8 * 4 ^ q := by
  dsimp only [seq]
  have hmod : (3 * q + 2) % 3 = 2 := by omega
  have hdiv : (3 * q + 2) / 3 = q := by omega
  rw [hmod, hdiv]
  rfl

lemma seq_strictMono : StrictMono seq := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have hq : i = 3 * (i / 3) + i % 3 := (Nat.div_add_mod i 3).symm
  have hr : i % 3 < 3 := Nat.mod_lt i (by norm_num)
  have h4 : 1 ≤ 4 ^ (i / 3) := Nat.one_le_pow _ _ (by norm_num)
  rcases Nat.lt_trichotomy (i % 3) 1 with h0 | h1 | h2
  · have hm0 : i % 3 = 0 := by omega
    rw [hq, hm0, add_zero]
    rw [seq_three_mul, seq_three_mul_add_one]
    omega
  · rw [hq, h1]
    rw [seq_three_mul_add_one, show 3 * (i / 3) + 1 + 1 = 3 * (i / 3) + 2 by ring,
      seq_three_mul_add_two]
    omega
  · have hm2 : i % 3 = 2 := by omega
    rw [hq, hm2]
    rw [seq_three_mul_add_two, show 3 * (i / 3) + 2 + 1 = 3 * (i / 3 + 1) by ring,
      seq_three_mul, pow_succ]
    omega

lemma IsTerm_iff_mem_range_seq (k : ℕ) : IsTerm k ↔ ∃ i, seq i = k := by
  rw [IsTerm_iff]
  constructor
  · rintro (⟨m, rfl⟩ | ⟨j, hj, rfl⟩)
    · cases m with
      | zero =>
        refine ⟨0, ?_⟩
        rw [show (0 : ℕ) = 3 * 0 by rfl, seq_three_mul]
        norm_num
      | succ m =>
        refine ⟨3 * m + 2, ?_⟩
        rw [seq_three_mul_add_two]
        have : 2 ^ (2 * (m + 1) + 1) = 8 * 4 ^ m := by
          rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, pow_add, pow_mul]; norm_num; ring
        exact this.symm
    · rcases Nat.even_or_odd j with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine ⟨3 * q, ?_⟩
        rw [seq_three_mul, hq, ← two_mul, pow_mul]
        norm_num
      · refine ⟨3 * q + 1, ?_⟩
        rw [seq_three_mul_add_one, hq, pow_add, pow_mul]
        norm_num; ring
  · rintro ⟨i, rfl⟩
    have hq : i = 3 * (i / 3) + i % 3 := (Nat.div_add_mod i 3).symm
    have hr : i % 3 < 3 := Nat.mod_lt i (by norm_num)
    rcases Nat.lt_trichotomy (i % 3) 1 with h0 | h1 | h2
    · have hm0 : i % 3 = 0 := by omega
      rw [hq, hm0, add_zero, seq_three_mul]
      cases hqq : i / 3 with
      | zero => left; refine ⟨0, by norm_num⟩
      | succ q =>
        right; refine ⟨2 * (q + 1), by omega, ?_⟩
        rw [pow_mul]; norm_num
    · rw [hq, h1, seq_three_mul_add_one]
      right; refine ⟨2 * (i / 3) + 1, by omega, ?_⟩
      rw [pow_add, pow_mul]; norm_num; ring
    · have hm2 : i % 3 = 2 := by omega
      rw [hq, hm2, seq_three_mul_add_two]
      left; refine ⟨i / 3 + 1, ?_⟩
      rw [show 2 * (i / 3 + 1) + 1 = 2 * (i / 3) + 3 by ring, pow_add, pow_mul]
      norm_num; ring

lemma nth_IsTerm_eq_seq (i : ℕ) : Nat.nth IsTerm i = seq i := by
  classical
  have hmem : IsTerm (seq i) := (IsTerm_iff_mem_range_seq _).mpr ⟨i, rfl⟩
  have hcnt : Nat.count IsTerm (seq i) = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (seq i)).filter IsTerm = (Finset.range i).image seq := by
      ext k
      rw [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hk, hterm⟩
        obtain ⟨j, rfl⟩ := (IsTerm_iff_mem_range_seq k).mp hterm
        refine ⟨j, mem_range.mpr ?_, rfl⟩
        exact seq_strictMono.lt_iff_lt.mp hk
      · rintro ⟨j, hj, rfl⟩
        rw [mem_range] at hj
        exact ⟨seq_strictMono hj, (IsTerm_iff_mem_range_seq _).mpr ⟨j, rfl⟩⟩
    rw [hset, Finset.card_image_of_injective _ seq_strictMono.injective, card_range]
  simpa [hcnt] using Nat.nth_count hmem

lemma seq_rec (n : ℕ) : (seq (n + 6) : ℚ) - 5 * (seq (n + 3) : ℚ) + 4 * (seq n : ℚ) = 0 := by
  have hq : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hr : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  have h4 : 1 ≤ 4 ^ (n / 3) := Nat.one_le_pow _ _ (by norm_num)
  have h41 : 1 ≤ 4 ^ (n / 3 + 1) := Nat.one_le_pow _ _ (by norm_num)
  have h42 : 1 ≤ 4 ^ (n / 3 + 2) := Nat.one_le_pow _ _ (by norm_num)
  rcases Nat.lt_trichotomy (n % 3) 1 with h0 | h1 | h2
  · have hm0 : n % 3 = 0 := by omega
    rw [hq, hm0, add_zero, show 3 * (n / 3) + 6 = 3 * (n / 3 + 2) by ring,
      show 3 * (n / 3) + 3 = 3 * (n / 3 + 1) by ring,
      seq_three_mul, seq_three_mul, seq_three_mul]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  · rw [hq, h1, show 3 * (n / 3) + 1 + 6 = 3 * (n / 3 + 2) + 1 by ring,
      show 3 * (n / 3) + 1 + 3 = 3 * (n / 3 + 1) + 1 by ring,
      seq_three_mul_add_one, seq_three_mul_add_one, seq_three_mul_add_one]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  · have hm2 : n % 3 = 2 := by omega
    rw [hq, hm2, show 3 * (n / 3) + 2 + 6 = 3 * (n / 3 + 2) + 2 by ring,
      show 3 * (n / 3) + 2 + 3 = 3 * (n / 3 + 1) + 2 by ring,
      seq_three_mul_add_two, seq_three_mul_add_two, seq_three_mul_add_two]
    push_cast; ring

end OMA.A264613Proof

open PowerSeries OMA.S_oeis_a264613 OMA.A264613Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a264613.main := by
  let f : PowerSeries ℚ := PowerSeries.mk fun i => (Nat.nth IsTerm i : ℚ)
  change f * (1 - 5 * X ^ 3 + 4 * X ^ 6) =
    2 + 5 * X + 8 * X ^ 2 + X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5
  ext n
  have hmul : ∀ (g : PowerSeries ℚ) (c : ℚ) (k : ℕ),
      PowerSeries.coeff n (g * (PowerSeries.C c * X ^ k)) =
        if k ≤ n then c * PowerSeries.coeff (n - k) g else 0 := by
    intro g c k
    rw [← mul_assoc, PowerSeries.coeff_mul_X_pow']
    split_ifs with h
    · rw [mul_comm g (PowerSeries.C c), PowerSeries.coeff_C_mul]
    · rfl
  have hcoeff : PowerSeries.coeff n (f * (1 - 5 * X ^ 3 + 4 * X ^ 6)) =
      PowerSeries.coeff n f -
        (if 3 ≤ n then 5 * PowerSeries.coeff (n - 3) f else 0) +
        (if 6 ≤ n then 4 * PowerSeries.coeff (n - 6) f else 0) := by
    rw [mul_add, mul_sub, mul_one, map_add, map_sub]
    have h5 : (5 : PowerSeries ℚ) * X ^ 3 = PowerSeries.C 5 * X ^ 3 := by
      rw [← map_ofNat PowerSeries.C 5]
    have h4 : (4 : PowerSeries ℚ) * X ^ 6 = PowerSeries.C 4 * X ^ 6 := by
      rw [← map_ofNat PowerSeries.C 4]
    rw [h5, h4, hmul f 5 3, hmul f 4 6]
  have hrhs : PowerSeries.coeff n
      (2 + 5 * X + 8 * X ^ 2 + X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 : PowerSeries ℚ) =
      (if n = 0 then 2 else 0) + (if n = 1 then 5 else 0) + (if n = 2 then 8 else 0) +
        (if n = 3 then 1 else 0) - (if n = 4 then 2 else 0) - (if n = 5 then 8 else 0) := by
    have hc2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := (map_ofNat PowerSeries.C 2).symm
    have hc5 : (5 : PowerSeries ℚ) = PowerSeries.C 5 := (map_ofNat PowerSeries.C 5).symm
    have hc8 : (8 : PowerSeries ℚ) = PowerSeries.C 8 := (map_ofNat PowerSeries.C 8).symm
    rw [map_sub, map_sub, map_add, map_add, map_add]
    rw [hc2, hc5, hc8, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow]
    simp only [mul_ite, mul_one, mul_zero]
  rw [hcoeff, hrhs]
  have hf : ∀ i, PowerSeries.coeff i f = (seq i : ℚ) := by
    intro i
    simp [f, nth_IsTerm_eq_seq]
  rcases n with _ | _ | _ | _ | _ | _ | n
  · simp [hf, show seq 0 = 2 by rw [show (0 : ℕ) = 3 * 0 by rfl, seq_three_mul]; norm_num]
  · simp [hf, show seq 1 = 5 by rw [show (1 : ℕ) = 3 * 0 + 1 by rfl, seq_three_mul_add_one]; norm_num]
  · simp [hf, show seq 2 = 8 by rw [show (2 : ℕ) = 3 * 0 + 2 by rfl, seq_three_mul_add_two]; norm_num]
  · simp [hf, show seq 3 = 11 by rw [show (3 : ℕ) = 3 * 1 by rfl, seq_three_mul]; norm_num,
      show seq 0 = 2 by rw [show (0 : ℕ) = 3 * 0 by rfl, seq_three_mul]; norm_num]; norm_num
  · simp [hf, show seq 4 = 23 by rw [show (4 : ℕ) = 3 * 1 + 1 by rfl, seq_three_mul_add_one]; norm_num,
      show seq 1 = 5 by rw [show (1 : ℕ) = 3 * 0 + 1 by rfl, seq_three_mul_add_one]; norm_num]; norm_num
  · simp [hf, show seq 5 = 32 by rw [show (5 : ℕ) = 3 * 1 + 2 by rfl, seq_three_mul_add_two]; norm_num,
      show seq 2 = 8 by rw [show (2 : ℕ) = 3 * 0 + 2 by rfl, seq_three_mul_add_two]; norm_num]; norm_num
  · simp only [show 3 ≤ n + 6 by omega, show 6 ≤ n + 6 by omega, ↓reduceIte,
      show n + 6 - 3 = n + 3 by omega,
      show n + 6 - 6 = n by omega, hf]
    have hzero : (if n + 6 = 0 then (2 : ℚ) else 0) + (if n + 6 = 1 then 5 else 0) +
        (if n + 6 = 2 then 8 else 0) + (if n + 6 = 3 then 1 else 0) -
        (if n + 6 = 4 then 2 else 0) - (if n + 6 = 5 then 8 else 0) = 0 := by
      simp only [show n + 6 ≠ 0 by omega, show n + 6 ≠ 1 by omega,
        show n + 6 ≠ 2 by omega, show n + 6 ≠ 3 by omega,
        show n + 6 ≠ 4 by omega, show n + 6 ≠ 5 by omega, ↓reduceIte]
      norm_num
    rw [hzero]
    exact seq_rec n
