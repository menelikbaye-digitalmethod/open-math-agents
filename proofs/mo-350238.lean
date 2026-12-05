import OMAStatements.S_mo_350238
import Mathlib

private lemma sign_addRight_one (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) = (-1 : ℤˣ) ^ (n - 1) := by
  let r : Equiv.Perm (ZMod n) := Equiv.addRight (1 : ZMod n)
  have h1ne0 : (1 : ZMod n) ≠ 0 := by
    intro h1
    have := congrArg ZMod.val h1
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at this
    have : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    omega
  have hsupp : r.support = Finset.univ := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true, r, Equiv.coe_addRight]
    intro h
    exact h1ne0 (by linear_combination h)
  have hcyc : r.IsCycle := by
    refine ⟨0, ?_, fun y _ => ?_⟩
    · simpa [r] using h1ne0
    · refine ⟨(y.val : ℤ), ?_⟩
      rw [zpow_natCast]
      have hiter : ∀ k : ℕ, (r ^ k) 0 = (k : ZMod n) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih]
          simp [r]
      rw [hiter, ZMod.natCast_zmod_val]
  rw [hcyc.sign, hsupp, Finset.card_univ, ZMod.card]
  have hsub : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hsub, pow_succ]
  simp

private def prodSwaps (n : ℕ) : ℕ → Equiv.Perm (ZMod n)
  | 0 => 1
  | k + 1 => Equiv.swap ((k + 1 : ℕ) : ZMod n) (-((k + 1 : ℕ) : ZMod n)) * prodSwaps n k

private lemma sign_neg_odd (n : ℕ) [NeZero n] (hodd : n % 2 = 1) :
    Equiv.Perm.sign (Equiv.neg (ZMod n)) = (-1 : ℤˣ) ^ ((n - 1) / 2) := by
  let m : ℕ := (n - 1) / 2
  have hm_eq : 2 * m + 1 = n := by omega
  have hsign_prod : ∀ k ≤ m, Equiv.Perm.sign (prodSwaps n k) = (-1 : ℤˣ) ^ k := by
    intro k hk
    induction k with
    | zero => simp [prodSwaps]
    | succ k ih =>
      simp only [prodSwaps, map_mul, ih (by omega), pow_succ']
      congr 1
      apply Equiv.Perm.sign_swap
      intro heq
      have h2 : ((2 * (k + 1) : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linear_combination heq
      have hdvd : n ∣ 2 * (k + 1) := (ZMod.natCast_eq_zero_iff _ _).mp h2
      have hpos : 0 < 2 * (k + 1) := by omega
      have hle : n ≤ 2 * (k + 1) := Nat.le_of_dvd hpos hdvd
      omega
  have happly : ∀ k ≤ m, ∀ x : ZMod n,
      (prodSwaps n k) x = if (1 ≤ x.val ∧ x.val ≤ k) ∨ (n - k ≤ x.val) then -x else x := by
    intro k hk
    induction k with
    | zero =>
      intro x
      have hxlt : x.val < n := x.val_lt
      simp only [prodSwaps, Equiv.Perm.one_apply, Nat.sub_zero]
      rw [if_neg (by omega)]
    | succ k ih =>
      intro x
      simp only [prodSwaps, Equiv.Perm.mul_apply, ih (by omega)]
      set a : ZMod n := ((k + 1 : ℕ) : ZMod n)
      have ha_val : a.val = k + 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hna_val : (-a).val = n - (k + 1) := by
        rw [ZMod.neg_val]
        have ha0 : a ≠ 0 := by
          intro h0; have := congrArg ZMod.val h0; rw [ha_val, ZMod.val_zero] at this; omega
        rw [if_neg ha0, ha_val]
      have hxlt : x.val < n := x.val_lt
      by_cases h1 : (1 ≤ x.val ∧ x.val ≤ k) ∨ n - k ≤ x.val
      · rw [if_pos h1, if_pos (by omega)]
        have hnx_val : (-x).val = n - x.val := by
          rw [ZMod.neg_val]
          have hx0 : x ≠ 0 := by
            intro h0; have := congrArg ZMod.val h0; rw [ZMod.val_zero] at this; omega
          rw [if_neg hx0]
        have hne1 : -x ≠ a := fun h => by
          have := congrArg ZMod.val h; rw [hnx_val, ha_val] at this; omega
        have hne2 : -x ≠ -a := fun h => by
          have := congrArg ZMod.val h; rw [hnx_val, hna_val] at this; omega
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      · rw [if_neg h1]
        by_cases hxa : x = a
        · subst hxa
          rw [Equiv.swap_apply_left, if_pos (by rw [ha_val]; omega)]
        · by_cases hxna : x = -a
          · subst hxna
            rw [Equiv.swap_apply_right, if_pos (by rw [hna_val]; omega), neg_neg]
          · have hxv1 : x.val ≠ k + 1 := fun h => hxa (ZMod.val_injective n (by rw [h, ha_val]))
            have hxv2 : x.val ≠ n - (k + 1) := fun h => hxna (ZMod.val_injective n (by rw [h, hna_val]))
            rw [Equiv.swap_apply_of_ne_of_ne hxa hxna, if_neg (by omega)]
  have hs_eq : Equiv.neg (ZMod n) = prodSwaps n m := by
    ext x
    rw [happly m le_rfl x]
    have hxlt : x.val < n := x.val_lt
    by_cases hx0 : x.val = 0
    · rw [if_neg (by omega)]
      have : x = 0 := ZMod.val_injective n (by simpa using hx0)
      subst this; simp
    · rw [if_pos (by omega)]
      rfl
  rw [hs_eq, hsign_prod m le_rfl]

theorem OMA.solution : type_of% @OMA.S_mo_350238.main := by
  intro n _ hn
  rw [Subgroup.closure_le]
  simp only [Set.subset_def, Set.mem_insert_iff, Set.mem_singleton_iff, SetLike.mem_coe,
    Equiv.Perm.mem_alternatingGroup]
  have hiff : (∀ x, (x = Equiv.addRight (1 : ZMod n) ∨ x = Equiv.neg (ZMod n)) →
      Equiv.Perm.sign x = 1) ↔
      (Equiv.Perm.sign (Equiv.addRight (1 : ZMod n)) = 1 ∧
        Equiv.Perm.sign (Equiv.neg (ZMod n)) = 1) := by
    constructor
    · intro h; exact ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
    · rintro ⟨h1, h2⟩ x (rfl | rfl) <;> assumption
  rw [hiff, sign_addRight_one n hn]
  have hneg1 : ∀ k : ℕ, ((-1 : ℤˣ) ^ k = 1) ↔ k % 2 = 0 := by
    intro k
    have hcast : ((-1 : ℤˣ) ^ k = 1) ↔ ((-1 : ℤ) ^ k = 1) := by
      constructor
      · intro h; simpa using congrArg Units.val h
      · intro h; apply Units.ext; simpa using h
    rw [hcast, neg_one_pow_eq_one_iff_even (by norm_num), Nat.even_iff]
  constructor
  · rintro ⟨hr, hs⟩
    have hodd : n % 2 = 1 := by
      have := (hneg1 (n - 1)).mp hr
      omega
    rw [sign_neg_odd n hodd, hneg1] at hs
    omega
  · intro hmod4
    have hodd : n % 2 = 1 := by omega
    rw [sign_neg_odd n hodd, hneg1, hneg1]
    omega
