import OMAStatements.S_oeis_a167152
import Mathlib.Tactic

-- Problem: A167152: Lexicographically earliest injective sequence such that a(n) = A007953(a(a(n))), where A007953 = sum of digits (in base 10).
-- Upstream: formal-conjectures statements/oeis-a167152.lean:0 (declaration OMA.S_oeis_a167152.main)
-- Credit: @pat198707 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a167152

lemma ds_step (y d : ℕ) (hd : d < 10) : digitSum (10 * y + d) = digitSum y + d := by
  unfold digitSum
  rcases Nat.eq_zero_or_pos (10 * y + d) with h | h
  · have h1 : y = 0 := by omega
    have h2 : d = 0 := by omega
    subst h1; subst h2; simp
  · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]
    have h1 : (10 * y + d) % 10 = d := by omega
    have h2 : (10 * y + d) / 10 = y := by omega
    rw [h1, h2, add_comm]

lemma ds_le (x : ℕ) : digitSum x ≤ x := Nat.digit_sum_le 10 x

lemma ds_small (x : ℕ) (h : x < 10) : digitSum x = x := by
  have := ds_step 0 x h
  simpa [digitSum] using this

lemma ds_big (x : ℕ) (h : 10 ≤ x) : digitSum x + 9 ≤ x := by
  have h1 := ds_step (x / 10) (x % 10) (by omega)
  rw [show 10 * (x / 10) + x % 10 = x by omega] at h1
  have := ds_le (x / 10)
  omega

def rep : ℕ → ℕ
  | 0 => 0
  | m + 1 => 10 * rep m + 1

lemma rep_ds (m : ℕ) : digitSum (rep m) = m := by
  induction m with
  | zero => simp [rep, digitSum]
  | succ m ih => rw [rep, ds_step _ _ (by norm_num), ih]

lemma rep_lt (m : ℕ) : rep m < rep (m + 1) := by rw [rep]; omega

lemma rep_mono {m k : ℕ} (h : m < k) : rep m < rep k := strictMono_nat_of_lt_succ rep_lt h

lemma le_rep (m : ℕ) : m ≤ rep m := (strictMono_nat_of_lt_succ rep_lt).le_apply

lemma ds_pow (K x : ℕ) : digitSum (10 ^ K * x) = digitSum x := by
  induction K with
  | zero => simp
  | succ K ih =>
    have := ds_step (10 ^ K * x) 0 (by norm_num)
    rw [ih, add_zero, add_zero] at this
    rw [← this]; congr 1; ring

lemma extend {a : ℕ → ℕ} (ha : IsLexEarliest a) (n w : ℕ) (hn : 1 ≤ n)
    (hw : ∀ i, 1 ≤ i → i < n → a i ≠ w)
    (h1 : (n < w ∧ ((∃ j, 1 ≤ j ∧ j < n ∧ a j = n) → digitSum w = n)) ∨ (w = n ∧ digitSum n = n)) :
    a n ≤ w := by
  obtain ⟨⟨hpos, hinj, hval⟩, hlex⟩ := ha
  set K := w + ∑ i ∈ Finset.range n, a i with hK
  have hKa : ∀ i, i < n → a i ≤ K := by
    intro i hi
    have := Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    omega
  have hX : ∀ m, n < m → K < 10 ^ K * rep m ∧ m < 10 ^ K * rep m := by
    intro m hm
    have e1 := le_rep m
    have e2 : K < 10 ^ K := Nat.lt_pow_self (by norm_num)
    have e4 : 2 ≤ 10 ^ K := by
      have : K ≠ 0 := by omega
      calc 2 ≤ 10 ^ 1 := by norm_num
        _ ≤ 10 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    constructor <;> nlinarith
  have hXm : ∀ m k, m < k → 10 ^ K * rep m < 10 ^ K * rep k := fun m k h =>
    Nat.mul_lt_mul_of_pos_left (rep_mono h) (by positivity)
  let b : ℕ → ℕ := fun m => if m < n then a m else if m = n then w else 10 ^ K * rep m
  have b1 : ∀ m, m < n → b m = a m := fun m h => if_pos h
  have b2 : b n = w := by simp [b]
  have b3 : ∀ m, n < m → b m = 10 ^ K * rep m := fun m h => by
    simp only [b]; rw [if_neg (by omega), if_neg (by omega)]
  have hb : Valid b := by
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      rcases lt_trichotomy m n with h | h | h
      · rw [b1 m h]; exact hpos m hm
      · rw [h, b2]; omega
      · rw [b3 m h]; have := hX m h; omega
    · have key : ∀ i j, 1 ≤ i → i < j → b i ≠ b j := by
        intro i j hi hij
        rcases lt_trichotomy j n with h | h | h
        · rw [b1 j h, b1 i (by omega)]
          intro e
          have := hinj (show 1 ≤ i from hi) (show 1 ≤ j by omega) e
          omega
        · rw [h, b2, b1 i (by omega)]; exact hw i hi (by omega)
        · rw [b3 j h]
          have hj := hX j h
          rcases lt_trichotomy i n with h' | h' | h'
          · rw [b1 i h']; have := hKa i h'; omega
          · rw [h', b2]; omega
          · rw [b3 i h']; have := hXm i j hij; omega
      intro i hi j hj e
      rcases lt_trichotomy i j with h | h | h
      · exact absurd e (key i j hi h)
      · exact h
      · exact absurd e.symm (key j i hj h)
    · have big : ∀ v, n < v → v = digitSum (b v) := by
        intro v hv; rw [b3 v hv, ds_pow, rep_ds]
      intro i hi
      rcases lt_trichotomy i n with h | h | h
      · rw [b1 i h]
        rcases lt_trichotomy (a i) n with h' | h' | h'
        · rw [b1 _ h']; exact hval i hi
        · rw [h', b2]
          rcases h1 with h1 | h1
          · exact (h1.2 ⟨i, hi, h, h'⟩).symm
          · rw [h1.1]; exact h1.2.symm
        · exact big _ h'
      · rw [h, b2]
        rcases h1 with h1 | h1
        · exact big _ h1.1
        · rw [h1.1, b2, h1.1]; exact h1.2.symm
      · rw [b3 i h]; exact big _ (by have := hX i h; omega)
  have := hlex b hb n hn (fun i _ hi => b1 i hi)
  rwa [b2] at this

lemma small {a : ℕ → ℕ} (ha : IsLexEarliest a) : ∀ n, 1 ≤ n → n < 10 → a n = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 h2
    have hw : ∀ i, 1 ≤ i → i < n → a i ≠ n := by
      intro i hi hin; rw [ih i hin hi (by omega)]; omega
    have hle := extend ha n n h1 hw (Or.inr ⟨rfl, ds_small n h2⟩)
    rcases Nat.lt_or_ge (a n) n with h | h
    · have hp := ha.1.1 n h1
      have e := ih (a n) h hp (by omega)
      have := ha.1.2.1 (show 1 ≤ a n from hp) (show 1 ≤ n from h1) e
      omega
    · omega

lemma ds_pred (y : ℕ) : 1 ≤ digitSum y → ∃ y', y' < y ∧ digitSum y' + 1 = digitSum y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro h
    have h1 := ds_step (y / 10) (y % 10) (by omega)
    rw [show 10 * (y / 10) + y % 10 = y by omega] at h1
    rcases Nat.eq_zero_or_pos (y % 10) with h0 | h0
    · have hy : 0 < y := by
        rcases Nat.eq_zero_or_pos y with rfl | h
        · simp [digitSum] at h
        · exact h
      obtain ⟨z, hz, hz'⟩ := ih (y / 10) (by omega) (by omega)
      refine ⟨10 * z, by omega, ?_⟩
      have := ds_step z 0 (by norm_num)
      rw [add_zero, add_zero] at this
      omega
    · refine ⟨y - 1, by omega, ?_⟩
      have := ds_step (y / 10) (y % 10 - 1) (by omega)
      rw [show 10 * (y / 10) + (y % 10 - 1) = y - 1 by omega] at this
      omega

/-- The least number with digit sum `n ≥ 10` ends in 9. -/
lemma least (n : ℕ) (hn : 10 ≤ n) : ∃ x, digitSum x = n ∧ (∀ y, digitSum y = n → x ≤ y) ∧
    x % 10 = 9 ∧ n + 9 ≤ x := by
  classical
  have hex : ∃ x, digitSum x = n := ⟨rep n, rep_ds n⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun y hy => Nat.find_min' hex hy, ?_, ?_⟩
  · by_contra h9
    have hs := Nat.find_spec hex
    set x := Nat.find hex with hx
    have h1 := ds_step (x / 10) (x % 10) (by omega)
    rw [show 10 * (x / 10) + x % 10 = x by omega] at h1
    obtain ⟨z, hz, hz'⟩ := ds_pred (x / 10) (by omega)
    have h2 := ds_step z (x % 10 + 1) (by omega)
    have := Nat.find_min' hex (show digitSum (10 * z + (x % 10 + 1)) = n by omega)
    omega
  · have hs := Nat.find_spec hex
    have h1 := ds_le (Nat.find hex)
    have h2 := ds_big (Nat.find hex) (by omega)
    omega

lemma core {a : ℕ → ℕ} (ha : IsLexEarliest a) : ∀ n, 10 ≤ n →
    ((∃ j, 1 ≤ j ∧ j < n ∧ a j = n) → a n % 10 = 9) ∧
    ((∀ j, 1 ≤ j → j < n → a j ≠ n) →
      ((∀ j, 1 ≤ j → j < n → a j ≠ n + 1) → a n = n + 1) ∧
      ((∃ j, 1 ≤ j ∧ j < n ∧ a j = n + 1) → a n = n + 2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have new : ∀ i, 10 ≤ i → i < n → (∀ j, 1 ≤ j → j < i → a j ≠ i) → a i = i + 1 ∨ a i = i + 2 := by
      intro i hi hin hno
      have h := (ih i hin hi).2 hno
      by_cases hc : ∃ j, 1 ≤ j ∧ j < i ∧ a j = i + 1
      · exact Or.inr (h.2 hc)
      · exact Or.inl (h.1 (fun j h1 h2 h3 => hc ⟨j, h1, h2, h3⟩))
    constructor
    · rintro ⟨j, hj1, hj2, hj3⟩
      obtain ⟨x, hx, hmin, h9, hbig⟩ := least n hn
      have hds : digitSum (a n) = n := by
        have := ha.1.2.2 j hj1; rw [hj3] at this; exact this.symm
      have hle : a n ≤ x := by
        refine extend ha n x (by omega) ?_ (Or.inl ⟨by omega, fun _ => hx⟩)
        intro i hi hin e
        by_cases hs : ∃ k, 1 ≤ k ∧ k < i ∧ a k = i
        · obtain ⟨k, k1, k2, k3⟩ := hs
          have := ha.1.2.2 k k1
          rw [k3, e, hx] at this; omega
        · rcases Nat.lt_or_ge i 10 with h | h
          · have := small ha i hi h; omega
          · rcases new i h hin (fun k h1 h2 h3 => hs ⟨k, h1, h2, h3⟩) with h' | h' <;> omega
      have := hmin _ hds
      have e : a n = x := by omega
      rw [e]; exact h9
    · intro hno
      have hlow : n < a n := by
        by_contra hcon
        have hp := ha.1.1 n (by omega)
        have hv := ha.1.2.2 n (by omega)
        rcases Nat.lt_or_ge (a n) n with h | h
        · rcases Nat.lt_or_ge (a n) 10 with h' | h'
          · have e := small ha (a n) hp h'
            have := ha.1.2.1 (show 1 ≤ a n from hp) (show 1 ≤ n by omega) e
            omega
          · have hun : ∀ k, 1 ≤ k → k < a n → a k ≠ a n := by
              intro k k1 k2 e
              have := ha.1.2.1 (show 1 ≤ k from k1) (show 1 ≤ n by omega) e
              omega
            have hb : 10 ≤ a (a n) := by rcases new _ h' h hun with e | e <;> omega
            have := ds_big _ hb
            rcases new _ h' h hun with e | e <;> omega
        · have e : a n = n := by omega
          rw [e, e] at hv
          have := ds_big n hn
          omega
      constructor
      · intro hfree
        have := extend ha n (n + 1) (by omega) hfree
          (Or.inl ⟨by omega, fun ⟨j, h1, h2, h3⟩ => absurd h3 (hno j h1 h2)⟩)
        omega
      · rintro ⟨j, hj1, hj2, hj3⟩
        -- both occupied values come from indices that occurred before, hence end in 9
        have occ : ∀ i v, 1 ≤ i → i < n → a i = v → (v = n + 1 ∨ v = n + 2) → v % 10 = 9 := by
          intro i v hi hin hv hvn
          rcases Nat.lt_or_ge i 10 with h | h
          · have := small ha i hi h; omega
          · by_cases hs : ∃ k, 1 ≤ k ∧ k < i ∧ a k = i
            · rw [← hv]; exact (ih i hin h).1 hs
            · exfalso
              have hs' : ∀ k, 1 ≤ k → k < i → a k ≠ i := fun k h1 h2 h3 => hs ⟨k, h1, h2, h3⟩
              by_cases hc : ∃ k, 1 ≤ k ∧ k < i ∧ a k = i + 1
              · have := ((ih i hin h).2 hs').2 hc
                obtain ⟨k, k1, k2, k3⟩ := hc
                have hin' : i + 1 = n := by omega
                exact hno k k1 (by omega) (by omega)
              · have := ((ih i hin h).2 hs').1 (fun k h1 h2 h3 => hc ⟨k, h1, h2, h3⟩)
                omega
        have h9 := occ j (n + 1) hj1 hj2 hj3 (Or.inl rfl)
        have hle := extend ha n (n + 2) (by omega)
          (fun i hi hin e => by have := occ i (n + 2) hi hin e (Or.inr rfl); omega)
          (Or.inl ⟨by omega, fun ⟨j, h1, h2, h3⟩ => absurd h3 (hno j h1 h2)⟩)
        have hne : a n ≠ n + 1 := by
          intro e
          have := ha.1.2.1 (show 1 ≤ j from hj1) (show 1 ≤ n by omega) (hj3.trans e.symm)
          omega
        omega

theorem OMA.solution : type_of% @OMA.S_oeis_a167152.main := by
  intro a ha n hn hno
  exact (core ha n hn).2 hno
