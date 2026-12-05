import OMAStatements.S_oeis_a119350
import Mathlib

namespace OeisA119350

open OMA.S_oeis_a119350

/-- The bad sums `B k = k * 2^k - 1`. -/
def Bk (k : ℕ) : ℕ := k * 2 ^ k - 1

/-- `c k = k * 2^(k-1) - 1 = (B k - 1) / 2`, the end of the `k`-th full block. -/
def ck (k : ℕ) : ℕ := k * 2 ^ (k - 1) - 1

/-! ### Part I: the greedy characterization of `inS` -/

private lemma i_memo_length (m : ℕ) : (memo m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [memo, ih]

private lemma i_memo_prefix (n j : ℕ) (hj : j < n) :
    (memo n).getD j false = (memo (j + 1)).getD j false := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · rw [memo, List.getD_append _ _ _ _ (by rw [i_memo_length]; exact h)]
      exact ih h
    · subst h; rfl

private lemma i_memo_iff (n j : ℕ) (hj : j < n) :
    (memo n).getD j false = true ↔ inS j := by
  rw [i_memo_prefix n j hj]; rfl

lemma inS_iff (m : ℕ) : inS m ↔ 1 ≤ m ∧ ∀ j < m, inS j → ¬ isBad (m + j) := by
  have e : inS m ↔ (memo (m + 1)).getD m false = true := Iff.rfl
  rw [e, memo, List.getD_append_right _ _ _ _ (by rw [i_memo_length]), i_memo_length,
    Nat.sub_self, List.getD_cons_zero, decide_eq_true_iff]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [i_memo_iff m j hj]

/-! ### Part A: bad numbers and arithmetic -/

private lemma a_mono (j k : ℕ) (h : j ≤ k) : j * 2 ^ j ≤ k * 2 ^ k :=
  Nat.mul_le_mul h (Nat.pow_le_pow_right (by norm_num) h)

private lemma a_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ k * 2 ^ k :=
  Nat.mul_pos hk (Nat.two_pow_pos k)

lemma bad_Bk (k : ℕ) (hk : 1 ≤ k) : isBad (Bk k) := by
  have h1 := a_pos k hk
  have h2 : k ≤ k * 2 ^ k := a_mono k k le_rfl |> fun _ => Nat.le_mul_of_pos_right k (Nat.two_pow_pos k)
  refine ⟨k, Finset.mem_Icc.mpr ⟨hk, ?_⟩, ?_⟩ <;> unfold Bk <;> omega

lemma not_bad (k : ℕ) (hk : 2 ≤ k) (s : ℕ) (h1 : Bk (k - 1) < s) (h2 : s < Bk k) : ¬ isBad s := by
  rintro ⟨j, _, hj⟩
  have p1 := a_pos (k - 1) (by omega)
  have p2 := a_pos k (by omega)
  unfold Bk at h1 h2
  rcases Nat.lt_or_ge j k with h | h
  · have := a_mono j (k - 1) (by omega)
    omega
  · have := a_mono k j h
    omega

lemma not_bad2 (k : ℕ) (hk : 1 ≤ k) (s : ℕ) (h1 : Bk k < s) (h2 : s ≤ 2 * Bk k) : ¬ isBad s := by
  rintro ⟨j, _, hj⟩
  have p2 := a_pos k hk
  unfold Bk at h1 h2
  rcases Nat.lt_or_ge k j with h | h
  · have := a_mono (k + 1) j h
    have e : (k + 1) * 2 ^ (k + 1) = 2 * (k * 2 ^ k) + 2 * 2 ^ k := by ring
    omega
  · have := a_mono j k h
    omega

private lemma a_cke (j : ℕ) : ck (j + 2) = (j + 2) * 2 ^ (j + 1) - 1 := by
  simp [ck]

private lemma a_nums (j : ℕ) :
    (j + 2) * 2 ^ (j + 1) = (j + 1) * 2 ^ (j + 1) + 2 ^ (j + 1) ∧
    (j + 2) * 2 ^ (j + 2) = 2 * ((j + 2) * 2 ^ (j + 1)) := by
  constructor <;> ring

lemma ck_ge (k : ℕ) (hk : 2 ≤ k) : Bk (k - 1) ≤ ck k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h := a_nums j
  have p := a_pos (j + 1) (by omega)
  have q : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  simp only [Bk, ck, show j + 2 - 1 = j + 1 by omega]
  omega

lemma Bk_eq (k : ℕ) (hk : 2 ≤ k) : Bk k = 2 * ck k + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h := a_nums j
  have p := a_pos (j + 1) (by omega)
  have q : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  simp only [Bk, ck, show j + 2 - 1 = j + 1 by omega]
  omega

lemma ck_sub (k : ℕ) (hk : 2 ≤ k) : ck k - Bk (k - 1) = 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h := a_nums j
  have p := a_pos (j + 1) (by omega)
  have q : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  simp only [Bk, ck, show j + 2 - 1 = j + 1 by omega]
  omega

lemma g_closed (k : ℕ) (hk : 2 ≤ k) : g k = (k + 1) * 2 ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => simp [g]
  | succ n hn ih =>
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
    have e : g (i + 3) = 2 * g (i + 2) + 2 ^ (i + 1) := rfl
    rw [e, ih]
    simp only [show i + 2 - 2 = i by omega, show i + 2 + 1 - 2 = i + 1 by omega]
    ring

/-! ### Part S: structure of the greedy set -/

lemma S_zero : ¬ inS 0 := by
  intro h
  have := (inS_iff 0).1 h
  omega

private lemma s_Bk_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ Bk n := by
  unfold Bk
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have : 2 ≤ n * 2 ^ n := by nlinarith
  omega

lemma S_block (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (h1 : Bk (k - 1) ≤ m) (h2 : m ≤ ck k) : inS m := by
  have hB := s_Bk_pos (k - 1) (by omega)
  have hE := Bk_eq k hk
  rw [inS_iff]
  refine ⟨by omega, fun j hj hjS => ?_⟩
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; exact absurd hjS S_zero
    · exact h
  exact not_bad k hk (m + j) (by omega) (by omega)

lemma S_refl (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (h1 : ck k < m) (h2 : m < Bk k) :
    inS m ↔ ¬ inS (Bk k - m) := by
  have hB := s_Bk_pos (k - 1) (by omega)
  have hE := Bk_eq k hk
  have hc := ck_ge k hk
  constructor
  · intro hm hr
    have := (inS_iff m).1 hm
    exact this.2 (Bk k - m) (by omega) hr (by
      have : m + (Bk k - m) = Bk k := by omega
      rw [this]; exact bad_Bk k (by omega))
  · intro hr
    rw [inS_iff]
    refine ⟨by omega, fun j hj hjS hbad => ?_⟩
    rcases lt_trichotomy (m + j) (Bk k) with h | h | h
    · exact not_bad k hk (m + j) (by omega) h hbad
    · have : j = Bk k - m := by omega
      subst this; exact hr hjS
    · exact not_bad2 k (by omega) (m + j) h (by omega) hbad

/-! ### Part C: counting -/

private lemma c_count_congr {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (n : ℕ)
    (h : ∀ i < n, (p i ↔ q i)) : Nat.count p n = Nat.count q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (fun i hi => h i (by omega))]
    by_cases hp : p n
    · have hq : q n := (h n (by omega)).1 hp
      simp [hp, hq]
    · have hq : ¬ q n := fun hq => hp ((h n (by omega)).2 hq)
      simp [hp, hq]

private lemma c_count_not {p : ℕ → Prop} [DecidablePred p] (n : ℕ) :
    Nat.count (fun i => ¬ p i) n + Nat.count p n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hp : p n
    · simp [hp]; omega
    · simp [hp]; omega

private lemma c_count_refl {q : ℕ → Prop} [DecidablePred q] (n : ℕ) :
    Nat.count (fun i => q (n - i)) n = Nat.count (fun i => q (i + 1)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ', Nat.count_succ]
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    rw [ih]

lemma count_ck (k : ℕ) (hk : 2 ≤ k) : Nat.count inS (ck k + 1) = g k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : inS 1 := S_block 2 le_rfl 1 (by decide) (by decide)
    have h2 : inS 2 := S_block 2 le_rfl 2 (by decide) (by decide)
    have h3 : inS 3 := S_block 2 le_rfl 3 (by decide) (by decide)
    have e1 : ck 2 + 1 = 0 + 1 + 1 + 1 + 1 := by decide
    have e2 : g 2 = 3 := by decide
    rw [e1, e2, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ]
    simp [S_zero, h1, h2, h3]
  | succ k hk ih =>
    have hB := Bk_eq k hk
    have hge := ck_ge (k + 1) (by omega)
    have hsub := ck_sub (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hge hsub
    have hg2 := g_closed (k + 1) (by omega)
    have hblk : ∀ m, Bk k ≤ m → m ≤ ck (k + 1) → inS m := fun m h1 h2 =>
      S_block (k + 1) (by omega) m (by simpa using h1) h2
    have hrefl := S_refl k hk
    have hc1 : ck k + 1 = k * 2 ^ (k - 1) := by
      have : 1 ≤ k * 2 ^ (k - 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      unfold ck; omega
    generalize ck k = c at *
    generalize ck (k + 1) = c' at *
    generalize Bk k = B at *
    have hsplit : c' + 1 = (c + 1) + c + (2 ^ k + 1) := by omega
    rw [hsplit, Nat.count_add, Nat.count_add, ih]
    have h3 : Nat.count (fun i => inS (c + 1 + c + i)) (2 ^ k + 1) = 2 ^ k + 1 :=
      Nat.count_of_forall fun i hi => hblk _ (by omega) (by omega)
    have h0 : Nat.count (fun i => inS (i + 1)) c = g k := by
      have := Nat.count_succ' inS c
      rw [ih] at this
      simp [S_zero] at this
      omega
    have hle : g k ≤ c := h0 ▸ Nat.count_le _
    have h2 : Nat.count (fun i => inS (c + 1 + i)) c = c - g k := by
      rw [c_count_congr (q := fun i => ¬ inS (c - i)) c (fun i hi => by
        rw [hrefl _ (by omega) (by omega)]
        have : B - (c + 1 + i) = c - i := by omega
        rw [this])]
      have := c_count_not (p := fun i => inS (c - i)) c
      rw [c_count_refl, h0] at this
      omega
    rw [h2, h3, hg2]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp only [show j + 2 - 1 = j + 1 by omega, show j + 2 + 1 - 2 = j + 1 by omega] at hc1 ⊢
    rw [pow_succ 2 (j + 1)]
    have : g (j + 2) + (c - g (j + 2)) = c := by omega
    rw [this]
    linarith

/-! ### Part T: translation -/

private lemma t_ar (j : ℕ) :
    Bk (j + 3) = 8 * (j * 2 ^ j) + 24 * 2 ^ j - 1 ∧
    Bk (j + 2) = 4 * (j * 2 ^ j) + 8 * 2 ^ j - 1 ∧
    Bk (j + 1) = 2 * (j * 2 ^ j) + 2 * 2 ^ j - 1 ∧
    ck (j + 3) = 4 * (j * 2 ^ j) + 12 * 2 ^ j - 1 ∧
    ck (j + 2) = 2 * (j * 2 ^ j) + 4 * 2 ^ j - 1 ∧
    ck (j + 1) = j * 2 ^ j + 2 ^ j - 1 ∧ 1 ≤ 2 ^ j := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, Nat.one_le_two_pow⟩ <;>
  · simp only [Bk, ck, Nat.add_sub_cancel, show j + 3 - 1 = j + 2 by omega,
      show j + 2 - 1 = j + 1 by omega]
    congr 1
    ring

private lemma t_D (j : ℕ) : Bk (j + 2) - Bk (j + 1) = 2 * (j * 2 ^ j) + 6 * 2 ^ j := by
  obtain ⟨-, h2, h3, -, -, -, h7⟩ := t_ar j
  rw [h2, h3]
  omega

lemma tr_mem (i : ℕ) (hi : 3 ≤ i) (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ ck (i - 1)) :
    inS (x + (Bk (i - 1) - Bk (i - 2))) ↔ inS x := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
  simp only [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega] at *
  rw [t_D j]
  obtain ⟨hB3, hB2, hB1, hc3, hc2, hc1, hP⟩ := t_ar j
  by_cases hx : Bk (j + 1) ≤ x
  · have a1 : inS x :=
      S_block (j + 2) (by omega) x (by rw [show j + 2 - 1 = j + 1 by omega]; exact hx) h2
    have a2 : inS (x + (2 * (j * 2 ^ j) + 6 * 2 ^ j)) :=
      S_block (j + 3) (by omega) _ (by rw [show j + 3 - 1 = j + 2 by omega]; omega) (by omega)
    exact iff_of_true a2 a1
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact (hx (by rw [show Bk (0 + 1) = 1 by decide]; exact h1)).elim
    rw [S_refl (j + 2) (by omega) _ (by omega) (by omega),
      show Bk (j + 2) - (x + (2 * (j * 2 ^ j) + 6 * 2 ^ j)) = Bk (j + 1) - x by omega]
    by_cases hx2 : ck (j + 1) < x
    · exact (S_refl (j + 1) (by omega) x hx2 (by omega)).symm
    · have r := S_refl (j + 1) (by omega) (Bk (j + 1) - x) (by omega) (by omega)
      rw [show Bk (j + 1) - (Bk (j + 1) - x) = x by omega] at r
      rw [r, not_not]

lemma tr_gap (i : ℕ) (hi : 3 ≤ i) (y : ℕ) (h1 : ck (i - 1) < y) (h2 : y ≤ Bk (i - 1) - Bk (i - 2)) :
    ¬ inS y := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
  simp only [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega] at *
  rw [t_D j] at h2
  obtain ⟨hB3, hB2, hB1, hc3, hc2, hc1, hP⟩ := t_ar j
  rw [S_refl (j + 2) (by omega) y h1 (by omega), not_not]
  exact S_block (j + 2) (by omega) _ (by rw [show j + 2 - 1 = j + 1 by omega]; omega) (by omega)

lemma count_tr (i : ℕ) (hi : 3 ≤ i) (x : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ ck (i - 1) + 1) :
    Nat.count inS (x + (Bk (i - 1) - Bk (i - 2))) = g (i - 1) + Nat.count inS x := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
  have tm := tr_mem (j + 3) hi
  have tg := tr_gap (j + 3) hi
  have hck := count_ck (j + 3 - 1) (by omega)
  simp only [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega] at *
  have hD := t_D j
  obtain ⟨hB3, hB2, hB1, hc3, hc2, hc1, hP⟩ := t_ar j
  revert h2
  induction x, h1 using Nat.le_induction with
  | base =>
    intro _
    rw [Nat.count_one, if_neg S_zero, add_zero, ← hck]
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show ck (j + 2) + 1 ≤ 1 + (Bk (j + 2) - Bk (j + 1)) by omega)
    have z : Nat.count (fun k => inS (ck (j + 2) + 1 + k)) b = 0 := by
      rw [Nat.count_iff_forall_not]
      intro m hm
      exact tg _ (by omega) (by omega)
    rw [hb, Nat.count_add, z, add_zero]
  | succ x hx ih =>
    intro h2
    rw [show x + 1 + (Bk (j + 2) - Bk (j + 1)) = x + (Bk (j + 2) - Bk (j + 1)) + 1 by omega,
      Nat.count_succ, Nat.count_succ, ih (by omega)]
    have e := tm x hx (by omega)
    by_cases h : inS x
    · rw [if_pos (e.mpr h), if_pos h]; omega
    · rw [if_neg (mt e.mp h), if_neg h]; omega

/-! ### Part F: the three clauses -/

private lemma f_b_count (x : ℕ) (hx : inS x) : b (Nat.count inS x + 1) = x := by
  simp only [b, Nat.add_sub_cancel]
  exact Nat.nth_count hx

private lemma f_h (j : ℕ) : h (j + 2) = 2 ^ (j + 1) + 2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show h (j + 2) + 2 ^ (j + 1) = 2 ^ (j + 1 + 1) + 2
    rw [ih, pow_succ]
    omega

private lemma f_block (k : ℕ) (hk : 2 ≤ k) (r : ℕ) (hr : r ≤ 2 ^ (k - 1)) :
    r ≤ ck k ∧ inS (ck k - r) ∧ Nat.count inS (ck k - r) + (r + 1) = g k := by
  have h1 := ck_sub k hk
  have h2 := ck_ge k hk
  have hr' : r ≤ ck k := by omega
  refine ⟨hr', S_block k hk _ (by omega) (by omega), ?_⟩
  have hc := count_ck k hk
  rw [show ck k + 1 = (ck k - r) + (r + 1) by omega, Nat.count_add] at hc
  rw [← hc]
  congr 1
  exact (Nat.count_of_forall (fun j hj => S_block k hk _ (by omega) (by omega))).symm

private lemma f_S1 : inS 1 := S_block 2 le_rfl 1 (by decide) (by decide)

private lemma f_c1 : Nat.count inS 1 = 0 := by
  rw [Nat.count_succ, Nat.count_zero, if_neg S_zero]

private lemma f_next (i : ℕ) (hi : 2 ≤ i) :
    b (g i + 1) = 1 + (Bk i - Bk (i - 1)) := by
  have hck : 1 ≤ ck i := by
    have := ck_sub i hi
    have := Nat.one_le_two_pow (n := i - 1)
    omega
  have e1 : i + 1 - 1 = i := by omega
  have e2 : i + 1 - 2 = i - 1 := by omega
  have ht := count_tr (i + 1) (by omega) 1 le_rfl (by omega)
  have hm := (tr_mem (i + 1) (by omega) 1 le_rfl (by rw [e1]; exact hck)).2 f_S1
  rw [e1, e2] at ht hm
  rw [f_c1, add_zero] at ht
  rw [← ht]
  exact f_b_count _ hm

private lemma f_tr (k : ℕ) (hk : 2 ≤ k) (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ g k) :
    b (g k + j) = b j + (Bk k - Bk (k - 1)) := by
  have hcnt := count_ck k hk
  have hlt : j - 1 < Nat.count inS (ck k + 1) := by omega
  have hmem := Nat.nth_mem (p := inS) (j - 1)
    (fun hf => lt_of_lt_of_le hlt (Nat.count_le_card hf _))
  have hc : Nat.count inS (Nat.nth inS (j - 1)) = j - 1 :=
    Nat.count_nth (fun hf => lt_of_lt_of_le hlt (Nat.count_le_card hf _))
  have hle : Nat.nth inS (j - 1) < ck k + 1 := Nat.nth_lt_of_lt_count hlt
  have hbj : b j = Nat.nth inS (j - 1) := rfl
  rw [hbj]
  generalize Nat.nth inS (j - 1) = x at hmem hc hle
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · rw [h0] at hmem
      exact absurd hmem S_zero
    · exact h0
  have e1 : k + 1 - 1 = k := by omega
  have e2 : k + 1 - 2 = k - 1 := by omega
  have ht := count_tr (k + 1) (by omega) x hx1 (by rw [e1]; omega)
  have hm := (tr_mem (k + 1) (by omega) x hx1 (by rw [e1]; omega)).2 hmem
  rw [e1, e2] at ht hm
  rw [← f_b_count _ hm, ht, hc]
  congr 1
  omega

lemma clause1 : ∀ i, 1 ≤ i → a (g i) = h i := by
  intro i hi
  rcases Nat.lt_or_ge i 2 with hlt | hge
  · obtain rfl : i = 1 := by omega
    have hS2 : inS 2 := S_block 2 le_rfl 2 (by decide) (by decide)
    have hc2 : Nat.count inS 2 = 1 := by rw [Nat.count_succ, f_c1, if_pos f_S1]
    have e1 : b 1 = 1 := by
      have := f_b_count 1 f_S1
      rwa [f_c1] at this
    have e2 : b 2 = 2 := by
      have := f_b_count 2 hS2
      rwa [hc2] at this
    have eg : g 1 = 1 := rfl
    have eh : h 1 = 1 := rfl
    simp only [a, eg, eh]
    rw [e2, e1]
    norm_num
  · obtain ⟨_, hin, hc⟩ := f_block i hge 0 (Nat.zero_le _)
    simp only [Nat.sub_zero, zero_add] at hin hc
    have e1 : b (g i) = ck i := by
      rw [← hc]
      exact f_b_count _ hin
    have e2 := f_next i hge
    have hh : h i = 2 ^ (i - 1) + 2 := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      rw [f_h, show j + 2 - 1 = j + 1 by omega]
    have h1 := ck_sub i hge
    have h2 := ck_ge i hge
    have h3 := Bk_eq i hge
    have key : 1 + (Bk i - Bk (i - 1)) = ck i + (2 ^ (i - 1) + 2) := by omega
    simp only [a]
    rw [e1, e2, hh, key]
    push_cast
    ring

lemma clause2 : ∀ i, 2 ≤ i → ∀ n, g i ≤ n + 2 ^ (i - 2) → n < g i → a n = 1 := by
  intro i hi n h1 h2
  have hp : 2 ^ (i - 2) ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨hr0, hin0, hc0⟩ := f_block i hi (g i - n - 1) (by omega)
  obtain ⟨hr1, hin1, hc1⟩ := f_block i hi (g i - n) (by omega)
  have e0 : b (n + 1) = ck i - (g i - n - 1) := by
    have := f_b_count _ hin0
    rwa [show Nat.count inS (ck i - (g i - n - 1)) = n by omega] at this
  have e1 : b n = ck i - (g i - n) := by
    have := f_b_count _ hin1
    rwa [show Nat.count inS (ck i - (g i - n)) + 1 = n by omega] at this
  simp only [a]
  rw [e0, e1]
  omega

lemma clause3 :
    ∀ i, 2 ≤ i → ∀ n, g (i - 1) < n → n + 2 ^ (i - 2) < g i → a n = a (n - g (i - 1)) := by
  intro i hi n h1 h2
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega] at h1 ⊢
  rw [show k + 1 - 2 = k - 1 by omega] at h2
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl : k = 1 := by omega
    have eg1 : g 1 = 1 := rfl
    have eg2 : g (1 + 1) = 3 := rfl
    rw [eg1] at h1
    rw [eg2] at h2
    norm_num at h2
    omega
  · have hg : g (k + 1) = 2 * g k + 2 ^ (k - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [show m + 1 - 1 = m by omega]
      rfl
    rw [hg] at h2
    obtain ⟨j, rfl⟩ : ∃ j, n = g k + j := ⟨n - g k, by omega⟩
    have hj1 : 1 ≤ j := by omega
    have hj2 : j + 1 ≤ g k := by omega
    have t1 := f_tr k hk j hj1 (by omega)
    have t2 := f_tr k hk (j + 1) (by omega) hj2
    rw [← add_assoc] at t2
    simp only [a, Nat.add_sub_cancel_left]
    rw [t2, t1]
    push_cast
    ring

end OeisA119350

theorem OMA.solution : type_of% @OMA.S_oeis_a119350.main :=
  ⟨OeisA119350.clause1, OeisA119350.clause2, OeisA119350.clause3⟩
