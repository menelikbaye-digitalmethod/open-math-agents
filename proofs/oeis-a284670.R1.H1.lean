import OMAReductions.R_oeis_a284670_R1
import Mathlib

namespace A284670W

def cov (d : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x => x != 0 && (x % 10 == d || cov d f (x / 10))

lemma cov_sound (d : ℕ) : ∀ f x, cov d f x = true → d ∈ Nat.digits 10 x := by
  intro f
  induction f with
  | zero => intro x h; simp [cov] at h
  | succ f ih =>
    intro x h
    simp only [cov, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hx, h⟩ := h
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hx)]
    rcases h with h | h
    · rw [h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ h)

lemma cov_complete (d : ℕ) : ∀ f x, (Nat.digits 10 x).length ≤ f →
    d ∈ Nat.digits 10 x → cov d f x = true := by
  intro f
  induction f with
  | zero => intro x hl hm; simp_all
  | succ f ih =>
    intro x hl hm
    have hx : x ≠ 0 := by rintro rfl; simp at hm
    rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hx)] at hm hl
    simp only [cov, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq]
    refine ⟨hx, ?_⟩
    rcases List.mem_cons.mp hm with h | h
    · left; exact h.symm
    · right; exact ih _ (by simpa using hl) h

def okk (k : ℕ) : Bool := (List.range 10).all (fun d => cov d 120 (5 ^ k))

lemma P_of_okk (k : ℕ) (h : okk k = true) : OMA.S_oeis_a284670.P k := by
  unfold OMA.S_oeis_a284670.P
  ext d
  simp only [List.mem_toFinset, Finset.mem_range]
  constructor
  · intro hd; exact Nat.digits_lt_base (by norm_num) hd
  · intro hd
    simp only [okk, List.all_eq_true, List.mem_range] at h
    exact cov_sound d _ _ (h d hd)

lemma okk_of_P (k : ℕ) (hk : 5 ^ k < 10 ^ 120) (h : OMA.S_oeis_a284670.P k) : okk k = true := by
  unfold OMA.S_oeis_a284670.P at h
  simp only [okk, List.all_eq_true, List.mem_range]
  intro d hd
  have hm : d ∈ Nat.digits 10 (5 ^ k) := by
    rw [← List.mem_toFinset, h]; exact Finset.mem_range.mpr hd
  exact cov_complete d _ _ ((Nat.digits_length_le_iff (by norm_num) _).mpr hk) hm

def allok (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => okk a && allok (a + 1) n

lemma allok_sound : ∀ n a, allok a n = true → ∀ k, a ≤ k → k < a + n → okk k = true := by
  intro n
  induction n with
  | zero => intro a _ k h1 h2; omega
  | succ n ih =>
    intro a h k h1 h2
    simp only [allok, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact h.1
    · exact ih (a + 1) h.2 k (by omega) (by omega)

theorem c0 : allok 66 935 = true := by decide +kernel
theorem c1 : allok 1001 1000 = true := by decide +kernel
theorem c2 : allok 2001 1000 = true := by decide +kernel
theorem c3 : allok 3001 1000 = true := by decide +kernel
theorem c4 : allok 4001 1000 = true := by decide +kernel
theorem c5 : allok 5001 1000 = true := by decide +kernel
theorem c6 : allok 6001 1000 = true := by decide +kernel
theorem c7 : allok 7001 1000 = true := by decide +kernel
theorem c8 : allok 8001 1000 = true := by decide +kernel
theorem c9 : allok 9001 1000 = true := by decide +kernel

theorem cnt : ((Finset.range 66).filter (fun k => okk k = true)).card = 25 := by decide +kernel

end A284670W

open A284670W in
theorem OMA.solution : OMA.R_oeis_a284670_R1.H1 := by
  refine ⟨?_, ?_⟩
  · rw [Nat.count_eq_card_filter_range]
    convert cnt using 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    have hb : k < 66 → 5 ^ k < 10 ^ 120 := fun hk' =>
      lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hk'.le) (by norm_num)
    constructor
    · rintro ⟨hk, hP⟩; exact ⟨hk, okk_of_P k (hb hk) hP⟩
    · rintro ⟨hk, h⟩; exact ⟨hk, P_of_okk k h⟩
  · intro k h1 h2
    apply P_of_okk
    rcases (show k ≤ 1000 ∨ (1000 < k ∧ k ≤ 2000) ∨ (2000 < k ∧ k ≤ 3000) ∨
        (3000 < k ∧ k ≤ 4000) ∨ (4000 < k ∧ k ≤ 5000) ∨ (5000 < k ∧ k ≤ 6000) ∨
        (6000 < k ∧ k ≤ 7000) ∨ (7000 < k ∧ k ≤ 8000) ∨ (8000 < k ∧ k ≤ 9000) ∨
        (9000 < k ∧ k ≤ 10000) by omega) with h | h | h | h | h | h | h | h | h | h
    · exact allok_sound _ _ c0 k h1 (by omega)
    · exact allok_sound _ _ c1 k (by omega) (by omega)
    · exact allok_sound _ _ c2 k (by omega) (by omega)
    · exact allok_sound _ _ c3 k (by omega) (by omega)
    · exact allok_sound _ _ c4 k (by omega) (by omega)
    · exact allok_sound _ _ c5 k (by omega) (by omega)
    · exact allok_sound _ _ c6 k (by omega) (by omega)
    · exact allok_sound _ _ c7 k (by omega) (by omega)
    · exact allok_sound _ _ c8 k (by omega) (by omega)
    · exact allok_sound _ _ c9 k (by omega) (by omega)
