import OMAReductions.R_oeis_a396363_R1
import Mathlib

namespace OMA.Aux_oeis_a396363_R1_H1

open OMA.S_oeis_a396363

/-- Boolean test: the last `k` digits of `a` in base `u` and of `b` in base `v` exist and agree. -/
def sh : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | _, _, _, _, 0 => true
  | a, b, u, v, k + 1 =>
    decide (0 < a) && (decide (0 < b) && ((a % u == b % v) && sh (a / u) (b / v) u v k))

/-- `chk u v lo n` says that no `m` in `[lo, lo + n)` passes `sh m m u v 9`. -/
def chk (u v : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, n + 1 => !(sh lo lo u v 9) && chk u v (lo + 1) n

lemma chk_spec (u v : ℕ) : ∀ n lo, chk u v lo n = true →
    ∀ m, lo ≤ m → m < lo + n → sh m m u v 9 = false := by
  intro n
  induction n with
  | zero => intro lo _ m h1 h2; omega
  | succ n ih =>
    intro lo h m h1 h2
    simp only [chk, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact ih (lo + 1) h.2 m h3 (by omega)

lemma sh_of_take {u v : ℕ} (hu : 1 < u) (hv : 1 < v) : ∀ k a b,
    k ≤ (Nat.digits u a).length → k ≤ (Nat.digits v b).length →
    (Nat.digits u a).take k = (Nat.digits v b).take k → sh a b u v k = true := by
  intro k
  induction k with
  | zero => intro a b _ _ _; rfl
  | succ k ih =>
    intro a b h1 h2 h3
    have ha : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; simp at h1
      · exact h
    have hb : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · subst h; simp at h2
      · exact h
    rw [Nat.digits_def' hu ha] at h1 h3
    rw [Nat.digits_def' hv hb] at h2 h3
    simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at h1 h2 h3
    have := ih (a / u) (b / v) (by omega) (by omega) h3.2
    simp [sh, ha, hb, h3.1, this]

lemma sh_of_shares {m u v l k : ℕ} (h : SharesDigits m u v l) (hk : k ≤ l) :
    sh m m u v k = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  apply sh_of_take (by omega) (by omega) k m m (by omega) (by omega)
  have := congrArg (List.take k) h5
  simpa [List.take_take, min_eq_left hk] using this

lemma pow_le_of_shares {m u v l : ℕ} (h : SharesDigits m u v (l + 1)) : v ^ l ≤ m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hm : m ≠ 0 := by
    rintro rfl
    simp at h4
  have hv : 1 < v := by omega
  have e1 : v ^ (l + 1) ≤ v ^ (Nat.digits v m).length := Nat.pow_le_pow_right (by omega) h4
  have e2 := Nat.base_pow_length_digits_le v m hv hm
  have e3 : v * v ^ l ≤ v * m := by
    rw [← pow_succ']; exact e1.trans e2
  exact Nat.le_of_mul_le_mul_left e3 (by omega)

lemma c23 : chk 2 3 0 65664 = true := by decide +kernel
lemma c24 : chk 2 4 0 65664 = true := by decide +kernel
lemma c34 : chk 3 4 0 65664 = true := by decide +kernel

end OMA.Aux_oeis_a396363_R1_H1

open OMA.S_oeis_a396363 OMA.Aux_oeis_a396363_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a396363_R1.H1 := by
  show OtherBaseRecord 65664
  refine ⟨by norm_num, 3, 4, 9, ?_, Or.inl (by norm_num), ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · intro u v l h
    by_contra hl
    have hl' : 10 ≤ l := by omega
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have hp := pow_le_of_shares h
    have hv : v ≤ 3 := by
      by_contra hv
      have : 4 ^ 9 ≤ v ^ l' :=
        (Nat.pow_le_pow_left (by omega : 4 ≤ v) 9).trans (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hs := sh_of_shares h hl'
    obtain ⟨h1, h2, -⟩ := h
    interval_cases v <;> interval_cases u
    revert hs
    decide
  · intro m hm0 hm u v l h
    by_contra hl
    have hl' : 9 ≤ l := by omega
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have hp := pow_le_of_shares h
    have hv : v ≤ 4 := by
      by_contra hv
      have : 5 ^ 8 ≤ v ^ l' :=
        (Nat.pow_le_pow_left (by omega : 5 ≤ v) 8).trans (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hs := sh_of_shares h hl'
    obtain ⟨h1, h2, -⟩ := h
    interval_cases v <;> interval_cases u
    · rw [chk_spec 2 3 65664 0 c23 m (by omega) (by omega)] at hs; exact absurd hs (by decide)
    · rw [chk_spec 2 4 65664 0 c24 m (by omega) (by omega)] at hs; exact absurd hs (by decide)
    · rw [chk_spec 3 4 65664 0 c34 m (by omega) (by omega)] at hs; exact absurd hs (by decide)
