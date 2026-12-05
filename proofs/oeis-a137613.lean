import OMAStatements.S_oeis_a137613

open OMA.S_oeis_a137613

namespace RowlandProof

abbrev hits (b : ℕ) := Nat.count (fun k => D k ≠ 1) b

-- b is one less than the current position in the Rowland sequence.
structure Block (i b : ℕ) : Prop where
  large : 2 ≤ b
  value : f (b + 1) = 3 * (b + 1)
  count_eq : hits b = i
  jump_eq : jump (2 * i + 6) = 2 * b + 1

lemma diff_eq (k : ℕ) : D k = Nat.gcd (k + 2) (f (k + 1)) := by
  simp [D, f]

lemma gcd_dvd_offset (b j : ℕ) : Nat.gcd (b + j + 2) (2 * b + 1) ∣ 2 * j + 3 := by
  let d := Nat.gcd (b + j + 2) (2 * b + 1)
  have h₁ : d ∣ 2 * (b + j + 2) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have h₂ : d ∣ 2 * b + 1 := Nat.gcd_dvd_right _ _
  have h := Nat.dvd_sub h₁ h₂
  rwa [show 2 * (b + j + 2) - (2 * b + 1) = 2 * j + 3 by omega] at h

lemma before_jump (b j : ℕ) (hj : 2 * j + 3 < (2 * b + 1).minFac) :
    Nat.gcd (b + j + 2) (2 * b + 1) = 1 := by
  have hpos := Nat.gcd_pos_of_pos_left (2 * b + 1) (show 0 < b + j + 2 by omega)
  by_contra h
  have h₂ : 2 ≤ Nat.gcd (b + j + 2) (2 * b + 1) := by omega
  have hlo := Nat.minFac_le_of_dvd h₂ (Nat.gcd_dvd_right (b + j + 2) (2 * b + 1))
  have hhi := Nat.le_of_dvd (by omega) (gcd_dvd_offset b j)
  omega

lemma at_jump (b r : ℕ) (hp : (2 * b + 1).minFac = 2 * r + 3) (hb : 2 ≤ b) :
    Nat.gcd (b + r + 2) (2 * b + 1) = 2 * r + 3 := by
  have hprime := Nat.minFac_prime (show 2 * b + 1 ≠ 1 by omega)
  have hdvd := Nat.minFac_dvd (2 * b + 1)
  rw [hp] at hprime hdvd
  have hdouble : 2 * r + 3 ∣ 2 * (b + r + 2) := by
    rw [show 2 * (b + r + 2) = (2 * b + 1) + (2 * r + 3) by omega]
    exact dvd_add hdvd dvd_rfl
  have hleft : 2 * r + 3 ∣ b + r + 2 := by
    apply (hprime.dvd_mul.mp hdouble).resolve_left
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  exact Nat.dvd_antisymm (gcd_dvd_offset b r) (Nat.dvd_gcd hleft hdvd)

lemma diff_linear (b j : ℕ) (hv : f (b + j + 1) = 3 * (b + 1) + j) :
    D (b + j) = Nat.gcd (b + j + 2) (2 * b + 1) := by
  rw [diff_eq, hv, show 3 * (b + 1) + j = 2 * b + 1 + (b + j + 2) by omega]
  simp

lemma through_gap {i b r : ℕ} (h : Block i b) (hr : (2 * b + 1).minFac = 2 * r + 3)
    (j : ℕ) (hj : j ≤ r) : f (b + j + 1) = 3 * (b + 1) + j ∧ hits (b + j) = i := by
  induction j with
  | zero => simpa using And.intro h.value h.count_eq
  | succ j ih =>
    obtain ⟨hv, hc⟩ := ih (by omega)
    have hd : D (b + j) = 1 :=
      (diff_linear b j hv).trans (before_jump b j (by omega))
    constructor
    · change f ((b + j) + 2) = _
      rw [f, ← diff_eq, hv, hd]
      omega
    · change Nat.count _ ((b + j) + 1) = i
      rw [Nat.count_succ, if_neg (not_not_intro hd)]
      simpa using hc

lemma jump_next (k : ℕ) (hk : 3 ≤ k) :
    jump (k + 1) = if jump k % 2 = 1 then jump k + (jump k).minFac else jump k - 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  rfl

lemma advance {i b : ℕ} (h : Block i b) :
    (∃ b', Block (i + 1) b') ∧ (a (i + 1) : ℤ) = A168008 (2 * i + 6) := by
  have hb := h.large
  let p := (2 * b + 1).minFac
  have hprime : Nat.Prime p := Nat.minFac_prime (by omega)
  have hdvd : p ∣ 2 * b + 1 := Nat.minFac_dvd _
  have hodd := hprime.eq_two_or_odd.resolve_left (by
    intro he
    rw [he] at hdvd
    omega)
  have hp₂ := hprime.two_le
  let r := (p - 3) / 2
  have hr : p = 2 * r + 3 := by dsimp [r]; omega
  obtain ⟨hv, hc⟩ := through_gap h hr r le_rfl
  have hd := (diff_linear b r hv).trans (at_jump b r hr hb)
  have hne : D (b + r) ≠ 1 := by omega
  have hfirst : jump (2 * i + 6 + 1) = 2 * b + 1 + p := by
    rw [jump_next _ (by omega), h.jump_eq, if_pos (by omega)]
  constructor
  · refine ⟨b + r + 1, ⟨by omega, ?_, ?_, ?_⟩⟩
    · change f ((b + r) + 2) = _
      rw [f, ← diff_eq, hv, hd]
      omega
    · change Nat.count _ ((b + r) + 1) = i + 1
      rw [Nat.count_succ, if_pos hne, ← hc]
    · rw [show 2 * (i + 1) + 6 = (2 * i + 6 + 1) + 1 by omega,
        jump_next _ (by omega), hfirst, if_neg (by omega)]
      omega
  · have hn := Nat.nth_count (p := fun k => D k ≠ 1) hne
    change Nat.nth _ (hits (b + r)) = b + r at hn
    rw [hc] at hn
    simp only [a, Nat.add_sub_cancel, hn, hd, A168008, hfirst, h.jump_eq]
    omega

lemma blocks (i : ℕ) : ∃ b, Block i b := by
  induction i with
  | zero => exact ⟨2, ⟨by decide, by decide, by decide, by norm_num [jump]⟩⟩
  | succ i ih =>
    obtain ⟨b, h⟩ := ih
    exact (advance h).1

end RowlandProof

theorem OMA.solution : type_of% @OMA.S_oeis_a137613.main := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  obtain ⟨b, h⟩ := RowlandProof.blocks i
  rw [show 2 * (i + 1) + 4 = 2 * i + 6 by omega]
  exact (RowlandProof.advance h).2
