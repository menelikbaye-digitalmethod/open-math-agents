import OMAReductions.R_oeis_a085068_R1_H4_R1_H4_R1

namespace OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1

/-- The class t = 9s + 0 (n = 6561s + 161). -/
def H1 : Prop := ∀ s : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * s + 161 : ℕ) : ℚ) = (m : ℚ)

/-- The class t = 9s + 4 (n = 6561s + 3077). -/
def H2 : Prop := ∀ s : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * s + 3077 : ℕ) : ℚ) = (m : ℚ)

/-- The class t = 9s + 6 (n = 6561s + 4535). -/
def H3 : Prop := ∀ s : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * s + 4535 : ℕ) : ℚ) = (m : ℚ)

/-- The class t = 9s + 7 (n = 6561s + 5264). -/
def H4 : Prop := ∀ s : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * s + 5264 : ℕ) : ℚ) = (m : ℚ)

section

private lemma step_ceil (c : ℤ) (q : ℚ) (h1 : (c : ℚ) - 1 < q) (h2 : q ≤ (c : ℚ)) :
    OMA.S_oeis_a085068.step q = 4 / 3 * (c : ℚ) := by
  unfold OMA.S_oeis_a085068.step
  rw [Int.ceil_eq_iff.mpr ⟨h1, h2⟩]

private lemma step_nat (n : ℕ) :
    OMA.S_oeis_a085068.step (n : ℚ) = 4 / 3 * (n : ℚ) := by
  have h := step_ceil (n : ℤ) (n : ℚ)
    (by push_cast; linarith) (by push_cast; linarith)
  simpa using h

private lemma step7_base (t : ℕ) :
    (OMA.S_oeis_a085068.step^[7]) ((729 * t + 161 : ℕ) : ℚ) =
      4 / 3 * ((4096 * (t : ℤ) + 910 : ℤ) : ℚ) := by
  have h : (OMA.S_oeis_a085068.step^[7]) ((729 * t + 161 : ℕ) : ℚ) =
      OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step
        (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step
          (OMA.S_oeis_a085068.step ((729 * t + 161 : ℕ) : ℚ))))))) := rfl
  rw [h, step_nat]
  push_cast
  rw [step_ceil (972 * (t : ℤ) + 215) (4 / 3 * (729 * (t : ℚ) + 161))
    (by push_cast; linarith) (by push_cast; linarith)]
  rw [step_ceil (1296 * (t : ℤ) + 287) (4 / 3 * ((972 * (t : ℤ) + 215 : ℤ) : ℚ))
    (by push_cast; linarith) (by push_cast; linarith)]
  rw [step_ceil (1728 * (t : ℤ) + 383) (4 / 3 * ((1296 * (t : ℤ) + 287 : ℤ) : ℚ))
    (by push_cast; linarith) (by push_cast; linarith)]
  rw [step_ceil (2304 * (t : ℤ) + 511) (4 / 3 * ((1728 * (t : ℤ) + 383 : ℤ) : ℚ))
    (by push_cast; linarith) (by push_cast; linarith)]
  rw [step_ceil (3072 * (t : ℤ) + 682) (4 / 3 * ((2304 * (t : ℤ) + 511 : ℤ) : ℚ))
    (by push_cast; linarith) (by push_cast; linarith)]
  rw [step_ceil (4096 * (t : ℤ) + 910) (4 / 3 * ((3072 * (t : ℤ) + 682 : ℤ) : ℚ))
    (by push_cast; linarith) (by push_cast; linarith)]
  push_cast
  ring

private lemma step8_base (t : ℕ) (c7 : ℤ)
    (h1 : (c7 : ℚ) - 1 < 4 / 3 * ((4096 * (t : ℤ) + 910 : ℤ) : ℚ))
    (h2 : 4 / 3 * ((4096 * (t : ℤ) + 910 : ℤ) : ℚ) ≤ (c7 : ℚ)) :
    (OMA.S_oeis_a085068.step^[8]) ((729 * t + 161 : ℕ) : ℚ) = 4 / 3 * (c7 : ℚ) := by
  have h : (OMA.S_oeis_a085068.step^[8]) ((729 * t + 161 : ℕ) : ℚ) =
      OMA.S_oeis_a085068.step
        ((OMA.S_oeis_a085068.step^[7]) ((729 * t + 161 : ℕ) : ℚ)) := rfl
  rw [h, step7_base, step_ceil c7 _ h1 h2]

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085068_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4 t
  obtain ⟨s, r, hr, rfl⟩ : ∃ s r, r < 9 ∧ t = 9 * s + r :=
    ⟨t / 9, t % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod t 9).symm⟩
  interval_cases r
  · obtain ⟨k, hk, m, hm⟩ := h1 s
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨8, by norm_num, 65536 * (s : ℤ) + 8900, ?_⟩
    rw [step8_base (9 * s + 1) (49152 * (s : ℤ) + 6675)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    ring
  · refine ⟨7, by norm_num, 49152 * (s : ℤ) + 12136, ?_⟩
    rw [step7_base (9 * s + 2)]
    push_cast
    ring
  · refine ⟨8, by norm_num, 65536 * (s : ℤ) + 23464, ?_⟩
    rw [step8_base (9 * s + 3) (49152 * (s : ℤ) + 17598)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast
    ring
  · obtain ⟨k, hk, m, hm⟩ := h2 s
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨7, by norm_num, 49152 * (s : ℤ) + 28520, ?_⟩
    rw [step7_base (9 * s + 5)]
    push_cast
    ring
  · obtain ⟨k, hk, m, hm⟩ := h3 s
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · obtain ⟨k, hk, m, hm⟩ := h4 s
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨7, by norm_num, 49152 * (s : ℤ) + 44904, ?_⟩
    rw [step7_base (9 * s + 8)]
    push_cast
    ring

end OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1