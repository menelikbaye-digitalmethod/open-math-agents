import OMAReductions.R_oeis_a085068_R1

/-!
Reduction oeis-a085068.R1.H2.R1 of step oeis-a085068.R1.H2 (the class n = 9a+5).

Split a modulo 9.  For a = 9b+r with r = 2, 5, 8 the integer ceilings are uniform in b and
an integer is reached after three steps; for r = 3, 4 after four steps.  These five classes
are proved here.  The four classes r = 0, 1, 6, 7 (n = 81b+5, 81b+14, 81b+59, 81b+68) are left,
one hypothesis each.  No uniform bound on k exists for the class 9a+5: unresolved residue
classes of a survive modulo every power of 3.
-/

namespace OMA.R_oeis_a085068_R1_H2_R1

/-- The class a = 9b, i.e. n = 81b + 5. -/
def H1 : Prop := ∀ b : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((81 * b + 5 : ℕ) : ℚ) = (m : ℚ)

/-- The class a = 9b+1, i.e. n = 81b + 14. -/
def H2 : Prop := ∀ b : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((81 * b + 14 : ℕ) : ℚ) = (m : ℚ)

/-- The class a = 9b+6, i.e. n = 81b + 59. -/
def H3 : Prop := ∀ b : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((81 * b + 59 : ℕ) : ℚ) = (m : ℚ)

/-- The class a = 9b+7, i.e. n = 81b + 68. -/
def H4 : Prop := ∀ b : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((81 * b + 68 : ℕ) : ℚ) = (m : ℚ)

lemma step_ceil (c : ℤ) (q : ℚ) (h1 : (c : ℚ) - 1 < q) (h2 : q ≤ (c : ℚ)) :
    OMA.S_oeis_a085068.step q = 4 / 3 * (c : ℚ) := by
  unfold OMA.S_oeis_a085068.step
  rw [Int.ceil_eq_iff.mpr ⟨h1, h2⟩]

lemma chain3 (n : ℕ) (c1 c2 : ℤ)
    (h1a : (c1 : ℚ) - 1 < 4 / 3 * (n : ℚ)) (h1b : 4 / 3 * (n : ℚ) ≤ (c1 : ℚ))
    (h2a : (c2 : ℚ) - 1 < 4 / 3 * (c1 : ℚ)) (h2b : 4 / 3 * (c1 : ℚ) ≤ (c2 : ℚ)) :
    (OMA.S_oeis_a085068.step^[3]) (n : ℚ) = 4 / 3 * (c2 : ℚ) := by
  have h : (OMA.S_oeis_a085068.step^[3]) (n : ℚ) = OMA.S_oeis_a085068.step
      (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step (n : ℚ))) := rfl
  rw [h, OMA.R_oeis_a085068_R1.step_natCast, step_ceil c1 _ h1a h1b, step_ceil c2 _ h2a h2b]

lemma chain4 (n : ℕ) (c1 c2 c3 : ℤ)
    (h1a : (c1 : ℚ) - 1 < 4 / 3 * (n : ℚ)) (h1b : 4 / 3 * (n : ℚ) ≤ (c1 : ℚ))
    (h2a : (c2 : ℚ) - 1 < 4 / 3 * (c1 : ℚ)) (h2b : 4 / 3 * (c1 : ℚ) ≤ (c2 : ℚ))
    (h3a : (c3 : ℚ) - 1 < 4 / 3 * (c2 : ℚ)) (h3b : 4 / 3 * (c2 : ℚ) ≤ (c3 : ℚ)) :
    (OMA.S_oeis_a085068.step^[4]) (n : ℚ) = 4 / 3 * (c3 : ℚ) := by
  have h : (OMA.S_oeis_a085068.step^[4]) (n : ℚ) = OMA.S_oeis_a085068.step
      (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step
        (OMA.S_oeis_a085068.step (n : ℚ)))) := rfl
  rw [h, OMA.R_oeis_a085068_R1.step_natCast, step_ceil c1 _ h1a h1b, step_ceil c2 _ h2a h2b,
    step_ceil c3 _ h3a h3b]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085068_R1.H2 := by
  intro h1 h2 h3 h4 a
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 9 ∧ a = 9 * b + r :=
    ⟨a / 9, a % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod a 9).symm⟩
  interval_cases r
  · obtain ⟨k, hk, m, hm⟩ := h1 b
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · obtain ⟨k, hk, m, hm⟩ := h2 b
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨3, by norm_num, 192 * b + 56, ?_⟩
    rw [chain3 _ (108 * b + 31) (144 * b + 42) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨4, by norm_num, 256 * b + 104, ?_⟩
    rw [chain4 _ (108 * b + 43) (144 * b + 58) (192 * b + 78) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨4, by norm_num, 256 * b + 132, ?_⟩
    rw [chain4 _ (108 * b + 55) (144 * b + 74) (192 * b + 99) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, by norm_num, 192 * b + 120, ?_⟩
    rw [chain3 _ (108 * b + 67) (144 * b + 90) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · obtain ⟨k, hk, m, hm⟩ := h3 b
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · obtain ⟨k, hk, m, hm⟩ := h4 b
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨3, by norm_num, 192 * b + 184, ?_⟩
    rw [chain3 _ (108 * b + 103) (144 * b + 138) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring

end OMA.R_oeis_a085068_R1_H2_R1
