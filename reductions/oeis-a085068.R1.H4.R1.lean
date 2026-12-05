import OMAReductions.R_oeis_a085068_R1

/-!
Reduction oeis-a085068.R1.H4.R1 of step oeis-a085068.R1.H4 (the class n = 9a+8).

Split a modulo 9.  In five of the nine classes the integer ceilings along the orbit are
uniform in b and an integer is reached after three or four steps; these are proved here.
The four classes n = 81b+44, 81b+53, 81b+71, 81b+80 are left, one hypothesis each.
-/

namespace OMA.R_oeis_a085068_R1_H4_R1

/-- The class n = 81b + 44. -/
def H1 : Prop := ∀ b : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((81 * b + 44 : ℕ) : ℚ) = (m : ℚ)

/-- The class n = 81b + 53. -/
def H2 : Prop := ∀ b : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((81 * b + 53 : ℕ) : ℚ) = (m : ℚ)

/-- The class n = 81b + 71. -/
def H3 : Prop := ∀ b : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((81 * b + 71 : ℕ) : ℚ) = (m : ℚ)

/-- The class n = 81b + 80. -/
def H4 : Prop := ∀ b : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((81 * b + 80 : ℕ) : ℚ) = (m : ℚ)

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085068_R1.H4 := by
  intro h1 h2 h3 h4 a
  obtain ⟨b, r, hr, rfl⟩ : ∃ b r, r < 9 ∧ a = 9 * b + r :=
    ⟨a / 9, a % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod a 9).symm⟩
  interval_cases r
  · refine ⟨3, by norm_num, 192 * b + 20, ?_⟩
    rw [chain3 _ (108 * b + 11) (144 * b + 15)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨4, by norm_num, 256 * b + 56, ?_⟩
    rw [chain4 _ (108 * b + 23) (144 * b + 31) (192 * b + 42)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨4, by norm_num, 256 * b + 84, ?_⟩
    rw [chain4 _ (108 * b + 35) (144 * b + 47) (192 * b + 63)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨3, by norm_num, 192 * b + 84, ?_⟩
    rw [chain3 _ (108 * b + 47) (144 * b + 63)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · obtain ⟨k, hk, m, hm⟩ := h1 b
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · obtain ⟨k, hk, m, hm⟩ := h2 b
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨3, by norm_num, 192 * b + 148, ?_⟩
    rw [chain3 _ (108 * b + 83) (144 * b + 111)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · obtain ⟨k, hk, m, hm⟩ := h3 b
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · obtain ⟨k, hk, m, hm⟩ := h4 b
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩

end OMA.R_oeis_a085068_R1_H4_R1

