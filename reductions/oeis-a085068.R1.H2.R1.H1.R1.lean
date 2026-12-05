import OMAReductions.R_oeis_a085068_R1_H2_R1
import Mathlib

/-!
Reduction of oeis-a085068.R1.H2.R1.H1 (the class n = 81b+5).

Split b modulo 9. Five residue classes have affine 5- or 6-step ceiling chains proved here.
The four classes b = 9t+r for r ∈ {0, 1, 4, 6} (n = 729t+{5, 86, 329, 491}) are left.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a085068_R1_H2_R1_H1_R1

/-- The class b = 9t + 0 (n = 729t + 5). -/
def H1 : Prop := ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 5 : ℕ) : ℚ) = (m : ℚ)

/-- The class b = 9t + 1 (n = 729t + 86). -/
def H2 : Prop := ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 86 : ℕ) : ℚ) = (m : ℚ)

/-- The class b = 9t + 4 (n = 729t + 329). -/
def H3 : Prop := ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 329 : ℕ) : ℚ) = (m : ℚ)

/-- The class b = 9t + 6 (n = 729t + 491). -/
def H4 : Prop := ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 491 : ℕ) : ℚ) = (m : ℚ)


lemma step_ceil (c : ℤ) (q : ℚ) (h1 : (c : ℚ) - 1 < q) (h2 : q ≤ (c : ℚ)) :
    OMA.S_oeis_a085068.step q = 4 / 3 * (c : ℚ) := by
  unfold OMA.S_oeis_a085068.step
  rw [Int.ceil_eq_iff.mpr ⟨h1, h2⟩]

lemma chain5 (n : ℕ) (c1 c2 c3 c4 : ℤ)
    (h1a : (c1 : ℚ) - 1 < 4 / 3 * (n : ℚ)) (h1b : 4 / 3 * (n : ℚ) ≤ (c1 : ℚ))
    (h2a : (c2 : ℚ) - 1 < 4 / 3 * (c1 : ℚ)) (h2b : 4 / 3 * (c1 : ℚ) ≤ (c2 : ℚ))
    (h3a : (c3 : ℚ) - 1 < 4 / 3 * (c2 : ℚ)) (h3b : 4 / 3 * (c2 : ℚ) ≤ (c3 : ℚ))
    (h4a : (c4 : ℚ) - 1 < 4 / 3 * (c3 : ℚ)) (h4b : 4 / 3 * (c3 : ℚ) ≤ (c4 : ℚ)) :
    (OMA.S_oeis_a085068.step^[5]) (n : ℚ) = 4 / 3 * (c4 : ℚ) := by
  have h : (OMA.S_oeis_a085068.step^[5]) (n : ℚ) = OMA.S_oeis_a085068.step
      (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step
        (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step (n : ℚ))))) := rfl
  rw [h, OMA.R_oeis_a085068_R1.step_natCast, step_ceil c1 _ h1a h1b, step_ceil c2 _ h2a h2b,
    step_ceil c3 _ h3a h3b, step_ceil c4 _ h4a h4b]

lemma chain6 (n : ℕ) (c1 c2 c3 c4 c5 : ℤ)
    (h1a : (c1 : ℚ) - 1 < 4 / 3 * (n : ℚ)) (h1b : 4 / 3 * (n : ℚ) ≤ (c1 : ℚ))
    (h2a : (c2 : ℚ) - 1 < 4 / 3 * (c1 : ℚ)) (h2b : 4 / 3 * (c1 : ℚ) ≤ (c2 : ℚ))
    (h3a : (c3 : ℚ) - 1 < 4 / 3 * (c2 : ℚ)) (h3b : 4 / 3 * (c2 : ℚ) ≤ (c3 : ℚ))
    (h4a : (c4 : ℚ) - 1 < 4 / 3 * (c3 : ℚ)) (h4b : 4 / 3 * (c3 : ℚ) ≤ (c4 : ℚ))
    (h5a : (c5 : ℚ) - 1 < 4 / 3 * (c4 : ℚ)) (h5b : 4 / 3 * (c4 : ℚ) ≤ (c5 : ℚ)) :
    (OMA.S_oeis_a085068.step^[6]) (n : ℚ) = 4 / 3 * (c5 : ℚ) := by
  have h : (OMA.S_oeis_a085068.step^[6]) (n : ℚ) = OMA.S_oeis_a085068.step
      (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step
        (OMA.S_oeis_a085068.step (OMA.S_oeis_a085068.step (n : ℚ)))))) := rfl
  rw [h, OMA.R_oeis_a085068_R1.step_natCast, step_ceil c1 _ h1a h1b, step_ceil c2 _ h2a h2b,
    step_ceil c3 _ h3a h3b, step_ceil c4 _ h4a h4b, step_ceil c5 _ h5a h5b]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085068_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 b
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 9 ∧ b = 9 * t + r :=
    ⟨b / 9, b % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod b 9).symm⟩
  interval_cases r
  · obtain ⟨k, hk, m, hm⟩ := h1 t
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · obtain ⟨k, hk, m, hm⟩ := h2 t
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨5, by norm_num, 3072 * t + 708, ?_⟩
    rw [show (81 * (9 * t + 2) + 5 : ℕ) = 729 * t + 167 by ring]
    rw [chain5 (729 * t + 167) (972 * t + 223) (1296 * t + 298) (1728 * t + 398) (2304 * t + 531)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨6, by norm_num, 4096 * t + 1400, ?_⟩
    rw [show (81 * (9 * t + 3) + 5 : ℕ) = 729 * t + 248 by ring]
    rw [chain6 (729 * t + 248) (972 * t + 331) (1296 * t + 442) (1728 * t + 590) (2304 * t + 787) (3072 * t + 1050)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · obtain ⟨k, hk, m, hm⟩ := h3 t
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨5, by norm_num, 3072 * t + 1732, ?_⟩
    rw [show (81 * (9 * t + 5) + 5 : ℕ) = 729 * t + 410 by ring]
    rw [chain5 (729 * t + 410) (972 * t + 547) (1296 * t + 730) (1728 * t + 974) (2304 * t + 1299)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · obtain ⟨k, hk, m, hm⟩ := h4 t
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨6, by norm_num, 4096 * t + 3220, ?_⟩
    rw [show (81 * (9 * t + 7) + 5 : ℕ) = 729 * t + 572 by ring]
    rw [chain6 (729 * t + 572) (972 * t + 763) (1296 * t + 1018) (1728 * t + 1358) (2304 * t + 1811) (3072 * t + 2415)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨5, by norm_num, 3072 * t + 2756, ?_⟩
    rw [show (81 * (9 * t + 8) + 5 : ℕ) = 729 * t + 653 by ring]
    rw [chain5 (729 * t + 653) (972 * t + 871) (1296 * t + 1162) (1728 * t + 1550) (2304 * t + 2067)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring

end OMA.R_oeis_a085068_R1_H2_R1_H1_R1
