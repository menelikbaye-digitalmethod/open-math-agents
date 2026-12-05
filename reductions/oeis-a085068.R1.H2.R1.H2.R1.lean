import OMAReductions.R_oeis_a085068_R1_H2_R1
import Mathlib

/-!
Reduction of oeis-a085068.R1.H2.R1.H2 (the class n = 81b+14).

Split b modulo 9. Five residue classes have affine 5- or 6-step ceiling chains proved here.
The four classes b = 9t+r for r ∈ {2, 3, 6, 8} (n = 729t+{176, 257, 500, 662}) are left.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a085068_R1_H2_R1_H2_R1

/-- The class b = 9t + 2 (n = 729t + 176). -/
def H1 : Prop := ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 176 : ℕ) : ℚ) = (m : ℚ)

/-- The class b = 9t + 3 (n = 729t + 257). -/
def H2 : Prop := ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 257 : ℕ) : ℚ) = (m : ℚ)

/-- The class b = 9t + 6 (n = 729t + 500). -/
def H3 : Prop := ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 500 : ℕ) : ℚ) = (m : ℚ)

/-- The class b = 9t + 8 (n = 729t + 662). -/
def H4 : Prop := ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
  ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 662 : ℕ) : ℚ) = (m : ℚ)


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

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085068_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 b
  obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 9 ∧ b = 9 * t + r :=
    ⟨b / 9, b % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod b 9).symm⟩
  interval_cases r
  · refine ⟨6, by norm_num, 4096 * t + 84, ?_⟩
    rw [show (81 * (9 * t + 0) + 14 : ℕ) = 729 * t + 14 by ring]
    rw [chain6 (729 * t + 14) (972 * t + 19) (1296 * t + 26) (1728 * t + 35) (2304 * t + 47) (3072 * t + 63)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨5, by norm_num, 3072 * t + 404, ?_⟩
    rw [show (81 * (9 * t + 1) + 14 : ℕ) = 729 * t + 95 by ring]
    rw [chain5 (729 * t + 95) (972 * t + 127) (1296 * t + 170) (1728 * t + 227) (2304 * t + 303)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · obtain ⟨k, hk, m, hm⟩ := h1 t
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · obtain ⟨k, hk, m, hm⟩ := h2 t
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨5, by norm_num, 3072 * t + 1428, ?_⟩
    rw [show (81 * (9 * t + 4) + 14 : ℕ) = 729 * t + 338 by ring]
    rw [chain5 (729 * t + 338) (972 * t + 451) (1296 * t + 602) (1728 * t + 803) (2304 * t + 1071)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · refine ⟨6, by norm_num, 4096 * t + 2360, ?_⟩
    rw [show (81 * (9 * t + 5) + 14 : ℕ) = 729 * t + 419 by ring]
    rw [chain6 (729 * t + 419) (972 * t + 559) (1296 * t + 746) (1728 * t + 995) (2304 * t + 1327) (3072 * t + 1770)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · obtain ⟨k, hk, m, hm⟩ := h3 t
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩
  · refine ⟨5, by norm_num, 3072 * t + 2452, ?_⟩
    rw [show (81 * (9 * t + 7) + 14 : ℕ) = 729 * t + 581 by ring]
    rw [chain5 (729 * t + 581) (972 * t + 775) (1296 * t + 1034) (1728 * t + 1379) (2304 * t + 1839)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)]
    push_cast; ring
  · obtain ⟨k, hk, m, hm⟩ := h4 t
    exact ⟨k, hk, m, by rw [← hm]; congr 2; ring⟩

end OMA.R_oeis_a085068_R1_H2_R1_H2_R1
