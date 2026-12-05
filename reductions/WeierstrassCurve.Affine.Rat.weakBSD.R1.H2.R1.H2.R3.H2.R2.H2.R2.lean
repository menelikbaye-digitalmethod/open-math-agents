import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H2
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2

/-- The quartic-free family can be restricted to coefficients not divisible by four. -/
def H1 : Prop := ∀ w : ℤ, w ≠ 0 → (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ w) →
  (∀ p : ℕ, p.Prime → p % 8 = 3 → w ≠ -(p : ℤ) ∧ w ≠ 4*(p : ℤ)) →
  ¬ (4 : ℤ) ∣ w →
  let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (w : ℚ), 0⟩
  ¬ ∃ x : ℕ → F.tateShafarevich, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
    ∀ n, (2 : ℕ) • x (n+1) = x n

/-- The dual rational 2-isogeny should induce a map on the registered Sha groups
with kernel killed by two. Only this kernel bound, not surjectivity, is needed. -/
def H2 : Prop := ∀ w : ℤ, w ≠ 0 →
  let F : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (w : ℚ), 0⟩
  let F' : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, ((-4 * w : ℤ) : ℚ), 0⟩
  ∃ r : F'.tateShafarevich →+ F.tateShafarevich, ∀ x, r x = 0 → (2 : ℕ) • x = 0

lemma normalize_partner {z : ℤ} (hz : z ≠ 0)
    (hfree : ∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ z)
    (hexc : ∀ p : ℕ, p.Prime → p % 8 = 3 → z ≠ -(p : ℤ) ∧ z ≠ 4*(p : ℤ))
    (h4 : (4 : ℤ) ∣ z) :
    ∃ w : ℤ, z = -4 * w ∧ w ≠ 0 ∧ (∀ m : ℕ, 2 ≤ m → ¬ (m : ℤ)^4 ∣ w) ∧
      (∀ p : ℕ, p.Prime → p % 8 = 3 → w ≠ -(p : ℤ) ∧ w ≠ 4*(p : ℤ)) ∧
      ¬ (4 : ℤ) ∣ w := by
  obtain ⟨v, hv⟩ := h4
  let w := -v
  have hzw : z = -4 * w := by rw [hv]; simp [w]
  have hw4 : ¬ (4 : ℤ) ∣ w := by
    rintro ⟨c, hc⟩
    refine hfree 2 (by decide) ⟨-c, ?_⟩
    rw [hzw, hc]
    ring
  refine ⟨w, hzw, ?_, ?_, ?_, hw4⟩
  · intro hw
    exact hz (by rw [hzw, hw, mul_zero])
  · intro m hm hmw
    exact hfree m hm (by rw [hzw]; exact dvd_mul_of_dvd_right hmw _)
  · intro p hp hmod
    refine ⟨?_, fun hw => hw4 ⟨p, hw⟩⟩
    intro hw
    exact (hexc p hp hmod).2 (by rw [hzw, hw]; ring)

lemma map_tower {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (r : A →+ B) (hr : ∀ x, r x = 0 → (2 : ℕ) • x = 0)
    (h : ∃ x : ℕ → A, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
      ∀ n, (2 : ℕ) • x (n+1) = x n) :
    ∃ y : ℕ → B, y 0 ≠ 0 ∧ (2 : ℕ) • y 0 = 0 ∧
      ∀ n, (2 : ℕ) • y (n+1) = y n := by
  obtain ⟨x, hx, h2, ht⟩ := h
  by_cases h0 : r (x 0) = 0
  · refine ⟨fun n => r (x (n+1)), ?_, ?_, fun n => ?_⟩
    · intro h1
      exact hx ((ht 0).symm.trans (hr _ h1))
    · change (2 : ℕ) • r (x (0+1)) = 0
      rw [← map_nsmul, ht 0, h0]
    · rw [← map_nsmul, ht (n+1)]
  · exact ⟨fun n => r (x n), h0, by rw [← map_nsmul, h2, map_zero],
      fun n => by rw [← map_nsmul, ht n]⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2.H2 := by
  intro hsmall hisog z hz hfree hexc
  by_cases h4 : (4 : ℤ) ∣ z
  · obtain ⟨w, rfl, hw, hfreew, hexcw, hw4⟩ := normalize_partner hz hfree hexc h4
    obtain ⟨r, hr⟩ := hisog w hw
    exact fun h => hsmall w hw hfreew hexcw hw4 (map_tower r hr h)
  · exact hsmall z hz hfree hexc h4

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R2
