import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1
import Mathlib

/-! Direct strong induction for cubefree Mordell parameter normalization. -/
-- Credit: @dynamicwebpaige

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1.H1 := by
  intro D₀
  induction D₀ using Nat.strong_induction_on with
  | _ D ih =>
    intro z hD hz hd
    by_cases h : ∀ p ∈ D.primeFactors, ¬ p ^ 3 ∣ D
    · exact ⟨D, z, hD, hz, rfl, h, hd⟩
    · push Not at h
      obtain ⟨p, hp, k, hk⟩ := h
      have q := Nat.prime_of_mem_primeFactors hp
      have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => by simp [e] at hk; omega
      obtain ⟨d, w, h1, h2, h3, h4, h5⟩ := ih k
        (hk ▸ lt_mul_of_one_lt_left hk0 (one_lt_pow₀ q.one_lt (by decide)))
        (p * z) hk0 (mul_pos q.pos hz) fun r hr h2 =>
          dvd_mul_of_dvd_right (hd r (Nat.primeFactors_mono ⟨p ^ 3, by rw [hk]; ring⟩ hD.ne' hr) h2) p
      exact ⟨d, w, h1, h2, by rw [h3, hk]; ring, h4, h5⟩
