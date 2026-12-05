import OMAReductions.R_oeis_a244254_R1
import Mathlib

-- Step oeis-a244254.R1.H2: hypothesis H2 of reduction oeis-a244254.R1
-- Credit: @altock

lemma exists_t_aux (p Q r c : ℕ) [Fact p.Prime] (hpQ : ¬ p ∣ Q) :
    ∃ t : ℕ, ((Q * t + r : ℕ) : ZMod p) = (c : ZMod p) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hQ0 : (Q : ZMod p) ≠ 0 := by
    intro h
    exact hpQ ((CharP.cast_eq_zero_iff (ZMod p) p Q).mp h)
  refine ⟨(((c : ZMod p) - r) * (Q : ZMod p)⁻¹).val, ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm ((c : ZMod p) - r),
    ← mul_assoc, mul_inv_cancel₀ hQ0, one_mul, sub_add_cancel]

theorem OMA.solution : OMA.R_oeis_a244254_R1.H2 := by
  unfold OMA.R_oeis_a244254_R1.H2
  intro m hm
  obtain ⟨d, hd⟩ : ∃ d, d = (m+1).factorial * (2*(m+1).factorial + 1) := ⟨_, rfl⟩
  have hdpos : 0 < d := by rw [hd]; positivity
  have hfd : (m+1).factorial ∣ d := by rw [hd]; exact dvd_mul_right _ _
  obtain ⟨F, hF⟩ : ∃ F, F = (m*d).factorial := ⟨_, rfl⟩
  have hFpos : 0 < F := by rw [hF]; exact Nat.factorial_pos _
  let S := (Finset.range (m*d+1)).filter (fun j => ¬ d ∣ j)
  let q : ℕ → ℕ := fun j => ((F / j) * F + 1).minFac
  have key : ∀ j ∈ S, (q j).Prime ∧ m*d < q j ∧ q j ∣ F*F + j := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_range] at hj
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exact absurd (by rw [h]; exact dvd_zero d) hj.2
      · exact h
    have hFj : j * (F / j) = F :=
      Nat.mul_div_cancel' (by rw [hF]; exact Nat.dvd_factorial hj0 (by omega))
    have hne : F / j * F + 1 ≠ 1 := by
      have h1 : F / j ≠ 0 := by
        intro h; rw [h, mul_zero] at hFj; omega
      have : F / j * F ≠ 0 := Nat.mul_ne_zero h1 hFpos.ne'
      omega
    have hqp : (q j).Prime := Nat.minFac_prime hne
    refine ⟨hqp, ?_, ?_⟩
    · by_contra hle
      push_neg at hle
      have h1 : q j ∣ F := by rw [hF]; exact Nat.dvd_factorial hqp.pos hle
      have h2 : q j ∣ F / j * F + 1 := Nat.minFac_dvd _
      have h3 : q j ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_left h1 _)).mp h2
      exact hqp.one_lt.ne' (Nat.dvd_one.mp h3)
    · have e : F * F + j = j * (F / j * F + 1) := by
        rw [mul_add, ← mul_assoc, hFj, mul_one]
      rw [e]
      exact Dvd.dvd.mul_left (Nat.minFac_dvd _) _
  refine ⟨d, 2*(m+1).factorial, ∏ j ∈ S, q j, F*F, hdpos, ?_, ?_, hd, ?_, ?_⟩
  · rw [hd, mul_assoc 2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  · exact Finset.prod_pos (fun j hj => (key j hj).1.pos)
  · intro p hp
    haveI := Fact.mk hp
    by_cases hpQ : p ∣ ∏ j ∈ S, q j
    · obtain ⟨j, hjS, hpj⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hpQ
      obtain ⟨hqp, hqgt, hqdvd⟩ := key j hjS
      have hpeq : p = q j := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpj
      rw [← hpeq] at hqgt hqdvd
      have hj := hjS
      simp only [S, Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨0, fun i hi hdiv => ?_⟩
      rw [mul_zero, zero_add] at hdiv
      have hid : i*d ≤ m*d := Nat.mul_le_mul_right d hi
      have hne : i*d ≠ j := fun h => hj.2 (by rw [← h]; exact dvd_mul_left d i)
      rcases lt_or_gt_of_ne hne with h | h
      · have e : F*F + j = (F*F + i*d) + (j - i*d) := by omega
        rw [e] at hqdvd
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hdiv).mp hqdvd)
        omega
      · have e : F*F + i*d = (F*F + j) + (i*d - j) := by omega
        rw [e] at hdiv
        have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right hqdvd).mp hdiv)
        omega
    · have hpm : ¬ p ∣ d → m + 1 < p := by
        intro h
        by_contra hle
        push_neg at hle
        exact h (dvd_trans (Nat.dvd_factorial hp.pos hle) hfd)
      by_cases hpd : p ∣ d
      · obtain ⟨t, ht⟩ := exists_t_aux p _ (F*F) 1 hpQ
        refine ⟨t, fun i hi hdiv => ?_⟩
        have h0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdiv
        have hd0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hpd
        rw [Nat.cast_add, ht, Nat.cast_mul, hd0, mul_zero, add_zero, Nat.cast_one] at h0
        exact one_ne_zero h0
      · obtain ⟨t, ht⟩ := exists_t_aux p _ (F*F) d hpQ
        refine ⟨t, fun i hi hdiv => ?_⟩
        have h0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hdiv
        rw [Nat.cast_add, ht, ← Nat.cast_add] at h0
        have h1 := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
        have h2 : d + i*d = (i+1)*d := by ring
        rw [h2] at h1
        rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
        · have := Nat.le_of_dvd (by omega) h
          have := hpm hpd
          omega
        · exact hpd h
  · intro j hj hnd
    have hjS : j ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hnd⟩
    exact ⟨q j, (key j hjS).1, Finset.dvd_prod_of_mem _ hjS, (key j hjS).2.2⟩
