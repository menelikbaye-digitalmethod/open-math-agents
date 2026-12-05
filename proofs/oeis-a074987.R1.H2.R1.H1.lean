import OMAReductions.R_oeis_a074987_R1_H2_R1
import Mathlib

/-! For `x = p m` with `p ∤ m` and every prime factor of `p - 1` dividing `m`, the partner
`y = (p - 1) m` has `φ(y) = (p - 1) φ(m) = φ(x)` and `y < x`. -/

theorem OMA.TOT89.tot_mul_sub (a m : ℕ) (ha : a ≠ 0) (hm : m ≠ 0)
    (h : a.primeFactors ⊆ m.primeFactors) : Nat.totient (a * m) = a * Nat.totient m := by
  have e : (a * m).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_mul ha hm, Finset.union_eq_right.2 h]
  have h1 := Nat.totient_mul_prod_primeFactors (a * m)
  have h2 := Nat.totient_mul_prod_primeFactors m
  rw [e] at h1
  have hP : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  apply Nat.eq_of_mul_eq_mul_right hP
  rw [h1, mul_assoc a (Nat.totient m), h2]
  ring

theorem OMA.TOT89.table : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
    p.Prime ∧ (p - 1) ∣ 1806 ^ 10 ∧ 2 ≤ p := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem OMA.solution : OMA.R_oeis_a074987_R1_H2_R1.H1 := by
  intro x p hx hd _ hp hpx hp2
  have hd' : 1806 ∣ x := (Dvd.intro_left _ (by norm_num : 1806 * 1806 = 1806 ^ 2)).trans hd
  obtain ⟨hpp, hdv, hp2le⟩ := OMA.TOT89.table p hp
  obtain ⟨m, rfl⟩ := hpx
  have hm0 : m ≠ 0 := by rintro rfl; simp at hx
  have hpm : ¬ p ∣ m := by
    intro h; apply hp2; rw [pow_two]; exact Nat.mul_dvd_mul_left p h
  have ha0 : p - 1 ≠ 0 := by omega
  have hsub : (p - 1).primeFactors ⊆ m.primeFactors := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqB : q ∣ 1806 := hqp.dvd_of_dvd_pow (hqd.trans hdv)
    have hqx : q ∣ p * m := hqB.trans hd'
    rcases (Nat.Prime.dvd_mul hqp).1 hqx with h | h
    · exfalso
      have : q ∣ p - (p - 1) := Nat.dvd_sub h hqd
      rw [show p - (p - 1) = 1 by omega] at this
      exact hqp.one_lt.ne' (Nat.dvd_one.1 this)
    · exact Nat.mem_primeFactors.2 ⟨hqp, h, hm0⟩
  have htot : Nat.totient ((p - 1) * m) = Nat.totient (p * m) := by
    rw [OMA.TOT89.tot_mul_sub _ _ ha0 hm0 hsub,
      Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpm), Nat.totient_prime hpp]
  have hlt : (p - 1) * m < p * m :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hm0)
  have hpos : 0 < (p - 1) * m := Nat.pos_of_ne_zero (Nat.mul_ne_zero ha0 hm0)
  exact ⟨(p - 1) * m, hlt.ne, le_trans hlt.le (Nat.le_mul_of_pos_left _ (by norm_num)), htot⟩
