import OMAReductions.R_oeis_a076445_R1

-- Reduction oeis-a076445.R1.H3.R1 of step oeis-a076445.R1.H3
-- Credit: @Alewawa

namespace OMA.R_oeis_a076445_R1_H3_R1

open OMA.S_oeis_a076445 (Powerful)

/-- Obstruction from the two coprime factors immediately around a multiple of six. -/
def H1 : Prop :=
  ∀ t : ℕ, Powerful (6 * t + 5) → Powerful (6 * t + 7) →
    ¬ Powerful (36 * (t + 1) ^ 2 + 1)

/-- Obstruction to a pair of simultaneous quadratic equations with squarefree coefficients. -/
def H2 : Prop :=
  ∀ a b c u v w : ℕ, Squarefree a → Squarefree b → Squarefree c →
    1 < b → 0 < v → a % 12 = 11 → c % 12 = 1 →
    a ∣ u → b ∣ 6 * v → c ∣ w →
    a * u ^ 2 + 1 = 36 * b * v ^ 2 →
    36 * b * v ^ 2 + 1 = c * w ^ 2 → False

private lemma prime_dvd_square_part {p d u : ℕ} (hp : p.Prime)
    (hd : Squarefree d) (hsq : p ^ 2 ∣ d * u ^ 2) : p ∣ u := by
  by_contra hpu
  have hcop := ((hp.coprime_iff_not_dvd.mpr hpu).pow_left 2).pow_right 2
  exact Nat.squarefree_iff_prime_squarefree.mp hd p hp
    (by simpa [pow_two] using hcop.dvd_of_dvd_mul_right hsq)

private lemma squarefree_part {n : ℕ} (hn : Powerful n) :
    ∃ d u : ℕ, Squarefree d ∧ d ∣ u ∧ n = d * u ^ 2 := by
  obtain ⟨d, u, heq, hd⟩ := Nat.sq_mul_squarefree n
  have hu : u ≠ 0 := by
    rintro rfl
    simp at heq
    exact (Nat.ne_of_gt hn.1) heq.symm
  refine ⟨d, u, hd, ?_, by simpa [Nat.mul_comm] using heq.symm⟩
  rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff hu]
  intro p hp
  obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpn : p ∣ n := heq ▸ dvd_mul_of_dvd_right hpd (u ^ 2)
  have hsq := hn.2 p hprime hpn
  rw [← heq, Nat.mul_comm] at hsq
  exact Nat.mem_primeFactors.mpr ⟨hprime, prime_dvd_square_part hprime hd hsq, hu⟩

private lemma powerful_factor {a b : ℕ} (h : Powerful (a * b))
    (hab : a.Coprime b) : Powerful a := by
  refine ⟨?_, ?_⟩
  · exact Nat.pos_of_ne_zero (fun ha => by simpa [ha] using h.1)
  · intro p hp hpa
    have hc := (hab.of_dvd_left hpa).pow_left 2
    exact hc.dvd_of_dvd_mul_right (h.2 p hp (dvd_mul_of_dvd_left hpa b))

private lemma coeff_mod_twelve {a u r : ℕ} (hr : r = 1 ∨ r = 11)
    (h : (a * u ^ 2) % 12 = r) : a % 12 = r := by
  rw [Nat.mul_mod, Nat.pow_mod] at h
  have ha := Nat.mod_lt a (by decide : 0 < 12)
  have hu := Nat.mod_lt u (by decide : 0 < 12)
  generalize a % 12 = i at h ha ⊢
  generalize u % 12 = j at h hu
  rcases hr with rfl | rfl <;>
    revert h <;> interval_cases i <;> interval_cases j <;> decide

theorem main : H1 → H2 → OMA.R_oeis_a076445_R1.H3 := by
  intro h1 h2 n hn
  rintro ⟨hleft, hmiddle, hright⟩
  obtain ⟨b, s, hb, hbs, hcenter⟩ := squarefree_part hmiddle
  have h36 : 36 ∣ b * s ^ 2 := by rw [← hcenter]; omega
  have hs2 : 2 ∣ s :=
    prime_dvd_square_part Nat.prime_two hb (dvd_trans (by decide : 2 ^ 2 ∣ 36) h36)
  have hs3 : 3 ∣ s :=
    prime_dvd_square_part Nat.prime_three hb (dvd_trans (by decide : 3 ^ 2 ∣ 36) h36)
  obtain ⟨v, hsv⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) hs2 hs3
  change s = 6 * v at hsv
  have hnorm : n + 1 = 36 * b * v ^ 2 := by
    rw [hcenter, hsv]
    ring
  have hv : 0 < v := by
    apply Nat.pos_of_ne_zero
    intro hv0
    simp [hv0] at hnorm
  by_cases hb1 : b = 1
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
    have hsquare : n + 1 = 36 * (t + 1) ^ 2 := by simpa [hb1] using hnorm
    have hfac : n = (6 * t + 5) * (6 * t + 7) := by
      have h : (6 * t + 5) * (6 * t + 7) + 1 = 36 * (t + 1) ^ 2 := by ring
      omega
    have hcop : (6 * t + 5).Coprime (6 * t + 7) := by
      rw [show 6 * t + 7 = (6 * t + 5) + 2 by omega, Nat.coprime_self_add_right]
      exact Nat.coprime_two_right.mpr ⟨3 * t + 2, by omega⟩
    have hprod : Powerful ((6 * t + 5) * (6 * t + 7)) := hfac ▸ hleft
    have hprod' : Powerful ((6 * t + 7) * (6 * t + 5)) := by
      simpa [Nat.mul_comm] using hprod
    have hup : n + 2 = 36 * (t + 1) ^ 2 + 1 := by omega
    exact h1 t (powerful_factor hprod hcop) (powerful_factor hprod' hcop.symm)
      (hup ▸ hright)
  · have hbgt : 1 < b := by
      have := hb.ne_zero
      omega
    obtain ⟨a, u, ha, hau, hnu⟩ := squarefree_part hleft
    obtain ⟨c, w, hc, hcw, hnw⟩ := squarefree_part hright
    have hamod : a % 12 = 11 :=
      coeff_mod_twelve (Or.inr rfl) (hnu ▸ (by omega : n % 12 = 11))
    have hcmod : c % 12 = 1 :=
      coeff_mod_twelve (Or.inl rfl) (hnw ▸ (by omega : (n + 2) % 12 = 1))
    exact h2 a b c u v w ha hb hc hbgt hv hamod hcmod hau (hsv ▸ hbs) hcw
      (by rw [← hnu, hnorm]) (by rw [← hnorm, ← hnw])

end OMA.R_oeis_a076445_R1_H3_R1
