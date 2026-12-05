import OMAReductions.R_oeis_a246827_R1_H1_R1
import Mathlib

/-! `120` and `672` are `3`-perfect; for `n = 2m` with `m` odd and coprime to `P ∈ {120, 672}`,
`σ(P m)/(P m) = 3 σ(m)/m = 2 σ(n)/n`. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

theorem OMA.A246827.s120 : ArithmeticFunction.sigma 1 120 = 360 := by decide +kernel

theorem OMA.A246827.s672 : ArithmeticFunction.sigma 1 672 = 2016 := by decide +kernel

theorem OMA.A246827.s2 : ArithmeticFunction.sigma 1 2 = 3 := by decide +kernel

theorem OMA.A246827.key (P m : ℕ) (hP : ArithmeticFunction.sigma 1 P = 3 * P) (hP0 : 0 < P)
    (hm : m % 2 = 1) (hc : Nat.Coprime P m) :
    ∃ x : ℕ, 0 < x ∧ (ArithmeticFunction.sigma 1 x : ℚ) / x =
      2 * (ArithmeticFunction.sigma 1 (2 * m) : ℚ) / ((2 * m : ℕ) : ℚ) := by
  have hm0 : 0 < m := by omega
  have c2 : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  refine ⟨P * m, Nat.mul_pos hP0 hm0, ?_⟩
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c2, hP, OMA.A246827.s2]
  have hP' : (P : ℚ) ≠ 0 := by exact_mod_cast hP0.ne'
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  push_cast
  field_simp

theorem OMA.solution : OMA.R_oeis_a246827_R1_H1_R1.H1 := by
  intro n hn h4 hc
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have hm : m % 2 = 1 := by omega
  have c8 : Nat.Coprime 8 m := by
    have := Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      (by omega : ¬ 2 ∣ m))
    simpa using this
  have c32 : Nat.Coprime 32 m := by
    have := Nat.Coprime.pow_left 5 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2
      (by omega : ¬ 2 ∣ m))
    simpa using this
  rcases hc with hc | hc
  · have h15 : Nat.Coprime 15 m :=
      (Nat.Coprime.coprime_dvd_left (Dvd.intro_left 2 rfl) hc).symm
    have : Nat.Coprime 120 m := by
      have := Nat.Coprime.mul c8 h15
      simpa using this
    exact OMA.A246827.key 120 m (by rw [OMA.A246827.s120]) (by norm_num) hm this
  · have h21 : Nat.Coprime 21 m :=
      (Nat.Coprime.coprime_dvd_left (Dvd.intro_left 2 rfl) hc).symm
    have : Nat.Coprime 672 m := by
      have := Nat.Coprime.mul c32 h21
      simpa using this
    exact OMA.A246827.key 672 m (by rw [OMA.A246827.s672]) (by norm_num) hm this
