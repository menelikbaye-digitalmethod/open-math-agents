import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R1.H2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1.H2 := by
  intro c a hc ha S
  dsimp only
  intro hS heq
  have hc0 : c ≠ 0 := by obtain ⟨k, hk⟩ := hc; omega
  have h2c : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  have hpa : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul hpa hc0, Nat.primeFactors_prime_pow (by omega) Nat.prime_two,
      Finset.insert_eq]
  have h2nm : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac : ∀ p, (2 ^ a * c).factorization p = (Finsupp.single 2 a) p + c.factorization p := by
    intro p
    rw [Nat.factorization_mul hpa hc0, Finsupp.add_apply, Nat.factorization_pow,
      Nat.prime_two.factorization]
    simp
  have hc2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  have hu : ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)
      = (2 ^ a + 1) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
    rw [hpf, Finset.prod_insert h2nm, hfac 2, hc2, Finsupp.single_eq_same, add_zero,
      add_comm 1 (2 ^ a)]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 : p ≠ 2 := fun h => h2nm (h ▸ hp)
    rw [hfac p]
    simp [Finsupp.single_apply, Ne.symm hp2]
  have h2b : 2 ∣ 2 ^ a * c := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  have hSodd : ∀ q ∈ S, q.Prime ∧ q ≠ 2 :=
    fun q hq => ⟨(hS q hq).1, fun h => (hS q hq).2 (h ▸ h2b)⟩
  constructor
  · have hdvdP : (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ ∏ q ∈ S, (1 + q) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun q _ => Nat.ordCompl_dvd _ _)
    have hP : (∏ q ∈ S, (1 + q)) ∣ 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
      have e : 2 ^ (a + 1) * (c * ∏ q ∈ S, q) = (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by ring
      rw [e, ← heq]
      exact Dvd.intro_left _ rfl
    have hcop : Nat.Coprime (∏ q ∈ S, ordCompl[2] (1 + q)) (2 ^ (a + 1)) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.prod_left
      intro q _
      exact (Nat.coprime_ordCompl Nat.prime_two (by omega)).symm
    exact hcop.dvd_of_dvd_mul_left (hdvdP.trans hP)
  · intro r hr
    obtain ⟨hrp, hr2⟩ := hSodd r hr
    have hrdvd : r ∣ (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) *
        ∏ p ∈ S, (1 + p) := by
      rw [← hu, heq]
      exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hr) _
    rcases (Nat.Prime.dvd_mul hrp).mp hrdvd with h | h
    · rcases (Nat.Prime.dvd_mul hrp).mp h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · right; right
      obtain ⟨p, hp, hrp1⟩ := (Prime.dvd_finset_prod_iff hrp.prime _).mp h
      refine ⟨p, hp, ?_, hrp1⟩
      obtain ⟨hpp, hp2⟩ := hSodd p hp
      have hle : r ≤ 1 + p := Nat.le_of_dvd (by omega) hrp1
      have hne1 : r ≠ 1 + p := by
        intro h1
        have hpo : Odd p := hpp.odd_of_ne_two hp2
        have hev : Even r := by rw [h1, add_comm]; exact hpo.add_one
        exact hr2 ((Nat.Prime.even_iff hrp).mp hev)
      have hnep : r ≠ p := by
        intro h1
        have h3 : p ∣ 1 + p := h1 ▸ hrp1
        have h4 : p ∣ 1 := (Nat.dvd_add_left (dvd_refl p)).mp h3
        exact hpp.one_lt.ne' (Nat.dvd_one.mp h4)
      omega
