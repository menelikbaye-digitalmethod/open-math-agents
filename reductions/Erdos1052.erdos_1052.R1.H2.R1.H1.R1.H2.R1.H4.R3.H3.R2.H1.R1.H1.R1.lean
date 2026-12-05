import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R2.H1.R1.H1
-- Credit: @aheldar
-- The step is reduced to its arithmetic core: one suitable factor of 17^512+1 (H1) and one of 17^1024+1 (H2).
-- Then both branches of the step are empty and A = 0 works. `simple` and `collision` are copies of the
-- private lemmas of the parent reduction (credit @CodeWhale44); `source_dvd`, `prod_eq_two_mul`,
-- `one_add_pow_dvd_of_odd_mul` and `exists_prime_mod3` are used from the imported reductions.
-- Desk notes #265317, #291178, #291186: no factor of either number below about 2*10^17 is known.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul one_add_pow_dvd_of_odd_mul)

/-- `17^512 + 1` has a divisor `≡ 5 (mod 6)`, or a prime factor `≡ -1` modulo `5`, `7`, `11` or `31`. -/
def H1 : Prop :=
  (∃ w : ℕ, w % 6 = 5 ∧ w ∣ 17 ^ 512 + 1) ∨
    ∃ p : ℕ, p.Prime ∧ p ∣ 17 ^ 512 + 1 ∧ (p % 5 = 4 ∨ p % 7 = 6 ∨ p % 11 = 10 ∨ p % 31 = 30)

/-- `17^1024 + 1` has a divisor `≡ 5 (mod 6)`, or a prime factor `≡ -1` modulo `5`, `7`, `11` or `31`. -/
def H2 : Prop :=
  (∃ w : ℕ, w % 6 = 5 ∧ w ∣ 17 ^ 1024 + 1) ∨
    ∃ p : ℕ, p.Prime ∧ p ∣ 17 ^ 1024 + 1 ∧ (p % 5 = 4 ∨ p % 7 = 6 ∨ p % 11 = 10 ∨ p % 31 = 30)

theorem simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 17)
    (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ 17) (hd : p ∣ n) : n.factorization p = 1 := by
  have one := (hp.pow_dvd_iff_le_factorization (k := 1) hn.2.ne').mp (by simpa using hd)
  have hlt : ¬ 2 ≤ n.factorization p := fun h =>
    hz ((hu p).mp ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  omega

theorem collision {n c p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 17)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ 17)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (h1 : c ∣ 1 + p ^ n.factorization p) (h2 : c ∣ 1 + q ^ n.factorization q) : False := by
  let f := fun r : ℕ => 1 + r ^ n.factorization r
  have hq' := Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩
  have hd := Nat.mul_dvd_mul h1 (h2.trans (Finset.dvd_prod_of_mem f hq'))
  change c * c ∣ f p * ∏ r ∈ n.primeFactors.erase p, f r at hd
  rw [Finset.mul_prod_erase _ _ hp] at hd
  change c * c ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) at hd
  rw [prod_eq_two_mul hn] at hd
  have hcop : Nat.Coprime c 2 := (hc.coprime_iff_not_dvd).mpr
    (fun h => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h))
  exact hcz ((hu c).mp ⟨hc, hc2, (hcop.pow_left 2).dvd_of_dvd_mul_left (by simpa [pow_two] using hd)⟩)

/-- A simple prime `p` of `n` with `p ≡ -1` modulo `3`, `5`, `7`, `11` or `31` is impossible in this branch:
`5 ∣ p + 1` would give `5 ∣ n`, and `3, 7, 11, 31 ∣ p + 1` collide with the supplies `1 + 11`, `1 + 13`,
`1 + 43`, `1 + 61`. -/
theorem killer {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 17) (h5 : ¬ 5 ∣ n)
    (hfix : ∀ q ∈ ({3, 7, 11, 13, 31, 43, 61} : Finset ℕ), q ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp17 : p ≠ 17) (hpn : p ∣ n)
    (hp11 : p ≠ 11) (hp13 : p ≠ 13) (hp43 : p ≠ 43) (hp61 : p ≠ 61)
    (hres : p % 3 = 2 ∨ p % 5 = 4 ∨ p % 7 = 6 ∨ p % 11 = 10 ∨ p % 31 = 30) : False := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have mem : ∀ {q : ℕ}, q.Prime → q ∣ n → q ∈ n.primeFactors := fun hq hqn =>
    Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
  have ep := simple hn hu hp hp2 hp17 hpn
  have hpm := mem hp hpn
  have partner : ∀ {c q : ℕ}, c.Prime → c ≠ 2 → c ≠ 17 → q.Prime → q ≠ 2 → q ≠ 17 → q ∣ n → p ≠ q →
      c ∣ 1 + p → c ∣ 1 + q → False := by
    intro c q hc hc2 hc17 hq hq2 hq17 hqn hne h1 h2
    have eq := simple hn hu hq hq2 hq17 hqn
    exact collision hn hu hc hc2 hc17 hpm (mem hq hqn) hne (by rw [ep, pow_one]; exact h1)
      (by rw [eq, pow_one]; exact h2)
  rcases hres with h | h | h | h | h
  · exact partner (c := 3) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (hfix 11 (by simp)) hp11 (by omega) (by norm_num)
  · have hd : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← prod_eq_two_mul hn]
      exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpm
    rw [ep, pow_one] at hd
    have h5d : 5 ∣ 2 * n := (show 5 ∣ 1 + p by omega).trans hd
    exact h5 (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 5 2) h5d)
  · exact partner (c := 7) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (hfix 13 (by simp)) hp13 (by omega) (by norm_num)
  · exact partner (c := 11) (q := 43) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (hfix 43 (by simp)) hp43 (by omega) (by norm_num)
  · exact partner (c := 31) (q := 61) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (hfix 61 (by simp)) hp61 (by omega) (by norm_num)

/-- A prime factor of `17^d + 1` divides `n` when `v₁₇(n) = d * u` with `u` odd. -/
theorem factor_dvd {n d u p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 17)
    (he : n.factorization 17 = d * u) (hodd : u % 2 = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ 17 ^ d + 1) : p ∣ n := by
  have hz := (hu 17).mpr rfl
  have zmem : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz.1, (dvd_pow_self 17 (by norm_num : 2 ≠ 0)).trans hz.2.2, hn.2.ne'⟩
  have rem : n.factorization 17 % (2 * d) = d := by
    rw [he, Nat.mul_comm 2 d, Nat.mul_mod_mul_left, hodd, Nat.mul_one]
  have h1 : p ∣ 1 + 17 ^ n.factorization 17 :=
    (show p ∣ 1 + 17 ^ d by rwa [Nat.add_comm]).trans (one_add_pow_dvd_of_odd_mul rem)
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1.source_dvd hn zmem hp hp2 h1

/-- One level `d` of the `17`-adic exponent dies from one suitable factor of `17^d + 1`. -/
theorem level_dead {n d u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 17) (h5 : ¬ 5 ∣ n)
    (hfix : ∀ q ∈ ({3, 7, 11, 13, 31, 43, 61} : Finset ℕ), q ∣ n)
    (he : n.factorization 17 = d * u) (hodd : u % 2 = 1)
    (hsmall : ∀ p, p ∣ 17 ^ d + 1 → p ≠ 11 ∧ p ≠ 13 ∧ p ≠ 17 ∧ p ≠ 43 ∧ p ≠ 61)
    (hH : (∃ w : ℕ, w % 6 = 5 ∧ w ∣ 17 ^ d + 1) ∨
      ∃ p : ℕ, p.Prime ∧ p ∣ 17 ^ d + 1 ∧ (p % 5 = 4 ∨ p % 7 = 6 ∨ p % 11 = 10 ∨ p % 31 = 30)) :
    False := by
  obtain ⟨p, hp, hp2, hpd, hres⟩ : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ 17 ^ d + 1 ∧
      (p % 3 = 2 ∨ p % 5 = 4 ∨ p % 7 = 6 ∨ p % 11 = 10 ∨ p % 31 = 30) := by
    rcases hH with ⟨w, hw, hwd⟩ | ⟨p, hp, hpd, hres⟩
    · obtain ⟨p, hp, hpw, hp3⟩ := exists_prime_mod3 w (by omega)
      refine ⟨p, hp, ?_, hpw.trans hwd, Or.inl hp3⟩
      rintro rfl
      omega
    · refine ⟨p, hp, ?_, hpd, Or.inr hres⟩
      rintro rfl
      rcases hres with h | h | h | h <;> omega
  have hpn := factor_dvd hn hu he hodd hp hp2 hpd
  obtain ⟨h11, h13, h17, h43, h61⟩ := hsmall p hpd
  exact killer hn hu h5 hfix hp hp2 h17 hpn h11 h13 h43 h61 hres

theorem small512 : ∀ p, p ∣ 17 ^ 512 + 1 → p ≠ 11 ∧ p ≠ 13 ∧ p ≠ 17 ∧ p ≠ 43 ∧ p ≠ 61 := by
  intro p hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hp (by decide +kernel)

theorem small1024 : ∀ p, p ∣ 17 ^ 1024 + 1 → p ≠ 11 ∧ p ≠ 13 ∧ p ≠ 17 ∧ p ≠ 43 ∧ p ≠ 61 := by
  intro p hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact absurd hp (by decide +kernel)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1.H1 := by
  intro h1 h2
  refine ⟨0, ?_⟩
  intro n hn hu _ _ h5 hfix hcase
  exfalso
  rcases hcase with ⟨u, he, hodd, -⟩ | ⟨u, he, hodd, -⟩
  · exact level_dead hn hu h5 hfix he hodd small512 h1
  · exact level_dead hn hu h5 hfix he hodd small1024 h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1_H1_R1
