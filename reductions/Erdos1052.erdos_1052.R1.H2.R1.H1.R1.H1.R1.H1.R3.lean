import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Graham's residual prime-path obstruction after stripping 5,19,31,61. -/
def H1 : Prop := ∀ (m : ℕ) (P : Finset ℕ), 9 ≤ m →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 5 ∉ P → 31 ∉ P →
    (∀ p ∈ P, ¬ 19 ∣ p+1) → (P.filter (fun p => 3 ∣ p+1)).card ≤ 1 →
    (2^m+1)*2048*(∏ p ∈ P, (p+1)) = 2^(m+1)*1539*∏ p ∈ P, p → False

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → padicValNat 2 n % 18 ≠ 9 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    (∀ d ∈ ({10, 12, 14, 15, 16, 17, 18, 19, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n ≤ A

theorem reduce_nine (h : H1) {m : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P) (hm : m % 18 = 9)
    (E : (2^m+1)*(1+3^5)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^5*∏ p ∈ P, p) : False := by
  have hseed : 513 ∣ 2^m+1 := by
    have hh := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 9) (e := m) hm
    simpa [Nat.add_comm] using hh
  have h19seed := (by decide : 19 ∣ 513).trans hseed
  obtain ⟨s1,s2,_,s4,_,_,s7,_⟩ := facts hp (prime_dvd_three_pow (e := 5)) E
  have p19 := s2 19 (by norm_num) (by norm_num) (by decide) h19seed
  have p5 := s1 5 (by norm_num) (by norm_num) (by decide) 19 p19 (by decide)
  have p61 := s7 61 (by norm_num) (by norm_num) (by decide) (by decide)
  have p31 := s1 31 (by norm_num) (by norm_num) (by decide) 61 p61 (by decide)
  let T : Finset ℕ := {5,19,31,61}
  let R := P \ T
  have hT : T ⊆ P := by
    intro x hx
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hsub : R ⊆ P := Finset.sdiff_subset
  have es := Finset.prod_sdiff (f := fun p : ℕ => p+1) hT
  have ep := Finset.prod_sdiff (f := fun p : ℕ => p) hT
  rw [← es, ← ep] at E
  change (2^m+1)*(1+3^5)*((∏ p ∈ R, (p+1))*(∏ p ∈ T, (p+1))) =
    2^(m+1)*3^5*((∏ p ∈ R, p)*(∏ p ∈ T, p)) at E
  rw [show ∏ p ∈ T, (p+1) = 238080 from by decide, show ∏ p ∈ T, p = 179645 from by decide] at E
  have er : (2^m+1)*2048*(∏ p ∈ R, (p+1)) = 2^(m+1)*1539*∏ p ∈ R, p := by
    have hh : 28365 * ((2^m+1)*2048*(∏ p ∈ R, (p+1))) = 28365 * (2^(m+1)*1539*∏ p ∈ R, p) := by nlinarith only [E]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 28365) hh
  have hr3 : 3 ∉ R := fun hh => h3 (hsub hh)
  have hval := congrArg (fun t : ℕ => t.factorization 3) er
  have hpn : (∏ p ∈ R, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hh => (hp p (hsub hh)).1.ne_zero
  have hsn : (∏ p ∈ R, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  change ((2^m+1)*2048*(∏ p ∈ R, (p+1))).factorization 3 =
    (2^(m+1)*1539*(∏ p ∈ R, p)).factorization 3 at hval
  rw [Nat.factorization_mul (by positivity) hsn, Nat.factorization_mul (by positivity) (by decide),
      Nat.factorization_mul (by positivity) hpn, Nat.factorization_mul (by positivity) (by decide)] at hval
  simp only [Finsupp.add_apply] at hval
  have h0 : (∏ p ∈ R, p).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro hh
    obtain ⟨p,hpR,hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp hh
    exact hr3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p (hsub hpR)).1).mp hd).symm ▸ hpR))
  have h20 : (2^(m+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hh => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hh))
  have hv : 3 ≤ (2^m+1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp
    ((by decide : 3^3 ∣ 513).trans hseed)
  rw [h0,h20,show (1539:ℕ).factorization 3 = 4 by
    apply le_antisymm
    · by_contra! hh
      exact (by decide : ¬ 3^5 ∣ 1539) ((Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mpr (by omega))
    · exact (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide),show (2048:ℕ).factorization 3 = 0 from Nat.factorization_eq_zero_of_not_dvd (by decide),
    Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hval
  have hbud : (R.filter (fun p => 3 ∣ p+1)).card ≤ 1 := by
    have hb := Finset.card_nsmul_le_sum (R.filter (fun p => 3 ∣ p+1)) (fun p => (p+1).factorization 3) 1
      (fun p hh => one_le_fact3 (by omega) (Finset.mem_filter.mp hh).2)
    simp at hb
    have hs := Finset.sum_le_sum_of_subset (f := fun p : ℕ => (p+1).factorization 3) (Finset.filter_subset (fun p => 3 ∣ p+1) R)
    omega
  exact h m R (by omega) (fun p hh => hp p (hsub hh)) hr3 (by simp [R,T]) (by simp [R,T])
    (fun p hh => s4 19 (by norm_num) (by norm_num) (by decide) h19seed p (hsub hh)) hbud er

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro hw ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, fun n hn hS he hsieve => ?_⟩
  rcases he with he | he
  · by_cases hm : padicValNat 2 n % 18 = 9
    · have hpos : n ≠ 0 := hn.2.ne'
      have hr : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
        intro r hr hr2 hr3
        have hprime := Nat.prime_of_mem_primeFactors hr
        have hfact := hprime.factorization_pos_of_dvd hpos (Nat.dvd_of_mem_primeFactors hr)
        have hlt : ¬ 2 ≤ n.factorization r := fun hh =>
          hr3 ((hS r).mp ⟨hprime,hr2,(hprime.pow_dvd_iff_le_factorization hpos).mpr hh⟩)
        omega
      have h3p := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0),hpos⟩
      obtain ⟨hp,E⟩ := kernel_balance_one hn h3p (by norm_num) hr
      rw [he,Nat.factorization_def n Nat.prime_two] at E
      exact (reduce_nine hw hp (by simp) hm E).elim
    · exact (hA n hn hS he hm hsieve).trans (le_max_left _ _)
  · exact (hB n hn hS he hsieve).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3
