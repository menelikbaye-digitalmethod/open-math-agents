import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R2.H1.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R2.H1.R1.H2.R1.H1
-- Credit: @RiederIU

/-!
# Four more excluded 2-adic valuations of e in the 512 | e branch

For j = 10, 12, 14 and 20 the number 5^(2^j)+1 has a divisor w with w % 3 = 2, checked by
kernel computation. If v2(e) = j, then 5^(2^j)+1 divides 5^e+1, which divides 2n, so n has a
simple prime factor that is 2 mod 3, which the hypotheses forbid. Together with the exclusions
already in the parent, every v2(e) from 9 to 24 except 21 and 22 is impossible. What remains:
v2(e) = 21 (H1), v2(e) = 22 (H2) and v2(e) ≥ 25 (H3).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1

theorem witness10 : (5 ^ 2 ^ 10 + 1) % 222098200322834700098885633 = 0 := by decide +kernel
theorem witness12 : (5 ^ 2 ^ 12 + 1) % 125960554963956072449 = 0 := by decide +kernel
theorem witness14 : (5 ^ 2 ^ 14 + 1) % 1367005311397627489855671697409 = 0 := by decide +kernel
theorem witness20 : (5 ^ 2 ^ 20 + 1) % 729938285969318871041 = 0 := by decide +kernel

/-- If 5^(2^j)+1 has an odd divisor w with w % 3 = 2 and 5 ∤ w, then v2(e) ≠ j. -/
theorem excluded {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (no2mod3 : ∀ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))),
      p % 3 ≠ 2)
    {j w : ℕ} (hw : (5 ^ 2 ^ j + 1) % w = 0) (hw3 : w % 3 = 2) (hw2 : w % 2 = 1)
    (hw5 : w % 5 ≠ 0) :
    n.factorization 5 % (2 * 2 ^ j) ≠ 2 ^ j := by
  intro hj
  obtain ⟨prime, _, balance⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn repeated
  have hd : 1 + 5 ^ 2 ^ j ∣ 1 + 5 ^ n.factorization 5 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 5) hj
  obtain ⟨q, hq, hqw, hq3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 w hw3
  have hwd : w ∣ 1 + 5 ^ 2 ^ j := by
    rw [add_comm]; exact Nat.dvd_of_mod_eq_zero hw
  have hqe : q ∣ 1 + 5 ^ n.factorization 5 := (hqw.trans hwd).trans hd
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ w := hqw
    omega
  have hq5 : q ≠ 5 := by
    rintro rfl
    have : 5 ∣ w := hqw
    omega
  have hqR : q ∣ 2 ^ (padicValNat 2 n + 1) * 5 ^ n.factorization 5 *
      ∏ p ∈ ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))), p := by
    rw [← balance]
    exact (hqe.mul_left _).mul_right _
  rcases (Nat.Prime.dvd_mul hq).mp hqR with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
    · exact hq5 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp (hq.dvd_of_dvd_pow h))
  · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hq (prime p hp).1).mp hqp
    subst this
    exact no2mod3 q hp hq3

-- v2(e) = 21
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → e%(2*2^21)=2^21 →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p ≤ 85, p∈P ↔ p∈D) →
    (∀ c ∈ ({61,73,103,127,199} : Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487 ≤ r) ∧ (c=73 → 1459 ≤ r) ∧ (c=103 → 823 ≤ r) ∧
      (c=127 → 2539 ≤ r) ∧ (c=199 → 397 ≤ r)) →
    (∃ p∈P, ∃ k : ℕ, p+1=313*k ∧ k%6=2 ∧ (p=2503 ∨ 15649≤p) ∧
      (p=2503 → ∃ r∈P, ∃ j : ℕ, r+1=2503*j ∧ j%6=2 ∧ 20023≤r)) →
    997∈P → (∃ r∈P, ∃ k : ℕ, r+1=997*k ∧ k%6=2 ∧ (r=1993 ∨ 121633≤r)) → a≤A

-- v2(e) = 22
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → e%(2*2^22)=2^22 →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p ≤ 85, p∈P ↔ p∈D) →
    (∀ c ∈ ({61,73,103,127,199} : Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487 ≤ r) ∧ (c=73 → 1459 ≤ r) ∧ (c=103 → 823 ≤ r) ∧
      (c=127 → 2539 ≤ r) ∧ (c=199 → 397 ≤ r)) →
    (∃ p∈P, ∃ k : ℕ, p+1=313*k ∧ k%6=2 ∧ (p=2503 ∨ 15649≤p) ∧
      (p=2503 → ∃ r∈P, ∃ j : ℕ, r+1=2503*j ∧ j%6=2 ∧ 20023≤r)) →
    997∈P → (∃ r∈P, ∃ k : ℕ, r+1=997*k ∧ k%6=2 ∧ (r=1993 ∨ 121633≤r)) → a≤A

-- v2(e) ≥ 25
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := ((n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ)))
    let D : Finset ℕ := {3,7,13,19,31,37,61,73,79,103,127,157,199,313,499}
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p=5) →
    Odd a → (∀ d, d∣a → d%6=1) → a%14≠7 → 512∣e →
    (∀ j ∈ Finset.Icc 9 24, e%(2*2^j)≠2^j) →
    (∀ p∈P, p%3≠2) → D ⊆ P →
    (∀ p ≤ 85, p∈P ↔ p∈D) →
    (∀ c ∈ ({61,73,103,127,199} : Finset ℕ), ∃ r∈P, r∉D ∧ c∣r+1 ∧
      (c=61 → 487 ≤ r) ∧ (c=73 → 1459 ≤ r) ∧ (c=103 → 823 ≤ r) ∧
      (c=127 → 2539 ≤ r) ∧ (c=199 → 397 ≤ r)) →
    (∃ p∈P, ∃ k : ℕ, p+1=313*k ∧ k%6=2 ∧ (p=2503 ∨ 15649≤p) ∧
      (p=2503 → ∃ r∈P, ∃ j : ℕ, r+1=2503*j ∧ j%6=2 ∧ 20023≤r)) →
    997∈P → (∃ r∈P, ∃ k : ℕ, r+1=997*k ∧ k%6=2 ∧ (r=1993 ∨ 121633≤r)) → a≤A

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n
  dsimp only
  intro hn repeated odd adiv a14 h512 no2mod3 core small jlist exterior h313 h997 h997s
  by_cases h21 : n.factorization 5 % (2 * 2 ^ 21) = 2 ^ 21
  · exact (hA n hn repeated odd adiv a14 h21 no2mod3 core small exterior h313 h997 h997s).trans
      (le_max_left _ _)
  by_cases h22 : n.factorization 5 % (2 * 2 ^ 22) = 2 ^ 22
  · exact (hB n hn repeated odd adiv a14 h22 no2mod3 core small exterior h313 h997 h997s).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have e10 := excluded hn repeated no2mod3 witness10 (by decide) (by decide) (by decide)
  have e12 := excluded hn repeated no2mod3 witness12 (by decide) (by decide) (by decide)
  have e14 := excluded hn repeated no2mod3 witness14 (by decide) (by decide) (by decide)
  have e20 := excluded hn repeated no2mod3 witness20 (by decide) (by decide) (by decide)
  have hall : ∀ j ∈ Finset.Icc 9 24, n.factorization 5 % (2 * 2 ^ j) ≠ 2 ^ j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨hlo, hhi⟩ := hj
    interval_cases j
    all_goals first
      | exact jlist _ (by decide)
      | exact e10
      | exact e12
      | exact e14
      | exact e20
      | exact h21
      | exact h22
  exact (hC n hn repeated odd adiv a14 h512 hall no2mod3 core small exterior h313 h997 h997s).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1
