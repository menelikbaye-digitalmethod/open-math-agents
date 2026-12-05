import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1
-- Credit: @archittyagi06

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R2


/-!
In the layer v₂(v₅(n)) = 1, an odd prime divisor l of v₅(n) makes
1 + 5^(2*l) divide the five-component's unitary divisor sum.
If a prime divisor of this seed is 2 modulo 3, the existing residue
condition excludes the entire class l ∣ v₅(n).

We certify 48 seed obstructions above the range treated in PR 46065 and split the remaining problem into odd,
2 modulo 4, and 0 modulo 4 exponents at 2. The first two cases force
3 and 5, respectively, into the factorization of the two-component
unitary sum. All three boundedness branches remain open.
-/

set_option maxHeartbeats 2000000 in
private theorem seed {l : ℕ}
    (hl : l ∈ ({2713, 2741, 2791, 2797, 2803, 2819, 2953, 3019, 3037, 3041, 3049, 3109,
      3121, 3163, 3229, 3257, 3259, 3469, 3499, 3517, 3581, 3733, 3739, 3769,
      3793, 3823, 3851, 3853, 3929, 3943, 3989, 4001, 4013, 4027, 4153, 4273,
      4327, 4339, 4349, 4391, 4519, 4603, 4679, 4691, 4729, 4759, 4789, 4993} : Finset ℕ)) :
    l % 2 = 1 ∧ ∃ m : ℕ, m % 2 = 1 ∧ m % 3 = 2 ∧ m ∣ 1 + 5 ^ (2*l) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, 10853, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 21929, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 145133, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 78317, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 11213, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 191693, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 11813, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 84533, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 85037, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 24329, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 12197, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 12437, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 162293, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 12653, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 12917, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 221477, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 13037, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 13877, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 13997, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 225089, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 28649, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 59729, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 14957, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 15077, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 15173, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 61169, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 30809, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 15413, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 172877, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 15773, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 127649, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 32009, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 176573, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 112757, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 66449, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 17093, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 173081, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 173561, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 139169, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 35129, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 18077, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 18413, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 149729, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 37529, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 18917, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 19037, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 19157, by decide, by decide, by decide +kernel⟩
  · exact ⟨by decide, 19973, by decide, by decide, by decide +kernel⟩

private theorem excluded {e : ℕ} (he : e % 4 = 2)
    (support : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 5 ^ e → q % 3 = 1)
    {l : ℕ} (hl : l ∈ ({2713, 2741, 2791, 2797, 2803, 2819, 2953, 3019, 3037, 3041, 3049, 3109,
      3121, 3163, 3229, 3257, 3259, 3469, 3499, 3517, 3581, 3733, 3739, 3769,
      3793, 3823, 3851, 3853, 3929, 3943, 3989, 4001, 4013, 4027, 4153, 4273,
      4327, 4339, 4349, 4391, 4519, 4603, 4679, 4691, 4729, 4759, 4789, 4993} : Finset ℕ)) :
    ¬ l ∣ e := by
  obtain ⟨hlodd, m, hmod2, hmod3, hseed⟩ := seed hl
  obtain ⟨q, hq, hqm, hq3⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 m hmod3
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hqm
    omega
  rintro ⟨k, hk⟩
  have hmod : (l % 4 * (k % 4)) % 4 = 2 := by
    rw [← Nat.mul_mod, ← hk, he]
  have hl4 : l % 4 = 1 ∨ l % 4 = 3 := by omega
  have hk4 : k % 4 = 2 := by
    rcases hl4 with h | h <;> rw [h] at hmod <;> omega
  have hodd : Odd (2 * (k / 4) + 1) := ⟨k / 4, by ring⟩
  have helift : e = (2*l) * (2*(k/4) + 1) := by
    calc
      e = l*k := hk
      _ = l * (4*(k/4) + 2) := congrArg (l * ·) (by omega)
      _ = _ := by ring
  have hdiv : (1 + 5 ^ (2*l) : ℕ) ∣ 1 + 5 ^ e := by
    rw [helift, pow_mul 5 (2*l) (2*(k/4)+1)]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow 1 (5 ^ (2*l))
  have h := support q hq hq2 (hqm.trans (hseed.trans hdiv))
  omega


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 → 13 ∣ n → 7 ∣ n → padicValNat 2 n % 12 ≠ 6 →
    Odd (padicValNat 2 n) →
    (∀ l ∈ ({2713, 2741, 2791, 2797, 2803, 2819, 2953, 3019, 3037, 3041, 3049, 3109,
      3121, 3163, 3229, 3257, 3259, 3469, 3499, 3517, 3581, 3733, 3739, 3769,
      3793, 3823, 3851, 3853, 3929, 3943, 3989, 4001, 4013, 4027, 4153, 4273,
      4327, 4339, 4349, 4391, 4519, 4603, 4679, 4691, 4729, 4759, 4789, 4993} : Finset ℕ), ¬ l ∣ n.factorization 5) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 → 13 ∣ n → 7 ∣ n → padicValNat 2 n % 12 ≠ 6 →
    padicValNat 2 n % 4 = 2 →
    (∀ l ∈ ({2713, 2741, 2791, 2797, 2803, 2819, 2953, 3019, 3037, 3041, 3049, 3109,
      3121, 3163, 3229, 3257, 3259, 3469, 3499, 3517, 3581, 3733, 3739, 3769,
      3793, 3823, 3851, 3853, 3929, 3943, 3989, 4001, 4013, 4027, 4153, 4273,
      4327, 4339, 4349, 4391, 4519, 4603, 4679, 4691, 4729, 4759, 4789, 4993} : Finset ℕ), ¬ l ∣ n.factorization 5) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 → 13 ∣ n → 7 ∣ n → padicValNat 2 n % 12 ≠ 6 →
    4 ∣ padicValNat 2 n →
    (∀ l ∈ ({2713, 2741, 2791, 2797, 2803, 2819, 2953, 3019, 3037, 3041, 3049, 3109,
      3121, 3163, 3229, 3257, 3259, 3469, 3499, 3517, 3581, 3733, 3739, 3769,
      3793, 3823, 3851, 3853, 3929, 3943, 3989, 4001, 4013, 4027, 4153, 4273,
      4327, 4339, 4349, 4391, 4519, 4603, 4679, 4691, 4729, 4759, 4789, 4993} : Finset ℕ), ¬ l ∣ n.factorization 5) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hkernel hlarge he hsmall ha h7 hr hs he4 h13 h7n h12
  rcases Nat.even_or_odd (padicValNat 2 n) with haeven | haodd
  · have ha2 := Nat.even_iff.mp haeven
    by_cases ha4 : 4 ∣ padicValNat 2 n
    · exact (hC n hn hkernel hlarge he hsmall ha h7 hr hs he4 h13 h7n h12 ha4
        (fun l hl => excluded he4 hs hl)).trans
        ((le_max_right B C).trans (le_max_right A (max B C)))
    · have hamod : padicValNat 2 n % 4 = 2 := by
        rw [Nat.dvd_iff_mod_eq_zero] at ha4
        omega
      exact (hB n hn hkernel hlarge he hsmall ha h7 hr hs he4 h13 h7n h12 hamod
        (fun l hl => excluded he4 hs hl)).trans
        ((le_max_left B C).trans (le_max_right A (max B C)))
  · exact (hA n hn hkernel hlarge he hsmall ha h7 hr hs he4 h13 h7n h12 haodd
      (fun l hl => excluded he4 hs hl)).trans (le_max_left A (max B C))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R2
