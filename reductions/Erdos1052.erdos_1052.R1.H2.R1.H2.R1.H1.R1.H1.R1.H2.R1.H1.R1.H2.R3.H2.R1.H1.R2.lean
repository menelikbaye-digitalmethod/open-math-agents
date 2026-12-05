import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1

/-!
Split `padicValNat 2 n` modulo 64: either `64 ∣ a` (upgrading `48 ≤ a` to `64 ≤ a`),
or `a % 32 = 16`, which forces `65537 ∣ 2^a + 1`, `65537 ∈ S`, and `Even (n.factorization 65537)`
via uniqueness of `q` in the window `(19423, 126943)`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2

private lemma prime_65537 : Nat.Prime 65537 := by norm_num

private lemma dvd_two_pow_add_one_of_mod_32_eq_16 {a : ℕ} (ha : a % 32 = 16) :
    65537 ∣ 2 ^ a + 1 := by
  have heq : a = 16 * (2 * (a / 32) + 1) := by omega
  rw [heq, pow_mul]
  have hodd : Odd (2 * (a / 32) + 1) := ⟨a / 32, rfl⟩
  have hd := hodd.nat_add_dvd_pow_add_pow (2 ^ 16) 1
  simpa using hd

private lemma dvd_n_of_dvd_two_pow_add_one {n p : ℕ}
    (hUP : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdiv : p ∣ 2 ^ padicValNat 2 n + 1) (ha : 1 ≤ padicValNat 2 n) : p ∣ n := by
  have h2dvd : 2 ∣ n := by
    by_contra h
    have h0 : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd h
    omega
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hUP.2.ne'⟩
  have htotal : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hUP
  have hd1 : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← htotal]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hmem
  have hfac : n.factorization 2 = padicValNat 2 n := by
    rw [Nat.factorization_def n Nat.prime_two]
  rw [hfac, Nat.add_comm] at hd1
  have hp2n : p ∣ 2 * n := dvd_trans hdiv hd1
  rcases hp.dvd_mul.mp hp2n with hp2' | hpn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2') hp2
  · exact hpn

private lemma mod_64_dichotomy {a : ℕ} (h16 : 16 ∣ a) (hne : a % 64 ≠ 32) :
    64 ∣ a ∨ a % 32 = 16 := by
  omega

private lemma q_mod_12 {q z : ℕ} (hzp : z.Prime) (hz2 : z ≠ 2)
    (hlink : q + 1 = 2 * z) (hz3 : z % 3 = 1) : q % 12 = 1 := by
  have hzodd : z % 2 = 1 := by
    rcases hzp.eq_two_or_odd with rfl | h
    · exact absurd rfl hz2
    · exact h
  omega

private lemma ge_64_of_dvd_64 {a : ℕ} (h48 : 48 ≤ a) (h64 : 64 ∣ a) : 64 ≤ a := by omega

private lemma one_le_of_ge_48 {a : ℕ} (h48 : 48 ≤ a) : 1 ≤ a := by omega

private lemma ne_65537_of_link {q z : ℕ} (hlink : q + 1 = 2 * z) (hz3 : z % 3 = 1)
    (hq : 65537 = q) : False := by omega

def H1 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ w ∈ S, 128 ≤ w ∧ S.card + 3 ≤ w) →
    ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ w ∈ N, w.Prime ∧ 128 ≤ w ∧ N.card + 3 ≤ w) →
      ∏ w ∈ N, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ w ∈ N, w ∣ 2 ^ padicValNat 2 n + 1 ∧ w % 3 = 2) ∧
      ∀ w ∈ N, w % 3 = 2 → Even (n.factorization w)) →
    64 ∣ padicValNat 2 n → 64 ≤ padicValNat 2 n →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000 → (∀ w ∈ S, 25000 ≤ w) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let window := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → q + 1 = 2 * (z : ℕ) → (z : ℕ) % 3 = 1 → q % 12 = 1 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ w ∈ S, 128 ≤ w ∧ S.card + 3 ≤ w) →
    ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ w ∈ N, w.Prime ∧ 128 ≤ w ∧ N.card + 3 ≤ w) →
      ∏ w ∈ N, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ w ∈ N, w ∣ 2 ^ padicValNat 2 n + 1 ∧ w % 3 = 2) ∧
      ∀ w ∈ N, w % 3 = 2 → Even (n.factorization w)) →
    padicValNat 2 n % 32 = 16 → 48 ≤ padicValNat 2 n →
    65537 ∣ 2 ^ padicValNat 2 n + 1 → 65537 ∈ S → Even (n.factorization 65537) →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ∏ w ∈ S, (1 + 5 / (w : ℚ)) ≤ 5001 / 5000 → (∀ w ∈ S, 25000 ≤ w) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let window := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → q + 1 = 2 * (z : ℕ) → (z : ℕ) % 3 = 1 → q % 12 = 1 → padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 z
  obtain ⟨A1, hA1⟩ := h1 z
  obtain ⟨A2, hA2⟩ := h2 z
  refine ⟨max A1 A2, ?_⟩
  intro n hUP hnsqf S hS hS128 hSprod h4a h3 h5 h7 h19 hN h16a hne32
    h31 h223 h607 h3967 h48 hSprod5 hS25000 h8191 h7933 h16381 h19423 hsmall
    extra window q hwin hq50 huniq hzS hlink hz3
  have hzp : (z : ℕ).Prime := ((hS z).mp hzS).1
  have hz2 : (z : ℕ) ≠ 2 := ((hS z).mp hzS).2.1
  have hq12 : q % 12 = 1 := q_mod_12 hzp hz2 hlink hz3
  have hwin' : 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧ q < 126943 :=
    ⟨hwin.1.1, hwin.1.2.1, hwin.1.2.2.1, hwin.1.2.2.2, hwin.2⟩
  have huniq' : ∀ r, (19423 < r ∧ r.Prime ∧ r ∣ n ∧ ¬ r ^ 2 ∣ n ∧ r < 126943) → r = q := by
    intro r hr
    exact huniq r ⟨⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1⟩, hr.2.2.2.2⟩
  rcases mod_64_dichotomy h16a hne32 with h64 | h32
  · have h64le : 64 ≤ padicValNat 2 n := ge_64_of_dvd_64 h48 h64
    exact le_trans
      (hA1 n hUP hnsqf S hS hS128 hSprod h3 h5 h7 h19 hN h64 h64le h31 h223 h607 h3967
        hSprod5 hS25000 h8191 h7933 h16381 h19423 hsmall q hwin' hq50 huniq' hzS hlink hz3 hq12)
      (le_max_left A1 A2)
  · have h65537_pow : 65537 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_two_pow_add_one_of_mod_32_eq_16 h32
    have h65537_n : 65537 ∣ n :=
      dvd_n_of_dvd_two_pow_add_one hUP prime_65537 (by norm_num) h65537_pow (one_le_of_ge_48 h48)
    have h65537_sq : 65537 ^ 2 ∣ n := by
      by_contra hnsq
      have hqeq : 65537 = q := huniq' 65537 ⟨by norm_num, prime_65537, h65537_n, hnsq, by norm_num⟩
      exact ne_65537_of_link hlink hz3 hqeq
    have h65537_S : 65537 ∈ S := (hS 65537).mpr ⟨prime_65537, by norm_num, h65537_sq⟩
    have h65537_even : Even (n.factorization 65537) := by
      have hNS := hN S (Finset.Subset.refl S)
        (fun w hw => ⟨((hS w).mp hw).1, (hS128 w hw).1, (hS128 w hw).2⟩) hSprod
      exact hNS.2 65537 h65537_S (by norm_num)
    exact le_trans
      (hA2 n hUP hnsqf S hS hS128 hSprod h3 h5 h7 h19 hN h32 h48 h65537_pow h65537_S
        h65537_even h31 h223 h607 h3967 hSprod5 hS25000 h8191 h7933 h16381 h19423 hsmall
        q hwin' hq50 huniq' hzS hlink hz3 hq12)
      (le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R2
