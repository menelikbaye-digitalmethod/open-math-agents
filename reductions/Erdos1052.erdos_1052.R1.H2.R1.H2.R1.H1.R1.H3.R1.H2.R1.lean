import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-!
The seven forced simple primes have abundancy 8388608/4196191. Inserting
one further simple prime in the product shows that it exceeds 2222.
This excludes entire odd-multiple families of the exponent via divisors of
2^48+1, 2^112+1 and 2^192+1. A prime congruent to 2 modulo 3 in the
Fermat layer of the exponent must be repeated: otherwise it and 5 both
supply a factor of 3 in the unitary divisor sum.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (S_abund K_pos facts exists_prime_mod3)

/-- The exact 16 layer forces 65537 and excludes factors 3 and 7 of the exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    ¬ 3967 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p = 2 ∨
      p ∈ ({3,5,7,19,31,223,607} : Finset ℕ)) →
    padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    65537 ∈ S → padicValNat 2 n ≤ A

/-- Higher layers require a repeated prime in the individual Fermat number. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    ¬ 3967 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p = 2 ∨
      p ∈ ({3,5,7,19,31,223,607} : Finset ℕ)) →
    ∀ s m : ℕ, 6 ≤ s → Odd m → padicValNat 2 n = 2^s * m →
    (s = 6 → ¬ 3 ∣ m) →
    (∃ r ∈ S, r % 3 = 2 ∧ r ∣ Nat.fermatNumber s ∧ ∃ b, r = b * 2^(s+2) + 1) →
    padicValNat 2 n ≤ A

section

private theorem lift_odd_multiple {p d a : ℕ} (hd : p ∣ 2 ^ d + 1) (ha : a % (2*d) = d) :
    p ∣ 2 ^ a + 1 := by
  let k := a / (2*d)
  have hk : 2*d*k + a % (2*d) = a := Nat.div_add_mod a (2*d)
  have ea : a = d * (2*k + 1) := by rw [ha] at hk; nlinarith
  rw [ea, pow_mul]
  exact hd.trans (by simpa using (show Odd (2*k+1) from ⟨k, rfl⟩).nat_add_dvd_pow_add_pow (2^d) 1)

private theorem mod48 {a : ℕ} (ha : a % 32 = 16) (hd : 3 ∣ a) : a % 96 = 48 := by
  let x : Fin 96 := ⟨a % 96, Nat.mod_lt _ (by decide)⟩
  have x32 : x.val % 32 = 16 := (Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 96)).trans ha
  have xq : x.val % 3 = 0 := (Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 96)).trans
    (Nat.mod_eq_zero_of_dvd hd)
  exact (by decide : ∀ y : Fin 96, y.val % 32 = 16 → y.val % 3 = 0 → y.val = 48) x x32 xq

set_option maxRecDepth 4096 in
private theorem mod112 {a : ℕ} (ha : a % 32 = 16) (hd : 7 ∣ a) : a % 224 = 112 := by
  let x : Fin 224 := ⟨a % 224, Nat.mod_lt _ (by decide)⟩
  have x32 : x.val % 32 = 16 := (Nat.mod_mod_of_dvd _ (by decide : 32 ∣ 224)).trans ha
  have xq : x.val % 7 = 0 := (Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 224)).trans
    (Nat.mod_eq_zero_of_dvd hd)
  exact (by decide : ∀ y : Fin 224, y.val % 32 = 16 → y.val % 7 = 0 → y.val = 112) x x32 xq

end

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n h hsq S hS adm weight h4 h3 h5 h7 h19 hres h16 h64 h31 small
    h607 h223 n433 n991 n1213 n1783 n3967
  rcases setup607 h hS adm weight h5 h19 h16 small with zero |
    ⟨K, K', P, hP, hNS, hK, hKK, _, hNb, _, E, hm, mem, T3, _, _, _⟩
  · simp [zero]
  let a := padicValNat 2 n
  change 16 ≤ a at hm
  change 16 ∣ a at h16
  change a % 64 ≠ 32 at h64
  let C : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
  have core : C ⊆ P := by
    intro y hy
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem 3 (by norm_num) h3 (by decide) (by decide)
    · exact mem 5 (by norm_num) h5 (by decide) (by decide)
    · exact mem 7 (by norm_num) h7 (by decide) (by decide)
    · exact mem 19 (by norm_num) h19 (by decide) (by decide)
    · exact mem 31 (by norm_num) h31 (by decide) (by decide)
    · exact mem 223 (by norm_num) h223 (by decide) (by decide)
    · exact mem 607 (by norm_num) h607 (by decide) (by decide)
  have gap (p : ℕ) (hp : p ∈ P) (hc : p ∉ C) : 2223 ≤ p := by
    have ins : insert p C ⊆ P := Finset.insert_subset hp core
    have ab := S_abund hP (K_pos hNS hK) hKK E ins
    rw [Finset.prod_insert hc, Finset.prod_insert hc] at ab
    change (p + 1) * (∏ q ∈ ({3,5,7,19,31,223,607} : Finset ℕ), (q+1)) <
      2 * (p * ∏ q ∈ ({3,5,7,19,31,223,607} : Finset ℕ), q) at ab
    rw [prod7_succ, prod7_self] at ab
    exact (by omega : ∀ x : ℕ, (x+1)*(4*6*8*20*32*224*608) <
      2*(x*(3*5*7*19*31*223*607)) → 2223 ≤ x) p ab
  have smallN : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p = 2 ∨ p ∈ C := by
    intro p hp hd hl
    by_cases p2 : p = 2
    · exact Or.inl p2
    right
    by_contra hc
    exact (Nat.not_le_of_lt hl) ((by decide : 2100 ≤ 2223).trans (gap p (mem p hp hd hl p2) hc))
  have fromTwo := (facts hP hK E).2.1
  have forbid {p : ℕ} (hp : p.Prime) (pl : p < 2100) (p2 : p ≠ 2) (hc : p ∉ C) :
      ¬ p ∣ 2 ^ a + 1 := by
    intro hd
    have ns : p ∉ S := fun hs => (Nat.not_le_of_lt pl) (hNb p hs)
    exact (Nat.not_le_of_lt pl) ((by decide : 2100 ≤ 2223).trans (gap p (fromTwo p hp p2 ns hd) hc))
  have rep {p : ℕ} (hp : p.Prime) (p2 : p ≠ 2) (p5 : p ≠ 5) (pr : p % 3 = 2)
      (hd : p ∣ 2 ^ a + 1) : p ∈ S := by
    by_contra ns
    exact p5 (T3 p (fromTwo p hp p2 ns hd) (by clear * - pr; omega))
  by_cases low : a % 32 = 16
  · have m3 : ¬ 3 ∣ a := by
      intro dvd
      exact forbid (p := 193) (by decide) (by decide) (by decide) (by decide)
        (lift_odd_multiple (d := 48) (by decide) (mod48 low dvd))
    have m7 : ¬ 7 ∣ a := by
      intro dvd
      exact forbid (p := 449) (by decide) (by decide) (by decide) (by decide)
        (lift_odd_multiple (d := 112) (by decide) (mod112 low dvd))
    have big := rep (p := 65537) (by norm_num) (by decide) (by decide) (by decide)
      (lift_odd_multiple (d := 16) (by decide) low)
    exact (hA n h hsq S hS adm weight h4 h3 h5 h7 h19 hres h16 h64 h31 small h607 h223
      n433 n991 n1213 n1783 n3967 smallN low m3 m7 big).trans (le_max_left _ _)
  · obtain ⟨s,m,hmOdd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 16) hm))
    have hs : 6 ≤ s := by
      clear * - h16 h64 low hmOdd eq
      by_contra! hlt
      obtain ⟨j,hj⟩ := hmOdd
      interval_cases s <;> simp [hj] at eq <;> omega
    have powerEven : Even (2 ^ s : ℕ) := even_two.pow_of_ne_zero (by omega)
    have mod3 : Nat.fermatNumber s % 3 = 2 := by
      clear * - powerEven
      obtain ⟨k,hk⟩ := powerEven
      change (2 ^ (2 ^ s) + 1) % 3 = 2
      rw [show 2^s = 2*k by omega, pow_mul]
      have val : (2^2)^k % 3 = 1 := by rw [Nat.pow_mod]; simp
      omega
    obtain ⟨r,hr,hd,rm⟩ := exists_prime_mod3 _ mod3
    have r2 : r ≠ 2 := by
      rintro rfl
      exact (Nat.odd_fermatNumber s).not_two_dvd_nat hd
    obtain ⟨b,hb⟩ := Nat.fermat_primeFactors_one_lt s r (by omega) hr hd
    have r5 : r ≠ 5 := by
      clear * - hs hr hb
      have p8 : 8 ≤ 2^(s+2) := by
        calc 8 = 2^3 := by decide
             _ ≤ 2^(s+2) := Nat.pow_le_pow_right (by decide) (by omega)
      have rp := hr.two_le
      intro eq5
      by_cases b0 : b = 0
      · simp [b0] at hb; omega
      · have := Nat.le_mul_of_pos_left (2^(s+2)) (Nat.pos_of_ne_zero b0)
        omega
    have hdFull : r ∣ 2^a+1 := by
      rw [eq,pow_mul]
      exact hd.trans (by simpa [Nat.fermatNumber] using hmOdd.nat_add_dvd_pow_add_pow (2^(2^s)) 1)
    have m3 : s = 6 → ¬ 3 ∣ m := by
      rintro rfl dvd
      obtain ⟨k,hk⟩ := hmOdd
      norm_num at eq
      exact forbid (p := 769) (by decide) (by decide) (by decide) (by decide)
        (lift_odd_multiple (d := 192) (by decide) (by clear * - eq hk dvd; omega))
    exact (hB n h hsq S hS adm weight h4 h3 h5 h7 h19 hres h16 h64 h31 small h607 h223
      n433 n991 n1213 n1783 n3967 smallN s m hs hmOdd eq m3
      ⟨r, rep hr r2 r5 rm hdFull, rm, hd, b, hb⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
