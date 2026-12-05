import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1

/-!
# Cyclotomic Witness Sieve and `mod 4` Split on Odd Prime Exponents at `c = 3 ^ 7 * 139 ^ 2`

Reduces `OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1.H1` (odd prime binary exponents `53 ≤ a`,
`a ∉ {59, 73, 83}` at `c = 3 ^ 7 * 139 ^ 2`) by unconditionally eliminating `18` further odd
prime exponents `89, 97, 107, 113, 131, 137, 149, 157, 173, 181, 193, 227, 263, 271, 283, 293, 311, 337` via modular `ZMod` divisor chains into the forbidden residual set
`{3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661}` and squarefree obstructions, then splitting
surviving odd primes into `a % 4 = 1` (`H1`) and `a % 4 = 3` (`H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1

open scoped BigOperators

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | k + 1, b, e, p =>
    let half := powModFuel k ((b * b) % p) (e / 2) p
    if e % 2 = 1 then (b * half) % p else half

private theorem powModFuel_eq (p : ℕ) : ∀ (k b e : ℕ), e < 2 ^ k →
    powModFuel k b e p % p = (b ^ e) % p
  | 0, b, e, he => by
    have he0 : e = 0 := by simpa using he
    subst he0; simp [powModFuel]
  | k + 1, b, e, he => by
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have ih := powModFuel_eq p k ((b * b) % p) (e / 2) he2
    have hsq : ((b * b) % p) ^ (e / 2) % p = (b ^ (2 * (e / 2))) % p := by
      rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
    dsimp [powModFuel]
    split_ifs with hodd
    · rw [Nat.mod_mod, Nat.mul_mod, ih, hsq, ← Nat.mul_mod]
      congr 2
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ, mul_comm]
    · rw [ih, hsq]
      congr 2; omega

private theorem seed_dvd_of_powModFuel {p e : ℕ} (hlt : e < 2 ^ 16)
    (hchk : (powModFuel 16 2 e p + 1) % p = 0) : p ∣ 2 ^ e + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← powModFuel_eq p 16 2 e hlt]
  simpa [Nat.add_mod] using hchk

private theorem force_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001)
    (hd : r ∣ (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1))) : r ∈ P := by
  rw [hnat] at hd
  rcases hr.dvd_mul.mp hd with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))).elim
    · exact (hrd hc).elim
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hpP q hq).1).mp hrq]

private theorem no_sq_lhs {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001)
    (hd : r * r ∣ (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1))) : False := by
  have hrP : r ∈ P := force_in_P hpP hnat hr hr2 hrd ((dvd_mul_right r r).trans hd)
  rw [hnat, ← Finset.mul_prod_erase P (fun q => q) hrP, mul_left_comm] at hd
  have h1 : r ∣ 2 ^ (a + 1) * 1565001 * ∏ q ∈ P.erase r, q :=
    Nat.dvd_of_mul_dvd_mul_left hr.pos hd
  rcases hr.dvd_mul.mp h1 with hl | hprod
  · rcases hr.dvd_mul.mp hl with hpow | hc
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))
    · exact hrd hc
  · obtain ⟨q, hq, hrq⟩ := (hr.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq hr (hpP q (Finset.mem_of_mem_erase hq)).1).mp hrq
    exact (Finset.ne_of_mem_erase hq) heq.symm

private theorem seed_dvd_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001) (hd : r ∣ 2 ^ a + 1) : r ∈ P :=
  force_in_P hpP hnat hr hr2 hrd ((hd.mul_right _).mul_right _)

private theorem shift_in_P {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001) (hd : r ∣ q + 1) :
    r ∈ P :=
  force_in_P hpP hnat hr hr2 hrd
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).mul_left _)

private theorem no_sq_shift {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q))
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr2 : r ≠ 2) (hrd : ¬ r ∣ 1565001)
    (hd : r * r ∣ q + 1) : False :=
  no_sq_lhs hpP hnat hr hr2 hrd
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hq)).mul_left _)


private theorem odd_prime_sieve_new {a : ℕ} {P : Finset ℕ}
    (hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hinel : ∀ q ∈ P, q ∉ ({3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ))
    (hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q)) :
    a ∉ ({89, 97, 107, 113, 131, 137, 149, 157, 173, 181, 193, 227, 263, 271, 283, 293, 311, 337} : Finset ℕ) := by
  intro hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h0 : 179 ∣ 2 ^ 89 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 179 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 1553 ∣ 2 ^ 97 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 1553 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 37 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 19 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 19 c2 (by decide)
  · have h0 : 643 ∣ 2 ^ 107 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 643 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 23 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 23 c1 (by decide)
  · have h0 : 227 ∣ 2 ^ 113 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 227 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 19 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 19 c1 (by decide)
  · have h0 : 1049 ∣ 2 ^ 131 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 1049 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    exact no_sq_shift hpP hnat c0 (r := 5) (by norm_num) (by decide) (by norm_num) (by norm_num)
  · have h0 : 15619 ∣ 2 ^ 137 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 15619 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 1193 ∣ 2 ^ 149 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 1193 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 199 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact no_sq_shift hpP hnat c1 (r := 5) (by norm_num) (by decide) (by norm_num) (by norm_num)
  · have h0 : 15073 ∣ 2 ^ 157 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 15073 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 7537 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 3769 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c3 : 5 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c3 (by decide)
  · have h0 : 347 ∣ 2 ^ 173 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 347 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 29 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 5 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c2 (by decide)
  · have h0 : 1811 ∣ 2 ^ 181 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 1811 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 151 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 151 c1 (by decide)
  · have h0 : 6563 ∣ 2 ^ 193 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 6563 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 547 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 547 c1 (by decide)
  · have h0 : 297371 ∣ 2 ^ 227 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 297371 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 24781 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 12391 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c3 : 1549 ∈ P := shift_in_P hpP hnat c2 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact no_sq_shift hpP hnat c3 (r := 5) (by norm_num) (by decide) (by norm_num) (by norm_num)
  · have h0 : 1579 ∣ 2 ^ 263 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 1579 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c1 (by decide)
  · have h0 : 1627 ∣ 2 ^ 271 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 1627 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 37 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    have c2 : 19 ∈ P := shift_in_P hpP hnat c1 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 19 c2 (by decide)
  · have h0 : 1699 ∣ 2 ^ 283 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 1699 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    exact no_sq_shift hpP hnat c0 (r := 5) (by norm_num) (by decide) (by norm_num) (by norm_num)
  · have h0 : 587 ∣ 2 ^ 293 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 587 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    exact no_sq_shift hpP hnat c0 (r := 7) (by norm_num) (by decide) (by norm_num) (by norm_num)
  · have h0 : 64067 ∣ 2 ^ 311 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 64067 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 19 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 19 c1 (by decide)
  · have h0 : 21569 ∣ 2 ^ 337 + 1 := seed_dvd_of_powModFuel (by decide) (by decide +kernel)
    have c0 : 21569 ∈ P := seed_dvd_in_P hpP hnat (by norm_num) (by decide) (by norm_num) (h0)
    have c1 : 5 ∈ P := shift_in_P hpP hnat c0 (by norm_num) (by decide) (by norm_num) (by norm_num)
    exact hinel 5 c1 (by decide)

/-- Surviving odd prime binary exponents `a ≡ 1 (mod 4)` (`53 ≤ a`) at `c = 3 ^ 7 * 139 ^ 2`. -/
def H1 : Prop :=
  let c : ℕ := 3 ^ 7 * 139 ^ 2
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    a % 4 = 1 ∧ a.Prime ∧ 53 ≤ a ∧ a ∉ ({59, 73, 83, 89, 97, 107, 113, 131, 137, 149, 157, 173, 181, 193, 227, 263, 271, 283, 293, 311, 337} : Finset ℕ) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- Surviving odd prime binary exponents `a ≡ 3 (mod 4)` (`53 ≤ a`) at `c = 3 ^ 7 * 139 ^ 2`. -/
def H2 : Prop :=
  let c : ℕ := 3 ^ 7 * 139 ^ 2
  {a : ℕ |
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    a % 4 = 3 ∧ a.Prime ∧ 53 ≤ a ∧ a ∉ ({59, 73, 83, 89, 97, 107, 113, 131, 137, 149, 157, 173, 181, 193, 227, 263, 271, 283, 293, 311, 337} : Finset ℕ) ∧
    ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1.H1 := by
  intro h1 h2
  refine (h1.union h2).subset ?_
  rintro a ⟨ha_odd, ha_pr, ha53, hnot3, S, hScard, hSsub, hpS, E⟩
  obtain ⟨hpr, hout, heq⟩ := Core42255027.balance_of_test (by omega : 0 < a) hpS E
  have hp_core : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 := fun q h => by
    have hh := hout q h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    exact ⟨(hpr q h).1, (hpr q h).2, hh⟩
  obtain ⟨_, _, hrest, hnat, _, _⟩ := Core3139Seed.residual (by omega : 0 < a) hp_core heq
  set P := S \ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ)
  have hpP : ∀ q ∈ P, q.Prime ∧ q ≠ 2 := fun q h => ⟨(hrest q h).1, (hrest q h).2.1⟩
  have hinel : ∀ q ∈ P, q ∉ ({3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ) := fun q h => by
    obtain ⟨_, _, h3', h139', hF⟩ := hrest q h
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3' rfl
    · exact hF (by decide)
    · exact hF (by decide)
    · exact hF (by decide)
    · exact hF (by decide)
    · exact h139' rfl
    · exact hF (by decide)
    · exact hF (by decide)
    · exact hF (by decide)
    · exact hF (by decide)
  have hnot_new := odd_prime_sieve_new hpP hinel hnat
  have hnot_all : a ∉ ({59, 73, 83, 89, 97, 107, 113, 131, 137, 149, 157, 173, 181, 193, 227, 263, 271, 283, 293, 311, 337} : Finset ℕ) := by
    intro hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot3 (by decide)
    · exact hnot3 (by decide)
    · exact hnot3 (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
    · exact hnot_new (by decide)
  have hmod2 : a % 2 = 1 := Nat.odd_iff.mp ha_odd
  by_cases hm4 : a % 4 = 1
  · exact Or.inl ⟨hm4, ha_pr, ha53, hnot_all, S, hScard, hSsub, hpS, E⟩
  · have hm4_3 : a % 4 = 3 := by omega
    exact Or.inr ⟨hm4_3, ha_pr, ha53, hnot_all, S, hScard, hSsub, hpS, E⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H1_R1
