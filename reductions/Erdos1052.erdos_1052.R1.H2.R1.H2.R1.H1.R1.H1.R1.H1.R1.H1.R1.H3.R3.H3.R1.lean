import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R3.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R3.H3
-- Credit: @muhuuh

/-!
Here `4365089 ∈ S` is a repeated prime of `n`, and the only primes below 2100 dividing `n` are
2, 3, 5, 7, 19, 31, 223, 607. Write `e = n.factorization 4365089`. If `e % (2 * d) = d`, then
`4365089 ^ d + 1` divides `4365089 ^ e + 1`, which divides `2 * n` (`H1`), so every odd prime factor of
`4365089 ^ d + 1` divides `n`. Small prime factors outside the list exclude the classes
d = 1, 8, 16, 32, 128 (by 17, 97, 193, 769, 257). `H2` is the step with these extra facts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R3_H3_R1

/-- The unitary factor layer: if `e % (2 * d) = d` then `z ^ d + 1 ∣ 2 * n`. -/
def H1 : Prop :=
  ∀ n z d : ℕ, Erdos1052.IsUnitaryPerfect n → z.Prime → z ∣ n →
    n.factorization z % (2 * d) = d → z ^ d + 1 ∣ 2 * n

/-- The step with the excluded residue classes of the exponent of `4365089`. -/
def H2 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∀ p : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    (n.factorization 4365089 % 2 = 0 ∧ n.factorization 4365089 % 16 ≠ 8 ∧
      n.factorization 4365089 % 32 ≠ 16 ∧ n.factorization 4365089 % 64 ≠ 32 ∧
      n.factorization 4365089 % 256 ≠ 128) →
    let a := padicValNat 2 n
    let E := fun q : ℕ => q.Prime ∧ q∣2^a+1 ∧ q%3=2 ∧ q≠65537
    let K := ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)
    (E p ∧ (∀ q, E q → q=p) ∧ p∈S ∧ padicValNat 65537 a=1 ∧ 65537<p ∧ orderOf (2:ZMod p)=32*65537 ∧ p∣2^(16*65537)+1 ∧ ∃ r ∈ S, r∉K ∧ r≠p) → a ≤ A

/-- An odd prime factor of `w ^ d + 1` divides `n` when `e % (2 * d) = d`. -/
theorem key (L : H1) {n w d c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hwp : w.Prime)
    (hwn : w ∣ n) (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ w ^ d + 1)
    (hl : n.factorization w % (2 * d) = d) : c ∣ n := by
  have h2n : c ∣ 2 * n := hcd.trans (L n w d hn hwp hwn hl)
  have hcop : Nat.Coprime c 2 := (Nat.coprime_primes hc Nat.prime_two).mpr hc2
  exact hcop.dvd_of_dvd_mul_left h2n

/-- A small prime factor of `w ^ d + 1` outside the list excludes `e % (2 * d) = d`. -/
theorem excl (L : H1) {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hwp : w.Prime) (hwn : w ∣ n) {d c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ w ^ d + 1)
    (hlt : c < 2100) (hne : c ≠ 3 ∧ c ≠ 5 ∧ c ≠ 7 ∧ c ≠ 19 ∧ c ≠ 31 ∧ c ≠ 223 ∧ c ≠ 607) :
    n.factorization w % (2 * d) ≠ d := by
  intro hl
  obtain ⟨b, e, f, g, i, j, k⟩ := hne
  rcases hsmall c hc (key L hn hwp hwn hc hc2 hcd hl) hlt with h | h | h | h | h | h | h | h <;>
    contradiction

theorem facts (L : H1) {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (hwS : 4365089 ∈ S) :
    (n.factorization 4365089 % 2 = 0 ∧ n.factorization 4365089 % 16 ≠ 8 ∧
      n.factorization 4365089 % 32 ≠ 16 ∧ n.factorization 4365089 % 64 ≠ 32 ∧
      n.factorization 4365089 % 256 ≠ 128) := by
  obtain ⟨hwp, -, hw2⟩ := (hS 4365089).1 hwS
  have hwn : 4365089 ∣ n := (dvd_pow_self 4365089 two_ne_zero).trans hw2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := excl L hn hsmall hwp hwn (d := 1) (c := 17) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    omega
  · have := excl L hn hsmall hwp hwn (d := 8) (c := 97) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    omega
  · have := excl L hn hsmall hwp hwn (d := 16) (c := 193) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    omega
  · have := excl L hn hsmall hwp hwn (d := 32) (c := 769) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    omega
  · have := excl L hn hsmall hwp hwn (d := 128) (c := 257) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R3.H3 := by
  intro L H
  intro j p
  obtain ⟨A, hA⟩ := H j p
  refine ⟨A, ?_⟩
  intro n hn hns S hS hsize hprod h4a h3 h5 h7 h19 hN h16a h64 h31 hsmall h223 h607 h48 hlower hcard2 h32 h65sq hj1 hcard hj2S hj2ne he65 hw
  exact hA n hn hns S hS hsize hprod h4a h3 h5 h7 h19 hN h16a h64 h31 hsmall h223 h607 h48 hlower hcard2 h32 h65sq hj1 hcard hj2S hj2ne he65 hw (facts L hn hS hsmall hw)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R3_H3_R1
