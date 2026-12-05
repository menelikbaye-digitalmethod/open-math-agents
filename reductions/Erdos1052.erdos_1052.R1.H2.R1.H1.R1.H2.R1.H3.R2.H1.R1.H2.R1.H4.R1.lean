import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H2.R1.H4.R1
of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H2.R1.H4
Credit: @tsik2011-dev

Splits the remaining 2-adic valuation cases of `e = n.factorization 5` in `H4`
(`e % 32768 = 16384 ∨ 1048576 ∣ e`) while unconditionally eliminating `v₂(e) = 24`
(`e % 33554432 = 16777216`) via the Proth prime `2483027969 = 74 * 2^25 + 1`
(`2483027969 ∣ 5 ^ (2 ^ 24) + 1`, `2483027969 % 3 = 2`), contradicting
`clean : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1`.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1_H4_R1

set_option maxRecDepth 20000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 20000 in
private theorem prime_2483027969 : Nat.Prime 2483027969 := by
  refine prime_of_cert 2483027969 3 (List.replicate 26 2 ++ [37]) (by decide) ?_
  intro q hq
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨_, rfl⟩ | rfl <;> norm_num

private def sq5Mod (p : ℕ) : ℕ → ℕ
  | 0 => 5 % p
  | k + 1 => (sq5Mod p k * sq5Mod p k) % p

private theorem sq5Mod_eq (p v : ℕ) : sq5Mod p v = 5 ^ (2 ^ v) % p := by
  induction v with
  | zero => simp [sq5Mod]
  | succ k ih =>
    simp [sq5Mod, ih, pow_succ, pow_mul, Nat.mul_mod]

private theorem dvd_one_add_five_pow_two_pow {p v : ℕ} (h : (1 + sq5Mod p v) % p = 0) :
    p ∣ 1 + 5 ^ (2 ^ v) := by
  rw [sq5Mod_eq, Nat.add_mod_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

private theorem five_pow_two_pow_dvd {e v : ℕ} (hev : e % 2 ^ (v + 1) = 2 ^ v) :
    1 + 5 ^ (2 ^ v) ∣ 1 + 5 ^ e := by
  let q := e / 2 ^ (v + 1)
  have he_eq : e = 2 ^ v * (2 * q + 1) := by
    have hdiv : e = 2 ^ (v + 1) * q + e % 2 ^ (v + 1) := (Nat.div_add_mod e (2 ^ (v + 1))).symm
    have h2 : 2 ^ (v + 1) = 2 ^ v * 2 := pow_succ 2 v
    rw [hev, h2] at hdiv
    linarith
  have hodd : Odd (2 * q + 1) := ⟨q, rfl⟩
  have hpow : (5 ^ (2 ^ v)) ^ (2 * q + 1) + 1 ^ (2 * q + 1) = 5 ^ e + 1 := by
    rw [one_pow, ← pow_mul, ← he_eq]
  rw [add_comm (1 : ℕ) (5 ^ (2 ^ v)), add_comm (1 : ℕ) (5 ^ e), ← hpow]
  exact hodd.nat_add_dvd_pow_add_pow (5 ^ (2 ^ v)) 1

private theorem obs_e_mod3 {e v p : ℕ} {P : Finset ℕ}
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hdiv : (1 + sq5Mod p v) % p = 0) (h3p : 3 ∣ p + 1) : e % 2 ^ (v + 1) ≠ 2 ^ v := by
  intro hev
  have hpe : p ∣ 1 + 5 ^ e := (dvd_one_add_five_pow_two_pow hdiv).trans (five_pow_two_pow_dvd hev)
  have hpP : p ∈ P := s7 p hp hp2 (fun h => hp5 (Finset.mem_singleton.mp h)) hpe
  exact cleanP p hpP h3p

private theorem not_e_v24 {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hrepeat : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (clean : ∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) :
    n.factorization 5 % 33554432 ≠ 16777216 := by
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({5} : Finset ℕ))
  have memP (q : ℕ) : q ∈ P ↔ q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 := by
    simp [P, and_assoc, and_left_comm, and_comm]
  obtain ⟨hp, _, balance⟩ := setup hn hrepeat
  obtain ⟨_, _, _, _, _, _, s7, _⟩ := facts hp (hK5 (n.factorization 5)) balance
  have cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1 := fun q hq =>
    clean q ((memP q).mp hq).1 ((memP q).mp hq).2.1 ((memP q).mp hq).2.2
  have hne := obs_e_mod3 (v := 24) (p := 2483027969) s7 cleanP
    prime_2483027969 (by decide) (by decide) (by decide) (by decide)
  simpa using hne

private theorem step_mod_double {e m : ℕ} (hpos : 0 < m) (hm : m ∣ e) (hne : e % (2 * m) ≠ m) :
    (2 * m) ∣ e := by
  obtain ⟨k, rfl⟩ := hm
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨j, by ring⟩
  · exfalso
    apply hne
    rw [show m * (2 * j + 1) = (2 * m) * j + m by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem e_valuation_cases_high {e : ℕ}
    (hd20 : 1048576 ∣ e) (hv24 : e % 33554432 ≠ 16777216) :
    e % 2097152 = 1048576 ∨ e % 16777216 = 8388608 ∨
      (e % 4194304 = 2097152 ∨ e % 8388608 = 4194304 ∨ 33554432 ∣ e) := by
  by_cases he20 : e % 2097152 = 1048576
  · exact Or.inl he20
  have hd21 : 2097152 ∣ e := step_mod_double (by decide) hd20 he20
  by_cases he21 : e % 4194304 = 2097152
  · exact Or.inr (Or.inr (Or.inl he21))
  have hd22 : 4194304 ∣ e := step_mod_double (by decide) hd21 he21
  by_cases he22 : e % 8388608 = 4194304
  · exact Or.inr (Or.inr (Or.inr (Or.inl he22)))
  have hd23 : 8388608 ∣ e := step_mod_double (by decide) hd22 he22
  by_cases he23 : e % 16777216 = 8388608
  · exact Or.inr (Or.inl he23)
  have hd24 : 16777216 ∣ e := step_mod_double (by decide) hd23 he23
  exact Or.inr (Or.inr (Or.inr (Or.inr (step_mod_double (by decide) hd24 hv24))))

/-- Valuation `v₂(e) = 14` (`e % 32768 = 16384`). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    79 ≤ padicValNat 2 n →
    Odd (padicValNat 2 n) →
    padicValNat 2 n % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 6 = 1 ∧ 79 ≤ d) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    n.factorization 5 % 32768 = 16384 →
    padicValNat 2 n ≤ A

/-- Valuation `v₂(e) = 20` (`e % 2097152 = 1048576`). -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    79 ≤ padicValNat 2 n →
    Odd (padicValNat 2 n) →
    padicValNat 2 n % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 6 = 1 ∧ 79 ≤ d) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    n.factorization 5 % 2097152 = 1048576 →
    padicValNat 2 n ≤ A

/-- Valuation `v₂(e) = 23` (`e % 16777216 = 8388608`). -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    79 ≤ padicValNat 2 n →
    Odd (padicValNat 2 n) →
    padicValNat 2 n % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 6 = 1 ∧ 79 ≤ d) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    n.factorization 5 % 16777216 = 8388608 →
    padicValNat 2 n ≤ A

/-- Remaining dyadic cases `v₂(e) ∈ {21, 22}` or `2 ^ 25 ∣ e`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    79 ≤ padicValNat 2 n →
    Odd (padicValNat 2 n) →
    padicValNat 2 n % 6 = 1 →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 6 = 1 ∧ 79 ≤ d) →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → ¬ 3 ∣ q + 1) →
    ({3, 7, 13, 19, 31} : Finset ℕ) ⊆ n.primeFactors →
    (n.factorization 5 % 4194304 = 2097152 ∨ n.factorization 5 % 8388608 = 4194304 ∨
      33554432 ∣ n.factorization 5) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1.H4 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨A1 + A2 + A3 + A4, ?_⟩
  intro n hn hrepeat he hfilter ha79 haOdd ha6 hd_props clean core hcases
  rcases hcases with he14 | hd20
  · have := hA1 n hn hrepeat he hfilter ha79 haOdd ha6 hd_props clean core he14
    omega
  · rcases e_valuation_cases_high hd20 (not_e_v24 hn hrepeat clean) with he20 | he23 | hrem
    · have := hA2 n hn hrepeat he hfilter ha79 haOdd ha6 hd_props clean core he20
      omega
    · have := hA3 n hn hrepeat he hfilter ha79 haOdd ha6 hd_props clean core he23
      omega
    · have := hA4 n hn hrepeat he hfilter ha79 haOdd ha6 hd_props clean core hrem
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1_H4_R1
