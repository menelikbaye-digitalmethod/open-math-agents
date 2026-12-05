import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LucasPrimality

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

/-!
Odd multiples of 292 force the primes 17 and 19602880710043505617 into a unitary perfect n,
and 17 divides the second prime plus one, so 17^2 divides n. The squareful hypothesis
allows only the odd prime 3 to divide n to a power at least 2.
-/

def seed : ℕ := 19602880710043505617

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_2347 : Nat.Prime 2347 := by norm_num

theorem prime_26717 : Nat.Prime 26717 := by norm_num

theorem prime_1416167 : Nat.Prime 1416167 := by norm_num

theorem prime_seed : Nat.Prime seed := by
  unfold seed
  refine lucas_primality 19602880710043505617 (11 : ZMod 19602880710043505617) ?_ (fun q hq hd => ?_)
  · rw [show 19602880710043505617 - 1 = 19602880710043505616 from by norm_num]
    reduce_mod_char
  · have e : 19602880710043505617 - 1 = [2 ^ 4, 3 ^ 3, 7 ^ 1, 73 ^ 1, 2347 ^ 1, 26717 ^ 1, 1416167 ^ 1].prod := by
      norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 2 = 9801440355021752808 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 9801440355021752808 = ((19602880710043505616 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 3 = 6534293570014501872 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 6534293570014501872 = ((4941238039005650678 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 7 = 2800411530006215088 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 2800411530006215088 = ((18155219356987506185 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 73 = 268532612466349392 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 268532612466349392 = ((15787037513506703924 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (prime_2347)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 2347 = 8352313894351728 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 8352313894351728 = ((11069746094553276543 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (prime_26717)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 26717 = 733723124229648 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 733723124229648 = ((15371605479806332038 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (prime_1416167)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 1416167 = 13842209788848 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 13842209788848 = ((3416496384498556845 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem odd_mul_pow_add_one {b d e : ℕ} (he : e % (2 * d) = d) : b ^ d + 1 ∣ b ^ e + 1 := by
  have hd : e = d * (2 * (e / (2 * d)) + 1) := by
    have hdiv := Nat.div_add_mod e (2 * d)
    rw [he] at hdiv
    linarith
  rw [hd, pow_mul]
  have h := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 ⟨e / (2 * d), rfl⟩
  rwa [one_pow] at h

theorem dvd_n_of_dvd_two_pow_add_one {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (hq2 : q ≠ 2) (hd : q ∣ 2 ^ padicValNat 2 n + 1) : q ∣ n := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have E := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ h2pf, Nat.factorization_def n Nat.prime_two, add_comm 1] at E
  have hd2n : q ∣ 2 * n := E ▸ hd.mul_right _
  rcases hq.dvd_mul.mp hd2n with hq_2 | hqn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2) hq2
  · exact hqn

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hUP hsquare _ _ _ _ h292 _
  have hdiv : 2 ^ 292 + 1 ∣ 2 ^ padicValNat 2 n + 1 := odd_mul_pow_add_one (b := 2) (d := 292) h292
  have h17d : 17 ∣ 2 ^ 292 + 1 := by
    apply (ZMod.natCast_eq_zero_iff (2 ^ 292 + 1) 17).mp
    push_cast
    reduce_mod_char
  have hPd : seed ∣ 2 ^ 292 + 1 := by
    unfold seed
    apply (ZMod.natCast_eq_zero_iff (2 ^ 292 + 1) 19602880710043505617).mp
    push_cast
    reduce_mod_char
  have h17a : 17 ∣ 2 ^ padicValNat 2 n + 1 := dvd_trans h17d hdiv
  have hPa : seed ∣ 2 ^ padicValNat 2 n + 1 := dvd_trans hPd hdiv
  have h17n : 17 ∣ n := dvd_n_of_dvd_two_pow_add_one hUP (by decide) (by decide) h17a
  have hPn : seed ∣ n := dvd_n_of_dvd_two_pow_add_one hUP prime_seed (by decide) hPa
  have hne3 : seed ≠ 3 := by
    unfold seed
    decide
  have hsqnot : ¬ seed ^ 2 ∣ n := by
    intro hd
    exact hne3 ((hsquare seed).mp ⟨prime_seed, by decide, hd⟩)
  have hexp : n.factorization seed = 1 := by
    have hmem : seed ∈ n.factorization.support := by
      have hpf : seed ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨prime_seed, hPn, hUP.2.ne'⟩
      rwa [Nat.support_factorization]
    have hpos : 1 ≤ n.factorization seed := by
      have := Finsupp.mem_support_iff.mp hmem
      omega
    have hle : n.factorization seed ≤ 1 := by
      by_contra hgt
      have hge : 2 ≤ n.factorization seed := by omega
      exact hsqnot ((pow_dvd_pow seed hge).trans (Nat.ordProj_dvd n seed))
    omega
  have hn : n ≠ 0 := hUP.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hUP, hn⟩
  have hPpf : seed ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_seed, hPn, hn⟩
  have hPne2 : seed ≠ 2 := by
    unfold seed
    decide
  have hPerase : seed ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hPne2, hPpf⟩
  have E := prod_eq_two_mul hUP
  rw [← Finset.mul_prod_erase _ _ h2pf] at E
  rw [Nat.factorization_def n Nat.prime_two] at E
  rw [← Finset.mul_prod_erase _ _ hPerase] at E
  have hleft : 17 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact h17a
  have hright : 17 ∣ 1 + seed ^ n.factorization seed := by
    rw [hexp, pow_one, add_comm]
    unfold seed
    decide
  have hpair : 17 * 17 ∣ (1 + 2 ^ padicValNat 2 n) * (1 + seed ^ n.factorization seed) :=
    mul_dvd_mul hleft hright
  have hsq2n : 17 * 17 ∣ 2 * n := by
    rw [← E, ← mul_assoc]
    exact dvd_mul_of_dvd_left hpair _
  have hcop : Nat.Coprime (17 ^ 2) 2 := by decide
  have hsqn : 17 ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left (by simpa [pow_two] using hsq2n)
  have h17eq : 17 = 3 := (hsquare 17).mp ⟨by decide, by decide, hsqn⟩
  norm_num at h17eq
