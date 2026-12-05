import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
The congruence forces a prime factor of 2^472+1. The factorization is recorded at
https://factordb.com/index.php?query=2%5E472%2B1 . We certify the factor with Lucas’s
criterion and use the unitary balance equation to propagate its successors.
The same 673, 337, 13 chain appears in @etgbrown’s merged PRs #54056 and #56844
for other branches. The lemma here applies to every unitary perfect n.
-/

private theorem seedPrime : Nat.Prime 25342605037666235678081 := by
  apply lucas_primality 25342605037666235678081 (3 : ZMod 25342605037666235678081)
  · change (3 : ZMod 25342605037666235678081) ^ 25342605037666235678080 = 1
    reduce_mod_char
  intro q hq hd
  have fac : 25342605037666235678081-1 = 2^7*5*59*41771*69439*231388057 := by decide
  rw [fac] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with (((((h | h) | h) | h) | h) | h)
  · have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h)
    subst q
    change (3 : ZMod 25342605037666235678081) ^ 12671302518833117839040 ≠ 1
    reduce_mod_char
    decide
  · have hqeq : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
    subst q
    change (3 : ZMod 25342605037666235678081) ^ 5068521007533247135616 ≠ 1
    reduce_mod_char
    decide
  · have hqeq : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
    subst q
    change (3 : ZMod 25342605037666235678081) ^ 429535678604512469120 ≠ 1
    reduce_mod_char
    decide
  · have hqeq : q = 41771 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
    subst q
    change (3 : ZMod 25342605037666235678081) ^ 606703335751268480 ≠ 1
    reduce_mod_char
    decide
  · have hqeq : q = 69439 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
    subst q
    change (3 : ZMod 25342605037666235678081) ^ 364962125573038720 ≠ 1
    reduce_mod_char
    decide
  · have hqeq : q = 231388057 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
    subst q
    change (3 : ZMod 25342605037666235678081) ^ 109524257069440 ≠ 1
    reduce_mod_char
    decide
theorem OMA.repeated_prime_of_exponent_472 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : padicValNat 2 n % 944 = 472) :
    25342605037666235678081^2 ∣ n ∨ 673^2 ∣ n ∨ 337^2 ∣ n ∨ 13^2 ∣ n := by
  by_contra! miss
  let a := n.factorization 2
  have ham : a % 944 = 472 := by simpa only [a, Nat.factorization_def _ Nat.prime_two] using hm
  have hn0 := hn.2.ne'
  have h2n : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr
      (show 1 ≤ a by omega), hn0⟩
  have hpow : a = 472*(2*(a/944)+1) := by omega
  have hseed : 25342605037666235678081 ∣ 1+2^a := by
    have hbase : 25342605037666235678081 ∣ 2^472+1 := by decide +kernel
    have hodd : Odd (2*(a/944)+1) := ⟨a/944,rfl⟩
    have hlift := hodd.nat_add_dvd_pow_add_pow (2^472) 1
    rw [one_pow, ← pow_mul, ← hpow] at hlift
    simpa only [Nat.add_comm] using hbase.trans hlift
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have component {p : ℕ} (hp : p ∈ n.primeFactors) : 1+p^n.factorization p ∣ 2*n := by
    rw [← bal]
    exact Finset.dvd_prod_of_mem _ hp
  have hs : 25342605037666235678081 ∣ n :=
    (show Nat.Coprime 25342605037666235678081 2 by decide).dvd_of_dvd_mul_left
      (hseed.trans (component h2n))
  have shift {p : ℕ} (hp : p.Prime) (square : ¬p^2 ∣ n) (hpn : p ∣ n) : p+1 ∣ 2*n := by
    have hlow := hp.factorization_pos_of_dvd hn0 hpn
    have hone : n.factorization p = 1 := by
      by_contra h
      exact square ((hp.pow_dvd_iff_le_factorization hn0).mpr (by omega))
    simpa [hone, Nat.add_comm] using component (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩)
  have h673 : 673 ∣ n :=
    (show Nat.Coprime 673 2 by decide).dvd_of_dvd_mul_left
      ((show 673 ∣ 25342605037666235678081+1 by decide).trans (shift seedPrime miss.1 hs))
  have h337 : 337 ∣ n :=
    (show Nat.Coprime 337 2 by decide).dvd_of_dvd_mul_left
      ((show 337 ∣ 673+1 by decide).trans (shift (by norm_num) miss.2.1 h673))
  have h13 : 13^2 ∣ n :=
    (show Nat.Coprime (13^2) 2 by decide).dvd_of_dvd_mul_left
      ((show 13^2 ∣ 337+1 by decide).trans (shift (by norm_num) miss.2.2.1 h337))
  exact miss.2.2.2 h13

private theorem no_exponent_472 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sole : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (hm : padicValNat 2 n % 944 = 472) : False := by
  have no {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (hd : p^2 ∣ n) : False :=
    h3 ((sole p).mp ⟨hp,h2,hd⟩)
  rcases OMA.repeated_prime_of_exponent_472 hn hm with h | h | h | h
  · exact no seedPrime (by decide) (by decide) h
  · exact no (by norm_num) (by decide) (by decide) h
  · exact no (by norm_num) (by decide) (by decide) h
  · exact no (by norm_num) (by decide) (by decide) h

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn sole _ _ _ _ _ _ h472 _ _
  exact (no_exponent_472 hn sole h472).elim
