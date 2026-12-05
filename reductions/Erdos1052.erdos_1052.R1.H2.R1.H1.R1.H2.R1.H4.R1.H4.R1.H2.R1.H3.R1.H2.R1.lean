import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-!
# The 257-adic balance with supplier 5

The factor coming from the power of two supplies precisely one copy of 257.
Thus the simple odd primes must supply all the other copies. Either one
successor contains a square of 257, or at least 31 distinct successors
supply one copy each.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_prime_mod3 facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 8192 in
private theorem seed {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (ha : a % 16 = 8) (h5 : 5 ∈ P) :
    ¬ 3 ∣ a ∧ ¬ 257 ∣ a ∧ (2 ^ a + 1).factorization 257 = 1 := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨_, hroot, huniq, _, _, hsquare, _⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) E
  have hthree : ¬ 3 ∣ a := by
    intro hd
    have hres : a % (2 * 24) = 24 := by omega
    have hdra : 2 ^ 24 + 1 ∣ 2 ^ a + 1 := by
      simpa only [Nat.add_comm 1 _] using (one_add_pow_dvd_of_odd_mul (z := 2) hres)
    have h97 := hroot 97 (by norm_num) (by decide) (by decide)
      ((by decide : 97 ∣ 2 ^ 24 + 1).trans hdra)
    exact hsquare 7 (by decide) (by decide) (by decide) 97 h97 (by decide)
  have hfree : ¬ 257 ∣ a := by
    rintro ⟨j, hj⟩
    have hres : a % (2 * 2056) = 2056 := by omega
    have hexp : 2 ^ 2056 + 1 ∣ 2 ^ a + 1 := by
      simpa only [Nat.add_comm 1 _] using (one_add_pow_dvd_of_odd_mul (z := 2) hres)
    let Q : ℕ := ((2 ^ 128) ^ 16 * 256 + 1) / 257 ^ 2
    have hpow : 2 ^ 2056 + 1 = (2 ^ 128) ^ 16 * 256 + 1 := by
      rw [show (2056 : ℕ) = 128 * 16 + 8 by decide, pow_add, pow_mul,
        show (2 : ℕ) ^ 8 = 256 by decide]
    have hQ : Q % 3 = 2 := by decide
    obtain ⟨q, hq, hqd, hq3⟩ := exists_prime_mod3 Q hQ
    have hq2 : q ≠ 2 := fun h => (by decide : ¬ 2 ∣ Q) (h ▸ hqd)
    have hq5 : q ≠ 5 := fun h => (by decide : ¬ 5 ∣ Q) (h ▸ hqd)
    have hq257 : q ≠ 257 := fun h => (by decide : ¬ 257 ∣ Q) (h ▸ hqd)
    rw [hpow] at hexp
    have hmem := hroot q hq hq2 (by simpa using hq257)
      (hqd.trans ((by decide : Q ∣ (2 ^ 128) ^ 16 * 256 + 1).trans hexp))
    exact hq5 (huniq 3 Nat.prime_three (by decide) (by decide) q hmem 5 h5
      (by omega) (by decide))
  refine ⟨hthree, hfree, ?_⟩
  let t := a / 8
  have ht : a = 8 * t := by dsimp [t]; omega
  have hodd : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have htf : ¬ 257 ∣ t := fun h => hfree (ht ▸ h.mul_left 8)
  let : Fact (Nat.Prime 257) := ⟨hz⟩
  have h := padicValNat.pow_add_pow (p := 257) (x := 2 ^ 8) (y := 1)
    (by decide : Odd 257) (by decide) (by decide) hodd
  rw [Nat.factorization_def _ hz, ht, pow_mul]
  simpa only [one_pow, padicValNat.eq_zero_of_not_dvd htf, add_zero,
    show padicValNat 257 (2 ^ 8 + 1) = 1 from padicValNat.self (by decide)] using h

private theorem count_suppliers {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hzP : 257 ∉ P)
    (E : (2 ^ a + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hseed : (2 ^ a + 1).factorization 257 = 1)
    (hsq : ∀ p ∈ P, ¬ 257 ^ 2 ∣ p + 1) :
    (P.filter (fun p => 257 ∣ p + 1)).card + 1 = e := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ¬ 257 ∣ 1 + 257 ^ e := by
    cases e with
    | zero => decide
    | succ k =>
      intro h
      have hp : 257 ∣ 257 ^ (k + 1) := dvd_pow_self _ (by omega)
      exact (by decide : ¬ 257 ∣ 1) ((Nat.dvd_add_left hp).mp h)
  have h2 : ¬ 257 ∣ 2 ^ (a + 1) := fun h => (by decide : ¬ 257 ∣ 2) (hz.dvd_of_dvd_pow h)
  have hpr : ∀ p ∈ P, p.factorization 257 = 0 := by
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact hzP (((Nat.prime_dvd_prime_iff_eq hz (hP p hp).1).mp h) ▸ hp)
  have val (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
      (x * y).factorization 257 = x.factorization 257 + y.factorization 257 := by
    rw [Nat.factorization_mul hx hy, Finsupp.add_apply]
  have hPn : ∏ p ∈ P, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).1.ne_zero)
  have hPs : ∏ p ∈ P, (p + 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
  have hv := congrArg (fun x : ℕ => x.factorization 257) E
  rw [val _ _ (by positivity) hPs, val _ _ (by positivity) (by positivity),
    val _ _ (by positivity) hPn, val _ _ (by positivity) (by positivity),
    Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p),
    Nat.factorization_prod_apply (fun p hp => (hP p hp).1.ne_zero),
    hseed, Nat.factorization_eq_zero_of_not_dvd hK, Nat.factorization_eq_zero_of_not_dvd h2,
    Nat.factorization_pow_self hz, Finset.sum_eq_zero hpr] at hv
  have heq : (∑ p ∈ P, (p + 1).factorization 257) = (P.filter (fun p => 257 ∣ p + 1)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro p hp
    split_ifs with hd
    · have hlt : ¬ 2 ≤ (p + 1).factorization 257 :=
        fun h => hsq p hp ((hz.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h)
      have hpos := (hz.factorization_pos_of_dvd (Nat.succ_ne_zero p) hd)
      exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge hlt)) hpos
    · exact Nat.factorization_eq_zero_of_not_dvd hd
  rw [← heq]
  simpa only [zero_add, add_zero, Nat.add_comm 1] using hv

/-- One simple odd prime supplies at least two copies of 257. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    5 ∣ n → ¬ 19 ∣ n → ¬ 3 ∣ padicValNat 2 n → ¬ 257 ∣ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 257 ∧ 257 ^ 2 ∣ p + 1) →
    padicValNat 2 n ≤ A

/-- Distinct simple primes supply the remaining copies one at a time. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 → padicValNat 2 n % 16 = 8 →
    5 ∣ n → ¬ 19 ∣ n → ¬ 3 ∣ padicValNat 2 n → ¬ 257 ∣ padicValNat 2 n →
    (∃ T : Finset ℕ, 31 ≤ T.card ∧ T.card + 1 = n.factorization 257 ∧
      ∀ p ∈ T, p.Prime ∧ p ∣ n ∧ p ≠ 257 ∧ (p + 1).factorization 257 = 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs he ha h5 h19
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have hzP : 257 ∉ P := by simp [P]
  have h5P : 5 ∈ P := by
    have hmem := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), h5, hn.2.ne'⟩
    simpa [P] using hmem
  have hdvd (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  obtain ⟨ha3, ha257, hseed⟩ := seed hP E ha h5P
  by_cases hsquare : ∃ p ∈ P, 257 ^ 2 ∣ p + 1
  · obtain ⟨p, hp, hpow⟩ := hsquare
    exact (hA n hn hs he ha h5 h19 ha3 ha257
      ⟨p, (hP p hp).1, hdvd p hp, fun h => hzP (h ▸ hp), hpow⟩).trans (le_max_left _ _)
  · have hsquare' : ∀ p ∈ P, ¬ 257 ^ 2 ∣ p + 1 := fun p hp h => hsquare ⟨p, hp, h⟩
    have heq : (P.filter (fun p => 257 ∣ p + 1)).card + 1 = n.factorization 257 :=
      count_suppliers hP hzP E hseed hsquare'
    have hmin : 2 ≤ n.factorization 257 := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 257).mpr rfl).2.2
    have hbig : 32 ≤ n.factorization 257 := by omega
    have hcard : 31 ≤ (P.filter (fun p => 257 ∣ p + 1)).card :=
      Nat.le_of_succ_le_succ (by
        change 32 ≤ (P.filter (fun p => 257 ∣ p + 1)).card + 1
        rwa [heq])
    apply (le_max_right A B).trans'
    apply hB n hn hs he ha h5 h19 ha3 ha257
    refine ⟨P.filter (fun p => 257 ∣ p + 1), hcard, heq, ?_⟩
    intro p hp
    obtain ⟨hpP, hpdiv⟩ := Finset.mem_filter.mp hp
    refine ⟨(hP p hpP).1, hdvd p hpP, fun h => hzP (h ▸ hpP), ?_⟩
    have hpos := hz.factorization_pos_of_dvd (Nat.succ_ne_zero p) hpdiv
    have hlt : ¬ 2 ≤ (p + 1).factorization 257 :=
      fun h => hsquare' p hpP ((hz.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h)
    exact le_antisymm (Nat.le_of_lt_succ (lt_of_not_ge hlt)) hpos

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1
