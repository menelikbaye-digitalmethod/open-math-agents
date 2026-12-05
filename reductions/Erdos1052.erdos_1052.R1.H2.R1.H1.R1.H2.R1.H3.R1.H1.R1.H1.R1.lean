import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1

/-!
# Excluding 397 from the odd exponent of the sole repeated odd prime 5

For a unitary perfect number with 5 as its only repeated odd prime, every prime
dividing the odd exponent of 5 is at least 409. The prime 37372787 divides
5^397 + 1, and 9 divides its successor. Thus 397 cannot divide the exponent.
A composite exponent must consequently be at least 409^2.

The product balance, its square-divisor rules and the sieve through 283 are due
to @adammcarter. @ayutaz reported the eight exclusions from 307 through 379 in
desk note 211428. The integer divisors used to check them and the 397 witness
are recorded in the Cunningham Project, Table 5+ (November 2026).
@bdolan02 formalized the 397 exclusion and this 409 bound. Only the two
remaining uniform bounds use @leirosario97-debug's branch where a = 2t
and t is 1 modulo 8.
-/

-- uses note #211428
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_odd setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1 (esieve odd_divisor_mod_six odd_of_dvd_odd)

/-- The Cunningham factor used at exponent 397 is prime. -/
theorem witness_prime : Nat.Prime 37372787 := by
  refine lucas_primality 37372787 (2 : ZMod 37372787) (by reduce_mod_char) (fun q hq divides => ?_)
  have factors : 37372787 - 1 = ([2, 11, 11, 389, 397] : List ℕ).prod := by decide
  rw [factors] at divides
  obtain ⟨r, mem, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp divides
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
  have hr : r.Prime := by rcases mem with rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

/-- The contradiction uses the square of 3 in the successor of the forced prime. -/
theorem not_dvd_397 {a e : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (oddExp : Odd e)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p)) :
    ¬ 397 ∣ e := by
  intro divides
  have lift : 1 + (5 : ℕ)^397 ∣ 1 + 5^e :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd divides (Nat.odd_iff.mp oddExp))
  have witness : 37372787 ∣ 1 + (5 : ℕ)^397 := by decide +kernel
  obtain ⟨_, _, _, _, _, squareFreeSucc, inSupport, _⟩ := facts primes (hK5 e) balance
  have forced := inSupport 37372787 witness_prime (by decide) (by decide) (witness.trans lift)
  exact squareFreeSucc 3 Nat.prime_three (by decide) (by decide) 37372787 forced (by decide)

/-- An odd divisor congruent to 2 modulo 3 supplies a prime of that residue. -/
private theorem excluded_by_factor {a e d w : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (oddExp : Odd e)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p))
    (residue : w % 6 = 5) (factor : w ∣ 1 + 5^d) : ¬ d ∣ e := by
  intro divides
  obtain ⟨r, hr, hrw, hr3⟩ := exists_prime_mod3 w (by omega)
  have hit : r ∣ 1 + 5^e := (hrw.trans factor).trans
    (one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd divides (Nat.odd_iff.mp oddExp)))
  have hr2 : r ≠ 2 := by rintro rfl; omega
  have hr5 : r ≠ 5 := by
    rintro rfl
    have he : e ≠ 0 := by rintro rfl; simp at oddExp
    exact (by decide : ¬ 5 ∣ 1) ((Nat.dvd_add_left (dvd_pow_self 5 he)).mp hit)
  obtain ⟨_, _, _, _, _, _, inSupport, uniqueSource⟩ := facts primes (hK5 e) balance
  have mem := inSupport r hr hr2 (by simpa using hr5) hit
  have three : 3 ∣ 1 + 5^e := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow (1 : ℕ) 5)
  exact uniqueSource 3 Nat.prime_three (by decide) (by decide) three r mem (by omega)

/-- Divisibility certificates for the eight smaller exclusions reported by ayutaz. -/
private theorem earlier_factors {p : ℕ} (lo : 283 < p) (hi : p < 409)
    (hp : p.Prime) (residue : p % 6 = 1) (ne : p ≠ 397) :
    ∃ w : ℕ, w % 6 = 5 ∧ w ∣ 1 + 5^p := by
  have table : ∀ i : Fin 409, 283 < i.val → i.val.Prime → i.val % 6 = 1 → i.val ≠ 397 →
      i.val ∈ ([307, 313, 331, 337, 349, 367, 373, 379] : List ℕ) := by decide +kernel
  have mem := table ⟨p, hi⟩ lo hp residue ne
  change p ∈ ([307, 313, 331, 337, 349, 367, 373, 379] : List ℕ) at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1229, by decide, by decide +kernel⟩
  · exact ⟨90107330782710173585723984396630473536745919968792358417711960610369521, by decide, by decide +kernel⟩
  · exact ⟨48989, by decide, by decide +kernel⟩
  · exact ⟨99347042703101, by decide, by decide +kernel⟩
  · exact ⟨8942070323, by decide, by decide +kernel⟩
  · exact ⟨73219364069, by decide, by decide +kernel⟩
  · exact ⟨11154375543111756821332089996502714524028241938815715700967871500680683519826453861993140068830879201, by decide, by decide +kernel⟩
  · exact ⟨37850067509, by decide, by decide +kernel⟩

/-- Under the raw balance every prime divisor of the odd exponent is at least 409. -/
theorem prime_divisor_ge_409 {a e : ℕ} {S : Finset ℕ}
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (oddExp : Odd e)
    (balance : (2^a+1)*(1+5^e)*(∏ p ∈ S, (p+1)) = (2^(a+1)*5^e)*(∏ p ∈ S, p))
    {p : ℕ} (hp : p.Prime) (hd : p ∣ e) : 409 ≤ p := by
  have parity := Nat.odd_iff.mp oddExp
  have mult := mod_of_dvd_odd hd parity
  have res := odd_divisor_mod_six primes balance (odd_of_dvd_odd hd parity)
    (one_add_pow_dvd_of_odd_mul mult)
  have lo : 283 < p := by
    by_contra! small
    have ntwo : p ≠ 2 := fun eq => oddExp.not_two_dvd_nat (eq ▸ hd)
    have := hp.two_le
    exact esieve primes balance p (by omega) small (by omega) mult
  by_contra! hi
  by_cases eq : p = 397
  · exact not_dvd_397 primes oddExp balance (eq ▸ hd)
  · obtain ⟨w, hm, hw⟩ := earlier_factors lo hi hp res eq
    exact excluded_by_factor primes oddExp balance hm hw hd

/-- The standalone exclusion and prime-divisor bound for the original unitary-perfect numbers. -/
theorem of_unitary_perfect {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5)) :
    (¬ 397 ∣ n.factorization 5) ∧
      ∀ p : ℕ, p.Prime → p ∣ n.factorization 5 → 409 ≤ p := by
  obtain ⟨primes, _, balance⟩ := setup perfect onlyFive
  exact ⟨not_dvd_397 primes oddExp balance,
    fun _ hp hd => prime_divisor_ge_409 primes oddExp balance hp hd⟩

/-- The odd exponent is at least 409, and a composite exponent is at least 409 squared. -/
theorem exponent_bounds {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5)) :
    409 ≤ n.factorization 5 ∧ (¬ (n.factorization 5).Prime → 167281 ≤ n.factorization 5) := by
  let e := n.factorization 5
  have nz : n ≠ 0 := by rintro rfl; simp at oddExp
  have he : 2 ≤ e := (Nat.prime_five.pow_dvd_iff_le_factorization nz).mp ((onlyFive 5).mpr rfl).2.2
  have least := (of_unitary_perfect perfect onlyFive oddExp).2 e.minFac
    (Nat.minFac_prime (by omega)) (Nat.minFac_dvd e)
  refine ⟨least.trans (Nat.minFac_le (by omega)), fun composite => ?_⟩
  calc
    167281 = 409^2 := by decide
    _ ≤ e.minFac^2 := Nat.pow_le_pow_left least 2
    _ ≤ e := Nat.minFac_sq_le_self (by omega) composite

/-- The residual uniform bound when the exponent of 5 is itself prime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    (n.factorization 5).Prime → 409 ≤ n.factorization 5 →
    n.factorization 5 % 6 = 1 → padicValNat 2 n = 2*t → t % 8 = 1 →
    (∀ d, d ∣ t → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({17,41,43,59,67,73,97} : Finset ℕ), ¬ d ∣ t) →
    (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r) → padicValNat 2 n ≤ A

/-- The residual uniform bound for composite exponents with no prime divisor below 409. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    ¬ (n.factorization 5).Prime → 167281 ≤ n.factorization 5 → Odd (n.factorization 5) →
    (∀ p : ℕ, p.Prime → p ∣ n.factorization 5 → 409 ≤ p ∧ p % 6 = 1) →
    padicValNat 2 n = 2*t → t % 8 = 1 →
    (∀ d, d ∣ t → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({17,41,43,59,67,73,97} : Finset ℕ), ¬ d ∣ t) →
    (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨A, primeBound⟩ ⟨B, compositeBound⟩
  refine ⟨max A B, ?_⟩
  intro n t perfect onlyFive _ oddExp residues _ ht residueT divisorsT sieveT indices
  let e := n.factorization 5
  have above := (of_unitary_perfect perfect onlyFive oddExp).2
  by_cases hp : e.Prime
  · exact (primeBound n t perfect onlyFive hp (above e hp (dvd_refl e))
      (residues e (dvd_refl e)) ht residueT divisorsT sieveT indices).trans (le_max_left A B)
  · have low := (exponent_bounds perfect onlyFive oddExp).2 hp
    exact (compositeBound n t perfect onlyFive hp low oddExp
      (fun p prime hd => ⟨above p prime hd, residues p hd⟩) ht residueT divisorsT sieveT indices).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
