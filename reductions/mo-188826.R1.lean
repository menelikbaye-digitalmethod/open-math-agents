import OMAStatements.S_mo_188826

/-!
# A base-two test for the odd-prime residue problem

For `p = 2*n*(n+1)+1`, write `i = 2*n+1` in `ZMod p`. Then `i^2 = -1`,
`2*n^2 = -i`, and `2*(n+1)^2 = i`. Raising the latter two identities to the
power `n` gives a necessary congruence for 2 using the odd member of the pair.
When `n` is odd, the exponent of 2 in `n+1` must be 1 modulo 4. When `n` is
even, its odd part must be greater than one.

Original question by Seva on MathOverflow, https://mathoverflow.net/questions/188826.
-/

namespace OMA.R_mo_188826_R1

private theorem oddDivisorRoot {n p N : ℕ}
    (roots : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ N → q ^ n ≡ 1 [MOD p])
    (d : ℕ) : Odd d → d ∣ N → (d : ZMod p) ^ n = 1 := by
  induction d using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul q d hq ih =>
    intro hodd hd
    obtain ⟨hoq, hod⟩ := Nat.odd_mul.mp hodd
    have hq2 : q ≠ 2 := hoq.ne_two_of_dvd_nat (dvd_refl q)
    have hqr := roots q hq hq2 (dvd_trans (dvd_mul_right q d) hd)
    have hqpow : (q : ZMod p) ^ n = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 hqr
    rw [Nat.cast_mul, mul_pow, hqpow, ih hod (dvd_trans (dvd_mul_left d q) hd), one_mul]

private theorem gaussianIdentities {p n : ℕ} (hp : p = 2 * n * (n + 1) + 1) :
    (2 * (n : ZMod p) + 1) ^ 2 = -1 ∧
    2 * (n : ZMod p) ^ 2 = -(2 * n + 1) ∧
    2 * ((n : ZMod p) + 1) ^ 2 = 2 * n + 1 ∧
    -(2 * (n : ZMod p) + 1) * n = n + 1 := by
  have h : 2 * (n : ZMod p) * (n + 1) + 1 = 0 := by
    exact_mod_cast (show ((2 * n * (n + 1) + 1 : ℕ) : ZMod p) = 0 by
      rw [← hp]
      exact ZMod.natCast_self p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination 2 * h
  · linear_combination h
  · linear_combination h
  · linear_combination -h

private theorem fourthRoot {R : Type*} [CommRing R] {i : R} (hi : i ^ 2 = -1) : i ^ 4 = 1 := by
  calc i ^ 4 = (i ^ 2) ^ 2 := by ring
       _ = 1 := by rw [hi]; ring

private theorem twoTest {R : Type*} [CommRing R] {a i : R} {n : ℕ}
    (h : 2 * a ^ 2 = i) (ha : a ^ n = 1) : (2 : R) ^ n = i ^ n := by
  rw [← h, mul_pow, pow_right_comm a, ha, one_pow, mul_one]

private theorem evenOddPartLarge {p n t : ℕ} (hn : 1 < n) (hp : p.Prime)
    (form : p = 2 * n * (n + 1) + 1) (hpow : (2 : ZMod p) ^ n = (2 * n + 1) ^ n) : n ≠ 2 ^ t := by
  intro hn2
  obtain ⟨hi, hnSq, _, _⟩ := gaussianIdentities form
  have hi4 := fourthRoot hi
  -- If n = 2^t, the order of 16 divides both 2^t and the odd number 2*t+1.
  have h1 : ((2 : ZMod p) ^ 4) ^ n = 1 := by rw [pow_right_comm, hpow, pow_right_comm, hi4, one_pow]
  have hbase : (2 : ZMod p) ^ (2 * t + 1) = -(2 * n + 1) := by
    calc (2 : ZMod p) ^ (2 * t + 1) = 2 * ((2 : ZMod p) ^ t) ^ 2 := by
           rw [pow_succ', ← pow_mul, Nat.mul_comm t 2]
         _ = 2 * (n : ZMod p) ^ 2 := by rw [hn2]; push_cast; rfl
         _ = _ := hnSq
  have h2 : ((2 : ZMod p) ^ 4) ^ (2 * t + 1) = 1 := by
    rw [pow_right_comm, hbase, Even.neg_pow (by decide : Even 4), hi4]
  have cop : n.Coprime (2 * t + 1) := by
    rw [hn2]
    exact (Odd.coprime_two_left (show Odd (2 * t + 1) from ⟨t, rfl⟩)).pow_left _
  have hord := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_of_pow_eq_one h2)
  rw [cop.gcd_eq_one, Nat.dvd_one] at hord
  have hx := pow_orderOf_eq_one ((2 : ZMod p) ^ 4)
  rw [hord, pow_one] at hx
  have h15 : p ∣ 15 := (ZMod.natCast_eq_zero_iff _ _).1 (by
    change (15 : ZMod p) = 0
    linear_combination hx)
  rcases hp.dvd_mul.mp (show p ∣ 3 * 5 from h15) with h3 | h5
  · have := Nat.le_of_dvd (by decide : 0 < 3) h3
    nlinarith
  · have := Nat.le_of_dvd (by decide : 0 < 5) h5
    nlinarith

private theorem oddValuation {p n t m : ℕ} (hodd : Odd n) (hp : 2 < p)
    (form : p = 2 * n * (n + 1) + 1) (hdecomp : n + 1 = 2 ^ t * m)
    (hn : (n : ZMod p) ^ n = 1) (hm : (m : ZMod p) ^ n = 1) : t % 4 = 1 := by
  let j : ZMod p := -(2 * n + 1)
  obtain ⟨hi, hnSq, _, hnext⟩ := gaussianIdentities form
  have hj : j ^ 2 = -1 := by simpa only [j, neg_sq] using hi
  have htwo : (2 : ZMod p) ^ n = j ^ n := twoTest hnSq hn
  have hnextpow : ((n : ZMod p) + 1) ^ n = j ^ n := by rw [← hnext, mul_pow, hn, mul_one]
  have hcofactor : (n : ZMod p) + 1 = 2 ^ t * m := by exact_mod_cast congrArg (fun a : ℕ => (a : ZMod p)) hdecomp
  -- Both expressions for (n+1)^n imply that the t-th power fixes j^n.
  have hfix : (j ^ n) ^ t = j ^ n := by
    rw [hcofactor, mul_pow, hm, mul_one, pow_right_comm (2 : ZMod p), htwo] at hnextpow
    exact hnextpow
  have : Fact (2 < p) := ⟨hp⟩
  have hs : (j ^ n) ^ 2 = -1 := by rw [pow_right_comm, hj, hodd.neg_one_pow]
  have hord : orderOf (j ^ n) = 4 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · simpa [hs] using (ZMod.neg_one_ne_one (n := p))
    · exact fourthRoot hs
  have hfinite := isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, fourthRoot hs⟩
  have hmod := hfinite.pow_eq_pow_iff_modEq.mp (show (j ^ n) ^ t = (j ^ n) ^ 1 by simpa using hfix)
  simpa [hord, Nat.ModEq] using hmod

private theorem oddPartModFive {p n t m : ℕ} (hn : 1 < n) (hp : p.Prime)
    (form : p = 2 * n * (n + 1) + 1) (hd : n + 1 = 2 ^ t * m) (ht : t % 4 = 1) :
    m % 5 = 0 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
  have hpow : (2 : ZMod 5) ^ t = 2 := by
    calc (2 : ZMod 5) ^ t = 2 ^ (4 * (t / 4) + 1) := by congr 1; omega
         _ = _ := by rw [pow_succ, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow, one_mul]
  -- Modulo 5, the two forbidden values of m give n = 1 or n = 3 and hence p = 0.
  have hd5 : (n : ZMod 5) + 1 = 2 * m := by
    have hc := congrArg (fun x : ℕ => (x : ZMod 5)) hd
    push_cast at hc
    rwa [hpow] at hc
  have hlarge : 5 < p := by nlinarith
  have hn5 : ¬ 5 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with e | e <;> omega
  by_contra! h
  have hm : m % 5 = 1 ∨ m % 5 = 2 := by omega
  apply hn5
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [form]
  push_cast
  rcases hm with h | h
  · have hm5 : (m : ZMod 5) = 1 := (ZMod.natCast_eq_natCast_iff' m 1 5).mpr h
    rw [hm5] at hd5
    have hn1 : (n : ZMod 5) = 1 := by linear_combination hd5
    rw [hn1]; decide
  · have hm5 : (m : ZMod 5) = 2 := (ZMod.natCast_eq_natCast_iff' m 2 5).mpr h
    rw [hm5] at hd5
    have hn3 : (n : ZMod 5) = 3 := by linear_combination hd5
    rw [hn3]; decide

private theorem divisorTest {n p N a b : ℕ}
    (roots : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ N → q ^ n ≡ 1 [MOD p])
    (ha : Odd a) (hb : Odd b) (haN : a ∣ N) (hbN : b ∣ N) :
    ¬ ∃ d : ℕ, (d ∣ a ∨ d ∣ b) ∧ ¬ (d ^ n ≡ 1 [MOD p]) := by
  rintro ⟨d, hd, hbad⟩
  apply hbad
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rcases hd with h | h
  · exact oddDivisorRoot roots d (ha.of_dvd_nat h) (h.trans haN)
  · exact oddDivisorRoot roots d (hb.of_dvd_nat h) (h.trans hbN)

/-- In the even case, find a divisor of the odd part of `n` or of `n+1` that fails the power test. -/
def H1 : Prop := ∀ n k m p : ℕ, n = 2 ^ (k + 1) * m → Odd m → 1 < m →
    p = 2 * n * (n + 1) + 1 → p.Prime → (2 : ZMod p) ^ n = (-1) ^ (n / 2) →
    ∃ d : ℕ, (d ∣ m ∨ d ∣ n + 1) ∧ ¬ (d ^ n ≡ 1 [MOD p])

/-- In the odd case, the exponent of two and the odd cofactor of `n+1` lie in specific residue classes. -/
def H2 : Prop := ∀ n k m p : ℕ, n + 1 = 2 ^ (4 * k + 1) * m → Odd m →
    (m % 5 = 0 ∨ m % 5 = 3 ∨ m % 5 = 4) → p = 2 * n * (n + 1) + 1 → p.Prime →
    (2 : ZMod p) ^ n = (-1) ^ (n / 2 + 1) * (2 * n + 1) →
    ∃ d : ℕ, (d ∣ n ∨ d ∣ m) ∧ ¬ (d ^ n ≡ 1 [MOD p])

theorem main : H1 → H2 → type_of% @OMA.S_mo_188826.main := by
  intro hEven hOdd n hn hp roots
  let p := 2 * n * (n + 1) + 1
  have form : p = 2 * n * (n + 1) + 1 := rfl
  have hlarge : 2 < p := by dsimp [p]; nlinarith
  have hnD : n ∣ 2 * n * (n + 1) := dvd_mul_of_dvd_left (dvd_mul_left n 2) _
  have hsD : n + 1 ∣ 2 * n * (n + 1) := dvd_mul_left _ _
  obtain ⟨hi, hnSq, hsSq, _⟩ := gaussianIdentities form
  by_cases ho : Odd n
  · obtain ⟨t, m, hm, hd⟩ := Nat.exists_eq_two_pow_mul_odd (n := n + 1) (by omega)
    have hmD : m ∣ n + 1 := ⟨2 ^ t, by rw [hd, Nat.mul_comm]⟩
    have hnr : (n : ZMod p) ^ n = 1 := oddDivisorRoot roots n ho hnD
    have hmr : (m : ZMod p) ^ n = 1 := oddDivisorRoot roots m hm (hmD.trans hsD)
    have ht := oddValuation ho hlarge form hd hnr hmr
    have h5 := oddPartModFive hn hp form hd ht
    have ht' : t = 4 * (t / 4) + 1 := by omega
    have hbin : (2 : ZMod p) ^ n = (-1) ^ (n / 2 + 1) * (2 * n + 1) := by
      have hj : (-(2 * (n : ZMod p) + 1)) ^ 2 = -1 := by simpa only [neg_sq] using hi
      have hpar := Nat.odd_iff.mp ho
      calc (2 : ZMod p) ^ n = (-(2 * n + 1)) ^ n := twoTest hnSq hnr
           _ = (-(2 * n + 1)) ^ (2 * (n / 2) + 1) := by congr 1; omega
           _ = _ := by rw [pow_succ, pow_mul, hj, pow_succ]; ring
    exact divisorTest roots ho hm hnD (hmD.trans hsD)
      (hOdd n (t / 4) m p (hd.trans (by rw [← ht'])) hm h5 form hp hbin)
  · have hsodd : Odd (n + 1) := Nat.odd_add_one.mpr ho
    obtain ⟨t, m, hm, hd⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
    have hsr : ((n : ZMod p) + 1) ^ n = 1 := by simpa using oddDivisorRoot roots (n + 1) hsodd hsD
    have hpow := twoTest hsSq hsr
    have hm1 : 1 < m := by
      have hne := evenOddPartLarge (t := t) hn hp form hpow
      have hpos := Nat.odd_iff.mp hm
      by_contra! h
      have : m = 1 := by omega
      exact hne (by simpa [this] using hd)
    have hmD : m ∣ n := ⟨2 ^ t, by rw [hd, Nat.mul_comm]⟩
    have hbin : (2 : ZMod p) ^ n = (-1) ^ (n / 2) := by
      have hpar : n % 2 ≠ 1 := fun h => ho (Nat.odd_iff.mpr h)
      calc (2 : ZMod p) ^ n = (2 * n + 1) ^ n := hpow
           _ = (2 * n + 1) ^ (2 * (n / 2)) := by congr 1; omega
           _ = _ := by rw [pow_mul, hi]
    obtain _ | k := t
    · exact ho (by simpa [hd] using hm)
    · exact divisorTest roots hm hsodd (hmD.trans hnD) hsD
        (hEven n k m p hd hm hm1 form hp hbin)

end OMA.R_mo_188826_R1
