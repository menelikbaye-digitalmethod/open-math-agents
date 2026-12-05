import OMAStatements.S_oeis_a302987
import Mathlib

/-!
Dividing the modulus by two leaves an odd modulus. Its prime factors
satisfy a smaller cofactor divisibility condition, including when a
prime occurs with multiplicity. The condition determines the two-factor
case containing five.
-/

namespace OMA.R_oeis_a302987_R2

open OMA.S_oeis_a302987

private theorem periodic_powers {M : Type*} [Monoid M] {x : M} {d a b : ℕ}
    (period : x ^ d = 1) (matchExp : a ≡ b [MOD d]) : x ^ a = x ^ b := by
  have reduce (k : ℕ) : x ^ k = x ^ (k % d) := by
    conv_lhs => rw [← Nat.mod_add_div k d]
    rw [pow_add, pow_mul, period, one_pow, mul_one]
  rw [reduce a, reduce b]
  exact congrArg (fun k => x ^ k) matchExp

private def half (p : ℕ) : ℕ := (p + 3) / 2

private theorem half_properties {p : ℕ} (large : 7 < p) (hp : p.Prime)
    (hit : p + 3 ∣ 3 ^ p + 3) :
    p + 3 = 2 * half p ∧ (half p) % 2 = 1 ∧ ¬ 3 ∣ half p ∧ half p ∣ 3 ^ (p-1) + 1 := by
  have pOdd := hp.eq_two_or_odd.resolve_left (by omega)
  have modTwo : p ≡ 1 [MOD 2] := pOdd
  have modFour := periodic_powers (x := (3 : ZMod 4)) (d := 2) (by decide) modTwo
  have forbidsFour : ¬ 4 ∣ p + 3 := by
    intro h
    have zero := (ZMod.natCast_eq_zero_iff (3 ^ p + 3) 4).mpr (h.trans hit)
    norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at zero
    rw [modFour] at zero
    exact (by decide : ((3 : ZMod 4) ^ 1 + 3) ≠ 0) zero
  let n := half p
  have split : p+3 = 2*n := by dsimp [n, half]; omega
  have nOdd : n % 2 = 1 := by
    by_contra! h
    exact forbidsFour (by omega)
  have noThree : ¬ 3 ∣ n := by
    intro h
    have div : 3 ∣ p := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp div
    omega
  have divN : n ∣ p+3 := by rw [split]; exact dvd_mul_left _ _
  have grows : 3^p+3 = (3^(p-1)+1)*3 := by
    calc
      3^p+3 = 3^((p-1)+1)+3 := congrArg (fun e : ℕ => 3^e+3) (by omega)
      _ = _ := by rw [pow_succ]; ring
  have cop := Nat.prime_three.coprime_iff_not_dvd.mpr noThree
  exact ⟨split, nOdd, noThree, cop.symm.dvd_of_dvd_mul_right (grows ▸ divN.trans hit)⟩

private theorem cast_minus_one {q e : ℕ} (div : q ∣ 3^e+1) :
    (3 : ZMod q)^e = -1 := by
  have zero := (ZMod.natCast_eq_zero_iff (3^e+1) q).mpr div
  norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at zero
  exact eq_neg_of_add_eq_zero_left zero

private theorem cofactor_divisor {p q k t : ℕ} (large : 7 < p) (hp : q.Prime)
    (noThree : q ≠ 3) (split : p+3 = 2 * half p) (nEq : half p = q^k*t)
    (div : half p ∣ 3^(p-1)+1) (qDiv : q ∣ half p) :
    q ∣ 3^(2*t)+81 := by
  letI : Fact q.Prime := ⟨hp⟩
  have nz : (3 : ZMod q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hz)
    exact noThree ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd)
  have fermat := ZMod.pow_card_sub_one_eq_one nz
  have step : q ≡ 1 [MOD q-1] :=
    ((Nat.modEq_iff_dvd' hp.one_le).mpr (dvd_refl (q-1))).symm
  have qPow : q^k ≡ 1 [MOD q-1] := by simpa using step.pow k
  have reduction : 2 * half p ≡ 2*t [MOD q-1] := by
    rw [nEq]
    simpa [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using qPow.mul_left (2*t)
  have minus := cast_minus_one (qDiv.trans div)
  have exponent : p-1+4 = 2*half p := by omega
  have bridge : (3 : ZMod q)^(2*t) + 81 = 0 := by
    rw [← periodic_powers fermat reduction, ← exponent, pow_add, minus]
    norm_num
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  norm_num only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  exact bridge

private theorem no_twenty_five {p : ℕ} (large : 7 < p) (split : p+3 = 2*half p)
    (nOdd : half p % 2 = 1) (div : half p ∣ 3^(p-1)+1) : ¬ 25 ∣ half p := by
  intro h
  have ex : p-1 ≡ 6 [MOD 20] := by
    unfold Nat.ModEq
    omega
  have same := periodic_powers (x := (3 : ZMod 25)) (d := 20) (by decide) ex
  have bad := cast_minus_one (h.trans div)
  rw [same] at bad
  exact (by decide : (3 : ZMod 25)^6 ≠ -1) bad


private theorem repeated_factor_wieferich {p q : ℕ} (large : 7 < p) (hp : q.Prime)
    (q2 : q ≠ 2) (q3 : q ≠ 3) (split : p+3 = 2*half p) (square : q^2 ∣ half p)
    (div : half p ∣ 3^(p-1)+1) :
    3^(q-1) ≡ 1 [MOD q^2] := by
  have nq : ¬ q ∣ 3 := fun h => q3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  have cop := (hp.coprime_iff_not_dvd.mpr nq).symm.pow_right 2
  have euler := Nat.ModEq.pow_totient cop
  rw [show 2 = 1+1 by rfl, Nat.totient_prime_pow_succ hp 1, pow_one] at euler
  let z := (3 : ZMod (q^2))^(q-1)
  have zq : z^q = 1 := by
    have cast := (ZMod.natCast_eq_natCast_iff (3^(q*(q-1))) 1 (q^2)).mpr euler
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at cast
    rw [Nat.mul_comm q (q-1), pow_mul] at cast
    exact cast
  have qOdd := hp.eq_two_or_odd.resolve_left q2
  have zexp : z^(p-1) = 1 := by
    have neg := cast_minus_one (square.trans div)
    dsimp [z]
    rw [← pow_mul, Nat.mul_comm (q-1) (p-1), pow_mul, neg]
    have ex : q-1 ≡ 0 [MOD 2] := by unfold Nat.ModEq; omega
    have eq := periodic_powers (x := (-1 : ZMod (q^2))) (d := 2) (by ring) ex
    simpa using eq
  have noExp : ¬ q ∣ p-1 := by
    intro h
    have qN : q ∣ half p := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans square
    have qTop : q ∣ p+3 := by rw [split]; exact dvd_mul_of_dvd_right qN 2
    have four := Nat.dvd_sub qTop h
    rw [show p+3-(p-1) = 2^2 by omega] at four
    exact q2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow four))
  have copExp := hp.coprime_iff_not_dvd.mpr noExp
  have orderDiv := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one zq) (orderOf_dvd_of_pow_eq_one zexp)
  have g1 : q.gcd (p-1) = 1 := copExp
  rw [g1] at orderDiv
  have zone := orderOf_eq_one_iff.mp (Nat.dvd_one.mp orderDiv)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, z] using zone

private theorem no_double_seventy_three {p k : ℕ} (large : 7 < p)
    (split : p+3 = 2*half p) (nEq : half p = 5 * 73^k)
    (div : half p ∣ 3^(p-1)+1) : k ≤ 1 := by
  by_contra! h
  have d : 73^2 ∣ half p := by
    rw [nEq]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ h) _
  have improbable := repeated_factor_wieferich large (by decide : Nat.Prime 73)
    (by decide) (by decide) split d div
  exact (by decide : ¬ 3^(73-1) ≡ 1 [MOD 73^2]) improbable

private theorem cannot_be_one_prime {p : ℕ} (large : 727 < p) (split : p+3 = 2*half p)
    (nOdd : half p%2 = 1) (noThree : ¬3 ∣ half p) (div : half p ∣ 3^(p-1)+1) :
    2 ≤ (half p).primeFactors.card := by
  have nBig : 1 < half p := by omega
  have ne0 : half p ≠ 0 := by omega
  have none2 : ¬ 2 ∣ half p := by omega
  obtain ⟨r, rp, rd⟩ := Nat.exists_prime_and_dvd (by omega : half p ≠ 1)
  have rMem := Nat.mem_primeFactors.mpr ⟨rp,rd,ne0⟩
  have positive := Finset.card_pos.mpr ⟨r,rMem⟩
  by_contra! few
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (show (half p).primeFactors.card=1 by omega)
  have rEq : r=q := by simpa [hq] using rMem
  subst q
  let k := (half p).factorization r
  have nEq : half p = r^k := by
    have prod := Nat.prod_primeFactors_pow_factorization ne0
    rw [hq, Finset.prod_singleton] at prod
    exact prod
  have q2 : r ≠ 2 := fun eq => none2 (eq ▸ rd)
  have q3 : r ≠ 3 := fun eq => noThree (eq ▸ rd)
  have c := cofactor_divisor (p := p) (k := k) (t := 1) (by omega) rp q3 split
    (by simpa using nEq) div rd
  have q90 : r ∣ 2*3^2*5 := by norm_num at c ⊢; exact c
  have q5 : r=5 := by
    rcases rp.dvd_mul.mp q90 with left | right
    · rcases rp.dvd_mul.mp left with second | third
      · exact (q2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp second)).elim
      · exact (q3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp
          (rp.dvd_of_dvd_pow third))).elim
    · exact (Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 5)).mp right
  have kSmall : k ≤ 1 := by
    by_contra! kLarge
    apply no_twenty_five (by omega : 7 < p) split nOdd div
    rw [nEq, q5]
    exact Nat.pow_dvd_pow _ kLarge
  interval_cases k <;> simp_all [q5] <;> omega

private theorem two_primes_with_five {p : ℕ} (large : 727 < p) (split : p+3 = 2*half p)
    (nOdd : half p%2 = 1) (noThree : ¬3 ∣ half p) (div : half p ∣ 3^(p-1)+1)
    (five : 5 ∣ half p) : 3 ≤ (half p).primeFactors.card := by
  have nBig : 1 < half p := by omega
  have n0 : half p ≠ 0 := by omega
  have two := cannot_be_one_prime large split nOdd noThree div
  by_contra! small
  obtain ⟨x,y,hxy,row⟩ := Finset.card_eq_two.mp (show (half p).primeFactors.card=2 by omega)
  have fiveP : Nat.Prime 5 := by decide
  have h5 := Nat.mem_primeFactors.mpr ⟨fiveP,five,n0⟩
  rw [row, Finset.mem_insert, Finset.mem_singleton] at h5
  obtain ⟨q,qne,pair⟩ : ∃ q : ℕ, q ≠ 5 ∧ (half p).primeFactors = {5,q} := by
    rcases h5 with eq | eq
    · subst x
      exact ⟨y,hxy.symm,row⟩
    · subst y
      exact ⟨x,hxy,by simpa [Finset.pair_comm] using row⟩
  have qq : q ∈ (half p).primeFactors := by simp [pair]
  obtain ⟨primeQ, qDiv, _⟩ := Nat.mem_primeFactors.mp qq
  have q2 : q ≠ 2 := fun eq => (show ¬ 2 ∣ half p by omega) (eq ▸ qDiv)
  have q3 : q ≠ 3 := fun eq => noThree (eq ▸ qDiv)
  have val5 : (half p).factorization 5 = 1 := by
    have pos := fiveP.factorization_pos_of_dvd n0 five
    by_contra! eq
    apply no_twenty_five (by omega : 7 < p) split nOdd div
    exact (fiveP.pow_dvd_iff_le_factorization (k := 2) n0).mpr (by omega)
  let k := (half p).factorization q
  have kPositive : 0 < k := primeQ.factorization_pos_of_dvd n0 qDiv
  have nEq : half p = 5*q^k := by
    have prod := Nat.prod_primeFactors_pow_factorization n0
    rw [pair, Finset.prod_insert (by simpa using qne.symm), Finset.prod_singleton, val5, pow_one] at prod
    exact prod
  have d := cofactor_divisor (p := p) (k := k) (t := 5) (by omega) primeQ q3 split
    (by simpa [mul_comm] using nEq) div qDiv
  have factor : q ∣ 2 * 3^4 * 5 * 73 := by norm_num at d ⊢; exact d
  have eq : q = 73 := by
    rcases primeQ.dvd_mul.mp factor with smallFactor | largeFactor
    · rcases primeQ.dvd_mul.mp smallFactor with smaller | fiveFactor
      · rcases primeQ.dvd_mul.mp smaller with twoFactor | threeFactor
        · exact (q2 ((Nat.prime_dvd_prime_iff_eq primeQ Nat.prime_two).mp twoFactor)).elim
        · exact (q3 ((Nat.prime_dvd_prime_iff_eq primeQ Nat.prime_three).mp
            (primeQ.dvd_of_dvd_pow threeFactor))).elim
      · exact (qne ((Nat.prime_dvd_prime_iff_eq primeQ fiveP).mp fiveFactor)).elim
    · exact (Nat.prime_dvd_prime_iff_eq primeQ (by decide : Nat.Prime 73)).mp largeFactor
  rw [eq] at nEq
  have h73 := no_double_seventy_three (by omega : 7 < p) split nEq div
  have k1 : k = 1 := by omega
  norm_num [k1] at nEq
  omega

private def Candidate (p : ℕ) : Prop :=
  let n := half p
  p.Prime ∧ 727 < p ∧ n%2=1 ∧ ¬3 ∣ n ∧ ¬25 ∣ n ∧ n ∣ 3^(p-1)+1 ∧
  (∀ q k t : ℕ, q.Prime → q ∣ n → n=q^k*t → q ∣ 3^(2*t)+81) ∧
  (∀ q : ℕ, q.Prime → q^2 ∣ n → 3^(q-1) ≡ 1 [MOD q^2])

/-- The remaining candidates whose half modulus is divisible by five have at least three distinct prime factors. -/
def H1 : Prop :=
  {p : ℕ | Candidate p ∧ 5 ∣ half p ∧ 3 ≤ (half p).primeFactors.card}.Finite

/-- The remaining candidates whose half modulus is coprime to five have at least two distinct prime factors. -/
def H2 : Prop :=
  {p : ℕ | Candidate p ∧ ¬ 5 ∣ half p ∧ 2 ≤ (half p).primeFactors.card}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302987.main := by
  intro h1 h2
  refine ((Set.finite_Iic 727).union (h1.union h2)).subset ?_
  intro p hp
  obtain ⟨prime, hit⟩ := hp
  by_cases close : p ≤ 727
  · exact Or.inl close
  have large : 727 < p := by omega
  obtain ⟨split, oddN, noThree, div⟩ := half_properties (by omega : 7 < p) prime hit
  have core : Candidate p := by
    refine ⟨prime, large, oddN, noThree, no_twenty_five (by omega) split oddN div, div, ?_, ?_⟩
    · intro q k t pq qDiv nEq
      have q3 : q ≠ 3 := fun eq => noThree (eq ▸ qDiv)
      exact cofactor_divisor (by omega) pq q3 split nEq div qDiv
    · intro q pq sq
      have qDiv : q ∣ half p := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans sq
      have q2 : q ≠ 2 := fun eq => (show ¬2 ∣ half p by omega) (eq ▸ qDiv)
      have q3 : q ≠ 3 := fun eq => noThree (eq ▸ qDiv)
      exact repeated_factor_wieferich (by omega) pq q2 q3 split sq div
  by_cases five : 5 ∣ half p
  · exact Or.inr (Or.inl ⟨core, five, two_primes_with_five large split oddN noThree div five⟩)
  · exact Or.inr (Or.inr ⟨core, five, cannot_be_one_prime large split oddN noThree div⟩)



end OMA.R_oeis_a302987_R2

