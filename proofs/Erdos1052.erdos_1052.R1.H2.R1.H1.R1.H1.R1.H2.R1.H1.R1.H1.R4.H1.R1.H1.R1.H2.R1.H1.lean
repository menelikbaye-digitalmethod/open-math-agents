import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1_H2_R1
import Mathlib


/-! A partial-factorization primality certificate for the repeated-11 branch. -/

namespace Erdos1052Pocklington

private theorem full_multiplicity_of_order {m o q : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hD : o ∣ m) (hO : ¬ o ∣ m/q) :
    m.factorization q = o.factorization q := by
  obtain ⟨t, rfl⟩ := hD
  have ho : o ≠ 0 := fun hz => hm (by rw [hz, zero_mul])
  have ht : t ≠ 0 := fun hz => hm (by rw [hz, mul_zero])
  rw [Nat.factorization_mul ho ht, Finsupp.coe_add, Pi.add_apply]
  have hNo : ¬ q ∣ t := by
    intro hqt
    obtain ⟨v, hv⟩ := hqt
    apply hO
    refine ⟨v, ?_⟩
    rw [hv, Nat.mul_left_comm o q]
    exact Nat.mul_div_cancel_left _ hq.pos
  rw [Nat.factorization_eq_zero_of_not_dvd hNo, add_zero]

/-- Pocklington's criterion. Only a divisor of n-1 greater than the square
root is needed. Each witnessing power minus one is a unit modulo n. -/
theorem prime_of_large_factor {n F : ℕ} (hn : 2 ≤ n) (hF : F ∣ n-1)
    (hBig : n < F^2)
    (hCert : ∀ q, q.Prime → q ∣ F → ∃ a : ZMod n,
      a^(n-1) = 1 ∧ IsUnit (a^((n-1)/q)-1)) :
    n.Prime := by
  by_contra hComposite
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  let f : ZMod n →+* ZMod p := ZMod.castHom (Nat.minFac_dvd n) (ZMod p)
  have hSq : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hComposite
  have hm : n-1 ≠ 0 := by omega
  have hp0 : p-1 ≠ 0 := by have := hp.two_le; omega
  have hF0 : F ≠ 0 := fun hz => hm (by simpa [hz] using hF)
  have hFV := (Nat.factorization_le_iff_dvd hF0 hm).mpr hF
  have hFD : F ∣ p-1 := by
    apply (Nat.factorization_le_iff_dvd hF0 hp0).mp
    intro q
    by_cases hz : F.factorization q = 0
    · omega
    have hq : q.Prime := by
      by_contra hNot
      exact hz (Nat.factorization_eq_zero_of_not_prime _ hNot)
    obtain ⟨a, hOne, hUnit⟩ := hCert q hq (Nat.dvd_of_factorization_pos hz)
    have hOne' : (f a)^(n-1) = 1 := by simpa only [map_pow, map_one] using congrArg f hOne
    have hNe : f a ≠ 0 := by
      intro hZero
      rw [hZero, zero_pow hm] at hOne'
      exact zero_ne_one hOne'
    have hNotOne : (f a)^((n-1)/q) ≠ 1 := by
      intro he
      apply (hUnit.map f).ne_zero
      simp only [map_sub, map_pow, map_one, he, sub_self]
    let o := orderOf (f a)
    have hoD : o ∣ n-1 := orderOf_dvd_iff_pow_eq_one.mpr hOne'
    have hoN : ¬ o ∣ (n-1)/q := fun hd =>
      hNotOne (orderOf_dvd_iff_pow_eq_one.mp hd)
    have hoP : o ∣ p-1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hNe)
    have hoNZ : o ≠ 0 := fun hZero => hm (by simpa [hZero] using hoD)
    have hEq := full_multiplicity_of_order hm hq hoD hoN
    have hPV := (Nat.factorization_le_iff_dvd hoNZ hp0).mpr hoP
    change F.factorization q ≤ (p-1).factorization q
    exact (hFV q).trans (hEq ▸ hPV q)
  have hSize := (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hFD).trans (Nat.sub_le p 1)
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left hSize 2).trans hSq)) hBig

/-- List form of a partial certificate, with one base for all certified factors. -/
theorem prime_from_partial_factor_list {n : ℕ} (a : ZMod n) (fac : List (ℕ × ℕ))
    (hn : 2 ≤ n)
    (hD : (fac.map (fun q => q.1 ^ q.2)).prod ∣ n-1)
    (hSquare : n < ((fac.map (fun q => q.1 ^ q.2)).prod)^2)
    (hPrime : ∀ q ∈ fac, q.1.Prime)
    (hOne : a^(n-1) = 1)
    (hUnit : ∀ q ∈ fac, IsUnit (a^((n-1)/q.1)-1)) : n.Prime := by
  refine prime_of_large_factor hn hD hSquare ?_
  intro q hq hDiv
  obtain ⟨z, hz, hDvd⟩ := (Prime.dvd_prod_iff hq.prime).mp hDiv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
  have hEq := (Nat.prime_dvd_prime_iff_eq hq (hPrime r hr)).mp (hq.dvd_of_dvd_pow hDvd)
  exact ⟨a, hOne, hEq.symm ▸ hUnit r hr⟩

/-- Witness unit test expressed through an ordinary integer residue. -/
theorem unit_of_coprime_residue {n a k r : ℕ}
    (hCast : (a : ZMod n)^k = (r : ZMod n))
    (hr : 0 < r) (hR : (r-1).Coprime n) :
    IsUnit ((a : ZMod n)^k-1) := by
  rw [hCast]
  simpa only [Nat.cast_sub (show 1 ≤ r from hr), Nat.cast_one] using
    (ZMod.isUnit_iff_coprime _ _).mpr hR



/-- Repeated squaring with reduction after each multiplication. -/
def modularPow (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % n
  | bits+1, exponent =>
    let lower := modularPow n a bits (exponent/2)
    let square := (lower*lower) % n
    if exponent % 2 = 0 then square else (square*a) % n

theorem cast_modularPow (n a bits exponent : ℕ) (h : exponent < 2^bits) :
    (modularPow n a bits exponent : ZMod n) = (a : ZMod n)^exponent := by
  induction bits generalizing exponent with
  | zero =>
    have h0 : exponent = 0 := by simpa using h
    subst exponent
    simp [modularPow, ZMod.natCast_mod]
  | succ bits ih =>
    have hHalf : exponent/2 < 2^bits := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by simpa only [pow_succ] using h)
    have hLower := ih _ hHalf
    have hExp : (a : ZMod n)^exponent =
        ((a : ZMod n)^(exponent/2))^2 * (a : ZMod n)^(exponent%2) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      simpa only [Nat.mul_comm] using (Nat.div_add_mod exponent 2).symm
    rw [hExp]
    by_cases hEven : exponent%2 = 0
    · simp only [modularPow, hEven, if_true, ZMod.natCast_mod, Nat.cast_mul,
        hLower, pow_zero, mul_one, pow_two]
    · have hOdd : exponent%2 = 1 := by
        have := Nat.mod_lt exponent (by decide : 0 < 2)
        omega
      simp only [modularPow, hOdd, one_ne_zero, if_false, ZMod.natCast_mod,
        Nat.cast_mul, hLower, pow_one, pow_two]

theorem pow_eq_of_modularPow {n a bits exponent residue : ℕ} (h : exponent < 2^bits)
    (hr : modularPow n a bits exponent = residue) :
    (a : ZMod n)^exponent = (residue : ZMod n) := by
  rw [← cast_modularPow n a bits exponent h, hr]



end Erdos1052Pocklington

namespace Erdos1052Class409

open Erdos1052Pocklington

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_2215559895519021440219 : Nat.Prime 2215559895519021440219 := by
  refine prime_from_partial_factor_list (2 : ZMod 2215559895519021440219) [(2216611, 1), (4643593, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · norm_num
    · norm_num
  · simpa using (pow_eq_of_modularPow (n := 2215559895519021440219) (a := 2) (bits := 71)
      (exponent := 2215559895519021440218) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have residue := pow_eq_of_modularPow (n := 2215559895519021440219) (a := 2) (bits := 71)
        (exponent := 999525805619038) (residue := 2061247776838817749616)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)
    · have residue := pow_eq_of_modularPow (n := 2215559895519021440219) (a := 2) (bits := 71)
        (exponent := 477121895807626) (residue := 1743328227015456420489)
        (by decide +kernel) (by decide +kernel)
      exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_15693914088789197333748406063 : Nat.Prime 15693914088789197333748406063 := by
  refine prime_from_partial_factor_list (2 : ZMod 15693914088789197333748406063) [(2215559895519021440219, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_2215559895519021440219
  · simpa using (pow_eq_of_modularPow (n := 15693914088789197333748406063) (a := 2) (bits := 94)
      (exponent := 15693914088789197333748406062) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 15693914088789197333748406063) (a := 2) (bits := 94)
      (exponent := 7083498) (residue := 2282427867189564080443373415)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_62775656355156789334993624253 : Nat.Prime 62775656355156789334993624253 := by
  refine prime_from_partial_factor_list (2 : ZMod 62775656355156789334993624253) [(15693914088789197333748406063, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_15693914088789197333748406063
  · simpa using (pow_eq_of_modularPow (n := 62775656355156789334993624253) (a := 2) (bits := 96)
      (exponent := 62775656355156789334993624252) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 62775656355156789334993624253) (a := 2) (bits := 96)
      (exponent := 4) (residue := 16)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem prime_18791937710720575305760721588966789412396307 : Nat.Prime 18791937710720575305760721588966789412396307 := by
  refine prime_from_partial_factor_list (3 : ZMod 18791937710720575305760721588966789412396307) [(62775656355156789334993624253, 1)] ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · decide +kernel
  · decide +kernel
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    exact prime_62775656355156789334993624253
  · simpa using (pow_eq_of_modularPow (n := 18791937710720575305760721588966789412396307) (a := 3) (bits := 144)
      (exponent := 18791937710720575305760721588966789412396306) (residue := 1) (by decide +kernel) (by decide +kernel))
  · intro pair hp
    have hp' := List.mem_singleton.mp hp
    subst pair
    have residue := pow_eq_of_modularPow (n := 18791937710720575305760721588966789412396307) (a := 3) (bits := 144)
      (exponent := 299350716532602) (residue := 12542012648208481620567780427268405145354770)
      (by decide +kernel) (by decide +kernel)
    exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)

end Erdos1052Class409


/- A 144-bit prime gives a collision in every odd multiple of 409. -/

namespace Erdos1052Class409

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

theorem collision409 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^11*(∏ p ∈ P, p)) : a % 818 ≠ 409 := by
  intro exponent
  let q : ℕ := 18791937710720575305760721588966789412396307
  have qp : q.Prime := prime_18791937710720575305760721588966789412396307
  have qd : q ∣ 2^409 + 1 := by decide +kernel
  have center : a % (2 * 409) = 409 := exponent
  have seed : 2^409 + 1 ∣ 2^a + 1 := by
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have core : ∀ c, c.Prime → c ∣ 3^11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, uniq, _, _, _, _, _⟩ := facts hP core balance
  have qr := root q qp (by decide +kernel) (by decide +kernel) (qd.trans seed)
  have h29 := child 29 (by norm_num) (by decide) (by decide) q qr (by decide +kernel)
  have h418303 := child 418303 (by norm_num) (by decide) (by decide) q qr (by decide +kernel)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 418303 h418303 (by decide +kernel)
  have conflict := uniq 5 (by norm_num) (by decide) (by decide)
    29 h29 19 h19 (by decide) (by decide)
  omega

theorem unitary_exponent_avoids_409 {n : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (eleven : n.factorization 3 = 11) :
    padicValNat 2 n % 818 ≠ 409 := by
  have nz : n ≠ 0 := perfect.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr other2 other3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have bound : ¬ 2 ≤ n.factorization r := fun h =>
      other3 ((repeated r).mp ⟨prime, other2, (prime.pow_dvd_iff_le_factorization nz).mpr h⟩)
    omega
  have three : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have memThree : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, three, nz⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one perfect memThree (by decide) simple
  rw [eleven, Nat.factorization_def n Nat.prime_two] at balance
  exact collision409 primes balance

end Erdos1052Class409


-- Credit: @CataP97
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hUnique hThree _ _ _ center _ _ _ _ _
  exact (Erdos1052Class409.unitary_exponent_avoids_409 hn hUnique hThree center).elim
