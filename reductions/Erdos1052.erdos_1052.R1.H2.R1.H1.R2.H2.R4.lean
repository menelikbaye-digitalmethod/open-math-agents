import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity

/-!
# Bounding the two exponents after a prime-square test

Given finitely many pairs (base, offset), every positive-step progression of
exponent starts contains a subprogression on which each shifted power plus one
has a fixed, distinct, arbitrarily large prime divisor to any prescribed order.
The unitary-perfect application forces arbitrarily many repeated prime factors
of a putative completion by restricting the exponent of a single prime.
For the fixed repeated odd prime z, the squares dividing
(2^a+1)(z^e+1) must be supported on the bounded set of repeated primes of n.
Every progression contains a recurring subprogression of starts of arbitrarily
long blocks excluded by this test, on either exponent axis. The open obligations
bound a on fixed e-fibers and preclude simultaneous escape of a and e.
The underlying component product is from the merged Erdős 1052 reduction R1.
-/

namespace Erdos1052.PowerPatterns

/-- For any multiplicity and cutoff, some odd index multiplier coprime to r has a prime-power witness. -/
private theorem power_witness (b s r B k : ℕ) (hb : 1 < b) (hr : Odd r) :
    ∃ q v : ℕ, B < q ∧ q.Prime ∧ Odd q ∧ Odd v ∧ v.Coprime r ∧
      q ^ k ∣ b ^ (2 ^ s * v) + 1 := by
  let A := b ^ (2 ^ s)
  let K := B + r + 2
  let T := (A + 1) * K
  let u := 2 * T.factorial + 1
  have hA : 1 < A := one_lt_pow₀ hb (by positivity)
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hT : K ≤ T := by dsimp [T]; nlinarith
  have hu : 1 < u := by have := Nat.factorial_pos T; dsimp [u]; omega
  have huodd : Odd u := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := huodd.nat_add_dvd_pow_add_pow A 1
  simp only [one_pow] at hc
  have hAgrow : A < A ^ u := by
    simpa using (Nat.pow_lt_pow_right hA hu : A ^ 1 < A ^ u)
  have hc1 : c ≠ 1 := by rintro rfl; simp at hc; omega
  obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd hc1
  have hqbig : K < q := by
    by_contra! hsmall
    have hfull : (A + 1) * q ∣ A ^ u + 1 := hc ▸ Nat.mul_dvd_mul_left _ hqc
    have hqdiv : q ∣ A ^ u + 1 := (dvd_mul_left _ _).trans hfull
    have hqA : ¬ q ∣ A := by
      intro h
      have hpower : q ∣ A ^ u := h.trans (dvd_pow_self _ (by omega))
      exact hq.not_dvd_one ((Nat.dvd_add_iff_right hpower).mpr hqdiv)
    have hcop : A.Coprime ((A + 1) * q) := Nat.coprime_mul_iff_right.mpr
      ⟨by simp, (hq.coprime_iff_not_dvd.mpr hqA).symm⟩
    have hbound : ((A + 1) * q).totient ≤ T :=
      (Nat.totient_le _).trans (Nat.mul_le_mul_left _ hsmall)
    obtain ⟨z, hz⟩ := Nat.dvd_factorial
      (Nat.totient_pos.mpr (Nat.mul_pos (by omega) hq.pos)) hbound
    have hpow : A ^ (2 * T.factorial) ≡ 1 [MOD (A + 1) * q] := by
      rw [hz, show 2 * (((A + 1) * q).totient * z) = ((A + 1) * q).totient * (2 * z) by ring,
        pow_mul]
      simpa using (Nat.ModEq.pow_totient hcop).pow (2 * z)
    have hcong : A ^ u + 1 ≡ A + 1 [MOD (A + 1) * q] := by
      simpa only [u, pow_succ, one_mul] using (hpow.mul_right A).add_right 1
    have hbad : (A + 1) * q ∣ A + 1 :=
      Nat.modEq_zero_iff_dvd.mp (hcong.symm.trans <| Nat.modEq_zero_iff_dvd.mpr hfull)
    have := Nat.le_of_dvd (by omega : 0 < A + 1) hbad
    have := hq.two_le
    nlinarith
  have hqodd := hq.odd_of_ne_two (by omega)
  have hrpos := hr.pos
  have hrle : r ≤ T := by dsimp [K] at hT; omega
  have hrD : r ∣ 2 * T.factorial := (Nat.dvd_factorial hrpos hrle).trans (dvd_mul_left _ _)
  have hur : u.Coprime r := by
    have hres : u ≡ 1 [MOD r] := by
      simpa [u] using (Nat.modEq_zero_iff_dvd.mpr hrD).add_right 1
    simpa using hres.gcd_eq
  have hqr : q.Coprime r := hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hrpos (by dsimp [K] at hqbig; omega))
  have hd : q ∣ A ^ u + 1 := hqc.trans (hc ▸ dvd_mul_left _ _)
  have hnd : ¬ q ∣ A ^ u := by
    intro h
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd)
  let : Fact q.Prime := ⟨hq⟩
  have hqKodd : Odd (q ^ (k - 1)) := hqodd.pow
  have hval := padicValNat.pow_add_pow (p := q) (x := A ^ u) (y := 1)
    hqodd hd hnd hqKodd
  simp only [one_pow, padicValNat.prime_pow] at hval
  have hval1 := one_le_padicValNat_of_dvd (by positivity : A ^ u + 1 ≠ 0) hd
  have hsq : q ^ k ∣ (A ^ u) ^ (q ^ (k - 1)) + 1 :=
    (Nat.pow_dvd_iff_le_padicValNat (by omega : q ≠ 1) (by positivity)).mpr (by omega)
  exact ⟨q, u * q ^ (k - 1), by dsimp [K] at hqbig; omega, hq, hqodd, huodd.mul hqKodd,
    Nat.coprime_mul_iff_left.mpr ⟨hur, hqr.pow_left _⟩, by simpa only [A, pow_mul] using hsq⟩

private theorem refine_power (a m x c B K : ℕ) (hm : 0 < m) (hx : 1 < x) :
    ∃ t u q : ℕ, 0 < t ∧ 0 < u ∧ B < q ∧ q.Prime ∧
      ∀ k : ℕ, q ^ K ∣ x ^ (a + (t + k * u) * m + c) + 1 := by
  let E := a + c + m
  have he : 0 < E := by dsimp [E]; omega
  obtain ⟨s, z, oddZ, hz⟩ := Nat.exists_eq_two_pow_mul_odd he.ne'
  obtain ⟨j, r, oddR, hr⟩ := Nat.exists_eq_two_pow_mul_odd (by positivity : 2 * m ≠ 0)
  obtain ⟨q, v, hq, prime, _, oddV, copR, factor⟩ := power_witness x s r B K hx oddR
  have cop : v.Coprime (2 * m) := hr ▸ Nat.coprime_mul_iff_right.mpr
    ⟨oddV.coprime_two_right.pow_right j, copR⟩
  obtain ⟨w, hwv, hwm⟩ := Nat.chineseRemainder cop 0 1
  have oddW : Odd w := Nat.odd_iff.mpr (hwm.of_dvd (dvd_mul_right 2 m))
  obtain ⟨h, hwh⟩ := Nat.modEq_zero_iff_dvd.mp hwv
  have oddH : Odd h := Nat.Odd.of_mul_right (hwh ▸ oddW)
  have hwpos : 0 < w := by obtain ⟨i, hi⟩ := oddW; omega
  let b := E * w
  have hEb : E ≤ b := Nat.le_mul_of_pos_right E hwpos
  have hbase : a + c < b := by dsimp [E] at hEb; omega
  have hbmod : b ≡ a + c [MOD m] := by
    have hw := (hwm.of_dvd (dvd_mul_left m 2)).mul_left E
    have hEmod : E ≡ a + c [MOD m] := Nat.add_modEq_left_iff.mpr dvd_rfl
    exact (by simpa only [b, mul_one] using hw : b ≡ E [MOD m]).trans hEmod
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add hbase.le).mp hbmod.symm
  have htpos : 0 < t := by by_contra! h; simp [show t = 0 by omega] at ht; omega
  have hb : 0 < b := by omega
  refine ⟨t, 2 * b, q, htpos, by positivity, hq, prime, ?_⟩
  intro k
  have eqn : a + (t + k * (2 * b)) * m + c =
      (2 ^ s * v) * (z * h * (2 * (k * m) + 1)) := calc
    _ = b * (2 * (k * m) + 1) := by rw [ht]; ring
    _ = _ := by dsimp only [b]; rw [hz, hwh]; ring
  have oddK : Odd (2 * (k * m) + 1) := ⟨k * m, rfl⟩
  rw [eqn, pow_mul]
  exact factor.trans (by simpa only [one_pow] using
    Odd.nat_add_dvd_pow_add_pow (x ^ (2 ^ s * v)) 1 ((oddZ.mul oddH).mul oddK))

/-- Force any prescribed number of distinct large prime squares on a single track. -/
private theorem repeated_squares (p count a m B : ℕ) (hp : p.Prime) (hm : 0 < m) :
    ∃ i v : ℕ, 0 < i ∧ 0 < v ∧ ∃ Q : Finset ℕ, Q.card = count ∧
      ∀ q ∈ Q, B < q ∧ q.Prime ∧ ∀ k : ℕ, q^2 ∣ p^(a+i*m+k*(v*m))+1 := by
  induction count generalizing a m B with
  | zero => exact ⟨1,1,by decide,by decide,∅,rfl,by simp⟩
  | succ count ih =>
    obtain ⟨i,v,q,hi,hv,hB,hq,hpow⟩ := refine_power a m p 0 B 2 hm hp.one_lt
    obtain ⟨t,u,ht,hu,Q,hc,hQ⟩ := ih (a+i*m) (v*m) q (Nat.mul_pos hv hm)
    have hnot : q ∉ Q := fun h => (lt_irrefl q) (hQ q h).1
    refine ⟨i+t*v,u*v,by omega,Nat.mul_pos hu hv,insert q Q,by simp [hnot,hc],?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with h | h
    · subst s
      refine ⟨hB,hq,fun k => ?_⟩
      convert hpow (t+k*u) using 3; ring
    · obtain ⟨hh,hp',hpw⟩ := hQ s h
      refine ⟨hB.trans hh,hp',fun k => ?_⟩
      convert hpw k using 3; ring

private theorem square_mem {q v : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hv : 0 < v)
    (h : q^2 ∣ v) : q ∈ (v.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ v) := by
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hq,(dvd_pow_self q (by decide : 2 ≠ 0)).trans h,hv.ne'⟩,h2,h⟩

private theorem square_mono {v w : ℕ} (h : v ∣ w) (hw : 0 < w) :
    (v.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ v) ⊆ (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w) := by
  intro q hq
  obtain ⟨hp,hne,hv⟩ := Finset.mem_filter.mp hq
  exact square_mem (Nat.prime_of_mem_primeFactors hp) hne hw (hv.trans h)

private theorem budget_of_perfect {n K z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 0 < n.factorization 2)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hK : S.card ≤ K) (hz : z ∈ S) :
    (let w : ℕ := (2^(n.factorization 2) + 1) * (z^(n.factorization z) + 1);
      (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card ≤ K) := by
  obtain ⟨hpz,hz2,hzz⟩ := (hS z).mp hz
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,(Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr ha,hn.2.ne'⟩
  have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hpz,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans hzz,hn.2.ne'⟩
  have hprod := Finset.prod_dvd_prod_of_subset ({2,z} : Finset ℕ) n.primeFactors
    (fun p => 1+p^n.factorization p) (Finset.insert_subset htwo (Finset.singleton_subset_iff.mpr hzmem))
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hprod
  simp only [Finset.prod_insert (by simpa using Ne.symm hz2 : 2 ∉ ({z} : Finset ℕ)),
    Finset.prod_singleton] at hprod
  apply LE.le.trans (Finset.card_le_card ?_) hK
  apply Finset.insert_subset hz
  intro q hq
  obtain ⟨hqp,hq2,hqpow⟩ := Finset.mem_filter.mp hq
  have hprime := Nat.prime_of_mem_primeFactors hqp
  apply (hS q).mpr
  refine ⟨hprime,hq2,((hprime.odd_of_ne_two hq2).coprime_two_right.pow_left 2).dvd_of_dvd_mul_left ?_⟩
  exact hqpow.trans (by simpa only [Nat.add_comm 1] using hprod)

/-- On a subprogression, every one of the given exponent offsets forces more
than K distinct repeated odd primes. Offsets and input period are independent. -/
private theorem periodic_obstructions (p K : ℕ) (hp : p.Prime) (offsets : List ℕ)
    (a m : ℕ) (hm : 0 < m) :
    ∃ t u : ℕ, 0 < t ∧ 0 < u ∧ ∀ j ∈ offsets, ∀ k : ℕ,
      K < ((let w : ℕ := p^(a+t*m+k*(u*m)+j)+1; w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card := by
  induction offsets generalizing a m with
  | nil => exact ⟨1,1,by decide,by decide,by simp⟩
  | cons b l ih =>
    obtain ⟨i,v,hi,hv,Q,hcard,hQ⟩ := repeated_squares p (K+1) (a+b) m 2 hp hm
    obtain ⟨t,u,ht,hu,hl⟩ := ih (a+i*m) (v*m) (Nat.mul_pos hv hm)
    refine ⟨i+t*v,u*v,by omega,Nat.mul_pos hu hv,?_⟩
    intro j hj k
    rcases List.mem_cons.mp hj with hbj | hj
    · subst j
      have sub : Q ⊆ (let w : ℕ := p^(a+(i+t*v)*m+k*(u*v*m)+b)+1; w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w) := by
        intro q hq
        obtain ⟨hlarge,hprime,hpow⟩ := hQ q hq
        apply square_mem hprime (by omega) (by positivity)
        convert hpow (t+k*u) using 3; ring
      have := Finset.card_le_card sub
      omega
    · have hstart : a+(i+t*v)*m+k*(u*v*m)+j = a+i*m+t*(v*m)+k*(u*(v*m))+j := by ring
      rw [hstart]
      exact hl j hj k

/-- For every input progression and block length, periodically recurring blocks
of that length are impossible for the exponent on either axis, uniformly in
the other exponent. This is an unconditional statement about the numeric test. -/
theorem jointBudget_block_gaps (K z a m L : ℕ) (hz : z.Prime) (hm : 0 < m) :
    ∃ t₂ u₂ tz uz : ℕ, 0 < t₂ ∧ 0 < u₂ ∧ 0 < tz ∧ 0 < uz ∧
      ∀ k j : ℕ, j < L → ∀ b : ℕ,
        ¬ (let w : ℕ := (2^(a + (t₂ + k*u₂+j)*m) + 1) * (z^b + 1);
      (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card ≤ K) ∧
        ¬ (let w : ℕ := (2^b + 1) * (z^(a + (tz + k*uz+j)*m) + 1);
      (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card ≤ K) := by
  let offsets := (List.range L).map fun j => j*m
  obtain ⟨t₂,u₂,h₂,hu₂,hLeft⟩ := periodic_obstructions 2 K Nat.prime_two offsets a m hm
  obtain ⟨tz,uz,hz',huz,hRight⟩ := periodic_obstructions z K hz offsets a m hm
  refine ⟨t₂,u₂,tz,uz,h₂,hu₂,hz',huz,?_⟩
  intro k j hj b
  have hj' : j*m ∈ offsets := List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  constructor
  · intro h
    have hl := hLeft _ hj' k
    have sub := square_mono (v := 2^(a+(t₂+k*u₂+j)*m)+1) (Nat.dvd_mul_right _ (z^b+1)) (by positivity)
    have hc := Finset.card_le_card (sub.trans (Finset.subset_insert z _))
    have eq : a + (t₂+k*u₂+j)*m = a+t₂*m+k*(u₂*m)+j*m := by ring
    rw [eq] at hc h
    exact hl.not_ge (hc.trans h)
  · intro h
    have hr := hRight _ hj' k
    have sub := square_mono (v := z^(a+(tz+k*uz+j)*m)+1) (Nat.dvd_mul_left _ (2^b+1)) (by positivity)
    have hc := Finset.card_le_card (sub.trans (Finset.subset_insert z _))
    have eq : a + (tz+k*uz+j)*m = a+tz*m+k*(uz*m)+j*m := by ring
    rw [eq] at hc h
    exact hr.not_ge (hc.trans h)

end Erdos1052.PowerPatterns

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4

open Erdos1052.PowerPatterns

/-- On each fixed z-exponent fiber, bound the 2-exponent among surviving pairs. -/
def H1 : Prop := ∀ K z e : ℕ, ∃ A : ℕ, ∀ a : ℕ, (let w : ℕ := (2^a + 1) * (z^e + 1);
      (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card ≤ K) →
  (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    S.card ≤ K ∧ z ∈ S ∧ n.factorization 2 = a ∧ n.factorization z = e) → a ≤ A

/-- Exclude simultaneous escape of both exponents among surviving pairs. -/
def H2 : Prop := ∀ K z : ℕ, ∃ M : ℕ, ∀ a e : ℕ, (let w : ℕ := (2^a + 1) * (z^e + 1);
      (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card ≤ K) →
  (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    S.card ≤ K ∧ z ∈ S ∧ n.factorization 2 = a ∧ n.factorization z = e) → min a e ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2.H2 := by
  classical
  intro hfixed hcross K z
  obtain ⟨M,hM⟩ := hcross K z
  choose bound hbound using hfixed K z
  refine ⟨max M ((Finset.range (M+1)).sup bound),?_⟩
  intro n hn hs S hS hbad hK hz
  rw [← Nat.factorization_def n Nat.prime_two]
  by_cases ha : 0 < n.factorization 2
  · have hb := Erdos1052.PowerPatterns.budget_of_perfect hn ha hS hK hz
    have hr : (∃ m : ℕ, Erdos1052.IsUnitaryPerfect m ∧ ¬ Squarefree (m / 2 ^ padicValNat 2 m) ∧
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ m) ∧
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    S.card ≤ K ∧ z ∈ S ∧ m.factorization 2 = n.factorization 2 ∧ m.factorization z = n.factorization z) :=
      ⟨n,hn,hs,S,hS,hbad,hK,hz,rfl,rfl⟩
    rcases min_le_iff.mp (hM _ _ hb hr) with h | h
    · exact h.trans (le_max_left ..)
    · exact ((hbound _ _ hb hr).trans (Finset.le_sup
        (s := Finset.range (M+1)) (f := bound) (Finset.mem_range.mpr (by omega)))).trans
          (le_max_right ..)
  · omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4
