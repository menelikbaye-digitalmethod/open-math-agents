import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
For p congruent to 1 modulo 3, the first quotient (2^p+1)/3 always has a
prime divisor r congruent to 3 modulo 8. Its order for -2 is exactly p.
If p divides the odd exponent of 2 in a unitary perfect number with a single
factor of 3, then r is repeated or (r+1)/4 contains a repeated prime
congruent to 2 modulo 3.

At level j, every prime dividing (2^(p^(j+1))+1)/(2^(p^j)+1) has order
exactly p^(j+1). A level with no connection to repeated primes must consist
entirely of simple primes congruent to 1 modulo 24. Such a level is
squarefree. The two hypotheses bound the orders connected to repeated primes
and rule out arbitrarily long uninterrupted runs of these remaining levels
for each fixed p.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_odd dvd_two_mul_of_src cop2 dvd_of_dvd_two_mul fact2_eq fact_pos)

/-- Bound orders of seed primes supported by a repeated prime in at most two steps. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
      (r ∈ S ∨ (r % 8 = 3 ∧ ∃ z ∈ S, z % 3 = 2 ∧ z ∣ (r+1)/4)) →
      ∀ p j : ℕ, p.Prime → p % 3 = 1 → orderOf (-2 : ZMod r) = p ^ (j+1) → p ^ (j+1) ≤ A

/-- For each fixed p and starting index i, a bounded window of attained levels
contains a repeated prime or a prime outside the residue 1 modulo 24. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ i : ℕ, ∃ J : ℕ, i ≤ J ∧
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    p ^ (J+1) ∣ padicValNat 2 n →
      ∃ t : ℕ, i ≤ t ∧ t ≤ J ∧
        ∃ r ∈ ((2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)).primeFactors,
          r ∈ S ∨ r % 24 ≠ 1

lemma odd_seed_residues {r a : ℕ} (hr : r.Prime) (ha : Odd a) (hd : r ∣ 2^a+1) :
    r % 8 = 1 ∨ r % 8 = 3 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have ha0 : a ≠ 0 := by obtain ⟨k, hk⟩ := ha; omega
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
    omega
  have hz : (2 : ZMod r)^a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ r).2 hd
  have he := eq_neg_of_add_eq_zero_left hz
  apply (ZMod.exists_sq_eq_neg_two_iff hr2).1
  refine ⟨2^((a+1)/2), ?_⟩
  have hsum : (a+1)/2 + (a+1)/2 = a+1 := by obtain ⟨k, hk⟩ := ha; omega
  rw [← pow_add, hsum, pow_succ, he]
  ring

lemma seed_factor_three_mod_eight {a Q : ℕ} (ha : Odd a) (hd : Q ∣ 2^a+1)
    (hQ : Q % 8 = 3) : ∃ r : ℕ, r.Prime ∧ r ∣ Q ∧ r % 8 = 3 := by
  by_contra! h
  have hQ0 : Q ≠ 0 := by omega
  have hp (r : ℕ) (hr : r ∈ Q.primeFactorsList) : r % 8 = 1 := by
    obtain ⟨hprime, hdvd⟩ := (Nat.mem_primeFactorsList hQ0).1 hr
    exact (odd_seed_residues hprime ha (hdvd.trans hd)).resolve_right (h r hprime hdvd)
  have prod_one (l : List ℕ) (hall : ∀ r ∈ l, r % 8 = 1) : l.prod % 8 = 1 := by
    induction l with
    | nil => decide
    | cons x l ih =>
      rw [List.prod_cons, Nat.mul_mod, hall x (by simp), ih (fun r hr => hall r (by simp [hr]))]
  have hprod := prod_one Q.primeFactorsList hp
  rw [Nat.prod_primeFactorsList hQ0] at hprod
  omega

lemma first_layer {p : ℕ} (hp : Odd p) (hbig : 3 ≤ p) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (2^p+1)/3 ∧ r % 8 = 3 := by
  have hd : 3 ∣ 2^p+1 := by simpa using hp.nat_add_dvd_pow_add_pow 2 1
  have h8 : 8 ∣ 2^p := pow_dvd_pow 2 hbig
  obtain ⟨Q, he⟩ := hd
  have hQ : Q % 8 = 3 := by omega
  have hdiv : Q ∣ 2^p+1 := he ▸ dvd_mul_left Q 3
  have h := seed_factor_three_mod_eight hp hdiv hQ
  rwa [show (2^p+1)/3 = Q by omega]

/-- Each prime in the quotient is new at this level and occurs in n when the layer is attained. -/
lemma layer_prime {n p r t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (hp : p.Prime) (hp3 : p % 3 = 1)
    (hd : p ^ (t+1) ∣ padicValNat 2 n)
    (hrQ : r ∈ ((2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)).primeFactors) :
    r ≠ 3 ∧ r ∈ (2^padicValNat 2 n+1).primeFactors ∧ r ∈ n.primeFactors ∧
      orderOf (-2 : ZMod r) = p ^ (t+1) := by
  have hpo := hp.odd_of_ne_two (by omega)
  let z := 2 ^ (p ^ t)
  obtain ⟨Q, he, hcon⟩ := exists_quot_mod (z := z) hpo
  have hnum : 2 ^ (p ^ (t+1)) + 1 = (z+1)*Q := by
    rw [pow_succ, pow_mul, add_comm]
    exact he
  have hprime := Nat.prime_of_mem_primeFactors hrQ
  have hrdiv := Nat.dvd_of_mem_primeFactors hrQ
  change r ∣ (2 ^ (p ^ (t+1)) + 1)/(z+1) at hrdiv
  rw [hnum, Nat.mul_div_cancel_left Q (Nat.succ_pos z)] at hrdiv
  have hlarge : r ∣ 2 ^ (p ^ (t+1)) + 1 := hnum ▸ dvd_mul_of_dvd_right hrdiv (z+1)
  have hsmall : ¬ r ∣ z+1 := by
    intro hz
    have hmod : Q ≡ p [MOD z+1] := hcon
    have hrp : r ∣ p := ((hmod.of_dvd hz).dvd_iff dvd_rfl).mp hrdiv
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hprime hp).1 hrp
    let _ : Fact r.Prime := ⟨hprime⟩
    have hzmod := (ZMod.natCast_eq_zero_iff _ r).2 hz
    change ((2 ^ (r ^ t) + 1 : ℕ) : ZMod r) = 0 at hzmod
    push_cast at hzmod
    rw [ZMod.pow_card_pow] at hzmod
    have hr3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).1 (by norm_num at hzmod ⊢; exact hzmod)
    have := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).1 hr3
    omega
  have hthree : 3 ∣ z+1 := by
    simpa [z] using (hpo.pow (n := t)).nat_add_dvd_pow_add_pow 2 1
  have hr3 : r ≠ 3 := fun e => hsmall (e ▸ hthree)
  have hroot : r ∣ 2 ^ padicValNat 2 n + 1 := by
    obtain ⟨v, hv⟩ := hd
    have hvodd := (Nat.odd_mul.mp (hv ▸ ha)).2
    have hx := hvodd.nat_add_dvd_pow_add_pow (2 ^ (p ^ (t+1))) 1
    rw [one_pow, ← pow_mul, ← hv] at hx
    exact hlarge.trans hx
  have h8 := odd_seed_residues hprime ha hroot
  have hr2 : r ≠ 2 := by omega
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hrn : r ∣ n := dvd_of_dvd_two_mul (cop2 hprime hr2)
    (dvd_two_mul_of_src hn htwo (by rwa [fact2_eq, add_comm]))
  refine ⟨hr3, Nat.mem_primeFactors.mpr ⟨hprime,hroot,by positivity⟩,
    Nat.mem_primeFactors.mpr ⟨hprime,hrn,hn.2.ne'⟩, ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime_pow
  · rw [(hpo.pow : Odd (p ^ t)).neg_pow]
    intro hh
    apply hsmall
    apply (ZMod.natCast_eq_zero_iff _ r).1
    change ((2 ^ (p ^ t) + 1 : ℕ) : ZMod r) = 0
    push_cast
    linear_combination -hh
  · rw [(hpo.pow : Odd (p ^ (t+1))).neg_pow]
    have hz := (ZMod.natCast_eq_zero_iff _ r).2 hlarge
    push_cast at hz
    linear_combination -hz

/-- A seed prime outside the simple class 1 modulo 24 reaches a repeated prime. -/
lemma layer_support {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 1)
    (hr3 : r ≠ 3) (hrS : r ∈ (2^padicValNat 2 n+1).primeFactors)
    (hrn : r ∈ n.primeFactors) (hex : r ∈ S ∨ r % 24 ≠ 1) :
    r ∈ S ∨ (r % 8 = 3 ∧ ∃ z ∈ S, z % 3 = 2 ∧ z ∣ (r+1)/4) := by
  by_cases hrep : r ∈ S
  · exact Or.inl hrep
  right
  have hprime := Nat.prime_of_mem_primeFactors hrn
  have h8 := odd_seed_residues hprime (Nat.odd_iff.mpr ha) (Nat.dvd_of_mem_primeFactors hrS)
  have hr2 : r ≠ 2 := by omega
  have hfr : n.factorization r = 1 := by
    have hpos := fact_pos hrn
    by_contra hne
    exact hrep ((hS r).2 ⟨hprime, hr2, (hprime.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩)
  have hsimple := (branch_odd hn hS h3 ha).2.1
  have hnot2 := hsimple r hrn hr2 hfr
  have hnot0 : r % 3 ≠ 0 := by
    intro hz
    have := (hprime.dvd_iff_eq (by decide : 3 ≠ 1)).1 (Nat.dvd_iff_mod_eq_zero.2 hz)
    omega
  have h24 := hex.resolve_left hrep
  have h83 : r % 8 = 3 := by omega
  refine ⟨h83, ?_⟩
  obtain ⟨z, hz, hzd, hz3⟩ := exists_prime_mod3 ((r+1)/4) (by omega)
  have hz2 : z ≠ 2 := by rintro rfl; omega
  have hzn : z ∣ n := by
    apply dvd_of_dvd_two_mul (cop2 hz hz2) (dvd_two_mul_of_src hn hrn ?_)
    rw [hfr, pow_one, add_comm]
    exact hzd.trans (Nat.div_dvd_of_dvd (by omega))
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  have hzpos := fact_pos hzpf
  have hzval : n.factorization z ≠ 1 := fun h => hsimple z hzpf hz2 h hz3
  exact ⟨z, (hS z).2 ⟨hz, hz2, (hz.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩, hz3, hzd⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ hgap
  let cutoff (p : ℕ) := if h : p.Prime ∧ p % 3 = 1 then
    Classical.choose (hgap p h.1 h.2 A) else 0
  let J := (Finset.range (A+1)).sup cutoff
  refine ⟨(A+2)^J, ?_⟩
  intro n hn S hS hcard hbad h3 ha p k hp hp3 hd
  have hpo := hp.odd_of_ne_two (by omega)
  have charge {t r : ℕ} (hrt : r ∈ ((2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)).primeFactors)
      (hat : p ^ (t+1) ∣ padicValNat 2 n) (hexc : r ∈ S ∨ r % 24 ≠ 1) : p ^ (t+1) ≤ A := by
    obtain ⟨hr3, hrs, hrn, hord⟩ := layer_prime hn (Nat.odd_iff.mpr ha) hp hp3 hat hrt
    exact hA n hn S hS hcard hbad h3 ha r hrs (layer_support hn hS h3 ha hr3 hrs hrn hexc)
      p t hp hp3 hord
  cases k with
  | zero => simpa using (Nat.one_le_pow J (A+2) (by omega))
  | succ k =>
    have hp2 := hp.two_le
    have hp7 : 3 ≤ p := by omega
    obtain ⟨r, hr, hrd, hr8⟩ := first_layer hpo hp7
    have hge := Nat.pow_le_pow_right (by decide : 0 < 2) hp7
    have hQpos : (2^p+1)/3 ≠ 0 := by norm_num at hge; omega
    have hmem : r ∈ ((2 ^ (p ^ (0+1)) + 1) / (2 ^ (p ^ 0) + 1)).primeFactors := by
      simpa using Nat.mem_primeFactors.mpr ⟨hr, hrd, hQpos⟩
    have hpdiv := (dvd_pow_self p (Nat.succ_ne_zero k)).trans hd
    have hpA : p ≤ A := by
      simpa using charge hmem (by simpa using hpdiv) (Or.inr (by omega))
    have hchosen : cutoff p = Classical.choose (hgap p hp hp3 A) := by simp [cutoff, hp, hp3]
    have window := Classical.choose_spec (hgap p hp hp3 A)
    rw [← hchosen] at window
    have expBound : k+1 ≤ cutoff p := by
      by_contra! h
      have hhigh := (pow_dvd_pow p (by omega : cutoff p + 1 ≤ k+1)).trans hd
      obtain ⟨t, hAt, htJ, s, hst, hex⟩ := window.2 n hn S hS hcard hbad h3 ha hhigh
      have ht := (pow_dvd_pow p (by omega : t+1 ≤ k+1)).trans hd
      have hcap := charge hst ht hex
      have hexp : A < p ^ (t+1) := calc
        A < 2 ^ A := Nat.lt_two_pow_self
        _ ≤ 2 ^ (t+1) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ p ^ (t+1) := Nat.pow_le_pow_left hp2 _
      omega
    have hj : cutoff p ≤ J := Finset.le_sup (Finset.mem_range.mpr (by omega))
    exact (Nat.pow_le_pow_left (by omega : p ≤ A+2) _).trans
      (Nat.pow_le_pow_right (by omega) (expBound.trans hj))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
