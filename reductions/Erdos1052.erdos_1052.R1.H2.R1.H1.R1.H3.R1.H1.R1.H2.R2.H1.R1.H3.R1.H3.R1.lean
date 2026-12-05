import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1

/-!
The phase of the binary exponent forces 17. When its exponent is odd its
shift uses the two available copies of 3, so all other simple primes above
3 are 1 modulo 3. The parent's abundance bound with these restricted prime
lists raises the simple-prime count to 21 or 35, according to whether 17 is
simple or repeated. Those counts also raise the lower binary cutoffs.

The two even phases differ in whether the 17-square shift forces 29. The
binary exponent 12 modulo 24 independently forces 241 or 11 to be repeated.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H3_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1
  (charge_one charge_two)

private theorem component_supply {n p q c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hp : p ∈ n.primeFactors)
    (hd : q^c ∣ p^n.factorization p+1) : q^c ∣ n :=
  (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr (charge_one hn hq hq2 hp hd)

private theorem member_of_positive {n q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (he : 1 ≤ n.factorization q) : q ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_iff_one_le_factorization hn.ne').mpr he,hn.ne'⟩

theorem binary_members {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 8 = 4) :
    2 ∈ n.primeFactors ∧ 17 ∈ n.primeFactors ∧ 1 ≤ n.factorization 17 := by
  have ha' : n.factorization 2 % 8 = 4 := by
    simpa only [Nat.factorization_def _ Nat.prime_two] using ha
  have hn2 := member_of_positive hn.2 Nat.prime_two (by omega : 1 ≤ n.factorization 2)
  have hseed := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=4) (e:=n.factorization 2) ha'
  have hd : 17^1 ∣ 2^n.factorization 2+1 := by
    simpa only [add_comm] using
      (by decide : 17^1 ∣ 1+2^4).trans hseed
  have h17 := charge_one hn (by decide : Nat.Prime 17) (by decide) hn2 hd
  exact ⟨hn2,member_of_positive hn.2 (by decide) h17,h17⟩

theorem simple_seventeen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 8 = 4) (he : n.factorization 17 = 1) :
    (¬17 ∣ padicValNat 2 n / 4) ∧
      ∀ p ∈ n.primeFactors, p≠2 → ¬17 ∣ p^n.factorization p+1 := by
  obtain ⟨h2,_,_⟩ := binary_members hn ha
  have ha' : n.factorization 2 % 8 = 4 := by
    simpa only [Nat.factorization_def _ Nat.prime_two] using ha
  constructor
  · intro hd
    rw [← Nat.factorization_def n Nat.prime_two] at hd
    have hphase : n.factorization 2 % (2*68) = 68 := by omega
    have ht := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=68) (e:=n.factorization 2) hphase
    have hd' : 17^2 ∣ 2^n.factorization 2+1 := by
      simpa only [add_comm] using (by decide : 17^2 ∣ 1+2^68).trans ht
    have hle := charge_one hn (by decide : Nat.Prime 17) (by decide) h2 hd'
    omega
  · intro p hp hp2 hd
    have hseed := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=4) (e:=n.factorization 2) ha'
    have hd2 : 17^1 ∣ 2^n.factorization 2+1 := by
      simpa only [add_comm] using (by decide : 17^1 ∣ 1+2^4).trans hseed
    have hle := charge_two hn (by decide : Nat.Prime 17) (by decide) h2 hp hp2.symm
      hd2 (by simpa only [pow_one] using hd : 17^1 ∣ p^n.factorization p+1)
    omega

theorem odd_seventeen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 8 = 4) (h5 : 2 ≤ n.factorization 5)
    (h27 : ∀ p ∈ n.primeFactors, ¬27∣p^n.factorization p+1)
    (hpair : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p≠q →
      3 ∣ p^n.factorization p+1 → ¬9 ∣ q^n.factorization q+1)
    (he : Odd (n.factorization 17)) :
    (¬3 ∣ n.factorization 17) ∧ Even (n.factorization 5) ∧
      (∀ p ∈ n.primeFactors, p≠17 → ¬3 ∣ p^n.factorization p+1) := by
  obtain ⟨_,h17,_⟩ := binary_members hn ha
  have hm5 := member_of_positive hn.2 (by decide : Nat.Prime 5) (by omega)
  have h9 : 9 ∣ 17^n.factorization 17+1 := (by decide : 9 ∣ 18).trans
    (by simpa only [one_pow] using he.nat_add_dvd_pow_add_pow 17 1)
  have noOther : ∀ p ∈ n.primeFactors, p≠17 → ¬3 ∣ p^n.factorization p+1 := by
    intro p hp hne hd
    exact hpair p hp 17 h17 hne hd h9
  refine ⟨?_,?_,noOther⟩
  · intro hdiv
    have hodd := Nat.odd_iff.mp he
    have hf : n.factorization 17 % (2*3) = 3 := by omega
    have h27' : 27 ∣ 17^n.factorization 17+1 := by
      simpa only [add_comm] using (by decide : 27 ∣ 1+17^3).trans
        (one_add_pow_dvd_of_odd_mul (z:=17) (e0:=3) hf)
    exact h27 17 h17 h27'
  · rcases Nat.even_or_odd (n.factorization 5) with h | h
    · exact h
    · exact (noOther 5 hm5 (by decide) ((by decide : 3 ∣ 6).trans
        (by simpa only [one_pow] using h.nat_add_dvd_pow_add_pow 5 1))).elim

theorem binary_three_phase {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 8 = 4)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (h3 : 3 ∣ padicValNat 2 n / 4) : 241 ∈ S ∨ 11 ∈ S := by
  obtain ⟨h2,_,_⟩ := binary_members hn ha
  rw [← Nat.factorization_def n Nat.prime_two] at ha h3
  have hf : n.factorization 2 % (2*12) = 12 := by omega
  have hd : 241^1 ∣ 2^n.factorization 2+1 := by
    simpa only [add_comm] using (by decide : 241^1 ∣ 1+2^12).trans
      (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=12) hf)
  have h241 := charge_one hn (by norm_num : Nat.Prime 241) (by decide) h2 hd
  by_cases hpow : 2 ≤ n.factorization 241
  · exact Or.inl ((hS _).mpr ⟨by norm_num,by decide,
      (show Nat.Prime 241 by norm_num).pow_dvd_iff_le_factorization hn.2.ne' |>.mpr hpow⟩)
  · right
    have hm := member_of_positive hn.2 (by norm_num : Nat.Prime 241) h241
    have heq : n.factorization 241=1 := by omega
    apply (hS _).mpr
    refine ⟨by decide,by decide,component_supply hn (by decide) (by decide) hm ?_⟩
    rw [heq,pow_one]
    decide

theorem twenty_nine_phase {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 8 = 4) (h5 : 2 ≤ n.factorization 5)
    (hpair : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p≠q →
      3 ∣ p^n.factorization p+1 → ¬9 ∣ q^n.factorization q+1)
    (he : n.factorization 17 % 4 = 2) :
    29 ∣ n ∧ (n.factorization 29=1 → n.factorization 5 % 6 ≠ 3) := by
  obtain ⟨_,h17,_⟩ := binary_members hn ha
  have hdiv : 29^1 ∣ 17^n.factorization 17+1 := by
    simpa only [add_comm] using (by decide : 29^1 ∣ 1+17^2).trans
      (one_add_pow_dvd_of_odd_mul (z:=17) (e0:=2) he)
  have hdn : 29 ∣ n := by
    simpa only [pow_one] using component_supply hn (by decide : Nat.Prime 29) (by decide) h17 hdiv
  refine ⟨hdn,?_⟩
  intro hsimple hphase
  have hm29 := Nat.mem_primeFactors.mpr ⟨by decide,hdn,hn.2.ne'⟩
  have hm5 := member_of_positive hn.2 (by decide : Nat.Prime 5) (by omega)
  have h3 : 3 ∣ 29^n.factorization 29+1 := by
    rw [hsimple,pow_one]
    decide
  have h9 : 9 ∣ 5^n.factorization 5+1 := by
    simpa only [add_comm] using (by decide : 9 ∣ 1+5^3).trans
      (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=3) hphase)
  exact hpair 29 hm29 5 hm5 (by decide) h3 h9

private theorem not_three_dvd_even_shift {z e : ℕ} (hz : z ≡ 2 [MOD 3]) (he : Even e) :
    ¬ 3 ∣ z^e+1 := by
  obtain ⟨k,hk⟩ := he
  have hk' : e = 2*k := by omega
  have hp : z^2 ≡ 1 [MOD 3] := (hz.pow 2).trans (by decide)
  have hs : z^e+1 ≡ 2 [MOD 3] := by
    rw [hk',pow_mul]
    simpa only [one_pow] using (hp.pow k).add (Nat.ModEq.refl 1)
  intro hd
  unfold Nat.ModEq at hs
  rw [Nat.mod_eq_zero_of_dvd hd] at hs
  exact (by decide : (0:ℕ) ≠ 2%3) hs

theorem even_seventeen_other_donor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 8 = 4) (h3 : n.factorization 3 = 2)
    (he : Even (n.factorization 17)) :
    ∃ p ∈ n.primeFactors, p≠2 ∧ p≠3 ∧ p≠17 ∧ 3 ∣ p^n.factorization p+1 := by
  have hd : 3 ∣ n := (Nat.prime_three.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
  have hprod := hd.mul_left 2
  rw [← prod_eq_two_mul hn] at hprod
  obtain ⟨p,hp,hdiv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hprod
  have hdiv' : 3 ∣ p^n.factorization p+1 := by simpa only [add_comm] using hdiv
  refine ⟨p,hp,?_,?_,?_,hdiv'⟩
  · intro h
    subst p
    have ha' : n.factorization 2 % 8 = 4 := by
      simpa only [Nat.factorization_def _ Nat.prime_two] using ha
    exact not_three_dvd_even_shift (by decide : (2:ℕ) ≡ 2 [MOD 3])
      (Nat.even_iff.mpr (by omega)) hdiv'
  · intro h
    subst p
    exact (by decide : ¬3∣3^2+1) (h3 ▸ hdiv')
  · intro h
    subst p
    exact not_three_dvd_even_shift (by decide : (17:ℕ) ≡ 2 [MOD 3]) he hdiv'


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2
  (product_majorant)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2.SimpleSupport
  (scaled_balance_explicit repeated_simple_count_explicit)

private abbrev simplePrimes (n : ℕ) : Finset ℕ :=
  (n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)

private abbrev gain (p : ℕ) : ℚ := (p:ℚ)*(p+1)/(p^2+1)

private theorem gain_one {p : ℕ} (hp : 1 ≤ p) : 1 ≤ gain p := by
  have h : (1:ℚ) ≤ p := by exact_mod_cast hp
  apply (le_div_iff₀ (by positivity)).2
  nlinarith

-- Same comparison as in the parent estimate, with the residue-one head below.
private theorem gain_anti {p q : ℕ} (hp : 3 ≤ p) (hpq : p≤q) : gain q ≤ gain p := by
  have hp' : (3:ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p:ℚ) ≤ q := by exact_mod_cast hpq
  have hb : (0:ℚ) ≤ (p:ℚ)*q-p-q-1 := by
    have h := mul_nonneg (show (0:ℚ)≤(p:ℚ)-2 by linarith)
      (show (0:ℚ)≤(q:ℚ)-2 by linarith)
    nlinarith
  have h := mul_nonneg (show (0:ℚ)≤(q:ℚ)-p by linarith) hb
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

private theorem simple_data {n p : ℕ} (h : p ∈ simplePrimes n) :
    p ∈ n.primeFactors ∧ 5≤p ∧ n.factorization p=1 := by
  rcases Finset.mem_filter.mp h with ⟨h',hf⟩
  exact ⟨(Finset.mem_filter.mp h').1,(Finset.mem_filter.mp h').2,hf⟩

private theorem simple_residue {n p : ℕ} (h : p ∈ simplePrimes n)
    (hno : ∀ q ∈ n.primeFactors, q≠17 → ¬3 ∣ q^n.factorization q+1) :
    p=17 ∨ p%3=1 := by
  obtain ⟨hp,hp5,he⟩ := simple_data h
  by_cases h17 : p=17
  · exact Or.inl h17
  · right
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hn3 : ¬3 ∣ p := fun hd =>
      (by omega : p≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp hd).symm
    have hn3' := hno p hp h17
    rw [he,pow_one] at hn3'
    omega

private theorem count_by_head {n C : ℕ} {L : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∈ n.primeFactors)
    (ha : 12≤n.factorization 2) (h3 : 2≤n.factorization 3) (hC : 3≤C)
    (hL : ∀ q ∈ L, 3≤q ∧ q≤C)
    (hcover : ∀ q ∈ simplePrimes n, q<C → q∈L)
    (hnum : ((1+((2:ℚ)^12)⁻¹)*(1+((3:ℚ)^2)⁻¹)*(11/10)) *
      (∏ q ∈ L, gain q) < 2) : L.card < (simplePrimes n).card := by
  by_contra! hcard
  have hb := product_majorant (simplePrimes n) L gain gain (gain C) L.card
    hcard le_rfl (gain_one (by omega))
    (fun p hp => zero_le_one.trans (gain_one ((by decide : 1≤5).trans (simple_data hp).2.1)))
    (fun _ _ _ => le_rfl)
    (fun p hp hn => gain_anti hC (le_of_not_gt (fun h => hn (hcover p hp h))))
    (fun p hp => gain_anti (hL p hp).1 (hL p hp).2)
  simp only [Nat.sub_self,pow_zero,mul_one] at hb
  have hprod := scaled_balance_explicit hn h2 ha h3 h3
  exact (not_lt_of_ge (hprod.trans (mul_le_mul_of_nonneg_left hb (by positivity)))) hnum

private def headSimple : Finset ℕ :=
  {7,13,17,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181}

private def headRepeated : Finset ℕ :=
  {7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,
    223,229,241,271,277,283,307,313,331,337,349,367}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem coverSimple : ∀ q : Fin 193, q.val.Prime → 5≤q.val →
    (q.val=17 ∨ q.val%3=1) → q.val∈headSimple := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem coverRepeated : ∀ q : Fin 373, q.val.Prime → 5≤q.val →
    q.val%3=1 → q.val∈headRepeated := by decide +kernel

set_option maxRecDepth 12000 in
private theorem headSimpleNumeric :
    ((1+((2:ℚ)^12)⁻¹)*(1+((3:ℚ)^2)⁻¹)*(11/10)) *
      (∏ q ∈ headSimple, gain q) < 2 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem headRepeatedNumeric :
    ((1+((2:ℚ)^12)⁻¹)*(1+((3:ℚ)^2)⁻¹)*(11/10)) *
      (∏ q ∈ headRepeated, gain q) < 2 := by decide +kernel

theorem odd_seventeen_simple_counts {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 8=4)
    (h3 : 2≤n.factorization 3) (hS : ∀ p ∈ S, p.Prime ∧ p≠2 ∧ p^2∣n)
    (hcard : 2≤S.card) (h8 : 8≤(simplePrimes n).card)
    (hno : ∀ q ∈ n.primeFactors, q≠17 → ¬3 ∣ q^n.factorization q+1) :
    (21≤(simplePrimes n).card ∧ 28≤padicValNat 2 n) ∧
      (n.factorization 17≠1 → 35≤(simplePrimes n).card ∧ 36≤padicValNat 2 n) := by
  obtain ⟨h2,_,_⟩ := binary_members hn ha
  have hcount := repeated_simple_count_explicit hn S hS
  change (simplePrimes n).card + S.card ≤ n.factorization 2 + 1 at hcount
  have ha' : n.factorization 2 % 8 = 4 := by
    simpa only [Nat.factorization_def _ Nat.prime_two] using ha
  have h12 : 12 ≤ n.factorization 2 := by omega
  have hs := count_by_head (L:=headSimple) hn h2 h12 h3 (by decide : 3≤193)
    (by decide : ∀ q∈headSimple,3≤q∧q≤193)
    (fun q hq hlt => coverSimple ⟨q,hlt⟩ (Nat.prime_of_mem_primeFactors (simple_data hq).1)
      (simple_data hq).2.1 (simple_residue hq hno)) headSimpleNumeric
  have hsCard : headSimple.card=20 := by decide
  have hs21 : 21≤(simplePrimes n).card := by omega
  rw [Nat.factorization_def _ Nat.prime_two] at hcount
  refine ⟨⟨hs21,by omega⟩,?_⟩
  intro hne
  have hc := count_by_head (L:=headRepeated) hn h2 h12 h3 (by decide : 3≤373)
    (by decide : ∀ q∈headRepeated,3≤q∧q≤373) (fun q hq hlt => by
      obtain ⟨hmem,hp5,he⟩ := simple_data hq
      have hres := (simple_residue hq hno).resolve_left (fun h => hne (h ▸ he))
      exact coverRepeated ⟨q,hlt⟩ (Nat.prime_of_mem_primeFactors hmem) hp5 hres)
    headRepeatedNumeric
  have hrCard : headRepeated.card=34 := by decide
  exact ⟨by omega,by omega⟩



/-- 17 occurs once. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
      n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
      8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
      (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
      (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
        3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
      (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
        (20, [241, 11]), (26, [13]),
        (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
        (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
        n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
        n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      padicValNat 2 n % 8 = 4 →
      (3 ∣ padicValNat 2 n / 4 → 241 ∈ S ∨ 11 ∈ S) →
      n.factorization 17 = 1 → Even (n.factorization 5) →
      (¬17 ∣ padicValNat 2 n / 4) →
      (∀ p ∈ n.primeFactors, p≠2 → ¬17 ∣ p^n.factorization p+1) →
      (∀ p ∈ n.primeFactors, p≠17 → ¬3 ∣ p^n.factorization p+1) →
      21 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card → 28 ≤ padicValNat 2 n →
      padicValNat 2 n ≤ A

/-- 17 is repeated with an odd exponent. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
      n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
      8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
      (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
      (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
        3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
      (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
        (20, [241, 11]), (26, [13]),
        (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
        (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
        n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
        n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      padicValNat 2 n % 8 = 4 →
      (3 ∣ padicValNat 2 n / 4 → 241 ∈ S ∨ 11 ∈ S) →
      3 ≤ n.factorization 17 → Odd (n.factorization 17) →
      (¬3 ∣ n.factorization 17) → Even (n.factorization 5) →
      (∀ p ∈ n.primeFactors, p≠17 → ¬3 ∣ p^n.factorization p+1) →
      35 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card → 44 ≤ padicValNat 2 n →
      padicValNat 2 n ≤ A

/-- The exponent of 17 is two modulo four and its shift supplies 29. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
      n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
      8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
      (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
      (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
        3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
      (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
        (20, [241, 11]), (26, [13]),
        (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
        (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
        n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
        n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      padicValNat 2 n % 8 = 4 →
      (3 ∣ padicValNat 2 n / 4 → 241 ∈ S ∨ 11 ∈ S) →
      n.factorization 17 % 4 = 2 → 29 ∣ n →
      (n.factorization 29=1 → n.factorization 5 % 6 ≠ 3) →
      (∃ p ∈ n.primeFactors, p≠2 ∧ p≠3 ∧ p≠17 ∧ 3 ∣ p^n.factorization p+1) → 12 ≤ padicValNat 2 n →
      padicValNat 2 n ≤ A

/-- The exponent of 17 is a positive multiple of four. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
      n.factorization 3 = 2 → 2 ≤ n.factorization 5 →
      8 ≤ ((n.primeFactors.filter (5 ≤ ·)).filter (fun p => n.factorization p = 1)).card →
      (∀ p ∈ n.primeFactors, ¬ 27 ∣ p ^ n.factorization p + 1) →
      (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
        3 ∣ p ^ n.factorization p + 1 → ¬ 9 ∣ q ^ n.factorization q + 1) →
      (∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
        (20, [241, 11]), (26, [13]),
        (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
        (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
        n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
        n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
      padicValNat 2 n % 8 = 4 →
      (3 ∣ padicValNat 2 n / 4 → 241 ∈ S ∨ 11 ∈ S) →
      n.factorization 17 % 4 = 0 → 4 ≤ n.factorization 17 →
      (∃ p ∈ n.primeFactors, p≠2 ∧ p≠3 ∧ p≠17 ∧ 3 ∣ p^n.factorization p+1) → 12 ≤ padicValNat 2 n →
      padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max A (max B (max C D)),?_⟩
  intro n hn S hS hcard h3 h5 h8 h27 hpair h5table h7table ha
  obtain ⟨_,h17m,h17pos⟩ := binary_members hn ha
  have hphase := binary_three_phase hn ha hS
  have hcount := repeated_simple_count_explicit hn S (fun p hp => (hS p).mp hp)
  change (simplePrimes n).card + S.card ≤ n.factorization 2 + 1 at hcount
  change 8 ≤ (simplePrimes n).card at h8
  rw [Nat.factorization_def _ Nat.prime_two] at hcount
  have h12 : 12≤padicValNat 2 n := by omega
  have bndA : A ≤ max A (max B (max C D)) := le_max_left _ _
  have bndB : B ≤ max A (max B (max C D)) :=
    (le_max_left B _).trans (le_max_right A _)
  have bndC : C ≤ max A (max B (max C D)) :=
    (le_max_left C D).trans ((le_max_right B _).trans (le_max_right A _))
  have bndD : D ≤ max A (max B (max C D)) :=
    (le_max_right C D).trans ((le_max_right B _).trans (le_max_right A _))
  by_cases h1 : n.factorization 17=1
  · obtain ⟨h17free,hno17⟩ := simple_seventeen hn ha h1
    have hOdd : Odd (n.factorization 17) := h1.symm ▸ (by decide : Odd (1:ℕ))
    obtain ⟨_,he5,hno3⟩ := odd_seventeen hn ha h5 h27 hpair hOdd
    obtain ⟨⟨h21,h28⟩,_⟩ :=
      odd_seventeen_simple_counts hn ha h3.ge (fun p hp => (hS p).mp hp) hcard h8 hno3
    exact (hA n hn S hS hcard h3 h5 h8 h27 hpair h5table h7table ha hphase
      h1 he5 h17free hno17 hno3 h21 h28).trans bndA
  · rcases Nat.even_or_odd (n.factorization 17) with hEven | hOdd
    · have hOther := even_seventeen_other_donor hn ha h3 hEven
      by_cases hphase2 : n.factorization 17 % 4 = 2
      · obtain ⟨h29,h5phase⟩ := twenty_nine_phase hn ha h5 hpair hphase2
        exact (hC n hn S hS hcard h3 h5 h8 h27 hpair h5table h7table ha hphase
          hphase2 h29 h5phase hOther h12).trans bndC
      · have hEven' := Nat.even_iff.mp hEven
        have hphase0 : n.factorization 17 % 4 = 0 := by omega
        have h4 : 4 ≤ n.factorization 17 := by omega
        exact (hD n hn S hS hcard h3 h5 h8 h27 hpair h5table h7table ha hphase
          hphase0 h4 hOther h12).trans bndD
    · obtain ⟨h3free,he5,hno3⟩ := odd_seventeen hn ha h5 h27 hpair hOdd
      have hOdd' := Nat.odd_iff.mp hOdd
      have hv17 : 3≤n.factorization 17 := by omega
      obtain ⟨_,hmore⟩ :=
        odd_seventeen_simple_counts hn ha h3.ge (fun p hp => (hS p).mp hp) hcard h8 hno3
      obtain ⟨h35,_⟩ := hmore h1
      have hrepeat (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (he : 2≤n.factorization p) :
          p ∈ S := (hS p).mpr ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩
      have hr3 := hrepeat 3 Nat.prime_three (by decide) h3.ge
      have hr5 := hrepeat 5 (by decide) (by decide) h5
      have hr17 := hrepeat 17 (by decide) (by decide) ((by decide : 2≤3).trans hv17)
      have hsub : ({3,5,17} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,hr3,hr5,hr17]
      have hcard3 : 3≤S.card := by
        simpa using (Finset.card_le_card hsub)
      have h44 : 44≤padicValNat 2 n := by omega
      exact (hB n hn S hS hcard h3 h5 h8 h27 hpair h5table h7table ha hphase
        hv17 hOdd h3free he5 hno3 h35 h44).trans bndB

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1_H3_R1_H3_R1
