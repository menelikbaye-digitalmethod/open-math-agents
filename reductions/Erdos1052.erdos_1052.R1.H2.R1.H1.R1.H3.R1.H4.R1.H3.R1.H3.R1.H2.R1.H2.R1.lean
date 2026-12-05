import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2
-- Credit: @petecurran

/-!
The binary supplier is at least 641. The density cutoff then excludes kernels
of cardinality two, and five cannot divide the candidate. Every graph endpoint
has an odd-valuation supplier p in r+1 with 4p dividing r+1. For cardinality
three, this gives two five-element lists depending on whether p is a binary
supplier. With four or more repeated primes the density cutoff gives a
quadratic bound on the smallest member.
The two-adic odd-exponent factorization is adapted from the merged
Erdos1052.erdos_1052.R1.H2.R4. The endpoint sign lemma is from the ancestor
ending in R1.H4.R1.H3.R1.H3.R1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
open Finset

/-- Three repeated primes, with a binary supplier already dividing the endpoint plus one. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    11 / 8 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    ¬ 3 ∣ n → 128 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    32 ∣ padicValNat 2 n →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ 274177 ∣ n) →
    let F := fun r : ℕ => 1+r^n.factorization r
    let E := fun r s : ℕ => r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    ¬ (∃ r ∈ n.primeFactors, Relation.ReflTransGen E 2 r ∧
      n.factorization r = 1 ∧ 19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧ Even ((F r).factorization 2)) →
    ∀ r ∈ S, Relation.ReflTransGen E 2 r →
    3 ≤ n.factorization r → Odd (n.factorization r) → r%12=7 → r%16≠7 →
    Even ((F r).factorization 2) → ¬5 ∣ n →
    ∀ p t : ℕ, S={r,p,t} → 641 ≤ p → p%3=2 → p ∣ 2^padicValNat 2 n+1 →
    Odd ((1+r).factorization p) → 4*p ∣ 1+r → 2563 ≤ r →
    t ∈ ({7,11,13,17,19}:Finset ℕ) → padicValNat 2 n ≤ A

/-- Three repeated primes, with a nonbinary supplier of the endpoint. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    11 / 8 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    ¬ 3 ∣ n → 128 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    32 ∣ padicValNat 2 n →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ 274177 ∣ n) →
    let F := fun r : ℕ => 1+r^n.factorization r
    let E := fun r s : ℕ => r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    ¬ (∃ r ∈ n.primeFactors, Relation.ReflTransGen E 2 r ∧
      n.factorization r = 1 ∧ 19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧ Even ((F r).factorization 2)) →
    ∀ r ∈ S, Relation.ReflTransGen E 2 r →
    3 ≤ n.factorization r → Odd (n.factorization r) → r%12=7 → r%16≠7 →
    Even ((F r).factorization 2) → ¬5 ∣ n →
    ∀ z p : ℕ, S={r,z,p} → 641 ≤ z → z%3=2 → z ∣ 2^padicValNat 2 n+1 →
    p ∈ ({11,17,23,29,41}:Finset ℕ) → ¬p ∣ 2^padicValNat 2 n+1 →
    Odd ((1+r).factorization p) → 4*p ∣ 1+r → 43 ≤ r → padicValNat 2 n ≤ A

/-- Larger kernels have a small member as a function of cardinality and a supplier in the endpoint plus one. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    11 / 8 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    ¬ 3 ∣ n → 128 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    32 ∣ padicValNat 2 n →
    (padicValNat 2 n % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (padicValNat 2 n % 128 = 64 → 67280421310721 ∈ S ∧ 274177 ∣ n) →
    let F := fun r : ℕ => 1+r^n.factorization r
    let E := fun r s : ℕ => r ∈ n.primeFactors ∧ s ∈ n.primeFactors ∧
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p%3=2 ∧ Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    ¬ (∃ r ∈ n.primeFactors, Relation.ReflTransGen E 2 r ∧
      n.factorization r = 1 ∧ 19 ≤ r ∧ r%12=7 ∧ r%16≠7 ∧ Even ((F r).factorization 2)) →
    ∀ r ∈ S, Relation.ReflTransGen E 2 r →
    3 ≤ n.factorization r → Odd (n.factorization r) → r%12=7 → r%16≠7 →
    Even ((F r).factorization 2) → ¬5 ∣ n →
    4 ≤ S.card → 43 ≤ r →
    ∀ z ∈ S, z%3=2 → z ∣ 2^padicValNat 2 n+1 → 641 ≤ z →
    ∀ p ∈ S, 11 ≤ p → p%3=2 → Odd ((1+r).factorization p) → 4*p ∣ 1+r →
    (∃ m ∈ S, 3*(m+1)<11*S.card*(S.card+3)) → padicValNat 2 n ≤ A



/-- A prime in the successor of an odd multiple of a power of two
is one modulo the next power of two. -/
theorem prime_residue {b e t w r : ℕ} (hr : r.Prime) (h2 : r ≠ 2)
    (he : e = 2 ^ t * w) (hw : Odd w) (hd : r ∣ 1 + b ^ e) :
    2 ^ (t+1) ∣ r-1 := by
  have : Fact r.Prime := ⟨hr⟩
  have pos : 0 < e := he ▸ Nat.mul_pos (by positivity) hw.pos
  have hrb : ¬r ∣ b := by
    intro h
    have hb := h.trans (dvd_pow_self b pos.ne')
    exact hr.not_dvd_one ((Nat.dvd_add_left hb).mp hd)
  have nz : (b : ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff b r).mp hrb
  have cast := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at cast
  have neg : (b : ZMod r)^e = -1 := by linear_combination cast
  let d := orderOf (b : ZMod r)
  have upper : d ∣ 2^(t+1)*w := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 2^(t+1)*w=e*2 by rw [he,pow_succ]; ring, pow_mul, neg]
    ring
  have lower : ¬d ∣ e := by
    intro h
    have one : (b : ZMod r)^e = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    have zero : (2:ZMod r)=0 := by linear_combination neg - one
    exact h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast zero)))
  obtain ⟨u,v,du,dv,eq⟩ := dvd_mul.mp upper
  obtain ⟨j,hj,ej⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp du
  have jj : j=t+1 := by
    by_contra ne
    exact lower (by rw [eq,ej,he]; exact Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) dv)
  have divides : 2^(t+1) ∣ d := ⟨v, by rw [eq, ej, jj]⟩
  exact divides.trans (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))


theorem automatic_residue {b e r : ℕ} (hr : r.Prime) (h2 : r ≠ 2)
    (he : e ≠ 0) (hd : r ∣ 1 + b^e) : 2^(e.factorization 2 + 1) ∣ r-1 := by
  let w := e / 2^(e.factorization 2)
  have hw : Odd w := Nat.not_even_iff_odd.mp fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two he (even_iff_two_dvd.mp h)
  exact prime_residue hr h2 (Nat.ordProj_mul_ordCompl_eq_self e 2).symm hw hd

private lemma one_add_pow_odd_factor {q m : ℕ} (hq : Odd q) :
    ∃ g : ℕ, Odd g ∧ 1 + q ^ (2 * m + 1) = (1 + q) * g := by
  have hq1 : 1 ≤ q := by obtain ⟨t, rfl⟩ := hq; omega
  induction m with
  | zero =>
    refine ⟨1, odd_one, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨g, hg_odd, hg_eq⟩ := ih
    have hg1 : 1 ≤ g := by obtain ⟨u, rfl⟩ := hg_odd; omega
    have hle : q - 1 ≤ q ^ 2 * g := by
      have h1 : q ≤ q ^ 2 := by nlinarith
      have h2 : q ^ 2 ≤ q ^ 2 * g := Nat.le_mul_of_pos_right _ (by omega)
      omega
    refine ⟨q ^ 2 * g - (q - 1), ?_, ?_⟩
    · have hq2_odd : Odd (q ^ 2) := hq.pow
      have hprod_odd : Odd (q ^ 2 * g) := hq2_odd.mul hg_odd
      obtain ⟨a, ha⟩ := hprod_odd
      obtain ⟨t, ht⟩ := hq
      refine ⟨a - t, ?_⟩
      omega
    · have hpow : q ^ (2 * (m + 1) + 1) = q ^ 2 * q ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, pow_add]
      rw [hpow]
      zify [hle, hq1]
      have hgZ : (1 : ℤ) + (q : ℤ) ^ (2 * m + 1) = (1 + (q : ℤ)) * (g : ℤ) := by
        exact_mod_cast hg_eq
      linear_combination (q : ℤ) ^ 2 * hgZ

private lemma two_val_one_add_pow_odd {q k : ℕ} (hq : Odd q) (hk : Odd k) :
    (1 + q ^ k).factorization 2 = (1 + q).factorization 2 := by
  obtain ⟨m, rfl⟩ := hk
  obtain ⟨g, hg_odd, hg_eq⟩ := one_add_pow_odd_factor (m := m) hq
  have hg_ne : g ≠ 0 := by obtain ⟨u, rfl⟩ := hg_odd; omega
  have h2_ndvd_g : ¬ 2 ∣ g := by
    intro hd
    obtain ⟨u, rfl⟩ := hg_odd
    obtain ⟨v, hv⟩ := hd
    omega
  rw [hg_eq, Nat.factorization_mul (by positivity : 1 + q ≠ 0) hg_ne, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2_ndvd_g, add_zero]


/-- The smallest possible binary supplier in the nontrivial residue class is 641. -/
theorem binary_lower {a z : ℕ} (ha : a ≠ 0) (h32 : 32 ∣ a)
    (hz : z.Prime) (hz2 : z ≠ 2) (h3 : z%3=2) (seed : z ∣ 2^a+1) : 641 ≤ z := by
  have t5 : 5 ≤ a.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp h32
  have h64 : 64 ∣ z-1 := (pow_dvd_pow 2 (show 6 ≤ a.factorization 2+1 by omega)).trans
    (automatic_residue hz hz2 ha (by rwa [Nat.add_comm] : z ∣ 1+2^a))
  by_contra hl
  have finite : ∀ p : Fin 641, p.val.Prime → p.val%3=2 → 64 ∣ p.val-1 →
      2^224 ≡ 1 [MOD p.val] := by decide +kernel
  have fixed := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (finite ⟨z,by omega⟩ hz h3 h64)
  have unit : (2:ZMod z)^224=1 := by exact_mod_cast fixed
  have zero := (ZMod.natCast_eq_zero_iff _ z).mpr seed
  push_cast at zero
  have neg : (2:ZMod z)^a = -1 := eq_neg_iff_add_eq_zero.mpr zero
  obtain ⟨d,hd⟩ := h32
  have coeff : a*7=224*d := by omega
  have both : ((2:ZMod z)^a)^7 = 1 := by rw [←pow_mul,coeff,pow_mul,unit,one_pow]
  rw [neg] at both
  have zz : (2:ZMod z)=0 := by linear_combination -both
  exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 z).mp (by exact_mod_cast zz)))

/-- Two distinct repeated primes force a product below the density cutoff. -/
theorem card_lower {S : Finset ℕ} {r z : ℕ} (sc : 2 ≤ S.card) (hr : r ∈ S)
    (hz : z ∈ S) (diff : r ≠ z) (rmin : 19 ≤ r) (zmin : 641 ≤ z)
    (thick : 11 / 8 < ∏ x ∈ S, (((x : ℚ)+1)/((x : ℚ)-2-(S.card : ℚ)))) : 3 ≤ S.card := by
  by_contra low
  have size : S.card = 2 := by omega
  have ns : r ∉ ({z}:Finset ℕ) := by simpa using diff
  have eqS : S = {r,z} := (Finset.eq_of_subset_of_card_le (Finset.insert_subset hr (Finset.singleton_subset_iff.mpr hz))
    (by simp [size,ns])).symm
  rw [size,eqS,Finset.prod_insert ns,Finset.prod_singleton] at thick
  have rQ : (19:ℚ) ≤ r := by exact_mod_cast rmin
  have zQ : (641:ℚ) ≤ z := by exact_mod_cast zmin
  have rb : ((r:ℚ)+1)/(r-2-2) ≤ 20/15 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have zb : ((z:ℚ)+1)/(z-2-2) ≤ 642/637 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  norm_num only [Nat.cast_ofNat] at thick
  have b := mul_le_mul rb zb (div_nonneg (by positivity) (by linarith) : (0:ℚ) ≤ ((z:ℚ)+1)/(z-2-2)) (by norm_num)
  linarith

/-- A prime in the nontrivial residue class mod three that divides n is repeated. -/
theorem marked {n p : ℕ} (nz : n ≠ 0) (prime : p.Prime) (p2 : p ≠ 2) (hit : p ∣ n)
    (neg : p%3=2) {S : Finset ℕ}
    (spec : ∀ l, l ∈ S ↔ l.Prime ∧ l ≠ 2 ∧ l^2 ∣ n)
    (simple : ∀ l ∈ n.primeFactors, l ≠ 2 → n.factorization l = 1 → l % 3 = 1) : p ∈ S := by
  have pm := Nat.mem_primeFactors.mpr ⟨prime,hit,nz⟩
  have v := prime.factorization_pos_of_dvd nz hit
  have ne : n.factorization p ≠ 1 := fun e => by have := simple p pm p2 e; omega
  exact (spec p).mpr ⟨prime,p2,(prime.pow_dvd_iff_le_factorization nz).mpr (by omega)⟩

/-- A prime of the successor of a prime-power component divides the unitary perfect number. -/
theorem successor_mem {n r p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rm : r ∈ n.primeFactors) (pp : p.Prime) (p2 : p ≠ 2)
    (hit : p ∣ 1+r^n.factorization r) : p ∣ n := by
  have v := Finset.dvd_prod_of_mem (fun l:ℕ => 1+l^n.factorization l) rm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at v
  exact (pp.dvd_mul.mp (hit.trans v)).resolve_left (fun t => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp t))

/-- Odd valuation for a prime in the negative class already occurs in r+1. -/
theorem witness_supplier {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (rm : r ∈ n.primeFactors)
    (r2 : r ≠ 2) (r12 : r%12=7) (eo : Odd (n.factorization r))
    (sign : Even ((1+r^n.factorization r).factorization 2)) {S : Finset ℕ}
    (spec : ∀ l, l ∈ S ↔ l.Prime ∧ l ≠ 2 ∧ l^2 ∣ n)
    (simple : ∀ l ∈ n.primeFactors, l ≠ 2 → n.factorization l = 1 → l % 3 = 1) :
    ∃ p ∈ S, p%3=2 ∧ Odd ((1+r).factorization p) ∧ 4*p ∣ 1+r := by
  have ro := (Nat.prime_of_mem_primeFactors rm).odd_of_ne_two r2
  rw [two_val_one_add_pow_odd ro eo] at sign
  have nr : ¬3 ∣ 1+r := by omega
  have exists_p : ∃ p ∈ (1+r).primeFactors, p ≠ 2 ∧ p%3=2 ∧ Odd ((1+r).factorization p) := by
    by_contra! none
    have eq := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.mod_three_sign
      (by omega : 1+r≠0) nr (fun p pm p2 p3 => Nat.not_odd_iff_even.mp (none p pm p2 p3))
    rw [sign.neg_one_pow] at eq
    have mod := (ZMod.natCast_eq_natCast_iff' (1+r) 1 3).mp (by exact_mod_cast eq)
    omega
  obtain ⟨p,pm,p2,p3,oddval⟩ := exists_p
  obtain ⟨prime,hit,_⟩ := Nat.mem_primeFactors.mp pm
  have forward : 1+r ∣ 1+r^n.factorization r := by
    simpa only [one_pow, Nat.add_comm r 1, Nat.add_comm (r^n.factorization r) 1] using eo.nat_add_dvd_pow_add_pow r 1
  have inN := successor_mem hn rm prime p2 (hit.trans forward)
  have inS := marked hn.2.ne' prime p2 inN p3 spec simple
  have co : Nat.Coprime p 4 := (by simpa using (prime.coprime_iff_not_dvd.mpr
    (fun u => p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp u))).pow_right 2 :
    p.Coprime (2^2))
  exact ⟨p,inS,p3,oddval,co.symm.mul_dvd_of_dvd_of_dvd (by omega) hit⟩

/-- The rational density factor is decreasing above its pole. -/
theorem weight_anti {m x s : ℕ} (pos : s + 2 < m) (h : m ≤ x) :
    ((x:ℚ)+1)/(x-2-(s:ℚ)) ≤ ((m:ℚ)+1)/(m-2-(s:ℚ)) := by
  have h1 : (s:ℚ)+2 < m := by exact_mod_cast pos
  have h2 : (m:ℚ) ≤ x := by exact_mod_cast h
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0≤(s:ℚ)+3 by positivity)]

/-- With only three repeated primes the smallest of the nonbinary factors is small. -/
theorem triple_small {S : Finset ℕ} {r z t : ℕ} (sc : S.card=3)
    (hr : r ∈ S) (hz : z ∈ S) (ht : t ∈ S) (rz : r≠z) (rt : r≠t) (zt : z≠t)
    (rmin : 43 ≤ r) (zmin : 641 ≤ z)
    (thick : 11 / 8 < ∏ x ∈ S, (((x : ℚ)+1)/((x : ℚ)-2-(S.card : ℚ)))) :
    t < 43 ∧ (2563 ≤ r → t < 23) := by
  have rnot : r ∉ ({z,t}:Finset ℕ) := by simp [rz,rt]
  have znot : z ∉ ({t}:Finset ℕ) := by simpa using zt
  have eqS : S = {r,z,t} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hr (Finset.insert_subset hz (Finset.singleton_subset_iff.mpr ht)))
    (by simp [sc,rnot,znot])).symm
  rw [sc,eqS,Finset.prod_insert rnot,Finset.prod_insert znot,Finset.prod_singleton] at thick
  norm_num only [Nat.cast_ofNat] at thick
  let W := fun x : ℕ => ((x:ℚ)+1)/(x-2-3)
  change 11/8 < W r*(W z*W t) at thick
  have eliminate (R T : ℕ) (br : R ≤ r) (bt : T ≤ t) (r5 : 5<R) (t5 : 5<T)
      (cap : W R*(W 641*W T) ≤ 11/8) : False := by
    have wr : W r ≤ W R := weight_anti (s:=3) r5 br
    have wz : W z ≤ W 641 := weight_anti (s:=3) (by decide) zmin
    have wt : W t ≤ W T := weight_anti (s:=3) t5 bt
    have posW (l : ℕ) (hl : 5<l) : 0 ≤ W l := by
      have c : (5:ℚ)<l := by exact_mod_cast hl
      exact div_nonneg (by positivity) (by linarith)
    exact (not_lt_of_ge ((mul_le_mul wr (mul_le_mul wz wt (posW t (by omega)) (posW 641 (by decide)))
      (mul_nonneg (posW z (by omega)) (posW t (by omega))) (posW R r5)).trans cap)) thick
  constructor
  · by_contra! high
    exact eliminate 43 43 rmin high (by decide) (by decide) (by norm_num [W])
  · intro high
    by_contra! notSmall
    exact eliminate 2563 23 high notSmall (by decide) (by decide) (by norm_num [W])

/-- A union bound for finitely many rational numbers between zero and one. -/
theorem sum_complement (S : Finset ℕ) (w : ℕ → ℚ) (hw : ∀ z ∈ S, 0 ≤ w z ∧ w z ≤ 1) :
    1-∑ z ∈ S,w z ≤ ∏ z ∈ S, (1-w z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S nt ih =>
    have hh := hw t (Finset.mem_insert_self t S)
    have rest := fun z hz => hw z (Finset.mem_insert_of_mem hz)
    have sumpos := Finset.sum_nonneg (fun z hz => (rest z hz).1)
    have bound := mul_le_mul_of_nonneg_left (ih rest) (sub_nonneg.mpr hh.2)
    rw [Finset.sum_insert nt,Finset.prod_insert nt]
    apply le_trans _ bound
    nlinarith [mul_nonneg hh.1 sumpos]

theorem small_member {S : Finset ℕ} (sc : 2 ≤ S.card)
    (sizes : ∀ z ∈ S, S.card+3 ≤ z)
    (thick : 11 / 8 < ∏ x ∈ S, (((x : ℚ)+1)/((x : ℚ)-2-(S.card : ℚ)))) :
    ∃ z ∈ S, 3*(z+1)<11*S.card*(S.card+3) := by
  let s := S.card
  let w := fun z : ℕ => ((s:ℚ)+3)/(z+1)
  let ratio := fun z : ℕ => ((z:ℚ)+1)/(z-2-(s:ℚ))
  have sQ : (0:ℚ)<s := by exact_mod_cast (by dsimp [s]; omega : 0<s)
  have positive (z : ℕ) (hz : z∈S) : 0 < (z:ℚ)-2-(s:ℚ) := by
    have b : (s:ℚ)+3 ≤ z := by exact_mod_cast sizes z hz
    linarith
  have hw (z : ℕ) (hz : z∈S) : 0 ≤ w z ∧ w z ≤ 1 := by
    refine ⟨by dsimp [w]; positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    have := positive z hz
    linarith
  have ratio_pos : 0 < ∏ z ∈ S,ratio z := Finset.prod_pos fun z hz => div_pos (by positivity) (positive z hz)
  have inv : (∏ z ∈ S, ratio z)*(∏ z ∈ S,(1-w z)) = 1 := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro z hz
    dsimp [ratio,w]
    field_simp [(positive z hz).ne']
    ring
  change 11/8 < ∏ z ∈ S,ratio z at thick
  have less : ∏ z ∈ S,(1-w z) < 8/11 := by
    apply (lt_div_iff₀ (by norm_num : (0:ℚ)<11)).mpr
    by_contra! bad
    have bad' : (8/11:ℚ) ≤ ∏ z ∈ S,(1-w z) := (div_le_iff₀ (by norm_num)).mpr (by linarith)
    have contra := mul_le_mul_of_nonneg_left bad' ratio_pos.le
    nlinarith
  have bound := (sum_complement S w hw).trans_lt less
  by_contra! all
  have cap (z : ℕ) (hz : z ∈ S) : w z ≤ 3/(11*(s:ℚ)) := by
    have n : (11:ℚ)*s*(s+3) ≤ 3*(z+1) := by exact_mod_cast all z hz
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have total := Finset.sum_le_sum cap
  rw [Finset.sum_const, nsmul_eq_mul] at total
  change (∑ z ∈ S, w z) ≤ (s:ℚ)*(3/(11*(s:ℚ))) at total
  have exactval : (s:ℚ)*(3/(11*(s:ℚ)))=3/11 := by field_simp [sQ.ne']
  rw [exactval] at total
  linarith


set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn S spec sc sizes thick no3 lo simple parity seed cardOdd supply step case5 case6 F E noSimple endpoint
  obtain ⟨r,rm,path,exp,eo,rmin,r12,r16,sign⟩ := endpoint
  obtain ⟨z,zm,z3,zd⟩ := seed
  have allseed (x : ℕ) (xm : x ∈ S) (x3 : x%3=2) (xd : x ∣ 2^padicValNat 2 n+1) : 641 ≤ x :=
    binary_lower (by omega) step ((spec x).mp xm).1 ((spec x).mp xm).2.1 x3 xd
  have zlarge := allseed z zm z3 zd
  have rz : r ≠ z := by rintro rfl; omega
  have three := card_lower sc rm zm rz rmin zlarge thick
  have no5 : ¬5 ∣ n := by
    intro h
    have m := marked hn.2.ne' (by decide : Nat.Prime 5) (by decide) h (by decide) spec simple
    have := sizes 5 m
    omega
  obtain ⟨rpr,rne,r2⟩ := (spec r).mp rm
  have memN := Nat.mem_primeFactors.mpr ⟨rpr,(dvd_pow_self r (by decide : (2:ℕ)≠0)).trans r2,hn.2.ne'⟩
  obtain ⟨p,pm,p3,podd,phit⟩ := witness_supplier hn memN rne r12 eo sign spec simple
  have ppr := ((spec p).mp pm).1
  have pbase := sizes p pm
  have pmin : 11 ≤ p := by
    by_contra lt
    have enum : ∀ h : Fin 11, h.val.Prime → 6 ≤ h.val → h.val%3≠2 := by decide
    exact enum ⟨p,by omega⟩ ppr (by dsimp; omega) p3
  have psize := Nat.le_of_dvd (by omega : 0<1+r) phit
  have rlarge : 43 ≤ r := by omega
  have rp : r ≠ p := by rintro rfl; omega
  have midSeed : ∃ z ∈ S, z%3=2 ∧ z ∣ 2^padicValNat 2 n+1 := ⟨z,zm,z3,zd⟩
  by_cases exactly : S.card=3
  · by_cases binary : p ∣ 2^padicValNat 2 n+1
    · have pbig := allseed p pm p3 binary
      have rbig : 2563 ≤ r := by omega
      obtain ⟨t,tm,rt,pt⟩ : ∃ t ∈ S, r≠t ∧ p≠t := by
        by_contra! all
        have sub : S ⊆ {r,p} := by
          intro v vm
          by_cases e : r=v
          · simp [e]
          · simp [←all v vm e]
        have b := Finset.card_le_card sub
        simp [rp] at b
        omega
      have tcap := (triple_small exactly rm pm tm rp rt pt rlarge pbig thick).2 rbig
      have tprime := ((spec t).mp tm).1
      have tbase := sizes t tm
      have enum : ∀ v : Fin 23, v.val.Prime → 6 ≤ v.val → v.val ∈ ({7,11,13,17,19}:Finset ℕ) := by decide
      have tin := enum ⟨t,tcap⟩ tprime (by dsimp; omega)
      have eqS : S = {r,p,t} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset rm (Finset.insert_subset pm (Finset.singleton_subset_iff.mpr tm)))
        (by simp [exactly,rp,rt,pt])).symm
      exact (hA n hn S spec sc sizes thick no3 lo simple parity midSeed cardOdd supply step case5 case6
        noSimple r rm path exp eo r12 r16 sign no5 p t eqS pbig p3 binary podd phit rbig tin).trans
        (le_max_left _ _)
    · have zp : z ≠ p := fun eq => binary (eq ▸ zd)
      have tcap := (triple_small exactly rm zm pm rz rp zp rlarge zlarge thick).1
      have enum : ∀ v : Fin 43, v.val.Prime → 11 ≤ v.val → v.val%3=2 →
        v.val ∈ ({11,17,23,29,41}:Finset ℕ) := by decide
      have pin := enum ⟨p,tcap⟩ ppr pmin p3
      have eqS : S = {r,z,p} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset rm (Finset.insert_subset zm (Finset.singleton_subset_iff.mpr pm)))
        (by simp [exactly,rz,rp,zp])).symm
      exact (hB n hn S spec sc sizes thick no3 lo simple parity midSeed cardOdd supply step case5 case6
        noSimple r rm path exp eo r12 r16 sign no5 z p eqS zlarge z3 zd pin binary podd phit rlarge).trans
        ((le_max_left B C).trans (le_max_right A _))
  · have bound := small_member sc sizes thick
    exact (hC n hn S spec sc sizes thick no3 lo simple parity midSeed cardOdd supply step case5 case6
      noSimple r rm path exp eo r12 r16 sign no5 (by omega) rlarge z zm z3 zd zlarge p pm pmin p3 podd phit bound).trans
      ((le_max_right B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
