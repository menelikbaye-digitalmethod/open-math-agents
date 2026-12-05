import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2.R4 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R1.H2
-- Credit: @Nutcasey

/-!
For indices divisible by four, a binary seed factor must escape the
all-Mersenne branching shape in the simple support. A pure row has even
arity and its least Mersenne exponent gives the exact two-adic order of
its predecessor. The least leaf in a hypothetical all-pure cover forces
a residue for the whole seed incompatible with its binary form.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R4

open Finset

private theorem tail {E : Finset ℕ} {k : ℕ} (h : ∀ e ∈ E, k ≤ e) :
    (∏ e ∈ E, ((2 : ℤ) ^ e - 1)) ≡ (-1) ^ E.card [ZMOD 2 ^ k] := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e E he ih =>
    have he' := h e (mem_insert_self _ _)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le he'
    have hdiv : (2 : ℤ) ^ k ∣ 2 ^ e := ⟨2 ^ j, by rw [hj, pow_add]⟩
    have hhead : (2 : ℤ) ^ e - 1 ≡ -1 [ZMOD 2 ^ k] := by
      simpa using (Int.modEq_zero_iff_dvd.mpr hdiv).sub_right 1
    rw [prod_insert he, card_insert_of_notMem he, pow_succ']
    exact hhead.mul (ih (fun x hx => h x (mem_insert_of_mem hx)))

/-- The least exponent determines the first term beyond the overall sign. -/
theorem mersenne_product_residue {E : Finset ℕ} {m : ℕ}
    (hm : m ∈ E) (hle : ∀ e ∈ E, m ≤ e) :
    (∏ e ∈ E, ((2 : ℤ) ^ e - 1)) ≡
      (-1) ^ E.card * (1 - 2 ^ m) [ZMOD 2 ^ (m + 1)] := by
  have ht : ∀ e ∈ E.erase m, m + 1 ≤ e := by
    intro e he
    have hmle := hle e (mem_of_mem_erase he)
    have hne := ne_of_mem_erase he
    omega
  have hr := (tail ht).mul (Int.ModEq.refl ((2 : ℤ) ^ m - 1))
  rw [prod_erase_mul _ _ hm] at hr
  have hcard := card_erase_add_one hm
  rw [← hcard, pow_succ]
  convert hr using 1 <;> ring

/-- An odd prime dividing the binary seed has the full dyadic order
required by every power of two dividing the exponent. -/
theorem binary_seed_order {p a s : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ha : 2 ^ s ∣ a) (hdiv : p ∣ 2 ^ a + 1) : 2 ^ (s + 1) ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  obtain ⟨k, hk⟩ := ha
  let z : ZMod p := (2 : ZMod p) ^ k
  have hcast := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hdiv
  push_cast at hcast
  have hneg : z ^ (2 ^ s) = -1 := by
    simpa only [z, ← pow_mul, hk, Nat.mul_comm k (2 ^ s)]
      using add_eq_zero_iff_eq_neg.mp hcast
  have hone : z ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hne : z ^ (2 ^ s) ≠ 1 := hneg ▸ ZMod.neg_one_ne_one
  have horder : orderOf z = 2 ^ (s + 1) := orderOf_eq_prime_pow (p := 2) hne hone
  have hz : z ≠ 0 := by
    intro hh
    rw [hh, zero_pow (by positivity : 2 ^ (s + 1) ≠ 0)] at hone
    exact zero_ne_one hone
  simpa only [horder] using ZMod.orderOf_dvd_card_sub_one hz

private theorem product_cast (E : Finset ℕ) :
    ((∏ e ∈ E, (2 ^ e - 1) : ℕ) : ℤ) = ∏ e ∈ E, ((2 : ℤ) ^ e - 1) := by
  rw [Nat.cast_prod]
  apply prod_congr rfl
  intro e _
  have hpos : 0 < (2 : ℕ) ^ e := by positivity
  rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ e), Nat.cast_pow]
  rfl

/-- A binary-seed vertex with an even seed exponent has dyadic shift
exponent one. If all its children are Mersenne factors, their parity
is determined by the vertex modulo eight. -/
theorem even_seed_mersenne_branch {p a t : ℕ} {E : Finset ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (ha : 2 ∣ a) (hseed : p ∣ 2 ^ a + 1)
    (ht : 0 < t) (hE : ∀ e ∈ E, 2 ≤ e)
    (hshift : p + 1 = 2 ^ t * ∏ e ∈ E, (2 ^ e - 1)) :
    t = 1 ∧ (p % 8 = 1 ↔ Even E.card) := by
  have hd4 := binary_seed_order (s := 1) hp hp2 (by simpa using ha) hseed
  norm_num at hd4
  have ht1 : t = 1 := by
    by_contra hne
    have hd : 4 ∣ p + 1 := by
      rw [hshift]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 2 ≤ t)) _
    omega
  let P := ∏ e ∈ E, (2 ^ e - 1)
  have hh : p + 1 = 2 * P := by simpa [P, ht1] using hshift
  have hc : (P : ℤ) = ∏ e ∈ E, ((2 : ℤ) ^ e - 1) := product_cast E
  have hmod (b : ℕ) (hb : ((-1 : ℤ) ^ E.card) ≡ (b : ℤ) [ZMOD 4]) :
      P ≡ b [MOD 4] := by
    apply Int.natCast_modEq_iff.mp
    rw [hc]
    exact (tail hE).trans hb
  refine ⟨ht1, ?_⟩
  rcases Nat.even_or_odd E.card with he | ho
  · have hm : P % 4 = 1 := hmod 1 (by rw [he.neg_one_pow]; rfl)
    simp [he]
    omega
  · have hm : P % 4 = 3 := hmod 3 (by rw [ho.neg_one_pow]; decide)
    have hne : ¬Even E.card := Nat.not_even_iff_odd.mpr ho
    simp [hne]
    omega

private theorem exact_product_factorization {E : Finset ℕ} {m P : ℕ}
    (hm : m ∈ E) (hle : ∀ e ∈ E, m ≤ e) (he : Even E.card)
    (hP : 1 < P) (heq : P = ∏ e ∈ E, (2 ^ e - 1)) :
    (P - 1).factorization 2 = m := by
  have hZ := mersenne_product_residue hm hle
  rw [he.neg_one_pow, one_mul] at hZ
  have hmod : ((P - 1 : ℕ) : ℤ) ≡ -(2 : ℤ) ^ m [ZMOD 2 ^ (m + 1)] := by
    rw [Nat.cast_sub (by omega), heq, product_cast]
    convert hZ.sub_right 1 using 1 <;> ring
  have hdiv : (2 : ℤ) ^ m ∣ 2 ^ (m + 1) := ⟨2, pow_succ _ _⟩
  have hzero : -(2 : ℤ) ^ m ≡ 0 [ZMOD 2 ^ m] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_neg.mpr dvd_rfl)
  have hlowZ := Int.modEq_zero_iff_dvd.mp ((hmod.of_dvd hdiv).trans hzero)
  have hlow : 2 ^ m ∣ P - 1 := by exact_mod_cast hlowZ
  have hhigh : ¬ 2 ^ (m + 1) ∣ P - 1 := by
    intro h
    have hz : (2 : ℤ) ^ (m + 1) ∣ ((P - 1 : ℕ) : ℤ) := by exact_mod_cast h
    have hb := Int.modEq_zero_iff_dvd.mp (hmod.symm.trans (Int.modEq_zero_iff_dvd.mpr hz))
    have hbZ : (2 : ℤ) ^ (m + 1) ∣ (2 : ℤ) ^ m := by simpa using hb
    have hbN : (2 : ℕ) ^ (m + 1) ∣ (2 : ℕ) ^ m := by exact_mod_cast hbZ
    exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide) m.lt_succ_self))
      (Nat.le_of_dvd (by positivity) hbN)
  have h₁ := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : P - 1 ≠ 0)).mp hlow
  have h₂ : ¬ m + 1 ≤ (P - 1).factorization 2 := fun h => hhigh ((Nat.prime_two.pow_dvd_iff_le_factorization
    (by omega : P - 1 ≠ 0)).mpr h)
  omega

/-- When four divides a binary seed exponent, an all-Mersenne branch has
even arity. For an even arity the least child exponent gives the exact valuation. -/
theorem seed_mersenne_minimum {p a s t : ℕ} {E : Finset ℕ} {m : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hs : 2 ≤ s) (ha : 2 ^ s ∣ a)
    (hseed : p ∣ 2 ^ a + 1) (ht : 0 < t) (hE : ∀ e ∈ E, 2 ≤ e)
    (hm : m ∈ E) (hle : ∀ e ∈ E, m ≤ e)
    (hshift : p + 1 = 2 ^ t * ∏ e ∈ E, (2 ^ e - 1)) :
    Even E.card ∧ (p - 1).factorization 2 = m + 1 ∧ s ≤ m := by
  have htwo : 2 ∣ a := (Nat.pow_dvd_pow 2 (by omega : 1 ≤ s)).trans ha
  obtain ⟨ht1, hparity⟩ := even_seed_mersenne_branch hp hp2 htwo hseed ht hE hshift
  have hbound := binary_seed_order hp hp2 ha hseed
  have h8 : 8 ∣ p - 1 := (Nat.pow_dvd_pow 2 (by omega : 3 ≤ s + 1)).trans hbound
  have he := hparity.mp (by omega)
  let P := ∏ e ∈ E, (2 ^ e - 1)
  have hP : p + 1 = 2 * P := by simpa [P, ht1] using hshift
  have hv := exact_product_factorization hm hle he (by omega : 1 < P) rfl
  have hpP : p - 1 = 2 * (P - 1) := by omega
  have hvp : (p - 1).factorization 2 = m + 1 := by
    rw [hpP, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
      hv, Nat.prime_two.factorization_self, Nat.add_comm]
  have hb := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p - 1 ≠ 0)).mp hbound
  exact ⟨he, hvp, by omega⟩

/-- For a squarefree binary seed with index divisible by four, the prime
factors cannot all have disjoint all-Mersenne branching shifts. -/
theorem cannot_cover_seed {a : ℕ} {R : Finset ℕ} {E : ℕ → Finset ℕ} {t : ℕ → ℕ}
    (ha : 4 ∣ a) (hR : R.Nonempty) (prod_roots : ∏ p ∈ R, p = 2 ^ a + 1)
    (prime : ∀ p ∈ R, p.Prime ∧ 2 < p)
    (shape : ∀ p ∈ R, 0 < t p ∧ 2 ≤ (E p).card ∧
      (∀ e ∈ E p, 2 ≤ e) ∧ p + 1 = 2 ^ t p * ∏ e ∈ E p, (2 ^ e - 1))
    (disjoint : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → Disjoint (E p) (E q)) : False := by
  classical
  let U := R.biUnion E
  have hU : U.Nonempty := by
    obtain ⟨p, hp⟩ := hR
    obtain ⟨e, he⟩ := card_pos.mp (by have := (shape p hp).2.1; omega : 0 < (E p).card)
    exact ⟨e, mem_biUnion.mpr ⟨p, hp, he⟩⟩
  let m := U.min' hU
  obtain ⟨p₀, hp₀, hm₀⟩ := mem_biUnion.mp (min'_mem U hU)
  have hexp (p : ℕ) (hp : p ∈ R) (e : ℕ) (he : e ∈ E p) : m ≤ e :=
    min'_le U e (mem_biUnion.mpr ⟨p, hp, he⟩)
  have hseed (p : ℕ) (hp : p ∈ R) : p ∣ 2 ^ a + 1 :=
    prod_roots ▸ dvd_prod_of_mem id hp
  have hvaluation (p : ℕ) (hp : p ∈ R) {e : ℕ} (he : e ∈ E p)
      (hle : ∀ j ∈ E p, e ≤ j) : (p - 1).factorization 2 = e + 1 := by
    obtain ⟨ht, _, he2, hshift⟩ := shape p hp
    exact (seed_mersenne_minimum (s := 2) (prime p hp).1 (prime p hp).2
      (by decide) ha (hseed p hp) ht he2 he hle hshift).2.1
  have hv₀ : (p₀ - 1).factorization 2 = m + 1 :=
    hvaluation p₀ hp₀ hm₀ (hexp p₀ hp₀)
  obtain ⟨ht, hcard, he2, hshift⟩ := shape p₀ hp₀
  have ht1 := (even_seed_mersenne_branch (prime p₀ hp₀).1 (prime p₀ hp₀).2
    ((by decide : 2 ∣ 4).trans ha) (hseed p₀ hp₀) ht he2 hshift).1
  let P := ∏ e ∈ E p₀, (2 ^ e - 1)
  have hP : p₀ + 1 = 2 * P := by simpa [P, ht1] using hshift
  obtain ⟨j, hj, hjm⟩ := exists_mem_ne (by omega : 1 < (E p₀).card) m
  have hsub : ({m, j} : Finset ℕ) ⊆ E p₀ := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hm₀
    · rwa [mem_singleton.mp hi]
  have hpair : (2 ^ m - 1) * (2 ^ j - 1) ∣ P := by
    have hd := prod_dvd_prod_of_subset _ _ (fun e : ℕ => 2 ^ e - 1) hsub
    rwa [prod_pair hjm.symm] at hd
  have h3 : 3 ≤ 2 ^ j - 1 := by
    have hj2 := Nat.pow_le_pow_right (n := 2) (by decide) (he2 j hj)
    norm_num at hj2
    omega
  have hP3 := (Nat.mul_le_mul_left (2 ^ m - 1) h3).trans
    (Nat.le_of_dvd (by omega : 0 < P) hpair)
  have hlarge : m + 2 ≤ a := by
    by_contra hn
    have hx := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : a ≤ m + 1)
    rw [pow_succ] at hx
    have hpmax := Nat.le_of_dvd (by positivity : 0 < 2 ^ a + 1) (hseed p₀ hp₀)
    have hm2 := Nat.pow_le_pow_right (n := 2) (by decide) (he2 m hm₀)
    norm_num at hm2
    omega
  have hothers (p : ℕ) (hp : p ∈ R) (hne : p ≠ p₀) : p ≡ 1 [MOD 2 ^ (m + 2)] := by
    have hen : (E p).Nonempty := card_pos.mp (by have := (shape p hp).2.1; omega)
    let k := (E p).min' hen
    have hk : k ∈ E p := min'_mem _ _
    have hmk : m < k := by
      apply lt_of_le_of_ne (hexp p hp k hk)
      intro h
      have hk₀ : k ∈ E p₀ := by
        rw [← h]
        exact hm₀
      exact Finset.disjoint_left.mp (disjoint p hp p₀ hp₀ hne) hk hk₀
    have hv := hvaluation p hp hk (fun e he => min'_le _ e he)
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by have := (prime p hp).2; omega : 1 ≤ p)).mpr
    apply (Nat.prime_two.pow_dvd_iff_le_factorization (by
      have := (prime p hp).2
      omega : p - 1 ≠ 0)).mpr
    omega
  have hc := Nat.prod_modEq_single (s := R) (f := id) (a := p₀)
    (fun h => False.elim (h hp₀)) hothers
  rw [show (∏ p ∈ R, id p) = 2 ^ a + 1 by exact prod_roots] at hc
  have hzero : 1 ≡ 2 ^ a + 1 [MOD 2 ^ (m + 2)] := by
    apply (Nat.modEq_iff_dvd' (Nat.succ_le_succ (Nat.zero_le (2 ^ a)))).mpr
    simpa using Nat.pow_dvd_pow 2 hlarge
  have hbad := (Nat.modEq_iff_dvd' (by have := (prime p₀ hp₀).2; omega : 1 ≤ p₀)).mp (hzero.trans hc)
  have hvbad := (Nat.prime_two.pow_dvd_iff_le_factorization (by
    have := (prime p₀ hp₀).2
    omega : p₀ - 1 ≠ 0)).mp hbad
  omega


open ArithmeticFunction
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (odd_balance_eq)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1
  (factorization_prime_prod unique_shift_parent)

private theorem some_other_seed_factor {a c : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (ha4 : 4 ∣ a) (hc : Odd c) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    ∃ p ∈ (2 ^ a + 1).primeFactors,
      ¬ (p ∈ S ∧ ∃ (t : ℕ) (E : Finset ℕ),
        0 < t ∧ 2 ≤ E.card ∧ (∀ e ∈ E, 2 ≤ e ∧ 2 ^ e - 1 ∈ S) ∧
        p + 1 = 2 ^ t * ∏ e ∈ E, (2 ^ e - 1)) := by
  classical
  let Q : ℕ := 2 ^ a + 1
  let R := Q.primeFactors
  by_contra! hgood
  have hne2 (r : ℕ) (hr : r ∈ S) : r ≠ 2 := by
    intro he
    exact (hS r hr).2 (he ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hodd := odd_balance_eq ha hc (fun r hr => ⟨(hS r hr).1, hne2 r hr⟩) hbal
  have hdiv : Q ∣ c * ∏ r ∈ S, r := by
    rw [← hodd]
    exact (dvd_mul_right Q _).trans (dvd_mul_right _ _)
  have hprod0 : (∏ r ∈ S, r) ≠ 0 := prod_ne_zero_iff.mpr fun r hr => (hS r hr).1.ne_zero
  have hQ0 : Q ≠ 0 := by dsimp [Q]; positivity
  have hsf : Squarefree Q := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hsq
    have hrR : r ∈ R := Nat.mem_primeFactors.mpr ⟨hr, (dvd_mul_right r r).trans hsq, hQ0⟩
    have hrS : r ∈ S := (hgood r hrR).1
    have hval := (Nat.factorization_le_iff_dvd (mul_ne_zero hr.ne_zero hr.ne_zero)
      (mul_ne_zero hc.pos.ne' hprod0)).mpr (hsq.trans hdiv) r
    rw [← pow_two, hr.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_mul hc.pos.ne' hprod0, Finsupp.add_apply,
      factorization_prime_prod (fun r hr => (hS r hr).1), if_pos hrS,
      Nat.factorization_eq_zero_of_not_dvd (fun d => (hS r hrS).2 (dvd_mul_of_dvd_right d _)),
      zero_add] at hval
    omega
  have hR : R.Nonempty := Nat.nonempty_primeFactors.mpr
    (Nat.lt_succ_of_le (Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ) ^ a)))
  have hp (r : ℕ) (hr : r ∈ R) : r.Prime ∧ 2 < r := by
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hn := hne2 r (hgood r hr).1
    exact ⟨hrp, lt_of_le_of_ne hrp.two_le hn.symm⟩
  have shapes (p : ℕ) : ∃ (t : ℕ) (E : Finset ℕ), p ∈ R →
      0 < t ∧ 2 ≤ E.card ∧ (∀ e ∈ E, 2 ≤ e ∧ 2 ^ e - 1 ∈ S) ∧
      p + 1 = 2 ^ t * ∏ e ∈ E, (2 ^ e - 1) := by
    by_cases h : p ∈ R
    · obtain ⟨_, t, E, hT⟩ := hgood p h
      exact ⟨t, E, fun _ => hT⟩
    · exact ⟨0, ∅, fun hm => (h hm).elim⟩
  choose t E spec using shapes
  apply cannot_cover_seed (E := E) (t := t) ha4 hR
    (Nat.prod_primeFactors_of_squarefree hsf) hp
  · intro p hp'
    obtain ⟨ht, hcard, hm, hshift⟩ := spec p hp'
    exact ⟨ht, hcard, fun e he => (hm e he).1, hshift⟩
  · intro p hp' q hq hne
    apply Finset.disjoint_left.mpr
    intro e he hqe
    have heS := ((spec p hp').2.2.1 e he).2
    have hdp : 2 ^ e - 1 ∣ p + 1 := by
      rw [(spec p hp').2.2.2]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun e : ℕ => 2 ^ e - 1) he) _
    have hdq : 2 ^ e - 1 ∣ q + 1 := by
      rw [(spec q hq).2.2.2]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun e : ℕ => 2 ^ e - 1) hqe) _
    exact hne (unique_shift_parent ha hc hS hbal heS (hgood p hp').1 (hgood q hq).1
      (by simpa only [Nat.add_comm] using hdp) (by simpa only [Nat.add_comm] using hdq))

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ¬ 4 ∣ a →
      (∑ p ∈ S.filter (fun p => 3 ≤ cardFactors (ordCompl[2] (1 + p))),
        ((S.filter (fun r => r ∣ 1 + p)).card - 1)) ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      4 ∣ a →
      (∃ p ∈ (2 ^ a + 1).primeFactors,
        ¬ (p ∈ S ∧ ∃ (t : ℕ) (E : Finset ℕ),
          0 < t ∧ 2 ≤ E.card ∧ (∀ e ∈ E, 2 ≤ e ∧ 2 ^ e - 1 ∈ S) ∧
          p + 1 = 2 ^ t * ∏ e ∈ E, (2 ^ e - 1))) →
      (∑ p ∈ S.filter (fun p => 3 ≤ cardFactors (ordCompl[2] (1 + p))),
        ((S.filter (fun r => r ∣ 1 + p)).card - 1)) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 c hc hcore
  obtain ⟨K, hK⟩ := h1 c hc hcore
  obtain ⟨L, hL⟩ := h2 c hc hcore
  refine ⟨max K L, ?_⟩
  intro a S
  dsimp only
  intro ha hSc hI hS hbal
  by_cases h4 : 4 ∣ a
  · have hp := some_other_seed_factor (by omega : 0 < a) h4 hc hS hbal
    exact (hL a S ha hSc hI hS hbal h4 hp).trans (le_max_right _ _)
  · exact (hK a S ha hSc hI hS hbal h4).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1_H2_R4
