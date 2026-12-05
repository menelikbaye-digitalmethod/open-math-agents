import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2

-- Credit: @Rexarrior

/-! Fermat strata in the unitary-perfect case with a unique residue-two seed prime. -/

namespace OMA.Erdos1052LargePair

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- The simple prime 5 has already supplied the only factor 3. -/
theorem unique_seed_residue {n z w : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ ({z,w} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hz : 128 ≤ z) (hw : 128 ≤ w) (h5 : 5 ∣ n) (ha : 0 < padicValNat 2 n)
    (ha4 : 4 ∣ padicValNat 2 n) (hwn : ¬ w ∣ 2^padicValNat 2 n + 1)
    {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (hd : p ∣ 2^padicValNat 2 n + 1) : p = z := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 2 ha.ne')).mp hd)
  have hp5 : p ≠ 5 := by
    rintro rfl
    obtain ⟨j, hj⟩ := ha4
    have hz0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz0
    rw [hj, pow_mul, show (2 : ZMod 5)^4 = 1 by decide, one_pow] at hz0
    exact (by decide : (1 : ZMod 5) + 1 ≠ 0) hz0
  by_contra hpz
  have hpw : p ≠ w := fun he => hwn (he ▸ hd)
  have hn2 : 2 ∣ n := dvd_of_one_le_padicValNat ha
  obtain ⟨K, K', P, hP, hK, _, _, E, mem⟩ := setup7 h hS hn2
  obtain ⟨_, root, uniqueParent, _⟩ := facts hP hK E
  have m5 := (mem 5).mpr ⟨by decide, by decide, h5, by simp only [Finset.mem_insert, Finset.mem_singleton]; omega⟩
  have mp : p ∈ P := root p hp hp2 (by simp [hpz, hpw]) hd
  have he := uniqueParent 3 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) p mp 5 m5
    (by omega) (by decide)
  exact hp5 he

theorem fermat_dvd {a t b : ℕ} (ha : a = 2^t*b) (hb : Odd b) :
    Nat.fermatNumber t ∣ 2^a+1 := by
  have h := hb.nat_add_dvd_pow_add_pow (2^(2^t)) 1
  rw [one_pow, ← pow_mul, ← ha] at h
  exact h

theorem fermat_mod_three {t : ℕ} (ht : 0 < t) : Nat.fermatNumber t % 3 = 2 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  subst t
  change (2 ^ (2 ^ (k+1)) + 1) % 3 = 2
  rw [pow_succ (2:ℕ) k, mul_comm (2^k) 2, pow_mul]
  change (2^2)^(2^k) + 1 ≡ 1 + 1 [MOD 3]
  simpa only [one_pow] using ((show 2^2 ≡ 1 [MOD 3] by decide).pow (2^k)).add_right 1

theorem seed_in_fermat {a t b z : ℕ} (ha : a = 2^t*b) (hb : Odd b) (ht : 0 < t)
    (hu : ∀ p, p.Prime → p % 3 = 2 → p ∣ 2^a+1 → p = z) :
    z ∣ Nat.fermatNumber t := by
  obtain ⟨p, hp, hd, hr⟩ := exists_prime_mod3 _ (fermat_mod_three ht)
  rwa [hu p hp hr (hd.trans (fermat_dvd ha hb))] at hd

private theorem dvd_fermat_of_zmod {p t : ℕ}
    (h : (2 : ZMod p)^(2^t : ℕ) + 1 = 0) : p ∣ Nat.fermatNumber t := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  simpa only [Nat.fermatNumber, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using h

theorem fermat_pair_impossible {a t b z d e : ℕ}
    (ha : a = 2^t*b) (hb : Odd b)
    (hu : ∀ p, p.Prime → p % 3 = 2 → p ∣ 2^a+1 → p = z)
    (hd : d ∣ Nat.fermatNumber t) (he : e ∣ Nat.fermatNumber t)
    (hd3 : d % 3 = 2) (he3 : e % 3 = 2) (hde : d.Coprime e) : False := by
  obtain ⟨p, hp, hpd, hp3⟩ := exists_prime_mod3 d hd3
  obtain ⟨q, hq, hqe, hq3⟩ := exists_prime_mod3 e he3
  have ht := fermat_dvd ha hb
  have hpz := hu p hp hp3 (hpd.trans (hd.trans ht))
  have hqz := hu q hq hq3 (hqe.trans (he.trans ht))
  subst p
  subst q
  have h := Nat.dvd_gcd hpd hqe
  rw [show d.gcd e = 1 from hde] at h
  exact hp.not_dvd_one h

/-- Each of these Fermat numbers contains two coprime divisors congruent to 2 modulo 3. -/
theorem exclude_fermat_strata {a t b z : ℕ}
    (ha : a = 2^t*b) (hb : Odd b)
    (hu : ∀ p, p.Prime → p % 3 = 2 → p ∣ 2^a+1 → p = z) :
    t ≠ 18 ∧ t ≠ 19 ∧ t ≠ 25 ∧ t ≠ 30 ∧ t ≠ 36 ∧ t ≠ 77 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro ht <;> subst t
  · exact fermat_pair_impossible ha hb hu
      (dvd_fermat_of_zmod (p:=13631489) (by reduce_mod_char))
      (dvd_fermat_of_zmod (p:=81274690703860512587777) (by reduce_mod_char))
      (by decide) (by decide) (by decide)
  · exact fermat_pair_impossible ha hb hu
      (dvd_fermat_of_zmod (p:=70525124609) (by reduce_mod_char))
      (dvd_fermat_of_zmod (p:=37590055514133754286524446080499713) (by reduce_mod_char))
      (by decide) (by decide) (by decide)
  · exact fermat_pair_impossible ha hb hu
      (dvd_fermat_of_zmod (p:=25991531462657) (by reduce_mod_char))
      (dvd_fermat_of_zmod (p:=204393464266227713) (by reduce_mod_char))
      (by decide) (by decide) (by decide)
  · exact fermat_pair_impossible ha hb hu
      (dvd_fermat_of_zmod (p:=640126220763137) (by reduce_mod_char))
      (dvd_fermat_of_zmod (p:=1095981164658689) (by reduce_mod_char))
      (by decide) (by decide) (by decide)
  · exact fermat_pair_impossible ha hb hu
      (dvd_fermat_of_zmod (p:=2748779069441) (by reduce_mod_char))
      (dvd_fermat_of_zmod (p:=1033434552359452673) (by reduce_mod_char))
      (by decide) (by decide) (by decide)
  · exact fermat_pair_impossible ha hb hu
      (dvd_fermat_of_zmod (p:=256896736668108699625062401) (by reduce_mod_char))
      (dvd_fermat_of_zmod (p:=3590715923977960355577974656860161) (by reduce_mod_char))
      (by decide) (by decide) (by decide)

theorem valuation_ge_twenty {a t b z : ℕ}
    (ha : a = 2^t*b) (hb : Odd b) (h18 : 2^18 ∣ a)
    (hu : ∀ p, p.Prime → p % 3 = 2 → p ∣ 2^a+1 → p = z) :
    20 ≤ t := by
  have ht18 : 18 ≤ t := by
    by_contra! h
    have hd : 2^(t+1) ∣ a := (pow_dvd_pow 2 (by omega : t+1 ≤ 18)).trans h18
    rw [ha, pow_succ] at hd
    have hdb : 2 ∣ b := Nat.dvd_of_mul_dvd_mul_left (by positivity) hd
    exact (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr hdb)
  have hne := exclude_fermat_strata ha hb hu
  omega


private theorem exclude_small_seed {z k : ℕ} (hp : z.Prime) (hr : z % 3 = 2)
    (hz : z = k * 4194304 + 1) (hb : z < 54525953) : False := by
  have hk : k ≤ 12 := by omega
  subst z
  interval_cases k <;> first
    | (norm_num at hr; done)
    | exact Nat.not_prime_of_dvd_of_lt (m:=5) (by decide) (by decide) (by decide) hp
    | exact Nat.not_prime_of_dvd_of_lt (m:=97) (by decide) (by decide) (by decide) hp
    | exact Nat.not_prime_of_dvd_of_lt (m:=37) (by decide) (by decide) (by decide) hp
    | exact Nat.not_prime_of_dvd_of_lt (m:=7) (by decide) (by decide) (by decide) hp

theorem scaled_high_seed {t z : ℕ} (ht : 20 ≤ t) (hp : z.Prime)
    (hr : z % 3 = 2) (hd : z ∣ Nat.fermatNumber t) : 54525953 ≤ z := by
  obtain ⟨m, hm⟩ := Nat.fermat_primeFactors_one_lt t z (by omega) hp hd
  have hpw : (2:ℕ)^22 ∣ (2:ℕ)^(t+2) := pow_dvd_pow 2 (by omega)
  have heq : z - 1 = m * 2^(t+2) := by rw [hm, Nat.add_sub_cancel]
  obtain ⟨k, hk⟩ := hpw.trans (show 2^(t+2) ∣ z-1 from ⟨m, heq.trans (Nat.mul_comm _ _)⟩)
  have heq' : z - 1 = k * 4194304 := hk.trans (Nat.mul_comm _ _)
  have hform := (Nat.sub_eq_iff_eq_add hp.one_le).mp heq'
  exact le_of_not_gt (fun hb => exclude_small_seed hp hr hform hb)

private theorem partner_prime_gap {w : ℕ} (hp : w.Prime) (hlo : 24989 < w) : 25013 ≤ w := by
  by_contra! hhi
  interval_cases w <;> norm_num at hp

theorem small_partner_le {z w : ℕ} (hz : 54525953 ≤ z) (hw : w.Prime)
    (ht : 5001 / 5000 < ∏ p ∈ ({z,w} : Finset ℕ), (1 + 5 / (p : ℚ)))
    (hb : w ≤ 25085) : w ≤ 24989 := by
  have hne : z ≠ w := ne_of_gt (hb.trans_lt ((by decide : 25085 < 54525953).trans_le hz))
  rw [Finset.prod_pair hne] at ht
  by_contra! hbad
  have hw' := partner_prime_gap hw hbad
  have hzq : (54525953:ℚ) ≤ z := by exact_mod_cast hz
  have hwq : (25013:ℚ) ≤ w := by exact_mod_cast hw'
  have h3 : 1 + 5 / (z : ℚ) ≤ 1 + 5 / 54525953 := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5)
      (by norm_num : (0:ℚ) < 54525953) hzq
    simpa only [add_comm] using add_le_add_left h 1
  have h4 : 1 + 5 / (w : ℚ) ≤ 1 + 5 / 25013 := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 5)
      (by norm_num : (0:ℚ) < 25013) hwq
    simpa only [add_comm] using add_le_add_left h 1
  have hmul := mul_le_mul h3 h4 (by positivity : 0 ≤ 1 + 5 / (w : ℚ))
    (by norm_num : 0 ≤ (1 + 5 / 54525953 : ℚ))
  have bound : (1 + 5 / 54525953 : ℚ) * (1 + 5 / 25013 : ℚ) ≤ 5001 / 5000 := by norm_num
  exact ht.not_ge (hmul.trans bound)


/-- When the z-component supplies w, the order at the small prime bounds the dyadic exponent. -/
theorem cross_donor_order {z w e : ℕ} (hwp : w.Prime) (hw2 : w ≠ 2) (hw : w ≤ 24989)
    (he0 : e ≠ 0) (he : Even e) (hd : w ∣ z^e+1) :
    ∃ s k : ℕ, 1 ≤ s ∧ s ≤ 13 ∧ Odd k ∧ e = 2^s*k ∧ 2^(s+1) ∣ w-1 := by
  obtain ⟨s, k, hk, heq⟩ := Nat.exists_eq_two_pow_mul_odd he0
  have hs : 1 ≤ s := by
    by_contra! hs
    have h0 : s = 0 := by omega
    subst s
    simp at heq
    exact (Nat.not_even_iff_odd.mpr hk) (heq ▸ he)
  have hd' : w ∣ (z^k)^(2^s)+1 := by
    rw [← pow_mul, mul_comm k (2^s), ← heq]
    exact hd
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hwp hw2 hd'
  have hsub : w - 1 = j * 2^(s+1) := by omega
  have horder : 2^(s+1) ∣ w-1 := ⟨j, hsub.trans (Nat.mul_comm _ _)⟩
  have hs' : s ≤ 13 := by
    by_contra! hh
    have hp : (2:ℕ)^15 ∣ 2^(s+1) := pow_dvd_pow 2 (by omega)
    have := Nat.le_of_dvd (by have := hwp.one_lt; omega : 0 < w-1) (hp.trans horder)
    omega
  exact ⟨s,k,hs,hs',hk,heq,horder⟩

end OMA.Erdos1052LargePair



/- Odd valuation balance and finite successor checks for the two-prime kernel. -/

namespace OMA.Erdos1052HighSupplier

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

theorem odd_valuation_balance {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    n.factorization q = ∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization q := by
  have eq : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n := by
    simpa only [add_comm] using prod_eq_two_mul h
  have e := congrArg (fun k : ℕ => k.factorization q) eq
  change (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)).factorization q = (2 * n).factorization q at e
  rw [Nat.factorization_prod (g := fun p => p ^ n.factorization p + 1) (fun p _ => Nat.succ_ne_zero _), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide) h.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun d => hq2 ((Nat.prime_dvd_prime_iff_eq
      hq Nat.prime_two).mp d)), zero_add] at e
  exact e.symm

private theorem component_not_self {n p : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : n ≠ 0) :
    ¬ p ∣ (p ^ n.factorization p + 1) := by
  have hf := hp.factorization_pos_of_dvd hn hd
  exact fun h => hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p hf.ne')).mp h)

theorem component_odd_prime_dvd {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpd : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ (p ^ n.factorization p + 1)) : q ∣ n := by
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩
  have hle : (p ^ n.factorization p + 1).factorization q ≤ n.factorization q := by
    rw [odd_valuation_balance h hq hq2]
    exact Finset.single_le_sum (f := fun i => ((i ^ n.factorization i + 1)).factorization q) (fun _ _ => Nat.zero_le _) hm
  exact (hq.dvd_iff_one_le_factorization h.2.ne').mpr
    ((hq.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp hd |>.trans hle)

theorem exact_nonseed_valuation {n w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hw : w.Prime) (hw2 : w ≠ 2) (hn2 : 2 ∣ n) (hwn : w ∣ n)
    (hseed : ¬ w ∣ 2 ^ padicValNat 2 n + 1) :
    n.factorization w = ∑ p ∈ (n.primeFactors.erase 2).erase w,
      (p ^ n.factorization p + 1).factorization w := by
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hn2, h.2.ne'⟩
  have mw := Finset.mem_erase.mpr ⟨hw2, Nat.mem_primeFactors.mpr ⟨hw, hwn, h.2.ne'⟩⟩
  rw [odd_valuation_balance h hw hw2, ← Finset.sum_erase_add _ _ m2,
    ← Finset.sum_erase_add _ _ mw]
  have hs : (2 ^ n.factorization 2 + 1).factorization w = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rwa [Nat.factorization_def n Nat.prime_two]
  rw [hs, Nat.factorization_eq_zero_of_not_dvd (component_not_self hw hwn h.2.ne'), add_zero,
    add_zero]

theorem simple_of_not_kernel {n p z w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ ({z,w} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpd : p ∣ n) (hpz : p ≠ z) (hpw : p ≠ w) :
    n.factorization p = 1 := by
  have hpos := hp.factorization_pos_of_dvd h.2.ne' hpd
  have hnot : ¬ 2 ≤ n.factorization p := by
    intro hf
    have hm := (hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization h.2.ne').mpr hf⟩
    simp [hpz, hpw] at hm
  omega

theorem split_nonseed_valuation {n z w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ ({z,w} : Finset ℕ) ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hne : z ≠ w) (hn2 : 2 ∣ n) (hseed : ¬ w ∣ 2 ^ padicValNat 2 n + 1) :
    n.factorization w = (z ^ n.factorization z + 1).factorization w +
      ∑ p ∈ (((n.primeFactors.erase 2).erase w).erase z), (p + 1).factorization w := by
  obtain ⟨wP, w2, wSq⟩ := (hS w).mp (by simp)
  obtain ⟨zP, z2, zSq⟩ := (hS z).mp (by simp)
  have hwn := (dvd_pow_self w (by decide : 2 ≠ 0)).trans wSq
  have hzn := (dvd_pow_self z (by decide : 2 ≠ 0)).trans zSq
  have mz := Finset.mem_erase.mpr ⟨hne,
    Finset.mem_erase.mpr ⟨z2, Nat.mem_primeFactors.mpr ⟨zP, hzn, h.2.ne'⟩⟩⟩
  rw [exact_nonseed_valuation h wP w2 hn2 hwn hseed, ← Finset.sum_erase_add _ _ mz, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hpz, hpw, hp2, hm⟩ := by simpa only [Finset.mem_erase] using hp
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hm
  rw [simple_of_not_kernel h hS hpp hp2 hpd hpz hpw, pow_one]

end OMA.Erdos1052HighSupplier
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1

open OMA.Erdos1052LargePair
open OMA.Erdos1052HighSupplier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (adm_ge_2100)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n z w t b : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {z,w}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    20 ≤ t → Odd b → a = 2^t*b → t ≠ 25 → t ≠ 30 → t ≠ 36 → t ≠ 77 →
    z ∣ Nat.fermatNumber t → z % 3 = 2 → 54525953 ≤ z →
    2100 ≤ w → w ≤ 24989 → ¬ w ∣ 2^a + 1 →
    w ∣ z ^ n.factorization z + 1 →
    (∃ s k : ℕ, 1 ≤ s ∧ s ≤ 13 ∧ Odd k ∧ n.factorization z = 2^s*k ∧
      2^(s+1) ∣ w-1) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n z w t b : ℕ,
    let a := padicValNat 2 n
    let S : Finset ℕ := {z,w}
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    20 ≤ t → Odd b → a = 2^t*b → t ≠ 25 → t ≠ 30 → t ≠ 36 → t ≠ 77 →
    z ∣ Nat.fermatNumber t → z % 3 = 2 → 54525953 ≤ z →
    2100 ≤ w → w ≤ 24989 → ¬ w ∣ 2^a + 1 →
    ¬ w ∣ z ^ n.factorization z + 1 →
    n.factorization w =
      ∑ p ∈ (((n.primeFactors.erase 2).erase w).erase z), (p + 1).factorization w → a ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max B C, ?_⟩
  intro n z w
  dsimp only
  intro hperf hsq hS hmin hprod h3 h5 h7 h19 h31 h223 h607 hsmall hN
    h48 hthick h18 hzd hz3 hzmin hwmax hwn
  let a := padicValNat 2 n
  let S : Finset ℕ := {z,w}
  have ha : 0 < a := lt_of_lt_of_le (by decide : 0 < 48) h48
  have ha4 : 4 ∣ a := (by decide : 4 ∣ (2:ℕ)^18).trans h18
  have hn2 : 2 ∣ n := dvd_of_one_le_padicValNat ha
  have hzmem : z ∈ S := by simp [S]
  have hwmem : w ∈ S := by simp [S]
  have hzp := ((hS z).mp hzmem).1
  have hwp := ((hS w).mp hwmem).1
  have hw2 := ((hS w).mp hwmem).2.1
  have hbig := adm_ge_2100 (N := S)
    (fun p hp => ⟨((hS p).mp hp).1, hmin p hp⟩) hprod
  have hwmin := hbig w hwmem
  have hwz' : w < z := hwmax.trans_lt ((by decide : 25085 < 7340033).trans_le hzmin)
  have hne : z ≠ w := ne_of_gt hwz'
  have hu : ∀ p : ℕ, p.Prime → p % 3 = 2 → p ∣ 2^a+1 → p = z := fun _ =>
    unique_seed_residue hperf hS (hmin z hzmem).1 (hmin w hwmem).1 h5 ha ha4 hwn
  obtain ⟨t, b, hb, hab⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have ht := valuation_ge_twenty hab hb h18 hu
  obtain ⟨_, _, h25, h30, h36, h77⟩ := exclude_fermat_strata hab hb hu
  have hF := seed_in_fermat hab hb (lt_of_lt_of_le (by decide : 0 < 20) ht) hu
  have hlarge := scaled_high_seed ht hzp hz3 hF
  have hwm := small_partner_le hlarge hwp hthick hwmax
  have hze : Even (n.factorization z) :=
    (hN S (show S ⊆ S from Finset.Subset.rfl) (fun p hp => ⟨((hS p).mp hp).1, hmin p hp⟩) hprod).2 z hzmem hz3
  have hB' := hB n z w t b hperf hsq hS hmin hprod h3 h5 h7 h19 h31 h223 h607 hsmall hN
    hthick ht hb hab h25 h30 h36 h77 hF hz3 hlarge hwmin hwm hwn
  have hC' := hC n z w t b hperf hsq hS hmin hprod h3 h5 h7 h19 h31 h223 h607 hsmall hN
    hthick ht hb hab h25 h30 h36 h77 hF hz3 hlarge hwmin hwm hwn
  by_cases hwz : w ∣ z ^ n.factorization z + 1
  · have hznotzero : n.factorization z ≠ 0 := by
      have hzs := ((hS z).mp hzmem).2.2
      have hzexp := (hzp.pow_dvd_iff_le_factorization hperf.2.ne').mp hzs
      exact (lt_of_lt_of_le (by decide : 0 < 2) hzexp).ne'
    have horder := cross_donor_order hwp hw2 hwm hznotzero hze hwz
    exact (hB' hwz horder).trans (le_max_left B C)
  · have hsum := split_nonseed_valuation hperf hS hne hn2 hwn
    rw [Nat.factorization_eq_zero_of_not_dvd hwz, zero_add] at hsum
    exact (hC' hwz hsum).trans (le_max_right B C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1
