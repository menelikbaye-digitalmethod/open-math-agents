import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! For each small repeated prime r dividing the base-two component, the seed
contributes exactly one plus the multiplicity of r in the exponent of two.
This gives the exact outstanding multiplicity to be supplied by odd primes.
The pure case forces the full remaining power of r into the exponent. In
the mixed case at least one other odd component must supply r.

The finite residue check covers every integer congruent to one modulo 32
in the required range. The proof uses Euler's theorem and odd-prime LTE.
The specific prime 65537 motivated the accounting in team note #209396.
The unitary Euler product used below is from the merged ancestor reduction. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R3

def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    r ∣ 2 ^ padicValNat 2 n + 1 → r % 32 = 1 → ¬ 16384 ∣ padicValNat 2 n → r ^ (n.factorization r - 1) ∣ (padicValNat 2 n) →
    n.factorization r = 1 + (padicValNat 2 n).factorization r →
    (∀ p ∈ ((n.primeFactors.erase 2).erase r), ¬ r ∣ 1 + p ^ n.factorization p) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    r ∣ 2 ^ padicValNat 2 n + 1 → r % 32 = 1 → ¬ 16384 ∣ padicValNat 2 n → (∃ p ∈ ((n.primeFactors.erase 2).erase r), r ∣ 1 + p ^ n.factorization p) →
    n.factorization r = 1 + (padicValNat 2 n).factorization r +
      ∑ p ∈ ((n.primeFactors.erase 2).erase r), (1 + p ^ n.factorization p).factorization r →
    1 + (padicValNat 2 n).factorization r < n.factorization r → padicValNat 2 n ≤ A


set_option maxRecDepth 48000 in
set_option maxHeartbeats 8000000 in
lemma checked_residues : (List.range 7816).all (fun k => let s := 32*(k+1)+1; decide (2^(s-1) % (s^2) ≠ 1)) = true := by decide +kernel

lemma no_wieferich {r : ℕ} (hr : 1 < r) (hcap : r < 250100) (hmod : r % 32 = 1) :
    ¬ 2 ^ (r-1) ≡ 1 [MOD r^2] := by
  have hk : r / 32 - 1 < 7816 := by omega
  have h := List.all_eq_true.mp checked_residues (r/32-1) (List.mem_range.mpr hk)
  have heq : 32*(r/32-1+1)+1 = r := by omega
  simp only [heq, decide_eq_true_eq] at h
  change 2^(r-1) % (r^2) ≠ 1 % (r^2)
  rwa [Nat.mod_eq_of_lt (by nlinarith : 1 < r^2)]

lemma exponent_of_square {r a : ℕ} (hp : r.Prime) (hn2 : r ≠ 2)
    (hnw : ¬ 2 ^ (r-1) ≡ 1 [MOD r^2])
    (hs : r^2 ∣ 2^a + 1) : r ∣ a := by
  by_contra ha
  let x : ZMod (r^2) := 2
  have hx : x^a+1=0 := by
    simpa [x] using (ZMod.natCast_eq_zero_iff _ _).mpr hs
  have horder : orderOf x ∣ 2*a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul]
    have hm : x^a = -1 := eq_neg_of_add_eq_zero_left hx
    rw [hm]; norm_num
  have hc : Nat.Coprime 2 r := (hp.coprime_iff_not_dvd.mpr
    (fun h => hn2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm
  have he := Nat.ModEq.pow_totient (hc.pow_right 2)
  rw [Nat.totient_prime_pow_succ hp 1, pow_one] at he
  have hbound : orderOf x ∣ r*(r-1) := by
    apply orderOf_dvd_of_pow_eq_one
    simpa [x] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  have hcop : Nat.Coprime (orderOf x) r := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp (hd.trans horder) with hh | hh
    · exact hn2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)
    · exact ha hh
  have hd := hcop.dvd_of_dvd_mul_left hbound
  apply hnw
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa [x] using (orderOf_dvd_iff_pow_eq_one.mp hd)


lemma seed_valuation {r a : ℕ} (hp : r.Prime) (hn2 : r ≠ 2) (ha : a ≠ 0)
    (hcap : r < 250100) (hmod : r % 32 = 1) (hd : r ∣ 2^a+1) :
    (2^a+1).factorization r = 1+a.factorization r := by
  let : Fact r.Prime := ⟨hp⟩
  let b := ordCompl[r] a
  let v := a.factorization r
  have hv : b * r^v = a := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self a r
  have hb : ¬ r ∣ b := Nat.not_dvd_ordCompl hp ha
  have hred : r ∣ 2^b+1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [← hv, pow_mul] at hh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      ZMod.pow_card_pow] using hh
  have hnw := no_wieferich hp.one_lt hcap hmod
  have hns : ¬ r^2 ∣ 2^b+1 := fun h => hb (exponent_of_square hp hn2 hnw h)
  have hne : 2^b+1 ≠ 0 := by positivity
  have hle : ¬ 2 ≤ (2^b+1).factorization r := fun h => hns ((hp.pow_dvd_iff_le_factorization hne).mpr h)
  have hge : 1 ≤ (2^b+1).factorization r := (hp.pow_dvd_iff_le_factorization hne).mp (by simpa using hred)
  have hbase : (2^b+1).factorization r = 1 := by omega
  have hx : ¬ r ∣ 2^b := by
    intro h
    exact hn2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have ho := hp.odd_of_ne_two hn2
  have h := padicValNat.pow_add_pow ho hred hx (ho.pow (n := v))
  simp only [one_pow, ← pow_mul, hv, ← Nat.factorization_def _ hp,
    Nat.factorization_pow_self hp, hbase] at h
  exact h


lemma source_account {n r : ℕ} (hp : r.Prime) (hne2 : r ≠ 2)
    (hn : n ≠ 0) (htwo : 2 ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hs : (2 ^ padicValNat 2 n + 1).factorization r =
      1 + (padicValNat 2 n).factorization r) :
    n.factorization r = 1 + (padicValNat 2 n).factorization r +
      ∑ p ∈ ((n.primeFactors.erase 2).erase r), (1 + p ^ n.factorization p).factorization r := by
  classical
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization r
  have hsum := congrArg (fun m : ℕ => m.factorization r) hprod
  rw [Nat.factorization_prod_apply (by intros; positivity), Nat.factorization_mul (by decide) hn,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_lt (show 2 < r by have := hp.two_le; omega),
    zero_add] at hsum
  change ∑ p ∈ n.primeFactors, f p = n.factorization r at hsum
  have htwo' : f 2 = 1 + (padicValNat 2 n).factorization r := by
    simpa [f, Nat.factorization_def n Nat.prime_two, add_comm] using hs
  have hex : n.factorization r ≠ 0 := Finsupp.mem_support_iff.mp
    (show r ∈ n.factorization.support by simpa using hr)
  have hself : f r = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [add_comm]
    exact fun h => hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self r hex)).mp h)
  have hsplit := Finset.add_sum_erase n.primeFactors f htwo
  have hsplit' := Finset.add_sum_erase (n.primeFactors.erase 2) f (Finset.mem_erase.mpr ⟨hne2, hr⟩)
  change n.factorization r = 1 + (padicValNat 2 n).factorization r +
    ∑ p ∈ ((n.primeFactors.erase 2).erase r), f p
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2.H1 := by
  classical
  intro pure mixed r hcap
  obtain ⟨B, hB⟩ := pure r hcap
  obtain ⟨C, hC⟩ := mixed r hcap
  refine ⟨max B C, ?_⟩
  intro n hn hs S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hq h223 h991 h1783 h48 ht hc hr hbase h32 htop
  obtain ⟨hp, hn2, hrsq⟩ := (hS r).mp hr
  have hn0 : n ≠ 0 := by
    intro hnz
    rw [hnz, padicValNat_zero_right] at h48
    exact (by decide : ¬ 48 ≤ 0) h48
  have ha0 : padicValNat 2 n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 48) h48)
  have htmem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_def n Nat.prime_two]
    exact ha0
  have hrmem := Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self r (by decide : 2 ≠ 0)).trans hrsq,hn0⟩
  have hval := seed_valuation hp hn2 ha0 hcap h32 hbase
  have account := source_account hp hn2 hn0 htmem hrmem
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn) hval
  by_cases other : ∃ p ∈ ((n.primeFactors.erase 2).erase r), r ∣ 1 + p ^ n.factorization p
  · obtain ⟨p, hpm, hd⟩ := other
    have hpos := hp.factorization_pos_of_dvd (by positivity : 1 + p ^ n.factorization p ≠ 0) hd
    have hle := Finset.single_le_sum (f := fun q : ℕ => (1+q^n.factorization q).factorization r)
      (fun q _ => Nat.zero_le _) hpm
    exact (hC n hn hs S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hq h223 h991 h1783 h48 ht hc hr hbase h32 htop
      ⟨p,hpm,hd⟩ account (by rw [account]; exact Nat.lt_add_of_pos_right (lt_of_lt_of_le hpos hle))).trans (le_max_right ..)
  · push Not at other
    have hz : (∑ p ∈ ((n.primeFactors.erase 2).erase r), (1+p^n.factorization p).factorization r) = 0 :=
      Finset.sum_eq_zero fun p h => Nat.factorization_eq_zero_of_not_dvd (other p h)
    rw [hz,add_zero] at account
    have hpow : r ^ (n.factorization r - 1) ∣ (padicValNat 2 n) := by
      apply (hp.pow_dvd_iff_le_factorization ha0).mpr
      rw [account, Nat.add_comm 1, Nat.add_sub_cancel]
    exact (hB n hn hs S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hq h223 h991 h1783 h48 ht hc hr hbase h32 htop
      hpow account other).trans (le_max_left ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R3
