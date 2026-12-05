import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
The successor of the repeated prime 65537 forces a group of odd components
when its exponent is an odd multiple of a certified index. A forbidden prime
of a new component's successor rules out every odd exponent of that component.
The same is true of 3, whose sole copy already comes from 5.

The joint admissibility product gives upper bounds on the size of the repeated
support. The group size and the lower reciprocal-product bound give lower
bounds. The two remaining bounds distinguish valuation seven of the exponent
from its higher dyadic valuations.

The 3329 and 10753 observations are from @jwekavanagh in #74939.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R3

open Finset
open scoped BigOperators

private theorem odd_prime_from_shift {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hdiv : q ∣ p ^ n.factorization p + 1) : q ∣ n :=
  (Nat.Coprime.dvd_mul_left ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)).mp
    (hdiv.trans (UnitaryForcedKernelPrime.component_dvd hn hp hpn))

private theorem forced_repeated_even {n p d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpn : p ∣ n)
    (hd : d.Prime) (hd2 : d ≠ 2) (hshift : d ∣ p + 1) (hbad : d = 3 ∨ ¬ d ∣ n) :
    p ∈ S ∧ Even (n.factorization p) := by
  have hn0 := hn.2.ne'
  have he : Even (n.factorization p) := by
    apply Nat.not_odd_iff_even.mp
    intro ho
    have hsucc : d ∣ p ^ n.factorization p + 1 := hshift.trans
      (by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow p 1)
    rcases hbad with rfl | hdn
    · have h5p : (5 : ℕ).Prime := by decide
      have h5square : ¬ 5 ^ 2 ∣ n := fun h =>
        (by decide : ¬ 128 ≤ (5 : ℕ)) (hmin _ ((hS 5).mpr ⟨h5p, by decide, h⟩))
      have h5one : n.factorization 5 = 1 := by
        have hlow := h5p.factorization_pos_of_dvd hn0 h5
        have hhigh := mt (h5p.pow_dvd_iff_le_factorization hn0).2 h5square
        omega
      have hpN := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0⟩
      have h5N := Nat.mem_primeFactors.mpr ⟨h5p,h5,hn0⟩
      have hsub : ({p,5} : Finset ℕ) ⊆ n.primeFactors :=
        by simp [Finset.insert_subset_iff,hpN,h5N]
      have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) hsub
      simp only [Finset.prod_pair hp5, h5one, pow_one, add_comm 1 (p^n.factorization p)] at hprod
      have hdvd := (Nat.mul_dvd_mul hsucc (by decide : 3 ∣ 1+5)).trans hprod
      rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hdvd
      have hs : 3^2 ∣ n :=
        (Nat.Coprime.dvd_mul_left (by decide : Nat.Coprime (3*3) 2)).mp hdvd
      exact (by decide : ¬ 128 ≤ (3 : ℕ)) (hmin _ ((hS 3).mpr ⟨hd,hd2,hs⟩))
    · exact hdn (odd_prime_from_shift hn hp hpn hd hd2 hsucc)
  have hpos := hp.factorization_pos_of_dvd hn0 hpn
  have htwo : 2 ≤ n.factorization p := by have := Nat.even_iff.mp he; omega
  exact ⟨(hS p).mpr ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn0).mpr htwo⟩,he⟩

private theorem rank_window {R S : Finset ℕ} {l u : ℕ}
    (hmin : ∀ z ∈ S, S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (hthick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (hk : S.card < 45) (hRS : R ⊆ S)
    (hL : l ≤ R.card ∨ l = R.card + 1 ∧
      ∏ z ∈ R, (1+5/(z : ℚ)) ≤ 5001/5000)
    (hU : u = 45 ∨ 2101/2097 < ∏ z ∈ R, (((z : ℚ)+1)/((z : ℚ)-2-u))) :
    l ≤ S.card ∧ S.card < u := by
  constructor
  · cases hL with
    | inl h => exact h.trans (Finset.card_le_card hRS)
    | inr h =>
      obtain ⟨rfl,hthin⟩ := h
      by_contra! hcard
      have hEq := Finset.eq_of_subset_of_card_le hRS (by omega)
      exact (not_lt_of_ge hthin) (hEq ▸ hthick)
  · cases hU with
    | inl h => exact h.symm ▸ hk
    | inr h =>
      by_contra! hle
      have hpos (z : ℕ) (hz : z ∈ S) : (0 : ℚ) < (z : ℚ)-2-S.card := by
        have hm : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hmin z hz
        linarith
      have hmono (z : ℕ) (hz : z ∈ R) :
          ((z : ℚ)+1)/((z : ℚ)-2-u) ≤ ((z : ℚ)+1)/((z : ℚ)-2-S.card) := by
        have hm : (u : ℚ) ≤ S.card := by exact_mod_cast hle
        exact div_le_div_of_nonneg_left (by positivity) (hpos z (hRS hz)) (by linarith)
      have hOne (z : ℕ) (hz : z ∈ S) :
          1 ≤ ((z : ℚ)+1)/((z : ℚ)-2-S.card) := by
        apply (le_div_iff₀ (hpos z hz)).mpr
        have hh : (0 : ℚ) ≤ S.card := by positivity
        linarith
      have hle' := Finset.prod_le_prod_of_subset_of_one_le hRS
        (f := fun (z : ℕ) => ((z : ℚ)+1)/((z : ℚ)-2-S.card))
        (fun z hz => (by norm_num : (0 : ℚ) ≤ 1).trans (hOne z (hRS hz)))
        (fun z hz _ => hOne z hz)
      have hle'' : ∏ z ∈ R, (((z : ℚ)+1)/((z : ℚ)-2-u)) ≤
          ∏ z ∈ R, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) := by
        apply Finset.prod_le_prod _ hmono
        intro z hz
        have hm : (u : ℚ) ≤ S.card := by exact_mod_cast hle
        have hh := hpos z (hRS hz)
        exact div_nonneg (by positivity) (by linarith)
      exact (not_lt_of_ge (hle''.trans (hle'.trans hcap))) h

private theorem stronger_dyadic {e : ℕ} (he : 128 ∣ e) (hphase : e % 256 ≠ 128) :
    256 ∣ e := by
  have hh : (e % 256) % 128 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 256)]
    exact Nat.mod_eq_zero_of_dvd he
  have hlt := Nat.mod_lt e (by decide : 0 < 256)
  exact Nat.dvd_of_mod_eq_zero (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
private theorem rank_bands {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (hthick : 5001/5000 < ∏ z ∈ S, (1+5/(z : ℚ)))
    (h5 : 5 ∣ n) (hF : 65537 ^ 2 ∣ n) (hk : S.card < 45)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) :
    ∀ i l u : ℕ, (i,l,u) ∈ (([(640,5,45),(896,2,30),(1664,3,4),(2688,5,9),(4480,5,22),(4992,5,3),(5248,3,38),(5760,6,33)] : List (ℕ × ℕ × ℕ)) ++ [(768,2,17),(1280,2,11),(5888,2,17),(11520,5,4),(16128,5,12),(6656,4,15),(9728,3,21),(12800,3,25),(18944,3,32),(3072,2,25)]) →
      n.factorization 65537 % (2*i) = i → l ≤ S.card ∧ S.card < u := by
  have hFprime : (65537 : ℕ).Prime := by norm_num
  have hFn : 65537 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hF
  have hFS : 65537 ∈ S := (hS _).mpr ⟨hFprime, by decide, hF⟩
  have force {i p d : ℕ} (he : n.factorization 65537 % (2*i) = i)
      (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
      (hd : d.Prime) (hd2 : d ≠ 2)
      (hshift : d ∣ p + 1) (hroot : p ∣ 65537 ^ i + 1)
      (hbad : d = 3 ∨ (d < 2100 ∧
        ¬ (d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 19 ∨ d = 31 ∨ d = 223 ∨ d = 607))) :
      p ∈ S := by
    have hdiv : p ∣ 65537 ^ n.factorization 65537 + 1 := by
      by_contra h
      exact UnitaryExponentSieve.no_residue hroot h he
    have hpn := odd_prime_from_shift hn hFprime hFn hp hp2 hdiv
    have hb : d = 3 ∨ ¬ d ∣ n := by
      rcases hbad with h | ⟨hlt,hout⟩
      · exact Or.inl h
      · exact Or.inr (fun h => hout (hsmall d hd h hlt))
    exact (forced_repeated_even hn hS (fun z hz => (hmin z hz).1) h5
      hp hp2 hp5 hpn hd hd2 hshift hb).1
  intro i l u hrow he
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨rfl,rfl,rfl⟩
  · have h1 : 61441 ∈ S := force (d := 991) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 275201 ∈ S := force (d := 3) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h3 : 3815681 ∈ S := force (d := 13) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 61441, 275201, 3815681} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2, h3]
    · right; constructor; decide; norm_num [Finset.prod_insert]
    · left; rfl
  · have h1 : 23297 ∈ S := force (d := 11) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 23297} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 3329 ∈ S := force (d := 37) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 3793921 ∈ S := force (d := 11) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 3329, 3793921} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 699649 ∈ S := force (d := 1999) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 23297 ∈ S := force (d := 11) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h3 : 10753 ∈ S := force (d := 283) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h4 : 118273 ∈ S := force (d := 13) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 699649, 23297, 10753, 118273} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2, h3, h4]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 61441 ∈ S := force (d := 991) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 275201 ∈ S := force (d := 3) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h3 : 3815681 ∈ S := force (d := 13) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h4 : 23297 ∈ S := force (d := 11) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 61441, 275201, 3815681, 23297} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2, h3, h4]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 699649 ∈ S := force (d := 1999) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 3329 ∈ S := force (d := 37) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h3 : 3793921 ∈ S := force (d := 11) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h4 : 49921 ∈ S := force (d := 109) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 699649, 3329, 3793921, 49921} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2, h3, h4]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 31489 ∈ S := force (d := 47) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 4177409 ∈ S := force (d := 17) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 31489, 4177409} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 699649 ∈ S := force (d := 1999) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 61441 ∈ S := force (d := 991) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h3 : 275201 ∈ S := force (d := 3) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h4 : 3815681 ∈ S := force (d := 13) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h5 : 57601 ∈ S := force (d := 83) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 699649, 61441, 275201, 3815681, 57601} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2, h3, h4, h5]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 12289 ∈ S := force (d := 1229) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 12289} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 7681 ∈ S := force (d := 23) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 7681} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 11777 ∈ S := force (d := 13) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 11777} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 12289 ∈ S := force (d := 1229) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 7681 ∈ S := force (d := 23) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h3 : 23041 ∈ S := force (d := 41) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h4 : 138241 ∈ S := force (d := 13) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 12289, 7681, 23041, 138241} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2, h3, h4]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 12289 ∈ S := force (d := 1229) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 3092993 ∈ S := force (d := 23) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h3 : 3709441 ∈ S := force (d := 11) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h4 : 32257 ∈ S := force (d := 127) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 12289, 3092993, 3709441, 32257} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2, h3, h4]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 70657 ∈ S := force (d := 103) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 13313 ∈ S := force (d := 317) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h3 : 279553 ∈ S := force (d := 11) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 70657, 13313, 279553} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2, h3]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 70657 ∈ S := force (d := 103) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 19457 ∈ S := force (d := 23) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 70657, 19457} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 70657 ∈ S := force (d := 103) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 25601 ∈ S := force (d := 17) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 70657, 25601} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 70657 ∈ S := force (d := 103) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    have h2 : 37889 ∈ S := force (d := 421) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 70657, 37889} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1, h2]
    · left; decide
    · right; norm_num [Finset.prod_insert]
  · have h1 : 18433 ∈ S := force (d := 13) he
      (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        reduce_mod_char) (by decide)
    apply rank_window (R := ({65537, 18433} : Finset ℕ))
      (fun z hz => (hmin z hz).2) hcap hthick hk
    · simp [Finset.insert_subset_iff, hFS, h1]
    · left; decide
    · right; norm_num [Finset.prod_insert]

/-- Odd multiples of 128, with the surviving ranges for their repeated support. -/
def H1 : Prop := ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 256 = 128 →
    (∀ i l u : ℕ, (i,l,u) ∈ ([(640,5,45),(896,2,30),(1664,3,4),(2688,5,9),(4480,5,22),(4992,5,3),(5248,3,38),(5760,6,33)] : List (ℕ × ℕ × ℕ)) →
      n.factorization 65537 % (2*i) = i → l ≤ S.card ∧ S.card < u) →
    padicValNat 2 n ≤ A

/-- Multiples of 256, with the surviving ranges for their repeated support. -/
def H2 : Prop := ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    256 ∣ n.factorization 65537 →
    (∀ i l u : ℕ, (i,l,u) ∈ ([(768,2,17),(1280,2,11),(5888,2,17),(11520,5,4),(16128,5,12),(6656,4,15),(9728,3,21),(12800,3,25),(18944,3,32),(3072,2,25)] : List (ℕ × ℕ × ℕ)) →
      n.factorization 65537 % (2*i) = i → l ≤ S.card ∧ S.card < u) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hlow hhigh j
  obtain ⟨A,hA⟩ := hlow j
  obtain ⟨B,hB⟩ := hhigh j
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS hmin hcap h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall
    h223 h607 h48 hthick hcard ha hF h3j hSj hj hne he
  have hb := rank_bands hn hS hmin hcap hthick h5 hF
    (hSj.symm ▸ j.1.isLt) hsmall
  by_cases hphase : n.factorization 65537 % 256 = 128
  · have ha' : padicValNat 2 n ≤ A := hA n hn hsq S hS hmin hcap h4 h3 h5 h7 h19 hall
      h16 h64 h31 hsmall h223 h607 h48 hthick hcard ha hF h3j hSj hj hne hphase
      (fun i l u hrow hindex => hb i l u (List.mem_append.mpr (Or.inl hrow)) hindex)
    exact Nat.le_trans ha' (Nat.le_max_left _ _)
  · have hd := stronger_dyadic he hphase
    have hb' : padicValNat 2 n ≤ B := hB n hn hsq S hS hmin hcap h4 h3 h5 h7 h19 hall
      h16 h64 h31 hsmall h223 h607 h48 hthick hcard ha hF h3j hSj hj hne hd
      (fun i l u hrow hindex => hb i l u (List.mem_append.mpr (Or.inr hrow)) hindex)
    exact Nat.le_trans hb' (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R3
