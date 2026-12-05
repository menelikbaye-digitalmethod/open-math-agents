import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1
import Mathlib

-- Credit: @DPS0340

namespace OMAE1052K2048

open Finset

private def powMod (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else go (a % m) e 1
where
  go (base exp acc : ℕ) : ℕ :=
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      go ((base * base) % m) (exp / 2) acc'
  termination_by exp

private lemma powMod_go_modEq (m : ℕ) (base exp acc : ℕ) :
    powMod.go m base exp acc ≡ acc * base ^ exp [MOD m] := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · subst he0; simp [Nat.ModEq]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) ((acc * base) % m)
      have h2 : (acc * base) % m * ((base * base) % m) ^ (e / 2) ≡
          (acc * base) * (base * base) ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
      have h3 : (acc * base) * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [hdecomp, pow_succ, pow_mul, sq]
        ring
      exact h1.trans (h3 ▸ h2)
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide)
      have h1 := ih (e / 2) hlt ((base * base) % m) acc
      have h2 : acc * ((base * base) % m) ^ (e / 2) ≡ acc * (base * base) ^ (e / 2) [MOD m] :=
        Nat.ModEq.mul_left acc ((Nat.mod_modEq _ _).pow _)
      have h3 : acc * (base * base) ^ (e / 2) = acc * base ^ e := by
        have hdecomp : e = 2 * (e / 2) := by omega
        conv_rhs => rw [hdecomp, pow_mul, sq]
      exact h1.trans (h3 ▸ h2)

private lemma powMod_go_lt (m : ℕ) (hm : 0 < m) (base exp acc : ℕ) (hacc : acc < m) :
    powMod.go m base exp acc < m := by
  induction exp using Nat.strong_induction_on generalizing base acc with
  | h e ih =>
    unfold powMod.go
    split_ifs with he0 hodd
    · exact hacc
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) ((acc * base) % m) (Nat.mod_lt _ hm)
    · exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he0) (by decide))
        ((base * base) % m) acc hacc

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) :
    powMod a e m = a ^ e % m := by
  have hm0 : m ≠ 0 := by omega
  have hmpos : 0 < m := by omega
  unfold powMod
  rw [if_neg hm0]
  have hlt : powMod.go m (a % m) e 1 < m := powMod_go_lt m hmpos (a % m) e 1 hm
  have hmeq : powMod.go m (a % m) e 1 ≡ a ^ e [MOD m] := by
    have h1 := powMod_go_modEq m (a % m) e 1
    rw [one_mul] at h1
    exact h1.trans ((Nat.mod_modEq a m).pow e)
  rw [← Nat.mod_eq_of_lt hlt]
  exact hmeq

private def sqIterMod (q : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => sqIterMod q t (Nat.mod (Nat.mul x x) q)

private lemma sqIterMod_modEq (q t x : ℕ) :
    sqIterMod q t x ≡ x ^ (2 ^ t) [MOD q] := by
  induction t generalizing x with
  | zero => simp [sqIterMod, Nat.ModEq]
  | succ t ih =>
    simp only [sqIterMod]
    have h1 := ih ((x * x) % q)
    have h2 : ((x * x) % q) ^ (2 ^ t) ≡ (x * x) ^ (2 ^ t) [MOD q] :=
      (Nat.mod_modEq (x * x) q).pow (2 ^ t)
    have h3 : (x * x) ^ (2 ^ t) = x ^ (2 ^ (t + 1)) := by
      rw [← sq, ← pow_mul, pow_succ']
    exact h1.trans (h3 ▸ h2)

private lemma sqIterMod_lt (q t x : ℕ) (hq : 0 < q) (hx : x < q) :
    sqIterMod q t x < q := by
  induction t generalizing x with
  | zero => exact hx
  | succ t ih => exact ih ((x * x) % q) (Nat.mod_lt _ hq)

private lemma sqIterMod_eq_sub_one_of_dvd {q t : ℕ} (hq : 2 < q) (hdvd : q ∣ 2 ^ (2 ^ t) + 1) :
    sqIterMod q t 2 = q - 1 := by
  have hq0 : 0 < q := by omega
  have hlt : sqIterMod q t 2 < q := sqIterMod_lt q t 2 hq0 hq
  have hmod1 : (2 ^ (2 ^ t) + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmod2 : 2 ^ (2 ^ t) % q = q - 1 := by
    have hlt2 : 2 ^ (2 ^ t) % q < q := Nat.mod_lt _ hq0
    have h1 : (2 ^ (2 ^ t) % q + 1 % q) % q = 0 := by rw [← Nat.add_mod]; exact hmod1
    rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at h1
    by_cases h : 2 ^ (2 ^ t) % q + 1 < q
    · rw [Nat.mod_eq_of_lt h] at h1; omega
    · omega
  have hmeq : sqIterMod q t 2 ≡ 2 ^ (2 ^ t) [MOD q] := sqIterMod_modEq q t 2
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, hmod2] at hmeq
  exact hmeq

private def facProd (L : List (ℕ × ℕ)) : ℕ :=
  L.foldr (fun qe acc => qe.1 ^ qe.2 * acc) 1

private lemma dvd_facProd_imp_mem (L : List (ℕ × ℕ)) (hL : ∀ qe ∈ L, qe.1.Prime)
    (r : ℕ) (hr : r.Prime) (hdvd : r ∣ facProd L) :
    ∃ qe ∈ L, qe.1 = r := by
  induction L with
  | nil =>
    simp [facProd] at hdvd
    exact absurd hdvd hr.ne_one
  | cons hd tl ih =>
    simp only [facProd, List.foldr_cons] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hhd : hd.1.Prime := hL hd (List.mem_cons_self ..)
      have hr1 : r ∣ hd.1 := hr.dvd_of_dvd_pow h1
      exact ⟨hd, List.mem_cons_self .., ((Nat.prime_dvd_prime_iff_eq hr hhd).mp hr1).symm⟩
    · obtain ⟨qe, hmem, heq⟩ := ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) h2
      exact ⟨qe, List.mem_cons_of_mem _ hmem, heq⟩

private lemma prime_of_pocklington (N a : ℕ) (L : List (ℕ × ℕ))
    (hN : 1 < N) (hL : ∀ qe ∈ L, qe.1.Prime) (hFdvd : facProd L ∣ N - 1)
    (hF2 : N < facProd L * facProd L) (ha1 : powMod a (N - 1) N = 1)
    (hag : ∀ qe ∈ L, 1 < powMod a ((N - 1) / qe.1) N ∧
      Nat.gcd (powMod a ((N - 1) / qe.1) N - 1) N = 1) : N.Prime := by
  by_contra hnot
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : p * p ≤ N := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
  have hFlt : p < facProd L := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  set x : ZMod p := (a : ZMod p)
  have hpow1 : a ^ (N - 1) % N = 1 := by rwa [← powMod_eq a (N - 1) N hN]
  have hxpow : x ^ (N - 1) = 1 := by
    have hmod : a ^ (N - 1) % p = 1 := by
      have h1 : (a ^ (N - 1) % N) % p = a ^ (N - 1) % p := Nat.mod_mod_of_dvd _ hpN
      rw [hpow1, Nat.mod_eq_of_lt hp.one_lt] at h1
      exact h1.symm
    have hcast : ((a ^ (N - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_eq_of_lt hp.one_lt]
    simpa [x] using hcast
  have hN1pos : 0 < N - 1 := Nat.sub_pos_of_lt hN
  have hxne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow hN1pos.ne'] at hxpow
    exact zero_ne_one hxpow
  set d := orderOf x
  have hdpos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N - 1, hN1pos, hxpow⟩)
  have hdN1 : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one hxpow
  have hdp1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hxne)
  have hFd : facProd L ∣ d := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k hq hqk
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hqF : q ∣ facProd L := (dvd_pow_self q hk0).trans hqk
      obtain ⟨qe, hqemem, hqeq⟩ := dvd_facProd_imp_mem L hL q hq hqF
      have hqN1 : q ^ k ∣ N - 1 := hqk.trans hFdvd
      have hk_le : k ≤ (N - 1).factorization q :=
        (hq.pow_dvd_iff_le_factorization hN1pos.ne').mp hqN1
      suffices hle_d : (N - 1).factorization q ≤ d.factorization q by
        exact (hq.pow_dvd_iff_le_factorization hdpos.ne').mpr (hk_le.trans hle_d)
      by_contra hlt_d
      push Not at hlt_d
      have hd_dvd_div : d ∣ (N - 1) / q := by
        have hq_dvd_N1 : q ∣ N - 1 := hqF.trans hFdvd
        have hdiv0 : (N - 1) / q ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hN1pos hq_dvd_N1) hq.pos).ne'
        rw [← Nat.factorization_le_iff_dvd hdpos.ne' hdiv0]
        intro r
        have hfac_div : ((N - 1) / q).factorization r =
            (N - 1).factorization r - q.factorization r := by
          rw [Nat.factorization_div hq_dvd_N1]; rfl
        rw [hfac_div]
        have hd_le_N1 : d.factorization r ≤ (N - 1).factorization r :=
          ((Nat.factorization_le_iff_dvd hdpos.ne' hN1pos.ne').mpr hdN1) r
        by_cases hrq : r = q
        · subst hrq; rw [hq.factorization_self]; omega
        · rw [hq.factorization, Finsupp.single_eq_of_ne hrq]; omega
      have hxdiv : x ^ ((N - 1) / q) = 1 := by
        obtain ⟨t, ht⟩ := hd_dvd_div
        rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
      set r := powMod a ((N - 1) / q) N
      have hr_eq : r = a ^ ((N - 1) / q) % N := powMod_eq a ((N - 1) / q) N hN
      have hrg : 1 < r ∧ Nat.gcd (r - 1) N = 1 := by
        have := hag qe hqemem; rwa [hqeq] at this
      have hr_mod_p : r ≡ 1 [MOD p] := by
        have h1 : r % p = a ^ ((N - 1) / q) % p := by rw [hr_eq]; exact Nat.mod_mod_of_dvd _ hpN
        have h2 : ((a ^ ((N - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa [x] using hxdiv
        exact h1.trans ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h2)
      have hp_dvd_r1 : p ∣ r - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hr_mod_p.symm
      have hp_dvd_gcd : p ∣ Nat.gcd (r - 1) N := Nat.dvd_gcd hp_dvd_r1 hpN
      rw [hrg.2] at hp_dvd_gcd
      exact hp.ne_one (Nat.dvd_one.mp hp_dvd_gcd)
  have hFle : facProd L ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (hFd.trans hdp1)
  omega

private lemma fermat_dvd_form {q t : ℕ} (hq : q.Prime) (ht : 20 ≤ t) (hdvd : q ∣ 2 ^ (2 ^ t) + 1) :
    ∃ k : ℕ, 0 < k ∧ q = k * 2 ^ (t + 2) + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ (2 ^ t) := dvd_pow_self 2 (by positivity)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right hpow).mp hdvd
    omega
  have hz : (2 : ZMod q) ^ (2 ^ t) = -1 := by
    have h0 : ((2 ^ (2 ^ t) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h2dvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2dvd)
  have hord : orderOf (2 : ZMod q) = 2 ^ (t + 1) := by
    have hdvd2 : orderOf (2 : ZMod q) ∣ 2 ^ (t + 1) := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_succ, pow_mul, hz]; norm_num
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
    have hnotle : ¬ j ≤ t := by
      intro hj
      have hpow1 : (2 : ZMod q) ^ (2 ^ t) = 1 := by
        have hdj : 2 ^ j ∣ 2 ^ t := Nat.pow_dvd_pow 2 hj
        rw [← hjeq] at hdj
        exact orderOf_dvd_iff_pow_eq_one.mp hdj
      rw [hz] at hpow1
      have h2eq : (2 : ZMod q) = 0 := by
        have : (-1 : ZMod q) = 1 := hpow1
        have : (1 : ZMod q) + 1 = 0 := by linear_combination -this
        simpa [one_add_one_eq_two] using this
      exact h2ne h2eq
    have : j = t + 1 := by omega
    rw [hjeq, this]
  have hdvd_qm1 : 2 ^ (t + 1) ∣ q - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have hq8 : q % 8 = 1 := by
    have h8 : 8 ∣ q - 1 := (Nat.pow_dvd_pow 2 (show 3 ≤ t + 1 by omega)).trans hdvd_qm1
    have hq1 : 1 ≤ q := hq.one_lt.le
    omega
  -- Since q ≡ 1 (mod 8), 2 is a square in ZMod q, so 2^((q-1)/2) = 1
  have hsq2 : IsSquare (2 : ZMod q) := by
    have hleg : legendreSym q 2 = 1 := by
      rw [legendreSym.at_two hq_ne2]
      have hchi : ZMod.χ₈ (q : ZMod 8) = 1 := by
        have hqm : (q : ZMod 8) = ((q % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod q 8).symm
        rw [hqm, hq8]
        decide
      simpa using hchi
    have hne0 : (2 : ZMod q) ≠ 0 := h2ne
    simpa using (legendreSym.eq_one_iff q (by simpa using hne0)).mp hleg
  rcases hsq2 with ⟨y, hy⟩
  have hy_ne : y ≠ 0 := by rintro rfl; simp at hy; exact h2ne hy
  have hhalf : (2 : ZMod q) ^ ((q - 1) / 2) = 1 := by
    have hev : 2 * ((q - 1) / 2) = q - 1 := by omega
    rw [hy, ← sq, ← pow_mul, hev]
    exact ZMod.pow_card_sub_one_eq_one hy_ne
  have hdvd_half : 2 ^ (t + 1) ∣ (q - 1) / 2 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hhalf
  have hdvd_t2 : 2 ^ (t + 2) ∣ q - 1 := by
    obtain ⟨k, hk⟩ := hdvd_half
    refine ⟨k, ?_⟩
    have hev : 2 * ((q - 1) / 2) = q - 1 := by omega
    rw [← hev, hk]
    ring
  obtain ⟨k, hk⟩ := hdvd_t2
  have hkpos : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    have := hq.two_le
    omega
  refine ⟨k, hkpos, ?_⟩
  have hq1 : 1 ≤ q := hq.one_lt.le
  rw [mul_comm]
  omega

-- Divisibility helpers for P
private lemma mem_P_of_dvd {P : Finset ℕ} {a : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hr_dvd : r ∣ ∏ p ∈ P, (p + 1)) :
    r ∈ P := by
  have hd := hr_dvd.trans hdiv
  have hc2 : Nat.Coprime r (2 ^ a) :=
    (hr.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h; omega).pow_right a
  have hc3 : Nat.Coprime r (3 ^ 7) :=
    (hr.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h; omega).pow_right 7
  have hdP : r ∣ ∏ p ∈ P.erase 547, p := (hc2.mul_right hc3).dvd_of_dvd_mul_left hd
  obtain ⟨s, hs, hrs⟩ := (hr.prime.dvd_finsetProd_iff id).mp hdP
  have hsP : s ∈ P := Finset.mem_of_mem_erase hs
  have heq : r = s := (Nat.prime_dvd_prime_iff_eq hr (hP s hsP).1).mp hrs
  exact heq ▸ hsP

private lemma not_sq_dvd_prod {P : Finset ℕ} {a : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hsq : r * r ∣ ∏ p ∈ P, (p + 1)) : False := by
  have hd := hsq.trans hdiv
  have hc2 : Nat.Coprime (r * r) (2 ^ a) :=
    ((hr.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h; omega).mul_left
      (hr.coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h; omega)).pow_right a
  have hc3 : Nat.Coprime (r * r) (3 ^ 7) :=
    ((hr.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h; omega).mul_left
      (hr.coprime_iff_not_dvd.mpr fun h => by
        have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h; omega)).pow_right 7
  have hdP : r * r ∣ ∏ p ∈ P.erase 547, p := (hc2.mul_right hc3).dvd_of_dvd_mul_left hd
  have hrE : r ∈ P.erase 547 := by
    have hd1 : r ∣ ∏ p ∈ P.erase 547, p := (dvd_mul_right r r).trans hdP
    obtain ⟨s, hs, hrs⟩ := (hr.prime.dvd_finsetProd_iff id).mp hd1
    have heq : r = s := (Nat.prime_dvd_prime_iff_eq hr (hP s (Finset.mem_of_mem_erase hs)).1).mp hrs
    exact heq ▸ hs
  rw [← Finset.mul_prod_erase (P.erase 547) (fun p => p) hrE] at hdP
  have hd2 : r ∣ ∏ p ∈ (P.erase 547).erase r, p := (mul_dvd_mul_iff_left hr.ne_zero).mp hdP
  obtain ⟨s, hs, hrs⟩ := (hr.prime.dvd_finsetProd_iff id).mp hd2
  have hsne : s ≠ r := Finset.ne_of_mem_erase hs
  have hsP : s ∈ P := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
  have heq : r = s := (Nat.prime_dvd_prime_iff_eq hr (hP s hsP).1).mp hrs
  exact hsne heq.symm

private lemma not_3pow8_dvd_prod {P : Finset ℕ} {a : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p)
    (h8 : 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)) : False := by
  have hd := h8.trans hdiv
  have hd1 : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ a * ∏ p ∈ P.erase 547, p) := by
    have h1 : 3 ^ 7 * 3 = 3 ^ 8 := by decide
    have h2 : 3 ^ 7 * (2 ^ a * ∏ p ∈ P.erase 547, p) = 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p := by ring
    rw [h1, h2]; exact hd
  have h3 : 3 ∣ 2 ^ a * ∏ p ∈ P.erase 547, p := Nat.dvd_of_mul_dvd_mul_left (by decide) hd1
  have hc2 : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
  have h3P : 3 ∣ ∏ p ∈ P.erase 547, p := hc2.dvd_of_dvd_mul_left h3
  obtain ⟨s, hs, h3s⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff id).mp h3P
  have hsP := hP s (Finset.mem_of_mem_erase hs)
  have heq : 3 = s := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hsP.1).mp h3s
  omega

private lemma sub_prod_dvd {P S : Finset ℕ} (hS : S ⊆ P) :
    (∏ p ∈ S, (p + 1)) ∣ ∏ p ∈ P, (p + 1) :=
  Finset.prod_dvd_prod_of_subset S P (fun p => p + 1) hS


private def p_291271 : ℕ := 291271
private def facs_291271 : List (ℕ × ℕ) := [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1)]
private lemma prime_291271 : Nat.Prime p_291271 := by
  refine prime_of_pocklington p_291271 15 facs_291271 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_291271, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_291271, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def p_3495253 : ℕ := 3495253
private def facs_3495253 : List (ℕ × ℕ) := [(2, 2), (3, 1), (291271, 1)]
private lemma prime_3495253 : Nat.Prime p_3495253 := by
  refine prime_of_pocklington p_3495253 2 facs_3495253 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_3495253, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_291271
  · intro qe h
    simp only [facs_3495253, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_13981013 : ℕ := 13981013
private def facs_13981013 : List (ℕ × ℕ) := [(2, 2), (3495253, 1)]
private lemma prime_13981013 : Nat.Prime p_13981013 := by
  refine prime_of_pocklington p_13981013 2 facs_13981013 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_13981013, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_3495253
  · intro qe h
    simp only [facs_13981013, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def p_27962027 : ℕ := 27962027
private def facs_27962027 : List (ℕ × ℕ) := [(2, 1), (13981013, 1)]
private lemma prime_27962027 : Nat.Prime p_27962027 := by
  refine prime_of_pocklington p_27962027 2 facs_27962027 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_27962027, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · norm_num
    · exact prime_13981013
  · intro qe h
    simp only [facs_27962027, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide +kernel

private def p_1168093 : ℕ := 1168093
private def facs_1168093 : List (ℕ × ℕ) := [(2, 2), (3, 2), (71, 1)]
private lemma prime_1168093 : Nat.Prime p_1168093 := by
  refine prime_of_pocklington p_1168093 2 facs_1168093 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_1168093, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_1168093, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_1044275143 : ℕ := 1044275143
private def facs_1044275143 : List (ℕ × ℕ) := [(2, 1), (3, 1), (149, 1), (1168093, 1)]
private lemma prime_1044275143 : Nat.Prime p_1044275143 := by
  refine prime_of_pocklington p_1044275143 13 facs_1044275143 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_1044275143, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1168093
  · intro qe h
    simp only [facs_1044275143, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def p_148287070307 : ℕ := 148287070307
private def facs_148287070307 : List (ℕ × ℕ) := [(2, 1), (71, 1), (1044275143, 1)]
private lemma prime_148287070307 : Nat.Prime p_148287070307 := by
  refine prime_of_pocklington p_148287070307 2 facs_148287070307 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_148287070307, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1044275143
  · intro qe h
    simp only [facs_148287070307, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_247069 : ℕ := 247069
private def facs_247069 : List (ℕ × ℕ) := [(2, 2), (3, 2), (6863, 1)]
private lemma prime_247069 : Nat.Prime p_247069 := by
  refine prime_of_pocklington p_247069 2 facs_247069 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_247069, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_247069, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_5435519 : ℕ := 5435519
private def facs_5435519 : List (ℕ × ℕ) := [(2, 1), (11, 1), (247069, 1)]
private lemma prime_5435519 : Nat.Prime p_5435519 := by
  refine prime_of_pocklington p_5435519 11 facs_5435519 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_5435519, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_247069
  · intro qe h
    simp only [facs_5435519, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_2084051 : ℕ := 2084051
private def facs_2084051 : List (ℕ × ℕ) := [(2, 1), (5, 2), (41681, 1)]
private lemma prime_2084051 : Nat.Prime p_2084051 := by
  refine prime_of_pocklington p_2084051 2 facs_2084051 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_2084051, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_2084051, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_75025837 : ℕ := 75025837
private def facs_75025837 : List (ℕ × ℕ) := [(2, 2), (3, 2), (2084051, 1)]
private lemma prime_75025837 : Nat.Prime p_75025837 := by
  refine prime_of_pocklington p_75025837 2 facs_75025837 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_75025837, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2084051
  · intro qe h
    simp only [facs_75025837, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_4335470026183321 : ℕ := 4335470026183321
private def facs_4335470026183321 : List (ℕ × ℕ) := [(2, 3), (3, 1), (5, 1), (263, 1), (1831, 1), (75025837, 1)]
private lemma prime_4335470026183321 : Nat.Prime p_4335470026183321 := by
  refine prime_of_pocklington p_4335470026183321 29 facs_4335470026183321 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_4335470026183321, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_75025837
  · intro qe h
    simp only [facs_4335470026183321, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def p_3398104303570002922938883 : ℕ := 3398104303570002922938883
private def facs_3398104303570002922938883 : List (ℕ × ℕ) := [(2, 1), (3, 2), (7, 1), (4335470026183321, 1)]
private lemma prime_3398104303570002922938883 : Nat.Prime p_3398104303570002922938883 := by
  refine prime_of_pocklington p_3398104303570002922938883 2 facs_3398104303570002922938883 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_3398104303570002922938883, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4335470026183321
  · intro qe h
    simp only [facs_3398104303570002922938883, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

private def p_749423 : ℕ := 749423
private def facs_749423 : List (ℕ × ℕ) := [(2, 1), (97, 1), (3863, 1)]
private lemma prime_749423 : Nat.Prime p_749423 := by
  refine prime_of_pocklington p_749423 5 facs_749423 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_749423, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_749423, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_7715459 : ℕ := 7715459
private def facs_7715459 : List (ℕ × ℕ) := [(2, 1), (269, 1), (14341, 1)]
private lemma prime_7715459 : Nat.Prime p_7715459 := by
  refine prime_of_pocklington p_7715459 2 facs_7715459 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_7715459, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_7715459, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_2468946881 : ℕ := 2468946881
private def facs_2468946881 : List (ℕ × ℕ) := [(2, 6), (5, 1), (7715459, 1)]
private lemma prime_2468946881 : Nat.Prime p_2468946881 := by
  refine prime_of_pocklington p_2468946881 6 facs_2468946881 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_2468946881, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_7715459
  · intro qe h
    simp only [facs_2468946881, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_275415303169 : ℕ := 275415303169
private def facs_275415303169 : List (ℕ × ℕ) := [(2, 10), (3, 4), (19, 1)]
private lemma prime_275415303169 : Nat.Prime p_275415303169 := by
  refine prime_of_pocklington p_275415303169 7 facs_275415303169 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_275415303169, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_275415303169, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def p_427672316360953738964974188047080637010859316651583782264344449765341 : ℕ := 427672316360953738964974188047080637010859316651583782264344449765341
private def facs_427672316360953738964974188047080637010859316651583782264344449765341 : List (ℕ × ℕ) := [(2, 2), (5, 1), (7, 1), (29, 1), (229, 1), (457, 1), (571, 1), (32377, 1), (131101, 1), (160969, 1), (174763, 1), (275415303169, 1)]
private lemma prime_427672316360953738964974188047080637010859316651583782264344449765341 : Nat.Prime p_427672316360953738964974188047080637010859316651583782264344449765341 := by
  refine prime_of_pocklington p_427672316360953738964974188047080637010859316651583782264344449765341 2 facs_427672316360953738964974188047080637010859316651583782264344449765341 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_427672316360953738964974188047080637010859316651583782264344449765341, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_275415303169
  · intro qe h
    simp only [facs_427672316360953738964974188047080637010859316651583782264344449765341, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def p_690233 : ℕ := 690233
private def facs_690233 : List (ℕ × ℕ) := [(2, 3), (19, 2), (239, 1)]
private lemma prime_690233 : Nat.Prime p_690233 := by
  refine prime_of_pocklington p_690233 3 facs_690233 (by decide) ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_
  · intro qe h
    simp only [facs_690233, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · intro qe h
    simp only [facs_690233, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel

private def hitList : List (ℕ × ℕ) := [(23, 5), (36, 10), (55, 29), (58, 190), (62, 697), (71, 683), (73, 5), (77, 425), (81, 542), (91, 1421), (117, 14), (125, 5), (144, 34), (228, 58)]

private def P1 : ℕ := 19548063559901161830545
private def P2 : ℕ := 85384814203474192611366029770267
private def P3 : ℕ := 778851447666082307730996709

private def hasSmallDiv (q : ℕ) : Bool :=
  !Nat.beq (Nat.gcd q P1) 1 || !Nat.beq (Nat.gcd q P2) 1 || !Nat.beq (Nat.gcd q P3) 1

private lemma not_hasSmallDiv_of_prime {q : ℕ} (hq : q.Prime) (hbig : 199 < q) :
    hasSmallDiv q = false := by
  have hmem : ∀ (l : List ℕ) (p : ℕ), p.Prime → p ∣ l.prod → (∀ x ∈ l, 0 < x ∧ x ≤ 199) → p ≤ 199 := by
    intro l p hp; induction l with
    | nil => intro hd0 _; exact absurd (Nat.dvd_one.mp hd0) hp.ne_one
    | cons a tl ih =>
      intro hdl hal
      rcases hp.dvd_mul.mp (by simpa using hdl) with hpa | hpt
      · exact (Nat.le_of_dvd (hal a (List.mem_cons_self ..)).1 hpa).trans (hal a (List.mem_cons_self ..)).2
      · exact ih hpt (fun x hx => hal x (List.mem_cons_of_mem _ hx))
  have hcop : ∀ (M : ℕ) (l : List ℕ), M = l.prod → (∀ x ∈ l, 0 < x ∧ x ≤ 199) → Nat.gcd q M = 1 := by
    intro M l hMl hal
    exact hq.coprime_iff_not_dvd.mpr fun hd => by
      have := hmem l q hq (hMl ▸ hd) hal; omega
  have h1 : Nat.gcd q P1 = 1 := hcop P1 [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] (by decide) (by decide)
  have h2 : Nat.gcd q P2 = 1 := hcop P2 [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139] (by decide) (by decide)
  have h3 : Nat.gcd q P3 = 1 := hcop P3 [149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199] (by decide) (by decide)
  simp [hasSmallDiv, h1, h2, h3]

private def checkRow (t : ℕ) : Bool :=
  let step := 2 ^ (t + 2)
  let kmax := min 2048 (2 ^ (256 - t) - 1)
  go t step 1 (step + 1) kmax
where
  go (t step k q rem : ℕ) : Bool :=
    match rem with
    | 0 => true
    | rem' + 1 =>
      let ok :=
        if !Nat.beq (Nat.mod q 3) 2 then true
        else if hasSmallDiv q then true
        else if Nat.beq (sqIterMod q t 2) (Nat.sub q 1) then hitList.contains (t, k)
        else true
      ok && go t step (Nat.add k 1) (Nat.add q step) rem'

private lemma checkRow_go_sound (t step : ℕ) :
    ∀ (rem k : ℕ), checkRow.go t step k (k * step + 1) rem = true →
      ∀ j : ℕ, k ≤ j → j < k + rem →
        (j * step + 1) % 3 = 2 → hasSmallDiv (j * step + 1) = false →
        sqIterMod (j * step + 1) t 2 = (j * step + 1) - 1 →
        (t, j) ∈ hitList := by
  intro rem
  induction rem with
  | zero => intro k _ j h1 h2; omega
  | succ rem ih =>
    intro k hgo j hj1 hj2 hq3 hsd hsq
    unfold checkRow.go at hgo
    rw [Bool.and_eq_true] at hgo
    obtain ⟨hok, hnext⟩ := hgo
    by_cases hjk : j = k
    · subst hjk
      have h3 : Nat.beq (Nat.mod (j * step + 1) 3) 2 = true := Nat.beq_eq.mpr hq3
      have hsq' : Nat.beq (sqIterMod (j * step + 1) t 2) (Nat.sub (j * step + 1) 1) = true :=
        Nat.beq_eq.mpr hsq
      simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsd, hsq'] at hok
      exact List.contains_iff_mem.mp hok
    · have hqnext : Nat.add (k * step + 1) step = (Nat.add k 1) * step + 1 := by
        show (k * step + 1) + step = (k + 1) * step + 1; ring
      rw [hqnext] at hnext
      exact ih (k + 1) hnext j (by omega) (by omega) hq3 hsd hsq

private def checkRange (t0 len : ℕ) : Bool :=
  match len with
  | 0 => true
  | len' + 1 => checkRow t0 && checkRange (t0 + 1) len'

private lemma checkRange_sound :
    ∀ (len t0 : ℕ), checkRange t0 len = true →
      ∀ t : ℕ, t0 ≤ t → t < t0 + len → checkRow t = true := by
  intro len
  induction len with
  | zero => intro t0 _ t h1 h2; omega
  | succ len ih =>
    intro t0 hcr t ht1 ht2
    unfold checkRange at hcr
    rw [Bool.and_eq_true] at hcr
    by_cases hteq : t = t0
    · subst hteq; exact hcr.1
    · exact ih (t0 + 1) hcr.2 t (by omega) (by omega)


set_option maxHeartbeats 8000000 in
private lemma checkRange_chunk_0 : checkRange 20 20 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma checkRange_chunk_1 : checkRange 40 20 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma checkRange_chunk_2 : checkRange 60 20 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma checkRange_chunk_3 : checkRange 80 20 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma checkRange_chunk_4 : checkRange 100 20 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma checkRange_chunk_5 : checkRange 120 20 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma checkRange_chunk_6 : checkRange 140 20 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma checkRange_chunk_7 : checkRange 160 20 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma checkRange_chunk_8 : checkRange 180 20 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma checkRange_chunk_9 : checkRange 200 20 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma checkRange_chunk_10 : checkRange 220 20 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private lemma checkRange_chunk_11 : checkRange 240 17 = true := by decide +kernel

private lemma checkRow_all (t : ℕ) (ht1 : 20 ≤ t) (ht2 : t ≤ 256) : checkRow t = true := by
  by_cases hc0 : t < 40
  · exact checkRange_sound 20 20 checkRange_chunk_0 t (by omega) hc0
  by_cases hc1 : t < 60
  · exact checkRange_sound 20 40 checkRange_chunk_1 t (by omega) hc1
  by_cases hc2 : t < 80
  · exact checkRange_sound 20 60 checkRange_chunk_2 t (by omega) hc2
  by_cases hc3 : t < 100
  · exact checkRange_sound 20 80 checkRange_chunk_3 t (by omega) hc3
  by_cases hc4 : t < 120
  · exact checkRange_sound 20 100 checkRange_chunk_4 t (by omega) hc4
  by_cases hc5 : t < 140
  · exact checkRange_sound 20 120 checkRange_chunk_5 t (by omega) hc5
  by_cases hc6 : t < 160
  · exact checkRange_sound 20 140 checkRange_chunk_6 t (by omega) hc6
  by_cases hc7 : t < 180
  · exact checkRange_sound 20 160 checkRange_chunk_7 t (by omega) hc7
  by_cases hc8 : t < 200
  · exact checkRange_sound 20 180 checkRange_chunk_8 t (by omega) hc8
  by_cases hc9 : t < 220
  · exact checkRange_sound 20 200 checkRange_chunk_9 t (by omega) hc9
  by_cases hc10 : t < 240
  · exact checkRange_sound 20 220 checkRange_chunk_10 t (by omega) hc10
  exact checkRange_sound 17 240 checkRange_chunk_11 t (by omega) (by omega)

private lemma small_k_in_hits {q t k : ℕ} (hq : q.Prime) (hq_lt : q < 2 ^ 258)
    (hq3 : q % 3 = 2) (ht1 : 20 ≤ t) (ht2 : t ≤ 256) (hdvd : q ∣ 2 ^ (2 ^ t) + 1)
    (hk1 : 0 < k) (hk2 : k ≤ 2048) (hform : q = k * 2 ^ (t + 2) + 1) :
    (t, k) ∈ hitList := by
  have hbig : 199 < q := by
    have h22 : 2 ^ 22 ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : 1 * 2 ^ 22 ≤ k * 2 ^ (t + 2) := Nat.mul_le_mul hk1 h22
    omega
  have hsd : hasSmallDiv q = false := not_hasSmallDiv_of_prime hq hbig
  have hsq : sqIterMod q t 2 = q - 1 := sqIterMod_eq_sub_one_of_dvd (by omega) hdvd
  have hk_lt_pow : k < 2 ^ (256 - t) := by
    by_contra! hge
    have h1 : 2 ^ 258 ≤ k * 2 ^ (t + 2) := by
      calc 2 ^ 258 = 2 ^ (256 - t) * 2 ^ (t + 2) := by rw [← pow_add]; congr 1; omega
        _ ≤ k * 2 ^ (t + 2) := Nat.mul_le_mul_right _ hge
    omega
  have hkmax : k < 1 + min 2048 (2 ^ (256 - t) - 1) := by omega
  have hrow : checkRow.go t (2 ^ (t + 2)) 1 (1 * 2 ^ (t + 2) + 1) (min 2048 (2 ^ (256 - t) - 1)) = true := by
    simpa [checkRow] using checkRow_all t ht1 ht2
  exact checkRow_go_sound t (2 ^ (t + 2)) (min 2048 (2 ^ (256 - t) - 1)) 1 hrow k hk1 hkmax
    (hform ▸ hq3) (hform ▸ hsd) (hform ▸ hsq)

-- Refute all 14 hit pairs!
theorem main :
    ∀ (P : Finset ℕ) (q t : ℕ),
      (∀ p ∈ P, p.Prime ∧ 3 < p) →
      ({5, 7, 23, 137, 547} : Finset ℕ) ⊆ P →
      (∃ a : ℕ, (∏ p ∈ P, (p + 1)) ∣ 2 ^ a * 3 ^ 7 * ∏ p ∈ P.erase 547, p) →
      q ∈ P → q < 2 ^ 258 → q % 3 = 2 → 20 ≤ t → t ≤ 256 → q ∣ 2 ^ (2 ^ t) + 1 →
      ∃ k : ℕ, 2048 < k ∧ q = k * 2 ^ (t + 2) + 1 := by
  intro P q t hP hbase ⟨a, hdiv⟩ hqP hq_lt hq3 ht1 ht2 hdvd
  have hq : q.Prime := (hP q hqP).1
  obtain ⟨k, hkpos, hform⟩ := fermat_dvd_form hq ht1 hdvd
  refine ⟨k, ?_, hform⟩
  by_contra! hkle
  have hmem := small_k_in_hits hq hq_lt hq3 ht1 ht2 hdvd hkpos hkle hform
  have h5P : 5 ∈ P := hbase (by decide)
  have h7P : 7 ∈ P := hbase (by decide)
  have h23P : 23 ∈ P := hbase (by decide)
  have h137P : 137 ∈ P := hbase (by decide)
  have h547P : 547 ∈ P := hbase (by decide)
  have hstep : ∀ {x r : ℕ}, x ∈ P → r.Prime → 3 < r → r ∣ x + 1 → r ∈ P := fun hx hr hr3 hrx =>
    mem_P_of_dvd hP hdiv hr hr3 (hrx.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hx))
  have hkill_sq : ∀ {x : ℕ} (r : ℕ), x ∈ P → r.Prime → 3 < r → r * r ∣ x + 1 → False := fun _ hx hr hr3 hsq =>
    not_sq_dvd_prod hP hdiv hr hr3 (hsq.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hx))
  have hkill_pair : ∀ {x y : ℕ} (r : ℕ), x ∈ P → y ∈ P → x ≠ y → r.Prime → 3 < r →
      r ∣ x + 1 → r ∣ y + 1 → False := fun {x y} _ hx hy hne hr hr3 hrx hry => by
    have hsub : ({x, y} : Finset ℕ) ⊆ P := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hp : ∏ p ∈ ({x, y} : Finset ℕ), (p + 1) = (x + 1) * (y + 1) := Finset.prod_pair hne
    have hprod : (x + 1) * (y + 1) ∣ ∏ p ∈ P, (p + 1) := hp ▸ sub_prod_dvd hsub
    exact not_sq_dvd_prod hP hdiv hr hr3 ((mul_dvd_mul hrx hry).trans hprod)
  simp only [hitList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- t=23, k=5: q=167772161 -> 27962027 -> 7541 -> v3=8 (from 5,23,137,q,27962027,7541)
    have hq_eq : q = 167772161 := by norm_num [hform]
    subst hq_eq
    have hA : p_27962027 ∈ P := hstep hqP prime_27962027 (by decide) (by decide +kernel)
    have hB : 7541 ∈ P := hstep hA (by norm_num) (by decide) (by decide +kernel)
    have hsub : ({5, 23, 137, 167772161, p_27962027, 7541} : Finset ℕ) ⊆ P := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hpeq : ∏ p ∈ ({5, 23, 137, 167772161, p_27962027, 7541} : Finset ℕ), (p + 1) =
        (5 + 1) * ((23 + 1) * ((137 + 1) * ((167772161 + 1) * ((p_27962027 + 1) * (7541 + 1))))) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have h38 : 3 ^ 8 ∣ ∏ p ∈ ({5, 23, 137, 167772161, p_27962027, 7541} : Finset ℕ), (p + 1) := by
      rw [hpeq]; decide +kernel
    exact not_3pow8_dvd_prod hP hdiv (h38.trans (sub_prod_dvd hsub))
  · -- t=36, k=10: 23 | q+1 collides with 23 | 137+1
    exact hkill_pair 23 hqP h137P (by norm_num [hform]) (by norm_num) (by decide) (by rw [hform]; decide +kernel) (by decide)
  · -- t=55, k=29: 11299 | q+1 -> 5^2 | 11300
    have hA : 11299 ∈ P := hstep hqP (by norm_num) (by decide) (by rw [hform]; decide +kernel)
    exact hkill_sq 5 hA (by norm_num) (by decide) (by decide)
  · -- t=58, k=190: 139, 1667 | q+1 -> 139 | 1668 collides with 139 | q+1
    have hA : 1667 ∈ P := hstep hqP (by norm_num) (by decide) (by rw [hform]; decide +kernel)
    exact hkill_pair 139 hqP hA (by norm_num [hform]) (by norm_num) (by decide) (by rw [hform]; decide +kernel) (by decide)
  · -- t=62, k=697: 13, 148287070307 | q+1 -> 13 | 148287070308 collides with 13 | q+1
    have hA : p_148287070307 ∈ P := hstep hqP prime_148287070307 (by decide) (by rw [hform]; decide +kernel)
    exact hkill_pair 13 hqP hA (by norm_num [hform, p_148287070307]) (by norm_num) (by decide) (by rw [hform]; decide +kernel) (by decide +kernel)
  · -- t=71, k=683: 19, 5435519 | q+1 -> 5 | 20 and 5 | 5435520
    have hA : 19 ∈ P := hstep hqP (by norm_num) (by decide) (by rw [hform]; decide +kernel)
    have hB : p_5435519 ∈ P := hstep hqP prime_5435519 (by decide) (by rw [hform]; decide +kernel)
    exact hkill_pair 5 hA hB (by decide) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · -- t=73, k=5: 7^2 | q+1
    exact hkill_sq 7 hqP (by norm_num) (by decide) (by rw [hform]; decide +kernel)
  · -- t=77, k=425: 11^2 | q+1
    exact hkill_sq 11 hqP (by norm_num) (by decide) (by rw [hform]; decide +kernel)
  · -- t=81, k=542: 7, 13 | q+1 -> 7 | 14 collides with 7 | q+1
    have hA : 13 ∈ P := hstep hqP (by norm_num) (by decide) (by rw [hform]; decide +kernel)
    exact hkill_pair 7 hqP hA (by norm_num [hform]) (by norm_num) (by decide) (by rw [hform]; decide +kernel) (by decide)
  · -- t=91, k=1421: 690233, 3398104303570002922938883 | q+1 -> 101 divides both +1!
    have hA : p_690233 ∈ P := hstep hqP prime_690233 (by decide) (by rw [hform]; decide +kernel)
    have hB : p_3398104303570002922938883 ∈ P := hstep hqP prime_3398104303570002922938883 (by decide) (by rw [hform]; decide +kernel)
    exact hkill_pair 101 hA hB (by decide) (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
  · -- t=117, k=14: 3^4 | q+1 and 971 | q+1 -> 3^5 | 972 -> 3^9 | (q+1)(971+1)
    have hA : 971 ∈ P := hstep hqP (by norm_num) (by decide) (by rw [hform]; decide +kernel)
    have hne : q ≠ 971 := by norm_num [hform]
    have hsub : ({q, 971} : Finset ℕ) ⊆ P := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hp : ∏ p ∈ ({q, 971} : Finset ℕ), (p + 1) = (q + 1) * (971 + 1) := Finset.prod_pair hne
    have hprod : (q + 1) * (971 + 1) ∣ ∏ p ∈ P, (p + 1) := hp ▸ sub_prod_dvd hsub
    have h38 : 3 ^ 8 ∣ (q + 1) * (971 + 1) :=
      (show 3 ^ 8 = 3 ^ 4 * 3 ^ 4 by decide) ▸ mul_dvd_mul (by rw [hform]; decide +kernel) (by decide)
    exact not_3pow8_dvd_prod hP hdiv (h38.trans hprod)
  · -- t=125, k=5: 23 | q+1 collides with 23 | 137+1
    exact hkill_pair 23 hqP h137P (by norm_num [hform]) (by norm_num) (by decide) (by rw [hform]; decide +kernel) (by decide)
  · -- t=144, k=34: 11, 167, 749423, 2468946881 | q+1 -> v3=8 (5,23,137,q,11,167,749423,2468946881)
    have h11 : 11 ∈ P := hstep hqP (by norm_num) (by decide) (by rw [hform]; decide +kernel)
    have h167 : 167 ∈ P := hstep hqP (by norm_num) (by decide) (by rw [hform]; decide +kernel)
    have hA : p_749423 ∈ P := hstep hqP prime_749423 (by decide) (by rw [hform]; decide +kernel)
    have hB : p_2468946881 ∈ P := hstep hqP prime_2468946881 (by decide) (by rw [hform]; decide +kernel)
    have hq_val : q = 3032901347000164747248857685080177164813336577 := by norm_num [hform]
    subst hq_val
    have hsub : ({5, 23, 137, 3032901347000164747248857685080177164813336577, 11, 167, p_749423, p_2468946881} : Finset ℕ) ⊆ P := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hpeq : ∏ p ∈ ({5, 23, 137, 3032901347000164747248857685080177164813336577, 11, 167, p_749423, p_2468946881} : Finset ℕ), (p + 1) =
        (5 + 1) * ((23 + 1) * ((137 + 1) * ((3032901347000164747248857685080177164813336577 + 1) * ((11 + 1) * ((167 + 1) * ((p_749423 + 1) * (p_2468946881 + 1))))))) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
    have h38 : 3 ^ 8 ∣ ∏ p ∈ ({5, 23, 137, 3032901347000164747248857685080177164813336577, 11, 167, p_749423, p_2468946881} : Finset ℕ), (p + 1) := by
      rw [hpeq]; decide +kernel
    exact not_3pow8_dvd_prod hP hdiv (h38.trans (sub_prod_dvd hsub))
  · -- t=228, k=58: 13 | q+1 and R | q+1 -> 13 | R+1 collides with 13 | q+1
    have hR : p_427672316360953738964974188047080637010859316651583782264344449765341 ∈ P :=
      hstep hqP prime_427672316360953738964974188047080637010859316651583782264344449765341 (by decide) (by rw [hform]; decide +kernel)
    exact hkill_pair 13 hqP hR (by norm_num [hform, p_427672316360953738964974188047080637010859316651583782264344449765341])
      (by norm_num) (by decide) (by rw [hform]; decide +kernel) (by decide +kernel)

end OMAE1052K2048

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R1.H1 :=
  OMAE1052K2048.main
