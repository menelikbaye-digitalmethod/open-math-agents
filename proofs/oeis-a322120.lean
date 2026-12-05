import OMAStatements.S_oeis_a322120
import Mathlib

/-!
# OEIS A322120: a composite m with b^(m-1) = 1 mod (b^2-1)m is a strong pseudoprime to some base in 2..m-2

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. (1) m is odd (mod b+1 >= 3 an even m would give -1 = 1) and coprime to b. (2) With m-1 = 2t, b^(m-1)
- 1 = (b^2-1)*sum_{j<t} b^(2j), so m divides the sum; if a prime p | m had b^2 = 1 mod p the sum
would be t mod p, but 2t = -1 mod p; hence b^2 is not 1 modulo any prime factor of m. (3) Write m-1
= 2^s*d, d odd, and c = b^(2^s) mod m, so c^d = 1 mod m. If c is not 1 then c is not 0 or m-1 either
(as (-1)^d = -1), so a = c works with a^d = 1. (4) If c = 1: for each prime power q = p^e exactly
dividing m let h be least with b^(2^h) = 1 mod q; by (2) h >= 2, and since the only square roots of
1 modulo an odd prime power are 1 and -1, b^(2^(h-1)) = -1 and z = b^(2^(h-2)) satisfies z^2 = -1
mod q. By the Chinese remainder theorem there is a with a^2 = -1 mod m; then a is not 0, 1 or m-1, s
>= 2, and a^(2d) = (-1)^d = -1 mod m, the strong test with r = 1.
-/

open OMA.S_oeis_a322120

namespace OMA.A322120Proof

lemma modulus_odd {b m : ℕ} (hb : 2 ≤ b) (hm : 1 < m)
    (h : (b ^ 2 - 1) * m ∣ b ^ (m - 1) - 1) : Odd m := by
  by_contra hn
  have he : Odd (m - 1) := by
    rw [Nat.odd_iff] at hn ⊢
    omega
  have hb2 : b + 1 ∣ b ^ 2 - 1 := by
    refine ⟨b - 1, ?_⟩
    have : b - 1 + 1 = b := by omega
    have hb2 : 1 ≤ b ^ 2 := by nlinarith
    have := Nat.sub_add_cancel hb2
    nlinarith
  have hminus : b + 1 ∣ b ^ (m - 1) - 1 :=
    (dvd_mul_of_dvd_left hb2 m).trans h
  have hplus : b + 1 ∣ b ^ (m - 1) + 1 := by
    simpa using he.nat_add_dvd_pow_add_pow b 1
  have hp : 1 ≤ b ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
  have htwo : b + 1 ∣ 2 := by
    convert Nat.dvd_sub hplus hminus using 1
    omega
  have := Nat.le_of_dvd (by decide : 0 < 2) htwo
  omega

lemma prime_exclusion {b m : ℕ} (hb : 2 ≤ b) (hm : 1 < m) (ho : Odd m)
    (h : (b ^ 2 - 1) * m ∣ b ^ (m - 1) - 1) :
    ∀ p, p.Prime → p ∣ m → (b : ZMod p) ^ 2 ≠ 1 := by
  obtain ⟨t, ht⟩ := ho
  have hmt : m - 1 = 2 * t := by omega
  have hb2 : 2 ≤ b ^ 2 := by nlinarith
  let S := ∑ j ∈ Finset.range t, (b ^ 2) ^ j
  have hgeom : (b ^ 2 - 1) * S = b ^ (m - 1) - 1 := by
    have hg := geom_sum_mul_add (b ^ 2 - 1) t
    have hx : b ^ 2 - 1 + 1 = b ^ 2 := by omega
    rw [hx, ← pow_mul, ← hmt] at hg
    dsimp [S]
    rw [mul_comm]
    omega
  have hmS : m ∣ S := Nat.dvd_of_mul_dvd_mul_left (by omega) (hgeom.symm ▸ h)
  intro p hp hpm heq
  have : Fact p.Prime := ⟨hp⟩
  have hS : (S : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hpm.trans hmS)
  have ht0 : (t : ZMod p) = 0 := by
    simpa [S, Nat.cast_sum, Nat.cast_pow, heq] using hS
  have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpm
  have hmt' : (m : ZMod p) = 2 * (t : ZMod p) + 1 := by
    rw [show m = 2 * t + 1 by omega]
    push_cast
    rfl
  rw [hm0, ht0] at hmt'
  norm_num at hmt'

lemma unit_of_reduction {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (x : ZMod (p ^ e))
    (hx : ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).2
  intro hd
  apply hx
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).2 hd

lemma prime_power_sq_one {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hpodd : Odd p) (x : ZMod (p ^ e)) (hx : x ^ 2 = 1) :
    x = 1 ∨ x = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (dvd_pow_self p (by omega : e ≠ 0)) (ZMod p)
  have hprod : (x - 1) * (x + 1) = 0 := by
    calc
      (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
      _ = 0 := by rw [hx]; ring
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hzero
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 hzero
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    have : p = 2 := by have := hp.two_le; omega
    subst p
    norm_num at hpodd
  by_cases hleft : f (x - 1) = 0
  · left
    have hright : f (x + 1) ≠ 0 := by
      intro hr
      apply htwo
      have hh : f (x + 1) - f (x - 1) = 2 := by
        simp only [map_add, map_sub, map_one]
        ring
      rw [hr, hleft] at hh
      simpa using hh.symm
    exact sub_eq_zero.mp ((unit_of_reduction hp he (x + 1) hright).mul_left_eq_zero.mp hprod)
  · right
    exact eq_neg_of_add_eq_zero_left
      ((unit_of_reduction hp he (x - 1) hleft).mul_right_eq_zero.mp hprod)

lemma sqrt_neg_one_of_two_power {R : Type*} [CommRing R]
    (hroots : ∀ x : R, x ^ 2 = 1 → x = 1 ∨ x = -1)
    (x : R) (hx2 : x ^ 2 ≠ 1) (s : ℕ) (hs : x ^ (2 ^ s) = 1) :
    2 ≤ s ∧ ∃ z : R, z ^ 2 = -1 := by
  induction s with
  | zero =>
    simp only [pow_zero, pow_one] at hs
    simp [hs] at hx2
  | succ s ih =>
    by_cases ht : x ^ (2 ^ s) = 1
    · obtain ⟨hle, z, hz⟩ := ih ht
      exact ⟨by omega, z, hz⟩
    · have hsq : (x ^ (2 ^ s)) ^ 2 = 1 := by
        rw [← pow_mul, ← pow_succ]
        exact hs
      have hneg := (hroots _ hsq).resolve_left ht
      cases s with
      | zero =>
        simp only [pow_zero, pow_one] at hneg
        simp [hneg] at hx2
      | succ j =>
        refine ⟨by omega, x ^ (2 ^ j), ?_⟩
        simpa only [pow_succ, pow_mul] using hneg

lemma square_root {b s n : ℕ} (ho : Odd n)
    (hs : (b : ZMod n) ^ (2 ^ s) = 1)
    (hex : ∀ p, p.Prime → p ∣ n → (b : ZMod p) ^ 2 ≠ 1) :
    ∃ x : ZMod n, x ^ 2 = -1 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => norm_num at ho
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime_pow p e hp he =>
    have hd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hpo : Odd p := ho.of_dvd_nat hd
    have hx2 : (b : ZMod (p ^ e)) ^ 2 ≠ 1 := by
      intro hh
      apply hex p hp hd
      have hh' := congrArg (ZMod.castHom hd (ZMod p)) hh
      simpa only [map_pow, map_natCast, map_one] using hh'
    exact (sqrt_neg_one_of_two_power (prime_power_sq_one hp he hpo) _ hx2 s hs).2
  | coprime u v hu hv hcop ihu ihv =>
    have hdu : u ∣ u * v := dvd_mul_right _ _
    have hdv : v ∣ u * v := dvd_mul_left _ _
    have hsu : (b : ZMod u) ^ (2 ^ s) = 1 := by
      have hh := congrArg (ZMod.castHom hdu (ZMod u)) hs
      simpa only [map_pow, map_natCast, map_one] using hh
    have hsv : (b : ZMod v) ^ (2 ^ s) = 1 := by
      have hh := congrArg (ZMod.castHom hdv (ZMod v)) hs
      simpa only [map_pow, map_natCast, map_one] using hh
    obtain ⟨x, hx⟩ := ihu (ho.of_dvd_nat hdu) hsu
      (fun p hp hd => hex p hp (hd.trans hdu))
    obtain ⟨y, hy⟩ := ihv (ho.of_dvd_nat hdv) hsv
      (fun p hp hd => hex p hp (hd.trans hdv))
    refine ⟨(ZMod.chineseRemainder hcop).symm (x, y), ?_⟩
    apply (ZMod.chineseRemainder hcop).injective
    simp only [map_pow, map_neg, map_one, RingEquiv.apply_symm_apply]
    exact Prod.ext hx hy

lemma cast_pred {m : ℕ} (hm : 1 ≤ m) : ((m - 1 : ℕ) : ZMod m) = -1 := by
  rw [Nat.cast_sub hm, ZMod.natCast_self, Nat.cast_one, zero_sub]

lemma residue_bounds {m : ℕ} (hm : 1 < m) (x : ZMod m)
    (hzero : x ≠ 0) (hone : x ≠ 1) (hneg : x ≠ -1) :
    2 ≤ x.val ∧ x.val ≤ m - 2 := by
  have : NeZero m := ⟨by omega⟩
  have hlt := x.val_lt
  have h0 : x.val ≠ 0 := by
    intro h
    apply hzero
    rw [← x.natCast_zmod_val, h, Nat.cast_zero]
  have h1 : x.val ≠ 1 := by
    intro h
    apply hone
    rw [← x.natCast_zmod_val, h, Nat.cast_one]
  have hn : x.val ≠ m - 1 := by
    intro h
    apply hneg
    rw [← x.natCast_zmod_val, h, cast_pred (by omega)]
  omega

end OMA.A322120Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a322120.main := by
  intro b m hb hm _hcomp h
  have hdiv : (b ^ 2 - 1) * m ∣ b ^ (m - 1) - 1 := h.symm.dvd'
  have ho := OMA.A322120Proof.modulus_odd hb hm hdiv
  have hex := OMA.A322120Proof.prime_exclusion hb hm ho hdiv
  have hm3 : 2 < m := by
    have hmod := Nat.odd_iff.mp ho
    omega
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨hm⟩
  have : Fact (2 < m) := ⟨hm3⟩
  have hfermat : (b : ZMod m) ^ (m - 1) = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff (b ^ (m - 1)) 1 m).2
      (h.of_mul_left (b ^ 2 - 1))
    simpa only [Nat.cast_pow, Nat.cast_one] using hh
  obtain ⟨s, d, hd, hfac⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m - 1 ≠ 0)
  let c : ZMod m := (b : ZMod m) ^ (2 ^ s)
  have hcd : c ^ d = 1 := by
    dsimp [c]
    rw [← pow_mul, ← hfac]
    exact hfermat
  by_cases hc : c = 1
  · change (b : ZMod m) ^ (2 ^ s) = 1 at hc
    have hb2 : (b : ZMod m) ^ 2 ≠ 1 := by
      intro hh
      have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
      apply hex m.minFac hp (Nat.minFac_dvd m)
      have hh' := congrArg (ZMod.castHom (Nat.minFac_dvd m) (ZMod m.minFac)) hh
      simpa only [map_pow, map_natCast, map_one] using hh'
    have hs2 : 2 ≤ s := by
      by_contra hs
      have hcases : s = 0 ∨ s = 1 := by omega
      rcases hcases with rfl | rfl
      · simp only [pow_zero, pow_one] at hc
        exact hb2 (by rw [hc, one_pow])
      · exact hb2 (by simpa using hc)
    obtain ⟨x, hx⟩ := OMA.A322120Proof.square_root ho hc hex
    have hx0 : x ≠ 0 := by
      intro hh
      simp [hh] at hx
    have hx1 : x ≠ 1 := by
      intro hh
      apply ZMod.neg_one_ne_one (n := m)
      simpa [hh] using hx.symm
    have hxneg : x ≠ -1 := by
      intro hh
      apply ZMod.neg_one_ne_one (n := m)
      simpa [hh] using hx.symm
    obtain ⟨hlo, hhi⟩ := OMA.A322120Proof.residue_bounds hm x hx0 hx1 hxneg
    refine ⟨x.val, hlo, hhi, s, d, hd, hfac, Or.inr ⟨1, by omega, ?_⟩⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    rw [Nat.cast_pow, x.natCast_zmod_val, OMA.A322120Proof.cast_pred (by omega)]
    rw [pow_one, pow_mul, hx, hd.neg_one_pow]
  · have hc0 : c ≠ 0 := by
      intro hh
      have hd0 : d ≠ 0 := by
        intro hd0
        simp [hd0] at hd
      simp [hh, hd0] at hcd
    have hcneg : c ≠ -1 := by
      intro hh
      apply ZMod.neg_one_ne_one (n := m)
      simpa only [hh, hd.neg_one_pow] using hcd
    obtain ⟨hlo, hhi⟩ := OMA.A322120Proof.residue_bounds hm c hc0 hc hcneg
    refine ⟨c.val, hlo, hhi, s, d, hd, hfac, Or.inl ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ _).1
    simpa only [Nat.cast_pow, c.natCast_zmod_val, Nat.cast_one] using hcd
