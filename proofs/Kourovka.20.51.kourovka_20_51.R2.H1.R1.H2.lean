import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R2_H1_R1
import Mathlib

-- Step Kourovka.20.51.kourovka_20_51.R2.H1.R1.H2: hypothesis H2 of reduction Kourovka.20.51.kourovka_20_51.R2.H1.R1
-- Credit: @ehsanmok

namespace KH2

theorem unit_of_not_dvd {p n : ℕ} (hp : p.Prime) (x : ZMod (p ^ n))
    (hx : ¬ (p : ZMod (p ^ n)) ∣ x) : IsUnit x := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hxv : ((x.val : ℕ) : ZMod (p ^ n)) = x := ZMod.natCast_zmod_val x
  rw [← hxv, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  rintro ⟨k, hk⟩
  apply hx
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  rw [← hxv, hk]
  push_cast
  ring

theorem prime_pow_case {d p n : ℕ} (hd : 1 < d) (hp : p.Prime) (hn : 0 < n) (hdp : d ∣ p - 1) :
    ∃ u : ZMod (p ^ n), u ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i) := by
  have hp1 : 1 < p := hp.one_lt
  have hdle : d ≤ p - 1 := Nat.le_of_dvd (by omega) hdp
  have hp2 : p ≠ 2 := by omega
  have hpd : ¬ p ∣ d := fun h => by have := Nat.le_of_dvd (by omega) h; omega
  have hcop : Nat.Coprime d (p ^ (n - 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hpd))
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have := ZMod.isCyclic_units_of_prime_pow p hp hp2 n
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod (p ^ n))ˣ)
  have hcard : Nat.card (ZMod (p ^ n))ˣ = p ^ (n - 1) * (p - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hn]
  have hdg : d ∣ orderOf g := by rw [hg, hcard]; exact Dvd.dvd.mul_left hdp _
  have hg0 : orderOf g ≠ 0 := (orderOf_pos g).ne'
  have hvo : orderOf (g ^ (orderOf g / d)) = d := orderOf_pow_orderOf_div hg0 hdg
  set v := g ^ (orderOf g / d) with hv
  refine ⟨(v : ZMod (p ^ n)), ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← hvo, pow_orderOf_eq_one, Units.val_one]
  · intro i hi0 hid
    apply unit_of_not_dvd hp
    intro hdiv
    have hsub : (p : ZMod (p ^ n)) ∣ (v : ZMod (p ^ n)) ^ i - 1 := by
      rw [← dvd_neg, neg_sub]; exact hdiv
    have key := dvd_sub_pow_of_dvd_sub hsub (n - 1)
    rw [Nat.sub_add_cancel hn] at key
    have h0 : ((p : ZMod (p ^ n)) ^ n) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [h0, zero_dvd_iff, one_pow, sub_eq_zero] at key
    have h2 : (v ^ i) ^ p ^ (n - 1) = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      exact key
    have hA : orderOf (v ^ i) ∣ d := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← pow_mul, mul_comm, pow_mul, ← hvo, pow_orderOf_eq_one, one_pow]
    have hB : orderOf (v ^ i) ∣ p ^ (n - 1) := orderOf_dvd_of_pow_eq_one h2
    have h1 : orderOf (v ^ i) = 1 := by
      have := Nat.dvd_gcd hA hB
      rw [hcop.gcd_eq_one] at this
      exact Nat.dvd_one.mp this
    rw [orderOf_eq_one_iff] at h1
    have : d ∣ i := by rw [← hvo]; exact orderOf_dvd_of_pow_eq_one h1
    have := Nat.le_of_dvd hi0 this
    omega

theorem stronger (d : ℕ) (hd : 1 < d) : ∀ N : ℕ, 0 < N → (∀ r : ℕ, r.Prime → r ∣ N → d ∣ r - 1) →
    ∃ u : ZMod N, u ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i) := by
  intro N
  induction N using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _ h
    exact prime_pow_case hd hp hn (h p hp (dvd_pow_self p hn.ne'))
  | zero => intro h; omega
  | one => intro _ _; exact ⟨1, one_pow _, fun i _ _ => isUnit_of_subsingleton _⟩
  | coprime a b ha hb hab iha ihb =>
    intro _ h
    obtain ⟨x, hx1, hx2⟩ := iha (by omega) (fun r hr hra => h r hr (dvd_mul_of_dvd_left hra b))
    obtain ⟨y, hy1, hy2⟩ := ihb (by omega) (fun r hr hrb => h r hr (dvd_mul_of_dvd_right hrb a))
    let e := ZMod.chineseRemainder hab
    refine ⟨e.symm (x, y), ?_, ?_⟩
    · rw [← map_pow, Prod.pow_mk, hx1, hy1]
      exact map_one _
    · intro i hi0 hid
      have : (1 : ZMod (a * b)) - e.symm (x, y) ^ i = e.symm (1 - (x, y) ^ i) := by
        rw [map_sub, map_pow, map_one]
      rw [this]
      apply IsUnit.map
      exact Prod.isUnit_iff.mpr ⟨by simpa using hx2 i hi0 hid, by simpa using hy2 i hi0 hid⟩


end KH2

theorem OMA.solution : OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R1.H2 := by
  intro d N hd hN h
  exact KH2.stronger d hd N (by omega) h
