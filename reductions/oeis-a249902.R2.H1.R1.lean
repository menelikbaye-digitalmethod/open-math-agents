import OMAReductions.R_oeis_a249902_R2
import Mathlib

/-!
# The ternary repunit in A249902

Two periodic tests narrow the exponents that can give simultaneous prime
neighbors. Compositeness of the ternary repunit then supplies the prescribed
small factor via the multiplicative order of three.
-/

namespace OMA.R_oeis_a249902_R2_H1_R1

private theorem neighbor_coprime {m r k : ℕ} (hm : 0 < m)
    (hperiod : 3^r ≡ 1 [MOD m]) (hsize : m < 2*3^k-1)
    (hminus : (2*3^k-1).Prime) (hplus : (2*3^k+1).Prime) :
    (2*3^(k%r)-1).Coprime m ∧ (2*3^(k%r)+1).Coprime m := by
  have hp : 3^k ≡ 3^(k%r) [MOD m] := by
    have eq := (hperiod.pow (k/r)).mul_right (3^(k%r))
    simpa only [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] using eq
  have positive (j : ℕ) : 1 ≤ 2*3^j := by
    have := Nat.one_le_pow j 3 (by decide)
    omega
  have coprime (x y : ℕ) (hx : x.Prime) (hxy : m < x)
      (he : x ≡ y [MOD m]) : y.Coprime m := by
    have hc : x.Coprime m :=
      hx.coprime_iff_not_dvd.mpr fun hd => (not_le_of_gt hxy) (Nat.le_of_dvd hm hd)
    change Nat.gcd x m = 1 at hc
    change Nat.gcd y m = 1
    rwa [Nat.gcd_comm y m, Nat.gcd_rec, ← he, ← Nat.gcd_rec, Nat.gcd_comm]
  exact ⟨coprime _ _ hminus hsize
      (Nat.ModEq.sub (positive k) (positive (k%r)) (hp.mul_left 2) Nat.ModEq.rfl),
    coprime _ _ hplus (by omega) ((hp.mul_left 2).add_right 1)⟩

/-- The first two extra period tests for the simultaneous prime neighbors. -/
theorem stricter_neighbor_exponents {k : ℕ} (hk : 3 ≤ k)
    (hm : (2*3^k-1).Prime) (hp : (2*3^k+1).Prime) :
    k % 8 ≠ 2 ∧ k % 11 ≠ 4 := by
  have hlow : 27 ≤ 3^k := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hk
  have h17 := neighbor_coprime (m:=17) (r:=16) (by decide)
    (by decide) (by omega) hm hp
  have h23 := neighbor_coprime (m:=23) (r:=11) (by decide)
    (by decide) (by omega) hm hp
  have t17 : ∀ j : Fin 16, (2*3^j.val-1).Coprime 17 → (2*3^j.val+1).Coprime 17 →
      j.val % 8 ≠ 2 := by decide
  have t23 : ∀ j : Fin 11, (2*3^j.val-1).Coprime 23 → (2*3^j.val+1).Coprime 23 →
      j.val ≠ 4 := by decide
  constructor
  · have h := t17 ⟨k%16, Nat.mod_lt k (by decide)⟩ h17.1 h17.2
    change (k%16)%8 ≠ 2 at h
    rwa [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)] at h
  · exact t23 ⟨k%11, Nat.mod_lt k (by decide)⟩ h23.1 h23.2


/-- A composite ternary repunit of odd prime length has a witness of the
exact form required in the project's open hypothesis. -/
theorem witness_of_composite_repunit {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hn : ¬ ((3^p-1)/2).Prime) :
    ∃ a : ℕ, 0 < a ∧ (2*p*a+1)^2 ≤ (3^p-1)/2 ∧
      3^p ≡ 1 [MOD 2*p*a+1] := by
  let n : ℕ := (3^p-1)/2
  have powbig : 9 ≤ (3:ℕ)^p := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : 2 ≤ p)
  have hn1 : 1 < n := by dsimp [n]; omega
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqv : q ∣ n := Nat.minFac_dvd _
  have hsq : q^2 ≤ n := Nat.minFac_sq_le_self (by omega) hn
  have h2 : 2 ∣ 3^p-1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow p 3 (by decide))).mp
      (show 3^p ≡ 1 [MOD 2] by simpa using (show 3 ≡ 1 [MOD 2] by decide).pow p).symm
  have h_eq : n*2 = 3^p-1 := Nat.div_mul_cancel h2
  have hqd : q ∣ 3^p-1 := h_eq ▸ dvd_mul_of_dvd_left hqv 2
  have hmod : 3^p ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow p 3 (by decide))).mpr hqd).symm
  have podd := hp.odd_of_ne_two (by omega)
  have hq2 : q ≠ 2 := by
    intro he
    have h4 : 4 ∣ 3^p-1 := by
      rw [he] at hqv
      obtain ⟨c,hc⟩ := hqv
      exact ⟨c,by omega⟩
    have hm : (3 : ZMod 4)^p = 1 := by
      have hh := (ZMod.natCast_eq_natCast_iff (3^p) 1 4).mpr
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow p 3 (by decide))).mpr h4).symm
      push_cast at hh
      exact hh
    obtain ⟨t,ht⟩ := podd
    rw [ht, pow_add, pow_mul, show (3:ZMod 4)^2=1 by decide, one_pow, one_mul] at hm
    exact (by decide : (3:ZMod 4)^1 ≠ 1) hm
  have : Fact q.Prime := ⟨hq⟩
  have hz : (3 : ZMod q)^p = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff (3^p) 1 q).mpr hmod
    push_cast at h
    exact h
  have hz0 : (3 : ZMod q) ≠ 0 := by
    intro he
    rw [he, zero_pow (by omega : p ≠ 0)] at hz
    exact zero_ne_one hz
  have hz1 : (3 : ZMod q) ≠ 1 := by
    intro he
    have hi : (3:ℕ) ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff 3 1 q).mp (by simpa using he)
    have hd : q ∣ 2 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 3)).mp hi.symm
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hq.two_le
    omega
  have hor : orderOf (3 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hz) with h | h
    · exact (hz1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hpq : p ∣ q-1 := by
    rw [← hor]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz0)
  have htq : 2 ∣ q-1 := by
    obtain ⟨t,ht⟩ := hq.odd_of_ne_two hq2
    exact ⟨t,by omega⟩
  have hboth : 2*p ∣ q-1 :=
    (hp.coprime_iff_not_dvd.mpr (fun h => by
       have := Nat.le_of_dvd (by decide : 0 < 2) h
       omega)).symm.mul_dvd_of_dvd_of_dvd htq hpq
  obtain ⟨a,ha⟩ := hboth
  have hql : 1 < q := hq.one_lt
  have hform : q = 2*p*a+1 := by omega
  have hapos : 0 < a := by
    by_contra! h
    have : a = 0 := by omega
    simp [this] at hform
    omega
  rw [hform] at hsq hmod
  exact ⟨a,hapos,hsq,hmod⟩

/-- The remaining compositeness assertion when eleven divides the exponent. -/
def H1 : Prop := ∀ k : ℕ, 1752 ≤ k →
    k % 210 ∈ ([0, 30, 60, 150, 180] : List ℕ) →
    k % 8 ≠ 2 → k % 11 = 0 →
    (k+1).Prime → (2*3^k-1).Prime → (2*3^k+1).Prime →
    ¬ ((3^(k+1)-1)/2).Prime

/-- The remaining compositeness assertion for the other admissible residues. -/
def H2 : Prop := ∀ k : ℕ, 1752 ≤ k →
    k % 210 ∈ ([0, 30, 60, 150, 180] : List ℕ) →
    k % 8 ≠ 2 → k % 11 ≠ 0 → k % 11 ≠ 4 →
    (k+1).Prime → (2*3^k-1).Prime → (2*3^k+1).Prime →
    ¬ ((3^(k+1)-1)/2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a249902_R2.H1 := by
  intro h1 h2 k hk h210 hkprime hm hp
  obtain ⟨h8,h11⟩ := stricter_neighbor_exponents (by omega) hm hp
  apply witness_of_composite_repunit hkprime (by omega)
  by_cases h : k % 11 = 0
  · exact h1 k hk h210 h8 h hkprime hm hp
  · exact h2 k hk h210 h8 h h11 hkprime hm hp

end OMA.R_oeis_a249902_R2_H1_R1
