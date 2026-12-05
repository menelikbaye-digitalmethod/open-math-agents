import OMAStatements.S_oeis_a078900

/-! Square divisors of Fermat numbers force a base-two Wieferich prime with
pure two-power order. The finite cutoff is the range of the search of
Crandall, Dilcher and Pomerance, Math. Comp. 66 (1997), 433–449. -/

namespace OMA.R_oeis_a078900_R1

def H1 : Prop := ∀ p : ℕ, p.Prime → p < 4*10^12 → p % 128 = 1 →
  (2 : ZMod (p^2))^(p-1) ≠ 1

def H2 : Prop := ∀ p : ℕ, p.Prime → 4*10^12 ≤ p → p % 128 = 1 →
  (∀ k : ℕ, p-1 ≠ 2^k) → (2 : ZMod (p^2))^(p-1) = 1 →
  ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ orderOf (2 : ZMod p)

lemma minus_one_mod {m n : ℕ} (hd : m ∣ Nat.fermatNumber n) :
    (2 : ZMod m)^(2^n) = -1 := by
  rw [eq_neg_iff_add_eq_zero]
  exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(2^n)+1) m).mpr hd

lemma not_fermat_shape {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p*p ∣ Nat.fermatNumber n) : ∀ k : ℕ, p-1 ≠ 2^k := by
  intro k hk
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have he : p = 2^k+1 := by omega
  obtain ⟨i,hi⟩ := Nat.pow_of_pow_add_prime (by decide : 1 < 2) hk0 (he ▸ hp)
  have hF : Nat.fermatNumber i = p := by simp [Nat.fermatNumber, ← hi, he]
  have hpd : p ∣ Nat.fermatNumber n := dvd_trans (dvd_mul_right p p) hd
  by_cases h : i=n
  · rw [← h,hF] at hd
    have := Nat.le_of_dvd hp.pos hd
    nlinarith
  · have cop := Nat.coprime_fermatNumber_fermatNumber h
    change Nat.gcd (Nat.fermatNumber i) (Nat.fermatNumber n) = 1 at cop
    rw [hF, Nat.gcd_eq_left hpd] at cop
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078900.main := by
  intro finite_search large n
  by_cases hn : n ≤ 4
  · apply Prime.squarefree
    apply Nat.prime_iff.mp
    interval_cases n <;> norm_num [Nat.fermatNumber]
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hd
  have hpd : p ∣ Nat.fermatNumber n := dvd_trans (dvd_mul_right p p) hd
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt n p (by omega) hp hpd
  have hs : p % 128 = 1 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 5 ≤ n by omega)
    have e : n+2 = 7+j := by omega
    rw [hk,e,pow_add]
    rw [show k * (2^7 * 2^j) = 128 * (k * 2^j) by ring]
    simp
  have hp2 : 2 < p := by have := hp.two_le; omega
  have : Fact (2 < p) := ⟨hp2⟩
  have : Fact p.Prime := ⟨hp⟩
  have hexp : p-1 = (2^n*2)*(2*k) := by
    rw [hk,Nat.add_sub_cancel,pow_add]
    ring
  have hw : (2 : ZMod (p^2))^(p-1) = 1 := by
    have hneg := minus_one_mod (m := p^2) (n := n) (by simpa [sq] using hd)
    rw [hexp,pow_mul, pow_mul (2 : ZMod (p^2)) (2^n) 2,hneg,neg_one_sq,one_pow]
  by_cases hsmall : p < 4*10^12
  · exact finite_search p hp hsmall hs hw
  obtain ⟨q,hq,hq2,hqo⟩ := large p hp (by omega) hs (not_fermat_shape hp hp2 hd) hw
  have hord : orderOf (2 : ZMod p) = 2^(n+1) := by
    apply orderOf_eq_prime_pow
    · rw [minus_one_mod hpd]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ,pow_mul,minus_one_mod hpd,neg_one_sq]
  rw [hord] at hqo
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hqo))

end OMA.R_oeis_a078900_R1
