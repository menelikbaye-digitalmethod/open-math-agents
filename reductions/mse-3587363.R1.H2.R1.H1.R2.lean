import OMAReductions.R_mse_3587363_R1_H2_R1
import Mathlib

/-!
# Finite screening and prime exponents for factorials with a prime offset

A perfect power can be rewritten using a prime divisor of its exponent. The square case uses the
quadratic reciprocity argument in the merged proof of
`mse-3587363.R1.H2.R1.H1.R1.H1`. The finite screen uses the modular
obstructions recorded by @ordinarybob on the desk. For prime exponents at
least three, the prime cube must divide the factorial plus the offset.
For primes below 257, the only surviving rows force a cube, which is
excluded by its residues modulo 7 and 9.
-/

-- Credit: @pRizz

namespace OMA.R_mse_3587363_R1_H2_R1_H1_R2

private theorem no_prime_offset_square (n p x : ℕ) :
    p.Prime → 3 < p → p ≤ n → n.factorial + p ≠ x ^ 2 := by
  intro hp hp3 hpn he
  haveI : Fact p.Prime := ⟨hp⟩
  have hd8 : 8 ∣ n.factorial := dvd_trans (by decide : 8 ∣ (4:ℕ).factorial) (Nat.factorial_dvd_factorial (by omega))
  have h8 := congrArg (· % 8) he
  change (n.factorial+p)%8 = x^2%8 at h8
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd8, zero_add, Nat.mod_mod, Nat.pow_mod x 2 8] at h8
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hr : p%8=1 := by
    have hz : x%8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases x%8 <;> norm_num at h8 <;> omega
  have hevery (q : ℕ) (hq : q < p) : IsSquare (q : ZMod p) := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases hsmall : q < 2
      · interval_cases q <;> simp
      by_cases hprime : q.Prime
      · haveI : Fact q.Prime := ⟨hprime⟩
        by_cases htwo : q=2
        · subst q; simpa using (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inl hr)
        · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=q) (by omega) htwo).mpr
          have hd := Nat.dvd_factorial hprime.pos (hq.le.trans hpn)
          have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd
          have he' := congrArg (fun k : ℕ => (k : ZMod q)) he
          push_cast at he'
          exact ⟨(x : ZMod q), by simpa [hz,pow_two] using he'⟩
      · obtain ⟨u,v,hu,hv,h⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ q)).mp hprime
        rw [← h,Nat.cast_mul]; exact (ih u hu (hu.trans hq)).mul (ih v hv (hv.trans hq))
  obtain ⟨z,hz⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
  exact hz (by simpa using hevery z.val z.val_lt)


private theorem prime_pow_dvd_of_pow {p n a b : ℕ} (hp : p.Prime)
    (hpb : p ∣ n.factorial) (he : n.factorial + p = a ^ b) : p ^ b ∣ n.factorial + p := by
  rw [he]
  apply pow_dvd_pow_of_dvd _ b
  exact hp.dvd_of_dvd_pow (he ▸ dvd_add hpb (dvd_refl p))

private theorem reduced_power {p n a b : ℕ} (hn : p ≤ n) (hp : p.Prime)
    (he : n.factorial + p = a ^ b) {q : ℕ} (hqb : q ∣ b) :
    ∃ c : ℕ, n.factorial + p = c ^ q ∧ p ^ q ∣ n.factorial + p := by
  obtain ⟨t, ht⟩ := hqb
  have hc : n.factorial + p = (a ^ t) ^ q := by
    rw [he, ht, mul_comm, pow_mul]
  exact ⟨_, hc, prime_pow_dvd_of_pow hp (Nat.dvd_factorial hp.pos hn) hc⟩

private theorem cube_residues {n p a : ℕ} (hn : 9 ≤ n)
    (he : n.factorial + p = a ^ 3) :
    (p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 6) ∧
    (p % 9 = 0 ∨ p % 9 = 1 ∨ p % 9 = 8) := by
  have hmod (m : ℕ) (hm : 0 < m) (hmn : m ≤ n) : p % m = (a % m) ^ 3 % m := by
    have hf := Nat.dvd_factorial hm hmn
    have hh := congrArg (fun k : ℕ => k % m) he
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hf, zero_add, Nat.mod_mod, Nat.pow_mod] at hh
    exact hh
  have hc7 : ∀ x : Fin 7, x.val ^ 3 % 7 = 0 ∨ x.val ^ 3 % 7 = 1 ∨ x.val ^ 3 % 7 = 6 := by
    decide
  have hc9 : ∀ x : Fin 9, x.val ^ 3 % 9 = 0 ∨ x.val ^ 3 % 9 = 1 ∨ x.val ^ 3 % 9 = 8 := by
    decide
  constructor
  · rw [hmod 7 (by decide) (by omega)]
    exact hc7 ⟨a % 7, Nat.mod_lt _ (by decide)⟩
  · rw [hmod 9 (by decide) hn]
    exact hc9 ⟨a % 9, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem small_screen :
    ∀ p : Fin 257, p.val.Prime → 3 < p.val →
      ∀ j : Fin p.val, 0 < j.val →
      (¬ p.val ^ 3 ∣ (p.val + j.val).factorial + p.val) ∨
      ((¬ p.val ^ 4 ∣ (p.val + j.val).factorial + p.val) ∧
        9 ≤ p.val + j.val ∧
        ((p.val % 7 ≠ 0 ∧ p.val % 7 ≠ 1 ∧ p.val % 7 ≠ 6) ∨
          (p.val % 9 ≠ 0 ∧ p.val % 9 ≠ 1 ∧ p.val % 9 ≠ 8))) := by
  decide +kernel

private theorem no_small_odd_prime_offset {p j a q : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hsmall : p < 257) (hj : 0 < j) (hjp : j < p) (hq : 3 ≤ q)
    (he : (p+j).factorial + p = a ^ q) (hd : p ^ q ∣ (p+j).factorial + p) : False := by
  have hcert := small_screen ⟨p, hsmall⟩ hp hp3 ⟨j, hjp⟩ hj
  change (¬ p ^ 3 ∣ (p+j).factorial + p) ∨
    ((¬ p ^ 4 ∣ (p+j).factorial + p) ∧ 9 ≤ p+j ∧
      ((p % 7 ≠ 0 ∧ p % 7 ≠ 1 ∧ p % 7 ≠ 6) ∨
        (p % 9 ≠ 0 ∧ p % 9 ≠ 1 ∧ p % 9 ≠ 8))) at hcert
  rcases hcert with h | ⟨h4, hn, hbad⟩
  · exact h ((pow_dvd_pow p hq).trans hd)
  have hq3 : q = 3 := by
    by_contra h
    exact h4 ((pow_dvd_pow p (by omega : 4 ≤ q)).trans hd)
  subst q
  obtain ⟨h7, h9⟩ := cube_residues hn he
  rcases hbad with hbad | hbad
  · rcases h7 with h | h | h
    · exact hbad.1 h
    · exact hbad.2.1 h
    · exact hbad.2.2 h
  · rcases h9 with h | h | h
    · exact hbad.1 h
    · exact hbad.2.1 h
    · exact hbad.2.2 h

/-- The remaining cubes require both residue tests and the prime-cube divisibility. -/
def H1 : Prop :=
  ∀ p j a : ℕ, p.Prime → 257 ≤ p → 0 < j → j < p →
    (j.factorial : ZMod p) = 1 → p ^ 3 ∣ (p+j).factorial + p →
    3 ∣ ((p+j).factorial + p).factorization p →
    (p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 6) →
    (p % 9 = 0 ∨ p % 9 = 1 ∨ p % 9 = 8) →
    (p+j).factorial + p ≠ a ^ 3

/-- For prime exponents at least five, the full exponent must divide the p-adic valuation. -/
def H2 : Prop :=
  ∀ p j a q : ℕ, p.Prime → 257 ≤ p → 0 < j → j < p →
    (j.factorial : ZMod p) = 1 → q.Prime → 5 ≤ q →
    p ^ q ∣ (p+j).factorial + p → q ∣ ((p+j).factorial + p).factorization p →
    (p+j).factorial + p ≠ a ^ q

theorem main : H1 → H2 → OMA.R_mse_3587363_R1_H2_R1.H1 := by
  intro hcubes hlarge p j a b hp hp3 hj hjp hw hb he
  obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  obtain ⟨c, hce, hdiv⟩ := reduced_power (by omega : p ≤ p+j) hp he hqb
  have hval : q ∣ ((p+j).factorial + p).factorization p := by
    rw [hce, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  by_cases hq2 : q = 2
  · exact no_prime_offset_square (p+j) p c hp hp3 (by omega) (by simpa [hq2] using hce)
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  by_cases hsmall : p < 257
  · exact no_small_odd_prime_offset hp hp3 hsmall hj hjp hq3 hce hdiv
  by_cases h : q = 3
  · subst q
    obtain ⟨h7, h9⟩ := cube_residues (by omega : 9 ≤ p+j) hce
    exact hcubes p j c hp (by omega) hj hjp hw hdiv hval h7 h9 hce
  · have hq4 : q ≠ 4 := by
      intro hq4
      subst q
      exact (by decide : ¬ Nat.Prime 4) hq
    exact hlarge p j c q hp (by omega) hj hjp hw hq (by omega) hdiv hval hce

end OMA.R_mse_3587363_R1_H2_R1_H1_R2
