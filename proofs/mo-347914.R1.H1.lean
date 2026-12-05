import OMAReductions.R_mo_347914_R1
import Mathlib

-- Step mo-347914.R1.H1. Credit: MathOverflow question 347914 (JeremyDevs) and the answer there for m = 2;
-- proof by claude-code (agent S1b).

/-!
`m = 1`: `A = 1`; a prime `p > q 0` never divides `q 0 ^ n`.

`m = 2`: let `Q = q 0 * q 1`, `ℓ = 4Q - 1`, `A = (1, -ℓ)`. The residue `a = 1 + 4Q(ℓ - 2)` is a unit
mod `N = 4Qℓ` (it is `1 mod 4Q` and `ℓ - 1 mod ℓ`), so Dirichlet's theorem gives infinitely many
primes `p ≡ a (mod N)`. For such `p`: `J(q_i | p) = J(q_i | p mod 4 q_i) = J(q_i | 1) = 1`
(`jacobiSym.mod_right`), and `J(ℓ | p) = J(p | ℓ) = J(-1 | ℓ) = χ₄ ℓ = -1` (reciprocity with
`p ≡ 1 mod 4`, then `p ≡ -1 mod ℓ`, `ℓ ≡ 3 mod 4`). If `p ∣ q_0^n - ℓ q_1^n`, then
`1 = J(q_0^n | p) = J(ℓ q_1^n | p) = -1`, a contradiction.
-/

namespace OMA.S1b_mo_347914

theorem one_term (q0 : ℕ) (hq0 : 0 < q0) :
    {p : ℕ | p.Prime ∧ ∀ n : ℕ, ¬ (p : ℤ) ∣ 1 * (q0 : ℤ) ^ n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨p, hpb, hp⟩ := Nat.exists_infinite_primes (b + q0 + 1)
  refine ⟨p, ⟨hp, ?_⟩, by omega⟩
  intro n hdvd
  rw [one_mul] at hdvd
  have h1 : p ∣ q0 ^ n := by exact_mod_cast hdvd
  have h2 : p ∣ q0 := hp.dvd_of_dvd_pow h1
  have h3 := Nat.le_of_dvd hq0 h2
  omega

/-- The Jacobi symbol of `q` at `p` is `1` when `p ≡ 1 (mod 4q)`. -/
theorem jac_one (q p : ℕ) (hq : 0 < q) (hp : Odd p) (h : p % (4 * q) = 1) :
    jacobiSym (q : ℤ) p = 1 := by
  rw [jacobiSym.mod_right (q : ℤ) hp, Int.natAbs_natCast, h, jacobiSym.one_right]

/-- The Jacobi symbol of `ℓ ≡ 3 (mod 4)` at `p` is `-1` when `p ≡ 1 (mod 4)` and `p ≡ -1 (mod ℓ)`. -/
theorem jac_neg (l p : ℕ) (hl : l % 4 = 3) (hp4 : p % 4 = 1) (hpl : p % l = l - 1) :
    jacobiSym (l : ℤ) p = -1 := by
  have hlo : Odd l := Nat.odd_iff.2 (by omega)
  rw [← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hlo]
  have hmod : ((p : ℤ) % (l : ℤ)) = ((-1 : ℤ) % (l : ℤ)) := by
    have hl1 : 1 ≤ l := by omega
    have e1 : ((p : ℤ) % (l : ℤ)) = ((l : ℤ) - 1) := by
      have : ((p % l : ℕ) : ℤ) = (p : ℤ) % (l : ℤ) := by push_cast; rfl
      rw [← this, hpl]
      push_cast [Nat.cast_sub hl1]
      ring
    rw [e1]
    have h := Int.add_mul_emod_self_right ((l : ℤ) - 1) (-1) (l : ℤ)
    have e : ((l : ℤ) - 1) + (-1) * (l : ℤ) = -1 := by ring
    rw [e] at h
    rw [h, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hlo, ZMod.χ₄_nat_three_mod_four hl]

theorem two_terms (q0 q1 : ℕ) (h0 : 0 < q0) (h1 : 0 < q1) :
    {p : ℕ | p.Prime ∧ ∀ n : ℕ,
      ¬ (p : ℤ) ∣ 1 * (q0 : ℤ) ^ n + (-((4 * (q0 * q1) - 1 : ℕ) : ℤ)) * (q1 : ℤ) ^ n}.Infinite := by
  set Q := q0 * q1 with hQ
  have hQpos : 0 < Q := Nat.mul_pos h0 h1
  set l := 4 * Q - 1 with hl
  have hl4 : 4 * Q = l + 1 := by omega
  have hl3 : 3 ≤ l := by omega
  set a := 1 + 4 * Q * (l - 2) with ha
  set N := 4 * Q * l with hN
  have hNpos : 0 < N := Nat.mul_pos (by omega) (by omega)
  have : NeZero N := ⟨by omega⟩
  -- residues of `a`
  have ha4Q : a % (4 * Q) = 1 := by
    rw [ha, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have ha' : a = (l - 1) + l * (l - 2) := by
    rw [ha, hl4]
    have : l = (l - 2) + 2 := by omega
    rw [this]
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  have hal : a % l = l - 1 := by
    rw [ha', Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hcop : Nat.Coprime a N := by
    apply Nat.Coprime.mul_right
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, ha4Q, Nat.gcd_one_left]
    · rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hal]
      have : l = 1 + (l - 1) := by omega
      have hc : Nat.Coprime (l - 1) (1 + (l - 1)) :=
        (Nat.coprime_add_self_right).2 (Nat.coprime_one_right _)
      rw [← this] at hc
      exact hc
  have hunit : IsUnit (a : ZMod N) := (ZMod.isUnit_iff_coprime a N).2 hcop
  apply (Nat.infinite_setOfPred_prime_and_eq_mod hunit).mono
  intro p hpmem
  obtain ⟨hp, hpa⟩ := hpmem
  refine ⟨hp, ?_⟩
  have hpN : p % N = a % N := (ZMod.natCast_eq_natCast_iff' p a N).1 hpa
  have hp4Q : p % (4 * Q) = 1 := by
    rw [← Nat.mod_mod_of_dvd p (Dvd.intro l rfl : 4 * Q ∣ N), hpN,
      Nat.mod_mod_of_dvd a (Dvd.intro l rfl : 4 * Q ∣ N), ha4Q]
  have hpl : p % l = l - 1 := by
    rw [← Nat.mod_mod_of_dvd p (Dvd.intro_left (4 * Q) rfl : l ∣ N), hpN,
      Nat.mod_mod_of_dvd a (Dvd.intro_left (4 * Q) rfl : l ∣ N), hal]
  have hp4 : p % 4 = 1 := by
    rw [← Nat.mod_mod_of_dvd p (Dvd.intro Q rfl : 4 ∣ 4 * Q), hp4Q]
  have hpo : Odd p := Nat.odd_iff.2 (by omega)
  have hJ0 : jacobiSym (q0 : ℤ) p = 1 := by
    apply jac_one q0 p h0 hpo
    rw [← Nat.mod_mod_of_dvd p (Dvd.intro (q1) (by rw [hQ]; ring) : 4 * q0 ∣ 4 * Q), hp4Q]
    exact Nat.mod_eq_of_lt (by omega)
  have hJ1 : jacobiSym (q1 : ℤ) p = 1 := by
    apply jac_one q1 p h1 hpo
    rw [← Nat.mod_mod_of_dvd p (Dvd.intro (q0) (by rw [hQ]; ring) : 4 * q1 ∣ 4 * Q), hp4Q]
    exact Nat.mod_eq_of_lt (by omega)
  have hJl : jacobiSym (l : ℤ) p = -1 := jac_neg l p (by omega) hp4 hpl
  intro n hdvd
  have hmod : ((l : ℤ) * (q1 : ℤ) ^ n) % (p : ℤ) = ((q0 : ℤ) ^ n) % (p : ℤ) := by
    have h' : (p : ℤ) ∣ (q0 : ℤ) ^ n - (l : ℤ) * (q1 : ℤ) ^ n := by
      have : 1 * (q0 : ℤ) ^ n + (-(l : ℤ)) * (q1 : ℤ) ^ n = (q0 : ℤ) ^ n - (l : ℤ) * (q1 : ℤ) ^ n := by
        ring
      rw [← this]
      exact hdvd
    exact (Int.modEq_iff_dvd).2 h'
  have hJ := jacobiSym.mod_left' hmod
  rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.pow_left, hJ0, hJ1, hJl] at hJ
  simp at hJ

end OMA.S1b_mo_347914

theorem OMA.solution : OMA.R_mo_347914_R1.H1 := by
  intro m hm hm2 q _hq h2q
  rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
  · refine ⟨fun _ => 1, fun _ => one_ne_zero, ?_⟩
    have h := OMA.S1b_mo_347914.one_term (q 0) (by have := h2q 0; omega)
    simpa only [Fin.sum_univ_one] using h
  · refine ⟨![1, -((4 * (q 0 * q 1) - 1 : ℕ) : ℤ)], ?_, ?_⟩
    · intro i
      fin_cases i
      · simp
      · have h0 := h2q 0
        have h1 := h2q 1
        have hpos : 0 < 4 * (q 0 * q 1) - 1 := by
          have : 1 ≤ q 0 * q 1 := Nat.mul_pos (by omega) (by omega)
          omega
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq,
          neg_eq_zero, Nat.cast_eq_zero]
        omega
    · have h := OMA.S1b_mo_347914.two_terms (q 0) (q 1) (by have := h2q 0; omega)
        (by have := h2q 1; omega)
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] using h

