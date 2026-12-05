import OMAStatements.S_mo_498971
import Mathlib

/-!
Reduction mo-498971.R1 (Wagstaff primality criterion via Chebyshev polynomials).
Proved here: the necessity direction. If `W_p = (2^p+1)/3` is prime (p an odd prime), then
`W_p` divides `T_{W_{p-2}}(3)`. The proof works with 2x2 matrices over `ZMod W_p`: with
`S = [[0,2],[1,0]]` (a square root of 2) one has `(1+S)^W = 1 - S` because 2 is a non-residue
(`W_p % 8 = 3`), hence `(1+S)^(W+1) = -1`, and `(1+S)^2 = A = [[3,4],[2,3]]` has
`tr (A^n) = 2 T_n(3)`.
Left open: the sufficiency direction (divisibility implies primality), split by `p mod 4`.
-/

namespace OMA.R_mo_498971_R1

/-- Sufficiency for `p ≡ 1 (mod 4)`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 1 →
    (((2 ^ p + 1) / 3 : ℕ) : ℤ) ∣
        (Polynomial.Chebyshev.T ℤ (((2 ^ (p - 2) + 1) / 3 : ℕ) : ℤ)).eval 3 →
    ((2 ^ p + 1) / 3).Prime

/-- Sufficiency for `p ≡ 3 (mod 4)`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 →
    (((2 ^ p + 1) / 3 : ℕ) : ℤ) ∣
        (Polynomial.Chebyshev.T ℤ (((2 ^ (p - 2) + 1) / 3 : ℕ) : ℤ)).eval 3 →
    ((2 ^ p + 1) / 3).Prime

lemma sq_eq {R : Type} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) (h : X.det = 1) :
    X * X = X.trace • X - 1 := by
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;>
    first | ring1 | linear_combination (-1 : R) * h

lemma arith (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    ((2 ^ p + 1) / 3) % 8 = 3 ∧ (2 ^ p + 1) / 3 + 1 = 4 * ((2 ^ (p - 2) + 1) / 3) := by
  obtain ⟨k, hk⟩ := hodd
  have h2 := hp.two_le
  obtain ⟨j, rfl⟩ : ∃ j, p = 2 * j + 3 := ⟨k - 1, by omega⟩
  have e1 : 2 * j + 3 - 2 = 2 * j + 1 := by omega
  rw [e1]
  have hy : 2 ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
  have a1 : 2 ^ (2 * j + 1) = 2 ^ (2 * j) * 2 := pow_succ _ _
  have a3 : 2 ^ (2 * j + 3) = 2 ^ (2 * j) * 8 := by rw [pow_add]; norm_num
  have h3 : 4 ^ j % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  rw [a1, a3, hy]
  generalize 4 ^ j = x at h3
  omega

lemma cheb (n : ℕ) :
    (Polynomial.Chebyshev.T ℤ ((n + 2 : ℕ) : ℤ)).eval 3 =
      6 * (Polynomial.Chebyshev.T ℤ ((n + 1 : ℕ) : ℤ)).eval 3
        - (Polynomial.Chebyshev.T ℤ (n : ℤ)).eval 3 := by
  have h := Polynomial.Chebyshev.T_add_two ℤ (n : ℤ)
  have e2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  have e1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  rw [e2, e1, h, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_X]
  have e3 : Polynomial.eval (3 : ℤ) (2 : Polynomial ℤ) = 2 := by
    first | exact Polynomial.eval_ofNat 2 3 | simp
  rw [e3]
  ring

lemma nec (W N : ℕ) (hW : W.Prime) (h8 : W % 8 = 3) (hN : W + 1 = 4 * N) :
    (W : ℤ) ∣ (Polynomial.Chebyshev.T ℤ (N : ℤ)).eval 3 := by
  haveI : Fact W.Prime := ⟨hW⟩
  have ne2 : (2 : ZMod W) ≠ 0 := by
    intro h
    have h20 : ((2 : ℕ) : ZMod W) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h20
    have := Nat.le_of_dvd (by norm_num) h20
    omega
  have ns2 : ¬ IsSquare (2 : ZMod W) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have p2 : (2 : ZMod W) ^ (W / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one W ne2 with h | h
    · exact absurd ((ZMod.euler_criterion W ne2).mpr h) ns2
    · exact h
  let S : Matrix (Fin 2) (Fin 2) (ZMod W) := !![0, 2; 1, 0]
  let A : Matrix (Fin 2) (Fin 2) (ZMod W) := !![3, 4; 2, 3]
  have hSS : S * S = (2 : ZMod W) • (1 : Matrix (Fin 2) (Fin 2) (ZMod W)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hA : (1 + S) ^ 2 = A := by
    rw [pow_two]
    have e : (1 + S) * (1 + S) = 1 + S + S + S * S := by noncomm_ring
    rw [e, hSS]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, A] <;> norm_num
  have hWodd : W = 2 * (W / 2) + 1 := by omega
  have hSW' : S ^ (2 * (W / 2) + 1) = -S := by
    rw [pow_succ, pow_mul, pow_two, hSS, smul_pow, one_pow, p2]
    simp
  have hSW : S ^ W = -S := (congrArg (fun k => S ^ k) hWodd).trans hSW'
  have hM : (1 + S) ^ W = 1 - S := by
    have hc : Commute (1 : Matrix (Fin 2) (Fin 2) (ZMod W)) S := Commute.one_left S
    have hadd : (1 + S) ^ W = 1 ^ W + S ^ W := by
      first
        | exact add_pow_char_of_commute _ _ _ hc
        | exact add_pow_char_of_commute _ hc
        | exact add_pow_char_of_commute hc
        | exact add_pow_char_of_commute _ _ hc
    rw [hadd, one_pow, hSW, sub_eq_add_neg]
  have hM1 : (1 + S) ^ (W + 1) = -1 := by
    rw [pow_succ, hM]
    have e : (1 - S) * (1 + S) = 1 - S * S := by noncomm_ring
    rw [e, hSS]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring1
  have hdetA : A.det = 1 := by
    rw [Matrix.det_fin_two]
    show (3 : ZMod W) * 3 - 4 * 2 = 1
    ring1
  have htrA : A.trace = 6 := by
    rw [Matrix.trace_fin_two]
    show (3 : ZMod W) + 3 = 6
    ring1
  have hAA : A * A = (6 : ZMod W) • A - 1 := by rw [sq_eq A hdetA, htrA]
  have hrec : ∀ n : ℕ, (A ^ (n + 2)).trace = 6 * (A ^ (n + 1)).trace - (A ^ n).trace := by
    intro n
    rw [pow_add, pow_two, hAA, mul_sub, mul_smul_comm, mul_one, ← pow_succ, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
  have htr : ∀ n : ℕ,
      (A ^ n).trace = 2 * (((Polynomial.Chebyshev.T ℤ (n : ℤ)).eval 3 : ℤ) : ZMod W) ∧
      (A ^ (n + 1)).trace
        = 2 * (((Polynomial.Chebyshev.T ℤ ((n + 1 : ℕ) : ℤ)).eval 3 : ℤ) : ZMod W) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [Matrix.trace_one]
      · rw [pow_one, htrA]
        simp
        ring1
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec, ih.1, ih.2, cheb]
      push_cast
      ring
  have hXX : A ^ N * A ^ N = -1 := by
    rw [← hA, ← pow_mul, ← pow_add, ← hM1, hN]
    congr 1
    omega
  have hdet : (A ^ N).det = 1 := by rw [Matrix.det_pow, hdetA, one_pow]
  have hsq := sq_eq (A ^ N) hdet
  rw [hXX] at hsq
  have h0 : (A ^ N).trace • A ^ N = 0 := by
    have h' := congrArg (fun Y => Y + 1) hsq
    simpa using h'.symm
  have h1 : (A ^ N).trace • (A ^ N * A ^ N) = 0 := by
    rw [← smul_mul_assoc, h0, zero_mul]
  rw [hXX] at h1
  have h2 := congrFun (congrFun h1 0) 0
  have h3 : (A ^ N).trace = 0 := by simpa using h2
  rw [(htr N).1] at h3
  have h4 : (((Polynomial.Chebyshev.T ℤ (N : ℤ)).eval 3 : ℤ) : ZMod W) = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h ne2
    · exact h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h4

theorem main : H1 → H2 → type_of% @OMA.S_mo_498971.main := by
  intro h1 h2 p hp hodd
  obtain ⟨h8, hN⟩ := arith p hp hodd
  constructor
  · intro hW
    exact nec _ _ hW h8 hN
  · intro hd
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    rcases h4 with h4 | h4
    · exact h1 p hp h4 hd
    · exact h2 p hp h4 hd

end OMA.R_mo_498971_R1
