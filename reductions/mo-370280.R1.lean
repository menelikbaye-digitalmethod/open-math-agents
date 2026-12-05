import OMAStatements.S_mo_370280

open Polynomial
open scoped QuadraticAlgebra
open OMA.S_mo_370280

namespace ChebyshevPrimeTest

private abbrev Residue (p : ℕ) (c : ℤ) := QuadraticAlgebra (ZMod p) (c : ZMod p) 0

private def sqrt (p : ℕ) (c : ℤ) : Residue p c := ⟨0, 1⟩

private theorem sqrt_sq (p : ℕ) (c : ℤ) :
    sqrt p c ^ 2 = (c : Residue p c) := by
  ext <;> simp [sqrt, pow_two, QuadraticAlgebra.mk_mul_mk]

private def modHom (p : ℕ) (c : ℤ) : ℤ√c →+* Residue p c :=
  Zsqrtd.lift ⟨sqrt p c, by rw [← pow_two, sqrt_sq]⟩

private theorem modHom_coordinates (p : ℕ) {c : ℤ} (z : ℤ√c) :
    modHom p c z = ⟨(z.re : ZMod p), (z.im : ZMod p)⟩ := by
  ext <;> simp [modHom, sqrt]

private theorem modHom_eq_iff (p : ℕ) {c : ℤ} (z w : ℤ√c) :
    modHom p c z = modHom p c w ↔
      (z.re ≡ w.re [ZMOD p]) ∧ (z.im ≡ w.im [ZMOD p]) := by
  simp only [modHom_coordinates, QuadraticAlgebra.ext_iff, ZMod.intCast_eq_intCast_iff]

private def argument (p : ℕ) (c : ℤ) : Residue p c := 1 + sqrt p c

private theorem eval_value (p : ℕ) (c : ℤ) (n : ℕ) :
    modHom p c (chebyshevValue c n) =
      (Chebyshev.T (Residue p c) n).eval (argument p c) := by
  have evalInteger : chebyshevValue c n =
      (Chebyshev.T (ℤ√c) n).eval (⟨1, 1⟩ : ℤ√c) := by
    rw [chebyshevValue, aeval_def, ← eval_map, Chebyshev.map_T]
  rw [evalInteger, ← eval_map_apply, Chebyshev.map_T, modHom_coordinates]
  congr 1
  ext <;> norm_num [argument, sqrt]

private instance (p : ℕ) (c : ℤ) : CharP (Residue p c) p :=
  ⟨fun n => by
    change (⟨(n : ZMod p), 0⟩ : Residue p c) = ⟨0, 0⟩ ↔ p ∣ n
    simpa only [QuadraticAlgebra.ext_iff, and_true] using
      (CharP.cast_eq_zero_iff (ZMod p) p n)⟩

private theorem polynomial_frobenius (p : ℕ) (c : ℤ) [Fact p.Prime] (hp : p ≠ 2) :
    Chebyshev.T (Residue p c) p = X ^ p := by
  have notDvd : ¬ p ∣ 2 := fun h =>
    hp ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left (Fact.out : p.Prime).ne_one)
  have htwo : ((2 : ℕ) : ZMod p) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp notDvd
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero (by simpa only [Nat.cast_two] using htwo)
  let _ : Invertible (2 : Residue p c) :=
    Invertible.map (algebraMap (ZMod p) (Residue p c)) (2 : ZMod p)
  have f2r : (2 : Residue p c) ^ p = 2 := by
    change (QuadraticAlgebra.C (2 : ZMod p) : Residue p c) ^ p = QuadraticAlgebra.C 2
    rw [← QuadraticAlgebra.C_pow, ZMod.pow_card]
  have f2 : (2 : (Residue p c)[X]) ^ p = 2 := by
    change (C (2 : Residue p c)) ^ p = C 2
    rw [← C_pow, f2r]
  rw [chebyshev_T_eq_dickson_one_one, dickson_one_one_charP, pow_comp, X_comp, mul_pow, f2,
    show (2 : (Residue p c)[X]) = C (2 : Residue p c) from rfl,
    ← mul_assoc, ← C_mul, invOf_mul_self, C_1, one_mul]

private theorem sqrt_frobenius (p : ℕ) (c : ℤ) [Fact p.Prime] (odd : Odd p) :
    sqrt p c ^ p = (legendreSym p c : Residue p c) * sqrt p c := by
  have hp : p = 2 * (p / 2) + 1 := by
    obtain ⟨k, hk⟩ := odd
    omega
  calc
    sqrt p c ^ p = (sqrt p c ^ 2) ^ (p / 2) * sqrt p c := by
      rw [← pow_mul, ← pow_succ, ← hp]
    _ = (legendreSym p c : Residue p c) * sqrt p c := by
      rw [sqrt_sq]
      congr 1
      have he := congrArg (algebraMap (ZMod p) (Residue p c)) (legendreSym.eq_pow p c)
      simpa using he.symm

private theorem eval_prime (p : ℕ) (c : ℤ) [Fact p.Prime] (odd : Odd p) :
    (Chebyshev.T (Residue p c) p).eval (argument p c) =
      1 + (legendreSym p c : Residue p c) * sqrt p c := by
  rw [polynomial_frobenius p c (by intro h; subst p; exact (by decide : ¬Odd (2 : ℕ)) odd),
    eval_pow, eval_X, argument, add_pow_char _ _ p, one_pow, sqrt_frobenius p c odd]


-- Extract a prime carrying the negative sign from either argument of the Jacobi symbol.
private theorem prime_factor_with_sign (f : ℕ → ℤ) (atZero : f 0 ≠ -1)
    (atOne : f 1 = 1) (mul : ∀ a b, a ≠ 0 → b ≠ 0 → f (a*b) = f a * f b)
    (signs : ∀ a, f a = 0 ∨ f a = 1 ∨ f a = -1) (x : ℕ) (negative : f x = -1) :
    ∃ p, p.Prime ∧ p ∣ x ∧ f p = -1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have x0 : x ≠ 0 := fun h => atZero (h ▸ negative)
    have x1 : x ≠ 1 := by
      intro eq
      rw [eq, atOne] at negative
      omega
    let p := x.minFac
    have pp : p.Prime := Nat.minFac_prime x1
    obtain ⟨b, eq⟩ := Nat.minFac_dvd x
    have b0 : b ≠ 0 := by
      intro h
      exact x0 (by rw [eq, h, mul_zero])
    have product : f p * f b = -1 := by
      rw [← mul p b pp.ne_zero b0, ← eq, negative]
    rcases signs p with e | e | e
    · simp [e] at product
    · have hb : f b = -1 := by simpa [e] using product
      have blt : b < x := by
        calc
          b = 1*b := (one_mul b).symm
          _ < p*b := Nat.mul_lt_mul_of_pos_right pp.one_lt (Nat.pos_of_ne_zero b0)
          _ = x := eq.symm
      obtain ⟨q, hq, qdvd, hqsign⟩ := ih b blt hb
      exact ⟨q, hq, dvd_trans qdvd (eq ▸ dvd_mul_left b p), hqsign⟩
    · exact ⟨p, pp, Nat.minFac_dvd x, e⟩

private theorem prime_has_candidate (p : ℕ) [hp : Fact p.Prime] (odd : Odd p) :
    {c : ℕ | c.Prime ∧ c ≠ 2 ∧ jacobiSym c p = -1}.Nonempty := by
  have neTwo : p ≠ 2 := by
    intro h
    subst p
    exact (by decide : ¬Odd (2 : ℕ)) odd
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact neTwo)
  let b := if Odd a.val then a.val else a.val + p
  have oddB : Odd b := by
    unfold b
    split <;> rename_i h
    · exact h
    · rcases (Nat.even_or_odd a.val) with he | ho
      · exact he.add_odd odd
      · exact (h ho).elim
  have castB : (b : ZMod p) = a := by
    unfold b
    split <;> simp
  have signB : jacobiSym b p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact (legendreSym.eq_neg_one_iff' p).mpr (castB ▸ ha)
  obtain ⟨q, hq, qdvd, qsign⟩ :=
    prime_factor_with_sign (fun k => jacobiSym k p) (by
      rw [Nat.cast_zero, jacobiSym.zero_left hp.out.one_lt]
      decide)
      (by simp) (by intro x y _ _; simp [Nat.cast_mul, jacobiSym.mul_left])
      (fun k => jacobiSym.trichotomy k p) b signB
  refine ⟨q, hq, ?_, qsign⟩
  intro eq
  subst q
  exact (Nat.not_even_iff_odd.mpr oddB) (even_iff_two_dvd.mpr qdvd)

private theorem prime_passes (p : ℕ) (pp : p.Prime) (odd : Odd p) :
    (chebyshevValue (leastNonResidue p) p).re ≡ 1 [ZMOD p] ∧
      (chebyshevValue (leastNonResidue p) p).im ≡ -1 [ZMOD p] := by
  let _ : Fact p.Prime := ⟨pp⟩
  have sign : legendreSym p (leastNonResidue p) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact (Nat.sInf_mem (prime_has_candidate p odd)).2.2
  let c := (leastNonResidue p : ℤ)
  have eq : modHom p c (chebyshevValue c p) = modHom p c ⟨1, -1⟩ := by
    rw [eval_value, eval_prime p c odd, modHom_coordinates]
    dsimp [c] at sign ⊢
    rw [sign]
    ext <;> norm_num [sqrt, QuadraticAlgebra.mk_mul_mk]
  exact (modHom_eq_iff p _ _).mp eq

private theorem odd_prime_of_factor {p n : ℕ} (pp : p.Prime) (d : p ∣ n)
    (odd : Odd n) : Odd p := by
  apply pp.odd_of_ne_two
  intro h
  subst p
  exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr d)

private theorem inert_factor (c : ℤ) (n : ℕ) (sign : jacobiSym c n = -1) :
    ∃ p, p.Prime ∧ p ∣ n ∧ jacobiSym c p = -1 :=
  prime_factor_with_sign (jacobiSym c) (by simp) (by simp)
    (fun _ _ hx hy => jacobiSym.mul_right' c hx hy) (jacobiSym.trichotomy c) n sign

private theorem scalar_frobenius (p : ℕ) (c : ℤ) [Fact p.Prime] (z : ZMod p) :
    (QuadraticAlgebra.C z : Residue p c) ^ p = QuadraticAlgebra.C z := by
  rw [← QuadraticAlgebra.C_pow, ZMod.pow_card]

private theorem frobenius_coordinates (p : ℕ) (c : ℤ) [Fact p.Prime] (odd : Odd p)
    (z : Residue p c) :
    z ^ p = ⟨z.re, (legendreSym p c : ZMod p) * z.im⟩ := by
  have splitZ : z = QuadraticAlgebra.C z.re + QuadraticAlgebra.C z.im * sqrt p c := by
    ext <;> simp [sqrt]
  conv_lhs => rw [splitZ]
  rw [add_pow_char _ _ p, mul_pow, scalar_frobenius, scalar_frobenius,
    sqrt_frobenius p c odd]
  ext <;> simp [sqrt, mul_comm]

private theorem factor_value (p m : ℕ) (c : ℤ) (pp : p.Prime) (odd : Odd p) :
    modHom p c (chebyshevValue c (p*m)) = by
      let _ : Fact p.Prime := ⟨pp⟩
      exact ⟨(modHom p c (chebyshevValue c m)).re,
        (legendreSym p c : ZMod p) * (modHom p c (chebyshevValue c m)).im⟩ := by
  let _ : Fact p.Prime := ⟨pp⟩
  rw [eval_value, Nat.cast_mul, Chebyshev.T_mul, eval_comp,
    polynomial_frobenius p c (by intro h; subst p; exact (by decide : ¬Odd (2 : ℕ)) odd), eval_pow, eval_X,
    frobenius_coordinates p c odd, eval_value]

private theorem cofactor_pass {c : ℤ} {p m : ℕ} (pp : p.Prime) (odd : Odd p)
    (sign : jacobiSym c p = -1)
    (re : (chebyshevValue c (p*m)).re ≡ 1 [ZMOD p])
    (im : (chebyshevValue c (p*m)).im ≡ -1 [ZMOD p]) :
    (chebyshevValue c m).re ≡ 1 [ZMOD p] ∧ (chebyshevValue c m).im ≡ 1 [ZMOD p] := by
  let _ : Fact p.Prime := ⟨pp⟩
  have neg : legendreSym p c = -1 :=
    (jacobiSym.legendreSym.to_jacobiSym p c).trans sign
  have eq := (modHom_eq_iff p (chebyshevValue c (p*m)) ⟨1, -1⟩).mpr ⟨re, im⟩
  rw [factor_value p m c pp odd] at eq
  have re' := congrArg QuadraticAlgebra.re eq
  have im' := congrArg QuadraticAlgebra.im eq
  simp [neg, modHom_coordinates] at re' im'
  exact ⟨(ZMod.intCast_eq_intCast_iff _ 1 p).mp (by simpa using re'),
    (ZMod.intCast_eq_intCast_iff _ 1 p).mp (by simpa using im')⟩

private def Passes (n : ℕ) : Prop :=
  (chebyshevValue (leastNonResidue n) n).re ≡ 1 [ZMOD n] ∧
    (chebyshevValue (leastNonResidue n) n).im ≡ -1 [ZMOD n]

/-- A specified negative Jacobi sign forces a positive cofactor value at an inert prime divisor. -/
private def InertCofactor (n : ℕ) : Prop :=
  ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ n = p*m ∧
    jacobiSym (leastNonResidue n) p = -1 ∧
    (chebyshevValue (leastNonResidue n) m).re ≡ 1 [ZMOD p] ∧
    (chebyshevValue (leastNonResidue n) m).im ≡ 1 [ZMOD p]

private theorem cofactor_of_composite {n : ℕ} (odd : Odd n) (comp : ¬n.Prime)
    (neg : jacobiSym (leastNonResidue n) n = -1) (pass : Passes n) :
    InertCofactor n := by
  obtain ⟨p, pp, dvd, negp⟩ := inert_factor (leastNonResidue n) n neg
  obtain ⟨m, rfl⟩ := dvd
  have hodd := odd_prime_of_factor pp (dvd_mul_right p m) odd
  have m_gt : 1 < m := by
    by_contra! h
    interval_cases m
    · simp at odd
    · exact comp (by simpa using pp)
  have castDvd : (p : ℤ) ∣ ((p*m : ℕ) : ℤ) := mod_cast (dvd_mul_right p m)
  obtain ⟨r, i⟩ := cofactor_pass pp hodd negp (pass.1.of_dvd castDvd) (pass.2.of_dvd castDvd)
  exact ⟨p, m, pp, m_gt, rfl, negp, r, i⟩


/-- The prime divisors test the cofactor index, with the Legendre sign on the second coordinate. -/
private def FactorCongruences (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n →
    (chebyshevValue (leastNonResidue n) (n/p)).re ≡ 1 [ZMOD p] ∧
    jacobiSym (leastNonResidue n) p * (chebyshevValue (leastNonResidue n) (n/p)).im
      ≡ -1 [ZMOD p]

private theorem factor_congruences_iff (p m : ℕ) (c : ℤ) (pp : p.Prime) (odd : Odd p) :
    ((chebyshevValue c (p*m)).re ≡ 1 [ZMOD p] ∧ (chebyshevValue c (p*m)).im ≡ -1 [ZMOD p]) ↔
    ((chebyshevValue c m).re ≡ 1 [ZMOD p] ∧
      jacobiSym c p * (chebyshevValue c m).im ≡ -1 [ZMOD p]) := by
  let _ : Fact p.Prime := ⟨pp⟩
  rw [← modHom_eq_iff p (chebyshevValue c (p*m)) ⟨1, -1⟩,
    factor_value p m c pp odd]
  simp only [modHom_coordinates, QuadraticAlgebra.ext_iff, ← jacobiSym.legendreSym.to_jacobiSym,
    ZMod.intCast_eq_intCast_iff]
  rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff]

private theorem modEq_of_prime_factors {n : ℕ} (sf : Squarefree n) {a b : ℤ}
    (h : ∀ p : ℕ, p.Prime → p ∣ n → a ≡ b [ZMOD p]) : a ≡ b [ZMOD n] := by
  rw [Int.modEq_iff_dvd, ← Int.natAbs_dvd_natAbs]
  simp only [Int.natAbs_natCast]
  by_cases dz : (b-a).natAbs = 0
  · rw [dz]
    exact dvd_zero _
  · rw [← Nat.prod_primeFactors_of_squarefree sf, Nat.prod_primeFactors_dvd_iff dz]
    intro p pm
    obtain ⟨pp, pn, _⟩ := Nat.mem_primeFactors.mp pm
    refine Nat.mem_primeFactors.mpr ⟨pp, ?_, dz⟩
    simpa using Int.natAbs_dvd_natAbs.mpr (Int.modEq_iff_dvd.mp (h p pp pn))

theorem squarefree_test {n : ℕ} (odd : Odd n) (sf : Squarefree n) :
    Passes n ↔ FactorCongruences n := by
  have local_test (p : ℕ) (pp : p.Prime) (dvd : p ∣ n) :
      ((chebyshevValue (leastNonResidue n) n).re ≡ 1 [ZMOD p] ∧
        (chebyshevValue (leastNonResidue n) n).im ≡ -1 [ZMOD p]) ↔
      ((chebyshevValue (leastNonResidue n) (n/p)).re ≡ 1 [ZMOD p] ∧
        jacobiSym (leastNonResidue n) p * (chebyshevValue (leastNonResidue n) (n/p)).im
          ≡ -1 [ZMOD p]) := by
    simpa only [Nat.mul_comm p (n/p), Nat.div_mul_cancel dvd] using
      factor_congruences_iff p (n/p) (leastNonResidue n) pp (odd_prime_of_factor pp dvd odd)
  constructor
  · intro pass p pp dvd
    have castDvd : (p : ℤ) ∣ (n : ℤ) := mod_cast dvd
    exact (local_test p pp dvd).mp ⟨pass.1.of_dvd castDvd, pass.2.of_dvd castDvd⟩
  · intro cond
    exact ⟨modEq_of_prime_factors sf (fun p pp d => ((local_test p pp d).mpr (cond p pp d)).1),
      modEq_of_prime_factors sf (fun p pp d => ((local_test p pp d).mpr (cond p pp d)).2)⟩

private theorem zero_parameter (n : ℕ) : chebyshevValue 0 n = ⟨1, (n : ℤ)^2⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebyshevValue]; rfl
  | one => simp [chebyshevValue]
  | more n first second =>
    simp only [chebyshevValue, Nat.cast_add, Nat.cast_one, Nat.cast_two] at first second ⊢
    rw [Chebyshev.T_add_two, map_sub, map_mul, map_mul, aeval_X, map_ofNat, second, first]
    ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private theorem passing_parameter {n : ℕ} (ngt : 1 < n) (pass : Passes n) :
    jacobiSym (leastNonResidue n) n = -1 := by
  let C := {c : ℕ | c.Prime ∧ c ≠ 2 ∧ jacobiSym c n = -1}
  by_cases any : C.Nonempty
  · exact (Nat.sInf_mem any).2.2
  · have c0 : leastNonResidue n = 0 := by
      change sInf C = 0
      rw [Set.not_nonempty_iff_eq_empty.mp any, Nat.sInf_empty]
    have h := pass.2
    rw [c0, Nat.cast_zero, zero_parameter] at h
    have hz : (n : ℤ)^2 ≡ 0 [ZMOD n] := Int.modEq_zero_iff_dvd.mpr ⟨(n : ℤ), by ring⟩
    have d : (n : ℤ) ∣ -1 := Int.modEq_zero_iff_dvd.mp (h.symm.trans hz)
    exfalso
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) ngt)
      (by simpa using Int.natAbs_dvd_natAbs.mpr d)

end ChebyshevPrimeTest

namespace OMA.R_mo_370280_R1

open ChebyshevPrimeTest

/-! The prime implication follows from the characteristic-p Chebyshev identity.
For squarefree composites the congruence is equivalent to the smaller cofactor-index
tests at every prime divisor. Repeated prime factors require additional prime-power
information, but any passing composite must already pass the inert cofactor test.
The prime implication was noted by Will Sawin in the MathOverflow discussion. -/

def H1 : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → ¬IsSquare n → ¬n.Prime → ¬FactorCongruences n

def H2 : Prop :=
  ∀ n : ℕ, Odd n → ¬Squarefree n → ¬IsSquare n → ¬n.Prime → InertCofactor n → ¬Passes n

theorem main : H1 → H2 → type_of% @OMA.S_mo_370280.main := by
  intro h1 h2 n odd ns
  refine ⟨fun np => prime_passes n np odd, fun test => ?_⟩
  change Passes n at test
  by_contra comp
  by_cases sf : Squarefree n
  · exact h1 n odd sf ns comp ((squarefree_test odd sf).mp test)
  · have ngt : 1 < n := by
      by_contra! h
      interval_cases n
      · exact ns ⟨0, rfl⟩
      · exact ns ⟨1, rfl⟩
    exact h2 n odd sf ns comp (cofactor_of_composite odd comp (passing_parameter ngt test) test) test

end OMA.R_mo_370280_R1
