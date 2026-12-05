import OMAReductions.R_OeisA255916_conjecture_2_R1
import Mathlib

/-!
# Prime-factor certificates for the eight additional heptagonal pairs

For the triangular rows use the norm of discriminant -20 at (40r+14).
For the square row use the norm of discriminant -40 at (40r+9).
Here `r` is what remains after subtracting the final ordinary polygonal number.
Both progressions select the principal reduced form. A failure is therefore equivalent
to an odd prime exponent in an explicit set of residue classes for each feasible index.

Credit: @csjune.
-/

namespace OMA.R_OeisA255916_conjecture_2_R1_H2_R1

lemma hept_double (z : ℤ) : 2 * (Nat.generalizedPolygonalNumber 7 z : ℤ) = 5 * z ^ 2 - 3 * z := by
  have pos : 0 ≤ 5 * z ^ 2 - 3 * z := by
    by_cases h : z ≤ 0
    · nlinarith [sq_nonneg z]
    · nlinarith [mul_nonneg (show 0 ≤ z by omega) (show 0 ≤ z - 1 by omega)]
  have ev : (2 : ℤ) ∣ 5 * z ^ 2 - 3 * z := by
    rcases z.even_or_odd with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨10 * t ^ 2 - 3 * t, by ring⟩
    · exact ⟨10 * t ^ 2 + 7 * t + 1, by ring⟩
  change 2 * (↑(((5 * z ^ 2 - 3 * z) / 2).toNat) : ℤ) = 5 * z ^ 2 - 3 * z
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg pos (by decide))]
  omega

/-- The parity argument for the ordinary polygonal formula also appears in PR 126570. -/
lemma polygon_double (s x : ℕ) : 2 * (Nat.polygonalNumber s x : ℤ) =
    ((s - 2 : ℕ) : ℤ) * x * ((x : ℤ) - 1) + 2 * x := by
  have natEq : 2 * Nat.polygonalNumber s x = (s - 2) * x * (x - 1) + 2 * x := by
    unfold Nat.polygonalNumber
    rw [Nat.mul_add]
    congr 1
    apply Nat.mul_div_cancel'
    cases x with
    | zero => simp
    | succ t =>
      rw [Nat.add_one_sub_one, Nat.mul_assoc, Nat.mul_comm (t + 1) t]
      exact dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one t) _
  have h := congrArg (fun z : ℕ ↦ (z : ℤ)) natEq
  cases x with
  | zero => simp
  | succ t => push_cast at h ⊢; simpa using h

lemma hept_square (z : ℤ) : 40 * (Nat.generalizedPolygonalNumber 7 z : ℤ) + 9 = (10 * z - 3) ^ 2 := by
  nlinarith [hept_double z]

lemma tri_square (x : ℕ) : 8 * (Nat.polygonalNumber 3 x : ℤ) + 1 = (2 * (x : ℤ) + 1) ^ 2 := by
  have h := polygon_double 3 x
  norm_num at h
  nlinarith

lemma square_term (x : ℕ) : (Nat.polygonalNumber 4 x : ℤ) = (x : ℤ) ^ 2 := by
  have h := polygon_double 4 x
  norm_num at h
  nlinarith

lemma hept_root {a : ℤ} (hr : a % 10 = 3 ∨ a % 10 = 7) : ∃ z : ℤ, (10 * z - 3) ^ 2 = a ^ 2 := by
  rcases hr with h | h
  · refine ⟨(3 - a) / 10, ?_⟩
    rw [show 10 * ((3 - a) / 10) - 3 = -a by omega, neg_sq]
  · refine ⟨(a + 3) / 10, ?_⟩
    rw [show 10 * ((a + 3) / 10) - 3 = a by omega]

lemma lift_residue (a : ℤ) (m : ℕ) (hm : (m : ℤ) ∣ 40) :
    (((a : ZMod 40).val % m : ℕ) : ℤ) = a % m := by
  rw [Int.natCast_mod, ZMod.val_intCast]
  exact Int.emod_emod_of_dvd a hm

lemma triangular_norm_residues (a b r : ℤ) (h : 40 * r + 14 = a ^ 2 + 5 * b ^ 2) :
    (a % 10 = 3 ∨ a % 10 = 7) ∧ b % 2 = 1 := by
  have tab : ∀ x y : ZMod 40, x ^ 2 + 5 * y ^ 2 = 14 →
      (x.val % 10 = 3 ∨ x.val % 10 = 7) ∧ y.val % 2 = 1 := by decide +kernel
  have he := congrArg (fun t : ℤ ↦ (t : ZMod 40)) h
  push_cast at he
  have z : (a : ZMod 40) ^ 2 + 5 * (b : ZMod 40) ^ 2 = 14 := by
    simpa only [show (40 : ZMod 40) = 0 by decide, zero_mul, zero_add] using he.symm
  obtain ⟨ha, hb⟩ := tab a b z
  have h₁ := lift_residue a 10 (by decide)
  have h₂ := lift_residue b 2 (by decide)
  rw [hb] at h₂
  rcases ha with ha | ha <;> rw [ha] at h₁ <;> norm_num at h₁ h₂ <;> omega

lemma square_norm_residues (a b r : ℤ) (h : 40 * r + 9 = a ^ 2 + 10 * b ^ 2) :
    (a % 10 = 3 ∨ a % 10 = 7) ∧ b % 2 = 0 := by
  have tab : ∀ x y : ZMod 40, x ^ 2 + 10 * y ^ 2 = 9 →
      (x.val % 10 = 3 ∨ x.val % 10 = 7) ∧ y.val % 2 = 0 := by decide +kernel
  have he := congrArg (fun t : ℤ ↦ (t : ZMod 40)) h
  push_cast at he
  have z : (a : ZMod 40) ^ 2 + 10 * (b : ZMod 40) ^ 2 = 9 := by
    simpa only [show (40 : ZMod 40) = 0 by decide, zero_mul, zero_add] using he.symm
  obtain ⟨ha, hb⟩ := tab a b z
  have h₁ := lift_residue a 10 (by decide)
  have h₂ := lift_residue b 2 (by decide)
  rw [hb] at h₂
  rcases ha with ha | ha <;> rw [ha] at h₁ <;> norm_num at h₁ h₂ <;> omega


/-- Every odd integer is, up to sign, the positive odd number associated to a triangular index. -/
lemma triangular_index {b : ℤ} (hb : b % 2 = 1) : ∃ x : ℕ, (2 * (x : ℤ) + 1) ^ 2 = b ^ 2 := by
  by_cases h : 0 ≤ b
  · refine ⟨((b - 1) / 2).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), show 2 * ((b - 1) / 2) + 1 = b by omega]
  · refine ⟨((-b - 1) / 2).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), show 2 * ((-b - 1) / 2) + 1 = -b by omega, neg_sq]

lemma square_index {b : ℤ} (hb : b % 2 = 0) : ∃ x : ℕ, (2 * (x : ℤ)) ^ 2 = b ^ 2 := by
  by_cases h : 0 ≤ b
  · refine ⟨(b / 2).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), show 2 * (b / 2) = b by omega]
  · refine ⟨((-b) / 2).toNat, ?_⟩
    rw [Int.toNat_of_nonneg (by omega), show 2 * ((-b) / 2) = -b by omega, neg_sq]

/-- No restrictions on the signs or residue classes of the binary norm variables are needed. -/
theorem triangular_norm (n k : ℕ) : OeisA255916.IsSumOfGmPjPk 7 n 3 k ↔
    ∃ (y : ℕ) (a b : ℤ),
      40 * ((n : ℤ) - Nat.polygonalNumber k y) + 14 = a ^ 2 + 5 * b ^ 2 := by
  constructor
  · rintro ⟨z, x, y, rfl⟩
    refine ⟨y, 10 * z - 3, 2 * (x : ℤ) + 1, ?_⟩
    push_cast
    nlinarith [hept_square z, tri_square x]
  · rintro ⟨y, a, b, h⟩
    obtain ⟨ha, hb⟩ := triangular_norm_residues _ _ _ h
    obtain ⟨z, hz⟩ := hept_root ha
    obtain ⟨x, hx⟩ := triangular_index hb
    refine ⟨z, x, y, ?_⟩
    exact_mod_cast (show (Nat.generalizedPolygonalNumber 7 z : ℤ)+
      Nat.polygonalNumber 3 x + Nat.polygonalNumber k y = n by
        nlinarith [hept_square z, tri_square x])

theorem square_norm (n k : ℕ) : OeisA255916.IsSumOfGmPjPk 7 n 4 k ↔
    ∃ (y : ℕ) (a b : ℤ),
      40 * ((n : ℤ) - Nat.polygonalNumber k y) + 9 = a ^ 2 + 10 * b ^ 2 := by
  constructor
  · rintro ⟨z, x, y, rfl⟩
    refine ⟨y, 10 * z - 3, 2 * (x : ℤ), ?_⟩
    push_cast
    nlinarith [hept_square z, square_term x]
  · rintro ⟨y, a, b, h⟩
    obtain ⟨ha, hb⟩ := square_norm_residues _ _ _ h
    obtain ⟨z, hz⟩ := hept_root ha
    obtain ⟨x, hx⟩ := square_index hb
    refine ⟨z, x, y, ?_⟩
    exact_mod_cast (show (Nat.generalizedPolygonalNumber 7 z : ℤ)+
      Nat.polygonalNumber 4 x + Nat.polygonalNumber k y = n by
        nlinarith [hept_square z, square_term x])

/-- At determinants five and ten, a reduced form representing four modulo five must be principal. -/
lemma reduced_principal {D N A u C x y : ℤ} (hD : D = 5 ∨ D = 10) (hN : N % 5 = 4)
    (hA : 0 < A) (hC : A ≤ C) (hu : -A ≤ 2 * u ∧ 2 * u ≤ A)
    (det : A * C - u ^ 2 = D) (rep : N = A * x ^ 2 + 2 * u * x * y + C * y ^ 2) :
    ∃ a b : ℤ, N = a ^ 2 + D * b ^ 2 := by
  have hD' : D ≤ 10 := by omega
  have hbound : 3 * A ^ 2 ≤ 4 * D := by
    nlinarith [mul_nonneg (show 0 ≤ A - 2 * u by omega) (show 0 ≤ A + 2 * u by omega),
      mul_nonneg (le_of_lt hA) (sub_nonneg.mpr hC)]
  have hA3 : A ≤ 3 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ A - 4 by omega) (show 0 ≤ A + 4 by omega)]
  rcases (show A = 1 ∨ A = 2 ∨ A = 3 by omega) with rfl | rfl | rfl
  · have : u = 0 := by omega
    subst u
    norm_num at det rep
    exact ⟨x, y, by rwa [←det]⟩
  · have heq : 2 * N = (2 * x + u * y) ^ 2 + D * y ^ 2 := by linear_combination 2 * rep + y ^ 2 * det
    have qN : (N : ZMod 5) = 4 := by
      rw [←ZMod.intCast_mod N 5]
      change ((N % 5 : ℤ) : ZMod 5) = 4
      rw [hN]
      decide
    have qD : (D : ZMod 5) = 0 := by rcases hD with rfl | rfl <;> decide
    have he := congrArg (fun z : ℤ ↦ (z : ZMod 5)) heq
    push_cast at he
    rw [qN, qD, zero_mul, add_zero] at he
    exact False.elim ((by decide : ∀ z : ZMod 5, z ^ 2 ≠ 2 * 4) _ he.symm)
  · have hl : -1 ≤ u := by omega
    have hr : u ≤ 1 := by omega
    interval_cases u <;> rcases hD with rfl | rfl <;> norm_num at det hbound <;> omega

/-- Elementary reduction of an integral binary form by nearest-integer translation and exchange. -/
lemma descend_form {D N : ℤ} (hD : D = 5 ∨ D = 10) (hN : N % 5 = 4)
    (A : ℕ) (hA : 0 < A) (u C x y : ℤ)
    (det : (A : ℤ) * C - u ^ 2 = D) (rep : N = A * x ^ 2 + 2 * u * x * y + C * y ^ 2) :
    ∃ a b : ℤ, N = a ^ 2 + D * b ^ 2 := by
  induction A using Nat.strong_induction_on generalizing u C x y with
  | h A ih =>
    let q : ℤ := (2 * u + A) / (2 * A)
    let v : ℤ := u - A * q
    let W : ℤ := C - 2 * u * q + A * q ^ 2
    let X : ℤ := x + q * y
    have hA' : (0 : ℤ) < A := by omega
    have divpos : (0 : ℤ) < 2 * A := by omega
    have lower := Int.emod_nonneg (2 * u + A) (ne_of_gt divpos)
    have upper := Int.emod_lt_of_pos (2 * u + A) divpos
    rw [Int.emod_def] at lower upper
    have hv : -(A : ℤ) ≤ 2 * v ∧ 2 * v ≤ A := by
      change 0 ≤ 2 * u + A - 2 * A * q at lower
      change 2 * u + A - 2 * A * q < 2 * A at upper
      dsimp only [v]
      constructor <;> nlinarith
    have det' : (A : ℤ) * W - v ^ 2 = D := by
      dsimp only [W, v]
      linear_combination det
    have rep' : N = A * X ^ 2 + 2 * v * X * y + W * y ^ 2 := by
      dsimp only [W, v, X]
      linear_combination rep
    by_cases hw : (A : ℤ) ≤ W
    · exact reduced_principal hD hN hA' hw hv det' rep'
    · have hW : 0 < W := by
        by_contra! h
        have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hA') h
        rcases hD with rfl | rfl <;> nlinarith [sq_nonneg v]
      have hcast : (W.toNat : ℤ) = W := Int.toNat_of_nonneg (le_of_lt hW)
      apply ih W.toNat (by omega) (by omega) v A y X
      · rw [hcast, mul_comm W]
        exact det'
      · rw [hcast]
        linear_combination rep'

/-- A root of -D modulo the cofactor of a square is sufficient for a norm on this progression. -/
theorem norm_of_square_factor_root {D N : ℤ} (hD : D = 5 ∨ D = 10) (hN : N % 5 = 4)
    {m : ℕ} (hm : 0 < m) {t h : ℤ} (hfactor : N = t ^ 2 * m) (hroot : (m : ℤ) ∣ h ^ 2 + D) :
    ∃ a b : ℤ, N = a ^ 2 + D * b ^ 2 := by
  obtain ⟨C, hC⟩ := hroot
  apply descend_form hD hN m hm h C t 0
  · linarith
  · simpa [mul_comm] using hfactor

/-- Roots modulo distinct prime factors combine on a squarefree modulus. This generalizes the
CRT argument for the sum of two squares in Mathlib.NumberTheory.SumTwoSquares. -/
lemma square_on_squarefree {m d : ℕ} (hs : Squarefree m)
    (loc : ∀ p ∈ m.primeFactors, IsSquare (-(d : ZMod p))) :
    IsSquare (-(d : ZMod m)) := by
  induction m using induction_on_primes with
  | zero => exact False.elim (hs.ne_zero rfl)
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime_mul p n hp ih =>
    have hco : p.Coprime n := by
      by_contra hc
      exact hp.not_isUnit (hs p <| mul_dvd_mul_left p <| hp.dvd_iff_not_coprime.mpr hc)
    have hp' := loc p (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right _ _, hs.ne_zero⟩)
    have hn' := ih hs.of_mul_right fun q hq ↦
      loc q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _, hs.ne_zero⟩)
    obtain ⟨a, ha⟩ := hp'
    obtain ⟨b, hb⟩ := hn'
    have hprod : IsSquare (-(d : ZMod p × ZMod n)) :=
      ⟨(a, b), Prod.ext ha hb⟩
    simpa only [map_neg, map_natCast] using hprod.map (ZMod.chineseRemainder hco).symm

/-- On the progression four modulo five, the inert-prime parity test is sufficient. -/
theorem norm_of_prime_parity {N d : ℕ} (hN : 0 < N) (hmod : N % 5 = 4) (hd : d = 5 ∨ d = 10)
    (test : ∀ p ∈ N.primeFactors, ¬ IsSquare (-(d : ZMod p)) → Even (N.factorization p)) :
    ∃ a b : ℤ, (N : ℤ) = a ^ 2 + d * b ^ 2 := by
  obtain ⟨m, t, hm, ht, hfac, hfree⟩ := Nat.sq_mul_squarefree_of_pos hN
  have hmN : m ∣ N := ⟨t ^ 2, by rw [←hfac, mul_comm]⟩
  have hs : IsSquare (-(d : ZMod m)) := by
    apply square_on_squarefree hfree
    intro p hpm
    by_contra hn
    have he := test p (Nat.primeFactors_mono hmN hN.ne' hpm) hn
    have hone : m.factorization p = 1 := by
      have hp := Nat.prime_of_mem_primeFactors hpm
      have hdiv := Nat.dvd_of_mem_primeFactors hpm
      exact Nat.le_antisymm (hfree.natFactorization_le_one p)
        ((hp.dvd_iff_one_le_factorization hm.ne').mp hdiv)
    rw [←hfac, Nat.factorization_mul (pow_ne_zero _ ht.ne') hm.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hone] at he
    obtain ⟨v, hv⟩ := he
    omega
  obtain ⟨h, hh⟩ := hs
  have hm0 : NeZero m := ⟨hm.ne'⟩
  refine norm_of_square_factor_root (D := (d : ℤ)) (by omega) (by omega)
    hm (t := (t : ℤ)) (h := (h.val : ℤ)) (by exact_mod_cast hfac.symm) ?_
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination - hh

/-- Conversely, a prime inert for the form cannot divide the primitive norm. -/
theorem prime_parity_of_norm {N d : ℕ} (hN : 0 < N) {a b : ℤ} (rep : (N : ℤ) = a ^ 2 + d * b ^ 2)
    (p : ℕ) (hpN : p ∈ N.primeFactors) (hns : ¬ IsSquare (-(d : ZMod p))) :
    Even (N.factorization p) := by
  have hn : N = a.natAbs ^ 2 + d * b.natAbs ^ 2 := by
    apply Int.natCast_inj.mp
    push_cast
    simpa only [Int.natCast_natAbs, sq_abs] using rep
  have hg : 0 < Nat.gcd a.natAbs b.natAbs := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := Nat.gcd_eq_zero_iff.mp (by omega : Nat.gcd a.natAbs b.natAbs = 0)
    simp [h₁, h₂] at hn
    omega
  obtain ⟨g, x, y, _, hc, hx, hy⟩ := Nat.exists_coprime' hg
  let m : ℕ := x ^ 2 + d * y ^ 2
  have hfac : N = g ^ 2 * m := by rw [hn, hx, hy]; dsimp [m]; ring
  have hm : m ≠ 0 := by intro h; simp [h] at hfac; omega
  have hg' : g ≠ 0 := by intro h; simp [h] at hfac; omega
  have hp := Nat.prime_of_mem_primeFactors hpN
  let _ : Fact p.Prime := ⟨hp⟩
  have hneg : legendreSym p (-(d : ℤ)) = -1 := (legendreSym.eq_neg_one_iff p).mpr (by simpa using hns)
  have hpm : ¬p ∣ m := by
    intro h
    have hh : (p : ℤ) ∣ (x : ℤ) ^ 2 - (-(d : ℤ)) * (y : ℤ) ^ 2 := by
      have hz : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast h
      simpa [m] using hz
    obtain ⟨h₁, h₂⟩ := legendreSym.prime_dvd_of_eq_neg_one hneg hh
    have hpg := Nat.dvd_gcd (by exact_mod_cast h₁ : p ∣ x) (by exact_mod_cast h₂ : p ∣ y)
    rw [hc.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  rw [hfac, Nat.factorization_mul (pow_ne_zero _ hg') hm, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hpm, add_zero]
  exact even_two_mul _

/-- The two inert-prime tests as finite lists of residue classes. -/
theorem inert_residues (p : ℕ) (hp : p.Prime) :
    (¬IsSquare (-(5 : ZMod p)) ↔ p % 20 ∈ ({11, 13, 17, 19} : Finset ℕ)) ∧
    (¬IsSquare (-(10 : ZMod p)) ↔ p % 40 ∈ ({3, 17, 21, 27, 29, 31, 33, 39} : Finset ℕ)) := by
  by_cases hp₂ : p = 2
  · subst p
    decide +kernel
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let c4 (r : ℕ) : ℤ := if r % 2 = 0 then 0 else if r % 4 = 1 then 1 else - 1
  let c8 (r : ℕ) : ℤ := if r % 2 = 0 then 0 else if r % 8 = 1 ∨ r % 8 = 7 then 1 else - 1
  let c5 (r : ℕ) : ℤ := if r % 5 = 0 then 0 else if r % 5 = 1 ∨ r % 5 = 4 then 1 else - 1
  have c4p : ZMod.χ₄ (p : ZMod 4) = c4 (p % 40) := by
    dsimp only [c4]
    rw [ZMod.χ₄_nat_eq_if_mod_four, Nat.mod_mod_of_dvd p (by decide : 2 ∣ 40),
      Nat.mod_mod_of_dvd p (by decide : 4 ∣ 40)]
  have c8p : legendreSym p 2 = c8 (p % 40) := by
    dsimp only [c8]
    rw [legendreSym.at_two hp₂, ZMod.χ₈_nat_eq_if_mod_eight, Nat.mod_mod_of_dvd p (by decide : 2 ∣ 40),
      Nat.mod_mod_of_dvd p (by decide : 8 ∣ 40)]
  have c5p : legendreSym p 5 = c5 (p % 40) := by
    rw [show legendreSym p 5 = legendreSym 5 p from
      legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by decide) hp₂,
      legendreSym.mod 5 p]
    dsimp only [c5]
    rw [Nat.mod_mod_of_dvd p (by decide : 5 ∣ 40)]
    change legendreSym 5 ((p % 5 : ℕ) : ℤ) = _
    have hlt := Nat.mod_lt p (by decide : 0 < 5)
    generalize p % 5 = r at hlt ⊢
    interval_cases r <;> norm_num
  have tab : ∀ i : Fin 40,
      (c4 i * c5 i = -1 ↔ i.val % 20 ∈ ({11, 13, 17, 19} : Finset ℕ)) ∧
      (c4 i * (c8 i * c5 i) = -1 ↔ i.val ∈ ({3, 17, 21, 27, 29, 31, 33, 39} : Finset ℕ)) := by
    decide +kernel
  obtain ⟨tri, sq⟩ := tab ⟨p % 40, Nat.mod_lt _ (by decide)⟩
  change (c4 (p % 40) * c5 (p % 40) = -1 ↔ p % 40 % 20 ∈ _) at tri
  rw [Nat.mod_mod_of_dvd p (by decide : 20 ∣ 40)] at tri
  have h5 : ¬IsSquare (-(5 : ZMod p)) ↔ legendreSym p (-5) = -1 := by
    simpa using (legendreSym.eq_neg_one_iff p (a := -5)).symm
  have h10 : ¬IsSquare (-(10 : ZMod p)) ↔ legendreSym p (-10) = -1 := by
    simpa using (legendreSym.eq_neg_one_iff p (a := -10)).symm
  rw [h5, h10, legendreSym.at_neg hp₂, legendreSym.at_neg hp₂, c4p,
    show (10 : ℤ) = 2 * 5 by decide, legendreSym.mul, c8p, c5p]
  exact ⟨tri, sq⟩

lemma translated_parity (n w d c : ℕ) (hd : d = 5 ∨ d = 10) (hc : c = 9 ∨ c = 14) :
    (∃ a b : ℤ, 40 * ((n : ℤ) - w) + c = a ^ 2 + d * b ^ 2) ↔
    w ≤ n ∧ ∀ p ∈ (40 * (n - w) + c).primeFactors,
      ¬IsSquare (-(d : ZMod p)) → Even ((40 * (n - w) + c).factorization p) := by
  have pos : 0 < 40 * (n - w) + c := by omega
  have mod5 : (40 * (n - w) + c) % 5 = 4 := by omega
  constructor
  · rintro ⟨a, b, rep⟩
    have hw : w ≤ n := by
      by_contra! h
      have h' : (n : ℤ) + 1 ≤ w := by omega
      have h₁ := mul_nonneg (show (0 : ℤ) ≤ d by positivity) (sq_nonneg b)
      rcases hc with rfl | rfl <;> norm_num only [Nat.cast_ofNat] at rep <;> nlinarith [sq_nonneg a]
    refine ⟨hw, ?_⟩
    apply prime_parity_of_norm pos (a := a) (b := b)
    push_cast [Nat.cast_sub hw]
    exact rep
  · rintro ⟨hw, ht⟩
    obtain ⟨a, b, h⟩ := norm_of_prime_parity pos mod5 hd ht
    refine ⟨a, b, ?_⟩
    push_cast [Nat.cast_sub hw] at h
    exact h

theorem triangular_prime_test (n k : ℕ) : OeisA255916.IsSumOfGmPjPk 7 n 3 k ↔
    ∃ y : ℕ, let w := Nat.polygonalNumber k y
             let N := 40 * (n - w) + 14
             w ≤ n ∧ ∀ p ∈ N.primeFactors, p % 20 ∈ ({11, 13, 17, 19} : Finset ℕ) →
               Even (N.factorization p) := by
  rw [triangular_norm]
  apply exists_congr
  intro y
  have h := translated_parity n (Nat.polygonalNumber k y) 5 14 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  rw [h]
  dsimp only
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [(inert_residues p (Nat.prime_of_mem_primeFactors hp)).1]

theorem square_prime_test (n k : ℕ) : OeisA255916.IsSumOfGmPjPk 7 n 4 k ↔
    ∃ y : ℕ, let w := Nat.polygonalNumber k y
             let N := 40 * (n - w) + 9
             w ≤ n ∧ ∀ p ∈ N.primeFactors, p % 40 ∈ ({3, 17, 21, 27, 29, 31, 33, 39} : Finset ℕ) →
               Even (N.factorization p) := by
  rw [square_norm]
  apply exists_congr
  intro y
  have h := translated_parity n (Nat.polygonalNumber k y) 10 9 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  rw [h]
  dsimp only
  apply and_congr_right
  intro _
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [(inert_residues p (Nat.prime_of_mem_primeFactors hp)).2]

theorem missing_triangular_iff (n k : ℕ) : ¬OeisA255916.IsSumOfGmPjPk 7 n 3 k ↔
    ∀ y : ℕ, let w := Nat.polygonalNumber k y
             let N := 40 * (n - w) + 14
             w ≤ n → ∃ p ∈ N.primeFactors, p % 20 ∈ ({11, 13, 17, 19} : Finset ℕ) ∧
               Odd (N.factorization p) := by
  classical
  simp only [triangular_prime_test, not_exists, not_and, Classical.not_forall,
    Nat.not_even_iff_odd, exists_prop]

theorem missing_square_iff (n k : ℕ) : ¬OeisA255916.IsSumOfGmPjPk 7 n 4 k ↔
    ∀ y : ℕ, let w := Nat.polygonalNumber k y
             let N := 40 * (n - w) + 9
             w ≤ n → ∃ p ∈ N.primeFactors, p % 40 ∈ ({3, 17, 21, 27, 29, 31, 33, 39} : Finset ℕ) ∧
               Odd (N.factorization p) := by
  classical
  simp only [square_prime_test, not_exists, not_and, Classical.not_forall,
    Nat.not_even_iff_odd, exists_prop]

/-- Each of the seven triangular rows has an omitted integer, witnessed by prime factors
of the finitely many translated integers. -/
def H1 : Prop :=
  ∀ k ∈ ({34, 35, 36, 37, 38, 40, 43} : Finset ℕ), ∃ n : ℕ,
    ∀ y ∈ Finset.range (n + 1), let w := Nat.polygonalNumber k y
                                let N := 40 * (n - w) + 14
                                w ≤ n → ∃ p ∈ N.primeFactors,
                                  p % 20 ∈ ({11, 13, 17, 19} : Finset ℕ) ∧ Odd (N.factorization p)

/-- The analogous finite certificate for the single square row. -/
def H2 : Prop :=
  ∃ n : ℕ, ∀ y ∈ Finset.range (n + 1), let w := Nat.polygonalNumber 38 y
                                        let N := 40 * (n - w) + 9
                                        w ≤ n → ∃ p ∈ N.primeFactors,
                                          p % 40 ∈ ({3, 17, 21, 27, 29, 31, 33, 39} : Finset ℕ) ∧
                                            Odd (N.factorization p)

lemma feasible_index_mem {n k y : ℕ} (h : Nat.polygonalNumber k y ≤ n) :
    y ∈ Finset.range (n + 1) := by
  unfold Nat.polygonalNumber at h
  exact Finset.mem_range.mpr (by omega)

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_2_R1.H2 := by
  intro tri square pair hpair
  change pair ∈ ({(3, 34), (3, 35), (3, 36), (3, 37), (3, 38), (3, 40), (3, 43), (4, 38)} :
    Finset (ℕ × ℕ)) at hpair
  have shapes : ∀ q ∈ ({(3, 34), (3, 35), (3, 36), (3, 37), (3, 38), (3, 40), (3, 43), (4, 38)} :
      Finset (ℕ × ℕ)), (q.1 = 3 ∧ q.2 ∈ ({34, 35, 36, 37, 38, 40, 43} : Finset ℕ)) ∨
        q = (4, 38) := by decide +kernel
  rcases shapes pair hpair with ⟨hj, hk⟩ | rfl
  · obtain ⟨n, cert⟩ := tri pair.2 hk
    refine ⟨n, ?_⟩
    rw [hj, missing_triangular_iff]
    exact fun y hw ↦ cert y (feasible_index_mem hw) hw
  · obtain ⟨n, cert⟩ := square
    refine ⟨n, (missing_square_iff n 38).mpr ?_⟩
    exact fun y hw ↦ cert y (feasible_index_mem hw) hw

end OMA.R_OeisA255916_conjecture_2_R1_H2_R1
