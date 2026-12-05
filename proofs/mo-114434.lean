import OMAStatements.S_mo_114434
import Mathlib

/-!
Proof of mo-114434. Let `N` be a positive fundamental discriminant and `χ(a) = (N / a)`.

* Analytic part (`sum_char_ne_zero`): for a primitive even Dirichlet character `χ` modulo `N ≠ 1`
  the sum of `χ(j) j (j - 1)` over `j` modulo `N` is not zero. The functional equation (for `χ⁻¹`
  at `s = -1`) and `L(χ⁻¹, 2) ≠ 0` give `L(χ, -1) ≠ 0`; the value `L(χ, -1)` is
  `-(N / 2) ∑ χ(j) B₂(j / N)` by the values of the Hurwitz zeta function at negative integers; the
  sums of `χ(j)` and of `χ(j) j` vanish (nontrivial, even).
* Bridge: `N = t * k` with `t ∈ {1, 4, 8}` and `k` odd squarefree, and for `a ≥ 1`
  `(N / a) = ψ(a) (a / k)` with `ψ` the trivial character, `χ₄`, `χ₈` or `χ₈'` (Jacobi reciprocity).
  The function `g a = ψ(a) (a / k)` gives a Dirichlet character modulo `N` (`chi`), which is even
  and primitive (`exists_witness`: for every proper divisor `d` of `N` some `u ≡ 1 mod d` has
  `g u = -1`).
-/

namespace MO114434

open OMA.S_mo_114434

/-- Part A: the L-function of a primitive even character does not vanish at `-1`. -/
theorem LFunction_neg_one_ne_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hp : χ.IsPrimitive) (he : χ.Even) :
    DirichletCharacter.LFunction χ (-1) ≠ 0 := by
  have hinv : (χ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hp
  have h2 : DirichletCharacter.LFunction χ⁻¹ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inr (by norm_num)) (by simp)
  have h3 : DirichletCharacter.completedLFunction χ⁻¹ 2 ≠ 0 := by
    intro h
    apply h2
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (Or.inl (by norm_num)), h,
      zero_div]
  have fe := hinv.completedLFunction_one_sub (-1)
  rw [inv_inv] at fe
  have h4 : DirichletCharacter.completedLFunction χ (-1) ≠ 0 := by
    intro h
    apply h3
    have h12 : (1 : ℂ) - (-1) = 2 := by norm_num
    rw [h12, h, mul_zero] at fe
    exact fe
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (Or.inl (by norm_num)),
    he.gammaFactor_def]
  refine div_ne_zero h4 ?_
  rw [Ne, Complex.Gammaℝ_eq_zero_iff]
  rintro ⟨n, hn⟩
  have h1 : ((1 : ℕ) : ℂ) = ((2 * n : ℕ) : ℂ) := by
    push_cast
    linear_combination -hn
  have h1' : (1 : ℕ) = 2 * n := by exact_mod_cast h1
  omega

/-- Part B: the value at `-1` through the second Bernoulli polynomial. -/
theorem LFunction_neg_one_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    DirichletCharacter.LFunction χ (-1) =
      -(N : ℂ) / 2 * ∑ j : ZMod N, χ j *
        (((j.val : ℂ) / N) ^ 2 - (j.val : ℂ) / N + 1 / 6) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have key : ∀ j : ZMod N, HurwitzZeta.hurwitzZeta (ZMod.toAddCircle j) (-1) =
      -1 / 2 * (((j.val : ℂ) / N) ^ 2 - (j.val : ℂ) / N + 1 / 6) := by
    intro j
    have hx : ((j.val : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hN]
      exact_mod_cast (ZMod.val_lt j).le
    have h := HurwitzZeta.hurwitzZeta_neg_nat (k := 1) one_ne_zero hx
    rw [ZMod.toAddCircle_apply]
    have e1 : (-1 : ℂ) = -((1 : ℕ) : ℂ) := by simp
    rw [e1, h]
    have hb : Polynomial.bernoulli (1 + 1) =
        Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 / 6 : ℚ) := by
      rw [Polynomial.bernoulli]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [bernoulli_one, bernoulli_two, ← Polynomial.C_mul_X_pow_eq_monomial]
      ring
    rw [hb]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, eq_ratCast]
    push_cast
    norm_num
  unfold DirichletCharacter.LFunction ZMod.LFunction
  simp_rw [key]
  rw [neg_neg, Complex.cpow_one, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Part C: the sum of `χ(j) j (j - 1)` does not vanish. -/
theorem sum_char_ne_zero {N : ℕ} [NeZero N] (hN : N ≠ 1) (χ : DirichletCharacter ℂ N)
    (hp : χ.IsPrimitive) (he : χ.Even) :
    ∑ j : ZMod N, χ j * ((j.val : ℂ) * ((j.val : ℂ) - 1)) ≠ 0 := by
  have hχ1 : χ ≠ 1 := by
    intro h
    rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hp
    exact hN hp.symm
  have h0 : ∑ j : ZMod N, χ j = 0 := χ.sum_eq_zero_of_ne_one hχ1
  have h1 : ∑ j : ZMod N, χ j * (j.val : ℂ) = 0 := by
    have hneg : ∑ j : ZMod N, χ j * (j.val : ℂ) = ∑ j : ZMod N, χ j * ((N : ℂ) - j.val) := by
      rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Equiv.neg_apply]
      rw [he.eval_neg]
      by_cases hj : j = 0
      · subst hj
        rw [χ.map_zero' hN]
        simp
      · rw [ZMod.neg_val, if_neg hj, Nat.cast_sub (ZMod.val_lt j).le]
    have h2 : (2 : ℂ) * ∑ j : ZMod N, χ j * (j.val : ℂ) = N * ∑ j : ZMod N, χ j := by
      rw [two_mul]
      nth_rewrite 2 [hneg]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h0, mul_zero] at h2
    simpa using h2
  have hL := LFunction_neg_one_ne_zero χ hp he
  rw [LFunction_neg_one_eq] at hL
  intro hS
  apply hL
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h3 : ∑ j : ZMod N, χ j * (((j.val : ℂ) / N) ^ 2 - (j.val : ℂ) / N + 1 / 6) =
      (1 / (N : ℂ) ^ 2) * ∑ j : ZMod N, χ j * ((j.val : ℂ) * ((j.val : ℂ) - 1)) +
      (1 / (N : ℂ) ^ 2 - 1 / N) * ∑ j : ZMod N, χ j * (j.val : ℂ) +
      (1 / 6) * ∑ j : ZMod N, χ j := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
    ring
  rw [h3, hS, h1, h0]
  simp

/-- A sum over `ZMod N` of a function of the value is a sum over `range N`. -/
theorem sum_zmod_val (N : ℕ) [NeZero N] (F : ℕ → ℂ) :
    ∑ j : ZMod N, F j.val = ∑ a ∈ Finset.range N, F a := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => exact Fin.sum_univ_eq_sum_range F (n + 1)

/-- The function `a ↦ ψ(a) (a / k)` on the integers. -/
def g (t k : ℕ) (ψ : MulChar (ZMod t) ℤ) (a : ℤ) : ℤ := ψ (a : ZMod t) * jacobiSym a k

section gfun

variable (t k : ℕ) (ψ : MulChar (ZMod t) ℤ)

lemma g_mul (a b : ℤ) : g t k ψ (a * b) = g t k ψ a * g t k ψ b := by
  unfold g
  rw [Int.cast_mul, map_mul, jacobiSym.mul_left]
  ring

lemma g_emod (a : ℤ) : g t k ψ (a % ((t * k : ℕ) : ℤ)) = g t k ψ a := by
  unfold g
  congr 1
  · congr 1
    rw [← ZMod.intCast_mod (a % _) t,
      Int.emod_emod_of_dvd _ (by push_cast; exact dvd_mul_right _ _), ZMod.intCast_mod]
  · apply jacobiSym.mod_left'
    exact Int.emod_emod_of_dvd _ (by push_cast; exact dvd_mul_left _ _)

lemma g_one : g t k ψ 1 = 1 := by
  simp [g]

lemma g_eq_zero [NeZero k] (a : ℤ) (h : ¬ IsCoprime a ((t * k : ℕ) : ℤ)) : g t k ψ a = 0 := by
  unfold g
  push_cast at h
  rw [IsCoprime.mul_right_iff, not_and_or] at h
  rcases h with h | h
  · rw [MulChar.map_nonunit, zero_mul]
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    exact fun h' => h h'.symm
  · rw [(jacobiSym.eq_zero_iff_not_coprime).mpr, mul_zero]
    rwa [Ne, ← Int.isCoprime_iff_gcd_eq_one]

/-- The Dirichlet character modulo `t * k` given by `g`. -/
noncomputable def chi [NeZero k] [NeZero (t * k)] (hN : t * k ≠ 1) :
    DirichletCharacter ℂ (t * k) :=
  { toFun := fun x => ((g t k ψ (x.val : ℤ) : ℤ) : ℂ)
    map_one' := by
      have : Fact (1 < t * k) := ⟨by have := NeZero.ne (t * k); omega⟩
      rw [ZMod.val_one]
      simp [g_one]
    map_mul' := fun x y => by
      rw [ZMod.val_mul, ← Int.cast_mul, ← g_mul, Int.natCast_mod, g_emod]
      push_cast
      rfl
    map_nonunit' := fun x hx => by
      rw [g_eq_zero, Int.cast_zero]
      intro h
      apply hx
      have h2 := (ZMod.isUnit_iff_coprime x.val (t * k)).mpr (Nat.isCoprime_iff_coprime.mp h)
      rwa [ZMod.natCast_zmod_val] at h2 }

lemma chi_natCast [NeZero k] [NeZero (t * k)] (hN : t * k ≠ 1) (a : ℕ) :
    chi t k ψ hN (a : ZMod (t * k)) = ((g t k ψ (a : ℤ) : ℤ) : ℂ) := by
  show ((g t k ψ (((a : ZMod (t * k)).val : ℕ) : ℤ) : ℤ) : ℂ) = _
  rw [ZMod.val_natCast, Int.natCast_mod, g_emod]

end gfun

section prim

variable (t k : ℕ) (ψ : MulChar (ZMod t) ℤ)

/-- For a proper divisor `d` of `t * k` there is `u ≡ 1 mod d` with `g u = -1`. -/
lemma exists_witness [NeZero k] (ht : t = 1 ∨ t = 4 ∨ t = 8) (hk1 : Odd k) (hk2 : Squarefree k)
    (hψ : t ≠ 1 → ∃ c : ℕ, c ≡ 1 [MOD t / 2] ∧ ψ (c : ZMod t) = -1)
    (d : ℕ) (hd : d ∣ t * k) (hne : d ≠ t * k) :
    ∃ u : ℕ, u ≡ 1 [MOD d] ∧ g t k ψ (u : ℤ) = -1 := by
  have hk0 : k ≠ 0 := NeZero.ne k
  have hcop : Nat.Coprime t k := by
    have h2 : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk1
    rcases ht with rfl | rfl | rfl
    · exact Nat.coprime_one_left k
    · exact Nat.Coprime.pow_left 2 h2
    · exact Nat.Coprime.pow_left 3 h2
  obtain ⟨e, he⟩ := hd
  have he1 : e ≠ 1 := by
    rintro rfl
    exact hne (by rw [he, mul_one])
  obtain ⟨q, hq, hqe⟩ := Nat.exists_prime_and_dvd he1
  obtain ⟨e', rfl⟩ := hqe
  have hqN : q ∣ t * k := ⟨d * e', by rw [he]; ring⟩
  by_cases hqk : q ∣ k
  · obtain ⟨k', rfl⟩ := hqk
    have hdk : d ∣ t * k' := by
      have h3 : q * (t * k') = q * (d * e') := by
        rw [show q * (t * k') = t * (q * k') by ring, he]
        ring
      exact ⟨e', Nat.eq_of_mul_eq_mul_left hq.pos h3⟩
    have : Fact q.Prime := ⟨hq⟩
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hk1) (even_two.mul_right k')
    have hqk' : ¬ q ∣ k' := by
      rintro ⟨c, rfl⟩
      have h3 := hk2 q ⟨c, by ring⟩
      exact hq.one_lt.ne' (Nat.isUnit_iff.mp h3)
    have hqt : ¬ q ∣ t := by
      intro h
      have h3 := Nat.dvd_gcd h (dvd_mul_right q k')
      rw [Nat.Coprime.gcd_eq_one hcop] at h3
      exact hq.one_lt.ne' (Nat.dvd_one.mp h3)
    have hco : Nat.Coprime (t * k') q := by
      apply Nat.Coprime.symm
      rw [hq.coprime_iff_not_dvd, hq.dvd_mul]
      tauto
    obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod q)
      (by rw [ZMod.ringChar_zmod_n]; exact hq2)
    have hJ : jacobiSym (x.val : ℤ) q = -1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
      simpa using hx
    let u := Nat.chineseRemainder hco 1 x.val
    have hu1 : (u : ℕ) ≡ 1 [MOD t * k'] := u.2.1
    have hu2 : (u : ℕ) ≡ x.val [MOD q] := u.2.2
    refine ⟨u, hu1.of_dvd hdk, ?_⟩
    have hk'0 : k' ≠ 0 := by
      rintro rfl
      simp at hk0
    have : NeZero k' := ⟨hk'0⟩
    have : NeZero q := ⟨hq.ne_zero⟩
    unfold g
    have e1 : (((u : ℕ) : ℤ) : ZMod t) = 1 := by
      have h3 := (ZMod.natCast_eq_natCast_iff (u : ℕ) 1 t).mpr (hu1.of_dvd (dvd_mul_right t k'))
      simpa using h3
    rw [e1, map_one, one_mul, jacobiSym.mul_right]
    have e2 : jacobiSym ((u : ℕ) : ℤ) q = jacobiSym (x.val : ℤ) q := by
      apply jacobiSym.mod_left'
      exact_mod_cast hu2
    have e3 : jacobiSym ((u : ℕ) : ℤ) k' = 1 := by
      rw [jacobiSym.mod_left' (a₂ := 1), jacobiSym.one_left]
      exact_mod_cast hu1.of_dvd (dvd_mul_left k' t)
    rw [e2, e3, hJ, mul_one]
  · have hqt : q ∣ t := (hq.dvd_mul.mp hqN).resolve_right hqk
    have ht1 : t ≠ 1 := by
      rintro rfl
      exact hq.one_lt.ne' (Nat.dvd_one.mp hqt)
    have hq2 : q = 2 := by
      rcases ht with rfl | rfl | rfl
      · exact absurd rfl ht1
      · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hqt))
      · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
          (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 from hqt))
    subst hq2
    obtain ⟨c, hc1, hc2⟩ := hψ ht1
    obtain ⟨s, rfl⟩ := hqt
    have hs : 2 * s / 2 = s := by omega
    rw [hs] at hc1
    have hdk : d ∣ s * k :=
      ⟨e', Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by rw [← mul_assoc, he]; ring)⟩
    let u := Nat.chineseRemainder hcop c 1
    have hu1 : (u : ℕ) ≡ c [MOD 2 * s] := u.2.1
    have hu2 : (u : ℕ) ≡ 1 [MOD k] := u.2.2
    have hsk : Nat.Coprime s k := Nat.Coprime.coprime_dvd_left (dvd_mul_left s 2) hcop
    have hu3 : (u : ℕ) ≡ 1 [MOD s * k] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hsk).mp
        ⟨(hu1.of_dvd (dvd_mul_left s 2)).trans hc1, hu2⟩
    refine ⟨u, hu3.of_dvd hdk, ?_⟩
    unfold g
    have e1 : (((u : ℕ) : ℤ) : ZMod (2 * s)) = (c : ZMod (2 * s)) := by
      have h3 := (ZMod.natCast_eq_natCast_iff (u : ℕ) c (2 * s)).mpr hu1
      simpa using h3
    have e3 : jacobiSym ((u : ℕ) : ℤ) k = 1 := by
      rw [jacobiSym.mod_left' (a₂ := 1), jacobiSym.one_left]
      exact_mod_cast hu2
    rw [e1, hc2, e3, mul_one]

theorem chi_isPrimitive [NeZero k] [NeZero (t * k)] (hN : t * k ≠ 1)
    (ht : t = 1 ∨ t = 4 ∨ t = 8) (hk1 : Odd k) (hk2 : Squarefree k)
    (hψ : t ≠ 1 → ∃ c : ℕ, c ≡ 1 [MOD t / 2] ∧ ψ (c : ZMod t) = -1) :
    (chi t k ψ hN).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  by_contra hne
  obtain ⟨hd, χ₀, hχ₀⟩ := DirichletCharacter.factorsThrough_conductor (chi t k ψ hN)
  obtain ⟨u, hu1, hu2⟩ := exists_witness t k ψ ht hk1 hk2 hψ _ hd hne
  have hcop : IsCoprime (u : ℤ) ((t * k : ℕ) : ℤ) := by
    by_contra h
    rw [g_eq_zero t k ψ _ h] at hu2
    norm_num at hu2
  have h1 := DFunLike.congr_fun hχ₀ ((u : ℤ) : ZMod (t * k))
  rw [DirichletCharacter.changeLevel_eq_cast_of_dvd' _ hd hcop] at h1
  have h2 : (((u : ℕ) : ℤ) : ZMod (DirichletCharacter.conductor (chi t k ψ hN))) = 1 := by
    have h3 := (ZMod.natCast_eq_natCast_iff u 1 _).mpr hu1
    simpa using h3
  rw [h2, map_one, Int.cast_natCast, chi_natCast, hu2] at h1
  norm_num at h1

theorem chi_even [NeZero k] [NeZero (t * k)] (hN : t * k ≠ 1) (hev : g t k ψ (-1) = 1) :
    (chi t k ψ hN).Even := by
  unfold DirichletCharacter.Even
  have hpos : 0 < t * k := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : (-1 : ZMod (t * k)) = ((t * k - 1 : ℕ) : ZMod (t * k)) := by
    rw [Nat.cast_sub hpos, ZMod.natCast_self]
    simp
  rw [h1, chi_natCast]
  have h2 : (-1 : ℤ) % ((t * k : ℕ) : ℤ) = ((t * k - 1 : ℕ) : ℤ) := by
    rw [show (-1 : ℤ) = (((t * k : ℕ) : ℤ) - 1) + (-1) * ((t * k : ℕ) : ℤ) by ring,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [← h2, g_emod, hev]
  simp

theorem generic (ht : t = 1 ∨ t = 4 ∨ t = 8) (hk1 : Odd k)
    (hk2 : Squarefree k) (hN : t * k ≠ 1) (hev : g t k ψ (-1) = 1)
    (hψ : t ≠ 1 → ∃ c : ℕ, c ≡ 1 [MOD t / 2] ∧ ψ (c : ZMod t) = -1)
    (hkr : ∀ a : ℕ, 1 ≤ a → kronecker ((t * k : ℕ) : ℤ) a = g t k ψ a) :
    ∑ a ∈ Finset.Ico 1 (t * k), (a : ℤ) * ((a : ℤ) - 1) * kronecker ((t * k : ℕ) : ℤ) a ≠ 0 := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk1
  have ht0 : t ≠ 0 := by
    rcases ht with rfl | rfl | rfl <;> norm_num
  have : NeZero k := ⟨hk0⟩
  have : NeZero (t * k) := ⟨mul_ne_zero ht0 hk0⟩
  have hp := chi_isPrimitive t k ψ hN ht hk1 hk2 hψ
  have he := chi_even t k ψ hN hev
  have hs := sum_char_ne_zero hN (chi t k ψ hN) hp he
  intro h0
  apply hs
  have h1 : ∑ j : ZMod (t * k), chi t k ψ hN j * ((j.val : ℂ) * ((j.val : ℂ) - 1)) =
      ∑ a ∈ Finset.range (t * k), ((g t k ψ (a : ℤ) : ℤ) : ℂ) * ((a : ℂ) * ((a : ℂ) - 1)) :=
    sum_zmod_val (t * k) (fun a : ℕ => ((g t k ψ (a : ℤ) : ℤ) : ℂ) * ((a : ℂ) * ((a : ℂ) - 1)))
  rw [h1, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero (NeZero.ne _))]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  have h2 : ∑ a ∈ Finset.Ico 1 (t * k), ((g t k ψ (a : ℤ) : ℤ) : ℂ) * ((a : ℂ) * ((a : ℂ) - 1)) =
      ((∑ a ∈ Finset.Ico 1 (t * k),
        (a : ℤ) * ((a : ℤ) - 1) * kronecker ((t * k : ℕ) : ℤ) a : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hkr a (Finset.mem_Ico.mp ha).1]
    push_cast
    ring
  rw [h2, h0, Int.cast_zero]

end prim

section bridge

lemma two_eq (D : ℤ) : kroneckerTwo D = ZMod.χ₈ (D : ZMod 8) := by
  have h8 : ((D % 8 : ℤ) : ZMod 8) = D := ZMod.intCast_mod D 8
  rw [← h8]
  unfold kroneckerTwo
  have h : D % 8 = 0 ∨ D % 8 = 1 ∨ D % 8 = 2 ∨ D % 8 = 3 ∨ D % 8 = 4 ∨ D % 8 = 5 ∨
      D % 8 = 6 ∨ D % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] <;> split_ifs <;>
    first | omega | rfl

lemma kron_decomp (D : ℤ) (a : ℕ) (ha : a ≠ 0) :
    ∃ e m : ℕ, Odd m ∧ a = 2 ^ e * m ∧
      kronecker D a = kroneckerTwo D ^ e * jacobiSym D m := by
  refine ⟨a.factorization 2, a / 2 ^ a.factorization 2, ?_,
    (Nat.ordProj_mul_ordCompl_eq_self a 2).symm, rfl⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two ha

lemma kron_odd (N : ℕ) (hN : N % 4 = 1) (a : ℕ) (ha : 1 ≤ a) :
    kronecker (N : ℤ) a = jacobiSym a N := by
  obtain ⟨e, m, hm, rfl, h⟩ := kron_decomp (N : ℤ) a (by omega)
  have hodd : Odd N := Nat.odd_iff.mpr (by omega)
  rw [h, two_eq, Int.cast_natCast, ← jacobiSym.at_two hodd,
    jacobiSym.quadratic_reciprocity_one_mod_four hN hm]
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left]

lemma kron_even (N : ℕ) (hN : N % 2 = 0) (a : ℕ) (ha : 1 ≤ a) :
    kronecker (N : ℤ) a = if a % 2 = 0 then 0 else jacobiSym N a := by
  obtain ⟨e, m, hm, rfl, h⟩ := kron_decomp (N : ℤ) a (by omega)
  have h2 : kroneckerTwo (N : ℤ) = 0 := by
    unfold kroneckerTwo
    rw [if_pos (by omega)]
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
  rw [h, h2]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [pow_zero, pow_zero, one_mul, one_mul, if_neg (by omega)]
  · have h3 : 2 ∣ 2 ^ e * m := dvd_mul_of_dvd_left (dvd_pow_self 2 he.ne') m
    rw [zero_pow he.ne', zero_mul, if_pos (by omega)]

lemma gcd_two (a : ℕ) (ha : a % 2 = 1) : Int.gcd 2 (a : ℤ) = 1 :=
  (Int.gcd_natCast_natCast 2 a).trans (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ha))

lemma jac_four (a : ℕ) (ha : a % 2 = 1) : jacobiSym 4 a = 1 := by
  rw [show (4 : ℤ) = 2 ^ 2 by norm_num, jacobiSym.pow_left]
  exact jacobiSym.sq_one (gcd_two a ha)

lemma jac_eight (a : ℕ) (ha : a % 2 = 1) : jacobiSym 8 a = ZMod.χ₈ (a : ZMod 8) := by
  rw [show (8 : ℤ) = 2 ^ 2 * 2 by norm_num, jacobiSym.mul_left, jacobiSym.pow_left,
    jacobiSym.sq_one (gcd_two a ha), one_mul, jacobiSym.at_two (Nat.odd_iff.mpr ha)]

lemma recip (k a : ℕ) (hk : k % 2 = 1) (ha : a % 2 = 1) :
    jacobiSym k a = (if k % 4 = 3 ∧ a % 4 = 3 then -1 else 1) * jacobiSym a k := by
  rw [← jacobiSym.quadratic_reciprocity_if hk ha]
  split_ifs <;> ring

lemma kron_four (k : ℕ) (hk : k % 4 = 3) (a : ℕ) (ha : 1 ≤ a) :
    kronecker ((4 * k : ℕ) : ℤ) a = g 4 k ZMod.χ₄ a := by
  rw [kron_even _ (by omega) a ha]
  unfold g
  rw [Int.cast_natCast, ZMod.χ₄_nat_eq_if_mod_four]
  by_cases h2 : a % 2 = 0
  · rw [if_pos h2, if_pos h2, zero_mul]
  · rw [if_neg h2, if_neg h2]
    have ha2 : a % 2 = 1 := by omega
    push_cast
    rw [jacobiSym.mul_left, jac_four a ha2, one_mul, recip k a (by omega) ha2]
    congr 1
    split_ifs <;> first | rfl | omega

lemma kron_eight_one (k : ℕ) (hk : k % 4 = 1) (a : ℕ) (ha : 1 ≤ a) :
    kronecker ((8 * k : ℕ) : ℤ) a = g 8 k ZMod.χ₈ a := by
  rw [kron_even _ (by omega) a ha]
  unfold g
  rw [Int.cast_natCast]
  by_cases h2 : a % 2 = 0
  · rw [if_pos h2, ZMod.χ₈_nat_eq_if_mod_eight, if_pos h2, zero_mul]
  · rw [if_neg h2]
    have ha2 : a % 2 = 1 := by omega
    push_cast
    rw [jacobiSym.mul_left, jac_eight a ha2, recip k a (by omega) ha2, if_neg (by omega),
      one_mul]

lemma kron_eight_three (k : ℕ) (hk : k % 4 = 3) (a : ℕ) (ha : 1 ≤ a) :
    kronecker ((8 * k : ℕ) : ℤ) a = g 8 k ZMod.χ₈' a := by
  rw [kron_even _ (by omega) a ha]
  unfold g
  rw [Int.cast_natCast, ZMod.χ₈'_nat_eq_if_mod_eight]
  by_cases h2 : a % 2 = 0
  · rw [if_pos h2, if_pos h2, zero_mul]
  · rw [if_neg h2, if_neg h2]
    have ha2 : a % 2 = 1 := by omega
    push_cast
    rw [jacobiSym.mul_left, jac_eight a ha2, recip k a (by omega) ha2,
      ZMod.χ₈_nat_eq_if_mod_eight, if_neg h2, ← mul_assoc]
    congr 1
    split_ifs <;> first | rfl | omega

end bridge

end MO114434

theorem OMA.solution : type_of% @OMA.S_mo_114434.main := by
  intro N hf
  obtain ⟨hne, h | h⟩ := hf
  · obtain ⟨h4, hsq⟩ := h
    rw [Int.squarefree_natCast] at hsq
    have h4' : N % 4 = 1 := by omega
    have hN1 : N ≠ 1 := by
      rintro rfl
      exact hne rfl
    have key := MO114434.generic 1 N 1 (Or.inl rfl) (Nat.odd_iff.mpr (by omega)) hsq
      (by rwa [one_mul]) ?_ (fun h => absurd rfl h) ?_
    · rw [one_mul] at key
      exact key
    · unfold MO114434.g
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul,
        jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_one_mod_four h4']
    · intro a ha
      rw [one_mul, MO114434.kron_odd N h4' a ha]
      unfold MO114434.g
      rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
  · obtain ⟨h4, hsq, hm⟩ := h
    obtain ⟨m, rfl⟩ : ∃ m, N = 4 * m := ⟨N / 4, by omega⟩
    have e : ((4 * m : ℕ) : ℤ) / 4 = (m : ℤ) := by
      push_cast
      omega
    rw [e] at hsq hm
    rw [Int.squarefree_natCast] at hsq
    rcases hm with hm | hm
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hk1 : k % 2 = 1 := by omega
      have hksq : Squarefree k := hsq.of_mul_right
      have e8 : 4 * (2 * k) = 8 * k := by ring
      rw [e8]
      rcases (by omega : k % 4 = 1 ∨ k % 4 = 3) with hk | hk
      · refine MO114434.generic 8 k ZMod.χ₈ (Or.inr (Or.inr rfl)) (Nat.odd_iff.mpr hk1) hksq
          (by omega) ?_ (fun _ => ⟨5, by decide, by decide⟩) (MO114434.kron_eight_one k hk)
        unfold MO114434.g
        rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr hk1), ZMod.χ₄_nat_one_mod_four hk, mul_one]
        decide
      · refine MO114434.generic 8 k ZMod.χ₈' (Or.inr (Or.inr rfl)) (Nat.odd_iff.mpr hk1) hksq
          (by omega) ?_ (fun _ => ⟨5, by decide, by decide⟩) (MO114434.kron_eight_three k hk)
        unfold MO114434.g
        rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr hk1), ZMod.χ₄_nat_three_mod_four hk]
        decide
    · refine MO114434.generic 4 m ZMod.χ₄ (Or.inr (Or.inl rfl)) (Nat.odd_iff.mpr (by omega)) hsq
        (by omega) ?_ (fun _ => ⟨3, by decide, by decide⟩) (MO114434.kron_four m (by omega))
      unfold MO114434.g
      rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₄_nat_three_mod_four (by omega)]
      decide
