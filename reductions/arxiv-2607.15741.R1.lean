import OMAStatements.S_arxiv_2607_15741
import Mathlib

/-!
# Reduction of arxiv-2607.15741 (Campagna, Dill, Wilms: Problem 1 in Section 5.3)

Let `A_N = ℤ[X] / (X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1)` and `a_N = |A_N|`. The problem asks
for `log a_N ≤ ε * N ^ 2 + c(ε)` for every `ε > 0` and every `N > 0`, together with the finiteness
of `A_N`.

Proved here, with no hypothesis:

* `no_common_root`: no complex number `z` has `z ^ N = (z + 1) ^ N = (z - 1) ^ N = 1` for `N > 0`,
  because `|z| = |z + 1| = |z - 1| = 1` is impossible.
* `span_eq_top_of_no_common_root`: a set of rational polynomials that contains a nonzero polynomial
  and has no common complex root spans the unit ideal of `ℚ[X]`.
* `exists_int_mem`: for `N > 0` the ideal `powerRelations N` contains a nonzero integer.
* `finite_ringAt`: `A_N` is finite for every `N > 0`. This is the first half of the problem, for
  all `N`.
* `card_dvd_card`: `a_N ∣ a_M` when `N ∣ M` (the divisibility sequence remark of the paper).
* `powerRelations_one`, `powerRelations_two`, `card_ringAt_one`, `card_ringAt_two`:
  `a_1 = a_2 = 1`.
* `powerRelations_ne_top`, `nontrivial_ringAt`, `one_lt_card_ringAt`: `A_N` is not the zero ring
  for `N ≥ 3` (the question of Koymans in the remarks on Problem 1), by evaluation at the
  Fibonacci matrix. So `a_N = 1` exactly for `N = 1` and `N = 2`.
* `prime_pow_dvd_card`, `log_card_ge`: for a prime `p ≥ 5` with `p - 1 ∣ N`, the ring `A_N` maps
  onto `(ZMod p) ^ (p - 3)`, so `p ^ (p - 3) ∣ a_N`, and `(p - 3) * log p ≤ log a_(p - 1)`. This is
  the lower bound in the remarks on Problem 1: `log a_N` is not `O(N)`.
* `exists_coprime_split`: every `n ≠ 0` is `d₁ * d₂` with `d₁` coprime to `N` and every prime
  factor of `d₂` a divisor of `N`.
* `bound_of_large`: the size bound at `N` follows from the two bounds below at `6 * N`.
* `tame_wild_of_bound`: the size bound of the problem gives `H1` and `H2` back, so the two
  hypotheses together are equivalent to it.

What is left, both only for large `N` divisible by `6`, with no additive constant:

* `H1` (tame part): every divisor of `a_N` that is coprime to `N` has logarithm at most
  `ε * N ^ 2`.
* `H2` (wild part): every divisor of `a_N` whose prime factors all divide `N` has logarithm at
  most `ε * N ^ 2`.

`N` divisible by `6` is the case where `X ^ N - 1` and `(X + 1) ^ N - 1` have a common complex
root, so that the third generator is needed.
-/

namespace OMA.R_arxiv_2607_15741_R1

open OMA.S_arxiv_2607_15741 Polynomial

/-- Tame part: for large `N` divisible by `6`, every divisor of `|A_N|` coprime to `N` has
logarithm at most `ε * N ^ 2`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 6 ∣ N →
    ∀ d : ℕ, d ∣ Nat.card (RingAt N) → Nat.Coprime d N →
      Real.log (d : ℝ) ≤ ε * (N : ℝ) ^ 2

/-- Wild part: for large `N` divisible by `6`, every divisor of `|A_N|` whose prime factors all
divide `N` has logarithm at most `ε * N ^ 2`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 6 ∣ N →
    ∀ d : ℕ, d ∣ Nat.card (RingAt N) → (∀ p : ℕ, p.Prime → p ∣ d → p ∣ N) →
      Real.log (d : ℝ) ≤ ε * (N : ℝ) ^ 2

/-! ### No common complex root -/

/-- No complex number `z` has `z`, `z + 1` and `z - 1` all `N`-th roots of unity. -/
theorem no_common_root {N : ℕ} (hN : 0 < N) (z : ℂ) (h1 : z ^ N = 1) (h2 : (z + 1) ^ N = 1)
    (h3 : (z - 1) ^ N = 1) : False := by
  have hN' : N ≠ 0 := hN.ne'
  have n1 := Complex.norm_eq_one_of_pow_eq_one h1 hN'
  have n2 := Complex.norm_eq_one_of_pow_eq_one h2 hN'
  have n3 := Complex.norm_eq_one_of_pow_eq_one h3 hN'
  have s1 : Complex.normSq z = 1 := by rw [← Complex.sq_norm, n1]; norm_num
  have s2 : Complex.normSq (z + 1) = 1 := by rw [← Complex.sq_norm, n2]; norm_num
  have s3 : Complex.normSq (z - 1) = 1 := by rw [← Complex.sq_norm, n3]; norm_num
  rw [Complex.normSq_apply] at s1 s2 s3
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im] at s2 s3
  have h : (2 : ℝ) = 0 := by linear_combination s2 + s3 - 2 * s1
  norm_num at h

/-- A set of rational polynomials that contains a nonzero polynomial and has no common complex
root spans the unit ideal. -/
theorem span_eq_top_of_no_common_root (s : Set ℚ[X]) (f₀ : ℚ[X]) (hf₀ : f₀ ∈ s) (hne : f₀ ≠ 0)
    (h : ∀ z : ℂ, (∀ f ∈ s, aeval z f = 0) → False) : Ideal.span s = ⊤ := by
  by_contra htop
  obtain ⟨g, hg⟩ : ∃ g : ℚ[X], Ideal.span s = Ideal.span {g} :=
    (IsPrincipalIdealRing.principal (Ideal.span s)).principal
  have hdvd : ∀ f ∈ s, g ∣ f := fun f hf => by
    have hmem : f ∈ Ideal.span ({g} : Set ℚ[X]) := by
      rw [← hg]
      exact Ideal.subset_span hf
    exact Ideal.mem_span_singleton.mp hmem
  have hunit : ¬ IsUnit g := fun hu => htop (hg.trans (Ideal.span_singleton_eq_top.mpr hu))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hne (zero_dvd_iff.mp (hdvd f₀ hf₀))
  have hdeg : (g.map (algebraMap ℚ ℂ)).degree ≠ 0 := by
    rw [degree_map]
    exact fun h0 => hunit (isUnit_iff_degree_eq_zero.mpr h0)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hz' : aeval z g = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hz
  refine h z fun f hf => ?_
  obtain ⟨q, rfl⟩ := hdvd f hf
  rw [map_mul, hz', zero_mul]

/-- The three power relations span the unit ideal of `ℚ[X]`. -/
theorem span_rat_eq_top {N : ℕ} (hN : 0 < N) :
    Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set ℚ[X]) = ⊤ := by
  have hne : (X ^ N - 1 : ℚ[X]) ≠ 0 := by
    have h := X_pow_sub_C_ne_zero hN (1 : ℚ)
    rwa [map_one] at h
  refine span_eq_top_of_no_common_root _ (X ^ N - 1) (Set.mem_insert _ _) hne fun z hz => ?_
  have e1 := hz (X ^ N - 1) (Set.mem_insert _ _)
  have e2 := hz ((X + 1) ^ N - 1) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have e3 := hz ((X - 1) ^ N - 1)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  simp only [map_sub, map_pow, map_add, aeval_X, map_one] at e1 e2 e3
  exact no_common_root hN z (sub_eq_zero.mp e1) (sub_eq_zero.mp e2) (sub_eq_zero.mp e3)

/-! ### A nonzero integer in the ideal -/

/-- Every rational polynomial has a nonzero integer multiple with integer coefficients. -/
theorem exists_int_multiple (r : ℚ[X]) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ r' : ℤ[X], r'.map (Int.castRingHom ℚ) = (m : ℚ[X]) * r := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) r
  refine ⟨b, nonZeroDivisors.ne_zero hb,
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) r, ?_⟩
  rw [← zsmul_eq_mul]
  exact h

theorem mem_one (N : ℕ) : (X ^ N - 1 : ℤ[X]) ∈ powerRelations N :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem mem_two (N : ℕ) : ((X + 1) ^ N - 1 : ℤ[X]) ∈ powerRelations N :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

theorem mem_three (N : ℕ) : ((X - 1) ^ N - 1 : ℤ[X]) ∈ powerRelations N :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- For `N > 0` the ideal `powerRelations N` contains a nonzero integer. -/
theorem exists_int_mem {N : ℕ} (hN : 0 < N) :
    ∃ M : ℤ, M ≠ 0 ∧ (M : ℤ[X]) ∈ powerRelations N := by
  have h1 : (1 : ℚ[X]) ∈
      Ideal.span ({X ^ N - 1, (X + 1) ^ N - 1, (X - 1) ^ N - 1} : Set ℚ[X]) := by
    rw [span_rat_eq_top hN]
    exact Submodule.mem_top
  obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp h1
  simp only [smul_eq_mul] at habc
  obtain ⟨ma, hma, a', ha'⟩ := exists_int_multiple a
  obtain ⟨mb, hmb, b', hb'⟩ := exists_int_multiple b
  obtain ⟨mc, hmc, c', hc'⟩ := exists_int_multiple c
  refine ⟨ma * mb * mc, mul_ne_zero (mul_ne_zero hma hmb) hmc, ?_⟩
  have hx : ((ma * mb * mc : ℤ) : ℤ[X]) =
      ((mb * mc : ℤ) : ℤ[X]) * a' * (X ^ N - 1) + ((ma * mc : ℤ) : ℤ[X]) * b' * ((X + 1) ^ N - 1)
        + ((ma * mb : ℤ) : ℤ[X]) * c' * ((X - 1) ^ N - 1) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_intCast, ha', hb', hc']
    push_cast
    linear_combination (-((ma : ℚ[X]) * mb * mc)) * habc
  rw [hx]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem_one N))
    (Ideal.mul_mem_left _ _ (mem_two N))) (Ideal.mul_mem_left _ _ (mem_three N))

/-! ### Finiteness -/

/-- `A_N` is a finitely generated abelian group, because `X ^ N - 1` is monic. -/
theorem moduleFinite_ringAt {N : ℕ} (hN : 0 < N) : Module.Finite ℤ (RingAt N) := by
  have hmonic : (X ^ N - 1 : ℤ[X]).Monic := by
    have h := monic_X_pow_sub_C (1 : ℤ) hN.ne'
    rwa [map_one] at h
  have hle : Ideal.span ({X ^ N - 1} : Set ℤ[X]) ≤ powerRelations N :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hfin := hmonic.finite_quotient
  exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ ℤ hle).toLinearMap (fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ y, rfl⟩)

/-- `A_N` is finite for every `N > 0`. -/
theorem finite_ringAt {N : ℕ} (hN : 0 < N) : Finite (RingAt N) := by
  have hfin := moduleFinite_ringAt hN
  obtain ⟨M, hM0, hM⟩ := exists_int_mem hN
  refine Module.finite_of_fg_torsion (RingAt N) fun x => ?_
  have hx : (M : ℤ) • x = 0 := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h2 : (Ideal.Quotient.mk (powerRelations N)) ((M : ℤ[X]) * y) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hM)
    rw [map_mul, map_intCast] at h2
    rw [zsmul_eq_mul]
    exact h2
  exact ⟨⟨M, mem_nonZeroDivisors_of_ne_zero hM0⟩, hx⟩

/-! ### Divisibility sequence and the first two values -/

/-- If `a ^ N - 1` is in an ideal, then so is `a ^ (N * k) - 1`. -/
theorem pow_mul_sub_one_mem {R : Type*} [CommRing R] (I : Ideal R) (a : R) (N k : ℕ)
    (h : a ^ N - 1 ∈ I) : a ^ (N * k) - 1 ∈ I := by
  have hd : a ^ N - 1 ∣ (a ^ N) ^ k - 1 ^ k := sub_dvd_pow_sub_pow _ _ _
  rw [one_pow, ← pow_mul] at hd
  obtain ⟨c, hc⟩ := hd
  rw [hc]
  exact Ideal.mul_mem_right _ _ h

/-- The ideals `powerRelations N` decrease along divisibility. -/
theorem powerRelations_le {N M : ℕ} (h : N ∣ M) : powerRelations M ≤ powerRelations N := by
  obtain ⟨k, rfl⟩ := h
  refine Ideal.span_le.mpr fun f hf => ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl
  · exact pow_mul_sub_one_mem _ _ _ _ (mem_one N)
  · exact pow_mul_sub_one_mem _ _ _ _ (mem_two N)
  · exact pow_mul_sub_one_mem _ _ _ _ (mem_three N)

/-- `|A_N|` divides `|A_M|` when `N` divides `M`. -/
theorem card_dvd_card {N M : ℕ} (h : N ∣ M) : Nat.card (RingAt N) ∣ Nat.card (RingAt M) :=
  AddSubgroup.card_dvd_of_surjective (Ideal.Quotient.factor (powerRelations_le h)).toAddMonoidHom
    (Ideal.Quotient.factor_surjective (powerRelations_le h))

theorem powerRelations_one : powerRelations 1 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h : (1 : ℤ[X]) = ((X + 1) ^ 1 - 1) - (X ^ 1 - 1) := by ring
  rw [h]
  exact Ideal.sub_mem _ (mem_two 1) (mem_one 1)

theorem powerRelations_two : powerRelations 2 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h : (1 : ℤ[X]) = ((X + 1) ^ 2 - 1)
      - X * (((X + 1) ^ 2 - 1) - 2 * (X ^ 2 - 1) + ((X - 1) ^ 2 - 1)) - (X ^ 2 - 1) := by ring
  rw [h]
  exact Ideal.sub_mem _ (Ideal.sub_mem _ (mem_two 2) (Ideal.mul_mem_left _ _
    (Ideal.add_mem _ (Ideal.sub_mem _ (mem_two 2) (Ideal.mul_mem_left _ _ (mem_one 2)))
      (mem_three 2)))) (mem_one 2)

/-- `A_1` is the zero ring. -/
theorem card_ringAt_one : Nat.card (RingAt 1) = 1 := by
  have h : Subsingleton (RingAt 1) := Ideal.Quotient.subsingleton_iff.mpr powerRelations_one
  exact Nat.card_unique

/-- `A_2` is the zero ring. -/
theorem card_ringAt_two : Nat.card (RingAt 2) = 1 := by
  have h : Subsingleton (RingAt 2) := Ideal.Quotient.subsingleton_iff.mpr powerRelations_two
  exact Nat.card_unique

/-! ### `A_N` is not the zero ring for `N ≥ 3` -/

/-- `powerRelations N` is a proper ideal for `N ≥ 3`. This is the answer to the question of
Koymans in the remarks on Problem 1. The paper evaluates at the golden ratio. Here we evaluate at
the Fibonacci matrix `F = !![1, 1; 1, 0]`, which has `F + 1 = F ^ 2` and `(F - 1) * F = 1`. A
relation `1 ∈ powerRelations N` gives `U * (F ^ N - 1) = 1` for an integer matrix `U`, but
`det (F ^ N - 1) = (-1) ^ N - trace (F ^ N) + 1 ≤ -2`. -/
theorem powerRelations_ne_top {N : ℕ} (hN : 3 ≤ N) : powerRelations N ≠ ⊤ := by
  intro htop
  obtain ⟨F, hF⟩ : ∃ F : Matrix (Fin 2) (Fin 2) ℤ, F = !![1, 1; 1, 0] := ⟨_, rfl⟩
  have hF2 : F ^ 2 = F + 1 := by
    rw [hF, pow_two, Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hdetF : F.det = -1 := by
    rw [hF, Matrix.det_fin_two_of]
    norm_num
  have htrF : F.trace = 1 := by
    rw [hF, Matrix.trace_fin_two_of]
    norm_num
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by
    rw [Matrix.trace_one]
    simp
  have hrec : ∀ n : ℕ, F ^ (n + 2) = F ^ (n + 1) + F ^ n := fun n => by
    rw [pow_add, hF2, mul_add, mul_one, pow_succ]
  have htr : ∀ n : ℕ, 4 ≤ (F ^ (n + 3)).trace ∧ 4 ≤ (F ^ (n + 4)).trace := by
    intro n
    induction n with
    | zero =>
      have t2 : (F ^ 2).trace = 3 := by
        rw [hF2, Matrix.trace_add, htrF, htr1]
        norm_num
      have t3 : (F ^ 3).trace = 4 := by
        have h3 : F ^ 3 = F ^ 2 + F ^ 1 := hrec 1
        rw [h3, Matrix.trace_add, t2, pow_one, htrF]
        norm_num
      have t4 : (F ^ 4).trace = 7 := by
        have h4 : F ^ 4 = F ^ 3 + F ^ 2 := hrec 2
        rw [h4, Matrix.trace_add, t3, t2]
        norm_num
      have g3 : (4 : ℤ) ≤ (F ^ 3).trace := by rw [t3]
      have g4 : (4 : ℤ) ≤ (F ^ 4).trace := by rw [t4]; norm_num
      exact ⟨g3, g4⟩
    | succ n ih =>
      have h5 : F ^ (n + 5) = F ^ (n + 4) + F ^ (n + 3) := hrec (n + 3)
      have g5 : (4 : ℤ) ≤ (F ^ (n + 5)).trace := by
        rw [h5, Matrix.trace_add]
        linarith [ih.1, ih.2]
      exact ⟨ih.2, g5⟩
  have hdet2 : ∀ M : Matrix (Fin 2) (Fin 2) ℤ, (M - 1).det = M.det - M.trace + 1 := by
    intro M
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    ring
  have hinv : (F - 1) * F = 1 := by
    rw [sub_mul, one_mul, ← pow_two, hF2, add_sub_cancel_left]
  have hcomm : Commute (F - 1) F := (Commute.refl F).sub_left (Commute.one_left F)
  have hG : (F - 1) ^ N * F ^ N = 1 := by
    rw [← hcomm.mul_pow, hinv, one_pow]
  have h2 : (F + 1) ^ N - 1 = (F ^ N + 1) * (F ^ N - 1) := by
    rw [← hF2, ← pow_mul, mul_comm 2 N, pow_mul]
    simp only [pow_two, add_mul, mul_sub, mul_one, one_mul]
    abel
  have h3 : (F - 1) ^ N - 1 = -((F - 1) ^ N) * (F ^ N - 1) := by
    rw [mul_sub, neg_mul, neg_mul, hG, mul_one]
    abel
  have h1 : (1 : ℤ[X]) ∈ powerRelations N := by
    rw [htop]
    exact Submodule.mem_top
  unfold powerRelations at h1
  obtain ⟨a, b, c, habc⟩ := Submodule.mem_span_triple.mp h1
  simp only [smul_eq_mul] at habc
  have hm := congrArg (aeval F) habc
  simp only [map_add, map_mul, map_sub, map_pow, aeval_X, map_one] at hm
  rw [h2, h3] at hm
  have hU : (aeval F a + aeval F b * (F ^ N + 1) + aeval F c * -((F - 1) ^ N)) * (F ^ N - 1)
      = 1 := by
    have hexp : (aeval F a + aeval F b * (F ^ N + 1) + aeval F c * -((F - 1) ^ N)) * (F ^ N - 1)
        = aeval F a * (F ^ N - 1) + aeval F b * ((F ^ N + 1) * (F ^ N - 1))
          + aeval F c * (-((F - 1) ^ N) * (F ^ N - 1)) := by
      simp only [add_mul, mul_assoc]
    rw [hexp]
    exact hm
  have hd := congrArg Matrix.det hU
  rw [Matrix.det_mul, Matrix.det_one, hdet2, Matrix.det_pow, hdetF] at hd
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  have ht := (htr n).1
  have hunit : IsUnit ((-1 : ℤ) ^ (n + 3) - (F ^ (n + 3)).trace + 1) :=
    isUnit_of_dvd_one (Dvd.intro_left _ hd)
  rcases Int.isUnit_iff.mp hunit with h | h <;>
    rcases neg_one_pow_eq_or ℤ (n + 3) with hs | hs <;> rw [hs] at h <;> linarith

/-- `A_N` is not the zero ring for `N ≥ 3`. -/
theorem nontrivial_ringAt {N : ℕ} (hN : 3 ≤ N) : Nontrivial (RingAt N) :=
  Ideal.Quotient.nontrivial_iff.mpr (powerRelations_ne_top hN)

/-- `|A_N| ≥ 2` for `N ≥ 3`. With `card_ringAt_one` and `card_ringAt_two`: `|A_N| = 1` exactly for
`N = 1` and `N = 2`. -/
theorem one_lt_card_ringAt {N : ℕ} (hN : 3 ≤ N) : 1 < Nat.card (RingAt N) := by
  have hfin := finite_ringAt (N := N) (by omega)
  have hnt := nontrivial_ringAt hN
  have hpos : 0 < Nat.card (RingAt N) := Nat.card_pos
  have hne : Nat.card (RingAt N) ≠ 1 := fun h =>
    absurd (Nat.card_eq_one_iff_unique.mp h).1 (not_subsingleton _)
  omega

/-! ### A lower bound: the primes `p` with `p - 1 ∣ N` -/

/-- For a prime `p ≥ 5` with `p - 1 ∣ N`, the ring `A_N` maps onto `(ZMod p) ^ (p - 3)` by
evaluation at `2, 3, …, p - 2`, because every nonzero element of `ZMod p` is an `N`-th root of
unity. So `p ^ (p - 3)` divides `|A_N|`. -/
theorem prime_pow_dvd_card {p N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hN : p - 1 ∣ N) :
    p ^ (p - 3) ∣ Nat.card (RingAt N) := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hpow : ∀ a : ZMod p, a ≠ 0 → a ^ N = 1 := by
    intro a ha
    obtain ⟨k, rfl⟩ := hN
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow]
  have hne : ∀ n : ℕ, 0 < n → n < p → (n : ZMod p) ≠ 0 := by
    intro n h0 hlt h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd h0 h) (by omega)
  obtain ⟨v, hv⟩ : ∃ v : Fin (p - 3) → ZMod p, ∀ i, v i = (((i : ℕ) + 2 : ℕ) : ZMod p) :=
    ⟨fun i => (((i : ℕ) + 2 : ℕ) : ZMod p), fun i => rfl⟩
  have hv0 : ∀ i, v i ≠ 0 := fun i => by
    have hi := i.2
    rw [hv]
    exact hne _ (by omega) (by omega)
  have hv1 : ∀ i, v i + 1 ≠ 0 := fun i => by
    have hi := i.2
    have h := hne ((i : ℕ) + 3) (by omega) (by omega)
    rw [hv]
    intro h0
    apply h
    push_cast at h0 ⊢
    linear_combination h0
  have hv2 : ∀ i, v i - 1 ≠ 0 := fun i => by
    have hi := i.2
    have h := hne ((i : ℕ) + 1) (by omega) (by omega)
    rw [hv]
    intro h0
    apply h
    push_cast at h0 ⊢
    linear_combination h0
  have hinj : Function.Injective v := by
    intro i j hij
    have hi := i.2
    have hj := j.2
    rw [hv, hv, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hij
    exact Fin.ext (by omega)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℤ[X] →+* (Fin (p - 3) → ZMod p),
      ∀ f i, ψ f i = eval₂ (Int.castRingHom (ZMod p)) (v i) f :=
    ⟨RingHom.pi fun i => eval₂RingHom (Int.castRingHom (ZMod p)) (v i), fun f i => rfl⟩
  have hker : ∀ f ∈ powerRelations N, ψ f = 0 := by
    have hle : powerRelations N ≤ RingHom.ker ψ := by
      refine Ideal.span_le.mpr fun f hf => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rw [SetLike.mem_coe, RingHom.mem_ker]
      funext i
      rw [hψ, Pi.zero_apply]
      rcases hf with rfl | rfl | rfl
      · rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, hpow _ (hv0 i), sub_self]
      · rw [eval₂_sub, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, hpow _ (hv1 i), sub_self]
      · rw [eval₂_sub, eval₂_pow, eval₂_sub, eval₂_X, eval₂_one, hpow _ (hv2 i), sub_self]
    exact fun f hf => hle hf
  have hsurj : Function.Surjective (Ideal.Quotient.lift (powerRelations N) ψ hker) := by
    intro g
    obtain ⟨Q, hQ⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p))
      (fun y => by
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
        exact ⟨n, rfl⟩)
      (Lagrange.interpolate Finset.univ v g)
    refine ⟨Ideal.Quotient.mk _ Q, ?_⟩
    rw [Ideal.Quotient.lift_mk]
    funext i
    rw [hψ, eval₂_eq_eval_map, hQ]
    exact Lagrange.eval_interpolate_at_node (r := g) hinj.injOn (Finset.mem_univ i)
  have h := AddSubgroup.card_dvd_of_surjective
    (Ideal.Quotient.lift (powerRelations N) ψ hker).toAddMonoidHom hsurj
  rwa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h

/-- A prime `p ≥ 5` with `p - 1 ∣ N` divides `|A_N|`. So `|A_N|` is unbounded. -/
theorem prime_dvd_card {p N : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hN : p - 1 ∣ N) :
    p ∣ Nat.card (RingAt N) :=
  (dvd_pow_self p (by omega)).trans (prime_pow_dvd_card hp hp5 hN)

/-- For a prime `p ≥ 5`, `(p - 3) * log p ≤ log |A_(p - 1)|`. So `log |A_N|` is not `O(N)`. -/
theorem log_card_ge {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((p - 3 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (Nat.card (RingAt (p - 1)) : ℝ) := by
  have hfin := finite_ringAt (N := p - 1) (by omega)
  have hpos : 0 < Nat.card (RingAt (p - 1)) := Nat.card_pos
  have hle : p ^ (p - 3) ≤ Nat.card (RingAt (p - 1)) :=
    Nat.le_of_dvd hpos (prime_pow_dvd_card hp hp5 dvd_rfl)
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  rw [← Real.log_pow]
  apply Real.log_le_log (pow_pos hp0 _)
  exact_mod_cast hle

/-! ### Splitting a number into its part coprime to `N` and its part supported on `N` -/

/-- Every `n ≠ 0` is `d₁ * d₂` with `d₁` coprime to `N` and every prime factor of `d₂` a divisor
of `N`. -/
theorem exists_coprime_split (N : ℕ) : ∀ n : ℕ, n ≠ 0 →
    ∃ d₁ d₂ : ℕ, n = d₁ * d₂ ∧ Nat.Coprime d₁ N ∧ ∀ p : ℕ, p.Prime → p ∣ d₂ → p ∣ N := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hc : Nat.Coprime n N
    · exact ⟨n, 1, (mul_one n).symm, hc, fun p hp h1 => absurd (Nat.dvd_one.mp h1) hp.ne_one⟩
    · obtain ⟨p, hp, hpn, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      obtain ⟨m, rfl⟩ := hpn
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact hn (mul_zero p)
      have hlt : m < p * m := by
        have h2 := hp.two_le
        have hmpos := Nat.pos_of_ne_zero hm0
        nlinarith
      obtain ⟨d₁, d₂, hm, hd₁, hd₂⟩ := ih m hlt hm0
      refine ⟨d₁, p * d₂, ?_, hd₁, fun q hq hqd => ?_⟩
      · rw [hm]
        ring
      · rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
        · rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]
        · exact hd₂ q hq h

/-! ### The reduction -/

/-- The size bound at `N` follows from the tame and the wild bound at `6 * N`. -/
theorem bound_of_large {ε : ℝ} {N : ℕ} (hN : 0 < N)
    (ht : ∀ d : ℕ, d ∣ Nat.card (RingAt (6 * N)) → Nat.Coprime d (6 * N) →
      Real.log (d : ℝ) ≤ ε / 72 * ((6 * N : ℕ) : ℝ) ^ 2)
    (hw : ∀ d : ℕ, d ∣ Nat.card (RingAt (6 * N)) → (∀ p : ℕ, p.Prime → p ∣ d → p ∣ 6 * N) →
      Real.log (d : ℝ) ≤ ε / 72 * ((6 * N : ℕ) : ℝ) ^ 2) :
    Real.log (Nat.card (RingAt N) : ℝ) ≤ ε * (N : ℝ) ^ 2 := by
  have h6 : 0 < 6 * N := by omega
  have hfin := finite_ringAt h6
  have hfinN := finite_ringAt hN
  have hpos : 0 < Nat.card (RingAt (6 * N)) := Nat.card_pos
  have hposN : 0 < Nat.card (RingAt N) := Nat.card_pos
  have hdvd : Nat.card (RingAt N) ∣ Nat.card (RingAt (6 * N)) := card_dvd_card (dvd_mul_left N 6)
  obtain ⟨d₁, d₂, hn, hd₁, hd₂⟩ := exists_coprime_split (6 * N) _ hpos.ne'
  have hd₁0 : d₁ ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hn
    exact hpos.ne' hn
  have hd₂0 : d₂ ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hn
    exact hpos.ne' hn
  have e1 := ht d₁ (Dvd.intro d₂ hn.symm) hd₁
  have e2 := hw d₂ (Dvd.intro_left d₁ hn.symm) hd₂
  have hlog : Real.log (Nat.card (RingAt (6 * N)) : ℝ) =
      Real.log (d₁ : ℝ) + Real.log (d₂ : ℝ) := by
    rw [hn, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hd₁0) (Nat.cast_ne_zero.mpr hd₂0)]
  have hmono : Real.log (Nat.card (RingAt N) : ℝ) ≤
      Real.log (Nat.card (RingAt (6 * N)) : ℝ) := by
    apply Real.log_le_log
    · exact_mod_cast hposN
    · exact_mod_cast Nat.le_of_dvd hpos hdvd
  have hcast : ε / 72 * ((6 * N : ℕ) : ℝ) ^ 2 = ε * (N : ℝ) ^ 2 / 2 := by
    push_cast
    ring
  rw [hcast] at e1 e2
  linarith

/-- Conversely, the size bound of the problem gives `H1` and `H2`. So the two hypotheses together
are equivalent to the size bound, and the reduction loses nothing. -/
theorem tame_wild_of_bound
    (h : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, ∀ N : ℕ, 0 < N →
      Real.log (Nat.card (RingAt N) : ℝ) ≤ ε * (N : ℝ) ^ 2 + c) : H1 ∧ H2 := by
  have key : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ d : ℕ, d ∣ Nat.card (RingAt N) → Real.log (d : ℝ) ≤ ε * (N : ℝ) ^ 2 := by
    intro ε hε
    obtain ⟨c, hc⟩ := h (ε / 2) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * c / ε)
    refine ⟨n + 1, fun N hN d hd => ?_⟩
    have hNpos : 0 < N := by omega
    have hfin := finite_ringAt hNpos
    have hpos : 0 < Nat.card (RingAt N) := Nat.card_pos
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
    have hle : Real.log (d : ℝ) ≤ Real.log (Nat.card (RingAt N) : ℝ) := by
      apply Real.log_le_log
      · exact_mod_cast hdpos
      · exact_mod_cast Nat.le_of_dvd hpos hd
    have hb := hc N hNpos
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
    have hNn : (n : ℝ) + 1 ≤ N := by exact_mod_cast hN
    have h2c : 2 * c / ε < N := by linarith
    rw [div_lt_iff₀ hε] at h2c
    have hsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hmul : (N : ℝ) * ε ≤ (N : ℝ) ^ 2 * ε := mul_le_mul_of_nonneg_right hsq hε.le
    linarith
  exact ⟨fun ε hε => (key ε hε).imp fun N₀ hN₀ N hN _ d hd _ => hN₀ N hN d hd,
    fun ε hε => (key ε hε).imp fun N₀ hN₀ N hN _ d hd _ => hN₀ N hN d hd⟩

/-- Problem 1 follows from the tame bound `H1` and the wild bound `H2`, both only needed for
large `N` divisible by `6`. Finiteness of `A_N` is `finite_ringAt`. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2607_15741.main := by
  intro h1 h2 ε hε
  obtain ⟨N₁, hN₁⟩ := h1 (ε / 72) (by positivity)
  obtain ⟨N₂, hN₂⟩ := h2 (ε / 72) (by positivity)
  have hc : ∀ k : ℕ, 0 ≤ Real.log (Nat.card (RingAt k) : ℝ) := fun k =>
    Real.log_natCast_nonneg _
  refine ⟨∑ k ∈ Finset.range (max N₁ N₂), Real.log (Nat.card (RingAt k) : ℝ), fun N hN =>
    ⟨finite_ringAt hN, ?_⟩⟩
  have hsum : 0 ≤ ∑ k ∈ Finset.range (max N₁ N₂), Real.log (Nat.card (RingAt k) : ℝ) :=
    Finset.sum_nonneg fun k _ => hc k
  rcases lt_or_ge N (max N₁ N₂) with hlt | hge
  · have hle : Real.log (Nat.card (RingAt N) : ℝ) ≤
        ∑ k ∈ Finset.range (max N₁ N₂), Real.log (Nat.card (RingAt k) : ℝ) :=
      Finset.single_le_sum (f := fun k : ℕ => Real.log (Nat.card (RingAt k) : ℝ))
        (fun k _ => hc k) (Finset.mem_range.mpr hlt)
    have hε2 : 0 ≤ ε * (N : ℝ) ^ 2 := by positivity
    linarith
  · have h6 : max N₁ N₂ ≤ 6 * N := le_trans hge (by omega)
    have hbig := bound_of_large (ε := ε) hN
      (fun d hd hcop => hN₁ (6 * N) (le_trans (le_max_left _ _) h6) (dvd_mul_right 6 N) d hd hcop)
      (fun d hd hp => hN₂ (6 * N) (le_trans (le_max_right _ _) h6) (dvd_mul_right 6 N) d hd hp)
    linarith

end OMA.R_arxiv_2607_15741_R1
