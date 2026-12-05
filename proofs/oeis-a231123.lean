import OMAStatements.S_oeis_a231123

namespace A231123
open Polynomial Finset OMA.S_oeis_a231123
open scoped BigOperators

private def ballotCoeff (m j : ℕ) : ℚ :=
  if j ≤ m ∧ (m - j) % 2 = 0 then (-1 : ℚ) ^ ((m - j) / 2) * ((m + j) / 2).choose j
  else 0

private noncomputable def trianglePoly (m : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (m + 1), monomial j (ballotCoeff m j)

private theorem coeff_trianglePoly (m j : ℕ) : (trianglePoly m).coeff j = ballotCoeff m j := by
  classical
  unfold trianglePoly
  simp only [finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    have h : ¬ j ≤ m := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    simp [ballotCoeff, h]

private theorem coeff_zero_step (m : ℕ) : ballotCoeff (m + 2) 0 = -ballotCoeff m 0 := by
  by_cases hm : m % 2 = 0
  · have hm' : (m + 2) % 2 = 0 := by omega
    have hhalf : (m + 2) / 2 = m / 2 + 1 := by omega
    simp [ballotCoeff, hm, hm', hhalf, pow_succ, mul_neg, mul_comm]
  · have hm' : (m + 2) % 2 ≠ 0 := by omega
    simp [ballotCoeff, hm]

private theorem coeff_succ_step (m j : ℕ) :
    ballotCoeff (m + 2) (j + 1) = ballotCoeff (m + 1) j - ballotCoeff m (j + 1) := by
  by_cases hlarge : m + 2 < j + 1
  · have h₁ : ¬ j + 1 ≤ m + 2 := by omega
    have h₂ : ¬ j ≤ m + 1 := by omega
    have h₃ : ¬ j + 1 ≤ m := by omega
    simp [ballotCoeff, h₁, h₂, h₃]
  by_cases hmid : m < j + 1
  · have h₃ : ¬ j + 1 ≤ m := by omega
    by_cases htop : j = m + 1
    · subst j
      have hh : (m + 2 + (m + 1 + 1)) / 2 = m + 2 := by omega
      have hh' : (m + 1 + (m + 1)) / 2 = m + 1 := by omega
      simp [ballotCoeff, h₃, hh, hh']
    · have heq : j = m := by omega
      subst j
      have h₁ : m + 2 - (m + 1) = 1 := by omega
      simp [ballotCoeff, h₃, h₁]
  have h₁ : j + 1 ≤ m + 2 := by omega
  have h₂ : j ≤ m + 1 := by omega
  have h₃ : j + 1 ≤ m := by omega
  by_cases heven : (m - (j + 1)) % 2 = 0
  · let d := (m - (j + 1)) / 2
    have hm : m = j + 1 + 2 * d := by dsimp [d]; omega
    have p₁ : (m + 2 - (j + 1)) % 2 = 0 := by omega
    have p₂ : (m + 1 - j) % 2 = 0 := by omega
    have q₁ : (m + 2 - (j + 1)) / 2 = d + 1 := by omega
    have q₂ : (m + 1 - j) / 2 = d + 1 := by omega
    have t₁ : (m + 2 + (j + 1)) / 2 = j + d + 2 := by omega
    have t₂ : (m + 1 + j) / 2 = j + d + 1 := by omega
    have t₃ : (m + (j + 1)) / 2 = j + d + 1 := by omega
    simp only [ballotCoeff, h₁, h₂, h₃, p₁, p₂, heven, true_and, if_true,
      q₁, q₂, t₁, t₂, t₃]
    rw [show j + d + 2 = (j + d + 1) + 1 by omega, Nat.choose_succ_succ,
      Nat.cast_add, pow_succ]
    change (-1 : ℚ) ^ d * (-1) * _ = (-1 : ℚ) ^ d * (-1) * _ - (-1 : ℚ) ^ d * _
    ring
  · have p₁ : (m + 2 - (j + 1)) % 2 ≠ 0 := by omega
    have p₂ : (m + 1 - j) % 2 ≠ 0 := by omega
    simp [ballotCoeff, heven, p₂]

private theorem trianglePoly_step (m : ℕ) :
    trianglePoly (m + 2) = X * trianglePoly (m + 1) - trianglePoly m := by
  ext j
  rcases j with _ | j
  · simpa [coeff_trianglePoly] using coeff_zero_step m
  · simpa [coeff_trianglePoly, coeff_X_mul] using coeff_succ_step m j

private theorem trianglePoly_zero : trianglePoly 0 = 1 := by
  simp [trianglePoly, ballotCoeff]

private theorem trianglePoly_one : trianglePoly 1 = X := by
  simp [trianglePoly, ballotCoeff, Finset.sum_range_succ, ← C_mul_X_pow_eq_monomial]

private theorem dickson_as_triangle : ∀ m : ℕ,
    dickson 1 (1 : ℚ) (m + 1) = 2 * trianglePoly (m + 1) - X * trianglePoly m
  | 0 => by rw [trianglePoly_one, trianglePoly_zero, dickson_one]; ring
  | 1 => by
      rw [trianglePoly_step 0, trianglePoly_one, trianglePoly_zero, dickson_two, C_1]
      norm_num
      ring
  | m + 2 => by
      change dickson 1 (1 : ℚ) ((m + 1) + 2) =
        2 * trianglePoly ((m + 1) + 2) - X * trianglePoly (m + 2)
      rw [dickson_add_two, dickson_as_triangle (m + 1), dickson_as_triangle m,
        trianglePoly_step (m + 1), trianglePoly_step m, C_1]
      ring

private def oddTerm (n i : ℕ) : ℚ :=
  (-1 : ℚ) ^ (n + i) * ((n + i).choose (2 * i) : ℚ) * (2 * (n : ℚ) + 1) /
    (2 * (i : ℚ) + 1)

private theorem sign_sub_add (n i : ℕ) (hi : i ≤ n) :
    (-1 : ℚ) ^ (n - i) = (-1 : ℚ) ^ (n + i) := by
  rw [show n + i = n - i + 2 * i by omega, pow_add, pow_mul]
  norm_num

private theorem odd_coeff (n i : ℕ) (hi : i ≤ n) :
    (dickson 1 (1 : ℚ) (2 * n + 1)).coeff (2 * i + 1) = oddTerm n i := by
  rw [dickson_as_triangle (2 * n), coeff_sub, show (2 : ℚ[X]) = C 2 by exact (map_ofNat C 2).symm,
    coeff_C_mul, coeff_X_mul, coeff_trianglePoly, coeff_trianglePoly]
  have h₁ : 2 * i + 1 ≤ 2 * n + 1 := by omega
  have h₂ : 2 * i ≤ 2 * n := by omega
  have hh₁ : (2 * n + 1 - (2 * i + 1)) % 2 = 0 := by omega
  have hh₂ : (2 * n - 2 * i) % 2 = 0 := by omega
  have hd₁ : (2 * n + 1 - (2 * i + 1)) / 2 = n - i := by omega
  have hd₂ : (2 * n - 2 * i) / 2 = n - i := by omega
  have hs₁ : (2 * n + 1 + (2 * i + 1)) / 2 = n + i + 1 := by omega
  have hs₂ : (2 * n + 2 * i) / 2 = n + i := by omega
  simp only [ballotCoeff, h₁, h₂, hh₁, hh₂, hd₁, hd₂, hs₁, hs₂,
    true_and, if_true, sign_sub_add n i hi, oddTerm]
  have hchoose := Nat.add_one_mul_choose_eq (n + i) (2 * i)
  have hchooseQ :
      ((n : ℚ) + i + 1) * ((n + i).choose (2 * i) : ℚ) =
        ((n + i + 1).choose (2 * i + 1) : ℚ) * (2 * (i : ℚ) + 1) := by
    exact_mod_cast hchoose
  rw [eq_div_iff (show (2 : ℚ) * i + 1 ≠ 0 by positivity)]
  linear_combination -2 * (-1 : ℚ) ^ (n + i) * hchooseQ

private theorem oddDicksonPoly (n : ℕ) :
    dickson 1 (1 : ℚ) (2 * n + 1) =
      ∑ i ∈ Finset.range (n + 1), monomial (2 * i + 1) (oddTerm n i) := by
  classical
  ext j
  rw [finsetSum_coeff]
  by_cases hgood : ∃ i ≤ n, j = 2 * i + 1
  · obtain ⟨i, hi, rfl⟩ := hgood
    rw [odd_coeff n i hi, Finset.sum_eq_single i, coeff_monomial_same]
    · intro k _ hki
      exact coeff_monomial_of_ne _ (by omega)
    · simp [Finset.mem_range, hi]
  · have hsum : (∑ i ∈ Finset.range (n + 1),
          (monomial (2 * i + 1) (oddTerm n i)).coeff j) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hineq : j ≠ 2 * i + 1 := by
        intro he
        exact hgood ⟨i, by simpa [Finset.mem_range, Nat.lt_succ_iff] using hi, he⟩
      exact coeff_monomial_of_ne _ hineq
    rw [hsum, dickson_as_triangle (2 * n), coeff_sub,
      show (2 : ℚ[X]) = C 2 by exact (map_ofNat C 2).symm, coeff_C_mul]
    rcases j with _ | j
    · rw [coeff_X_mul_zero, coeff_trianglePoly]
      simp [ballotCoeff]
    · rw [coeff_X_mul, coeff_trianglePoly, coeff_trianglePoly]
      have hbad : ¬ (j ≤ 2 * n ∧ j % 2 = 0) := by
        rintro ⟨hl, hp⟩
        exact hgood ⟨j / 2, by omega, by omega⟩
      have hbad'' : ¬ (j ≤ 2 * n ∧ (2 * n - j) % 2 = 0) := by omega
      simp [ballotCoeff, hbad'']

theorem dickson_eval_eq_T (n : ℕ) (k : ℤ) :
    (dickson 1 (1 : ℚ) (2 * n + 1)).eval (k : ℚ) = T n k := by
  rw [oddDicksonPoly]
  simp only [eval_finsetSum, eval_monomial, T, oddTerm]

end A231123

namespace A231123

open Polynomial OMA.S_oeis_a231123

private noncomputable def quadratic {R : Type*} [CommRing R] (c : R) : R[X] :=
  X ^ 2 - C c * X + 1

private theorem quadratic_degree {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    (quadratic c).natDegree = 2 := by
  unfold quadratic
  compute_degree!

private theorem quadratic_monic {R : Type*} [CommRing R] [Nontrivial R] (c : R) :
    (quadratic c).Monic := by
  unfold Monic leadingCoeff
  rw [quadratic_degree]
  simp [quadratic, coeff_X_pow, coeff_one]

private theorem quadratic_eval {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (c : R) (a : S) :
    aeval a (quadratic c) = a ^ 2 - algebraMap R S c * a + 1 := by
  simp [quadratic]

private theorem p_as_comp (n : ℕ) (c : ℚ) :
    P n c = (quadratic c).comp (X ^ (2 * n + 1)) := by
  rw [P, quadratic]
  simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, C_comp, one_comp]
  rw [← pow_mul, show (2 * n + 1) * 2 = 4 * n + 2 by omega]

private theorem dickson_map_eval {S : Type*} [CommRing S] [Algebra ℚ S]
    (c : ℚ) (p : ℕ) (a b : S) (hs : a + b = algebraMap ℚ S c) (hp : a * b = 1) :
    algebraMap ℚ S ((dickson 1 (1 : ℚ) p).eval c) = a ^ p + b ^ p := by
  rw [← eval₂_at_apply, eval₂_eq_eval_map, map_dickson, map_one, ← hs]
  exact dickson_one_one_eval_add_inv a b hp p

private theorem quadratic_dvd (n : ℕ) (k : ℤ) : quadratic (k : ℚ) ∣ P n (T n k) := by
  let f := quadratic (k : ℚ)
  let a : AdjoinRoot f := AdjoinRoot.root f
  let b : AdjoinRoot f := algebraMap ℚ (AdjoinRoot f) (k : ℚ) - a
  have hs : a + b = algebraMap ℚ (AdjoinRoot f) (k : ℚ) := by dsimp [b]; ring
  have ha : a ^ 2 - algebraMap ℚ (AdjoinRoot f) (k : ℚ) * a + 1 = 0 := by
    rw [← quadratic_eval]
    exact AdjoinRoot.eval₂_root f
  have hp : a * b = 1 := by
    change a * (algebraMap ℚ (AdjoinRoot f) (k : ℚ) - a) = 1
    linear_combination -ha
  have hd := dickson_map_eval _ (2 * n + 1) a b hs hp
  rw [dickson_eval_eq_T] at hd
  change f ∣ P n (T n k)
  rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
  change aeval a (P n (T n k)) = 0
  have hab : a ^ (2 * n + 1) * b ^ (2 * n + 1) = 1 := by rw [← mul_pow, hp, one_pow]
  rw [p_as_comp, aeval_comp, quadratic_eval]
  simp only [map_pow, aeval_X, hd]
  linear_combination -hab

private theorem forward (n : ℕ) (hn : 1 ≤ n) (k : ℤ) :
    ¬ Irreducible (P n (T n k)) := by
  intro hi
  obtain ⟨q, hq⟩ := quadratic_dvd n k
  have hd : (P n (T n k)).natDegree = 2 * (2 * n + 1) := by
    rw [p_as_comp, natDegree_comp, quadratic_degree, natDegree_X_pow]
  have hf : quadratic (k : ℚ) ≠ 0 := (quadratic_monic _).ne_zero
  have hq0 : q ≠ 0 := by
    intro hz
    exact hi.ne_zero (by simp [hq, hz])
  obtain hu | hu := hi.isUnit_or_isUnit hq
  · have := natDegree_eq_zero_of_isUnit hu
    rw [quadratic_degree] at this
    omega
  · have hqdeg := natDegree_eq_zero_of_isUnit hu
    have hadd := natDegree_mul hf hq0
    rw [quadratic_degree, hqdeg, ← hq, hd] at hadd
    omega

private theorem integral_quadratic {S : Type*} [CommRing S] [Algebra ℤ S]
    (c : ℤ) (a : S) (ha : a ^ 2 - algebraMap ℤ S c * a + 1 = 0) : IsIntegral ℤ a :=
  ⟨quadratic c, quadratic_monic c, (quadratic_eval c a).trans ha⟩

private theorem quadratic_irreducible (c : ℤ) (hc : 3 ≤ c) :
    Irreducible (quadratic (c : ℚ)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [quadratic_degree]; decide)
  intro x hx
  have hr : x ^ 2 - (c : ℚ) * x + 1 = 0 := by
    simpa [IsRoot, quadratic] using hx
  have hi : IsIntegral ℤ x := integral_quadratic c x (by simpa using hr)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (z : ℚ) = x at hz
  rw [← hz] at hr
  have hz' : z ^ 2 - c * z + 1 = 0 := by exact_mod_cast hr
  have hh : z * (c - z) = 1 := by linear_combination -hz'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hh with h | h
  · rw [h] at hz'
    nlinarith
  · rw [h] at hz'
    nlinarith

end A231123

namespace A231123

open Polynomial OMA.S_oeis_a231123 IntermediateField

private theorem quadratic_representation {S : Type*} [Field S] [Algebra ℚ S]
    (pb : PowerBasis ℚ S) (hd : pb.dim = 2) (b : S) :
    ∃ u v : ℚ, b = algebraMap ℚ S u + algebraMap ℚ S v * pb.gen := by
  let B := pb.basis.reindex (finCongr hd)
  have hb (i : Fin 2) : B i = pb.gen ^ (i : ℕ) := by
    simp [B]
  refine ⟨B.repr b 0, B.repr b 1, ?_⟩
  have h := B.sum_repr b
  rw [Fin.sum_univ_two, hb 0, hb 1] at h
  simpa [Algebra.smul_def] using h.symm

private theorem integral_of_power_root {S : Type*} [CommRing S] [Algebra ℤ S]
    (c : ℤ) (p : ℕ) (hp : p ≠ 0) (b : S)
    (hb : (b ^ p) ^ 2 - algebraMap ℤ S c * b ^ p + 1 = 0) :
    IsIntegral ℤ b := by
  refine ⟨(quadratic c).comp (X ^ p), (quadratic_monic c).comp (monic_X_pow p) ?_, ?_⟩
  · rwa [natDegree_X_pow]
  · change aeval b ((quadratic c).comp (X ^ p)) = 0
    simpa [aeval_comp, quadratic_eval] using hb

private theorem exists_greater_real_root (c : ℤ) (hc : 3 ≤ c) :
    ∃ r : ℝ, 1 < r ∧ aeval r (quadratic (c : ℚ)) = 0 := by
  have hcR : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  let d : ℝ := (c : ℝ) ^ 2 - 4
  have hd : 0 ≤ d := by dsimp [d]; nlinarith
  refine ⟨((c : ℝ) + Real.sqrt d) / 2, by linarith [Real.sqrt_nonneg d], ?_⟩
  rw [quadratic_eval]
  have hs := Real.sq_sqrt hd
  simp only [map_intCast]
  dsimp [d] at hs
  nlinarith

private theorem root_forces_value {S : Type*} [Field S] [Algebra ℚ S]
    (pb : PowerBasis ℚ S) (c : ℤ) (hc : 3 ≤ c) (hmin : minpoly ℚ pb.gen = quadratic (c : ℚ))
    (n : ℕ) (β : S) (hβ : β ^ (2 * n + 1) = pb.gen) :
    ∃ k : ℤ, 2 ≤ k ∧ (c : ℚ) = T n k := by
  let a := pb.gen
  change β ^ (2 * n + 1) = a at hβ
  let b : S := algebraMap ℚ S (c : ℚ) - a
  have ha : aeval a (quadratic (c : ℚ)) = 0 := hmin ▸ minpoly.aeval ℚ a
  rw [quadratic_eval] at ha
  have hs : a + b = algebraMap ℚ S (c : ℚ) := by
    change a + (algebraMap ℚ S (c : ℚ) - a) = _
    ring
  have hab : a * b = 1 := by
    change a * (algebraMap ℚ S (c : ℚ) - a) = 1
    linear_combination -ha
  have hb : aeval b (minpoly ℚ pb.gen) = 0 := by
    rw [hmin, quadratic_eval]
    change (algebraMap ℚ S (c : ℚ) - a) ^ 2 -
      algebraMap ℚ S (c : ℚ) * (algebraMap ℚ S (c : ℚ) - a) + 1 = 0
    linear_combination ha
  let σ := pb.lift b hb
  have hσ : σ a = b := pb.lift_gen b hb
  have hσpow : σ β ^ (2 * n + 1) = b := by rw [← map_pow, hβ, hσ]
  obtain ⟨r, hr, hrroot⟩ := exists_greater_real_root c hc
  have hroot : aeval r (minpoly ℚ pb.gen) = 0 := hmin.symm ▸ hrroot
  let ι := pb.lift r hroot
  have hι : ι a = r := pb.lift_gen r hroot
  have hpodd : Odd (2 * n + 1) := ⟨n, rfl⟩
  have hβprod : β * σ β = 1 := by
    apply ι.injective
    apply hpodd.pow_injective
    change (ι (β * σ β)) ^ (2 * n + 1) = (ι 1) ^ (2 * n + 1)
    rw [← map_pow, mul_pow, hβ, hσpow, hab, map_one, one_pow]
  have hdim : pb.dim = 2 := by rw [← PowerBasis.natDegree_minpoly, hmin, quadratic_degree]
  obtain ⟨u, v, hrepr⟩ := quadratic_representation pb hdim β
  change β = algebraMap ℚ S u + algebraMap ℚ S v * a at hrepr
  let t : ℚ := 2 * u + v * (c : ℚ)
  have htrace : β + σ β = algebraMap ℚ S t := by
    conv_lhs => rw [hrepr]
    simp only [t, map_add, map_mul, AlgHom.commutes, hσ, map_ofNat]
    linear_combination algebraMap ℚ S v * hs
  have hint : IsIntegral ℤ β := by
    apply integral_of_power_root c (2 * n + 1) (by omega)
    rw [hβ]
    simpa using ha
  have htint : IsIntegral ℤ t := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ S).injective).mp
    rw [← htrace]
    exact hint.add (hint.map σ)
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp htint
  change (k : ℚ) = t at hk
  have hrβ : 1 < ι β := by
    apply (hpodd.strictMono_pow (R := ℝ)).lt_iff_lt.mp
    simpa [← map_pow, hβ, hι] using hr
  have hrprod : ι β * ι (σ β) = 1 := by
    simpa using congrArg ι hβprod
  have hrtrace : ι β + ι (σ β) = (k : ℝ) := by
    simpa [← hk] using congrArg ι htrace
  have hpos : 0 < (ι β + ι (σ β) - 2) * ι β := by
    calc
      0 < (ι β - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
      _ = (ι β + ι (σ β) - 2) * ι β := by linear_combination -hrprod
  have hkreal : (2 : ℝ) < (k : ℝ) := by
    have := (mul_pos_iff_of_pos_right (by linarith : 0 < ι β)).mp hpos
    linarith
  have hkbound : (2 : ℤ) < k := by exact_mod_cast hkreal
  refine ⟨k, hkbound.le, ?_⟩
  apply (algebraMap ℚ S).injective
  have hd := dickson_map_eval (k : ℚ) (2 * n + 1) β (σ β) (by rw [hk, htrace]) hβprod
  rw [dickson_eval_eq_T, hβ, hσpow, hs] at hd
  exact hd.symm

private theorem prime_converse (n : ℕ) (hp : (2 * n + 1).Prime) (c : ℤ) (hc : 2 ≤ c)
    (hred : ¬ Irreducible (P n (c : ℚ))) : ∃ k : ℤ, 2 ≤ k ∧ (c : ℚ) = T n k := by
  by_cases hc2 : c = 2
  · subst c
    refine ⟨2, le_rfl, ?_⟩
    have h := dickson_one_one_eval_add_inv (1 : ℚ) (1 : ℚ) (by norm_num) (2 * n + 1)
    have h' : (dickson 1 (1 : ℚ) (2 * n + 1)).eval ((2 : ℤ) : ℚ) = 2 := by
      norm_num at h ⊢
      exact h
    rw [dickson_eval_eq_T] at h'
    exact h'.symm
  by_contra hnone
  apply hred
  rw [p_as_comp]
  apply irreducible_comp (quadratic_monic _) (monic_X_pow _) (quadratic_irreducible c (by omega))
  intro E _ _ x hx
  simp only [Polynomial.map_pow, Polynomial.map_X]
  apply (X_pow_sub_C_irreducible_iff_of_prime hp).mpr
  intro β hβ
  have hxi : IsIntegral ℚ x := minpoly.ne_zero_iff.mp (hx ▸ (quadratic_monic (c : ℚ)).ne_zero)
  let _ : Algebra ℚ ℚ⟮x⟯ := IntermediateField.algebra' (R' := ℚ) ℚ⟮x⟯
  let pb : PowerBasis ℚ ℚ⟮x⟯ := adjoin.powerBasis hxi
  have hm : minpoly ℚ pb.gen = quadratic (c : ℚ) := by
    rw [adjoin.powerBasis_gen, IntermediateField.minpoly_gen, hx]
  exact hnone (root_forces_value pb c (by omega) hm n β hβ)

end A231123

/--
The array entries are odd Dickson polynomial values. A Dickson value gives a
quadratic factor. In the prime-degree converse, a power root in the quadratic
field and its conjugate have product one and integral trace, giving the
required parameter.
-/
theorem OMA.solution : type_of% @OMA.S_oeis_a231123.main := by
  constructor
  · intro n hn k _
    exact A231123.forward n hn k
  · intro n hn hp c hc
    constructor
    · exact A231123.prime_converse n hp c hc
    · rintro ⟨k, _, hk⟩
      rw [hk]
      exact A231123.forward n hn k
