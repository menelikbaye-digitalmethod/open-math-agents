import OMAStatements.S_oeis_a187011

namespace OeisA187011Proof

open Finset Real Nat ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius

/-! ### Part 1: Exact determinant identity for `|x_i - x_j|` -/

private def absDiffMat (n : ℕ) (x : ℕ → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => |x i.val - x j.val|

private lemma absDiffMat_eq_of_le {n : ℕ} {x : ℕ → ℚ} (hx : StrictMono x)
    (i j : Fin n) (hij : i.val ≤ j.val) :
    absDiffMat n x i j = x j.val - x i.val := by
  simp only [absDiffMat, Matrix.of_apply]
  have hle : x i.val ≤ x j.val := hx.monotone hij
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]

private lemma absDiffMat_eq_of_ge {n : ℕ} {x : ℕ → ℚ} (hx : StrictMono x)
    (i j : Fin n) (hji : j.val ≤ i.val) :
    absDiffMat n x i j = x i.val - x j.val := by
  simp only [absDiffMat, Matrix.of_apply]
  exact abs_of_nonneg (sub_nonneg.mpr (hx.monotone hji))

private lemma det_absDiffMat_step (m : ℕ) (x : ℕ → ℚ) (hx : StrictMono x) :
    (absDiffMat (m + 3) x).det =
      (-2 * (x (m + 2) - x (m + 1)) * (x (m + 2) - x 0) / (x (m + 1) - x 0)) *
        (absDiffMat (m + 2) x).det := by
  set k := m + 2
  set A := absDiffMat (k + 1) x
  set last : Fin (k + 1) := Fin.last k
  set prev : Fin (k + 1) := ⟨m + 1, by omega⟩
  set zero : Fin (k + 1) := ⟨0, by omega⟩
  set d : ℚ := x k - x (m + 1)
  set L : ℚ := x (m + 1) - x 0
  have hL : L ≠ 0 := by
    have : x 0 < x (m + 1) := hx (by omega)
    linarith
  have hpl : prev ≠ last := by
    intro h; have := congrArg Fin.val h; simp [prev, last, k] at this
  have hzl : zero ≠ last := by
    intro h; have := congrArg Fin.val h; simp [zero, last, k] at this
  set A1 := A.updateRow last (A last + (-1 : ℚ) • A prev)
  have hdet1 : A1.det = A.det := Matrix.det_updateRow_add_smul_self A hpl.symm (-1)
  set A2 := A1.updateCol last (fun i => A1 i last + (-1 : ℚ) • A1 i prev)
  have hdet2 : A2.det = A1.det := Matrix.det_updateCol_add_smul_self A1 hpl.symm (-1)
  have hA2_lt : ∀ i j : Fin (k + 1), i ≠ last → j ≠ last → A2 i j = A i j := by
    intro i j hi hj
    simp [A2, A1, Matrix.updateCol_ne hj, Matrix.updateRow_ne hi]
  have hA2_col : ∀ i : Fin (k + 1), i ≠ last → A2 i last = d := by
    intro i hi
    have hlt : i.val ≤ m + 1 := by
      have : i.val ≠ k := fun h => hi (Fin.ext h)
      omega
    have h1 : A i last = x k - x i.val := absDiffMat_eq_of_le hx i last (by simp [last]; omega)
    have h2 : A i prev = x (m + 1) - x i.val := absDiffMat_eq_of_le hx i prev (by simpa [prev] using hlt)
    simp only [A2, A1, Matrix.updateCol_self, Matrix.updateRow_ne hi, smul_eq_mul]
    rw [h1, h2]
    dsimp only [d]; ring
  have hA2_row : ∀ j : Fin (k + 1), j ≠ last → A2 last j = d := by
    intro j hj
    have hlt : j.val ≤ m + 1 := by
      have : j.val ≠ k := fun h => hj (Fin.ext h)
      omega
    have h1 : A last j = x k - x j.val := absDiffMat_eq_of_ge hx last j (by simp [last]; omega)
    have h2 : A prev j = x (m + 1) - x j.val := absDiffMat_eq_of_ge hx prev j (by simpa [prev] using hlt)
    simp only [A2, A1, Matrix.updateCol_ne hj, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h1, h2]
    dsimp only [d]; ring
  have hA2_last : A2 last last = -2 * d := by
    have hll : A last last = 0 := by simp [A, absDiffMat]
    have hpl' : A prev last = d := absDiffMat_eq_of_le hx prev last (by simp [prev, last, k])
    have hlp' : A last prev = d := absDiffMat_eq_of_ge hx last prev (by simp [prev, last, k])
    have hpp : A prev prev = 0 := by simp [A, absDiffMat]
    simp only [A2, A1, Matrix.updateCol_self, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hll, hpl', hlp', hpp]
    ring
  set c : ℚ := -(d / L)
  set A3 := A2.updateRow last (A2 last + c • A2 zero)
  have hdet3 : A3.det = A2.det := Matrix.det_updateRow_add_smul_self A2 hzl.symm c
  set A4 := A3.updateRow last (A3 last + c • A3 prev)
  have hdet4 : A4.det = A3.det := Matrix.det_updateRow_add_smul_self A3 hpl.symm c
  have hA4_row_zero : ∀ j : Fin (k + 1), j ≠ last → A4 last j = 0 := by
    intro j hj
    have hlt : j.val ≤ m + 1 := by
      have : j.val ≠ k := fun h => hj (Fin.ext h)
      omega
    have hz : A2 zero j = x j.val - x 0 := by
      rw [hA2_lt zero j hzl hj]
      exact absDiffMat_eq_of_le hx zero j (by simp [zero])
    have hp : A2 prev j = x (m + 1) - x j.val := by
      rw [hA2_lt prev j hpl hj]
      exact absDiffMat_eq_of_ge hx prev j (by simpa [prev] using hlt)
    have hr : A2 last j = d := hA2_row j hj
    simp only [A4, A3, Matrix.updateRow_self, Matrix.updateRow_ne hpl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hr, hz, hp]
    dsimp only [c, L] at hL ⊢
    field_simp [hL]
    ring
  have hA4_last : A4 last last = -2 * d * (x k - x 0) / L := by
    have hz : A2 zero last = d := hA2_col zero hzl
    have hp : A2 prev last = d := hA2_col prev hpl
    simp only [A4, A3, Matrix.updateRow_self, Matrix.updateRow_ne hpl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hA2_last, hz, hp]
    dsimp only [c, d, L] at hL ⊢
    field_simp [hL]
    ring
  have hsub : A4.submatrix last.succAbove last.succAbove = absDiffMat k x := by
    ext i j
    simp only [Matrix.submatrix_apply]
    have hlast : last.succAbove = Fin.castSucc := Fin.succAbove_last
    rw [hlast]
    have hi' : i.castSucc ≠ last := Fin.castSucc_ne_last i
    have hj' : j.castSucc ≠ last := Fin.castSucc_ne_last j
    simp only [A4, A3, Matrix.updateRow_ne hi']
    rw [hA2_lt i.castSucc j.castSucc hi' hj']
    simp [A, absDiffMat]
  rw [← hdet1, ← hdet2, ← hdet3, ← hdet4, Matrix.det_succ_row A4 last]
  rw [sum_eq_single last]
  · rw [hA4_last, hsub]
    dsimp only [d, L, k]
    simp only [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro j _ hne
    rw [hA4_row_zero j hne, mul_zero, zero_mul]
  · intro h; exact absurd (mem_univ last) h

private lemma det_absDiffMat (n : ℕ) (hn : 2 ≤ n) (x : ℕ → ℚ) (hx : StrictMono x) :
    (absDiffMat n x).det =
      (-1 : ℚ) ^ (n - 1) * (2 : ℚ) ^ (n - 2) * (x (n - 1) - x 0) *
        ∏ k ∈ range (n - 1), (x (k + 1) - x k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction m with
  | zero =>
    simp only [Nat.zero_add, show 2 - 1 = 1 by rfl, show 2 - 2 = 0 by rfl, pow_one, pow_zero,
      mul_one, prod_range_one]
    rw [Matrix.det_fin_two]
    have h00 : absDiffMat 2 x 0 0 = 0 := by simp [absDiffMat]
    have h11 : absDiffMat 2 x 1 1 = 0 := by simp [absDiffMat]
    have h01 : absDiffMat 2 x 0 1 = x 1 - x 0 := absDiffMat_eq_of_le hx 0 1 (by decide)
    have h10 : absDiffMat 2 x 1 0 = x 1 - x 0 := absDiffMat_eq_of_ge hx 1 0 (by decide)
    rw [h00, h11, h01, h10]
    ring
  | succ m ih =>
    have hstep := det_absDiffMat_step m x hx
    rw [hstep, ih]
    have hL : x (m + 1) - x 0 ≠ 0 := by
      have : x 0 < x (m + 1) := hx (by omega)
      linarith
    have hprod : ∏ k ∈ range (m + 2), (x (k + 1) - x k) =
        (∏ k ∈ range (m + 1), (x (k + 1) - x k)) * (x (m + 2) - x (m + 1)) :=
      prod_range_succ _ _
    simp only [show m + 1 + 2 - 1 = m + 2 by omega, show m + 1 + 2 - 2 = m + 1 by omega,
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
    rw [hprod, pow_succ (-1 : ℚ), pow_succ (2 : ℚ)]
    field_simp [hL]
    ring

private lemma pr_eq_nth (k : ℕ) : OMA.S_oeis_a187011.pr (k + 1) = nth Nat.Prime k := by
  simp [OMA.S_oeis_a187011.pr]

private lemma pr_strictMono : StrictMono (nth Nat.Prime) :=
  nth_strictMono infinite_setOfPred_prime

private lemma a_eq_formula (n : ℕ) (hn : 2 ≤ n) :
    OMA.S_oeis_a187011.a n =
      (-1 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (n - 2) *
        ((nth Nat.Prime (n - 1) : ℤ) - (nth Nat.Prime 0 : ℤ)) *
        ∏ k ∈ range (n - 1),
          ((nth Nat.Prime (k + 1) : ℤ) - (nth Nat.Prime k : ℤ)) := by
  apply Int.cast_injective (α := ℚ)
  have hcast : ((OMA.S_oeis_a187011.a n : ℤ) : ℚ) =
      (absDiffMat n (fun k => (nth Nat.Prime k : ℚ))).det := by
    rw [OMA.S_oeis_a187011.a]
    have hm := RingHom.map_det (Int.castRingHom ℚ)
      (Matrix.of (fun i j : Fin n =>
        |(OMA.S_oeis_a187011.pr (i.val + 1) : ℤ) - (OMA.S_oeis_a187011.pr (j.val + 1) : ℤ)|))
    change (Int.castRingHom ℚ) _ = _
    rw [hm]
    congr 1
    ext i j
    simp [absDiffMat, pr_eq_nth]
  rw [hcast, det_absDiffMat n hn _ (fun a b hab => by exact_mod_cast pr_strictMono hab)]
  push_cast
  rfl

private lemma part1 : ∀ n : ℕ, 1 < n → 0 < (-1 : ℤ) ^ (n - 1) * OMA.S_oeis_a187011.a n := by
  intro n hn
  rw [a_eq_formula n hn]
  have hsign : (-1 : ℤ) ^ (n - 1) * ((-1 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (n - 2) *
      ((nth Nat.Prime (n - 1) : ℤ) - (nth Nat.Prime 0 : ℤ)) *
      ∏ k ∈ range (n - 1),
        ((nth Nat.Prime (k + 1) : ℤ) - (nth Nat.Prime k : ℤ))) =
      (2 : ℤ) ^ (n - 2) * ((nth Nat.Prime (n - 1) : ℤ) - (nth Nat.Prime 0 : ℤ)) *
      ∏ k ∈ range (n - 1),
        ((nth Nat.Prime (k + 1) : ℤ) - (nth Nat.Prime k : ℤ)) := by
    have hsq : (-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (n - 1) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination ((2 : ℤ) ^ (n - 2) *
      ((nth Nat.Prime (n - 1) : ℤ) - (nth Nat.Prime 0 : ℤ)) *
      ∏ k ∈ range (n - 1),
        ((nth Nat.Prime (k + 1) : ℤ) - (nth Nat.Prime k : ℤ))) * hsq
  rw [hsign]
  have h1 : (0 : ℤ) < (2 : ℤ) ^ (n - 2) := by positivity
  have h2 : (0 : ℤ) < (nth Nat.Prime (n - 1) : ℤ) - (nth Nat.Prime 0 : ℤ) := by
    have : nth Nat.Prime 0 < nth Nat.Prime (n - 1) := pr_strictMono (by omega)
    omega
  have h3 : (0 : ℤ) < ∏ k ∈ range (n - 1),
      ((nth Nat.Prime (k + 1) : ℤ) - (nth Nat.Prime k : ℤ)) := by
    apply prod_pos
    intro k _
    have : nth Nat.Prime k < nth Nat.Prime (k + 1) := pr_strictMono (by omega)
    omega
  positivity

private lemma abs_a_ge_prod_gaps (n : ℕ) (hn : 2 ≤ n) :
    (∏ k ∈ range (n - 1), ((nth Nat.Prime (k + 1) - nth Nat.Prime k : ℕ) : ℝ)) ≤
      |(OMA.S_oeis_a187011.a n : ℝ)| := by
  have hpos : 0 < (-1 : ℤ) ^ (n - 1) * OMA.S_oeis_a187011.a n := part1 n hn
  have habs_int : |OMA.S_oeis_a187011.a n| = (-1 : ℤ) ^ (n - 1) * OMA.S_oeis_a187011.a n := by
    have h1 : |(-1 : ℤ) ^ (n - 1) * OMA.S_oeis_a187011.a n| = |OMA.S_oeis_a187011.a n| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h1, abs_of_pos hpos]
  have hprod_eq :
      (∏ k ∈ range (n - 1), ((nth Nat.Prime (k + 1) - nth Nat.Prime k : ℕ) : ℤ)) =
        ∏ k ∈ range (n - 1),
          ((nth Nat.Prime (k + 1) : ℤ) - (nth Nat.Prime k : ℤ)) := by
    refine prod_congr rfl fun k _ => ?_
    have hlt := pr_strictMono (Nat.lt_add_one k)
    omega
  have hle_int :
      (∏ k ∈ range (n - 1), ((nth Nat.Prime (k + 1) - nth Nat.Prime k : ℕ) : ℤ)) ≤
        |OMA.S_oeis_a187011.a n| := by
    rw [habs_int, a_eq_formula n hn, hprod_eq]
    have hsq : (-1 : ℤ) ^ (n - 1) * (-1 : ℤ) ^ (n - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hfac : (1 : ℤ) ≤ (2 : ℤ) ^ (n - 2) *
        ((nth Nat.Prime (n - 1) : ℤ) - (nth Nat.Prime 0 : ℤ)) := by
      have h2p : (1 : ℤ) ≤ (2 : ℤ) ^ (n - 2) := one_le_pow₀ (by norm_num)
      have hdiff : (1 : ℤ) ≤ (nth Nat.Prime (n - 1) : ℤ) - (nth Nat.Prime 0 : ℤ) := by
        have := pr_strictMono (show 0 < n - 1 by omega)
        omega
      nlinarith
    have hp_nn : (0 : ℤ) ≤ ∏ k ∈ range (n - 1),
        ((nth Nat.Prime (k + 1) : ℤ) - (nth Nat.Prime k : ℤ)) := by
      apply prod_nonneg
      intro k _
      have := pr_strictMono (Nat.lt_add_one k)
      omega
    have heq : (-1 : ℤ) ^ (n - 1) * ((-1 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (n - 2) *
        ((nth Nat.Prime (n - 1) : ℤ) - (nth Nat.Prime 0 : ℤ)) *
        ∏ k ∈ range (n - 1),
          ((nth Nat.Prime (k + 1) : ℤ) - (nth Nat.Prime k : ℤ))) =
        ((2 : ℤ) ^ (n - 2) * ((nth Nat.Prime (n - 1) : ℤ) - (nth Nat.Prime 0 : ℤ))) *
        ∏ k ∈ range (n - 1),
          ((nth Nat.Prime (k + 1) : ℤ) - (nth Nat.Prime k : ℤ)) := by
      linear_combination ((2 : ℤ) ^ (n - 2) *
        ((nth Nat.Prime (n - 1) : ℤ) - (nth Nat.Prime 0 : ℤ)) *
        ∏ k ∈ range (n - 1),
          ((nth Nat.Prime (k + 1) : ℤ) - (nth Nat.Prime k : ℤ))) * hsq
    rw [heq]
    nlinarith
  have hle_real : ((∏ k ∈ range (n - 1),
      ((nth Nat.Prime (k + 1) - nth Nat.Prime k : ℕ) : ℤ) : ℤ) : ℝ) ≤
      (|OMA.S_oeis_a187011.a n| : ℝ) := by
    exact_mod_cast hle_int
  simpa only [Int.cast_prod, Int.cast_natCast, Int.cast_abs] using hle_real

/-! ### Part 2: Elementary Selberg sieve upper bound for prime pairs `(p, p + 2h)` -/

private def sievePrimeSet (h z : ℕ) : Finset ℕ :=
  (Icc 1 z).filter fun p => p.Prime ∧ ¬ p ∣ 2 * h

private def sieveProd (h z : ℕ) : ℕ :=
  ∏ p ∈ sievePrimeSet h z, p

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert p s hps ih =>
    rw [prod_insert hps]
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : Squarefree (∏ q ∈ s, q) := ih fun q hq => hS q (mem_insert_of_mem hq)
    rw [Nat.squarefree_mul_iff]
    refine ⟨?_, hp.squarefree, hs⟩
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hqp : q.Prime := hS q (mem_insert_of_mem hq)
    exact (coprime_primes hp hqp).mpr (fun heq => hps (heq ▸ hq))

private lemma sieveProd_squarefree (h z : ℕ) : Squarefree (sieveProd h z) :=
  squarefree_prod_primes _ fun _ hp => (mem_filter.mp hp).2.1

private lemma prime_dvd_sieveProd_iff {h z p : ℕ} (hp : p.Prime) :
    p ∣ sieveProd h z ↔ p ∈ sievePrimeSet h z := by
  rw [sieveProd, Prime.dvd_finsetProd_iff hp.prime]
  constructor
  · rintro ⟨q, hq, hdvd⟩
    have hqp : q.Prime := (mem_filter.mp hq).2.1
    have : p = q := (prime_dvd_prime_iff_eq hp hqp).mp hdvd
    rwa [this]
  · intro hpS
    exact ⟨p, hpS, dvd_rfl⟩

private lemma prime_ge_three_of_mem_sievePrimeSet {h z p : ℕ} (hp : p ∈ sievePrimeSet h z) :
    3 ≤ p := by
  have h1 := (mem_filter.mp hp).2
  have h2 : p ≠ 2 := by
    intro heq; subst heq
    exact h1.2 (dvd_mul_right 2 h)
  have h3 := h1.1.two_le
  omega

private noncomputable def twinNu (h : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors fun p =>
    if p.Prime ∧ ¬ p ∣ 2 * h then (2 : ℝ) / (p : ℝ) else 0

private lemma twinNu_apply_prime {h p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ 2 * h) :
    twinNu h p = (2 : ℝ) / (p : ℝ) := by
  rw [twinNu, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
    prod_singleton, if_pos ⟨hp, hnd⟩]

private noncomputable def twinSieve (h X z : ℕ) : BoundingSieve where
  support := (Icc 1 X).image fun m => m * (m + 2 * h)
  prodPrimes := sieveProd h z
  prodPrimes_squarefree := sieveProd_squarefree h z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (X : ℝ)
  nu := twinNu h
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := by
    intro p hp hdvd
    have hmem := (prime_dvd_sieveProd_iff hp).mp hdvd
    have hnd := (mem_filter.mp hmem).2.2
    rw [twinNu_apply_prime hp hnd]
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    positivity
  nu_lt_one_of_prime := by
    intro p hp hdvd
    have hmem := (prime_dvd_sieveProd_iff hp).mp hdvd
    have hnd := (mem_filter.mp hmem).2.2
    have hp3 : 3 ≤ p := prime_ge_three_of_mem_sievePrimeSet hmem
    rw [twinNu_apply_prime hp hnd, div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast (by omega : 2 < p)

private lemma twin_inj (h : ℕ) : Function.Injective (fun m : ℕ => m * (m + 2 * h)) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : a * (a + 2 * h) < b * (b + 2 * h) := by nlinarith
    omega
  · have : b * (b + 2 * h) < a * (a + 2 * h) := by nlinarith
    omega

private lemma twinSieve_multSum (h X z d : ℕ) :
    (twinSieve h X z).multSum d =
      (((Icc 1 X).filter fun m => d ∣ m * (m + 2 * h)).card : ℝ) := by
  simp only [BoundingSieve.multSum, twinSieve, sum_boole, filter_image]
  congr 1
  rw [Finset.card_image_of_injective _ (twin_inj h)]

private lemma card_quad_roots_prime {h p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ 2 * h) :
    ((range p).filter fun m => p ∣ m * (m + 2 * h)).card = 2 := by
  set r := (p - (2 * h) % p) % p
  have hmod_ne : (2 * h) % p ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : (2 * h) % p < p := Nat.mod_lt _ hp.pos
  have hr_eq : r = p - (2 * h) % p := Nat.mod_eq_of_lt (by omega)
  have hr_pos : 0 < r := by omega
  have hr_lt : r < p := by omega
  have hset : ((range p).filter fun m => p ∣ m * (m + 2 * h)) = {0, r} := by
    ext m
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hm, hdvd⟩
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · left
        exact Nat.eq_zero_of_dvd_of_lt h1 hm
      · right
        have hmod0 : (m + 2 * h) % p = 0 := Nat.mod_eq_zero_of_dvd h2
        have hadd : (m + (2 * h) % p) % p = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmod0]
        have hsum : m + (2 * h) % p < 2 * p := by omega
        have hpos : 0 < m + (2 * h) % p := by omega
        have heq : m + (2 * h) % p = p := by
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hadd
          have : q = 1 := by nlinarith
          nlinarith
        omega
    · rintro (rfl | rfl)
      · exact ⟨hp.pos, by simp⟩
      · refine ⟨hr_lt, ?_⟩
        apply dvd_mul_of_dvd_right
        rw [Nat.dvd_iff_mod_eq_zero, hr_eq, Nat.add_mod]
        have : p - (2 * h) % p + (2 * h) % p = p := by omega
        rw [Nat.mod_eq_of_lt (by omega : p - (2 * h) % p < p), this, Nat.mod_self]
  rw [hset, Finset.card_pair (Nat.ne_of_lt hr_pos)]

private lemma dvd_quad_of_modEq {h d a b : ℕ} (hab : a % d = b % d) (hb : d ∣ b * (b + 2 * h)) :
    d ∣ a * (a + 2 * h) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hab, Nat.add_mod, hab, ← Nat.add_mod, ← Nat.mul_mod]
  exact Nat.mod_eq_zero_of_dvd hb

private lemma card_quad_roots_sqfree (h : ℕ) :
    ∀ d : ℕ, Squarefree d → (∀ p ∈ d.primeFactors, ¬ p ∣ 2 * h) →
      ((range d).filter fun m => d ∣ m * (m + 2 * h)).card = 2 ^ d.primeFactors.card := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hsq hnd
    have hd0 : d ≠ 0 := hsq.ne_zero
    by_cases hd1 : d = 1
    · subst hd1; simp
    · have hne : d.primeFactors.Nonempty := nonempty_primeFactors.mpr (by omega)
      obtain ⟨p, hp_mem⟩ := hne
      have hp : p.Prime := prime_of_mem_primeFactors hp_mem
      have hpd : p ∣ d := dvd_of_mem_primeFactors hp_mem
      obtain ⟨d', rfl⟩ := hpd
      have hcop : p.Coprime d' ∧ Squarefree p ∧ Squarefree d' :=
        Nat.squarefree_mul_iff.mp hsq
      have hd'lt : d' < p * d' := by
        have hd'pos : 0 < d' := Nat.pos_of_ne_zero hcop.2.2.ne_zero
        have := hp.two_le
        nlinarith
      have hnd_p : ¬ p ∣ 2 * h := hnd p hp_mem
      have hnd_d' : ∀ q ∈ d'.primeFactors, ¬ q ∣ 2 * h := fun q hq => by
        apply hnd q
        rw [primeFactors_mul hp.ne_zero hcop.2.2.ne_zero]
        exact mem_union_right _ hq
      have ih_d' := ih d' hd'lt hcop.2.2 hnd_d'
      have hcard_pf : (p * d').primeFactors.card = d'.primeFactors.card + 1 := by
        rw [primeFactors_mul hp.ne_zero hcop.2.2.ne_zero, hp.primeFactors,
          Finset.card_union_of_disjoint]
        · simp [add_comm]
        · rw [disjoint_singleton_left]
          intro hmem
          have hpd' : p ∣ d' := dvd_of_mem_primeFactors hmem
          have := hcop.1.gcd_eq_one
          have h1 : p ∣ Nat.gcd p d' := Nat.dvd_gcd dvd_rfl hpd'
          rw [this] at h1
          exact hp.not_dvd_one h1
      have h2 := card_quad_roots_prime hp hnd_p
      have hprod_card : 2 ^ (p * d').primeFactors.card =
          (((range p).filter fun m => p ∣ m * (m + 2 * h)) ×ˢ
           ((range d').filter fun m => d' ∣ m * (m + 2 * h))).card := by
        rw [Finset.card_product, h2, ih_d', hcard_pf, pow_succ, mul_comm]
      rw [hprod_card]
      -- Bijection between roots mod (p * d') and roots mod p × roots mod d' via CRT
      refine Finset.card_bij (fun m _ => (m % p, m % d')) ?_ ?_ ?_
      · intro m hm
        simp only [mem_filter, mem_range, mem_product] at hm ⊢
        refine ⟨⟨Nat.mod_lt m hp.pos, ?_⟩, ⟨Nat.mod_lt m (Nat.pos_of_ne_zero hcop.2.2.ne_zero), ?_⟩⟩
        · exact dvd_quad_of_modEq (Nat.mod_mod m p) ((dvd_mul_right p d').trans hm.2)
        · exact dvd_quad_of_modEq (Nat.mod_mod m d') ((dvd_mul_left d' p).trans hm.2)
      · intro m1 hm1 m2 hm2 heq
        simp only [Prod.mk.injEq] at heq
        simp only [mem_filter, mem_range] at hm1 hm2
        have hc1 : m1 ≡ m2 [MOD p] := heq.1
        have hc2 : m1 ≡ m2 [MOD d'] := heq.2
        have hc : m1 ≡ m2 [MOD p * d'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop.1).mp ⟨hc1, hc2⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt hm1.1, Nat.mod_eq_of_lt hm2.1] at hc
        exact hc
      · rintro ⟨a, b⟩ hab
        simp only [mem_product, mem_filter, mem_range] at hab
        let crt := Nat.chineseRemainder hcop.1 a b
        let m := crt.val % (p * d')
        have hm_lt : m < p * d' := Nat.mod_lt _ (mul_pos hp.pos (Nat.pos_of_ne_zero hcop.2.2.ne_zero))
        have hmp : m % p = a := by
          have h1 : m ≡ crt.val [MOD p] := Nat.ModEq.of_dvd (dvd_mul_right p d') (Nat.mod_modEq crt.val (p * d'))
          have h2 : m ≡ a [MOD p] := h1.trans crt.property.1
          rw [Nat.ModEq, Nat.mod_eq_of_lt hab.1.1] at h2
          exact h2
        have hmd' : m % d' = b := by
          have h1 : m ≡ crt.val [MOD d'] := Nat.ModEq.of_dvd (dvd_mul_left d' p) (Nat.mod_modEq crt.val (p * d'))
          have h2 : m ≡ b [MOD d'] := h1.trans crt.property.2
          rw [Nat.ModEq, Nat.mod_eq_of_lt hab.2.1] at h2
          exact h2
        refine ⟨m, ?_, Prod.ext hmp hmd'⟩
        simp only [mem_filter, mem_range]
        refine ⟨hm_lt, hcop.1.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
        · exact dvd_quad_of_modEq (hmp.trans (Nat.mod_eq_of_lt hab.1.1).symm) hab.1.2
        · exact dvd_quad_of_modEq (hmd'.trans (Nat.mod_eq_of_lt hab.2.1).symm) hab.2.2

private lemma card_quad_block (h d a : ℕ) (hd : 0 < d) :
    ((Icc (a + 1) (a + d)).filter fun m => d ∣ m * (m + 2 * h)).card =
      ((range d).filter fun m => d ∣ m * (m + 2 * h)).card := by
  refine Finset.card_bij (fun m _ => m % d) ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_Icc, mem_range] at hm ⊢
    exact ⟨Nat.mod_lt m hd, dvd_quad_of_modEq (Nat.mod_mod m d) hm.2⟩
  · intro m1 hm1 m2 hm2 heq
    simp only [mem_filter, mem_Icc] at hm1 hm2
    have hdiff : (m1 : ℤ) % (d : ℤ) = (m2 : ℤ) % (d : ℤ) := by exact_mod_cast heq
    have hlt1 : (a : ℤ) + 1 ≤ (m1 : ℤ) ∧ (m1 : ℤ) ≤ (a : ℤ) + (d : ℤ) := by omega
    have hlt2 : (a : ℤ) + 1 ≤ (m2 : ℤ) ∧ (m2 : ℤ) ≤ (a : ℤ) + (d : ℤ) := by omega
    have hdvd : (d : ℤ) ∣ ((m1 : ℤ) - (m2 : ℤ)) := Int.dvd_iff_emod_eq_zero.mpr (by
      rw [Int.sub_emod, hdiff, sub_self, Int.zero_emod])
    obtain ⟨t, ht⟩ := hdvd
    have ht0 : t = 0 := by nlinarith
    rw [ht0, mul_zero] at ht
    omega
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    -- Unique m in [a+1, a+d] with m % d = r
    let q := (a + d - r) / d
    let m := q * d + r
    have hbounds : a + 1 ≤ m ∧ m ≤ a + d := by
      have h1 : q * d + (a + d - r) % d = a + d - r := by
        rw [mul_comm]; exact Nat.div_add_mod _ _
      have h2 : (a + d - r) % d < d := Nat.mod_lt _ hd
      omega
    have hmod : m % d = r := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
    refine ⟨m, ?_, hmod⟩
    simp only [mem_filter, mem_Icc]
    exact ⟨hbounds, dvd_quad_of_modEq (hmod.trans (Nat.mod_eq_of_lt hr.1).symm) hr.2⟩

private lemma card_quad_mul (h d q : ℕ) (hd : 0 < d) :
    ((Icc 1 (q * d)).filter fun m => d ∣ m * (m + 2 * h)).card =
      q * ((range d).filter fun m => d ∣ m * (m + 2 * h)).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Icc 1 ((q + 1) * d) = Icc 1 (q * d) ∪ Icc (q * d + 1) (q * d + d) := by
      ext m; simp only [mem_Icc, mem_union, Nat.add_mul, one_mul]; omega
    have hdisj : Disjoint (Icc 1 (q * d)) (Icc (q * d + 1) (q * d + d)) := by
      rw [disjoint_left]; intro m hm1 hm2
      simp only [mem_Icc] at hm1 hm2; omega
    rw [hsplit, filter_union, Finset.card_union_of_disjoint (disjoint_filter_filter hdisj),
      ih, card_quad_block h d (q * d) hd, Nat.add_mul, one_mul]

private lemma twinSieve_nu_eq {h z d : ℕ} (hd : d ∣ sieveProd h z) :
    (twinSieve h X z).nu d = ((2 : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by
  have hsq := (sieveProd_squarefree h z).squarefree_of_dvd hd
  have hd0 : d ≠ 0 := hsq.ne_zero
  rw [← BoundingSieve.prod_primeFactors_nu (s := twinSieve h X z) hd]
  have hprod : ∏ p ∈ d.primeFactors, (twinSieve h X z).nu p =
      ∏ p ∈ d.primeFactors, ((2 : ℝ) / (p : ℝ)) := by
    refine prod_congr rfl fun p hp => ?_
    have hpp := prime_of_mem_primeFactors hp
    have hpd := (dvd_of_mem_primeFactors hp).trans hd
    have hmem := (prime_dvd_sieveProd_iff hpp).mp hpd
    exact twinNu_apply_prime hpp (mem_filter.mp hmem).2.2
  rw [hprod, prod_div_distrib, prod_const, ← Nat.cast_prod,
    prod_primeFactors_of_squarefree hsq]

private lemma twinSieve_abs_rem_le (h X z d : ℕ) (hd : d ∣ sieveProd h z) :
    |(twinSieve h X z).rem d| ≤ (2 : ℝ) ^ d.primeFactors.card := by
  have hsq := (sieveProd_squarefree h z).squarefree_of_dvd hd
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hnd : ∀ p ∈ d.primeFactors, ¬ p ∣ 2 * h := fun p hp => by
    have hpp := prime_of_mem_primeFactors hp
    have hmem := (prime_dvd_sieveProd_iff hpp).mp ((dvd_of_mem_primeFactors hp).trans hd)
    exact (mem_filter.mp hmem).2.2
  have hroots := card_quad_roots_sqfree h d hsq hnd
  set q := X / d
  have hq1 : q * d ≤ X := Nat.div_mul_le_self X d
  have hq2 : X ≤ (q + 1) * d := by
    have h := Nat.lt_div_mul_add (a := X) hd_pos
    dsimp only [q]
    rw [Nat.add_mul, one_mul]
    omega
  have hlo : q * 2 ^ d.primeFactors.card ≤
      ((Icc 1 X).filter fun m => d ∣ m * (m + 2 * h)).card := by
    rw [← hroots, ← card_quad_mul h d q hd_pos]
    exact Finset.card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hq1))
  have hhi : ((Icc 1 X).filter fun m => d ∣ m * (m + 2 * h)).card ≤
      (q + 1) * 2 ^ d.primeFactors.card := by
    rw [← hroots, ← card_quad_mul h d (q + 1) hd_pos]
    exact Finset.card_le_card (filter_subset_filter _ (Icc_subset_Icc_right hq2))
  rw [BoundingSieve.rem, twinSieve_multSum, twinSieve_nu_eq hd]
  dsimp only [twinSieve]
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hloR : (q : ℝ) * (2 : ℝ) ^ d.primeFactors.card ≤
      (((Icc 1 X).filter fun m => d ∣ m * (m + 2 * h)).card : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (((Icc 1 X).filter fun m => d ∣ m * (m + 2 * h)).card : ℝ) ≤
      ((q : ℝ) + 1) * (2 : ℝ) ^ d.primeFactors.card := by
    exact_mod_cast hhi
  have hmlo : (q : ℝ) * (2 : ℝ) ^ d.primeFactors.card ≤
      ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (X : ℝ) := by
    have h1 : (q : ℝ) * (d : ℝ) ≤ (X : ℝ) := by exact_mod_cast hq1
    rw [div_mul_eq_mul_div, le_div_iff₀ hdR]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d.primeFactors.card]
  have hmhi : ((2 : ℝ) ^ d.primeFactors.card / (d : ℝ)) * (X : ℝ) ≤
      ((q : ℝ) + 1) * (2 : ℝ) ^ d.primeFactors.card := by
    have h2 : (X : ℝ) ≤ ((q : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hq2
    rw [div_mul_eq_mul_div, div_le_iff₀ hdR]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d.primeFactors.card]
  rw [abs_le]
  constructor <;> linarith

/-! ### Part 3: Optimal Selberg weights, main term `1/S`, error term `≤ z^4` -/

private noncomputable def selbergDenom (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l

private lemma selbergDenom_pos (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    0 < selbergDenom s z := by
  have h1 : 1 ∈ s.prodPrimes.divisors.filter (· ≤ z) := by
    simp only [mem_filter, mem_divisors]
    exact ⟨⟨one_dvd _, s.prodPrimes_ne_zero⟩, hz⟩
  have hterm : 0 < s.selbergTerms 1 := s.selbergTerms_pos (one_dvd _)
  have hle := single_le_sum (f := fun l => s.selbergTerms l)
    (fun l hl => le_of_lt (s.selbergTerms_pos (dvd_of_mem_divisors (mem_filter.mp hl).1))) h1
  dsimp only [selbergDenom]
  linarith

private noncomputable def optWeights (s : BoundingSieve) (z : ℕ) (d : ℕ) : ℝ :=
  if d ≤ z ∧ d ∣ s.prodPrimes then
    ((μ d : ℝ) / (selbergDenom s z * s.nu d)) *
      ∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ d ∣ r), s.selbergTerms r
  else 0

private lemma optWeights_one (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    optWeights s z 1 = 1 := by
  have hS : selbergDenom s z ≠ 0 := (selbergDenom_pos s z hz).ne'
  simp only [optWeights, hz, one_dvd, and_self, ↓reduceIte, ArithmeticFunction.moebius_apply_one,
    Int.cast_one, s.nu_mult.map_one, mul_one, one_div, and_true]
  exact inv_mul_cancel₀ hS

private lemma moebius_sum_between_sqfree {l r : ℕ} (hlr : l ∣ r) (hsq : Squarefree r) :
    ∑ d ∈ r.divisors.filter (fun d => l ∣ d), (μ d : ℝ) =
      if r = l then (μ l : ℝ) else 0 := by
  obtain ⟨k, rfl⟩ := hlr
  have hr0 : l * k ≠ 0 := hsq.ne_zero
  have hl0 : l ≠ 0 := left_ne_zero_of_mul hr0
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hr0
  have hbij : ∑ d ∈ (l * k).divisors.filter (fun d => l ∣ d), (μ d : ℝ) =
      ∑ t ∈ k.divisors, (μ (l * t) : ℝ) := by
    refine sum_bij (fun d _ => d / l) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, mem_divisors] at hd ⊢
      refine ⟨?_, hk0⟩
      obtain ⟨t, rfl⟩ := hd.2
      rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hl0)]
      exact (mul_dvd_mul_iff_left hl0).mp hd.1.1
    · intro d1 hd1 d2 hd2 heq
      simp only [mem_filter] at hd1 hd2
      rw [← Nat.mul_div_cancel' hd1.2, ← Nat.mul_div_cancel' hd2.2, heq]
    · intro t ht
      simp only [mem_divisors] at ht
      refine ⟨l * t, ?_, Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hl0)⟩
      simp only [mem_filter, mem_divisors]
      exact ⟨⟨mul_dvd_mul_left l ht.1, hr0⟩, dvd_mul_right l t⟩
    · intro d hd
      simp only [mem_filter] at hd
      rw [Nat.mul_div_cancel' hd.2]
  rw [hbij]
  have hcop : l.Coprime k := (Nat.squarefree_mul_iff.mp hsq).1
  have hmul : ∀ t ∈ k.divisors, (μ (l * t) : ℝ) = (μ l : ℝ) * (μ t : ℝ) := by
    intro t ht
    have ht_cop : l.Coprime t := hcop.coprime_dvd_right (dvd_of_mem_divisors ht)
    exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime ht_cop
  rw [sum_congr rfl hmul, ← mul_sum]
  have hmz : ∑ t ∈ k.divisors, (μ t : ℤ) = if k = 1 then 1 else 0 := by
    have := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
    exact this
  have hmzR : ∑ t ∈ k.divisors, (μ t : ℝ) = if k = 1 then 1 else 0 := by
    have : ((∑ t ∈ k.divisors, (μ t : ℤ) : ℤ) : ℝ) = ((if k = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) :=
      congrArg Int.cast hmz
    simpa only [Int.cast_sum, apply_ite Int.cast, Int.cast_one, Int.cast_zero] using this
  rw [hmzR]
  by_cases hk1 : k = 1
  · subst hk1; simp
  · have hne : l * k ≠ l := by
      intro heq
      have : l * k = l * 1 := by simpa using heq
      exact hk1 (mul_left_cancel₀ hl0 this)
    simp [hk1, hne]

private lemma mainSum_optWeights (s : BoundingSieve) (z : ℕ) (hz : 1 ≤ z) :
    s.mainSum (BoundingSieve.lambdaSquared (optWeights s z)) = (selbergDenom s z)⁻¹ := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hS_pos : 0 < selbergDenom s z := selbergDenom_pos s z hz
  have hS_ne : selbergDenom s z ≠ 0 := hS_pos.ne'
  have hinner : ∀ l ∈ s.prodPrimes.divisors,
      (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * optWeights s z d else 0) =
        if l ≤ z then (μ l : ℝ) * s.selbergTerms l / selbergDenom s z else 0 := by
    intro l hl
    have hlP : l ∣ s.prodPrimes := dvd_of_mem_divisors hl
    have hstep1 : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * optWeights s z d else 0) =
        (selbergDenom s z)⁻¹ *
          ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ z ∧ l ∣ d),
            ∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ d ∣ r),
              (μ d : ℝ) * s.selbergTerms r := by
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun d hd => ?_
      have hdP : d ∣ s.prodPrimes := dvd_of_mem_divisors hd
      have hdnu : s.nu d ≠ 0 := s.nu_ne_zero hdP
      by_cases hld : l ∣ d
      · by_cases hdz : d ≤ z
        · simp only [hld, hdz, hdP, and_self, ↓reduceIte, optWeights]
          simp_rw [mul_sum]
          refine sum_congr rfl fun r _ => ?_
          field_simp [hdnu, hS_ne]
        · simp [optWeights, hld, hdz]
      · simp [hld]
    rw [hstep1]
    -- Swap sums over d and r
    have hswap :
        (∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ z ∧ l ∣ d),
          ∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ d ∣ r),
            (μ d : ℝ) * s.selbergTerms r) =
        ∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ l ∣ r),
          s.selbergTerms r * ∑ d ∈ r.divisors.filter (fun d => l ∣ d), (μ d : ℝ) := by
      calc
        _ = ∑ d ∈ s.prodPrimes.divisors,
              ∑ r ∈ s.prodPrimes.divisors,
                if (d ≤ z ∧ l ∣ d) ∧ (r ≤ z ∧ d ∣ r) then (μ d : ℝ) * s.selbergTerms r else 0 := by
              rw [sum_filter]
              refine sum_congr rfl fun d _ => ?_
              by_cases hd : d ≤ z ∧ l ∣ d
              · rw [if_pos hd, sum_filter]
                refine sum_congr rfl fun r _ => by simp [hd]
              · rw [if_neg hd]
                symm
                exact sum_eq_zero fun r _ => by simp [hd]
        _ = ∑ r ∈ s.prodPrimes.divisors,
              ∑ d ∈ s.prodPrimes.divisors,
                if (d ≤ z ∧ l ∣ d) ∧ (r ≤ z ∧ d ∣ r) then (μ d : ℝ) * s.selbergTerms r else 0 :=
              sum_comm
        _ = ∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ l ∣ r),
              s.selbergTerms r * ∑ d ∈ r.divisors.filter (fun d => l ∣ d), (μ d : ℝ) := by
              rw [sum_filter]
              refine sum_congr rfl fun r hr => ?_
              have hrP : r ∣ s.prodPrimes := dvd_of_mem_divisors hr
              by_cases hrl : r ≤ z ∧ l ∣ r
              · rw [if_pos hrl, mul_sum, ← sum_filter]
                have hset : s.prodPrimes.divisors.filter (fun d => (d ≤ z ∧ l ∣ d) ∧ (r ≤ z ∧ d ∣ r)) =
                    r.divisors.filter (fun d => l ∣ d) := by
                  ext d
                  simp only [mem_filter, mem_divisors]
                  constructor
                  · rintro ⟨⟨_, _⟩, ⟨_, hld⟩, _, hdr⟩
                    exact ⟨⟨hdr, ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hrP⟩, hld⟩
                  · rintro ⟨⟨hdr, hr0⟩, hld⟩
                    exact ⟨⟨hdr.trans hrP, s.prodPrimes_ne_zero⟩,
                      ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdr).trans hrl.1, hld⟩, hrl.1, hdr⟩
                rw [hset]
                refine sum_congr rfl fun d _ => mul_comm _ _
              · rw [if_neg hrl]
                refine sum_eq_zero fun d _ => ?_
                rw [if_neg fun h => hrl ⟨h.2.1, h.1.2.trans h.2.2⟩]
    rw [hswap]
    have hsimp : ∀ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ l ∣ r),
        s.selbergTerms r * ∑ d ∈ r.divisors.filter (fun d => l ∣ d), (μ d : ℝ) =
          if r = l then s.selbergTerms l * (μ l : ℝ) else 0 := by
      intro r hr
      simp only [mem_filter, mem_divisors] at hr
      rw [moebius_sum_between_sqfree hr.2.2 (s.squarefree_of_dvd_prodPrimes hr.1.1)]
      split_ifs with heq
      · subst heq; rfl
      · ring
    rw [sum_congr rfl hsimp, sum_ite_eq']
    by_cases hlz : l ≤ z
    · have hmem : l ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ l ∣ r) := by
        simp only [mem_filter]
        exact ⟨hl, hlz, dvd_rfl⟩
      rw [if_pos hmem, if_pos hlz]
      ring
    · have hnot : l ∉ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ l ∣ r) := by
        simp [hlz]
      rw [if_neg hnot, if_neg hlz, mul_zero]
  have hmain :
      (∑ l ∈ s.prodPrimes.divisors, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * optWeights s z d else 0) ^ 2) =
      ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l / (selbergDenom s z) ^ 2 := by
    rw [sum_filter]
    refine sum_congr rfl fun l hl => ?_
    rw [hinner l hl]
    split_ifs with hlz
    · have hlP : l ∣ s.prodPrimes := dvd_of_mem_divisors hl
      have hsq := s.squarefree_of_dvd_prodPrimes hlP
      have hμ2 : ((μ l : ℝ)) ^ 2 = 1 := by
        have h1 : (μ l) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        exact_mod_cast h1
      have hgne : s.selbergTerms l ≠ 0 := (s.selbergTerms_pos hlP).ne'
      rw [div_pow, mul_pow, hμ2, one_mul]
      field_simp [hgne, hS_ne]
    · ring
  rw [hmain, ← sum_div, show (∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l) =
      selbergDenom s z from rfl]
  field_simp [hS_ne]

private lemma abs_optWeights_le_one_clean (s : BoundingSieve) (z d : ℕ) (hz : 1 ≤ z) :
    |optWeights s z d| ≤ 1 := by
  by_cases hd : d ≤ z ∧ d ∣ s.prodPrimes
  · rcases hd with ⟨hdz, hdP⟩
    have hS_pos : 0 < selbergDenom s z := selbergDenom_pos s z hz
    have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
    have hsq := s.squarefree_of_dvd_prodPrimes hdP
    have hd0 : d ≠ 0 := hsq.ne_zero
    simp only [optWeights, hdz, hdP, and_self, ↓reduceIte]
    have hμ_abs : |(μ d : ℝ)| = 1 := by
      have : |μ d| = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
      exact_mod_cast this
    have hsum_nn : 0 ≤ ∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ d ∣ r), s.selbergTerms r :=
      sum_nonneg fun r hr =>
        le_of_lt (s.selbergTerms_pos (dvd_of_mem_divisors (mem_filter.mp hr).1))
    rw [abs_mul, abs_div, hμ_abs, abs_of_pos (mul_pos hS_pos hnu_pos), abs_of_nonneg hsum_nn]
    rw [div_mul_eq_mul_div, one_mul, div_le_one (mul_pos hS_pos hnu_pos)]
    have hfact :
        (∑ r ∈ s.prodPrimes.divisors.filter (fun r => r ≤ z ∧ d ∣ r), s.selbergTerms r) =
          s.selbergTerms d *
            ∑ t ∈ s.prodPrimes.divisors.filter (fun t => d * t ≤ z ∧ d.Coprime t),
              s.selbergTerms t := by
      rw [mul_sum]
      refine sum_bij (fun r _ => r / d) ?_ ?_ ?_ ?_
      · intro r hr
        simp only [mem_filter, mem_divisors] at hr ⊢
        obtain ⟨t, rfl⟩ := hr.2.2
        rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hd0)]
        have hcop : d.Coprime t := (Nat.squarefree_mul_iff.mp (s.squarefree_of_dvd_prodPrimes hr.1.1)).1
        exact ⟨⟨(dvd_mul_left t d).trans hr.1.1, s.prodPrimes_ne_zero⟩, hr.2.1, hcop⟩
      · intro r1 hr1 r2 hr2 heq
        simp only [mem_filter] at hr1 hr2
        rw [← Nat.mul_div_cancel' hr1.2.2, ← Nat.mul_div_cancel' hr2.2.2, heq]
      · intro t ht
        simp only [mem_filter, mem_divisors] at ht
        refine ⟨d * t, ?_, Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hd0)⟩
        simp only [mem_filter, mem_divisors]
        exact ⟨⟨ht.2.2.mul_dvd_of_dvd_of_dvd hdP ht.1.1, s.prodPrimes_ne_zero⟩, ht.2.1, dvd_mul_right d t⟩
      · intro r hr
        simp only [mem_filter, mem_divisors] at hr
        obtain ⟨t, rfl⟩ := hr.2.2
        have hcop : d.Coprime t := (Nat.squarefree_mul_iff.mp (s.squarefree_of_dvd_prodPrimes hr.1.1)).1
        rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hd0),
          s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop]
    rw [hfact, ← div_le_iff₀ hnu_pos, mul_div_right_comm, div_eq_mul_inv]
    rw [← s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
    rw [← sum_filter, sum_mul]
    simp_rw [mul_sum]
    rw [← sum_product']
    set E := s.prodPrimes.divisors.filter (fun e => e ∣ d)
    set T := s.prodPrimes.divisors.filter (fun t => d * t ≤ z ∧ d.Coprime t)
    have hmul_eq :
        ∑ p ∈ E ×ˢ T, s.selbergTerms p.1 * s.selbergTerms p.2 =
          ∑ p ∈ E ×ˢ T, s.selbergTerms (p.1 * p.2) := by
      refine sum_congr rfl fun p hp => ?_
      simp only [mem_product, E, T, mem_filter] at hp
      exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime
        (hp.2.2.2.coprime_dvd_left hp.1.2)).symm
    rw [hmul_eq]
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((E ×ˢ T : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      simp only [mem_coe, mem_product, E, T, mem_filter] at hp1 hp2
      have hc1 : p1.1.Coprime p2.2 := hp2.2.2.2.coprime_dvd_left hp1.1.2
      have hc2 : p2.1.Coprime p1.2 := hp1.2.2.2.coprime_dvd_left hp2.1.2
      have h1 : p1.1 ∣ p2.1 := hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p1.1 p1.2)
      have h2 : p2.1 ∣ p1.1 := hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p2.1 p2.2)
      have hf : p1.1 = p2.1 := Nat.dvd_antisymm h1 h2
      have hp10 : p1.1 ≠ 0 := ne_zero_of_dvd_ne_zero hd0 hp1.1.2
      have hs : p1.2 = p2.2 := mul_left_cancel₀ hp10 (hf ▸ heq)
      exact Prod.ext hf hs
    rw [← sum_image (f := s.selbergTerms) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun r hr _ =>
      le_of_lt (s.selbergTerms_pos (dvd_of_mem_divisors (mem_filter.mp hr).1)))
    intro r hr
    simp only [mem_image, mem_product, E, T, mem_filter, mem_divisors] at hr ⊢
    rcases hr with ⟨⟨e, t⟩, ⟨⟨⟨heP, _⟩, hed⟩, ⟨⟨htP, _⟩, hdtz, hcop⟩⟩, rfl⟩
    refine ⟨⟨(hcop.coprime_dvd_left hed).mul_dvd_of_dvd_of_dvd heP htP, s.prodPrimes_ne_zero⟩, ?_⟩
    exact le_trans (Nat.mul_le_mul_right t (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hed)) hdtz
  · simp [optWeights, hd]

private lemma two_pow_primeFactors_le (d : ℕ) (hd : 0 < d) :
    2 ^ d.primeFactors.card ≤ d := by
  have h1 : 2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
  rw [h1]
  calc
    ∏ _p ∈ d.primeFactors, 2 ≤ ∏ p ∈ d.primeFactors, p :=
      prod_le_prod (fun _ _ => by norm_num) fun p hp => (prime_of_mem_primeFactors hp).two_le
    _ ≤ d := by
      have hdvd : (∏ p ∈ d.primeFactors, p) ∣ d := prod_primeFactors_dvd d
      exact Nat.le_of_dvd hd hdvd

private lemma twinSieve_errSum_le (h X z : ℕ) (hz : 1 ≤ z) :
    (twinSieve h X z).errSum (BoundingSieve.lambdaSquared (optWeights (twinSieve h X z) z)) ≤
      (z : ℝ) ^ 4 := by
  set s := twinSieve h X z
  set w := optWeights s z
  have hbound_d : ∀ d ∈ s.prodPrimes.divisors,
      |BoundingSieve.lambdaSquared w d| * |s.rem d| ≤
        ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
          ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            if d = Nat.lcm d1 d2 then (d1 : ℝ) * (d2 : ℝ) else 0 := by
    intro d hd
    have hdP : d ∣ s.prodPrimes := dvd_of_mem_divisors hd
    have hrem : |s.rem d| ≤ (d : ℝ) := by
      have h1 := twinSieve_abs_rem_le h X z d hdP
      have h2 : (2 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by
        exact_mod_cast two_pow_primeFactors_le d (Nat.pos_of_ne_zero (s.squarefree_of_dvd_prodPrimes hdP).ne_zero)
      exact h1.trans h2
    have hl_abs : |BoundingSieve.lambdaSquared w d| ≤
        ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
          ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
      rw [BoundingSieve.lambdaSquared]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hsub : d.divisors ⊆ s.prodPrimes.divisors :=
        divisors_subset_of_dvd s.prodPrimes_ne_zero hdP
      calc
        ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then w d1 * w d2 else 0|
          ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
              |if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| :=
            sum_le_sum fun d1 _ => abs_sum_le_sum_abs _ _
        _ ≤ ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
              ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
                if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
            have hstep1 :
                ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                    |if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| =
                ∑ d1 ∈ d.divisors.filter (· ≤ z), ∑ d2 ∈ d.divisors.filter (· ≤ z),
                    |if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| := by
              rw [sum_filter]
              refine sum_congr rfl fun d1 _ => ?_
              by_cases h1 : d1 ≤ z
              · rw [if_pos h1, sum_filter]
                refine sum_congr rfl fun d2 _ => ?_
                by_cases h2 : d2 ≤ z
                · rw [if_pos h2]
                · rw [if_neg h2]; simp [w, optWeights, h2]
              · rw [if_neg h1]
                refine sum_eq_zero fun d2 _ => ?_
                simp [w, optWeights, h1]
            rw [hstep1]
            refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
              (fun _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) |>.trans' ?_
            refine sum_le_sum fun d1 _ => ?_
            refine (sum_le_sum fun d2 _ => ?_).trans
              (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
                (fun _ _ _ => by split_ifs <;> norm_num))
            split_ifs
            · rw [abs_mul]
              have hw1 := abs_optWeights_le_one_clean s z d1 hz
              have hw2 := abs_optWeights_le_one_clean s z d2 hz
              nlinarith [abs_nonneg (w d1), abs_nonneg (w d2)]
            · simp
    calc
      |BoundingSieve.lambdaSquared w d| * |s.rem d|
        ≤ (∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
              if d = Nat.lcm d1 d2 then (1 : ℝ) else 0) * (d : ℝ) :=
          mul_le_mul hl_abs hrem (abs_nonneg _)
            (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      _ = ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
              if d = Nat.lcm d1 d2 then (d : ℝ) else 0 := by
          simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
      _ ≤ ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
              if d = Nat.lcm d1 d2 then (d1 : ℝ) * (d2 : ℝ) else 0 := by
          refine sum_le_sum fun d1 _ => sum_le_sum fun d2 _ => ?_
          split_ifs with heq
          · subst heq
            have hle : Nat.lcm d1 d2 ≤ d1 * d2 := by
              by_cases h1 : d1 = 0
              · simp [h1]
              · by_cases h2 : d2 = 0
                · simp [h2]
                · exact Nat.le_of_dvd (mul_pos (Nat.pos_of_ne_zero h1) (Nat.pos_of_ne_zero h2))
                    (Nat.lcm_dvd_mul d1 d2)
            exact_mod_cast hle
          · rfl
  calc
    s.errSum (BoundingSieve.lambdaSquared w)
      = ∑ d ∈ s.prodPrimes.divisors, |BoundingSieve.lambdaSquared w d| * |s.rem d| := rfl
    _ ≤ ∑ d ∈ s.prodPrimes.divisors,
          ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
              if d = Nat.lcm d1 d2 then (d1 : ℝ) * (d2 : ℝ) else 0 :=
        sum_le_sum hbound_d
    _ = ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
          ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z),
            ∑ d ∈ s.prodPrimes.divisors,
              if d = Nat.lcm d1 d2 then (d1 : ℝ) * (d2 : ℝ) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun d1 _ => sum_comm
    _ = ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
          ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z), (d1 : ℝ) * (d2 : ℝ) := by
        refine sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => ?_
        have hlcm : Nat.lcm d1 d2 ∈ s.prodPrimes.divisors := by
          rw [mem_divisors]
          exact ⟨Nat.lcm_dvd (dvd_of_mem_divisors (mem_filter.mp hd1).1)
            (dvd_of_mem_divisors (mem_filter.mp hd2).1), s.prodPrimes_ne_zero⟩
        rw [sum_ite_eq' _ _ _]
        exact if_pos hlcm
    _ = (∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), (d : ℝ)) ^ 2 := by
        rw [sq, sum_mul]; simp_rw [mul_sum]
    _ ≤ ((z : ℝ) ^ 2) ^ 2 := by
        have h1 : ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), (d : ℝ) ≤ (z : ℝ) ^ 2 := by
          have hsub : s.prodPrimes.divisors.filter (· ≤ z) ⊆ Icc 1 z := by
            intro d hd
            simp only [mem_filter, mem_divisors, mem_Icc] at hd ⊢
            exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd.1.1), hd.2⟩
          calc
            ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), (d : ℝ)
              ≤ ∑ d ∈ Icc 1 z, (d : ℝ) :=
                sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
            _ ≤ ∑ _d ∈ Icc 1 z, (z : ℝ) :=
                sum_le_sum fun d hd => by exact_mod_cast (mem_Icc.mp hd).2
            _ = (z : ℝ) ^ 2 := by
                simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, sq]
        have hnn : 0 ≤ ∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), (d : ℝ) :=
          sum_nonneg fun _ _ => Nat.cast_nonneg _
        nlinarith
    _ = (z : ℝ) ^ 4 := by ring

/-! ### Part 4: Lower bound on `selbergDenom` via finite divisor-sum identity -/

private lemma finite_geom_deriv_le (p N : ℕ) (hp : 3 ≤ p) :
    ∑ e ∈ Icc 1 N, ((e + 1 : ℕ) : ℝ) / ((p : ℝ) ^ e) ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  -- Exact closed form by induction on N:
  have hid : ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ N *
      (∑ e ∈ Icc 1 N, ((e + 1 : ℕ) : ℝ) / ((p : ℝ) ^ e)) =
      (2 * (p : ℝ) - 1) * (p : ℝ) ^ N - (((N : ℝ) + 2) * (p : ℝ) - ((N : ℝ) + 1)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) from by
        ext x; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp)]
      rw [mul_add, pow_succ (p : ℝ) N]
      have hterm : ((p : ℝ) - 1) ^ 2 * ((p : ℝ) ^ N * (p : ℝ)) *
          (((N + 1 + 1 : ℕ) : ℝ) / ((p : ℝ) ^ N * (p : ℝ))) =
          ((p : ℝ) - 1) ^ 2 * ((N : ℝ) + 2) := by
        have hpn : (p : ℝ) ^ N * (p : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hpn]
        ring
      have hrest : ((p : ℝ) - 1) ^ 2 * ((p : ℝ) ^ N * (p : ℝ)) *
          (∑ e ∈ Icc 1 N, ((e + 1 : ℕ) : ℝ) / ((p : ℝ) ^ e)) =
          (p : ℝ) * (((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ N *
            (∑ e ∈ Icc 1 N, ((e + 1 : ℕ) : ℝ) / ((p : ℝ) ^ e))) := by ring
      rw [hterm, hrest, ih]
      push_cast
      ring
  have hstep1 : ∑ e ∈ Icc 1 N, ((e + 1 : ℕ) : ℝ) / ((p : ℝ) ^ e) ≤
      (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
    have hden : 0 < ((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ N := by positivity
    refine le_of_mul_le_mul_left ?_ hden
    rw [hid]
    have hrem : 0 ≤ ((N : ℝ) + 2) * (p : ℝ) - ((N : ℝ) + 1) := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp
      nlinarith
    have hcancel : (((p : ℝ) - 1) ^ 2 * (p : ℝ) ^ N) * ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2) =
        (2 * (p : ℝ) - 1) * (p : ℝ) ^ N := by
      field_simp [hp1.ne']
    rw [hcancel]
    linarith
  have hstep2 : (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
    rw [div_le_div_iff₀ (by positivity) hp2]
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  exact hstep1.trans hstep2

private lemma twinSieve_selbergTerms_eq {h X z r : ℕ} (hr : r ∣ sieveProd h z) :
    (twinSieve h X z).selbergTerms r = ∏ p ∈ r.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
  rw [BoundingSieve.selbergTerms_apply, ← BoundingSieve.prod_primeFactors_nu (s := twinSieve h X z) hr,
    ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hpp := prime_of_mem_primeFactors hp
  have hpd := (dvd_of_mem_primeFactors hp).trans hr
  have hmem := (prime_dvd_sieveProd_iff hpp).mp hpd
  have hnd := (mem_filter.mp hmem).2.2
  have hp3 : 3 ≤ p := prime_ge_three_of_mem_sievePrimeSet hmem
  rw [show (twinSieve h X z).nu p = twinNu h p from rfl, twinNu_apply_prime hpp hnd]
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hp2 : (p : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  field_simp [hp0, hp2]

private lemma sum_tau_over_rad_le (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    ∑ m ∈ (Icc 1 N).filter (fun m => m.primeFactors = S),
      ((m.divisors.card : ℝ) / (m : ℝ)) ≤
      ∏ p ∈ S, (2 : ℝ) / ((p : ℝ) - 2) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have hset : (Icc 1 N).filter (fun m => m.primeFactors = ∅) ⊆ {1} := by
      intro m hm
      simp only [mem_filter, mem_Icc, mem_singleton] at hm ⊢
      by_contra hne
      have hne' : m.primeFactors.Nonempty := nonempty_primeFactors.mpr (by omega)
      rw [hm.2] at hne'
      exact not_nonempty_empty hne'
    calc
      ∑ m ∈ (Icc 1 N).filter (fun m => m.primeFactors = ∅), ((m.divisors.card : ℝ) / (m : ℝ))
        ≤ ∑ m ∈ ({1} : Finset ℕ), ((m.divisors.card : ℝ) / (m : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hset fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (2 : ℝ) / ((p : ℝ) - 2) := by simp
  | @insert p s hps ih =>
    have hp : p.Prime := (hS p (mem_insert_self p s)).1
    have hp3 : 3 ≤ p := (hS p (mem_insert_self p s)).2
    have hs_ih := ih fun q hq => hS q (mem_insert_of_mem hq)
    rw [prod_insert hps]
    set A := Icc 1 N
    set B := (Icc 1 N).filter (fun m' => m'.primeFactors = s)
    -- Map (e, m') ↦ p^e * m' from A × B onto a superset of `{m ∈ Icc 1 N | m.primeFactors = insert p s}`
    have hsub : (Icc 1 N).filter (fun m => m.primeFactors = insert p s) ⊆
        (A ×ˢ B).image (fun x : ℕ × ℕ => p ^ x.1 * x.2) := by
      intro m hm
      simp only [mem_filter, mem_Icc, mem_image, mem_product, A, B] at hm ⊢
      have hm0 : m ≠ 0 := by omega
      let e := m.factorization p
      let m' := m / p ^ e
      have hp_mem : p ∈ m.primeFactors := by rw [hm.2]; exact mem_insert_self p s
      have he_pos : 1 ≤ e := by
        have := (mem_primeFactors.mp hp_mem).2.1
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      have hdvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      have hmul : p ^ e * m' = m := Nat.mul_div_cancel' hdvd
      have hm'_pos : 1 ≤ m' := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hmul.symm ▸ hm0))
      have hm'_le : m' ≤ N := le_trans (Nat.div_le_self m _) hm.1.2
      have he_le : e ≤ N := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        have h3 : p ^ e ≤ m := Nat.le_of_dvd (by omega) hdvd
        omega
      have hp_ndvd : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp hm0
      have hm'_pf : m'.primeFactors = s := by
        ext q
        constructor
        · intro hq
          have hqm : q ∈ m.primeFactors := by
            rw [← hmul, primeFactors_mul (pow_ne_zero e hp.ne_zero) (by omega)]
            exact mem_union_right _ hq
          rw [hm.2, mem_insert] at hqm
          rcases hqm with rfl | hqs
          · exact absurd (dvd_of_mem_primeFactors hq) hp_ndvd
          · exact hqs
        · intro hqs
          have hqp : q.Prime := (hS q (mem_insert_of_mem hqs)).1
          have hqne : q ≠ p := fun heq => hps (heq ▸ hqs)
          have hqm : q ∈ m.primeFactors := by
            rw [hm.2]; exact mem_insert_of_mem hqs
          have hqd : q ∣ p ^ e * m' := hmul.symm ▸ dvd_of_mem_primeFactors hqm
          have hcop : q.Coprime (p ^ e) := ((coprime_primes hqp hp).mpr hqne).pow_right e
          exact mem_primeFactors.mpr ⟨hqp, hcop.dvd_of_dvd_mul_left hqd, by omega⟩
      exact ⟨(e, m'), ⟨⟨he_pos, he_le⟩, ⟨⟨hm'_pos, hm'_le⟩, hm'_pf⟩⟩, hmul⟩
    -- Notice: for (e, m') ∈ A × B, `p ∤ m'`, so `p^e` and `m'` are coprime, hence `τ(p^e * m') = (e+1)*τ(m')`!
    have hcop_all : ∀ x ∈ A ×ˢ B, (p ^ x.1).Coprime x.2 := by
      rintro ⟨e, m'⟩ hx
      simp only [mem_product, A, B, mem_filter, mem_Icc] at hx
      refine Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr fun hdvd => ?_)
      have hpm : p ∈ m'.primeFactors := mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩
      rw [hx.2.2] at hpm
      exact hps hpm
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    calc
      ∑ m ∈ (Icc 1 N).filter (fun m => m.primeFactors = insert p s),
          ((m.divisors.card : ℝ) / (m : ℝ))
        ≤ ∑ m ∈ (A ×ˢ B).image (fun x : ℕ × ℕ => p ^ x.1 * x.2),
            ((m.divisors.card : ℝ) / (m : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ x ∈ A ×ˢ B, (((p ^ x.1 * x.2).divisors.card : ℝ) / ((p ^ x.1 * x.2 : ℕ) : ℝ)) :=
          sum_image_le_of_nonneg fun _ _ => by positivity
      _ = ∑ x ∈ A ×ˢ B, (((x.1 + 1 : ℕ) : ℝ) / (p : ℝ) ^ x.1) *
            ((x.2.divisors.card : ℝ) / (x.2 : ℝ)) := by
          refine sum_congr rfl fun x hx => ?_
          have hc := hcop_all x hx
          have hdiv : (p ^ x.1 * x.2).divisors.card = (x.1 + 1) * x.2.divisors.card := by
            rw [hc.card_divisors_mul, divisors_prime_pow hp, Finset.card_map, Finset.card_range]
          rw [hdiv]
          push_cast
          ring
      _ = (∑ e ∈ A, ((e + 1 : ℕ) : ℝ) / (p : ℝ) ^ e) *
            (∑ m' ∈ B, ((m'.divisors.card : ℝ) / (m' : ℝ))) := by
          rw [sum_product, sum_mul]
          refine sum_congr rfl fun e _ => ?_
          dsimp only
          rw [← mul_sum]
      _ ≤ ((2 : ℝ) / ((p : ℝ) - 2)) * ∏ q ∈ s, (2 : ℝ) / ((q : ℝ) - 2) := by
          refine mul_le_mul (finite_geom_deriv_le p N hp3) hs_ih
            (sum_nonneg fun _ _ => by positivity)
            (div_nonneg (by norm_num) (by linarith))

private lemma harmonic_coprime_lower (h M : ℕ) (hh : 1 ≤ h) :
    (1 / (2 * (h : ℝ))) * Real.log ((((M - 1) / (2 * h) : ℕ) : ℝ) + 1) ≤
      ∑ a ∈ (Icc 1 M).filter (fun a => a.Coprime (2 * h)), (1 : ℝ) / (a : ℝ) := by
  set K := (M - 1) / (2 * h)
  -- Harmonic sum lower bound: ∑_{k < K} 1/(k+1) ≥ log(K + 1)
  have hharm : Real.log ((K : ℝ) + 1) ≤ ∑ k ∈ range K, (1 : ℝ) / ((k : ℝ) + 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ]
      have hpos1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
      have hlog : Real.log (((K + 1 : ℕ) : ℝ) + 1) - Real.log ((K : ℝ) + 1) ≤
          (1 : ℝ) / ((K : ℝ) + 1) := by
        have heq : (((K + 1 : ℕ) : ℝ) + 1) / ((K : ℝ) + 1) = 1 + 1 / ((K : ℝ) + 1) := by
          push_cast; field_simp [hpos1.ne']
        rw [← log_div (by push_cast; linarith) hpos1.ne', heq]
        have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((K : ℝ) + 1) by positivity)
        linarith
      linarith
  have h2h : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  -- Embed k ∈ range K ↦ 2*h*k + 1 ∈ (Icc 1 M).filter (Coprime (2*h))
  have hinj : Set.InjOn (fun k : ℕ => 2 * h * k + 1) (range K : Set ℕ) := by
    intro a _ b _ heq
    dsimp only at heq
    have h2h0 : 2 * h ≠ 0 := by omega
    exact mul_left_cancel₀ h2h0 (by omega)
  have hsub : (range K).image (fun k => 2 * h * k + 1) ⊆
      (Icc 1 M).filter (fun a => a.Coprime (2 * h)) := by
    intro a ha
    simp only [mem_image, mem_range, mem_filter, mem_Icc] at ha ⊢
    rcases ha with ⟨k, hk, rfl⟩
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : (K : ℕ) * (2 * h) ≤ M - 1 := Nat.div_mul_le_self (M - 1) (2 * h)
      have h2 : k + 1 ≤ K := hk
      have h3 : 2 * h * k + 1 ≤ K * (2 * h) := by nlinarith
      by_cases hM : M = 0
      · subst hM; simp [K] at hk
      · omega
    · rw [coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd (2 * h * k + 1) (2 * h) ∣ 2 * h * k + 1 := Nat.gcd_dvd_left _ _
      have hd2 : Nat.gcd (2 * h * k + 1) (2 * h) ∣ 2 * h * k :=
        (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)
      have hd3 : Nat.gcd (2 * h * k + 1) (2 * h) ∣ 1 := (Nat.dvd_add_right hd2).mp hd1
      exact Nat.eq_one_of_dvd_one hd3
  calc
    (1 / (2 * (h : ℝ))) * Real.log ((K : ℝ) + 1)
      ≤ (1 / (2 * (h : ℝ))) * ∑ k ∈ range K, (1 : ℝ) / ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = ∑ k ∈ range K, (1 : ℝ) / (2 * (h : ℝ) * ((k : ℝ) + 1)) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        field_simp [h2h.ne', hk1.ne']
    _ ≤ ∑ k ∈ range K, (1 : ℝ) / ((2 * h * k + 1 : ℕ) : ℝ) := by
        refine sum_le_sum fun k _ => ?_
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        have : (1 : ℝ) ≤ 2 * (h : ℝ) := by
          have : (1 : ℝ) ≤ h := by exact_mod_cast hh
          linarith
        linarith
    _ = ∑ a ∈ (range K).image (fun k => 2 * h * k + 1), (1 : ℝ) / (a : ℝ) :=
        (sum_image (f := fun a : ℕ => (1 : ℝ) / (a : ℝ)) hinj).symm
    _ ≤ ∑ a ∈ (Icc 1 M).filter (fun a => a.Coprime (2 * h)), (1 : ℝ) / (a : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

private lemma selbergDenom_ge_log_sq (h X z : ℕ) (hh : 1 ≤ h) :
    ((1 / (2 * (h : ℝ))) * Real.log ((((Nat.sqrt z - 1) / (2 * h) : ℕ) : ℝ) + 1)) ^ 2 ≤
      selbergDenom (twinSieve h X z) z := by
  set M := Nat.sqrt z
  set A := (Icc 1 M).filter (fun a => a.Coprime (2 * h))
  set GoodM := (Icc 1 z).filter (fun m => m.Coprime (2 * h))
  -- Step 1: (∑_{a ∈ A} 1/a)^2 ≤ ∑_{m ∈ GoodM} τ(m)/m
  have h1 : (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ 2 ≤
      ∑ m ∈ GoodM, ((m.divisors.card : ℝ) / (m : ℝ)) := by
    rw [sq, sum_mul]
    simp_rw [mul_sum]
    rw [← sum_product']
    have hfiber :
        ∑ p ∈ A ×ˢ A, ((1 : ℝ) / (p.1 : ℝ)) * ((1 : ℝ) / (p.2 : ℝ)) =
          ∑ m ∈ GoodM, ∑ p ∈ (A ×ˢ A).filter (fun p => p.1 * p.2 = m), (1 : ℝ) / (m : ℝ) := by
      rw [← sum_fiberwise_of_maps_to (s := A ×ˢ A) (t := GoodM) (g := fun p => p.1 * p.2)]
      · refine sum_congr rfl fun m _ => sum_congr rfl fun p hp => ?_
        have hpm := (mem_filter.mp hp).2
        rw [← hpm]; push_cast; ring
      · rintro ⟨a, b⟩ hab
        simp only [mem_product, A, GoodM, mem_filter, mem_Icc] at hab ⊢
        refine ⟨⟨Nat.mul_pos hab.1.1.1 hab.2.1.1, ?_⟩, hab.1.2.mul_left hab.2.2⟩
        exact le_trans (Nat.mul_le_mul hab.1.1.2 hab.2.1.2) (Nat.sqrt_le z)
    rw [hfiber]
    refine sum_le_sum fun m hm => ?_
    rw [sum_const, nsmul_eq_mul, mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
    have hcard : ((A ×ˢ A).filter (fun p => p.1 * p.2 = m)).card ≤ m.divisors.card := by
      have hinj : Set.InjOn Prod.fst (((A ×ˢ A).filter (fun p => p.1 * p.2 = m)) : Set (ℕ × ℕ)) := by
        intro p1 hp1 p2 hp2 heq
        simp only [mem_coe, mem_filter, mem_product, A, mem_Icc] at hp1 hp2
        have h10 : p1.1 ≠ 0 := by omega
        have hs : p1.2 = p2.2 := mul_left_cancel₀ h10 (by rw [hp1.2, ← hp2.2, heq])
        exact Prod.ext heq hs
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun a ha => ?_
      simp only [mem_image, mem_filter, mem_product, A, mem_Icc,
        mem_divisors] at ha ⊢
      rcases ha with ⟨⟨a', b'⟩, ⟨⟨⟨⟨ha1, _⟩, _⟩, ⟨⟨hb1, _⟩, _⟩⟩, hmul⟩, rfl⟩
      exact ⟨⟨b', hmul.symm⟩, by nlinarith⟩
    exact_mod_cast hcard
  -- Step 2: Fiber GoodM by rad(m) ∈ (sieveProd h z).divisors.filter (· ≤ z)
  have h2 : ∑ m ∈ GoodM, ((m.divisors.card : ℝ) / (m : ℝ)) ≤
      selbergDenom (twinSieve h X z) z := by
    let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
    have hmaps : ∀ m ∈ GoodM, rad m ∈ (sieveProd h z).divisors.filter (· ≤ z) := by
      intro m hm
      simp only [GoodM, mem_filter, mem_Icc, mem_divisors] at hm ⊢
      have hm0 : m ≠ 0 := by omega
      have hrad_le : rad m ≤ m := Nat.le_of_dvd (by omega) (prod_primeFactors_dvd m)
      have hrad_dvd : rad m ∣ sieveProd h z := by
        rw [sieveProd]
        refine prod_dvd_prod_of_subset m.primeFactors (sievePrimeSet h z) id ?_
        intro p hp
        have hpp := prime_of_mem_primeFactors hp
        have hpm := dvd_of_mem_primeFactors hp
        simp only [sievePrimeSet, mem_filter, mem_Icc]
        refine ⟨⟨hpp.one_le, (Nat.le_of_dvd (by omega) hpm).trans hm.1.2⟩, hpp, fun hpd => ?_⟩
        have h1 : p ∣ Nat.gcd m (2 * h) := Nat.dvd_gcd hpm hpd
        rw [hm.2.gcd_eq_one] at h1
        exact hpp.not_dvd_one h1
      exact ⟨⟨hrad_dvd, (sieveProd_squarefree h z).ne_zero⟩, hrad_le.trans hm.1.2⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun r hr => ?_
    have hrP : r ∣ sieveProd h z := dvd_of_mem_divisors (mem_filter.mp hr).1
    have hsq := (sieveProd_squarefree h z).squarefree_of_dvd hrP
    have hsub : GoodM.filter (fun m => rad m = r) ⊆
        (Icc 1 z).filter (fun m => m.primeFactors = r.primeFactors) := by
      intro m hm
      simp only [GoodM, mem_filter, mem_Icc] at hm ⊢
      refine ⟨hm.1.1, ?_⟩
      rw [← hm.2]
      symm
      -- primeFactors (∏ p ∈ m.primeFactors, p) = m.primeFactors
      ext q
      rw [mem_primeFactors]
      constructor
      · rintro ⟨hq, hdvd, _⟩
        rw [Prime.dvd_finsetProd_iff hq.prime] at hdvd
        rcases hdvd with ⟨p, hp, hqp⟩
        have := (prime_dvd_prime_iff_eq hq (prime_of_mem_primeFactors hp)).mp hqp
        rwa [this]
      · intro hq
        have hqp := prime_of_mem_primeFactors hq
        refine ⟨hqp, dvd_prod_of_mem _ hq, ?_⟩
        exact (squarefree_prod_primes _ (fun p hp => prime_of_mem_primeFactors hp)).ne_zero
    calc
      ∑ m ∈ GoodM.filter (fun m => rad m = r), ((m.divisors.card : ℝ) / (m : ℝ))
        ≤ ∑ m ∈ (Icc 1 z).filter (fun m => m.primeFactors = r.primeFactors),
            ((m.divisors.card : ℝ) / (m : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∏ p ∈ r.primeFactors, (2 : ℝ) / ((p : ℝ) - 2) := by
          refine sum_tau_over_rad_le z r.primeFactors fun p hp => ?_
          have hpp := prime_of_mem_primeFactors hp
          have hmem := (prime_dvd_sieveProd_iff hpp).mp ((dvd_of_mem_primeFactors hp).trans hrP)
          exact ⟨hpp, prime_ge_three_of_mem_sievePrimeSet hmem⟩
      _ = (twinSieve h X z).selbergTerms r := (twinSieve_selbergTerms_eq hrP).symm
  have h0 := harmonic_coprime_lower h M hh
  have hlog_nn : 0 ≤ (1 / (2 * (h : ℝ))) * Real.log ((((M - 1) / (2 * h) : ℕ) : ℝ) + 1) := by
    apply mul_nonneg (by positivity)
    exact log_nonneg (by
      have : (0 : ℝ) ≤ (((M - 1) / (2 * h) : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith)
  exact (pow_le_pow_left₀ hlog_nn h0 2).trans (h1.trans h2)

private lemma twin_count_le_sifted (h X z : ℕ) :
    (((Icc 1 X).filter fun m => m.Prime ∧ (m + 2 * h).Prime).card : ℝ) ≤
      (z : ℝ) + (twinSieve h X z).siftedSum := by
  have hsplit : ((Icc 1 X).filter fun m => m.Prime ∧ (m + 2 * h).Prime) ⊆
      Icc 1 z ∪ ((Icc 1 X).filter fun m => (sieveProd h z).Coprime (m * (m + 2 * h))) := by
    intro m hm
    simp only [mem_filter, mem_Icc, mem_union] at hm ⊢
    by_cases hmz : m ≤ z
    · exact Or.inl ⟨hm.1.1, hmz⟩
    · right
      refine ⟨hm.1, ?_⟩
      refine Nat.Coprime.symm (Nat.Coprime.mul_left ?_ ?_)
      · exact (hm.2.1.coprime_iff_not_dvd).mpr fun hdvd => by
          have hmem := (prime_dvd_sieveProd_iff hm.2.1).mp hdvd
          have := (mem_Icc.mp (mem_filter.mp hmem).1).2
          omega
      · exact (hm.2.2.coprime_iff_not_dvd).mpr fun hdvd => by
          have hmem := (prime_dvd_sieveProd_iff hm.2.2).mp hdvd
          have := (mem_Icc.mp (mem_filter.mp hmem).1).2
          omega
  have hsifted : (twinSieve h X z).siftedSum =
      (((Icc 1 X).filter fun m => (sieveProd h z).Coprime (m * (m + 2 * h))).card : ℝ) := by
    change ∑ d ∈ (Icc 1 X).image (fun m => m * (m + 2 * h)),
      (if (sieveProd h z).Coprime d then (1 : ℝ) else 0) = _
    rw [sum_boole, filter_image, Finset.card_image_of_injective _ (twin_inj h)]
  rw [hsifted]
  have hcard := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
  have hcardR : (((Icc 1 X).filter fun m => m.Prime ∧ (m + 2 * h).Prime).card : ℝ) ≤
      ((Icc 1 z).card : ℝ) +
        (((Icc 1 X).filter fun m => (sieveProd h z).Coprime (m * (m + 2 * h))).card : ℝ) := by
    exact_mod_cast hcard
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcardR

private lemma twin_sieve_asymptotic (h : ℕ) (hh : 1 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      (((Icc 1 X).filter fun m => m.Prime ∧ (m + 2 * h).Prime).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  -- Use z = ⌊X^(1/5)⌋₊; then z^4 ≤ X^(4/5) = o(X/(log X)^2) and log((√z-1)/(2h)+1) ≥ (1/20) log X.
  have hlog_o : (fun x : ℝ => (Real.log x) ^ 2) =o[atTop] (fun x : ℝ => x ^ ((1 : ℝ) / 5)) := by
    simpa [rpow_two] using isLittleO_log_rpow_rpow_atTop (2 : ℝ) (show (0 : ℝ) < 1 / 5 by norm_num)
  have hev_err : ∀ᶠ X : ℕ in atTop, (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) ^ ((1 : ℝ) / 5) := by
    have h2 : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [h2.eventually (hlog_o.bound (show (0 : ℝ) < 1 by norm_num)),
      eventually_ge_atTop 2] with X hX hX2
    rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg X) _), one_mul] at hX
    exact hX
  have hev_z : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) ^ ((1 : ℝ) / 20) ≤ ((((Nat.sqrt ⌊(X : ℝ) ^ ((1 : ℝ) / 5)⌋₊ - 1) / (2 * h) : ℕ) : ℝ) + 1) := by
    have hgrow : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 20)) atTop atTop :=
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hgrow.eventually (eventually_ge_atTop (4 * (2 * (h : ℝ)) + 4)),
      eventually_ge_atTop 100] with X hX hX100
    set x : ℝ := (X : ℝ)
    set t : ℝ := x ^ ((1 : ℝ) / 20)
    have ht_ge : 4 * (2 * (h : ℝ)) + 4 ≤ t := hX
    have hx_pos : 0 < x := by positivity
    have ht_pos : 0 < t := by positivity
    have hx15 : x ^ ((1 : ℝ) / 5) = t ^ 4 := by
      rw [show t = x ^ ((1 : ℝ) / 20) from rfl, ← rpow_natCast, ← rpow_mul hx_pos.le]
      norm_num
    set z := ⌊x ^ ((1 : ℝ) / 5)⌋₊
    have hz_ge : t ^ 4 - 1 ≤ (z : ℝ) := by
      rw [← hx15]; exact (Nat.sub_one_lt_floor _).le
    have hdiv_ge : t ≤ ((((Nat.sqrt z - 1) / (2 * h) : ℕ) : ℝ) + 1) := by
      have h2h : (0 : ℝ) < 2 * (h : ℝ) := by positivity
      have ht4 : 4 ≤ t := by
        have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        linarith
      have hK : (Nat.sqrt z : ℝ) - 1 - 2 * (h : ℝ) ≤ (2 * (h : ℝ)) * (((Nat.sqrt z - 1) / (2 * h) : ℕ) : ℝ) := by
        have hdm : (2 * h) * ((Nat.sqrt z - 1) / (2 * h)) + ((Nat.sqrt z - 1) % (2 * h)) = Nat.sqrt z - 1 :=
          Nat.div_add_mod _ _
        have hmod : (Nat.sqrt z - 1) % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
        have hsqrt1 : 1 ≤ Nat.sqrt z := by
          have hz1_nat : 1 ≤ z := by
            have hge1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 5) := by
              rw [hx15]
              have ht2 : 16 ≤ t ^ 2 := by nlinarith
              have ht4' : 256 ≤ t ^ 4 := by nlinarith
              linarith
            exact (Nat.one_le_floor_iff _).mpr hge1
          exact Nat.sqrt_pos.mpr hz1_nat
        have hle1 : Nat.sqrt z - 1 ≤ (2 * h) * ((Nat.sqrt z - 1) / (2 * h)) + 2 * h := by omega
        have hleR : ((Nat.sqrt z : ℝ) - 1) ≤
            (2 * (h : ℝ)) * (((Nat.sqrt z - 1) / (2 * h) : ℕ) : ℝ) + 2 * (h : ℝ) := by
          have hcast : ((Nat.sqrt z - 1 : ℕ) : ℝ) = (Nat.sqrt z : ℝ) - 1 := by
            rw [Nat.cast_sub hsqrt1, Nat.cast_one]
          rw [← hcast]
          exact_mod_cast hle1
        linarith
      have hsq_bound : (2 * (h : ℝ) * t + 2) ^ 2 ≤ t ^ 4 - 1 := by
        have h1 : 2 * (h : ℝ) ≤ t / 4 - 1 := by linarith
        have h2 : 2 * (h : ℝ) * t + 2 ≤ t ^ 2 / 2 := by nlinarith
        have hnn : 0 ≤ 2 * (h : ℝ) * t + 2 := by positivity
        have h3 : (2 * (h : ℝ) * t + 2) ^ 2 ≤ (t ^ 2 / 2) ^ 2 := by nlinarith
        have h4 : (t ^ 2 / 2) ^ 2 = t ^ 4 / 4 := by ring
        have h5 : 1 ≤ 3 * t ^ 4 / 4 := by
          have ht2 : 16 ≤ t ^ 2 := by nlinarith
          have ht4' : 256 ≤ t ^ 4 := by nlinarith
          linarith
        linarith
      have hsqrt_big : 2 * (h : ℝ) * t + 1 ≤ (Nat.sqrt z : ℝ) := by
        have hlt_nat : z < (Nat.sqrt z + 1) * (Nat.sqrt z + 1) := by
          simpa [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt z
        have hlt : (z : ℝ) < ((Nat.sqrt z : ℝ) + 1) ^ 2 := by
          have hcast : (z : ℝ) < (((Nat.sqrt z + 1) * (Nat.sqrt z + 1) : ℕ) : ℝ) := by
            exact_mod_cast hlt_nat
          push_cast at hcast
          linarith [show ((Nat.sqrt z : ℝ) + 1) ^ 2 = ((Nat.sqrt z : ℝ) + 1) * ((Nat.sqrt z : ℝ) + 1) by ring]
        have h1 : (2 * (h : ℝ) * t + 2) ^ 2 < ((Nat.sqrt z : ℝ) + 1) ^ 2 :=
          lt_of_le_of_lt (hsq_bound.trans hz_ge) hlt
        nlinarith
      nlinarith
    exact hdiv_ge
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (hev_err.and (hev_z.and (eventually_ge_atTop 100)))
  refine ⟨1600 * (h : ℝ) ^ 2 + 2, by positivity, X0, fun X hX => ?_⟩
  rcases hX0 X hX with ⟨herr_log, hlog_arg, hX100⟩
  set x : ℝ := (X : ℝ)
  set z := ⌊x ^ ((1 : ℝ) / 5)⌋₊
  have hx1 : (1 : ℝ) < x := by
    have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
    linarith
  have hlogx_pos : 0 < Real.log x := log_pos hx1
  have hz_pos : 1 ≤ z := (Nat.one_le_floor_iff _).mpr (one_le_rpow hx1.le (by norm_num))
  have hz_le : (z : ℝ) ≤ x ^ ((1 : ℝ) / 5) := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg X) _)
  -- Step A: Apply Selberg sieve bound
  set s := twinSieve h X z
  set w := optWeights s z
  have hsift : s.siftedSum ≤ x * (selbergDenom s z)⁻¹ + (z : ℝ) ^ 4 := by
    have h1 := s.siftedSum_le_mainSum_errSum_of_upperMoebius (BoundingSieve.lambdaSquared w)
      (BoundingSieve.upperMoebius_lambdaSquared w (optWeights_one s z hz_pos))
    rw [mainSum_optWeights s z hz_pos] at h1
    have h2 := twinSieve_errSum_le h X z hz_pos
    have htm : s.totalMass = x := rfl
    rw [htm] at h1
    linarith
  -- Step B: Lower bound selbergDenom s z ≥ ((log x) / (40 * h))^2
  have hS_lb : (Real.log x / (40 * (h : ℝ))) ^ 2 ≤ selbergDenom s z := by
    have hlog_le : Real.log x / 20 ≤ Real.log ((((Nat.sqrt z - 1) / (2 * h) : ℕ) : ℝ) + 1) := by
      have h1 := log_le_log (rpow_pos_of_pos (by positivity) _) hlog_arg
      rw [log_rpow (by positivity)] at h1
      linarith
    have hmul : Real.log x / (40 * (h : ℝ)) ≤
        (1 / (2 * (h : ℝ))) * Real.log ((((Nat.sqrt z - 1) / (2 * h) : ℕ) : ℝ) + 1) := by
      have h2h : (0 : ℝ) < 2 * (h : ℝ) := by positivity
      have : Real.log x / (40 * (h : ℝ)) = (1 / (2 * (h : ℝ))) * (Real.log x / 20) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
    exact (pow_le_pow_left₀ (by positivity) hmul 2).trans (selbergDenom_ge_log_sq h X z hh)
  have hmain_ub : x * (selbergDenom s z)⁻¹ ≤ 1600 * (h : ℝ) ^ 2 * x / (Real.log x) ^ 2 := by
    have hlb_pos : 0 < (Real.log x / (40 * (h : ℝ))) ^ 2 := by positivity
    have hinv : (selbergDenom s z)⁻¹ ≤ ((Real.log x / (40 * (h : ℝ))) ^ 2)⁻¹ :=
      inv_anti₀ hlb_pos hS_lb
    have heq : x * ((Real.log x / (40 * (h : ℝ))) ^ 2)⁻¹ =
        1600 * (h : ℝ) ^ 2 * x / (Real.log x) ^ 2 := by
      field_simp [hlogx_pos.ne']
      ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg X)
  have herr_ub : (z : ℝ) + (z : ℝ) ^ 4 ≤ 2 * x / (Real.log x) ^ 2 := by
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_pos
    have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
      calc
        (z : ℝ) = (z : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (z : ℝ) ^ 4 := pow_le_pow_right₀ hz1 (by norm_num)
    have hx_nn : 0 ≤ x := Nat.cast_nonneg X
    have hz4 : (z : ℝ) ^ 4 ≤ x ^ ((4 : ℝ) / 5) := by
      calc
        (z : ℝ) ^ 4 ≤ (x ^ ((1 : ℝ) / 5)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le 4
        _ = x ^ ((4 : ℝ) / 5) := by
          rw [← rpow_natCast, ← rpow_mul hx_nn]; norm_num
    have hx45 : x ^ ((4 : ℝ) / 5) ≤ x / (Real.log x) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlogx_pos)]
      calc
        x ^ ((4 : ℝ) / 5) * (Real.log x) ^ 2 ≤ x ^ ((4 : ℝ) / 5) * x ^ ((1 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_left herr_log (rpow_nonneg hx_nn _)
        _ = x := by
          rw [← rpow_add (by positivity)]; norm_num
    have h2x : 2 * x / (Real.log x) ^ 2 = x / (Real.log x) ^ 2 + x / (Real.log x) ^ 2 := by ring
    linarith
  have hcnt := twin_count_le_sifted h X z
  have hcomb : (z : ℝ) + (x * (selbergDenom s z)⁻¹ + (z : ℝ) ^ 4) ≤
      (1600 * (h : ℝ) ^ 2 + 2) * x / (Real.log x) ^ 2 := by
    have heq : (1600 * (h : ℝ) ^ 2 + 2) * x / (Real.log x) ^ 2 =
        1600 * (h : ℝ) ^ 2 * x / (Real.log x) ^ 2 + 2 * x / (Real.log x) ^ 2 := by ring
    rw [heq]
    linarith
  linarith

/-! ### Part 5: Combining Chebyshev + Selberg to prove `|a(n)|^(1/n) → ∞` -/

private lemma small_gaps_asymptotic (H : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
      (((Icc 1 X).filter fun m =>
          m.Prime ∧ ∃ h ∈ Icc 1 H, (m + 2 * h).Prime).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  induction H with
  | zero =>
    refine ⟨1, one_pos, 2, fun X hX => ?_⟩
    have hlog_pos : 0 < Real.log (X : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < X))
    simp only [Icc_eq_empty (by decide : ¬ 1 ≤ 0), notMem_empty, false_and,
      exists_false, and_false, filter_false, Finset.card_empty, Nat.cast_zero]
    positivity
  | succ H ih =>
    rcases ih with ⟨C1, hC1, X1, hX1⟩
    rcases twin_sieve_asymptotic (H + 1) (by omega) with ⟨C2, hC2, X2, hX2⟩
    refine ⟨C1 + C2, by positivity, max X1 X2, fun X hX => ?_⟩
    have hsub :
        ((Icc 1 X).filter fun m =>
            m.Prime ∧ ∃ h ∈ Icc 1 (H + 1), (m + 2 * h).Prime) ⊆
        ((Icc 1 X).filter fun m =>
            m.Prime ∧ ∃ h ∈ Icc 1 H, (m + 2 * h).Prime) ∪
        ((Icc 1 X).filter fun m => m.Prime ∧ (m + 2 * (H + 1)).Prime) := by
      intro m hm
      simp only [mem_filter, mem_Icc, mem_union] at hm ⊢
      rcases hm with ⟨hmI, hmp, h, ⟨hh1, hh2⟩, hhp⟩
      by_cases hle : h ≤ H
      · exact Or.inl ⟨hmI, hmp, h, ⟨hh1, hle⟩, hhp⟩
      · have heq : h = H + 1 := by omega
        subst heq
        exact Or.inr ⟨hmI, hmp, hhp⟩
    have hcard :
        (((Icc 1 X).filter fun m =>
            m.Prime ∧ ∃ h ∈ Icc 1 (H + 1), (m + 2 * h).Prime).card : ℝ) ≤
        (((Icc 1 X).filter fun m =>
            m.Prime ∧ ∃ h ∈ Icc 1 H, (m + 2 * h).Prime).card : ℝ) +
        (((Icc 1 X).filter fun m => m.Prime ∧ (m + 2 * (H + 1)).Prime).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hb1 := hX1 X (le_trans (le_max_left _ _) hX)
    have hb2 := hX2 X (le_trans (le_max_right _ _) hX)
    have heq : (C1 + C2) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        C1 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 + C2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring
    rw [heq]
    linarith

private lemma primeCounting_nth_eq (n : ℕ) (hn : 1 ≤ n) :
    primeCounting (nth Nat.Prime (n - 1)) = n := by
  have h1 : primeCounting' (nth Nat.Prime (n - 1)) = n - 1 :=
    primeCounting'_nth_eq (n - 1)
  have h2 : primeCounting (nth Nat.Prime (n - 1)) =
      primeCounting' (nth Nat.Prime (n - 1) + 1) := rfl
  have hp : (nth Nat.Prime (n - 1)).Prime := nth_mem_of_infinite infinite_setOfPred_prime _
  rw [h2, primeCounting', Nat.count_succ, if_pos hp, ← primeCounting', h1]
  omega

private lemma part2 :
    Filter.Tendsto (fun n : ℕ => |(OMA.S_oeis_a187011.a n : ℝ)| ^ (1 / (n : ℝ)))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  set M' : ℝ := max M 2
  have hM'_ge2 : 2 ≤ M' := le_max_right M 2
  have hM_le : M ≤ M' := le_max_left M 2
  set H : ℕ := Nat.ceil (M' ^ 2)
  set B : ℕ := 2 * H
  have hB_ge : M' ^ 2 ≤ (B : ℝ) := by
    have : M' ^ 2 ≤ (H : ℝ) := Nat.le_ceil _
    have hnn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    push_cast [B]
    linarith
  rcases small_gaps_asymptotic H with ⟨C, hC_pos, X0, hX0⟩
  -- Need log X large enough so:
  -- (1) X * log 2 - log (X + 1) ≥ (X / 2) * log 2 ≥ X / 4 (Chebyshev pi_ge: n ≥ X / (4 * log X))
  -- (2) 1 + C * X / (log X)^2 ≤ (X / (4 * log X)) / 3 = X / (12 * log X)
  have hev_log : ∀ᶠ X : ℕ in atTop,
      (X : ℝ) / 4 ≤ (X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1) ∧
      1 + C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) / (12 * Real.log (X : ℝ)) := by
    have hlog_tend : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hdiv_tend : Tendsto (fun X : ℕ => (X : ℝ) / Real.log (X : ℝ)) atTop atTop := by
      have hsq : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ ((1 : ℝ) / 2) := by
        filter_upwards [(isLittleO_log_rpow_rpow_atTop (1 : ℝ)
          (show (0 : ℝ) < 1 / 2 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num),
          eventually_ge_atTop (1 : ℝ)] with x hx hx1
        rw [rpow_one, norm_eq_abs, norm_eq_abs, abs_of_nonneg (log_nonneg hx1),
          abs_of_nonneg (rpow_nonneg (by linarith) _), one_mul] at hx
        exact hx
      have hsq_nat : ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) / Real.log (X : ℝ) := by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually hsq, eventually_ge_atTop 2] with X hX hX2
        have hx1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
        have hlp : 0 < Real.log (X : ℝ) := log_pos hx1
        rw [le_div_iff₀ hlp]
        calc
          (X : ℝ) ^ ((1 : ℝ) / 2) * Real.log (X : ℝ)
            ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hX (rpow_nonneg (Nat.cast_nonneg X) _)
          _ = (X : ℝ) := by rw [← rpow_add (by positivity)]; norm_num
      exact tendsto_atTop_mono' atTop hsq_nat
        ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp tendsto_natCast_atTop_atTop)
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
      linarith [log_two_gt_d9]
    have hlog_x1 : ∀ᶠ X : ℕ in atTop, Real.log ((X : ℝ) + 1) ≤ (X : ℝ) / 4 := by
      filter_upwards [eventually_ge_atTop 100] with X hX
      have h1 : Real.log ((X : ℝ) + 1) ≤ 2 * Real.sqrt ((X : ℝ) + 1) := by
        have hpos : 0 < Real.sqrt ((X : ℝ) + 1) := sqrt_pos.mpr (by positivity)
        have h2 := log_le_sub_one_of_pos hpos
        rw [log_sqrt (by positivity)] at h2
        linarith
      have h2 : Real.sqrt ((X : ℝ) + 1) ≤ (X : ℝ) / 8 := by
        rw [sqrt_le_left (by positivity)]
        have : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        nlinarith
      linarith
    filter_upwards [hlog_x1, hlog_tend.eventually (eventually_ge_atTop (24 * C)),
      hdiv_tend.eventually (eventually_ge_atTop 24), eventually_ge_atTop 100] with X hlx1 hlogC hdiv24 hX100
    have hx_pos : (0 : ℝ) < (X : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (X : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < X))
    constructor
    · nlinarith
    · have h1 : (1 : ℝ) ≤ (X : ℝ) / (24 * Real.log (X : ℝ)) := by
        rw [one_le_div (by positivity)]
        rw [le_div_iff₀ hlog_pos] at hdiv24
        linarith
      have h2 : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) / (24 * Real.log (X : ℝ)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlog_pos) (by positivity)]
        have hpos : 0 < (X : ℝ) * Real.log (X : ℝ) := mul_pos hx_pos hlog_pos
        have hmul := mul_le_mul_of_nonneg_left hlogC hpos.le
        nlinarith
      have heq : (X : ℝ) / (12 * Real.log (X : ℝ)) =
          (X : ℝ) / (24 * Real.log (X : ℝ)) + (X : ℝ) / (24 * Real.log (X : ℝ)) := by ring
      linarith
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp hev_log
  refine ⟨max 6 (max X0 X1), fun n hn => ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  set X := nth Nat.Prime (n - 1)
  have hX_ge_n' : n ≤ X := by
    have h0 : 2 ≤ nth Nat.Prime 0 := by simp [nth_prime_zero_eq_two]
    have : n - 1 + 1 ≤ nth Nat.Prime (n - 1) := by
      induction (n - 1) with
      | zero => omega
      | succ k ih =>
        have hlt := pr_strictMono (Nat.lt_add_one k)
        omega
    omega
  have hX_ge_X0 : X0 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hn hX_ge_n')
  have hX_ge_X1 : X1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hn hX_ge_n')
  have hX2 : 2 ≤ X := le_trans (by omega : 2 ≤ 6) (le_trans hn6 hX_ge_n')
  have hlogX_pos : 0 < Real.log (X : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < X))
  have hcheb : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (n : ℝ) := by
    have hpi := Chebyshev.pi_ge X
    rw [primeCounting_nth_eq n (by omega)] at hpi
    have h1 := (hX1 X hX_ge_X1).1
    have h2 : (X : ℝ) / (4 * Real.log (X : ℝ)) = ((X : ℝ) / 4) / Real.log (X : ℝ) := by ring
    rw [h2]
    exact (div_le_div_of_nonneg_right h1 hlogX_pos.le).trans hpi
  -- Count small gaps k ∈ range (n - 1) with pr(k+1) - pr(k) ≤ B
  set Small := (range (n - 1)).filter fun k =>
    nth Nat.Prime (k + 1) - nth Nat.Prime k ≤ B
  set Large := (range (n - 1)).filter fun k =>
    B < nth Nat.Prime (k + 1) - nth Nat.Prime k
  have hSmall_le : (Small.card : ℝ) ≤
      1 + (((Icc 1 X).filter fun m =>
          m.Prime ∧ ∃ h ∈ Icc 1 H, (m + 2 * h).Prime).card : ℝ) := by
    have hsub : Small ⊆ insert 0 ((range (n - 1)).filter fun k =>
        1 ≤ k ∧ nth Nat.Prime (k + 1) - nth Nat.Prime k ≤ B) := by
      intro k hk
      simp only [Small, mem_filter, mem_insert] at hk ⊢
      by_cases hk0 : k = 0
      · exact Or.inl hk0
      · exact Or.inr ⟨hk.1, by omega, hk.2⟩
    have hcard1 : Small.card ≤ 1 + ((range (n - 1)).filter fun k =>
        1 ≤ k ∧ nth Nat.Prime (k + 1) - nth Nat.Prime k ≤ B).card := by
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _) |>.trans (by omega)
    have hcard2 : ((range (n - 1)).filter fun k =>
        1 ≤ k ∧ nth Nat.Prime (k + 1) - nth Nat.Prime k ≤ B).card ≤
        ((Icc 1 X).filter fun m =>
          m.Prime ∧ ∃ h ∈ Icc 1 H, (m + 2 * h).Prime).card := by
      have hinj : Set.InjOn (fun k => nth Nat.Prime k)
          (((range (n - 1)).filter fun k =>
            1 ≤ k ∧ nth Nat.Prime (k + 1) - nth Nat.Prime k ≤ B) : Set ℕ) :=
        fun a _ b _ h => pr_strictMono.injective h
      rw [← Finset.card_image_of_injOn hinj]
      refine Finset.card_le_card fun m hm => ?_
      simp only [mem_image, mem_filter, mem_range, mem_Icc] at hm ⊢
      rcases hm with ⟨k, ⟨hkr, hk1, hgap⟩, rfl⟩
      have hpk : (nth Nat.Prime k).Prime := nth_mem_of_infinite infinite_setOfPred_prime k
      have hpk1 : (nth Nat.Prime (k + 1)).Prime := nth_mem_of_infinite infinite_setOfPred_prime (k + 1)
      have hlt : nth Nat.Prime k < nth Nat.Prime (k + 1) := pr_strictMono (Nat.lt_succ_self k)
      have hleX : nth Nat.Prime k ≤ X := pr_strictMono.monotone (by omega)
      have hodd1 : Odd (nth Nat.Prime k) := hpk.odd_of_ne_two (by
        have hgt2 : 2 < nth Nat.Prime k := by
          rw [← nth_prime_zero_eq_two]; exact pr_strictMono (by omega)
        omega)
      have hodd2 : Odd (nth Nat.Prime (k + 1)) := hpk1.odd_of_ne_two (by
        have hgt2 : 2 < nth Nat.Prime (k + 1) := by
          rw [← nth_prime_zero_eq_two]; exact pr_strictMono (by omega)
        omega)
      obtain ⟨a, ha⟩ := hodd1
      obtain ⟨b, hb⟩ := hodd2
      have heven : ∃ h, nth Nat.Prime (k + 1) = nth Nat.Prime k + 2 * h ∧ 1 ≤ h ∧ h ≤ H := by
        refine ⟨b - a, by omega, by omega, by omega⟩
      rcases heven with ⟨h, heq, hh1, hh2⟩
      exact ⟨⟨hpk.one_le, hleX⟩, hpk, h, ⟨hh1, hh2⟩, heq ▸ hpk1⟩
    exact_mod_cast hcard1.trans (Nat.add_le_add_left hcard2 1)
  have hSmall_third : (Small.card : ℝ) ≤ (n : ℝ) / 3 := by
    have h1 := hX0 X hX_ge_X0
    have h2 := (hX1 X hX_ge_X1).2
    have h3 : (X : ℝ) / (12 * Real.log (X : ℝ)) = ((X : ℝ) / (4 * Real.log (X : ℝ))) / 3 := by ring
    linarith
  have hpart : Small.card + Large.card = n - 1 := by
    have h := Finset.card_filter_add_card_filter_not (s := range (n - 1))
      (p := fun k => nth Nat.Prime (k + 1) - nth Nat.Prime k ≤ B)
    simpa only [Small, Large, not_le, Finset.card_range] using h
  have hLarge_half : (n : ℝ) / 2 ≤ (Large.card : ℝ) := by
    have hpartR : (Small.card : ℝ) + (Large.card : ℝ) = (n : ℝ) - 1 := by
      have : ((Small.card + Large.card : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hpart
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one] at this
      exact this
    have hn6R : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
    linarith
  -- Lower bound product of gaps by B ^ Large.card ≥ (M'^2)^(n/2) = M'^n
  have hprod_lb : (M' : ℝ) ^ (n : ℝ) ≤ |(OMA.S_oeis_a187011.a n : ℝ)| := by
    calc
      (M' : ℝ) ^ (n : ℝ)
        = (M' ^ 2) ^ ((n : ℝ) / 2) := by
            rw [← rpow_natCast M' 2, ← rpow_mul (by positivity)]; ring_nf
      _ ≤ (B : ℝ) ^ ((n : ℝ) / 2) :=
            rpow_le_rpow (by positivity) hB_ge (by positivity)
      _ ≤ (B : ℝ) ^ (Large.card : ℝ) := by
            have hB1 : (1 : ℝ) ≤ (B : ℝ) := by nlinarith
            exact rpow_le_rpow_of_exponent_le hB1 hLarge_half
      _ = ∏ _k ∈ Large, (B : ℝ) := by
            rw [rpow_natCast, prod_const]
      _ ≤ ∏ k ∈ Large, ((nth Nat.Prime (k + 1) - nth Nat.Prime k : ℕ) : ℝ) := by
            refine prod_le_prod (fun _ _ => Nat.cast_nonneg B) fun k hk => ?_
            exact_mod_cast le_of_lt (mem_filter.mp hk).2
      _ ≤ ∏ k ∈ range (n - 1),
            ((nth Nat.Prime (k + 1) - nth Nat.Prime k : ℕ) : ℝ) := by
            have hnat : ∏ k ∈ Large, (nth Nat.Prime (k + 1) - nth Nat.Prime k) ≤
                ∏ k ∈ range (n - 1), (nth Nat.Prime (k + 1) - nth Nat.Prime k) := by
              refine prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun k _ _ => ?_
              have hlt := pr_strictMono (Nat.lt_add_one k)
              omega
            exact_mod_cast hnat
      _ ≤ |(OMA.S_oeis_a187011.a n : ℝ)| := abs_a_ge_prod_gaps n (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc
    M ≤ M' := hM_le
    _ = ((M' : ℝ) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
          rw [← rpow_mul (by positivity), mul_one_div_cancel hn_pos.ne', rpow_one]
    _ ≤ |(OMA.S_oeis_a187011.a n : ℝ)| ^ (1 / (n : ℝ)) :=
          rpow_le_rpow (by positivity) hprod_lb (by positivity)

theorem main_proof :
    (∀ n : ℕ, 1 < n → 0 < (-1) ^ (n - 1) * OMA.S_oeis_a187011.a n) ∧
    Filter.Tendsto (fun n : ℕ => |(OMA.S_oeis_a187011.a n : ℝ)| ^ (1 / (n : ℝ)))
      Filter.atTop Filter.atTop :=
  ⟨part1, part2⟩

end OeisA187011Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a187011.main :=
  OeisA187011Proof.main_proof
