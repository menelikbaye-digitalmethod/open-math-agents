import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1

/-!
# 2-adic Dumas and Abel root-annulus reduction for odd-degree factors of `polyQ`

This reduction addresses `OMA.R_OeisA115257_conjecture_R1_H2_R1.H2`: excluding odd-degree proper
factors `g` (`2 ≤ g.natDegree ≤ (polyQ n).natDegree / 2`) of `polyQ n` for odd `n` not a power of `2`.

We prove:
1. `n = 3, 5` are vacuous (`(polyQ n).natDegree / 2 < 3`), and `n = 7` has no proper factor via
   an elementary 2-adic weighted valuation (Dumas) argument at slope `3 / 7`.
2. For every odd `n = 2^r + m` (`3 ≤ r`, `1 ≤ m < 2^r` odd), the 2-adic Dumas lemma at slope
   `1 / 2^(r - 1)` eliminates the entire middle degree band `m < g.natDegree < 2^(r - 1)`.
   In particular, this completely closes the infinite family `n = 2^r + 1` (`r ≥ 3`).
3. For the infinite family `n = 2^r + 3` (`r ≥ 3`), combining slopes `1 / 2^(r - 1)` and `2 / 3`
   forces `g.natDegree = 3` and fixes the 2-adic valuation of the reciprocal constant term to `2`.
4. Using an elementary Abel first-difference identity on `(1 - w) * Q_n(w / 16)` together with
   Bernoulli's inequality, every complex root of the monic reciprocal satisfies `16 / (1 + 1 / D) < ‖y‖ < 16`
   once `n` exceeds an explicit threshold. This closes `n = 2^r + 3` for all `r ≥ 18` (since
   `v₂(A(0)) = 2` forces `|A(0)| ≤ 4092`) and excludes all cubic factors for all `n ≥ 1200000`.

This leaves three clean subproblems:
- `H1`: Finitely many bounded cubic cases (`g.natDegree = 3`, `n = 2^r + m < 1200000`, with `r ≤ 17` if `m = 3`).
- `H2`: Low-degree odd factors `5 ≤ g.natDegree ≤ m` (for `3 ≤ r`, `5 ≤ m < 2^r` odd).
- `H3`: Upper-band odd factors `2^(r - 1) < g.natDegree ≤ (2^r + m) / 2` (for `3 ≤ r`, `5 ≤ m < 2^r` odd).
-/

-- Reduction OeisA115257.conjecture.R1.H2.R1.H2.R1 of step OeisA115257.conjecture.R1.H2.R1.H2
-- Credit: @Progren

namespace OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1

/- ### Part 1: Integer polynomial coefficients and 2-adic valuations -/

private lemma cQ_pos (k : ℕ) : 0 < (Nat.centralBinom k) ^ 2 / (k + 1) := by
  simpa using A115257Power.aN_pos true k

private lemma cQ_ne_zero (k : ℕ) : (Nat.centralBinom k) ^ 2 / (k + 1) ≠ 0 :=
  (cQ_pos k).ne'

private lemma cQ_cast_rat (k : ℕ) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℚ) =
      (Nat.centralBinom k : ℚ) ^ 2 / ((k : ℚ) + 1) := by
  simpa using A115257Power.aN_cast true k

private lemma cQ_cast_real (k : ℕ) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) =
      (Nat.centralBinom k : ℝ) ^ 2 / ((k : ℝ) + 1) := by
  have hq := cQ_cast_rat k
  have hr := congrArg (Rat.cast (K := ℝ)) hq
  simpa using hr

private lemma polyQZ_coeff (n i : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).coeff i =
      if i ≤ n then (((Nat.centralBinom i) ^ 2 / (i + 1) : ℕ) : ℤ) else 0 := by
  classical
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private lemma polyQZ_map (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).map (Int.castRingHom ℚ) =
      polyQ n := by
  ext i
  rw [coeff_map, polyQZ_coeff]
  have hq := coeff_family true n i
  simp only [↓reduceIte] at hq
  rw [hq]
  split_ifs
  · exact (Int.cast_natCast _).trans (cQ_cast_rat i)
  · simp

private lemma polyQZ_natDegree (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [polyQZ_coeff, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [polyQZ_coeff, if_pos le_rfl]
    exact_mod_cast cQ_ne_zero n

private lemma polyQZ_ne_zero (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  rw [polyQZ_coeff, if_pos (Nat.zero_le n), coeff_zero] at this
  norm_num [Nat.centralBinom] at this

private lemma polyQ_natDegree (n : ℕ) : (polyQ n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have hq := coeff_family true n i
    simp only [↓reduceIte] at hq
    rw [hq, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    exact coeff_top true n

private lemma v2_cQ (k : ℕ) :
    ((Nat.centralBinom k) ^ 2 / (k + 1)).factorization 2 =
      2 * (Nat.digits 2 k).sum - (k + 1).factorization 2 := by
  have h := A115257Power.aN_val true k
  simp only [↓reduceIte] at h
  rw [← A115257Valuation.central_val]
  exact h

private lemma v2_cQ_zero : ((Nat.centralBinom 0) ^ 2 / (0 + 1)).factorization 2 = 0 := by
  have h : (Nat.centralBinom 0) ^ 2 / (0 + 1) = 1 := by decide
  rw [h]; simp

private lemma v2_cQ_one : ((Nat.centralBinom 1) ^ 2 / (1 + 1)).factorization 2 = 1 := by
  have h : (Nat.centralBinom 1) ^ 2 / (1 + 1) = 2 := by decide
  rw [h]; exact Nat.Prime.factorization_self Nat.prime_two

private lemma v2_cQ_ge_two {k : ℕ} (hk : 2 ≤ k) :
    2 ≤ ((Nat.centralBinom k) ^ 2 / (k + 1)).factorization 2 := by
  have h4 := A115257Power.aN_four_dvd_Q k hk
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (cQ_ne_zero k) (k := 2)).1 h4

private lemma v2_cQ_pow2 {r : ℕ} (hr : 1 ≤ r) :
    ((Nat.centralBinom (2 ^ r)) ^ 2 / (2 ^ r + 1)).factorization 2 = 2 := by
  simpa using A115257Power.pow2_aN_val true r hr

private lemma digits_two_pow_add {r j : ℕ} (hj : j < 2 ^ r) :
    (Nat.digits 2 (2 ^ r + j)).sum = 1 + (Nat.digits 2 j).sum := by
  induction r generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    decide
  | succ r ih =>
    have hpos : 0 < 2 ^ (r + 1) + j := by positivity
    rw [Nat.digits_def' (by decide) hpos, List.sum_cons]
    have hdiv : (2 ^ (r + 1) + j) / 2 = 2 ^ r + j / 2 := by rw [pow_succ]; omega
    have hmod : (2 ^ (r + 1) + j) % 2 = j % 2 := by rw [pow_succ]; omega
    rw [hdiv, hmod, ih (by rw [pow_succ] at hj; omega)]
    by_cases hj0 : j = 0
    · subst hj0; simp
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hj0), List.sum_cons]
      omega

private lemma v2_add_pow2 {r m : ℕ} (hm : 0 < m) (hmr : m < 2 ^ r) :
    (2 ^ r + m).factorization 2 = m.factorization 2 := by
  set v := m.factorization 2
  have hv_lt : v < r := by
    by_contra! hle
    have hd : 2 ^ r ∣ m :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').2 hle
    have := Nat.le_of_dvd hm hd
    omega
  have hdv : 2 ^ v ∣ m := Nat.ordProj_dvd m 2
  have hdv_r : 2 ^ v ∣ 2 ^ r := Nat.pow_dvd_pow 2 hv_lt.le
  have hdv_sum : 2 ^ v ∣ 2 ^ r + m := dvd_add hdv_r hdv
  have hndv : ¬ 2 ^ (v + 1) ∣ m := by
    intro h
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').1 h
    omega
  have hdv_r1 : 2 ^ (v + 1) ∣ 2 ^ r := Nat.pow_dvd_pow 2 hv_lt
  have hndv_sum : ¬ 2 ^ (v + 1) ∣ 2 ^ r + m := by
    intro h
    exact hndv ((Nat.dvd_add_right hdv_r1).1 h)
  have h1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 2 ^ r + m ≠ 0)).1 hdv_sum
  have h2 : ¬ v + 1 ≤ (2 ^ r + m).factorization 2 := fun h =>
    hndv_sum ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).2 h)
  omega

private lemma v2_cQ_pow2_add {r j : ℕ} (hj : 1 ≤ j) (hjt : j + 1 < 2 ^ r) :
    ((Nat.centralBinom (2 ^ r + j)) ^ 2 / (2 ^ r + j + 1)).factorization 2 =
      2 + ((Nat.centralBinom j) ^ 2 / (j + 1)).factorization 2 := by
  rw [v2_cQ, v2_cQ, digits_two_pow_add (by omega : j < 2 ^ r)]
  have hfac : (2 ^ r + j + 1).factorization 2 = (j + 1).factorization 2 := by
    rw [show 2 ^ r + j + 1 = 2 ^ r + (j + 1) by omega]
    exact v2_add_pow2 (by omega) hjt
  rw [hfac]
  have hle : (j + 1).factorization 2 ≤ (Nat.centralBinom j).factorization 2 :=
    (Nat.factorization_le_iff_dvd (by omega) (Nat.centralBinom_ne_zero j)).2
      (Nat.succ_dvd_centralBinom j) 2
  rw [A115257Valuation.central_val] at hle
  omega

private lemma digits_two_pow_sub_one (r : ℕ) : (Nat.digits 2 (2 ^ r - 1)).sum = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hpos : 0 < 2 ^ (r + 1) - 1 := by rw [pow_succ]; omega
    rw [Nat.digits_def' (by decide) hpos, List.sum_cons]
    have hdiv : (2 ^ (r + 1) - 1) / 2 = 2 ^ r - 1 := by rw [pow_succ]; omega
    have hmod : (2 ^ (r + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
    rw [hdiv, hmod, ih]
    omega

private lemma v2_cQ_pow2_sub_one {r : ℕ} (hr : 1 ≤ r) :
    ((Nat.centralBinom (2 ^ r - 1)) ^ 2 / (2 ^ r - 1 + 1)).factorization 2 = r := by
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  rw [v2_cQ, digits_two_pow_sub_one, show 2 ^ r - 1 + 1 = 2 ^ r by omega,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  omega

/- ### Part 2: Elementary 2-adic Weighted Valuation (Dumas Lemma) on `ℤ[X]` -/

private lemma v2Z_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).natAbs.factorization 2 = a.natAbs.factorization 2 + b.natAbs.factorization 2 := by
  rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb),
    Finsupp.coe_add, Pi.add_apply]

private lemma pow_two_dvd_iff_le_v2Z {a : ℤ} (ha : a ≠ 0) (k : ℕ) :
    (2 : ℤ) ^ k ∣ a ↔ k ≤ a.natAbs.factorization 2 := by
  rw [← Int.natAbs_dvd_natAbs]
  have h2 : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by norm_cast
  rw [h2]
  exact Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)

private lemma v2Z_sum_ge {ι : Type*} (s : Finset ι) (f : ι → ℤ) (k : ℕ)
    (hsum : ∑ x ∈ s, f x ≠ 0)
    (hf : ∀ x ∈ s, f x ≠ 0 → k ≤ (f x).natAbs.factorization 2) :
    k ≤ (∑ x ∈ s, f x).natAbs.factorization 2 := by
  rw [← pow_two_dvd_iff_le_v2Z hsum]
  apply Finset.dvd_sum
  intro x hx
  by_cases h0 : f x = 0
  · rw [h0]; exact dvd_zero _
  · exact (pow_two_dvd_iff_le_v2Z h0 k).2 (hf x hx h0)

private lemma v2Z_sum_eq_unique {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) (x₀ : ι)
    (hx₀ : x₀ ∈ s) (hfx₀ : f x₀ ≠ 0)
    (hgt : ∀ x ∈ s, x ≠ x₀ → f x ≠ 0 →
      (f x₀).natAbs.factorization 2 < (f x).natAbs.factorization 2) :
    ∑ x ∈ s, f x ≠ 0 ∧ (∑ x ∈ s, f x).natAbs.factorization 2 = (f x₀).natAbs.factorization 2 := by
  set v := (f x₀).natAbs.factorization 2
  have hrest_dvd : (2 : ℤ) ^ (v + 1) ∣ ∑ x ∈ s.erase x₀, f x := by
    apply Finset.dvd_sum
    intro x hx
    have hne : x ≠ x₀ := Finset.ne_of_mem_erase hx
    have hxs : x ∈ s := Finset.mem_of_mem_erase hx
    by_cases h0 : f x = 0
    · rw [h0]; exact dvd_zero _
    · exact (pow_two_dvd_iff_le_v2Z h0 (v + 1)).2 (hgt x hxs hne h0)
  have hsplit : ∑ x ∈ s, f x = f x₀ + ∑ x ∈ s.erase x₀, f x :=
    (Finset.add_sum_erase s f hx₀).symm
  have hndv : ¬ (2 : ℤ) ^ (v + 1) ∣ ∑ x ∈ s, f x := by
    rw [hsplit]
    intro h
    have hx0_dvd : (2 : ℤ) ^ (v + 1) ∣ f x₀ := (dvd_add_left hrest_dvd).1 h
    have := (pow_two_dvd_iff_le_v2Z hfx₀ (v + 1)).1 hx0_dvd
    omega
  have hne : ∑ x ∈ s, f x ≠ 0 := by
    intro h0; exact hndv (h0 ▸ dvd_zero _)
  refine ⟨hne, ?_⟩
  have hge : v ≤ (∑ x ∈ s, f x).natAbs.factorization 2 := by
    apply v2Z_sum_ge s f v hne
    intro x hx hfx
    by_cases h : x = x₀
    · rw [h]
    · exact le_of_lt (hgt x hx h hfx)
  have hlt : ¬ v + 1 ≤ (∑ x ∈ s, f x).natAbs.factorization 2 := fun h =>
    hndv ((pow_two_dvd_iff_le_v2Z hne (v + 1)).2 h)
  omega

/-- Elementary 2-adic Dumas factorization lemma in `ℤ[X]`:
    if `A * B` achieves minimum slope-`(p, q)` weight `m` with extremal indices `L` and `R`,
    then `A` and `B` inherit additive minimal weights and extremal indices whose spans are divisible by `q`. -/
private lemma dumas_factor_bounds {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
    {A B : ℤ[X]} (hA : A ≠ 0) (hB : B ≠ 0) {m : ℤ} {L R : ℕ}
    (hge : ∀ k, (A * B).coeff k ≠ 0 →
      m ≤ (q : ℤ) * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - (p : ℤ) * (k : ℤ))
    (hL_nz : (A * B).coeff L ≠ 0)
    (hL_eq : (q : ℤ) * (((A * B).coeff L).natAbs.factorization 2 : ℤ) - (p : ℤ) * (L : ℤ) = m)
    (hL_min : ∀ k < L, (A * B).coeff k ≠ 0 →
      m < (q : ℤ) * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - (p : ℤ) * (k : ℤ))
    (hR_nz : (A * B).coeff R ≠ 0)
    (hR_eq : (q : ℤ) * (((A * B).coeff R).natAbs.factorization 2 : ℤ) - (p : ℤ) * (R : ℤ) = m)
    (hR_max : ∀ k, R < k → (A * B).coeff k ≠ 0 →
      m < (q : ℤ) * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - (p : ℤ) * (k : ℤ)) :
    ∃ (mA mB : ℤ) (LA RA LB RB : ℕ),
      mA + mB = m ∧ LA + LB = L ∧ RA + RB = R ∧
      LA ≤ RA ∧ RA ≤ A.natDegree ∧ LB ≤ RB ∧ RB ≤ B.natDegree ∧
      q ∣ (RA - LA) ∧ q ∣ (RB - LB) ∧
      (∀ i, A.coeff i ≠ 0 →
        mA ≤ (q : ℤ) * ((A.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * (i : ℤ)) ∧
      (∀ i, B.coeff i ≠ 0 →
        mB ≤ (q : ℤ) * ((B.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * (i : ℤ)) ∧
      (A.coeff LA ≠ 0 ∧ (q : ℤ) * ((A.coeff LA).natAbs.factorization 2 : ℤ) - (p : ℤ) * (LA : ℤ) = mA) ∧
      (A.coeff RA ≠ 0 ∧ (q : ℤ) * ((A.coeff RA).natAbs.factorization 2 : ℤ) - (p : ℤ) * (RA : ℤ) = mA) ∧
      (B.coeff LB ≠ 0 ∧ (q : ℤ) * ((B.coeff LB).natAbs.factorization 2 : ℤ) - (p : ℤ) * (LB : ℤ) = mB) ∧
      (B.coeff RB ≠ 0 ∧ (q : ℤ) * ((B.coeff RB).natAbs.factorization 2 : ℤ) - (p : ℤ) * (RB : ℤ) = mB) := by
  let wt (P : ℤ[X]) (i : ℕ) : ℤ :=
    (q : ℤ) * ((P.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * (i : ℤ)
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  -- Extract extremal data for A and B
  let mA : ℤ := (A.support.image (wt A)).min' (Finset.image_nonempty.mpr (Polynomial.support_nonempty.mpr hA))
  let mB : ℤ := (B.support.image (wt B)).min' (Finset.image_nonempty.mpr (Polynomial.support_nonempty.mpr hB))
  have hmA_le : ∀ i, A.coeff i ≠ 0 → mA ≤ wt A i := fun i hi =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hi))
  have hmB_le : ∀ i, B.coeff i ≠ 0 → mB ≤ wt B i := fun i hi =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hi))
  let SA : Finset ℕ := A.support.filter (fun i => wt A i = mA)
  let SB : Finset ℕ := B.support.filter (fun i => wt B i = mB)
  have hSA : SA.Nonempty := by
    have hmem := Finset.min'_mem (A.support.image (wt A))
      (Finset.image_nonempty.mpr (Polynomial.support_nonempty.mpr hA))
    obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hwi⟩⟩
  have hSB : SB.Nonempty := by
    have hmem := Finset.min'_mem (B.support.image (wt B))
      (Finset.image_nonempty.mpr (Polynomial.support_nonempty.mpr hB))
    obtain ⟨i, hi, hwi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hwi⟩⟩
  let LA : ℕ := SA.min' hSA
  let RA : ℕ := SA.max' hSA
  let LB : ℕ := SB.min' hSB
  let RB : ℕ := SB.max' hSB
  have hLA_mem := Finset.mem_filter.mp (Finset.min'_mem SA hSA)
  have hRA_mem := Finset.mem_filter.mp (Finset.max'_mem SA hSA)
  have hLB_mem := Finset.mem_filter.mp (Finset.min'_mem SB hSB)
  have hRB_mem := Finset.mem_filter.mp (Finset.max'_mem SB hSB)
  have hLA_nz : A.coeff LA ≠ 0 := Polynomial.mem_support_iff.mp hLA_mem.1
  have hRA_nz : A.coeff RA ≠ 0 := Polynomial.mem_support_iff.mp hRA_mem.1
  have hLB_nz : B.coeff LB ≠ 0 := Polynomial.mem_support_iff.mp hLB_mem.1
  have hRB_nz : B.coeff RB ≠ 0 := Polynomial.mem_support_iff.mp hRB_mem.1
  have hLA_lt : ∀ i < LA, A.coeff i ≠ 0 → mA < wt A i := by
    intro i hi hnz
    have hle := hmA_le i hnz
    by_contra! hge'
    have hmem : i ∈ SA := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, le_antisymm hge' hle⟩
    have := Finset.min'_le SA i hmem
    omega
  have hLB_lt : ∀ i < LB, B.coeff i ≠ 0 → mB < wt B i := by
    intro i hi hnz
    have hle := hmB_le i hnz
    by_contra! hge'
    have hmem : i ∈ SB := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, le_antisymm hge' hle⟩
    have := Finset.min'_le SB i hmem
    omega
  have hRA_gt : ∀ i, RA < i → A.coeff i ≠ 0 → mA < wt A i := by
    intro i hi hnz
    have hle := hmA_le i hnz
    by_contra! hge'
    have hmem : i ∈ SA := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, le_antisymm hge' hle⟩
    have := Finset.le_max' SA i hmem
    omega
  have hRB_gt : ∀ i, RB < i → B.coeff i ≠ 0 → mB < wt B i := by
    intro i hi hnz
    have hle := hmB_le i hnz
    by_contra! hge'
    have hmem : i ∈ SB := Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr hnz, le_antisymm hge' hle⟩
    have := Finset.le_max' SB i hmem
    omega
  -- Helper: coeff_mul as sum over Finset.range (k + 1)
  have hcoeff_mul : ∀ k, (A * B).coeff k = ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) := by
    intro k
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  -- Helper: lower bound on wt (A * B) k
  have hAB_ge : ∀ k, (A * B).coeff k ≠ 0 → mA + mB ≤ wt (A * B) k := by
    intro k hk
    have hsum : ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) ≠ 0 := by
      rwa [← hcoeff_mul k]
    let S := (Finset.range (k + 1)).filter (fun i => A.coeff i * B.coeff (k - i) ≠ 0)
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hsum
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hnz
      have : i ∈ S := Finset.mem_filter.mpr ⟨hi, hnz⟩
      rw [h] at this; exact Finset.notMem_empty i this
    obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image S
      (fun i => (A.coeff i * B.coeff (k - i)).natAbs.factorization 2) hS
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1)
    have hi₀_nz := (Finset.mem_filter.mp hi₀).2
    have ha := left_ne_zero_of_mul hi₀_nz
    have hb := right_ne_zero_of_mul hi₀_nz
    have hmin_le : (A.coeff i₀ * B.coeff (k - i₀)).natAbs.factorization 2 ≤
        ((A * B).coeff k).natAbs.factorization 2 := by
      rw [hcoeff_mul k]
      apply v2Z_sum_ge _ _ _ hsum
      intro i hi hnz
      exact hi₀min i (Finset.mem_filter.mpr ⟨hi, hnz⟩)
    rw [v2Z_mul ha hb] at hmin_le
    have h1 := hmA_le i₀ ha
    have h2 := hmB_le (k - i₀) hb
    have hkZ : (i₀ : ℤ) + ((k - i₀ : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast Nat.add_sub_of_le hi₀_le
    have hleZ : (((A.coeff i₀).natAbs.factorization 2 + (B.coeff (k - i₀)).natAbs.factorization 2 : ℕ) : ℤ) ≤
        (((A * B).coeff k).natAbs.factorization 2 : ℤ) := by exact_mod_cast hmin_le
    dsimp [wt] at h1 h2 ⊢
    push_cast at hleZ
    nlinarith only [hqZ, h1, h2, hleZ, hkZ]
  -- At k = LA + LB, unique minimal term is i = LA
  have hL_prod : (A * B).coeff (LA + LB) ≠ 0 ∧ wt (A * B) (LA + LB) = mA + mB := by
    have hu := v2Z_sum_eq_unique (Finset.range (LA + LB + 1))
      (fun i => A.coeff i * B.coeff (LA + LB - i)) LA
      (Finset.mem_range.mpr (by omega)) (by rw [Nat.add_sub_cancel_left]; exact mul_ne_zero hLA_nz hLB_nz) (by
        intro i hi hne hnz
        have hile : i ≤ LA + LB := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have ha := left_ne_zero_of_mul hnz
        have hb := right_ne_zero_of_mul hnz
        have hlt_or : i < LA ∨ LA + LB - i < LB := by omega
        have hsum_wt : mA + mB < wt A i + wt B (LA + LB - i) := by
          rcases hlt_or with h | h
          · exact add_lt_add_of_lt_of_le (hLA_lt i h ha) (hmB_le (LA + LB - i) hb)
          · exact add_lt_add_of_le_of_lt (hmA_le i ha) (hLB_lt (LA + LB - i) h hb)
        have h0_wt : wt A LA + wt B LB = mA + mB := by rw [hLA_mem.2, hLB_mem.2]
        rw [Nat.add_sub_cancel_left, v2Z_mul hLA_nz hLB_nz, v2Z_mul ha hb]
        dsimp [wt] at hsum_wt h0_wt
        have hsumZ : (i : ℤ) + ((LA + LB - i : ℕ) : ℤ) = (LA : ℤ) + (LB : ℤ) := by
          exact_mod_cast Nat.add_sub_of_le hile
        have hp_eq : (p : ℤ) * (i : ℤ) + (p : ℤ) * ((LA + LB - i : ℕ) : ℤ) =
            (p : ℤ) * (LA : ℤ) + (p : ℤ) * (LB : ℤ) := by
          rw [← mul_add, hsumZ, mul_add]
        have hqlt : (q : ℤ) * (((A.coeff LA).natAbs.factorization 2 + (B.coeff LB).natAbs.factorization 2 : ℕ) : ℤ) <
            (q : ℤ) * (((A.coeff i).natAbs.factorization 2 + (B.coeff (LA + LB - i)).natAbs.factorization 2 : ℕ) : ℤ) := by
          push_cast; rw [mul_add, mul_add]; linarith
        exact_mod_cast lt_of_mul_lt_mul_left hqlt hqZ.le)
    rw [← hcoeff_mul (LA + LB), Nat.add_sub_cancel_left] at hu
    refine ⟨hu.1, ?_⟩
    dsimp [wt]
    rw [hu.2, v2Z_mul hLA_nz hLB_nz]
    have h0_wt : wt A LA + wt B LB = mA + mB := by rw [hLA_mem.2, hLB_mem.2]
    dsimp [wt] at h0_wt
    push_cast
    linarith
  -- At k = RA + RB, unique minimal term is i = RA
  have hR_prod : (A * B).coeff (RA + RB) ≠ 0 ∧ wt (A * B) (RA + RB) = mA + mB := by
    have hu := v2Z_sum_eq_unique (Finset.range (RA + RB + 1))
      (fun i => A.coeff i * B.coeff (RA + RB - i)) RA
      (Finset.mem_range.mpr (by omega)) (by rw [Nat.add_sub_cancel_left]; exact mul_ne_zero hRA_nz hRB_nz) (by
        intro i hi hne hnz
        have hile : i ≤ RA + RB := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have ha := left_ne_zero_of_mul hnz
        have hb := right_ne_zero_of_mul hnz
        have hgt_or : RA < i ∨ RB < RA + RB - i := by omega
        have hsum_wt : mA + mB < wt A i + wt B (RA + RB - i) := by
          rcases hgt_or with h | h
          · exact add_lt_add_of_lt_of_le (hRA_gt i h ha) (hmB_le (RA + RB - i) hb)
          · exact add_lt_add_of_le_of_lt (hmA_le i ha) (hRB_gt (RA + RB - i) h hb)
        have h0_wt : wt A RA + wt B RB = mA + mB := by rw [hRA_mem.2, hRB_mem.2]
        rw [Nat.add_sub_cancel_left, v2Z_mul hRA_nz hRB_nz, v2Z_mul ha hb]
        dsimp [wt] at hsum_wt h0_wt
        have hsumZ : (i : ℤ) + ((RA + RB - i : ℕ) : ℤ) = (RA : ℤ) + (RB : ℤ) := by
          exact_mod_cast Nat.add_sub_of_le hile
        have hp_eq : (p : ℤ) * (i : ℤ) + (p : ℤ) * ((RA + RB - i : ℕ) : ℤ) =
            (p : ℤ) * (RA : ℤ) + (p : ℤ) * (RB : ℤ) := by
          rw [← mul_add, hsumZ, mul_add]
        have hqlt : (q : ℤ) * (((A.coeff RA).natAbs.factorization 2 + (B.coeff RB).natAbs.factorization 2 : ℕ) : ℤ) <
            (q : ℤ) * (((A.coeff i).natAbs.factorization 2 + (B.coeff (RA + RB - i)).natAbs.factorization 2 : ℕ) : ℤ) := by
          push_cast; rw [mul_add, mul_add]; linarith
        exact_mod_cast lt_of_mul_lt_mul_left hqlt hqZ.le)
    rw [← hcoeff_mul (RA + RB), Nat.add_sub_cancel_left] at hu
    refine ⟨hu.1, ?_⟩
    dsimp [wt]
    rw [hu.2, v2Z_mul hRA_nz hRB_nz]
    have h0_wt : wt A RA + wt B RB = mA + mB := by rw [hRA_mem.2, hRB_mem.2]
    dsimp [wt] at h0_wt
    push_cast
    linarith
  -- Strict inequality for k < LA + LB
  have hlt_L : ∀ k < LA + LB, (A * B).coeff k ≠ 0 → mA + mB < wt (A * B) k := by
    intro k hk hnz
    have hsum : ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) ≠ 0 := by
      rwa [← hcoeff_mul k]
    let S := (Finset.range (k + 1)).filter (fun i => A.coeff i * B.coeff (k - i) ≠ 0)
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hsum
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hnz'
      have : i ∈ S := Finset.mem_filter.mpr ⟨hi, hnz'⟩
      rw [h] at this; exact Finset.notMem_empty i this
    obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image S
      (fun i => (A.coeff i * B.coeff (k - i)).natAbs.factorization 2) hS
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1)
    have hi₀_nz := (Finset.mem_filter.mp hi₀).2
    have ha := left_ne_zero_of_mul hi₀_nz
    have hb := right_ne_zero_of_mul hi₀_nz
    have hmin_le : (A.coeff i₀ * B.coeff (k - i₀)).natAbs.factorization 2 ≤
        ((A * B).coeff k).natAbs.factorization 2 := by
      rw [hcoeff_mul k]
      apply v2Z_sum_ge _ _ _ hsum
      intro i hi hnz'
      exact hi₀min i (Finset.mem_filter.mpr ⟨hi, hnz'⟩)
    have hlt_or : i₀ < LA ∨ k - i₀ < LB := by omega
    have hsum_wt : mA + mB < wt A i₀ + wt B (k - i₀) := by
      rcases hlt_or with h | h
      · exact add_lt_add_of_lt_of_le (hLA_lt i₀ h ha) (hmB_le (k - i₀) hb)
      · exact add_lt_add_of_le_of_lt (hmA_le i₀ ha) (hLB_lt (k - i₀) h hb)
    rw [v2Z_mul ha hb] at hmin_le
    have hleZ : (((A.coeff i₀).natAbs.factorization 2 + (B.coeff (k - i₀)).natAbs.factorization 2 : ℕ) : ℤ) ≤
        (((A * B).coeff k).natAbs.factorization 2 : ℤ) := by exact_mod_cast hmin_le
    have hkZ : (i₀ : ℤ) + ((k - i₀ : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast Nat.add_sub_of_le hi₀_le
    dsimp [wt] at hsum_wt ⊢
    push_cast at hleZ
    nlinarith only [hqZ, hsum_wt, hleZ, hkZ]
  -- Strict inequality for k > RA + RB
  have hgt_R : ∀ k, RA + RB < k → (A * B).coeff k ≠ 0 → mA + mB < wt (A * B) k := by
    intro k hk hnz
    have hsum : ∑ i ∈ Finset.range (k + 1), A.coeff i * B.coeff (k - i) ≠ 0 := by
      rwa [← hcoeff_mul k]
    let S := (Finset.range (k + 1)).filter (fun i => A.coeff i * B.coeff (k - i) ≠ 0)
    have hS : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hsum
      apply Finset.sum_eq_zero
      intro i hi
      by_contra hnz'
      have : i ∈ S := Finset.mem_filter.mpr ⟨hi, hnz'⟩
      rw [h] at this; exact Finset.notMem_empty i this
    obtain ⟨i₀, hi₀, hi₀min⟩ := Finset.exists_min_image S
      (fun i => (A.coeff i * B.coeff (k - i)).natAbs.factorization 2) hS
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀).1)
    have hi₀_nz := (Finset.mem_filter.mp hi₀).2
    have ha := left_ne_zero_of_mul hi₀_nz
    have hb := right_ne_zero_of_mul hi₀_nz
    have hmin_le : (A.coeff i₀ * B.coeff (k - i₀)).natAbs.factorization 2 ≤
        ((A * B).coeff k).natAbs.factorization 2 := by
      rw [hcoeff_mul k]
      apply v2Z_sum_ge _ _ _ hsum
      intro i hi hnz'
      exact hi₀min i (Finset.mem_filter.mpr ⟨hi, hnz'⟩)
    have hgt_or : RA < i₀ ∨ RB < k - i₀ := by omega
    have hsum_wt : mA + mB < wt A i₀ + wt B (k - i₀) := by
      rcases hgt_or with h | h
      · exact add_lt_add_of_lt_of_le (hRA_gt i₀ h ha) (hmB_le (k - i₀) hb)
      · exact add_lt_add_of_le_of_lt (hmA_le i₀ ha) (hRB_gt (k - i₀) h hb)
    rw [v2Z_mul ha hb] at hmin_le
    have hleZ : (((A.coeff i₀).natAbs.factorization 2 + (B.coeff (k - i₀)).natAbs.factorization 2 : ℕ) : ℤ) ≤
        (((A * B).coeff k).natAbs.factorization 2 : ℤ) := by exact_mod_cast hmin_le
    have hkZ : (i₀ : ℤ) + ((k - i₀ : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast Nat.add_sub_of_le hi₀_le
    dsimp [wt] at hsum_wt ⊢
    push_cast at hleZ
    nlinarith only [hqZ, hsum_wt, hleZ, hkZ]
  -- Deduce mA + mB = m, LA + LB = L, RA + RB = R
  have hm_eq : mA + mB = m := by
    have h1 : m ≤ mA + mB := by rw [← hL_prod.2]; exact hge _ hL_prod.1
    have h2 : mA + mB ≤ m := by rw [← hL_eq]; exact hAB_ge L hL_nz
    linarith
  have hL_eq_idx : LA + LB = L := by
    rcases lt_trichotomy (LA + LB) L with h | h | h
    · exfalso; linarith [hL_min (LA + LB) h hL_prod.1, hL_prod.2, hm_eq]
    · exact h
    · exfalso; linarith [hlt_L L h hL_nz, hL_eq, hm_eq]
  have hR_eq_idx : RA + RB = R := by
    rcases lt_trichotomy (RA + RB) R with h | h | h
    · exfalso; linarith [hgt_R R h hR_nz, hR_eq, hm_eq]
    · exact h
    · exfalso; linarith [hR_max (RA + RB) h hR_prod.1, hR_prod.2, hm_eq]
  have hLA_le_RA : LA ≤ RA := Finset.min'_le SA RA (Finset.max'_mem SA hSA)
  have hLB_le_RB : LB ≤ RB := Finset.min'_le SB RB (Finset.max'_mem SB hSB)
  have hRA_le_deg : RA ≤ A.natDegree := Polynomial.le_natDegree_of_mem_supp RA hRA_mem.1
  have hRB_le_deg : RB ≤ B.natDegree := Polynomial.le_natDegree_of_mem_supp RB hRB_mem.1
  have hdvdA : q ∣ (RA - LA) := by
    have h1 := hLA_mem.2; have h2 := hRA_mem.2
    dsimp [wt] at h1 h2
    have heq : ((p * (RA - LA) : ℕ) : ℤ) =
        (q : ℤ) * (((A.coeff RA).natAbs.factorization 2 : ℤ) - ((A.coeff LA).natAbs.factorization 2 : ℤ)) := by
      push_cast [Nat.cast_sub hLA_le_RA]; linarith
    have hdvd : q ∣ p * (RA - LA) := Int.natCast_dvd_natCast.mp ⟨_, heq⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  have hdvdB : q ∣ (RB - LB) := by
    have h1 := hLB_mem.2; have h2 := hRB_mem.2
    dsimp [wt] at h1 h2
    have heq : ((p * (RB - LB) : ℕ) : ℤ) =
        (q : ℤ) * (((B.coeff RB).natAbs.factorization 2 : ℤ) - ((B.coeff LB).natAbs.factorization 2 : ℤ)) := by
      push_cast [Nat.cast_sub hLB_le_RB]; linarith
    have hdvd : q ∣ p * (RB - LB) := Int.natCast_dvd_natCast.mp ⟨_, heq⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdvd
  exact ⟨mA, mB, LA, RA, LB, RB, hm_eq, hL_eq_idx, hR_eq_idx, hLA_le_RA, hRA_le_deg,
    hLB_le_RB, hRB_le_deg, hdvdA, hdvdB, hmA_le, hmB_le,
    ⟨hLA_nz, hLA_mem.2⟩, ⟨hRA_nz, hRA_mem.2⟩, ⟨hLB_nz, hLB_mem.2⟩, ⟨hRB_nz, hRB_mem.2⟩⟩

/- ### Part 3: Gauss Lemma Bridge (`ℚ[X]` monic divisor → `ℤ[X]` factor pair) -/

private lemma reverse_reverse_of_coeff_zero_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} (h0 : f.coeff 0 ≠ 0) : f.reverse.reverse = f := by
  have htd : f.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0)
  have hdeg : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree, htd, Nat.sub_zero]
  ext i
  rw [Polynomial.coeff_reverse, hdeg, Polynomial.coeff_reverse]
  by_cases hi : i ≤ f.natDegree
  · rw [revAt_le hi, revAt_le (by omega), show f.natDegree - (f.natDegree - i) = i by omega]
  · rw [revAt_eq_self_of_lt (Nat.lt_of_not_ge hi), revAt_eq_self_of_lt (Nat.lt_of_not_ge hi)]

private lemma rat_to_int_prim (p : ℚ[X]) (hp : p ≠ 0) :
    ∃ (P : ℤ[X]) (c : ℚ), P.IsPrimitive ∧ c ≠ 0 ∧ P.map (Int.castRingHom ℚ) = C c * p := by
  classical
  let d : ℕ := ∏ i ∈ p.support, (p.coeff i).den
  have hd_pos : 0 < d := Finset.prod_pos fun i _ => (p.coeff i).pos
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  let P₀ : ℤ[X] := ∑ i ∈ p.support,
    C ((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ)) * X ^ i
  have hP₀_map : P₀.map (Int.castRingHom ℚ) = C (d : ℚ) * p := by
    ext i
    rw [coeff_map, coeff_C_mul]
    rw [finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    by_cases hi : i ∈ p.support
    · rw [if_pos hi]
      have hdvd : (p.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
      have hmul : (d / (p.coeff i).den : ℕ) * (p.coeff i).den = d := Nat.div_mul_cancel hdvd
      have hden_ne : ((p.coeff i).den : ℚ) ≠ 0 := by exact_mod_cast (p.coeff i).pos.ne'
      have hrat : p.coeff i = ((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ) :=
        (Rat.num_div_den (p.coeff i)).symm
      have hmulQ : ((d / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) = (d : ℚ) := by
        exact_mod_cast hmul
      change (((p.coeff i).num * ((d / (p.coeff i).den : ℕ) : ℤ) : ℤ) : ℚ) = (d : ℚ) * p.coeff i
      rw [Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [hrat, ← hmulQ]
      field_simp
    · rw [if_neg hi, map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hP₀_map
    exact mul_ne_zero (C_ne_zero.mpr hd_ne) hp hP₀_map.symm
  have hcont_ne : P₀.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hP₀_ne
  refine ⟨P₀.primPart, (d : ℚ) / (P₀.content : ℚ), P₀.isPrimitive_primPart,
    div_ne_zero hd_ne (by exact_mod_cast hcont_ne), ?_⟩
  have hprim_eq : P₀ = C P₀.content * P₀.primPart := P₀.eq_C_content_mul_primPart
  have hmap_eq := congrArg (Polynomial.map (Int.castRingHom ℚ)) hprim_eq
  rw [Polynomial.map_mul, Polynomial.map_C, hP₀_map] at hmap_eq
  have hcQ : ((P₀.content : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hcont_ne
  have hmul : C ((P₀.content : ℤ) : ℚ) * (P₀.primPart.map (Int.castRingHom ℚ)) =
      C ((P₀.content : ℤ) : ℚ) * (C ((d : ℚ) / (P₀.content : ℚ)) * p) := by
    rw [← mul_assoc, ← C_mul, mul_div_cancel₀ _ hcQ]
    exact hmap_eq.symm
  exact mul_left_cancel₀ (C_ne_zero.mpr hcQ) hmul

private lemma exists_int_factors_of_rat_dvd (n : ℕ) {g : ℚ[X]} (_hg : g.Monic) (hdiv : g ∣ polyQ n) :
    ∃ A B : ℤ[X],
      A * B = ∑ k ∈ Finset.range (n + 1),
        C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k ∧
      A.coeff 0 = 1 ∧
      B.coeff 0 = 1 ∧
      A.natDegree = g.natDegree ∧
      B.natDegree = n - g.natDegree ∧
      A.reverse.Monic ∧
      A.reverse.natDegree = g.natDegree ∧
      A.reverse.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse := by
  set F : ℤ[X] := ∑ k ∈ Finset.range (n + 1),
    C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k
  have hF0 : F.coeff 0 = 1 := by
    rw [polyQZ_coeff, if_pos (Nat.zero_le n)]; norm_num [Nat.centralBinom]
  have hF0_ne : F.coeff 0 ≠ 0 := by rw [hF0]; norm_num
  have hFdeg : F.natDegree = n := polyQZ_natDegree n
  have hFrev_monic : F.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff]
    have htd : F.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hF0_ne)
    rw [Polynomial.trailingCoeff, htd, hF0]
  have hFrev_deg : F.reverse.natDegree = n := by
    have htd : F.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hF0_ne)
    rw [Polynomial.reverse_natDegree, htd, Nat.sub_zero, hFdeg]
  have hFrev_map : F.reverse.map (Int.castRingHom ℚ) = (polyQ n).reverse := by
    ext i
    rw [coeff_map, Polynomial.coeff_reverse, Polynomial.coeff_reverse, hFdeg, polyQ_natDegree,
      polyQZ_coeff]
    have hq := coeff_family true n (revAt n i)
    simp only [↓reduceIte] at hq
    rw [hq]
    split_ifs
    · exact (Int.cast_natCast _).trans (cQ_cast_rat (revAt n i))
    · simp
  obtain ⟨h, hh⟩ := hdiv
  have hp0 : (polyQ n).coeff 0 = 1 := by
    have hq := coeff_family true n 0
    simp only [↓reduceIte, Nat.zero_le, Nat.cast_zero, zero_add, div_one] at hq
    rw [hq]; norm_num [Nat.centralBinom]
  have hgh0 : g.coeff 0 * h.coeff 0 = 1 := by
    rw [← Polynomial.mul_coeff_zero, ← hh, hp0]
  have hg0 : g.coeff 0 ≠ 0 := left_ne_zero_of_mul (by rw [hgh0]; norm_num)
  have hrev_eq : (polyQ n).reverse = g.reverse * h.reverse := by
    rw [hh, Polynomial.reverse_mul_of_domain]
  have hgrev_ne : g.reverse ≠ 0 := by
    intro hz
    have h0 := congrArg (fun p : ℚ[X] => p.coeff g.natDegree) hz
    rw [Polynomial.coeff_reverse, revAt_le le_rfl, Nat.sub_self, coeff_zero] at h0
    exact hg0 h0
  obtain ⟨P, c, hPprim, hcne, hPmap⟩ := rat_to_int_prim g.reverse hgrev_ne
  have hP_dvd_map : P.map (Int.castRingHom ℚ) ∣ F.reverse.map (Int.castRingHom ℚ) := by
    rw [hPmap, hFrev_map, hrev_eq]
    refine ⟨C c⁻¹ * h.reverse, ?_⟩
    rw [mul_left_comm (C c * g.reverse) (C c⁻¹), ← mul_assoc (C c⁻¹), ← mul_assoc (C c⁻¹),
      ← C_mul, inv_mul_cancel₀ hcne, map_one, one_mul]
  have hP_dvd : P ∣ F.reverse :=
    (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P F.reverse hPprim).2 hP_dvd_map
  obtain ⟨Q, hPQ⟩ := hP_dvd
  have hlead_mul : P.leadingCoeff * Q.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hPQ, hFrev_monic.leadingCoeff]
  have hPu : IsUnit P.leadingCoeff := isUnit_of_dvd_one ⟨Q.leadingCoeff, hlead_mul.symm⟩
  have hPlc_sq : P.leadingCoeff * P.leadingCoeff = 1 := by
    rcases Int.isUnit_iff.mp hPu with h1 | h1 <;> rw [h1] <;> norm_num
  let A_rev : ℤ[X] := C P.leadingCoeff * P
  let B_rev : ℤ[X] := C P.leadingCoeff * Q
  have hA_rev_mul_B_rev : A_rev * B_rev = F.reverse := by
    dsimp [A_rev, B_rev]
    rw [mul_mul_mul_comm, ← C_mul, hPlc_sq, map_one, one_mul, ← hPQ]
  have hA_rev_monic : A_rev.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact hPlc_sq
  have hB_rev_monic : B_rev.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact hlead_mul
  have hrev0 : F.reverse.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_reverse, revAt_zero, hFdeg, polyQZ_coeff, if_pos le_rfl]
    exact_mod_cast cQ_ne_zero n
  have hAB0 : A_rev.coeff 0 * B_rev.coeff 0 ≠ 0 := by
    rwa [← Polynomial.mul_coeff_zero, hA_rev_mul_B_rev]
  have hA_rev0 : A_rev.coeff 0 ≠ 0 := left_ne_zero_of_mul hAB0
  have hB_rev0 : B_rev.coeff 0 ≠ 0 := right_ne_zero_of_mul hAB0
  have hg_td : g.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hg0)
  have hgrev_deg : g.reverse.natDegree = g.natDegree := by
    rw [Polynomial.reverse_natDegree, hg_td, Nat.sub_zero]
  have hgrev_lc : g.reverse.leadingCoeff = g.coeff 0 := by
    rw [Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff, hg_td]
  have hA_rev_map : A_rev.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse := by
    have h1 : A_rev.map (Int.castRingHom ℚ) = C ((P.leadingCoeff : ℚ) * c) * g.reverse := by
      dsimp [A_rev]
      rw [Polynomial.map_mul, Polynomial.map_C, hPmap, ← mul_assoc, ← C_mul]
      rfl
    have hlc1 : (A_rev.map (Int.castRingHom ℚ)).leadingCoeff = 1 :=
      (hA_rev_monic.map (Int.castRingHom ℚ)).leadingCoeff
    rw [h1, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hgrev_lc] at hlc1
    have hc_eq : (P.leadingCoeff : ℚ) * c = (g.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_left hlc1
    rw [h1, hc_eq]
  have hA_rev_deg : A_rev.natDegree = g.natDegree := by
    have h1 := hA_rev_monic.natDegree_map (Int.castRingHom ℚ)
    rw [hA_rev_map, Polynomial.natDegree_C_mul (inv_ne_zero hg0), hgrev_deg] at h1
    exact h1.symm
  have hB_rev_deg : B_rev.natDegree = n - g.natDegree := by
    have hsum : A_rev.natDegree + B_rev.natDegree = n := by
      rw [← hA_rev_monic.natDegree_mul hB_rev_monic, hA_rev_mul_B_rev, hFrev_deg]
    omega
  let A : ℤ[X] := A_rev.reverse
  let B : ℤ[X] := B_rev.reverse
  have hA_rev_td : A_rev.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hA_rev0)
  have hB_rev_td : B_rev.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hB_rev0)
  have hAB : A * B = F := by
    dsimp [A, B]
    rw [← Polynomial.reverse_mul_of_domain, hA_rev_mul_B_rev,
      reverse_reverse_of_coeff_zero_ne_zero hF0_ne]
  have hA_rev_rev : A.reverse = A_rev := reverse_reverse_of_coeff_zero_ne_zero hA_rev0
  have hA0 : A.coeff 0 = 1 := by
    dsimp [A]
    rw [Polynomial.coeff_zero_reverse]
    exact hA_rev_monic.leadingCoeff
  have hB0 : B.coeff 0 = 1 := by
    dsimp [B]
    rw [Polynomial.coeff_zero_reverse]
    exact hB_rev_monic.leadingCoeff
  have hA_deg : A.natDegree = g.natDegree := by
    dsimp [A]
    rw [Polynomial.reverse_natDegree, hA_rev_td, Nat.sub_zero, hA_rev_deg]
  have hB_deg : B.natDegree = n - g.natDegree := by
    dsimp [B]
    rw [Polynomial.reverse_natDegree, hB_rev_td, Nat.sub_zero, hB_rev_deg]
  exact ⟨A, B, hAB, hA0, hB0, hA_deg, hB_deg, hA_rev_rev ▸ hA_rev_monic,
    hA_rev_rev ▸ hA_rev_deg, hA_rev_rev ▸ hA_rev_map⟩

/- ### Part 4: Concrete 2-adic Dumas Theorems (`n = 7`, `n = 2^r + m`, `n = 2^r + 1`, `n = 2^r + 3`) -/

/-- Case `n = 7`: slope `(3, 7)` attains minimum `0` exclusively at `0` and `7`. -/
private lemma no_factor_seven {g : ℚ[X]} (hg : g.Monic) (hd1 : 2 ≤ g.natDegree) (hd2 : g.natDegree ≤ 3) :
    ¬ g ∣ polyQ 7 := by
  intro hdiv
  obtain ⟨A, B, hAB, _, _, hAdeg, hBdeg, _, _, _⟩ := exists_int_factors_of_rat_dvd 7 hg hdiv
  have hA_ne : A ≠ 0 := by intro h0; rw [h0, zero_mul] at hAB; exact polyQZ_ne_zero 7 hAB.symm
  have hB_ne : B ≠ 0 := by intro h0; rw [h0, mul_zero] at hAB; exact polyQZ_ne_zero 7 hAB.symm
  have hv7 : ∀ k, (A * B).coeff k ≠ 0 →
      (0 : ℤ) ≤ 7 * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - 3 * (k : ℤ) ∧
      (0 < k → k < 7 → 0 < 7 * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - 3 * (k : ℤ)) := by
    intro k hk
    rw [hAB, polyQZ_coeff] at hk ⊢
    have hk7 : k ≤ 7 := by by_contra! h; rw [if_neg (by omega)] at hk; exact hk rfl
    rw [if_pos hk7, Int.natAbs_natCast]
    interval_cases k
    · rw [v2_cQ_zero]; norm_num
    · rw [v2_cQ_one]; norm_num
    · have h2 := v2_cQ_ge_two (show 2 ≤ 2 by decide); constructor <;> [omega; (intro _ _; omega)]
    · have h2 := v2_cQ_ge_two (show 2 ≤ 3 by decide); constructor <;> [omega; (intro _ _; omega)]
    · rw [show (4 : ℕ) = 2 ^ 2 by decide, v2_cQ_pow2 (by decide)]; norm_num
    · have h5 := v2_cQ_pow2_add (r := 2) (j := 1) (by decide) (by decide)
      rw [show 2 ^ 2 + 1 = 5 by decide, v2_cQ_one] at h5
      rw [h5]; norm_num
    · have h6 := v2_cQ_pow2_add (r := 2) (j := 2) (by decide) (by decide)
      have h2 := v2_cQ_ge_two (show 2 ≤ 2 by decide)
      rw [show 2 ^ 2 + 2 = 6 by decide] at h6
      constructor <;> [omega; (intro _ _; omega)]
    · have h7 := v2_cQ_pow2_sub_one (r := 3) (by decide)
      rw [show 2 ^ 3 - 1 = 7 by decide] at h7
      rw [h7]; norm_num
  have h0_nz : (A * B).coeff 0 ≠ 0 := by
    rw [hAB, polyQZ_coeff, if_pos (by decide)]; exact_mod_cast cQ_ne_zero 0
  have h0_eq : (7 : ℤ) * (((A * B).coeff 0).natAbs.factorization 2 : ℤ) - 3 * (0 : ℕ) = 0 := by
    rw [hAB, polyQZ_coeff, if_pos (by decide), Int.natAbs_natCast, v2_cQ_zero]; norm_num
  have h7_nz : (A * B).coeff 7 ≠ 0 := by
    rw [hAB, polyQZ_coeff, if_pos le_rfl]; exact_mod_cast cQ_ne_zero 7
  have h7_eq : (7 : ℤ) * (((A * B).coeff 7).natAbs.factorization 2 : ℤ) - 3 * (7 : ℕ) = 0 := by
    rw [hAB, polyQZ_coeff, if_pos le_rfl, Int.natAbs_natCast]
    have h7 := v2_cQ_pow2_sub_one (r := 3) (by decide)
    rw [show 2 ^ 3 - 1 = 7 by decide] at h7
    rw [h7]; norm_num
  have h7_max : ∀ k, 7 < k → (A * B).coeff k ≠ 0 →
      (0 : ℤ) < 7 * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - 3 * (k : ℤ) := by
    intro k hk hnz
    exfalso; rw [hAB, polyQZ_coeff, if_neg (by omega)] at hnz; exact hnz rfl
  obtain ⟨_, _, LA, RA, LB, RB, _, hLsum, hRsum, _, hRAdeg, _, hRBdeg, hdvdA, _, _, _, _, _, _, _⟩ :=
    dumas_factor_bounds (p := 3) (q := 7) (by decide) (by decide) hA_ne hB_ne
      (fun k hk => (hv7 k hk).1) h0_nz h0_eq (fun k hk => by omega) h7_nz h7_eq h7_max
  have hLA0 : LA = 0 := by omega
  rw [hLA0, Nat.sub_zero] at hdvdA
  rcases hdvdA with ⟨k, hk⟩
  have hk0 : k = 0 := by nlinarith
  omega

/-- Uniform 2-adic structural theorem for `n = 2^r + m` (`3 ≤ r`, `1 ≤ m < 2^r`):
    eliminates the middle degree gap `m < g.natDegree < 2^(r - 1)`. -/
private lemma two_adic_deg_constraint {r m : ℕ} (hr : 3 ≤ r) (hm1 : 1 ≤ m) (hm2 : m < 2 ^ r)
    {g : ℚ[X]} (hg : g.Monic) (hdiv : g ∣ polyQ (2 ^ r + m)) :
    g.natDegree ≤ m ∨ 2 ^ (r - 1) ≤ g.natDegree := by
  set n := 2 ^ r + m
  set q := 2 ^ (r - 1)
  have hq_pos : 0 < q := by positivity
  have h2q : 2 * q = 2 ^ r := by dsimp [q]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hq4 : 4 ≤ q := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨A, B, hAB, _, _, hAdeg, hBdeg, _, _, _⟩ := exists_int_factors_of_rat_dvd n hg hdiv
  have hA_ne : A ≠ 0 := by intro h0; rw [h0, zero_mul] at hAB; exact polyQZ_ne_zero n hAB.symm
  have hB_ne : B ≠ 0 := by intro h0; rw [h0, mul_zero] at hAB; exact polyQZ_ne_zero n hAB.symm
  have hwt : ∀ k, (A * B).coeff k ≠ 0 →
      (0 : ℤ) ≤ (q : ℤ) * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - (1 : ℕ) * (k : ℤ) ∧
      (k ≠ 0 → k ≠ 2 ^ r →
        (0 : ℤ) < (q : ℤ) * (((A * B).coeff k).natAbs.factorization 2 : ℤ) - (1 : ℕ) * (k : ℤ)) := by
    intro k hk
    rw [hAB, polyQZ_coeff] at hk ⊢
    have hkn : k ≤ n := by by_contra! h; rw [if_neg (by omega)] at hk; exact hk rfl
    rw [if_pos hkn, Int.natAbs_natCast]
    by_cases hk0 : k = 0
    · subst hk0; rw [v2_cQ_zero]; simp
    by_cases hk1 : k = 1
    · subst hk1; rw [v2_cQ_one]; constructor <;> [omega; (intro _ _; omega)]
    by_cases hklt : k < 2 ^ r
    · have hv := v2_cQ_ge_two (show 2 ≤ k by omega)
      have hvZ : (2 : ℤ) * q ≤ (q : ℤ) * (((Nat.centralBinom k) ^ 2 / (k + 1)).factorization 2 : ℤ) := by
        have : (2 : ℤ) ≤ (((Nat.centralBinom k) ^ 2 / (k + 1)).factorization 2 : ℤ) := by exact_mod_cast hv
        nlinarith
      constructor <;> [omega; (intro _ _; omega)]
    by_cases hkeq : k = 2 ^ r
    · subst hkeq; rw [v2_cQ_pow2 (by omega)]
      constructor <;> [omega; (intro _ h; exact absurd rfl h)]
    by_cases hktop : k = 2 ^ (r + 1) - 1
    · have hv := v2_cQ_pow2_sub_one (r := r + 1) (by omega)
      rw [hktop, hv]
      have h4q : 4 * q = 2 ^ (r + 1) := by rw [pow_succ, ← h2q]; ring
      have hbound : (4 : ℤ) * q ≤ (q : ℤ) * ((r + 1 : ℕ) : ℤ) := by
        have : (4 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by exact_mod_cast (show 4 ≤ r + 1 by omega)
        nlinarith
      constructor <;> [omega; (intro _ _; omega)]
    · set j := k - 2 ^ r
      have hj_eq : k = 2 ^ r + j := by omega
      have hj1 : 1 ≤ j := by omega
      have hjt : j + 1 < 2 ^ r := by rw [pow_succ] at hktop; omega
      rw [hj_eq, v2_cQ_pow2_add hj1 hjt]
      by_cases hj_one : j = 1
      · rw [hj_one, v2_cQ_one]
        constructor <;> [omega; (intro _ _; omega)]
      · have hvj := v2_cQ_ge_two (show 2 ≤ j by omega)
        have h4q : (4 : ℤ) * q ≤
            (q : ℤ) * ((2 + ((Nat.centralBinom j) ^ 2 / (j + 1)).factorization 2 : ℕ) : ℤ) := by
          have : (4 : ℤ) ≤ ((2 + ((Nat.centralBinom j) ^ 2 / (j + 1)).factorization 2 : ℕ) : ℤ) := by
            exact_mod_cast (by omega : 4 ≤ 2 + ((Nat.centralBinom j) ^ 2 / (j + 1)).factorization 2)
          nlinarith
        constructor <;> [omega; (intro _ _; omega)]
  have h0_nz : (A * B).coeff 0 ≠ 0 := by
    rw [hAB, polyQZ_coeff, if_pos (Nat.zero_le n)]; exact_mod_cast cQ_ne_zero 0
  have h0_eq : (q : ℤ) * (((A * B).coeff 0).natAbs.factorization 2 : ℤ) - (1 : ℕ) * (0 : ℕ) = 0 := by
    rw [hAB, polyQZ_coeff, if_pos (Nat.zero_le n), Int.natAbs_natCast, v2_cQ_zero]; simp
  have h2r_nz : (A * B).coeff (2 ^ r) ≠ 0 := by
    rw [hAB, polyQZ_coeff, if_pos (by omega)]; exact_mod_cast cQ_ne_zero (2 ^ r)
  have h2r_eq : (q : ℤ) * (((A * B).coeff (2 ^ r)).natAbs.factorization 2 : ℤ) - (1 : ℕ) * (2 ^ r : ℕ) = 0 := by
    rw [hAB, polyQZ_coeff, if_pos (by omega), Int.natAbs_natCast, v2_cQ_pow2 (by omega)]
    push_cast; have : (2 : ℤ) * q = (2 ^ r : ℕ) := by exact_mod_cast h2q
    linarith
  obtain ⟨_, _, LA, RA, LB, RB, _, hLsum, hRsum, _, hRAdeg, _, hRBdeg, hdvdA, _, _, _, _, _, _, _⟩ :=
    dumas_factor_bounds (p := 1) (q := q) hq_pos (Nat.coprime_one_left q) hA_ne hB_ne
      (fun k hk => (hwt k hk).1) h0_nz h0_eq (fun k hk => by omega)
      h2r_nz h2r_eq (fun k hk hnz => (hwt k hnz).2 (by omega) (by omega))
  clear hAB hwt h0_nz h0_eq h2r_nz h2r_eq
  have hLA0 : LA = 0 := by omega
  rw [hLA0, Nat.sub_zero] at hdvdA
  rcases hdvdA with ⟨k, hk⟩
  by_cases hk0 : k = 0
  · left
    have hRA0 : RA = 0 := by rw [hk, hk0, mul_zero]
    have hRB_eq : RB = 2 ^ r := by omega
    have hleB : 2 ^ r ≤ n - g.natDegree := by rw [← hBdeg, ← hRB_eq]; exact hRBdeg
    omega
  · right
    have hk1 : 1 ≤ k := by omega
    have hq_le : q ≤ RA := by nlinarith
    omega

/-- Infinite family `n = 2^r + 1` (`r ≥ 3`): completely solved by the 2-adic Dumas theorem. -/
private lemma no_odd_factor_pow2_add_one {r : ℕ} (hr : 3 ≤ r) {g : ℚ[X]} (hg : g.Monic)
    (hd1 : 2 ≤ g.natDegree) (hd2 : g.natDegree ≤ (polyQ (2 ^ r + 1)).natDegree / 2)
    (hodd : Odd g.natDegree) : ¬ g ∣ polyQ (2 ^ r + 1) := by
  intro hdiv
  have h1lt : 1 < 2 ^ r := by
    have : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    omega
  have hc := two_adic_deg_constraint hr le_rfl h1lt hg hdiv
  rw [polyQ_natDegree] at hd2
  have h2q : 2 * 2 ^ (r - 1) = 2 ^ r := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rcases hc with hle | hge
  · omega
  · have heq : g.natDegree = 2 ^ (r - 1) := by omega
    have heven : Even g.natDegree := by
      rw [heq, even_iff_two_dvd]
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r - 1 ≠ 0)
      rw [hs, pow_succ]
      exact dvd_mul_left _ _
    exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- Infinite family `n = 2^r + 3` (`r ≥ 3`): combining slopes `1 / 2^(r - 1)` and `2 / 3` forces
    `g.natDegree = 3` and `v₂(A.coeff 0) = 2` for the monic reciprocal factor `A`. -/
private lemma pow2_add_three_forces_cubic_v2 {r : ℕ} (hr : 3 ≤ r) {g : ℚ[X]} (hg : g.Monic)
    (_hd1 : 2 ≤ g.natDegree) (hd2 : g.natDegree ≤ (polyQ (2 ^ r + 3)).natDegree / 2)
    (hodd : Odd g.natDegree) (hdiv : g ∣ polyQ (2 ^ r + 3)) :
    g.natDegree = 3 ∧
    ∃ A : ℤ[X], A.Monic ∧ A.natDegree = 3 ∧
      A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse ∧
      (A.coeff 0).natAbs.factorization 2 = 2 := by
  set n := 2 ^ r + 3
  set q := 2 ^ (r - 1)
  have hq_pos : 0 < q := by positivity
  have h2q : 2 * q = 2 ^ r := by dsimp [q]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hq4 : 4 ≤ q := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h8 : 8 ≤ 2 ^ r := by omega
  obtain ⟨U, V, hUV, hU0, _, hUdeg, hVdeg, hUrev_m, hUrev_deg, hUrev_map⟩ :=
    exists_int_factors_of_rat_dvd n hg hdiv
  have hU_ne : U ≠ 0 := by intro h0; rw [h0, zero_mul] at hUV; exact polyQZ_ne_zero n hUV.symm
  have hV_ne : V ≠ 0 := by intro h0; rw [h0, mul_zero] at hUV; exact polyQZ_ne_zero n hUV.symm
  -- First segment: slope (1, q) on [0, 2^r]
  have hwt1 : ∀ k, (U * V).coeff k ≠ 0 →
      (0 : ℤ) ≤ (q : ℤ) * (((U * V).coeff k).natAbs.factorization 2 : ℤ) - (1 : ℕ) * (k : ℤ) ∧
      (k ≠ 0 → k ≠ 2 ^ r →
        (0 : ℤ) < (q : ℤ) * (((U * V).coeff k).natAbs.factorization 2 : ℤ) - (1 : ℕ) * (k : ℤ)) := by
    intro k hk
    rw [hUV, polyQZ_coeff] at hk ⊢
    have hkn : k ≤ n := by by_contra! h; rw [if_neg (by omega)] at hk; exact hk rfl
    rw [if_pos hkn, Int.natAbs_natCast]
    by_cases hk0 : k = 0
    · subst hk0; rw [v2_cQ_zero]; simp
    by_cases hk1 : k = 1
    · subst hk1; rw [v2_cQ_one]; constructor <;> [omega; (intro _ _; omega)]
    by_cases hklt : k < 2 ^ r
    · have hv := v2_cQ_ge_two (show 2 ≤ k by omega)
      have hvZ : (2 : ℤ) * q ≤ (q : ℤ) * (((Nat.centralBinom k) ^ 2 / (k + 1)).factorization 2 : ℤ) := by
        have : (2 : ℤ) ≤ (((Nat.centralBinom k) ^ 2 / (k + 1)).factorization 2 : ℤ) := by exact_mod_cast hv
        nlinarith
      constructor <;> [omega; (intro _ _; omega)]
    by_cases hkeq : k = 2 ^ r
    · subst hkeq; rw [v2_cQ_pow2 (by omega)]
      constructor <;> [omega; (intro _ h; exact absurd rfl h)]
    · set j := k - 2 ^ r
      have hj_eq : k = 2 ^ r + j := by omega
      have hj1 : 1 ≤ j := by omega
      have hjt : j + 1 < 2 ^ r := by omega
      rw [hj_eq, v2_cQ_pow2_add hj1 hjt]
      by_cases hj_one : j = 1
      · rw [hj_one, v2_cQ_one]
        constructor <;> [omega; (intro _ _; omega)]
      · have hvj := v2_cQ_ge_two (show 2 ≤ j by omega)
        have h4q : (4 : ℤ) * q ≤
            (q : ℤ) * ((2 + ((Nat.centralBinom j) ^ 2 / (j + 1)).factorization 2 : ℕ) : ℤ) := by
          have : (4 : ℤ) ≤ ((2 + ((Nat.centralBinom j) ^ 2 / (j + 1)).factorization 2 : ℕ) : ℤ) := by
            exact_mod_cast (by omega : 4 ≤ 2 + ((Nat.centralBinom j) ^ 2 / (j + 1)).factorization 2)
          nlinarith
        constructor <;> [omega; (intro _ _; omega)]
  have h0_nz : (U * V).coeff 0 ≠ 0 := by
    rw [hUV, polyQZ_coeff, if_pos (Nat.zero_le n)]; exact_mod_cast cQ_ne_zero 0
  have h0_eq : (q : ℤ) * (((U * V).coeff 0).natAbs.factorization 2 : ℤ) - (1 : ℕ) * (0 : ℕ) = 0 := by
    rw [hUV, polyQZ_coeff, if_pos (Nat.zero_le n), Int.natAbs_natCast, v2_cQ_zero]; simp
  have h2r_nz : (U * V).coeff (2 ^ r) ≠ 0 := by
    rw [hUV, polyQZ_coeff, if_pos (by omega)]; exact_mod_cast cQ_ne_zero (2 ^ r)
  have h2r_eq1 : (q : ℤ) * (((U * V).coeff (2 ^ r)).natAbs.factorization 2 : ℤ) - (1 : ℕ) * (2 ^ r : ℕ) = 0 := by
    rw [hUV, polyQZ_coeff, if_pos (by omega), Int.natAbs_natCast, v2_cQ_pow2 (by omega)]
    push_cast; have : (2 : ℤ) * q = (2 ^ r : ℕ) := by exact_mod_cast h2q
    linarith
  obtain ⟨mU1, mV1, LU1, RU1, LV1, RV1, _, hLsum1, hRsum1, hLU1_le, hRU1_deg, hLV1_le, hRV1_deg,
      hdvdU1, _, hU1_ge, hV1_ge, _, hRU1_att, _, hRV1_att⟩ :=
    dumas_factor_bounds (p := 1) (q := q) hq_pos (Nat.coprime_one_left q) hU_ne hV_ne
      (fun k hk => (hwt1 k hk).1) h0_nz h0_eq (fun k hk => by omega)
      h2r_nz h2r_eq1 (fun k hk hnz => (hwt1 k hnz).2 (by omega) (by omega))
  clear hwt1 h0_nz h0_eq h2r_eq1
  -- Second segment: slope (2, 3) on [2^r, 2^r + 3]
  have hv3 : ((Nat.centralBinom 3) ^ 2 / (3 + 1)).factorization 2 = 2 := by
    have h : (Nat.centralBinom 3) ^ 2 / (3 + 1) = 100 := by decide
    rw [h]
    have h100 : (100 : ℕ) = 2 ^ 2 * 25 := by norm_num
    rw [h100, Nat.factorization_mul (by decide) (by decide), Finsupp.coe_add, Pi.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 25)]
  have h8Z : (8 : ℤ) ≤ (2 ^ r : ℤ) := by exact_mod_cast h8
  have hwt2 : ∀ k, (U * V).coeff k ≠ 0 →
      (6 - 2 * (2 ^ r : ℤ)) ≤ 3 * (((U * V).coeff k).natAbs.factorization 2 : ℤ) - 2 * (k : ℤ) ∧
      (k ≠ 2 ^ r → k ≠ n →
        (6 - 2 * (2 ^ r : ℤ)) < 3 * (((U * V).coeff k).natAbs.factorization 2 : ℤ) - 2 * (k : ℤ)) := by
    intro k hk
    rw [hUV, polyQZ_coeff] at hk ⊢
    have hkn : k ≤ n := by by_contra! h; rw [if_neg (by omega)] at hk; exact hk rfl
    rw [if_pos hkn, Int.natAbs_natCast]
    by_cases hk0 : k = 0
    · subst hk0; rw [v2_cQ_zero]; constructor <;> [linarith; (intro _ _; linarith)]
    by_cases hk1 : k = 1
    · subst hk1; rw [v2_cQ_one]; constructor <;> [linarith; (intro _ _; linarith)]
    by_cases hklt : k < 2 ^ r
    · have hv := v2_cQ_ge_two (show 2 ≤ k by omega)
      have hvZ : (2 : ℤ) ≤ (((Nat.centralBinom k) ^ 2 / (k + 1)).factorization 2 : ℤ) := by exact_mod_cast hv
      have hkZ : (k : ℤ) + 1 ≤ (2 ^ r : ℤ) := by exact_mod_cast (show k + 1 ≤ 2 ^ r by omega)
      constructor <;> [linarith; (intro _ _; linarith)]
    by_cases hkeq : k = 2 ^ r
    · subst hkeq; rw [v2_cQ_pow2 (by omega)]
      push_cast; constructor <;> [linarith; (intro h _; exact absurd rfl h)]
    by_cases hkp1 : k = 2 ^ r + 1
    · rw [hkp1, v2_cQ_pow2_add (by decide) (by omega), v2_cQ_one]
      push_cast; constructor <;> [linarith; (intro _ _; linarith)]
    by_cases hkp2 : k = 2 ^ r + 2
    · have hv2 := v2_cQ_ge_two (show 2 ≤ 2 by decide)
      have hv2Z : (2 : ℤ) ≤ (((Nat.centralBinom 2) ^ 2 / (2 + 1)).factorization 2 : ℤ) := by exact_mod_cast hv2
      rw [hkp2, v2_cQ_pow2_add (by decide) (by omega)]
      push_cast; constructor <;> [linarith; (intro _ _; linarith)]
    · have hkp3 : k = 2 ^ r + 3 := by omega
      rw [hkp3, v2_cQ_pow2_add (by decide) (by omega), hv3]
      push_cast; constructor <;> [linarith; (intro _ h; exact absurd rfl h)]
  have h2r_eq2 : ((3 : ℕ) : ℤ) * (((U * V).coeff (2 ^ r)).natAbs.factorization 2 : ℤ) -
      ((2 : ℕ) : ℤ) * ((2 ^ r : ℕ) : ℤ) = 6 - 2 * (2 ^ r : ℤ) := by
    rw [hUV, polyQZ_coeff, if_pos (by omega), Int.natAbs_natCast, v2_cQ_pow2 (by omega)]
    push_cast; ring
  have hn_nz : (U * V).coeff n ≠ 0 := by
    rw [hUV, polyQZ_coeff, if_pos le_rfl]; exact_mod_cast cQ_ne_zero n
  have hn_eq2 : ((3 : ℕ) : ℤ) * (((U * V).coeff n).natAbs.factorization 2 : ℤ) -
      ((2 : ℕ) : ℤ) * (n : ℤ) = 6 - 2 * (2 ^ r : ℤ) := by
    rw [hUV, polyQZ_coeff, if_pos le_rfl, Int.natAbs_natCast]
    have : n = 2 ^ r + 3 := rfl
    rw [this, v2_cQ_pow2_add (by decide) (by omega), hv3]
    push_cast; ring
  have hn_max2 : ∀ k, n < k → (U * V).coeff k ≠ 0 →
      (6 - 2 * (2 ^ r : ℤ)) < ((3 : ℕ) : ℤ) * (((U * V).coeff k).natAbs.factorization 2 : ℤ) -
        ((2 : ℕ) : ℤ) * (k : ℤ) := by
    intro k hk hnz
    exfalso; rw [hUV, polyQZ_coeff, if_neg (by omega)] at hnz; exact hnz rfl
  obtain ⟨mU2, mV2, LU2, RU2, LV2, RV2, _, hLsum2, hRsum2, hLU2_le, hRU2_deg, hLV2_le, hRV2_deg,
      hdvdU2, _, hU2_ge, hV2_ge, hLU2_att, hRU2_att, hLV2_att, _⟩ :=
    dumas_factor_bounds (p := 2) (q := 3) (by decide) (by decide) hU_ne hV_ne
      (fun k hk => by simpa using (hwt2 k hk).1) h2r_nz h2r_eq2
      (fun k hk hnz => by simpa using (hwt2 k hnz).2 (by omega) (by omega))
      hn_nz hn_eq2 hn_max2
  clear hUV hwt2 h2r_nz h2r_eq2 hn_nz hn_eq2 hn_max2 hv3 h8Z
  -- Convexity: RU1 ≤ LU2 and RV1 ≤ LV2 (since 1/q < 2/3, i.e., 3 < 2*q)
  have hRU1_le_LU2 : RU1 ≤ LU2 := by
    have h1 := hU1_ge LU2 hLU2_att.1
    have h2 := hU2_ge RU1 hRU1_att.1
    have h3 := hRU1_att.2
    have h4 := hLU2_att.2
    push_cast at h1 h2 h3 h4
    have hqZ : (0 : ℤ) < q := by exact_mod_cast hq_pos
    have h3lt : (3 : ℤ) < 2 * q := by exact_mod_cast (show 3 < 2 * q by omega)
    have hcomb : (2 * (q : ℤ) - 3) * (RU1 : ℤ) ≤ (2 * (q : ℤ) - 3) * (LU2 : ℤ) := by
      nlinarith only [h1, h2, h3, h4, hqZ]
    exact_mod_cast le_of_mul_le_mul_left hcomb (by linarith only [h3lt])
  have hRV1_le_LV2 : RV1 ≤ LV2 := by
    have h1 := hV1_ge LV2 hLV2_att.1
    have h2 := hV2_ge RV1 hRV1_att.1
    have h3 := hRV1_att.2
    have h4 := hLV2_att.2
    push_cast at h1 h2 h3 h4
    have hqZ : (0 : ℤ) < q := by exact_mod_cast hq_pos
    have h3lt : (3 : ℤ) < 2 * q := by exact_mod_cast (show 3 < 2 * q by omega)
    have hcomb : (2 * (q : ℤ) - 3) * (RV1 : ℤ) ≤ (2 * (q : ℤ) - 3) * (LV2 : ℤ) := by
      nlinarith only [h1, h2, h3, h4, hqZ]
    exact_mod_cast le_of_mul_le_mul_left hcomb (by linarith only [h3lt])
  clear hU1_ge hV1_ge hU2_ge hV2_ge hRU1_att hRV1_att hLV2_att
  -- Since RU1 + RV1 = 2^r = LU2 + LV2, we get RU1 = LU2
  have heqU : RU1 = LU2 := by linarith only [hRsum1, hLsum2, hRU1_le_LU2, hRV1_le_LV2]
  -- Since RU2 + RV2 = n = U.natDegree + V.natDegree, RU2 = U.natDegree
  rw [polyQ_natDegree] at hd2
  have hdeg_le : g.natDegree ≤ n := by linarith only [hd2, Nat.div_le_self n 2]
  have hdeg_sum : U.natDegree + V.natDegree = n := by
    rw [hUdeg, hVdeg]; exact Nat.add_sub_of_le hdeg_le
  have hRU2_eq : RU2 = U.natDegree := by linarith only [hRsum2, hRU2_deg, hRV2_deg, hdeg_sum]
  have hLU1_0 : LU1 = 0 := by linarith only [hLsum1]
  rw [hLU1_0, Nat.sub_zero] at hdvdU1
  rcases hdvdU1 with ⟨k1, hk1⟩
  rcases hdvdU2 with ⟨k2, hk2⟩
  have hspan2_le : RU2 - LU2 ≤ 3 := by
    have : (RU2 - LU2) + (RV2 - LV2) = 3 := by
      have h1 : LU2 + (RU2 - LU2) = RU2 := Nat.add_sub_of_le hLU2_le
      have h2 : LV2 + (RV2 - LV2) = RV2 := Nat.add_sub_of_le hLV2_le
      have hn_def : n = 2 ^ r + 3 := rfl
      linarith only [h1, h2, hLsum2, hRsum2, hn_def]
    linarith only [this]
  have hk2_val : k2 = 0 ∨ k2 = 1 := by omega
  have hdeg_split : U.natDegree = q * k1 + 3 * k2 := by
    have : LU2 + (RU2 - LU2) = RU2 := Nat.add_sub_of_le hLU2_le
    linarith only [this, heqU, hRU2_eq, hk1, hk2]
  have hq_even : Even q := by
    dsimp [q]
    rw [even_iff_two_dvd]
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r - 1 ≠ 0)
    rw [hs, pow_succ]
    exact dvd_mul_left _ _
  have hk2_one : k2 = 1 := by
    rcases hk2_val with rfl | rfl
    · exfalso
      have hev : Even g.natDegree := by
        rw [← hUdeg, hdeg_split, mul_zero, add_zero]
        exact hq_even.mul_right k1
      exact (Nat.not_even_iff_odd.mpr hodd) hev
    · rfl
  have hk1_zero : k1 = 0 := by
    by_contra! hne
    have hq_le : q ≤ q * k1 := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hne)
    have hdiv2 : n / 2 = q + 1 := by
      have hn_def : n = 2 ^ r + 3 := rfl
      omega
    linarith only [hq_le, hdeg_split, hk2_one, hUdeg, hd2, hdiv2]
  have hdeg3 : g.natDegree = 3 := by
    rw [← hUdeg, hdeg_split, hk1_zero, hk2_one]; norm_num
  -- Extract v2Z (U.coeff 3) = 2 from LU2 = 0, RU2 = 3
  have hLU2_0 : LU2 = 0 := by rw [← heqU, hk1, hk1_zero, mul_zero]
  have hRU2_3 : RU2 = 3 := by rw [hRU2_eq, hUdeg, hdeg3]
  have h0_val : (U.coeff 0).natAbs.factorization 2 = 0 := by rw [hU0]; simp
  have hv3_U : (U.coeff 3).natAbs.factorization 2 = 2 := by
    have hL := hLU2_att.2
    have hR := hRU2_att.2
    rw [hLU2_0, h0_val] at hL
    rw [hRU2_3] at hR
    push_cast at hL hR
    have hZ : ((U.coeff 3).natAbs.factorization 2 : ℤ) = 2 := by linarith only [hL, hR]
    exact_mod_cast hZ
  have hrev_c0 : U.reverse.coeff 0 = U.coeff 3 := by
    rw [Polynomial.coeff_zero_reverse, Polynomial.leadingCoeff, hUdeg, hdeg3]
  refine ⟨hdeg3, U.reverse, hUrev_m, hUrev_deg.trans hdeg3, hUrev_map, ?_⟩
  rw [hrev_c0]
  exact hv3_U

/- ### Part 5: Elementary Abel Root-Annulus Theorem and Cubic Factor Exclusion -/

private lemma tQ_succ (k : ℕ) :
    (((Nat.centralBinom (k + 1)) ^ 2 / (k + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (k + 1) =
      (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k) := by
  have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have h' : (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) / ((k : ℝ) + 1) :=
    (eq_div_iff hk).2 (by linarith only [h])
  rw [cQ_cast_real (k + 1), cQ_cast_real k, h', pow_succ]
  push_cast
  field_simp
  ring

private lemma tQ_le_inv_two_sq {k : ℕ} (hk : 1 ≤ k) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k ≤ 1 / (2 * ((k : ℝ) + 1) ^ 2) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : (Nat.centralBinom 1) ^ 2 / (1 + 1) = 2 := by decide
    rw [h1]; norm_num
  | succ k hk ih =>
    rw [tQ_succ]
    have hpos : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
    calc
      (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
          ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k)
        ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            (1 / (2 * ((k : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_left ih hpos
      _ ≤ 1 / (2 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have hk0 : (0 : ℝ) ≤ k := by positivity
          nlinarith [sq_nonneg ((k : ℝ) + 1), pow_nonneg hk0 3]

private lemma tQ_ge_inv_four_mul {k : ℕ} (hk : 1 ≤ k) :
    1 / (4 * (k : ℝ) * ((k : ℝ) + 1)) ≤
      (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : (Nat.centralBinom 1) ^ 2 / (1 + 1) = 2 := by decide
    rw [h1]; norm_num
  | succ k hk ih =>
    rw [tQ_succ]
    have hpos : 0 ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
    calc
      1 / (4 * ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1))
        ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            (1 / (4 * (k : ℝ) * ((k : ℝ) + 1))) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith [sq_nonneg ((k : ℝ) + 1), pow_nonneg (show (0 : ℝ) ≤ k by linarith) 3]
      _ ≤ (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left ih hpos

private lemma tQ_sub_pos (k : ℕ) :
    0 < (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k -
        (((Nat.centralBinom (k + 1)) ^ 2 / (k + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (k + 1) := by
  rw [tQ_succ]
  have hlt : (2 * (k : ℝ) + 1) ^ 2 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have htk : 0 < (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k := by
    have : (0 : ℝ) < ((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) := by exact_mod_cast cQ_pos k
    positivity
  have := mul_lt_mul_of_pos_right hlt htk
  linarith

private lemma tQ_diff_le_inv_cube {k : ℕ} (hk : 2 ≤ k) :
    (((Nat.centralBinom (k - 1)) ^ 2 / (k - 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (k - 1) -
      (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k ≤ 1 / (k : ℝ) ^ 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub : 2 + m - 1 = m + 1 := by omega
  have hadd : 2 + m = (m + 1) + 1 := by omega
  rw [hsub, hadd]
  let tm : ℝ := (((Nat.centralBinom (m + 1)) ^ 2 / (m + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (m + 1)
  have htk : tm ≤ 1 / (2 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2) := tQ_le_inv_two_sq (by omega)
  have hfact : tm -
      (((Nat.centralBinom (m + 1 + 1)) ^ 2 / (m + 1 + 1 + 1) : ℕ) : ℝ) / (16 : ℝ) ^ (m + 1 + 1) =
      (8 * ((m + 1 : ℕ) : ℝ) + 7) /
        (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) * tm := by
    dsimp [tm]
    rw [tQ_succ (m + 1)]
    field_simp
    ring
  change tm - _ ≤ _
  rw [hfact]
  have hpos : 0 ≤ (8 * ((m + 1 : ℕ) : ℝ) + 7) /
      (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) := by positivity
  calc
    (8 * ((m + 1 : ℕ) : ℝ) + 7) /
        (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) * tm
      ≤ (8 * ((m + 1 : ℕ) : ℝ) + 7) /
          (4 * (((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2)) *
          (1 / (2 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) := mul_le_mul_of_nonneg_left htk hpos
    _ ≤ 1 / (((m + 1 + 1 : ℕ) : ℝ)) ^ 3 := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hm0 : (0 : ℝ) ≤ m := by positivity
        nlinarith [sq_nonneg ((m : ℝ) + 2), pow_nonneg hm0 3]

private lemma polyQ_eval_complex (n : ℕ) (z : ℂ) :
    ((polyQ n).map (algebraMap ℚ ℂ)).eval z =
      ∑ k ∈ Finset.range (n + 1),
        (((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k : ℝ) : ℂ) * (16 * z) ^ k := by
  rw [polyQ, Polynomial.map_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    eq_ratCast]
  have h1 : (((Nat.centralBinom k : ℚ) ^ 2 / ((k : ℚ) + 1) : ℚ) : ℂ) =
      (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℂ) := by
    rw [← cQ_cast_rat k]
    norm_cast
  rw [h1]
  push_cast
  rw [mul_pow]
  field_simp

private lemma polyQ_root_norm_gt (n : ℕ) {z : ℂ}
    (hz : ((polyQ n).map (algebraMap ℚ ℂ)).eval z = 0) :
    1 / 16 < ‖z‖ := by
  let tQ (k : ℕ) : ℝ := (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k
  have ht0 : tQ 0 = 1 := by dsimp [tQ]; norm_num [Nat.centralBinom]
  have ht_pos : ∀ k, 0 < tQ k := fun k => by
    dsimp [tQ]
    have : (0 : ℝ) < ((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) := by exact_mod_cast cQ_pos k
    positivity
  have hsum_lt : ∑ k ∈ Finset.Icc 1 n, tQ k < 1 / 2 := by
    have htele : ∀ j : ℕ, ∑ k ∈ Finset.Icc 1 j, (1 / (2 * (k : ℝ) * ((k : ℝ) + 1))) =
        1 / 2 - 1 / (2 * ((j : ℝ) + 1)) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
          ext x; simp [Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp), ih]
        push_cast; field_simp; ring
    calc
      ∑ k ∈ Finset.Icc 1 n, tQ k
        ≤ ∑ k ∈ Finset.Icc 1 n, (1 / (2 * (k : ℝ) * ((k : ℝ) + 1))) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          calc
            tQ k ≤ 1 / (2 * ((k : ℝ) + 1) ^ 2) := tQ_le_inv_two_sq hk1
            _ ≤ 1 / (2 * (k : ℝ) * ((k : ℝ) + 1)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hk0 : (0 : ℝ) ≤ k := by positivity
                nlinarith
      _ = 1 / 2 - 1 / (2 * ((n : ℝ) + 1)) := htele n
      _ < 1 / 2 := by
        have hpos : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
        linarith
  by_contra! hle
  have hw : ‖16 * z‖ ≤ 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  rw [polyQ_eval_complex, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)] at hz
  change (tQ 0 : ℂ) * (16 * z) ^ 0 + ∑ k ∈ Finset.Ico 1 (n + 1), (tQ k : ℂ) * (16 * z) ^ k = 0 at hz
  rw [ht0] at hz
  have hsum_eq : ∑ k ∈ Finset.Ico 1 (n + 1), (tQ k : ℂ) * (16 * z) ^ k = -1 := by
    simp only [Complex.ofReal_one, pow_zero, mul_one] at hz
    linear_combination hz
  have hnorm1 : 1 = ‖∑ k ∈ Finset.Ico 1 (n + 1), (tQ k : ℂ) * (16 * z) ^ k‖ := by
    rw [hsum_eq, norm_neg, norm_one]
  have hico : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hico] at hnorm1
  have hle_sum : ‖∑ k ∈ Finset.Icc 1 n, (tQ k : ℂ) * (16 * z) ^ k‖ ≤ ∑ k ∈ Finset.Icc 1 n, tQ k := by
    calc
      ‖∑ k ∈ Finset.Icc 1 n, (tQ k : ℂ) * (16 * z) ^ k‖
        ≤ ∑ k ∈ Finset.Icc 1 n, ‖(tQ k : ℂ) * (16 * z) ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, tQ k := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht_pos k).le, norm_pow]
        have hpow : ‖16 * z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
        nlinarith [ht_pos k]
  linarith

private lemma abel_root_norm_lt {D n : ℕ} (hD : 0 < D) (hn : 4 ≤ n)
    (h1 : 64 * D * n < (n + 1) ^ 2)
    (h2 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (D : ℝ)) ^ (n + 1 - n / 2))
    {z : ℂ} (hz : ((polyQ n).map (algebraMap ℚ ℂ)).eval z = 0) :
    ‖16 * z‖ < 1 + 1 / (D : ℝ) := by
  let tQ (k : ℕ) : ℝ := (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) / (16 : ℝ) ^ k
  have ht0 : tQ 0 = 1 := by dsimp [tQ]; norm_num [Nat.centralBinom]
  have ht_pos : ∀ k, 0 < tQ k := fun k => by
    dsimp [tQ]
    have : (0 : ℝ) < ((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) := by exact_mod_cast cQ_pos k
    positivity
  have habel_id : ∀ j : ℕ, ∀ w : ℂ,
      (1 - w) * (∑ k ∈ Finset.range (j + 1), (tQ k : ℂ) * w ^ k) =
        1 - (∑ k ∈ Finset.Icc 1 j, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)) -
          (tQ j : ℂ) * w ^ (j + 1) := by
    intro j w
    induction j with
    | zero => simp [ht0]
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
        ext x; simp [Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel, Complex.ofReal_sub]
      ring
  by_contra! hge
  set w : ℂ := 16 * z
  set s : ℝ := ‖w‖
  have hs_ge : 1 + 1 / (D : ℝ) ≤ s := hge
  have hs1 : 1 < s := by
    have : (0 : ℝ) < 1 / (D : ℝ) := by positivity
    linarith
  have hs0 : 0 < s := by linarith
  have habel := habel_id n w
  have heval : ∑ k ∈ Finset.range (n + 1), (tQ k : ℂ) * w ^ k = 0 := by
    simpa [tQ, w] using (polyQ_eval_complex n z).symm.trans hz
  rw [heval, mul_zero] at habel
  have htn_eq : (tQ n : ℂ) * w ^ (n + 1) =
      1 - ∑ k ∈ Finset.Icc 1 n, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k) :=
    (sub_eq_zero.mp habel.symm).symm
  have htn_le : tQ n * s ^ (n + 1) ≤ 1 + ∑ k ∈ Finset.Icc 1 n, (tQ (k - 1) - tQ k) * s ^ k := by
    have hnorm := congrArg norm htn_eq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht_pos n).le, norm_pow] at hnorm
    rw [hnorm]
    calc
      ‖(1 : ℂ) - ∑ k ∈ Finset.Icc 1 n, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)‖
        ≤ ‖(1 : ℂ)‖ + ‖∑ k ∈ Finset.Icc 1 n, (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)‖ :=
          norm_sub_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.Icc 1 n, ‖(((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k)‖ := by
          rw [norm_one]
          linarith [norm_sum_le (Finset.Icc 1 n) (fun k => (((tQ (k - 1) - tQ k : ℝ) : ℂ) * w ^ k))]
      _ = 1 + ∑ k ∈ Finset.Icc 1 n, (tQ (k - 1) - tQ k) * s ^ k := by
          congr 1
          apply Finset.sum_congr rfl
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hpos : 0 ≤ tQ (k - 1) - tQ k := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            exact (tQ_sub_pos j).le
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, norm_pow]
  set m : ℕ := n / 2
  have hmn : m ≤ n := by omega
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
    ext x; simp [Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj] at htn_le
  have hpart1 : ∑ k ∈ Finset.Icc 1 m, (tQ (k - 1) - tQ k) * s ^ k < s ^ m := by
    have htele : ∀ j : ℕ, ∑ k ∈ Finset.Icc 1 j, (tQ (k - 1) - tQ k) = 1 - tQ j := by
      intro j
      induction j with
      | zero => simp [ht0]
      | succ j ih =>
        rw [show Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) by
          ext x; simp [Finset.mem_Icc]; omega]
        rw [Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]; ring
    calc
      ∑ k ∈ Finset.Icc 1 m, (tQ (k - 1) - tQ k) * s ^ k
        ≤ ∑ k ∈ Finset.Icc 1 m, (tQ (k - 1) - tQ k) * s ^ m := by
          apply Finset.sum_le_sum
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
          have hpos : 0 ≤ tQ (k - 1) - tQ k := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
            exact (tQ_sub_pos j).le
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1.le hkm) hpos
      _ = (1 - tQ m) * s ^ m := by rw [← Finset.sum_mul, htele m]
      _ < 1 * s ^ m := mul_lt_mul_of_pos_right (by linarith [ht_pos m]) (pow_pos hs0 m)
      _ = s ^ m := one_mul _
  have hgeom_all : ∀ j : ℕ, m ≤ j →
      (s - 1) * ∑ k ∈ Finset.Icc (m + 1) j, s ^ k = s ^ (j + 1) - s ^ (m + 1) := by
    intro j hmj
    induction j, hmj using Nat.le_induction with
    | base =>
      have : Finset.Icc (m + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty, mul_zero, sub_self]
    | succ k hmk ih =>
      rw [show Finset.Icc (m + 1) (k + 1) = insert (k + 1) (Finset.Icc (m + 1) k) by
        ext x; simp [Finset.mem_Icc]; omega]
      rw [Finset.sum_insert (by simp), mul_add, ih]
      ring
  have hgeom := hgeom_all n hmn
  have hpart2 : ∑ k ∈ Finset.Icc (m + 1) n, (tQ (k - 1) - tQ k) * s ^ k <
      ((D : ℝ) / ((m : ℝ) + 1) ^ 3) * s ^ (n + 1) := by
    have hsum_le : ∑ k ∈ Finset.Icc (m + 1) n, (tQ (k - 1) - tQ k) * s ^ k ≤
        (1 / ((m : ℝ) + 1) ^ 3) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hkm : m + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : 2 ≤ k := by omega
      have hdiff : tQ (k - 1) - tQ k ≤ 1 / (k : ℝ) ^ 3 := tQ_diff_le_inv_cube hk2
      have hinv : 1 / (k : ℝ) ^ 3 ≤ 1 / ((m : ℝ) + 1) ^ 3 := by
        apply one_div_le_one_div_of_le (by positivity)
        have hmkR : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkm
        gcongr
      exact mul_le_mul_of_nonneg_right (hdiff.trans hinv) (pow_nonneg hs0.le k)
    have hsum_lt : ∑ k ∈ Finset.Icc (m + 1) n, s ^ k < (D : ℝ) * s ^ (n + 1) := by
      have hsm : 0 < s ^ (m + 1) := pow_pos hs0 (m + 1)
      have hs1_ge : 1 / (D : ℝ) ≤ s - 1 := by linarith
      have hmul : (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k ≤
          (s - 1) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k :=
        mul_le_mul_of_nonneg_right hs1_ge (Finset.sum_nonneg fun _ _ => pow_nonneg hs0.le _)
      rw [hgeom] at hmul
      have hlt' : (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k < s ^ (n + 1) := by linarith
      have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
      rwa [one_div, inv_mul_lt_iff₀ hDpos] at hlt'
    calc
      ∑ k ∈ Finset.Icc (m + 1) n, (tQ (k - 1) - tQ k) * s ^ k
        ≤ (1 / ((m : ℝ) + 1) ^ 3) * ∑ k ∈ Finset.Icc (m + 1) n, s ^ k := hsum_le
      _ < (1 / ((m : ℝ) + 1) ^ 3) * ((D : ℝ) * s ^ (n + 1)) :=
          mul_lt_mul_of_pos_left hsum_lt (by positivity)
      _ = ((D : ℝ) / ((m : ℝ) + 1) ^ 3) * s ^ (n + 1) := by ring
  have htn_lb : 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) ≤ tQ n := tQ_ge_inv_four_mul (by omega)
  have h1_le_sm : (1 : ℝ) ≤ s ^ m := one_le_pow₀ hs1.le
  have hpow_ge : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ s ^ (n + 1 - m) :=
    h2.trans (pow_le_pow_left₀ (by positivity) hs_ge _)
  have hpart1_total : 1 + s ^ m ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) := by
    have hsplit_pow : s ^ (n + 1) = s ^ m * s ^ (n + 1 - m) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hsplit_pow]
    have h2' : 2 ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1 - m) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hmul : 2 * s ^ m ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * (s ^ m * s ^ (n + 1 - m)) := by
      rw [← mul_assoc, mul_comm (1 / _), mul_assoc]
      nlinarith [pow_pos hs0 m]
    linarith
  have hpart2_coeff : (D : ℝ) / ((m : ℝ) + 1) ^ 3 < 1 / (8 * (n : ℝ) * ((n : ℝ) + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h2m : (n : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by exact_mod_cast (show n + 1 ≤ 2 * (m + 1) by omega)
    have hcube : ((n : ℝ) + 1) ^ 3 ≤ 8 * ((m : ℝ) + 1) ^ 3 := by
      have : ((n : ℝ) + 1) ^ 3 ≤ (2 * ((m : ℝ) + 1)) ^ 3 := by gcongr
      linarith
    have h1R : 64 * (D : ℝ) * (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by exact_mod_cast h1
    have h1R' : 64 * (D : ℝ) * (n : ℝ) * ((n : ℝ) + 1) < ((n : ℝ) + 1) ^ 3 := by
      nlinarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity]
    nlinarith
  have hpart2_total : ((D : ℝ) / ((m : ℝ) + 1) ^ 3) * s ^ (n + 1) <
      (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) :=
    mul_lt_mul_of_pos_right hpart2_coeff (pow_pos hs0 (n + 1))
  have htn_total : (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) ≤ tQ n * s ^ (n + 1) :=
    mul_le_mul_of_nonneg_right htn_lb (pow_nonneg hs0.le (n + 1))
  have hsum_half : (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) +
      (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) =
      (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) * s ^ (n + 1) := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  linarith

private lemma bernoulli_exp_bound (D q₀ : ℕ) (hD : 0 < D) (hq0 : 3 ≤ q₀)
    (hbase : 16 * (2 * (D : ℝ) * ((q₀ : ℝ) + 1)) ^ 2 ≤ (2 : ℝ) ^ q₀) :
    ∀ n : ℕ, 2 * D * q₀ ≤ n →
      16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (D : ℝ)) ^ (n + 1 - n / 2) := by
  have htwo : (2 : ℝ) ≤ (1 + 1 / (D : ℝ)) ^ D := by
    have hge2 : (-2 : ℝ) ≤ 1 / (D : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      linarith
    have h := one_add_mul_le_pow hge2 D
    have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [mul_one_div_cancel hDne] at h
    linarith
  have hstep : ∀ q : ℕ, q₀ ≤ q → 16 * (2 * (D : ℝ) * ((q : ℝ) + 1)) ^ 2 ≤ (2 : ℝ) ^ q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => exact hbase
    | succ q hq ih =>
      rw [pow_succ' (2 : ℝ) q]
      have hsq : ((q : ℝ) + 1 + 1) ^ 2 ≤ 2 * ((q : ℝ) + 1) ^ 2 := by
        have : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
        nlinarith
      calc
        16 * (2 * (D : ℝ) * (((q + 1 : ℕ) : ℝ) + 1)) ^ 2
          = 16 * (2 * (D : ℝ)) ^ 2 * ((q : ℝ) + 1 + 1) ^ 2 := by push_cast; ring
        _ ≤ 16 * (2 * (D : ℝ)) ^ 2 * (2 * ((q : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 2 * (16 * (2 * (D : ℝ) * ((q : ℝ) + 1)) ^ 2) := by ring
        _ ≤ 2 * (2 : ℝ) ^ q := by linarith
  intro n hn
  set K := n + 1 - n / 2
  set q := K / D
  have hK_ge : D * q₀ ≤ K := by
    have h2K : n ≤ 2 * K := by omega
    have : 2 * (D * q₀) ≤ 2 * K := by linarith
    omega
  have hq_ge : q₀ ≤ q := (Nat.le_div_iff_mul_le hD).2 (by rw [mul_comm]; exact hK_ge)
  have hn_lt : n + 1 ≤ 2 * D * (q + 1) := by
    have hK_lt : K < D * (q + 1) := Nat.lt_mul_div_succ K hD
    have h2K : n + 1 ≤ 2 * K := by omega
    nlinarith
  have h1 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ 16 * (2 * (D : ℝ) * ((q : ℝ) + 1)) ^ 2 := by
    have hnR : (n : ℝ) + 1 ≤ 2 * (D : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hn_lt
    have hnR' : (n : ℝ) ≤ 2 * (D : ℝ) * ((q : ℝ) + 1) := by linarith
    nlinarith [show (0 : ℝ) ≤ n by positivity]
  have h2 : (2 : ℝ) ^ q ≤ (1 + 1 / (D : ℝ)) ^ K := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo q
    rw [← pow_mul] at hpow
    have hDq_le : D * q ≤ K := Nat.mul_div_le K D
    have h1le : (1 : ℝ) ≤ 1 + 1 / (D : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (D : ℝ) := by positivity
      linarith
    exact hpow.trans (pow_le_pow_right₀ h1le hDq_le)
  exact h1.trans ((hstep q hq_ge).trans h2)

/-- Product of norms of roots of a monic cubic over `ℂ` via `Complex.exists_root`. -/
private lemma monic_cubic_root_norm_bounds {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    {L U : ℝ} (hL : 0 < L)
    (hbounds : ∀ z : ℂ, (A.map (Int.castRingHom ℂ)).eval z = 0 → L < ‖z‖ ∧ ‖z‖ < U) :
    L ^ 3 < |(A.coeff 0 : ℝ)| ∧ |(A.coeff 0 : ℝ)| < U ^ 3 := by
  set P : ℂ[X] := A.map (Int.castRingHom ℂ)
  have hPm : P.Monic := hAm.map (Int.castRingHom ℂ)
  have hPd : P.natDegree = 3 := (hAm.natDegree_map _).trans hAd
  -- Extract first root r₁
  have hP_deg_pos : 0 < P.degree := by rw [Polynomial.degree_eq_natDegree hPm.ne_zero, hPd]; decide
  obtain ⟨r₁, hr₁⟩ := Complex.exists_root hP_deg_pos
  obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hr₁
  have hX1 : (X - C r₁ : ℂ[X]).Monic := Polynomial.monic_X_sub_C r₁
  have hQ₂m : Q₂.Monic := by
    have := congrArg Polynomial.leadingCoeff hQ₂
    rw [Polynomial.leadingCoeff_mul, hX1.leadingCoeff, one_mul, hPm.leadingCoeff] at this
    exact this.symm
  have hQ₂d : Q₂.natDegree = 2 := by
    have := congrArg Polynomial.natDegree hQ₂
    rw [hX1.natDegree_mul hQ₂m, Polynomial.natDegree_X_sub_C, hPd] at this
    omega
  -- Extract second root r₂
  have hQ₂_deg_pos : 0 < Q₂.degree := by rw [Polynomial.degree_eq_natDegree hQ₂m.ne_zero, hQ₂d]; decide
  obtain ⟨r₂, hr₂⟩ := Complex.exists_root hQ₂_deg_pos
  obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr₂
  have hX2 : (X - C r₂ : ℂ[X]).Monic := Polynomial.monic_X_sub_C r₂
  have hQ₁m : Q₁.Monic := by
    have := congrArg Polynomial.leadingCoeff hQ₁
    rw [Polynomial.leadingCoeff_mul, hX2.leadingCoeff, one_mul, hQ₂m.leadingCoeff] at this
    exact this.symm
  have hQ₁d : Q₁.natDegree = 1 := by
    have := congrArg Polynomial.natDegree hQ₁
    rw [hX2.natDegree_mul hQ₁m, Polynomial.natDegree_X_sub_C, hQ₂d] at this
    omega
  -- Third root r₃ = -Q₁.coeff 0
  set r₃ : ℂ := -Q₁.coeff 0
  have hQ₁_eq : Q₁ = X - C r₃ := by
    rw [hQ₁m.eq_X_add_C hQ₁d, show r₃ = -Q₁.coeff 0 from rfl, map_neg, sub_neg_eq_add]
  have hP_fact : P = (X - C r₁) * ((X - C r₂) * (X - C r₃)) := by
    rw [hQ₂, hQ₁, hQ₁_eq]
  have hr₁_eval : P.eval r₁ = 0 := Polynomial.IsRoot.def.mp hr₁
  have hr₂_eval : P.eval r₂ = 0 := by rw [hP_fact]; simp
  have hr₃_eval : P.eval r₃ = 0 := by rw [hP_fact]; simp
  have hP0 : P.coeff 0 = -(r₁ * r₂ * r₃) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP_fact]
    simp; ring
  have hnorm_eq : |(A.coeff 0 : ℝ)| = ‖r₁‖ * (‖r₂‖ * ‖r₃‖) := by
    have h1 : ‖P.coeff 0‖ = |(A.coeff 0 : ℝ)| := by
      dsimp [P]
      rw [Polynomial.coeff_map, eq_intCast]
      simp
    rw [← h1, hP0, norm_neg, norm_mul, norm_mul, mul_assoc]
  rw [hnorm_eq]
  have hb1 := hbounds r₁ hr₁_eval
  have hb2 := hbounds r₂ hr₂_eval
  have hb3 := hbounds r₃ hr₃_eval
  have hn1 : 0 < ‖r₁‖ := lt_trans hL hb1.1
  have hn2 : 0 < ‖r₂‖ := lt_trans hL hb2.1
  have hn3 : 0 < ‖r₃‖ := lt_trans hL hb3.1
  constructor
  · calc L ^ 3 = L * (L * L) := by ring
      _ < ‖r₁‖ * (‖r₂‖ * ‖r₃‖) :=
          mul_lt_mul'' hb1.1 (mul_lt_mul'' hb2.1 hb3.1 hL.le hL.le) hL.le (by positivity)
  · calc ‖r₁‖ * (‖r₂‖ * ‖r₃‖)
      < U * (U * U) :=
          mul_lt_mul'' hb1.2 (mul_lt_mul'' hb2.2 hb3.2 hn2.le hn3.le) hn1.le (by positivity)
      _ = U ^ 3 := by ring

private lemma cubic_const_bounds {D n : ℕ} (hD : 0 < D) (hn : 4 ≤ n)
    (h1 : 64 * D * n < (n + 1) ^ 2)
    (h2 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (D : ℝ)) ^ (n + 1 - n / 2))
    {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse) :
    (16 / (1 + 1 / (D : ℝ))) ^ 3 < |(A.coeff 0 : ℝ)| ∧ |(A.coeff 0 : ℝ)| < 4096 := by
  have h16 : (16 : ℝ) ^ 3 = 4096 := by norm_num
  rw [← h16]
  apply monic_cubic_root_norm_bounds hAm hAd (by positivity)
  intro y hy
  have hAmapC : A.map (Int.castRingHom ℂ) =
      (C (g.coeff 0)⁻¹ * g.reverse).map (algebraMap ℚ ℂ) := by
    rw [← hAmap, Polynomial.map_map]
    rfl
  have hg0 : g.coeff 0 ≠ 0 := by
    have hp0 : (polyQ n).coeff 0 = 1 := by
      have hq := coeff_family true n 0
      simp only [↓reduceIte, Nat.zero_le, Nat.cast_zero, zero_add, div_one] at hq
      rw [hq]; norm_num [Nat.centralBinom]
    obtain ⟨h, hh⟩ := hdiv
    have : g.coeff 0 * h.coeff 0 = 1 := by rw [← Polynomial.mul_coeff_zero, ← hh, hp0]
    exact left_ne_zero_of_mul (by rw [this]; norm_num)
  have hgrev_eval : (g.reverse.map (algebraMap ℚ ℂ)).eval y = 0 := by
    rw [hAmapC, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hy
    have hinv_ne : (algebraMap ℚ ℂ) (g.coeff 0)⁻¹ ≠ 0 :=
      (_root_.map_ne_zero _).mpr (inv_ne_zero hg0)
    exact (mul_eq_zero.mp hy).resolve_left hinv_ne
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      Polynomial.coeff_zero_reverse] at hgrev_eval
    have hglc : g.leadingCoeff ≠ 0 := by
      intro hl
      have hgzero : g = 0 := Polynomial.leadingCoeff_eq_zero.mp hl
      rw [hgzero, Polynomial.reverse_zero, mul_zero] at hAmap
      have := congrArg Polynomial.leadingCoeff hAmap
      rw [(hAm.map _).leadingCoeff, Polynomial.leadingCoeff_zero] at this
      norm_num at this
    exact (_root_.map_ne_zero (algebraMap ℚ ℂ)).mpr hglc hgrev_eval
  have hg_eval_inv : (g.map (algebraMap ℚ ℂ)).eval y⁻¹ = 0 := by
    have hdeg_map : (g.map (algebraMap ℚ ℂ)).natDegree = g.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective g
    have hdeg_rev : (g.reverse.map (algebraMap ℚ ℂ)).natDegree ≤ g.natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
      exact Polynomial.reverse_natDegree_le g
    have hrel : (g.reverse.map (algebraMap ℚ ℂ)).eval y =
        y ^ g.natDegree * (g.map (algebraMap ℚ ℂ)).eval y⁻¹ := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg_rev (Nat.lt_succ_self _)),
        Polynomial.eval_eq_sum_range, hdeg_map, Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range (g.natDegree + 1),
          y ^ g.natDegree * ((g.map (algebraMap ℚ ℂ)).coeff k * y⁻¹ ^ k) =
          (algebraMap ℚ ℂ (g.coeff k)) * y ^ (g.natDegree - k) := by
        intro k hk
        have hkle : k ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Polynomial.coeff_map, mul_left_comm, inv_pow, ← div_eq_mul_inv,
          pow_sub₀ y hy_ne hkle]
        ring
      rw [Finset.sum_congr rfl hterm]
      rw [← Finset.sum_range_reflect (fun k => algebraMap ℚ ℂ (g.coeff k) * y ^ (g.natDegree - k))
        (g.natDegree + 1)]
      apply Finset.sum_congr rfl
      intro i hi
      have hile : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub1 : g.natDegree + 1 - 1 - i = g.natDegree - i := by omega
      have hsub2 : g.natDegree - (g.natDegree - i) = i := by omega
      rw [hsub1, hsub2, Polynomial.coeff_map, Polynomial.coeff_reverse, revAt_le hile]
    rw [hrel] at hgrev_eval
    exact (mul_eq_zero.mp hgrev_eval).resolve_left (pow_ne_zero _ hy_ne)
  have hQ_eval : ((polyQ n).map (algebraMap ℚ ℂ)).eval y⁻¹ = 0 := by
    obtain ⟨h, hh⟩ := hdiv
    rw [hh, Polynomial.map_mul, Polynomial.eval_mul, hg_eval_inv, zero_mul]
  have hgt := polyQ_root_norm_gt n hQ_eval
  have hlt := abel_root_norm_lt hD hn h1 h2 hQ_eval
  rw [norm_inv] at hgt
  rw [norm_mul, Complex.norm_ofNat, norm_inv] at hlt
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    have hlt' : 16 < (1 + 1 / (D : ℝ)) * ‖y‖ := by rwa [mul_inv_lt_iff₀ hyn] at hlt
    linarith
  · rw [one_div, inv_lt_inv₀ (by norm_num) hyn] at hgt
    exact hgt

private lemma no_cubic_of_v2_two_large {n : ℕ} (hn : 2 ^ 18 + 3 ≤ n)
    {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse)
    (hv2 : (A.coeff 0).natAbs.factorization 2 = 2) : False := by
  have h1 : 64 * 3070 * n < (n + 1) ^ 2 := by nlinarith
  have h2 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (3070 : ℝ)) ^ (n + 1 - n / 2) :=
    bernoulli_exp_bound 3070 42 (by decide) (by decide) (by norm_num) n (by omega)
  obtain ⟨hlo, hhi⟩ := cubic_const_bounds (D := 3070) (by decide) (by omega) h1 h2 hdiv hAm hAd hAmap
  have h4092 : (4092 : ℝ) < (16 / (1 + 1 / (3070 : ℝ))) ^ 3 := by norm_num
  have hlo' : (4092 : ℝ) < |(A.coeff 0 : ℝ)| := lt_trans h4092 hlo
  have habs : |(A.coeff 0 : ℝ)| = ((A.coeff 0).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hnat_lo : 4092 < (A.coeff 0).natAbs := by rw [habs] at hlo'; exact_mod_cast hlo'
  have hnat_hi : (A.coeff 0).natAbs < 4096 := by rw [habs] at hhi; exact_mod_cast hhi
  have hne : (A.coeff 0).natAbs ≠ 0 := by omega
  have hd4 : 4 ∣ (A.coeff 0).natAbs := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hne (k := 2)).2 (by omega)
    simpa using this
  omega

private lemma no_cubic_of_large {n : ℕ} (hn : 1200000 ≤ n)
    {g : ℚ[X]} (hg : g.Monic) (hd3 : g.natDegree = 3) (hdiv : g ∣ polyQ n) : False := by
  obtain ⟨U, _, _, _, _, _, _, hUrev_m, hUrev_deg, hUrev_map⟩ :=
    exists_int_factors_of_rat_dvd n hg hdiv
  have h1 : 64 * 12288 * n < (n + 1) ^ 2 := by nlinarith
  have h2 : 16 * (n : ℝ) * ((n : ℝ) + 1) ≤ (1 + 1 / (12288 : ℝ)) ^ (n + 1 - n / 2) :=
    bernoulli_exp_bound 12288 48 (by decide) (by decide) (by norm_num) n (by omega)
  obtain ⟨hlo, hhi⟩ := cubic_const_bounds (D := 12288) (by decide) (by omega) h1 h2 hdiv
    hUrev_m (hUrev_deg.trans hd3) hUrev_map
  have h4095 : (4095 : ℝ) < (16 / (1 + 1 / (12288 : ℝ))) ^ 3 := by norm_num
  have hlo' : (4095 : ℝ) < |(U.reverse.coeff 0 : ℝ)| := lt_trans h4095 hlo
  have habs : |(U.reverse.coeff 0 : ℝ)| = ((U.reverse.coeff 0).natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hnat_lo : 4095 < (U.reverse.coeff 0).natAbs := by rw [habs] at hlo'; exact_mod_cast hlo'
  have hnat_hi : (U.reverse.coeff 0).natAbs < 4096 := by rw [habs] at hhi; exact_mod_cast hhi
  omega

/- ### Part 6: Reduction Hypotheses and Main Theorem -/

/-- Bounded cubic factors: only finitely many odd `n = 2^r + m < 1200000` (with `r ≤ 17` when `m = 3`). -/
def H1 : Prop :=
  ∀ r m : ℕ, 3 ≤ r → Odd m → 3 ≤ m → m < 2 ^ r →
  2 ^ r + m < 1200000 → (m = 3 → r ≤ 17) →
  ∀ g : ℚ[X], g.Monic → g.natDegree = 3 → ¬ g ∣ polyQ (2 ^ r + m)

/-- Low-degree odd factors (`5 ≤ g.natDegree ≤ m`) for odd `n = 2^r + m` (`5 ≤ m < 2^r`). -/
def H2 : Prop :=
  ∀ r m : ℕ, 3 ≤ r → Odd m → 5 ≤ m → m < 2 ^ r →
  ∀ g : ℚ[X], g.Monic → 5 ≤ g.natDegree → g.natDegree ≤ m →
    g.natDegree ≤ (polyQ (2 ^ r + m)).natDegree / 2 →
    Odd g.natDegree → ¬ g ∣ polyQ (2 ^ r + m)

/-- Upper-band odd factors (`2^(r - 1) < g.natDegree ≤ (2^r + m) / 2`) for odd `n = 2^r + m` (`5 ≤ m < 2^r`). -/
def H3 : Prop :=
  ∀ r m : ℕ, 3 ≤ r → Odd m → 5 ≤ m → m < 2 ^ r →
  ∀ g : ℚ[X], g.Monic → 2 ^ (r - 1) < g.natDegree →
    g.natDegree ≤ (polyQ (2 ^ r + m)).natDegree / 2 →
    Odd g.natDegree → ¬ g ∣ polyQ (2 ^ r + m)

theorem main : H1 → H2 → H3 → OMA.R_OeisA115257_conjecture_R1_H2_R1.H2 := by
  intro hCub hLow hHigh n hn_odd hn1 hnot_pow2 g hg hd1 hd2 hodd hdiv
  have hd3 : 3 ≤ g.natDegree := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rw [polyQ_natDegree] at hd2
  -- Eliminate n < 9: n = 1 is 2^0, n = 3, 5 are vacuous (n/2 < 3), n = 7 is irreducible
  by_cases hn9 : n < 9
  · have hn7 : n = 7 := by
      obtain ⟨k, hk⟩ := hn_odd
      omega
    subst hn7
    exact no_factor_seven hg hd1 (by omega) hdiv
  -- Decompose odd n ≥ 9 as n = 2^r + m with 3 ≤ r, Odd m, 1 ≤ m < 2^r
  set r := Nat.log 2 n
  have hr3 : 3 ≤ r := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 3 ≤ n)
  have h2r_le : 2 ^ r ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have h2r_lt : 2 ^ r < n := by
    by_contra! hle
    exact hnot_pow2 ⟨r, le_antisymm hle h2r_le⟩
  set m := n - 2 ^ r
  have hnm : n = 2 ^ r + m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_lt : m < 2 ^ r := by rw [pow_succ] at hn_lt; omega
  have h2r_even : Even (2 ^ r) := by
    rw [even_iff_two_dvd]
    obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [hs, pow_succ]
    exact dvd_mul_left _ _
  have hm_odd : Odd m := by
    obtain ⟨a, ha⟩ := hn_odd
    obtain ⟨b, hb⟩ := h2r_even
    exact ⟨a - b, by omega⟩
  rw [hnm] at hdiv
  -- Case m = 1: n = 2^r + 1
  by_cases hm_one : m = 1
  · rw [hm_one] at hdiv
    exact no_odd_factor_pow2_add_one hr3 hg hd1 (by rw [polyQ_natDegree]; omega) hodd hdiv
  -- Case m = 3: n = 2^r + 3
  by_cases hm_three : m = 3
  · rw [hm_three] at hdiv hm_lt hm_odd
    obtain ⟨hg3, A, hAm, hAd, hAmap, hv2⟩ :=
      pow2_add_three_forces_cubic_v2 hr3 hg hd1 (by rw [polyQ_natDegree]; omega) hodd hdiv
    by_cases hr18 : 18 ≤ r
    · have hge : 2 ^ 18 + 3 ≤ 2 ^ r + 3 :=
        Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hr18) 3
      exact no_cubic_of_v2_two_large hge hdiv hAm hAd hAmap hv2
    · have hlt12 : 2 ^ r + 3 < 1200000 := by
        have hle17 : 2 ^ r ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) (by omega)
        norm_num at hle17
        omega
      exact hCub r 3 hr3 hm_odd (by decide) hm_lt hlt12 (fun _ => by omega) g hg hg3 hdiv
  -- Case m ≥ 5 (odd)
  have hm5 : 5 ≤ m := by
    obtain ⟨k, hk⟩ := hm_odd
    omega
  -- Handle g.natDegree = 3 separately (closed for n ≥ 1200000)
  by_cases hg3 : g.natDegree = 3
  · by_cases hbig : 1200000 ≤ 2 ^ r + m
    · exact no_cubic_of_large hbig hg hg3 hdiv
    · exact hCub r m hr3 hm_odd (by omega) hm_lt (by omega) (fun h => by omega) g hg hg3 hdiv
  -- Now 5 ≤ g.natDegree (since g.natDegree is odd and ≥ 3 and ≠ 3)
  have hd5 : 5 ≤ g.natDegree := by
    obtain ⟨k, hk⟩ := hodd
    omega
  -- Apply 2-adic Dumas middle-gap exclusion
  have hc := two_adic_deg_constraint hr3 hm1 hm_lt hg hdiv
  rcases hc with hle_m | hge_half
  · exact hLow r m hr3 hm_odd hm5 hm_lt g hg hd5 hle_m (by rw [polyQ_natDegree]; omega) hodd hdiv
  · have h2q_even : Even (2 ^ (r - 1)) := by
      rw [even_iff_two_dvd]
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r - 1 ≠ 0)
      rw [hs, pow_succ]
      exact dvd_mul_left _ _
    have hgt_half : 2 ^ (r - 1) < g.natDegree := by
      by_contra! hle
      have heq : g.natDegree = 2 ^ (r - 1) := by omega
      exact (Nat.not_even_iff_odd.mpr hodd) (heq ▸ h2q_even)
    exact hHigh r m hr3 hm_odd hm5 hm_lt g hg hgt_half (by rw [polyQ_natDegree]; omega) hodd hdiv

end OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1
