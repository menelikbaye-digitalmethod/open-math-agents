import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H2.R1.H2.R1.H1.R1
-- Credit: @jknollm

/-!
# Cubic factors of the second A115257 polynomial

The valuation of its integral coefficient at index k equals the sum of
the binary digit counts of k and k+1, minus one. The weighted valuations
restrict cubic divisors to n congruent to three or five modulo eight.
The reciprocal of any such cubic has constant-term valuation two. The
reciprocal root annulus forces the middle coefficients into a
fixed proportion above degree 26112. The unique negative root moves
strictly with the degree. For each admissible coefficient crossing,
two neighboring degree brackets certify that the root passes over it.

The integer factorization, Dumas and root-annulus lemmas are adapted from
the merged parent reduction by @Progren (#43275). The Dumas statement
includes strict bounds at the extremal indices of the first factor.
-/

namespace OMA.A115257Cubic.ParentLemmas

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1

/- ### Part 1: Integer polynomial coefficients and 2-adic valuations -/

lemma cQ_pos (k : ℕ) : 0 < (Nat.centralBinom k) ^ 2 / (k + 1) := by
  simpa using A115257Power.aN_pos true k

lemma cQ_ne_zero (k : ℕ) : (Nat.centralBinom k) ^ 2 / (k + 1) ≠ 0 :=
  (cQ_pos k).ne'

lemma cQ_cast_rat (k : ℕ) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℚ) =
      (Nat.centralBinom k : ℚ) ^ 2 / ((k : ℚ) + 1) := by
  simpa using A115257Power.aN_cast true k

lemma cQ_cast_real (k : ℕ) :
    (((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℝ) =
      (Nat.centralBinom k : ℝ) ^ 2 / ((k : ℝ) + 1) := by
  have hq := cQ_cast_rat k
  have hr := congrArg (Rat.cast (K := ℝ)) hq
  simpa using hr

lemma polyQZ_coeff (n i : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).coeff i =
      if i ≤ n then (((Nat.centralBinom i) ^ 2 / (i + 1) : ℕ) : ℤ) else 0 := by
  classical
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

lemma polyQZ_map (n : ℕ) :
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

lemma polyQZ_natDegree (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [polyQZ_coeff, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [polyQZ_coeff, if_pos le_rfl]
    exact_mod_cast cQ_ne_zero n

lemma polyQZ_ne_zero (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k) ≠ 0 := by
  intro h
  have := congrArg (fun p : ℤ[X] => p.coeff 0) h
  rw [polyQZ_coeff, if_pos (Nat.zero_le n), coeff_zero] at this
  norm_num [Nat.centralBinom] at this

lemma polyQ_natDegree (n : ℕ) : (polyQ n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have hq := coeff_family true n i
    simp only [↓reduceIte] at hq
    rw [hq, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    exact coeff_top true n

lemma v2_cQ (k : ℕ) :
    ((Nat.centralBinom k) ^ 2 / (k + 1)).factorization 2 =
      2 * (Nat.digits 2 k).sum - (k + 1).factorization 2 := by
  have h := A115257Power.aN_val true k
  simp only [↓reduceIte] at h
  rw [← A115257Valuation.central_val]
  exact h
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
lemma dumas_factor_bounds {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q)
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
      (B.coeff RB ≠ 0 ∧ (q : ℤ) * ((B.coeff RB).natAbs.factorization 2 : ℤ) - (p : ℤ) * (RB : ℤ) = mB) ∧
      (∀ i < LA, A.coeff i ≠ 0 → mA < (q : ℤ) * ((A.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * i) ∧
      (∀ i, RA < i → A.coeff i ≠ 0 → mA < (q : ℤ) * ((A.coeff i).natAbs.factorization 2 : ℤ) - (p : ℤ) * i) := by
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
    ⟨hLA_nz, hLA_mem.2⟩, ⟨hRA_nz, hRA_mem.2⟩, ⟨hLB_nz, hLB_mem.2⟩, ⟨hRB_nz, hRB_mem.2⟩, hLA_lt, hRA_gt⟩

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

lemma exists_int_factors_of_rat_dvd (n : ℕ) {g : ℚ[X]} (_hg : g.Monic) (hdiv : g ∣ polyQ n) :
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


end OMA.A115257Cubic.ParentLemmas

namespace OMA.A115257Cubic.ParentLemmas

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1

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

lemma polyQ_root_norm_gt (n : ℕ) {z : ℂ}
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

lemma abel_root_norm_lt {D n : ℕ} (hD : 0 < D) (hn : 4 ≤ n)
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

lemma bernoulli_exp_bound (D q₀ : ℕ) (hD : 0 < D) (hq0 : 3 ≤ q₀)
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

lemma cubic_const_bounds {D n : ℕ} (hD : 0 < D) (hn : 4 ≤ n)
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

lemma no_cubic_of_v2_two_large {n : ℕ} (hn : 2 ^ 18 + 3 ≤ n)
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


end OMA.A115257Cubic.ParentLemmas

namespace OMA.A115257Cubic

open OMA.R_OeisA115257_conjecture_R1

private def pop (k : ℕ) : ℕ := (Nat.digits 2 k).sum

lemma pop_zero : pop 0 = 0 := by decide

lemma pop_bit (n b : ℕ) (hb : b < 2) : pop (2 * n + b) = pop n + b := by
  by_cases h : b ≠ 0 ∨ n ≠ 0
  · rw [show 2 * n + b = b + 2 * n by omega]
    simp [pop, Nat.digits_add 2 (by decide) b n hb h, add_comm]
  · push Not at h
    simp [h.1, h.2]

lemma pop_even (n : ℕ) : pop (2 * n) = pop n := by
  simpa using pop_bit n 0 (by decide)

lemma pop_odd (n : ℕ) : pop (2 * n + 1) = pop n + 1 := pop_bit n 1 (by decide)

lemma pop_succ_val (n : ℕ) : pop (n + 1) + (n + 1).factorization 2 = pop n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let m := n / 2
    rcases (show n = 2*m ∨ n = 2*m+1 by dsimp [m]; omega) with he | ho
    · have hz : (2*m+1).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      rw [he, hz, pop_even, pop_odd, add_zero]
    · have hm : m < n := by omega
      have hv : (2 * (m + 1)).factorization 2 = (m+1).factorization 2 + 1 := by
        rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
          Nat.prime_two.factorization_self, add_comm]
      rw [ho, show 2*m+1+1 = 2*(m+1) by omega, pop_even, pop_odd, hv]
      have := ih m hm
      omega

lemma pop_succ_le (n : ℕ) : pop (n+1) ≤ pop n + 1 := by have := pop_succ_val n; omega

lemma pop_bound {u v : ℕ} (h : u ≤ v) : pop v + u ≤ pop u + v := by
  induction v, h using Nat.le_induction with
  | base => rfl
  | succ v hv ih => have := pop_succ_le v; omega

lemma pop_shift (r u s : ℕ) (hs : s < 2^r) : pop (2^r*u+s) = pop u + pop s := by
  induction r generalizing s with
  | zero =>
    have : s = 0 := by simpa using hs
    simp [this, pop_zero]
  | succ r ih =>
    have hdiv : s/2 < 2^r := by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hs
    rw [show 2^(r+1)*u+s = 2*(2^r*u+s/2)+s%2 by
      rw [pow_succ, show (2^r*2)*u=2*(2^r*u) by ring]
      omega,
      pop_bit _ _ (by omega), ih _ hdiv]
    have he := pop_bit (s/2) (s%2) (by omega)
    rw [show 2*(s/2)+s%2=s by omega] at he
    omega

/-- The normalized valuation written with two consecutive binary digit sums. -/
private def val (k : ℕ) : ℤ := (pop k : ℤ) + (pop (k+1) : ℤ) - 1

lemma val_eq_factorization (k : ℕ) :
    val k = (((Nat.centralBinom k)^2 / (k+1)).factorization 2 : ℤ) := by
  have ha := A115257Power.aN_val true k
  simp only [if_true] at ha
  rw [A115257Valuation.central_val] at ha
  change ((Nat.centralBinom k ^ 2 / (k + 1)).factorization 2) =
    2 * pop k - (k+1).factorization 2 at ha
  have hpos : 1 ≤ pop (k+1) := A115257Valuation.digit_sum_pos (by omega)
  have hsucc := pop_succ_val k
  have hle : (k+1).factorization 2 ≤ 2*pop k := by omega
  rw [ha, Nat.cast_sub hle]
  push_cast
  unfold val
  omega

lemma val_eight_small (u s : ℕ) (hs : s < 7) :
    val (8*u+s) = 2*(pop u : ℤ) + val s := by
  unfold val
  rw [show 8*u+s+1 = 8*u+(s+1) by omega,
    show (8 : ℕ) = 2^3 by decide, pop_shift 3 u s (by omega),
    pop_shift 3 u (s+1) (by omega)]
  push_cast
  ring

lemma val_eight_seven (u : ℕ) : val (8*u+7) = (pop u : ℤ) + pop (u+1) + 2 := by
  unfold val
  rw [show 8*u+7+1 = 8*(u+1)+0 by omega, show (8:ℕ)=2^3 by decide,
    pop_shift 3 u 7 (by decide), pop_shift 3 (u+1) 0 (by decide), pop_zero, add_zero]
  have h7 : pop 7 = 3 := by decide
  rw [h7]
  push_cast
  ring

lemma val_eight (u : ℕ) : val (8*u) = 2 * (pop u : ℤ) := by
  have h0 : val 0 = 0 := by decide
  simpa [h0] using val_eight_small u 0 (by decide)

lemma val_eight_prefix (u k : ℕ) (hk : k ≤ 8*u) :
    4 * (val (8*u) - val k) ≤ ((8*u : ℕ) : ℤ) - (k : ℤ) := by
  let v := k / 8
  let s := k % 8
  have he : k = 8*v+s := by dsimp [v,s]; omega
  have hs : s < 8 := by dsimp [s]; omega
  have hv : v ≤ u := by omega
  by_cases hs7 : s = 7
  · have hv' : v+1 ≤ u := by omega
    have hb : (pop u : ℤ) + (v+1 : ℕ) ≤ (pop (v+1) : ℤ) + u := by
      exact_mod_cast pop_bound hv'
    have hc := pop_succ_le v
    rw [he, hs7, val_eight, val_eight_seven]
    push_cast
    omega
  · have hs' : s < 7 := by omega
    have hval : (s : ℤ) ≤ 4*val s := by interval_cases s <;> decide
    have hb : (pop u : ℤ) + v ≤ (pop v : ℤ) + u := by exact_mod_cast pop_bound hv
    rw [he, val_eight, val_eight_small v s hs']
    push_cast
    omega

end OMA.A115257Cubic

namespace OMA.A115257Cubic

private def weight (p q k : ℕ) : ℤ := (q : ℤ) * val k - (p : ℤ) * k

private def Endpoints (f : ℕ → ℤ) (n l r : ℕ) : Prop :=
  l ≤ r ∧ r ≤ n ∧ f l = f r ∧
    ∀ k ≤ n, f l ≤ f k ∧ ((k < l ∨ r < k) → f l < f k)

private lemma prefix_weights (u k : ℕ) (hk : k < 8*u) :
    weight 1 3 (8*u) < weight 1 3 k ∧
    weight 2 3 (8*u) < weight 2 3 k ∧
    weight 1 2 (8*u) < weight 1 2 k ∧
    weight 1 1 (8*u) < weight 1 1 k ∧
    weight 3 7 (8*u) < weight 3 7 k := by
  have h := val_eight_prefix u k hk.le
  simp only [weight, Nat.cast_ofNat] at *
  push_cast at h ⊢
  omega

private def tailVal (u s : ℕ) : ℤ := val (8*u+s) - val (8*u)

private lemma tail_small (u s : ℕ) (hs : s < 7) : tailVal u s = val s := by
  unfold tailVal
  rw [val_eight_small u s hs, val_eight]
  omega

private lemma tail_seven (u : ℕ) : tailVal u 7 = (pop (u+1) : ℤ) - pop u + 2 := by
  unfold tailVal
  rw [val_eight_seven, val_eight]
  omega

private lemma tail_seven_even (u : ℕ) (he : u % 2 = 0) : tailVal u 7 = 3 := by
  have hu : u = 2 * (u/2) := by omega
  rw [tail_seven]
  conv_lhs => rw [hu, pop_odd, pop_even]
  push_cast
  omega

private lemma tail_seven_odd (u : ℕ) (ho : u % 2 = 1) : tailVal u 7 ≤ 2 := by
  have hv : 1 ≤ (u+1).factorization 2 := by
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+1 ≠ 0) (k := 1)).1
      (by simpa using (show 2 ∣ u+1 by omega))
  have hp := pop_succ_val u
  rw [tail_seven]
  omega

private def tailWeight (u p q s : ℕ) : ℤ := (q : ℤ)*tailVal u s - (p : ℤ)*s

private lemma shift_weight (u p q s : ℕ) :
    weight p q (8*u+s) = weight p q (8*u) + tailWeight u p q s := by
  unfold weight tailWeight tailVal
  push_cast
  ring

private lemma lift_endpoints {u s p q l r : ℕ}
    (hp : ∀ k < 8*u, weight p q (8*u) < weight p q k)
    (ht : Endpoints (tailWeight u p q) s l r) :
    Endpoints (weight p q) (8*u+s) (8*u+l) (8*u+r) := by
  obtain ⟨hlr, hrs, he, hb⟩ := ht
  refine ⟨by omega, by omega, by rw [shift_weight, shift_weight, he], ?_⟩
  intro k hk
  rw [shift_weight]
  by_cases h : k < 8*u
  · have hz : tailWeight u p q 0 = 0 := by simp [tailWeight, tailVal]
    have hlo := (hb 0 (Nat.zero_le _)).1
    rw [hz] at hlo
    have hlt := hp k h
    exact ⟨by omega, fun _ => by omega⟩
  · let t := k - 8*u
    have heq : k = 8*u+t := by dsimp [t]; omega
    have hts : t ≤ s := by omega
    obtain ⟨hle, hlt⟩ := hb t hts
    rw [heq, shift_weight]
    refine ⟨by omega, fun hs => ?_⟩
    rcases hs with hs | hs
    · have := hlt (Or.inl (by omega))
      omega
    · have := hlt (Or.inr (by omega))
      omega

private lemma val0 : val 0 = 0 := by decide
private lemma val1 : val 1 = 1 := by decide
private lemma val2 : val 2 = 2 := by decide
private lemma val3 : val 3 = 2 := by decide
private lemma val4 : val 4 = 2 := by decide
private lemma val5 : val 5 = 3 := by decide
private lemma val6 : val 6 = 4 := by decide

lemma one_third_endpoints_small (u s : ℕ) (hs : s < 7) :
    Endpoints (weight 1 3) (8*u+s) (8*u) (8*u) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := s) (p := 1) (q := 3) (l := 0) (r := 0)
    (fun k hk => (prefix_weights u k hk).1) (by
      refine ⟨le_rfl, Nat.zero_le _, rfl, ?_⟩
      intro k hk
      have hk' : k < 7 := hk.trans_lt hs
      interval_cases k <;> norm_num [tailWeight, tail_small, val0, val1, val2, val3, val4, val5, val6])

lemma one_third_endpoints_seven_even (u : ℕ) (he : u % 2 = 0) :
    Endpoints (weight 1 3) (8*u+7) (8*u) (8*u) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := 7) (p := 1) (q := 3) (l := 0) (r := 0)
    (fun k hk => (prefix_weights u k hk).1) (by
      refine ⟨le_rfl, by decide, rfl, ?_⟩
      intro k hk
      interval_cases k <;>
        norm_num [tailWeight, tail_small, tail_seven_even u he, val0, val1, val2, val3, val4, val5, val6])

lemma one_third_endpoints_seven_odd (u : ℕ) (ho : u % 2 = 1) :
    Endpoints (weight 1 3) (8*u+7) (8*u+7) (8*u+7) := by
  apply lift_endpoints (fun k hk => (prefix_weights u k hk).1)
  refine ⟨le_rfl, le_rfl, rfl, ?_⟩
  intro k hk
  have h7 : tailWeight u 1 3 7 < 0 := by
    unfold tailWeight
    have := tail_seven_odd u ho
    norm_num at *
    omega
  interval_cases k <;>
    norm_num [tailWeight, tail_small, val0, val1, val2, val3, val4, val5, val6] at h7 ⊢ <;> omega

lemma two_thirds_endpoints_three (u : ℕ) :
    Endpoints (weight 2 3) (8*u+3) (8*u) (8*u+3) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := 3) (p := 2) (q := 3) (l := 0) (r := 3)
    (fun k hk => (prefix_weights u k hk).2.1) (by
      refine ⟨by decide, le_rfl, by norm_num [tailWeight, tail_small, val0, val3], ?_⟩
      intro k hk
      interval_cases k <;> norm_num [tailWeight, tail_small, val0, val1, val2, val3])

lemma one_half_endpoints_five (u : ℕ) :
    Endpoints (weight 1 2) (8*u+5) (8*u) (8*u+4) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := 5) (p := 1) (q := 2) (l := 0) (r := 4)
    (fun k hk => (prefix_weights u k hk).2.2.1) (by
      refine ⟨by decide, by decide, by norm_num [tailWeight, tail_small, val0, val4], ?_⟩
      intro k hk
      interval_cases k <;> norm_num [tailWeight, tail_small, val0, val1, val2, val3, val4, val5])

lemma one_endpoints_five (u : ℕ) :
    Endpoints (weight 1 1) (8*u+5) (8*u+4) (8*u+5) := by
  apply lift_endpoints (fun k hk => (prefix_weights u k hk).2.2.2.1)
  refine ⟨by decide, le_rfl, by norm_num [tailWeight, tail_small, val4, val5], ?_⟩
  intro k hk
  interval_cases k <;> norm_num [tailWeight, tail_small, val0, val1, val2, val3, val4, val5]

lemma three_sevenths_endpoints_seven_even (u : ℕ) (he : u % 2 = 0) :
    Endpoints (weight 3 7) (8*u+7) (8*u) (8*u+7) := by
  simpa only [add_zero] using lift_endpoints (u := u) (s := 7) (p := 3) (q := 7) (l := 0) (r := 7)
    (fun k hk => (prefix_weights u k hk).2.2.2.2) (by
      refine ⟨by decide, le_rfl, by norm_num [tailWeight, tail_small, tail_seven_even u he, val0], ?_⟩
      intro k hk
      interval_cases k <;>
        norm_num [tailWeight, tail_small, tail_seven_even u he, val0, val1, val2, val3, val4, val5, val6])

end OMA.A115257Cubic

/- A uniform 2-adic restriction on cubic factors of the second A115257 polynomial. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257
open OMA.A115257Cubic.ParentLemmas

private noncomputable def intPolynomial (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((((Nat.centralBinom k) ^ 2 / (k + 1) : ℕ) : ℤ)) * X ^ k

private def coeffVal (U : ℤ[X]) (k : ℕ) : ℤ := (U.coeff k).natAbs.factorization 2

private def coeffWeight (p q : ℕ) (U : ℤ[X]) (k : ℕ) : ℤ :=
  (q : ℤ) * coeffVal U k - (p : ℤ) * k

private lemma coefficient_nonzero_iff {n k : ℕ} : (intPolynomial n).coeff k ≠ 0 ↔ k ≤ n := by
  rw [intPolynomial, polyQZ_coeff]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by exact_mod_cast (cQ_pos k).ne'⟩
  · simp [h]

private lemma int_weight {n k p q : ℕ} (hk : k ≤ n) :
    coeffWeight p q (intPolynomial n) k = weight p q k := by
  rw [coeffWeight, coeffVal, intPolynomial, polyQZ_coeff, if_pos hk,
    Int.natAbs_natCast, weight, val_eq_factorization]

private structure MinimumData (U V : ℤ[X]) (p q L R : ℕ) where
  left : ℕ
  right : ℕ
  minimum : ℤ
  left_le_right : left ≤ right
  right_le_degree : right ≤ U.natDegree
  right_ge_of_sum : R ≤ right + V.natDegree
  left_le_product : left ≤ L
  width_le : right - left ≤ R - L
  left_value : U.coeff left ≠ 0 ∧ coeffWeight p q U left = minimum
  right_value : U.coeff right ≠ 0 ∧ coeffWeight p q U right = minimum
  lower : ∀ i, U.coeff i ≠ 0 → minimum ≤ coeffWeight p q U i
  strict_left : ∀ i < left, U.coeff i ≠ 0 → minimum < coeffWeight p q U i
  strict_right : ∀ i, right < i → U.coeff i ≠ 0 → minimum < coeffWeight p q U i

private lemma factor_endpoints {U V : ℤ[X]} {n p q L R : ℕ}
    (hUV : U*V = intPolynomial n) (hU : U ≠ 0) (hV : V ≠ 0)
    (hq : 0 < q) (hcop : Nat.Coprime p q) (he : Endpoints (weight p q) n L R) :
    Nonempty (MinimumData U V p q L R) := by
  obtain ⟨hLR, hRn, hLRval, h⟩ := he
  have hLn : L ≤ n := hLR.trans hRn
  have hnz (i : ℕ) : (U*V).coeff i ≠ 0 ↔ i ≤ n := hUV ▸ coefficient_nonzero_iff
  have hw (i : ℕ) (hi : i ≤ n) : coeffWeight p q (U*V) i = weight p q i :=
    hUV ▸ int_weight hi
  have hge (i : ℕ) (hi : (U*V).coeff i ≠ 0) : weight p q L ≤ coeffWeight p q (U*V) i := by
    rw [hw i ((hnz i).mp hi)]
    exact (h i ((hnz i).mp hi)).1
  have hl_eq : coeffWeight p q (U*V) L = weight p q L := hw L hLn
  have hr_eq : coeffWeight p q (U*V) R = weight p q L := (hw R hRn).trans hLRval.symm
  have hl_min (i : ℕ) (hi : i < L) (hn : (U*V).coeff i ≠ 0) :
      weight p q L < coeffWeight p q (U*V) i := by
    rw [hw i ((hnz i).mp hn)]
    exact (h i ((hnz i).mp hn)).2 (Or.inl hi)
  have hr_max (i : ℕ) (hi : R < i) (hn : (U*V).coeff i ≠ 0) :
      weight p q L < coeffWeight p q (U*V) i := by
    rw [hw i ((hnz i).mp hn)]
    exact (h i ((hnz i).mp hn)).2 (Or.inr hi)
  obtain ⟨mU, _, LU, RU, LB, RB, _, hlsum, hrsum, hlu, hru, hlb, hrb, _, _, hlow, _,
    hleft, hright, _, _, hstrictl, hstrictr⟩ := dumas_factor_bounds hq hcop hU hV
    hge ((hnz L).mpr hLn) hl_eq hl_min ((hnz R).mpr hRn) hr_eq hr_max
  exact ⟨⟨LU, RU, mU, hlu, hru, by omega, by omega, by omega, hleft, hright, hlow, hstrictl, hstrictr⟩⟩

private lemma zero_endpoints (n : ℕ) : Endpoints (weight 1 (n+1)) n 0 0 := by
  have h0 : val 0 = 0 := by decide
  refine ⟨le_rfl, Nat.zero_le _, rfl, ?_⟩
  intro k hk
  by_cases hk0 : k = 0
  · simp [hk0]
  · have hval : 1 ≤ val k := by
      have hp : 1 ≤ pop k := OMA.R_OeisA115257_conjecture_R1.A115257Valuation.digit_sum_pos (by omega)
      have hps : 1 ≤ pop (k+1) :=
        OMA.R_OeisA115257_conjecture_R1.A115257Valuation.digit_sum_pos (by omega)
      unfold val
      omega
    have hl : (n : ℤ)+1 ≤ ((n : ℤ)+1) * val k := by
      simpa using mul_le_mul_of_nonneg_left hval (by positivity : 0 ≤ (n : ℤ)+1)
    simp only [weight, h0, mul_zero, Nat.cast_zero, sub_self, Nat.cast_one, one_mul, Nat.cast_add]
    exact ⟨by omega, fun _ => by omega⟩

private lemma factor_even {U V : ℤ[X]} {n : ℕ} (hUV : U*V = intPolynomial n)
    (hU : U ≠ 0) (hV : V ≠ 0) (hU0 : U.coeff 0 = 1) :
    ∀ k, 0 < k → U.coeff k ≠ 0 → 1 ≤ coeffVal U k := by
  obtain ⟨d⟩ := factor_endpoints hUV hU hV (by omega : 0 < n+1)
    (Nat.coprime_one_left _) (zero_endpoints n)
  have hleft : d.left = 0 := by have := d.left_le_product; omega
  have hval0 : d.minimum = 0 := by
    have h := d.left_value.2
    simpa [hleft, coeffWeight, coeffVal, hU0] using h.symm
  intro k hk hnz
  have hh := d.lower k hnz
  have hnn : 0 ≤ coeffVal U k := by unfold coeffVal; positivity
  unfold coeffWeight at hh
  by_contra! h
  have hz : coeffVal U k = 0 := by omega
  rw [hval0, hz] at hh
  simp at hh
  omega

private lemma rightmost_third_minimum {U V : ℤ[X]} {L : ℕ}
    (d : MinimumData U V 1 3 L L) (hU0 : U.coeff 0 = 1)
    (hU3 : U.coeff 3 ≠ 0) (hdeg : U.natDegree = 3)
    (heven : ∀ i, 0 < i → U.coeff i ≠ 0 → 1 ≤ coeffVal U i) :
    d.right = 0 ∧ 2 ≤ coeffVal U 3 := by
  have h0 : coeffWeight 1 3 U 0 = 0 := by simp [coeffWeight, coeffVal, hU0]
  have h0nz : U.coeff 0 ≠ 0 := by simp [hU0]
  have hall (i : ℕ) (hi : i ≤ 3) (hnz : U.coeff i ≠ 0) : 0 ≤ coeffWeight 1 3 U i := by
    by_cases h : i = 0
    · simp [h, h0]
    · have := heven i (by omega) hnz
      simp only [coeffWeight, Nat.cast_ofNat, Nat.cast_one, one_mul]
      omega
  have hm : 0 ≤ d.minimum := by
    rw [← d.right_value.2]
    exact hall _ (by simpa only [hdeg] using d.right_le_degree) d.right_value.1
  have hl : d.left = 0 := by
    by_contra! h
    have hh := d.strict_left 0 (by omega) h0nz
    rw [h0] at hh
    omega
  have hr : d.right = 0 := by
    have hh := d.width_le
    omega
  have hv := d.strict_right 3 (by omega) hU3
  simp only [coeffWeight, Nat.cast_ofNat, Nat.cast_one, one_mul] at hv
  exact ⟨hr, by omega⟩

/-- In odd degree at least eleven, a cubic factor can occur only in two residue
classes modulo eight. Its monic integral reciprocal has constant-term valuation two. -/
theorem cubic_factor_restrictions_strong {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd3 : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    (n % 8 = 3 ∨ n % 8 = 5) ∧
    ∃ A : ℤ[X], A.Monic ∧ A.natDegree = 3 ∧
      A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse ∧
      (A.coeff 0).natAbs.factorization 2 = 2 ∧
      (n % 8 = 3 → (4:ℤ) ∣ A.coeff 1) ∧
      (n % 8 = 5 → A.coeff 1 % 4 = 2) := by
  obtain ⟨U,V,hUV,hU0,hV0,hUd,hVd,hrM,hrd,hrMap⟩ := exists_int_factors_of_rat_dvd n hg hdiv
  change U*V = intPolynomial n at hUV
  have hU : U ≠ 0 := fun h => by simp [h] at hU0
  have hV : V ≠ 0 := fun h => by simp [h] at hV0
  rw [hd3] at hUd hVd hrd
  have hU3 : U.coeff 3 ≠ 0 := by
    rw [← hUd, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hU
  have evenCoeffs := factor_even hUV hU hV hU0
  let u := n/8
  let s := n%8
  have hn8 : n = 8*u+s := by dsimp [u,s]; omega
  have hs : s < 8 := by dsimp [s]; omega
  have hsodd : s % 2 = 1 := by obtain ⟨i,hi⟩ := ho; omega
  let r := if s = 7 ∧ u % 2 = 1 then n else 8*u
  have he3 : Endpoints (weight 1 3) n r r := by
    by_cases h7 : s = 7
    · by_cases heu : u % 2 = 0
      · have heq : r = 8*u := by simp [r, heu]
        rw [heq, hn8, h7]
        exact one_third_endpoints_seven_even u heu
      · have hou : u % 2 = 1 := by omega
        have heq : r = n := by simp [r,h7,hou]
        rw [heq, hn8, h7]
        exact one_third_endpoints_seven_odd u hou
    · have heq : r = 8*u := by simp [r,h7]
      rw [heq, hn8]
      exact one_third_endpoints_small u s (by omega)
  obtain ⟨d⟩ := factor_endpoints hUV hU hV (by decide : 0 < 3) (by decide : Nat.Coprime 1 3) he3
  obtain ⟨hdr, hv3lo⟩ := rightmost_third_minimum d hU0 hU3 hUd evenCoeffs
  have hrle : r ≤ n-3 := by simpa [hdr,hVd] using d.right_ge_of_sum
  have hs1 : s ≠ 1 := by
    intro h
    have heq : r = 8*u := by simp [r,h]
    omega
  have hs7 : s ≠ 7 := by
    intro h
    have heu : u % 2 = 0 := by
      by_contra! hbad
      have hou : u % 2 = 1 := by omega
      have hrn : r = n := by simp [r,h,hou]
      omega
    have he : Endpoints (weight 3 7) n (8*u) n := by
      rw [hn8,h]
      exact three_sevenths_endpoints_seven_even u heu
    obtain ⟨j⟩ := factor_endpoints hUV hU hV (by decide : 0 < 7) (by decide : Nat.Coprime 3 7) he
    have hj : j.right = 3 := by have := j.right_ge_of_sum; have := j.right_le_degree; omega
    have hw := j.right_value.2
    have hlo := j.lower 0 (show U.coeff 0 ≠ 0 by simp [hU0])
    simp [hj, coeffWeight, coeffVal, hU0] at hw hlo
    change 2 ≤ ((U.coeff 3).natAbs.factorization 2 : ℤ) at hv3lo
    omega
  have hs35 : s = 3 ∨ s = 5 := by omega
  have hmiddle :
      coeffVal U 3 = 2 ∧ (s = 3 → (4:ℤ) ∣ U.coeff 2) ∧
      (s = 5 → U.coeff 2 % 4 = 2) := by
    rcases hs35 with hs3 | hs5
    · have he : Endpoints (weight 2 3) n (8*u) n := by
        rw [hn8,hs3]
        exact two_thirds_endpoints_three u
      obtain ⟨j⟩ := factor_endpoints hUV hU hV (by decide : 0 < 3) (by decide : Nat.Coprime 2 3) he
      have hj : j.right = 3 := by have := j.right_ge_of_sum; have := j.right_le_degree; omega
      have hw := j.right_value.2
      have hlo := j.lower 0 (show U.coeff 0 ≠ 0 by simp [hU0])
      simp [hj, coeffWeight, coeffVal, hU0] at hw hlo
      change 2 ≤ ((U.coeff 3).natAbs.factorization 2 : ℤ) at hv3lo
      have hv3 : coeffVal U 3 = 2 := by unfold coeffVal; omega
      refine ⟨hv3,fun _ => ?_,fun hn => by omega⟩
      by_cases hz : U.coeff 2 = 0
      · rw [hz]; exact dvd_zero _
      have hv := j.lower 2 hz
      norm_num [coeffWeight, hj, hv3] at hw hv
      have hval : 2 ≤ coeffVal U 2 := by omega
      have hnat : 2 ≤ (U.coeff 2).natAbs.factorization 2 := by
        unfold coeffVal at hval
        exact_mod_cast hval
      have h4 := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2)
        (Int.natAbs_ne_zero.mpr hz)).mpr hnat
      exact Int.natAbs_dvd_natAbs.mp (by simpa using h4)
    · have he : Endpoints (weight 1 2) n (8*u) (8*u+4) := by
        rw [hn8,hs5]
        exact one_half_endpoints_five u
      obtain ⟨j⟩ := factor_endpoints hUV hU hV (by decide : 0 < 2) (by decide : Nat.Coprime 1 2) he
      have h0nz : U.coeff 0 ≠ 0 := by simp [hU0]
      have hj2 : 2 ≤ j.right := by have := j.right_ge_of_sum; omega
      have hm0 : j.minimum ≤ 0 := by
        simpa [coeffWeight,coeffVal,hU0] using j.lower 0 h0nz
      have hj : j.right = 2 := by
        have hjle := j.right_le_degree
        by_contra! he
        have h3 : j.right = 3 := by omega
        have hw := j.right_value.2
        rw [h3] at hw
        norm_num [coeffWeight] at hw
        omega
      have h2nz : U.coeff 2 ≠ 0 := hj ▸ j.right_value.1
      have hv2 : coeffVal U 2 = 1 := by
        have hw := j.right_value.2
        rw [hj] at hw
        norm_num [coeffWeight] at hw
        have h2 := evenCoeffs 2 (by decide) h2nz
        omega
      have he' : Endpoints (weight 1 1) n (8*u+4) n := by
        rw [hn8,hs5]
        exact one_endpoints_five u
      obtain ⟨j'⟩ := factor_endpoints hUV hU hV (by decide : 0 < 1) (by decide : Nat.Coprime 1 1) he'
      have hj' : j'.right = 3 := by have := j'.right_ge_of_sum; have := j'.right_le_degree; omega
      have hw := j'.right_value.2
      have hlo := j'.lower 2 h2nz
      rw [hj'] at hw
      norm_num [coeffWeight, hv2] at hw hlo
      have hv3 : coeffVal U 3 = 2 := by
        change 2 ≤ coeffVal U 3 at hv3lo
        omega
      refine ⟨hv3,fun h => by omega,fun _ => ?_⟩
      have hnat : (U.coeff 2).natAbs.factorization 2 = 1 := by
        unfold coeffVal at hv2
        exact_mod_cast hv2
      have hnz := Int.natAbs_ne_zero.mpr h2nz
      have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=1) hnz).mpr (by omega)
      have hi2 : (2:ℤ) ∣ U.coeff 2 := Int.natAbs_dvd_natAbs.mp (by simpa using h2)
      have hi4 : ¬ (4:ℤ) ∣ U.coeff 2 := by
        intro hi4
        have hh : 2^2 ∣ (U.coeff 2).natAbs := by
          simpa using Int.natAbs_dvd_natAbs.mpr hi4
        have := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hnz).mp hh
        omega
      omega
  have he : U.reverse.coeff 0 = U.coeff 3 := by
    rw [coeff_reverse, revAt_le (Nat.zero_le _), Nat.sub_zero, hUd]
  have he1 : U.reverse.coeff 1 = U.coeff 2 := by
    rw [coeff_reverse,revAt_le (by omega),hUd]
  refine ⟨hs35, U.reverse, hrM, hrd, hrMap, ?_, ?_, ?_⟩
  · rw [he]
    have hval := hmiddle.1
    unfold coeffVal at hval
    exact_mod_cast hval
  · rw [he1]
    exact hmiddle.2.1
  · rw [he1]
    exact hmiddle.2.2

theorem cubic_factor_restrictions {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd3 : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    (n % 8 = 3 ∨ n % 8 = 5) ∧
    ∃ A : ℤ[X], A.Monic ∧ A.natDegree = 3 ∧
      A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse ∧
      (A.coeff 0).natAbs.factorization 2 = 2 := by
  obtain ⟨hn',A,hm,hd,hm',hc,_,_⟩ := cubic_factor_restrictions_strong hn ho hg hd3 hdiv
  exact ⟨hn',A,hm,hd,hm',hc⟩

/-- The nonleading coefficients of a monic integral reciprocal are even
under the integral normalization of a rational cubic divisor. -/
theorem reciprocal_coeffs_even_of_cubic {n : ℕ} {g : ℚ[X]} (hg : g.Monic)
    (hd : g.natDegree = 3) (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse) :
    (2 : ℤ) ∣ A.coeff 1 ∧ (2 : ℤ) ∣ A.coeff 2 := by
  obtain ⟨U,V,hUV,hU0,hV0,hUd,_,_,_,hUmap⟩ := exists_int_factors_of_rat_dvd n hg hdiv
  change U*V = intPolynomial n at hUV
  have hU : U ≠ 0 := fun h => by simp [h] at hU0
  have hV : V ≠ 0 := fun h => by simp [h] at hV0
  have hUeven (k : ℕ) (hk : 0 < k) : (2 : ℤ) ∣ U.coeff k := by
    by_cases hz : U.coeff k = 0
    · rw [hz]; exact dvd_zero _
    · have hval := factor_even hUV hU hV hU0 k hk hz
      unfold coeffVal at hval
      have hnz : (U.coeff k).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
      have hdvd : 2 ^ 1 ∣ (U.coeff k).natAbs :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hnz).2 (by exact_mod_cast hval)
      apply Int.natAbs_dvd_natAbs.mp
      change 2 ∣ (U.coeff k).natAbs
      simpa only [pow_one] using hdvd
  have he : A = U.reverse := by
    ext k
    have hc := congrArg (fun p : ℚ[X] => p.coeff k) (hAmap.trans hUmap.symm)
    simp only [coeff_map, Int.coe_castRingHom] at hc
    exact_mod_cast hc
  rw [he]
  constructor
  · rw [coeff_reverse, revAt_le (by omega), hUd, hd]
    exact hUeven 2 (by decide)
  · rw [coeff_reverse, revAt_le (by omega), hUd, hd]
    exact hUeven 1 (by decide)

end OMA.A115257Cubic

namespace OMA.A115257Cubic

open Polynomial OeisA115257
open OMA.A115257Cubic.ParentLemmas

theorem no_cubic_factor_of_large_odd {n : ℕ} (hn : 2 ^ 18 + 3 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd3 : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  intro hdiv
  have hn' : 11 ≤ n := (by norm_num : 11 ≤ 2 ^ 18 + 3).trans hn
  obtain ⟨_, A, hAm, hAd, hAmap, hv⟩ := cubic_factor_restrictions hn' ho hg hd3 hdiv
  exact no_cubic_of_v2_two_large hn hdiv hAm hAd hAmap hv

theorem bounded_cubic_cases {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd3 : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    n < 2 ^ 18 + 3 ∧ (n % 8 = 3 ∨ n % 8 = 5) := by
  exact ⟨lt_of_not_ge (fun h => no_cubic_factor_of_large_odd h ho hg hd3 hdiv),
    (cubic_factor_restrictions hn ho hg hd3 hdiv).1⟩

end OMA.A115257Cubic

/- Nonnegative forward differences of scaled A115257 coefficients. -/

namespace OMA.A115257Cubic

private def difference (f : ℕ → ℝ) (m : ℕ) : ℝ := f m - f (m+1)

private def differences : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | j+1, f => difference (differences j f)

private def CompleteMonotone (f : ℕ → ℝ) : Prop := ∀ j m, 0 ≤ differences j f m

lemma difference_shift (f : ℕ → ℝ) (j m : ℕ) :
    differences j (fun k => f (k+1)) m = differences j f (m+1) := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    simp only [differences, difference]
    rw [ih m, ih (m+1)]

lemma differences_difference (f : ℕ → ℝ) (j m : ℕ) :
    differences j (difference f) m = differences (j+1) f m := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    simp only [differences, difference]
    rw [ih m, ih (m+1)]
    rfl

lemma differences_add (f g : ℕ → ℝ) (j m : ℕ) :
    differences j (fun k => f k+g k) m = differences j f m+differences j g m := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih =>
    simp only [differences, difference]
    rw [ih m, ih (m+1)]
    ring

lemma completeMonotone_mul {f g : ℕ → ℝ} (hf : CompleteMonotone f)
    (hg : CompleteMonotone g) : CompleteMonotone (fun k => f k*g k) := by
  intro j
  induction j generalizing f g with
  | zero => intro m; exact mul_nonneg (hf 0 m) (hg 0 m)
  | succ j ih =>
    intro m
    have hshift : CompleteMonotone (fun k => f (k+1)) := by
      intro j' m'
      rw [difference_shift]
      exact hf _ _
    have hfd : CompleteMonotone (difference f) := by
      intro j' m'
      rw [differences_difference]
      exact hf _ _
    have hgd : CompleteMonotone (difference g) := by
      intro j' m'
      rw [differences_difference]
      exact hg _ _
    have he : difference (fun k => f k*g k) =
        (fun k => difference f k*g k + f (k+1)*difference g k) := by
      funext k
      unfold difference
      ring
    rw [← differences_difference, he, differences_add]
    exact add_nonneg (ih hfd hg m) (ih hshift hgd m)

private def rising (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => rising a j*(a+j)

lemma rising_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < rising a n := by
  induction n with
  | zero => simp [rising]
  | succ n ih => exact mul_pos ih (by positivity)

private noncomputable def betaWeight (a b : ℝ) (m j : ℕ) : ℝ :=
  rising a m * rising b j / rising (a+b) (m+j)

lemma betaWeight_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m j : ℕ) :
    0 < betaWeight a b m j :=
  div_pos (mul_pos (rising_pos ha _) (rising_pos hb _)) (rising_pos (add_pos ha hb) _)

lemma betaWeight_succ_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m j : ℕ) :
    betaWeight a b (m+1) j = betaWeight a b m j*(a+m)/(a+b+m+j) := by
  unfold betaWeight
  rw [show m+1+j=m+j+1 by omega]
  simp only [rising, Nat.cast_add]
  have hR := (rising_pos (add_pos ha hb) (m+j)).ne'
  have hD : a+b+(m:ℝ)+j ≠ 0 := by positivity
  have hD' : a+b+((m:ℝ)+j) ≠ 0 := by positivity
  field_simp
  ring

lemma betaWeight_succ_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m j : ℕ) :
    betaWeight a b m (j+1) = betaWeight a b m j*(b+j)/(a+b+m+j) := by
  unfold betaWeight
  rw [show m+(j+1)=m+j+1 by omega]
  simp only [rising, Nat.cast_add]
  have hR := (rising_pos (add_pos ha hb) (m+j)).ne'
  have hD : a+b+(m:ℝ)+j ≠ 0 := by positivity
  have hD' : a+b+((m:ℝ)+j) ≠ 0 := by positivity
  field_simp
  ring

lemma betaWeight_difference {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (m j : ℕ) :
    betaWeight a b m j - betaWeight a b (m+1) j = betaWeight a b m (j+1) := by
  rw [betaWeight_succ_left ha hb, betaWeight_succ_right ha hb, sub_eq_iff_eq_add, ← add_div]
  have hp : a+b+m+j ≠ 0 := by positivity
  apply (eq_div_iff hp).2
  ring

lemma differences_betaWeight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (j m : ℕ) :
    differences j (fun k => betaWeight a b k 0) m = betaWeight a b m j := by
  induction j generalizing m with
  | zero => rfl
  | succ j ih => simp only [differences, difference, ih]; exact betaWeight_difference ha hb m j

lemma completeMonotone_betaWeight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    CompleteMonotone (fun k => betaWeight a b k 0) := by
  intro j m
  rw [differences_betaWeight ha hb]
  exact (betaWeight_pos ha hb _ _).le

open OMA.A115257Cubic.ParentLemmas

private noncomputable def normalizedQ (n : ℕ) : ℝ :=
  (((Nat.centralBinom n)^2/(n+1) : ℕ) : ℝ)/(16:ℝ)^n

lemma normalizedQ_succ (n : ℕ) :
    normalizedQ (n+1) =
      (2*(n:ℝ)+1)^2/(4*((n:ℝ)+1)*((n:ℝ)+2))*normalizedQ n := by
  have h : ((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ) =
      2*(2*(n:ℝ)+1)*(Nat.centralBinom n:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have he := (eq_div_iff hn).mpr (by linarith only [h] :
    (Nat.centralBinom (n+1):ℝ)*((n:ℝ)+1) = 2*(2*(n:ℝ)+1)*(Nat.centralBinom n:ℝ))
  unfold normalizedQ
  rw [cQ_cast_real (n+1), cQ_cast_real n, he, pow_succ]
  push_cast
  field_simp
  ring

lemma normalizedQ_beta (n : ℕ) :
    normalizedQ n = betaWeight (1/2) (1/2) n 0 * betaWeight (1/2) (3/2) n 0 := by
  induction n with
  | zero => norm_num [normalizedQ, betaWeight, rising, Nat.centralBinom]
  | succ n ih =>
    rw [normalizedQ_succ, ih,
      betaWeight_succ_left (by norm_num : 0 < (1/2:ℝ)) (by norm_num : 0 < (1/2:ℝ)),
      betaWeight_succ_left (by norm_num : 0 < (1/2:ℝ)) (by norm_num : 0 < (3/2:ℝ))]
    push_cast
    have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
    have hn2 : (n:ℝ)+2 ≠ 0 := by positivity
    have he1 : (1/2:ℝ)+1/2+n+0 = (n:ℝ)+1 := by ring
    have he2 : (1/2:ℝ)+3/2+n+0 = (n:ℝ)+2 := by ring
    rw [he1, he2]
    field_simp
    ring

theorem normalizedQ_differences_nonnegative : CompleteMonotone normalizedQ := by
  have he : normalizedQ = (fun n => betaWeight (1/2) (1/2) n 0 * betaWeight (1/2) (3/2) n 0) :=
    funext normalizedQ_beta
  rw [he]
  exact completeMonotone_mul (completeMonotone_betaWeight (by norm_num) (by norm_num))
    (completeMonotone_betaWeight (by norm_num) (by norm_num))

lemma normalizedQ_differences_le (m j : ℕ) : differences j normalizedQ m ≤ normalizedQ m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change differences j normalizedQ m - differences j normalizedQ (m+1) ≤ normalizedQ m
    linarith [normalizedQ_differences_nonnegative j (m+1)]

end OMA.A115257Cubic

/- Finite alternating-sum bounds using nonnegative coefficient differences. -/

namespace OMA.A115257Cubic

open scoped BigOperators

private def altSum (t : ℝ) (m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-t)^k * f k

private lemma altSum_succ (t : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    altSum t (m+1) f = altSum t m f + (-t)^m*f m := by
  simp only [altSum, Finset.sum_range_succ]

private lemma altSum_shift (t : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    altSum t m f + t*altSum t m (fun k => f (k+1)) = f 0-(-t)^m*f m := by
  induction m with
  | zero => simp [altSum]
  | succ m ih =>
    rw [altSum_succ, altSum_succ, pow_succ]
    linarith only [ih, show t*((-t)^m*f (m+1)) + ((-t)^m*(-t))*f (m+1)=0 by ring]

private lemma altSum_difference (t : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    altSum t m (difference f) = altSum t m f - altSum t m (fun k => f (k+1)) := by
  simp only [altSum, difference, mul_sub, Finset.sum_sub_distrib]

private lemma altSum_step (t : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    (1+t)*altSum t m f =
      (f 0-(-t)^m*f m)+t*altSum t m (difference f) := by
  rw [altSum_difference]
  linarith only [altSum_shift t m f]

/-- A finite expansion for the alternating sum. The remainder is another
alternating sum of higher differences. -/
theorem altSum_expansion {t : ℝ} (ht : 0 ≤ t) (m J : ℕ) (f : ℕ → ℝ) :
    (1+t)*altSum t m f =
      (∑ j ∈ Finset.range J, (t/(1+t))^j * (differences j f 0 - (-t)^m*differences j f m)) +
        (1+t)*((t/(1+t))^J * altSum t m (differences J f)) := by
  induction J with
  | zero => simp [differences]
  | succ J ih =>
    let q := t/(1+t)
    have hq : (1+t)*q = t := by dsimp [q]; field_simp
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    change (1+t)*(q^J*altSum t m (differences J f)) =
      q^J*(differences J f 0 - (-t)^m*differences J f m) +
        (1+t)*(q^(J+1)*altSum t m (difference (differences J f)))
    calc
      (1+t)*(q^J*altSum t m (differences J f)) =
          q^J*((1+t)*altSum t m (differences J f)) := by ring
      _ = q^J*((differences J f 0 - (-t)^m*differences J f m) +
          t*altSum t m (difference (differences J f))) := by rw [altSum_step]
      _ = q^J*(differences J f 0 - (-t)^m*differences J f m) +
          q^J*t*altSum t m (difference (differences J f)) := by ring
      _ = q^J*(differences J f 0 - (-t)^m*differences J f m) +
          q^J*((1+t)*q)*altSum t m (difference (differences J f)) := by rw [hq]
      _ = _ := by rw [pow_succ]; ring

lemma abs_altSum_le {t : ℝ} (ht : 1 ≤ t) (m : ℕ) {f : ℕ → ℝ}
    (hf : ∀ k, |f k| ≤ 1) : |altSum t m f| ≤ (m : ℝ)*t^m := by
  unfold altSum
  calc
    |∑ k ∈ Finset.range m, (-t)^k*f k| ≤
        ∑ k ∈ Finset.range m, |(-t)^k*f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range m, t^m := by
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (by linarith : 0 ≤ t)]
      exact (mul_le_of_le_one_right (by positivity) (hf k)).trans
        (pow_le_pow_right₀ ht (Nat.le_of_lt (Finset.mem_range.mp hk)))
    _ = (m : ℝ)*t^m := by simp

lemma normalizedQ_pos (m : ℕ) : 0 < normalizedQ m := by
  unfold normalizedQ
  have hn := OMA.A115257Cubic.ParentLemmas.cQ_pos m
  exact div_pos (by exact_mod_cast hn) (by positivity)

lemma normalizedQ_le_one (m : ℕ) : normalizedQ m ≤ 1 := by
  induction m with
  | zero => norm_num [normalizedQ, Nat.centralBinom]
  | succ m ih =>
    exact (sub_nonneg.mp (normalizedQ_differences_nonnegative 1 m)).trans ih

/-- An algebraic error bound for evaluating the scaled polynomial at a negative input.
The bound does not use numerical integration. -/
theorem normalizedQ_altSum_error {t : ℝ} (ht : 1 ≤ t) {m : ℕ} (hm : Even m) (J : ℕ) :
    |(1+t)*altSum t m normalizedQ -
      (∑ j ∈ Finset.range J, (t/(1+t))^j *
        (differences j normalizedQ 0 - t^m*differences j normalizedQ m))| ≤
      (1+t)*(t/(1+t))^J*((m : ℝ)*t^m) := by
  rw [altSum_expansion (by linarith : 0≤t) m J normalizedQ]
  have hneg : (-t)^m = t^m := hm.neg_pow t
  simp only [hneg, add_sub_cancel_left, abs_mul]
  rw [abs_of_nonneg (by linarith : 0 ≤ 1+t),
    abs_of_nonneg (by positivity : 0 ≤ (t/(1+t))^J), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_altSum_le ht m (fun k => by
    rw [abs_of_nonneg (normalizedQ_differences_nonnegative J k)]
    exact (normalizedQ_differences_le k J).trans (normalizedQ_le_one k))) (by positivity)

end OMA.A115257Cubic

/- The second A115257 polynomial in odd degree has at most one negative root. -/

namespace OMA.A115257Cubic

open scoped BigOperators

private def series (n : ℕ) (x : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, f i * x^i

private lemma series_pos {n : ℕ} {x : ℝ} {f : ℕ → ℝ} (hn : 0 < n)
    (hx : 0 ≤ x) (hf : ∀ i, 0 < f i) : 0 < series n x f := by
  unfold series
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hf i).le (pow_nonneg hx _)) ?_
  exact ⟨0, Finset.mem_range.mpr hn, by simpa using hf 0⟩

private lemma cross_power {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) {i j : ℕ} (hij : i ≤ j) :
    x^j*y^i ≤ y^j*x^i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hp := pow_le_pow_left₀ hx hxy d
  rw [pow_add, pow_add]
  have h := mul_le_mul_of_nonneg_left hp (mul_nonneg (pow_nonneg hx i) (pow_nonneg (hx.trans hxy) i))
  linarith only [h]

private lemma series_cross_le (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (a b : ℕ → ℝ) (h : ∀ i j, i ≤ j → b i*a j ≤ b j*a i) :
    series n x b*series n y a ≤ series n y b*series n x a := by
  let D (i j : ℕ) := b i*a j*(y^i*x^j-x^i*y^j)
  have hnn (i j : ℕ) : 0 ≤ D i j + D j i := by
    have he : D i j + D j i = (b i*a j-b j*a i)*(y^i*x^j-x^i*y^j) := by dsimp [D]; ring
    rw [he]
    rcases le_total i j with hij | hji
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (h i j hij))
        (sub_nonpos.mpr (by simpa only [mul_comm] using cross_power hx hxy hij))
    · exact mul_nonneg (sub_nonneg.mpr (h j i hji))
        (sub_nonneg.mpr (by simpa only [mul_comm] using cross_power hx hxy hji))
  have hsum : 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (D i j + D j i) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j))
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun i j => D j i)] at hsum
  have he : (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, D i j) =
      series n y b*series n x a-series n x b*series n y a := by
    have expand (u v : ℝ) : series n u b * series n v a =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (b i*u^i)*(a j*v^j) := by
      unfold series
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    rw [expand y x, expand x y, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [D]
    ring
  rw [he] at hsum
  linarith

private noncomputable def ratio (k : ℕ) : ℝ := (2*(k:ℝ)+1)^2/(4*((k:ℝ)+1)*((k:ℝ)+2))

private lemma ratio_monotone : Monotone ratio := by
  apply monotone_nat_of_le_succ
  intro k
  unfold ratio
  push_cast
  have h1 : 0 < 4*((k:ℝ)+1)*((k:ℝ)+2) := by positivity
  have h2 : 0 < 4*((k:ℝ)+1+1)*((k:ℝ)+1+2) := by positivity
  apply (div_le_div_iff₀ h1 h2).mpr
  have hk : (0:ℝ) ≤ k := by positivity
  nlinarith [sq_nonneg (k:ℝ)]

private lemma even_odd_altSum (t : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    altSum t (2*n) f = series n (t^2) (fun i => f (2*i)) -
      t*series n (t^2) (fun i => f (2*i+1)) := by
  induction n with
  | zero => simp [altSum,series]
  | succ n ih =>
    have he : (-t)^(2*n) = (t^2)^n := by rw [pow_mul, neg_sq]
    unfold series at ih ⊢
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [altSum, Finset.sum_range_succ] at ih ⊢
    rw [ih, pow_succ (-t) (2*n), he]
    ring

/-- The alternating evaluation of the odd-degree polynomial has at most
one positive zero in its input magnitude. -/
theorem unique_positive_alternating_root {n : ℕ} (hn : 0 < n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (h1 : altSum s (2*n) normalizedQ = 0) (h2 : altSum t (2*n) normalizedQ = 0) :
    s = t := by
  let a := fun i : ℕ => normalizedQ (2*i)
  let b := fun i : ℕ => normalizedQ (2*i+1)
  have hbpos (i : ℕ) : 0 < b i := normalizedQ_pos _
  have hr (i j : ℕ) (hij : i ≤ j) : b i*a j ≤ b j*a i := by
    dsimp [a,b]
    rw [normalizedQ_succ (2*i), normalizedQ_succ (2*j)]
    change ratio _ * normalizedQ _ * normalizedQ _ ≤ ratio _ * normalizedQ _ * normalizedQ _
    have hh := mul_le_mul_of_nonneg_right (ratio_monotone (show 2*i ≤ 2*j by omega))
      (mul_nonneg (normalizedQ_pos (2*i)).le (normalizedQ_pos (2*j)).le)
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
  have heS : series n (s^2) a = s*series n (s^2) b := by
    rw [even_odd_altSum] at h1
    exact sub_eq_zero.mp h1
  have heT : series n (t^2) a = t*series n (t^2) b := by
    rw [even_odd_altSum] at h2
    exact sub_eq_zero.mp h2
  have hBs := series_pos hn (sq_nonneg s) hbpos
  have hBt := series_pos hn (sq_nonneg t) hbpos
  rcases lt_trichotomy s t with hst | he | hts
  · have hcross := series_cross_le n (sq_nonneg s) (by nlinarith : s^2 ≤ t^2) a b hr
    rw [heS,heT] at hcross
    have hh := mul_lt_mul_of_pos_right hst (mul_pos hBs hBt)
    exfalso
    linarith only [hh,hcross]
  · exact he
  · have hcross := series_cross_le n (sq_nonneg t) (by nlinarith : t^2 ≤ s^2) a b hr
    rw [heS,heT] at hcross
    have hh := mul_lt_mul_of_pos_right hts (mul_pos hBs hBt)
    exfalso
    linarith only [hh,hcross]

/-- Every positive zero lies in a bracket with opposite endpoint signs. -/
theorem alternating_root_mem_bracket {n : ℕ} (hn : 0 < n) {s l r : ℝ} (hs : 0 < s)
    (hl : 0 < l) (hlr : l ≤ r) (hroot : altSum s (2*n) normalizedQ = 0)
    (hpos : 0 < altSum l (2*n) normalizedQ) (hneg : altSum r (2*n) normalizedQ < 0) :
    s ∈ Set.Icc l r := by
  have hcont : Continuous (fun t => altSum t (2*n) normalizedQ) := by unfold altSum; fun_prop
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' hlr hcont.continuousOn
    (show 0 ∈ Set.Icc (altSum r (2*n) normalizedQ) (altSum l (2*n) normalizedQ)
      from ⟨hneg.le,hpos.le⟩)
  have he := unique_positive_alternating_root hn hs (hl.trans_le ht.1) hroot hzero
  exact he ▸ ht

private lemma ratio_strict : StrictMono ratio := by
  apply strictMono_nat_of_lt_succ
  intro k
  unfold ratio
  push_cast
  have h1 : 0 < 4*((k:ℝ)+1)*((k:ℝ)+2) := by positivity
  have h2 : 0 < 4*((k:ℝ)+1+1)*((k:ℝ)+1+2) := by positivity
  apply (div_lt_div_iff₀ h1 h2).mpr
  have hk : (0:ℝ) ≤ k := by positivity
  nlinarith [sq_nonneg (k:ℝ)]

private lemma pair_formula (t : ℝ) (k : ℕ) :
    altSum t (2*k) normalizedQ =
      ∑ i ∈ Finset.range k, (1-t*ratio (2*i))*normalizedQ (2*i)*(t^2)^i := by
  rw [even_odd_altSum]
  unfold series
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [normalizedQ_succ (2*i)]
  change _ - t * (ratio (2*i)*normalizedQ (2*i)*(t^2)^i) = _
  ring

/-- Increasing the odd degree strictly decreases the magnitude of the negative root. -/
theorem positive_roots_strict_anti {j k : ℕ} (hj : 0 < j) (hjk : j < k)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hjs : altSum s (2*j) normalizedQ = 0)
    (hkt : altSum t (2*k) normalizedQ = 0) : t < s := by
  have hratio : 1 < s*ratio (2*j) := by
    by_contra! h
    rw [pair_formula] at hjs
    have hplus (i : ℕ) (hi : i ∈ Finset.range j) :
        0 < (1-s*ratio (2*i))*normalizedQ (2*i)*(s^2)^i := by
      have hlt := ratio_strict (show 2*i < 2*j by have := Finset.mem_range.mp hi; omega)
      have hst := mul_lt_mul_of_pos_left hlt hs
      exact mul_pos (mul_pos (sub_pos.mpr (hst.trans_le h)) (normalizedQ_pos _)) (by positivity)
    have he := Finset.sum_pos' (fun i hi => (hplus i hi).le)
      ⟨0,Finset.mem_range.mpr hj,hplus 0 (Finset.mem_range.mpr hj)⟩
    linarith
  have hneg : altSum s (2*k) normalizedQ < 0 := by
    rw [pair_formula] at hjs ⊢
    rw [Finset.sum_range_add_sum_Ico _ hjk.le |>.symm, hjs,zero_add]
    apply Finset.sum_neg'
    · intro i hi
      have hji := (Finset.mem_Ico.mp hi).1
      have hle := ratio_monotone (show 2*j ≤ 2*i by omega)
      have hst := hratio.trans_le (mul_le_mul_of_nonneg_left hle hs.le)
      exact (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hst)
        (normalizedQ_pos _)) (by positivity)).le
    · refine ⟨j,Finset.mem_Ico.mpr ⟨le_rfl,hjk⟩,?_⟩
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hratio)
        (normalizedQ_pos _)) (by positivity)
  have hcont : Continuous (fun x => altSum x (2*k) normalizedQ) := by unfold altSum; fun_prop
  have h0 : 0 < altSum 0 (2*k) normalizedQ := by
    rw [pair_formula]
    refine Finset.sum_pos' (fun i _ => ?_) ?_
    · simpa using mul_nonneg (normalizedQ_pos (2*i)).le
        (pow_nonneg (by norm_num : (0:ℝ) ≤ 0) i)
    · exact ⟨0,Finset.mem_range.mpr (by omega),by simpa using normalizedQ_pos 0⟩
  obtain ⟨w,hw,hzero⟩ := intermediate_value_Icc' hs.le hcont.continuousOn
    (show 0 ∈ Set.Icc (altSum s (2*k) normalizedQ) (altSum 0 (2*k) normalizedQ) from ⟨hneg.le,h0.le⟩)
  change altSum w (2*k) normalizedQ = 0 at hzero
  have hw0 : 0 < w := lt_of_le_of_ne hw.1 (by intro h; rw [← h] at hzero; linarith)
  have hws : w < s := lt_of_le_of_ne hw.2 (by intro h; rw [h] at hzero; linarith)
  rwa [unique_positive_alternating_root (by omega) hw0 ht hzero hkt] at hws


end OMA.A115257Cubic

/- Soundness of the exact scaled-integer intervals used in the cubic computation. -/

namespace OMA.A115257Cubic.Dyadic

private structure Interval where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

private def Contains (S : ℤ) (I : Interval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ (S : ℝ)*x ∧ (S : ℝ)*x ≤ (I.hi : ℝ)

private def ceilDiv (a b : ℤ) : ℤ := -((-a)/b)

lemma floor_le_ratio (a b : ℤ) (hb : 0 < b) : ((a/b : ℤ) : ℝ) ≤ (a : ℝ)/(b : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast Int.ediv_mul_le a (ne_of_gt hb)

lemma ratio_le_ceil (a b : ℤ) (hb : 0 < b) : (a : ℝ)/(b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have h := floor_le_ratio (-a) b hb
  rw [Int.cast_neg,neg_div] at h
  unfold ceilDiv
  rw [Int.cast_neg]
  linarith

private def add (I J : Interval) : Interval := ⟨I.lo+J.lo,I.hi+J.hi⟩

private def subtract (I J : Interval) : Interval := ⟨I.lo-J.hi,I.hi-J.lo⟩

private def mulPos (S : ℤ) (I J : Interval) : Interval :=
  ⟨(I.lo*J.lo)/S,ceilDiv (I.hi*J.hi) S⟩

private def divPos (S : ℤ) (I J : Interval) : Interval :=
  ⟨(I.lo*S)/J.hi,ceilDiv (I.hi*S) J.lo⟩

private def mulRatio (I : Interval) (p q : ℤ) : Interval :=
  ⟨(I.lo*p)/q,ceilDiv (I.hi*p) q⟩

lemma contains_add {S : ℤ} {I J : Interval} {x y : ℝ}
    (hx : Contains S I x) (hy : Contains S J y) : Contains S (add I J) (x+y) := by
  unfold Contains add at *
  push_cast
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

lemma contains_subtract {S : ℤ} {I J : Interval} {x y : ℝ}
    (hx : Contains S I x) (hy : Contains S J y) : Contains S (subtract I J) (x-y) := by
  unfold Contains subtract at *
  push_cast
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

lemma contains_mulPos {S : ℤ} (hS : 0 < S) {I J : Interval} {x y : ℝ}
    (hIl : 0 ≤ I.lo) (hJl : 0 ≤ J.lo)
    (hx : Contains S I x) (hy : Contains S J y) : Contains S (mulPos S I J) (x*y) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hI : (0 : ℝ) ≤ I.lo := by exact_mod_cast hIl
  have hJ : (0 : ℝ) ≤ J.lo := by exact_mod_cast hJl
  have hxl := hx.1
  have hyl := hy.1
  have hxu := hx.2
  have hyu := hy.2
  have hx0 := hI.trans hxl
  have hy0 := hJ.trans hyl
  have hlo := mul_le_mul hxl hyl hJ hx0
  have hhi := mul_le_mul hxu hyu hy0 (hx0.trans hxu)
  constructor
  · exact (floor_le_ratio _ S hS).trans (by
      rw [Int.cast_mul]
      apply (div_le_iff₀ hSr).mpr
      nlinarith only [hlo])
  · apply le_trans _ (ratio_le_ceil _ S hS)
    rw [Int.cast_mul]
    apply (le_div_iff₀ hSr).mpr
    nlinarith only [hhi]

lemma contains_divPos {S : ℤ} (hS : 0 < S) {I J : Interval} {x y : ℝ}
    (hIl : 0 ≤ I.lo) (hJl : 0 < J.lo)
    (hx : Contains S I x) (hy : Contains S J y) : Contains S (divPos S I J) (x/y) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hI : (0 : ℝ) ≤ I.lo := by exact_mod_cast hIl
  have hJ : (0 : ℝ) < J.lo := by exact_mod_cast hJl
  have hypos : 0 < y := pos_of_mul_pos_right (hJ.trans_le hy.1) hSr.le
  have hxnonneg : 0 ≤ x := nonneg_of_mul_nonneg_right (hI.trans hx.1) hSr
  have hJh : (0 : ℝ) < J.hi := (hJ.trans_le hy.1).trans_le hy.2
  have hJhint : 0 < J.hi := by exact_mod_cast hJh
  have hXL := mul_le_mul_of_nonneg_right hx.1 hypos.le
  have hYL := mul_le_mul_of_nonneg_left hy.2 hxnonneg
  have hXU := mul_le_mul_of_nonneg_right hx.2 hypos.le
  have hYU := mul_le_mul_of_nonneg_left hy.1 hxnonneg
  constructor
  · apply (floor_le_ratio _ _ hJhint).trans
    rw [Int.cast_mul]
    simp only [← mul_div_assoc]
    apply (div_le_div_iff₀ hJh hypos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hXL hSr.le,mul_le_mul_of_nonneg_left hYL hSr.le]
  · apply le_trans _ (ratio_le_ceil _ _ hJl)
    rw [Int.cast_mul]
    simp only [← mul_div_assoc]
    apply (div_le_div_iff₀ hypos hJ).mpr
    nlinarith [mul_le_mul_of_nonneg_left hXU hSr.le,mul_le_mul_of_nonneg_left hYU hSr.le]

lemma contains_mulRatio {S : ℤ} {I : Interval} {x : ℝ} {p q : ℤ}
    (hp : 0 ≤ p) (hq : 0 < q) (hx : Contains S I x) : Contains S (mulRatio I p q) (x*p/q) := by
  have hpr : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hl := mul_le_mul_of_nonneg_right hx.1 hpr
  have hu := mul_le_mul_of_nonneg_right hx.2 hpr
  constructor
  · apply (floor_le_ratio _ _ hq).trans
    rw [Int.cast_mul]
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith only [hl]) hqr.le
  · apply le_trans _ (ratio_le_ceil _ _ hq)
    rw [Int.cast_mul]
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by nlinarith only [hu]) hqr.le

end OMA.A115257Cubic.Dyadic

/- Executable power and Horner rules for the positive quantities in the sign check. -/

namespace OMA.A115257Cubic.Dyadic

private def exactNat (S : ℤ) (n : ℕ) : Interval := ⟨S*n,S*n⟩

lemma contains_exactNat (S : ℤ) (n : ℕ) : Contains S (exactNat S n) n := by
  simp [Contains,exactNat,Int.cast_mul]

private def exactScaled (z : ℤ) : Interval := ⟨z,z⟩

lemma contains_exactScaled {S : ℤ} (hS : 0 < S) (z : ℤ) :
    Contains S (exactScaled z) ((z:ℝ)/(S:ℝ)) := by
  have hn : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  simp [Contains,exactScaled,mul_div_cancel₀,mul_comm (S:ℝ),hn]

private def clamp (I : Interval) : Interval := ⟨max 0 I.lo,I.hi⟩

lemma contains_clamp {S : ℤ} (hS : 0 < S) {I : Interval} {x : ℝ}
    (hx : Contains S I x) (h : 0 ≤ x) : Contains S (clamp I) x := by
  have hs : (0:ℝ) ≤ S := by exact_mod_cast hS.le
  exact ⟨by exact_mod_cast (max_le (mul_nonneg hs h) hx.1), hx.2⟩

private def mulNN (S : ℤ) (I J : Interval) : Interval := mulPos S (clamp I) (clamp J)

lemma contains_mulNN {S : ℤ} (hS : 0 < S) {I J : Interval} {x y : ℝ}
    (hx : Contains S I x) (hy : Contains S J y) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    Contains S (mulNN S I J) (x*y) :=
  contains_mulPos hS (le_max_left _ _) (le_max_left _ _)
    (contains_clamp hS hx hx0) (contains_clamp hS hy hy0)

private def squarePower (S : ℤ) (I : Interval) (n : ℕ) : Interval :=
  if hz : n = 0 then exactNat S 1 else
    let P := squarePower S I (n/2)
    let Q := mulNN S P P
    if n%2 = 0 then Q else mulNN S I Q
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)

lemma contains_squarePower {S : ℤ} (hS : 0 < S) {I : Interval} {x : ℝ} (hx : Contains S I x)
    (hx0 : 0 ≤ x) (n : ℕ) : Contains S (squarePower S I n) (x^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [squarePower]
    by_cases hzero : n = 0
    · simpa [hzero] using contains_exactNat S 1
    · rw [dif_neg hzero]
      have hp := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hzero) (by decide))
      have hh : 0 ≤ x^(n/2) := pow_nonneg hx0 _
      have hsq := contains_mulNN hS hp hp hh hh
      by_cases h : n%2=0
      · rw [if_pos h]
        convert hsq using 1
        nth_rw 1 [show n=2*(n/2) by omega]
        rw [mul_comm 2, pow_mul, pow_two]
      · rw [if_neg h]
        have he := contains_mulNN hS hx hsq hx0 (mul_nonneg hh hh)
        convert he using 1
        nth_rw 1 [show n=2*(n/2)+1 by omega]
        rw [pow_add, mul_comm 2, pow_mul, pow_two, pow_one]
        ring

private def horner (S : ℤ) (T : Interval) : List Interval → Interval
  | [] => exactNat S 0
  | A::xs => add A (mulNN S T (horner S T xs))

private def realHorner (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::xs => a+t*realHorner t xs

lemma realHorner_nonnegative {t : ℝ} (ht : 0 ≤ t) (xs : List ℝ)
    (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ realHorner t xs := by
  induction xs with
  | nil => simp [realHorner]
  | cons a xs ih =>
    exact add_nonneg (h _ (List.mem_cons_self ..)) (mul_nonneg ht
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))))

lemma contains_horner {S : ℤ} (hS : 0 < S) {T : Interval} {t : ℝ} (ht : Contains S T t)
    (ht0 : 0 ≤ t) {xs : List Interval} {ys : List ℝ} (h : List.Forall₂ (Contains S) xs ys)
    (hy0 : ∀ y ∈ ys, 0 ≤ y) : Contains S (horner S T xs) (realHorner t ys) := by
  induction h with
  | nil => simpa [horner,realHorner] using contains_exactNat S 0
  | @cons x y xs ys hxy ht' ih =>
    have hn (y : ℝ) (hy : y ∈ ys) : 0 ≤ y := hy0 y (List.mem_cons_of_mem _ hy)
    exact contains_add hxy (contains_mulNN hS ht (ih hn) ht0 (realHorner_nonnegative ht0 ys hn))

private def normalizedCoeffInterval (S : ℤ) : ℕ → Interval
  | 0 => exactNat S 1
  | n+1 => mulRatio (normalizedCoeffInterval S n) ((2*(n:ℤ)+1)^2)
      (4*((n:ℤ)+1)*((n:ℤ)+2))

lemma normalizedCoeffInterval_sound (S : ℤ) (n : ℕ) :
    Contains S (normalizedCoeffInterval S n) (normalizedQ n) := by
  induction n with
  | zero =>
    have he : normalizedQ 0 = 1 := by norm_num [normalizedQ,Nat.centralBinom]
    simpa [normalizedCoeffInterval,he] using contains_exactNat S 1
  | succ n ih =>
    simp only [normalizedCoeffInterval]
    have he := contains_mulRatio
      (p := (2*(n:ℤ)+1)^2) (q := 4*((n:ℤ)+1)*((n:ℤ)+2)) (by positivity) (by positivity) ih
    rw [normalizedQ_succ]
    convert he using 1
    push_cast
    ring

end OMA.A115257Cubic.Dyadic

/- Computing all the required differences without expanding a binary recursion tree. -/

namespace OMA.A115257Cubic.Dyadic

private def differenceRow : List Interval → List Interval
  | [] => []
  | [_] => []
  | a::b::rest => subtract a b :: differenceRow (b::rest)

lemma length_differenceRow (xs : List Interval) : (differenceRow xs).length = xs.length-1 := by
  induction xs with
  | nil => simp [differenceRow]
  | cons a xs ih =>
    cases xs with
    | nil => simp [differenceRow]
    | cons b rest => simp [differenceRow,ih]

private def RowContains (S : ℤ) (xs : List Interval) (f : ℕ → ℝ) : Prop :=
  ∀ i (hi : i < xs.length), Contains S xs[i] (f i)

private lemma differenceRow_sound {S : ℤ} {xs : List Interval} {f : ℕ → ℝ}
    (h : RowContains S xs f) : RowContains S (differenceRow xs) (difference f) := by
  induction xs generalizing f with
  | nil => intro i hi; simp [differenceRow] at hi
  | cons a xs ih =>
    cases xs with
    | nil => intro i hi; simp [differenceRow] at hi
    | cons b rest =>
      intro i hi
      cases i with
      | zero =>
        have h0 := h 0 (by simp)
        have h1 := h 1 (by simp)
        exact contains_subtract h0 h1
      | succ i =>
        have htail : RowContains S (b::rest) (fun k => f (k+1)) := by
          intro k hk
          have hh := h (k+1) (by simpa using Nat.succ_lt_succ hk)
          simpa using hh
        have hil : i < (differenceRow (b::rest)).length := by
          simpa [differenceRow] using hi
        have hi' := ih htail i hil
        exact hi'

private def differenceHeads : ℕ → List Interval → List Interval
  | 0, _ => []
  | K+1, xs => xs.headD ⟨0,0⟩ :: differenceHeads K (differenceRow xs)

lemma differenceHeads_sound {S : ℤ} {xs : List Interval} {f : ℕ → ℝ}
    (h : RowContains S xs f) {K : ℕ} (hK : K ≤ xs.length) :
    List.Forall₂ (Contains S) (differenceHeads K xs)
      ((List.range K).map (fun j => differences j f 0)) := by
  induction K generalizing xs f with
  | zero => exact List.Forall₂.nil
  | succ K ih =>
    have hlt : 0 < xs.length := by omega
    have hK' : K ≤ (differenceRow xs).length := by rw [length_differenceRow]; omega
    have ht := ih (differenceRow_sound h) hK'
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have he : (fun j => differences j (difference f) 0) =
        (fun j => differences (j+1) f 0) := funext fun j => differences_difference f j 0
    rw [he] at ht
    have h0 : Contains S (xs.headD ⟨0,0⟩) (f 0) := by
      cases xs with
      | nil => simp at hlt
      | cons x xs => exact h 0 (by simp)
    exact List.Forall₂.cons h0 ht

private def normalizedRatioStep (n : ℕ) (I : Interval) : Interval :=
  mulRatio I ((2*(n:ℤ)+1)^2) (4*((n:ℤ)+1)*((n:ℤ)+2))

private lemma normalizedRatioStep_sound {S : ℤ} {I : Interval} {n : ℕ}
    (h : Contains S I (normalizedQ n)) : Contains S (normalizedRatioStep n I) (normalizedQ (n+1)) := by
  have he := contains_mulRatio
    (p := (2*(n:ℤ)+1)^2) (q := 4*((n:ℤ)+1)*((n:ℤ)+2)) (by positivity) (by positivity) h
  unfold normalizedRatioStep
  rw [normalizedQ_succ]
  convert he using 1
  push_cast
  ring

private def coefficientRow : ℕ → ℕ → Interval → List Interval
  | 0, _, _ => []
  | len+1, n, I => I :: coefficientRow len (n+1) (normalizedRatioStep n I)

lemma length_coefficientRow (len n : ℕ) (I : Interval) :
    (coefficientRow len n I).length = len := by
  induction len generalizing n I with
  | zero => rfl
  | succ len ih => simp [coefficientRow,ih]

lemma coefficientRow_sound {S : ℤ} (len : ℕ) {n : ℕ} {I : Interval}
    (h : Contains S I (normalizedQ n)) :
    RowContains S (coefficientRow len n I) (fun k => normalizedQ (n+k)) := by
  induction len generalizing n I with
  | zero => intro i hi; simp [coefficientRow] at hi
  | succ len ih =>
    intro i hi
    cases i with
    | zero => simpa [coefficientRow] using h
    | succ i =>
      have hlt : i < (coefficientRow len (n+1) (normalizedRatioStep n I)).length := by
        simpa [coefficientRow] using hi
      have h' := ih (normalizedRatioStep_sound h) i hlt
      simpa [coefficientRow, Nat.add_assoc, Nat.add_comm 1 i] using h'

end OMA.A115257Cubic.Dyadic

/- Bounds on the finite moment expansion after truncating its two sums at different orders. -/

namespace OMA.A115257Cubic

open scoped BigOperators

private noncomputable def momentPrefix (q : ℝ) (m J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, q^j*differences j normalizedQ m

lemma difference_antitone (m : ℕ) : Antitone (fun j => differences j normalizedQ m) := by
  apply antitone_nat_of_succ_le
  intro j
  change differences j normalizedQ m - differences j normalizedQ (m+1) ≤ differences j normalizedQ m
  exact sub_le_self _ (normalizedQ_differences_nonnegative j (m+1))

private lemma finite_geometric_le {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) (d : ℕ) :
    (∑ i ∈ Finset.range d, q^i) ≤ 1/(1-q) := by
  induction d with
  | zero => simp [hql.le]
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ']
    rw [← Finset.mul_sum]
    calc
      q*(∑ i ∈ Finset.range d, q^i)+1 ≤ q*(1/(1-q))+1 := by gcongr
      _ = 1/(1-q) := by
        have : 1-q ≠ 0 := by linarith
        field_simp
        ring

lemma momentPrefix_tail {q : ℝ} (hq : 0 ≤ q) (hql : q < 1) (m : ℕ) {K J : ℕ}
    (hK : K ≤ J) :
    0 ≤ momentPrefix q m J - momentPrefix q m K ∧
      momentPrefix q m J - momentPrefix q m K ≤ q^K*differences K normalizedQ m/(1-q) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hK
  have he : momentPrefix q m (K+d) - momentPrefix q m K =
      ∑ i ∈ Finset.range d, q^(K+i)*differences (K+i) normalizedQ m := by
    unfold momentPrefix
    rw [Finset.sum_range_add,add_sub_cancel_left]
  rw [he]
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg hq _) (normalizedQ_differences_nonnegative _ _)),?_⟩
  have hq0 : 0 ≤ q^K*differences K normalizedQ m :=
    mul_nonneg (pow_nonneg hq _) (normalizedQ_differences_nonnegative _ _)
  calc
    (∑ i ∈ Finset.range d, q^(K+i)*differences (K+i) normalizedQ m) ≤
        ∑ i ∈ Finset.range d, (q^K*differences K normalizedQ m)*q^i := by
      apply Finset.sum_le_sum
      intro i hi
      rw [pow_add]
      calc
        q^K*q^i*differences (K+i) normalizedQ m ≤ q^K*q^i*differences K normalizedQ m :=
          mul_le_mul_of_nonneg_left (difference_antitone m (show K ≤ K+i by omega))
            (mul_nonneg (pow_nonneg hq _) (pow_nonneg hq _))
        _ = _ := by ring
    _ = (q^K*differences K normalizedQ m)*(∑ i ∈ Finset.range d, q^i) := by rw [Finset.mul_sum]
    _ ≤ (q^K*differences K normalizedQ m)*(1/(1-q)) :=
      mul_le_mul_of_nonneg_left (finite_geometric_le hq hql d) hq0
    _ = _ := by ring

/-- The certificate can use a long initial sum and a short tail sum.
Both error terms are explicit and nonnegative for a positive input at least one. -/
theorem moment_sign_bounds {t : ℝ} (ht : 1 ≤ t) {m K J : ℕ} (hm : Even m) (hK : K ≤ J) :
    let q := t/(1+t)
    let p := momentPrefix q 0 J
    let b := momentPrefix q m K
    let tail := q^K*differences K normalizedQ m/(1-q)
    let error := (1+t)*q^J*((m:ℝ)*t^m)
    p-t^m*(b+tail)-error ≤ (1+t)*altSum t m normalizedQ ∧
      (1+t)*altSum t m normalizedQ ≤ p-t^m*b+error := by
  dsimp only
  let q := t/(1+t)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hql : q < 1 := by
    dsimp [q]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have herr := normalizedQ_altSum_error ht hm J
  change |(1+t)*altSum t m normalizedQ -
      (∑ j ∈ Finset.range J, q^j*(differences j normalizedQ 0-t^m*differences j normalizedQ m))| ≤
        (1+t)*q^J*((m:ℝ)*t^m) at herr
  have hs : (∑ j ∈ Finset.range J, q^j*(differences j normalizedQ 0-t^m*differences j normalizedQ m)) =
      momentPrefix q 0 J - t^m*momentPrefix q m J := by
    simp only [momentPrefix,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hs] at herr
  have hlo := (abs_le.mp herr).1
  have hhi := (abs_le.mp herr).2
  obtain ⟨htail0,htail1⟩ := momentPrefix_tail hq hql m hK
  have hpow : 0 ≤ t^m := by positivity
  have hl := mul_le_mul_of_nonneg_left (sub_nonneg.mp htail0) hpow
  have hu : t^m*momentPrefix q m J ≤
      t^m*(momentPrefix q m K + q^K*differences K normalizedQ m/(1-q)) :=
    mul_le_mul_of_nonneg_left (by linarith only [htail1]) hpow
  change momentPrefix q 0 J - t^m*(momentPrefix q m K + q^K*differences K normalizedQ m/(1-q)) -
      (1+t)*q^J*((m:ℝ)*t^m) ≤ (1+t)*altSum t m normalizedQ ∧
    (1+t)*altSum t m normalizedQ ≤ momentPrefix q 0 J - t^m*momentPrefix q m K +
      (1+t)*q^J*((m:ℝ)*t^m)
  exact ⟨by linarith only [hlo,hu],by linarith only [hhi,hl]⟩

end OMA.A115257Cubic

/- An executable interval checker for the signs of the scaled polynomial. -/

namespace OMA.A115257Cubic.Dyadic

open scoped BigOperators

private def divNN (S : ℤ) (I J : Interval) : Interval := divPos S (clamp I) J

lemma contains_divNN {S : ℤ} (hS : 0 < S) {I J : Interval} {x y : ℝ}
    (hJ : 0 < J.lo) (hx : Contains S I x) (hx0 : 0 ≤ x) (hy : Contains S J y) :
    Contains S (divNN S I J) (x/y) :=
  contains_divPos hS (le_max_left _ _) hJ (contains_clamp hS hx hx0) hy

private lemma realHorner_range (q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    realHorner q ((List.range n).map f) = ∑ j ∈ Finset.range n, q^j*f j := by
  induction n generalizing f with
  | zero => simp [realHorner]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,realHorner,ih,
      Finset.sum_range_succ',pow_zero,one_mul,Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [pow_succ',mul_assoc]

private def argumentRatio (S T : ℤ) : Interval :=
  divNN S (exactScaled T) (add (exactNat S 1) (exactScaled T))

private def oneMinusRatio (S T : ℤ) : Interval := subtract (exactNat S 1) (argumentRatio S T)

private def checkEnclosure (S T : ℤ) (m K J : ℕ) (base tail : List Interval)
    (last : Interval) : Interval :=
  let t := exactScaled T
  let p := add (exactNat S 1) t
  let q := argumentRatio S T
  let a := horner S q base
  let b := horner S q tail
  let tailError := divNN S (mulNN S (squarePower S q K) last) (oneMinusRatio S T)
  let tm := squarePower S t m
  let err := mulNN S p (mulNN S (squarePower S q J) (mulNN S (exactNat S m) tm))
  ⟨(subtract (subtract a (mulNN S tm (add b tailError))) err).lo,
    (add (subtract a (mulNN S tm b)) err).hi⟩

/-- The interval computed by `checkEnclosure` contains the scaled evaluation. -/
theorem checkEnclosure_sound {S T : ℤ} (hS : 0 < S) (ht : S ≤ T)
    {m K J : ℕ} (hm : Even m) (hK : K ≤ J) {base tail : List Interval} {last : Interval}
    (hbase : List.Forall₂ (Contains S) base ((List.range J).map (fun j => differences j normalizedQ 0)))
    (htail : List.Forall₂ (Contains S) tail ((List.range K).map (fun j => differences j normalizedQ m)))
    (hlast : Contains S last (differences K normalizedQ m))
    (hden : 0 < (oneMinusRatio S T).lo) :
    Contains S (checkEnclosure S T m K J base tail last)
      ((1+(T:ℝ)/(S:ℝ))*altSum ((T:ℝ)/(S:ℝ)) m normalizedQ) := by
  let t := (T:ℝ)/(S:ℝ)
  let q := t/(1+t)
  have hSr : (0:ℝ) < S := by exact_mod_cast hS
  have ht1 : 1 ≤ t := (le_div_iff₀ hSr).mpr (by simpa only [one_mul] using (show (S:ℝ) ≤ T by exact_mod_cast ht))
  have ht0 : 0 ≤ t := by linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hql : q < 1 := by
    dsimp [q]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have htI : Contains S (exactScaled T) t := contains_exactScaled hS T
  have hOne : Contains S (exactNat S 1) (1:ℝ) := by
    simpa only [Nat.cast_one] using contains_exactNat S 1
  have hpI : Contains S (add (exactNat S 1) (exactScaled T)) (1+t) :=
    contains_add hOne htI
  have hpLo : 0 < (add (exactNat S 1) (exactScaled T)).lo := by
    change 0 < S*1+T
    omega
  have hqI : Contains S (argumentRatio S T) q := contains_divNN hS hpLo htI ht0 hpI
  have hR : Contains S (oneMinusRatio S T) (1-q) :=
    contains_subtract hOne hqI
  have hA : Contains S (horner S (argumentRatio S T) base) (momentPrefix q 0 J) := by
    convert (contains_horner hS hqI hq hbase (fun y hy => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact normalizedQ_differences_nonnegative i 0)) using 1
    exact (realHorner_range q J _).symm
  have hB : Contains S (horner S (argumentRatio S T) tail) (momentPrefix q m K) := by
    convert (contains_horner hS hqI hq htail (fun y hy => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
      exact normalizedQ_differences_nonnegative i m)) using 1
    exact (realHorner_range q K _).symm
  have hB0 : 0 ≤ momentPrefix q m K := Finset.sum_nonneg fun i _ =>
    mul_nonneg (pow_nonneg hq _) (normalizedQ_differences_nonnegative i m)
  have hl0 := normalizedQ_differences_nonnegative K m
  have htailI := contains_divNN hS hden
    (contains_mulNN hS (contains_squarePower hS hqI hq K) hlast (pow_nonneg hq _) hl0)
    (mul_nonneg (pow_nonneg hq _) hl0) hR
  have htail0 : 0 ≤ q^K*differences K normalizedQ m/(1-q) :=
    div_nonneg (mul_nonneg (pow_nonneg hq _) hl0) (sub_nonneg.mpr hql.le)
  have hpw := contains_squarePower hS htI ht0 m
  have hpw0 := pow_nonneg ht0 m
  have hpqJ := contains_squarePower hS hqI hq J
  have hmpw := contains_mulNN hS (contains_exactNat S m) hpw (by positivity) hpw0
  have herr := contains_mulNN hS hpI
    (contains_mulNN hS hpqJ hmpw (pow_nonneg hq _) (by positivity))
    (by linarith : 0 ≤ 1+t) (by positivity)
  have hLow := contains_subtract
    (contains_subtract hA
      (contains_mulNN hS hpw (contains_add hB htailI) hpw0 (add_nonneg hB0 htail0))) herr
  have hHigh := contains_add (contains_subtract hA (contains_mulNN hS hpw hB hpw0 hB0)) herr
  have htheory := moment_sign_bounds ht1 hm hK
  refine ⟨hLow.1.trans (mul_le_mul_of_nonneg_left ?_ hSr.le),
    (mul_le_mul_of_nonneg_left ?_ hSr.le).trans hHigh.2⟩
  · simpa only [mul_assoc] using htheory.1
  · simpa only [mul_assoc] using htheory.2

private lemma differences_shift_by (f : ℕ → ℝ) (k j i : ℕ) :
    differences j (fun i => f (k+i)) i = differences j f (k+i) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih => simp only [differences,difference,ih,Nat.add_assoc]

private def momentRowFrom (m J : ℕ) (I : Interval) : List Interval :=
  differenceHeads J (coefficientRow J m I)

private def momentRow (S : ℤ) (m J : ℕ) : List Interval :=
  momentRowFrom m J (normalizedCoeffInterval S m)

lemma momentRowFrom_sound {S : ℤ} {m : ℕ} (J : ℕ) {I : Interval}
    (hI : Contains S I (normalizedQ m)) :
    List.Forall₂ (Contains S) (momentRowFrom m J I)
      ((List.range J).map (fun j => differences j normalizedQ m)) := by
  have h := differenceHeads_sound (coefficientRow_sound J hI)
    (by rw [length_coefficientRow])
  simpa only [momentRowFrom,differences_shift_by,Nat.add_zero] using h

lemma momentRow_sound (S : ℤ) (m J : ℕ) :
    List.Forall₂ (Contains S) (momentRow S m J)
      ((List.range J).map (fun j => differences j normalizedQ m)) :=
  momentRowFrom_sound J (normalizedCoeffInterval_sound S m)

private def momentAtFrom (m K : ℕ) (I : Interval) : Interval :=
  (momentRowFrom m (K+1) I)[K]?.getD ⟨0,0⟩

lemma momentAtFrom_sound {S : ℤ} {m : ℕ} (K : ℕ) {I : Interval}
    (hI : Contains S I (normalizedQ m)) :
    Contains S (momentAtFrom m K I) (differences K normalizedQ m) := by
  have h := momentRowFrom_sound (K+1) hI
  have hr : K < ((List.range (K+1)).map (fun j => differences j normalizedQ m)).length := by simp
  have hl : K < (momentRowFrom m (K+1) I).length := h.length_eq.symm ▸ hr
  have hh := h.get hl hr
  simpa [momentAtFrom,List.getElem?_eq_getElem hl] using hh

private def certifiedSignFrom (S T : ℤ) (m K J : ℕ) (base : List Interval) (start : Interval)
    (positive : Bool) : Bool :=
  let I := checkEnclosure S T m K J base (momentRowFrom m K start) (momentAtFrom m K start)
  decide (S ≤ T) && decide (0 < (oneMinusRatio S T).lo) &&
    (if positive then decide (0 < I.lo) else decide (I.hi < 0))

lemma certifiedSignFrom_pos {S T : ℤ} (hS : 0 < S) {m K J : ℕ} (hm : Even m) (hK : K ≤ J)
    {base : List Interval}
    (hbase : List.Forall₂ (Contains S) base ((List.range J).map (fun j => differences j normalizedQ 0)))
    {start : Interval} (hstart : Contains S start (normalizedQ m))
    (h : certifiedSignFrom S T m K J base start true = true) :
    0 < altSum ((T:ℝ)/(S:ℝ)) m normalizedQ := by
  simp only [certifiedSignFrom,if_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have hI := checkEnclosure_sound hS h.1.1 hm hK hbase (momentRowFrom_sound K hstart) (momentAtFrom_sound K hstart) h.1.2
  have hSr : (0:ℝ) < S := by exact_mod_cast hS
  have hTr : (0:ℝ) < T := by exact_mod_cast (hS.trans_le h.1.1)
  have hb : (0:ℝ) < (1+(T:ℝ)/(S:ℝ)) := by positivity
  apply (mul_pos_iff_of_pos_left hb).mp
  apply (mul_pos_iff_of_pos_left hSr).mp
  refine lt_of_lt_of_le ?_ hI.1
  exact_mod_cast h.2

lemma certifiedSignFrom_neg {S T : ℤ} (hS : 0 < S) {m K J : ℕ} (hm : Even m) (hK : K ≤ J)
    {base : List Interval}
    (hbase : List.Forall₂ (Contains S) base ((List.range J).map (fun j => differences j normalizedQ 0)))
    {start : Interval} (hstart : Contains S start (normalizedQ m))
    (h : certifiedSignFrom S T m K J base start false = true) :
    altSum ((T:ℝ)/(S:ℝ)) m normalizedQ < 0 := by
  simp only [certifiedSignFrom,Bool.false_eq_true,if_false,Bool.and_eq_true,decide_eq_true_eq] at h
  have hI := checkEnclosure_sound hS h.1.1 hm hK hbase (momentRowFrom_sound K hstart) (momentAtFrom_sound K hstart) h.1.2
  have hSr : (0:ℝ) < S := by exact_mod_cast hS
  have hTr : (0:ℝ) < T := by exact_mod_cast (hS.trans_le h.1.1)
  have hb : (0:ℝ) < (1+(T:ℝ)/(S:ℝ)) := by positivity
  by_contra! hnonneg
  have he : (0:ℝ) ≤ (S:ℝ)*((1+(T:ℝ)/(S:ℝ))*altSum ((T:ℝ)/(S:ℝ)) m normalizedQ) :=
    mul_nonneg hSr.le (mul_nonneg hb.le hnonneg)
  have hlt : (↑(checkEnclosure S T m K J base (momentRowFrom m K start) (momentAtFrom m K start)).hi:ℝ) < 0 := by
    exact_mod_cast h.2
  exact (not_lt_of_ge (he.trans hI.2)) hlt

end OMA.A115257Cubic.Dyadic

/- Replaying a rounded coefficient recurrence in bounded blocks. -/

namespace OMA.A115257Cubic.Dyadic

/-- Advance a rounded coefficient interval by a fixed number of steps. -/
private def advanceCoeff : ℕ → ℕ → Interval → Interval
  | 0, _, I => I
  | steps + 1, n, I => advanceCoeff steps (n+1) (normalizedRatioStep n I)

theorem advanceCoeff_sound {S : ℤ} (steps : ℕ) {n : ℕ} {I : Interval}
    (h : Contains S I (normalizedQ n)) :
    Contains S (advanceCoeff steps n I) (normalizedQ (n+steps)) := by
  induction steps generalizing n I with
  | zero => simpa [advanceCoeff] using h
  | succ steps ih =>
    have hn := coefficientRow_sound 2 h 1 (by simp [length_coefficientRow])
    have h' : Contains S (normalizedRatioStep n I) (normalizedQ (n+1)) := by
      simpa [coefficientRow] using hn
    simpa [advanceCoeff, Nat.add_assoc, Nat.add_comm 1 steps] using ih h'

theorem advanceCoeff_check {S : ℤ} {n steps : ℕ} {I J : Interval}
    (h : Contains S I (normalizedQ n)) (hcheck : advanceCoeff steps n I = J) :
    Contains S J (normalizedQ (n+steps)) :=
  hcheck ▸ advanceCoeff_sound steps h

lemma startCoeff_sound (S : ℤ) : Contains S (exactNat S 1) (normalizedQ 0) :=
  normalizedCoeffInterval_sound S 0

end OMA.A115257Cubic.Dyadic

/- Rational comparison sequences for the normalized A115257 coefficients. -/

namespace OMA.A115257Cubic.Dyadic


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def approxPoly {R : Type*} [Ring R] (x : R) : R :=
  (-42782455*x^1) +
      42672332*x^2 +
      (-42692992*x^3) +
      42768896*x^4 +
      (-42741760*x^5) +
      42647552*x^6 +
      (-42729472*x^7) +
      42991616*x^8 +
      (-41943040*x^9) +
      33554432*x^10

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def approxPlus {R : Type*} [Ring R] (x : R) : R := approxPoly x + 67108864
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def approxMinus {R : Type*} [Ring R] (x : R) : R := approxPoly x - 67108864

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma approxMinus_pos (x : ℝ) (hx : 128 ≤ x) : 0 < approxMinus x := by
  let z := x-128
  have hz : 0 ≤ z := sub_nonneg.mpr hx
  have he : approxMinus x =
      39230298998822691268616488064 +
      3067841577549624467151650057*z^1 +
      107958561353135749601485004*z^2 +
      2251322969201570711375488*z^3 +
      30809749614136460089856*z^4 +
      289122619566736003072*z^5 +
      1884142809603817472*z^6 +
      8419554270380032*z^7 +
      24690736234496*z^8 +
      42907729920*z^9 +
      33554432*z^10 := by
    dsimp [approxMinus,approxPoly,z]
    ring
  rw [he]
  positivity

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma approxPlus_pos (x : ℝ) (hx : 128 ≤ x) : 0 < approxPlus x := by
  have h := approxMinus_pos x hx
  unfold approxMinus at h
  unfold approxPlus
  linarith only [h]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma deltaPlus (x : ℝ) (hx : 128 ≤ x) :
    4*(x+1)*(x+2)*x^12*approxPlus (x+1) - (2*x+1)^2*(x+1)^12*approxPlus x ≤ 0 := by
  let z := x-128
  have hz : 0 ≤ z := sub_nonneg.mpr hx
  have he : 4*(x+1)*(x+2)*x^12*approxPlus (x+1) - (2*x+1)^2*(x+1)^12*approxPlus x =
      -(2591946554855549155013205077355627648 +
      261745685744329077609287711550672137*z^1 +
      12199456167723969062886296682777180*z^2 +
      347473055299188882284359248391526*z^3 +
      6747919741162244755904178515004*z^4 +
      94351912523232173236860854159*z^5 +
      977231050811550495472969848*z^6 +
      7591097731029914460571944*z^7 +
      44225492119490538935112*z^8 +
      190856296528220587671*z^9 +
      593024032613647852*z^10 +
      1256337005339646*z^11 +
      1626520947748*z^12 +
      971897645*z^13) := by
    dsimp [approxPlus,approxPoly,z]
    ring
  rw [he]
  exact neg_nonpos.mpr (by positivity)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma deltaMinus (x : ℝ) (hx : 128 ≤ x) :
    0 ≤ 4*(x+1)*(x+2)*x^12*approxMinus (x+1) - (2*x+1)^2*(x+1)^12*approxMinus x := by
  let z := x-128
  have hz : 0 ≤ z := sub_nonneg.mpr hx
  have he : 4*(x+1)*(x+2)*x^12*approxMinus (x+1) - (2*x+1)^2*(x+1)^12*approxMinus x =
      11516075499645109511487851268221729664 +
      1164536741103743417217020698634941175*z^1 +
      54351384004075060491783898666612132*z^2 +
      1550204601708653210883252481282714*z^3 +
      30146495652179962785589884523460*z^4 +
      422102539973504046630485254257*z^5 +
      4377903118614828272222115720*z^6 +
      34054649089552865233516248*z^7 +
      198677530652520872766648*z^8 +
      858594586453474998633*z^9 +
      2671534891028134420*z^10 +
      5667649028889602*z^11 +
      7347947434972*z^12 +
      4396811475*z^13 := by
    dsimp [approxMinus,approxPoly,z]
    ring
  rw [he]
  positivity

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def Bplus (x : ℝ) : ℝ := approxPlus x / x^12
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def Bminus (x : ℝ) : ℝ := approxMinus x / x^12
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def R (x : ℝ) : ℝ := (2*x+1)^2/(4*(x+1)*(x+2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma plus_step (x : ℝ) (hx : 128 ≤ x) : Bplus (x+1) ≤ R x * Bplus x := by
  have h0 : 0 < x := by linarith
  unfold Bplus R
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := deltaPlus x hx
  linarith only [h]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma minus_step (x : ℝ) (hx : 128 ≤ x) : R x * Bminus x ≤ Bminus (x+1) := by
  have h0 : 0 < x := by linarith
  unfold Bminus R
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have h := deltaMinus x hx
  linarith only [h]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma Bplus_pos (x : ℝ) (hx : 128 ≤ x) : 0 < Bplus x := by
  have h0 : 0 < x := by linarith
  exact div_pos (approxPlus_pos x hx) (by positivity)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma Bminus_pos (x : ℝ) (hx : 128 ≤ x) : 0 < Bminus x := by
  have h0 : 0 < x := by linarith
  exact div_pos (approxMinus_pos x hx) (by positivity)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma comparison (n : ℕ) (hn : 128 ≤ n) :
    normalizedQ 128 * Bplus n ≤ normalizedQ n * Bplus 128 ∧
      normalizedQ n * Bminus 128 ≤ normalizedQ 128 * Bminus n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ n hn ih =>
    have hnr : (128:ℝ) ≤ n := by exact_mod_cast hn
    have hR : 0 ≤ R n := by
      unfold R
      positivity
    push_cast
    rw [normalizedQ_succ n]
    change _ ≤ (R n * normalizedQ n) * Bplus 128 ∧
      (R n * normalizedQ n) * Bminus 128 ≤ _
    constructor
    · calc
        _ ≤ normalizedQ 128 * (R n * Bplus n) :=
          mul_le_mul_of_nonneg_left (plus_step n hnr) (normalizedQ_pos _).le
        _ = R n * (normalizedQ 128 * Bplus n) := by ring
        _ ≤ R n * (normalizedQ n * Bplus 128) := mul_le_mul_of_nonneg_left ih.1 hR
        _ = _ := by ring
    · calc
        _ = R n * (normalizedQ n * Bminus 128) := by ring
        _ ≤ R n * (normalizedQ 128 * Bminus n) := mul_le_mul_of_nonneg_left ih.2 hR
        _ = normalizedQ 128 * (R n * Bminus n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (minus_step n hnr) (normalizedQ_pos _).le

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def approxCoeff (n : ℕ) (A : Interval) : Interval :=
  let p := (128:ℤ)^12
  let q := (n:ℤ)^12
  ⟨(mulRatio A (approxPlus (n:ℤ)*p) (q*approxPlus (128:ℤ))).lo,
   (mulRatio A (approxMinus (n:ℤ)*p) (q*approxMinus (128:ℤ))).hi⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
lemma approxCoeff_sound {S : ℤ} (hS : 0 < S) {n : ℕ} (hn : 128 ≤ n)
    {A : Interval} (hA : Contains S A (normalizedQ 128)) :
    Contains S (approxCoeff n A) (normalizedQ n) := by
  have hnr : (128:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hS0 : (0:ℝ) ≤ S := by exact_mod_cast hS.le
  have hP := Bplus_pos 128 le_rfl
  have hM := Bminus_pos 128 le_rfl
  have hcmp := comparison n hn
  have hlo := (div_le_iff₀ hP).mpr hcmp.1
  have hhi := (le_div_iff₀ hM).mpr hcmp.2
  have hpn : (0:ℤ) ≤ approxPlus (n:ℤ) * (128:ℤ)^12 := by
    have h := (approxPlus_pos n hnr).le
    have hh : (0:ℤ) ≤ approxPlus (n:ℤ) := by
      unfold approxPlus approxPoly at *
      exact_mod_cast h
    positivity
  have hpd : (0:ℤ) < (n:ℤ)^12 * approxPlus (128:ℤ) := by
    have h : (0:ℤ) < approxPlus (128:ℤ) := by decide
    positivity
  have hmn : (0:ℤ) ≤ approxMinus (n:ℤ) * (128:ℤ)^12 := by
    have h := (approxMinus_pos n hnr).le
    have hh : (0:ℤ) ≤ approxMinus (n:ℤ) := by
      unfold approxMinus approxPoly at *
      exact_mod_cast h
    positivity
  have hmd : (0:ℤ) < (n:ℤ)^12 * approxMinus (128:ℤ) := by
    have h : (0:ℤ) < approxMinus (128:ℤ) := by decide
    positivity
  have hplus := contains_mulRatio hpn hpd hA
  have hminus := contains_mulRatio hmn hmd hA
  have ep : normalizedQ 128 * Bplus n / Bplus 128 =
      normalizedQ 128 * ((approxPlus (n:ℤ)*(128:ℤ)^12 : ℤ):ℝ) /
        (((n:ℤ)^12*approxPlus (128:ℤ) : ℤ):ℝ) := by
    unfold Bplus approxPlus approxPoly
    push_cast
    field_simp
    <;> ring
  have em : normalizedQ 128 * Bminus n / Bminus 128 =
      normalizedQ 128 * ((approxMinus (n:ℤ)*(128:ℤ)^12 : ℤ):ℝ) /
        (((n:ℤ)^12*approxMinus (128:ℤ) : ℤ):ℝ) := by
    unfold Bminus approxMinus approxPoly
    push_cast
    field_simp
    <;> ring
  rw [ep] at hlo
  rw [em] at hhi
  exact ⟨hplus.1.trans (mul_le_mul_of_nonneg_left hlo hS0),
    (mul_le_mul_of_nonneg_left hhi hS0).trans hminus.2⟩

end OMA.A115257Cubic.Dyadic

/- Kernel-checked rounded differences of the initial coefficient. -/

namespace OMA.A115257Cubic.Dyadic

private def advanceDifference : ℕ → List Interval → List Interval
  | 0, xs => xs
  | len+1, xs => advanceDifference len (differenceRow xs)

private lemma differenceHeads_split (a b : ℕ) (xs : List Interval) :
    differenceHeads (a+b) xs = differenceHeads a xs ++ differenceHeads b (advanceDifference a xs) := by
  induction a generalizing xs with
  | zero => simp [differenceHeads,advanceDifference]
  | succ a ih =>
    simpa only [Nat.succ_add,differenceHeads,advanceDifference,List.cons_append] using
      congrArg (List.cons (xs.headD ⟨0,0⟩)) (ih (differenceRow xs))

private def base100 : List Interval := [
  ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
  ⟨1278813932664540053428224228626747642198940975104, 1278813932664540053428224228626747642198940975104⟩,
  ⟨1164634117248063262943561351070788031288321245184, 1164634117248063262943561351070788031288321245184⟩,
  ⟨1083280998763823549723239050812166808514504687616, 1083280998763823549723239050812166808514504687616⟩,
  ⟨1020928115188731927419505182521841989743783444480, 1020928115188731927419505182521841989743783444480⟩,
  ⟨970851791845431413155186727140610093982104420352, 970851791845431413155186727140610093982104420352⟩,
  ⟨929304109743993954078559338016274155973868781568, 929304109743993954078559338016274155973868781568⟩,
  ⟨893994669106558743904666656271163835699951566848, 893994669106558743904666656271163835699951566848⟩,
  ⟨863427622676378029241970033468469823279613345792, 863427622676378029241970033468469823279613345792⟩,
  ⟨836575575469243518541696151800013308278677176320, 836575575469243518541696151800013308278677176320⟩,
  ⟨812704410537339729062968211908094311213641498624, 812704410537339729062968211908094311213641498624⟩,
  ⟨791272560195341609555954458566517695645782900736, 791272560195341609555954458566517695645782900736⟩,
  ⟨771869852597953230214192894106711652832521486336, 771869852597953230214192894106711652832521486336⟩,
  ⟨754178699585084683594037112352555495733197799424, 754178699585084683594037112352555495733197799424⟩,
  ⟨737948535188711604280861581127105212561720606720, 737948535188711604280861581127105212561720606720⟩,
  ⟨722978444951063585294040427157828813523592937472, 722978444951063585294040427157828813523592937472⟩,
  ⟨709105039553000017451538268851153104065756397568, 709105039553000017451538268851153104065756397568⟩,
  ⟨696193789460968839485775289679164276456122482688, 696193789460968839485775289679164276456122482688⟩,
  ⟨684132704737206317066491911173174883714420703232, 684132704737206317066491911173174883714420703232⟩,
  ⟨672827641180071884838435231102538920454971719680, 672827641180071884838435231102538920454971719680⟩,
  ⟨662198757699104974795884880543926299577104203776, 662198757699104974795884880543926299577104203776⟩,
  ⟨652177803691678830939672502936235212253297639424, 652177803691678830939672502936235212253297639424⟩,
  ⟨642706014754220731790848319970845209987167289344, 642706014754220731790848319970845209987167289344⟩,
  ⟨633732460938926613399086094136642216419850715136, 633732460938926613399086094136642216419850715136⟩,
  ⟨625212736236798138389748560496618528081077862400, 625212736236798138389748560496618528081077862400⟩,
  ⟨617107908536280777558671703074867193257564045312, 617107908536280777558671703074867193257564045312⟩,
  ⟨609383670669513890472361695596367072981782888448, 609383670669513890472361695596367072981782888448⟩,
  ⟨602009648314834349192986410313554670598391595008, 602009648314834349192986410313554670598391595008⟩,
  ⟨594958831427868287869703205539682053764040097792, 594958831427868287869703205539682053764040097792⟩,
  ⟨588207103818588507563411954875579197002046504960, 588207103818588507563411954875579197002046504960⟩,
  ⟨581732851349741135527536426847097067773890658304, 581732851349741135527536426847097067773890658304⟩,
  ⟨575516633598868664481925413567661428208237019136, 575516633598868664481925413567661428208237019136⟩,
  ⟨569540907114716004971161581629600756043293392896, 569540907114716004971161581629600756043293392896⟩,
  ⟨563789790898990615091830568330135987776634486784, 563789790898990615091830568330135987776634486784⟩,
  ⟨558248866662210249462937833402335984421898813440, 558248866662210249462937833402335984421898813440⟩,
  ⟨552905007885675179890915540527389486018532999168, 552905007885675179890915540527389486018532999168⟩,
  ⟨547746232877863163032266277834022792805510807552, 547746232877863163032266277834022792805510807552⟩,
  ⟨542761577921515316484272761136282436434282545152, 542761577921515316484272761136282436434282545152⟩,
  ⟨537940987325627697674826099417451794283772755968, 537940987325627697674826099417451794283772755968⟩,
  ⟨533275217767975865623532087114784246453242979840, 533275217767975865623532087114784246453242979840⟩,
  ⟨528755754771403394912297610155064691162243125264, 528755754771403394912297610155064691162243125264⟩,
  ⟨524374739525717156343684011655367341075117502566, 524374739525717156343684011655367341075117502566⟩,
  ⟨520124904565610217194050269894906278680156759674, 520124904565610217194050269894906278680156759675⟩,
  ⟨515999517058160674562688192629120652224041991750, 515999517058160674562688192629120652224041991795⟩,
  ⟨511992328652423768084315605641734952517968682284, 511992328652423768084315605641734952517968683321⟩,
  ⟨508097531007243970611272706542008324906299761821, 508097531007243970611272706542008324906299778130⟩,
  ⟨504309716248560348149731717035500637007418410611, 504309716248560348149731717035500637007418607450⟩,
  ⟨500623841719599296798273803807518147469902602300, 500623841719599296798273803807518147469904546179⟩,
  ⟨497035198480753194896450410655613225729459441107, 497035198480753194896450410655613225729475796086⟩,
  ⟨493539383094064941846730927677676785223298933231, 493539383094064941846730927677676785223419469130⟩,
  ⟨490132272292825829608584097862828276032202753306, 490132272292825829608584097862828276032996825980⟩,
  ⟨486810000192059259976353116696791546955441117612, 486810000192059259976353116696791546960189720345⟩,
  ⟨483568937742392729686196857505389658919589899407, 483568937742392729686196857505389658945680297764⟩,
  ⟨480405674169465910796576941521504281217035650264, 480405674169465910796576941521504281350028848506⟩,
  ⟨477317000174765937012135411628824036190549051470, 477317000174765937012135411628824036824539637106⟩,
  ⟨474299892702589763757575548760587822967935834806, 474299892702589763757575548760587825813318081452⟩,
  ⟨471351501102502589238470357181215111111672826279, 471351501102502589238470357181215123202609494677⟩,
  ⟨468469134537846241170626016857363613728921964216, 468469134537846241170626016857363662610814664670⟩,
  ⟨465650250509094532148829977811522706635786749434, 465650250509094532148829977811522895448363242779⟩,
  ⟨462892444376604243474925104051827459726140251376, 462892444376604243474925104051828159093972613615⟩,
  ⟨460193439780945835560583031815396682666404076117, 460193439780945835560583031815399174850700414915⟩,
  ⟨457551079870830814559688761550114003238445381161, 457551079870830814559688761550122571735500484720⟩,
  ⟨454963319258945838336180811643888933382710261334, 454963319258945838336180811643917430210608850919⟩,
  ⟨452428216634978215918371759675456948535080006144, 452428216634978215918371759675548836842211205124⟩,
  ⟨449943927972959899057173276387734984610130858817, 449943927972959899057173276388022859418127216976⟩,
  ⟨447508700276925064997184935176337719507450327633, 447508700276925064997184935177215631902425677267⟩,
  ⟨445120865814903656271811963662704011548309490431, 445120865814903656271811963665314698745659059795⟩,
  ⟨442778836796573455372411780819911080122553953596, 442778836796573455372411780827493423197328570665⟩,
  ⟨440481100454563323517869935977947430692527420969, 440481100454563323517869935999486662213674960283⟩,
  ⟨438226214493522913685077015989841570876649303309, 438226214493522913685077016049768133744054179500⟩,
  ⟨436012802874720386477670361470516670515619490327, 436012802874720386477670361634014362495582796031⟩,
  ⟨433839551907160284694135445391868915924461988845, 433839551907160284694135445829803158474082248725⟩,
  ⟨431705206619081131271646094930134837233055567354, 431705206619081131271646096082999781495099841106⟩,
  ⟨429608567386241664283230333989182294800414773356, 429608567386241664283230336974951742165567445822⟩,
  ⟨427548486795674932555754161732631199932287228391, 427548486795674932555754169347288444755782021742⟩,
  ⟨425523866725614532587222282011505025128323552611, 425523866725614532587222301151561566476338287952⟩,
  ⟨423533655624106384355202704160466627841555480764, 423533655624106384355202751616809728861669794871⟩,
  ⟨421576845970438100963616375036029629827665336035, 421576845970438100963616491192104631536776657293⟩,
  ⟨419652471904968396391219637668830903103113963238, 419652471904968396391219918538868091872856124911⟩,
  ⟨417759607014240459417452672180830551427196271783, 417759607014240459417453343588594301924604152936⟩,
  ⟨415897362259432724573461420913177137149103457651, 415897362259432724573463008619820995053817571665⟩,
  ⟨414064884037252811901041856001920189000829373650, 414064884037252811901045572447117709495495200176⟩,
  ⟨412261352363328584282294344012651247279481287753, 412261352363328584282302960209692642271212163635⟩,
  ⟨410485979169005703427548453644047098571879720559, 410485979169005703427568249669555087338757164263⟩,
  ⟨408738006703233801922618982421732092678460028183, 408738006703233801922664079358791873159157005723⟩,
  ⟨407016706031922285479965880668964248589166885100, 407016706031922285480067796993656556585783507291⟩,
  ⟨405321375627779654396374582935729566502019039096, 405321375627779654396603184200345808647229515722⟩,
  ⟨403651340044223997306297646481744116308422822429, 403651340044223997306806804069944202514141899438⟩,
  ⟨402005948667473082254931446331536840386004166756, 402005948667473082256058009637011801073437107074⟩,
  ⟨400384574541395674644961483350289602362379359746, 400384574541395674647438738610430407646831920208⟩,
  ⟨398786613260136165013562475656550119273730777149, 398786613260136165018978379335993059095467374782⟩,
  ⟨397211481923916573764513192737083993270718203801, 397211481923916573776289818687333172739165334426⟩,
  ⟨395658618153777326790159528152395244653439857556, 395658618153777326815638220010775477674386618718⟩,
  ⟨394127479161344263244708687328680196298049168547, 394127479161344263299572772923620958484488863597⟩,
  ⟨392617540870007177272426635461370332281859244734, 392617540870007177390050258970041172724132483671⟩,
  ⟨391128297084167519393401006402125351971978909790, 391128297084167519644548748709048052027115589357⟩,
  ⟨389659258703462115350396059909859696515653834388, 389659258703462115884613084144098643125900155569⟩,
  ⟨388209952979098072692258834526369088845196027734, 388209952979098073824601718687296540344758700884⟩,
  ⟨386779922809643386307137448896442713163463872218, 386779922809643388699466369780583709475885558762⟩,
  ⟨385368726073809872653547023454820190576847665075, 385368726073809877692618433531768488947438647268⟩
]

private def baseRow0 : List Interval := [
  ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
  ⟨182687704666362864775460604089535377456991567872, 182687704666362864775460604089535377456991567872⟩,
  ⟨68507889249886074290797726533575766546371837952, 68507889249886074290797726533575766546371837952⟩,
  ⟨35681192317648997026457149236237378409568665600, 35681192317648997026457149236237378409568665600⟩,
  ⟨21854730294560010678705003907195394275860807680, 21854730294560010678705003907195394275860807680⟩,
  ⟨14751942948828007208125877637356891136206045184, 14751942948828007208125877637356891136206045184⟩,
  ⟨10624911290524933762995423774524903735005544448, 10624911290524933762995423774524903735005544448⟩,
  ⟨8016116107583543776545654544172806835785433088, 8016116107583543776545654544172806835785433088⟩,
  ⟨6262590709049643575426292612635005340457369600, 6262590709049643575426292612635005340457369600⟩,
  ⟨5027468652542630536939440458476434842756055040, 5027468652542630536939440458476434842756055040⟩,
  ⟨4124809508108840054170768194340893132352126976, 4124809508108840054170768194340893132352126976⟩,
  ⟨3445153395977269817972175707773359604862287872, 3445153395977269817972175707773359604862287872⟩,
  ⟨2920650875756371368120642547134787229122035712, 2920650875756371368120642547134787229122035712⟩,
  ⟨2507426919433697946532145043900057717309440000, 2507426919433697946532145043900057717309440000⟩,
  ⟨2176088362222816432168968734527550090379264000, 2176088362222816432168968734527550090379264000⟩,
  ⟨1906344075655613145264690318476739193759334400, 1906344075655613145264690318476739193759334400⟩,
  ⟨1683820456530371537315595033139840409193676800, 1683820456530371537315595033139840409193676800⟩,
  ⟨1498104965001286441288139698602358011120844800, 1498104965001286441288139698602358011120844800⟩,
  ⟨1341504811496035007732435037125649534812160000, 1341504811496035007732435037125649534812160000⟩,
  ⟨1208236899301363108937962872253298824445952000, 1208236899301363108937962872253298824445952000⟩,
  ⟨1093885907046055528984905671843611614275174400, 1093885907046055528984905671843611614275174400⟩,
  ⟨995033663281612199255209109507094763850956800, 995033663281612199255209109507094763850956800⟩,
  ⟨909000614331868061473755752706827182984396800, 909000614331868061473755752706827182984396800⟩,
  ⟨833662248198384431378784148202592864829440000, 833662248198384431378784148202592864829440000⟩,
  ⟨767316627612596337048222576408136516003430400, 767316627612596337048222576408136516003430400⟩,
  ⟨708587393422247617404916309983052221124706304, 708587393422247617404916309983052221124706304⟩,
  ⟨656351784291761414839810299952250294567436288, 656351784291761414839810299952250294567436288⟩,
  ⟨609686561532922557633937543837920329841246208, 609686561532922557633937543837920329841246208⟩,
  ⟨567826923841468822919538506807176415569510400, 567826923841468822919538506807176415569510400⟩,
  ⟨530134964241647185536086381786355222467051520, 530134964241647185536086381786355222467051520⟩,
  ⟨496075217883111250766429219085565196077367296, 496075217883111250766429219085565196077367296⟩,
  ⟨465195535721536533291805222837043370615898112, 465195535721536533291805222837043370615898112⟩,
  ⟨437111998408801728370069822310659360315932672, 437111998408801728370069822310659360315932672⟩,
  ⟨411496923635736921203998440120885872846438400, 411496923635736921203998440120885872846438400⟩,
  ⟨388069262647231730942174159181230395631861760, 388069262647231730942174159181230395631861760⟩,
  ⟨366586857036402831550732375369412284445097984, 366586857036402831550732375369412284445097984⟩,
  ⟨346840155090185186532890747792268642246197248, 346840155090185186532890747792268642246197248⟩,
  ⟨328647081521265444351666926562055404432785408, 328647081521265444351666926562055404432785408⟩,
  ⟨311848824824075257165675853898711479408640000, 311848824824075257165675853898711479408640000⟩,
  ⟨296306359356080480726809637462413519457344000, 296306359356080480726809637462413519457344000⟩,
  ⟨281897559259344250032929717591908959593488400, 281897559259344250032929717591908959593488400⟩,
  ⟨268514791855481652797045859047693769438571050, 268514791855481652797045859047693769438571050⟩,
  ⟨256062901590865601622210537511013618170309518, 256062901590865601622210537511013618170309519⟩,
  ⟨244457513741279594571943860137034010475751356, 244457513741279594571943860137034010475751358⟩,
  ⟨233623601200472885267050893608233639556939648, 233623601200472885267050893608233639556939651⟩,
  ⟨223494268732964459444481899549615780064072337, 223494268732964459444481899549615780064072341⟩,
  ⟨214009717781877739206724631148284953134896279, 214009717781877739206724631148284953134896284⟩,
  ⟨205116361823521782623998374867189335069117676, 205116361823521782623998374867189335069117682⟩,
  ⟨196766067756939210053314767557013578762626171, 196766067756939210053314767557013578762626178⟩,
  ⟨188915503216840921162412106933055179854852004, 188915503216840921162412106933055179854852012⟩,
  ⟨181525573238064496893411868632438609584059263, 181525573238064496893411868632438609584059272⟩,
  ⟨174560932560472844344805285814433093548924259, 174560932560472844344805285814433093548924268⟩,
  ⟨167989562185600181935235783491048683731906518, 167989562185600181935235783491048683731906528⟩,
  ⟨161782400689748602885742008472118425763825066, 161782400689748602885742008472118425763825077⟩,
  ⟨155913022348226578656469718434114802741585284, 155913022348226578656469718434114802741585296⟩,
  ⟨150357355399292206251421812071081004169868081, 150357355399292206251421812071081004169868093⟩,
  ⟨145093434827277512000608407466148891946815838, 145093434827277512000608407466148891946815851⟩,
  ⟨140101184914511989620067207723476648613800017, 140101184914511989620067207723476648613800031⟩,
  ⟨135362227534659633454514086947909020888187114, 135362227534659633454514086947909020888187129⟩,
  ⟨130859712762849980392573681937141708117118178, 130859712762849980392573681937141708117118193⟩,
  ⟨126578168882152907946669119529498888568750718, 126578168882152907946669119529498888568750733⟩,
  ⟨122503369288974135724959186874100557081906349, 122503369288974135724959186874100557081906365⟩,
  ⟨118622214155970922899571655031891150031500329, 118622214155970922899571655031891150031500346⟩,
  ⟨114922625011597573803683476554644048812139920, 114922625011597573803683476554644048812139938⟩,
  ⟨111393450649763056963918917869582563899699805, 111393450649763056963918917869582563899699824⟩,
  ⟨108024382998992251220080111437513021320215877, 108024382998992251220080111437513021320215896⟩,
  ⟨104805881764230326955438421097872057828823194, 104805881764230326955438421097872057828823213⟩,
  ⟨101729106811208859389527558757696380099542003, 101729106811208859389527558757696380099542023⟩,
  ⟨98785857397393513553609322163204205419552056, 98785857397393513553609322163204205419552077⟩,
  ⟨95968517468513398337872327519729799768093816, 95968517468513398337872327519729799768093838⟩,
  ⟨93270006338488298253824509054763554392320956, 93270006338488298253824509054763554392320979⟩,
  ⟨90683734155686906180765114657558403016125436, 90683734155686906180765114657558403016125459⟩,
  ⟨88203561631927394619980300115696907499845369, 88203561631927394619980300115696907499845392⟩,
  ⟨85823763574198142904715189278624929664209963, 85823763574198142904715189278624929664209986⟩,
  ⟨83538995814182327478738311942423698428554643, 83538995814182327478738311942423698428554667⟩,
  ⟨81344265178537800541906546641831075825102703, 81344265178537800541906546641831075825102727⟩,
  ⟨79234902184545471213090019223359123371845810, 79234902184545471213090019223359123371845834⟩,
  ⟨77206536182068970014453224275708196762052054, 77206536182068970014453224275708196762052079⟩,
  ⟨75255072694506937869086283399216546056811935, 75255072694506937869086283399216546056811961⟩,
  ⟨73376672739197053462622935107092114072561605, 73376672739197053462622935107092114072561631⟩,
  ⟨71567733932084903880731883581882551538133870, 71567733932084903880731883581882551538133897⟩,
  ⟨69824873202859560128442154257978681813458598, 69824873202859560128442154257978681813458625⟩,
  ⟨68144910965573598775072715121959873534446866, 68144910965573598775072715121959873534446893⟩,
  ⟨66524856606344708356689424454796240568535424, 66524856606344708356689424454796240568535452⟩,
  ⟨64961895164367912162454879503494830294673824, 64961895164367912162454879503494830294673853⟩,
  ⟨63453375095400545118737134524600405199937725, 63453375095400545118737134524600405199937754⟩,
  ⟨61996797018330905500434126925749814503186949, 61996797018330905500434126925749814503186978⟩,
  ⟨60589803355591224879914217109481654854554669, 60589803355591224879914217109481654854554698⟩,
  ⟨59230168787186582671966703874421465778879492, 59230168787186582671966703874421465778879521⟩,
  ⟨57915791446122610753122498928893573701202110, 57915791446122610753122498928893573701202139⟩,
  ⟨56644684790146964931037789627004853326013944, 56644684790146964931037789627004853326013973⟩,
  ⟨55414970091077541749454402352194995216601254, 55414970091077541749454402352194995216601284⟩,
  ⟨54224869488665725679274149145998661606146546, 54224869488665725679274149145998661606146576⟩,
  ⟨53072699561015341494313593986553540193044084, 53072699561015341494313593986553540193044114⟩,
  ⟨51956865368117174600074246027877680487417653, 51956865368117174600074246027877680487417683⟩,
  ⟨50875854929125920885122043376146343878592269, 50875854929125920885122043376146343878592299⟩,
  ⟨49828234097654712194215454907785512538523533, 49828234097654712194215454907785512538523563⟩,
  ⟨48812641802638869517208381018832909650417186, 48812641802638869517208381018832909650417216⟩,
  ⟨47827785625266517558025373331300798532702368, 47827785625266517558025373331300798532702398⟩,
  ⟨46872437685125461613873906909455876016556722, 46872437685125461613873906909455876016556752⟩
]

private def baseRow4 : List Interval := [
  ⟨1020928115188731927419505182521841989743783444480, 1020928115188731927419505182521841989743783444480⟩,
  ⟨50076323343300514264318455381231895761679024128, 50076323343300514264318455381231895761679024128⟩,
  ⟨8528641241863055187691066256895957753443385344, 8528641241863055187691066256895957753443385344⟩,
  ⟨2290399777860806284956358877670340019124961280, 2290399777860806284956358877670340019124961280⟩,
  ⟨794552521113052893417710440861030138385530880, 794552521113052893417710440861030138385530880⟩,
  ⟨326100248573591050652379812230530691823042560, 326100248573591050652379812230530691823042560⟩,
  ⟨150926012426938015783567634078862195935936512, 150926012426938015783567634078862195935936512⟩,
  ⟨76480550182662297766229774901181605946064896, 76480550182662297766229774901181605946064896⟩,
  ⟨41610439379453848925079660815973573218795520, 41610439379453848925079660815973573218795520⟩,
  ⟨23974412379101702138996783113928743342571520, 23974412379101702138996783113928743342571520⟩,
  ⟨14481863226013637046309204983497308776693760, 14481863226013637046309204983497308776693760⟩,
  ⟨9102036318319441271291163001095824473063424, 9102036318319441271291163001095824473063424⟩,
  ⟨5917525266397131262708537932740536316198912, 5917525266397131262708537932740536316198912⟩,
  ⟨3961063355911381470171582693288892694528000, 3961063355911381470171582693288892694528000⟩,
  ⟨2719750273482317583653902175853260832768000, 2719750273482317583653902175853260832768000⟩,
  ⟨1909692859068721739371101282226308907008000, 1909692859068721739371101282226308907008000⟩,
  ⟨1367775342038911790700644314721890074624000, 1367775342038911790700644314721890074624000⟩,
  ⟨997149922715147301763205752201125298176000, 997149922715147301763205752201125298176000⟩,
  ⟨738617772335010342936893852572050259968000, 738617772335010342936893852572050259968000⟩,
  ⟨555041677726374013355979296705083342848000, 555041677726374013355979296705083342848000⟩,
  ⟨422574729873712339689733653960713463398400, 422574729873712339689733653960713463398400⟩,
  ⟨325578116308810844916992245849378000994304, 325578116308810844916992245849378000994304⟩,
  ⟨253597816679303468099678365316229755830272, 253597816679303468099678365316229755830272⟩,
  ⟨199522647361685890088046497279279135457280, 199522647361685890088046497279279135457280⟩,
  ⟨158437383952948851207467644924495113748480, 158437383952948851207467644924495113748480⟩,
  ⟨126894328509197707232727759222582091448320, 126894328509197707232727759222582091448320⟩,
  ⟨102442125406630443374857383771774828675072, 102442125406630443374857383771774828675072⟩,
  ⟨83315806021909398390153822128588671942656, 83315806021909398390153822128588671942656⟩,
  ⟨68229696203180576617225137632580017848320, 68229696203180576617225137632580017848320⟩,
  ⟨56237038951389944919993344603093435678720, 56237038951389944919993344603093435678720⟩,
  ⟨46633554059533945807660299034779755479040, 46633554059533945807660299034779755479040⟩,
  ⟨38890348227054817552312964211868348448768, 38890348227054817552312964211868348448768⟩,
  ⟨32606693818289537082263229117747187154944, 32606693818289537082263229117747187154944⟩,
  ⟨27476425751684959799991005418832437575680, 27476425751684959799991005418832437575680⟩,
  ⟨23263781745003695597292107682973006151680, 23263781745003695597292107682973006151680⟩,
  ⟨19785863034203593277165440237743879805440, 19785863034203593277165440237743879805440⟩,
  ⟨16899784597279245969332678570782731008016, 16899784597279245969332678570782731008016⟩,
  ⟨14493179551952715148324421748534606906858, 14493179551952715148324421748534606906858⟩,
  ⟨12477124757824890042710920749699556219718, 12477124757824890042710920749699556219719⟩,
  ⟨10780829410585460467631473919835509329980, 10780829410585460467631473919835509329986⟩,
  ⟨9347617965755557284959527313188514995524, 9347617965755557284959527313188514995541⟩,
  ⟨8131870769732116145194942524581448154843, 8131870769732116145194942524581448154875⟩,
  ⟨7096678604436365537491562101246487548889, 7096678604436365537491562101246487548937⟩,
  ⟨6212033185635967731533275843655161959314, 6212033185635967731533275843655161959378⟩,
  ⟨5453422733562286792350387736476596183401, 5453422733562286792350387736476596183481⟩,
  ⟨4800735668279310726660864612842743540549, 4800735668279310726660864612842743540645⟩,
  ⟨4237400126681274383177921826975598833792, 4237400126681274383177921826975598833904⟩,
  ⟨3749705025326156369757522144754360412159, 3749705025326156369757522144754360412286⟩,
  ⟨3326261671311320152191852740826383783147, 3326261671311320152191852740826383783286⟩,
  ⟨2957574767874802395221797822993648359424, 2957574767874802395221797822993648359573⟩,
  ⟨2635699006378239107110866639437466086275, 2635699006378239107110866639437466086436⟩,
  ⟨2353962949625543857141017570706407775440, 2353962949625543857141017570706407775615⟩,
  ⟨2106746073929326007219389088672393461380, 2106746073929326007219389088672393461567⟩,
  ⟨1889297997467386027585021026320643228981, 1889297997467386027585021026320643229178⟩,
  ⟨1697591334500628678171000686564175994930, 1697591334500628678171000686564175995139⟩,
  ⟨1528201465542543908762692850952629774441, 1528201465542543908762692850952629774664⟩,
  ⟨1378207940340623798490040628478921016344, 1378207940340623798490040628478921016578⟩,
  ⟨1245113335842095735660310795816570663986, 1245113335842095735660310795816570664226⟩,
  ⟨1126776251539563968983911824441536093519, 1126776251539563968983911824441536093765⟩,
  ⟨1021355797045161049181490828945019691876, 1021355797045161049181490828945019692133⟩,
  ⟨927265454664193447313875449929081267285, 927265454664193447313875449929081267557⟩,
  ⟨843134615910313177866033583015550161066, 843134615910313177866033583015550161353⟩,
  ⟨767776420291543469231378630310729099017, 767776420291543469231378630310729099315⟩,
  ⟨700160786404836262348067600069918885037, 700160786404836262348067600069918885341⟩,
  ⟨639391734089811728085839181510613159349, 639391734089811728085839181510613159659⟩,
  ⟨584688263443858926818459116048692060551, 584688263443858926818459116048692060872⟩,
  ⟨535368190675621319318022156125267913042, 535368190675621319318022156125267913378⟩,
  ⟨490834448908367791313661762542476738111, 490834448908367791313661762542476738462⟩,
  ⟨450563449479621986907898329628136445973, 450563449479621986907898329628136446335⟩,
  ⟨414095170206831958968061863299960390911, 414095170206831958968061863299960391278⟩,
  ⟨381024694797110523405946635367098606033, 381024694797110523405946635367098606402⟩,
  ⟨350994974675756088348738656633112887681, 350994974675756088348738656633112888054⟩,
  ⟨323690623056919013247311774199485768185, 323690623056919013247311774199485768564⟩,
  ⟨298832582721403294368742188294175276231, 298832582721403294368742188294175276615⟩,
  ⟨276173535010400925627011637894367822214, 276173535010400925627011637894367822604⟩,
  ⟨255493939037762543616912869692755345452, 255493939037762543616912869692755345852⟩,
  ⟨236598607908400034965669339707912396450, 236598607908400034965669339707912396861⟩,
  ⟨219313743483919360321251843172631096850, 219313743483919360321251843172631097270⟩,
  ⟨203484363505564289942552188545275980997, 203484363505564289942552188545275981424⟩,
  ⟨188972065111966746890294390745231525457, 188972065111966746890294390745231525889⟩,
  ⟨175653077334753096738966036933511512582, 175653077334753096738966036933511513020⟩,
  ⟨163416562311637205457009537715108125883, 163416562311637205457009537715108126331⟩,
  ⟨152163130963348529883151092086731783935, 152163130963348529883151092086731784393⟩,
  ⟨141803543933297470422994901747431273119, 141803543933297470422994901747431273582⟩,
  ⟨132257572847842420938396086942874705202, 132257572847842420938396086942874705666⟩,
  ⟨123453000552461741612909698786900201853, 123453000552461741612909698786900202317⟩,
  ⟨115324742023931125275645782548279450497, 115324742023931125275645782548279450961⟩,
  ⟨107814070240736085639029332815858794607, 107814070240736085639029332815858795072⟩,
  ⟨100867933487927159985658094971669896010, 100867933487927159985658094971669896479⟩,
  ⟨94438352440302914751936603025465211522, 94438352440302914751936603025465211997⟩,
  ⟨88481886960631684945175880361811729281, 88481886960631684945175880361811729760⟩,
  ⟨82959163910483064428952157211879200991, 82959163910483064428952157211879201471⟩,
  ⟨77834458435956192530770250720782630345, 77834458435956192530770250720782630825⟩,
  ⟨73075322189145095431519611741011249900, 73075322189145095431519611741011250380⟩,
  ⟨68652252803714070651225974540135223159, 68652252803714070651225974540135223639⟩,
  ⟨64538399680593282923442254433512748263, 64538399680593282923442254433512748743⟩
]

private def baseRow8 : List Interval := [
  ⟨863427622676378029241970033468469823279613345792, 863427622676378029241970033468469823279613345792⟩,
  ⟨26852047207134510700273881668456515000936169472, 26852047207134510700273881668456515000936169472⟩,
  ⟨2980882275230721221545941776537517935900491776, 2980882275230721221545941776537517935900491776⟩,
  ⟨541567685325051249831755226195136438723411968, 541567685325051249831755226195136438723411968⟩,
  ⟨131395840029121443369757557623327696143515648, 131395840029121443369757557623327696143515648⟩,
  ⟨38812154823099080554166065172205994223075328, 38812154823099080554166065172205994223075328⟩,
  ⟨13250661682618746759448571897759546870857728, 13250661682618746759448571897759546870857728⟩,
  ⟨5059850353722007985946173387966362492600320, 5059850353722007985946173387966362492600320⟩,
  ⟨2113349212248228824491644189599690932617216, 2113349212248228824491644189599690932617216⟩,
  ⟨950139675286658000844372148841202503909376, 950139675286658000844372148841202503909376⟩,
  ⟨454366400955451240363351978254918836289536, 454366400955451240363351978254918836289536⟩,
  ⟨229007153338656446242000008680300951371776, 229007153338656446242000008680300951371776⟩,
  ⟨120777389409535717161859400521184981286912, 120777389409535717161859400521184981286912⟩,
  ⟨66267970953941710743210176547267805184000, 66267970953941710743210176547267805184000⟩,
  ⟨37648970915322506257433779046914719744000, 37648970915322506257433779046914719744000⟩,
  ⟨22061615590291028756162422962382700544000, 22061615590291028756162422962382700544000⟩,
  ⟨13290304156600927535000888490070533734400, 13290304156600927535000888490070533734400⟩,
  ⟨8208096547311496309563752149948462792704, 8208096547311496309563752149948462792704⟩,
  ⟨5184792115848416083087971434715420819456, 5184792115848416083087971434715420819456⟩,
  ⟨3342836728861741788331191972857607356416, 3342836728861741788331191972857607356416⟩,
  ⟨2195959220495059475116518267958566322176, 2195959220495059475116518267958566322176⟩,
  ⟨1467526459114615449414947784735426871296, 1467526459114615449414947784735426871296⟩,
  ⟨996342320092629436244592627530359373824, 996342320092629436244592627530359373824⟩,
  ⟨686387000464353545266759958280586395648, 686387000464353545266759958280586395648⟩,
  ⟨479294471483665582310759783041050083328, 479294471483665582310759783041050083328⟩,
  ⟨338917152799962525313950979788172689408, 338917152799962525313950979788172689408⟩,
  ⟨242476792050475645279841675306260758528, 242476792050475645279841675306260758528⟩,
  ⟨175386906445795762885107289578541154304, 175386906445795762885107289578541154304⟩,
  ⟨128165664894738656224925699158601367552, 128165664894738656224925699158601367552⟩,
  ⟨94562554109878474168022683028193411072, 94562554109878474168022683028193411072⟩,
  ⟨70402799315754489315902901432740462592, 70402799315754489315902901432740462592⟩,
  ⟨52863518195238911203089759726080481792, 52863518195238911203089759726080481792⟩,
  ⟨40013742036744326722771160062685548560, 40013742036744326722771160062685548560⟩,
  ⟨30518139727468344808923578807374676394, 30518139727468344808923578807374676394⟩,
  ⟨23443741878827754039651912255001570302, 23443741878827754039651912255001570303⟩,
  ⟨18132336088800586569047366857881665628, 18132336088800586569047366857881665638⟩,
  ⟨14115259831441046734147708688118374472, 14115259831441046734147708688118374519⟩,
  ⟨11055890875804788626415540576826180541, 11055890875804788626415540576826180681⟩,
  ⟨8710435524292838653980952409303802307, 8710435524292838653980952409303802610⟩,
  ⟨6900933846433780530047253239350040440, 6900933846433780530047253239350040962⟩,
  ⟨5496504463701795346414184197596015247, 5496504463701795346414184197596016016⟩,
  ⟨4400199832623941687662848462828521604, 4400199832623941687662848462828522628⟩,
  ⟨3539716830246841995248521090041482995, 3539716830246841995248521090041484275⟩,
  ⟨2860779663743759142747411657203545227, 2860779663743759142747411657203546762⟩,
  ⟨2322390539384857936224408768157157576, 2322390539384857936224408768157159359⟩,
  ⟨1893396140673198948697033154623904167, 1893396140673198948697033154623906178⟩,
  ⟨1549988123599343522625040379332531513, 1549988123599343522625040379332533724⟩,
  ⟨1273871442277561018449132367258865255, 1273871442277561018449132367258867651⟩,
  ⟨1050913508695792625180091323349221425, 1050913508695792625180091323349224013⟩,
  ⟨870141865191108331901361113300049033, 870141865191108331901361113300051821⟩,
  ⟨722996083104289694047469927798830313, 722996083104289694047469927798833293⟩,
  ⟨602766252585189852277478636619096943, 602766252585189852277478636619100107⟩,
  ⟨504169234002129344578327443278431936, 504169234002129344578327443278435291⟩,
  ⟨423027199735309177323667680604492745, 423027199735309177323667680604496292⟩,
  ⟨356022545376860403141694802436430953, 356022545376860403141694802436434664⟩,
  ⟨300510119528302010238643115245008861, 300510119528302010238643115245012701⟩,
  ⟨254372693173920340180526010857419307, 254372693173920340180526010857423277⟩,
  ⟨215909208345543424140255019769531020, 215909208345543424140255019769535161⟩,
  ⟨183747994371213908445506484473382302, 183747994371213908445506484473386654⟩,
  ⟨156779088928712544743606148998075821, 156779088928712544743606148998080384⟩,
  ⟨134101242668229931581680962192833960, 134101242668229931581680962192838694⟩,
  ⟨114980257768889504027052198386495943, 114980257768889504027052198386500807⟩,
  ⟨98816111254400398329011025232183301, 98816111254400398329011025232188295⟩,
  ⟨85116914625424957038708361023694306, 85116914625424957038708361023699471⟩,
  ⟨73478214254758373386933525681886238, 73478214254758373386933525681891614⟩,
  ⟨63566479924408764809611589895441276, 63566479924408764809611589895446862⟩,
  ⟨55105889664763044464265891436675953, 55105889664763044464265891436681702⟩,
  ⟨47867718185592215391738994411760310, 47867718185592215391738994411766160⟩,
  ⟨41661788851951323687836297920733028, 41661788851951323687836297920738943⟩,
  ⟨36329566653636816202353126475493364, 36329566653636816202353126475499345⟩,
  ⟨31738560387997646905538749228378681, 31738560387997646905538749228384742⟩,
  ⟨27777772658642680811007715505525847, 27777772658642680811007715505532000⟩,
  ⟨24353991061250032430709325882608051, 24353991061250032430709325882614317⟩,
  ⟨21388756694074020747339214217567933, 21388756694074020747339214217574341⟩,
  ⟨18815879637809610921013225572409423, 18815879637809610921013225572415986⟩,
  ⟨16579397388152801832206461019938869, 16579397388152801832206461019945573⟩,
  ⟨14631892994442513763572241629302378, 14631892994442513763572241629309197⟩,
  ⟨12933106087500393954823443978397699, 12933106087500393954823443978404619⟩,
  ⟨11448783015590870283788391718231544, 11448783015590870283788391718238577⟩,
  ⟨10149722680943566878002702338364222, 10149722680943566878002702338371389⟩,
  ⟨9010982947993456250918546619321742, 9010982947993456250918546619329036⟩,
  ⟨8011219119966321699930868170006214, 8011219119966321699930868170013592⟩,
  ⟨7132131297332645554994154933562048, 7132131297332645554994154933569462⟩,
  ⟨6358001709820883314949320074652336, 6358001709820883314949320074659760⟩,
  ⟨5675306565023570172750793185314638, 5675306565023570172750793185322071⟩,
  ⟨5072389748029153806788627720791257, 5072389748029153806788627720798718⟩,
  ⟨4539187969768570906489374814527562, 4539187969768570906489374814535079⟩,
  ⟨4066998801258856265206846602759774, 4066998801258856265206846602767361⟩,
  ⟨3648284529545463928586913945248169, 3648284529545463928586913945255812⟩,
  ⟨3276505994886853384633707374225028, 3276505994886853384633707374232699⟩,
  ⟨2945981570271339136283415080927106, 2945981570271339136283415080934785⟩,
  ⟨2651767265867213527181047788030798, 2651767265867213527181047788038478⟩
]

private def baseRow12 : List Interval := [
  ⟨771869852597953230214192894106711652832521486336, 771869852597953230214192894106711652832521486336⟩,
  ⟨17691153012868546620155781754156157099323686912, 17691153012868546620155781754156157099323686912⟩,
  ⟨1460988616495467306980250528705873927846494208, 1460988616495467306980250528705873927846494208⟩,
  ⟨200914457770406980625873272531989794496970752, 200914457770406980625873272531989794496970752⟩,
  ⟨37525138629797798590491678958795241438576640, 37525138629797798590491678958795241438576640⟩,
  ⟨8665353041249884134926613299408420468686848, 8665353041249884134926613299408420468686848⟩,
  ⟨2345163241028906999599606866382351316811776, 2345163241028906999599606866382351316811776⟩,
  ⟨718833105965892177834421618275439391801344, 718833105965892177834421618275439391801344⟩,
  ⟨243737692889214195488126829564375110516736, 243737692889214195488126829564375110516736⟩,
  ⟨89875404812590558938736862365860747018240, 89875404812590558938736862365860747018240⟩,
  ⟨35579211157595421651101419518668417531904, 35579211157595421651101419518668417531904⟩,
  ⟨14971153353164845780250772653891678896128, 14971153353164845780250772653891678896128⟩,
  ⟨6643172881140724243972565254141810573312, 6643172881140724243972565254141810573312⟩,
  ⟨3088660755305644420009796323571457327104, 3088660755305644420009796323571457327104⟩,
  ⟨1496739420366387287622380972728689623040, 1496739420366387287622380972728689623040⟩,
  ⟨752646513224373929520688135787266441216, 752646513224373929520688135787266441216⟩,
  ⟨391282967493531117065458875097344376832, 391282967493531117065458875097344376832⟩,
  ⟨209638034222660256147892961133585235968, 209638034222660256147892961133585235968⟩,
  ⟨115437007005973419047114639625041215488, 115437007005973419047114639625041215488⟩,
  ⟨65176321663032384643195057595052195840, 65176321663032384643195057595052195840⟩,
  ⟨37653774218625696168002844117719580672, 37653774218625696168002844117719580672⟩,
  ⟨22218448395519172108048871921480105984, 22218448395519172108048871921480105984⟩,
  ⟨13369327987834293066149248807884292096, 13369327987834293066149248807884292096⟩,
  ⟨8191769573359549673167293198920318976, 8191769573359549673167293198920318976⟩,
  ⟨5104651698224957418502456570360627200, 5104651698224957418502456570360627200⟩,
  ⟨3231317803758370773547902428164521984, 3231317803758370773547902428164521984⟩,
  ⟨2075738511965123732778881263671164928, 2075738511965123732778881263671164928⟩,
  ⟨1351892458332936933018745108414781952, 1351892458332936933018745108414781952⟩,
  ⟨891913605540377358664496800634120208, 891913605540377358664496800634120208⟩,
  ⟨595637598785022040788574210346933610, 595637598785022040788574210346933610⟩,
  ⟨402361724219179644128419930034691510, 402361724219179644128419930034691511⟩,
  ⟨274756986561243575986310157461730332, 274756986561243575986310157461730346⟩,
  ⟨189549876076172182946559619787976716, 189549876076172182946559619787976809⟩,
  ⟨132040295001449754424836759011071415, 132040295001449754424836759011071807⟩,
  ⟨92828533345372316667487054184234165, 92828533345372316667487054184235351⟩,
  ⟨65833767127557305073219168500080798, 65833767127557305073219168500083570⟩,
  ⟨47078551945597378596432076832316989, 47078551945597378596432076832322271⟩,
  ⟨33933835052877492781362048155670281, 33933835052877492781362048155678865⟩,
  ⟨24644420519563856874171876207122424, 24644420519563856874171876207134805⟩,
  ⟨18027330126640432120934522974714127, 18027330126640432120934522974730524⟩,
  ⟨13277999096901932488679025873793233, 13277999096901932488679025873813701⟩,
  ⟨9844477232895766952632127879122597, 9844477232895766952632127879147094⟩,
  ⟨7344972487500769442234831007148204, 7344972487500769442234831007176577⟩,
  ⟨5513298123708017980946362247063152, 5513298123708017980946362247095125⟩,
  ⟨4162457873671828570080279970472763, 4162457873671828570080279970508028⟩,
  ⟨3160130349128800072661660750113782, 3160130349128800072661660750152153⟩,
  ⟨2412029003711566351084324991012488, 2412029003711566351084324991053943⟩,
  ⟨1850518809071585224532679086027172, 1850518809071585224532679086071732⟩,
  ⟨1426770218467397327879333744027527, 1426770218467397327879333744075158⟩,
  ⟨1105312011880468386711129310049100, 1105312011880468386711129310099759⟩,
  ⟨860223211930046254544121011467286, 860223211930046254544121011520951⟩,
  ⟨672453009387935578038852631582454, 672453009387935578038852631639004⟩,
  ⟨527922382767353359779085356400989, 527922382767353359779085356460128⟩,
  ⟨416171047541689606898138668645167, 416171047541689606898138668706619⟩,
  ⟨329387296214615154764811996137649, 329387296214615154764811996201456⟩,
  ⟨261708349738105319649401537031078, 261708349738105319649401537097615⟩,
  ⟨208712972409846899801204820084899, 208712972409846899801204820154531⟩,
  ⟨167051528932836520194325479580497, 167051528932836520194325479653224⟩,
  ⟨134174844585701181969893324244599, 134174844585701181969893324320057⟩,
  ⟨108134476953206301859750640637829, 108134476953206301859750640715653⟩,
  ⟨87434872132850679638401627018892, 87434872132850679638401627099082⟩,
  ⟨70923409212924205135750767783419, 70923409212924205135750767866339⟩,
  ⟨57708248378795721598267083591350, 57708248378795721598267083677353⟩,
  ⟨47096679384089883319226333809008, 47096679384089883319226333898039⟩,
  ⟨38548655284043054962834993822896, 38548655284043054962834993914425⟩,
  ⟨31641624741400753989925411813920, 31641624741400753989925411907243⟩,
  ⟨26043807552507120453944640390782, 26043807552507120453944640485406⟩,
  ⟨21493806259911043365280173751601, 21493806259911043365280173847394⟩,
  ⟨17784992069249498334751249487785, 17784992069249498334751249584868⟩,
  ⟨14753502576204470746333282220143, 14753502576204470746333282318758⟩,
  ⟨12268982440646177420211204011046, 12268982440646177420211204111510⟩,
  ⟨10227415001033720359256010751102, 10227415001033720359256010853723⟩,
  ⟨8545553642921402178219996287311, 8545553642921402178219996392222⟩,
  ⟨7156581482726957059555508698114, 7156581482726957059555508805194⟩,
  ⟨6006717442780638115447073054467, 6006717442780638115447073163473⟩,
  ⟨5052553965196249707293838498189, 5052553965196249707293838608988⟩,
  ⟨4258962205348385916553290909352, 4258962205348385916553291022011⟩,
  ⟨3597438790810783942772828318793, 3597438790810783942772828433401⟩,
  ⟨3044797244699032559544334184120, 3044797244699032559544334300511⟩,
  ⟨2582129257973168886425221459850, 2582129257973168886425221577541⟩,
  ⟨2193977864079694113516427315260, 2193977864079694113516427433679⟩,
  ⟨1867677495912485435623863145355, 1867677495912485435623863264126⟩,
  ⟨1592825842489011036497678143526, 1592825842489011036497678262595⟩,
  ⟨1360860086098103927261002731052, 1360860086098103927261002850629⟩,
  ⟨1164716028419252292058723463863, 1164716028419252292058723584233⟩,
  ⟨998553213005442358259672411365, 998553213005442358259672532659⟩,
  ⟨857532729855014932057658943442, 857532729855014932057659065528⟩,
  ⟨737637179977840708822531378352, 737637179977840708822531500933⟩
]

private def baseRow16 : List Interval := [
  ⟨709105039553000017451538268851153104065756397568, 709105039553000017451538268851153104065756397568⟩,
  ⟨12911250092031177965762979171988827609633914880, 12911250092031177965762979171988827609633914880⟩,
  ⟨850165368268655546479600665999434867932135424, 850165368268655546479600665999434867932135424⟩,
  ⟨94144201640565355252902230646005385679339520, 94144201640565355252902230646005385679339520⟩,
  ⟨14303111179997349532533307315918285008011264, 14303111179997349532533307315918285008011264⟩,
  ⟨2712623346185342980520945087640011857199104, 2712623346185342980520945087640011857199104⟩,
  ⟨608334566407856647086835340722069842165760, 608334566407856647086835340722069842165760⟩,
  ⟨155789072007361908690180568792321440612352, 155789072007361908690180568792321440612352⟩,
  ⟨44469900052905830762757371851517722624000, 44469900052905830762757371851517722624000⟩,
  ⟨13901449531940694459955355521541365301248, 13901449531940694459955355521541365301248⟩,
  ⟨4695731430924193601516916106395425701888, 4695731430924193601516916106395425701888⟩,
  ⟨1696115192194640103450453823625688514560, 1696115192194640103450453823625688514560⟩,
  ⟨649663296712505688650372128176397615104, 649663296712505688650372128176397615104⟩,
  ⟨262088317434874634530458708124505210880, 262088317434874634530458708124505210880⟩,
  ⟨110736042545410666387924475254390390784, 110736042545410666387924475254390390784⟩,
  ⟨48771142225349706600946901294287683584, 48771142225349706600946901294287683584⟩,
  ⟨22301360205226764351797482050761523200, 22301360205226764351797482050761523200⟩,
  ⟨10551287697977275254642243654335332352, 10551287697977275254642243654335332352⟩,
  ⟨5149900071355662116305235073113784320, 5149900071355662116305235073113784320⟩,
  ⟨2586372783667010028047210620437659648, 2586372783667010028047210620437659648⟩,
  ⟨1333521968341524858536133053784260608, 1333521968341524858536133053784260608⟩,
  ⟨704464895197838981993712030186864640, 704464895197838981993712030186864640⟩,
  ⟨380627180677479523082086985379856384, 380627180677479523082086985379856384⟩,
  ⟨210008013482386642348101540195064320, 210008013482386642348101540195064320⟩,
  ⟨118155327190846347573650806704521232, 118155327190846347573650806704521232⟩,
  ⟨67701682519010046675435031779006762, 67701682519010046675435031779006762⟩,
  ⟨39461640954731633665004722463715438, 39461640954731633665004722463715439⟩,
  ⟨23373718566084742564833605282867068, 23373718566084742564833605282867086⟩,
  ⟨14055485546564939282038529395590160, 14055485546564939282038529395590315⟩,
  ⟨8573411972525942831353714837713737, 8573411972525942831353714837714589⟩,
  ⟨5300387770811736830677037055577359, 5300387770811736830677037055580728⟩,
  ⟨3318886011321409152363184139390980, 3318886011321409152363184139401234⟩,
  ⟨2103379577975223555690311681077187, 2103379577975223555690311681102334⟩,
  ⟨1348391655792296589837294100995996, 1348391655792296589837294101047476⟩,
  ⟨873856816781253701926524762208783, 873856816781253701926524762299466⟩,
  ⟨572217710817751999910168250988307, 572217710817751999910168251129632⟩,
  ⟨378413441810752720956075427207210, 378413441810752720956075427407170⟩,
  ⟨252614579752695008197705559283616, 252614579752695008197705559546475⟩,
  ⟨170158150331424954214259041519554, 170158150331424954214259041846692⟩,
  ⟨115605310112244094018224972551749, 115605310112244094018224972942465⟩,
  ⟨79190469163237977854331382186344, 79190469163237977854331382638195⟩,
  ⟨54674879582282861711518200876871, 54674879582282861711518201386129⟩,
  ⟨38034841896034999368743832008158, 38034841896034999368743832570952⟩,
  ⟨26651518018823956790585987525132, 26651518018823956790585988138771⟩,
  ⟨18805481607082815688204315679678, 18805481607082815688204316343028⟩,
  ⟨13358326722925090714229635809510, 13358326722925090714229636522244⟩,
  ⟨9550242637782127929214881958972, 9550242637782127929214882720754⟩,
  ⟨6870168152556793144488555519790, 6870168152556793144488556330038⟩,
  ⟨4971787741412355923217402277180, 4971787741412355923217403134776⟩,
  ⟨3618736960173004549558296264675, 3618736960173004549558297167302⟩,
  ⟨2648577030280828235479944628377, 2648577030280828235479945572691⟩,
  ⟨1948928448304480901496769838198, 1948928448304480901496770821781⟩,
  ⟨1441543345711481979001330094846, 1441543345711481979001331118415⟩,
  ⟨1071600405309826724806104988184, 1071600405309826724806106055341⟩,
  ⟨800460575630376167026173888286, 800460575630376167026175002399⟩,
  ⟨600732306138415590712477253537, 600732306138415590712478414620⟩,
  ⟨452888512733383042661911095877, 452888512733383042661912300651⟩,
  ⟨342932990791090055400285514334, 342932990791090055400286759517⟩,
  ⟨260781097078953416564535621333, 260781097078953416564536906910⟩,
  ⟨199129568255811046806738041611, 199129568255811046806739370758⟩,
  ⟨152663301611710370930715332376, 152663301611710370930716707917⟩,
  ⟨117495607509152796625872084275, 117495607509152796625873504832⟩,
  ⟨90771133598622592614703698380, 90771133598622592614705157597⟩,
  ⟨70382746204748956940440844805, 70382746204748956940442334179⟩,
  ⟨54768663088086600431742636825, 54768663088086600431744149645⟩,
  ⟨42766390045009773156176262573, 42766390045009773156177796097⟩,
  ⟨33507064188231436209516663930, 33507064188231436209518219148⟩,
  ⟨26338678588885182686063038049, 26338678588885182686064618341⟩,
  ⟨20770047095200611881297151448, 20770047095200611881298761170⟩,
  ⟨16429730863431567700053409941, 16429730863431567700055052862⟩,
  ⟨13035805912518929732176153711, 13035805912518929732177831451⟩,
  ⟨10373519783551249214623215195, 10373519783551249214624926763⟩,
  ⟨8278713260789720058335866737, 8278713260789720058337609859⟩,
  ⟨6625472199143118089911264105, 6625472199143118089913037247⟩,
  ⟨5316895541851574044484525143, 5316895541851574044486328122⟩,
  ⟨4278167844448345965528580709, 4278167844448345965530413047⟩,
  ⟨3451342486464070543523285564, 3451342486464070543525144184⟩,
  ⟨2791399447376004704973286488, 2791399447376004704975165253⟩,
  ⟨2263256123590988944236852538, 2263256123590988944238744360⟩,
  ⟨1839493271364827372980277936, 1839493271364827372982177782⟩,
  ⟨1498619390655173021755181259, 1498619390655173021757087854⟩,
  ⟨1223741873498043223944555720, 1223741873498043223946471003⟩,
  ⟨1001546445354578824976336994, 1001546445354578824978263853⟩,
  ⟨821511011529889176037978550, 821511011529889176039918296⟩
]

private def baseRow20 : List Interval := [
  ⟨662198757699104974795884880543926299577104203776, 662198757699104974795884880543926299577104203776⟩,
  ⟨10020954007426143856212377607691087323806564352, 10020954007426143856212377607691087323806564352⟩,
  ⟨549165069968044707388194642301085057676214272, 549165069968044707388194642301085057676214272⟩,
  ⟨50929947804063950326237511114076358862438400, 50929947804063950326237511114076358862438400⟩,
  ⟨6523938805726575688972574106372888592384000, 6523938805726575688972574106372888592384000⟩,
  ⟨1050041361918405215723613005621131607015424, 1050041361918405215723613005621131607015424⟩,
  ⟨201087611999005412664352790682120379957248, 201087611999005412664352790682120379957248⟩,
  ⟨44231358455880618096266003913542727630848, 44231358455880618096266003913542727630848⟩,
  ⟨10903693038622159806886003237398459187200, 10903693038622159806886003237398459187200⟩,
  ⟨2958650091996612554519384233132708331520, 2958650091996612554519384233132708331520⟩,
  ⟨871633215226579447883423223707426881536, 871633215226579447883423223707426881536⟩,
  ⟨275818881997572197080966559943855439872, 275818881997572197080966559943855439872⟩,
  ⟨92943073549299086804094024078329905152, 92943073549299086804094024078329905152⟩,
  ⟨33116847482400426431894530323958988800, 33116847482400426431894530323958988800⟩,
  ⟨12404384154818987192658022837581250560, 12404384154818987192658022837581250560⟩,
  ⟨4860200090550662284436705345236107264, 4860200090550662284436705345236107264⟩,
  ⟨1983640675125120777407208444136521728, 1983640675125120777407208444136521728⟩,
  ⟨840301136388426505553746899555975168, 840301136388426505553746899555975168⟩,
  ⟨368308346622894750440429778701107200, 368308346622894750440429778701107200⟩,
  ⟨166573572260413035884704185097443840, 166573572260413035884704185097443840⟩,
  ⟨77548744876345847235051491240204304, 77548744876345847235051491240204304⟩,
  ⟨37084627137865400134805134798746858, 37084627137865400134805134798746858⟩,
  ⟨18182000771702486094850260174414886, 18182000771702486094850260174414887⟩,
  ⟨9123954580219740010923219479025276, 9123954580219740010923219479025298⟩,
  ⟨4679054125421931884643122634908628, 4679054125421931884643122634908861⟩,
  ⟨2448899882858153107617370876699891, 2448899882858153107617370876701475⟩,
  ⟨1306419850490264603163655410507057, 1306419850490264603163655410514837⟩,
  ⟨709583143055104254456812643856298, 709583143055104254456812643885778⟩,
  ⟨391999814021175886923467501668209, 391999814021175886923467501758149⟩,
  ⟨220050301098852789900718828323365, 220050301098852789900718828551285⟩,
  ⟨125411386989508897943518942454424, 125411386989508897943518942946294⟩,
  ⟨72508077867031660829771222748063, 72508077867031660829771223671842⟩,
  ⟨42496454033304129215686272828663, 42496454033304129215686274369088⟩,
  ⟨25231466083477905965608407382910, 25231466083477905965608409707771⟩,
  ⟨15166455695406949445741124267169, 15166455695406949445741127501486⟩,
  ⟨9224130877455442433288702226304, 9224130877455442433288706443891⟩,
  ⟨5673253502784015232238928555118, 5673253502784015232238933784057⟩,
  ⟨3526842029790705744211897531433, 3526842029790705744211903763802⟩,
  ⟨2215048428779997790018469331400, 2215048428779997790018476532334⟩,
  ⟨1404861387673312185619304501519, 1404861387673312185619312620002⟩,
  ⟨899411742103515746581931815370, 899411742103515746581940798923⟩,
  ⟨581020405680432941471166181253, 581020405680432941471175989655⟩,
  ⟨378595209317831407922109401138, 378595209317831407922120011306⟩,
  ⟨248749529471519750775561646854, 248749529471519750775573047673⟩,
  ⟨164745673260403751838238301562, 164745673260403751838250485128⟩,
  ⟨109951081660918720990121770805, 109951081660918720990134725166⟩,
  ⟨73925665617900927811826261069, 73925665617900927811839964241⟩,
  ⟨50059275126564708545708116170, 50059275126564708545722533403⟩,
  ⟨34131634898865510878128185956, 34131634898865510878143277845⟩,
  ⟨23426551340475825419913517623, 23426551340475825419929260437⟩,
  ⟨16182265722865771302591577251, 16182265722865771302607980052⟩,
  ⟨11247500934424256935852537583, 11247500934424256935869635919⟩,
  ⟨7864466434152761745946640595, 7864466434152761745964466576⟩,
  ⟨5530879476373485728904811540, 5530879476373485728923365926⟩,
  ⟨3911561391605255111115388333, 3911561391605255111134641731⟩,
  ⟨2781379891421133015131550908, 2781379891421133015151473640⟩,
  ⟨1988160631209504151735635151, 1988160631209504151756226248⟩,
  ⟨1428413072453982885571388967, 1428413072453982885592674061⟩,
  ⟨1031337287982861033079811609, 1031337287982861033101808465⟩,
  ⟨748218674144929320723930010, 748218674144929320746610905⟩,
  ⟨545351435925512785416803437, 545351435925512785440086824⟩,
  ⟨399288035819539238896186710, 399288035819539238919965183⟩,
  ⟨293631316338711028195662156, 293631316338711028219845103⟩,
  ⟨216855958420631998511983120, 216855958420631998536526082⟩,
  ⟨160820777096006201170114101, 160820777096006201195023215⟩,
  ⟨119747308024244609339979536, 119747308024244609365297493⟩,
  ⟨89514862687035684997041517, 89514862687035685022825659⟩,
  ⟨67171522147671647100342406, 67171522147671647126641640⟩,
  ⟨50593243172642673970021951, 50593243172642673996859191⟩,
  ⟨38245070647581915642199976, 38245070647581915669568895⟩,
  ⟨29013088331354908524023236, 29013088331354908551901527⟩,
  ⟨22085612293127308323628610, 22085612293127308351995772⟩,
  ⟨16868823997378646992501983, 16868823997378647021343519⟩,
  ⟨12926599946620236010145623, 12926599946620236039437954⟩,
  ⟨9937416929583567838777865, 9937416929583567868468798⟩,
  ⟨7663359848963617293023397, 7663359848963617323029939⟩,
  ⟨5927743701848918870209911, 5927743701848918900440502⟩,
  ⟨4598892078364302816180968, 4598892078364302846567760⟩,
  ⟨3578333425123512029681946, 3578333425123512060200713⟩,
  ⟨2792179843968505744183978, 2792179843968505774849084⟩
]

private def baseRow24 : List Interval := [
  ⟨625212736236798138389748560496618528081077862400, 625212736236798138389748560496618528081077862400⟩,
  ⟨8104827700517360831076857421751334823513817088, 8104827700517360831076857421751334823513817088⟩,
  ⟨380589833750473744766849943251214547732660224, 380589833750473744766849943251214547732660224⟩,
  ⟨30374321663127937832127747563496655342796800, 30374321663127937832127747563496655342796800⟩,
  ⟨3364277289262086989486060815564311992729600, 3364277289262086989486060815564311992729600⟩,
  ⟨470422942595175246970773237657445324554240, 470422942595175246970773237657445324554240⟩,
  ⟨78621369254456028350410680743516818112512, 78621369254456028350410680743516818112512⟩,
  ⟨15157772874462908601385570027859288784896, 15157772874462908601385570027859288784896⟩,
  ⟨3288559507554196574589233431415095296000, 3288559507554196574589233431415095296000⟩,
  ⟨788375076360932024687009131976772812800, 788375076360932024687009131976772812800⟩,
  ⟨205953122757302461849201029943729848320, 205953122757302461849201029943729848320⟩,
  ⟨57990336166053121969762259569200857088, 57990336166053121969762259569200857088⟩,
  ⟨17444828861533775872124426871173545984, 17444828861533775872124426871173545984⟩,
  ⟨5566249842316394763807584168060518400, 5566249842316394763807584168060518400⟩,
  ⟨1872531644436251447579894301933158400, 1872531644436251447579894301933158400⟩,
  ⟨660784394149572242253338036318886400, 660784394149572242253338036318886400⟩,
  ⟨243540665143476961531034268969693200, 243540665143476961531034268969693200⟩,
  ⟨93398831091807730294852065174139050, 93398831091807730294852065174139050⟩,
  ⟨37150019059558575867551706731985118, 37150019059558575867551706731985119⟩,
  ⟨15282307075631843384851207710473500, 15282307075631843384851207710473526⟩,
  ⟨6485476759642135105882757810513624, 6485476759642135105882757810513951⟩,
  ⟨2833034913544321389988291312303413, 2833034913544321389988291312306065⟩,
  ⟨1271327522412769531710289971466619, 1271327522412769531710289971482222⟩,
  ⟨585041116774976959857145201386128, 585041116774976959857145201457186⟩,
  ⟨275640938731665942251788517270167, 275640938731665942251788517531276⟩,
  ⟨132770384241869463910473919069100, 132770384241869463910473919866364⟩,
  ⟨65296344991000645217853473222483, 65296344991000645217853475291373⟩,
  ⟨32748223472513515222951057726779, 32748223472513515222951062374798⟩,
  ⟨16731074127995600878307220330908, 16731074127995600878307229519289⟩,
  ⟨8698870293268552208133702933125, 8698870293268552208133719157760⟩,
  ⟨4598391082702355501859170175119, 4598391082702355501859196138416⟩,
  ⟨2469366330510224411000761789531, 2469366330510224411000799979031⟩,
  ⟨1346053864796447526783482380147, 1346053864796447526783534725205⟩,
  ⟨744256585237407597632273129995, 744256585237407597632340845771⟩,
  ⟨417133511906445919190724098505, 417133511906445919190807707214⟩,
  ⟨236836717616936995149750650857, 236836717616936995149850100633⟩,
  ⟨136142147711445999606810823672, 136142147711445999606925645176⟩,
  ⟨79190077976957652997221396772, 79190077976957652997350886389⟩,
  ⟨46586917303943169070215186130, 46586917303943169070358606090⟩,
  ⟨27705545542040967205619994975, 27705545542040967205776739573⟩,
  ⟨16648930663097176965830374448, 16648930663097176966000039459⟩,
  ⟨10105133857529528073175847446, 10105133857529528073358190059⟩,
  ⟨6192469968400959700534380223, 6192469968400959700729215679⟩,
  ⟨3829939050378066661638590378, 3829939050378066661845681548⟩,
  ⟨2389874716741111443895019656, 2389874716741111444114000519⟩,
  ⟨1504081693717042924351017104, 1504081693717042924581397921⟩,
  ⟨954434865797628520579778696, 954434865797628520821076191⟩,
  ⟨610481616918789278036727903, 610481616918789278288679116⟩,
  ⟨393486570612571016428704633, 393486570612571016691403909⟩,
  ⟨255507795320720569643768149, 255507795320720569917570493⟩,
  ⟨167104076196626230214801774, 167104076196626230500024747⟩,
  ⟨110046381054236896016524503, 110046381054236896313189403⟩,
  ⟨72957943815321588075247480, 72957943815321588383093418⟩,
  ⟨48683806095229653702034039, 48683806095229654020787891⟩,
  ⟨32690611344677451632420044, 32690611344677451962048184⟩,
  ⟨22085323520498909851675868, 22085323520498910192341871⟩,
  ⟨15008808636534310274168378, 15008808636534310625887954⟩,
  ⟨10258257509602774643574581, 10258257509602775005844490⟩,
  ⟨7050380016774535109990035, 7050380016774535481707632⟩,
  ⟨4871838425901497973305682, 4871838425901498353065713⟩,
  ⟨3384134093100205934925414, 3384134093100206321501337⟩,
  ⟨2362720628706921648591694, 2362720628706922041314140⟩,
  ⟨1657775822277488606093979, 1657775822277489004959428⟩,
  ⟨1168769581603756780807246, 1168769581603757186330208⟩,
  ⟨827875703197959154628622, 827875703197959567548592⟩,
  ⟨589088119142971505494548, 589088119142971926462356⟩,
  ⟨421038873232386156354319, 421038873232386585712804⟩,
  ⟨302232310300119082128000, 302232310300119519870034⟩,
  ⟨217865395313876020404682, 217865395313876466297528⟩,
  ⟨157695038031779301137075, 157695038031779754880605⟩,
  ⟨114600286220180752078095, 114600286220181213334507⟩,
  ⟨83608113963482118276477, 83608113963482586534043⟩,
  ⟨61230094393559445507512, 61230094393559919920729⟩,
  ⟨45008593036295508829773, 45008593036295988234244⟩,
  ⟨33204856488912411328481, 33204856488912894495063⟩,
  ⟨24583655228216091728323, 24583655228216577718155⟩
]

private def baseRow28 : List Interval := [
  ⟨594958831427868287869703205539682053764040097792, 594958831427868287869703205539682053764040097792⟩,
  ⟨6751727609279780306291250664102856761993592832, 6751727609279780306291250664102856761993592832⟩,
  ⟨277475140432408270415722635620727533837746176, 277475140432408270415722635620727533837746176⟩,
  ⟨19440422457507280151207886574237871335538688, 19440422457507280151207886574237871335538688⟩,
  ⟨1896971202417824733874478902715609543344128, 1896971202417824733874478902715609543344128⟩,
  ⟨234518239870272730903774010256850176442368, 234518239870272730903774010256850176442368⟩,
  ⟨34774087619243147755504965722606873346048, 34774087619243147755504965722606873346048⟩,
  ⟨5967963147548557725723649233853825941504, 5967963147548557725723649233853825941504⟩,
  ⟨1156261422851604534929478471764753252352, 1156261422851604534929478471764753252352⟩,
  ⟨248291536724222200384088446300424896512, 248291536724222200384088446300424896512⟩,
  ⟨58268283537463301595248110523658780672, 58268283537463301595248110523658780672⟩,
  ⟨14779177590220953516043817921456036352, 14779177590220953516043817921456036352⟩,
  ⟨4015422447430893494891138134224570384, 4015422447430893494891138134224570384⟩,
  ⟨1160065799986722311178750167536569450, 1160065799986722311178750167536569450⟩,
  ⟨354192753391151902440891216511200918, 354192753391151902440891216511200919⟩,
  ⟨113696950963908317812957732267480924, 113696950963908317812957732267480954⟩,
  ⟨38201703590712257123414175633667228, 38201703590712257123414175633667665⟩,
  ⟨13383725182340268100209744579287183, 13383725182340268100209744579291303⟩,
  ⟨4872839183119496935200547475415117, 4872839183119496935200547475443395⟩,
  ⟨1838340545453130134265909657695414, 1838340545453130134265909657846130⟩,
  ⟨716778711573224839014540101530501, 716778711573224839014540102180395⟩,
  ⟨288178153858310717193322483635289, 288178153858310717193322485968401⟩,
  ⟨119223495726380135368398063015904, 119223495726380135368398070140339⟩,
  ⟨50662510808040908664371802236911, 50662510808040908664371821059568⟩,
  ⟨22075651948133497903516647971325, 22075651948133497903516691615287⟩,
  ⟨9848918894234123071671149120251, 9848918894234123071671239059348⟩,
  ⟨4492805778548336265216839252818, 4492805778548336265217005905907⟩,
  ⟨2092950719843227362088334484240, 2092950719843227362088615276281⟩,
  ⟨994527993891074939707647214605, 994527993891074939708082184366⟩,
  ⟨481545071572094157199623345822, 481545071572094157200249656653⟩,
  ⟨237356120396958547218225255298, 237356120396958547219072518756⟩,
  ⟨118993052740033208046781490682, 118993052740033208047869239682⟩,
  ⟨60623872529190670405874009233, 60623872529190670407211490257⟩,
  ⟨31364330444419546337065022349, 31364330444419546338652647250⟩,
  ⟨16466133103486493313000278579, 16466133103486493314831993844⟩,
  ⟨8766470959167205629562021400, 8766470959167205631628119332⟩,
  ⟨4730088122207710181421811052, 4730088122207710183711754187⟩,
  ⟨2585093218571600158682631872, 2585093218571600161187271574⟩,
  ⟨1430253652645209449192094513, 1430253652645209451904688839⟩,
  ⟨800685211603655639396649477, 800685211603655642312542791⟩,
  ⟨453333558613667672116189014, 453333558613667675231582756⟩,
  ⟨259471112946686387985542026, 259471112946686391296077752⟩,
  ⟨150070158264818538775958979, 150070158264818542275865056⟩,
  ⟨87672499444153626041114065, 87672499444153629723554782⟩,
  ⟨51717239596124772322088317, 51717239596124776180881546⟩,
  ⟨30793444909701012165232271, 30793444909701016197109794⟩,
  ⟨18500716711641456541809832, 18500716711641460747540184⟩,
  ⟨11212182660560603150146676, 11212182660560607533265849⟩,
  ⟨6852266107820120869723173, 6852266107820125433475201⟩,
  ⟨4221807693580323912476546, 4221807693580328657297786⟩,
  ⟨2621601835367008962797522, 2621601835367013886399271⟩,
  ⟨1640320506117566699838197, 1640320506117571799588524⟩,
  ⟨1033902057006351291417074, 1033902057006356566430848⟩,
  ⟨656324802978837103919276, 656324802978842554329919⟩,
  ⟨419519060251107594674903, 419519060251113218081744⟩,
  ⟨269952390781671256046692, 269952390781677043840872⟩,
  ⟨174839088264633433393190, 174839088264639370114031⟩,
  ⟨113952254219716919164491, 113952254219722985891112⟩,
  ⟨74724179219577748117086, 74724179219583928085578⟩,
  ⟨49292118236003339820032, 49292118236009623203189⟩,
  ⟨32703888720379815540518, 32703888720386201210737⟩,
  ⟨21820135570639548897638, 21820135570646042867340⟩,
  ⟨14638111710713239049774, 14638111710719850756608⟩,
  ⟨9872301040320282856950, 9872301040327021042614⟩,
  ⟨6692620133786327829658, 6692620133793197632752⟩,
  ⟨4559944790413091358295, 4559944790420093527161⟩,
  ⟨3122138008225931857950, 3122138008233063772179⟩,
  ⟨2147926318046288698787, 2147926318053545756599⟩,
  ⟨1484599047470612722172, 1484599047477988571091⟩,
  ⟨1030792394002986604766, 1030792394010471976679⟩,
  ⟨718881071335537378500, 718881071343118928944⟩,
  ⟨503523879580005320270, 503523879587666313690⟩
]

private def baseRow32 : List Interval := [
  ⟨569540907114716004971161581629600756043293392896, 569540907114716004971161581629600756043293392896⟩,
  ⟨5751116215725389879331013299464768266658906112, 5751116215725389879331013299464768266658906112⟩,
  ⟨210191978945024250438278371664764911923232768, 210191978945024250438278371664764911923232768⟩,
  ⟨13126518699728193567836318811259960553373696, 13126518699728193567836318811259960553373696⟩,
  ⟨1144827177484850070424447537560199527137280, 1144827177484850070424447537560199527137280⟩,
  ⟨126852914123909290296762217328787050594304, 126852914123909290296762217328787050594304⟩,
  ⟨16904905702799118562246133943102048288768, 16904905702799118562246133943102048288768⟩,
  ⟨2614372719927840535445317400424183224832, 2614372719927840535445317400424183224832⟩,
  ⟨457603689266042622395329216153406775312, 457603689266042622395329216153406775312⟩,
  ⟨88991844125957863430973109365164279850, 88991844125957863430973109365164279850⟩,
  ⟨18958037414609111158145558189546980686, 18958037414609111158145558189546980687⟩,
  ⟨4374808537817014111601159255999848764, 4374808537817014111601159255999848798⟩,
  ⟨1083729667565994650693068009709241504, 1083729667565994650693068009709242067⟩,
  ⟨286053403025055847899484737141267841, 286053403025055847899484737141273893⟩,
  ⟨79953109533550598463906910401530375, 79953109533550598463906910401577876⟩,
  ⟨23539471508076040314023216964455196, 23539471508076040314023216964745522⟩,
  ⟨7267254489828870635729383639138699, 7267254489828870635729383640578042⟩,
  ⟨2343475030146472526138174698599796, 2343475030146472526138174704554012⟩,
  ⟨786660151039462698819257572355903, 786660151039462698819257593343292⟩,
  ⟨274063150212615448558463672461123, 274063150212615448558463736530484⟩,
  ⟨98832679214232645697667899485374, 98832679214232645697668071148916⟩,
  ⟨36805546902735759163565399154502, 36805546902735759163565807436241⟩,
  ⟨14124494384629332110542549621008, 14124494384629332110543420309320⟩,
  ⟨5575143986561537781552241357881, 5575143986561537781553921795365⟩,
  ⟨2259536157005188699485913360322, 2259536157005188699488874817131⟩,
  ⟨938833195107936581700427010421, 938833195107936581705234503995⟩,
  ⟨399346696630458373525488064010, 399346696630458373532740210611⟩,
  ⟨173677744863691565624237237366, 173677744863691565634492576269⟩,
  ⟨77136091553507432430397170286, 77136091553507432444109441143⟩,
  ⟨34947746752116081312241276211, 34947746752116081329720683871⟩,
  ⟨16135955937778045420382041547, 16135955937778045441787402018⟩,
  ⟨7585483835009036810559709772, 7585483835009036835916091266⟩,
  ⟨3627553657970332584174425431, 3627553657970332613407032512⟩,
  ⟨1763364515217566278944790497, 1763364515217566311920276292⟩,
  ⟨870658778422740679461675780, 870658778422740716028594717⟩,
  ⟨436348382788783678588690005, 436348382788783718608669307⟩,
  ⟨221829875991611334691309684, 221829875991611378054344581⟩,
  ⟨114326756104711874502984380, 114326756104711921125471964⟩,
  ⟨59699864390665886230705404, 59699864390665936041284419⟩,
  ⟨31569521213982723321224450, 31569521213982776243972113⟩,
  ⟨16897298235343593015501069, 16897298235343648961030274⟩,
  ⟨9149963077535882570472279, 9149963077535941442327054⟩,
  ⟨5010535137790045567640409, 5010535137790107283309172⟩,
  ⟨2773526331855354468967447, 2773526331855418983886799⟩,
  ⟨1551295692747137521167910, 1551295692747204838082063⟩,
  ⟨876417288798610254527333, 876417288798680407870654⟩,
  ⟨499953777365445960691852, 499953777365518984297773⟩,
  ⟨287877555411556045346261, 287877555411631946558309⟩,
  ⟨167266378236924110380139, 167266378237002869042703⟩,
  ⟨98039963771079404104528, 98039963771160992300465⟩,
  ⟨57952001270566890301097, 57952001270651288036211⟩,
  ⟨34537245742381441350177, 34537245742468625041002⟩,
  ⟨20746731735551900176518, 20746731735641805171471⟩,
  ⟨12558807825571206580819, 12558807825663690993891⟩,
  ⟨7659189052885824223193, 7659189052980666006776⟩,
  ⟨4704964399082918055234, 4704964399179856349629⟩,
  ⟨2910562479549301259020, 2910562479648103900144⟩,
  ⟨1812827446495989797061, 1812827446596513347170⟩,
  ⟨1136608025947216127852, 1136608026049431235928⟩,
  ⟨717230975736708193430, 717230975840683088675⟩,
  ⟨455432674553322029004, 455432674659176364785⟩,
  ⟨290959224922143840193, 290959225029995132457⟩,
  ⟨186987198668679606572, 186987198778603464319⟩,
  ⟨120863532740074085783, 120863532852089211747⟩,
  ⟨78562796717974564490, 78562796832048608589⟩,
  ⟨51346869849600782703, 51346869965661722946⟩,
  ⟨33738516129074636370, 33738516247012913457⟩,
  ⟨22284086359783647513, 22284086479443527675⟩
]

private def baseRow36 : List Interval := [
  ⟨547746232877863163032266277834022792805510807552, 547746232877863163032266277834022792805510807552⟩,
  ⟨4984654956347846547993516697740356371228262400, 4984654956347846547993516697740356371228262400⟩,
  ⟨164064360460227738546854978909714220718473216, 164064360460227738546854978909714220718473216⟩,
  ⟨9243322224440980394205562746619900738460160, 9243322224440980394205562746619900738460160⟩,
  ⟨728845068015562301091489531518120288368656, 728845068015562301091489531518120288368656⟩,
  ⟨73178104719341646634299242203675493966826, 73178104719341646634299242203675493966826⟩,
  ⟨8856027619594789812271092759054645902598, 8856027619594789812271092759054645902599⟩,
  ⟨1246451686498797795928858118499353728700, 1246451686498797795928858118499353728738⟩,
  ⟨198969032766163773824598558815741386340, 198969032766163773824598558815741387045⟩,
  ⟨35359680427184580713125044841279749259, 35359680427184580713125044841279757771⟩,
  ⟨6896920766170349822765297185639469321, 6896920766170349822765297185639544545⟩,
  ⟨1459937319077244242684191215368631234, 1459937319077244242684191215369150162⟩,
  ⟨332344081124599559258207039333484793, 332344081124599559258207039336395217⟩,
  ⟨80752251010140685911217037457975141, 80752251010140685911217037471624741⟩,
  ⟨20811510470673233616456903131520336, 20811510470673233616456903186169452⟩,
  ⟨5658726275694157581216163892829759, 5658726275694157581216164082621670⟩,
  ⟨1615895353843527575556043208421507, 1615895353843527575556043787543034⟩,
  ⟨482688157310119598584819474552204, 482688157310119598584821043808049⟩,
  ⟨150305932248083074227689343022255, 150305932248083074227693154083608⟩,
  ⟨48642881220143630088562342913072, 48642881220143630088570706517767⟩,
  ⟨16316418121824639279930193645320, 16316418121824639279946905772435⟩,
  ⟨5659121850674839194450093806405, 5659121850674839194480720787106⟩,
  ⟨2025149296613025227946892649510, 2025149296613025227998735949509⟩,
  ⟨746289487530260545292580546805, 746289487530260545374215698276⟩,
  ⟨282708668454933783710330593612, 282708668454933783830768530792⟩,
  ⟨109916258306338832850693103812, 109916258306338833018369708296⟩,
  ⟨43797235426050425671400086713, 43797235426050425893270205179⟩,
  ⟨17861519246255178764657231760, 17861519246255179045615923429⟩,
  ⟨7446458489645564874316744451, 7446458489645565217036941831⟩,
  ⟨3169975894394356233766587220, 3169975894394356638911639847⟩,
  ⟨1376543263116369013544799681, 1376543263116369480240190731⟩,
  ⟨609169563530924845074633843, 609169563530925371502013481⟩,
  ⟨274484612472987873520007399, 274484612472988457499023387⟩,
  ⟨125826950397571848648157715, 125826950397572488085822242⟩,
  ⟨58637343189092014903674204, 58637343189092708029249082⟩,
  ⟨27759479101928392545304735, 27759479101929137917412852⟩,
  ⟨13341251296171455613266869, 13341251296172251966246049⟩,
  ⟨6505195962105756991544587, 6505195962106603046805804⟩,
  ⟨3216251774442619146155559, 3216251774443513523988319⟩,
  ⟨1611492518518348235667787, 1611492518519289549255324⟩,
  ⟨817847117265562237656021, 817847117266549341208465⟩,
  ⟨420215035317371153239354, 420215035318403398285226⟩,
  ⟨218488589021919088309909, 218488589022996402120203⟩,
  ⟨114909739607676751958362, 114909739608799450229984⟩,
  ⟨61105358335487977983309, 61105358336656413417028⟩,
  ⟨32841962628938517347523, 32841962630152795233009⟩,
  ⟨17833971326385757838687, 17833971327645688787046⟩,
  ⟨9781065749797283007950, 9781065751102522677157⟩,
  ⟨5416279541358882997371, 5416279542709020612620⟩,
  ⟨3027314025766885955681, 3027314027161271629908⟩,
  ⟨1707366464234851443826, 1707366465672193347829⟩,
  ⟨971373940401714177337, 971373941879729755133⟩,
  ⟨557339633041957400616, 557339634557406568059⟩,
  ⟨322415536049625081604, 322415537598840509983⟩,
  ⟨188004573023369117969, 188004574603089234388⟩,
  ⟨110478031005424486742, 110478032613549973836⟩,
  ⟨65409620037134311756, 65409621673075718533⟩,
  ⟨39009723003952394982, 39009724668454384253⟩,
  ⟨23430468453115023920, 23430470147684754465⟩,
  ⟨14170364258526003955, 14170365984736552860⟩,
  ⟨8627631755036856110, 8627633513974055384⟩,
  ⟨5287308769580845962, 5287310561575441637⟩,
  ⟨3260883834597891110, 3260885659208555366⟩,
  ⟨2023585881216341330, 2023587737306273658⟩
]

private def baseRow40 : List Interval := [
  ⟨528755754771403394912297610155064691162243125264, 528755754771403394912297610155064691162243125264⟩,
  ⟨4381015245686238568613598499697350087125622698, 4381015245686238568613598499697350087125622698⟩,
  ⟨131180285579299418979856739236287692164879806, 131180285579299418979856739236287692164879807⟩,
  ⟨6732832921902900708192244560851753318904796, 6732832921902900708192244560851753318904838⟩,
  ⟨484481977142535426018028285342564514388328, 484481977142535426018028285342564514389191⟩,
  ⟨44472187909317803646202750688031346929709, 44472187909317803646202750688031346941273⟩,
  ⟨4929493269254013298473516755772199743923, 4929493269254013298473516755772199857578⟩,
  ⟨636605892251646029860837154756877129128, 636605892251646029860837154756878002882⟩,
  ⟨93404430459263172497211604742316055327, 93404430459263172497211604742321527560⟩,
  ⟨15282997203478389327047392271045752756, 15282997203478389327047392271074467028⟩,
  ⟨2749038483039080697549363313408798803, 2749038483039080697549363313537659799⟩,
  ⟨537487185032691344234053833919053163, 537487185032691344234053834421499762⟩,
  ⟨113185130159143114562771695114042672, 113185130159143114562771696837735363⟩,
  ⟨25477673523548706229047052394655955, 25477673523548706229047057651395438⟩,
  ⟨6091530793965373424816911219352757, 6091530793965373424816925595983412⟩,
  ⟨1538692956408576203678695316549487, 1538692956408576203678730846212683⟩,
  ⟨408723211332797745508542458897093, 408723211332797745508622347956013⟩,
  ⟨113715165002025364280083386412869, 113715165002025364280247857031457⟩,
  ⟨33021577992370058003011688324193, 33021577992370058003323577789819⟩,
  ⟨9977632137972267768772919410531, 9977632137972267769320901759359⟩,
  ⟨3128377217137325471902134194464, 3128377217137325472799392587441⟩,
  ⟨1015343173890905251738252269843, 1015343173890905253115491712570⟩,
  ⟨340375559422280842309934671607, 340375559422280844303522736972⟩,
  ⟨117624941090611882265241457553, 117624941090611885003127150181⟩,
  ⟨41827429290505854357105331441, 41827429290505857946025361409⟩,
  ⟨15280574015480297231174493552, 15280574015480301748109564061⟩,
  ⟨5726549064442041192735099996, 5726549064442046682036770976⟩,
  ⟨2198537165104502223222858675, 2198537165104508699141599464⟩,
  ⟨863620849115638787450936624, 863620849115646240612225352⟩,
  ⟨346708723620045401905691521, 346708723620053807750314655⟩,
  ⟨142102225429396831217175387, 142102225429406158372413903⟩,
  ⟨59402922369959667395794992, 59402922369969884239633373⟩,
  ⟨25304204905704914542379116, 25304204905715992866914128⟩,
  ⟨10974643030188120929550188, 10974643030200036569340866⟩,
  ⟨4842402484420403872556353, 4842402484433135203316407⟩,
  ⟨2172135110618220769302572, 2172135110631746709813288⟩,
  ⟨989855137589162343611732, 989855137603461542534932⟩,
  ⟨457970541692966098003527, 457970541708018205376654⟩,
  ⟨214992851707139870239394, 214992851722928417730748⟩,
  ⟨102349644872068933747601, 102349644888584085332944⟩,
  ⟨49384910023753351437944, 49384910040992546555847⟩,
  ⟨24139646153758920188125, 24139646171724629725267⟩,
  ⟨11947901405423732196478, 11947901424119494185877⟩,
  ⟨5985262473896730235154, 5985262493323801017211⟩,
  ⟨3033352310140136372138, 3033352330296365330032⟩,
  ⟨1554667672070263752240, 1554667692950639581627⟩,
  ⟨805495925718730038479, 805495947315329956071⟩,
  ⟨421739811275457077577, 421739833574944446950⟩,
  ⟨223066083645943520779, 223066106625186735581⟩,
  ⟨119148803308396437755, 119148826931255292921⟩,
  ⟨64250917595683905027, 64250941814364954807⟩,
  ⟨34968351062905943915, 34968375825016714527⟩,
  ⟨19202410369744484910, 19202435628819419536⟩,
  ⟨10636659981464585354, 10636685706581018352⟩,
  ⟨5941732571272580069, 5941758751720773155⟩,
  ⟨3346366004622968597, 3346392648015489510⟩,
  ⟨1899699898097562934, 1899727023244704959⟩,
  ⟨1086802678054025278, 1086830305841622930⟩,
  ⟨626436632686073702, 626464778310242467⟩,
  ⟨363726064496978057, 363754732956487460⟩
]

private def baseRow44 : List Interval := [
  ⟨511992328652423768084315605641734952517968682284, 511992328652423768084315605641734952517968683321⟩,
  ⟨3894797645179797473042899099726627611668905191, 3894797645179797473042899099726627611668920463⟩,
  ⟨106982886496175011501909593218939712787569253, 106982886496175011501909593218939712787734511⟩,
  ⟨5042656773603901418833314693741351420625102, 5042656773603901418833314693741351422026354⟩,
  ⟨333717165982240970277112246110787129130573, 333717165982240970277112246110787138826871⟩,
  ⟨28215515461178052330811907566785569916681, 28215515461178052330811907566785626228593⟩,
  ⟨2885113332672133737402797559427694995048, 2885113332672133737402797559427975155201⟩,
  ⟨344227486888340044388311689993633949391, 344227486888340044388311689994846888292⟩,
  ⟨46729908933612477111944771895899023657, 46729908933612477111944771900525998041⟩,
  ⟨7084503534405190850232222285453147041, 7084503534405190850232222301163495138⟩,
  ⟨1182381360562944556498406827020826792, 1182381360562944556498406874905218917⟩,
  ⟨214785275317958205861660353868663280, 214785275317958205861660485842503357⟩,
  ⟨42077572214439023126278550898623823, 42077572214439023126278881916770080⟩,
  ⟨8822530405809504134097115904608046, 8822530405809504134097875872703593⟩,
  ⟨1967259154312123684035262848082948, 1967259154312123684036868449659885⟩,
  ⟨463982421258029443080184851453904, 463982421258029443083322301275640⟩,
  ⟨115209867944164890800239687873451, 115209867944164890805937983988768⟩,
  ⟨29996480165720342239967273636858, 29996480165720342249633469225553⟩,
  ⟨8160315607163599586988854274868, 8160315607163599602378769329941⟩,
  ⟨2312305016169885893056013189490, 2312305016169885916168703720676⟩,
  ⟨680585543035447827644372104543, 680585543035447860552579461098⟩,
  ⟨207561439598910033562683115189, 207561439598910078214204165525⟩,
  ⟨65444623805389262640354903281, 65444623805389320676047871982⟩,
  ⟨21291008928806549363262748000, 21291008928806621991564408263⟩,
  ⟨7133899803934498511962213941, 7133899803934586461268803709⟩,
  ⟨2457826075496584281821351811, 2457826075496687829965329020⟩,
  ⟨869392829667020721090238651, 869392829667139783568336207⟩,
  ⟨315300131014524706114245773, 315300131014658955210672723⟩,
  ⟨117091822637629921336575950, 117091822637778906507676846⟩,
  ⟨44475179529502922252699537, 44475179529666166719237747⟩,
  ⟨17259595747367039108109480, 17259595747544097475834358⟩,
  ⟨6836486101110101461476552, 6836486101300576705749981⟩,
  ⟨2761362386489367004712350, 2761362386692898833936462⟩,
  ⟨1136393747444024659963791, 1136393747660270168924908⟩,
  ⟨476103552303458143706371, 476103552532085407032351⟩,
  ⟨202916048342526450008615, 202916048583231172001652⟩,
  ⟨87916411469345753647648, 87916411721884468470755⟩,
  ⟨38697010023454763530878, 38697010287674460390233⟩,
  ⟨17293049013848850830692, 17293049289691775508803⟩,
  ⟨7841538408071022144609, 7841538695547330164069⟩,
  ⟨3606036106242158019038, 3606036405383275308025⟩,
  ⟨1680873651546127287653, 1680873962362601135696⟩,
  ⟨793790446885518072433, 793790769345040172564⟩,
  ⟨379615207146988681759, 379615541167117311455⟩,
  ⟨183763841996124009483, 183764187430648482771⟩,
  ⟨90007127269335888849, 90007483872867319216⟩,
  ⟨44588703165276108696, 44589070545401263036⟩,
  ⟨22332788430534886470, 22333166020983215779⟩,
  ⟨11305188564703406059, 11305575654986357279⟩,
  ⟨5782059894559189227, 5782455726223038687⟩,
  ⟨2986866259032463040, 2987270161520128102⟩,
  ⟨1557899434155653872, 1558310948450054233⟩,
  ⟨820192277091496810, 820611218038547621⟩,
  ⟨435715587394509758, 436142023035006330⟩,
  ⟨233476777115581615, 233910938791269876⟩,
  ⟨126140931224308618, 126583092887168006⟩
]

private def baseRow48 : List Interval := [
  ⟨497035198480753194896450410655613225729459441107, 497035198480753194896450410655613225729475796086⟩,
  ⟨3495815386688253049719482977936440506056326956, 3495815386688253049719482977936440506160507876⟩,
  ⟨88704585449140811572653163087931315064327951, 88704585449140811572653163087931315633683806⟩,
  ⟨3865884976598205656804514276151198018146291, 3865884976598205656804514276151200729783720⟩,
  ⟨236835604094941815677840099212127305656978, 236835604094941815677840099212138700291830⟩,
  ⟨18560591919619512929933040603718822147100, 18560591919619512929933040603761494978663⟩,
  ⟨1761427205943390603676788948446068430062, 1761427205943390603676788948589687976636⟩,
  ⟨195300132193387461021793968958496627085, 195300132193387461021793969395990960681⟩,
  ⟨24669119430311987249685960260898614252, 24669119430311987249685961474586840339⟩,
  ⟨3484201985609215271037538497281778779, 3484201985609215271037541580413416413⟩,
  ⟨542382830108819978957079948399824878, 542382830108819978957087155762413978⟩,
  ⟨92005114699068672868060232682045600, 92005114699068672868075808393173471⟩,
  ⟨16850285699985795812565574979078030, 16850285699985795812596827574470358⟩,
  ⟨3306545324498246835446966552373716, 3306545324498246835505433005757390⟩,
  ⟨690763071889277487091866747593750, 690763071889277487194266622559386⟩,
  ⟨152792873063207420779777493189706, 152792873063207420948377651756358⟩,
  ⟨35617206402621023486608493842286, 35617206402621023748670032124120⟩,
  ⟨8714267101542377780140640724831, 8714267101542378166326990197490⟩,
  ⟨2229807666106491837963810260603, 2229807666106492379895508749795⟩,
  ⟨594843995328803918880865296304, 594843995328804646306585090793⟩,
  ⟨164977391560851101175389443018, 164977391560852039366352043943⟩,
  ⟨47451224809950285474814252236, 47451224809951453384287475235⟩,
  ⟨14122075441450035147099476446, 14122075441451444646892631199⟩,
  ⟨4340094978393674780956544975, 4340094978395330994357244738⟩,
  ⟨1374843778528865619136214825, 1374843778530768117444107461⟩,
  ⟨448163431893560680455473774, 448163431895705158241344701⟩,
  ⟨150102119062866800498161951, 150102119065246806622450401⟩,
  ⟨51582020751360325157874731, 51582020753968690453107466⟩,
  ⟨18164096984454549289994268, 18164096987284295339915100⟩,
  ⟨6546657346659570442439360, 6546657349704272671375221⟩,
  ⟨2412354222763311781390395, 2412354226017071400724109⟩,
  ⟨907900877216838907392661, 907900880674128297626197⟩,
  ⟨348660926805456256891984, 348660930461091304711699⟩,
  ⟨136507190506758621533935, 136507194356116071908977⟩,
  ⟨54442834649758986855411, 54442838689159139207712⟩,
  ⟨22101802845021077420260, 22101807072046846593759⟩,
  ⟨9126545725793854433630, 9126550139315254129650⟩,
  ⟨3830771343126820418873, 3830775942957007111423⟩,
  ⟨1633405466547591818293, 1633410252867869800469⟩,
  ⟨707086825581512629930, 707091798379349923816⟩,
  ⟨310584615432516674515, 310589774111700948532⟩,
  ⟨138352194594640645716, 138357537711603995978⟩,
  ⟨62470101867599715343, 62475626809034049794⟩,
  ⟨28577727289339918095, 28583429779703969814⟩,
  ⟨13238649977081927738, 13244523558559316990⟩,
  ⟨6207332945553915636, 6213368805071593557⟩,
  ⟨2944213823703990226, 2950401336463232024⟩,
  ⟨1411663966019734180, 1417992031828025738⟩,
  ⟨683511697297309429, 689970527286301116⟩,
  ⟨333646568652919325, 340229295462531015⟩,
  ⟨163684812756783263, 170388322342029184⟩,
  ⟨80245262427751050, 87069962718946519⟩
]

private def baseRow52 : List Interval := [
  ⟨483568937742392729686196857505389658919589899407, 483568937742392729686196857505389658945680297764⟩,
  ⟨3163263572926818889619915983885377595651449258, 3163263572926818889619915983885377702554249143⟩,
  ⟨74589578226845105178386091205132676067650349, 74589578226845105178386091205133070162237858⟩,
  ⟨3023055703044575296719066761099555894582112, 3023055703044575296719066761100872194268219⟩,
  ⟨172405268242780869723331180570434671094226, 172405268242780869723331180574442139895245⟩,
  ⟨12591491613270636547628942315709984420489, 12591491613270636547628942326889985981906⟩,
  ⟨1114846968639384641982535746054242432076, 1114846968639384641982535774769857809192⟩,
  ⟨115451340180058592406315065653472328091, 115451340180058592406315133849670876110⟩,
  ⟨13635438295431757143618535971050282014, 13635438295431757143618686316880497049⟩,
  ⟨1802606755892902456002610926578888751, 1802606755892902456002919770262602997⟩,
  ⟨262928667286356352505240299426163364, 262928667286356352505833590894118248⟩,
  ⟨41832984431621068102357432701358626, 41832984431621068103427017172787049⟩,
  ⟨7193128547478264732788141328427824, 7193128547478264734604121159697106⟩,
  ⟨1326495716811439694134025533502759, 1326495716811439697048124940748884⟩,
  ⟨260667557312110923390662953092677, 260667557312110927826509788395753⟩,
  ⟨54285263392880426865240039339336, 54285263392880433294356961620535⟩,
  ⟨11924585403336094365032443695790, 11924585403336103271323412582293⟩,
  ⟨2751642067655773901853203579939, 2751642067655785740993989402999⟩,
  ⟨664613210358024081399756131045, 664613210358039243317795450492⟩,
  ⟨167493571157685370457728654127, 167493571157704152316711509085⟩,
  ⟨43919408834693040162543636627, 43919408834715634342068749754⟩,
  ⟨11952281232277043783662041220, 11952281232303541443729523280⟩,
  ⟨3368206590521951052020569591, 3368206590552358312531651370⟩,
  ⟨980874000122339492581030902, 980874000156600955720913306⟩,
  ⟨294638779291825576637372131, 294638779329849230065330947⟩,
  ⟨91137349538257793995699516, 91137349579936174478739842⟩,
  ⟨28984342777665555521587206, 28984342822890067661408746⟩,
  ⟨9464060855329119757346716, 9464060903997010493446337⟩,
  ⟨3168650326326272359222950, 3168650378342177649643369⟩,
  ⟨1086509174554711686586029, 1086509229830086375911864⟩,
  ⟨381130318124830831457014, 381130376578388252495631⟩,
  ⟨136630746501409938338887, 136630808062010600684238⟩,
  ⟨50008474717152358447136, 50008539328242598270841⟩,
  ⟨18671223606114333124920, 18671291229142793426790⟩,
  ⟨7105182411054290454756, 7105253025326942429549⟩,
  ⟨2753676160631016842952, 2753749758802454178421⟩,
  ⟨1086092175166493876947, 1086168755800841685784⟩,
  ⟨435644383292253848165, 435723943024276679065⟩,
  ⟨177585916646475901550, 177668443642496438871⟩,
  ⟨73516116755756429017, 73601585228212310066⟩,
  ⟨30880006649965031143, 30968370988542309042⟩,
  ⟨13145289805860602786, 13236477816172836095⟩,
  ⟨5659021214693018513, 5752928557277848834⟩,
  ⟨2453689348592950035, 2550179438817885038⟩,
  ⟨1062001269004701343, 1160914458330410986⟩,
  ⟨449475855327107481, 550648207497080380⟩,
  ⟨176083511082403051, 279370683832453884⟩,
  ⟨52353241851679980, 157651727105787579⟩
]

private def baseRow56 : List Interval := [
  ⟨471351501102502589238470357181215111111672826279, 471351501102502589238470357181215123202609494677⟩,
  ⟨2882366564656348067844340323851460591794830007, 2882366564656348067844340323851497382750862063⟩,
  ⟨63482535904639046048301278010590289615647281, 63482535904639046048301278010693429343408116⟩,
  ⟨2404639643218698157135991864662621282615389, 2404639643218698157135991864930106126930557⟩,
  ⟨128280213679109828772228983739772548536632, 128280213679109828772228984383924340253126⟩,
  ⟨8772072633367615408018217476210444052822, 8772072633367615408018218921657102985203⟩,
  ⟨727906739335455561747479987700236371096, 727906739335455561747483019941830042366⟩,
  ⟨70715345848975174225935009014548558035, 70715345848975174225940974406513499629⟩,
  ⟨7842444466399279426957378759194129838, 7842444466399279426968418546283914135⟩,
  ⟨974443974864101835349138700105281850, 974443974864101835368416235221709423⟩,
  ⟨133710185534808020623459241895679253, 133710185534808020655318994701251097⟩,
  ⟨20031059576721084044304302149343080, 20031059576721084094294906652818884⟩,
  ⟨3245934555936985846127223881202000, 3245934555936985920837441011285537⟩,
  ⟨564590368374589904835986169206530, 564590368374590011532479112721225⟩,
  ⟨104732061100340637520853567304326, 104732061100340783629395087662903⟩,
  ⟨20605814915196185588252157341957, 20605814915196378106908810240274⟩,
  ⟨4279641519064972320350720470351, 4279641519065217276328525098735⟩,
  ⟨934425299063143657743780744937, 934425299063445710088788910101⟩,
  ⟨213714460396673498385274390938, 213714460397035750717176818998⟩,
  ⟨51037670850398002033880327853, 51037670850822037076552737199⟩,
  ⟨12690666227276002453502679960, 12690666227762100342351700433⟩,
  ⟨3277281103020508362755996880, 3277281103567976837901976070⟩,
  ⟨876978210104421546567776991, 876978210711954614278124126⟩,
  ⟨242669669596258185405615942, 242669670262250484450961347⟩,
  ⟨69307844348412442237373601, 69307845071184158671241864⟩,
  ⟨20396251039858242982157381, 20396251817781012292089104⟩,
  ⟨6175094518439633030949116, 6175095349986196036033611⟩,
  ⟨1920623629476536206645777, 1920624513235126586881903⟩,
  ⟨612880558224021800027762, 612881492916263263188332⟩,
  ⟨200409213542762246678383, 200410198063360013827482⟩,
  ⟨67077951674185696150474, 67078985143073698694998⟩,
  ⟨22956594884448791129799, 22957676682843219815831⟩,
  ⟨8025497406863604631775, 8026627169023694662431⟩,
  ⟨2863237828681551569465, 2864415380098657849569⟩,
  ⟨1041426571392806188044, 1042651828081406218656⟩,
  ⟨385709779366943862339, 386982634924447448889⟩,
  ⟨145185568685358360866, 146505788452321519324⟩,
  ⟨55339115108498033401, 56706239023959644784⟩,
  ⟨21172725583418522277, 22585971884560014745⟩,
  ⟨7956346756232364264, 9414520105435013050⟩,
  ⟨2749506187164959032, 4250940172725601748⟩,
  ⟨661529690312371197, 2204112721786347279⟩,
  ⟨-196198245456232050, 1385125175412538570⟩,
  ⟨-558242846244184579, 1059381290557737321⟩
]

private def baseRow60 : List Interval := [
  ⟨460193439780945835560583031815396682666404076117, 460193439780945835560583031815399174850700414915⟩,
  ⟨2642359910115021000894270265276603115199930195, 2642359910115021000894270265282679427958694956⟩,
  ⟨54599298230044777386320359057609572223575129, 54599298230044777386320359071461590308296394⟩,
  ⟨1941310312690971687422421234913433814308388, 1941310312690971687422421264524564118710492⟩,
  ⟨97284344642722599093164181460478694953718, 97284344642722599093164240981221633978029⟩,
  ⟨6254342417228911190511370915045384856878, 6254342417228911190511483718493683688664⟩,
  ⟨488335957024028942084610156930355993169, 488335957024028942084812259355619418733⟩,
  ⟨44677422150000156531579195353388931287, 44677422150000156531922414720137338687⟩,
  ⟨4670051376400772858693416866951294128, 4670051376400772859247397946484206534⟩,
  ⟨547370442329822903215174756320400324, 547370442329822904067372291143818940⟩,
  ⟨70907925151147579914433895688035143, 70907925151147581167411882582428782⟩,
  ⟨10036541133734512841041126926130457, 10036541133734514607004380345361204⟩,
  ⟨1537821830898949085015144313652311, 1537821830898951478193186756167742⟩,
  ⟨253112872687206158400348442956657, 253112872687209286519203611974262⟩,
  ⟨44462663818087849673352767915870, 44462663818091806054099662726735⟩,
  ⟨8289980462576433428565914468500, 8289980462581291129574116992923⟩,
  ⟨1632767068015218324454502906739, 1632767068021027241863293421996⟩,
  ⟨338308098769360774071704631211, 338308098776147906030899025773⟩,
  ⟨73475628152873878995039394613, 73475628160646265799019846790⟩,
  ⟨16673449384221090569302626839, 16673449392970452588133727162⟩,
  ⟨3942040236930034885734965839, 3942040246637945994045235765⟩,
  ⟨968551148505360626374385953, 968551159147924801679230888⟩,
  ⟨246736682393209846050765909, 246736693944580048790515629⟩,
  ⟨65036037780202760676104105, 65036050214763383717087006⟩,
  ⟨17703786693209706707212031, 17703799986678481395419230⟩,
  ⟨4968494658650385271822654, 4968508788600512503300492⟩,
  ⟨1435316974264003124428622, 1435331920549655500561961⟩,
  ⟨426193593380210630312554, 426209338705299904949682⟩,
  ⟨129902266691186646989129, 129918797234884998788023⟩,
  ⟨40589571429746971596926, 40606877216320787443041⟩,
  ⟨12983994434992619467568, 13002069132775902091184⟩,
  ⟨4244615647484640884580, 4263455685333971082858⟩,
  ⟨1413650343813378927073, 1433253493770471766475⟩,
  ⟨476205153856801824980, 496568868356643992047⟩,
  ⟨158957213294746500825, 180076952778127766385⟩,
  ⟨49333775426638290733, 71201412098532798071⟩,
  ⟨10488391855455822224, 33090712473485618882⟩,
  ⟨-3608922892937875790, 19708545296022145127⟩,
  ⟨-9000966847933396897, 15005232310147221959⟩,
  ⟨-11176979340690154405, 13485345959875926117⟩
]

private def baseRow64 : List Interval := [
  ⟨449943927972959899057173276387734984610130858817, 449943927972959899057173276388022859418127216976⟩,
  ⟨2435227696034834059988341210807227515701539709, 2435227696034834059988341211397265102680531184⟩,
  ⟨47393234013425334615369697763557143539693982, 47393234013425334615369698906294358934922237⟩,
  ⟨1587790322217508642581024826636750498793895, 1587790322217508642581026922780610154393615⟩,
  ⟨75022951078727528130356911286072498097456, 75022951078727528130360561493706739544301⟩,
  ⟨4550930286969523092827822632713624343856, 4550930286969523092833871283916422390538⟩,
  ⟨335528002838264809072725943982627162572, 335528002838264809082286578478269760275⟩,
  ⟨29007844138905146702052045701970922424, 29007844138905146716502249796788296447⟩,
  ⟨2867408815284327612567528699436436721, 2867408815284327633505198895748823844⟩,
  ⟨318059814076731055837401588965753627, 318059814076731084998121616821210610⟩,
  ⟨39020702774672466700103778508523015, 39020702774672505844859201305813513⟩,
  ⟨5234370371452153087882637822760991, 5234370371452203878495187807926975⟩,
  ⟨760619168276329090784604508185530, 760619168276392974443990596249520⟩,
  ⟨118809340016982786561963809803944, 118809340017060909211450129667137⟩,
  ⟨19819587608902277356654760676133, 19819587608995438960527966706657⟩,
  ⟨3511531719850125132916191807461, 3511531719958780204549475669315⟩,
  ⟨657636684492918198834343228516, 657636684617215324087428706301⟩,
  ⟨129646672594055830941634447978, 129646672733902890838283177825⟩,
  ⟨26806604048373788596248123356, 26806604203512717029373725841⟩,
  ⟨5794684550703352916882041086, 5794684720779785854783272504⟩,
  ⟨1305815280531750927161501748, 1305815465149851219981788537⟩,
  ⟨305973894120193454959093801, 305974092879427405453141656⟩,
  ⟨74376483513276504536916725, 74376696029788008871885934⟩,
  ⟨18716671696572735353427819, 18716897615176919315277028⟩,
  ⟨4866718296261662467772196, 4866957299088915789038187⟩,
  ⟨1305242919223234027894968, 1305494734227873634770621⟩,
  ⟨360449705159632856260072, 360714113851910987743363⟩,
  ⟨102292172135533497261862, 102569013183841534863998⟩,
  ⟨29738552038336708618014, 30027717216384433175578⟩,
  ⟨8792179962326123298750, 9093601081457264353672⟩,
  ⟨2584755496405179231211, 2898383842811089618179⟩,
  ⟨697858559857691993753, 1023640079139866121619⟩,
  ⟨106800893616606593775, 444650205778963520815⟩,
  ⟨-84071777482759847480, 265703465643053633404⟩,
  ⟨-150753231998671735520, 210727049794387041864⟩,
  ⟨-175880520406210481776, 196988329804451893642⟩
]

private def baseRow68 : List Interval := [
  ⟨440481100454563323517869935977947430692527420969, 440481100454563323517869935999486662213674960283⟩,
  ⟨2254885961040409832792919949718528469620780783, 2254885961040409832792919988105859815878117660⟩,
  ⟨41474342237882625386265468780959454848304678, 41474342237882625386265533964757221149397314⟩,
  ⟨1313690995457201514526922422189994178561151, 1313690995457201514527028103813684975993178⟩,
  ⟨58719233980138688354204340343814854761669, 58719233980138688354368287449809725864675⟩,
  ⟨3371713765002834157232805199018341295551, 3371713765002834157476709013585718982658⟩,
  ⟨235467860620817936008829734303316277685, 235467860620817936357604841890321812648⟩,
  ⟨19295719321500984632764105485369655749, 19295719321500985113298944773743648138⟩,
  ⟨1809116913307905586352468756479210001, 1809116913307906225847661187025895970⟩,
  ⟨190459557873665361874046612103871385, 190459557873666186014750661731605417⟩,
  ⟨22191518526062284371341508567935880, 22191518526063315632705266319757550⟩,
  ⟨2828982919732346278769262621567408, 2828982919733602641403400986152460⟩,
  ⟨390910843666156915459368994125036, 390910843667651176751725818750143⟩,
  ⟨58099279834226976051941013444856, 58099279835966711107628851242256⟩,
  ⟨9227500749137427956706032782025, 9227500751125519766650607648548⟩,
  ⟨1557433284682251307015670807847, 1557433286917809385711592601281⟩,
  ⟨278016694244961974566727669084, 278016696724404742049586893628⟩,
  ⟨52271075117745868900463730783, 52271077835838875278797454089⟩,
  ⟨10313236960440717622808393929, 10313239911147426870771803449⟩,
  ⟨2128475942402529466575333827, 2128479119491417480023725576⟩,
  ⟨458176937929254317777099558, 458180335360603427752055848⟩,
  ⟨102604553903345402463859199, 102608166066564126960818761⟩,
  ⟨23847673598386940399619377, 23851495474989537068567271⟩,
  ⟨5739735732284365910933289, 5743763028042821362635680⟩,
  ⟨1426900089610935635412166, 1431129333981696048046623⟩,
  ⟨364820807725579451089126, 369249385620501848795937⟩,
  ⟨94815315824863090328687, 99441392601590194172562⟩,
  ⟨24038706232565837873087, 28861029612757435710749⟩,
  ⟨4884921267995868697891, 9902516390294673235455⟩,
  ⟨-476876650370697142188, 4734919461852371416846⟩,
  ⟨-2082566553025531961751, 3321864997779529199841⟩,
  ⟨-2603961647738479823619, 2990658556330900382665⟩
]

private def baseRow72 : List Interval := [
  ⟨431705206619081131271646094930134837233055567354, 431705206619081131271646096082999781495099841106⟩,
  ⟨2096639232839466988415759108048039329532395284, 2096639232839466988415760940952542432640793998⟩,
  ⟨36558642272735260939588684401447564513249033, 36558642272735260939591480384741919746971204⟩,
  ⟨1098121766403501995292048448322789405280914, 1098121766403501995296148976527500349379848⟩,
  ⟨46569812323479563305483639384953381114596, 46569812323479563311277486944323838831333⟩,
  ⟨2538570630353210360057453866233272266958, 2538570630353210367961788620650730526159⟩,
  ⟨168400038101692826614061106608858459351, 168400038101692837049770905888902837482⟩,
  ⟨13116071924326830984365688607231837387, 13116071924326844349133611084930849576⟩,
  ⟨1169502772134346294871360926009918809, 1169502772134362938209381011861436241⟩,
  ⟨117161837192969799284886160292689917, 117161837192990003427075186251518769⟩,
  ⟨12997882290530085882010309215889257, 12997882290554055193697457299857900⟩,
  ⟨1578582654347283600314418667449627, 1578582654375143343770585578579033⟩,
  ⟨207927012363688363200810143112122, 207927012395491790657852314524247⟩,
  ⟨29474080826038531728134723854017, 29474080861779846572086162499595⟩,
  ⟨4467096692553047477767646968978, 4467096732183106942154362659245⟩,
  ⟨719868464788920374203593738064, 719868508230723286106256799339⟩,
  ⟨122756065124214363586070413556, 122756112286056313233813511730⟩,
  ⟨22058854340032269908284155756, 22058905125374056523558652358⟩,
  ⟨4161797119382704041932433306, 4161851433562537498195933704⟩,
  ⟨821715678212514387986929834, 821773432808280030444398082⟩,
  ⟨169282163230759102516410222, 169343279002003272712336145⟩,
  ⟨36277289868892244914092483, 36341698868450052845302606⟩,
  ⟨8051839797224124456694592, 8119486711441522102929911⟩,
  ⟨1830416378537263486464392, 1901258749635394988158639⟩,
  ⟨408235244895072908055435, 482242150148950730468598⟩,
  ⟨71200532503064311553392, 148349534387462998370965⟩,
  ⟨-12341519418626457956098, 67931037612357199861537⟩,
  ⟨-34324040869693634544844, 49051786080321217649930⟩
]

private def baseRow76 : List Interval := [
  ⟨423533655624106384355202704160466627841555480764, 423533655624106384355202751616809728861669794871⟩,
  ⟨1956809653668283391586260424705097324893137578, 1956809653668283391586329124436998013890144729⟩,
  ⟨32435588198578819189591757238271289338771932, 32435588198578819189687771468557660972605196⟩,
  ⟨926413456811220559690068505807945304044789, 926413456811220559819878039896240705090590⟩,
  ⟨37374635245751705762219188458589896286571, 37374635245751705932347043541307100875086⟩,
  ⟨1939106060241055515811011736433898886305, 1939106060241055732424287492207093629744⟩,
  ⟨122497117570710097058928537389404388082, 122497117570710365599618590347273203612⟩,
  ⟨9090618912439329090063006111010249952, 9090618912439653990026347847115308959⟩,
  ⟨772736313500429911443240504127975265, 772736313500814429621421292134549712⟩,
  ⟨73839569988081351481079568563713108, 73839569988527546355426308449487046⟩,
  ⟨7817684520457076347322250757216455, 7817684520965900516416511984448051⟩,
  ⟨906570571257604120657403895577825, 906570571829087503774897650051542⟩,
  ⟨114076551104088582998232418143810, 114076551737566680214659033623123⟩,
  ⟨15455939091235433221711865754257, 15455939785580512979832392417851⟩,
  ⟨2240085226993326992806740076832, 2240085980817196782607928088049⟩,
  ⟨345371451628851105113247820698, 345372263441387634766041724121⟩,
  ⟨56373415771012000724169221854, 56374284093454404310617107739⟩,
  ⟨9700646848918085397486747847, 9701570290638334181274969344⟩,
  ⟨1753081411857562448328786478, 1754058721960372124968791217⟩,
  ⟨331358770950625941696884900, 332388872656682834611953101⟩,
  ⟨65029606786657130830788229, 66111616431083322458156709⟩,
  ⟨12924073226256998810838191, 14057300732173096313625297⟩,
  ⟨2290476611084503500952688, 3474403005786272493531900⟩,
  ⟨22602781640723999919360, 1256832840134708395637011⟩
]

private def baseRow80 : List Interval := [
  ⟨415897362259432724573461420913177137149103457651, 415897362259432724573463008619820995053817571665⟩,
  ⟨1832478222179912672417436172703285558322371489, 1832478222179912672419564911256948148274084001⟩,
  ⟨28946548255685053672052921988006426925998104, 28946548255685053674823935278218334039334948⟩,
  ⟨788068654338289666922237990706042211297779, 788068654338289670431301323213413179479401⟩,
  ⟨30317603970875485228826947563213614835516, 30317603970875489560770077534503238101442⟩,
  ⟨1500644197748834851585910806110893085829, 1500644197748840076029313894024105517156⟩,
  ⟨90483519206520407458408206042670272107, 90483519206526576311687191893769097695⟩,
  ⟨6412346910851953482518789709812115373, 6412346910859100404500429575921515897⟩,
  ⟨520771934932849922673367416691263453, 520771934940991576993187133237697409⟩,
  ⟨47567405063904342851721019730649619, 47567405073042992169773594040773089⟩,
  ⟨4816277865849929105285531836278575, 4816277875976759578970611068946510⟩,
  ⟨534385026383110063103720491079377, 534385037481684329324501413400201⟩,
  ⟨64368187685731954497403291258768, 64368199735106178007316764959336⟩,
  ⟨8352027388214853190114658643140, 8352040365462121148486280537177⟩,
  ⟨1159783468103152683810817420574, 1159797350188806818553661251520⟩,
  ⟨171393320231651137697521596856, 171408085326396069998311459958⟩,
  ⟨26821097195763964481425039171, 26836725562172875026153480762⟩,
  ⟨4421042194282276256771103734, 4437516752733725968622014419⟩,
  ⟨759764835633166013112154948, 777071446845126570180371007⟩,
  ⟨130581735342330278755078970, 148709176298889583562378226⟩
]

private def baseRow84 : List Interval := [
  ⟨408738006703233801922618982421732092678460028183, 408738006703233801922664079358791873159157005723⟩,
  ⟨1721300671311516442596282365135316573373498432, 1721300671311516442653101752767844089293143083⟩,
  ⟨25970267168885359061804019533162002145297079, 25970267168885359131669571824568634819506863⟩,
  ⟨675446581911365463436908915426829353131578, 675446581911365547442740283930108593667742⟩,
  ⟨24832799679410743817764812872486219599399, 24832799679410842789943475489716269580213⟩,
  ⟨1175148682053140205269153749281469247270, 1175148682053254691924159951236229243387⟩,
  ⟨67773309830254783336872883394804975456, 67773309830385071231743242386093168691⟩,
  ⟨4595932874993889303403588571460516788, 4595932875140040634733783847469386520⟩,
  ⟨357326809873536523263185629183500511, 357326810035437428985719155529419821⟩,
  ⟨31259482946743755055621746000145637, 31259483124155916027737348291562100⟩,
  ⟨3032698464043838183061811625502245, 3032698656652285788657724721063978⟩,
  ⟨322556595691450894078624259691649, 322556803144443023560560973365853⟩,
  ⟨37259915788392565690811252832843, 37260137728015174482416164989234⟩,
  ⟨4638272048795123518237300398882, 4638508132977564701275801472364⟩,
  ⟨618087407796850452844745913040, 618337325304955539463591704739⟩,
  ⟨87594967096615119131567891154, 87858446893508793415457148222⟩
]

private def baseRow88 : List Interval := [
  ⟨402005948667473082254931446331536840386004166756, 402005948667473082256058009637011801073437107074⟩,
  ⟨1621374126077407608619271026581393426605186866, 1621374126077407609969962981247238023624807010⟩,
  ⟨23412844817897978570955287507754934976224413, 23412844817897980158911752144044875240641440⟩,
  ⟨582899777979594387113126366582680178136370, 582899777979596221230513234397849340215164⟩,
  ⟨20520818405488567124073738418149438433018, 20520818405490652276472691311776638955948⟩,
  ⟨930232992224368250201715056289742139587, 930232992226705812208046115573383220739⟩,
  ⟨51411533954903260111588974198487686287, 51411533957491815857609373774148101895⟩,
  ⟨3342374294501684425533890150719147063, 3342374297337799128138778734956113949⟩,
  ⟨249232100864386508722055673129635012, 249232103943338335093346438981443779⟩,
  ⟨20919625615420051691051165314481565, 20919628931826628738791498419889230⟩,
  ⟨1948094801072308074612176789059475, 1948098349384697720704239062341997⟩,
  ⟨198959922738037730219660603200203, 198963697604444255987007244364727⟩
]

private def baseRow92 : List Interval := [
  ⟨395658618153777326790159528152395244653439857556, 395658618153777326815638220010775477674386618718⟩,
  ⟨1531138992433063516065447087154519189897755121, 1531138992433063545450840823715048355390689009⟩,
  ⟨21200701095977573168788956405184339200765196, 21200701095977606542933133574733429541375195⟩,
  ⟨506195598549442521929440988068366201889583, 506195598549479912366148340300632891176327⟩,
  ⟨17095235375222676625907254741780136847000, 17095235375264066771444445115098663864497⟩,
  ⟨743665093371253160035798567506853320834, 743665093416593847124373459995070508467⟩,
  ⟨39455698949812148444485639480550543118, 39455698999032812656990391382964592054⟩,
  ⟨2463370198946050642154214091034093552, 2463370251964528077640843333045036108⟩
]

private def baseRow96 : List Interval := [
  ⟨389659258703462115350396059909859696515653834388, 389659258703462115884613084144098643125900155569⟩,
  ⟨1449305724364042060011365456802102781141454685, 1449305724364042658137225383490607670457806654⟩,
  ⟨19275554909356273015839753564231988725651138, 19275554909356934876016550089271912268312563⟩,
  ⟨442121288182816588603892191661571842081935, 442121288183541484879565260378893609702765⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads96 : differenceHeads 4 baseRow96 = base100.drop 96 := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads92 : differenceHeads 8 baseRow92 = base100.drop 92 := by
  have ha : advanceDifference 4 baseRow92 = baseRow96 := by decide +kernel
  have hb : differenceHeads 4 baseRow92 = [
  ⟨395658618153777326790159528152395244653439857556, 395658618153777326815638220010775477674386618718⟩,
  ⟨394127479161344263244708687328680196298049168547, 394127479161344263299572772923620958484488863597⟩,
  ⟨392617540870007177272426635461370332281859244734, 392617540870007177390050258970041172724132483671⟩,
  ⟨391128297084167519393401006402125351971978909790, 391128297084167519644548748709048052027115589357⟩
] := by decide +kernel
  rw [show 8=4+4 by decide, differenceHeads_split,hb,ha,heads96]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads88 : differenceHeads 12 baseRow88 = base100.drop 88 := by
  have ha : advanceDifference 4 baseRow88 = baseRow92 := by decide +kernel
  have hb : differenceHeads 4 baseRow88 = [
  ⟨402005948667473082254931446331536840386004166756, 402005948667473082256058009637011801073437107074⟩,
  ⟨400384574541395674644961483350289602362379359746, 400384574541395674647438738610430407646831920208⟩,
  ⟨398786613260136165013562475656550119273730777149, 398786613260136165018978379335993059095467374782⟩,
  ⟨397211481923916573764513192737083993270718203801, 397211481923916573776289818687333172739165334426⟩
] := by decide +kernel
  rw [show 12=4+8 by decide, differenceHeads_split,hb,ha,heads92]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads84 : differenceHeads 16 baseRow84 = base100.drop 84 := by
  have ha : advanceDifference 4 baseRow84 = baseRow88 := by decide +kernel
  have hb : differenceHeads 4 baseRow84 = [
  ⟨408738006703233801922618982421732092678460028183, 408738006703233801922664079358791873159157005723⟩,
  ⟨407016706031922285479965880668964248589166885100, 407016706031922285480067796993656556585783507291⟩,
  ⟨405321375627779654396374582935729566502019039096, 405321375627779654396603184200345808647229515722⟩,
  ⟨403651340044223997306297646481744116308422822429, 403651340044223997306806804069944202514141899438⟩
] := by decide +kernel
  rw [show 16=4+12 by decide, differenceHeads_split,hb,ha,heads88]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads80 : differenceHeads 20 baseRow80 = base100.drop 80 := by
  have ha : advanceDifference 4 baseRow80 = baseRow84 := by decide +kernel
  have hb : differenceHeads 4 baseRow80 = [
  ⟨415897362259432724573461420913177137149103457651, 415897362259432724573463008619820995053817571665⟩,
  ⟨414064884037252811901041856001920189000829373650, 414064884037252811901045572447117709495495200176⟩,
  ⟨412261352363328584282294344012651247279481287753, 412261352363328584282302960209692642271212163635⟩,
  ⟨410485979169005703427548453644047098571879720559, 410485979169005703427568249669555087338757164263⟩
] := by decide +kernel
  rw [show 20=4+16 by decide, differenceHeads_split,hb,ha,heads84]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads76 : differenceHeads 24 baseRow76 = base100.drop 76 := by
  have ha : advanceDifference 4 baseRow76 = baseRow80 := by decide +kernel
  have hb : differenceHeads 4 baseRow76 = [
  ⟨423533655624106384355202704160466627841555480764, 423533655624106384355202751616809728861669794871⟩,
  ⟨421576845970438100963616375036029629827665336035, 421576845970438100963616491192104631536776657293⟩,
  ⟨419652471904968396391219637668830903103113963238, 419652471904968396391219918538868091872856124911⟩,
  ⟨417759607014240459417452672180830551427196271783, 417759607014240459417453343588594301924604152936⟩
] := by decide +kernel
  rw [show 24=4+20 by decide, differenceHeads_split,hb,ha,heads80]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads72 : differenceHeads 28 baseRow72 = base100.drop 72 := by
  have ha : advanceDifference 4 baseRow72 = baseRow76 := by decide +kernel
  have hb : differenceHeads 4 baseRow72 = [
  ⟨431705206619081131271646094930134837233055567354, 431705206619081131271646096082999781495099841106⟩,
  ⟨429608567386241664283230333989182294800414773356, 429608567386241664283230336974951742165567445822⟩,
  ⟨427548486795674932555754161732631199932287228391, 427548486795674932555754169347288444755782021742⟩,
  ⟨425523866725614532587222282011505025128323552611, 425523866725614532587222301151561566476338287952⟩
] := by decide +kernel
  rw [show 28=4+24 by decide, differenceHeads_split,hb,ha,heads76]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads68 : differenceHeads 32 baseRow68 = base100.drop 68 := by
  have ha : advanceDifference 4 baseRow68 = baseRow72 := by decide +kernel
  have hb : differenceHeads 4 baseRow68 = [
  ⟨440481100454563323517869935977947430692527420969, 440481100454563323517869935999486662213674960283⟩,
  ⟨438226214493522913685077015989841570876649303309, 438226214493522913685077016049768133744054179500⟩,
  ⟨436012802874720386477670361470516670515619490327, 436012802874720386477670361634014362495582796031⟩,
  ⟨433839551907160284694135445391868915924461988845, 433839551907160284694135445829803158474082248725⟩
] := by decide +kernel
  rw [show 32=4+28 by decide, differenceHeads_split,hb,ha,heads72]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads64 : differenceHeads 36 baseRow64 = base100.drop 64 := by
  have ha : advanceDifference 4 baseRow64 = baseRow68 := by decide +kernel
  have hb : differenceHeads 4 baseRow64 = [
  ⟨449943927972959899057173276387734984610130858817, 449943927972959899057173276388022859418127216976⟩,
  ⟨447508700276925064997184935176337719507450327633, 447508700276925064997184935177215631902425677267⟩,
  ⟨445120865814903656271811963662704011548309490431, 445120865814903656271811963665314698745659059795⟩,
  ⟨442778836796573455372411780819911080122553953596, 442778836796573455372411780827493423197328570665⟩
] := by decide +kernel
  rw [show 36=4+32 by decide, differenceHeads_split,hb,ha,heads68]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads60 : differenceHeads 40 baseRow60 = base100.drop 60 := by
  have ha : advanceDifference 4 baseRow60 = baseRow64 := by decide +kernel
  have hb : differenceHeads 4 baseRow60 = [
  ⟨460193439780945835560583031815396682666404076117, 460193439780945835560583031815399174850700414915⟩,
  ⟨457551079870830814559688761550114003238445381161, 457551079870830814559688761550122571735500484720⟩,
  ⟨454963319258945838336180811643888933382710261334, 454963319258945838336180811643917430210608850919⟩,
  ⟨452428216634978215918371759675456948535080006144, 452428216634978215918371759675548836842211205124⟩
] := by decide +kernel
  rw [show 40=4+36 by decide, differenceHeads_split,hb,ha,heads64]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads56 : differenceHeads 44 baseRow56 = base100.drop 56 := by
  have ha : advanceDifference 4 baseRow56 = baseRow60 := by decide +kernel
  have hb : differenceHeads 4 baseRow56 = [
  ⟨471351501102502589238470357181215111111672826279, 471351501102502589238470357181215123202609494677⟩,
  ⟨468469134537846241170626016857363613728921964216, 468469134537846241170626016857363662610814664670⟩,
  ⟨465650250509094532148829977811522706635786749434, 465650250509094532148829977811522895448363242779⟩,
  ⟨462892444376604243474925104051827459726140251376, 462892444376604243474925104051828159093972613615⟩
] := by decide +kernel
  rw [show 44=4+40 by decide, differenceHeads_split,hb,ha,heads60]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads52 : differenceHeads 48 baseRow52 = base100.drop 52 := by
  have ha : advanceDifference 4 baseRow52 = baseRow56 := by decide +kernel
  have hb : differenceHeads 4 baseRow52 = [
  ⟨483568937742392729686196857505389658919589899407, 483568937742392729686196857505389658945680297764⟩,
  ⟨480405674169465910796576941521504281217035650264, 480405674169465910796576941521504281350028848506⟩,
  ⟨477317000174765937012135411628824036190549051470, 477317000174765937012135411628824036824539637106⟩,
  ⟨474299892702589763757575548760587822967935834806, 474299892702589763757575548760587825813318081452⟩
] := by decide +kernel
  rw [show 48=4+44 by decide, differenceHeads_split,hb,ha,heads56]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads48 : differenceHeads 52 baseRow48 = base100.drop 48 := by
  have ha : advanceDifference 4 baseRow48 = baseRow52 := by decide +kernel
  have hb : differenceHeads 4 baseRow48 = [
  ⟨497035198480753194896450410655613225729459441107, 497035198480753194896450410655613225729475796086⟩,
  ⟨493539383094064941846730927677676785223298933231, 493539383094064941846730927677676785223419469130⟩,
  ⟨490132272292825829608584097862828276032202753306, 490132272292825829608584097862828276032996825980⟩,
  ⟨486810000192059259976353116696791546955441117612, 486810000192059259976353116696791546960189720345⟩
] := by decide +kernel
  rw [show 52=4+48 by decide, differenceHeads_split,hb,ha,heads52]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads44 : differenceHeads 56 baseRow44 = base100.drop 44 := by
  have ha : advanceDifference 4 baseRow44 = baseRow48 := by decide +kernel
  have hb : differenceHeads 4 baseRow44 = [
  ⟨511992328652423768084315605641734952517968682284, 511992328652423768084315605641734952517968683321⟩,
  ⟨508097531007243970611272706542008324906299761821, 508097531007243970611272706542008324906299778130⟩,
  ⟨504309716248560348149731717035500637007418410611, 504309716248560348149731717035500637007418607450⟩,
  ⟨500623841719599296798273803807518147469902602300, 500623841719599296798273803807518147469904546179⟩
] := by decide +kernel
  rw [show 56=4+52 by decide, differenceHeads_split,hb,ha,heads48]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads40 : differenceHeads 60 baseRow40 = base100.drop 40 := by
  have ha : advanceDifference 4 baseRow40 = baseRow44 := by decide +kernel
  have hb : differenceHeads 4 baseRow40 = [
  ⟨528755754771403394912297610155064691162243125264, 528755754771403394912297610155064691162243125264⟩,
  ⟨524374739525717156343684011655367341075117502566, 524374739525717156343684011655367341075117502566⟩,
  ⟨520124904565610217194050269894906278680156759674, 520124904565610217194050269894906278680156759675⟩,
  ⟨515999517058160674562688192629120652224041991750, 515999517058160674562688192629120652224041991795⟩
] := by decide +kernel
  rw [show 60=4+56 by decide, differenceHeads_split,hb,ha,heads44]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads36 : differenceHeads 64 baseRow36 = base100.drop 36 := by
  have ha : advanceDifference 4 baseRow36 = baseRow40 := by decide +kernel
  have hb : differenceHeads 4 baseRow36 = [
  ⟨547746232877863163032266277834022792805510807552, 547746232877863163032266277834022792805510807552⟩,
  ⟨542761577921515316484272761136282436434282545152, 542761577921515316484272761136282436434282545152⟩,
  ⟨537940987325627697674826099417451794283772755968, 537940987325627697674826099417451794283772755968⟩,
  ⟨533275217767975865623532087114784246453242979840, 533275217767975865623532087114784246453242979840⟩
] := by decide +kernel
  rw [show 64=4+60 by decide, differenceHeads_split,hb,ha,heads40]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads32 : differenceHeads 68 baseRow32 = base100.drop 32 := by
  have ha : advanceDifference 4 baseRow32 = baseRow36 := by decide +kernel
  have hb : differenceHeads 4 baseRow32 = [
  ⟨569540907114716004971161581629600756043293392896, 569540907114716004971161581629600756043293392896⟩,
  ⟨563789790898990615091830568330135987776634486784, 563789790898990615091830568330135987776634486784⟩,
  ⟨558248866662210249462937833402335984421898813440, 558248866662210249462937833402335984421898813440⟩,
  ⟨552905007885675179890915540527389486018532999168, 552905007885675179890915540527389486018532999168⟩
] := by decide +kernel
  rw [show 68=4+64 by decide, differenceHeads_split,hb,ha,heads36]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads28 : differenceHeads 72 baseRow28 = base100.drop 28 := by
  have ha : advanceDifference 4 baseRow28 = baseRow32 := by decide +kernel
  have hb : differenceHeads 4 baseRow28 = [
  ⟨594958831427868287869703205539682053764040097792, 594958831427868287869703205539682053764040097792⟩,
  ⟨588207103818588507563411954875579197002046504960, 588207103818588507563411954875579197002046504960⟩,
  ⟨581732851349741135527536426847097067773890658304, 581732851349741135527536426847097067773890658304⟩,
  ⟨575516633598868664481925413567661428208237019136, 575516633598868664481925413567661428208237019136⟩
] := by decide +kernel
  rw [show 72=4+68 by decide, differenceHeads_split,hb,ha,heads32]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads24 : differenceHeads 76 baseRow24 = base100.drop 24 := by
  have ha : advanceDifference 4 baseRow24 = baseRow28 := by decide +kernel
  have hb : differenceHeads 4 baseRow24 = [
  ⟨625212736236798138389748560496618528081077862400, 625212736236798138389748560496618528081077862400⟩,
  ⟨617107908536280777558671703074867193257564045312, 617107908536280777558671703074867193257564045312⟩,
  ⟨609383670669513890472361695596367072981782888448, 609383670669513890472361695596367072981782888448⟩,
  ⟨602009648314834349192986410313554670598391595008, 602009648314834349192986410313554670598391595008⟩
] := by decide +kernel
  rw [show 76=4+72 by decide, differenceHeads_split,hb,ha,heads28]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads20 : differenceHeads 80 baseRow20 = base100.drop 20 := by
  have ha : advanceDifference 4 baseRow20 = baseRow24 := by decide +kernel
  have hb : differenceHeads 4 baseRow20 = [
  ⟨662198757699104974795884880543926299577104203776, 662198757699104974795884880543926299577104203776⟩,
  ⟨652177803691678830939672502936235212253297639424, 652177803691678830939672502936235212253297639424⟩,
  ⟨642706014754220731790848319970845209987167289344, 642706014754220731790848319970845209987167289344⟩,
  ⟨633732460938926613399086094136642216419850715136, 633732460938926613399086094136642216419850715136⟩
] := by decide +kernel
  rw [show 80=4+76 by decide, differenceHeads_split,hb,ha,heads24]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads16 : differenceHeads 84 baseRow16 = base100.drop 16 := by
  have ha : advanceDifference 4 baseRow16 = baseRow20 := by decide +kernel
  have hb : differenceHeads 4 baseRow16 = [
  ⟨709105039553000017451538268851153104065756397568, 709105039553000017451538268851153104065756397568⟩,
  ⟨696193789460968839485775289679164276456122482688, 696193789460968839485775289679164276456122482688⟩,
  ⟨684132704737206317066491911173174883714420703232, 684132704737206317066491911173174883714420703232⟩,
  ⟨672827641180071884838435231102538920454971719680, 672827641180071884838435231102538920454971719680⟩
] := by decide +kernel
  rw [show 84=4+80 by decide, differenceHeads_split,hb,ha,heads20]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads12 : differenceHeads 88 baseRow12 = base100.drop 12 := by
  have ha : advanceDifference 4 baseRow12 = baseRow16 := by decide +kernel
  have hb : differenceHeads 4 baseRow12 = [
  ⟨771869852597953230214192894106711652832521486336, 771869852597953230214192894106711652832521486336⟩,
  ⟨754178699585084683594037112352555495733197799424, 754178699585084683594037112352555495733197799424⟩,
  ⟨737948535188711604280861581127105212561720606720, 737948535188711604280861581127105212561720606720⟩,
  ⟨722978444951063585294040427157828813523592937472, 722978444951063585294040427157828813523592937472⟩
] := by decide +kernel
  rw [show 88=4+84 by decide, differenceHeads_split,hb,ha,heads16]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads8 : differenceHeads 92 baseRow8 = base100.drop 8 := by
  have ha : advanceDifference 4 baseRow8 = baseRow12 := by decide +kernel
  have hb : differenceHeads 4 baseRow8 = [
  ⟨863427622676378029241970033468469823279613345792, 863427622676378029241970033468469823279613345792⟩,
  ⟨836575575469243518541696151800013308278677176320, 836575575469243518541696151800013308278677176320⟩,
  ⟨812704410537339729062968211908094311213641498624, 812704410537339729062968211908094311213641498624⟩,
  ⟨791272560195341609555954458566517695645782900736, 791272560195341609555954458566517695645782900736⟩
] := by decide +kernel
  rw [show 92=4+88 by decide, differenceHeads_split,hb,ha,heads12]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads4 : differenceHeads 96 baseRow4 = base100.drop 4 := by
  have ha : advanceDifference 4 baseRow4 = baseRow8 := by decide +kernel
  have hb : differenceHeads 4 baseRow4 = [
  ⟨1020928115188731927419505182521841989743783444480, 1020928115188731927419505182521841989743783444480⟩,
  ⟨970851791845431413155186727140610093982104420352, 970851791845431413155186727140610093982104420352⟩,
  ⟨929304109743993954078559338016274155973868781568, 929304109743993954078559338016274155973868781568⟩,
  ⟨893994669106558743904666656271163835699951566848, 893994669106558743904666656271163835699951566848⟩
] := by decide +kernel
  rw [show 96=4+92 by decide, differenceHeads_split,hb,ha,heads8]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma heads0 : differenceHeads 100 baseRow0 = base100.drop 0 := by
  have ha : advanceDifference 4 baseRow0 = baseRow4 := by decide +kernel
  have hb : differenceHeads 4 baseRow0 = [
  ⟨1461501637330902918203684832716283019655932542976, 1461501637330902918203684832716283019655932542976⟩,
  ⟨1278813932664540053428224228626747642198940975104, 1278813932664540053428224228626747642198940975104⟩,
  ⟨1164634117248063262943561351070788031288321245184, 1164634117248063262943561351070788031288321245184⟩,
  ⟨1083280998763823549723239050812166808514504687616, 1083280998763823549723239050812166808514504687616⟩
] := by decide +kernel
  rw [show 100=4+96 by decide, differenceHeads_split,hb,ha,heads4]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem base100_sound : List.Forall₂ (Contains (2^160)) base100
    ((List.range 100).map (fun j => differences j normalizedQ 0)) := by
  have h : coefficientRow 100 0 (exactNat (2^160) 1) = baseRow0 := by decide +kernel
  have hb := momentRow_sound (2^160) 0 100
  change List.Forall₂ (Contains (2^160)) (differenceHeads 100 (coefficientRow 100 0
    (exactNat (2^160) 1))) _ at hb
  rw [h,heads0] at hb
  exact hb

end OMA.A115257Cubic.Dyadic

/- Test accelerated kernel replay of isolated endpoint signs. -/

namespace OMA.A115257Cubic.Dyadic


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def anchor32 : Interval := ⟨437111998408801728370069822310659360315932672, 437111998408801728370069822310659360315932672⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
lemma anchor32_sound : Contains 1461501637330902918203684832716283019655932542976 anchor32 (normalizedQ 32) :=
  advanceCoeff_check (steps := 32) (startCoeff_sound 1461501637330902918203684832716283019655932542976) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def anchor64 : Interval := ⟨111393450649763056963918917869582563899699805, 111393450649763056963918917869582563899699824⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
lemma anchor64_sound : Contains 1461501637330902918203684832716283019655932542976 anchor64 (normalizedQ 64) :=
  advanceCoeff_check (steps := 32) anchor32_sound (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def anchor96 : Interval := ⟨49828234097654712194215454907785512538523533, 49828234097654712194215454907785512538523563⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
lemma anchor96_sound : Contains 1461501637330902918203684832716283019655932542976 anchor96 (normalizedQ 96) :=
  advanceCoeff_check (steps := 32) anchor64_sound (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def anchor128 : Interval := ⟨28119106999891831032772529295539752793265195, 28119106999891831032772529295539752793265241⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
lemma anchor128_sound : Contains 1461501637330902918203684832716283019655932542976 anchor128 (normalizedQ 128) :=
  advanceCoeff_check (steps := 32) anchor96_sound (by decide +kernel)

end OMA.A115257Cubic.Dyadic

/- A cubic divisor gives a bounded integer cubic with a root in the verified bracket. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1
open OMA.A115257Cubic.ParentLemmas

private lemma reciprocal_root_maps {n : ℕ} {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse)
    (y : ℂ) (hy : (A.map (Int.castRingHom ℂ)).eval y = 0) :
    y ≠ 0 ∧ ((polyQ n).map (algebraMap ℚ ℂ)).eval y⁻¹ = 0 := by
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
  exact ⟨hy_ne,hQ_eval⟩

private lemma reciprocal_root_norm_lt {n : ℕ} {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse)
    (y : ℂ) (hy : (A.map (Int.castRingHom ℂ)).eval y = 0) : ‖y‖ < 16 := by
  obtain ⟨hne, hr⟩ := reciprocal_root_maps hdiv hAm hAmap y hy
  have h := polyQ_root_norm_gt n hr
  rw [norm_inv, one_div, inv_lt_inv₀ (by norm_num) (norm_pos_iff.mpr hne)] at h
  exact h

private lemma cubic_coeff_bounds {A : ℤ[X]} (hm : A.Monic) (hd : A.natDegree = 3)
    (hr : ∀ z, (A.map (Int.castRingHom ℂ)).eval z = 0 → ‖z‖ < 16) :
    |(A.coeff 2 : ℝ)| < 48 ∧ |(A.coeff 1 : ℝ)| < 768 ∧ |(A.coeff 0 : ℝ)| < 4096 := by
  let B := A.map (Int.castRingHom ℂ)
  have hb : B.Monic := hm.map _
  have hbd : B.natDegree = 3 := (hm.natDegree_map _).trans hd
  have hsplit : B.Splits := IsAlgClosed.splits B
  have hcard : B.roots.card = 3 := hsplit.natDegree_eq_card_roots.symm.trans hbd
  obtain ⟨x,y,z,hxyz⟩ := Multiset.card_eq_three.mp hcard
  have hx : ‖x‖ < 16 := hr _ ((mem_roots hb.ne_zero).mp (by rw [hxyz]; simp))
  have hy : ‖y‖ < 16 := hr _ ((mem_roots hb.ne_zero).mp (by rw [hxyz]; simp))
  have hz : ‖z‖ < 16 := hr _ ((mem_roots hb.ne_zero).mp (by rw [hxyz]; simp))
  have he : B = (X-C x)*(X-C y)*(X-C z) := by
    rw [hsplit.eq_prod_roots_of_monic hb,hxyz]
    simp [mul_assoc]
  have hform : B = X^3+C (-(x+y+z))*X^2+C (x*y+x*z+y*z)*X+C (-(x*y*z)) := by
    rw [he]
    simp only [map_neg, map_add, map_mul]
    ring
  have ha : B.coeff 2 = -(x+y+z) := by
    rw [hform, show C (x*y+x*z+y*z)*X = C (x*y+x*z+y*z)*X^1 by simp]
    simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C]
    norm_num
  have hb' : B.coeff 1 = x*y+x*z+y*z := by
    rw [hform, show C (x*y+x*z+y*z)*X = C (x*y+x*z+y*z)*X^1 by simp]
    simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C]
    norm_num
  have hc : B.coeff 0 = -(x*y*z) := by
    rw [hform, show C (x*y+x*z+y*z)*X = C (x*y+x*z+y*z)*X^1 by simp]
    simp only [coeff_add,coeff_X_pow,coeff_C_mul_X_pow,coeff_C]
    norm_num
  have hn (k : ℕ) : ‖B.coeff k‖ = |(A.coeff k : ℝ)| := by
    dsimp [B]
    rw [coeff_map,Int.coe_castRingHom,Complex.norm_intCast]
  have mul_bound (u v : ℂ) (hu : ‖u‖ < 16) (hv : ‖v‖ < 16) : ‖u*v‖ < 256 := by
    rw [norm_mul]
    calc
      ‖u‖*‖v‖ ≤ ‖u‖*16 := mul_le_mul_of_nonneg_left hv.le (norm_nonneg _)
      _ < 256 := by nlinarith
  have hxy := mul_bound x y hx hy
  have hxz := mul_bound x z hx hz
  have hyz := mul_bound y z hy hz
  have hsum (u v w : ℂ) : ‖u+v+w‖ ≤ ‖u‖+‖v‖+‖w‖ :=
    by linarith [norm_add_le (u+v) w,norm_add_le u v]
  rw [← hn 2,← hn 1,← hn 0,ha,hb',hc,norm_neg,norm_neg]
  refine ⟨by linarith [hsum x y z],by linarith [hsum (x*y) (x*z) (y*z)],?_⟩
  rw [norm_mul]
  calc
    ‖x*y‖*‖z‖ ≤ ‖x*y‖*16 := mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)
    _ < 4096 := by nlinarith

private lemma polynomial_cubic_eval {A : ℤ[X]} (hm : A.Monic) (hd : A.natDegree = 3) (x : ℝ) :
    (A.map (Int.castRingHom ℝ)).eval x =
      x^3+(A.coeff 2 : ℝ)*x^2+(A.coeff 1 : ℝ)*x+(A.coeff 0 : ℝ) := by
  have hdeg : (A.map (Int.castRingHom ℝ)).natDegree = 3 := (hm.natDegree_map _).trans hd
  have htop : A.coeff 3 = 1 := by rw [← hd, ← leadingCoeff,hm.leadingCoeff]
  rw [eval_eq_sum_range,hdeg]
  simp [Finset.sum_range_succ,coeff_map,htop]
  ring

private lemma polyQ_real_eval (n : ℕ) (x : ℝ) :
    ((polyQ n).map (algebraMap ℚ ℝ)).eval x =
      ∑ k ∈ Finset.range (n+1), (((Nat.centralBinom k)^2/(k+1):ℕ):ℝ)*x^k := by
  unfold polyQ
  rw [Polynomial.map_sum,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,cQ_cast_real]
  push_cast
  rfl

private lemma altSum_eq_scaled_Q (n : ℕ) (t : ℝ) :
    altSum t (n+1) normalizedQ = ((polyQ n).map (algebraMap ℚ ℝ)).eval (-t/16) := by
  rw [polyQ_real_eval]
  apply Finset.sum_congr rfl
  intro k hk
  unfold normalizedQ
  rw [div_pow]
  ring

private lemma polyQ_eval_pos_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < ((polyQ n).map (algebraMap ℚ ℝ)).eval x := by
  rw [polyQ_real_eval]
  refine Finset.sum_pos' (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)) ?_
  exact ⟨0,Finset.mem_range.mpr (by omega),by norm_num [Nat.centralBinom]⟩

private lemma real_cubic_root {A : ℤ[X]} (hm : A.Monic) (hd : A.natDegree = 3)
    (h : |(A.coeff 2 : ℝ)| < 48 ∧ |(A.coeff 1 : ℝ)| < 768 ∧ |(A.coeff 0 : ℝ)| < 4096) :
    ∃ y : ℝ, (A.map (Int.castRingHom ℝ)).eval y = 0 := by
  let f := fun y : ℝ => (A.map (Int.castRingHom ℝ)).eval y
  have hn : f (-100) < 0 := by
    dsimp [f]
    rw [polynomial_cubic_eval hm hd]
    rcases h with ⟨ha,hb,hc⟩
    have ha' := (abs_lt.mp ha).2
    have hb' := (abs_lt.mp hb).1
    have hc' := (abs_lt.mp hc).2
    norm_num
    linarith
  have hp : 0 < f 100 := by
    dsimp [f]
    rw [polynomial_cubic_eval hm hd]
    rcases h with ⟨ha,hb,hc⟩
    have ha' := (abs_lt.mp ha).1
    have hb' := (abs_lt.mp hb).1
    have hc' := (abs_lt.mp hc).1
    norm_num
    linarith
  have hc : Continuous f := by
    have he : f = (fun x : ℝ => x^3+(A.coeff 2 : ℝ)*x^2+(A.coeff 1 : ℝ)*x+(A.coeff 0 : ℝ)) :=
      funext (polynomial_cubic_eval hm hd)
    rw [he]
    fun_prop
  obtain ⟨y, _, hy⟩ := intermediate_value_Icc (by norm_num : (-100:ℝ)≤100)
    hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f (-100)) (f 100) from ⟨hn.le,hp.le⟩)
  exact ⟨y,hy⟩

private lemma int_cast_reverse_root {A : ℤ[X]} {y : ℝ}
    (hy : (A.map (Int.castRingHom ℝ)).eval y = 0) :
    (A.map (Int.castRingHom ℂ)).eval (y : ℂ) = 0 := by
  have hmap : A.map (Int.castRingHom ℂ) = (A.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) := by
    rw [map_map]
    rfl
  rw [hmap,eval_map,show (y:ℂ)=algebraMap ℝ ℂ y by rfl,eval₂_hom,hy,map_zero]

private lemma ofReal_polyQ_eval {n : ℕ} {x : ℝ}
    (h : ((polyQ n).map (algebraMap ℚ ℂ)).eval (x : ℂ) = 0) :
    ((polyQ n).map (algebraMap ℚ ℝ)).eval x = 0 := by
  have he : (polyQ n).map (algebraMap ℚ ℂ) =
      ((polyQ n).map (algebraMap ℚ ℝ)).map (algebraMap ℝ ℂ) := by
    rw [map_map,IsScalarTower.algebraMap_eq ℚ ℝ ℂ]
  rw [he,eval_map,show (x:ℂ)=algebraMap ℝ ℂ x by rfl,eval₂_hom] at h
  exact (_root_.map_eq_zero_iff (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective).mp h

private lemma constant_congruence (z : ℤ) (h : z.natAbs.factorization 2 = 2) : z % 8 = 4 := by
  have hne : z.natAbs ≠ 0 := by intro h0; simp [h0] at h
  have h4 : (4:ℕ) ∣ z.natAbs := (Nat.prime_two.pow_dvd_iff_le_factorization hne (k:=2)).mpr (by omega)
  have h8 : ¬ (8:ℕ) ∣ z.natAbs := by
    intro h8
    have hh := (Nat.prime_two.pow_dvd_iff_le_factorization hne (k:=3)).mp h8
    omega
  have hi4 : (4:ℤ) ∣ z := Int.natAbs_dvd_natAbs.mp (by simpa using h4)
  have hi8 : ¬ (8:ℤ) ∣ z := fun hx => h8 (by simpa using Int.natAbs_dvd_natAbs.mpr hx)
  omega

/-- The reciprocal root annulus constrains the middle coefficients. -/
private lemma cubic_middle_coeff_bound {D n : ℕ} (hD : 0 < D) (hn : 4 ≤ n)
    (h1 : 64*D*n < (n+1)^2)
    (h2 : 16*(n:ℝ)*((n:ℝ)+1) ≤ (1+1/(D:ℝ))^(n+1-n/2))
    {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse)
    (hcoeff : |(A.coeff 2:ℝ)| < 48 ∧ |(A.coeff 1:ℝ)| < 768 ∧ |(A.coeff 0:ℝ)| < 4096)
    {u : ℝ} (hu : 0 < u) (huA : (A.map (Int.castRingHom ℝ)).eval (-u) = 0) :
    |(A.coeff 1:ℝ)-16*(A.coeff 2:ℝ)| < 48*(16/((D:ℝ)+1)) := by
  classical
  let e : ℝ := 16/((D:ℝ)+1)
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have he16 : 0 < 16-e := by
    dsimp [e]
    have h : (16:ℝ)/(D+1) < 16 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hnorm (y : ℂ) (hy : (A.map (Int.castRingHom ℂ)).eval y = 0) :
      16-e < ‖y‖ ∧ ‖y‖ < 16 := by
    refine ⟨?_,reciprocal_root_norm_lt hdiv hAm hAmap y hy⟩
    obtain ⟨hyne, hroot⟩ := reciprocal_root_maps hdiv hAm hAmap y hy
    have hz := abel_root_norm_lt hD hn h1 h2 hroot
    rw [norm_mul, Complex.norm_ofNat, norm_inv, ← div_eq_mul_inv] at hz
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hyne
    have hz' := (div_lt_iff₀ hyn).mp hz
    have heq : (16-e)*(1+1/(D:ℝ)) = 16 := by
      dsimp [e]
      field_simp
      ring
    have hh : 0 < 1+1/(D:ℝ) := by positivity
    apply (mul_lt_mul_iff_of_pos_right hh).mp
    rw [heq,mul_comm ‖y‖]
    exact hz'
  let B := A.map (Int.castRingHom ℂ)
  have hm : B.Monic := hAm.map _
  have hd : B.natDegree = 3 := (hAm.natDegree_map _).trans hAd
  have hsplit : B.Splits := IsAlgClosed.splits B
  have hcard : B.roots.card = 3 := hsplit.natDegree_eq_card_roots.symm.trans hd
  have huB : B.eval (-(u:ℂ)) = 0 := by
    simpa using int_cast_reverse_root huA
  have humem : -(u:ℂ) ∈ B.roots := (mem_roots hm.ne_zero).mpr huB
  have htwo : (B.roots.erase (-(u:ℂ))).card = 2 := by
    rw [Multiset.card_erase_of_mem humem,hcard]
    rfl
  obtain ⟨y,z,hyz⟩ := Multiset.card_eq_two.mp htwo
  have hxyz : B.roots = {-(u:ℂ),y,z} := by
    rw [← Multiset.cons_erase humem,hyz]
    rfl
  have hyB : B.eval y = 0 := (mem_roots hm.ne_zero).mp (by rw [hxyz]; simp)
  have hzB : B.eval z = 0 := (mem_roots hm.ne_zero).mp (by rw [hxyz]; simp)
  have huBnd := hnorm _ huB
  rw [norm_neg,Complex.norm_real,Real.norm_of_nonneg hu.le] at huBnd
  have hy := hnorm y hyB
  have hz := hnorm z hzB
  have hform : B = (X+C (u:ℂ))*(X-C y)*(X-C z) := by
    rw [hsplit.eq_prod_roots_of_monic hm,hxyz]
    simp [mul_assoc,sub_neg_eq_add]
  have hVieta : B = X^3+C ((u:ℂ)-(y+z))*X^2+
      C (y*z-(u:ℂ)*(y+z))*X+C ((u:ℂ)*(y*z)) := by
    rw [hform]
    simp only [map_add,map_sub,map_mul]
    ring
  have hVieta' : B = X^3+C ((u:ℂ)-(y+z))*X^2+
      C (y*z-(u:ℂ)*(y+z))*X^1+C ((u:ℂ)*(y*z)) := by simpa only [pow_one] using hVieta
  have ha : (A.coeff 2:ℂ) = (u:ℂ)-(y+z) := by
    have ha := congrArg (fun p : ℂ[X] => p.coeff 2) hVieta'
    simpa only [B,coeff_map,Int.coe_castRingHom,coeff_add,coeff_X_pow,
      coeff_C_mul_X_pow,coeff_C, if_pos rfl, if_true, if_neg (by decide : (2:ℕ) ≠ 3),
      if_neg (by decide : (2:ℕ) ≠ 1), if_neg (by decide : (2:ℕ) ≠ 0),
      zero_add,add_zero] using ha
  have hb : (A.coeff 1:ℂ) = y*z-(u:ℂ)*(y+z) := by
    have hb := congrArg (fun p : ℂ[X] => p.coeff 1) hVieta'
    simpa only [B,coeff_map,Int.coe_castRingHom,coeff_add,coeff_X_pow,
      coeff_C_mul_X_pow,coeff_C, if_pos rfl, if_true, if_neg (by decide : (1:ℕ) ≠ 3),
      if_neg (by decide : (1:ℕ) ≠ 2), if_neg (by decide : (1:ℕ) ≠ 0),
      zero_add,add_zero] using hb
  have hc : (A.coeff 0:ℂ) = (u:ℂ)*(y*z) := by
    have hc := congrArg (fun p : ℂ[X] => p.coeff 0) hVieta'
    simpa [B,coeff_map,coeff_X_pow,coeff_C_mul_X_pow,coeff_C] using hc
  have hconst : (0:ℝ) < A.coeff 0 := by
    by_contra! hnp
    have hnz : A.coeff 0 ≠ 0 := by
      intro hn
      have hprod : (u:ℂ)*(y*z)=0 := by simpa [hn] using hc.symm
      rcases mul_eq_zero.mp hprod with h | h
      · exact (ne_of_gt hu) (Complex.ofReal_eq_zero.mp h)
      · rcases mul_eq_zero.mp h with h | h
        · norm_num [h] at hy
          linarith
        · norm_num [h] at hz
          linarith
    have hn0 : (A.coeff 0:ℝ) < 0 := lt_of_le_of_ne hnp (by exact_mod_cast hnz)
    let f := fun x : ℝ => (A.map (Int.castRingHom ℝ)).eval x
    have hf0 : f 0 < 0 := by simpa [f, ← coeff_zero_eq_eval_zero, coeff_map] using hn0
    have hf100 : 0 < f 100 := by
      rw [show f 100=(A.map (Int.castRingHom ℝ)).eval 100 by rfl,polynomial_cubic_eval hAm hAd]
      have ha := (abs_lt.mp hcoeff.1).1
      have hb := (abs_lt.mp hcoeff.2.1).1
      have hc := (abs_lt.mp hcoeff.2.2).1
      norm_num
      linarith
    have hcont : Continuous f := (A.map (Int.castRingHom ℝ)).continuous
    obtain ⟨w,hw,hzero⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤100)
      hcont.continuousOn (show (0:ℝ)∈Set.Icc (f 0) (f 100) from ⟨hf0.le,hf100.le⟩)
    obtain ⟨hne,hrec⟩ := reciprocal_root_maps hdiv hAm hAmap (w:ℂ) (int_cast_reverse_root hzero)
    have hwr : 0 ≤ w⁻¹ := inv_nonneg.mpr hw.1
    have hrec' : ((polyQ n).map (algebraMap ℚ ℝ)).eval w⁻¹ = 0 :=
      ofReal_polyQ_eval (by simpa only [Complex.ofReal_inv] using hrec)
    exact (ne_of_gt (polyQ_eval_pos_of_nonneg n hwr)) hrec'
  let v := (A.coeff 0:ℝ)/u
  let s := u-(A.coeff 2:ℝ)
  have hv : y*z = (v:ℂ) := by
    dsimp [v]
    push_cast
    apply (eq_div_iff (by exact_mod_cast hu.ne' : (u:ℂ) ≠ 0)).mpr
    simpa [mul_comm] using hc.symm
  have hs : y+z = (s:ℂ) := by
    dsimp [s]
    push_cast
    linear_combination ha
  have hvpos : 0 < v := div_pos hconst hu
  have hvnorm : v = ‖y‖*‖z‖ := by rw [← norm_mul,hv,Complex.norm_real,Real.norm_of_nonneg hvpos.le]
  have hvlo : (16-e)^2 < v := by
    rw [hvnorm,pow_two]
    exact mul_lt_mul'' hy.1 hz.1 he16.le he16.le
  have hvhi : v < 16^2 := by
    rw [hvnorm,pow_two]
    exact mul_lt_mul'' hy.2 hz.2 (norm_nonneg _) (by norm_num)
  have hsbound : |s| < 32 := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,← hs]
    linarith [norm_add_le y z]
  have hb' : (A.coeff 1:ℝ) = v-u*s := by
    rw [hv,hs] at hb
    exact_mod_cast hb
  have he : (A.coeff 1:ℝ)-16*(A.coeff 2:ℝ) = (v-256)+(16-u)*(16+s) := by
    rw [hb']
    dsimp [s]
    ring
  have hdu : 16-u < e := by linarith [huBnd.1]
  apply abs_lt.mpr
  rw [he]
  constructor
  · have ht := mul_lt_mul_of_pos_left
      (show (-16:ℝ) < 16+s by linarith [(abs_lt.mp hsbound).1]) (sub_pos.mpr huBnd.2)
    nlinarith only [hvlo,ht,hdu,sq_nonneg e]
  · have ht := mul_lt_mul_of_pos_left
      (show 16+s < (48:ℝ) by linarith [(abs_lt.mp hsbound).2]) (sub_pos.mpr huBnd.2)
    nlinarith only [hvhi,ht,hdu]

private lemma cubic_middle_coeffs {n : ℕ} (hn : 26112 ≤ n)
    {g : ℚ[X]} (hdiv : g ∣ polyQ n)
    {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree = 3)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse)
    (hb2 : (2:ℤ) ∣ A.coeff 1)
    (hcoeff : |(A.coeff 2:ℝ)| < 48 ∧ |(A.coeff 1:ℝ)| < 768 ∧ |(A.coeff 0:ℝ)| < 4096)
    {u : ℝ} (hu : 0 < u) (huA : (A.map (Int.castRingHom ℝ)).eval (-u) = 0) :
    A.coeff 1 = 16*A.coeff 2 := by
  have h1 : 64*384*n < (n+1)^2 := by nlinarith
  have h2 := bernoulli_exp_bound 384 34 (by decide) (by decide) (by norm_num) n (by omega)
  have hd := cubic_middle_coeff_bound (by decide : 0 < 384) (by omega) h1 h2 hdiv hAm hAd
    hAmap hcoeff hu huA
  have h := abs_lt.mp (hd.trans (by norm_num : (48:ℝ)*(16/(384+1)) < 2))
  have hl' : (-2:ℤ) < A.coeff 1-16*A.coeff 2 := by exact_mod_cast h.1
  have hh' : A.coeff 1-16*A.coeff 2 < (2:ℤ) := by exact_mod_cast h.2
  omega

/-- A rational cubic divisor gives a bounded integral reciprocal cubic
and an alternating root. -/
theorem cubic_candidate_with_geometry {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    ∃ a b c : ℤ, (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ c % 8 = 4 ∧
      |a| < 48 ∧ |b| < 768 ∧ |c| < 4096 ∧
      (26112 ≤ n → b = 16*a) ∧
      (n % 8 = 3 → (4:ℤ) ∣ b) ∧ (n % 8 = 5 → b % 4 = 2) ∧
      (∀ {D : ℕ}, 0 < D → 64*D*n < (n+1)^2 →
        16*(n:ℝ)*((n:ℝ)+1) ≤ (1+1/(D:ℝ))^(n+1-n/2) →
        |(b:ℝ)-16*(a:ℝ)| < 48*(16/((D:ℝ)+1))) ∧
      ∃ u : ℝ, 0 < u ∧ u < 16 ∧ altSum (16/u) (n+1) normalizedQ = 0 ∧
        (c:ℝ) = u^3-(a:ℝ)*u^2+(b:ℝ)*u := by
  obtain ⟨_,A,ham,had,hmap,hv,h3,h5⟩ := cubic_factor_restrictions_strong hn ho hg hd hdiv
  have h_even := reciprocal_coeffs_even_of_cubic hg hd hdiv hmap
  have hr : ∀ z, (A.map (Int.castRingHom ℂ)).eval z = 0 → ‖z‖ < 16 :=
    fun z hz => reciprocal_root_norm_lt hdiv ham hmap z hz
  have hb := cubic_coeff_bounds ham had hr
  obtain ⟨y,hy⟩ := real_cubic_root ham had hb
  obtain ⟨hyne,hroot⟩ := reciprocal_root_maps hdiv ham hmap _ (int_cast_reverse_root hy)
  have hyne' : y ≠ 0 := fun h0 => hyne (by simp [h0])
  have hyinv : ((polyQ n).map (algebraMap ℚ ℝ)).eval y⁻¹ = 0 := by
    apply ofReal_polyQ_eval
    simpa only [Complex.ofReal_inv] using hroot
  have hyneg : y < 0 := by
    by_contra! hbad
    exact (ne_of_gt (polyQ_eval_pos_of_nonneg n (inv_nonneg.mpr hbad))) hyinv
  let u := -y
  have hu : 0 < u := by dsimp [u]; linarith
  have hu16 : u < 16 := by
    have hh := hr _ (int_cast_reverse_root hy)
    rw [Complex.norm_real,Real.norm_of_nonpos hyneg.le] at hh
    exact hh
  let t := 16/u
  have ht : 0 < t := by dsimp [t]; positivity
  have hscale : -t/16 = y⁻¹ := by
    dsimp [t,u]
    field_simp
  have htroot : altSum t (n+1) normalizedQ = 0 := by
    rw [altSum_eq_scaled_Q,hscale,hyinv]
  have hmiddle (hn : 26112 ≤ n) :=
    cubic_middle_coeffs hn hdiv ham had hmap h_even.1 hb hu (by simpa [u] using hy)
  have hoff {D : ℕ} (hD : 0 < D) (h1 : 64*D*n < (n+1)^2)
      (h2 : 16*(n:ℝ)*((n:ℝ)+1) ≤ (1+1/(D:ℝ))^(n+1-n/2)) :=
    cubic_middle_coeff_bound hD (by omega) h1 h2 hdiv ham had hmap hb hu (by simpa [u] using hy)
  rw [polynomial_cubic_eval ham had] at hy
  refine ⟨A.coeff 2,A.coeff 1,A.coeff 0,h_even.2,h_even.1,constant_congruence _ hv,
    ?_,?_,?_,hmiddle,h3,h5,hoff,u,hu,hu16,htroot,?_⟩
  · exact_mod_cast hb.1
  · exact_mod_cast hb.2.1
  · exact_mod_cast hb.2.2
  · dsimp [u]
    linarith only [hy]


theorem cubic_candidate_with_root {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    ∃ a b c : ℤ, (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ c % 8 = 4 ∧
      |a| < 48 ∧ |b| < 768 ∧ |c| < 4096 ∧
      (26112 ≤ n → b = 16*a) ∧
      ∃ u : ℝ, 0 < u ∧ u < 16 ∧ altSum (16/u) (n+1) normalizedQ = 0 ∧
        (c:ℝ) = u^3-(a:ℝ)*u^2+(b:ℝ)*u := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hbb,hcb,hm,_,_,_,hu⟩ :=
    cubic_candidate_with_geometry hn ho hg hd hdiv
  exact ⟨a,b,c,ha,hb,hc,hab,hbb,hcb,hm,hu⟩

/-- A cubic factor gives a bounded integral candidate whose real root is
forced into a bracket validated by opposite endpoint signs. -/
theorem cubic_candidate_in_bracket_with_middle {n : ℕ} (hn : 11 ≤ n) (ho : Odd n) {l r : ℝ}
    (hl : 0 < l) (hlr : l ≤ r)
    (hpos : 0 < altSum l (n+1) normalizedQ) (hneg : altSum r (n+1) normalizedQ < 0)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    ∃ a b c : ℤ, (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ c % 8 = 4 ∧
      |a| < 48 ∧ |b| < 768 ∧ |c| < 4096 ∧
      (26112 ≤ n → b = 16*a) ∧ ∃ u : ℝ, 16/r ≤ u ∧ u ≤ 16/l ∧ (c:ℝ) = u^3-(a:ℝ)*u^2+(b:ℝ)*u := by
  obtain ⟨a,b,c,ha,hb,hc,ha',hb',hc',hmiddle,u,hu,hu16,htroot,hcval⟩ :=
    cubic_candidate_with_root hn ho hg hd hdiv
  let t : ℝ := 16/u
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨m,hm⟩ := ho
  have hnn : n+1=2*(m+1) := by omega
  rw [hnn] at hpos hneg htroot
  have ⟨htl,htr⟩ := alternating_root_mem_bracket (show 0 < m + 1 by omega) ht hl hlr htroot hpos hneg
  have htrp : 0 < r := ht.trans_le htr
  have htu : t*u = 16 := by dsimp [t]; field_simp
  have hlo : 16/r ≤ u := (div_le_iff₀ htrp).mpr (by nlinarith [mul_le_mul_of_nonneg_right htr hu.le])
  have hhi : u ≤ 16/l := (le_div_iff₀ hl).mpr (by nlinarith [mul_le_mul_of_nonneg_right htl hu.le])
  exact ⟨a,b,c,ha,hb,hc,ha',hb',hc',hmiddle,u,hlo,hhi,hcval⟩

theorem cubic_candidate_in_bracket {n : ℕ} (hn : 11 ≤ n) (ho : Odd n) {l r : ℝ}
    (hl : 0 < l) (hlr : l ≤ r)
    (hpos : 0 < altSum l (n+1) normalizedQ) (hneg : altSum r (n+1) normalizedQ < 0)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) (hdiv : g ∣ polyQ n) :
    ∃ a b c : ℤ, (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ c % 8 = 4 ∧
      |a| < 48 ∧ |b| < 768 ∧ |c| < 4096 ∧
      ∃ u : ℝ, 16/r ≤ u ∧ u ≤ 16/l ∧ (c:ℝ) = u^3-(a:ℝ)*u^2+(b:ℝ)*u := by
  obtain ⟨a,b,c,ha,hb,hc,ha',hb',hc',_,hu⟩ :=
    cubic_candidate_in_bracket_with_middle hn ho hl hlr hpos hneg hg hd hdiv
  exact ⟨a,b,c,ha,hb,hc,ha',hb',hc',hu⟩

end OMA.A115257Cubic

/- Excluding intervals of odd degree by the monotonicity of the negative root. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257

private structure RootBracket (n : ℕ) where
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_le_upper : lower ≤ upper
  lower_sign : 0 < altSum lower (n+1) normalizedQ
  upper_sign : altSum upper (n+1) normalizedQ < 0

private noncomputable def RootBracket.uLower {n : ℕ} (b : RootBracket n) : ℝ := 16/b.upper
private noncomputable def RootBracket.uUpper {n : ℕ} (b : RootBracket n) : ℝ := 16/b.lower

private lemma RootBracket.root {n : ℕ} (b : RootBracket n) :
    ∃ t ∈ Set.Icc b.lower b.upper, altSum t (n+1) normalizedQ = 0 := by
  have hc : Continuous (fun t => altSum t (n+1) normalizedQ) := by unfold altSum; fun_prop
  exact intermediate_value_Icc' b.lower_le_upper hc.continuousOn
    ⟨b.upper_sign.le,b.lower_sign.le⟩

private lemma root_anti_le {n m : ℕ} (hn : Odd n) (hm : Odd m) (hnm : n ≤ m)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hns : altSum s (n+1) normalizedQ=0) (hmt : altSum t (m+1) normalizedQ=0) :
    t ≤ s := by
  obtain ⟨j,hj⟩ := hn
  obtain ⟨k,hk⟩ := hm
  rw [show n+1=2*(j+1) by omega] at hns
  rw [show m+1=2*(k+1) by omega] at hmt
  rcases lt_or_eq_of_le hnm with h | h
  · exact (positive_roots_strict_anti (by omega) (by omega) hs ht hns hmt).le
  · have hjk : j+1=k+1 := by omega
    rw [hjk] at hns
    exact (unique_positive_alternating_root (by omega) hs ht hns hmt).ge

/-- A verified bracket at an earlier odd degree gives a lower bound on the reciprocal root. -/
lemma RootBracket.lower_of_later {n m : ℕ} (b : RootBracket n)
    (hn : Odd n) (hm : Odd m) (hnm : n ≤ m) {u : ℝ} (hu : 0 < u)
    (hr : altSum (16/u) (m+1) normalizedQ=0) : b.uLower ≤ u := by
  obtain ⟨s,hs,hsr⟩ := b.root
  have h : 16/u ≤ s := root_anti_le hn hm hnm (b.lower_pos.trans_le hs.1) (by positivity) hsr hr
  have hu' := (div_le_iff₀ hu).mp (h.trans hs.2)
  exact (div_le_iff₀ (b.lower_pos.trans_le b.lower_le_upper)).mpr (by rwa [mul_comm])

/-- A verified bracket at a later odd degree gives an upper bound on the reciprocal root. -/
lemma RootBracket.upper_of_earlier {n m : ℕ} (b : RootBracket m)
    (hn : Odd n) (hm : Odd m) (hnm : n ≤ m) {u : ℝ} (hu : 0 < u)
    (hr : altSum (16/u) (n+1) normalizedQ=0) : u ≤ b.uUpper := by
  obtain ⟨t,ht,htr⟩ := b.root
  have h : t ≤ 16/u := root_anti_le hn hm hnm (by positivity) (b.lower_pos.trans_le ht.1) hr htr
  have hu' := (le_div_iff₀ hu).mp (ht.1.trans h)
  exact (le_div_iff₀ b.lower_pos).mpr (by rwa [mul_comm])

private def crossingValue (a : ℤ) (u : ℝ) : ℝ := u^3+(a:ℝ)*u*(16-u)

lemma crossingValue_strict {a : ℤ} (ha : a ≤ 46) :
    StrictMonoOn (crossingValue a) (Set.Icc (383/24 : ℝ) 16) := by
  intro u hu v hv huv
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hv0 : 0 ≤ v := by linarith [hv.1]
  have ha' : (a:ℝ) ≤ 46 := by exact_mod_cast ha
  have hs : 0 ≤ u+v-16 := by linarith [hu.1,hv.1]
  have hterm := mul_le_mul_of_nonneg_right ha' hs
  have hbig : 0 < v^2+u*v+u^2-(a:ℝ)*(u+v-16) := by
    have hup := mul_le_mul hu.1 hu.1 (by norm_num) hu0
    have hvp := mul_le_mul hv.1 hv.1 (by norm_num) hv0
    have hmix := mul_le_mul hu.1 hv.1 (by norm_num) hu0
    nlinarith [hu.2,hv.2]
  have hmul := mul_pos (sub_pos.mpr huv) hbig
  unfold crossingValue
  nlinarith only [hmul]

private def eligibleDegree (n : ℕ) : Prop := n % 8 = 3 ∨ n % 8 = 5
private instance : DecidablePred eligibleDegree := fun n => inferInstanceAs (Decidable (n % 8=3 ∨ n % 8=5))

private def followingDegree (n : ℕ) : ℕ := n + if n % 8=3 then 2 else 6

lemma adjacent_eligible {n m : ℕ} (hn : eligibleDegree n) (hm : eligibleDegree m)
    (hnm : n < m) : followingDegree n ≤ m := by
  unfold eligibleDegree at hn hm
  unfold followingDegree
  rcases hn with hn | hn <;> rcases hm with hm | hm <;> simp [hn] <;> omega

private structure HighCrossing (a c : ℤ) where
  before : ℕ
  after : ℕ
  before_eligible : eligibleDegree before
  after_eligible : eligibleDegree after
  adjacent : followingDegree before = after
  left : RootBracket before
  right : RootBracket after
  leftMem : left.uUpper ∈ Set.Icc (383/24:ℝ) 16
  rightMem : right.uLower ∈ Set.Icc (383/24:ℝ) 16
  before_val : crossingValue a left.uUpper < (c:ℝ)
  after_val : (c:ℝ) < crossingValue a right.uLower

private lemma odd_of_eligible {n : ℕ} (hn : eligibleDegree n) : Odd n := by
  unfold eligibleDegree at hn
  exact ⟨n/2,by omega⟩

theorem no_cubic_of_high_crossings
    (first : RootBracket 26115)
    (hfirst : first.uLower ∈ Set.Icc (383/24:ℝ) 16)
    (hmin : (4075:ℝ) < crossingValue (-46) first.uLower)
    (hcases : ∀ i : Fin 47, ∀ j : Fin 3,
       ((4076+8*(j.val:ℤ):ℤ):ℝ) < crossingValue (-46+2*(i.val:ℤ)) first.uLower ∨
         Nonempty (HighCrossing (-46+2*(i.val:ℤ)) (4076+8*(j.val:ℤ))))
    {n : ℕ} (hn : 26115 ≤ n) (he : eligibleDegree n)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  intro hdiv
  have ho := odd_of_eligible he
  obtain ⟨a,b,c,ha,hb,hc,ha',hb',hc',hmiddle,u,hu,hu16,hr,hval⟩ :=
    cubic_candidate_with_root (by omega) ho hg hd hdiv
  have hbe := hmiddle (by omega)
  have haBounds := abs_lt.mp ha'
  have hcBounds := abs_lt.mp hc'
  have ha46 : a ≤ 46 := by omega
  have ha46' : (-46:ℤ) ≤ a := by omega
  have hU := first.lower_of_later (odd_of_eligible (by decide)) ho hn hu hr
  have hUm : u ∈ Set.Icc (383/24:ℝ) 16 := ⟨hfirst.1.trans hU,hu16.le⟩
  rw [hbe] at hval
  have hVal : (c:ℝ) = crossingValue a u := by
    dsimp [crossingValue]
    push_cast at hval
    linarith only [hval]
  have hlow : (4075:ℝ) < c := by
    rw [hVal]
    have hz : 0 ≤ first.uLower * (16-first.uLower) :=
      mul_nonneg (by linarith [hfirst.1]) (sub_nonneg.mpr hfirst.2)
    have haR : (-46:ℝ) ≤ a := by exact_mod_cast ha46'
    have hv : crossingValue (-46) first.uLower ≤ crossingValue a first.uLower := by
      unfold crossingValue
      push_cast
      have hh := mul_le_mul_of_nonneg_right haR hz
      linarith only [hh]
    exact (hmin.trans_le hv).trans_le ((crossingValue_strict ha46).monotoneOn hfirst hUm hU)
  have hlow' : (4075:ℤ) < c := by exact_mod_cast hlow
  let i : ℕ := ((a+46)/2).toNat
  let j : ℕ := ((c-4076)/8).toNat
  have hi : i < 47 := by dsimp [i]; omega
  have hj : j < 3 := by dsimp [j]; omega
  have hai : -46+2*(i:ℤ) = a := by dsimp [i]; omega
  have hcj : 4076+8*(j:ℤ) = c := by dsimp [j]; omega
  have hcase := hcases ⟨i,hi⟩ ⟨j,hj⟩
  change ((4076+8*(j:ℤ):ℤ):ℝ) < crossingValue (-46+2*(i:ℤ)) first.uLower ∨
      Nonempty (HighCrossing (-46+2*(i:ℤ)) (4076+8*(j:ℤ))) at hcase
  rw [hai,hcj] at hcase
  rcases hcase with hlt | hw
  · have h := (crossingValue_strict ha46).monotoneOn hfirst hUm hU
    rw [← hVal] at h
    exact (not_lt_of_ge h) hlt
  obtain ⟨w⟩ := hw
  by_cases hnw : n ≤ w.before
  · have hu' := w.left.upper_of_earlier ho (odd_of_eligible w.before_eligible) hnw hu hr
    have hv := (crossingValue_strict ha46).monotoneOn hUm w.leftMem hu'
    rw [← hVal] at hv
    exact (not_lt_of_ge hv) w.before_val
  · have hw : w.after ≤ n := w.adjacent ▸ adjacent_eligible w.before_eligible he (by omega)
    have hu' := w.right.lower_of_later (odd_of_eligible w.after_eligible) ho hw hu hr
    have hv := (crossingValue_strict ha46).monotoneOn w.rightMem hUm hu'
    rw [← hVal] at hv
    exact (not_lt_of_ge hv) w.after_val

end OMA.A115257Cubic

/- Construct a real bracket from two checked dyadic signs. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

private noncomputable def checkedRootBracket (n K L R : ℕ) (start : Interval)
    (hn : 127 ≤ n) (hm : Even (n+1)) (hk : K ≤ 100)
    (hL : 0 < L) (hlr : L ≤ R) (hstart : approxCoeff (n+1) anchor128 = start)
    (hPos : certifiedSignFrom (2^160) L (n+1) K 100 base100 start true = true)
    (hNeg : certifiedSignFrom (2^160) R (n+1) K 100 base100 start false = true) :
    RootBracket n := by
  have hI : Contains (2^160) start (normalizedQ (n+1)) := by
    rw [← hstart]
    exact approxCoeff_sound (by decide) (by omega) anchor128_sound
  let l : ℝ := (L:ℝ)/((2^160:ℤ):ℝ)
  let r : ℝ := (R:ℝ)/((2^160:ℤ):ℝ)
  have hl : 0 < l := div_pos (by exact_mod_cast hL) (by positivity)
  have hlr' : l ≤ r := div_le_div_of_nonneg_right (by exact_mod_cast hlr) (by positivity)
  have hp := certifiedSignFrom_pos (by decide) hm hk base100_sound hI hPos
  have hq := certifiedSignFrom_neg (by decide) hm hk base100_sound hI hNeg
  exact ⟨l,r,hl,hlr',by simpa only [l,Int.cast_natCast] using hp,by simpa only [r,Int.cast_natCast] using hq⟩

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket26115 : RootBracket 26115 :=
  checkedRootBracket 26115 6 1462737837118494906620317926317939820593521098752 1462737837118494917712260678314947083689674145792
    ⟨682048608454586106605709779910274455323, 682048608454586106608043257272123860593⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket26365 : RootBracket 26365 :=
  checkedRootBracket 26365 6 1462727167590651634734016921486281056778069213184 1462727167590651645825959673483288319874222260224
    ⟨669175987784418593088603688290364990136, 669175987784418593090893124848451783995⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket26371 : RootBracket 26371 :=
  checkedRootBracket 26371 6 1462726913885381371431844307624709808044487213056 1462726913885381382523787059621717071140640260096
    ⟨668871535785621757248896938086277072746, 668871535785621757251185333029678115769⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket26573 : RootBracket 26573 :=
  checkedRootBracket 26573 6 1462718436047334269455473426690906438564055089152 1462718436047334280547416178687913701660208136192
    ⟨658741681388815929444176821489749143841, 658741681388815929446430559393137545342⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket26579 : RootBracket 26579 :=
  checkedRootBracket 26579 6 1462718186103980577704748183279407694787364519936 1462718186103980588796690935276414957883517566976
    ⟨658444321639075464810945184039648435926, 658444321639075464813197904592901167763⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket27405 : RootBracket 27405 :=
  checkedRootBracket 27405 6 1462684771357790763422321277528110475796482621440 1462684771357790774831176679582175089266811469824
    ⟨619353104288531410075501603236204469745, 619353104288531410077620581898331119212⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket27411 : RootBracket 27411 :=
  checkedRootBracket 27411 6 1462684535643621248767027472038025082160673718272 1462684535643621259858970224035032345256826765312
    ⟨619082009350388302850217948077436016098, 619082009350388302852335999248628401710⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket28445 : RootBracket 28445 :=
  checkedRootBracket 28445 6 1462645328126416686987106449849736124236392562688 1462645328126416698079049201846743387332545609728
    ⟨574894214681137524852694274827143529925, 574894214681137524854661147303368147515⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket28451 : RootBracket 28451 :=
  checkedRootBracket 28451 6 1462645108529586676484167231830954112535469490176 1462645108529586687893022633885018726005798338560
    ⟨574651776481294411103342264231786924649, 574651776481294411105308307259723005637⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket29491 : RootBracket 29491 :=
  checkedRootBracket 29491 6 1462608330494520189864361348651160193769297412096 1462608330494520200956304100648167456865450459136
    ⟨534838393979553892214814833929745902970, 534838393979553892216644664339380529442⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket29493 : RootBracket 29493 :=
  checkedRootBracket 29493 6 1462608262145471202078544677922905729163358896128 1462608262145471213170487429919912992259511943168
    ⟨534765862762679254952110661687107553768, 534765862762679254953940243947342699975⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket30539 : RootBracket 30539 :=
  checkedRootBracket 30539 6 1462573683721550167152747562943921200998333284352 1462573683721550178244690314940928464094486331392
    ⟨498762269807400700168212962282386248439, 498762269807400700169919366270479260015⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket30541 : RootBracket 30541 :=
  checkedRootBracket 30541 6 1462573619765320205908923280717873318141817257984 1462573619765320217000866032714880581237970305024
    ⟨498696951788425386656885972446635257303, 498696951788425386658592152963678390045⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket31589 : RootBracket 31589 :=
  checkedRootBracket 31589 6 1462541167594930480089981045701491565620807860224 1462541167594930491181923797698498828716960907264
    ⟨466157844735730136993225145453546889132, 466157844735730136994820000665119049120⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket31595 : RootBracket 31595 :=
  checkedRootBracket 31595 6 1462540987700059315044592290502615893399499177984 1462540987700059326136535042499623156495652225024
    ⟨465980820670190967435955093018366485065, 465980820670190967437549342581537170890⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket32643 : RootBracket 32643 :=
  checkedRootBracket 32643 6 1462510532417890160302282590815514483678334943232 1462510532417890171394225342812521746774487990272
    ⟨436542031775478988502781510852749957846, 436542031775478988504275042158314744478⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket32645 : RootBracket 32645 :=
  checkedRootBracket 32645 6 1462510476076866818490244494591464969478466437120 1462510476076866829582187246588472232574619484160
    ⟨436488546472163885203627933675406832272, 436488546472163885205121281992922189062⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket33699 : RootBracket 33699 :=
  checkedRootBracket 33699 6 1462481670680672984524823682387588863816416362496 1462481670680672995616766434384596126912569409536
    ⟨409612803477773892940630412251637960609, 409612803477773892942031811202080504768⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket33701 : RootBracket 33701 :=
  checkedRootBracket 33701 6 1462481617652262839418069614360433762927906914304 1462481617652262850510012366357441026024059961344
    ⟨409564189976625977949684377095360059270, 409564189976625977951085609725538911470⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket34757 : RootBracket 34757 :=
  checkedRootBracket 34757 6 1462454430632786694447060037744398680717279625216 1462454430632786705539002789741405943813432672256
    ⟨385056321337517960463034019702265896609, 385056321337517960464351404119945469993⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket34763 : RootBracket 34763 :=
  checkedRootBracket 34763 6 1462454280655019441102006909882539960700019671040 1462454280655019452193949661879547223796172718080
    ⟨384923419656081298942341348694931058742, 384923419656081298943658278419116444284⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket35819 : RootBracket 35819 :=
  checkedRootBracket 35819 6 1462428630260126484390056298190081052161618214912 1462428630260126495481999050187088315257771261952
    ⟨362562694037863240840777948020899523647, 362562694037863240842018375504074747887⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket35821 : RootBracket 35821 :=
  checkedRootBracket 35821 6 1462428583046401433184470965982374697822215733248 1462428583046401444276413717979381960918368780288
    ⟨362522210955117010383100159740683082482, 362522210955117010384340448720009819661⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket36883 : RootBracket 36883 :=
  checkedRootBracket 36883 6 1462404201742945436155305350430140165717315551232 1462404201742945447247248102427147428813468598272
    ⟨341946914061509284756239527968948361180, 341946914061509284757409423153874796645⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket36885 : RootBracket 36885 :=
  checkedRootBracket 36885 6 1462404157088747863288013650623350861798827884544 1462404157088747874379956402620358124894980931584
    ⟨341909834210059083734363252964672267688, 341909834210059083735533021289147897697⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket37949 : RootBracket 37949 :=
  checkedRootBracket 37949 6 1462381037022715715082538825444298746972187131904 1462381037022715726174481577441306010068340178944
    ⟨323006727952298611246507316511461504748, 323006727952298611247612412069254032679⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket37955 : RootBracket 37955 :=
  checkedRootBracket 37955 6 1462380910147820008076814871650575094522060996608 1462380910147820019168757623647582357618214043648
    ⟨322904617335781503917767046364104063655, 322904617335781503918871792573171158299⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket39019 : RootBracket 39019 :=
  checkedRootBracket 39019 6 1462358999061478710188248347381683693730226241536 1462358999061478721280191099378690956826379288576
    ⟨305535016725675196707037183415668687033, 305535016725675196708082503405980073356⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket39021 : RootBracket 39021 :=
  checkedRootBracket 39021 6 1462358958947214029541824450679138086582740844544 1462358958947214040633767202676145349678893891584
    ⟨305503698772353640783820936807890100913, 305503698772353640784866149650801449438⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket40085 : RootBracket 40085 :=
  checkedRootBracket 40085 6 1462338159134268087892214382613396359361553498112 1462338159134268098984157134610403622457706545152
    ⟨289501252376988302117801845178023661499, 289501252376988302118792309215740020770⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket40091 : RootBracket 40091 :=
  checkedRootBracket 40091 6 1462338044824961168966762369644278243444823949312 1462338044824961180058705121641285506540976996352
    ⟨289414609133260112419146258438756676480, 289414609133260112420136426045917660762⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket41163 : RootBracket 41163 :=
  checkedRootBracket 41163 6 1462318131450259000579922064099900399667115982848 1462318131450259011671864816096907662763269029888
    ⟨274537141003722102832172160061647983106, 274537141003722102833111427726119289538⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket41165 : RootBracket 41165 :=
  checkedRootBracket 41165 6 1462318095222143167544491422400638233681760092160 1462318095222143178636434174397645496777913139200
    ⟨274510465951094272862608879777875821621, 274510465951094272863548056179597433099⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket42237 : RootBracket 42237 :=
  checkedRootBracket 42237 6 1462299147713377238933946845388443007453258317824 1462299147713377250025889597385450270549411364864
    ⟨260753345601109081560147160000487474825, 260753345601109081561039269479847546578⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket42243 : RootBracket 42243 :=
  checkedRootBracket 42243 6 1462299044243152687583086245256428598086594461696 1462299044243152698675028997253435861182747508736
    ⟨260679281316273544779958602183741953579, 260679281316273544780850458268652065394⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket43315 : RootBracket 43315 :=
  checkedRootBracket 43315 6 1462280996255024710596370461232489281652514619392 1462280996255024722005225863286553895122843467776
    ⟨247936354222633988450078436124773531959, 247936354222633988450926695123599001091⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket43317 : RootBracket 43317 :=
  checkedRootBracket 43317 6 1462280963379155511280370901361624957307760672768 1462280963379155522372313653358632220403913719808
    ⟨247913460547621339244676827208901521850, 247913460547621339245525007882118362295⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket44395 : RootBracket 44395 :=
  checkedRootBracket 44395 6 1462263654356811260678014348752309636928737640448 1462263654356811271769957100749316900024890687488
    ⟨236020388201019669747073736125496721233, 236020388201019669747881227301308802956⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket44397 : RootBracket 44397 :=
  checkedRootBracket 44397 6 1462263622988270264446007996135631671573291728896 1462263622988270275537950748132638934669444775936
    ⟨235999124923404655367748411354804216342, 235999124923404655368555829783049133050⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket45477 : RootBracket 45477 :=
  checkedRootBracket 45477 6 1462247068323867850120845771072120765734786695168 1462247068323867861212788523069128028830939742208
    ⟨224923473670871585559036127680803533470, 224923473670871585559805653235805756961⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket45483 : RootBracket 45483 :=
  checkedRootBracket 45483 6 1462246978447066295972125694893495103675034501120 1462246978447066307064068446890502366771187548160
    ⟨224864137056298907888073482108918767611, 224864137056298907888842804656913693107⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket46557 : RootBracket 46557 :=
  checkedRootBracket 46557 6 1462231246439840707462728943479395105240493588480 1462231246439840718554671695476402368336646635520
    ⟨214609598295236168767774345636527491208, 214609598295236168768508584564735601417⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket46563 : RootBracket 46563 :=
  checkedRootBracket 46563 6 1462231160495149418692107698514613475351656923136 1462231160495149429784050450511620738447809970176
    ⟨214554295600091566474867156954439947160, 214554295600091566475601206676797375276⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket47645 : RootBracket 47645 :=
  checkedRootBracket 47645 6 1462215999388023952648962665072433397330251612160 1462215999388023963740905417069440660426404659200
    ⟨204920377403153819464371724732118902074, 204920377403153819465072814149683097657⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket47651 : RootBracket 47651 :=
  checkedRootBracket 47651 6 1462215917145760431618612126823947623230028644352 1462215917145760442710554878820954886326181691392
    ⟨204868777103730402184597596470792495389, 204868777103730402185298509349428121026⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket50915 : RootBracket 50915 :=
  checkedRootBracket 50915 6 1462173922190502003494175981726761021551578972160 1462173922190502014586118733723768284647732019200
    ⟨179444526559725487380776990341759831018, 179444526559725487381390919811367105635⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket50917 : RootBracket 50917 :=
  checkedRootBracket 50917 6 1462173898033580904506471356252832557342184701952 1462173898033580915598414108249839820438337748992
    ⟨179430430263729742389066925720154872090, 179430430263729742389680806962425877330⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket54197 : RootBracket 54197 :=
  checkedRootBracket 54197 6 1462136572805316185349278733633806336968146026496 1462136572805316196441221485630813600064299073536
    ⟨158369992443424141280716503710494816593, 158369992443424141281258331356768209902⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket54203 : RootBracket 54203 :=
  checkedRootBracket 54203 6 1462136508478814687714427925318669689822010933248 1462136508478814698806370677315676952918163980288
    ⟨158334933908696407285432247794847778407, 158334933908696407285973955496155207863⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket57501 : RootBracket 57501 :=
  checkedRootBracket 57501 6 1462103091728326356848743079733372486631804633088 1462103091728326367940685831730379749727957680128
    ⟨140693518949296822034099722464304804407, 140693518949296822034581073994617287268⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket57507 : RootBracket 57507 :=
  checkedRootBracket 57507 6 1462103034268745350865496560923854301959659978752 1462103034268745362274351962977918915429988827136
    ⟨140664162758737905221631207013488954240, 140664162758737905222112458108135635239⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket60813 : RootBracket 60813 :=
  checkedRootBracket 60813 6 1462073021932217760435191977797836200685799997440 1462073021932217771527134729794843463781953044480
    ⟨125786307180785545810399807459029095485, 125786307180785545810830157285417667641⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket60819 : RootBracket 60819 :=
  checkedRootBracket 60819 6 1462072970296019723136346946075764486954534567936 1462072970296019734228289698072771750050687614976
    ⟨125761490578971010567261971183905241574, 125761490578971010567692236105819536652⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket64141 : RootBracket 64141 :=
  checkedRootBracket 64141 6 1462045798918735309092719256829756755630373208064 1462045798918735320184662008826764018726526255104
    ⟨113072234626518417162023127188127980634, 113072234626518417162409978647809939064⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket64147 : RootBracket 64147 :=
  checkedRootBracket 64147 6 1462045752275293897908514605316452860311745069056 1462045752275293909000457357313460123407898116096
    ⟨113051083692109714534872611930027502566, 113051083692109714535259391026499547703⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket67485 : RootBracket 67485 :=
  checkedRootBracket 67485 6 1462021032197339345425093785158757220120893849600 1462021032197339356517036537155764483217046896640
    ⟨102144271237200672134482372537966677716, 102144271237200672134831836405526908399⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket67491 : RootBracket 67491 :=
  checkedRootBracket 67491 6 1462020989866634586207225691144885096025581158400 1462020989866634597299168443141892359121734205440
    ⟨102126111078635519031178316529617182957, 102126111078635519031527718266240741255⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket70843 : RootBracket 70843 :=
  checkedRootBracket 70843 6 1461998412872855832723626211299090587423357272064 1461998412872855843815568963296097850519510319104
    ⟨92690584747207220651713976893773285105, 92690584747207220652031097079172202302⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket70845 : RootBracket 70845 :=
  checkedRootBracket 70845 6 1461998400011449946431824914671751645270372253696 1461998400011449957523767666668758908366525300736
    ⟨92685351511245915808877405057583834969, 92685351511245915809194507338631810683⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket74205 : RootBracket 74205 :=
  checkedRootBracket 74205 6 1461977728953258411129274564706151501560822104064 1461977728953258422221217316703158764656975151104
    ⟨84481978059002783034121751684202617555, 84481978059002783034410787950593691670⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket74211 : RootBracket 74211 :=
  checkedRootBracket 74211 6 1461977693640635052077790884460072185579127701504 1461977693640635063169733636457079448675280748544
    ⟨84468318081941732741270765853148552519, 84468318081941732741559755384971385864⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket77587 : RootBracket 77587 :=
  checkedRootBracket 77587 6 1461958652697717039203482012089820178832655646720 1461958652697717050295424764086827441928808693760
    ⟨77277546037281436693133464194684018780, 77277546037281436693397852101970949832⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket77589 : RootBracket 77589 :=
  checkedRootBracket 77589 6 1461958641886930616265348736559021529418747084800 1461958641886930627357291488556028792514900131840
    ⟨77273562228666738947918578928224512560, 77273562228666738948182953205797811616⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket80973 : RootBracket 80973 :=
  checkedRootBracket 80973 6 1461941081639436798609373106003460765929200156672 1461941081639436809701315858000468029025353203712
    ⟨70949859975145051731501953273037013227, 70949859975145051731744692412192386075⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket80979 : RootBracket 80979 :=
  checkedRootBracket 80979 6 1461941051750208430277280801401966632016596172800 1461941051750208441369223553398973895112749219840
    ⟨70939346759435734166059409818974149765, 70939346759435734166302112989504187362⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket84373 : RootBracket 84373 :=
  checkedRootBracket 84373 6 1461924796149792403106554167168480866517131460608 1461924796149792414198496919165488129613284507648
    ⟨65347010205276126282119443004284562637, 65347010205276126282343013241197826706⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket84379 : RootBracket 84379 :=
  checkedRootBracket 84379 6 1461924768519796136028970139229027640433709154304 1461924768519796147120912891226034903529862201344
    ⟨65337717358216235773791959428830616561, 65337717358216235774015497872337996382⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket87787 : RootBracket 87787 :=
  checkedRootBracket 87787 6 1461909658580041311919724766152336256110130364416 1461909658580041323011667518149343519206283411456
    ⟨60363295216454259044249013306924462857, 60363295216454259044455532873313413811⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket87789 : RootBracket 87789 :=
  checkedRootBracket 87789 6 1461909650042053705615411910709562033463105683456 1461909650042053716707354662706569296559258730496
    ⟨60360544917882636577208663243813205308, 60360544917882636577415173400668325895⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket91205 : RootBracket 91205 :=
  checkedRootBracket 91205 6 1461895590060730196874484210472856729158017875968 1461895590060730207966426962469863992254170923008
    ⟨55923798556963845184977443266984468967, 55923798556963845185168774084617814595⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket91211 : RootBracket 91211 :=
  checkedRootBracket 91211 6 1461895566251259011187033027488086002341207080960 1461895566251259022278975779485093265437360128000
    ⟨55916441422898640543274408100100595005, 55916441422898640543465713746938814835⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket94637 : RootBracket 94637 :=
  checkedRootBracket 94637 6 1461882442827229956352122486535438128453422940160 1461882442827229967444065238532445391549575987200
    ⟨51941273071304123286052267896026341072, 51941273071304123286229973389967828382⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket94643 : RootBracket 94643 :=
  checkedRootBracket 94643 6 1461882420641133812163546128914200777175269900288 1461882420641133823255488880911208040271422947328
    ⟨51934687641651376956328508412136112432, 51934687641651376956506191375497194990⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket98077 : RootBracket 98077 :=
  checkedRootBracket 98077 6 1461870149023225406685433684737523832605366026240 1461870149023225417777376436734531095701519073280
    ⟨48361603954355296827443985163924785863, 48361603954355296827609443617488552465⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket98083 : RootBracket 98083 :=
  checkedRootBracket 98083 6 1461870128301179592512169206907919585429784887296 1461870128301179603604111958904926848525937934336
    ⟨48355687415475739310353905544432098759, 48355687415475739310519343755876220499⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket101525 : RootBracket 101525 :=
  checkedRootBracket 101525 6 1461858627164362804306664417267167926851301539840 1461858627164362815398607169264175189947454586880
    ⟨45132514959872775157071111491636658315, 45132514959872775157225522336606815803⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket101531 : RootBracket 101531 :=
  checkedRootBracket 101531 6 1461858607767249307519789263023182022655105564672 1461858607767249318611732015020189285751258611712
    ⟨45127180968192008995758788034095181495, 45127180968192008995913180630001150488⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket104981 : RootBracket 104981 :=
  checkedRootBracket 104981 6 1461847805885134772820504067712418744794739638272 1461847805885134783912446819709426007890892685312
    ⟨42209924767442608400722149570313402922, 42209924767442608400866561424057038489⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket104987 : RootBracket 104987 :=
  checkedRootBracket 104987 6 1461847787690932236596622559168768509032636874752 1461847787690932247688565311165775772128789921792
    ⟨42205100391243070934899522629032711138, 42205100391243070935043917977247991221⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket108445 : RootBracket 108445 :=
  checkedRootBracket 108445 6 1461837622409616896723335292354950870195700236288 1461837622409616907815278044351958133291853283328
    ⟨39556453934607230735509997130448950233, 39556453934607230735645330724898459082⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket108451 : RootBracket 108451 :=
  checkedRootBracket 108451 6 1461837605310848611050754838052051906754206760960 1461837605310848622142697590049059169850359808000
    ⟨39552077237254221261414874400298071297, 39552077237254221261550193020852660758⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket111917 : RootBracket 111917 :=
  checkedRootBracket 111917 6 1461828021292083672612450988946054121546955358208 1461828021292083683704393740943061384643108405248
    ⟨37140239651630323951195658000007783451, 37140239651630323951322725055590687134⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket111923 : RootBracket 111923 :=
  checkedRootBracket 111923 6 1461828005193710048124025642199708976313813434368 1461828005193710059215968394196716239409966481408
    ⟨37136257767126804304190854238011835352, 37136257767126804304317907670464024766⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket115397 : RootBracket 115397 :=
  checkedRootBracket 115397 6 1461818953373431285461984571514479461228668256256 1461818953373431296553927323511486724324821303296
    ⟨34933987882930887265323107440812346156, 34933987882930887265442626297494198729⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket115403 : RootBracket 115403 :=
  checkedRootBracket 115403 6 1461818938191098946062397619859897517136846782464 1461818938191098957154340371856904780232999829504
    ⟨34930355472556656558258997751537960810, 34930355472556656558378504180736973970⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket118885 : RootBracket 118885 :=
  checkedRootBracket 118885 6 1461810374911387286008600581476946948103350517760 1461810374911387297100543333473954211199503564800
    ⟨32914210092765516505409298792122170252, 32914210092765516505521907429076434404⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket118891 : RootBracket 118891 :=
  checkedRootBracket 118891 6 1461810360569966231297597200559566241488357556224 1461810360569966242389539952556573504584510603264
    ⟨32910888099034756724681883559568475993, 32910888099034756724794480831061289388⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket122381 : RootBracket 122381 :=
  checkedRootBracket 122381 6 1461802246851596570460552019633096847428209868800 1461802246851596581552494771630104110524362915840
    ⟨31060604604421628518744411805785286164, 31060604604421628518850678744521514475⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket122387 : RootBracket 122387 :=
  checkedRootBracket 122387 6 1461802233283951533593893916939287571747928276992 1461802233283951545002749318993352185218257125376
    ⟨31057559238735603589311241466702429474, 31057559238735603589417497986398432787⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket125885 : RootBracket 125885 :=
  checkedRootBracket 125885 6 1461794534213617241372167672062827287528154857472 1461794534213617252464110424059834550624307904512
    ⟨29355552110604316706358169343606020244, 29355552110604316706458602825099219094⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket125891 : RootBracket 125891 :=
  checkedRootBracket 125891 6 1461794521359570592097408716683734952678768246784 1461794521359570603189351468680742215774921293824
    ⟨29352754025880326937927610623583385742, 29352754025880326938028034532053080064⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket129397 : RootBracket 129397 :=
  checkedRootBracket 129397 6 1461787205571196468335497325254043830305012318208 1461787205571196479427440077251051093401165365248
    ⟨27783701892282061786325377191606386839, 27783701892282061786420432937766346238⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket129403 : RootBracket 129403 :=
  checkedRootBracket 129403 6 1461787193376648665507239568055011414133547466752 1461787193376648676599182320052018677229700513792
    ⟨27781125502965509750162783342243609547, 27781125502965509750257830273861509976⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket132917 : RootBracket 132917 :=
  checkedRootBracket 132917 6 1461780232610328865962263243047503932290192375808 1461780232610328877054205995044511195386345422848
    ⟨26331630582090453328210088234472079861, 26331630582090453328300176042147712396⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket132923 : RootBracket 132923 :=
  checkedRootBracket 132923 6 1461780221026509202196774569797424691817180299264 1461780221026509213288717321794431954913333346304
    ⟨26329253502331252849329824203741051063, 26329253502331252849419903878767871406⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket136437 : RootBracket 136437 :=
  checkedRootBracket 136437 6 1461773604442831701843406471434748995485877403648 1461773604442831713252261873488813608956206252032
    ⟨24990489647143371785488033152241650810, 24990489647143371785573532544997942682⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Checked endpoint signs for selected high odd degrees. -/

namespace OMA.A115257Cubic

open OMA.A115257Cubic.Dyadic

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket136443 : RootBracket 136443 :=
  checkedRootBracket 136443 6 1461773593424420484196867067863854793198332280832 1461773593424420495288809819860862056294485327872
    ⟨24988291837722925590353358970093463597, 24988291837722925590438850843534468116⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket139971 : RootBracket 139971 :=
  checkedRootBracket 139971 6 1461767271313669362313232992154229007297892319232 1461767271313669373405175744151236270394045366272
    ⟨23744510393728311971093474589356420861, 23744510393728311971174711141685890489⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket139973 : RootBracket 139973 :=
  checkedRootBracket 139973 6 1461767267816270448588343112064856626490542915584 1461767267816270459680285864061863889586695962624
    ⟨23743831861008271636394441608744547003, 23743831861008271636475675839625483695⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket143509 : RootBracket 143509 :=
  checkedRootBracket 143509 6 1461761230472938578756550227123065452607121129472 1461761230472938589848492979120072715703274176512
    ⟨22588184265648712336311248463318614907, 22588184265648712336388528903415992233⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket143515 : RootBracket 143515 :=
  checkedRootBracket 143515 6 1461761220470745922353584810891103274302462492672 1461761220470745933445527562888110537398615539712
    ⟨22586295616545352546228139249846403895, 22586295616545352546305413228351641691⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket147053 : RootBracket 147053 :=
  checkedRootBracket 147053 6 1461755458709846870596391507127614301344895074304 1461755458709846881688334259124621564441048121344
    ⟨21512558162871930571586273235735024306, 21512558162871930571659873660757917324⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket147059 : RootBracket 147059 :=
  checkedRootBracket 147059 6 1461755449164192720527568230282211491752154497024 1461755449164192731619510982279218754848307544064
    ⟨21510802795439308539001750643391631473, 21510802795439308539075345062815927886⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket150597 : RootBracket 150597 :=
  checkedRootBracket 150597 6 1461749947342463603995362093793555344779552751616 1461749947342463615087304845790562607875705798656
    ⟨20511972245281461542581951935265239134, 20511972245281461542652129078489239458⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket150603 : RootBracket 150603 :=
  checkedRootBracket 150603 6 1461749938222405505496540563030892912011756175360 1461749938222405516588483315027900175107909222400
    ⟨20510337907930700610187405172275101962, 20510337907930700610257576723977966767⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket154157 : RootBracket 154157 :=
  checkedRootBracket 154157 6 1461744655662233645107744618016551471996844638208 1461744655662233656199687370013558735092997685248
    ⟨19575541189602308494248749157494971708, 19575541189602308494315722510487200684⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def highBracket154163 : RootBracket 154163 :=
  checkedRootBracket 154163 6 1461744646941314752159723609648409965451271995392 1461744646941314763251666361645417228547425042432
    ⟨19574017481273874724746702383898381619, 19574017481273874724813670523862028193⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.A115257Cubic

/- Complete kernel proof of cubic exclusion above degree 26112. -/

namespace OMA.A115257Cubic

open Polynomial OeisA115257


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_0_0 : HighCrossing (-46) 4076 where
  before := 26573
  after := 26579
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket26573
  right := highBracket26579
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket26573, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket26579, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket26573]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26579]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_0_1 : HighCrossing (-46) 4084 where
  before := 46557
  after := 46563
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket46557
  right := highBracket46563
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket46557, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket46563, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket46557]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket46563]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_0_2 : HighCrossing (-46) 4092 where
  before := 154157
  after := 154163
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket154157
  right := highBracket154163
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket154157, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket154163, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket154157]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket154163]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_1_1 : HighCrossing (-44) 4084 where
  before := 45477
  after := 45483
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket45477
  right := highBracket45483
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket45477, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket45483, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket45477]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket45483]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_1_2 : HighCrossing (-44) 4092 where
  before := 150597
  after := 150603
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket150597
  right := highBracket150603
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket150597, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket150603, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket150597]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket150603]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_2_1 : HighCrossing (-42) 4084 where
  before := 44395
  after := 44397
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket44395
  right := highBracket44397
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket44395, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket44397, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket44395]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket44397]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_2_2 : HighCrossing (-42) 4092 where
  before := 147053
  after := 147059
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket147053
  right := highBracket147059
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket147053, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket147059, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket147053]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket147059]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_3_1 : HighCrossing (-40) 4084 where
  before := 43315
  after := 43317
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket43315
  right := highBracket43317
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket43315, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket43317, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket43315]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket43317]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_3_2 : HighCrossing (-40) 4092 where
  before := 143509
  after := 143515
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket143509
  right := highBracket143515
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket143509, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket143515, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket143509]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket143515]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_4_1 : HighCrossing (-38) 4084 where
  before := 42237
  after := 42243
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket42237
  right := highBracket42243
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket42237, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket42243, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket42237]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket42243]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_4_2 : HighCrossing (-38) 4092 where
  before := 139971
  after := 139973
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket139971
  right := highBracket139973
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket139971, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket139973, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket139971]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket139973]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_5_1 : HighCrossing (-36) 4084 where
  before := 41163
  after := 41165
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket41163
  right := highBracket41165
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket41163, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket41165, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket41163]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket41165]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_5_2 : HighCrossing (-36) 4092 where
  before := 136437
  after := 136443
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket136437
  right := highBracket136443
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket136437, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket136443, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket136437]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket136443]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_6_1 : HighCrossing (-34) 4084 where
  before := 40085
  after := 40091
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket40085
  right := highBracket40091
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket40085, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket40091, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket40085]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket40091]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_6_2 : HighCrossing (-34) 4092 where
  before := 132917
  after := 132923
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket132917
  right := highBracket132923
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket132917, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket132923, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket132917]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket132923]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_7_1 : HighCrossing (-32) 4084 where
  before := 39019
  after := 39021
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket39019
  right := highBracket39021
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket39019, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket39021, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket39019]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket39021]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_7_2 : HighCrossing (-32) 4092 where
  before := 129397
  after := 129403
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket129397
  right := highBracket129403
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket129397, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket129403, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket129397]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket129403]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_8_1 : HighCrossing (-30) 4084 where
  before := 37949
  after := 37955
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket37949
  right := highBracket37955
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket37949, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket37955, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket37949]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket37955]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_8_2 : HighCrossing (-30) 4092 where
  before := 125885
  after := 125891
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket125885
  right := highBracket125891
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket125885, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket125891, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket125885]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket125891]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_9_1 : HighCrossing (-28) 4084 where
  before := 36883
  after := 36885
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket36883
  right := highBracket36885
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket36883, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket36885, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket36883]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket36885]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_9_2 : HighCrossing (-28) 4092 where
  before := 122381
  after := 122387
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket122381
  right := highBracket122387
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket122381, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket122387, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket122381]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket122387]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_10_1 : HighCrossing (-26) 4084 where
  before := 35819
  after := 35821
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket35819
  right := highBracket35821
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket35819, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket35821, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket35819]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket35821]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_10_2 : HighCrossing (-26) 4092 where
  before := 118885
  after := 118891
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket118885
  right := highBracket118891
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket118885, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket118891, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket118885]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket118891]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_11_1 : HighCrossing (-24) 4084 where
  before := 34757
  after := 34763
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket34757
  right := highBracket34763
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket34757, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket34763, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket34757]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket34763]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_11_2 : HighCrossing (-24) 4092 where
  before := 115397
  after := 115403
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket115397
  right := highBracket115403
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket115397, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket115403, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket115397]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket115403]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_12_1 : HighCrossing (-22) 4084 where
  before := 33699
  after := 33701
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket33699
  right := highBracket33701
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket33699, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket33701, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket33699]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket33701]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_12_2 : HighCrossing (-22) 4092 where
  before := 111917
  after := 111923
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket111917
  right := highBracket111923
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket111917, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket111923, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket111917]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket111923]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_13_1 : HighCrossing (-20) 4084 where
  before := 32643
  after := 32645
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket32643
  right := highBracket32645
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket32643, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket32645, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket32643]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket32645]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_13_2 : HighCrossing (-20) 4092 where
  before := 108445
  after := 108451
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket108445
  right := highBracket108451
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket108445, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket108451, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket108445]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket108451]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_14_1 : HighCrossing (-18) 4084 where
  before := 31589
  after := 31595
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket31589
  right := highBracket31595
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket31589, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket31595, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket31589]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket31595]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_14_2 : HighCrossing (-18) 4092 where
  before := 104981
  after := 104987
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket104981
  right := highBracket104987
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket104981, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket104987, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket104981]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket104987]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_15_1 : HighCrossing (-16) 4084 where
  before := 30539
  after := 30541
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket30539
  right := highBracket30541
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket30539, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket30541, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket30539]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket30541]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_15_2 : HighCrossing (-16) 4092 where
  before := 101525
  after := 101531
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket101525
  right := highBracket101531
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket101525, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket101531, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket101525]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket101531]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_16_1 : HighCrossing (-14) 4084 where
  before := 29491
  after := 29493
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket29491
  right := highBracket29493
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket29491, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket29493, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket29491]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket29493]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_16_2 : HighCrossing (-14) 4092 where
  before := 98077
  after := 98083
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket98077
  right := highBracket98083
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket98077, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket98083, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket98077]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket98083]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_17_1 : HighCrossing (-12) 4084 where
  before := 28445
  after := 28451
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket28445
  right := highBracket28451
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket28445, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket28451, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket28445]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket28451]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_17_2 : HighCrossing (-12) 4092 where
  before := 94637
  after := 94643
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket94637
  right := highBracket94643
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket94637, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket94643, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket94637]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket94643]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_18_1 : HighCrossing (-10) 4084 where
  before := 27405
  after := 27411
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket27405
  right := highBracket27411
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket27405, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket27411, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket27405]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket27411]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_18_2 : HighCrossing (-10) 4092 where
  before := 91205
  after := 91211
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket91205
  right := highBracket91211
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket91205, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket91211, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket91205]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket91211]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_19_1 : HighCrossing (-8) 4084 where
  before := 26365
  after := 26371
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket26365
  right := highBracket26371
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket26365, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket26371, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket26365]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26371]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_19_2 : HighCrossing (-8) 4092 where
  before := 87787
  after := 87789
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket87787
  right := highBracket87789
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket87787, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket87789, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket87787]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket87789]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_20_2 : HighCrossing (-6) 4092 where
  before := 84373
  after := 84379
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket84373
  right := highBracket84379
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket84373, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket84379, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket84373]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket84379]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_21_2 : HighCrossing (-4) 4092 where
  before := 80973
  after := 80979
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket80973
  right := highBracket80979
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket80973, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket80979, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket80973]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket80979]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_22_2 : HighCrossing (-2) 4092 where
  before := 77587
  after := 77589
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket77587
  right := highBracket77589
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket77587, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket77589, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket77587]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket77589]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_23_2 : HighCrossing (0) 4092 where
  before := 74205
  after := 74211
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket74205
  right := highBracket74211
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket74205, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket74211, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket74205]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket74211]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_24_2 : HighCrossing (2) 4092 where
  before := 70843
  after := 70845
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket70843
  right := highBracket70845
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket70843, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket70845, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket70843]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket70845]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_25_2 : HighCrossing (4) 4092 where
  before := 67485
  after := 67491
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket67485
  right := highBracket67491
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket67485, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket67491, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket67485]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket67491]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_26_2 : HighCrossing (6) 4092 where
  before := 64141
  after := 64147
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket64141
  right := highBracket64147
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket64141, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket64147, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket64141]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket64147]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_27_2 : HighCrossing (8) 4092 where
  before := 60813
  after := 60819
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket60813
  right := highBracket60819
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket60813, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket60819, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket60813]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket60819]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_28_2 : HighCrossing (10) 4092 where
  before := 57501
  after := 57507
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket57501
  right := highBracket57507
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket57501, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket57507, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket57501]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket57507]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_29_2 : HighCrossing (12) 4092 where
  before := 54197
  after := 54203
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket54197
  right := highBracket54203
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket54197, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket54203, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket54197]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket54203]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_30_2 : HighCrossing (14) 4092 where
  before := 50915
  after := 50917
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket50915
  right := highBracket50917
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket50915, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket50917, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket50915]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket50917]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_31_2 : HighCrossing (16) 4092 where
  before := 47645
  after := 47651
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket47645
  right := highBracket47651
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket47645, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket47651, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket47645]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket47651]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_32_2 : HighCrossing (18) 4092 where
  before := 44395
  after := 44397
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket44395
  right := highBracket44397
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket44395, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket44397, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket44395]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket44397]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_33_2 : HighCrossing (20) 4092 where
  before := 41163
  after := 41165
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket41163
  right := highBracket41165
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket41163, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket41165, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket41163]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket41165]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_34_2 : HighCrossing (22) 4092 where
  before := 37949
  after := 37955
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket37949
  right := highBracket37955
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket37949, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket37955, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket37949]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket37955]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_35_2 : HighCrossing (24) 4092 where
  before := 34757
  after := 34763
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket34757
  right := highBracket34763
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket34757, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket34763, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket34757]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket34763]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_36_2 : HighCrossing (26) 4092 where
  before := 31589
  after := 31595
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket31589
  right := highBracket31595
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket31589, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket31595, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket31589]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket31595]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private noncomputable def crossing_37_2 : HighCrossing (28) 4092 where
  before := 28445
  after := 28451
  before_eligible := by decide
  after_eligible := by decide
  adjacent := by decide
  left := highBracket28445
  right := highBracket28451
  leftMem := by norm_num [RootBracket.uUpper, checkedRootBracket, highBracket28445, Set.mem_Icc]
  rightMem := by norm_num [RootBracket.uLower, checkedRootBracket, highBracket28451, Set.mem_Icc]
  before_val := by norm_num [crossingValue, RootBracket.uUpper, checkedRootBracket, highBracket28445]
  after_val := by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket28451]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma checked_crossings (i : Fin 47) (j : Fin 3) :
    ((4076+8*(j.val:ℤ):ℤ):ℝ) < crossingValue (-46+2*(i.val:ℤ)) highBracket26115.uLower ∨
      Nonempty (HighCrossing (-46+2*(i.val:ℤ)) (4076+8*(j.val:ℤ))) := by
  fin_cases i <;> fin_cases j
  · exact Or.inr ⟨crossing_0_0⟩
  · exact Or.inr ⟨crossing_0_1⟩
  · exact Or.inr ⟨crossing_0_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_1_1⟩
  · exact Or.inr ⟨crossing_1_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_2_1⟩
  · exact Or.inr ⟨crossing_2_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_3_1⟩
  · exact Or.inr ⟨crossing_3_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_4_1⟩
  · exact Or.inr ⟨crossing_4_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_5_1⟩
  · exact Or.inr ⟨crossing_5_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_6_1⟩
  · exact Or.inr ⟨crossing_6_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_7_1⟩
  · exact Or.inr ⟨crossing_7_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_8_1⟩
  · exact Or.inr ⟨crossing_8_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_9_1⟩
  · exact Or.inr ⟨crossing_9_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_10_1⟩
  · exact Or.inr ⟨crossing_10_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_11_1⟩
  · exact Or.inr ⟨crossing_11_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_12_1⟩
  · exact Or.inr ⟨crossing_12_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_13_1⟩
  · exact Or.inr ⟨crossing_13_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_14_1⟩
  · exact Or.inr ⟨crossing_14_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_15_1⟩
  · exact Or.inr ⟨crossing_15_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_16_1⟩
  · exact Or.inr ⟨crossing_16_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_17_1⟩
  · exact Or.inr ⟨crossing_17_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_18_1⟩
  · exact Or.inr ⟨crossing_18_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_19_1⟩
  · exact Or.inr ⟨crossing_19_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_20_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_21_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_22_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_23_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_24_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_25_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_26_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_27_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_28_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_29_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_30_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_31_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_32_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_33_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_34_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_35_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_36_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inr ⟨crossing_37_2⟩
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])
  · exact Or.inl (by norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
/-- No monic rational cubic divides the A115257 polynomial in large odd degree. -/
theorem no_cubic_above_26112 {n : ℕ} (hn : 26112 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  intro hdiv
  obtain ⟨_,he⟩ := bounded_cubic_cases (by omega) ho hg hd hdiv
  have hel : eligibleDegree n := he
  have hn' : 26115 ≤ n := by omega
  have hfirst : highBracket26115.uLower ∈ Set.Icc (383/24:ℝ) 16 := by
    norm_num [RootBracket.uLower, checkedRootBracket, highBracket26115, Set.mem_Icc]
  have hmin : (4075:ℝ) < crossingValue (-46) highBracket26115.uLower := by
    norm_num [crossingValue, RootBracket.uLower, checkedRootBracket, highBracket26115]
  exact no_cubic_of_high_crossings highBracket26115 hfirst hmin checked_crossings hn' hel hg hd hdiv

end OMA.A115257Cubic

namespace OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H1_R1

open Polynomial OeisA115257

/-- The remaining degrees congruent to three modulo eight. -/
def H1 : Prop := ∀ n : ℕ, 11 ≤ n → n < 26112 → n % 8 = 3 →
  ∀ g : ℚ[X], g.Monic → g.natDegree = 3 → ¬ g ∣ polyQ n

/-- The remaining degrees congruent to five modulo eight. -/
def H2 : Prop := ∀ n : ℕ, 11 ≤ n → n < 26112 → n % 8 = 5 →
  ∀ g : ℚ[X], g.Monic → g.natDegree = 3 → ¬ g ∣ polyQ n

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h3 h5 r m hr hodd hm _ _ _ g hg hd hdiv
  have hpow : 8 ≤ 2 ^ r := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hn : 11 ≤ 2 ^ r + m := by omega
  have hnodd : Odd (2 ^ r + m) := by
    obtain ⟨w, hw⟩ := (dvd_pow_self 2 (show r ≠ 0 by omega) : 2 ∣ 2 ^ r)
    obtain ⟨v, hv⟩ := hodd
    exact ⟨w + v, by omega⟩
  have hbound : 2 ^ r + m < 26112 := by
    by_contra! hlarge
    exact OMA.A115257Cubic.no_cubic_above_26112 hlarge hnodd hg hd hdiv
  obtain ⟨_, hres | hres⟩ := OMA.A115257Cubic.bounded_cubic_cases hn hnodd hg hd hdiv
  · exact h3 _ hn hbound hres g hg hd hdiv
  · exact h5 _ hn hbound hres g hg hd hdiv

end OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H1_R1
