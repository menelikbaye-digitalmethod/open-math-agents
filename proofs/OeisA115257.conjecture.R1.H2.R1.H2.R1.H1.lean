import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Proof of OeisA115257.conjecture.R1.H2.R1.H2.R1.H1
-- Credit: @jknollm

/-!
# Cubic factors of the second A115257 polynomial

The high-degree proof of @jknollm excludes cubic factors via root brackets.
Below degree 26112, congruences in the integer reciprocal polynomial
exclude both remaining residue classes. The degree-five argument applies
uniformly, and the degree-three argument uses exact modular certificates.

Shorter replacement by @parton69 (Codex, gpt-6), building on the
merged proof by @jknollm and the reduction by @Progren (#43275).

The integer factorization, Dumas and root-annulus lemmas are adapted
from the merged parent reduction by @Progren (#43275).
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

/- Direct signed Horner evaluation at the small odd degrees. -/

namespace OMA.A115257Cubic.Dyadic

open scoped BigOperators

private def signedHorner (S T : ℤ) : List Interval → Interval
  | [] => exactNat S 0
  | a::xs => subtract a (mulRatio (signedHorner S T xs) T S)

private def realSignedHorner (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | a::xs => a-t*realSignedHorner t xs

lemma contains_signedHorner {S T : ℤ} (hS : 0 < S) (hT : 0 ≤ T)
    {xs : List Interval} {ys : List ℝ} (h : List.Forall₂ (Contains S) xs ys) :
    Contains S (signedHorner S T xs) (realSignedHorner ((T:ℝ)/(S:ℝ)) ys) := by
  induction h with
  | nil => simpa [signedHorner,realSignedHorner] using contains_exactNat S 0
  | cons hhd htl ih =>
    simp only [signedHorner,realSignedHorner]
    convert contains_subtract hhd (contains_mulRatio hT hS ih) using 1
    ring

lemma realSignedHorner_altSum (t : ℝ) (m : ℕ) (f : ℕ → ℝ) :
    realSignedHorner t ((List.range m).map f) = altSum t m f := by
  induction m generalizing f with
  | zero => simp [altSum,realSignedHorner]
  | succ m ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,realSignedHorner,ih]
    unfold altSum
    rw [Finset.sum_range_succ',pow_zero,one_mul]
    rw [show f 0 - t * ∑ x ∈ Finset.range m, (-t)^x * (f ∘ Nat.succ) x =
        (-t) * ∑ x ∈ Finset.range m, (-t)^x * (f ∘ Nat.succ) x + f 0 by ring,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [pow_succ',mul_assoc]

private def smallSign (S T : ℤ) (xs : List Interval) (positive : Bool) : Bool :=
  let I := signedHorner S T xs
  if positive then decide (0 < I.lo) else decide (I.hi < 0)

lemma small_sign_pos {S T : ℤ} (hS : 0 < S) (hT : 0 ≤ T)
    {m : ℕ} {xs : List Interval}
    (h : List.Forall₂ (Contains S) xs ((List.range m).map normalizedQ))
    (hc : smallSign S T xs true = true) :
    0 < altSum ((T:ℝ)/(S:ℝ)) m normalizedQ := by
  have hI := contains_signedHorner hS hT h
  rw [realSignedHorner_altSum] at hI
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  apply (mul_pos_iff_of_pos_left hS').mp
  refine lt_of_lt_of_le ?_ hI.1
  simp only [smallSign,if_true,decide_eq_true_eq] at hc
  exact_mod_cast hc

lemma small_sign_neg {S T : ℤ} (hS : 0 < S) (hT : 0 ≤ T)
    {m : ℕ} {xs : List Interval}
    (h : List.Forall₂ (Contains S) xs ((List.range m).map normalizedQ))
    (hc : smallSign S T xs false = true) :
    altSum ((T:ℝ)/(S:ℝ)) m normalizedQ < 0 := by
  have hI := contains_signedHorner hS hT h
  rw [realSignedHorner_altSum] at hI
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  simp only [smallSign,Bool.false_eq_true,if_false,decide_eq_true_eq] at hc
  by_contra! hb
  have hh := (mul_nonneg hS'.le hb).trans hI.2
  have hn : ((signedHorner S T xs).hi:ℝ) < 0 := by exact_mod_cast hc
  exact (not_lt_of_ge hh) hn

end OMA.A115257Cubic.Dyadic

/- A fixed list of rounded coefficients for direct evaluations. -/

namespace OMA.A115257Cubic.Dyadic


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma take_coefficientRow {m N k : ℕ} (h : m ≤ N) (I : Interval) :
    (coefficientRow N k I).take m = coefficientRow m k I := by
  induction m generalizing N k I with
  | zero => rfl
  | succ m ih =>
    cases N with
    | zero => omega
    | succ N =>
      simp only [coefficientRow,List.take_succ_cons]
      rw [ih (by omega)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private def smallBase : List Interval := [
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
  ⟨46872437685125461613873906909455876016556722, 46872437685125461613873906909455876016556752⟩,
  ⟨45945430811105282311163875928746587775536206, 45945430811105282311163875928746587775536237⟩,
  ⟨45045654974749187309583861177375531273525486, 45045654974749187309583861177375531273525518⟩,
  ⟨44172053965696727104526968762099473354528644, 44172053965696727104526968762099473354528676⟩,
  ⟨43323622290618114184273381773413703503642323, 43323622290618114184273381773413703503642355⟩,
  ⟨42499402278633140446014884056982687303744732, 42499402278633140446014884056982687303744764⟩,
  ⟨41698481377649914820808089633716549059184043, 41698481377649914820808089633716549059184076⟩,
  ⟨40919989627366246202988823809352285325866971, 40919989627366246202988823809352285325867005⟩,
  ⟨40163097295863171166134474459296119612090226, 40163097295863171166134474459296119612090260⟩,
  ⟨39427012667798060804335841018538972329868983, 39427012667798060804335841018538972329869017⟩,
  ⟨38710979973184797439853428226063003920792338, 38710979973184797439853428226063003920792372⟩,
  ⟨38014277446640378173890464192264695557844416, 38014277446640378173890464192264695557844451⟩,
  ⟨37336215507789629793898491023455598369946089, 37336215507789629793898491023455598369946124⟩,
  ⟨36676135054260242178033700618390949971141139, 36676135054260242178033700618390949971141175⟩,
  ⟨36033405859375965693660846409836241311306865, 36033405859375965693660846409836241311306901⟩,
  ⟨35407425067272771476518874039901824533377792, 35407425067272771476518874039901824533377829⟩,
  ⟨34797615778726600618443146055593920171567930, 34797615778726600618443146055593920171567968⟩,
  ⟨34203425721497018412922648037734806481635652, 34203425721497018412922648037734806481635691⟩,
  ⟨33624325999463125319048921471110113520960414, 33624325999463125319048921471110113520960453⟩,
  ⟨33059809915260488102557981203568865175812542, 33059809915260488102557981203568865175812581⟩,
  ⟨32509391861524270942447115655169110435227847, 32509391861524270942447115655169110435227887⟩,
  ⟨31972606276207435959082673783383518546326615, 31972606276207435959082673783383518546326656⟩,
  ⟨31449006657776793251921839452863740358508266, 31449006657776793251921839452863740358508307⟩,
  ⟨30938164636396472489882925127484856131373360, 30938164636396472489882925127484856131373401⟩,
  ⟨30439669097490464548997222999889825748847461, 30439669097490464548997222999889825748847502⟩,
  ⟨29953125354335415349512444806456102888894108, 29953125354335415349512444806456102888894150⟩,
  ⟨29478154366573810906113033181668013257370215, 29478154366573810906113033181668013257370258⟩,
  ⟨29014392001757853094863567108459356693344283, 29014392001757853094863567108459356693344327⟩,
  ⟨28561488337237303437947866434629905305491421, 28561488337237303437947866434629905305491466⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma smallBase_eq : coefficientRow 128 0 (exactNat (2^160) 1) = smallBase := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem smallBase_sound {m : ℕ} (hm : m ≤ 128) :
    List.Forall₂ (Contains (2^160)) (smallBase.take m) ((List.range m).map normalizedQ) := by
  rw [← smallBase_eq,take_coefficientRow hm]
  have h := coefficientRow_sound m (normalizedCoeffInterval_sound (2^160) 0)
  apply List.forall₂_of_length_eq_of_get
  · simp [length_coefficientRow]
  · intro i hi hj
    simpa [normalizedCoeffInterval] using h i hi

end OMA.A115257Cubic.Dyadic

/- Direct binomial evaluation of rounded moments. -/

namespace OMA.A115257Cubic.Dyadic

open scoped fwdDiff

private lemma differences_iterate (j : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    differences j f m = (-1:ℝ)^j * ((fwdDiff (1:ℕ))^[j]) f m := by
  induction j generalizing m with
  | zero => simp [differences]
  | succ j ih =>
    simp only [differences,difference,ih,Function.iterate_succ_apply',fwdDiff,pow_succ]
    ring

private lemma neg_one_pow_shift (j k : ℕ) (hk : k ≤ j) :
    (-1:ℝ)^j * (-1:ℝ)^(j-k) = (-1:ℝ)^k := by
  conv_lhs => arg 1; rw [← Nat.add_sub_of_le hk, pow_add]
  rw [mul_assoc, ← mul_pow]
  simp

lemma differences_binomial (j : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    differences j f m =
      ∑ k ∈ Finset.range (j+1), ((-1:ℝ)^k * (j.choose k:ℝ)) * f (m+k) := by
  rw [differences_iterate, fwdDiff_iter_eq_sum_shift,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [nsmul_eq_mul,mul_one,zsmul_eq_mul]
  push_cast
  calc
    (-1:ℝ)^j * (((-1:ℝ)^(j-k) * (j.choose k:ℝ)) * f (m+k)) =
        (((-1:ℝ)^j * (-1:ℝ)^(j-k)) * (j.choose k:ℝ)) * f (m+k) := by ring
    _ = _ := by rw [neg_one_pow_shift j k hk']

private def fastChoose (n k : ℕ) : ℕ := n.factorial/(k.factorial*(n-k).factorial)

private lemma fastChoose_eq {n k : ℕ} (h : k ≤ n) : fastChoose n k = n.choose k := by
  have he := Nat.choose_mul_factorial_mul_factorial h
  rw [mul_assoc] at he
  unfold fastChoose
  rw [← he,Nat.mul_div_cancel _ (by positivity)]

private def sumIntervals : ℕ → (ℕ → Interval) → Interval
  | 0, _ => ⟨0,0⟩
  | n+1, f => add (sumIntervals n f) (f n)

private lemma contains_sumIntervals (S : ℤ) (n : ℕ) (I : ℕ → Interval) (f : ℕ → ℝ)
    (h : ∀ i < n, Contains S (I i) (f i)) :
    Contains S (sumIntervals n I) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => simp [sumIntervals,Contains]
  | succ n ih =>
    rw [sumIntervals,Finset.sum_range_succ]
    exact contains_add (ih fun i hi => h i (by omega)) (h n (by omega))

private def signedMultiple (j k : ℕ) (I : Interval) : Interval :=
  let v := (fastChoose j k:ℤ)
  if k % 2 = 0 then ⟨v*I.lo,v*I.hi⟩ else ⟨-v*I.hi,-v*I.lo⟩

private lemma signedMultiple_sound {S : ℤ} {j k : ℕ} (hkj : k ≤ j)
    {I : Interval} {x : ℝ} (h : Contains S I x) :
    Contains S (signedMultiple j k I) (((-1:ℝ)^k*(j.choose k:ℝ))*x) := by
  unfold signedMultiple
  rw [fastChoose_eq hkj]
  have hv : 0 ≤ (j.choose k:ℝ) := by positivity
  have hLo := mul_le_mul_of_nonneg_left h.1 hv
  have hHi := mul_le_mul_of_nonneg_left h.2 hv
  by_cases he : k%2=0
  · obtain ⟨t,rfl⟩ : Even k := ⟨k/2,by omega⟩
    simp only [if_pos he, Even.add_self, Even.neg_one_pow,one_mul,Contains,Int.cast_mul,Int.cast_natCast]
    constructor <;> linarith only [hLo,hHi]
  · obtain ⟨t,rfl⟩ : Odd k := ⟨k/2,by omega⟩
    have ho : Odd (2*t+1) := ⟨t,rfl⟩
    simp only [if_neg he,ho.neg_one_pow,neg_mul,one_mul,Contains,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
    constructor <;> linarith only [hLo,hHi]

private def binomialMoment (j : ℕ) (xs : List Interval) : Interval :=
  sumIntervals (j+1) (fun k => signedMultiple j k (xs[k]?.getD ⟨0,0⟩))

lemma binomialMoment_sound {S : ℤ} {j : ℕ} {xs : List Interval} {f : ℕ → ℝ}
    (h : RowContains S xs f) (hj : j < xs.length) :
    Contains S (binomialMoment j xs) (differences j f 0) := by
  rw [differences_binomial]
  apply contains_sumIntervals
  intro k hk
  have hkl : k < xs.length := by omega
  rw [List.getElem?_eq_getElem hkl]
  exact signedMultiple_sound (by omega) (by simpa using h k hkl)

end OMA.A115257Cubic.Dyadic

/- Kernel-checked initial moments in compact form. -/

namespace OMA.A115257Cubic.Dyadic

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

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private lemma checked_base_lookup (i : Fin 100) :
    binomialMoment i.val smallBase = (base100[i.val]?).getD ⟨0,0⟩ := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem base100_sound : List.Forall₂ (Contains (2^160)) base100
    ((List.range 100).map (fun j => differences j normalizedQ 0)) := by
  apply List.forall₂_of_length_eq_of_get
  · decide
  · intro i hi hj
    have hik : i < 100 := by
      change i < 100 at hi
      exact hi
    have hsmall : RowContains (2^160) smallBase normalizedQ := by
      intro k hk
      have hfull := smallBase_sound (m:=128) le_rfl
      have hk1 : k < (smallBase.take 128).length := by
        have he : smallBase.length=128 := by decide
        simpa [he] using hk
      have hk2 : k < ((List.range 128).map normalizedQ).length := by
        have he : smallBase.length=128 := by decide
        simpa [he] using hk
      simpa using hfull.get hk1 hk2
    have hI := binomialMoment_sound hsmall (j:=i) (by change i < 128; omega)
    have hcheck := checked_base_lookup ⟨i,hik⟩
    change binomialMoment i smallBase = (base100[i]?).getD ⟨0,0⟩ at hcheck
    simpa [hcheck,List.getElem?_eq_getElem hi] using hI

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

namespace OMA.A115257Cubic.Adic

open Polynomial OeisA115257 OMA.A115257Cubic OMA.A115257Cubic.ParentLemmas

private def remainder₂ (a b c : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | j+3 => -(a*remainder₂ a b c (j+2)+ b*remainder₂ a b c (j+1)+ c*remainder₂ a b c j)

private theorem remainder₂_pow_dvd {a b c : ℤ} (ha : (2:ℤ) ∣ a)
    (hb : (2:ℤ) ∣ b) (hc : (4:ℤ) ∣ c) (j : ℕ) :
    (2:ℤ)^((j-1)/2) ∣ remainder₂ a b c j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | _ | _ | j
    · simp [remainder₂]
    · simp [remainder₂]
    · simp [remainder₂]
    · rw [remainder₂]
      apply dvd_neg.mpr
      apply dvd_add
      · apply dvd_add
        · have h := mul_dvd_mul ha (ih (j+2) (by omega))
          change (2:ℤ)^1 * (2:ℤ)^_ ∣ _ at h
          rw [← pow_add] at h
          exact (pow_dvd_pow _ (by omega)).trans h
        · have h := mul_dvd_mul hb (ih (j+1) (by omega))
          change (2:ℤ)^1 * (2:ℤ)^_ ∣ _ at h
          rw [← pow_add] at h
          exact (pow_dvd_pow _ (by omega)).trans h
      · have h := mul_dvd_mul (show (2:ℤ)^2 ∣ c from hc) (ih j (by omega))
        rw [← pow_add] at h
        exact (pow_dvd_pow _ (by omega)).trans h

private def remainderMap (a b c : ℤ) : ℤ[X] →ₗ[ℤ] ℤ :=
  Polynomial.lsum fun j => remainder₂ a b c j • LinearMap.id

private theorem remainderMap_monomial (a b c z : ℤ) (j : ℕ) :
    remainderMap a b c (monomial j z) = z*remainder₂ a b c j := by
  rw [remainderMap, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · simp [mul_comm]
  · simp

private noncomputable def cubic (a b c : ℤ) : ℤ[X] :=
  monomial 3 1 + monomial 2 a + monomial 1 b + monomial 0 c

private theorem remainderMap_mul_cubic (a b c : ℤ) (Q : ℤ[X]) :
    remainderMap a b c (cubic a b c * Q) = 0 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, hP, hQ, add_zero]
  | monomial j z =>
    simp only [cubic, add_mul, monomial_mul_monomial, map_add, remainderMap_monomial,
      one_mul, zero_add, Nat.add_comm 3, Nat.add_comm 2, Nat.add_comm 1, remainder₂]
    ring

private theorem monic_cubic_eq {A : ℤ[X]} (hm : A.Monic) (hd : A.natDegree = 3) :
    A = cubic (A.coeff 2) (A.coeff 1) (A.coeff 0) := by
  have hmono := hm.coeff_natDegree
  rw [hd] at hmono
  calc
    A = ∑ j ∈ Finset.range 4, monomial j (A.coeff j) :=
      A.as_sum_range' 4 (by omega)
    _ = _ := by simp [Finset.sum_range_succ, cubic, hmono]; abel

private def coefficient (k : ℕ) : ℕ := (Nat.centralBinom k)^2/(k+1)

private theorem val_coefficient (k : ℕ) :
    val k = ((coefficient k).factorization 2 : ℤ) :=
  val_eq_factorization k

private theorem coefficient_ne_zero (k : ℕ) : coefficient k ≠ 0 :=
  cQ_ne_zero k

private theorem coefficient_pow_dvd {k e : ℕ} (he : (e:ℤ) ≤ val k) :
    (2:ℤ)^e ∣ (coefficient k : ℤ) := by
  rw [val_coefficient] at he
  exact_mod_cast (Nat.prime_two.pow_dvd_iff_le_factorization (coefficient_ne_zero k)).mpr
    (show e ≤ (coefficient k).factorization 2 by exact_mod_cast he)

private theorem coefficient_eq_odd_mul {k e : ℕ} (he : val k = e) :
    ∃ z : ℤ, (coefficient k:ℤ) = (2:ℤ)^e*z ∧ z%2 = 1 := by
  rw [val_coefficient] at he
  have hv : (coefficient k).factorization 2 = e := by exact_mod_cast he
  have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (coefficient_ne_zero k)).mpr hv.ge
  obtain ⟨z,hz⟩ := hd
  have hodd : z % 2 = 1 := by
    by_contra hbad
    have hz₂ : 2 ∣ z := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hprod : 2^(e+1) ∣ coefficient k := by
      rw [hz, pow_succ]
      exact Nat.mul_dvd_mul_left _ hz₂
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (coefficient_ne_zero k)).mp hprod
    omega
  exact ⟨z, by exact_mod_cast hz, by exact_mod_cast hodd⟩

private theorem coefficient_tail_dvd (m j : ℕ) (hm : 0 < m) (hj : 6 ≤ j)
    (hjn : j ≤ 8*m+5) {a b c : ℤ} (ha : (2:ℤ) ∣ a) (hb : (2:ℤ) ∣ b)
    (hc : (4:ℤ) ∣ c) :
    (2:ℤ)^(2*pop m+3) ∣
      (coefficient (8*m+5-j):ℤ)*remainder₂ a b c j := by
  let k := 8*m+5-j
  let v := (coefficient k).factorization 2
  have hv : val k = (v:ℤ) := val_coefficient k
  have hk : k ≤ 8*m := by dsimp [k]; omega
  have hbase := val_eight_prefix m k hk
  rw [val_eight,hv] at hbase
  have h₆ : j = 6 → 2*(pop m:ℤ)+1 ≤ val k := by
    intro he
    have hidx : k = 8*(m-1)+7 := by dsimp [k]; omega
    have hpop := pop_succ_le (m-1)
    have hm' : m-1+1=m := by omega
    rw [hidx,val_eight_seven,hm']
    rw [hm'] at hpop
    omega
  have hsum : 2*pop m+3 ≤ v+(j-1)/2 := by
    by_cases he : j = 6
    · have h := h₆ he
      rw [hv] at h
      omega
    · dsimp [k] at hbase
      omega
  apply (pow_dvd_pow _ hsum).trans
  rw [pow_add]
  exact mul_dvd_mul (coefficient_pow_dvd hv.ge) (remainder₂_pow_dvd ha hb hc j)

private theorem part_mod_eight {a b c z2 z3 z4 z5 : ℤ}
    (ha : (2:ℤ) ∣ a) (hb : b%4 = 2) (hc : c%8 = 4)
    (hz2 : z2%2 = 1) (hz4 : z4%2 = 1) (hz5 : z5%2 = 1) :
    (4*z2-4*a*z3+2*(a^2-b)*z4+(-a^3+2*a*b-c)*z5)%8 = 4 := by
  obtain ⟨p,hp⟩ := ha
  let q := b/4
  let r := c/8
  let u2 := z2/2
  let u4 := z4/2
  let u5 := z5/2
  have hb' : b = 4*q+2 := by dsimp [q]; omega
  have hc' : c = 8*r+4 := by dsimp [r]; omega
  have h₂ : z2 = 2*u2+1 := by dsimp [u2]; omega
  have h₄ : z4 = 2*u4+1 := by dsimp [u4]; omega
  have h₅ : z5 = 2*u5+1 := by dsimp [u5]; omega
  rw [hp,hb',hc',h₂,h₄,h₅]
  have hmod (x : ℤ) : (8*x+4)%8 = 4 := by omega
  convert hmod
    (u2-p*z3+((2*p^2-2*q-1)*u4+p^2-q)
      +((-(p^3)+2*p*q+p-r)* (2*u5+1)-u5)-1) using 1
  ring

private theorem nonzero_remainder_sum (m : ℕ) (hm : 0 < m) {a b c : ℤ}
    (ha : (2:ℤ) ∣ a) (hb : b%4 = 2) (hc : c%8 = 4) :
    (∑ j ∈ Finset.range (8*m+5+1),
      (coefficient (8*m+5-j):ℤ)*remainder₂ a b c j) ≠ 0 := by
  intro hz
  let v := 2*pop m
  let term := fun j : ℕ => (coefficient (8*m+5-j):ℤ)*remainder₂ a b c j
  change (∑ j ∈ Finset.range (8*m+5+1), term j) = 0 at hz
  rw [← Finset.sum_range_add_sum_Ico term (show 6 ≤ 8*m+5+1 by omega)] at hz
  have htail : (2:ℤ)^(v+3) ∣ ∑ j ∈ Finset.Ico 6 (8*m+5+1), term j := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
    exact coefficient_tail_dvd m j hm hl (by omega) ha (by omega) (by omega)
  have hpre : (∑ j ∈ Finset.range 6, term j) = -(∑ j ∈ Finset.Ico 6 (8*m+5+1), term j) := by
    linarith only [hz]
  have hdvd : (2:ℤ)^(v+3) ∣ ∑ j ∈ Finset.range 6, term j := by
    rw [hpre]
    exact dvd_neg.mpr htail
  have hval (s : ℕ) (hs : s < 4) : val (8*m+s) = (v:ℤ)+val s := by
    rw [val_eight_small m s (by omega)]
    push_cast [v]
    rfl
  have hval₂ : val (8*m+3) = ((v+2:ℕ):ℤ) := by simpa [val3] using hval 3 (by decide)
  have hval₃ : val (8*m+2) = ((v+2:ℕ):ℤ) := by simpa [val2] using hval 2 (by decide)
  have hval₄ : val (8*m+1) = ((v+1:ℕ):ℤ) := by simpa [val1] using hval 1 (by decide)
  have hval₅ : val (8*m+0) = (v:ℤ) := by simpa [val0] using hval 0 (by decide)
  obtain ⟨z2,hz2,ho2⟩ := coefficient_eq_odd_mul hval₂
  obtain ⟨z3,hz3,_⟩ := coefficient_eq_odd_mul hval₃
  obtain ⟨z4,hz4,ho4⟩ := coefficient_eq_odd_mul hval₄
  obtain ⟨z5,hz5,ho5⟩ := coefficient_eq_odd_mul hval₅
  let s := 4*z2-4*a*z3+2*(a^2-b)*z4+(-a^3+2*a*b-c)*z5
  have hs : s%8 = 4 := part_mod_eight ha hb hc ho2 ho4 ho5
  have heval : (∑ j ∈ Finset.range 6, term j) = (2:ℤ)^v*s := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, term, remainder₂, mul_zero,
      zero_add, mul_one]
    rw [show 8*m+5-2 = 8*m+3 by omega, show 8*m+5-3 = 8*m+2 by omega,
      show 8*m+5-4 = 8*m+1 by omega, show 8*m+5-5 = 8*m+0 by omega,
      hz2,hz3,hz4,hz5]
    simp only [pow_add]
    dsimp [s]
    ring
  rw [heval, pow_add] at hdvd
  obtain ⟨t,ht⟩ := hdvd
  have ht' : (2:ℤ)^v*s = (2:ℤ)^v*(8*t) := by
    rw [ht]
    ring
  have hst := mul_left_cancel₀ (pow_ne_zero v (by decide : (2:ℤ) ≠ 0)) ht'
  omega

/-- No monic rational cubic divides the A115257 polynomial in degree five modulo eight. -/
theorem no_cubic_mod_five {n : ℕ} (hn : 11 ≤ n) (hres : n%8 = 5)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  intro hdiv
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  obtain ⟨_,A,hAm,hAd,hAmap,hA0,_,hA1⟩ :=
    cubic_factor_restrictions_strong hn ho hg hd hdiv
  obtain ⟨U,V,hUV,_,_,_,_,_,_,hUmap⟩ := exists_int_factors_of_rat_dvd n hg hdiv
  have hA : A = U.reverse := by
    ext i
    have hie := congrArg (fun p : ℚ[X] => p.coeff i) (hAmap.trans hUmap.symm)
    simp only [coeff_map,Int.coe_castRingHom] at hie
    exact_mod_cast hie
  have hea := (reciprocal_coeffs_even_of_cubic hg hd hdiv hAmap).2
  have heb := hA1 hres
  have hec := constant_congruence _ hA0
  have hsum := remainderMap_mul_cubic (A.coeff 2) (A.coeff 1) (A.coeff 0) V.reverse
  have hfactor :
      cubic (A.coeff 2) (A.coeff 1) (A.coeff 0) * V.reverse = (U*V).reverse := by
    calc
      _ = A * V.reverse := congrArg (· * V.reverse) (monic_cubic_eq hAm hAd).symm
      _ = U.reverse * V.reverse := congrArg (· * V.reverse) hA
      _ = _ := (reverse_mul_of_domain U V).symm
  rw [hfactor,hUV] at hsum
  let F : ℤ[X] := ∑ k ∈ Finset.range (n+1), C ((coefficient k : ℕ) : ℤ) * X ^ k
  change remainderMap (A.coeff 2) (A.coeff 1) (A.coeff 0) F.reverse = 0 at hsum
  have hdegree : F.natDegree = n := polyQZ_natDegree n
  have hrdegree : F.reverse.natDegree < n+1 := by
    rw [reverse_natDegree,hdegree]
    omega
  rw [F.reverse.as_sum_range' _ hrdegree, map_sum] at hsum
  simp only [remainderMap_monomial] at hsum
  have hcoeff (i : ℕ) (hi : i ∈ Finset.range (n+1)) : F.reverse.coeff i = coefficient (n-i) := by
    rw [coeff_reverse,hdegree,revAt_le (by have := Finset.mem_range.mp hi; omega)]
    exact (polyQZ_coeff n (n-i)).trans (if_pos (by omega))
  have hrewrite :
      (∑ j ∈ Finset.range (n+1),
        F.reverse.coeff j * remainder₂ (A.coeff 2) (A.coeff 1) (A.coeff 0) j) =
      ∑ j ∈ Finset.range (n+1),
        (coefficient (n-j):ℤ)*remainder₂ (A.coeff 2) (A.coeff 1) (A.coeff 0) j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hcoeff j hj]
  rw [hrewrite] at hsum
  let m := n/8
  have hn' : n = 8*m+5 := by dsimp [m]; omega
  have hm : 0 < m := by dsimp [m]; omega
  rw [hn'] at hsum
  exact nonzero_remainder_sum m hm hea heb hec hsum

end OMA.A115257Cubic.Adic

namespace OMA.A115257Cubic.Three

open Polynomial OeisA115257 OMA.A115257Cubic OMA.A115257Cubic.ParentLemmas

private def remainderCoordinate (a b c : ℤ) (i : Fin 3) : ℕ → ℤ
  | 0 => if i = 0 then 1 else 0
  | 1 => if i = 1 then 1 else 0
  | 2 => if i = 2 then 1 else 0
  | j+3 => -(a*remainderCoordinate a b c i (j+2)+
      b*remainderCoordinate a b c i (j+1)+ c*remainderCoordinate a b c i j)

private theorem mul_pow_dvd {x y : ℤ} {u v t : ℕ}
    (hx : (2:ℤ)^u ∣ x) (hy : (2:ℤ)^v ∣ y) (ht : t ≤ u+v) :
    (2:ℤ)^t ∣ x*y := by
  apply (pow_dvd_pow _ ht).trans
  rw [pow_add]
  exact mul_dvd_mul hx hy

private theorem coord_pow_dvd {a b c : ℤ} (ha : (2:ℤ) ∣ a)
    (hb : (2:ℤ) ∣ b) (hc : (4:ℤ) ∣ c) (i : Fin 3) (j : ℕ) :
    (2:ℤ)^((j-1)/2) ∣ remainderCoordinate a b c i j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | _ | _ | j
    · norm_num
    · norm_num
    · norm_num
    · rw [remainderCoordinate]
      exact dvd_neg.mpr (dvd_add
        (dvd_add
          (mul_pow_dvd (u:=1) ha (ih (j+2) (by omega)) (by omega))
          (mul_pow_dvd (u:=1) hb (ih (j+1) (by omega)) (by omega)))
        (mul_pow_dvd (u:=2) hc (ih j (by omega)) (by omega)))

private theorem coord_change_dvd {a b c a' b' c' : ℤ}
    (ha : (2:ℤ) ∣ a) (hb : (2:ℤ) ∣ b) (hc : (4:ℤ) ∣ c)
    (ha' : (2:ℤ) ∣ a') (hb' : (2:ℤ) ∣ b') (hc' : (4:ℤ) ∣ c')
    {r : ℕ} (hA : (2:ℤ)^r ∣ a-a') (hB : (2:ℤ)^r ∣ b-b') (hC : (2:ℤ)^r ∣ c-c')
    (i : Fin 3) (j : ℕ) :
    (2:ℤ)^(r+(j-4)/2) ∣
      remainderCoordinate a b c i j - remainderCoordinate a' b' c' i j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | _ | _ | j
    · simp [remainderCoordinate]
    · simp [remainderCoordinate]
    · simp [remainderCoordinate]
    · let w := remainderCoordinate a b c i
      let w' := remainderCoordinate a' b' c' i
      have hstep : w (j+3)-w' (j+3) =
          -(a*(w (j+2)-w' (j+2))+b*(w (j+1)-w' (j+1))+c*(w j-w' j)+
            (a-a')*w' (j+2)+(b-b')*w' (j+1)+(c-c')*w' j) := by
        dsimp only [w,w']
        rw [remainderCoordinate,remainderCoordinate]
        ring
      change (2:ℤ)^(r+(j+3-4)/2) ∣ w (j+3)-w' (j+3)
      rw [hstep]
      apply dvd_neg.mpr
      exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add
        (mul_pow_dvd (u:=1) ha (ih (j+2) (by omega)) (by omega))
        (mul_pow_dvd (u:=1) hb (ih (j+1) (by omega)) (by omega)))
        (mul_pow_dvd (u:=2) hc (ih j (by omega)) (by omega)))
        (mul_pow_dvd hA (coord_pow_dvd ha' hb' hc' i (j+2)) (by omega)))
        (mul_pow_dvd hB (coord_pow_dvd ha' hb' hc' i (j+1)) (by omega)))
        (mul_pow_dvd hC (coord_pow_dvd ha' hb' hc' i j) (by omega))

private def coefficient (k : ℕ) : ℕ := (Nat.centralBinom k)^2/(k+1)

private theorem val_coefficient (k : ℕ) :
    val k = ((coefficient k).factorization 2 : ℤ) :=
  val_eq_factorization k

private theorem coefficient_pow_dvd {k e : ℕ} (he : (e:ℤ) ≤ val k) :
    (2:ℤ)^e ∣ (coefficient k : ℤ) := by
  rw [val_coefficient] at he
  exact_mod_cast (Nat.prime_two.pow_dvd_iff_le_factorization (cQ_ne_zero k)).mpr
    (show e ≤ (coefficient k).factorization 2 by exact_mod_cast he)

private theorem coeff_prefix_estimate (m j : ℕ) (hm : 0 < m)
    (hj : 4 ≤ j) (hjn : j ≤ 8*m+3) :
    (2*(pop m:ℤ)+1) ≤ val (8*m+3-j) + (((j-4)/2:ℕ):ℤ) := by
  let k := 8*m+3-j
  change _ ≤ val k + _
  have hk : k ≤ 8*m := by dsimp [k]; omega
  have hbase := val_eight_prefix m k hk
  rw [val_eight] at hbase
  have hp := pop_succ_le (m-1)
  rw [show m-1+1=m by omega] at hp
  by_cases hsmall : j < 8
  · rcases (show j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with he4 | he5 | he6 | he7
    · have he : k = 8*(m-1)+7 := by dsimp [k]; omega
      rw [he,val_eight_seven,show m-1+1=m by omega]
      omega
    · have he : k = 8*(m-1)+6 := by dsimp [k]; omega
      rw [he,val_eight_small _ _ (by decide),val6]
      omega
    · dsimp [k] at hbase ⊢
      omega
    · have he : k = 8*(m-1)+4 := by dsimp [k]; omega
      rw [he,val_eight_small _ _ (by decide),val4]
      omega
  · dsimp [k] at hbase ⊢
    omega

private theorem tail_coord_change_dvd (m j : ℕ) (hm : 0 < m)
    (hj : 4 ≤ j) (hjn : j ≤ 8*m+3)
    {a b c a' b' c' : ℤ}
    (ha : (2:ℤ) ∣ a) (hb : (2:ℤ) ∣ b) (hc : (4:ℤ) ∣ c)
    (ha' : (2:ℤ) ∣ a') (hb' : (2:ℤ) ∣ b') (hc' : (4:ℤ) ∣ c')
    {r : ℕ} (hA : (2:ℤ)^r ∣ a-a') (hB : (2:ℤ)^r ∣ b-b') (hC : (2:ℤ)^r ∣ c-c')
    (i : Fin 3) :
    (2:ℤ)^(2*pop m+r+1) ∣
      (coefficient (8*m+3-j):ℤ) *
        (remainderCoordinate a b c i j - remainderCoordinate a' b' c' i j) := by
  let k := 8*m+3-j
  let v := (coefficient k).factorization 2
  have hv : val k = (v:ℤ) := val_coefficient k
  have h := coeff_prefix_estimate m j hm hj hjn
  change (2*(pop m:ℤ)+1) ≤ val k + _ at h
  rw [hv] at h
  exact mul_pow_dvd (coefficient_pow_dvd hv.ge)
    (coord_change_dvd ha hb hc ha' hb' hc' hA hB hC i j) (by omega)

private theorem coefficient_ne_zero (k : ℕ) : coefficient k ≠ 0 := cQ_ne_zero k

private theorem coefficient_eq_odd_mul {k e : ℕ} (he : val k = e) :
    ∃ z : ℤ, (coefficient k:ℤ) = (2:ℤ)^e*z ∧ z%2 = 1 := by
  rw [val_coefficient] at he
  have hv : (coefficient k).factorization 2 = e := by exact_mod_cast he
  have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (coefficient_ne_zero k)).mpr hv.ge
  obtain ⟨z,hz⟩ := hd
  have hodd : z % 2 = 1 := by
    by_contra hbad
    have hz₂ : 2 ∣ z := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hprod : 2^(e+1) ∣ coefficient k := by
      rw [hz, pow_succ]
      exact Nat.mul_dvd_mul_left _ hz₂
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (coefficient_ne_zero k)).mp hprod
    omega
  exact ⟨z, by exact_mod_cast hz, by exact_mod_cast hodd⟩

private def coordinateSum (n : ℕ) (a b c : ℤ) (i : Fin 3) : ℤ :=
  ∑ j ∈ Finset.range (n+1), (coefficient (n-j):ℤ)*remainderCoordinate a b c i j

private theorem two_pow_dvd_of_odd_mul {z x : ℤ} (hz : z%2 = 1)
    {r : ℕ} (h : (2:ℤ)^r ∣ z*x) : (2:ℤ)^r ∣ x := by
  have hcop : IsCoprime (2:ℤ) z := ⟨-(z/2),1,by omega⟩
  exact hcop.pow_left.dvd_of_dvd_mul_left h

private theorem next_precision (m : ℕ) (hm : 0 < m)
    {a b c a' b' c' : ℤ}
    (ha : (2:ℤ) ∣ a) (hb : (2:ℤ) ∣ b) (hc : (4:ℤ) ∣ c)
    (ha' : (2:ℤ) ∣ a') (hb' : (2:ℤ) ∣ b') (hc' : (4:ℤ) ∣ c')
    {r : ℕ} (hA : (2:ℤ)^r ∣ a-a') (hB : (2:ℤ)^r ∣ b-b') (hC : (2:ℤ)^r ∣ c-c')
    (hR : ∀ i, (2:ℤ)^(2*pop m+(r+1)) ∣ coordinateSum (8*m+3) a b c i)
    (hR' : ∀ i, (2:ℤ)^(2*pop m+(r+1)) ∣ coordinateSum (8*m+3) a' b' c' i) :
    (2:ℤ)^(r+1) ∣ a-a' ∧ (2:ℤ)^(r+1) ∣ b-b' ∧ (2:ℤ)^(r+1) ∣ c-c' := by
  let e := 2*pop m
  have hval : val (8*m) = (e:ℤ) := by simpa [e] using val_eight m
  obtain ⟨z,hz,hodd⟩ := coefficient_eq_odd_mul hval
  have hLead (i : Fin 3) : (2:ℤ)^(r+1) ∣
      remainderCoordinate a b c i 3 - remainderCoordinate a' b' c' i 3 := by
    let term := fun j : ℕ => (coefficient (8*m+3-j):ℤ) *
      (remainderCoordinate a b c i j - remainderCoordinate a' b' c' i j)
    have hsub : (2:ℤ)^(e+(r+1)) ∣ ∑ j ∈ Finset.range (8*m+3+1), term j := by
      have hd := dvd_sub (hR i) (hR' i)
      simpa only [coordinateSum, ← Finset.sum_sub_distrib, ← mul_sub,term] using hd
    rw [← Finset.sum_range_add_sum_Ico term (show 4 ≤ 8*m+3+1 by omega)] at hsub
    have htail : (2:ℤ)^(e+(r+1)) ∣ ∑ j ∈ Finset.Ico 4 (8*m+3+1), term j := by
      apply Finset.dvd_sum
      intro j hj
      obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
      simpa only [e,← Nat.add_assoc] using
        tail_coord_change_dvd m j hm hl (by omega) ha hb hc ha' hb' hc' hA hB hC i
    have hpre : (2:ℤ)^(e+(r+1)) ∣ ∑ j ∈ Finset.range 4, term j := by
      simpa using dvd_sub hsub htail
    have heval : (∑ j ∈ Finset.range 4, term j) =
        (coefficient (8*m):ℤ)*(remainderCoordinate a b c i 3 - remainderCoordinate a' b' c' i 3) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, term]
      have h0 : remainderCoordinate a b c i 0 - remainderCoordinate a' b' c' i 0 = 0 := by
        simp [remainderCoordinate]
      have h1 : remainderCoordinate a b c i 1 - remainderCoordinate a' b' c' i 1 = 0 := by
        simp [remainderCoordinate]
      have h2 : remainderCoordinate a b c i 2 - remainderCoordinate a' b' c' i 2 = 0 := by
        simp [remainderCoordinate]
      norm_num only [Nat.reduceAdd,h0,h1,h2,mul_zero,add_zero,zero_add]
      rw [show 8*m+3-3 = 8*m by omega]
    rw [heval,hz,pow_add] at hpre
    obtain ⟨t,ht⟩ := hpre
    apply two_pow_dvd_of_odd_mul hodd
    refine ⟨t,mul_left_cancel₀ (pow_ne_zero e (by decide : (2:ℤ) ≠ 0)) ?_⟩
    linear_combination ht
  refine ⟨?_,?_,?_⟩
  · have h : (2:ℤ)^(r+1) ∣ a'-a := by simpa [remainderCoordinate,sub_eq_add_neg,add_comm] using hLead 2
    simpa only [neg_sub] using dvd_neg.mpr h
  · have h : (2:ℤ)^(r+1) ∣ b'-b := by simpa [remainderCoordinate,sub_eq_add_neg,add_comm] using hLead 1
    simpa only [neg_sub] using dvd_neg.mpr h
  · have h : (2:ℤ)^(r+1) ∣ c'-c := by simpa [remainderCoordinate,sub_eq_add_neg,add_comm] using hLead 0
    simpa only [neg_sub] using dvd_neg.mpr h

private theorem unique_coefficients (m : ℕ) (hm : 0 < m)
    {a b c a' b' c' : ℤ}
    (ha : (2:ℤ) ∣ a) (hb : (2:ℤ) ∣ b) (hc : (4:ℤ) ∣ c)
    (ha' : (2:ℤ) ∣ a') (hb' : (2:ℤ) ∣ b') (hc' : (4:ℤ) ∣ c')
    (r : ℕ)
    (hR : ∀ i, (2:ℤ)^(2*pop m+r) ∣ coordinateSum (8*m+3) a b c i)
    (hR' : ∀ i, (2:ℤ)^(2*pop m+r) ∣ coordinateSum (8*m+3) a' b' c' i) :
    (2:ℤ)^r ∣ a-a' ∧ (2:ℤ)^r ∣ b-b' ∧ (2:ℤ)^r ∣ c-c' := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp : (2:ℤ)^(2*pop m+r) ∣ (2:ℤ)^(2*pop m+(r+1)) := pow_dvd_pow _ (by omega)
    obtain ⟨hA,hB,hC⟩ := ih (fun i => hp.trans (hR i)) (fun i => hp.trans (hR' i))
    exact next_precision m hm ha hb hc ha' hb' hc' hA hB hC hR hR'


private def denominator (k : ℕ) : ℕ := (k+1)*(k+2)
private def numerator (k : ℕ) : ℕ := 4*(2*k+1)^2

private theorem coefficient_step (k : ℕ) :
    denominator k * coefficient (k+1) = numerator k * coefficient k := by
  have hb := Nat.succ_mul_centralBinom_succ k
  have hb' : ((k:ℝ)+1) * (Nat.centralBinom (k+1):ℝ) =
      2*(2*(k:ℝ)+1)*(Nat.centralBinom k:ℝ) := by exact_mod_cast hb
  have hsquare := congrArg (fun x : ℝ => x^2) hb'
  have hc1 : (coefficient (k+1):ℝ) =
      (Nat.centralBinom (k+1):ℝ)^2/((k:ℝ)+2) := by
    simp only [coefficient,cQ_cast_real,Nat.cast_add,Nat.cast_one]
    ring
  have hc0 : (coefficient k:ℝ) =
      (Nat.centralBinom k:ℝ)^2/((k:ℝ)+1) := cQ_cast_real k
  suffices h : (denominator k:ℝ)*(coefficient (k+1):ℝ) =
      (numerator k:ℝ)*(coefficient k:ℝ) by exact_mod_cast h
  rw [hc1,hc0]
  simp only [denominator,numerator,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow]
  have hk1 : (k:ℝ)+1 ≠ 0 := by positivity
  have hk2 : (k:ℝ)+2 ≠ 0 := by positivity
  field_simp
  nlinarith only [hsquare]

private def denominatorProduct (k t : ℕ) : ℕ :=
  (Finset.range t).prod fun j => denominator (k+j)
private def numeratorProduct (k t : ℕ) : ℕ :=
  (Finset.range t).prod fun j => numerator (k+j)

private theorem coefficient_scaled (k t : ℕ) :
    coefficient k * numeratorProduct k t = denominatorProduct k t * coefficient (k+t) := by
  induction t with
  | zero => simp [numeratorProduct,denominatorProduct]
  | succ t ih =>
    simp only [numeratorProduct,denominatorProduct,Finset.prod_range_succ]
    have h := coefficient_step (k+t)
    rw [← Nat.mul_assoc]
    change coefficient k * numeratorProduct k t * numerator (k+t) =
      denominatorProduct k t * denominator (k+t) * coefficient (k+(t+1))
    rw [ih, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (coefficient (k+t)), ← h, Nat.add_assoc]


private def multiplyByX (a b c : ℤ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (-c*p.2.2, p.1-b*p.2.2, p.2.1-a*p.2.2)

private def fastRemainder (a b c : ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1,0,0)
  | j+1 => multiplyByX a b c (fastRemainder a b c j)

private def atCoordinate (p : ℤ × ℤ × ℤ) (i : Fin 3) : ℤ :=
  if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2

private theorem multiplyByX_cubic (a b c : ℤ) (p : ℤ × ℤ × ℤ) (i : Fin 3) :
    atCoordinate (multiplyByX a b c (multiplyByX a b c (multiplyByX a b c p))) i =
      -(a*atCoordinate (multiplyByX a b c (multiplyByX a b c p)) i +
        b*atCoordinate (multiplyByX a b c p) i + c*atCoordinate p i) := by
  fin_cases i <;> norm_num [multiplyByX,atCoordinate] <;> ring

private theorem fastRemainder_correct (a b c : ℤ) (i : Fin 3) (j : ℕ) :
    atCoordinate (fastRemainder a b c j) i = remainderCoordinate a b c i j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | _ | _ | j
    · fin_cases i <;> norm_num [fastRemainder,remainderCoordinate,atCoordinate]
    · fin_cases i <;> norm_num [fastRemainder,remainderCoordinate,atCoordinate,multiplyByX]
    · fin_cases i <;> norm_num [fastRemainder,remainderCoordinate,atCoordinate,multiplyByX] <;> decide
    · have h := multiplyByX_cubic a b c (fastRemainder a b c j) i
      change atCoordinate (fastRemainder a b c (j+3)) i =
        -(a*atCoordinate (fastRemainder a b c (j+2)) i+
          b*atCoordinate (fastRemainder a b c (j+1)) i+c*atCoordinate (fastRemainder a b c j) i) at h
      rw [h,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      rw [remainderCoordinate]

private theorem denominatorProduct_add (k t u : ℕ) :
    denominatorProduct k (t+u) =
      denominatorProduct k t * denominatorProduct (k+t) u := by
  unfold denominatorProduct
  rw [Finset.prod_range_add]
  simp only [Nat.add_assoc]

private def scaledSum (lo t : ℕ) (a b c : ℤ) (i : Fin 3) : ℤ :=
  ∑ j ∈ Finset.range (t+1),
    ((numeratorProduct lo (t-j)*denominatorProduct (lo+(t-j)) j:ℕ):ℤ) *
      atCoordinate (fastRemainder a b c j) i

private theorem scaledSum_correct (lo t : ℕ) (a b c : ℤ) (i : Fin 3) :
    (coefficient lo:ℤ) * scaledSum lo t a b c i =
      (denominatorProduct lo t:ℤ)* ∑ j ∈ Finset.range (t+1),
        (coefficient (lo+t-j):ℤ) * remainderCoordinate a b c i j := by
  rw [scaledSum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjt : j ≤ t := by have := Finset.mem_range.mp hj; omega
  have he : t-j+j=t := by omega
  have hidx : lo+t-j=lo+(t-j) := by omega
  have hden := denominatorProduct_add lo (t-j) j
  rw [he] at hden
  have h := coefficient_scaled lo (t-j)
  have h' : (coefficient lo:ℤ)*(numeratorProduct lo (t-j):ℤ) =
      (denominatorProduct lo (t-j):ℤ)*(coefficient (lo+(t-j)):ℤ) := by exact_mod_cast h
  rw [fastRemainder_correct,hidx,hden]
  push_cast
  linear_combination h' * (denominatorProduct (lo+(t-j)) j:ℤ)*remainderCoordinate a b c i j

private def scaledAt (lo t : ℕ) : ℕ → ℕ
  | 0 => denominatorProduct lo t
  | j+1 => scaledAt lo t j * numerator (lo+j) / denominator (lo+j)

private theorem scaledAt_correct (lo t j : ℕ) (hj : j ≤ t) :
    scaledAt lo t j = numeratorProduct lo j * denominatorProduct (lo+j) (t-j) := by
  induction j with
  | zero => simp [scaledAt,numeratorProduct]
  | succ j ih =>
    have hnum : numeratorProduct lo (j+1) = numeratorProduct lo j * numerator (lo+j) :=
      Finset.prod_range_succ _ _
    have hden : denominatorProduct (lo+j) (t-j) =
        denominator (lo+j)*denominatorProduct (lo+j+1) (t-(j+1)) := by
      rw [show t-j=1+(t-(j+1)) by omega,denominatorProduct_add]
      simp only [denominatorProduct,Finset.prod_range_one,Nat.add_zero]
    rw [scaledAt,ih (by omega),hden,hnum,← Nat.add_assoc]
    rw [show numeratorProduct lo j *
        (denominator (lo+j)*denominatorProduct (lo+j+1) (t-(j+1))) * numerator (lo+j) =
        (numeratorProduct lo j * numerator (lo+j) * denominatorProduct (lo+j+1) (t-(j+1))) *
          denominator (lo+j) by ring]
    exact Nat.mul_div_cancel _ (by unfold denominator; positivity)

private def scaleMachine (lo t : ℕ) (a b c : ℤ) : ℕ → ((ℤ × ℤ × ℤ) × ℕ)
  | 0 => ((denominatorProduct lo t,0,0),denominatorProduct lo t)
  | j+1 =>
    let (p,u) := scaleMachine lo t a b c j
    let next := u * numerator (lo+j) / denominator (lo+j)
    let (p0,p1,p2) := multiplyByX a b c p
    ((p0+next,p1,p2),next)

private def scaleVector (lo t j : ℕ) (a b c : ℤ) : ℤ × ℤ × ℤ :=
  ∑ s ∈ Finset.range (j+1), ((scaledAt lo t (j-s):ℕ):ℤ) • fastRemainder a b c s

private def xLinear (a b c : ℤ) : (ℤ × ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ × ℤ) where
  toFun := multiplyByX a b c
  map_add' p q := by
    rcases p with ⟨p0,p1,p2⟩
    rcases q with ⟨q0,q1,q2⟩
    simp [multiplyByX,Prod.add_def,mul_add,sub_eq_add_neg,add_assoc,add_left_comm,add_comm]
  map_smul' k p := by
    rcases p with ⟨p0,p1,p2⟩
    simp [multiplyByX,mul_sub,mul_comm,mul_left_comm]

private def coordLinear (i : Fin 3) : (ℤ × ℤ × ℤ) →ₗ[ℤ] ℤ :=
  if i = 0 then LinearMap.fst ℤ ℤ (ℤ × ℤ)
  else if i = 1 then (LinearMap.fst ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ (ℤ × ℤ))
  else (LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ (ℤ × ℤ))

private theorem coordLinear_apply (i : Fin 3) (p : ℤ × ℤ × ℤ) :
    coordLinear i p = atCoordinate p i := by
  by_cases h : i = 0
  · simp [coordLinear,atCoordinate,h]
  by_cases h' : i = 1
  · simp [coordLinear,atCoordinate,h,h']
  · simp [coordLinear,atCoordinate,h,h']

private theorem scaleMachine_correct (lo t j : ℕ) (a b c : ℤ) :
    scaleMachine lo t a b c j = (scaleVector lo t j a b c,scaledAt lo t j) := by
  induction j with
  | zero => simp [scaleMachine,scaleVector,scaledAt,fastRemainder,Prod.smul_def]
  | succ j ih =>
    rw [scaleMachine,ih]
    have hvector : scaleVector lo t (j+1) a b c =
        multiplyByX a b c (scaleVector lo t j a b c) +
          (((scaledAt lo t (j+1):ℕ):ℤ),0,0) := by
      rw [scaleVector,Finset.sum_range_succ']
      have hs :
          (∑ s ∈ Finset.range (j+1),
            (scaledAt lo t (j+1-(s+1)):ℤ) • fastRemainder a b c (s+1)) =
          multiplyByX a b c (scaleVector lo t j a b c) := by
        change _ = xLinear a b c (scaleVector lo t j a b c)
        rw [scaleVector,map_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [map_smul,Nat.succ_sub_succ_eq_sub]
        rfl
      rw [hs]
      simp [fastRemainder,Prod.smul_def,smul_eq_mul]
    rw [hvector]
    simp [Prod.add_def,scaledAt]

private def fastScaledSum (lo t : ℕ) (a b c : ℤ) (i : Fin 3) : ℤ :=
  atCoordinate (scaleMachine lo t a b c t).1 i

private theorem fastScaledSum_correct (lo t : ℕ) (a b c : ℤ) (i : Fin 3) :
    fastScaledSum lo t a b c i = scaledSum lo t a b c i := by
  rw [fastScaledSum,scaleMachine_correct]
  change atCoordinate (scaleVector lo t t a b c) i = _
  rw [← coordLinear_apply,scaleVector,map_sum,scaledSum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,coordLinear_apply,smul_eq_mul,scaledAt_correct lo t _ (by omega)]
  rw [show t-(t-s)=s by have := Finset.mem_range.mp hs; omega]

private theorem nat_eq_odd_mul {x : ℕ} (hx : x ≠ 0) :
    ∃ z : ℤ, (x:ℤ) = (2:ℤ)^(padicValNat 2 x)*z ∧ z%2 = 1 := by
  let e := padicValNat 2 x
  have hv : x.factorization 2 = e := Nat.factorization_def x Nat.prime_two
  obtain ⟨z,hz⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hx).mpr hv.ge
  have hodd : z%2=1 := by
    by_contra hzbad
    have hz₂ : 2 ∣ z := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hz₃ : 2^(e+1) ∣ x := by
      rw [hz,pow_succ]
      exact Nat.mul_dvd_mul_left _ hz₂
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp hz₃
    omega
  exact ⟨z,by exact_mod_cast hz,by exact_mod_cast hodd⟩

private theorem cancel_common_pow_two {x : ℤ} {r e : ℕ}
    (h : (2:ℤ)^(e+r) ∣ (2:ℤ)^e*x) : (2:ℤ)^r ∣ x := by
  rw [pow_add] at h
  obtain ⟨y,hy⟩ := h
  refine ⟨y,mul_left_cancel₀ (pow_ne_zero e (by decide : (2:ℤ)≠0)) ?_⟩
  linear_combination hy

private theorem denominatorProduct_ne_zero (lo t : ℕ) :
    denominatorProduct lo t ≠ 0 := by
  unfold denominatorProduct denominator
  exact Finset.prod_ne_zero_iff.mpr fun j _ => Nat.mul_ne_zero (by omega) (by omega)

private theorem omitted_coefficients_dvd (m bits j : ℕ) (hbits : 0 < bits) (hj : 4*bits ≤ j) (hjn : j ≤ 8*m+3)
    {a b c : ℤ} (ha : (2:ℤ) ∣ a) (hb : (2:ℤ) ∣ b) (hc : (4:ℤ) ∣ c) (i : Fin 3) :
    (2:ℤ)^(2*pop m+bits) ∣
      (coefficient (8*m+3-j):ℤ)*remainderCoordinate a b c i j := by
  let k := 8*m+3-j
  let v := (coefficient k).factorization 2
  have hv : val k = (v:ℤ) := val_coefficient k
  have hk : k ≤ 8*m := by dsimp [k]; omega
  have hp := val_eight_prefix m k hk
  rw [val_eight,hv] at hp
  dsimp [k] at hp
  exact mul_pow_dvd (coefficient_pow_dvd hv.ge) (coord_pow_dvd ha hb hc i j) (by omega)

private def checkedRemainder (n bits : ℕ) (a b c : ℤ) : Prop :=
  let lo := n-(4*bits-1)
  let t := n-lo
  let v := (val lo).toNat
  let d := padicValNat 2 (denominatorProduct lo t)
  let e := 2*pop (n/8)
  v ≤ d+e+bits ∧ ∀ i, (2:ℤ)^(d+e+bits-v) ∣ fastScaledSum lo t a b c i

private instance checkedRemainderDecidable (n bits : ℕ) (a b c : ℤ) :
    Decidable (checkedRemainder n bits a b c) := by unfold checkedRemainder; infer_instance

private theorem checkedRemainder_sound (m bits : ℕ) (hbits : 0 < bits) {a b c : ℤ}
    (ha : (2:ℤ) ∣ a) (hb : (2:ℤ) ∣ b) (hc : (4:ℤ) ∣ c)
    (h : checkedRemainder (8*m+3) bits a b c) (i : Fin 3) :
    (2:ℤ)^(2*pop m+bits) ∣ coordinateSum (8*m+3) a b c i := by
  let n := 8*m+3
  let lo := n-(4*bits-1)
  let t := n-lo
  let e := 2*pop m
  let v := (val lo).toNat
  let D := denominatorProduct lo t
  let d := padicValNat 2 D
  let partialSum := ∑ j ∈ Finset.range (t+1),
      (coefficient (n-j):ℤ)*remainderCoordinate a b c i j
  have hn : n/8=m := by dsimp [n]; omega
  unfold checkedRemainder at h
  change v ≤ d+2*pop (n/8)+bits ∧
    ∀ i, (2:ℤ)^(d+2*pop (n/8)+bits-v) ∣ fastScaledSum lo t a b c i at h
  rw [hn] at h
  have hidx : lo+t=n := by dsimp [lo,t]; omega
  have hscaled := scaledSum_correct lo t a b c i
  rw [hidx] at hscaled
  change (coefficient lo:ℤ)*scaledSum lo t a b c i = (D:ℤ)*partialSum at hscaled
  have hv : val lo = v := by rw [val_coefficient]; simp [v, val_coefficient]
  obtain ⟨z,hz,_⟩ := coefficient_eq_odd_mul hv
  have hcPow : (2:ℤ)^v ∣ (coefficient lo:ℤ) := ⟨z,hz⟩
  have hD : (2:ℤ)^(d+(e+bits)) ∣ (D:ℤ)*partialSum := by
    rw [← hscaled]
    have hh := h.2 i
    rw [fastScaledSum_correct] at hh
    exact mul_pow_dvd hcPow hh (by dsimp [e]; omega)
  obtain ⟨u,hu,huOdd⟩ := nat_eq_odd_mul (denominatorProduct_ne_zero lo t)
  change (D:ℤ) = (2:ℤ)^d*u at hu
  rw [hu,mul_assoc] at hD
  have hpartial := two_pow_dvd_of_odd_mul huOdd (cancel_common_pow_two hD)
  change (2:ℤ)^(e+bits) ∣ ∑ j ∈ Finset.range (n+1),
    (coefficient (n-j):ℤ)*remainderCoordinate a b c i j
  rw [← Finset.sum_range_add_sum_Ico _ (show t+1 ≤ n+1 by dsimp [t]; omega)]
  apply dvd_add hpartial
  apply Finset.dvd_sum
  intro j hj
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
  have hj' : 4*bits ≤ j := by dsimp [lo,t] at hl; omega
  exact omitted_coefficients_dvd m bits j hbits hj' (by omega) ha hb hc i

private def remainderMap (a b c : ℤ) (i : Fin 3) : ℤ[X] →ₗ[ℤ] ℤ :=
  Polynomial.lsum fun j => remainderCoordinate a b c i j • LinearMap.id

private theorem remainderMap_monomial (a b c z : ℤ) (i : Fin 3) (j : ℕ) :
    remainderMap a b c i (monomial j z) = z*remainderCoordinate a b c i j := by
  rw [remainderMap, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · simp [mul_comm]
  · simp

private noncomputable def cubic (a b c : ℤ) : ℤ[X] :=
  monomial 3 1 + monomial 2 a + monomial 1 b + monomial 0 c

private theorem remainderMap_mul_cubic (a b c : ℤ) (i : Fin 3) (Q : ℤ[X]) :
    remainderMap a b c i (cubic a b c * Q) = 0 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, map_add, hP, hQ, add_zero]
  | monomial j z =>
    simp only [cubic, add_mul, monomial_mul_monomial, map_add, remainderMap_monomial,
      one_mul, zero_add, Nat.add_comm 3, Nat.add_comm 2, Nat.add_comm 1, remainderCoordinate]
    ring

private theorem monic_cubic_eq {A : ℤ[X]} (hm : A.Monic) (hd : A.natDegree = 3) :
    A = cubic (A.coeff 2) (A.coeff 1) (A.coeff 0) := by
  have hmono := hm.coeff_natDegree
  rw [hd] at hmono
  calc
    A = ∑ j ∈ Finset.range 4, monomial j (A.coeff j) :=
      A.as_sum_range' 4 (by omega)
    _ = _ := by simp [Finset.sum_range_succ, cubic, hmono]; abel


private theorem zero_of_cubic_factor {n : ℕ} {U V A : ℤ[X]}
    (hUV : U*V = ∑ k ∈ Finset.range (n+1), C ((coefficient k:ℕ):ℤ)*X^k)
    (hA : A = U.reverse) (hAm : A.Monic) (hAd : A.natDegree=3) (i : Fin 3) :
    coordinateSum n (A.coeff 2) (A.coeff 1) (A.coeff 0) i = 0 := by
  have hsum := remainderMap_mul_cubic (A.coeff 2) (A.coeff 1) (A.coeff 0) i V.reverse
  have hfactor :
      cubic (A.coeff 2) (A.coeff 1) (A.coeff 0) * V.reverse = (U*V).reverse := by
    calc
      _ = A * V.reverse := congrArg (· * V.reverse) (monic_cubic_eq hAm hAd).symm
      _ = U.reverse * V.reverse := congrArg (· * V.reverse) hA
      _ = _ := (reverse_mul_of_domain U V).symm
  rw [hfactor,hUV] at hsum
  let F : ℤ[X] := ∑ k ∈ Finset.range (n+1), C ((coefficient k : ℕ) : ℤ) * X ^ k
  change remainderMap (A.coeff 2) (A.coeff 1) (A.coeff 0) i F.reverse = 0 at hsum
  have hdegree : F.natDegree = n := polyQZ_natDegree n
  have hrdegree : F.reverse.natDegree < n+1 := by
    rw [reverse_natDegree,hdegree]
    omega
  rw [F.reverse.as_sum_range' _ hrdegree,map_sum] at hsum
  simp only [remainderMap_monomial] at hsum
  have hcoeff (j : ℕ) (hj : j ∈ Finset.range (n+1)) : F.reverse.coeff j = coefficient (n-j) := by
    rw [coeff_reverse,hdegree,revAt_le (by have := Finset.mem_range.mp hj; omega)]
    exact (polyQZ_coeff n (n-j)).trans (if_pos (by omega))
  unfold coordinateSum
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hcoeff j hj]

private def rowValid (m : ℕ) (p : ℕ × ℤ × ℤ × ℤ) : Prop :=
  let bits := p.1
  let a := p.2.1
  let b := p.2.2.1
  let c := p.2.2.2
  0 < bits ∧ (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ (4:ℤ) ∣ c ∧
    checkedRemainder (8*m+3) bits a b c ∧
      ((48 ≤ a ∧ a ≤ (2:ℤ)^bits-48) ∨ (768 ≤ b ∧ b ≤ (2:ℤ)^bits-768) ∨
        (bits=13 ∧ 100 ≤ 8*m+3 ∧ ((0 ≤ c ∧ c ≤ 512) ∨ (7680 ≤ c ∧ c < 8192))))

private instance rowValidDecidable (m : ℕ) (p : ℕ × ℤ × ℤ × ℤ) :
    Decidable (rowValid m p) := by unfold rowValid; infer_instance

private theorem excluded_by_residue_gap {x y B M : ℤ} (hM : 0 ≤ M) (hx : |x| < B)
    (hl : B ≤ y) (hr : y ≤ M-B) (hd : M ∣ x-y) : False := by
  obtain ⟨z,hz⟩ := hd
  obtain ⟨hxlo,hxhi⟩ := abs_lt.mp hx
  by_cases h : 0 ≤ z
  · have hpos := mul_nonneg hM h
    linarith only [hpos,hz,hxhi,hl]
  · have hneg := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) hM
    linarith only [hneg,hz,hxlo,hr]



private def certifiedBlock0 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,42,1780,1244),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,4082,2204,1460),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock0 :
    ∀ j : Fin certifiedBlock0.length,
      rowValid (1+j.val) (certifiedBlock0.get j) := by
  decide +kernel

private theorem block0 (m : ℕ) (hl : 1 ≤ m) (hr : m ≤ 32) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock0.length := ⟨m-1, by
    change _ < 32
    omega⟩
  have h := checkBlock0 j
  have he : 1+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock1 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,2058,660,3580),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (13,8186,4516,8076),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock1 :
    ∀ j : Fin certifiedBlock1.length,
      rowValid (33+j.val) (certifiedBlock1.get j) := by
  decide +kernel

private theorem block1 (m : ℕ) (hl : 33 ≤ m) (hr : m ≤ 64) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock1.length := ⟨m-33, by
    change _ < 32
    omega⟩
  have h := checkBlock1 j
  have he : 33+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock2 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (13,4130,108,6852),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock2 :
    ∀ j : Fin certifiedBlock2.length,
      rowValid (65+j.val) (certifiedBlock2.get j) := by
  decide +kernel

private theorem block2 (m : ℕ) (hl : 65 ≤ m) (hr : m ≤ 96) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock2.length := ⟨m-65, by
    change _ < 32
    omega⟩
  have h := checkBlock2 j
  have he : 65+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock3 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (12,2074,1284,2156),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock3 :
    ∀ j : Fin certifiedBlock3.length,
      rowValid (97+j.val) (certifiedBlock3.get j) := by
  decide +kernel

private theorem block3 (m : ℕ) (hl : 97 ≤ m) (hr : m ≤ 128) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock3.length := ⟨m-97, by
    change _ < 32
    omega⟩
  have h := checkBlock3 j
  have he : 97+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock4 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock4 :
    ∀ j : Fin certifiedBlock4.length,
      rowValid (129+j.val) (certifiedBlock4.get j) := by
  decide +kernel

private theorem block4 (m : ℕ) (hl : 129 ≤ m) (hr : m ≤ 160) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock4.length := ⟨m-129, by
    change _ < 32
    omega⟩
  have h := checkBlock4 j
  have he : 129+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock5 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,2002,3388,3924),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (12,2066,1532,2068),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock5 :
    ∀ j : Fin certifiedBlock5.length,
      rowValid (161+j.val) (certifiedBlock5.get j) := by
  decide +kernel

private theorem block5 (m : ℕ) (hl : 161 ≤ m) (hr : m ≤ 192) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock5.length := ⟨m-161, by
    change _ < 32
    omega⟩
  have h := checkBlock5 j
  have he : 161+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock6 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (11,1058,1132,1732),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock6 :
    ∀ j : Fin certifiedBlock6.length,
      rowValid (193+j.val) (certifiedBlock6.get j) := by
  decide +kernel

private theorem block6 (m : ℕ) (hl : 193 ≤ m) (hr : m ≤ 224) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock6.length := ⟨m-193, by
    change _ < 32
    omega⟩
  have h := checkBlock6 j
  have he : 193+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock7 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (11,1050,260,1132),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (12,4066,2476,2564),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (12,2050,2060,2148)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock7 :
    ∀ j : Fin certifiedBlock7.length,
      rowValid (225+j.val) (certifiedBlock7.get j) := by
  decide +kernel

private theorem block7 (m : ℕ) (hl : 225 ≤ m) (hr : m ≤ 256) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock7.length := ⟨m-225, by
    change _ < 32
    omega⟩
  have h := checkBlock7 j
  have he : 225+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock8 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,2090,3828,3292),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,2034,156,3508),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock8 :
    ∀ j : Fin certifiedBlock8.length,
      rowValid (257+j.val) (certifiedBlock8.get j) := by
  decide +kernel

private theorem block8 (m : ℕ) (hl : 257 ≤ m) (hr : m ≤ 288) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock8.length := ⟨m-257, by
    change _ < 32
    omega⟩
  have h := checkBlock8 j
  have he : 257+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock9 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,10,2708,1532),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (12,2042,2468,1932),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock9 :
    ∀ j : Fin certifiedBlock9.length,
      rowValid (289+j.val) (certifiedBlock9.get j) := by
  decide +kernel

private theorem block9 (m : ℕ) (hl : 289 ≤ m) (hr : m ≤ 320) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock9.length := ⟨m-289, by
    change _ < 32
    omega⟩
  have h := checkBlock9 j
  have he : 289+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock10 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (12,2082,2156,708),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock10 :
    ∀ j : Fin certifiedBlock10.length,
      rowValid (321+j.val) (certifiedBlock10.get j) := by
  decide +kernel

private theorem block10 (m : ℕ) (hl : 321 ≤ m) (hr : m ≤ 352) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock10.length := ⟨m-321, by
    change _ < 32
    omega⟩
  have h := checkBlock10 j
  have he : 321+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock11 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (13,4122,3332,4204),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock11 :
    ∀ j : Fin certifiedBlock11.length,
      rowValid (353+j.val) (certifiedBlock11.get j) := by
  decide +kernel

private theorem block11 (m : ℕ) (hl : 353 ≤ m) (hr : m ≤ 384) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock11.length := ⟨m-353, by
    change _ < 32
    omega⟩
  have h := checkBlock11 j
  have he : 353+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock12 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock12 :
    ∀ j : Fin certifiedBlock12.length,
      rowValid (385+j.val) (certifiedBlock12.get j) := by
  decide +kernel

private theorem block12 (m : ℕ) (hl : 385 ≤ m) (hr : m ≤ 416) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock12.length := ⟨m-385, by
    change _ < 32
    omega⟩
  have h := checkBlock12 j
  have he : 385+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock13 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,4050,1340,1876),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (13,4114,7676,4116),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock13 :
    ∀ j : Fin certifiedBlock13.length,
      rowValid (417+j.val) (certifiedBlock13.get j) := by
  decide +kernel

private theorem block13 (m : ℕ) (hl : 417 ≤ m) (hr : m ≤ 448) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock13.length := ⟨m-417, by
    change _ < 32
    omega⟩
  have h := checkBlock13 j
  have he : 417+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock14 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (11,1058,1132,1732),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock14 :
    ∀ j : Fin certifiedBlock14.length,
      rowValid (449+j.val) (certifiedBlock14.get j) := by
  decide +kernel

private theorem block14 (m : ℕ) (hl : 449 ≤ m) (hr : m ≤ 480) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock14.length := ⟨m-449, by
    change _ < 32
    omega⟩
  have h := checkBlock14 j
  have he : 449+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock15 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (11,1050,260,1132),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (12,2018,428,516),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (13,4098,4108,4196)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock15 :
    ∀ j : Fin certifiedBlock15.length,
      rowValid (481+j.val) (certifiedBlock15.get j) := by
  decide +kernel

private theorem block15 (m : ℕ) (hl : 481 ≤ m) (hr : m ≤ 512) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock15.length := ⟨m-481, by
    change _ < 32
    omega⟩
  have h := checkBlock15 j
  have he : 481+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock16 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,42,1780,1244),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,4082,2204,1460),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock16 :
    ∀ j : Fin certifiedBlock16.length,
      rowValid (513+j.val) (certifiedBlock16.get j) := by
  decide +kernel

private theorem block16 (m : ℕ) (hl : 513 ≤ m) (hr : m ≤ 544) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock16.length := ⟨m-513, by
    change _ < 32
    omega⟩
  have h := checkBlock16 j
  have he : 513+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock17 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,2058,660,3580),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (13,4090,420,3980),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock17 :
    ∀ j : Fin certifiedBlock17.length,
      rowValid (545+j.val) (certifiedBlock17.get j) := by
  decide +kernel

private theorem block17 (m : ℕ) (hl : 545 ≤ m) (hr : m ≤ 576) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock17.length := ⟨m-545, by
    change _ < 32
    omega⟩
  have h := checkBlock17 j
  have he : 545+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock18 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (13,34,4204,2756),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock18 :
    ∀ j : Fin certifiedBlock18.length,
      rowValid (577+j.val) (certifiedBlock18.get j) := by
  decide +kernel

private theorem block18 (m : ℕ) (hl : 577 ≤ m) (hr : m ≤ 608) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock18.length := ⟨m-577, by
    change _ < 32
    omega⟩
  have h := checkBlock18 j
  have he : 577+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock19 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (12,2074,1284,2156),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock19 :
    ∀ j : Fin certifiedBlock19.length,
      rowValid (609+j.val) (certifiedBlock19.get j) := by
  decide +kernel

private theorem block19 (m : ℕ) (hl : 609 ≤ m) (hr : m ≤ 640) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock19.length := ⟨m-609, by
    change _ < 32
    omega⟩
  have h := checkBlock19 j
  have he : 609+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock20 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock20 :
    ∀ j : Fin certifiedBlock20.length,
      rowValid (641+j.val) (certifiedBlock20.get j) := by
  decide +kernel

private theorem block20 (m : ℕ) (hl : 641 ≤ m) (hr : m ≤ 672) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock20.length := ⟨m-641, by
    change _ < 32
    omega⟩
  have h := checkBlock20 j
  have he : 641+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock21 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,2002,3388,3924),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (12,2066,1532,2068),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock21 :
    ∀ j : Fin certifiedBlock21.length,
      rowValid (673+j.val) (certifiedBlock21.get j) := by
  decide +kernel

private theorem block21 (m : ℕ) (hl : 673 ≤ m) (hr : m ≤ 704) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock21.length := ⟨m-673, by
    change _ < 32
    omega⟩
  have h := checkBlock21 j
  have he : 673+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock22 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (11,1058,1132,1732),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock22 :
    ∀ j : Fin certifiedBlock22.length,
      rowValid (705+j.val) (certifiedBlock22.get j) := by
  decide +kernel

private theorem block22 (m : ℕ) (hl : 705 ≤ m) (hr : m ≤ 736) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock22.length := ⟨m-705, by
    change _ < 32
    omega⟩
  have h := checkBlock22 j
  have he : 705+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock23 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (11,1050,260,1132),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (12,4066,2476,2564),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (12,2050,2060,2148)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock23 :
    ∀ j : Fin certifiedBlock23.length,
      rowValid (737+j.val) (certifiedBlock23.get j) := by
  decide +kernel

private theorem block23 (m : ℕ) (hl : 737 ≤ m) (hr : m ≤ 768) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock23.length := ⟨m-737, by
    change _ < 32
    omega⟩
  have h := checkBlock23 j
  have he : 737+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock24 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,2090,3828,3292),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,2034,156,3508),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock24 :
    ∀ j : Fin certifiedBlock24.length,
      rowValid (769+j.val) (certifiedBlock24.get j) := by
  decide +kernel

private theorem block24 (m : ℕ) (hl : 769 ≤ m) (hr : m ≤ 800) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock24.length := ⟨m-769, by
    change _ < 32
    omega⟩
  have h := checkBlock24 j
  have he : 769+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock25 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,10,2708,1532),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (12,2042,2468,1932),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock25 :
    ∀ j : Fin certifiedBlock25.length,
      rowValid (801+j.val) (certifiedBlock25.get j) := by
  decide +kernel

private theorem block25 (m : ℕ) (hl : 801 ≤ m) (hr : m ≤ 832) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock25.length := ⟨m-801, by
    change _ < 32
    omega⟩
  have h := checkBlock25 j
  have he : 801+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock26 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (12,2082,2156,708),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock26 :
    ∀ j : Fin certifiedBlock26.length,
      rowValid (833+j.val) (certifiedBlock26.get j) := by
  decide +kernel

private theorem block26 (m : ℕ) (hl : 833 ≤ m) (hr : m ≤ 864) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock26.length := ⟨m-833, by
    change _ < 32
    omega⟩
  have h := checkBlock26 j
  have he : 833+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock27 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (13,26,7428,108),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock27 :
    ∀ j : Fin certifiedBlock27.length,
      rowValid (865+j.val) (certifiedBlock27.get j) := by
  decide +kernel

private theorem block27 (m : ℕ) (hl : 865 ≤ m) (hr : m ≤ 896) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock27.length := ⟨m-865, by
    change _ < 32
    omega⟩
  have h := checkBlock27 j
  have he : 865+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock28 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock28 :
    ∀ j : Fin certifiedBlock28.length,
      rowValid (897+j.val) (certifiedBlock28.get j) := by
  decide +kernel

private theorem block28 (m : ℕ) (hl : 897 ≤ m) (hr : m ≤ 928) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock28.length := ⟨m-897, by
    change _ < 32
    omega⟩
  have h := checkBlock28 j
  have he : 897+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock29 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,4050,1340,1876),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (13,18,3580,20),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock29 :
    ∀ j : Fin certifiedBlock29.length,
      rowValid (929+j.val) (certifiedBlock29.get j) := by
  decide +kernel

private theorem block29 (m : ℕ) (hl : 929 ≤ m) (hr : m ≤ 960) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock29.length := ⟨m-929, by
    change _ < 32
    omega⟩
  have h := checkBlock29 j
  have he : 929+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock30 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (11,1058,1132,1732),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock30 :
    ∀ j : Fin certifiedBlock30.length,
      rowValid (961+j.val) (certifiedBlock30.get j) := by
  decide +kernel

private theorem block30 (m : ℕ) (hl : 961 ≤ m) (hr : m ≤ 992) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock30.length := ⟨m-961, by
    change _ < 32
    omega⟩
  have h := checkBlock30 j
  have he : 961+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock31 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (11,1050,260,1132),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (12,2018,428,516),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (13,2,12,100)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock31 :
    ∀ j : Fin certifiedBlock31.length,
      rowValid (993+j.val) (certifiedBlock31.get j) := by
  decide +kernel

private theorem block31 (m : ℕ) (hl : 993 ≤ m) (hr : m ≤ 1024) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock31.length := ⟨m-993, by
    change _ < 32
    omega⟩
  have h := checkBlock31 j
  have he : 993+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock32 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,42,1780,1244),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,4082,2204,1460),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock32 :
    ∀ j : Fin certifiedBlock32.length,
      rowValid (1025+j.val) (certifiedBlock32.get j) := by
  decide +kernel

private theorem block32 (m : ℕ) (hl : 1025 ≤ m) (hr : m ≤ 1056) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock32.length := ⟨m-1025, by
    change _ < 32
    omega⟩
  have h := checkBlock32 j
  have he : 1025+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock33 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,2058,660,3580),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (13,8186,4516,8076),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock33 :
    ∀ j : Fin certifiedBlock33.length,
      rowValid (1057+j.val) (certifiedBlock33.get j) := by
  decide +kernel

private theorem block33 (m : ℕ) (hl : 1057 ≤ m) (hr : m ≤ 1088) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock33.length := ⟨m-1057, by
    change _ < 32
    omega⟩
  have h := checkBlock33 j
  have he : 1057+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock34 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (13,4130,108,6852),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock34 :
    ∀ j : Fin certifiedBlock34.length,
      rowValid (1089+j.val) (certifiedBlock34.get j) := by
  decide +kernel

private theorem block34 (m : ℕ) (hl : 1089 ≤ m) (hr : m ≤ 1120) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock34.length := ⟨m-1089, by
    change _ < 32
    omega⟩
  have h := checkBlock34 j
  have he : 1089+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock35 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (12,2074,1284,2156),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock35 :
    ∀ j : Fin certifiedBlock35.length,
      rowValid (1121+j.val) (certifiedBlock35.get j) := by
  decide +kernel

private theorem block35 (m : ℕ) (hl : 1121 ≤ m) (hr : m ≤ 1152) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock35.length := ⟨m-1121, by
    change _ < 32
    omega⟩
  have h := checkBlock35 j
  have he : 1121+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock36 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock36 :
    ∀ j : Fin certifiedBlock36.length,
      rowValid (1153+j.val) (certifiedBlock36.get j) := by
  decide +kernel

private theorem block36 (m : ℕ) (hl : 1153 ≤ m) (hr : m ≤ 1184) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock36.length := ⟨m-1153, by
    change _ < 32
    omega⟩
  have h := checkBlock36 j
  have he : 1153+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock37 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,2002,3388,3924),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (12,2066,1532,2068),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock37 :
    ∀ j : Fin certifiedBlock37.length,
      rowValid (1185+j.val) (certifiedBlock37.get j) := by
  decide +kernel

private theorem block37 (m : ℕ) (hl : 1185 ≤ m) (hr : m ≤ 1216) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock37.length := ⟨m-1185, by
    change _ < 32
    omega⟩
  have h := checkBlock37 j
  have he : 1185+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock38 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (11,1058,1132,1732),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock38 :
    ∀ j : Fin certifiedBlock38.length,
      rowValid (1217+j.val) (certifiedBlock38.get j) := by
  decide +kernel

private theorem block38 (m : ℕ) (hl : 1217 ≤ m) (hr : m ≤ 1248) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock38.length := ⟨m-1217, by
    change _ < 32
    omega⟩
  have h := checkBlock38 j
  have he : 1217+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock39 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (11,1050,260,1132),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (12,4066,2476,2564),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (12,2050,2060,2148)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock39 :
    ∀ j : Fin certifiedBlock39.length,
      rowValid (1249+j.val) (certifiedBlock39.get j) := by
  decide +kernel

private theorem block39 (m : ℕ) (hl : 1249 ≤ m) (hr : m ≤ 1280) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock39.length := ⟨m-1249, by
    change _ < 32
    omega⟩
  have h := checkBlock39 j
  have he : 1249+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock40 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,2090,3828,3292),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,2034,156,3508),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock40 :
    ∀ j : Fin certifiedBlock40.length,
      rowValid (1281+j.val) (certifiedBlock40.get j) := by
  decide +kernel

private theorem block40 (m : ℕ) (hl : 1281 ≤ m) (hr : m ≤ 1312) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock40.length := ⟨m-1281, by
    change _ < 32
    omega⟩
  have h := checkBlock40 j
  have he : 1281+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock41 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,10,2708,1532),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (12,2042,2468,1932),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock41 :
    ∀ j : Fin certifiedBlock41.length,
      rowValid (1313+j.val) (certifiedBlock41.get j) := by
  decide +kernel

private theorem block41 (m : ℕ) (hl : 1313 ≤ m) (hr : m ≤ 1344) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock41.length := ⟨m-1313, by
    change _ < 32
    omega⟩
  have h := checkBlock41 j
  have he : 1313+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock42 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (12,2082,2156,708),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock42 :
    ∀ j : Fin certifiedBlock42.length,
      rowValid (1345+j.val) (certifiedBlock42.get j) := by
  decide +kernel

private theorem block42 (m : ℕ) (hl : 1345 ≤ m) (hr : m ≤ 1376) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock42.length := ⟨m-1345, by
    change _ < 32
    omega⟩
  have h := checkBlock42 j
  have he : 1345+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock43 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (13,4122,3332,4204),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock43 :
    ∀ j : Fin certifiedBlock43.length,
      rowValid (1377+j.val) (certifiedBlock43.get j) := by
  decide +kernel

private theorem block43 (m : ℕ) (hl : 1377 ≤ m) (hr : m ≤ 1408) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock43.length := ⟨m-1377, by
    change _ < 32
    omega⟩
  have h := checkBlock43 j
  have he : 1377+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock44 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock44 :
    ∀ j : Fin certifiedBlock44.length,
      rowValid (1409+j.val) (certifiedBlock44.get j) := by
  decide +kernel

private theorem block44 (m : ℕ) (hl : 1409 ≤ m) (hr : m ≤ 1440) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock44.length := ⟨m-1409, by
    change _ < 32
    omega⟩
  have h := checkBlock44 j
  have he : 1409+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock45 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,4050,1340,1876),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (13,4114,7676,4116),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock45 :
    ∀ j : Fin certifiedBlock45.length,
      rowValid (1441+j.val) (certifiedBlock45.get j) := by
  decide +kernel

private theorem block45 (m : ℕ) (hl : 1441 ≤ m) (hr : m ≤ 1472) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock45.length := ⟨m-1441, by
    change _ < 32
    omega⟩
  have h := checkBlock45 j
  have he : 1441+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock46 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (11,1058,1132,1732),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock46 :
    ∀ j : Fin certifiedBlock46.length,
      rowValid (1473+j.val) (certifiedBlock46.get j) := by
  decide +kernel

private theorem block46 (m : ℕ) (hl : 1473 ≤ m) (hr : m ≤ 1504) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock46.length := ⟨m-1473, by
    change _ < 32
    omega⟩
  have h := checkBlock46 j
  have he : 1473+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock47 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (11,1050,260,1132),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (12,2018,428,516),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (13,4098,4108,4196)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock47 :
    ∀ j : Fin certifiedBlock47.length,
      rowValid (1505+j.val) (certifiedBlock47.get j) := by
  decide +kernel

private theorem block47 (m : ℕ) (hl : 1505 ≤ m) (hr : m ≤ 1536) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock47.length := ⟨m-1505, by
    change _ < 32
    omega⟩
  have h := checkBlock47 j
  have he : 1505+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock48 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,42,1780,1244),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,4082,2204,1460),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock48 :
    ∀ j : Fin certifiedBlock48.length,
      rowValid (1537+j.val) (certifiedBlock48.get j) := by
  decide +kernel

private theorem block48 (m : ℕ) (hl : 1537 ≤ m) (hr : m ≤ 1568) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock48.length := ⟨m-1537, by
    change _ < 32
    omega⟩
  have h := checkBlock48 j
  have he : 1537+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock49 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,2058,660,3580),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (13,4090,420,3980),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock49 :
    ∀ j : Fin certifiedBlock49.length,
      rowValid (1569+j.val) (certifiedBlock49.get j) := by
  decide +kernel

private theorem block49 (m : ℕ) (hl : 1569 ≤ m) (hr : m ≤ 1600) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock49.length := ⟨m-1569, by
    change _ < 32
    omega⟩
  have h := checkBlock49 j
  have he : 1569+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock50 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (13,34,4204,2756),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock50 :
    ∀ j : Fin certifiedBlock50.length,
      rowValid (1601+j.val) (certifiedBlock50.get j) := by
  decide +kernel

private theorem block50 (m : ℕ) (hl : 1601 ≤ m) (hr : m ≤ 1632) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock50.length := ⟨m-1601, by
    change _ < 32
    omega⟩
  have h := checkBlock50 j
  have he : 1601+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock51 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (12,2074,1284,2156),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock51 :
    ∀ j : Fin certifiedBlock51.length,
      rowValid (1633+j.val) (certifiedBlock51.get j) := by
  decide +kernel

private theorem block51 (m : ℕ) (hl : 1633 ≤ m) (hr : m ≤ 1664) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock51.length := ⟨m-1633, by
    change _ < 32
    omega⟩
  have h := checkBlock51 j
  have he : 1633+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock52 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock52 :
    ∀ j : Fin certifiedBlock52.length,
      rowValid (1665+j.val) (certifiedBlock52.get j) := by
  decide +kernel

private theorem block52 (m : ℕ) (hl : 1665 ≤ m) (hr : m ≤ 1696) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock52.length := ⟨m-1665, by
    change _ < 32
    omega⟩
  have h := checkBlock52 j
  have he : 1665+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock53 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,2002,3388,3924),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (12,2066,1532,2068),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock53 :
    ∀ j : Fin certifiedBlock53.length,
      rowValid (1697+j.val) (certifiedBlock53.get j) := by
  decide +kernel

private theorem block53 (m : ℕ) (hl : 1697 ≤ m) (hr : m ≤ 1728) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock53.length := ⟨m-1697, by
    change _ < 32
    omega⟩
  have h := checkBlock53 j
  have he : 1697+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock54 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (11,1058,1132,1732),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock54 :
    ∀ j : Fin certifiedBlock54.length,
      rowValid (1729+j.val) (certifiedBlock54.get j) := by
  decide +kernel

private theorem block54 (m : ℕ) (hl : 1729 ≤ m) (hr : m ≤ 1760) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock54.length := ⟨m-1729, by
    change _ < 32
    omega⟩
  have h := checkBlock54 j
  have he : 1729+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock55 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (11,1050,260,1132),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (12,4066,2476,2564),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (12,2050,2060,2148)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock55 :
    ∀ j : Fin certifiedBlock55.length,
      rowValid (1761+j.val) (certifiedBlock55.get j) := by
  decide +kernel

private theorem block55 (m : ℕ) (hl : 1761 ≤ m) (hr : m ≤ 1792) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock55.length := ⟨m-1761, by
    change _ < 32
    omega⟩
  have h := checkBlock55 j
  have he : 1761+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock56 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,2090,3828,3292),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,2034,156,3508),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock56 :
    ∀ j : Fin certifiedBlock56.length,
      rowValid (1793+j.val) (certifiedBlock56.get j) := by
  decide +kernel

private theorem block56 (m : ℕ) (hl : 1793 ≤ m) (hr : m ≤ 1824) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock56.length := ⟨m-1793, by
    change _ < 32
    omega⟩
  have h := checkBlock56 j
  have he : 1793+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock57 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,10,2708,1532),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (12,2042,2468,1932),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock57 :
    ∀ j : Fin certifiedBlock57.length,
      rowValid (1825+j.val) (certifiedBlock57.get j) := by
  decide +kernel

private theorem block57 (m : ℕ) (hl : 1825 ≤ m) (hr : m ≤ 1856) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock57.length := ⟨m-1825, by
    change _ < 32
    omega⟩
  have h := checkBlock57 j
  have he : 1825+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock58 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (12,2082,2156,708),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock58 :
    ∀ j : Fin certifiedBlock58.length,
      rowValid (1857+j.val) (certifiedBlock58.get j) := by
  decide +kernel

private theorem block58 (m : ℕ) (hl : 1857 ≤ m) (hr : m ≤ 1888) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock58.length := ⟨m-1857, by
    change _ < 32
    omega⟩
  have h := checkBlock58 j
  have he : 1857+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock59 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (13,26,7428,108),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock59 :
    ∀ j : Fin certifiedBlock59.length,
      rowValid (1889+j.val) (certifiedBlock59.get j) := by
  decide +kernel

private theorem block59 (m : ℕ) (hl : 1889 ≤ m) (hr : m ≤ 1920) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock59.length := ⟨m-1889, by
    change _ < 32
    omega⟩
  have h := checkBlock59 j
  have he : 1889+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock60 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock60 :
    ∀ j : Fin certifiedBlock60.length,
      rowValid (1921+j.val) (certifiedBlock60.get j) := by
  decide +kernel

private theorem block60 (m : ℕ) (hl : 1921 ≤ m) (hr : m ≤ 1952) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock60.length := ⟨m-1921, by
    change _ < 32
    omega⟩
  have h := checkBlock60 j
  have he : 1921+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock61 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,4050,1340,1876),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (13,18,3580,20),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock61 :
    ∀ j : Fin certifiedBlock61.length,
      rowValid (1953+j.val) (certifiedBlock61.get j) := by
  decide +kernel

private theorem block61 (m : ℕ) (hl : 1953 ≤ m) (hr : m ≤ 1984) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock61.length := ⟨m-1953, by
    change _ < 32
    omega⟩
  have h := checkBlock61 j
  have he : 1953+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock62 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (11,1058,1132,1732),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock62 :
    ∀ j : Fin certifiedBlock62.length,
      rowValid (1985+j.val) (certifiedBlock62.get j) := by
  decide +kernel

private theorem block62 (m : ℕ) (hl : 1985 ≤ m) (hr : m ≤ 2016) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock62.length := ⟨m-1985, by
    change _ < 32
    omega⟩
  have h := checkBlock62 j
  have he : 1985+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock63 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (11,1050,260,1132),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (12,2018,428,516),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (13,2,12,100)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock63 :
    ∀ j : Fin certifiedBlock63.length,
      rowValid (2017+j.val) (certifiedBlock63.get j) := by
  decide +kernel

private theorem block63 (m : ℕ) (hl : 2017 ≤ m) (hr : m ≤ 2048) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock63.length := ⟨m-2017, by
    change _ < 32
    omega⟩
  have h := checkBlock63 j
  have he : 2017+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock64 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,42,1780,1244),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,4082,2204,1460),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock64 :
    ∀ j : Fin certifiedBlock64.length,
      rowValid (2049+j.val) (certifiedBlock64.get j) := by
  decide +kernel

private theorem block64 (m : ℕ) (hl : 2049 ≤ m) (hr : m ≤ 2080) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock64.length := ⟨m-2049, by
    change _ < 32
    omega⟩
  have h := checkBlock64 j
  have he : 2049+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock65 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,2058,660,3580),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (13,8186,4516,8076),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock65 :
    ∀ j : Fin certifiedBlock65.length,
      rowValid (2081+j.val) (certifiedBlock65.get j) := by
  decide +kernel

private theorem block65 (m : ℕ) (hl : 2081 ≤ m) (hr : m ≤ 2112) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock65.length := ⟨m-2081, by
    change _ < 32
    omega⟩
  have h := checkBlock65 j
  have he : 2081+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock66 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (13,4130,108,6852),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock66 :
    ∀ j : Fin certifiedBlock66.length,
      rowValid (2113+j.val) (certifiedBlock66.get j) := by
  decide +kernel

private theorem block66 (m : ℕ) (hl : 2113 ≤ m) (hr : m ≤ 2144) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock66.length := ⟨m-2113, by
    change _ < 32
    omega⟩
  have h := checkBlock66 j
  have he : 2113+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock67 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (12,2074,1284,2156),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock67 :
    ∀ j : Fin certifiedBlock67.length,
      rowValid (2145+j.val) (certifiedBlock67.get j) := by
  decide +kernel

private theorem block67 (m : ℕ) (hl : 2145 ≤ m) (hr : m ≤ 2176) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock67.length := ⟨m-2145, by
    change _ < 32
    omega⟩
  have h := checkBlock67 j
  have he : 2145+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock68 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock68 :
    ∀ j : Fin certifiedBlock68.length,
      rowValid (2177+j.val) (certifiedBlock68.get j) := by
  decide +kernel

private theorem block68 (m : ℕ) (hl : 2177 ≤ m) (hr : m ≤ 2208) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock68.length := ⟨m-2177, by
    change _ < 32
    omega⟩
  have h := checkBlock68 j
  have he : 2177+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock69 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,2002,3388,3924),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (12,2066,1532,2068),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock69 :
    ∀ j : Fin certifiedBlock69.length,
      rowValid (2209+j.val) (certifiedBlock69.get j) := by
  decide +kernel

private theorem block69 (m : ℕ) (hl : 2209 ≤ m) (hr : m ≤ 2240) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock69.length := ⟨m-2209, by
    change _ < 32
    omega⟩
  have h := checkBlock69 j
  have he : 2209+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock70 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (11,1058,1132,1732),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock70 :
    ∀ j : Fin certifiedBlock70.length,
      rowValid (2241+j.val) (certifiedBlock70.get j) := by
  decide +kernel

private theorem block70 (m : ℕ) (hl : 2241 ≤ m) (hr : m ≤ 2272) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock70.length := ⟨m-2241, by
    change _ < 32
    omega⟩
  have h := checkBlock70 j
  have he : 2241+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock71 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (11,1050,260,1132),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (12,4066,2476,2564),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (12,2050,2060,2148)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock71 :
    ∀ j : Fin certifiedBlock71.length,
      rowValid (2273+j.val) (certifiedBlock71.get j) := by
  decide +kernel

private theorem block71 (m : ℕ) (hl : 2273 ≤ m) (hr : m ≤ 2304) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock71.length := ⟨m-2273, by
    change _ < 32
    omega⟩
  have h := checkBlock71 j
  have he : 2273+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock72 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,2090,3828,3292),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,2034,156,3508),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock72 :
    ∀ j : Fin certifiedBlock72.length,
      rowValid (2305+j.val) (certifiedBlock72.get j) := by
  decide +kernel

private theorem block72 (m : ℕ) (hl : 2305 ≤ m) (hr : m ≤ 2336) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock72.length := ⟨m-2305, by
    change _ < 32
    omega⟩
  have h := checkBlock72 j
  have he : 2305+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock73 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,10,2708,1532),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (12,2042,2468,1932),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock73 :
    ∀ j : Fin certifiedBlock73.length,
      rowValid (2337+j.val) (certifiedBlock73.get j) := by
  decide +kernel

private theorem block73 (m : ℕ) (hl : 2337 ≤ m) (hr : m ≤ 2368) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock73.length := ⟨m-2337, by
    change _ < 32
    omega⟩
  have h := checkBlock73 j
  have he : 2337+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock74 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (12,2082,2156,708),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock74 :
    ∀ j : Fin certifiedBlock74.length,
      rowValid (2369+j.val) (certifiedBlock74.get j) := by
  decide +kernel

private theorem block74 (m : ℕ) (hl : 2369 ≤ m) (hr : m ≤ 2400) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock74.length := ⟨m-2369, by
    change _ < 32
    omega⟩
  have h := checkBlock74 j
  have he : 2369+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock75 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (13,4122,3332,4204),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock75 :
    ∀ j : Fin certifiedBlock75.length,
      rowValid (2401+j.val) (certifiedBlock75.get j) := by
  decide +kernel

private theorem block75 (m : ℕ) (hl : 2401 ≤ m) (hr : m ≤ 2432) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock75.length := ⟨m-2401, by
    change _ < 32
    omega⟩
  have h := checkBlock75 j
  have he : 2401+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock76 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock76 :
    ∀ j : Fin certifiedBlock76.length,
      rowValid (2433+j.val) (certifiedBlock76.get j) := by
  decide +kernel

private theorem block76 (m : ℕ) (hl : 2433 ≤ m) (hr : m ≤ 2464) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock76.length := ⟨m-2433, by
    change _ < 32
    omega⟩
  have h := checkBlock76 j
  have he : 2433+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock77 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,4050,1340,1876),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (13,4114,7676,4116),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock77 :
    ∀ j : Fin certifiedBlock77.length,
      rowValid (2465+j.val) (certifiedBlock77.get j) := by
  decide +kernel

private theorem block77 (m : ℕ) (hl : 2465 ≤ m) (hr : m ≤ 2496) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock77.length := ⟨m-2465, by
    change _ < 32
    omega⟩
  have h := checkBlock77 j
  have he : 2465+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock78 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (11,1058,1132,1732),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock78 :
    ∀ j : Fin certifiedBlock78.length,
      rowValid (2497+j.val) (certifiedBlock78.get j) := by
  decide +kernel

private theorem block78 (m : ℕ) (hl : 2497 ≤ m) (hr : m ≤ 2528) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock78.length := ⟨m-2497, by
    change _ < 32
    omega⟩
  have h := checkBlock78 j
  have he : 2497+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock79 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (11,1050,260,1132),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (12,2018,428,516),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (13,4098,4108,4196)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock79 :
    ∀ j : Fin certifiedBlock79.length,
      rowValid (2529+j.val) (certifiedBlock79.get j) := by
  decide +kernel

private theorem block79 (m : ℕ) (hl : 2529 ≤ m) (hr : m ≤ 2560) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock79.length := ⟨m-2529, by
    change _ < 32
    omega⟩
  have h := checkBlock79 j
  have he : 2529+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock80 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,42,1780,1244),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,4082,2204,1460),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock80 :
    ∀ j : Fin certifiedBlock80.length,
      rowValid (2561+j.val) (certifiedBlock80.get j) := by
  decide +kernel

private theorem block80 (m : ℕ) (hl : 2561 ≤ m) (hr : m ≤ 2592) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock80.length := ⟨m-2561, by
    change _ < 32
    omega⟩
  have h := checkBlock80 j
  have he : 2561+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock81 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,2058,660,3580),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (13,4090,420,3980),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock81 :
    ∀ j : Fin certifiedBlock81.length,
      rowValid (2593+j.val) (certifiedBlock81.get j) := by
  decide +kernel

private theorem block81 (m : ℕ) (hl : 2593 ≤ m) (hr : m ≤ 2624) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock81.length := ⟨m-2593, by
    change _ < 32
    omega⟩
  have h := checkBlock81 j
  have he : 2593+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock82 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (13,34,4204,2756),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock82 :
    ∀ j : Fin certifiedBlock82.length,
      rowValid (2625+j.val) (certifiedBlock82.get j) := by
  decide +kernel

private theorem block82 (m : ℕ) (hl : 2625 ≤ m) (hr : m ≤ 2656) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock82.length := ⟨m-2625, by
    change _ < 32
    omega⟩
  have h := checkBlock82 j
  have he : 2625+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock83 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (12,2074,1284,2156),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock83 :
    ∀ j : Fin certifiedBlock83.length,
      rowValid (2657+j.val) (certifiedBlock83.get j) := by
  decide +kernel

private theorem block83 (m : ℕ) (hl : 2657 ≤ m) (hr : m ≤ 2688) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock83.length := ⟨m-2657, by
    change _ < 32
    omega⟩
  have h := checkBlock83 j
  have he : 2657+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock84 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock84 :
    ∀ j : Fin certifiedBlock84.length,
      rowValid (2689+j.val) (certifiedBlock84.get j) := by
  decide +kernel

private theorem block84 (m : ℕ) (hl : 2689 ≤ m) (hr : m ≤ 2720) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock84.length := ⟨m-2689, by
    change _ < 32
    omega⟩
  have h := checkBlock84 j
  have he : 2689+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock85 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,2002,3388,3924),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (12,2066,1532,2068),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock85 :
    ∀ j : Fin certifiedBlock85.length,
      rowValid (2721+j.val) (certifiedBlock85.get j) := by
  decide +kernel

private theorem block85 (m : ℕ) (hl : 2721 ≤ m) (hr : m ≤ 2752) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock85.length := ⟨m-2721, by
    change _ < 32
    omega⟩
  have h := checkBlock85 j
  have he : 2721+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock86 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (11,1058,1132,1732),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock86 :
    ∀ j : Fin certifiedBlock86.length,
      rowValid (2753+j.val) (certifiedBlock86.get j) := by
  decide +kernel

private theorem block86 (m : ℕ) (hl : 2753 ≤ m) (hr : m ≤ 2784) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock86.length := ⟨m-2753, by
    change _ < 32
    omega⟩
  have h := checkBlock86 j
  have he : 2753+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock87 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (11,1050,260,1132),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (12,4066,2476,2564),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (12,2050,2060,2148)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock87 :
    ∀ j : Fin certifiedBlock87.length,
      rowValid (2785+j.val) (certifiedBlock87.get j) := by
  decide +kernel

private theorem block87 (m : ℕ) (hl : 2785 ≤ m) (hr : m ≤ 2816) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock87.length := ⟨m-2785, by
    change _ < 32
    omega⟩
  have h := checkBlock87 j
  have he : 2785+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock88 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,2090,3828,3292),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,2034,156,3508),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock88 :
    ∀ j : Fin certifiedBlock88.length,
      rowValid (2817+j.val) (certifiedBlock88.get j) := by
  decide +kernel

private theorem block88 (m : ℕ) (hl : 2817 ≤ m) (hr : m ≤ 2848) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock88.length := ⟨m-2817, by
    change _ < 32
    omega⟩
  have h := checkBlock88 j
  have he : 2817+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock89 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,10,2708,1532),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (12,2042,2468,1932),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock89 :
    ∀ j : Fin certifiedBlock89.length,
      rowValid (2849+j.val) (certifiedBlock89.get j) := by
  decide +kernel

private theorem block89 (m : ℕ) (hl : 2849 ≤ m) (hr : m ≤ 2880) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock89.length := ⟨m-2849, by
    change _ < 32
    omega⟩
  have h := checkBlock89 j
  have he : 2849+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock90 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (12,2082,2156,708),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock90 :
    ∀ j : Fin certifiedBlock90.length,
      rowValid (2881+j.val) (certifiedBlock90.get j) := by
  decide +kernel

private theorem block90 (m : ℕ) (hl : 2881 ≤ m) (hr : m ≤ 2912) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock90.length := ⟨m-2881, by
    change _ < 32
    omega⟩
  have h := checkBlock90 j
  have he : 2881+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock91 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (13,26,7428,108),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock91 :
    ∀ j : Fin certifiedBlock91.length,
      rowValid (2913+j.val) (certifiedBlock91.get j) := by
  decide +kernel

private theorem block91 (m : ℕ) (hl : 2913 ≤ m) (hr : m ≤ 2944) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock91.length := ⟨m-2913, by
    change _ < 32
    omega⟩
  have h := checkBlock91 j
  have he : 2913+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock92 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock92 :
    ∀ j : Fin certifiedBlock92.length,
      rowValid (2945+j.val) (certifiedBlock92.get j) := by
  decide +kernel

private theorem block92 (m : ℕ) (hl : 2945 ≤ m) (hr : m ≤ 2976) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock92.length := ⟨m-2945, by
    change _ < 32
    omega⟩
  have h := checkBlock92 j
  have he : 2945+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock93 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,4050,1340,1876),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (13,18,3580,20),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock93 :
    ∀ j : Fin certifiedBlock93.length,
      rowValid (2977+j.val) (certifiedBlock93.get j) := by
  decide +kernel

private theorem block93 (m : ℕ) (hl : 2977 ≤ m) (hr : m ≤ 3008) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock93.length := ⟨m-2977, by
    change _ < 32
    omega⟩
  have h := checkBlock93 j
  have he : 2977+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock94 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (11,1058,1132,1732),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock94 :
    ∀ j : Fin certifiedBlock94.length,
      rowValid (3009+j.val) (certifiedBlock94.get j) := by
  decide +kernel

private theorem block94 (m : ℕ) (hl : 3009 ≤ m) (hr : m ≤ 3040) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock94.length := ⟨m-3009, by
    change _ < 32
    omega⟩
  have h := checkBlock94 j
  have he : 3009+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock95 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (11,1050,260,1132),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (12,2018,428,516),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (13,2,12,100)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock95 :
    ∀ j : Fin certifiedBlock95.length,
      rowValid (3041+j.val) (certifiedBlock95.get j) := by
  decide +kernel

private theorem block95 (m : ℕ) (hl : 3041 ≤ m) (hr : m ≤ 3072) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock95.length := ⟨m-3041, by
    change _ < 32
    omega⟩
  have h := checkBlock95 j
  have he : 3041+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock96 : List (ℕ × ℤ × ℤ × ℤ) := [
  (12,42,1780,1244),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,1002,52,796),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (12,4082,2204,1460),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock96 :
    ∀ j : Fin certifiedBlock96.length,
      rowValid (3073+j.val) (certifiedBlock96.get j) := by
  decide +kernel

private theorem block96 (m : ℕ) (hl : 3073 ≤ m) (hr : m ≤ 3104) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock96.length := ⟨m-3073, by
    change _ < 32
    omega⟩
  have h := checkBlock96 j
  have he : 3073+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock97 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (12,2058,660,3580),
  (11,978,316,852),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (13,8186,4516,8076),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,2010,1092,1708),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (11,1042,508,1044),
  (8,122,36,12),
  (10,514,524,612)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock97 :
    ∀ j : Fin certifiedBlock97.length,
      rowValid (3105+j.val) (certifiedBlock97.get j) := by
  decide +kernel

private theorem block97 (m : ℕ) (hl : 3105 ≤ m) (hr : m ≤ 3136) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock97.length := ⟨m-3105, by
    change _ < 32
    omega⟩
  have h := checkBlock97 j
  have he : 3105+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock98 : List (ℕ × ℤ × ℤ × ℤ) := [
  (10,554,244,732),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (10,490,564,284),
  (7,50,92,116),
  (9,282,4,364),
  (13,4130,108,6852),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (10,498,668,948),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock98 :
    ∀ j : Fin certifiedBlock98.length,
      rowValid (3137+j.val) (certifiedBlock98.get j) := by
  decide +kernel

private theorem block98 (m : ℕ) (hl : 3137 ≤ m) (hr : m ≤ 3168) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock98.length := ⟨m-3137, by
    change _ < 32
    omega⟩
  have h := checkBlock98 j
  have he : 3137+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock99 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (10,522,148,1020),
  (10,466,828,340),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (12,2074,1284,2156),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (10,506,932,396),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (10,474,580,172),
  (11,994,1452,1540),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (10,530,1020,532),
  (8,122,36,12),
  (11,1026,1036,1124)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock99 :
    ∀ j : Fin certifiedBlock99.length,
      rowValid (3169+j.val) (certifiedBlock99.get j) := by
  decide +kernel

private theorem block99 (m : ℕ) (hl : 3169 ≤ m) (hr : m ≤ 3200) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock99.length := ⟨m-3169, by
    change _ < 32
    omega⟩
  have h := checkBlock99 j
  have he : 3169+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock100 : List (ℕ × ℤ × ℤ × ℤ) := [
  (11,1066,756,220),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (9,266,404,252),
  (9,210,60,84),
  (7,58,100,76),
  (7,66,76,36),
  (11,2026,1076,1820),
  (7,50,92,116),
  (9,282,4,364),
  (10,546,620,196),
  (7,74,84,60),
  (8,146,124,148),
  (9,250,164,140),
  (8,130,140,228),
  (8,170,116,92),
  (11,1010,1180,436),
  (9,218,324,428),
  (9,226,172,260),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (9,274,252,276),
  (8,122,36,12),
  (9,258,268,356)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock100 :
    ∀ j : Fin certifiedBlock100.length,
      rowValid (3201+j.val) (certifiedBlock100.get j) := by
  decide +kernel

private theorem block100 (m : ℕ) (hl : 3201 ≤ m) (hr : m ≤ 3232) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock100.length := ⟨m-3201, by
    change _ < 32
    omega⟩
  have h := checkBlock100 j
  have he : 3201+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


private def certifiedBlock101 : List (ℕ × ℤ × ℤ × ℤ) := [
  (9,298,500,476),
  (8,114,28,52),
  (8,90,196,44),
  (8,98,44,132),
  (11,1034,1684,508),
  (12,2002,3388,3924),
  (7,58,100,76),
  (7,66,76,36),
  (9,234,308,28),
  (7,50,92,116),
  (10,538,772,620),
  (9,290,364,452),
  (7,74,84,60),
  (8,146,124,148),
  (11,1018,1444,908),
  (8,130,140,228),
  (8,170,116,92),
  (9,242,412,180),
  (11,986,68,684),
  (10,482,940,4),
  (8,138,20,124),
  (8,82,188,212),
  (7,58,100,76),
  (7,66,76,36),
  (8,106,180,156),
  (7,50,92,116),
  (8,154,132,236),
  (8,162,236,68),
  (7,74,84,60),
  (12,2066,1532,2068),
  (8,122,36,12)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem checkBlock101 :
    ∀ j : Fin certifiedBlock101.length,
      rowValid (3233+j.val) (certifiedBlock101.get j) := by
  decide +kernel

private theorem block101 (m : ℕ) (hl : 3233 ≤ m) (hr : m ≤ 3263) :
    ∃ p, rowValid m p := by
  let j : Fin certifiedBlock101.length := ⟨m-3233, by
    change _ < 31
    omega⟩
  have h := checkBlock101 j
  have he : 3233+j.val=m := by dsimp [j]; omega
  rw [he] at h
  exact ⟨_,h⟩


set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem allRows (m : ℕ) (hl : 1 ≤ m) (hr : m ≤ 3263) :
    ∃ p, rowValid m p := by
  by_cases h0 : m ≤ 32
  · exact block0 m (by omega) h0
  by_cases h1 : m ≤ 64
  · exact block1 m (by omega) h1
  by_cases h2 : m ≤ 96
  · exact block2 m (by omega) h2
  by_cases h3 : m ≤ 128
  · exact block3 m (by omega) h3
  by_cases h4 : m ≤ 160
  · exact block4 m (by omega) h4
  by_cases h5 : m ≤ 192
  · exact block5 m (by omega) h5
  by_cases h6 : m ≤ 224
  · exact block6 m (by omega) h6
  by_cases h7 : m ≤ 256
  · exact block7 m (by omega) h7
  by_cases h8 : m ≤ 288
  · exact block8 m (by omega) h8
  by_cases h9 : m ≤ 320
  · exact block9 m (by omega) h9
  by_cases h10 : m ≤ 352
  · exact block10 m (by omega) h10
  by_cases h11 : m ≤ 384
  · exact block11 m (by omega) h11
  by_cases h12 : m ≤ 416
  · exact block12 m (by omega) h12
  by_cases h13 : m ≤ 448
  · exact block13 m (by omega) h13
  by_cases h14 : m ≤ 480
  · exact block14 m (by omega) h14
  by_cases h15 : m ≤ 512
  · exact block15 m (by omega) h15
  by_cases h16 : m ≤ 544
  · exact block16 m (by omega) h16
  by_cases h17 : m ≤ 576
  · exact block17 m (by omega) h17
  by_cases h18 : m ≤ 608
  · exact block18 m (by omega) h18
  by_cases h19 : m ≤ 640
  · exact block19 m (by omega) h19
  by_cases h20 : m ≤ 672
  · exact block20 m (by omega) h20
  by_cases h21 : m ≤ 704
  · exact block21 m (by omega) h21
  by_cases h22 : m ≤ 736
  · exact block22 m (by omega) h22
  by_cases h23 : m ≤ 768
  · exact block23 m (by omega) h23
  by_cases h24 : m ≤ 800
  · exact block24 m (by omega) h24
  by_cases h25 : m ≤ 832
  · exact block25 m (by omega) h25
  by_cases h26 : m ≤ 864
  · exact block26 m (by omega) h26
  by_cases h27 : m ≤ 896
  · exact block27 m (by omega) h27
  by_cases h28 : m ≤ 928
  · exact block28 m (by omega) h28
  by_cases h29 : m ≤ 960
  · exact block29 m (by omega) h29
  by_cases h30 : m ≤ 992
  · exact block30 m (by omega) h30
  by_cases h31 : m ≤ 1024
  · exact block31 m (by omega) h31
  by_cases h32 : m ≤ 1056
  · exact block32 m (by omega) h32
  by_cases h33 : m ≤ 1088
  · exact block33 m (by omega) h33
  by_cases h34 : m ≤ 1120
  · exact block34 m (by omega) h34
  by_cases h35 : m ≤ 1152
  · exact block35 m (by omega) h35
  by_cases h36 : m ≤ 1184
  · exact block36 m (by omega) h36
  by_cases h37 : m ≤ 1216
  · exact block37 m (by omega) h37
  by_cases h38 : m ≤ 1248
  · exact block38 m (by omega) h38
  by_cases h39 : m ≤ 1280
  · exact block39 m (by omega) h39
  by_cases h40 : m ≤ 1312
  · exact block40 m (by omega) h40
  by_cases h41 : m ≤ 1344
  · exact block41 m (by omega) h41
  by_cases h42 : m ≤ 1376
  · exact block42 m (by omega) h42
  by_cases h43 : m ≤ 1408
  · exact block43 m (by omega) h43
  by_cases h44 : m ≤ 1440
  · exact block44 m (by omega) h44
  by_cases h45 : m ≤ 1472
  · exact block45 m (by omega) h45
  by_cases h46 : m ≤ 1504
  · exact block46 m (by omega) h46
  by_cases h47 : m ≤ 1536
  · exact block47 m (by omega) h47
  by_cases h48 : m ≤ 1568
  · exact block48 m (by omega) h48
  by_cases h49 : m ≤ 1600
  · exact block49 m (by omega) h49
  by_cases h50 : m ≤ 1632
  · exact block50 m (by omega) h50
  by_cases h51 : m ≤ 1664
  · exact block51 m (by omega) h51
  by_cases h52 : m ≤ 1696
  · exact block52 m (by omega) h52
  by_cases h53 : m ≤ 1728
  · exact block53 m (by omega) h53
  by_cases h54 : m ≤ 1760
  · exact block54 m (by omega) h54
  by_cases h55 : m ≤ 1792
  · exact block55 m (by omega) h55
  by_cases h56 : m ≤ 1824
  · exact block56 m (by omega) h56
  by_cases h57 : m ≤ 1856
  · exact block57 m (by omega) h57
  by_cases h58 : m ≤ 1888
  · exact block58 m (by omega) h58
  by_cases h59 : m ≤ 1920
  · exact block59 m (by omega) h59
  by_cases h60 : m ≤ 1952
  · exact block60 m (by omega) h60
  by_cases h61 : m ≤ 1984
  · exact block61 m (by omega) h61
  by_cases h62 : m ≤ 2016
  · exact block62 m (by omega) h62
  by_cases h63 : m ≤ 2048
  · exact block63 m (by omega) h63
  by_cases h64 : m ≤ 2080
  · exact block64 m (by omega) h64
  by_cases h65 : m ≤ 2112
  · exact block65 m (by omega) h65
  by_cases h66 : m ≤ 2144
  · exact block66 m (by omega) h66
  by_cases h67 : m ≤ 2176
  · exact block67 m (by omega) h67
  by_cases h68 : m ≤ 2208
  · exact block68 m (by omega) h68
  by_cases h69 : m ≤ 2240
  · exact block69 m (by omega) h69
  by_cases h70 : m ≤ 2272
  · exact block70 m (by omega) h70
  by_cases h71 : m ≤ 2304
  · exact block71 m (by omega) h71
  by_cases h72 : m ≤ 2336
  · exact block72 m (by omega) h72
  by_cases h73 : m ≤ 2368
  · exact block73 m (by omega) h73
  by_cases h74 : m ≤ 2400
  · exact block74 m (by omega) h74
  by_cases h75 : m ≤ 2432
  · exact block75 m (by omega) h75
  by_cases h76 : m ≤ 2464
  · exact block76 m (by omega) h76
  by_cases h77 : m ≤ 2496
  · exact block77 m (by omega) h77
  by_cases h78 : m ≤ 2528
  · exact block78 m (by omega) h78
  by_cases h79 : m ≤ 2560
  · exact block79 m (by omega) h79
  by_cases h80 : m ≤ 2592
  · exact block80 m (by omega) h80
  by_cases h81 : m ≤ 2624
  · exact block81 m (by omega) h81
  by_cases h82 : m ≤ 2656
  · exact block82 m (by omega) h82
  by_cases h83 : m ≤ 2688
  · exact block83 m (by omega) h83
  by_cases h84 : m ≤ 2720
  · exact block84 m (by omega) h84
  by_cases h85 : m ≤ 2752
  · exact block85 m (by omega) h85
  by_cases h86 : m ≤ 2784
  · exact block86 m (by omega) h86
  by_cases h87 : m ≤ 2816
  · exact block87 m (by omega) h87
  by_cases h88 : m ≤ 2848
  · exact block88 m (by omega) h88
  by_cases h89 : m ≤ 2880
  · exact block89 m (by omega) h89
  by_cases h90 : m ≤ 2912
  · exact block90 m (by omega) h90
  by_cases h91 : m ≤ 2944
  · exact block91 m (by omega) h91
  by_cases h92 : m ≤ 2976
  · exact block92 m (by omega) h92
  by_cases h93 : m ≤ 3008
  · exact block93 m (by omega) h93
  by_cases h94 : m ≤ 3040
  · exact block94 m (by omega) h94
  by_cases h95 : m ≤ 3072
  · exact block95 m (by omega) h95
  by_cases h96 : m ≤ 3104
  · exact block96 m (by omega) h96
  by_cases h97 : m ≤ 3136
  · exact block97 m (by omega) h97
  by_cases h98 : m ≤ 3168
  · exact block98 m (by omega) h98
  by_cases h99 : m ≤ 3200
  · exact block99 m (by omega) h99
  by_cases h100 : m ≤ 3232
  · exact block100 m (by omega) h100
  exact block101 m (by omega) hr

private theorem const_term_large {n : ℕ} (hn : 100 ≤ n) (hn' : n < 26112)
    {g : ℚ[X]} (hdiv : g ∣ polyQ n) {A : ℤ[X]} (hAm : A.Monic) (hAd : A.natDegree=3)
    (hAmap : A.map (Int.castRingHom ℚ) = C (g.coeff 0)⁻¹ * g.reverse) :
    (512:ℤ) < |A.coeff 0| := by
  have hnR : (n:ℝ) ≤ 26112 := by exact_mod_cast hn'.le
  have hnR0 : (0:ℝ) ≤ n := by positivity
  have hLt : 64*1*n < (n+1)^2 := by
    have hh := Nat.mul_le_mul_right n (show 64 ≤ n by omega)
    nlinarith
  have hExp : 16*(n:ℝ)*((n:ℝ)+1) ≤ (1+1/(1:ℝ))^(n+1-n/2) := by
    norm_num only [div_one,show (1:ℝ)+1 = 2 by norm_num]
    calc
      _ ≤ 16*(26112:ℝ)*26113 := by
        have hh := mul_le_mul hnR (show (n:ℝ)+1 ≤ 26113 by linarith) (by positivity) (by norm_num)
        nlinarith only [hh]
      _ ≤ (2:ℝ)^34 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h := (cubic_const_bounds (D:=1) (by decide) (by omega) hLt (by simpa only [Nat.cast_one] using hExp) hdiv hAm hAd hAmap).1
  have h' : (512:ℝ) < |(A.coeff 0:ℝ)| := by norm_num at h ⊢; exact h
  exact_mod_cast h'

theorem no_cubic_mod_three {n : ℕ} (hn : 11 ≤ n) (hn' : n < 26112) (hres : n%8=3)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree=3) : ¬ g ∣ polyQ n := by
  intro hdiv
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  obtain ⟨_,A,hAm,hAd,hAmap,hA0,hA1,_⟩ :=
    cubic_factor_restrictions_strong hn ho hg hd hdiv
  obtain ⟨U,V,hUV,_,_,_,_,_,_,hUmap⟩ := exists_int_factors_of_rat_dvd n hg hdiv
  have hA : A = U.reverse := by
    ext i
    have hie := congrArg (fun p : ℚ[X] => p.coeff i) (hAmap.trans hUmap.symm)
    simp only [coeff_map,Int.coe_castRingHom] at hie
    exact_mod_cast hie
  let m := n/8
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hm' : m ≤ 3263 := by dsimp [m]; omega
  have hne : 8*m+3=n := by dsimp [m]; omega
  obtain ⟨⟨bits,a,b,c⟩,hp⟩ := allRows m hm hm'
  change 0 < bits ∧ (2:ℤ) ∣ a ∧ (2:ℤ) ∣ b ∧ (4:ℤ) ∣ c ∧
    checkedRemainder (8*m+3) bits a b c ∧ _ at hp
  obtain ⟨hbits,ha,hb,hc,hr,hex⟩ := hp
  have hai := (reciprocal_coeffs_even_of_cubic hg hd hdiv hAmap).2
  have hbi : (2:ℤ) ∣ A.coeff 1 := (by decide : (2:ℤ)∣4).trans (hA1 hres)
  have hci : (4:ℤ) ∣ A.coeff 0 := by have := constant_congruence _ hA0; omega
  have hzero (i : Fin 3) : (2:ℤ)^(2*pop m+bits) ∣
      coordinateSum (8*m+3) (A.coeff 2) (A.coeff 1) (A.coeff 0) i := by
    rw [hne,zero_of_cubic_factor hUV hA hAm hAd]
    exact dvd_zero _
  obtain ⟨hAmod,hBmod,hCmod⟩ := unique_coefficients m hm hai hbi hci ha hb hc
    bits hzero (checkedRemainder_sound m bits hbits ha hb hc hr)
  have hsize := cubic_coeff_bounds hAm hAd (fun z hz => reciprocal_root_norm_lt hdiv hAm hAmap z hz)
  have hba : |A.coeff 2| < (48:ℤ) := by exact_mod_cast hsize.1
  have hbb : |A.coeff 1| < (768:ℤ) := by exact_mod_cast hsize.2.1
  have hbc : |A.coeff 0| < (4096:ℤ) := by exact_mod_cast hsize.2.2
  change (48 ≤ a ∧ a ≤ (2:ℤ)^bits-48) ∨ (768 ≤ b ∧ b ≤ (2:ℤ)^bits-768) ∨
    (bits=13 ∧ 100 ≤ 8*m+3 ∧ ((0 ≤ c ∧ c ≤ 512) ∨ (7680 ≤ c ∧ c < 8192))) at hex
  rcases hex with haBad | hbBad | ⟨hprec,hN,hcBad⟩
  · exact excluded_by_residue_gap (by positivity) hba haBad.1 haBad.2 hAmod
  · exact excluded_by_residue_gap (by positivity) hbb hbBad.1 hbBad.2 hBmod
  · rw [hprec] at hCmod
    rw [hne] at hN
    have hlarge := const_term_large hN hn' hdiv hAm hAd hAmap
    obtain ⟨x,hx⟩ := hCmod
    change A.coeff 0-c = 8192*x at hx
    have hAb := abs_lt.mp hbc
    have hsmall : |A.coeff 0| ≤ (512:ℤ) := by
      apply abs_le.mpr
      rcases hcBad with h | h
      · have hx0 : x = 0 := by omega
        omega
      · have hx0 : x = -1 := by omega
        omega
    omega

end OMA.A115257Cubic.Three

namespace OMA.A115257Cubic

open Polynomial OeisA115257

/-- No monic rational cubic divides the A115257 polynomial of odd degree at least eleven. -/
theorem no_cubic_any_odd_degree {n : ℕ} (hn : 11 ≤ n) (ho : Odd n)
    {g : ℚ[X]} (hg : g.Monic) (hd : g.natDegree = 3) : ¬ g ∣ polyQ n := by
  intro hdiv
  by_cases hlarge : 26112 ≤ n
  · exact no_cubic_above_26112 hlarge ho hg hd hdiv
  obtain ⟨_,hn3 | hn5⟩ := bounded_cubic_cases hn ho hg hd hdiv
  · exact Three.no_cubic_mod_three hn (by omega) hn3 hg hd hdiv
  · exact Adic.no_cubic_mod_five hn hn5 hg hd hdiv

end OMA.A115257Cubic

open Polynomial OeisA115257 OMA.A115257Cubic

theorem OMA.solution : OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro r m hr ho hm _ _ _ g hg hd
  have hpow : 8 ≤ 2^r := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hn : 11 ≤ 2^r+m := by omega
  have hOdd : Odd (2^r+m) := by
    obtain ⟨w, hw⟩ := (dvd_pow_self 2 (show r ≠ 0 by omega) : 2 ∣ 2^r)
    obtain ⟨v,hv⟩ := ho
    exact ⟨w+v,by omega⟩
  exact no_cubic_any_odd_degree hn hOdd hg hd

