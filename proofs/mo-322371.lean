import OMAStatements.S_mo_322371
import Mathlib

namespace Aux322371

open Polynomial PowerSeries
open scoped RatFunc LaurentSeries

lemma key {K : Type} [Field K] (g : PowerSeries K) (e : ℕ → ℕ) (he : StrictMono e)
    (hgap : ∀ k m, e k < m → m < e (k+1) → PowerSeries.coeff m g = 0)
    (hne : ∀ k, PowerSeries.coeff (e k) g ≠ 0)
    (hgrow : ∀ D d : ℕ, ∃ k0, ∀ k, k0 ≤ k → D + d * e k < e (k+1))
    (p : K[X][X]) (hp : p ≠ 0) : Polynomial.aeval g p ≠ 0 := by
  intro h0
  set T : ℕ → K[X] := fun k => PowerSeries.trunc (e k + 1) g with hT
  have hdeg : ∀ k, (T k).natDegree ≤ e k := fun k =>
    Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt g (e k))
  have hdvd : ∀ k, (PowerSeries.X : K⟦X⟧)^(e (k+1)) ∣ g - (T k : K⟦X⟧) := by
    intro k
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with h
    · simp
    · have := hgap k m (by omega) hm
      simp [this]
  have hev : ∀ k, (PowerSeries.X : K⟦X⟧)^(e (k+1)) ∣ ((p.eval (T k) : K[X]) : K⟦X⟧) := by
    intro k
    have h1 : g - (T k : K⟦X⟧) ∣ Polynomial.aeval g p - Polynomial.aeval (T k : K⟦X⟧) p := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        Polynomial.eval₂_eq_eval_map]
      exact Polynomial.sub_dvd_eval_sub _ _ _
    have h2 : Polynomial.aeval (T k : K⟦X⟧) p = ((p.eval (T k) : K[X]) : K⟦X⟧) := by
      have := Polynomial.aeval_algebraMap_apply (A := K[X]) (K⟦X⟧) (T k) p
      exact this
    rw [h0, zero_sub, h2] at h1
    exact (dvd_neg.mp ((hdvd k).trans h1))
  obtain ⟨k0, hk0⟩ := hgrow (p.support.sup (fun i => (p.coeff i).natDegree)) p.natDegree
  have hbd : ∀ k, (p.eval (T k)).natDegree ≤
      p.support.sup (fun i => (p.coeff i).natDegree) + p.natDegree * e k := by
    intro k
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (p.coeff i).natDegree ≤ p.support.sup (fun i => (p.coeff i).natDegree) :=
      Finset.le_sup (f := fun i => (p.coeff i).natDegree) hi
    have h2 : (T k ^ i).natDegree ≤ p.natDegree * e k := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      exact Nat.mul_le_mul (Polynomial.le_natDegree_of_mem_supp i hi) (hdeg k)
    omega
  have hroot : ∀ k, k0 ≤ k → p.eval (T k) = 0 := by
    intro k hk
    by_contra hq
    have h1 := hev k
    rw [PowerSeries.X_pow_dvd_iff] at h1
    have h2 := h1 (p.eval (T k)).natDegree (lt_of_le_of_lt (hbd k) (hk0 k hk))
    rw [Polynomial.coeff_coe] at h2
    exact hq (Polynomial.leadingCoeff_eq_zero.mp h2)
  have hTinj : ∀ j k, j < k → T j ≠ T k := by
    intro j k hjk hE
    have h1 : (T j).coeff (e k) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg j) (he hjk))
    have h2 : (T k).coeff (e k) = PowerSeries.coeff (e k) g := by
      rw [hT]; simp [PowerSeries.coeff_trunc]
    rw [hE, h2] at h1
    exact hne k h1
  have hinj : Function.Injective (fun k => T (k0 + k)) := by
    intro j k hjk
    rcases lt_trichotomy j k with h | h | h
    · exact absurd hjk (hTinj _ _ (by omega))
    · exact h
    · exact absurd hjk.symm (hTinj _ _ (by omega))
  have hfin := Polynomial.finite_setOfPred_isRoot hp
  have hinf := Set.infinite_range_of_injective hinj
  apply hinf
  apply hfin.subset
  rintro _ ⟨k, rfl⟩
  exact hroot (k0 + k) (by omega)

lemma transc {K : Type} [Field K] (g : PowerSeries K) (e : ℕ → ℕ) (he : StrictMono e)
    (hgap : ∀ k m, e k < m → m < e (k+1) → PowerSeries.coeff m g = 0)
    (hne : ∀ k, PowerSeries.coeff (e k) g ≠ 0)
    (hgrow : ∀ D d : ℕ, ∃ k0, ∀ k, k0 ≤ k → D + d * e k < e (k+1)) :
    Transcendental (RatFunc K) ((g : PowerSeries K) : LaurentSeries K) := by
  intro halg
  rw [← IsFractionRing.isAlgebraic_iff K[X] (RatFunc K) (LaurentSeries K)] at halg
  obtain ⟨p, hp, hpe⟩ := halg
  have : IsScalarTower K[X] K⟦X⟧ (LaurentSeries K) := by
    refine IsScalarTower.of_algebraMap_eq (fun q => ?_)
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (LaurentSeries K)]
    have := RatFunc.coe_coe (F := K) q
    exact this.symm
  have h := Polynomial.aeval_algebraMap_apply (A := K⟦X⟧) (LaurentSeries K) g p
  have h3 : (algebraMap K⟦X⟧ (LaurentSeries K)) g = (g : LaurentSeries K) := rfl
  rw [h3, hpe] at h
  have h4 : Polynomial.aeval g p = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero]
    exact h.symm
  exact key g e he hgap hne hgrow p hp h4

noncomputable def dig (n : ℕ) : Bool :=
  @decide (∃ k : ℕ, n = (k+1).factorial) (Classical.propDecidable _)

lemma dig_fact (k : ℕ) : dig ((k+1).factorial) = true := by
  simp only [dig, decide_eq_true_eq]
  exact ⟨k, rfl⟩

lemma dig_gap (k m : ℕ) (h1 : (k+1).factorial < m) (h2 : m < (k+2).factorial) : dig m = false := by
  simp only [dig, decide_eq_false_iff_not]
  rintro ⟨j, rfl⟩
  rw [Nat.factorial_lt (by omega)] at h1 h2
  omega

lemma grow (D d : ℕ) : ∃ k0, ∀ k, k0 ≤ k → D + d * (k+1).factorial < (k+1+1).factorial := by
  refine ⟨D + d, fun k hk => ?_⟩
  rw [Nat.factorial_succ (k+1)]
  have := Nat.factorial_pos (k+1)
  nlinarith

lemma summ : Summable (fun n => if dig n then (2:ℤ_[2])^n else 0) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => (1/2 : ℝ)^n) summable_geometric_two ?_
  intro n
  split_ifs
  · rw [norm_pow]
    have : ‖(2:ℤ_[2])‖ = 1/2 := by
      have := PadicInt.norm_p (p := 2)
      simpa using this
    rw [this]
  · simp

end Aux322371

theorem OMA.solution : type_of% @OMA.S_mo_322371.main := by
  refine ⟨fun n _ => Aux322371.dig n, PowerSeries.mk (fun _ => ∑' n, if Aux322371.dig n then (2:ℤ_[2])^n else 0),
    ∑' n, if Aux322371.dig n then (2:ℤ_[2])^n else 0, ?_, ?_, ?_⟩
  · intro m
    rw [PowerSeries.coeff_mk]
    exact Aux322371.summ.hasSum
  · ext m
    rw [sub_mul, one_mul, map_sub]
    cases m with
    | zero => simp
    | succ m => simp [PowerSeries.coeff_succ_X_mul]
  · apply Aux322371.transc _ (fun k => (k+1).factorial)
    · intro a b hab
      exact (Nat.factorial_lt (by omega)).mpr (by omega)
    · intro k m h1 h2
      simp [OMA.S_mo_322371.diag, Aux322371.dig_gap k m h1 h2]
    · intro k
      simp [OMA.S_mo_322371.diag, Aux322371.dig_fact k]
    · exact Aux322371.grow
