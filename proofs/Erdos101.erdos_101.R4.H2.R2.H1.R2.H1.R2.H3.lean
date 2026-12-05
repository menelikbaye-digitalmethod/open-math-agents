import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2
import Mathlib

/-!
# Transversal Vandermonde-Monomial Annihilation on Covered Fibers (`Erdos101...R2.H1.R2.H3`)

Given a nonzero bivariate polynomial `F` of total degree at most `d` vanishing on every fiber
`S a` for `a ∈ A₀` (`c * A.card ≤ A₀.card`), its coefficients on `I = Fin (d + 2) × Fin (d + 2)`
form a nonzero vector `w` annihilating the evaluation matrix `M i j = (p i 0)^j.1 * (p i 1)^j.2`
from the right (`M *ᵥ w = 0`) for every transversal chosen from `I`-tuples in `A₀`. Hence `M.det = 0`,
producing a nonzero left-kernel vector `u ᵥ* M = 0` that refutes row linear independence on all
`A₀.card ^ (k * k) ≥ c ^ (k * k) * A.card ^ (k * k)` tuples supported on `A₀`.
-/

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators Matrix

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2_H1_R2.H3 := by
  intro α A S d c hc F hF hd hmass
  dsimp only
  let k : ℕ := d + 2
  let I := Fin k × Fin k
  let mon : I → (Fin 2 →₀ ℕ) := fun j =>
    Finsupp.equivFunOnFinite.symm (fun r : Fin 2 => if r = 0 then j.1.val else j.2.val)
  have hmon_inj : Function.Injective mon := by
    intro j₁ j₂ h
    have h0 : mon j₁ 0 = mon j₂ 0 := congrArg (fun m : Fin 2 →₀ ℕ => m 0) h
    have h1 : mon j₁ 1 = mon j₂ 1 := congrArg (fun m : Fin 2 →₀ ℕ => m 1) h
    exact Prod.ext (Fin.ext h0) (Fin.ext h1)
  have hm_mem : ∀ m ∈ F.support, ∃ j : I, mon j = m := by
    intro m hm
    have hdeg : (m.sum fun _ e => e) ≤ d := (MvPolynomial.le_totalDegree hm).trans hd
    have hsum_eq : (m.sum fun _ e => e) = m 0 + m 1 := by
      change (∑ r ∈ m.support, m r) = m 0 + m 1
      rw [Finset.sum_subset (Finset.subset_univ _) (fun r _ hr => by
        by_contra hne
        exact hr (Finsupp.mem_support_iff.mpr hne))]
      exact Fin.sum_univ_two m
    have hm0 : m 0 < k := by dsimp [k]; omega
    have hm1 : m 1 < k := by dsimp [k]; omega
    refine ⟨(⟨m 0, hm0⟩, ⟨m 1, hm1⟩), ?_⟩
    apply Finsupp.ext
    intro r
    fin_cases r <;> rfl
  let w : I → ℝ := fun j => F.coeff (mon j)
  have hw_ne : w ≠ 0 := by
    obtain ⟨m, hm_ne⟩ := MvPolynomial.ne_zero_iff.mp hF
    obtain ⟨j, hj⟩ := hm_mem m (MvPolynomial.mem_support_iff.mpr hm_ne)
    intro hw0
    have h0 : w j = 0 := congrFun hw0 j
    dsimp [w] at h0
    rw [hj] at h0
    exact hm_ne h0
  have heval_sum : ∀ q : ℝ²,
      (∑ j : I, w j * ((q 0) ^ j.1.val * (q 1) ^ j.2.val)) = eval (fun r => q r) F := by
    intro q
    let g : (Fin 2 →₀ ℕ) → ℝ := fun m => F.coeff m * ((q 0) ^ (m 0) * (q 1) ^ (m 1))
    have h1 : (∑ j : I, w j * ((q 0) ^ j.1.val * (q 1) ^ j.2.val)) =
        ∑ j ∈ (Finset.univ : Finset I), g (mon j) := rfl
    have himg : (∑ m ∈ (Finset.univ : Finset I).image mon, g m) =
        ∑ j ∈ (Finset.univ : Finset I), g (mon j) :=
      Finset.sum_image (fun j₁ _ j₂ _ h => hmon_inj h)
    rw [h1, ← himg]
    have hsub : F.support ⊆ (Finset.univ : Finset I).image mon := by
      intro m hm
      obtain ⟨j, hj⟩ := hm_mem m hm
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
    rw [← Finset.sum_subset hsub (fun m _ hm_not => by
      have hc0 : F.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm_not
      simp [g, hc0])]
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Fin.prod_univ_two]
  let A₀ : Finset α := A.filter (fun a => ∀ p ∈ S a, eval (fun j => p j) F = 0)
  let emb : (I → ↥A₀) ↪ (I → ↥A) :=
    ⟨fun t i => ⟨(t i).val, Finset.filter_subset _ A (t i).property⟩, by
      intro t₁ t₂ h
      funext i
      have hi : (t₁ i).val = (t₂ i).val := congrArg (fun x : ↥A => x.val) (congrFun h i)
      exact Subtype.ext hi⟩
  let Good : Finset (I → ↥A) := Finset.univ.filter (fun t : I → ↥A =>
    ∀ p : I → ℝ², (∀ i, p i ∈ S (t i).val) →
      ¬ LinearIndependent ℝ (fun i (j : I) => (p i 0) ^ j.1.val * (p i 1) ^ j.2.val))
  have hsub_good : (Finset.univ : Finset (I → ↥A₀)).map emb ⊆ Good := by
    intro t ht_map
    obtain ⟨t₀, _, rfl⟩ := Finset.mem_map.mp ht_map
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro p hp hli
    let M : Matrix I I ℝ := fun i j => (p i 0) ^ j.1.val * (p i 1) ^ j.2.val
    have hMw : M *ᵥ w = 0 := by
      funext i
      change (∑ j : I, M i j * w j) = 0
      have hcomm : (∑ j : I, M i j * w j) =
          ∑ j : I, w j * ((p i 0) ^ j.1.val * (p i 1) ^ j.2.val) :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      rw [hcomm, heval_sum (p i)]
      exact (Finset.mem_filter.mp (t₀ i).property).2 (p i) (hp i)
    have hdet : M.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hMw⟩
    obtain ⟨u, hu_ne, huM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have hsum0 : (∑ i : I, u i • (fun j : I => M i j)) = 0 := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact congrFun huM j
    have hu0 : u = 0 := funext (Fintype.linearIndependent_iff.mp hli u hsum0)
    exact hu_ne hu0
  have hcard_map : ((Finset.univ : Finset (I → ↥A₀)).map emb).card = A₀.card ^ (k * k) := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_fin]
  have hnat_le : A₀.card ^ (k * k) ≤ Good.card := by
    rw [← hcard_map]
    exact Finset.card_le_card hsub_good
  change c ^ (k * k) * (A.card : ℝ) ^ (k * k) ≤ (Good.card : ℝ)
  calc c ^ (k * k) * (A.card : ℝ) ^ (k * k)
      = (c * (A.card : ℝ)) ^ (k * k) := (mul_pow c (A.card : ℝ) (k * k)).symm
    _ ≤ (A₀.card : ℝ) ^ (k * k) :=
        pow_le_pow_left₀ (mul_nonneg hc.le (Nat.cast_nonneg _)) hmass (k * k)
    _ = ((A₀.card ^ (k * k) : ℕ) : ℝ) := (Nat.cast_pow A₀.card (k * k)).symm
    _ ≤ (Good.card : ℝ) := Nat.cast_le.mpr hnat_le
