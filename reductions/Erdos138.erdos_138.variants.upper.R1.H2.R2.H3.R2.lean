import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2
import Mathlib

/-!
# Local polynomial correlation and phase freezing for Erdős 138 (0-indexed cells)

Target: hypothesis H3 of reduction `Erdos138.erdos_138.variants.upper.R1.H2.R2` (PR 35860).
Many Fourier-biased order-(k-3) derivatives of the balanced function
`f = 1_A - δ 1_[1,N]` must give a partition of `[1, N]` into progressions with
total absolute discrepancy `4ηN` and at most `ηN / (N^η + 1)` cells.

This is a corrected version of the reduction `...R2.H3.R1`. There the progressions were
indexed from `1` with a natural-number offset, so the cell containing the point `1` was forced
to be an initial interval `{1, …, M}`, and the phase-freezing hypothesis is false (the phase
`e(x/2)` alternates between `-1` and `1` on consecutive integers). Here every progression is
`{b + j r : j < M}`, indexed from `0` exactly as in the target, so cells may start anywhere.

* The deep core is a quantitative local Gowers inverse theorem for this specific `f`:
  `[1, N]` is partitioned into progressions of length at least `N^η₁`, carrying polynomial
  phases of degree `k - 2` in the index, whose correlations with `f` total at least `8ηN`
  (Gowers, GAFA 11 (2001), §18). The function is kept specific on purpose: it vanishes
  outside `[1, N]` and has mean zero there.
* The classical part is phase freezing by Weyl and Dirichlet: a real polynomial phase of degree
  `d` on `{0, …, L-1}` is within `ε` of a constant on the cells of a partition into progressions
  of length at least `L^(2^-(2^(d+4)))`.

The glue refines every correlating cell by the freezing partition of its index range with
tolerance `η`, re-indexes the refined cells by `Fin`, bounds the correlation of each refined
cell by its discrepancy plus `η` times its length, and counts cells using their length.
-/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2

/- ### Partition sums -/

private lemma sum_eq_sum_partition {α : Type*} [AddCommMonoid α]
    {m : ℕ} (U : Finset ℕ) (a d L : Fin m → ℕ)
    (hmem : ∀ t : Fin m, ∀ i ∈ range (L t), a t + i * d t ∈ U)
    (hpart : ∀ x ∈ U,
      ∃! p : Σ t : Fin m, range (L t), a p.1 + p.2.1 * d p.1 = x)
    (g : ℕ → α) :
    ∑ x ∈ U, g x = ∑ t : Fin m, ∑ i ∈ range (L t), g (a t + i * d t) := by
  have h1 : ∑ t : Fin m, ∑ i ∈ range (L t), g (a t + i * d t) =
      ∑ p : Σ t : Fin m, range (L t), g (a p.1 + p.2.1 * d p.1) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (Finset.sum_attach (range (L t)) (fun i => g (a t + i * d t))).symm
  rw [h1]
  symm
  refine Finset.sum_bij (fun (p : Σ t : Fin m, range (L t)) _ => a p.1 + p.2.1 * d p.1)
    ?_ ?_ ?_ ?_
  · intro p _
    exact hmem p.1 p.2.1 p.2.2
  · intro p₁ _ p₂ _ hEq
    have hx : a p₁.1 + p₁.2.1 * d p₁.1 ∈ U := hmem p₁.1 p₁.2.1 p₁.2.2
    obtain ⟨q, _, huniq⟩ := hpart (a p₁.1 + p₁.2.1 * d p₁.1) hx
    exact (huniq p₁ rfl).trans (huniq p₂ hEq.symm).symm
  · intro x hx
    obtain ⟨p, hp, _⟩ := hpart x hx
    exact ⟨p, Finset.mem_univ p, hp⟩
  · intro _ _; rfl

/- ### Phase freezing on one progression -/

private lemma norm_sum_mul_phase_le {M : ℕ} (v : ℕ → ℝ) (hv : ∀ j ∈ range M, |v j| ≤ 1)
    (ψ : ℕ → ℂ) (θ : ℂ) (hθ : ‖θ‖ = 1) {ε : ℝ}
    (hclose : ∀ j ∈ range M, ‖ψ j - θ‖ ≤ ε) :
    ‖∑ j ∈ range M, (v j : ℂ) * ψ j‖ ≤ |∑ j ∈ range M, v j| + ε * (M : ℝ) := by
  have hsplit : ∑ j ∈ range M, (v j : ℂ) * ψ j =
      ((∑ j ∈ range M, v j : ℝ) : ℂ) * θ + ∑ j ∈ range M, (v j : ℂ) * (ψ j - θ) := by
    rw [Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have h1 : ‖((∑ j ∈ range M, v j : ℝ) : ℂ) * θ‖ = |∑ j ∈ range M, v j| := by
    rw [norm_mul, hθ, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖∑ j ∈ range M, (v j : ℂ) * (ψ j - θ)‖ ≤ ε * (M : ℝ) := by
    calc ‖∑ j ∈ range M, (v j : ℂ) * (ψ j - θ)‖
        ≤ ∑ j ∈ range M, ‖(v j : ℂ) * (ψ j - θ)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range M, ε := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |v j| * ‖ψ j - θ‖ ≤ 1 * ‖ψ j - θ‖ :=
                mul_le_mul_of_nonneg_right (hv j hj) (norm_nonneg _)
            _ = ‖ψ j - θ‖ := one_mul _
            _ ≤ ε := hclose j hj
      _ = ε * (M : ℝ) := by simp [mul_comm]
  calc ‖((∑ j ∈ range M, v j : ℝ) : ℂ) * θ + ∑ j ∈ range M, (v j : ℂ) * (ψ j - θ)‖
      ≤ ‖((∑ j ∈ range M, v j : ℝ) : ℂ) * θ‖ + ‖∑ j ∈ range M, (v j : ℂ) * (ψ j - θ)‖ :=
        norm_add_le _ _
    _ ≤ |∑ j ∈ range M, v j| + ε * (M : ℝ) := by linarith

/- ### Tower arithmetic -/

private lemma tower_bounds {k N : ℕ} (hk : 4 ≤ k)
    (hN : 2 ^ (2 ^ (2 ^ (2 ^ (k + 8)))) ≤ N) :
    ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k + 7))))⁻¹ ≤
        ((2 : ℝ) ^ (2 ^ (2 ^ (k + 7))))⁻¹ * ((2 : ℝ) ^ (2 ^ (k + 2) + 1))⁻¹ ∧
      (2 / ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k + 7))))⁻¹) ^ (2 ^ (2 ^ (k + 2) + 1)) ≤
        (N : ℝ) ^ ((2 : ℝ) ^ (2 ^ (2 ^ (k + 7))))⁻¹ := by
  refine ⟨?_, ?_⟩
  · have hle : 2 ^ (2 ^ (k + 7)) + (2 ^ (k + 2) + 1) ≤ 2 ^ (3 * 2 ^ (k + 7)) := by
      have h0 : k + 3 ≤ 2 ^ (k + 7) := by
        have : k + 7 < 2 ^ (k + 7) := Nat.lt_two_pow_self
        omega
      have h1 : 2 ^ (k + 2) + 1 ≤ 2 ^ (2 ^ (k + 7)) := by
        have hlt : 2 ^ (k + 2) < 2 ^ (k + 3) := Nat.pow_lt_pow_right (by omega) (by omega)
        have := Nat.pow_le_pow_right (show 0 < 2 by omega) h0
        omega
      have h2 : 2 ^ (2 ^ (k + 7)) + 2 ^ (2 ^ (k + 7)) = 2 ^ (2 ^ (k + 7) + 1) := by
        rw [pow_succ 2 (2 ^ (k + 7))]; ring
      have h3 : 2 ^ (k + 7) + 1 ≤ 3 * 2 ^ (k + 7) := by
        have : 1 ≤ 2 ^ (k + 7) := Nat.one_le_pow _ 2 (by omega)
        omega
      calc 2 ^ (2 ^ (k + 7)) + (2 ^ (k + 2) + 1)
          ≤ 2 ^ (2 ^ (k + 7)) + 2 ^ (2 ^ (k + 7)) := Nat.add_le_add_left h1 _
        _ = 2 ^ (2 ^ (k + 7) + 1) := h2
        _ ≤ 2 ^ (3 * 2 ^ (k + 7)) := Nat.pow_le_pow_right (by omega) h3
    rw [← mul_inv, ← pow_add]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle)
  · set η : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k + 7))))⁻¹ with hηdef
    set η₁ : ℝ := ((2 : ℝ) ^ (2 ^ (2 ^ (k + 7))))⁻¹ with hη₁def
    have hA : 2 / η = (2 : ℝ) ^ (2 ^ (3 * 2 ^ (k + 7)) + 1) := by
      rw [hηdef, div_inv_eq_mul, mul_comm]
      exact (pow_succ (2 : ℝ) _).symm
    have hLHS : (2 / η) ^ (2 ^ (2 ^ (k + 2) + 1)) =
        (2 : ℝ) ^ ((2 ^ (3 * 2 ^ (k + 7)) + 1) * 2 ^ (2 ^ (k + 2) + 1)) := by
      rw [hA, ← pow_mul]
    have hLHS_exp : (2 ^ (3 * 2 ^ (k + 7)) + 1) * 2 ^ (2 ^ (k + 2) + 1) ≤ 2 ^ (2 ^ (k + 9)) := by
      have h1 : 2 ^ (3 * 2 ^ (k + 7)) + 1 ≤ 2 ^ (3 * 2 ^ (k + 7) + 1) := by
        have : 1 ≤ 2 ^ (3 * 2 ^ (k + 7)) := Nat.one_le_pow _ 2 (by omega)
        rw [pow_succ 2 (3 * 2 ^ (k + 7))]; omega
      have h2 : 3 * 2 ^ (k + 7) + 1 + (2 ^ (k + 2) + 1) ≤ 2 ^ (k + 9) := by
        have h9 : 2 ^ (k + 9) = 4 * 2 ^ (k + 7) := by
          rw [show k + 9 = (k + 7) + 2 by omega, pow_add]; ring
        have h7 : 2 ^ (k + 7) = 32 * 2 ^ (k + 2) := by
          rw [show k + 7 = (k + 2) + 5 by omega, pow_add]; ring
        have hpos : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ 2 (by omega)
        omega
      calc (2 ^ (3 * 2 ^ (k + 7)) + 1) * 2 ^ (2 ^ (k + 2) + 1)
          ≤ 2 ^ (3 * 2 ^ (k + 7) + 1) * 2 ^ (2 ^ (k + 2) + 1) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (3 * 2 ^ (k + 7) + 1 + (2 ^ (k + 2) + 1)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (2 ^ (k + 9)) := Nat.pow_le_pow_right (by omega) h2
    let B : ℕ := 2 ^ (2 ^ (2 ^ (k + 7)))
    have htop_ge : 2 ^ (k + 9) + 2 ^ (2 ^ (k + 7)) ≤ 2 ^ (2 ^ (k + 8)) := by
      have h9_le : k + 9 ≤ 2 ^ (k + 7) := by
        have h1 : k + 6 < 2 ^ (k + 6) := Nat.lt_two_pow_self
        have h2 : 2 ^ (k + 7) = 2 * 2 ^ (k + 6) := by
          rw [show k + 7 = (k + 6) + 1 by omega, pow_succ]; ring
        omega
      have hpow9 : 2 ^ (k + 9) ≤ 2 ^ (2 ^ (k + 7)) := Nat.pow_le_pow_right (by omega) h9_le
      have hsum : 2 ^ (2 ^ (k + 7)) + 2 ^ (2 ^ (k + 7)) = 2 ^ (2 ^ (k + 7) + 1) := by
        rw [pow_succ 2 (2 ^ (k + 7))]; ring
      have hexp : 2 ^ (k + 7) + 1 ≤ 2 ^ (k + 8) := by
        have h8 : 2 ^ (k + 8) = 2 * 2 ^ (k + 7) := by
          rw [show k + 8 = (k + 7) + 1 by omega, pow_succ]; ring
        have hpos : 1 ≤ 2 ^ (k + 7) := Nat.one_le_pow _ 2 (by omega)
        omega
      calc 2 ^ (k + 9) + 2 ^ (2 ^ (k + 7))
          ≤ 2 ^ (2 ^ (k + 7)) + 2 ^ (2 ^ (k + 7)) := Nat.add_le_add_right hpow9 _
        _ = 2 ^ (2 ^ (k + 7) + 1) := hsum
        _ ≤ 2 ^ (2 ^ (k + 8)) := Nat.pow_le_pow_right (by omega) hexp
    have hdiv_ge : (2 : ℝ) ^ (2 ^ (k + 9)) ≤ ((2 ^ (2 ^ (2 ^ (k + 8))) : ℕ) : ℝ) * η₁ := by
      have h1 : 2 ^ (2 ^ (k + 9)) * B ≤ 2 ^ (2 ^ (2 ^ (k + 8))) := by
        dsimp [B]
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) htop_ge
      have h1R : (2 : ℝ) ^ (2 ^ (k + 9)) * (B : ℝ) ≤ ((2 ^ (2 ^ (2 ^ (k + 8))) : ℕ) : ℝ) := by
        have hcast : ((2 ^ (2 ^ (k + 9)) * B : ℕ) : ℝ) ≤ ((2 ^ (2 ^ (2 ^ (k + 8))) : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
        exact hcast
      have hB_cast : (B : ℝ) = (2 : ℝ) ^ (2 ^ (2 ^ (k + 7))) := by
        dsimp [B]
        rw [Nat.cast_pow, Nat.cast_ofNat]
      have hBpos : (0 : ℝ) < (B : ℝ) := by rw [hB_cast]; positivity
      have hη₁_eq : η₁ = (B : ℝ)⁻¹ := by rw [hη₁def, hB_cast]
      rw [hη₁_eq]
      exact (le_mul_inv_iff₀ hBpos).mpr h1R
    have hN_cast : (2 : ℝ) ^ (((2 ^ (2 ^ (2 ^ (k + 8))) : ℕ) : ℝ)) ≤ (N : ℝ) := by
      rw [Real.rpow_natCast]
      have h1 : ((2 ^ (2 ^ (2 ^ (2 ^ (k + 8)))) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h1
    have hη₁_nn : 0 ≤ η₁ := by rw [hη₁def]; positivity
    calc (2 / η) ^ (2 ^ (2 ^ (k + 2) + 1))
        = (2 : ℝ) ^ ((2 ^ (3 * 2 ^ (k + 7)) + 1) * 2 ^ (2 ^ (k + 2) + 1)) := hLHS
      _ ≤ (2 : ℝ) ^ (2 ^ (2 ^ (k + 9))) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hLHS_exp
      _ = (2 : ℝ) ^ ((2 : ℝ) ^ (2 ^ (k + 9))) := by
          rw [← Real.rpow_natCast]
          congr 1
          rw [Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ (((2 ^ (2 ^ (2 ^ (k + 8))) : ℕ) : ℝ) * η₁) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv_ge
      _ = ((2 : ℝ) ^ (((2 ^ (2 ^ (2 ^ (k + 8))) : ℕ) : ℝ))) ^ η₁ := by
          rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (N : ℝ) ^ η₁ := Real.rpow_le_rpow (by positivity) hN_cast hη₁_nn

/- ### Refined cells -/

private lemma mem_refined_iff {A0 B R D M x : ℕ} :
    x ∈ (range M).image (fun j => A0 + B * D + j * (R * D)) ↔
      ∃ j ∈ range M, A0 + (B + j * R) * D = x := by
  simp only [mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by ring⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by ring⟩

private lemma card_inter_refined (A : Finset ℕ) {A0 B R D M : ℕ} (hR : 1 ≤ R) (hD : 1 ≤ D) :
    (A ∩ (range M).image (fun j => A0 + B * D + j * (R * D))).card =
      ((range M).filter fun j => A0 + (B + j * R) * D ∈ A).card := by
  symm
  refine Finset.card_bij (fun j _ => A0 + (B + j * R) * D) ?_ ?_ ?_
  · intro j hj
    obtain ⟨hjI, hjA⟩ := mem_filter.1 hj
    exact mem_inter.2 ⟨hjA, mem_refined_iff.2 ⟨j, hjI, rfl⟩⟩
  · intro j₁ _ j₂ _ h
    have h1 : (B + j₁ * R) * D = (B + j₂ * R) * D := Nat.add_left_cancel h
    have h2 : B + j₁ * R = B + j₂ * R := Nat.eq_of_mul_eq_mul_right (by omega) h1
    have h3 : j₁ * R = j₂ * R := Nat.add_left_cancel h2
    exact Nat.eq_of_mul_eq_mul_right (by omega) h3
  · intro y hy
    obtain ⟨hyA, hyI⟩ := mem_inter.1 hy
    obtain ⟨j, hj, rfl⟩ := mem_refined_iff.1 hyI
    exact ⟨j, mem_filter.2 ⟨hj, hyA⟩, rfl⟩

private lemma decode_refined {N m : ℕ} {m' : Fin m → ℕ} (a d L : Fin m → ℕ)
    (b r M : ∀ t : Fin m, Fin (m' t) → ℕ)
    (hQ_mem : ∀ t : Fin m, ∀ i ∈ range (L t), a t + i * d t ∈ Icc 1 N)
    (hQ_part : ∀ x ∈ Icc 1 N,
      ∃! p : Σ t : Fin m, range (L t), a p.1 + p.2.1 * d p.1 = x)
    (hR_mem : ∀ t s, ∀ j ∈ range (M t s), b t s + j * r t s ∈ range (L t))
    (hR_part : ∀ t, ∀ i ∈ range (L t),
      ∃! p : Σ s : Fin (m' t), range (M t s), b t p.1 + p.2.1 * r t p.1 = i)
    {t t' : Fin m} {s : Fin (m' t)} {s' : Fin (m' t')} {j j' : ℕ}
    (hj : j ∈ range (M t s)) (hj' : j' ∈ range (M t' s'))
    (heq : a t + (b t s + j * r t s) * d t = a t' + (b t' s' + j' * r t' s') * d t') :
    (⟨t, s⟩ : Σ t : Fin m, Fin (m' t)) = ⟨t', s'⟩ := by
  have hi := hR_mem t s j hj
  have hi' := hR_mem t' s' j' hj'
  obtain ⟨q, -, hu⟩ := hQ_part _ (hQ_mem t _ hi)
  have e1 := hu ⟨t, ⟨_, hi⟩⟩ rfl
  have e2 := hu ⟨t', ⟨_, hi'⟩⟩ heq.symm
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (e1.trans e2.symm)
  have hii : b t s + j * r t s = b t s' + j' * r t s' := congrArg Subtype.val (eq_of_heq h2)
  obtain ⟨q2, -, hu2⟩ := hR_part t _ hi
  have f1 := hu2 ⟨s, ⟨j, hj⟩⟩ rfl
  have f2 := hu2 ⟨s', ⟨j', hj'⟩⟩ hii.symm
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (f1.trans f2.symm)
  rfl

/- ### Hypotheses -/

/-- Local Gowers inverse theorem for the balanced indicator: a positive proportion of
Fourier-biased derivatives give a partition of the interval into long progressions carrying
polynomial phases of degree `k - 2` with total correlation `8ηN`. -/
def H1 : Prop :=
  ∀ (k N P : ℕ) [NeZero P], 4 ≤ k → 2 ^ (2 ^ (2 ^ (2 ^ (k+8)))) ≤ N →
    P.Prime → 2*N < P → P ≤ 4*N → ∀ A : Finset ℕ, A ⊆ Icc 1 N → N ≤ 2*A.card →
    let δ : ℝ := (A.card : ℝ) / N
    let f (x : ZMod P) : ℝ := (if x.val ∈ A then 1 else 0) - δ * (if x.val ∈ Icc 1 N then 1 else 0)
    let D (t : Fin (k-3) → ZMod P) (x : ZMod P) :=
      ∏ w : Fin (k-3) → Bool, f (x + ∑ j, if w j then t j else 0)
    let τ : ℝ := (1 / (256 * (k : ℝ)^2 * (2 : ℝ)^k)) ^ (2 ^ (k-1))
    let η : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7))))⁻¹
    let η₁ : ℝ := ((2 : ℝ) ^ (2 ^ (2 ^ (k+7))))⁻¹
    τ/2 * (Fintype.card (Fin (k-3) → ZMod P) : ℝ) ≤
      ((univ.filter (fun t : Fin (k-3) → ZMod P => ∃ ξ : ZMod P,
          τ/2 ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) ξ / (P : ℂ)‖^2)).card : ℝ) →
    ∃ (m : ℕ) (a d L : Fin m → ℕ) (φ : Fin m → Fin (k-1) → ℝ),
      (∀ t, 1 ≤ d t ∧ 1 ≤ L t ∧ (N : ℝ)^η₁ ≤ (L t : ℝ)) ∧
      (∀ t, ∀ i ∈ range (L t), a t + i * d t ∈ Icc 1 N) ∧
      (∀ x ∈ Icc 1 N, ∃! p : Σ t : Fin m, range (L t), a p.1 + p.2.1 * d p.1 = x) ∧
      8 * η * N ≤ ∑ t : Fin m, ‖∑ i ∈ range (L t), (f ((a t + i * d t : ℕ) : ZMod P) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ u : Fin (k-1), φ t u * (i : ℝ) ^ u.1 : ℝ) : ℂ))‖

/-- Phase freezing by Weyl and Dirichlet: a real polynomial phase of degree `d` is within
`ε` of a unimodular constant on the cells of a partition of `{0, …, L-1}` into long
progressions `{b + j r : j < M}` (indexed from `0`, so cells may start anywhere). -/
def H2 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
    ∀ (L : ℕ), (2 / ε) ^ (2 ^ (2 ^ (d + 4))) ≤ (L : ℝ) →
      ∀ (φ : Fin (d + 1) → ℝ),
        ∃ (m : ℕ) (b r M : Fin m → ℕ),
          (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ (L : ℝ) ^ (((2 : ℝ) ^ (2 ^ (d + 4)))⁻¹) ≤ (M s : ℝ)) ∧
          (∀ s, ∀ j ∈ range (M s), b s + j * r s ∈ range L) ∧
          (∀ i ∈ range L, ∃! p : Σ s : Fin m, range (M s), b p.1 + p.2.1 * r p.1 = i) ∧
          (∀ s, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ j ∈ range (M s),
            ‖Complex.exp (2 * Real.pi * Complex.I *
              ((∑ u : Fin (d + 1), φ u * ((b s + j * r s : ℕ) : ℝ) ^ u.1 : ℝ) : ℂ)) - θ‖ ≤ ε)

/- ### Glue -/

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2.H3 := by
  intro hInv hWeyl k N P _ hk hN hP_prime hP_lo hP_hi A hA_sub hA_half δ f D τ η hηN hbias
  let η₁ : ℝ := ((2 : ℝ) ^ (2 ^ (2 ^ (k + 7))))⁻¹
  have hN_pos : 0 < N := by
    have : 1 ≤ 2 ^ (2 ^ (2 ^ (2 ^ (k + 8)))) := Nat.one_le_pow _ 2 (by omega)
    omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hη_def : η = ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k + 7))))⁻¹ := rfl
  have hη_pos : 0 < η := by rw [hη_def]; positivity
  have hη_le1 : η ≤ 1 := by
    rw [hη_def]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hA_le_N : A.card ≤ N :=
    (Finset.card_le_card hA_sub).trans (by rw [Nat.card_Icc]; omega)
  have hδ_def : δ = (A.card : ℝ) / N := rfl
  have hδ_nn : 0 ≤ δ := by rw [hδ_def]; positivity
  have hδ_le1 : δ ≤ 1 := by
    rw [hδ_def, div_le_one hN_real_pos]; exact_mod_cast hA_le_N
  have hf_def : ∀ x, f x = (if x.val ∈ A then (1 : ℝ) else 0) -
      δ * (if x.val ∈ Icc 1 N then (1 : ℝ) else 0) := fun _ => rfl
  have hf_bd : ∀ x : ZMod P, |f x| ≤ 1 := by
    intro x
    rw [hf_def]
    by_cases hxA : x.val ∈ A
    · have hxI : x.val ∈ Icc 1 N := hA_sub hxA
      simp only [hxA, hxI, ↓reduceIte, mul_one]
      rw [abs_le]; constructor <;> linarith
    · split_ifs
      · rw [zero_sub, mul_one, abs_neg, abs_of_nonneg hδ_nn]; exact hδ_le1
      · simp
  have hf_Icc : ∀ x ∈ Icc 1 N, f ((x : ℕ) : ZMod P) = (if x ∈ A then (1 : ℝ) else 0) - δ := by
    intro x hx
    have hx_lt : x < P := by have := (mem_Icc.mp hx).2; omega
    rw [hf_def, ZMod.val_natCast_of_lt hx_lt, if_pos hx, mul_one]
  -- the deep core
  obtain ⟨m, a, d, L, φ, hL_props, hQ_mem, hQ_part, hcorr⟩ :
      ∃ (m : ℕ) (a d L : Fin m → ℕ) (φ : Fin m → Fin (k-1) → ℝ),
        (∀ t, 1 ≤ d t ∧ 1 ≤ L t ∧ (N : ℝ)^η₁ ≤ (L t : ℝ)) ∧
        (∀ t, ∀ i ∈ range (L t), a t + i * d t ∈ Icc 1 N) ∧
        (∀ x ∈ Icc 1 N, ∃! p : Σ t : Fin m, range (L t), a p.1 + p.2.1 * d p.1 = x) ∧
        8 * η * N ≤ ∑ t : Fin m, ‖∑ i ∈ range (L t), (f ((a t + i * d t : ℕ) : ZMod P) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((∑ u : Fin (k-1), φ t u * (i : ℝ) ^ u.1 : ℝ) : ℂ))‖ :=
    hInv k N P hk hN hP_prime hP_lo hP_hi A hA_sub hA_half hbias
  -- tower arithmetic
  obtain ⟨hη_half, hpow⟩ := tower_bounds hk hN
  have hη₁_def : η₁ = ((2 : ℝ) ^ (2 ^ (2 ^ (k + 7))))⁻¹ := rfl
  rw [← hη_def, ← hη₁_def] at hη_half hpow
  have h2η : (1 : ℝ) ≤ 2 / η := by
    rw [le_div_iff₀ hη_pos]; linarith
  have hL_thresh : (2 / η) ^ (2 ^ (2 ^ (k + 2))) ≤ (N : ℝ) ^ η₁ :=
    (pow_le_pow_right₀ h2η (Nat.pow_le_pow_right (by omega) (by omega))).trans hpow
  set n₀ : ℕ := 2 ^ (2 ^ (k + 2) + 1) with hn₀
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by positivity
  have hn₀_cast : ((n₀ : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ (k + 2) + 1) := by
    rw [hn₀, Nat.cast_pow, Nat.cast_ofNat]
  let ηh : ℝ := η₁ * ((2 : ℝ) ^ (2 ^ (k + 2) + 1))⁻¹
  have hη₁_nn : 0 ≤ η₁ := by rw [hη₁_def]; positivity
  have hηh_nn : 0 ≤ ηh := by positivity
  have hB_half : 2 / η ≤ (N : ℝ) ^ ηh := by
    have h1 : ((2 / η) ^ n₀) ^ ((n₀ : ℝ)⁻¹) = 2 / η :=
      Real.pow_rpow_inv_natCast (by linarith) (by positivity)
    have h2 : ((N : ℝ) ^ η₁) ^ ((n₀ : ℝ)⁻¹) = (N : ℝ) ^ ηh := by
      rw [← Real.rpow_mul hN_real_pos.le, hn₀_cast]
    rw [← h1, ← h2]
    exact Real.rpow_le_rpow (by positivity) hpow (by positivity)
  have hNη_le : (N : ℝ) ^ η ≤ (N : ℝ) ^ ηh := Real.rpow_le_rpow_of_exponent_le hN1 hη_half
  have hNη_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow hN1 hη_pos.le
  -- the cell length exponent after freezing
  have hηh2 : η₁ * ((2 : ℝ) ^ (2 ^ (k + 2)))⁻¹ = ηh + ηh := by
    simp only [ηh, pow_succ]
    field_simp
    ring
  have hcount_key : (N : ℝ) ^ η + 1 ≤ η * (N : ℝ) ^ (η₁ * ((2 : ℝ) ^ (2 ^ (k + 2)))⁻¹) := by
    rw [hηh2, Real.rpow_add hN_real_pos]
    have h1 : 2 * (N : ℝ) ^ η ≤ η * ((N : ℝ) ^ ηh * (N : ℝ) ^ ηh) := by
      have h3 : 2 ≤ η * (N : ℝ) ^ ηh := by
        have := mul_le_mul_of_nonneg_left hB_half hη_pos.le
        rwa [mul_div_cancel₀ _ hη_pos.ne'] at this
      have h4 : 0 ≤ (N : ℝ) ^ η := by positivity
      calc 2 * (N : ℝ) ^ η ≤ (η * (N : ℝ) ^ ηh) * (N : ℝ) ^ η :=
            mul_le_mul_of_nonneg_right h3 h4
        _ ≤ (η * (N : ℝ) ^ ηh) * (N : ℝ) ^ ηh :=
            mul_le_mul_of_nonneg_left hNη_le (by positivity)
        _ = η * ((N : ℝ) ^ ηh * (N : ℝ) ^ ηh) := by ring
    linarith
  -- freezing inside every cell
  have hd_deg : 1 ≤ k - 2 := by omega
  have hd_succ : k - 2 + 1 = k - 1 := by omega
  have hd_add4 : k - 2 + 4 = k + 2 := by omega
  have hsub_ex : ∀ t : Fin m,
      ∃ (m' : ℕ) (b r M : Fin m' → ℕ),
        (∀ s, 1 ≤ r s ∧ 1 ≤ M s ∧ (L t : ℝ) ^ (((2 : ℝ) ^ (2 ^ (k + 2)))⁻¹) ≤ (M s : ℝ)) ∧
        (∀ s, ∀ j ∈ range (M s), b s + j * r s ∈ range (L t)) ∧
        (∀ i ∈ range (L t), ∃! p : Σ s : Fin m', range (M s), b p.1 + p.2.1 * r p.1 = i) ∧
        (∀ s, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ∀ j ∈ range (M s),
          ‖Complex.exp (2 * Real.pi * Complex.I *
            ((∑ u : Fin (k - 1), φ t u * ((b s + j * r s : ℕ) : ℝ) ^ u.1 : ℝ) : ℂ)) - θ‖ ≤ η) := by
    intro t
    have hLt_ge : (2 / η) ^ (2 ^ (2 ^ (k - 2 + 4))) ≤ (L t : ℝ) := by
      rw [hd_add4]; exact hL_thresh.trans (hL_props t).2.2
    let φ' : Fin (k - 2 + 1) → ℝ := fun u => φ t (u.cast hd_succ)
    obtain ⟨m', b, r, M, hM_props, hR_mem, hR_part, hθ⟩ :=
      hWeyl (k - 2) hd_deg η hη_pos hη_le1 (L t) hLt_ge φ'
    refine ⟨m', b, r, M, fun s => ?_, hR_mem, hR_part, fun s => ?_⟩
    · rw [← hd_add4]; exact hM_props s
    · obtain ⟨θ, hθ_norm, hθ_bd⟩ := hθ s
      refine ⟨θ, hθ_norm, fun j hj => ?_⟩
      have hsum_eq : ∑ u : Fin (k - 2 + 1), φ' u * ((b s + j * r s : ℕ) : ℝ) ^ u.1 =
          ∑ u : Fin (k - 1), φ t u * ((b s + j * r s : ℕ) : ℝ) ^ u.1 := by
        refine Finset.sum_equiv (finCongr hd_succ) (fun _ => by simp) fun u _ => ?_
        simp [φ', finCongr]
      simpa only [hsum_eq] using hθ_bd j hj
  choose m' b r M hM_props hR_mem hR_part hθ using hsub_ex
  -- the discrepancy of each refined cell
  let S : ∀ t : Fin m, Fin (m' t) → ℝ := fun t s =>
    ∑ j ∈ range (M t s), f ((a t + (b t s + j * r t s) * d t : ℕ) : ZMod P)
  have hcorr_sub : ∀ t : Fin m,
      ‖∑ i ∈ range (L t), (f ((a t + i * d t : ℕ) : ZMod P) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((∑ u : Fin (k - 1), φ t u * (i : ℝ) ^ u.1 : ℝ) : ℂ))‖ ≤
      ∑ s : Fin (m' t), (|S t s| + η * (M t s : ℝ)) := by
    intro t
    rw [sum_eq_sum_partition (range (L t)) (b t) (r t) (M t) (hR_mem t) (hR_part t)]
    calc ‖∑ s : Fin (m' t), ∑ j ∈ range (M t s),
            (f ((a t + (b t s + j * r t s) * d t : ℕ) : ZMod P) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((∑ u : Fin (k - 1), φ t u * ((b t s + j * r t s : ℕ) : ℝ) ^ u.1 : ℝ) : ℂ))‖
        ≤ ∑ s : Fin (m' t), ‖∑ j ∈ range (M t s),
            (f ((a t + (b t s + j * r t s) * d t : ℕ) : ZMod P) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((∑ u : Fin (k - 1), φ t u * ((b t s + j * r t s : ℕ) : ℝ) ^ u.1 : ℝ) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ s : Fin (m' t), (|S t s| + η * (M t s : ℝ)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          obtain ⟨θ, hθ_norm, hθ_bd⟩ := hθ t s
          exact norm_sum_mul_phase_le
            (fun j => f ((a t + (b t s + j * r t s) * d t : ℕ) : ZMod P))
            (fun j _ => hf_bd _)
            (fun j => Complex.exp (2 * Real.pi * Complex.I *
              ((∑ u : Fin (k - 1), φ t u * ((b t s + j * r t s : ℕ) : ℝ) ^ u.1 : ℝ) : ℂ)))
            θ hθ_norm hθ_bd
  have hsum_M : ∑ t : Fin m, ∑ s : Fin (m' t), (M t s : ℝ) = (N : ℝ) := by
    have hL_sum : ∀ t : Fin m, ∑ s : Fin (m' t), (M t s : ℝ) = (L t : ℝ) := fun t => by
      have := sum_eq_sum_partition (range (L t)) (b t) (r t) (M t) (hR_mem t) (hR_part t) (fun _ => (1 : ℝ))
      simpa using this.symm
    simp_rw [hL_sum]
    have := sum_eq_sum_partition (Icc 1 N) a d L hQ_mem hQ_part (fun _ => (1 : ℝ))
    simpa [Nat.card_Icc] using this.symm
  have hsum_abs : 4 * η * (N : ℝ) ≤ ∑ t : Fin m, ∑ s : Fin (m' t), |S t s| := by
    have h1 : 8 * η * (N : ℝ) ≤
        (∑ t : Fin m, ∑ s : Fin (m' t), |S t s|) + η * (N : ℝ) := by
      calc 8 * η * (N : ℝ)
          ≤ ∑ t : Fin m, ∑ s : Fin (m' t), (|S t s| + η * (M t s : ℝ)) :=
            hcorr.trans (Finset.sum_le_sum fun t _ => hcorr_sub t)
        _ = (∑ t : Fin m, ∑ s : Fin (m' t), |S t s|) +
            η * ∑ t : Fin m, ∑ s : Fin (m' t), (M t s : ℝ) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (∑ t : Fin m, ∑ s : Fin (m' t), |S t s|) + η * (N : ℝ) := by rw [hsum_M]
    have : 0 ≤ η * (N : ℝ) := by positivity
    linarith
  have hS_eq : ∀ t s, S t s =
      (((range (M t s)).filter fun j => a t + (b t s + j * r t s) * d t ∈ A).card : ℝ) -
        δ * (M t s : ℝ) := by
    intro t s
    have h1 : ∀ j ∈ range (M t s), f ((a t + (b t s + j * r t s) * d t : ℕ) : ZMod P) =
        (if a t + (b t s + j * r t s) * d t ∈ A then (1 : ℝ) else 0) - δ := fun j hj =>
      hf_Icc _ (hQ_mem t (b t s + j * r t s) (hR_mem t s j hj))
    simp only [S]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    ring
  -- enumerate the refined cells
  let ι := Σ t : Fin m, Fin (m' t)
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,
    fun p => a (e p).1 + b (e p).1 (e p).2 * d (e p).1,
    fun p => r (e p).1 (e p).2 * d (e p).1, fun p => M (e p).1 (e p).2, ?_⟩
  intro Q
  have hQ_def : ∀ p, Q p = (range (M (e p).1 (e p).2)).image (fun j =>
      a (e p).1 + b (e p).1 (e p).2 * d (e p).1 +
        j * (r (e p).1 (e p).2 * d (e p).1)) := fun _ => rfl
  have hmemQ : ∀ p x, x ∈ Q p ↔ ∃ j ∈ range (M (e p).1 (e p).2),
      a (e p).1 + (b (e p).1 (e p).2 + j * r (e p).1 (e p).2) * d (e p).1 = x := by
    intro p x
    rw [hQ_def]
    exact mem_refined_iff
  have hsum_e : ∀ g : ι → ℝ, ∑ p : Fin (Fintype.card ι), g (e p) =
      ∑ t : Fin m, ∑ s : Fin (m' t), g ⟨t, s⟩ := by
    intro g
    rw [Equiv.sum_comp e g, Fintype.sum_sigma]
  refine ⟨fun p => Nat.mul_pos (hM_props (e p).1 (e p).2).1 (hL_props (e p).1).1, ?_, ?_, ?_, ?_⟩
  · -- the refined cells are pairwise disjoint
    intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxp hxq
    obtain ⟨j, hj, hjx⟩ := (hmemQ p x).1 hxp
    obtain ⟨j', hj', hjx'⟩ := (hmemQ q x).1 hxq
    apply hpq
    apply e.injective
    have := decode_refined a d L b r M hQ_mem hQ_part hR_mem hR_part hj hj' (hjx.trans hjx'.symm)
    simpa using this
  · -- they cover the interval exactly
    ext x
    rw [mem_biUnion]
    constructor
    · rintro ⟨p, -, hx⟩
      obtain ⟨j, hj, rfl⟩ := (hmemQ p x).1 hx
      exact hQ_mem _ _ (hR_mem _ _ j hj)
    · intro hx
      obtain ⟨⟨t, ⟨i, hi⟩⟩, hxi, -⟩ := hQ_part x hx
      obtain ⟨⟨s, ⟨j, hj⟩⟩, hij, -⟩ := hR_part t i hi
      refine ⟨e.symm ⟨t, s⟩, mem_univ _, (hmemQ _ x).2 ?_⟩
      have hes : e (e.symm ⟨t, s⟩) = ⟨t, s⟩ := e.apply_symm_apply _
      rw [hes]
      refine ⟨j, hj, ?_⟩
      have hij' : b t s + j * r t s = i := hij
      rw [hij']
      exact hxi
  · -- few cells
    have hlen : ∀ t s, (N : ℝ) ^ (η₁ * ((2 : ℝ) ^ (2 ^ (k + 2)))⁻¹) ≤ (M t s : ℝ) := by
      intro t s
      calc (N : ℝ) ^ (η₁ * ((2 : ℝ) ^ (2 ^ (k + 2)))⁻¹)
          = ((N : ℝ) ^ η₁) ^ (((2 : ℝ) ^ (2 ^ (k + 2)))⁻¹) := Real.rpow_mul hN_real_pos.le _ _
        _ ≤ (L t : ℝ) ^ (((2 : ℝ) ^ (2 ^ (k + 2)))⁻¹) :=
            Real.rpow_le_rpow (by positivity) (hL_props t).2.2 (by positivity)
        _ ≤ (M t s : ℝ) := (hM_props t s).2.2
    set Bc : ℝ := (N : ℝ) ^ (η₁ * ((2 : ℝ) ^ (2 ^ (k + 2)))⁻¹) with hBc
    have hcard_le : (Fintype.card ι : ℝ) * Bc ≤ (N : ℝ) := by
      have h1 : ∑ _p : Fin (Fintype.card ι), Bc ≤
          ∑ p : Fin (Fintype.card ι), (M (e p).1 (e p).2 : ℝ) :=
        Finset.sum_le_sum fun p _ => hlen _ _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      rw [hsum_e (fun σ => (M σ.1 σ.2 : ℝ)), hsum_M] at h1
      exact h1
    have hc_nn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := by positivity
    calc (Fintype.card ι : ℝ) * ((N : ℝ) ^ η + 1)
        ≤ (Fintype.card ι : ℝ) * (η * Bc) := mul_le_mul_of_nonneg_left hcount_key hc_nn
      _ = η * ((Fintype.card ι : ℝ) * Bc) := by ring
      _ ≤ η * N := mul_le_mul_of_nonneg_left hcard_le hη_pos.le
  · -- large total discrepancy
    have hterm : ∀ p, |((A ∩ Q p).card : ℝ) - δ * ((M (e p).1 (e p).2 : ℕ) : ℝ)| =
        |S (e p).1 (e p).2| := by
      intro p
      rw [hS_eq, hQ_def, card_inter_refined A (hM_props (e p).1 (e p).2).1 (hL_props (e p).1).1]
    simp_rw [hterm]
    rw [hsum_e (fun σ => |S σ.1 σ.2|)]
    exact hsum_abs

end OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R2
