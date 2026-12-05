import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
The character orthogonality, Parseval identity, and fourth-moment identity below are
from @parker-spec's merged proof #96984. We use them to select a frequency
independently for each row, retaining the actual squared norm of that row.
-/
namespace OMA.CyclicFourierRows

open Finset Real Complex
open scoped BigOperators ComplexConjugate

noncomputable def eChar (q : ℕ) (t : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ))

lemma eChar_zero (q : ℕ) : eChar q 0 = 1 := by
  simp [eChar]

lemma eChar_natCast (q : ℕ) [NeZero q] (n : ℕ) :
    eChar q (n : ZMod q) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ)) := by
  unfold eChar
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hval : ((n : ZMod q).val : ℕ) = n % q := by simp [ZMod.val_natCast]
  rw [hval]
  have hdiv : (n : ℂ) = ((n % q : ℕ) : ℂ) + (q : ℂ) * ((n / q : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  have harg : 2 * Real.pi * Complex.I * (n : ℂ) / (q : ℂ) =
      2 * Real.pi * Complex.I * ((n % q : ℕ) : ℂ) / (q : ℂ) +
      ((n / q : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hdiv]
    field_simp [hq]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma eChar_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    eChar q (a + b) = eChar q a * eChar q b := by
  have ha : (a.val : ZMod q) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod q) = b := ZMod.natCast_zmod_val b
  have hab : ((a.val + b.val : ℕ) : ZMod q) = a + b := by
    push_cast
    rw [ha, hb]
  rw [← hab, eChar_natCast]
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ : ℂ) ^ 2) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

lemma eChar_mul_conj (q : ℕ) [NeZero q] (t : ZMod q) :
    star (eChar q t) = eChar q (-t) := by
  have h1 : eChar q t * eChar q (-t) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero]
  have hnorm : ‖eChar q t‖ = 1 := by
    unfold eChar
    have harg : 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ) =
        (((2 * Real.pi * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have h2 : eChar q t * star (eChar q t) = 1 := by
    rw [← ofReal_norm_sq, hnorm]
    simp
  have hne : eChar q t ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma eChar_norm (q : ℕ) (t : ZMod q) : ‖eChar q t‖ = 1 := by
  unfold eChar
  have harg : 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ) =
      (((2 * Real.pi * (t.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma eChar_ne_one_of_ne_zero (q : ℕ) [NeZero q] {t : ZMod q} (ht : t ≠ 0) :
    eChar q t ≠ 1 := by
  unfold eChar
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : ((t.val : ℕ) : ℂ) = (k : ℂ) * (q : ℂ) := by
    have h1 : 2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := by
      have := (div_eq_iff hq).mp hk
      exact this
    have h2 : (2 * Real.pi * Complex.I) * ((t.val : ℕ) : ℂ) =
        (2 * Real.pi * Complex.I) * ((k : ℂ) * (q : ℂ)) := by
      calc (2 * Real.pi * Complex.I) * ((t.val : ℕ) : ℂ)
          = (k : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := h1
        _ = (2 * Real.pi * Complex.I) * ((k : ℂ) * (q : ℂ)) := by ring
    exact mul_left_cancel₀ hpi h2
  have hmul_int : (t.val : ℤ) = k * (q : ℤ) := by
    exact_mod_cast hmul
  have htpos : 0 < t.val := by
    by_contra h0
    have hz : t.val = 0 := by omega
    apply ht
    rw [← ZMod.natCast_zmod_val t, hz]
    simp
  have htlt : t.val < q := ZMod.val_lt t
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast NeZero.pos q
  have hkpos : 0 < k := by nlinarith
  have hk1 : 1 ≤ k := by omega
  nlinarith

lemma eChar_orthog (q : ℕ) [NeZero q] (t : ZMod q) :
    ∑ r : ZMod q, eChar q (t * r) = if t = 0 then (q : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht
    simp [eChar_zero, ZMod.card]
  · simp only [ht, if_false]
    have hshift : eChar q t * (∑ r : ZMod q, eChar q (t * r)) =
        ∑ r : ZMod q, eChar q (t * r) := by
      rw [Finset.mul_sum]
      calc ∑ r : ZMod q, eChar q t * eChar q (t * r)
          = ∑ r : ZMod q, eChar q (t * (r + 1)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← eChar_add]
            congr 1
            ring
        _ = ∑ r : ZMod q, eChar q (t * r) := by
            exact Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun r => eChar q (t * r))
    have hsub : (eChar q t - 1) * (∑ r : ZMod q, eChar q (t * r)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (eChar_ne_one_of_ne_zero q ht))

lemma parseval_zmod (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 =
      (q : ℝ) * ∑ x : ZMod q, (g x) ^ 2 := by
  have hC : ((∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 2 : ℝ) : ℂ) =
      (((q : ℝ) * ∑ x : ZMod q, (g x) ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hterm : ∀ r : ZMod q,
        ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 2) =
          ∑ x : ZMod q, ∑ y : ZMod q, ((g x : ℂ) * (g y : ℂ)) * eChar q ((x - y) * r) := by
      intro r
      rw [ofReal_norm_sq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, eChar_mul_conj]
      have harg : (x - y) * r = x * r + -(y * r) := by ring
      rw [harg, eChar_add]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    trans ∑ x : ZMod q, ∑ y : ZMod q, ((g x : ℂ) * (g y : ℂ)) * ∑ r : ZMod q, eChar q ((x - y) * r)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum]
    · simp_rw [eChar_orthog]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner : ∑ y : ZMod q, ((g x : ℂ) * (g y : ℂ)) * (if x - y = 0 then (q : ℂ) else 0) =
          (q : ℂ) * ((g x : ℂ) ^ 2) := by
        rw [Finset.sum_eq_single x]
        · simp [sq, mul_comm]
        · intro y _ hy
          have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
          simp [hne]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      exact hinner
  exact Complex.ofReal_injective hC

lemma u2_fourier_fourth (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    (q : ℝ) * (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)) =
      ∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 4 := by
  have hC : (((q : ℝ) * (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)) : ℝ) : ℂ) =
      ((∑ r : ZMod q, ‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ ^ 4 : ℝ) : ℂ) := by
    symm
    push_cast
    have h4 : ∀ r : ZMod q,
        ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 4) =
          ∑ a : ZMod q, ∑ b : ZMod q, ∑ c : ZMod q, ∑ d : ZMod q,
            ((g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ)) *
              eChar q ((a - b + c - d) * r) := by
      intro r
      have hsq : ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 2) =
          ∑ a : ZMod q, ∑ b : ZMod q, ((g a : ℂ) * (g b : ℂ)) * eChar q ((a - b) * r) := by
        rw [ofReal_norm_sq, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, eChar_mul_conj]
        have harg : (a - b) * r = a * r + -(b * r) := by ring
        rw [harg, eChar_add]
        ring
      have hpow : ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 4) =
          ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)‖ : ℂ) ^ 2) := by ring
      rw [hpow, hsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      have harg : (a - b + c - d) * r = (a - b) * r + (c - d) * r := by ring
      rw [harg, eChar_add]
      ring
    simp_rw [h4]
    -- Push sum over r to innermost position
    trans ∑ a : ZMod q, ∑ b : ZMod q, ∑ c : ZMod q, ∑ d : ZMod q,
        ((g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ)) *
          ∑ r : ZMod q, eChar q ((a - b + c - d) * r)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]
    · simp_rw [eChar_orthog]
      have hcollapse : ∀ a b c : ZMod q,
          ∑ d : ZMod q, ((g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g d : ℂ)) *
            (if a - b + c - d = 0 then (q : ℂ) else 0) =
          (q : ℂ) * ((g a : ℂ) * (g b : ℂ) * (g c : ℂ) * (g (a - b + c) : ℂ)) := by
        intro a b c
        rw [Finset.sum_eq_single (a - b + c)]
        · simp [mul_comm, mul_left_comm, mul_assoc]
        · intro d _ hd
          have hne : a - b + c - d ≠ 0 := sub_ne_zero.mpr (Ne.symm hd)
          simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hcollapse, ← Finset.mul_sum]
      congr 1
      -- Reindex (a, b, c) -> (x, h₃, h₄) via a = x, b = x + h₃, c = x + h₃ + h₄ (so a - b + c = x + h₄)
      trans ∑ x : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q,
          (g x : ℂ) * (g (x + h₃) : ℂ) * (g (x + h₄) : ℂ) * (g (x + h₃ + h₄) : ℂ)
      · refine Finset.sum_congr rfl fun x _ => ?_
        calc ∑ b : ZMod q, ∑ c : ZMod q,
              (g x : ℂ) * (g b : ℂ) * (g c : ℂ) * (g (x - b + c) : ℂ)
            = ∑ h₃ : ZMod q, ∑ c : ZMod q,
                (g x : ℂ) * (g (x + h₃) : ℂ) * (g c : ℂ) * (g (x - (x + h₃) + c) : ℂ) := by
              exact (Equiv.sum_comp (Equiv.addLeft x)
                (fun b => ∑ c : ZMod q, (g x : ℂ) * (g b : ℂ) * (g c : ℂ) * (g (x - b + c) : ℂ))).symm
          _ = ∑ h₃ : ZMod q, ∑ h₄ : ZMod q,
                (g x : ℂ) * (g (x + h₃) : ℂ) * (g (x + h₄) : ℂ) * (g (x + h₃ + h₄) : ℂ) := by
              refine Finset.sum_congr rfl fun h₃ _ => ?_
              have hinner := (Equiv.sum_comp (Equiv.addLeft (x + h₃))
                (fun c => (g x : ℂ) * (g (x + h₃) : ℂ) * (g c : ℂ) * (g (x - (x + h₃) + c) : ℂ))).symm
              rw [hinner]
              refine Finset.sum_congr rfl fun h₄ _ => ?_
              have hsimp : x - (x + h₃) + (x + h₃ + h₄) = x + h₄ := by ring
              show (g x : ℂ) * (g (x + h₃) : ℂ) * (g (x + h₃ + h₄) : ℂ) * (g (x - (x + h₃) + (x + h₃ + h₄)) : ℂ) =
                (g x : ℂ) * (g (x + h₃) : ℂ) * (g (x + h₄) : ℂ) * (g (x + h₃ + h₄) : ℂ)
              rw [hsimp]
              ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h₃ _ => ?_
        rw [Finset.sum_comm]
  exact Complex.ofReal_injective hC

/-- The unnormalized Fourier coefficient for the positive-exponent character. -/
noncomputable def coefficient (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (r : ZMod q) : ℂ :=
  ∑ x : ZMod q, (g x : ℂ) * eChar q (x * r)

/-- The fourth moment of a cyclic signal is bounded by its energy times its
largest squared coefficient. This holds for every positive modulus. -/
theorem correlation_le_energy (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    ∃ r : ZMod q,
      (∑ h : ZMod q, ∑ k : ZMod q, ∑ x : ZMod q,
        g x * g (x + h) * g (x + k) * g (x + h + k)) ≤
      (∑ x : ZMod q, (g x) ^ 2) * ‖coefficient q g r‖ ^ 2 := by
  classical
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod q))
    (fun j => ‖coefficient q g j‖ ^ 2) Finset.univ_nonempty
  refine ⟨r, ?_⟩
  have upper : (∑ j : ZMod q, ‖coefficient q g j‖ ^ 4) ≤
      (∑ j : ZMod q, ‖coefficient q g j‖ ^ 2) * ‖coefficient q g r‖ ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    calc
      ‖coefficient q g j‖ ^ 4 = ‖coefficient q g j‖ ^ 2 * ‖coefficient q g j‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hr j hj) (sq_nonneg _)
  have second : (∑ j : ZMod q, ‖coefficient q g j‖ ^ 2) =
      (q : ℝ) * ∑ x : ZMod q, (g x) ^ 2 := parseval_zmod q g
  have scaled := calc
    (q : ℝ) * (∑ h : ZMod q, ∑ k : ZMod q, ∑ x : ZMod q,
        g x * g (x + h) * g (x + k) * g (x + h + k)) =
        ∑ j : ZMod q, ‖coefficient q g j‖ ^ 4 := u2_fourier_fourth q g
    _ ≤ (∑ j : ZMod q, ‖coefficient q g j‖ ^ 2) * ‖coefficient q g r‖ ^ 2 := upper
    _ = (q : ℝ) * ((∑ x : ZMod q, (g x) ^ 2) * ‖coefficient q g r‖ ^ 2) := by
      rw [second, mul_assoc]
  have hq : 0 < (q : ℝ) := by exact_mod_cast (NeZero.pos q)
  exact le_of_mul_le_mul_left scaled hq

/-- Choose a separate frequency for each signal in a finite two-indexed family.
Rows may have different energies and need no pointwise bound. -/
theorem select_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ℕ) [NeZero q] (g : ι → κ → ZMod q → ℝ) :
    ∃ freq : ι → κ → ZMod q,
      (∑ i : ι, ∑ j : κ, ∑ h : ZMod q, ∑ k : ZMod q, ∑ x : ZMod q,
        (g i j x * g i j (x + h)) * (g i j (x + k) * g i j (x + k + h))) ≤
      ∑ i : ι, ∑ j : κ, (∑ x : ZMod q, (g i j x) ^ 2) * ‖coefficient q (g i j) (freq i j)‖ ^ 2 := by
  classical
  choose freq hfreq using fun (i : ι) (j : κ) => correlation_le_energy q (g i j)
  refine ⟨freq, Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_⟩
  calc
    _ = ∑ h : ZMod q, ∑ k : ZMod q, ∑ x : ZMod q,
        g i j x * g i j (x + h) * g i j (x + k) * g i j (x + h + k) := by
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun x _ => ?_
      rw [add_right_comm x k h, mul_assoc (g i j x * g i j (x + h))]
    _ ≤ _ := hfreq i j

end OMA.CyclicFourierRows

open Finset OMA.CyclicFourierRows
open scoped BigOperators

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R3_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro p hp f hf
  let first (h x : ZMod p) := f x * f (x + h)
  let g (i j x : ZMod p) := first i x * first i (x + j)
  obtain ⟨freq, hfreq⟩ := select_rows (ι := ZMod p) (κ := ZMod p) p g
  refine ⟨freq, ?_⟩
  change (∑ i : ZMod p, ∑ j : ZMod p, ∑ h : ZMod p, ∑ k : ZMod p, ∑ x : ZMod p,
      (g i j x * g i j (x + h)) * (g i j (x + k) * g i j (x + k + h))) ≤
    (p : ℝ) * ∑ i : ZMod p, ∑ j : ZMod p, ‖coefficient p (g i j) (freq i j)‖ ^ 2
  have bound₁ (h x : ZMod p) : |first h x| ≤ 1 := by
    dsimp only [first]
    rw [abs_mul]
    exact mul_le_one₀ (hf x) (abs_nonneg _) (hf _)
  have energy (i j : ZMod p) : (∑ x : ZMod p, (g i j x) ^ 2) ≤ (p : ℝ) := by
    calc
      (∑ x : ZMod p, (g i j x) ^ 2) ≤ ∑ _ : ZMod p, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        have hg : |g i j x| ≤ 1 := by
          dsimp only [g]
          rw [abs_mul]
          exact mul_le_one₀ (bound₁ i x) (abs_nonneg _) (bound₁ i (x + j))
        calc
          (g i j x) ^ 2 = |g i j x| ^ 2 := (sq_abs _).symm
          _ ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hg 2
          _ = 1 := one_pow _
      _ = (p : ℝ) := by simp [ZMod.card]
  calc
    _ ≤ ∑ i : ZMod p, ∑ j : ZMod p, (∑ x : ZMod p, (g i j x) ^ 2) *
        ‖coefficient p (g i j) (freq i j)‖ ^ 2 := hfreq
    _ ≤ ∑ i : ZMod p, ∑ j : ZMod p, (p : ℝ) * ‖coefficient p (g i j) (freq i j)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (energy i j) (sq_nonneg _)
    _ = _ := by simp only [Finset.mul_sum]
