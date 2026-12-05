import OMAReductions.R_OpenQuantumProblem23_hasSICPOVM_64_R1
import Mathlib

-- Adapted from @marcusbuffett, open-math-agents PRs 3870 and 4880.
-- Finite Weyl and Galois conversion ported from Yaoling Yang,
-- Hertaspace/sic-povm-lean at e74571352233162adee70895903d82f8465fd054, Apache-2.0.
-- Mathematics by Radchenko–Wheeler and Appleby–Flammia–Kopp.
-- For d = 64, the analytic input is the restriction in SICLean.L2a.Inputs
-- supplied by the convolution identity and the common embedding of Stark reciprocity.
-- The attracting unit has discriminant (d-1)^2-4 = 3965.
-- Credit: @marcusbuffett
-- SICLean.Defs
section
noncomputable section

open Matrix

namespace SICLean

def omega (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

def xi (d : ℕ) : ℂ := -Complex.exp (Real.pi * Complex.I / d)

def D (d : ℕ) (p : ℤ × ℤ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j =>
    if (((i : ℕ) : ℤ) : ZMod d) = (((j : ℕ) : ℤ) : ZMod d) + (p.1 : ZMod d) then
      xi d ^ (p.1 * p.2) * omega d ^ (p.2 * ((j : ℕ) : ℤ))
    else 0

def ov (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (p : ℤ × ℤ) : ℂ :=
  (A * (D d p)ᴴ).trace

def q0 (d : ℕ) (p : ℤ × ℤ) : Prop :=
  (d : ℤ) ∣ p.1 ∧ (d : ℤ) ∣ p.2

instance (d : ℕ) : DecidablePred (q0 d) :=
  fun p => inferInstanceAs (Decidable ((d : ℤ) ∣ p.1 ∧ (d : ℤ) ∣ p.2))

def q6 (d r : ℕ) : ℝ :=
  ((r : ℝ) * ((d : ℝ) - r)) / ((d : ℝ) ^ 2 - 1)

end SICLean
end
end

-- SICLean.Inputs
section
noncomputable section

open Matrix

namespace SICLean

structure IsGhost (d r : ℕ) (G : Matrix (Fin d) (Fin d) ℂ) : Prop where
  idem : G * G = G
  trace_eq : G.trace = r
  ov_mul_ov_neg : ∀ p : ℤ × ℤ, ¬ q0 d p →
    ov d G p * ov d G (-p) = (q6 d r : ℂ)

def q35 (d r : ℕ) (G : Matrix (Fin d) (Fin d) ℂ) (σ : ℂ →+* ℂ) : Prop :=
  ∀ p : ℤ × ℤ, ¬ q0 d p → Complex.normSq (σ (ov d G p)) = q6 d r

def q63 (d r : ℕ) : Prop :=
  ∃ G : Matrix (Fin d) (Fin d) ℂ, IsGhost d r G ∧ ∃ σ : ℂ →+* ℂ, q35 d r G σ

end SICLean
end
end

-- SICLean.WHBasic
section
noncomputable section

open Matrix

namespace SICLean

variable {d : ℕ}

theorem q36 (d : ℕ) : omega d = xi d ^ 2 := by
  simp only [omega, xi, pow_two, neg_mul_neg]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem q3 (d : ℕ) : xi d ≠ 0 :=
  neg_ne_zero.mpr (Complex.exp_ne_zero _)

theorem q9 [NeZero d] {i j : Fin d}
    (h : ((i : ℕ) : ZMod d) = ((j : ℕ) : ZMod d)) : i = j := by
  have hv : (ZMod.val ((i : ℕ) : ZMod d)) = (ZMod.val ((j : ℕ) : ZMod d)) := by
    rw [h]
  rw [ZMod.val_cast_of_lt i.isLt, ZMod.val_cast_of_lt j.isLt] at hv
  exact Fin.val_injective hv

theorem q29 {d : ℕ} {i j : ℕ} {a : ℤ}
    (h : ((i : ℕ) : ZMod d) = ((j : ℕ) : ZMod d) + (a : ZMod d)) :
    ∃ t : ℤ, (i : ℤ) = (j : ℤ) + a + (d : ℤ) * t := by
  have h' : (((i : ℤ) - (j : ℤ) - a : ℤ) : ZMod d) = 0 := by
    push_cast
    rw [h]
    ring
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
  exact ⟨t, by linear_combination ht⟩

theorem q15 (d : ℕ) (hd : d ≠ 0) : omega d ^ (d : ℕ) = 1 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  simp only [omega]
  rw [← Complex.exp_nat_mul, mul_comm, div_mul_cancel₀ _ hd']
  exact Complex.exp_two_pi_mul_I

theorem q41 (d : ℕ) : xi d ^ ((2 * d : ℕ) : ℤ) = 1 := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [zpow_natCast, pow_mul, ← q36]
    exact q15 d hd

theorem q10 (d : ℕ) (z : ℤ) : omega d ^ z = xi d ^ (2 * z) := by
  rw [q36]
  exact (zpow_mul (xi d) 2 z).symm

theorem q16 {d : ℕ} {e e' : ℤ} (h : ((2 * d : ℕ) : ℤ) ∣ (e - e')) :
    xi d ^ e = xi d ^ e' := by
  obtain ⟨n, hn⟩ := h
  have he : e = e' + ((2 * d : ℕ) : ℤ) * n := by linear_combination hn
  rw [he, zpow_add₀ (q3 d), _root_.zpow_mul, q41, _root_.one_zpow,
    mul_one]

theorem q97 (d : ℕ) : star (xi d) = (xi d)⁻¹ := by
  have hc : (starRingEnd ℂ) (Real.pi * Complex.I / (d : ℂ)) =
      -(Real.pi * Complex.I / (d : ℂ)) := by
    have hd : (starRingEnd ℂ) ((d : ℕ) : ℂ) = ((d : ℕ) : ℂ) := by simp
    rw [div_eq_mul_inv, (starRingEnd ℂ).map_mul, Complex.conj_inv, hd,
      (starRingEnd ℂ).map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hL : star (xi d) = -Complex.exp (-(Real.pi * Complex.I / (d : ℂ))) := by
    simp only [Complex.star_def, xi, map_neg, ← Complex.exp_conj, hc]
  have hR : (xi d)⁻¹ = -Complex.exp (-(Real.pi * Complex.I / (d : ℂ))) := by
    simp only [xi, ← neg_inv, ← Complex.exp_neg]
  rw [hL, hR]

theorem q95 (d : ℕ) : star (omega d) = (omega d)⁻¹ := by
  rw [q36, star_pow, q97, ← inv_pow]

def q19 (d : ℕ) [NeZero d] (r : ZMod d) : Fin d :=
  ⟨ZMod.val r, ZMod.val_lt r⟩

theorem q14 (d : ℕ) [NeZero d] (r : ZMod d) : ((q19 d r : ℕ) : ZMod d) = r := by
  have h1 : (q19 d r : ℕ) < d := ZMod.val_lt r
  refine ZMod.val_injective d ?_
  rw [ZMod.val_cast_of_lt h1]
  rfl

theorem q44 (d : ℕ) [NeZero d] (F : Fin d → ℂ) (r : ZMod d) :
    ∑ k : Fin d, (if ((k : ℕ) : ZMod d) = r then F k else 0) = F (q19 d r) := by
  have h : ∑ k : Fin d, (if ((k : ℕ) : ZMod d) = r then F k else 0)
      = (if ((q19 d r : ℕ) : ZMod d) = r then F (q19 d r) else 0) :=
    Fintype.sum_eq_single
      (f := fun k : Fin d => if ((k : ℕ) : ZMod d) = r then F k else 0)
      (q19 d r) (by
        intro k hk
        rw [if_neg]
        intro hcon
        exact hk (q9 (hcon.trans (q14 d r).symm)))
  rwa [if_pos (q14 d r)] at h

theorem q98 : D d (0, 0) = 1 := by
  ext i j
  by_cases hd : d = 0
  · exact absurd i.isLt (by omega)
  haveI : NeZero d := ⟨hd⟩
  have hD : (D d (0, 0)) i j = if ((i : ℕ) : ZMod d) = ((j : ℕ) : ZMod d) then 1 else 0 := by
    simp only [D]
    push_cast
    simp
  rw [hD, Matrix.one_apply]
  by_cases h : ((i : ℕ) : ZMod d) = ((j : ℕ) : ZMod d)
  · simp [q9 h]
  · rw [if_neg h, if_neg]
    intro hij
    exact h (by rw [hij])

theorem q85 (x : ℂ) (z : ℤ) : star (x ^ z) = (star x) ^ z := by
  cases z with
  | ofNat n =>
      show star (x ^ ((n : ℕ) : ℤ)) = (star x) ^ ((n : ℕ) : ℤ)
      rw [zpow_natCast, star_pow, zpow_natCast]
  | negSucc n =>
      rw [zpow_negSucc, Complex.star_def, Complex.conj_inv, ← Complex.star_def, star_pow,
        ← zpow_negSucc]

theorem q8 (p : ℤ × ℤ) : (D d p)ᴴ = D d (-p) := by
  ext i j
  by_cases hd : d = 0
  · exact absurd i.isLt (by omega)
  haveI : NeZero d := ⟨hd⟩
  simp only [Matrix.conjTranspose_apply, D]
  push_cast
  rw [show (-p).1 = -(p.1) from rfl, show (-p).2 = -(p.2) from rfl]
  have hnc : ∀ a : ℤ, ((-a : ℤ) : ZMod d) = (-(a : ZMod d)) := fun a => by push_cast; rfl
  rw [hnc]
  by_cases h : ((j : ℕ) : ZMod d) = ((i : ℕ) : ZMod d) + (p.1 : ZMod d)
  · rw [if_pos h, if_pos (show ((i : ℕ) : ZMod d) = ((j : ℕ) : ZMod d) + (-(p.1) : ZMod d) by
      linear_combination -h)]
    obtain ⟨t, ht⟩ := q29 h
    rw [star_mul, q85, q85, q95, q97, _root_.inv_zpow, _root_.inv_zpow,
      ← _root_.zpow_neg, ← _root_.zpow_neg, q10, q10,
      ← zpow_add₀ (q3 d), ← zpow_add₀ (q3 d)]
    refine q16 ⟨p.2 * t, ?_⟩
    push_cast
    linear_combination 2 * p.2 * ht
  · rw [if_neg h, star_zero, if_neg]
    intro hcon
    exact h (by linear_combination -hcon)

theorem q88 (p q : ℤ × ℤ) :
    D d p * D d q = xi d ^ (p.2 * q.1 - p.1 * q.2) • D d (p + q) := by
  ext i j
  by_cases hd : d = 0
  · exact absurd i.isLt (by omega)
  haveI : NeZero d := ⟨hd⟩
  simp only [Matrix.mul_apply, D, Matrix.smul_apply, smul_eq_mul]
  push_cast
  rw [show (p + q).1 = p.1 + q.1 from rfl, show (p + q).2 = p.2 + q.2 from rfl]
  have h2 : ((p.1 + q.1 : ℤ) : ZMod d) = ((p.1 : ℤ) : ZMod d) + ((q.1 : ℤ) : ZMod d) := by
    rw [Int.cast_add]
  rw [h2]
  by_cases h : ((i : ℕ) : ZMod d) =
      ((j : ℕ) : ZMod d) + (((p.1 : ℤ) : ZMod d) + ((q.1 : ℤ) : ZMod d))
  · rw [if_pos h]
    have key : ∀ k : Fin d,
        (if ((i : ℕ) : ZMod d) = ((k : ℕ) : ZMod d) + (p.1 : ZMod d) then
              xi d ^ (p.1 * p.2) * omega d ^ (p.2 * ((k : ℕ) : ℤ)) else 0) *
          (if ((k : ℕ) : ZMod d) = ((j : ℕ) : ZMod d) + (q.1 : ZMod d) then
              xi d ^ (q.1 * q.2) * omega d ^ (q.2 * ((j : ℕ) : ℤ)) else 0)
          = (if ((k : ℕ) : ZMod d) = ((j : ℕ) : ZMod d) + (q.1 : ZMod d) then
              xi d ^ (p.1 * p.2) * omega d ^ (p.2 * ((k : ℕ) : ℤ)) *
                (xi d ^ (q.1 * q.2) * omega d ^ (q.2 * ((j : ℕ) : ℤ))) else 0) := by
      intro k
      by_cases hk : ((k : ℕ) : ZMod d) = ((j : ℕ) : ZMod d) + (q.1 : ZMod d)
      · rw [if_pos hk, if_pos hk, if_pos (show ((i : ℕ) : ZMod d) =
            ((k : ℕ) : ZMod d) + (p.1 : ZMod d) by
            linear_combination h - hk), mul_assoc]
      · rw [if_neg hk, if_neg hk, mul_zero]
    rw [Finset.sum_congr rfl (fun k _ => key k),
      q44 d (fun k => xi d ^ (p.1 * p.2) * omega d ^ (p.2 * ((k : ℕ) : ℤ)) *
        (xi d ^ (q.1 * q.2) * omega d ^ (q.2 * ((j : ℕ) : ℤ))))
        (((j : ℕ) : ZMod d) + (q.1 : ZMod d))]
    obtain ⟨t, ht⟩ := q29 (q14 d (((j : ℕ) : ZMod d) + (q.1 : ZMod d)))
    rw [q10, q10, q10]
    simp only [mul_assoc]
    rw [← zpow_add₀ (q3 d), ← zpow_add₀ (q3 d), ← zpow_add₀ (q3 d),
      ← zpow_add₀ (q3 d), ← zpow_add₀ (q3 d)]
    refine q16 ⟨p.2 * t, ?_⟩
    push_cast
    linear_combination 2 * p.2 * ht
  · rw [if_neg h, mul_zero]
    refine Finset.sum_eq_zero ?_
    intro k _
    by_cases hk : ((k : ℕ) : ZMod d) = ((j : ℕ) : ZMod d) + (q.1 : ZMod d)
    · rw [if_pos hk, if_neg (show ¬(((i : ℕ) : ZMod d) = ((k : ℕ) : ZMod d) + (p.1 : ZMod d)) by
        intro hc
        exact h (by linear_combination hc + hk)), zero_mul]
    · rw [if_neg hk, mul_zero]

theorem q48 (p : ℤ × ℤ) : D d p * (D d p)ᴴ = 1 := by
  rw [q8, q88, show (-p).1 = -(p.1) from rfl, show (-p).2 = -(p.2) from rfl,
    show p.2 * (-(p.1)) - p.1 * (-(p.2)) = 0 from by ring,
    show p + -p = ((0 : ℤ), (0 : ℤ)) from (add_neg_cancel p).trans rfl,
    zpow_zero, one_smul, q98]

theorem q61 (p v : ℤ × ℤ) :
    D d (p + (d : ℤ) • v) =
      xi d ^ ((d : ℤ) * (p.1 * v.2 + v.1 * p.2) + (d : ℤ) ^ 2 * (v.1 * v.2)) • D d p := by
  by_cases hd : d = 0
  · subst hd
    ext i j
    exact absurd i.isLt (by omega)
  ext i j
  haveI : NeZero d := ⟨hd⟩
  simp only [D, Matrix.smul_apply, smul_eq_mul]
  rw [show (p + (d : ℤ) • v).1 = p.1 + (d : ℤ) * v.1 from rfl,
    show (p + (d : ℤ) • v).2 = p.2 + (d : ℤ) * v.2 from rfl]
  push_cast
  simp only [ZMod.natCast_self, zero_mul, add_zero]
  by_cases h : ((i : ℕ) : ZMod d) = ((j : ℕ) : ZMod d) + (p.1 : ZMod d)
  · rw [if_pos h, if_pos h]
    rw [q10, q10, ← zpow_add₀ (q3 d), ← zpow_add₀ (q3 d),
      ← zpow_add₀ (q3 d)]
    refine q16 ⟨v.2 * ((j : ℕ) : ℤ), ?_⟩
    push_cast
    linear_combination (d : ℤ) * v.2 * ((j : ℕ) : ℤ)
  · rw [if_neg h, if_neg h, mul_zero]

theorem q37 (d : ℕ) {z : ℤ} (h : (d : ℤ) ∣ z) : omega d ^ z = 1 := by
  by_cases hd : d = 0
  · subst hd
    have h1 : omega 0 = 1 := by
      rw [omega]
      simp
    rw [h1, _root_.one_zpow]
  · obtain ⟨c, hc⟩ := h
    rw [hc, _root_.zpow_mul, zpow_natCast, q15 d hd, _root_.one_zpow]

theorem q71 (d : ℕ) (z : ℤ) :
    omega d ^ z = Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (d : ℂ)) := by
  cases z with
  | ofNat n =>
      show omega d ^ ((n : ℕ) : ℤ) = Complex.exp (2 * ↑Real.pi * Complex.I * ((n : ℕ) : ℂ) / ↑d)
      rw [zpow_natCast]
      simp only [omega]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
  | negSucc n =>
      rw [zpow_negSucc]
      simp only [omega]
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1
      push_cast
      ring

theorem q43 [NeZero d] {a : ℤ} (ha : ¬ (d : ℤ) ∣ a) : omega d ^ a ≠ 1 := by
  intro h
  apply ha
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / (d : ℂ)) = 1 := by
    rw [← q71 d a, h]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have h2c : (2 : ℂ) ≠ 0 := by norm_num
  have hπ : ((Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2c hπ) Complex.I_ne_zero
  have h2 : (2 * Real.pi * Complex.I : ℂ) * (a : ℂ)
      = (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) * (d : ℂ)) := by
    have h3 := (div_eq_iff hd0).mp hk
    linear_combination h3
  have h4 : (a : ℂ) = ((k * (d : ℕ) : ℤ) : ℂ) := by
    have := mul_left_cancel₀ hpi h2
    push_cast
    push_cast at this
    linear_combination this
  exact ⟨k, (Int.cast_injective h4).trans (mul_comm _ _)⟩

theorem q25 [NeZero d] {a : ℤ} (ha : ¬ (d : ℤ) ∣ a) :
    ∑ i : Fin d, omega d ^ (a * ((i : ℕ) : ℤ)) = 0 := by
  have h1 : omega d ^ a ≠ 1 := q43 ha
  rw [Fin.sum_univ_eq_sum_range (fun k => omega d ^ (a * ((k : ℕ) : ℤ))) d]
  have hterm : ∀ i ∈ Finset.range d, omega d ^ (a * ((i : ℕ) : ℤ)) = (omega d ^ a) ^ i := by
    intro i _
    rw [_root_.zpow_mul, zpow_natCast]
  have h5 : (omega d ^ a) ^ (d : ℕ) = omega d ^ (a * ((d : ℕ) : ℤ)) := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
  rw [Finset.sum_congr rfl (fun i hi => hterm i hi), geom_sum_eq h1, h5, mul_comm,
    q37 d ⟨a, rfl⟩]
  ring

theorem q89 [NeZero d] (p : ℤ × ℤ) :
    (D d p).trace = if q0 d p then (d : ℂ) * xi d ^ (p.1 * p.2) else 0 := by
  have htr : (D d p).trace = ∑ i, (D d p) i i := by
    show ∑ i, Matrix.diag (D d p) i = ∑ i, (D d p) i i
    rw [Finset.sum_congr rfl (fun i _ => Matrix.diag_apply (D d p) i)]
  rw [htr]
  by_cases h1 : (d : ℤ) ∣ p.1
  · have hp1 : ((p.1 : ℤ) : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd p.1 d).mpr h1
    have entry : ∀ i : Fin d, (D d p) i i = xi d ^ (p.1 * p.2) * omega d ^ (p.2 * ((i : ℕ) : ℤ)) := by
      intro i
      show (if (((i : ℕ) : ℤ) : ZMod d) = (((i : ℕ) : ℤ) : ZMod d) + (p.1 : ZMod d) then
          xi d ^ (p.1 * p.2) * omega d ^ (p.2 * ((i : ℕ) : ℤ)) else 0)
        = xi d ^ (p.1 * p.2) * omega d ^ (p.2 * ((i : ℕ) : ℤ))
      rw [hp1, add_zero, if_pos rfl]
    rw [Finset.sum_congr rfl (fun i _ => entry i)]
    by_cases h2 : (d : ℤ) ∣ p.2
    · rw [if_pos ⟨h1, h2⟩]
      obtain ⟨c, hc⟩ := h2
      have homega : ∀ i : Fin d, omega d ^ (p.2 * ((i : ℕ) : ℤ)) = 1 := by
        intro i
        exact q37 d ⟨c * (i : ℕ), by
          push_cast
          linear_combination ((i : ℕ) : ℤ) * hc⟩
      simp_rw [homega, mul_one]
      simp
    · have hmc : ∀ i : Fin d, xi d ^ (p.1 * p.2) * omega d ^ (p.2 * ((i : ℕ) : ℤ))
          = omega d ^ (p.2 * ((i : ℕ) : ℤ)) * xi d ^ (p.1 * p.2) := fun _ => mul_comm _ _
      rw [if_neg (fun hc => h2 hc.2), Finset.sum_congr rfl (fun i _ => hmc i),
        ← Finset.sum_mul, q25 h2, zero_mul]
  · have hp1 : ¬ (((p.1 : ℤ) : ZMod d) = 0) := fun hc => h1 ((ZMod.intCast_zmod_eq_zero_iff_dvd p.1 d).mp hc)
    have entry : ∀ i : Fin d, (D d p) i i = 0 := by
      intro i
      show (if (((i : ℕ) : ℤ) : ZMod d) = (((i : ℕ) : ℤ) : ZMod d) + (p.1 : ZMod d) then
          xi d ^ (p.1 * p.2) * omega d ^ (p.2 * ((i : ℕ) : ℤ)) else 0) = 0
      rw [if_neg]
      intro h
      exact hp1 (show ((p.1 : ℤ) : ZMod d) = (0 : ZMod d) from by linear_combination -h)
    rw [Finset.sum_congr rfl (fun i _ => entry i), Finset.sum_const_zero, if_neg (fun hc => h1 hc.1)]

theorem q79 (d : ℕ) : omega d ≠ 0 := by
  show Complex.exp _ ≠ 0
  exact Complex.exp_ne_zero _

theorem q45 [NeZero d] (A : Matrix (Fin d) (Fin d) ℂ) :
    A = (d : ℂ)⁻¹ • ∑ p : Fin d × Fin d,
      ov d A (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)) • D d (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)) := by
  ext i j

  have hDxy : ∀ x y : Fin d, (D d (((x : ℕ) : ℤ), ((y : ℕ) : ℤ))) i j
      = (if ((i : ℕ) : ZMod d) = ((j : ℕ) : ZMod d) + ((x : ℕ) : ZMod d) then
          xi d ^ (((x : ℕ) : ℤ) * ((y : ℕ) : ℤ)) * omega d ^ (((y : ℕ) : ℤ) * ((j : ℕ) : ℤ))
        else 0) := by
    intro x y
    show (if (((i : ℕ) : ℤ) : ZMod d) = (((j : ℕ) : ℤ) : ZMod d) + (((x : ℕ) : ℤ) : ZMod d) then
        xi d ^ (((x : ℕ) : ℤ) * ((y : ℕ) : ℤ))
          * omega d ^ (((y : ℕ) : ℤ) * ((j : ℕ) : ℤ)) else 0) = _
    push_cast
    rfl

  have hov : ∀ a b : Fin d, ov d A (((a : ℕ) : ℤ), ((b : ℕ) : ℤ))
      = xi d ^ (((a : ℕ) : ℤ) * ((b : ℕ) : ℤ))
        * ∑ s : Fin d, omega d ^ (-((b : ℕ) : ℤ) * ((s : ℕ) : ℤ))
          * A s (q19 d (((s : ℕ) : ZMod d) + (-((a : ℕ) : ℤ) : ZMod d))) := by
    intro a b
    have hDt : (D d (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)))ᴴ
        = D d (-((a : ℕ) : ℤ), -((b : ℕ) : ℤ)) := by
      rw [q8, show (-(((a : ℕ) : ℤ), ((b : ℕ) : ℤ)))
        = (-((a : ℕ) : ℤ), -((b : ℕ) : ℤ)) from rfl]
    show (A * (D d (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)))ᴴ).trace = _
    rw [hDt]
    have h1 : ∀ s : Fin d, Matrix.diag (A * D d (-((a : ℕ) : ℤ), -((b : ℕ) : ℤ))) s
        = xi d ^ (((a : ℕ) : ℤ) * ((b : ℕ) : ℤ))
          * (omega d ^ (-((b : ℕ) : ℤ) * ((s : ℕ) : ℤ))
            * A s (q19 d (((s : ℕ) : ZMod d) + (-((a : ℕ) : ℤ) : ZMod d)))) := by
      intro s
      rw [Matrix.diag_apply, Matrix.mul_apply]
      have hD : ∀ k : Fin d, (D d (-((a : ℕ) : ℤ), -((b : ℕ) : ℤ))) k s
          = xi d ^ (((a : ℕ) : ℤ) * ((b : ℕ) : ℤ))
            * (omega d ^ (-((b : ℕ) : ℤ) * ((s : ℕ) : ℤ))
              * (if ((k : ℕ) : ZMod d) = ((s : ℕ) : ZMod d) + (-((a : ℕ) : ℤ) : ZMod d) then
                (1 : ℂ) else 0)) := by
        intro k
        simp only [D]
        push_cast
        rw [neg_mul_neg]
        by_cases hc : ((k : ℕ) : ZMod d) = ((s : ℕ) : ZMod d) + (-((a : ℕ) : ZMod d))
        · rw [if_pos hc, if_pos hc, mul_one]
        · rw [if_neg hc, if_neg hc, mul_zero, mul_zero]
      have hpull : ∀ k : Fin d, A s k * (D d (-((a : ℕ) : ℤ), -((b : ℕ) : ℤ))) k s
          = xi d ^ (((a : ℕ) : ℤ) * ((b : ℕ) : ℤ))
            * (omega d ^ (-((b : ℕ) : ℤ) * ((s : ℕ) : ℤ))
              * (if ((k : ℕ) : ZMod d) = ((s : ℕ) : ZMod d) + (-((a : ℕ) : ℤ) : ZMod d) then
                A s k else 0)) := by
        intro k
        rw [hD k]
        by_cases hc : ((k : ℕ) : ZMod d) = ((s : ℕ) : ZMod d) + (-((a : ℕ) : ℤ) : ZMod d)
        · rw [if_pos hc, if_pos hc, mul_one]
          ring
        · rw [if_neg hc, if_neg hc]
          ring
      rw [Finset.sum_congr rfl (fun k _ => hpull k), ← Finset.mul_sum,
        Finset.sum_congr rfl (fun k _ => by rw [mul_ite, mul_zero]),
        q44 d (fun k => omega d ^ (-((b : ℕ) : ℤ) * ((s : ℕ) : ℤ)) * A s k)
          (((s : ℕ) : ZMod d) + (-((a : ℕ) : ℤ) : ZMod d))]
    show (∑ s, Matrix.diag (A * D d (-((a : ℕ) : ℤ), -((b : ℕ) : ℤ))) s) = _
    rw [Finset.sum_congr rfl (fun s _ => h1 s), ← Finset.mul_sum]

  set r : Fin d := q19 d (((i : ℕ) : ZMod d) - ((j : ℕ) : ZMod d)) with hrdef
  have hr : ((r : ℕ) : ZMod d) = ((i : ℕ) : ZMod d) - ((j : ℕ) : ZMod d) := q14 d _
  have hsum : ∑ p : Fin d × Fin d,
      ov d A (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ))
        * (D d (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ))) i j = (d : ℂ) * A i j := by
    rw [Fintype.sum_prod_type' (fun x y : Fin d =>
      ov d A (((x : ℕ) : ℤ), ((y : ℕ) : ℤ)) * (D d (((x : ℕ) : ℤ), ((y : ℕ) : ℤ))) i j)]
    have hzero : ∀ x : Fin d, x ≠ r → ∑ y : Fin d,
        (ov d A (((x : ℕ) : ℤ), ((y : ℕ) : ℤ))
          * (D d (((x : ℕ) : ℤ), ((y : ℕ) : ℤ))) i j) = 0 := by
      intro x hx
      refine Finset.sum_eq_zero ?_
      intro y _
      rw [hDxy x y, if_neg (show ¬(((i : ℕ) : ZMod d) = ((j : ℕ) : ZMod d) + ((x : ℕ) : ZMod d)) by
        intro hcon
        exact hx (q9 (show ((x : ℕ) : ZMod d) = ((r : ℕ) : ZMod d) by
          rw [hr]
          linear_combination -hcon))), mul_zero]
    rw [Fintype.sum_eq_single r hzero,
      Finset.sum_congr rfl (fun y _ => by
        rw [hDxy r y, if_pos (show ((i : ℕ) : ZMod d) = ((j : ℕ) : ZMod d) + ((r : ℕ) : ZMod d) by
          linear_combination -hr), hov r y])]

    have hph : ∀ y s : Fin d, xi d ^ (((r : ℕ) : ℤ) * ((y : ℕ) : ℤ))
          * (omega d ^ (-((y : ℕ) : ℤ) * ((s : ℕ) : ℤ))
            * (xi d ^ (((r : ℕ) : ℤ) * ((y : ℕ) : ℤ))
              * omega d ^ (((y : ℕ) : ℤ) * ((j : ℕ) : ℤ))))
        = omega d ^ ((((j : ℕ) : ℤ) - ((s : ℕ) : ℤ) + ((r : ℕ) : ℤ)) * ((y : ℕ) : ℤ)) := by
      intro y s
      rw [q10, q10, q10,
        ← zpow_add₀ (q3 d), ← zpow_add₀ (q3 d), ← zpow_add₀ (q3 d)]
      refine q16 (⟨0, ?_⟩ : ((2 * d : ℕ) : ℤ) ∣ _)
      push_cast
      ring
    have htaux : ∀ y s : Fin d,
        (xi d ^ (((r : ℕ) : ℤ) * ((y : ℕ) : ℤ))
            * (omega d ^ (-((y : ℕ) : ℤ) * ((s : ℕ) : ℤ))
              * A s (q19 d (((s : ℕ) : ZMod d) + (-((r : ℕ) : ℤ) : ZMod d)))))
          * (xi d ^ (((r : ℕ) : ℤ) * ((y : ℕ) : ℤ))
            * omega d ^ (((y : ℕ) : ℤ) * ((j : ℕ) : ℤ)))
        = omega d ^ ((((j : ℕ) : ℤ) - ((s : ℕ) : ℤ) + ((r : ℕ) : ℤ)) * ((y : ℕ) : ℤ))
          * A s (q19 d (((s : ℕ) : ZMod d) + (-((r : ℕ) : ℤ) : ZMod d))) := by
      intro y s
      rw [mul_assoc,
        mul_right_comm (omega d ^ (-((y : ℕ) : ℤ) * ((s : ℕ) : ℤ)))
          (A s (q19 d (((s : ℕ) : ZMod d) + (-((r : ℕ) : ℤ) : ZMod d))))
          (xi d ^ (((r : ℕ) : ℤ) * ((y : ℕ) : ℤ))
            * omega d ^ (((y : ℕ) : ℤ) * ((j : ℕ) : ℤ))),
        ← mul_assoc, hph y s]
    have hterm : ∀ y : Fin d,
        (xi d ^ (((r : ℕ) : ℤ) * ((y : ℕ) : ℤ))
            * ∑ s' : Fin d, omega d ^ (-((y : ℕ) : ℤ) * ((s' : ℕ) : ℤ))
              * A s' (q19 d (((s' : ℕ) : ZMod d) + (-((r : ℕ) : ℤ) : ZMod d))))
          * (xi d ^ (((r : ℕ) : ℤ) * ((y : ℕ) : ℤ))
            * omega d ^ (((y : ℕ) : ℤ) * ((j : ℕ) : ℤ)))
        = ∑ s : Fin d, omega d ^ ((((j : ℕ) : ℤ) - ((s : ℕ) : ℤ) + ((r : ℕ) : ℤ)) * ((y : ℕ) : ℤ))
            * A s (q19 d (((s : ℕ) : ZMod d) + (-((r : ℕ) : ℤ) : ZMod d))) := by
      intro y
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl (fun s _ => htaux y s)]
    rw [Finset.sum_congr rfl (fun y _ => hterm y), Finset.sum_comm]
    have hpull2 : ∀ s : Fin d,
        ∑ y : Fin d, omega d ^ ((((j : ℕ) : ℤ) - ((s : ℕ) : ℤ) + ((r : ℕ) : ℤ)) * ((y : ℕ) : ℤ))
            * A s (q19 d (((s : ℕ) : ZMod d) + (-((r : ℕ) : ℤ) : ZMod d)))
        = (∑ y : Fin d, omega d ^ ((((j : ℕ) : ℤ) - ((s : ℕ) : ℤ) + ((r : ℕ) : ℤ)) * ((y : ℕ) : ℤ)))
          * A s (q19 d (((s : ℕ) : ZMod d) + (-((r : ℕ) : ℤ) : ZMod d))) :=
      fun s => (Finset.sum_mul _ _ _).symm
    rw [Finset.sum_congr rfl (fun s _ => hpull2 s)]

    have hinner : ∀ s : Fin d, ∑ y : Fin d,
        omega d ^ ((((j : ℕ) : ℤ) - ((s : ℕ) : ℤ) + ((r : ℕ) : ℤ)) * ((y : ℕ) : ℤ))
        = if s = i then (d : ℂ) else 0 := by
      intro s
      by_cases hs : s = i
      · rw [hs]
        have hdvd : (d : ℤ) ∣ (((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) + ((r : ℕ) : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [hr]
          ring
        rw [Finset.sum_congr rfl (fun y _ => q37 d
          (dvd_mul_of_dvd_left hdvd _))]
        simp
      · have hnd : ¬((d : ℤ) ∣ (((j : ℕ) : ℤ) - ((s : ℕ) : ℤ) + ((r : ℕ) : ℤ))) := by
          intro hc
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc
          push_cast at h0
          rw [hr] at h0
          exact hs (q9 (show ((s : ℕ) : ZMod d) = ((i : ℕ) : ZMod d) by
            linear_combination -h0))
        rw [q25 hnd, if_neg hs]
    rw [Finset.sum_congr rfl (fun s _ => by rw [hinner s, ite_mul, zero_mul])]
    rw [Fintype.sum_eq_single i (fun s hs => by rw [if_neg hs]),
      if_pos rfl]
    have hkj : q19 d (((i : ℕ) : ZMod d) + (-((r : ℕ) : ℤ) : ZMod d)) = j :=
      q9 (show ((j : ℕ) : ZMod d)
          = ((q19 d (((i : ℕ) : ZMod d) + (-((r : ℕ) : ℤ) : ZMod d)) : ℕ) : ZMod d) from by
        rw [q14]
        push_cast
        linear_combination hr).symm
    rw [hkj]

  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [hsum, inv_mul_cancel_left₀ (by exact_mod_cast (NeZero.ne d) : (d : ℂ) ≠ 0)]

theorem q86 [NeZero d] (σ : ℂ →+* ℂ) :
    ∃ k : ℤ, IsCoprime k (d : ℤ) ∧ ∀ p : ℤ × ℤ, (D d p).map σ = D d (p.1, k * p.2) := by
  have h2d : (2 * d : ℕ) ≠ 0 := fun h => NeZero.ne d (by simpa using h)
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((2 * d : ℕ) : ℂ))) (2 * d) :=
    Complex.isPrimitiveRoot_exp (2 * d) h2d
  have he : Complex.exp (2 * Real.pi * Complex.I / ((2 * d : ℕ) : ℂ))
      = Complex.exp (Real.pi * Complex.I / d) := by
    congr 1
    have hd : ((d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
    field_simp [hd]
    push_cast
    ring
  have hinj : Function.Injective σ := RingHom.injective σ
  have hσprim : IsPrimitiveRoot (σ (Complex.exp (2 * Real.pi * Complex.I / ((2 * d : ℕ) : ℂ)))) (2 * d) :=
    (IsPrimitiveRoot.map_iff_of_injective (f := σ.toMonoidHom) hinj).mpr hprim
  obtain ⟨m, _, hm⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq_one hprim hσprim.pow_eq_one
  have hcop : Nat.Coprime m (2 * d) := by
    refine (hprim.pow_iff_coprime (Nat.pos_of_ne_zero h2d) m).mp ?_
    rw [hm]
    exact hσprim
  have h2m : ¬ 2 ∣ m := by
    intro h2m
    have hg : 2 ∣ Nat.gcd m (2 * d) := Nat.dvd_gcd h2m ⟨d, by ring⟩
    rw [show Nat.gcd m (2 * d) = 1 from hcop] at hg
    norm_num at hg
  have hneg1 : (-1 : ℂ) ^ m = -1 := by
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact absurd (by rw [ht]; exact ⟨t, by ring⟩) h2m
    · exact Odd.neg_one_pow ⟨t, ht⟩
  refine ⟨(m : ℤ), (Nat.Coprime.coprime_mul_left_right hcop).cast, ?_⟩
  intro p
  ext i j
  simp only [Matrix.map_apply, D]
  by_cases hc : (((i : ℕ) : ℤ) : ZMod d) = (((j : ℕ) : ℤ) : ZMod d) + (p.1 : ZMod d)
  · rw [if_pos hc, if_pos hc]
    have hw : Complex.exp (2 * Real.pi * Complex.I / d)
        = Complex.exp (2 * Real.pi * Complex.I / ((2 * d : ℕ) : ℂ)) ^ (2 : ℕ) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      have hd : ((d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
      field_simp [hd]
      push_cast
      ring
    have hx : σ (xi d) = xi d ^ ((m : ℕ) : ℤ) := by
      show σ (-Complex.exp (Real.pi * Complex.I / d))
        = (-Complex.exp (Real.pi * Complex.I / d)) ^ ((m : ℕ) : ℤ)
      rw [map_neg, ← he, ← hm]
      rw [show (-Complex.exp (2 * Real.pi * Complex.I / ((2 * d : ℕ) : ℂ))) ^ ((m : ℕ) : ℤ)
          = (-1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / ((2 * d : ℕ) : ℂ)) ^ m from by
        rw [neg_eq_neg_one_mul, mul_zpow, zpow_natCast, zpow_natCast, hneg1]]
      rw [neg_one_mul]
    have hw' : σ (omega d) = omega d ^ ((m : ℕ) : ℤ) := by
      show σ (Complex.exp (2 * Real.pi * Complex.I / d))
        = Complex.exp (2 * Real.pi * Complex.I / d) ^ ((m : ℕ) : ℤ)
      rw [hw, map_pow, ← hm, ← _root_.pow_mul, _root_.zpow_natCast, ← _root_.pow_mul,
        Nat.mul_comm m 2]
    rw [map_mul, map_zpow₀ σ (xi d) (p.1 * p.2), map_zpow₀ σ (omega d) (p.2 * ((j : ℕ) : ℤ)),
      hx, hw', ← _root_.zpow_mul, ← _root_.zpow_mul]
    congr 1
    · congr 1
      ring
    · congr 1
      ring
  · rw [if_neg hc, if_neg hc]
    exact map_zero σ

end SICLean
end
end

-- SICLean.CoreGalois
section
noncomputable section

open Matrix

namespace SICLean

private theorem q64 (d : ℕ) (n : ℤ) :
    Complex.normSq (xi d ^ n) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_zpow]
  have h : ‖xi d‖ = 1 := by
    simp [xi, Complex.norm_exp]
  rw [h]
  simp

theorem q80 (d r : ℕ) (σ : ℂ →+* ℂ) :
    σ (q6 d r : ℂ) = (q6 d r : ℂ) := by
  simp [q6, map_div₀]

theorem q81 {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) (hrd : r < d) :
    0 < q6 d r := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hrd' : (r : ℝ) < d := by exact_mod_cast hrd
  unfold q6
  exact div_pos (mul_pos hr' (sub_pos.mpr hrd')) (by nlinarith)

private theorem q82 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (p : ℤ × ℤ) : ov d Aᴴ p = star (ov d A (-p)) := by
  simp only [ov, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [q8, trace_mul_comm]

theorem q72 {d : ℕ} (σ : ℂ →+* ℂ) (k : ℤ)
    (hD : ∀ p : ℤ × ℤ, (D d p).map σ = D d (p.1, k * p.2))
    (A : Matrix (Fin d) (Fin d) ℂ) (p : ℤ × ℤ) :
    σ (ov d A p) = ov d (A.map σ) (p.1, k * p.2) := by
  simp only [ov, q8, AddMonoidHom.map_trace, Matrix.map_mul]
  rw [hD]
  congr 2
  simp

private theorem q30 {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    {p q : ℤ × ℤ} {z : ℂ} (h : D d q = z • D d p) :
    ov d A q = star z * ov d A p := by
  simp only [ov, h, conjTranspose_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]

private theorem q73 {d : ℕ} {k : ℤ} (hk : IsCoprime k (d : ℤ))
    (q : ℤ × ℤ) : ∃ p v : ℤ × ℤ,
      q = (p.1, k * p.2) + (d : ℤ) • v ∧
      (q0 d p → q0 d q) := by
  obtain ⟨a, b, hab⟩ := hk
  refine ⟨(q.1, a * q.2), (0, b * q.2), ?_, ?_⟩
  · apply Prod.ext
    · change q.1 = q.1 + (d : ℤ) * 0
      simp
    · change q.2 = k * (a * q.2) + (d : ℤ) * (b * q.2)
      calc
        q.2 = (a * k + b * (d : ℤ)) * q.2 := by rw [hab, one_mul]
        _ = k * (a * q.2) + (d : ℤ) * (b * q.2) := by ring
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    have heq : q.2 = k * (a * q.2) + (d : ℤ) * (b * q.2) := by
      calc
        q.2 = (a * k + b * (d : ℤ)) * q.2 := by rw [hab, one_mul]
        _ = _ := by ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right h₂ k) (dvd_mul_right _ _)

private theorem q74 [NeZero d]
    {A B : Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ p : Fin d × Fin d,
      ov d A (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ)) =
      ov d B (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ))) : A = B := by
  rw [q45 A, q45 B]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [h p]

theorem q34 {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (hrd : r < d) {G : Matrix (Fin d) (Fin d) ℂ} (hG : IsGhost d r G)
    {σ : ℂ →+* ℂ} (hσ : q35 d r G σ) :
    (G.map σ).IsHermitian ∧
    G.map σ * G.map σ = G.map σ ∧
    (G.map σ).trace = r ∧
    ∀ q : ℤ × ℤ, ¬ q0 d q →
      Complex.normSq (ov d (G.map σ) q) = q6 d r := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨k, hk, hD⟩ := q86 (d := d) σ
  let P := G.map σ
  have ht : P.trace = r := by
    change (G.map σ).trace = r
    rw [← AddMonoidHom.map_trace, hG.trace_eq, map_natCast]
  have hm (p : ℤ × ℤ) :
      σ (ov d G p) = ov d P (p.1, k * p.2) := q72 σ k hD G p
  have hcpos := q81 hd hr hrd
  have hconj (p : ℤ × ℤ) (hp : ¬ q0 d p) :
      ov d P (-(p.1, k * p.2)) = star (ov d P (p.1, k * p.2)) := by
    have hnonzero : σ (ov d G p) ≠ 0 := by
      intro hz
      have hh := hσ p hp
      rw [hz, Complex.normSq_zero] at hh
      linarith
    have hprod : σ (ov d G p) * σ (ov d G (-p)) = (q6 d r : ℂ) := by
      rw [← map_mul, hG.ov_mul_ov_neg p hp, q80]
    have hnorm : σ (ov d G p) * star (σ (ov d G p)) = (q6 d r : ℂ) := by
      change σ (ov d G p) * starRingEnd ℂ (σ (ov d G p)) = _
      rw [Complex.mul_conj, hσ p hp]
    have hh := mul_left_cancel₀ hnonzero (hprod.trans hnorm.symm)
    rw [hm p, hm (-p)] at hh
    simpa using hh
  have hmod (q : ℤ × ℤ) (hq : ¬ q0 d q) :
      Complex.normSq (ov d P q) = q6 d r := by
    obtain ⟨p, v, hqeq, hpq⟩ := q73 hk q
    have hp : ¬ q0 d p := fun hp => hq (hpq hp)
    have hphase : D d q =
        xi d ^ ((d : ℤ) * (p.1 * v.2 + v.1 * (k * p.2)) +
          (d : ℤ) ^ 2 * (v.1 * v.2)) • D d (p.1, k * p.2) := by
      rw [hqeq, q61]
    rw [q30 P hphase, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj,
      q64, one_mul, ← hm p]
    exact hσ p hp
  have hH : P.IsHermitian := by
    apply q74
    intro s
    let q : ℤ × ℤ := (((s.1 : ℕ) : ℤ), ((s.2 : ℕ) : ℤ))
    change ov d Pᴴ q = ov d P q
    by_cases hq : q0 d q
    · have hqzero : q = (0, 0) := by
        have h₁ : (s.1 : ℤ) = 0 := by
          have hlt : (s.1 : ℤ) < d := by exact_mod_cast s.1.isLt
          have hnn : (0 : ℤ) ≤ s.1 := by positivity
          exact Int.eq_zero_of_dvd_of_nonneg_of_lt hnn hlt hq.1
        have h₂ : (s.2 : ℤ) = 0 := by
          have hlt : (s.2 : ℤ) < d := by exact_mod_cast s.2.isLt
          have hnn : (0 : ℤ) ≤ s.2 := by positivity
          exact Int.eq_zero_of_dvd_of_nonneg_of_lt hnn hlt hq.2
        exact Prod.ext h₁ h₂
      simp [hqzero, ov, q98, trace_conjTranspose, ht]
    · obtain ⟨p, v, hqeq, hpq⟩ := q73 hk q
      have hp : ¬ q0 d p := fun hp => hq (hpq hp)
      have hphase : D d q =
          xi d ^ ((d : ℤ) * (p.1 * v.2 + v.1 * (k * p.2)) +
            (d : ℤ) ^ 2 * (v.1 * v.2)) • D d (p.1, k * p.2) := by
        rw [hqeq, q61]
      rw [q30 Pᴴ hphase, q30 P hphase,
        q82, hconj p hp, star_star]
  refine ⟨hH, ?_, ht, hmod⟩
  rw [← Matrix.map_mul, hG.idem]

end SICLean
end
end

-- SICLean.CoreRankOne
section
noncomputable section

open Matrix

namespace SICLean

end SICLean
end
end

-- SICLean.Main
section
noncomputable section
open Matrix OpenQuantumProblem23
namespace SICLean

end SICLean
end
end

-- SICLean.L2a.Defs
section
noncomputable section

open Matrix

namespace SICLean.L2a

abbrev Index (M : ℕ) := ZMod M × ZMod M

abbrev Values (M : ℕ) := Index M → ℂ

def valueAt {M : ℕ} (F : Values M) (i j : ℤ) : ℂ := F (i, j)

def epsilon (M : ℕ) : ℝ :=
  ((M : ℝ) - 1 + Real.sqrt (((M : ℝ) - 1) ^ 2 - 4)) / 2

def sqrtEpsilon (M : ℕ) : ℂ := (Real.sqrt (epsilon M) : ℂ)

def q2 (M : ℕ) : ℂ := sqrtEpsilon M + (sqrtEpsilon M)⁻¹

def convolutionScalar (M : ℕ) : ℂ := (Real.sqrt ((M : ℝ) - 3) : ℂ)

def e (M : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (M : ℂ))

def quadraticForm (i j : ℤ) : ℤ := i ^ 2 - i * j + j ^ 2

def gaussianLift (M : ℕ) (i j : ℤ) : ℂ := e M (quadraticForm i j)

def gaussian (M : ℕ) (h : Index M) : ℂ :=
  gaussianLift M h.1.val h.2.val

def theta (M : ℕ) (i j : ℤ) : ℂ :=
  (-1 : ℂ) ^ (i + j + i * j) *
    Complex.exp (Real.pi * Complex.I * (quadraticForm i j : ℂ) / (M : ℂ))

def toWH (i j : ℤ) : ℤ × ℤ := (-j, i)

def q26 (p : ℤ × ℤ) : ℤ × ℤ := (p.2, -p.1)

def convolution (M : ℕ) (F : Values M) (r s : ℤ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ i : Fin M, ∑ j : Fin M,
    valueAt F i j * valueAt F (r - i) (s - j) * gaussianLift M i j *
      e M (-(i : ℤ) * r + (j : ℤ) * (r - s))

def P (M : ℕ) (F : Values M) : Matrix (Fin M) (Fin M) ℂ :=
  (M : ℂ)⁻¹ • ∑ i : Fin M, ∑ j : Fin M,
    (theta M i j * valueAt F i j) • D M (toWH i j)

def q1 (M : ℕ) (F : Values M) : Matrix (Fin M) (Fin M) ℂ :=
  (q2 M)⁻¹ • (sqrtEpsilon M • (1 : Matrix (Fin M) (Fin M) ℂ) - P M F)

def q11 (M : ℕ) (F : Values M) (i j : ℤ) : ℂ :=
  -(theta M i j * valueAt F i j) / q2 M

end SICLean.L2a
end
end

-- SICLean.L2a.Inputs
section
noncomputable section

namespace SICLean.L2a

structure RWConvolutionInput (M : ℕ) (F : Values M) : Prop where
  origin : F 0 = sqrtEpsilon M ^ 3
  reflection : ∀ h : Index M, h ≠ 0 → F h * F (-h) = (gaussian M h)⁻¹
  convolution_eq : ∀ h : Index M,
    convolution M F h.1.val h.2.val =
      convolutionScalar M * F h + if h = 0 then (M : ℂ) else 0

structure RWUnitCircleInput (M : ℕ) (F : Values M) (τ : ℂ →+* ℂ) : Prop where
  norm_F : ∀ h : Index M, h ≠ 0 → ‖τ (F h)‖ = 1

end SICLean.L2a
end
end

-- SICLean.L2a.Algebra
section
noncomputable section

open Matrix

namespace SICLean.L2a

theorem q24 {M : ℕ} (hM : 4 ≤ M) : 1 < epsilon M := by
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hs := Real.sqrt_nonneg (((M : ℝ) - 1) ^ 2 - 4)
  unfold epsilon
  rw [one_lt_div (by norm_num : (0 : ℝ) < 2)]
  nlinarith

theorem q22 {M : ℕ} (hM : 4 ≤ M) :
    epsilon M ^ 2 - ((M : ℝ) - 1) * epsilon M + 1 = 0 := by
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hnng : (0 : ℝ) ≤ ((M : ℝ) - 1) ^ 2 - 4 := by nlinarith
  have hs := Real.sq_sqrt hnng
  unfold epsilon
  field_simp
  nlinarith

theorem q31 {M : ℕ} (hM : 4 ≤ M) : sqrtEpsilon M ≠ 0 := by
  have h1 : (0 : ℝ) < epsilon M := lt_trans (by norm_num) (q24 hM)
  intro h
  apply absurd (Real.sqrt_eq_zero'.mp (Complex.ofReal_eq_zero.mp h))
  exact (not_le.mpr h1)

theorem q54 {M : ℕ} (hM : 4 ≤ M) :
    sqrtEpsilon M - (sqrtEpsilon M)⁻¹ = convolutionScalar M := by
  have hε : (1 : ℝ) < epsilon M := q24 hM
  have hε0 : (0 : ℝ) < epsilon M := by linarith
  have hw2 : Real.sqrt (epsilon M) ^ 2 = epsilon M := Real.sq_sqrt (le_of_lt hε0)
  have hw1 : (1 : ℝ) ≤ Real.sqrt (epsilon M) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
  have h4 : Real.sqrt (epsilon M) ^ 4 = (epsilon M) ^ 2 := by
    rw [show ((4 : ℕ)) = 2 * 2 from rfl, pow_mul, hw2]
  have hwq : Real.sqrt (epsilon M) ^ 4 - ((M : ℝ) - 1) * Real.sqrt (epsilon M) ^ 2 + 1 = 0 := by
    rw [h4, hw2]
    exact q22 hM
  have key : (Real.sqrt (epsilon M) - (Real.sqrt (epsilon M))⁻¹) ^ 2 = ((M : ℝ) - 3) := by
    have hwpos : (0 : ℝ) < Real.sqrt (epsilon M) := by linarith
    field_simp
    nlinarith
  have hnn : (0 : ℝ) ≤ Real.sqrt (epsilon M) - (Real.sqrt (epsilon M))⁻¹ := by
    have hwpos : (0 : ℝ) < Real.sqrt (epsilon M) := by linarith
    by_contra hc
    push_neg at hc
    have h8 := mul_lt_mul_of_pos_right hc hwpos
    simp only [zero_mul] at h8
    rw [mul_comm, mul_sub, mul_inv_cancel₀ (ne_of_gt hwpos)] at h8
    nlinarith
  have hfin : Real.sqrt (((M : ℝ) - 3)) = Real.sqrt (epsilon M) - (Real.sqrt (epsilon M))⁻¹ :=
    (Real.sqrt_eq_iff_mul_self_eq (by nlinarith) hnn).mpr (by rw [← pow_two]; exact key.symm)
  have h2 : (Real.sqrt ((M : ℝ) - 3) : ℂ)
      = (Real.sqrt (epsilon M) : ℂ) - ((Real.sqrt (epsilon M) : ℝ) : ℂ)⁻¹ := by
    rw [hfin, Complex.ofReal_sub, Complex.ofReal_inv]
  simp only [sqrtEpsilon, convolutionScalar]
  exact h2.symm

theorem q65 {M : ℕ} (hM : 4 ≤ M) :
    sqrtEpsilon M ^ 3 = ((M : ℂ) - 1) * sqrtEpsilon M - (sqrtEpsilon M)⁻¹ := by
  have hν : sqrtEpsilon M ≠ 0 := q31 hM
  have hε0 : (0 : ℝ) < epsilon M := lt_trans (by norm_num) (q24 hM)
  have h2 : sqrtEpsilon M * sqrtEpsilon M = (epsilon M : ℂ) := by
    simp only [sqrtEpsilon]
    exact_mod_cast Real.mul_self_sqrt (le_of_lt hε0)
  have hq : epsilon M * epsilon M - ((M : ℝ) - 1) * epsilon M + 1 = 0 := by
    have h := q22 hM
    linear_combination h
  have hq2 : (epsilon M : ℂ) * (epsilon M : ℂ) - ((M : ℂ) - 1) * (epsilon M : ℂ) + 1 = 0 := by
    exact_mod_cast hq
  apply mul_right_cancel₀ hν
  have hν3 : sqrtEpsilon M ^ 3 * sqrtEpsilon M = sqrtEpsilon M ^ 4 := by
    rw [pow_succ, show ((4 : ℕ)) = 2 + 2 from rfl, pow_add, pow_two]
    ring
  have hq3 : sqrtEpsilon M ^ 4 - ((M : ℂ) - 1) * sqrtEpsilon M ^ 2 + 1 = 0 := by
    rw [show ((4 : ℕ)) = 2 + 2 from rfl, pow_add, pow_two, h2]
    exact hq2
  rw [hν3, sub_mul, mul_assoc, inv_mul_cancel₀ hν]
  linear_combination hq3

theorem q18 {M : ℕ} (hM : 4 ≤ M) :
    q2 M = (Real.sqrt ((M : ℝ) + 1) : ℂ) := by
  have hε : (1 : ℝ) < epsilon M := q24 hM
  have hε0 : (0 : ℝ) < epsilon M := by linarith
  have hw2 : Real.sqrt (epsilon M) ^ 2 = epsilon M := Real.sq_sqrt (le_of_lt hε0)
  have hw1 : (1 : ℝ) ≤ Real.sqrt (epsilon M) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)
  have h4 : Real.sqrt (epsilon M) ^ 4 = (epsilon M) ^ 2 := by
    rw [show ((4 : ℕ)) = 2 * 2 from rfl, pow_mul, hw2]
  have hq : epsilon M * epsilon M - ((M : ℝ) - 1) * epsilon M + 1 = 0 := by
    have h := q22 hM
    linear_combination h
  have key : (Real.sqrt (epsilon M) + (Real.sqrt (epsilon M))⁻¹) ^ 2 = ((M : ℝ) + 1) := by
    have hwpos : (0 : ℝ) < Real.sqrt (epsilon M) := by linarith
    field_simp
    nlinarith [hw2]
  have hnn : (0 : ℝ) ≤ Real.sqrt (epsilon M) + (Real.sqrt (epsilon M))⁻¹ := by
    have hwpos : (0 : ℝ) < Real.sqrt (epsilon M) := by linarith
    have := inv_nonneg.mpr (le_of_lt hwpos)
    linarith
  have hfin : Real.sqrt (((M : ℝ) + 1)) = Real.sqrt (epsilon M) + (Real.sqrt (epsilon M))⁻¹ :=
    (Real.sqrt_eq_iff_mul_self_eq (by nlinarith) hnn).mpr (by rw [← pow_two]; exact key.symm)
  have h2 : (Real.sqrt ((M : ℝ) + 1) : ℂ)
      = (Real.sqrt (epsilon M) : ℂ) + ((Real.sqrt (epsilon M) : ℝ) : ℂ)⁻¹ := by
    rw [hfin, Complex.ofReal_add, Complex.ofReal_inv]
  simp only [q2, sqrtEpsilon]
  exact h2.symm

theorem q32 {M : ℕ} (hM : 4 ≤ M) : q2 M ≠ 0 := by
  rw [q18 hM]
  intro h
  have h1 : Real.sqrt ((M : ℝ) + 1) = 0 := Complex.ofReal_eq_zero.mp h
  have h2 : ((M : ℝ) + 1) ≤ 0 := Real.sqrt_eq_zero'.mp h1
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  linarith

theorem q38 {M : ℕ} (hM : 4 ≤ M) (τ : ℂ →+* ℂ) :
    τ (q2 M) = (Real.sqrt ((M : ℝ) + 1) : ℂ) ∨
      τ (q2 M) = -(Real.sqrt ((M : ℝ) + 1) : ℂ) := by
  refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
  have hn : (0 : ℝ) ≤ ((M : ℝ) + 1) := by
    have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hsq : q2 M ^ 2 = ((M : ℂ) + 1) := by
    rw [q18 hM]
    exact_mod_cast Real.sq_sqrt hn
  rw [← map_pow τ _ 2, hsq, map_add, map_natCast, map_one]
  exact_mod_cast (Real.sq_sqrt hn).symm

theorem q20 (M : ℕ) (n : ℤ) : e M n = omega M ^ n := by
  rw [e, q71]

theorem q90 {M : ℕ} {n n' : ℤ} (h : ((M : ℕ) : ℤ) ∣ n - n') : e M n = e M n' := by
  by_cases hM : M = 0
  · subst hM
    have hn : n = n' := sub_eq_zero.mp (Int.zero_dvd.mp h)
    rw [hn]
  · rw [q20, q20]
    obtain ⟨q, hq⟩ := h
    have hn : n = n' + ((M : ℕ) : ℤ) * q := by linear_combination hq
    rw [hn, zpow_add₀ (q79 M), _root_.zpow_mul, zpow_natCast,
      q15 M hM, _root_.one_zpow, mul_one]

theorem q66 {M : ℕ} (hM : 4 ≤ M) (i j : ℤ) :
    gaussian M ((i : ZMod M), (j : ZMod M)) = gaussianLift M i j := by
  have hne : M ≠ 0 := by omega
  haveI : NeZero M := ⟨hne⟩
  have hA : ((M : ℕ) : ℤ) ∣ (((i : ZMod M).val : ℕ) : ℤ) - i := by
    have hv : (((i : ZMod M).val : ℕ) : ℤ) = i % ((M : ℕ) : ℤ) := ZMod.val_intCast i
    refine ⟨-(i / ((M : ℕ) : ℤ)), ?_⟩
    rw [hv]
    linarith [Int.emod_add_mul_ediv i ((M : ℕ) : ℤ)]
  have hB : ((M : ℕ) : ℤ) ∣ (((j : ZMod M).val : ℕ) : ℤ) - j := by
    have hv : (((j : ZMod M).val : ℕ) : ℤ) = j % ((M : ℕ) : ℤ) := ZMod.val_intCast j
    refine ⟨-(j / ((M : ℕ) : ℤ)), ?_⟩
    rw [hv]
    linarith [Int.emod_add_mul_ediv j ((M : ℕ) : ℤ)]
  have hdvd : ((M : ℕ) : ℤ) ∣ quadraticForm (((i : ZMod M).val : ℕ) : ℤ)
      (((j : ZMod M).val : ℕ) : ℤ) - quadraticForm i j := by
    have h1 : quadraticForm (((i : ZMod M).val : ℕ) : ℤ) (((j : ZMod M).val : ℕ) : ℤ)
        - quadraticForm i j
        = ((((i : ZMod M).val : ℕ) : ℤ) - i) * ((((i : ZMod M).val : ℕ) : ℤ) + i)
          - ((((i : ZMod M).val : ℕ) : ℤ) - i) * j
          - (((i : ZMod M).val : ℕ) : ℤ) * ((((j : ZMod M).val : ℕ) : ℤ) - j)
          + ((((j : ZMod M).val : ℕ) : ℤ) - j) * ((((j : ZMod M).val : ℕ) : ℤ) + j) := by
      unfold quadraticForm; ring
    rw [h1]
    exact dvd_add (dvd_sub
      (dvd_sub (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_left hA _))
      (dvd_mul_of_dvd_right hB _))
      (dvd_mul_of_dvd_left hB _)
  unfold gaussian gaussianLift
  exact q90 hdvd

theorem q12 {e e' : ℤ} (h : (2 : ℤ) ∣ e - e') :
    (-1 : ℂ) ^ e = (-1 : ℂ) ^ e' := by
  obtain ⟨n, hn⟩ := h
  have he : e = e' + 2 * n := by linear_combination hn
  have h2 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
  rw [he, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), _root_.zpow_mul, h2, _root_.one_zpow, mul_one]

theorem q91 (M : ℕ) (z : ℤ) :
    xi M ^ z = (-1 : ℂ) ^ z *
      Complex.exp (Real.pi * Complex.I * (z : ℂ) / (M : ℂ)) := by
  have hx : xi M = (-1 : ℂ) * Complex.exp (Real.pi * Complex.I / (M : ℂ)) := by
    rw [xi]
    ring
  have key : Complex.exp (Real.pi * Complex.I * (z : ℂ) / (M : ℂ))
      = Complex.exp (Real.pi * Complex.I / (M : ℂ)) ^ z := by
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  rw [hx, mul_zpow, key]

theorem q4 (M : ℕ) (i j : ℤ) :
    theta M i j = xi M ^ quadraticForm i j := by
  have h1 : (2 : ℤ) ∣ i - i * i := by
    obtain ⟨q, hq⟩ := Int.two_dvd_mul_add_one i
    exact ⟨-q + i, by linear_combination -hq⟩
  have h2 : (2 : ℤ) ∣ j - j * j := by
    obtain ⟨q, hq⟩ := Int.two_dvd_mul_add_one j
    exact ⟨-q + j, by linear_combination -hq⟩
  have hexp : (i + j + i * j) - quadraticForm i j
      = (i - i * i) + (j - j * j) + 2 * (i * j) := by
    unfold quadraticForm; ring
  have hpar : (2 : ℤ) ∣ (i + j + i * j) - quadraticForm i j := by
    rw [hexp]
    exact dvd_add (dvd_add h1 h2) (dvd_mul_right (2 : ℤ) (i * j))
  rw [theta, q91, q12 hpar]

theorem q99 (M : ℕ) (i j : ℤ) : theta M (-i) (-j) = theta M i j := by
  rw [q4, q4]
  congr 1
  unfold quadraticForm
  ring

theorem q101 (M : ℕ) (i j : ℤ) : theta M i j ^ 2 = gaussianLift M i j := by
  rw [q4, pow_two, ← zpow_add₀ (q3 M)]
  rw [show quadraticForm i j + quadraticForm i j = 2 * quadraticForm i j from by ring]
  rw [← q10, ← q20, gaussianLift]

theorem q62 {M : ℕ} (hM : 4 ≤ M) (i j : ℤ) :
    theta M i j ^ (2 * M) = 1 := by
  rw [q4, ← zpow_natCast (xi M ^ quadraticForm i j) (2 * M),
    ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, q41, _root_.one_zpow]

theorem q76 {M : ℕ} (hM : 4 ≤ M) (τ : ℂ →+* ℂ) (i j : ℤ) :
    ‖τ (theta M i j)‖ = 1 := by
  have hx : τ (theta M i j) ^ (2 * M) = 1 := by
    rw [← map_pow τ, q62 hM, map_one]
  have hn : ‖τ (theta M i j)‖ ^ (2 * M) = 1 := by
    rw [← Complex.norm_pow, hx]
    simp
  have hn0 : (2 * M : ℕ) ≠ 0 := by omega
  have key : ∀ a : ℝ, 0 ≤ a → a ^ (2 * M) = 1 → a = 1 := by
    intro a ha h
    rcases lt_trichotomy a 1 with h1 | h1 | h1
    · exfalso
      rcases lt_or_ge (0 : ℝ) a with h0 | h0
      · have hin : 1 < a⁻¹ := (one_lt_inv_iff₀).mpr ⟨h0, h1⟩
        have h2 := one_lt_pow₀ hin hn0
        rw [inv_pow, h] at h2
        norm_num at h2
      · have h0e : a = 0 := le_antisymm h0 ha
        rw [h0e, zero_pow hn0] at h
        norm_num at h
    · exact h1
    · have h2 := one_lt_pow₀ h1 hn0
      rw [h] at h2
      linarith
  exact key ‖τ (theta M i j)‖ (norm_nonneg _) hn

theorem q102 {M : ℕ} (hM : 4 ≤ M) :
    xi M ^ ((M : ℕ) : ℤ) = (-1 : ℂ) ^ (((M : ℕ) + 1 : ℕ) : ℤ) := by
  have hMn : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hkey : (M : ℂ) * (Real.pi * Complex.I / (M : ℂ)) = Real.pi * Complex.I := by
    field_simp
  have hexp : Complex.exp (Real.pi * Complex.I / (M : ℂ)) ^ (M : ℕ) = -1 := by
    rw [← Complex.exp_nat_mul, hkey, Complex.exp_pi_mul_I]
  have hR : (-1 : ℂ) ^ (((M + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ ((M : ℕ) : ℤ) * (-1 : ℂ) := by
    have hc : ((M + 1 : ℕ) : ℤ) = ((M : ℕ) : ℤ) + 1 := by omega
    rw [hc, zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  rw [zpow_natCast, xi, neg_pow, hexp, hR, zpow_natCast]

theorem q56 {M : ℕ} (hM : 4 ≤ M) (k : ℤ) :
    xi M ^ ((M : ℤ) * k) = (-1 : ℂ) ^ (((M : ℤ) + 1) * k) := by
  have hc : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by omega
  rw [_root_.zpow_mul, q102 hM, hc, ← _root_.zpow_mul]

theorem q67 {M : ℕ} (hM : 4 ≤ M) (i j a b : ℤ) :
    theta M (i + (M : ℤ) * a) (j + (M : ℤ) * b) =
      (-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a)) * theta M i j := by
  have hQ : quadraticForm (i + (M : ℤ) * a) (j + (M : ℤ) * b)
      = quadraticForm i j + (M : ℤ) * (2 * (i * a) - i * b - j * a + 2 * (j * b)
        + (M : ℤ) * quadraticForm a b) := by
    unfold quadraticForm; ring
  have hE : (-1 : ℂ) ^ (((M : ℤ) + 1) * (2 * (i * a) - i * b - j * a + 2 * (j * b)
        + (M : ℤ) * quadraticForm a b))
      = (-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a)) := by
    refine q12 ?_
    obtain ⟨t, hts⟩ := Int.two_dvd_mul_add_one M
    push_cast at hts
    refine ⟨((M : ℤ) + 1) * (i * a + j * b - i * b - j * a) + t * quadraticForm a b, ?_⟩
    unfold quadraticForm
    linear_combination (a * a - a * b + b * b) * hts
  rw [q4, q4, hQ, zpow_add₀ (q3 M),
    q56 hM, hE,
    mul_comm ((-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a)))]

theorem q27 {M : ℕ} (hM : 4 ≤ M) (i j a b : ℤ) :
    theta M (i + (M : ℤ) * a) (j + (M : ℤ) * b) •
        D M (toWH (i + (M : ℤ) * a) (j + (M : ℤ) * b)) =
      theta M i j • D M (toWH i j) := by
  have hto : toWH (i + (M : ℤ) * a) (j + (M : ℤ) * b)
      = toWH i j + (M : ℤ) • ((-b, a) : ℤ × ℤ) := by
    show (-(j + (M : ℤ) * b), i + (M : ℤ) * a)
        = ((-j + (M : ℤ) * (-b), i + (M : ℤ) * a) : ℤ × ℤ)
    rw [Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  have hE : xi M ^ ((M : ℤ) * ((toWH i j).1 * ((-b, a) : ℤ × ℤ).2
        + ((-b, a) : ℤ × ℤ).1 * (toWH i j).2)
        + (M : ℤ) ^ 2 * (((-b, a) : ℤ × ℤ).1 * ((-b, a) : ℤ × ℤ).2))
      = (-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a)) := by
    show xi M ^ ((M : ℤ) * (-j * a + -b * i) + (M : ℤ) ^ 2 * (-b * a))
      = (-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a))
    have hexp2 : (M : ℤ) * (-j * a + -b * i) + (M : ℤ) ^ 2 * (-b * a)
        = (M : ℤ) * (-j * a + -b * i + (M : ℤ) * (-b * a)) := by
      ring
    rw [hexp2, q56 hM]
    refine q12 ?_
    obtain ⟨t, hts⟩ := Int.two_dvd_mul_add_one M
    push_cast at hts
    refine ⟨-((M : ℤ) + 1) * (j * a + i * b) - t * (b * a), ?_⟩
    linear_combination (-(b * a)) * hts
  have hone : (-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a))
      * (-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a)) = 1 := by
    have h2 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
    rw [← _root_.zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      show ((M : ℤ) + 1) * (i * b + j * a) + ((M : ℤ) + 1) * (i * b + j * a)
        = 2 * (((M : ℤ) + 1) * (i * b + j * a)) from by ring,
      _root_.zpow_mul, h2, _root_.one_zpow]
  have hs : ((-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a)) * theta M i j)
      * (-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a)) = theta M i j := by
    have hrw : ((-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a)) * theta M i j)
        * (-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a))
        = ((-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a))
          * (-1 : ℂ) ^ (((M : ℤ) + 1) * (i * b + j * a))) * theta M i j := by
      ring
    rw [hrw, hone, one_mul]
  rw [hto, q61, smul_smul, q67 hM, hE, hs]

end SICLean.L2a
end
end

-- SICLean.L2a.Weyl
section
noncomputable section

open Matrix

namespace SICLean.L2a

def q21 (M : ℕ) (i j : ℤ) : Matrix (Fin M) (Fin M) ℂ :=
  theta M i j • D M (toWH i j)

def q5 (M : ℕ) (h : Index M) : Matrix (Fin M) (Fin M) ℂ :=
  q21 M h.1.val h.2.val

def q96 (M : ℕ) [NeZero M] : (Fin M × Fin M) ≃ Index M where
  toFun p := ((p.1 : ℕ), (p.2 : ℕ))
  invFun h := (q19 M h.1, q19 M h.2)
  left_inv p := by
    apply Prod.ext <;> apply q9 <;> apply q14
  right_inv h := by
    exact Prod.ext (q14 M h.1) (q14 M h.2)

theorem q57 {M : ℕ} [NeZero M] {A : Type*} [AddCommMonoid A]
    (f : Index M → A) :
    (∑ i : Fin M, ∑ j : Fin M, f ((i : ℕ), (j : ℕ))) = ∑ h : Index M, f h := by
  rw [← Fintype.sum_prod_type']
  exact (q96 M).sum_comp f

theorem q49 {M : ℕ} (hM : 4 ≤ M) (i j k l : ℤ)
    (hi : (i : ZMod M) = (k : ZMod M)) (hj : (j : ZMod M) = (l : ZMod M)) :
    q21 M i j = q21 M k l := by
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub k i M).mp hi.symm
  obtain ⟨b, hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub l j M).mp hj.symm
  have hi' : i = k + (M : ℤ) * a := by linear_combination ha
  have hj' : j = l + (M : ℤ) * b := by linear_combination hb
  rw [hi', hj']
  exact q27 hM k l a b

theorem q33 {M : ℕ} (hM : 4 ≤ M) (i j : ℤ) :
    q5 M ((i : ZMod M), (j : ZMod M)) = q21 M i j := by
  haveI : NeZero M := ⟨by omega⟩
  apply q49 hM <;> simp

theorem q87 (M : ℕ) : q21 M 0 0 = 1 := by
  simp [q21, q4, quadraticForm, toWH, q98]

theorem q58 (M : ℕ) : q5 M 0 = 1 := by
  simpa [q5] using q87 M

theorem q92 (M : ℕ) (i j r s : ℤ) :
    q21 M i j * q21 M (r - i) (s - j) =
      (gaussianLift M i j * e M (-i * r + j * (r - s))) • q21 M r s := by
  simp only [q21, Matrix.smul_mul, Matrix.mul_smul, q88, smul_smul]
  have ht : toWH i j + toWH (r - i) (s - j) = toWH r s := by
    ext <;> simp [toWH] <;> ring
  rw [ht]
  congr 1
  simp only [q4, gaussianLift, q20, q10,
    ← zpow_add₀ (q3 M)]
  congr 1
  dsimp [quadraticForm, toWH]
  ring

theorem q17 {M : ℕ} [NeZero M] (hM : 4 ≤ M) (F : Values M) :
    P M F = (M : ℂ)⁻¹ • ∑ h : Index M, F h • q5 M h := by
  rw [P, ← q57]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [q5, ZMod.val_cast_of_lt i.isLt, ZMod.val_cast_of_lt j.isLt,
    q21, valueAt, smul_smul, Int.cast_natCast, mul_comm]

theorem q13 {M : ℕ} (i j : ℤ) :
    q0 M (i, j) ↔ ((i : ZMod M), (j : ZMod M)) = 0 := by
  change (_ ∧ _) ↔ ((i : ZMod M), (j : ZMod M)) = (0, 0)
  simp only [q0, Prod.mk.injEq, Prod.fst_zero, Prod.snd_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem q68 {M : ℕ} (i j : ℤ) :
    q0 M (toWH i j) ↔ q0 M (i, j) := by
  simp only [q0, toWH, dvd_neg, and_comm]

def q7 (M : ℕ) (u r : Index M) : ℂ :=
  gaussianLift M u.1.val u.2.val *
    e M (-(u.1.val : ℤ) * r.1.val + (u.2.val : ℤ) * (r.1.val - r.2.val))

theorem q69 {M : ℕ} [NeZero M] (hM : 4 ≤ M) (u r : Index M) :
    q5 M u * q5 M (r - u) =
      q7 M u r • q5 M r := by
  have hr : r - u =
      ((((r.1.val : ℤ) - u.1.val : ℤ) : ZMod M),
        (((r.2.val : ℤ) - u.2.val : ℤ) : ZMod M)) := by
    ext <;> simp
  rw [hr, q33 hM]
  exact q92 M u.1.val u.2.val r.1.val r.2.val

theorem q42 {M : ℕ} [NeZero M] (F : Values M) (r : Index M) :
    convolution M F r.1.val r.2.val =
      (M : ℂ)⁻¹ * ∑ u : Index M, F u * F (r - u) * q7 M u r := by
  rcases r with ⟨r, s⟩
  rw [convolution, ← q57]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [valueAt, q7, ZMod.val_cast_of_lt i.isLt,
    ZMod.val_cast_of_lt j.isLt, mul_assoc]

theorem q77 {M : ℕ} [NeZero M] (hM : 4 ≤ M) (h : Index M) :
    (q5 M h).trace = if h = 0 then (M : ℂ) else 0 := by
  classical
  by_cases hh : h = 0
  · simp [hh, q58, Matrix.trace_one]
  · have hz : ¬ q0 M (toWH h.1.val h.2.val) := by
      rw [q68, q13]
      simpa using hh
    rw [q5, q21, Matrix.trace_smul, q89, if_neg hz, if_neg hh]
    simp

theorem q93 {M : ℕ} [NeZero M] (hM : 4 ≤ M)
    (h : Index M) (i j : ℤ) :
    ov M (q5 M h) (toWH i j) =
      if h = ((i : ZMod M), (j : ZMod M)) then theta M i j * (M : ℂ) else 0 := by
  classical
  by_cases hh : h = ((i : ZMod M), (j : ZMod M))
  · rw [hh, q33 hM]
    simp [ov, q21, Matrix.smul_mul, q48, Matrix.trace_smul,
      Matrix.trace_one]
  · have hz : ¬ q0 M (toWH h.1.val h.2.val + -(toWH i j)) := by
      intro hz
      apply hh
      have hz' := (q13 _ _).mp hz
      have h₁ := congrArg Prod.fst hz'
      have h₂ := congrArg Prod.snd hz'
      simp [toWH] at h₁ h₂
      apply Prod.ext <;> dsimp
      · linear_combination h₂
      · linear_combination -h₁
    rw [q5, q21, ov, Matrix.smul_mul, q8, q88,
      Matrix.trace_smul, Matrix.trace_smul, q89, if_neg hz, if_neg hh]
    simp

theorem q100 {M : ℕ} (hM : 4 ≤ M) (F : Values M) (i j : ℤ) :
    ov M (P M F) (toWH i j) = theta M i j * valueAt F i j := by
  classical
  haveI : NeZero M := ⟨by omega⟩
  have hn : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  rw [q17 hM]
  simp only [ov, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul]
  change (M : ℂ)⁻¹ * ∑ h : Index M, F h * ov M (q5 M h) (toWH i j) = _
  simp_rw [q93 hM]
  simp [mul_ite, Finset.sum_ite_eq', valueAt, hn, mul_comm, mul_left_comm, mul_assoc]

end SICLean.L2a
end
end

-- SICLean.L2a.Quadratic
section
noncomputable section

open Matrix

namespace SICLean.L2a

theorem q103 {M : ℕ} (hM : 4 ≤ M) {F : Values M}
    (hA : RWConvolutionInput M F) :
    P M F * P M F = convolutionScalar M • P M F + 1 := by
  classical
  haveI : NeZero M := ⟨by omega⟩
  have hn : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hprod : P M F * P M F =
      (M : ℂ)⁻¹ • ∑ r : Index M, (convolution M F r.1.val r.2.val) • q5 M r := by
    calc
      _ = (M : ℂ)⁻¹ • ((M : ℂ)⁻¹ • ∑ u : Index M, ∑ v : Index M,
          (F u * F v) • (q5 M u * q5 M v)) := by
        simp only [q17 hM, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.sum_mul, Matrix.mul_sum, Finset.smul_sum, smul_smul, mul_assoc]
        rw [Finset.sum_comm]
        simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = (M : ℂ)⁻¹ • ((M : ℂ)⁻¹ • ∑ u : Index M, ∑ r : Index M,
          (F u * F (r - u) * q7 M u r) • q5 M r) := by
        congr 1
        congr 1
        apply Finset.sum_congr rfl
        intro u _
        apply Fintype.sum_equiv (Equiv.addLeft u)
        intro v
        change (F u * F v) • (q5 M u * q5 M v) =
          (F u * F (u + v - u) * q7 M u (u + v)) • q5 M (u + v)
        have hm := q69 hM u (u + v)
        simp only [add_sub_cancel_left] at hm ⊢
        rw [hm, smul_smul]
      _ = (M : ℂ)⁻¹ • ∑ r : Index M,
          ((M : ℂ)⁻¹ * ∑ u : Index M, F u * F (r - u) * q7 M u r) •
            q5 M r := by
        rw [Finset.sum_comm]
        simp only [mul_smul, Finset.smul_sum, Finset.sum_smul]
      _ = _ := by simp_rw [q42]
  rw [hprod]
  simp_rw [hA.convolution_eq]
  rw [q17 hM]
  simp [add_smul, ite_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
    q58, hn, mul_comm, mul_left_comm, mul_assoc]

theorem q94 {M : ℕ} (hM : 4 ≤ M) {F : Values M}
    (hA : RWConvolutionInput M F) :
    (P M F - sqrtEpsilon M • (1 : Matrix (Fin M) (Fin M) ℂ)) *
      (P M F + (sqrtEpsilon M)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ)) = 0 := by
  have hν := q31 hM
  have hc := q54 hM
  have hprod := q103 hM hA
  calc
    _ = (P M F * P M F - convolutionScalar M • P M F) - 1 := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul]
      rw [← hc]
      simp only [sub_smul, mul_inv_cancel₀ hν, one_smul]
      match_scalars <;> simp [hν] <;> ring
    _ = 0 := by rw [hprod]; abel

theorem q104 {M : ℕ} (hM : 4 ≤ M) {F : Values M}
    (hA : RWConvolutionInput M F) : (P M F).trace = sqrtEpsilon M ^ 3 := by
  classical
  haveI : NeZero M := ⟨by omega⟩
  have hn : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  rw [q17 hM]
  simp only [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  simp_rw [q77 hM]
  simp [mul_ite, hA.origin, hn, mul_assoc, mul_comm, mul_left_comm]

end SICLean.L2a
end
end

-- SICLean.L2a.Ghost
section
noncomputable section

open Matrix

namespace SICLean.L2a

theorem q78 {M : ℕ} (hM : 4 ≤ M) :
    q2 M ^ 2 = (M : ℂ) + 1 := by
  rw [q18 hM]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (M : ℝ) + 1 by positivity)
  exact_mod_cast hs

theorem q59 {M : ℕ} (hM : 4 ≤ M) :
    q6 M 1 = ((M : ℝ) + 1)⁻¹ := by
  have hm : (4 : ℝ) ≤ M := by exact_mod_cast hM
  have hn : (M : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  simp only [q6, Nat.cast_one, one_mul]
  field_simp
  <;> ring

theorem q39 {M : ℕ} (hM : 4 ≤ M) {F : Values M}
    (hA : RWConvolutionInput M F) :
    q1 M F * q1 M F = q1 M F := by
  have hs := q32 hM
  have hq :
      (sqrtEpsilon M • (1 : Matrix (Fin M) (Fin M) ℂ) - P M F) *
          (sqrtEpsilon M • (1 : Matrix (Fin M) (Fin M) ℂ) - P M F) =
        q2 M • (sqrtEpsilon M • (1 : Matrix (Fin M) (Fin M) ℂ) - P M F) := by
    have he :
        (P M F - sqrtEpsilon M • (1 : Matrix (Fin M) (Fin M) ℂ)) *
            (P M F + (sqrtEpsilon M)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ)) =
          (sqrtEpsilon M • (1 : Matrix (Fin M) (Fin M) ℂ) - P M F) *
              (sqrtEpsilon M • (1 : Matrix (Fin M) (Fin M) ℂ) - P M F) -
            q2 M • (sqrtEpsilon M • (1 : Matrix (Fin M) (Fin M) ℂ) - P M F) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, q2]
      module
    rw [q94 hM hA] at he
    exact sub_eq_zero.mp he.symm
  simp only [q1, Matrix.smul_mul, Matrix.mul_smul, hq, smul_smul]
  simp [mul_assoc, hs]

theorem q50 {M : ℕ} (hM : 4 ≤ M) {F : Values M}
    (hA : RWConvolutionInput M F) : (q1 M F).trace = 1 := by
  have hs := q32 hM
  have ht : sqrtEpsilon M * (M : ℂ) - sqrtEpsilon M ^ 3 = q2 M := by
    rw [q65 hM, q2]
    ring
  simp only [q1, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, q104 hM hA]
  rw [ht, inv_mul_cancel₀ hs]

theorem q55 {M : ℕ} (hM : 4 ≤ M) {F : Values M}
    (hA : RWConvolutionInput M F) (i j : ℤ) (hij : ¬ q0 M (i, j)) :
    q11 M F i j * q11 M F (-i) (-j) = ((M : ℂ) + 1)⁻¹ := by
  have hh : ((i : ZMod M), (j : ZMod M)) ≠ 0 :=
    mt (q13 i j).mpr hij
  have hr := hA.reflection ((i : ZMod M), (j : ZMod M)) hh
  have hr' : valueAt F i j * valueAt F (-i) (-j) = (gaussianLift M i j)⁻¹ := by
    simpa only [valueAt, Prod.neg_mk, Int.cast_neg, q66 hM] using hr
  have hg : gaussianLift M i j ≠ 0 := Complex.exp_ne_zero _
  rw [q11, q11, q99]
  calc
    _ = (theta M i j ^ 2 * (valueAt F i j * valueAt F (-i) (-j))) /
        q2 M ^ 2 := by ring
    _ = _ := by rw [q101, hr', q78 hM, mul_inv_cancel₀ hg, one_div]

theorem q23 {M : ℕ} (hM : 4 ≤ M) {F : Values M}
    (hA : RWConvolutionInput M F) (p : ℤ × ℤ) (hp : ¬ q0 M p) :
    ov M (q1 M F) p = q11 M F (q26 p).1 (q26 p).2 := by
  haveI : NeZero M := ⟨by omega⟩
  have hpneg : ¬ q0 M (-p) := by simpa [q0] using hp
  have hov := q100 hM F (q26 p).1 (q26 p).2
  have hback : toWH (q26 p).1 (q26 p).2 = p := by simp [toWH, q26]
  rw [hback] at hov
  simp only [q1, ov, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  rw [q8, q89, if_neg hpneg]
  rw [← q8 p]
  change (q2 M)⁻¹ * (sqrtEpsilon M * 0 - ov M (P M F) p) = _
  rw [hov]
  simp [q11, div_eq_mul_inv, mul_comm]

theorem q40 {M : ℕ} (hM : 4 ≤ M) {F : Values M}
    (hA : RWConvolutionInput M F) (p : ℤ × ℤ) (hp : ¬ q0 M p) :
    ov M (q1 M F) p * ov M (q1 M F) (-p) =
      (q6 M 1 : ℂ) := by
  have hpneg : ¬ q0 M (-p) := by simpa [q0] using hp
  have hf : ¬ q0 M ((q26 p).1, (q26 p).2) := by
    simpa [q26, q0, and_comm] using hp
  rw [q23 hM hA p hp, q23 hM hA (-p) hpneg]
  change q11 M F (q26 p).1 (q26 p).2 *
      q11 M F (-(q26 p).1) (-(q26 p).2) = _
  rw [q55 hM hA _ _ hf, q59 hM]
  push_cast
  rfl

theorem q83 {M : ℕ} (hM : 4 ≤ M) {F : Values M}
    (hA : RWConvolutionInput M F) : IsGhost M 1 (q1 M F) := by
  exact ⟨q39 hM hA, by simpa using q50 hM hA,
    q40 hM hA⟩

end SICLean.L2a
end
end

-- SICLean.L2a.Main
section
noncomputable section

open OpenQuantumProblem23

namespace SICLean.L2a

theorem q46 {M : ℕ} (hM : 4 ≤ M) {F : Values M}
    {τ : ℂ →+* ℂ} (hB : RWUnitCircleInput M F τ)
    (i j : ℤ) (hij : ¬ q0 M (i, j)) :
    Complex.normSq (τ (q11 M F i j)) = q6 M 1 := by
  have hh : ((i : ZMod M), (j : ZMod M)) ≠ 0 :=
    mt (q13 i j).mpr hij
  have hF : ‖τ (valueAt F i j)‖ = 1 := hB.norm_F _ hh
  have hd : Complex.normSq (τ (q2 M)) = (M : ℝ) + 1 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (M : ℝ) + 1 by positivity)
    rcases q38 hM τ with h | h
    · rw [h, Complex.normSq_ofReal]
      nlinarith
    · rw [h, Complex.normSq_neg, Complex.normSq_ofReal]
      nlinarith
  rw [q11, map_div₀, map_neg, map_mul, Complex.normSq_div,
    Complex.normSq_neg, Complex.normSq_mul, hd]
  simp only [Complex.normSq_eq_norm_sq, q76 hM τ, hF, one_pow, one_mul,
    q59 hM, one_div]

theorem q51 {M : ℕ} (hM : 4 ≤ M) {F : Values M}
    (hA : RWConvolutionInput M F) {τ : ℂ →+* ℂ} (hB : RWUnitCircleInput M F τ) :
    q35 M 1 (q1 M F) τ := by
  intro p hp
  have hf : ¬ q0 M ((q26 p).1, (q26 p).2) := by
    simpa [q26, q0, and_comm] using hp
  rw [q23 hM hA p hp]
  exact q46 hM hB _ _ hf

end SICLean.L2a

namespace SICLean

open L2a

theorem q47 {M : ℕ} (hM : 4 ≤ M) {F : Values M}
    (hA : RWConvolutionInput M F) {τ : ℂ →+* ℂ} (hB : RWUnitCircleInput M F τ) :
    q63 M 1 := by
  exact ⟨q1 M F, q83 hM hA, τ, q51 hM hA hB⟩

end SICLean
end
end

open SICLean
open OMA.R_OpenQuantumProblem23_hasSICPOVM_64_R1

private theorem q75 (i : ℤ) :
    L2a.e 64 i = ZMod.stdAddChar (i : ZMod 64) := by
  rw [ZMod.stdAddChar_coe]
  rfl

private theorem q60 (i j : ℤ) :
    L2a.gaussianLift 64 i j =
    ZMod.stdAddChar ((i : ZMod 64)^2 - (i : ZMod 64)*(j : ZMod 64) + (j : ZMod 64)^2) := by
  rw [L2a.gaussianLift, q75]
  simp [L2a.quadraticForm]

private def residueIndex : ZMod 64 ≃ Fin 64 := (ZMod.finEquiv 64).toEquiv.symm

private theorem q28 (i : ZMod 64) : (residueIndex i).val = i.val := rfl

private theorem q84 (t : ZMod 64) : ((t.val : ℤ) : ZMod 64) = t := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem q53 (A : Matrix (Fin 64) (Fin 64) ℂ) :
    (A.submatrix residueIndex residueIndex).trace = A.trace :=
  residueIndex.sum_comp (fun i => A i i)

private theorem q70 (A : Matrix (Fin 64) (Fin 64) ℂ) (a b : ZMod 64) :
    Complex.normSq (∑ t, (A.submatrix residueIndex residueIndex) (t+a) t * ZMod.stdAddChar (b*t)) =
    Complex.normSq (ov 64 A ((a.val : ℤ),-(b.val : ℤ))) := by
  let z := star (xi 64 ^ ((a.val : ℤ) * -(b.val : ℤ)))
  have hz : Complex.normSq z = 1 := by
    unfold z
    rw [Complex.star_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq, norm_zpow]
    have hu : ‖xi 64‖ = 1 := by simp [xi, Complex.norm_exp]
    simp [hu]
  have chars (t : ZMod 64) :
      star (omega 64 ^ (-(b.val : ℤ) * (t.val : ℤ))) = ZMod.stdAddChar (b*t) := by
    rw [q71]
    change star (L2a.e 64 (-(b.val : ℤ) * (t.val : ℤ))) = _
    rw [q75]
    simp only [Int.cast_mul, Int.cast_neg, q84]
    rw [neg_mul, AddChar.map_neg_eq_inv]
    change star ((ZMod.toCircle (b*t) : ℂ)⁻¹) = _
    rw [star_inv₀]
    change (starRingEnd ℂ (ZMod.toCircle (b*t) : ℂ))⁻¹ = _
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv]
    rfl
  have hsum : ov 64 A ((a.val : ℤ),-(b.val : ℤ)) =
      z * ∑ t, (A.submatrix residueIndex residueIndex) (t+a) t * ZMod.stdAddChar (b*t) := by
    unfold ov
    rw [← q53, ← Matrix.submatrix_mul_equiv _ _ residueIndex residueIndex residueIndex]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    change (∑ i : ZMod 64, A (residueIndex i) (residueIndex t) * star (D 64 ((a.val : ℤ),-(b.val : ℤ)) (residueIndex i) (residueIndex t))) = _
    rw [Finset.sum_eq_single (t+a)]
    · have hD : D 64 ((a.val : ℤ),-(b.val : ℤ)) (residueIndex (t+a)) (residueIndex t) =
            xi 64 ^ ((a.val : ℤ) * -(b.val : ℤ)) *
              omega 64 ^ (-(b.val : ℤ) * (t.val : ℤ)) := by
        simp only [D, q28, q84, if_true]
      rw [hD, star_mul, chars]
      dsimp [z]
      ring
    · intro i _ hi
      have hD : D 64 ((a.val : ℤ),-(b.val : ℤ)) (residueIndex i) (residueIndex t) = 0 := by
        simp only [D, q28, q84, if_neg hi]
      rw [hD, star_zero, mul_zero]
    · simp
  rw [hsum, Complex.normSq_mul, hz, one_mul]

private theorem q52 (F : ZMod 64 → ZMod 64 → ℂ) (r s : ZMod 64) :
    L2a.convolution 64 (fun h => F h.1 h.2) r.val s.val =
      (64 : ℂ)⁻¹ * ∑ i : ZMod 64, ∑ j : ZMod 64, F i j * F (r-i) (s-j) *
        ZMod.stdAddChar (i^2-i*j+j^2) * ZMod.stdAddChar (-i*r+j*(r-s)) := by
  unfold L2a.convolution
  congr 1
  rw [← residueIndex.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← residueIndex.sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  simp only [L2a.valueAt, Function.comp_apply, q60, q75, Int.cast_neg,
    Int.cast_mul, Int.cast_sub, Int.cast_add, q28, q84]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_OpenQuantumProblem23_hasSICPOVM_64_R1.H2 := by
  classical
  intro F τ hzero hreflect hconv hcircle
  let f : L2a.Values 64 := fun h => F h.1 h.2
  have hA : L2a.RWConvolutionInput 64 f := by
    constructor
    · convert hzero using 1 <;> norm_num [f, L2a.sqrtEpsilon, L2a.epsilon]
    · rintro ⟨i,j⟩ hij
      simpa [f, L2a.gaussian, q60] using hreflect i j hij
    · rintro ⟨r,s⟩
      change L2a.convolution 64 f r.val s.val = _
      rw [show L2a.convolution 64 f r.val s.val = _ from q52 F r s]
      by_cases h : (r,s) = ((0,0) : ZMod 64 × ZMod 64)
      · have hz : (r,s) = (0 : L2a.Index 64) := h
        simpa only [L2a.convolutionScalar, Nat.cast_ofNat, show (64:ℝ)-3=61 by norm_num, f,
          if_pos h, if_pos hz] using hconv r s
      · have hz : (r,s) ≠ (0 : L2a.Index 64) := h
        simpa only [L2a.convolutionScalar, Nat.cast_ofNat, show (64:ℝ)-3=61 by norm_num, f,
          if_neg h, if_neg hz] using hconv r s
  have hB : L2a.RWUnitCircleInput 64 f τ := ⟨fun h hh => hcircle h.1 h.2 hh⟩
  obtain ⟨G, hG, θ, hθ⟩ := q47 (by decide : 4 ≤ 64) hA hB
  obtain ⟨hH, hP, ht, hflat⟩ := q34 (by decide : 2 ≤ 64)
    (by decide : 1 ≤ 1) (by decide : 1 < 64) hG hθ
  refine ⟨(G.map θ).submatrix residueIndex residueIndex, hH.submatrix _, ?_, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, hP]
  · rw [q53, ht, Nat.cast_one]
  intro a b hab
  rw [q70 (G.map θ) a b]
  have hn : ¬q0 64 ((a.val : ℤ), -(b.val : ℤ)) := by
    rintro ⟨ha,hb⟩
    apply hab
    have ha0 : a.val = 0 := by have := a.val_lt; omega
    have hb0 : b.val = 0 := by have := b.val_lt; omega
    exact Prod.ext (ZMod.val_injective 64 (by simpa using ha0))
      (ZMod.val_injective 64 (by simpa using hb0))
  convert hflat _ hn using 1 <;> norm_num [q6]
