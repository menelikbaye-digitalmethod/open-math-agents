import OMAStatements.S_mo_422996
import Mathlib

/-!
Proof for mo-422996: every element of SO(4) is R_xz R_yw R_xw R_yz R_xy R_zw.
Route: T = Lm p * Rm q for unit quaternions p, q (associate matrix of T has rank one, using
the complementary minor identities of SO(4)); Euler angles p = e^(ja) e^(kb) e^(ic) and
q = e^(ic) e^(kb) e^(ja); each factor Lm(e^(ua)) Rm(e^(ub)) is a commuting pair of plane rotations.
-/

namespace OMA.P422996

open Real Quaternion

theorem angle_of_unit {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) : ∃ θ : ℝ, cos θ = x ∧ sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg (x + 1), sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg (x - 1), sq_nonneg y]
  have hs : √(1 - x ^ 2) = |y| := by
    rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 y with hy | hy
  · refine ⟨arccos x, cos_arccos hx1 hx2, ?_⟩
    rw [sin_arccos, hs, abs_of_nonneg hy]
  · refine ⟨-arccos x, by rw [cos_neg, cos_arccos hx1 hx2], ?_⟩
    rw [sin_neg, sin_arccos, hs, abs_of_neg hy, neg_neg]

theorem angle_zero (A B : ℝ) : ∃ θ : ℝ, A * cos θ + B * sin θ = 0 := by
  by_cases h : A ^ 2 + B ^ 2 = 0
  · have hA : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    have hB : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
    exact ⟨0, by simp [hA, hB]⟩
  · have hpos : 0 < A ^ 2 + B ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    set r := √(A ^ 2 + B ^ 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
    have hr2 : r ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt hpos.le
    obtain ⟨θ, hc, hs⟩ := angle_of_unit (x := B / r) (y := -A / r) (by
      field_simp; linarith)
    refine ⟨θ, ?_⟩
    rw [hc, hs]; field_simp; ring

/-- A rank one 2 x 2 matrix of Frobenius norm one is an outer product of two unit vectors. -/
theorem rank_one_two {m00 m01 m10 m11 : ℝ} (hr : m00 * m11 = m01 * m10)
    (hn : m00 ^ 2 + m01 ^ 2 + m10 ^ 2 + m11 ^ 2 = 1) :
    ∃ a b : ℝ, m00 = cos a * cos b ∧ m01 = cos a * sin b ∧ m10 = sin a * cos b ∧
      m11 = sin a * sin b := by
  by_cases h : m00 ^ 2 + m10 ^ 2 = 0
  · have h0 : m00 = 0 := by nlinarith [sq_nonneg m00, sq_nonneg m10]
    have h1 : m10 = 0 := by nlinarith [sq_nonneg m00, sq_nonneg m10]
    obtain ⟨a, ha, hb⟩ := angle_of_unit (x := m01) (y := m11) (by rw [h0, h1] at hn; linarith)
    refine ⟨a, π / 2, ?_⟩
    simp [ha, hb, h0, h1]
  · have hpos : 0 < m00 ^ 2 + m10 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    set n := √(m00 ^ 2 + m10 ^ 2) with hn'
    have hn0 : 0 < n := Real.sqrt_pos.mpr hpos
    have hn2 : n ^ 2 = m00 ^ 2 + m10 ^ 2 := Real.sq_sqrt hpos.le
    obtain ⟨a, ha1, ha2⟩ := angle_of_unit (x := m00 / n) (y := m10 / n) (by
      field_simp; linarith)
    have key : (m00 * m01 + m10 * m11) ^ 2 = n ^ 2 * (m01 ^ 2 + m11 ^ 2) := by
      rw [hn2]; linear_combination (-(m00 * m11) + m01 * m10) * hr
    obtain ⟨b, hb1, hb2⟩ := angle_of_unit (x := n) (y := (m00 * m01 + m10 * m11) / n) (by
      field_simp; rw [key, hn2]; linear_combination (m00 ^ 2 + m10 ^ 2) * hn + (n ^ 2 + m00 ^ 2 + m10 ^ 2) * hn2)
    refine ⟨a, b, ?_, ?_, ?_, ?_⟩
    · rw [ha1, hb1]; field_simp
    · rw [ha1, hb2]; field_simp; rw [hn2]; linear_combination (-m10) * hr
    · rw [ha2, hb1]; field_simp
    · rw [ha2, hb2]; field_simp; rw [hn2]; linear_combination m00 * hr

noncomputable def ei (θ : ℝ) : ℍ[ℝ] := ⟨cos θ, sin θ, 0, 0⟩
noncomputable def ej (θ : ℝ) : ℍ[ℝ] := ⟨cos θ, 0, sin θ, 0⟩
noncomputable def ek (θ : ℝ) : ℍ[ℝ] := ⟨cos θ, 0, 0, sin θ⟩

theorem ei_re (θ : ℝ) : (ei θ).re = cos θ := rfl
theorem ei_imI (θ : ℝ) : (ei θ).imI = sin θ := rfl
theorem ei_imJ (θ : ℝ) : (ei θ).imJ = 0 := rfl
theorem ei_imK (θ : ℝ) : (ei θ).imK = 0 := rfl
theorem ej_re (θ : ℝ) : (ej θ).re = cos θ := rfl
theorem ej_imI (θ : ℝ) : (ej θ).imI = 0 := rfl
theorem ej_imJ (θ : ℝ) : (ej θ).imJ = sin θ := rfl
theorem ej_imK (θ : ℝ) : (ej θ).imK = 0 := rfl
theorem ek_re (θ : ℝ) : (ek θ).re = cos θ := rfl
theorem ek_imI (θ : ℝ) : (ek θ).imI = 0 := rfl
theorem ek_imJ (θ : ℝ) : (ek θ).imJ = 0 := rfl
theorem ek_imK (θ : ℝ) : (ek θ).imK = sin θ := rfl

/-- Euler angles for unit quaternions in the order j, k, i. -/
theorem euler_jki (p : ℍ[ℝ]) (hp : p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1) :
    ∃ a b c : ℝ, p = ej a * ek b * ei c := by
  obtain ⟨θ, hθ⟩ := angle_zero (p.re * p.imI - p.imJ * p.imK)
    ((p.re ^ 2 - p.imI ^ 2 + p.imJ ^ 2 - p.imK ^ 2) / 2)
  have hcs : cos (θ / 2) ^ 2 + sin (θ / 2) ^ 2 = 1 := by rw [add_comm]; exact sin_sq_add_cos_sq _
  have hc2 : cos θ = cos (θ / 2) ^ 2 - sin (θ / 2) ^ 2 := by
    have := cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this; linarith
  have hs2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    have := sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this; linarith
  generalize hC : cos (θ / 2) = C at hcs hc2 hs2
  generalize hS : sin (θ / 2) = S at hcs hc2 hs2
  obtain ⟨a, b, h00, h01, h10, h11⟩ := rank_one_two (m00 := p.re * C - p.imI * S)
    (m01 := p.imK * C - p.imJ * S) (m10 := p.imJ * C + p.imK * S) (m11 := p.re * S + p.imI * C)
    (by rw [hc2, hs2] at hθ; linear_combination hθ)
    (by linear_combination (C ^ 2 + S ^ 2) * hp + hcs)
  refine ⟨a, b, -(θ / 2), ?_⟩
  ext <;> simp [ei_re, ei_imI, ei_imJ, ei_imK, ej_re, ej_imI, ej_imJ, ej_imK, ek_re, ek_imI, ek_imJ, ek_imK, cos_neg, sin_neg, hS, hC]
  · linear_combination C * h00 + S * h11 - p.re * hcs
  · linear_combination -S * h00 + C * h11 - p.imI * hcs
  · linear_combination C * h10 - S * h01 - p.imJ * hcs
  · linear_combination C * h01 + S * h10 - p.imK * hcs

/-- Euler angles for unit quaternions in the order i, k, j. -/
theorem euler_ikj (q : ℍ[ℝ]) (hq : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) :
    ∃ a b c : ℝ, q = ei c * ek b * ej a := by
  obtain ⟨a, b, c, h⟩ := euler_jki (star q) (by simpa using hq)
  refine ⟨-a, -b, -c, ?_⟩
  have : q = star (ej a * ek b * ei c) := by rw [← h, star_star]
  rw [this]
  ext <;> simp [ei_re, ei_imI, ei_imJ, ei_imK, ej_re, ej_imI, ej_imJ, ej_imK, ek_re, ek_imI, ek_imJ, ek_imK, star_mul] <;> ring


open OMA.S_mo_422996 Matrix

/-- Matrix of left multiplication by p in the basis 1, i, j, k. -/
def Lm (p : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p.re, -p.imI, -p.imJ, -p.imK; p.imI, p.re, -p.imK, p.imJ; p.imJ, p.imK, p.re, -p.imI;
    p.imK, -p.imJ, p.imI, p.re]

/-- Matrix of right multiplication by q in the basis 1, i, j, k. -/
def Rm (q : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![q.re, -q.imI, -q.imJ, -q.imK; q.imI, q.re, q.imK, -q.imJ; q.imJ, -q.imK, q.re, q.imI;
    q.imK, q.imJ, -q.imI, q.re]

theorem Lm_mul (p q : ℍ[ℝ]) : Lm (p * q) = Lm p * Lm q := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Lm, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem Rm_mul (p q : ℍ[ℝ]) : Rm (p * q) = Rm q * Rm p := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Rm, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem LR_comm (p q : ℍ[ℝ]) (X : Matrix (Fin 4) (Fin 4) ℝ) : Lm p * (Rm q * X) = Rm q * (Lm p * X) := by
  have h : Lm p * Rm q = Rm q * Lm p := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Lm, Rm, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]

theorem pair_j (a b : ℝ) : Lm (ej a) * Rm (ej b) = rot 0 2 (a + b) * rot 1 3 (b - a) := by
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [Lm, Rm, rot, Matrix.mul_apply, Fin.sum_univ_four, ei_re, ei_imI, ei_imJ, ei_imK, ej_re, ej_imI, ej_imJ, ej_imK, ek_re, ek_imI, ek_imJ, ek_imK, cos_add, sin_add, cos_sub, sin_sub] <;> ring

theorem pair_k (a b : ℝ) : Lm (ek a) * Rm (ek b) = rot 0 3 (a + b) * rot 1 2 (a - b) := by
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [Lm, Rm, rot, Matrix.mul_apply, Fin.sum_univ_four, ei_re, ei_imI, ei_imJ, ei_imK, ej_re, ej_imI, ej_imJ, ej_imK, ek_re, ek_imI, ek_imJ, ek_imK, cos_add, sin_add, cos_sub, sin_sub] <;> ring

theorem pair_i (a b : ℝ) : Lm (ei a) * Rm (ei b) = rot 0 1 (a + b) * rot 2 3 (a - b) := by
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [Lm, Rm, rot, Matrix.mul_apply, Fin.sum_univ_four, ei_re, ei_imI, ei_imJ, ei_imK, ej_re, ej_imI, ej_imJ, ej_imK, ek_re, ek_imI, ek_imJ, ek_imK, cos_add, sin_add, cos_sub, sin_sub] <;> ring

theorem six_of_quat (p q : ℍ[ℝ]) (hp : p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1)
    (hq : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) :
    ∃ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ,
      Lm p * Rm q = rot 0 2 t₁ * rot 1 3 t₂ * rot 0 3 t₃ * rot 1 2 t₄ * rot 0 1 t₅ * rot 2 3 t₆ := by
  obtain ⟨a1, a2, a3, rfl⟩ := euler_jki p hp
  obtain ⟨b1, b2, b3, rfl⟩ := euler_ikj q hq
  refine ⟨a1 + b1, b1 - a1, a2 + b2, a2 - b2, a3 + b3, a3 - b3, ?_⟩
  have pj : ∀ X, Lm (ej a1) * (Rm (ej b1) * X) = rot 0 2 (a1 + b1) * (rot 1 3 (b1 - a1) * X) := by
    intro X; rw [← Matrix.mul_assoc, pair_j, Matrix.mul_assoc]
  have pk : ∀ X, Lm (ek a2) * (Rm (ek b2) * X) = rot 0 3 (a2 + b2) * (rot 1 2 (a2 - b2) * X) := by
    intro X; rw [← Matrix.mul_assoc, pair_k, Matrix.mul_assoc]
  rw [Lm_mul, Lm_mul, Rm_mul, Rm_mul]
  simp only [Matrix.mul_assoc]
  rw [LR_comm (ei a3) (ej b1), LR_comm (ek a2) (ej b1), LR_comm (ei a3) (ek b2), pair_i, pk, pj]

/-- The associate matrix: for T = Lm p * Rm q it is the outer product of p and q. -/
noncomputable def Phi (T : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4, -(T 0 1)/4 + (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4, (T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4, (T 3 0)/4 - (T 0 3)/4 + (T 1 2)/4 - (T 2 1)/4;
    -(T 0 1)/4 - (T 2 3)/4 + (T 3 2)/4 + (T 1 0)/4, -(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 - (T 1 1)/4, (T 3 0)/4 + (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4, -(T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 - (T 2 0)/4;
    -(T 3 1)/4 - (T 0 2)/4 + (T 1 3)/4 + (T 2 0)/4, -(T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4, -(T 0 0)/4 - (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4, (T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4;
    (T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 + (T 2 1)/4, -(T 3 1)/4 + (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4, -(T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 - (T 1 0)/4, -(T 0 0)/4 + (T 2 2)/4 - (T 3 3)/4 + (T 1 1)/4]

theorem rank_one_ext (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ r r' s s' : Fin 4, r < r' → s < s' → M r s * M r' s' = M r s' * M r' s) :
    ∀ r s r' s', M r s * M r' s' = M r s' * M r' s := by
  intro r s r' s'
  rcases lt_trichotomy r r' with h1 | rfl | h1 <;> rcases lt_trichotomy s s' with h2 | rfl | h2
  · exact h r r' s s' h1 h2
  · ring
  · linarith [h r r' s' s h1 h2]
  · ring
  · ring
  · ring
  · linarith [h r' r s s' h1 h2]
  · ring
  · linarith [h r' r s' s h1 h2]

theorem rank_of_36 (M : Matrix (Fin 4) (Fin 4) ℝ)
    (m0101 : M 0 0 * M 1 1 = M 0 1 * M 1 0)
    (m0102 : M 0 0 * M 1 2 = M 0 2 * M 1 0)
    (m0103 : M 0 0 * M 1 3 = M 0 3 * M 1 0)
    (m0112 : M 0 1 * M 1 2 = M 0 2 * M 1 1)
    (m0113 : M 0 1 * M 1 3 = M 0 3 * M 1 1)
    (m0123 : M 0 2 * M 1 3 = M 0 3 * M 1 2)
    (m0201 : M 0 0 * M 2 1 = M 0 1 * M 2 0)
    (m0202 : M 0 0 * M 2 2 = M 0 2 * M 2 0)
    (m0203 : M 0 0 * M 2 3 = M 0 3 * M 2 0)
    (m0212 : M 0 1 * M 2 2 = M 0 2 * M 2 1)
    (m0213 : M 0 1 * M 2 3 = M 0 3 * M 2 1)
    (m0223 : M 0 2 * M 2 3 = M 0 3 * M 2 2)
    (m0301 : M 0 0 * M 3 1 = M 0 1 * M 3 0)
    (m0302 : M 0 0 * M 3 2 = M 0 2 * M 3 0)
    (m0303 : M 0 0 * M 3 3 = M 0 3 * M 3 0)
    (m0312 : M 0 1 * M 3 2 = M 0 2 * M 3 1)
    (m0313 : M 0 1 * M 3 3 = M 0 3 * M 3 1)
    (m0323 : M 0 2 * M 3 3 = M 0 3 * M 3 2)
    (m1201 : M 1 0 * M 2 1 = M 1 1 * M 2 0)
    (m1202 : M 1 0 * M 2 2 = M 1 2 * M 2 0)
    (m1203 : M 1 0 * M 2 3 = M 1 3 * M 2 0)
    (m1212 : M 1 1 * M 2 2 = M 1 2 * M 2 1)
    (m1213 : M 1 1 * M 2 3 = M 1 3 * M 2 1)
    (m1223 : M 1 2 * M 2 3 = M 1 3 * M 2 2)
    (m1301 : M 1 0 * M 3 1 = M 1 1 * M 3 0)
    (m1302 : M 1 0 * M 3 2 = M 1 2 * M 3 0)
    (m1303 : M 1 0 * M 3 3 = M 1 3 * M 3 0)
    (m1312 : M 1 1 * M 3 2 = M 1 2 * M 3 1)
    (m1313 : M 1 1 * M 3 3 = M 1 3 * M 3 1)
    (m1323 : M 1 2 * M 3 3 = M 1 3 * M 3 2)
    (m2301 : M 2 0 * M 3 1 = M 2 1 * M 3 0)
    (m2302 : M 2 0 * M 3 2 = M 2 2 * M 3 0)
    (m2303 : M 2 0 * M 3 3 = M 2 3 * M 3 0)
    (m2312 : M 2 1 * M 3 2 = M 2 2 * M 3 1)
    (m2313 : M 2 1 * M 3 3 = M 2 3 * M 3 1)
    (m2323 : M 2 2 * M 3 3 = M 2 3 * M 3 2)
    : ∀ r r' s s' : Fin 4, r < r' → s < s' → M r s * M r' s' = M r s' * M r' s := by
  intro r r' s s' hr hs
  fin_cases r <;> fin_cases r' <;> fin_cases s <;> fin_cases s' <;>
    first | exact absurd hr (by decide) | exact absurd hs (by decide) | skip
  · exact m0101
  · exact m0102
  · exact m0103
  · exact m0112
  · exact m0113
  · exact m0123
  · exact m0201
  · exact m0202
  · exact m0203
  · exact m0212
  · exact m0213
  · exact m0223
  · exact m0301
  · exact m0302
  · exact m0303
  · exact m0312
  · exact m0313
  · exact m0323
  · exact m1201
  · exact m1202
  · exact m1203
  · exact m1212
  · exact m1213
  · exact m1223
  · exact m1301
  · exact m1302
  · exact m1303
  · exact m1312
  · exact m1313
  · exact m1323
  · exact m2301
  · exact m2302
  · exact m2303
  · exact m2312
  · exact m2313
  · exact m2323

abbrev C0 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ((T 2 2)*(T 3 1)*(T 1 3) - (T 2 2)*(T 3 3)*(T 1 1) - (T 2 3)*(T 3 1)*(T 1 2) + (T 2 3)*(T 3 2)*(T 1 1) - (T 3 2)*(T 1 3)*(T 2 1) + (T 3 3)*(T 1 2)*(T 2 1))
abbrev C1 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := (-(T 2 2)*(T 3 0)*(T 1 3) + (T 2 2)*(T 3 3)*(T 1 0) + (T 2 3)*(T 3 0)*(T 1 2) - (T 2 3)*(T 3 2)*(T 1 0) + (T 3 2)*(T 1 3)*(T 2 0) - (T 3 3)*(T 1 2)*(T 2 0))
abbrev C2 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := (-(T 2 2)*(T 3 0)*(T 1 1) + (T 2 2)*(T 3 1)*(T 1 0) + (T 3 0)*(T 1 2)*(T 2 1) - (T 3 1)*(T 1 2)*(T 2 0) - (T 3 2)*(T 1 0)*(T 2 1) + (T 3 2)*(T 1 1)*(T 2 0))
abbrev C3 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := (-(T 2 3)*(T 3 0)*(T 1 1) + (T 2 3)*(T 3 1)*(T 1 0) + (T 3 0)*(T 1 3)*(T 2 1) - (T 3 1)*(T 1 3)*(T 2 0) - (T 3 3)*(T 1 0)*(T 2 1) + (T 3 3)*(T 1 1)*(T 2 0))
abbrev C4 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ((T 2 3)*(T 3 0)*(T 1 1) - (T 2 3)*(T 3 1)*(T 1 0) - (T 3 0)*(T 1 3)*(T 2 1) + (T 3 1)*(T 1 3)*(T 2 0) + (T 3 3)*(T 1 0)*(T 2 1) - (T 3 3)*(T 1 1)*(T 2 0))
abbrev C5 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ((T 0 1)*(T 2 2)*(T 3 3) - (T 0 1)*(T 2 3)*(T 3 2) - (T 2 2)*(T 3 1)*(T 0 3) + (T 2 3)*(T 3 1)*(T 0 2) + (T 3 2)*(T 0 3)*(T 2 1) - (T 3 3)*(T 0 2)*(T 2 1))
abbrev C6 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ((T 0 1)*(T 3 2)*(T 1 3) - (T 0 1)*(T 3 3)*(T 1 2) - (T 3 1)*(T 0 2)*(T 1 3) + (T 3 1)*(T 0 3)*(T 1 2) - (T 3 2)*(T 0 3)*(T 1 1) + (T 3 3)*(T 0 2)*(T 1 1))
abbrev C7 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := (-(T 0 1)*(T 2 2)*(T 1 3) + (T 0 1)*(T 2 3)*(T 1 2) + (T 2 2)*(T 0 3)*(T 1 1) - (T 2 3)*(T 0 2)*(T 1 1) + (T 0 2)*(T 1 3)*(T 2 1) - (T 0 3)*(T 1 2)*(T 2 1))
abbrev C8 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := (-(T 0 0)*(T 2 2)*(T 3 3) + (T 0 0)*(T 2 3)*(T 3 2) + (T 2 2)*(T 3 0)*(T 0 3) - (T 2 3)*(T 3 0)*(T 0 2) - (T 3 2)*(T 0 3)*(T 2 0) + (T 3 3)*(T 0 2)*(T 2 0))
abbrev C9 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := (-(T 0 0)*(T 3 2)*(T 1 3) + (T 0 0)*(T 3 3)*(T 1 2) + (T 3 0)*(T 0 2)*(T 1 3) - (T 3 0)*(T 0 3)*(T 1 2) + (T 3 2)*(T 0 3)*(T 1 0) - (T 3 3)*(T 0 2)*(T 1 0))
abbrev C10 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ((T 0 0)*(T 2 2)*(T 1 3) - (T 0 0)*(T 2 3)*(T 1 2) - (T 2 2)*(T 0 3)*(T 1 0) + (T 2 3)*(T 0 2)*(T 1 0) - (T 0 2)*(T 1 3)*(T 2 0) + (T 0 3)*(T 1 2)*(T 2 0))
abbrev C11 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := (-(T 0 0)*(T 2 3)*(T 3 1) + (T 0 0)*(T 3 3)*(T 2 1) + (T 0 1)*(T 2 3)*(T 3 0) - (T 0 1)*(T 3 3)*(T 2 0) - (T 3 0)*(T 0 3)*(T 2 1) + (T 3 1)*(T 0 3)*(T 2 0))
abbrev C12 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ((T 0 0)*(T 3 1)*(T 1 3) - (T 0 0)*(T 3 3)*(T 1 1) - (T 0 1)*(T 3 0)*(T 1 3) + (T 0 1)*(T 3 3)*(T 1 0) + (T 3 0)*(T 0 3)*(T 1 1) - (T 3 1)*(T 0 3)*(T 1 0))
abbrev C13 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ((T 0 0)*(T 2 3)*(T 1 1) - (T 0 0)*(T 1 3)*(T 2 1) - (T 0 1)*(T 2 3)*(T 1 0) + (T 0 1)*(T 1 3)*(T 2 0) + (T 0 3)*(T 1 0)*(T 2 1) - (T 0 3)*(T 1 1)*(T 2 0))
abbrev C14 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ((T 2 2)*(T 3 0)*(T 1 1) - (T 2 2)*(T 3 1)*(T 1 0) - (T 3 0)*(T 1 2)*(T 2 1) + (T 3 1)*(T 1 2)*(T 2 0) + (T 3 2)*(T 1 0)*(T 2 1) - (T 3 2)*(T 1 1)*(T 2 0))
abbrev C15 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ((T 0 0)*(T 2 2)*(T 3 1) - (T 0 0)*(T 3 2)*(T 2 1) - (T 0 1)*(T 2 2)*(T 3 0) + (T 0 1)*(T 3 2)*(T 2 0) + (T 3 0)*(T 0 2)*(T 2 1) - (T 3 1)*(T 0 2)*(T 2 0))
abbrev C16 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := (-(T 0 0)*(T 3 1)*(T 1 2) + (T 0 0)*(T 3 2)*(T 1 1) + (T 0 1)*(T 3 0)*(T 1 2) - (T 0 1)*(T 3 2)*(T 1 0) - (T 3 0)*(T 0 2)*(T 1 1) + (T 3 1)*(T 0 2)*(T 1 0))
abbrev C17 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := (-(T 0 0)*(T 2 2)*(T 1 1) + (T 0 0)*(T 1 2)*(T 2 1) + (T 0 1)*(T 2 2)*(T 1 0) - (T 0 1)*(T 1 2)*(T 2 0) - (T 0 2)*(T 1 0)*(T 2 1) + (T 0 2)*(T 1 1)*(T 2 0))
abbrev C18 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ((T 2 2)*(T 3 0)*(T 1 3) - (T 2 2)*(T 3 3)*(T 1 0) - (T 2 3)*(T 3 0)*(T 1 2) + (T 2 3)*(T 3 2)*(T 1 0) - (T 3 2)*(T 1 3)*(T 2 0) + (T 3 3)*(T 1 2)*(T 2 0))
theorem so4_phi (T : Matrix (Fin 4) (Fin 4) ℝ) (h1 : T * Tᵀ = 1) (h2 : Tᵀ * T = 1)
    (hd : T.det = 1) :
    (∀ r s r' s', Phi T r s * Phi T r' s' = Phi T r s' * Phi T r' s) ∧
      ∑ r, ∑ s, Phi T r s ^ 2 = 1 := by
  have hO00 : (T 0 0)^2 + (T 0 1)^2 + (T 0 2)^2 + (T 0 3)^2 = 1 := by
    have := congrFun (congrFun h1 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hP00 : (T 0 0)^2 + (T 3 0)^2 + (T 1 0)^2 + (T 2 0)^2 = 1 := by
    have := congrFun (congrFun h2 0) 0; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hO01 : (T 0 0)*(T 1 0) + (T 0 1)*(T 1 1) + (T 0 2)*(T 1 2) + (T 0 3)*(T 1 3) = 0 := by
    have := congrFun (congrFun h1 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hP01 : (T 0 0)*(T 0 1) + (T 3 0)*(T 3 1) + (T 1 0)*(T 1 1) + (T 2 0)*(T 2 1) = 0 := by
    have := congrFun (congrFun h2 0) 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hO02 : (T 0 0)*(T 2 0) + (T 0 1)*(T 2 1) + (T 2 2)*(T 0 2) + (T 2 3)*(T 0 3) = 0 := by
    have := congrFun (congrFun h1 0) 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hP02 : (T 0 0)*(T 0 2) + (T 2 2)*(T 2 0) + (T 3 0)*(T 3 2) + (T 1 0)*(T 1 2) = 0 := by
    have := congrFun (congrFun h2 0) 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hO03 : (T 0 0)*(T 3 0) + (T 0 1)*(T 3 1) + (T 3 2)*(T 0 2) + (T 3 3)*(T 0 3) = 0 := by
    have := congrFun (congrFun h1 0) 3; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hP03 : (T 0 0)*(T 0 3) + (T 2 3)*(T 2 0) + (T 3 0)*(T 3 3) + (T 1 0)*(T 1 3) = 0 := by
    have := congrFun (congrFun h2 0) 3; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hO11 : (T 1 0)^2 + (T 1 1)^2 + (T 1 2)^2 + (T 1 3)^2 = 1 := by
    have := congrFun (congrFun h1 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hP11 : (T 0 1)^2 + (T 3 1)^2 + (T 1 1)^2 + (T 2 1)^2 = 1 := by
    have := congrFun (congrFun h2 1) 1; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hO12 : (T 2 2)*(T 1 2) + (T 2 3)*(T 1 3) + (T 1 0)*(T 2 0) + (T 1 1)*(T 2 1) = 0 := by
    have := congrFun (congrFun h1 1) 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hP12 : (T 0 1)*(T 0 2) + (T 2 2)*(T 2 1) + (T 3 1)*(T 3 2) + (T 1 1)*(T 1 2) = 0 := by
    have := congrFun (congrFun h2 1) 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hO13 : (T 3 0)*(T 1 0) + (T 3 1)*(T 1 1) + (T 3 2)*(T 1 2) + (T 3 3)*(T 1 3) = 0 := by
    have := congrFun (congrFun h1 1) 3; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hP13 : (T 0 1)*(T 0 3) + (T 2 3)*(T 2 1) + (T 3 1)*(T 3 3) + (T 1 1)*(T 1 3) = 0 := by
    have := congrFun (congrFun h2 1) 3; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hO22 : (T 2 2)^2 + (T 2 3)^2 + (T 2 0)^2 + (T 2 1)^2 = 1 := by
    have := congrFun (congrFun h1 2) 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hP22 : (T 2 2)^2 + (T 3 2)^2 + (T 0 2)^2 + (T 1 2)^2 = 1 := by
    have := congrFun (congrFun h2 2) 2; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hO23 : (T 2 2)*(T 3 2) + (T 2 3)*(T 3 3) + (T 3 0)*(T 2 0) + (T 3 1)*(T 2 1) = 0 := by
    have := congrFun (congrFun h1 2) 3; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hP23 : (T 2 2)*(T 2 3) + (T 3 2)*(T 3 3) + (T 0 2)*(T 0 3) + (T 1 2)*(T 1 3) = 0 := by
    have := congrFun (congrFun h2 2) 3; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hO33 : (T 3 0)^2 + (T 3 1)^2 + (T 3 2)^2 + (T 3 3)^2 = 1 := by
    have := congrFun (congrFun h1 3) 3; simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    linear_combination this
  have hdet : -(T 0 0)*(T 2 2)*(T 3 1)*(T 1 3) + (T 0 0)*(T 2 2)*(T 3 3)*(T 1 1) + (T 0 0)*(T 2 3)*(T 3 1)*(T 1 2) - (T 0 0)*(T 2 3)*(T 3 2)*(T 1 1) + (T 0 0)*(T 3 2)*(T 1 3)*(T 2 1) - (T 0 0)*(T 3 3)*(T 1 2)*(T 2 1) + (T 0 1)*(T 2 2)*(T 3 0)*(T 1 3) - (T 0 1)*(T 2 2)*(T 3 3)*(T 1 0) - (T 0 1)*(T 2 3)*(T 3 0)*(T 1 2) + (T 0 1)*(T 2 3)*(T 3 2)*(T 1 0) - (T 0 1)*(T 3 2)*(T 1 3)*(T 2 0) + (T 0 1)*(T 3 3)*(T 1 2)*(T 2 0) - (T 2 2)*(T 3 0)*(T 0 3)*(T 1 1) + (T 2 2)*(T 3 1)*(T 0 3)*(T 1 0) + (T 2 3)*(T 3 0)*(T 0 2)*(T 1 1) - (T 2 3)*(T 3 1)*(T 0 2)*(T 1 0) - (T 3 0)*(T 0 2)*(T 1 3)*(T 2 1) + (T 3 0)*(T 0 3)*(T 1 2)*(T 2 1) + (T 3 1)*(T 0 2)*(T 1 3)*(T 2 0) - (T 3 1)*(T 0 3)*(T 1 2)*(T 2 0) - (T 3 2)*(T 0 3)*(T 1 0)*(T 2 1) + (T 3 2)*(T 0 3)*(T 1 1)*(T 2 0) + (T 3 3)*(T 0 2)*(T 1 0)*(T 2 1) - (T 3 3)*(T 0 2)*(T 1 1)*(T 2 0) = 1 := by
    rw [← hd, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
    ring
  have hc00 : -(T 2 2)*(T 3 1)*(T 1 3) + (T 2 2)*(T 3 3)*(T 1 1) + (T 2 3)*(T 3 1)*(T 1 2) - (T 2 3)*(T 3 2)*(T 1 1) + (T 3 2)*(T 1 3)*(T 2 1) - (T 3 3)*(T 1 2)*(T 2 1) = (T 0 0) := by
    linear_combination ((T 0 0)) * hdet + (C0 T) * hO00 + (C5 T) * hO01 + (C6 T) * hO02 + (C7 T) * hO03
  have hc01 : -(T 0 1)*(T 2 2)*(T 3 3) + (T 0 1)*(T 2 3)*(T 3 2) + (T 2 2)*(T 3 1)*(T 0 3) - (T 2 3)*(T 3 1)*(T 0 2) - (T 3 2)*(T 0 3)*(T 2 1) + (T 3 3)*(T 0 2)*(T 2 1) = (T 1 0) := by
    linear_combination ((T 1 0)) * hdet + (C0 T) * hO01 + (C5 T) * hO11 + (C6 T) * hO12 + (C7 T) * hO13
  have hc02 : -(T 0 1)*(T 3 2)*(T 1 3) + (T 0 1)*(T 3 3)*(T 1 2) + (T 3 1)*(T 0 2)*(T 1 3) - (T 3 1)*(T 0 3)*(T 1 2) + (T 3 2)*(T 0 3)*(T 1 1) - (T 3 3)*(T 0 2)*(T 1 1) = (T 2 0) := by
    linear_combination ((T 2 0)) * hdet + (C0 T) * hO02 + (C5 T) * hO12 + (C6 T) * hO22 + (C7 T) * hO23
  have hc03 : (T 0 1)*(T 2 2)*(T 1 3) - (T 0 1)*(T 2 3)*(T 1 2) - (T 2 2)*(T 0 3)*(T 1 1) + (T 2 3)*(T 0 2)*(T 1 1) - (T 0 2)*(T 1 3)*(T 2 1) + (T 0 3)*(T 1 2)*(T 2 1) = (T 3 0) := by
    linear_combination ((T 3 0)) * hdet + (C0 T) * hO03 + (C5 T) * hO13 + (C6 T) * hO23 + (C7 T) * hO33
  have hc10 : (T 2 2)*(T 3 0)*(T 1 3) - (T 2 2)*(T 3 3)*(T 1 0) - (T 2 3)*(T 3 0)*(T 1 2) + (T 2 3)*(T 3 2)*(T 1 0) - (T 3 2)*(T 1 3)*(T 2 0) + (T 3 3)*(T 1 2)*(T 2 0) = (T 0 1) := by
    linear_combination ((T 0 1)) * hdet + (C1 T) * hO00 + (C8 T) * hO01 + (C9 T) * hO02 + (C10 T) * hO03
  have hc11 : (T 0 0)*(T 2 2)*(T 3 3) - (T 0 0)*(T 2 3)*(T 3 2) - (T 2 2)*(T 3 0)*(T 0 3) + (T 2 3)*(T 3 0)*(T 0 2) + (T 3 2)*(T 0 3)*(T 2 0) - (T 3 3)*(T 0 2)*(T 2 0) = (T 1 1) := by
    linear_combination ((T 1 1)) * hdet + (C1 T) * hO01 + (C8 T) * hO11 + (C9 T) * hO12 + (C10 T) * hO13
  have hc12 : (T 0 0)*(T 3 2)*(T 1 3) - (T 0 0)*(T 3 3)*(T 1 2) - (T 3 0)*(T 0 2)*(T 1 3) + (T 3 0)*(T 0 3)*(T 1 2) - (T 3 2)*(T 0 3)*(T 1 0) + (T 3 3)*(T 0 2)*(T 1 0) = (T 2 1) := by
    linear_combination ((T 2 1)) * hdet + (C1 T) * hO02 + (C8 T) * hO12 + (C9 T) * hO22 + (C10 T) * hO23
  have hc13 : -(T 0 0)*(T 2 2)*(T 1 3) + (T 0 0)*(T 2 3)*(T 1 2) + (T 2 2)*(T 0 3)*(T 1 0) - (T 2 3)*(T 0 2)*(T 1 0) + (T 0 2)*(T 1 3)*(T 2 0) - (T 0 3)*(T 1 2)*(T 2 0) = (T 3 1) := by
    linear_combination ((T 3 1)) * hdet + (C1 T) * hO03 + (C8 T) * hO13 + (C9 T) * hO23 + (C10 T) * hO33
  have hc20 : (T 2 3)*(T 3 0)*(T 1 1) - (T 2 3)*(T 3 1)*(T 1 0) - (T 3 0)*(T 1 3)*(T 2 1) + (T 3 1)*(T 1 3)*(T 2 0) + (T 3 3)*(T 1 0)*(T 2 1) - (T 3 3)*(T 1 1)*(T 2 0) = (T 0 2) := by
    linear_combination ((T 0 2)) * hdet + (C3 T) * hO00 + (C11 T) * hO01 + (C12 T) * hO02 + (C13 T) * hO03
  have hc21 : (T 0 0)*(T 2 3)*(T 3 1) - (T 0 0)*(T 3 3)*(T 2 1) - (T 0 1)*(T 2 3)*(T 3 0) + (T 0 1)*(T 3 3)*(T 2 0) + (T 3 0)*(T 0 3)*(T 2 1) - (T 3 1)*(T 0 3)*(T 2 0) = (T 1 2) := by
    linear_combination ((T 1 2)) * hdet + (C3 T) * hO01 + (C11 T) * hO11 + (C12 T) * hO12 + (C13 T) * hO13
  have hc22 : -(T 0 0)*(T 3 1)*(T 1 3) + (T 0 0)*(T 3 3)*(T 1 1) + (T 0 1)*(T 3 0)*(T 1 3) - (T 0 1)*(T 3 3)*(T 1 0) - (T 3 0)*(T 0 3)*(T 1 1) + (T 3 1)*(T 0 3)*(T 1 0) = (T 2 2) := by
    linear_combination ((T 2 2)) * hdet + (C3 T) * hO02 + (C11 T) * hO12 + (C12 T) * hO22 + (C13 T) * hO23
  have hc23 : -(T 0 0)*(T 2 3)*(T 1 1) + (T 0 0)*(T 1 3)*(T 2 1) + (T 0 1)*(T 2 3)*(T 1 0) - (T 0 1)*(T 1 3)*(T 2 0) - (T 0 3)*(T 1 0)*(T 2 1) + (T 0 3)*(T 1 1)*(T 2 0) = (T 3 2) := by
    linear_combination ((T 3 2)) * hdet + (C3 T) * hO03 + (C11 T) * hO13 + (C12 T) * hO23 + (C13 T) * hO33
  have hc30 : -(T 2 2)*(T 3 0)*(T 1 1) + (T 2 2)*(T 3 1)*(T 1 0) + (T 3 0)*(T 1 2)*(T 2 1) - (T 3 1)*(T 1 2)*(T 2 0) - (T 3 2)*(T 1 0)*(T 2 1) + (T 3 2)*(T 1 1)*(T 2 0) = (T 0 3) := by
    linear_combination ((T 0 3)) * hdet + (C14 T) * hO00 + (C15 T) * hO01 + (C16 T) * hO02 + (C17 T) * hO03
  have hc31 : -(T 0 0)*(T 2 2)*(T 3 1) + (T 0 0)*(T 3 2)*(T 2 1) + (T 0 1)*(T 2 2)*(T 3 0) - (T 0 1)*(T 3 2)*(T 2 0) - (T 3 0)*(T 0 2)*(T 2 1) + (T 3 1)*(T 0 2)*(T 2 0) = (T 1 3) := by
    linear_combination ((T 1 3)) * hdet + (C14 T) * hO01 + (C15 T) * hO11 + (C16 T) * hO12 + (C17 T) * hO13
  have hc32 : (T 0 0)*(T 3 1)*(T 1 2) - (T 0 0)*(T 3 2)*(T 1 1) - (T 0 1)*(T 3 0)*(T 1 2) + (T 0 1)*(T 3 2)*(T 1 0) + (T 3 0)*(T 0 2)*(T 1 1) - (T 3 1)*(T 0 2)*(T 1 0) = (T 2 3) := by
    linear_combination ((T 2 3)) * hdet + (C14 T) * hO02 + (C15 T) * hO12 + (C16 T) * hO22 + (C17 T) * hO23
  have hc33 : (T 0 0)*(T 2 2)*(T 1 1) - (T 0 0)*(T 1 2)*(T 2 1) - (T 0 1)*(T 2 2)*(T 1 0) + (T 0 1)*(T 1 2)*(T 2 0) + (T 0 2)*(T 1 0)*(T 2 1) - (T 0 2)*(T 1 1)*(T 2 0) = (T 3 3) := by
    linear_combination ((T 3 3)) * hdet + (C14 T) * hO03 + (C15 T) * hO13 + (C16 T) * hO23 + (C17 T) * hO33
  have hJ0101 : (T 0 0)*(T 1 1) - (T 0 1)*(T 1 0) = (T 2 2)*(T 3 3) - (T 2 3)*(T 3 2) := by
    linear_combination (-(T 1 1)) * hc00 + (C0 T) * hc11 + ((T 1 0)) * hc10 + (C18 T) * hc01 + ((T 2 2)*(T 3 3) - (T 2 3)*(T 3 2)) * hdet
  have hJ0102 : (T 0 0)*(T 1 2) - (T 0 2)*(T 1 0) = (T 2 3)*(T 3 1) - (T 3 3)*(T 2 1) := by
    linear_combination (-(T 1 2)) * hc00 + (C0 T) * hc21 + ((T 1 0)) * hc20 + (C4 T) * hc01 + ((T 2 3)*(T 3 1) - (T 3 3)*(T 2 1)) * hdet
  have hJ0103 : (T 0 0)*(T 1 3) - (T 0 3)*(T 1 0) = -(T 2 2)*(T 3 1) + (T 3 2)*(T 2 1) := by
    linear_combination (-(T 1 3)) * hc00 + (C0 T) * hc31 + ((T 1 0)) * hc30 + (C2 T) * hc01 + (-(T 2 2)*(T 3 1) + (T 3 2)*(T 2 1)) * hdet
  have hJ0112 : (T 0 1)*(T 1 2) - (T 0 2)*(T 1 1) = -(T 2 3)*(T 3 0) + (T 3 3)*(T 2 0) := by
    linear_combination (-(T 1 2)) * hc10 + (C1 T) * hc21 + ((T 1 1)) * hc20 + (C4 T) * hc11 + (-(T 2 3)*(T 3 0) + (T 3 3)*(T 2 0)) * hdet
  have hJ0113 : (T 0 1)*(T 1 3) - (T 0 3)*(T 1 1) = (T 2 2)*(T 3 0) - (T 3 2)*(T 2 0) := by
    linear_combination (-(T 1 3)) * hc10 + (C1 T) * hc31 + ((T 1 1)) * hc30 + (C2 T) * hc11 + ((T 2 2)*(T 3 0) - (T 3 2)*(T 2 0)) * hdet
  have hJ0123 : (T 0 2)*(T 1 3) - (T 0 3)*(T 1 2) = -(T 3 0)*(T 2 1) + (T 3 1)*(T 2 0) := by
    linear_combination (-(T 1 3)) * hc20 + (C3 T) * hc31 + ((T 1 2)) * hc30 + (C2 T) * hc21 + (-(T 3 0)*(T 2 1) + (T 3 1)*(T 2 0)) * hdet
  have hJ0201 : (T 0 0)*(T 2 1) - (T 0 1)*(T 2 0) = (T 3 2)*(T 1 3) - (T 3 3)*(T 1 2) := by
    linear_combination (-(T 2 1)) * hc00 + (C0 T) * hc12 + ((T 2 0)) * hc10 + (C18 T) * hc02 + ((T 3 2)*(T 1 3) - (T 3 3)*(T 1 2)) * hdet
  have hJ0202 : (T 0 0)*(T 2 2) - (T 0 2)*(T 2 0) = -(T 3 1)*(T 1 3) + (T 3 3)*(T 1 1) := by
    linear_combination (-(T 2 2)) * hc00 + (C0 T) * hc22 + ((T 2 0)) * hc20 + (C4 T) * hc02 + (-(T 3 1)*(T 1 3) + (T 3 3)*(T 1 1)) * hdet
  have hJ0203 : (T 0 0)*(T 2 3) - (T 0 3)*(T 2 0) = (T 3 1)*(T 1 2) - (T 3 2)*(T 1 1) := by
    linear_combination (-(T 2 3)) * hc00 + (C0 T) * hc32 + ((T 2 0)) * hc30 + (C2 T) * hc02 + ((T 3 1)*(T 1 2) - (T 3 2)*(T 1 1)) * hdet
  have hJ0212 : (T 0 1)*(T 2 2) - (T 0 2)*(T 2 1) = (T 3 0)*(T 1 3) - (T 3 3)*(T 1 0) := by
    linear_combination (-(T 2 2)) * hc10 + (C1 T) * hc22 + ((T 2 1)) * hc20 + (C4 T) * hc12 + ((T 3 0)*(T 1 3) - (T 3 3)*(T 1 0)) * hdet
  have hJ0213 : (T 0 1)*(T 2 3) - (T 0 3)*(T 2 1) = -(T 3 0)*(T 1 2) + (T 3 2)*(T 1 0) := by
    linear_combination (-(T 2 3)) * hc10 + (C1 T) * hc32 + ((T 2 1)) * hc30 + (C2 T) * hc12 + (-(T 3 0)*(T 1 2) + (T 3 2)*(T 1 0)) * hdet
  have hJ0223 : -(T 2 2)*(T 0 3) + (T 2 3)*(T 0 2) = (T 3 0)*(T 1 1) - (T 3 1)*(T 1 0) := by
    linear_combination (-(T 2 3)) * hc20 + (C3 T) * hc32 + ((T 2 2)) * hc30 + (C2 T) * hc22 + ((T 3 0)*(T 1 1) - (T 3 1)*(T 1 0)) * hdet
  have hJ0301 : (T 0 0)*(T 3 1) - (T 0 1)*(T 3 0) = -(T 2 2)*(T 1 3) + (T 2 3)*(T 1 2) := by
    linear_combination (-(T 3 1)) * hc00 + (C0 T) * hc13 + ((T 3 0)) * hc10 + (C18 T) * hc03 + (-(T 2 2)*(T 1 3) + (T 2 3)*(T 1 2)) * hdet
  have hJ0302 : (T 0 0)*(T 3 2) - (T 3 0)*(T 0 2) = -(T 2 3)*(T 1 1) + (T 1 3)*(T 2 1) := by
    linear_combination (-(T 3 2)) * hc00 + (C0 T) * hc23 + ((T 3 0)) * hc20 + (C4 T) * hc03 + (-(T 2 3)*(T 1 1) + (T 1 3)*(T 2 1)) * hdet
  have hJ0303 : (T 0 0)*(T 3 3) - (T 3 0)*(T 0 3) = (T 2 2)*(T 1 1) - (T 1 2)*(T 2 1) := by
    linear_combination (-(T 3 3)) * hc00 + (C0 T) * hc33 + ((T 3 0)) * hc30 + (C2 T) * hc03 + ((T 2 2)*(T 1 1) - (T 1 2)*(T 2 1)) * hdet
  have hJ0312 : (T 0 1)*(T 3 2) - (T 3 1)*(T 0 2) = (T 2 3)*(T 1 0) - (T 1 3)*(T 2 0) := by
    linear_combination (-(T 3 2)) * hc10 + (C1 T) * hc23 + ((T 3 1)) * hc20 + (C4 T) * hc13 + ((T 2 3)*(T 1 0) - (T 1 3)*(T 2 0)) * hdet
  have hJ0313 : (T 0 1)*(T 3 3) - (T 3 1)*(T 0 3) = -(T 2 2)*(T 1 0) + (T 1 2)*(T 2 0) := by
    linear_combination (-(T 3 3)) * hc10 + (C1 T) * hc33 + ((T 3 1)) * hc30 + (C2 T) * hc13 + (-(T 2 2)*(T 1 0) + (T 1 2)*(T 2 0)) * hdet
  have hJ0323 : -(T 3 2)*(T 0 3) + (T 3 3)*(T 0 2) = (T 1 0)*(T 2 1) - (T 1 1)*(T 2 0) := by
    linear_combination (-(T 3 3)) * hc20 + (C3 T) * hc33 + ((T 3 2)) * hc30 + (C2 T) * hc23 + ((T 1 0)*(T 2 1) - (T 1 1)*(T 2 0)) * hdet
  have m0101 : Phi T 0 0 * Phi T 1 1 = Phi T 0 1 * Phi T 1 0 := by
    show ((T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) * (-(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 - (T 1 1)/4) = (-(T 0 1)/4 + (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) * (-(T 0 1)/4 - (T 2 3)/4 + (T 3 2)/4 + (T 1 0)/4)
    linear_combination (-1/16) * hP00 + (-1/16) * hP11 + (1/16) * hO22 + (1/16) * hO33 + (-1/8) * hJ0101
  have m0102 : Phi T 0 0 * Phi T 1 2 = Phi T 0 2 * Phi T 1 0 := by
    show ((T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) * ((T 3 0)/4 + (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) = ((T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) * (-(T 0 1)/4 - (T 2 3)/4 + (T 3 2)/4 + (T 1 0)/4)
    linear_combination (1/16) * hO03 + (1/16) * hP03 + (-1/16) * hO12 + (-1/16) * hP12 + (-1/16) * hJ0102 + (-1/16) * hJ0113 + (-1/16) * hJ0201 + (-1/16) * hJ0223
  have m0103 : Phi T 0 0 * Phi T 1 3 = Phi T 0 3 * Phi T 1 0 := by
    show ((T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) * (-(T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 - (T 2 0)/4) = ((T 3 0)/4 - (T 0 3)/4 + (T 1 2)/4 - (T 2 1)/4) * (-(T 0 1)/4 - (T 2 3)/4 + (T 3 2)/4 + (T 1 0)/4)
    linear_combination (-1/16) * hO02 + (-1/16) * hP02 + (-1/16) * hO13 + (-1/16) * hP13 + (-1/16) * hJ0103 + (1/16) * hJ0112 + (-1/16) * hJ0301 + (-1/16) * hJ0323
  have m0112 : Phi T 0 1 * Phi T 1 2 = Phi T 0 2 * Phi T 1 1 := by
    show (-(T 0 1)/4 + (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) * ((T 3 0)/4 + (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) = ((T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) * (-(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 - (T 1 1)/4)
    linear_combination (1/16) * hO02 + (-1/16) * hP02 + (1/16) * hO13 + (-1/16) * hP13 + (-1/16) * hJ0103 + (1/16) * hJ0112 + (1/16) * hJ0301 + (1/16) * hJ0323
  have m0113 : Phi T 0 1 * Phi T 1 3 = Phi T 0 3 * Phi T 1 1 := by
    show (-(T 0 1)/4 + (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) * (-(T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 - (T 2 0)/4) = ((T 3 0)/4 - (T 0 3)/4 + (T 1 2)/4 - (T 2 1)/4) * (-(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 - (T 1 1)/4)
    linear_combination (1/16) * hO03 + (-1/16) * hP03 + (-1/16) * hO12 + (1/16) * hP12 + (1/16) * hJ0102 + (1/16) * hJ0113 + (-1/16) * hJ0201 + (-1/16) * hJ0223
  have m0123 : Phi T 0 2 * Phi T 1 3 = Phi T 0 3 * Phi T 1 2 := by
    show ((T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) * (-(T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 - (T 2 0)/4) = ((T 3 0)/4 - (T 0 3)/4 + (T 1 2)/4 - (T 2 1)/4) * ((T 3 0)/4 + (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4)
    linear_combination (1/16) * hO00 + (-1/16) * hP00 + (1/16) * hO11 + (-1/16) * hP11 + (1/8) * hJ0123
  have m0201 : Phi T 0 0 * Phi T 2 1 = Phi T 0 1 * Phi T 2 0 := by
    show ((T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) * (-(T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) = (-(T 0 1)/4 + (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) * (-(T 3 1)/4 - (T 0 2)/4 + (T 1 3)/4 + (T 2 0)/4)
    linear_combination (-1/16) * hO03 + (-1/16) * hP03 + (-1/16) * hO12 + (-1/16) * hP12 + (-1/16) * hJ0102 + (1/16) * hJ0113 + (-1/16) * hJ0201 + (1/16) * hJ0223
  have m0202 : Phi T 0 0 * Phi T 2 2 = Phi T 0 2 * Phi T 2 0 := by
    show ((T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) * (-(T 0 0)/4 - (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) = ((T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) * (-(T 3 1)/4 - (T 0 2)/4 + (T 1 3)/4 + (T 2 0)/4)
    linear_combination (-1/16) * hP00 + (1/16) * hO11 + (-1/16) * hP22 + (1/16) * hO33 + (-1/8) * hJ0202
  have m0203 : Phi T 0 0 * Phi T 2 3 = Phi T 0 3 * Phi T 2 0 := by
    show ((T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) * ((T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) = ((T 3 0)/4 - (T 0 3)/4 + (T 1 2)/4 - (T 2 1)/4) * (-(T 3 1)/4 - (T 0 2)/4 + (T 1 3)/4 + (T 2 0)/4)
    linear_combination (1/16) * hO01 + (1/16) * hP01 + (-1/16) * hO23 + (-1/16) * hP23 + (-1/16) * hJ0203 + (1/16) * hJ0212 + (-1/16) * hJ0302 + (1/16) * hJ0313
  have m0212 : Phi T 0 1 * Phi T 2 2 = Phi T 0 2 * Phi T 2 1 := by
    show (-(T 0 1)/4 + (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) * (-(T 0 0)/4 - (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) = ((T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) * (-(T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4)
    linear_combination (-1/16) * hO01 + (1/16) * hP01 + (1/16) * hO23 + (-1/16) * hP23 + (-1/16) * hJ0203 + (1/16) * hJ0212 + (1/16) * hJ0302 + (-1/16) * hJ0313
  have m0213 : Phi T 0 1 * Phi T 2 3 = Phi T 0 3 * Phi T 2 1 := by
    show (-(T 0 1)/4 + (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) * ((T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) = ((T 3 0)/4 - (T 0 3)/4 + (T 1 2)/4 - (T 2 1)/4) * (-(T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4)
    linear_combination (-1/16) * hO00 + (1/16) * hP00 + (-1/16) * hO22 + (1/16) * hP22 + (1/8) * hJ0213
  have m0223 : Phi T 0 2 * Phi T 2 3 = Phi T 0 3 * Phi T 2 2 := by
    show ((T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) * ((T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) = ((T 3 0)/4 - (T 0 3)/4 + (T 1 2)/4 - (T 2 1)/4) * (-(T 0 0)/4 - (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4)
    linear_combination (1/16) * hO03 + (-1/16) * hP03 + (1/16) * hO12 + (-1/16) * hP12 + (1/16) * hJ0102 + (-1/16) * hJ0113 + (-1/16) * hJ0201 + (1/16) * hJ0223
  have m0301 : Phi T 0 0 * Phi T 3 1 = Phi T 0 1 * Phi T 3 0 := by
    show ((T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) * (-(T 3 1)/4 + (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) = (-(T 0 1)/4 + (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) * ((T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 + (T 2 1)/4)
    linear_combination (1/16) * hO02 + (1/16) * hP02 + (-1/16) * hO13 + (-1/16) * hP13 + (-1/16) * hJ0103 + (-1/16) * hJ0112 + (-1/16) * hJ0301 + (1/16) * hJ0323
  have m0302 : Phi T 0 0 * Phi T 3 2 = Phi T 0 2 * Phi T 3 0 := by
    show ((T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) * (-(T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 - (T 1 0)/4) = ((T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) * ((T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 + (T 2 1)/4)
    linear_combination (-1/16) * hO01 + (-1/16) * hP01 + (-1/16) * hO23 + (-1/16) * hP23 + (-1/16) * hJ0203 + (-1/16) * hJ0212 + (-1/16) * hJ0302 + (-1/16) * hJ0313
  have m0303 : Phi T 0 0 * Phi T 3 3 = Phi T 0 3 * Phi T 3 0 := by
    show ((T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) * (-(T 0 0)/4 + (T 2 2)/4 - (T 3 3)/4 + (T 1 1)/4) = ((T 3 0)/4 - (T 0 3)/4 + (T 1 2)/4 - (T 2 1)/4) * ((T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 + (T 2 1)/4)
    linear_combination (-1/16) * hO00 + (1/16) * hP11 + (1/16) * hP22 + (-1/16) * hO33 + (-1/8) * hJ0303
  have m0312 : Phi T 0 1 * Phi T 3 2 = Phi T 0 2 * Phi T 3 1 := by
    show (-(T 0 1)/4 + (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) * (-(T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 - (T 1 0)/4) = ((T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) * (-(T 3 1)/4 + (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4)
    linear_combination (-1/16) * hO11 + (1/16) * hP11 + (-1/16) * hO22 + (1/16) * hP22 + (1/8) * hJ0312
  have m0313 : Phi T 0 1 * Phi T 3 3 = Phi T 0 3 * Phi T 3 1 := by
    show (-(T 0 1)/4 + (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) * (-(T 0 0)/4 + (T 2 2)/4 - (T 3 3)/4 + (T 1 1)/4) = ((T 3 0)/4 - (T 0 3)/4 + (T 1 2)/4 - (T 2 1)/4) * (-(T 3 1)/4 + (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4)
    linear_combination (-1/16) * hO01 + (1/16) * hP01 + (-1/16) * hO23 + (1/16) * hP23 + (-1/16) * hJ0203 + (-1/16) * hJ0212 + (1/16) * hJ0302 + (1/16) * hJ0313
  have m0323 : Phi T 0 2 * Phi T 3 3 = Phi T 0 3 * Phi T 3 2 := by
    show ((T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) * (-(T 0 0)/4 + (T 2 2)/4 - (T 3 3)/4 + (T 1 1)/4) = ((T 3 0)/4 - (T 0 3)/4 + (T 1 2)/4 - (T 2 1)/4) * (-(T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 - (T 1 0)/4)
    linear_combination (-1/16) * hO02 + (1/16) * hP02 + (1/16) * hO13 + (-1/16) * hP13 + (1/16) * hJ0103 + (1/16) * hJ0112 + (-1/16) * hJ0301 + (1/16) * hJ0323
  have m1201 : Phi T 1 0 * Phi T 2 1 = Phi T 1 1 * Phi T 2 0 := by
    show (-(T 0 1)/4 - (T 2 3)/4 + (T 3 2)/4 + (T 1 0)/4) * (-(T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) = (-(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 - (T 1 1)/4) * (-(T 3 1)/4 - (T 0 2)/4 + (T 1 3)/4 + (T 2 0)/4)
    linear_combination (1/16) * hO02 + (-1/16) * hP02 + (-1/16) * hO13 + (1/16) * hP13 + (1/16) * hJ0103 + (1/16) * hJ0112 + (-1/16) * hJ0301 + (1/16) * hJ0323
  have m1202 : Phi T 1 0 * Phi T 2 2 = Phi T 1 2 * Phi T 2 0 := by
    show (-(T 0 1)/4 - (T 2 3)/4 + (T 3 2)/4 + (T 1 0)/4) * (-(T 0 0)/4 - (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) = ((T 3 0)/4 + (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) * (-(T 3 1)/4 - (T 0 2)/4 + (T 1 3)/4 + (T 2 0)/4)
    linear_combination (-1/16) * hO01 + (1/16) * hP01 + (-1/16) * hO23 + (1/16) * hP23 + (1/16) * hJ0203 + (1/16) * hJ0212 + (-1/16) * hJ0302 + (-1/16) * hJ0313
  have m1203 : Phi T 1 0 * Phi T 2 3 = Phi T 1 3 * Phi T 2 0 := by
    show (-(T 0 1)/4 - (T 2 3)/4 + (T 3 2)/4 + (T 1 0)/4) * ((T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) = (-(T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 - (T 2 0)/4) * (-(T 3 1)/4 - (T 0 2)/4 + (T 1 3)/4 + (T 2 0)/4)
    linear_combination (1/16) * hO11 + (-1/16) * hP11 + (1/16) * hO22 + (-1/16) * hP22 + (1/8) * hJ0312
  have m1212 : Phi T 1 1 * Phi T 2 2 = Phi T 1 2 * Phi T 2 1 := by
    show (-(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 - (T 1 1)/4) * (-(T 0 0)/4 - (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) = ((T 3 0)/4 + (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) * (-(T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4)
    linear_combination (1/16) * hO00 + (-1/16) * hP11 + (-1/16) * hP22 + (1/16) * hO33 + (-1/8) * hJ0303
  have m1213 : Phi T 1 1 * Phi T 2 3 = Phi T 1 3 * Phi T 2 1 := by
    show (-(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 - (T 1 1)/4) * ((T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) = (-(T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 - (T 2 0)/4) * (-(T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4)
    linear_combination (-1/16) * hO01 + (-1/16) * hP01 + (-1/16) * hO23 + (-1/16) * hP23 + (1/16) * hJ0203 + (1/16) * hJ0212 + (1/16) * hJ0302 + (1/16) * hJ0313
  have m1223 : Phi T 1 2 * Phi T 2 3 = Phi T 1 3 * Phi T 2 2 := by
    show ((T 3 0)/4 + (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) * ((T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) = (-(T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 - (T 2 0)/4) * (-(T 0 0)/4 - (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4)
    linear_combination (-1/16) * hO02 + (-1/16) * hP02 + (1/16) * hO13 + (1/16) * hP13 + (-1/16) * hJ0103 + (-1/16) * hJ0112 + (-1/16) * hJ0301 + (1/16) * hJ0323
  have m1301 : Phi T 1 0 * Phi T 3 1 = Phi T 1 1 * Phi T 3 0 := by
    show (-(T 0 1)/4 - (T 2 3)/4 + (T 3 2)/4 + (T 1 0)/4) * (-(T 3 1)/4 + (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) = (-(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 - (T 1 1)/4) * ((T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 + (T 2 1)/4)
    linear_combination (1/16) * hO03 + (-1/16) * hP03 + (1/16) * hO12 + (-1/16) * hP12 + (-1/16) * hJ0102 + (1/16) * hJ0113 + (1/16) * hJ0201 + (-1/16) * hJ0223
  have m1302 : Phi T 1 0 * Phi T 3 2 = Phi T 1 2 * Phi T 3 0 := by
    show (-(T 0 1)/4 - (T 2 3)/4 + (T 3 2)/4 + (T 1 0)/4) * (-(T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 - (T 1 0)/4) = ((T 3 0)/4 + (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) * ((T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 + (T 2 1)/4)
    linear_combination (1/16) * hO00 + (-1/16) * hP00 + (1/16) * hO22 + (-1/16) * hP22 + (1/8) * hJ0213
  have m1303 : Phi T 1 0 * Phi T 3 3 = Phi T 1 3 * Phi T 3 0 := by
    show (-(T 0 1)/4 - (T 2 3)/4 + (T 3 2)/4 + (T 1 0)/4) * (-(T 0 0)/4 + (T 2 2)/4 - (T 3 3)/4 + (T 1 1)/4) = (-(T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 - (T 2 0)/4) * ((T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 + (T 2 1)/4)
    linear_combination (-1/16) * hO01 + (1/16) * hP01 + (1/16) * hO23 + (-1/16) * hP23 + (1/16) * hJ0203 + (-1/16) * hJ0212 + (-1/16) * hJ0302 + (1/16) * hJ0313
  have m1312 : Phi T 1 1 * Phi T 3 2 = Phi T 1 2 * Phi T 3 1 := by
    show (-(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 - (T 1 1)/4) * (-(T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 - (T 1 0)/4) = ((T 3 0)/4 + (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) * (-(T 3 1)/4 + (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4)
    linear_combination (1/16) * hO01 + (1/16) * hP01 + (-1/16) * hO23 + (-1/16) * hP23 + (1/16) * hJ0203 + (-1/16) * hJ0212 + (1/16) * hJ0302 + (-1/16) * hJ0313
  have m1313 : Phi T 1 1 * Phi T 3 3 = Phi T 1 3 * Phi T 3 1 := by
    show (-(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 - (T 1 1)/4) * (-(T 0 0)/4 + (T 2 2)/4 - (T 3 3)/4 + (T 1 1)/4) = (-(T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 - (T 2 0)/4) * (-(T 3 1)/4 + (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4)
    linear_combination (1/16) * hP00 + (-1/16) * hO11 + (1/16) * hP22 + (-1/16) * hO33 + (-1/8) * hJ0202
  have m1323 : Phi T 1 2 * Phi T 3 3 = Phi T 1 3 * Phi T 3 2 := by
    show ((T 3 0)/4 + (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) * (-(T 0 0)/4 + (T 2 2)/4 - (T 3 3)/4 + (T 1 1)/4) = (-(T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 - (T 2 0)/4) * (-(T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 - (T 1 0)/4)
    linear_combination (-1/16) * hO03 + (-1/16) * hP03 + (-1/16) * hO12 + (-1/16) * hP12 + (1/16) * hJ0102 + (-1/16) * hJ0113 + (1/16) * hJ0201 + (-1/16) * hJ0223
  have m2301 : Phi T 2 0 * Phi T 3 1 = Phi T 2 1 * Phi T 3 0 := by
    show (-(T 3 1)/4 - (T 0 2)/4 + (T 1 3)/4 + (T 2 0)/4) * (-(T 3 1)/4 + (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) = (-(T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) * ((T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 + (T 2 1)/4)
    linear_combination (-1/16) * hO00 + (1/16) * hP00 + (-1/16) * hO11 + (1/16) * hP11 + (1/8) * hJ0123
  have m2302 : Phi T 2 0 * Phi T 3 2 = Phi T 2 2 * Phi T 3 0 := by
    show (-(T 3 1)/4 - (T 0 2)/4 + (T 1 3)/4 + (T 2 0)/4) * (-(T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 - (T 1 0)/4) = (-(T 0 0)/4 - (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) * ((T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 + (T 2 1)/4)
    linear_combination (1/16) * hO03 + (-1/16) * hP03 + (-1/16) * hO12 + (1/16) * hP12 + (-1/16) * hJ0102 + (-1/16) * hJ0113 + (1/16) * hJ0201 + (1/16) * hJ0223
  have m2303 : Phi T 2 0 * Phi T 3 3 = Phi T 2 3 * Phi T 3 0 := by
    show (-(T 3 1)/4 - (T 0 2)/4 + (T 1 3)/4 + (T 2 0)/4) * (-(T 0 0)/4 + (T 2 2)/4 - (T 3 3)/4 + (T 1 1)/4) = ((T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) * ((T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 + (T 2 1)/4)
    linear_combination (-1/16) * hO02 + (1/16) * hP02 + (-1/16) * hO13 + (1/16) * hP13 + (-1/16) * hJ0103 + (1/16) * hJ0112 + (1/16) * hJ0301 + (1/16) * hJ0323
  have m2312 : Phi T 2 1 * Phi T 3 2 = Phi T 2 2 * Phi T 3 1 := by
    show (-(T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) * (-(T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 - (T 1 0)/4) = (-(T 0 0)/4 - (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) * (-(T 3 1)/4 + (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4)
    linear_combination (1/16) * hO02 + (1/16) * hP02 + (1/16) * hO13 + (1/16) * hP13 + (-1/16) * hJ0103 + (1/16) * hJ0112 + (-1/16) * hJ0301 + (-1/16) * hJ0323
  have m2313 : Phi T 2 1 * Phi T 3 3 = Phi T 2 3 * Phi T 3 1 := by
    show (-(T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) * (-(T 0 0)/4 + (T 2 2)/4 - (T 3 3)/4 + (T 1 1)/4) = ((T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) * (-(T 3 1)/4 + (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4)
    linear_combination (1/16) * hO03 + (1/16) * hP03 + (-1/16) * hO12 + (-1/16) * hP12 + (1/16) * hJ0102 + (1/16) * hJ0113 + (1/16) * hJ0201 + (1/16) * hJ0223
  have m2323 : Phi T 2 2 * Phi T 3 3 = Phi T 2 3 * Phi T 3 2 := by
    show (-(T 0 0)/4 - (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) * (-(T 0 0)/4 + (T 2 2)/4 - (T 3 3)/4 + (T 1 1)/4) = ((T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) * (-(T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 - (T 1 0)/4)
    linear_combination (1/16) * hP00 + (1/16) * hP11 + (-1/16) * hO22 + (-1/16) * hO33 + (-1/8) * hJ0101
  refine ⟨rank_one_ext _ (rank_of_36 _ m0101 m0102 m0103 m0112 m0113 m0123 m0201 m0202 m0203 m0212 m0213 m0223 m0301 m0302 m0303 m0312 m0313 m0323 m1201 m1202 m1203 m1212 m1213 m1223 m1301 m1302 m1303 m1312 m1313 m1323 m2301 m2302 m2303 m2312 m2313 m2323), ?_⟩
  · simp only [Fin.sum_univ_four]
    show (((T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) ^ 2 + (-(T 0 1)/4 + (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) ^ 2 + ((T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) ^ 2 + ((T 3 0)/4 - (T 0 3)/4 + (T 1 2)/4 - (T 2 1)/4) ^ 2) + ((-(T 0 1)/4 - (T 2 3)/4 + (T 3 2)/4 + (T 1 0)/4) ^ 2 + (-(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 - (T 1 1)/4) ^ 2 + ((T 3 0)/4 + (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) ^ 2 + (-(T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 - (T 2 0)/4) ^ 2) + ((-(T 3 1)/4 - (T 0 2)/4 + (T 1 3)/4 + (T 2 0)/4) ^ 2 + (-(T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4) ^ 2 + (-(T 0 0)/4 - (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4) ^ 2 + ((T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4) ^ 2) + (((T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 + (T 2 1)/4) ^ 2 + (-(T 3 1)/4 + (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4) ^ 2 + (-(T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 - (T 1 0)/4) ^ 2 + (-(T 0 0)/4 + (T 2 2)/4 - (T 3 3)/4 + (T 1 1)/4) ^ 2) = 1
    linear_combination (1/4) * hO00 + (1/4) * hO11 + (1/4) * hO22 + (1/4) * hO33

theorem quat_of_phi (T : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4 → ℝ)
    (hM : ∀ r s, Phi T r s = u r * v s) :
    T = Lm ⟨u 0, u 1, u 2, u 3⟩ * Rm ⟨v 0, v 1, v 2, v 3⟩ := by
  have hm00 : (T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4 = u 0 * v 0 := hM 0 0
  have hm01 : -(T 0 1)/4 + (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4 = u 0 * v 1 := hM 0 1
  have hm02 : (T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4 = u 0 * v 2 := hM 0 2
  have hm03 : (T 3 0)/4 - (T 0 3)/4 + (T 1 2)/4 - (T 2 1)/4 = u 0 * v 3 := hM 0 3
  have hm10 : -(T 0 1)/4 - (T 2 3)/4 + (T 3 2)/4 + (T 1 0)/4 = u 1 * v 0 := hM 1 0
  have hm11 : -(T 0 0)/4 + (T 2 2)/4 + (T 3 3)/4 - (T 1 1)/4 = u 1 * v 1 := hM 1 1
  have hm12 : (T 3 0)/4 + (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4 = u 1 * v 2 := hM 1 2
  have hm13 : -(T 3 1)/4 - (T 0 2)/4 - (T 1 3)/4 - (T 2 0)/4 = u 1 * v 3 := hM 1 3
  have hm20 : -(T 3 1)/4 - (T 0 2)/4 + (T 1 3)/4 + (T 2 0)/4 = u 2 * v 0 := hM 2 0
  have hm21 : -(T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 - (T 2 1)/4 = u 2 * v 1 := hM 2 1
  have hm22 : -(T 0 0)/4 - (T 2 2)/4 + (T 3 3)/4 + (T 1 1)/4 = u 2 * v 2 := hM 2 2
  have hm23 : (T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 + (T 1 0)/4 = u 2 * v 3 := hM 2 3
  have hm30 : (T 3 0)/4 - (T 0 3)/4 - (T 1 2)/4 + (T 2 1)/4 = u 3 * v 0 := hM 3 0
  have hm31 : -(T 3 1)/4 + (T 0 2)/4 - (T 1 3)/4 + (T 2 0)/4 = u 3 * v 1 := hM 3 1
  have hm32 : -(T 0 1)/4 - (T 2 3)/4 - (T 3 2)/4 - (T 1 0)/4 = u 3 * v 2 := hM 3 2
  have hm33 : -(T 0 0)/4 + (T 2 2)/4 - (T 3 3)/4 + (T 1 1)/4 = u 3 * v 3 := hM 3 3
  ext a b; fin_cases a <;> fin_cases b <;> simp [Lm, Rm, Matrix.mul_apply, Fin.sum_univ_four]
  · linear_combination (1) * hm00 + (-1) * hm11 + (-1) * hm22 + (-1) * hm33
  · linear_combination (-1) * hm01 + (-1) * hm10 + (1) * hm23 + (-1) * hm32
  · linear_combination (-1) * hm02 + (-1) * hm13 + (-1) * hm20 + (1) * hm31
  · linear_combination (-1) * hm03 + (1) * hm12 + (-1) * hm21 + (-1) * hm30
  · linear_combination (1) * hm01 + (1) * hm10 + (1) * hm23 + (-1) * hm32
  · linear_combination (1) * hm00 + (-1) * hm11 + (1) * hm22 + (1) * hm33
  · linear_combination (1) * hm03 + (-1) * hm12 + (-1) * hm21 + (-1) * hm30
  · linear_combination (-1) * hm02 + (-1) * hm13 + (1) * hm20 + (-1) * hm31
  · linear_combination (1) * hm02 + (-1) * hm13 + (1) * hm20 + (1) * hm31
  · linear_combination (-1) * hm03 + (-1) * hm12 + (-1) * hm21 + (1) * hm30
  · linear_combination (1) * hm00 + (1) * hm11 + (-1) * hm22 + (1) * hm33
  · linear_combination (1) * hm01 + (-1) * hm10 + (-1) * hm23 + (-1) * hm32
  · linear_combination (1) * hm03 + (1) * hm12 + (-1) * hm21 + (1) * hm30
  · linear_combination (1) * hm02 + (-1) * hm13 + (-1) * hm20 + (-1) * hm31
  · linear_combination (-1) * hm01 + (1) * hm10 + (-1) * hm23 + (-1) * hm32
  · linear_combination (1) * hm00 + (1) * hm11 + (1) * hm22 + (-1) * hm33

/-- A rank one 4 x 4 matrix of Frobenius norm one is an outer product of two unit vectors. -/
theorem extract (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hr : ∀ r s r' s', M r s * M r' s' = M r s' * M r' s) (hn : ∑ r, ∑ s, M r s ^ 2 = 1) :
    ∃ u v : Fin 4 → ℝ, ∑ r, u r ^ 2 = 1 ∧ ∑ s, v s ^ 2 = 1 ∧ ∀ r s, M r s = u r * v s := by
  obtain ⟨s0, hs0⟩ : ∃ s0, ∑ r, M r s0 ^ 2 ≠ 0 := by
    by_contra h
    push_neg at h
    rw [Finset.sum_comm] at hn
    simp [h] at hn
  have hN : 0 < ∑ r, M r s0 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hs0)
  set N := ∑ r, M r s0 ^ 2 with hNdef
  set n := √N with hndef
  have hn0 : 0 < n := Real.sqrt_pos.mpr hN
  have hn2 : n ^ 2 = N := Real.sq_sqrt hN.le
  have key : ∀ r s, M r s0 * (∑ r', M r' s0 * M r' s) = M r s * N := by
    intro r s
    rw [Finset.mul_sum, hNdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    linear_combination (M r' s0) * hr r s0 r' s
  have hM : ∀ r s, M r s = M r s0 / n * ((∑ r', M r' s0 * M r' s) / n) := by
    intro r s
    rw [div_mul_div_comm, ← sq, hn2, key r s]
    field_simp
  refine ⟨fun r => M r s0 / n, fun s => (∑ r', M r' s0 * M r' s) / n, ?_, ?_, hM⟩
  · simp only [div_pow, ← Finset.sum_div, hn2]
    exact div_self hs0
  · have h1 : ∑ r, (M r s0 / n) ^ 2 = 1 := by
      simp only [div_pow, ← Finset.sum_div, hn2]
      exact div_self hs0
    have : ∑ r, ∑ s, M r s ^ 2 =
        (∑ r, (M r s0 / n) ^ 2) * ∑ s, ((∑ r', M r' s0 * M r' s) / n) ^ 2 := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [hM r s]; ring
    rw [hn, h1, one_mul] at this
    exact this.symm

theorem so4_quat (T : Matrix (Fin 4) (Fin 4) ℝ) (h1 : T * Tᵀ = 1) (hd : T.det = 1) :
    ∃ p q : ℍ[ℝ], p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 ∧
      q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 ∧ T = Lm p * Rm q := by
  have h2 : Tᵀ * T = 1 := mul_eq_one_comm.mp h1
  obtain ⟨hr, hn⟩ := so4_phi T h1 h2 hd
  obtain ⟨u, v, hu, hv, hM⟩ := extract (Phi T) hr hn
  refine ⟨⟨u 0, u 1, u 2, u 3⟩, ⟨v 0, v 1, v 2, v 3⟩, ?_, ?_, quat_of_phi T u v hM⟩
  · simpa [Fin.sum_univ_four] using hu
  · simpa [Fin.sum_univ_four] using hv

end OMA.P422996

theorem OMA.solution : type_of% @OMA.S_mo_422996.main := by
  intro T hT
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hT
  obtain ⟨p, q, hp, hq, rfl⟩ := OMA.P422996.so4_quat T hT.1 hT.2
  exact OMA.P422996.six_of_quat p q hp hq
