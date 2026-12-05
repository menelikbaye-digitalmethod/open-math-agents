import OMAReductions.R_oeis_a271724_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.ChineseRemainder

namespace OMA_H1

open Matrix

/-! ### Part 1: Elementary integer nearest-multiple and binary quadratic form reduction -/

private lemma exists_nearest_mul (a b : ℤ) (ha : 0 < a) :
    ∃ k : ℤ, (2 * (b + k * a)) ^ 2 ≤ a ^ 2 := by
  refine ⟨-((2 * b + a) / (2 * a)), ?_⟩
  have h2a : 0 < 2 * a := by omega
  have hmod_nonneg : 0 ≤ (2 * b + a) % (2 * a) := Int.emod_nonneg _ (by omega)
  have hmod_lt : (2 * b + a) % (2 * a) < 2 * a := Int.emod_lt_of_pos _ h2a
  have hdiv : (2 * a) * ((2 * b + a) / (2 * a)) + (2 * b + a) % (2 * a) = 2 * b + a :=
    Int.mul_ediv_add_emod _ _
  have hval : 2 * (b + -((2 * b + a) / (2 * a)) * a) = (2 * b + a) % (2 * a) - a := by
    linarith
  rw [hval]
  nlinarith

private lemma binary_min_le {P Q R D : ℤ} (hP : 0 < P) (hD : 0 < D)
    (hdet : P * R - Q ^ 2 = D) :
    ∃ y z : ℤ, (y ≠ 0 ∨ z ≠ 0) ∧
      0 < P * y ^ 2 + 2 * Q * y * z + R * z ^ 2 ∧
      3 * (P * y ^ 2 + 2 * Q * y * z + R * z ^ 2) ^ 2 ≤ 4 * D ∧
      Int.gcd y z = 1 := by
  have hpos : ∀ y z : ℤ, (y ≠ 0 ∨ z ≠ 0) → 0 < P * y ^ 2 + 2 * Q * y * z + R * z ^ 2 := by
    intro y z hne
    have hmul : P * (P * y ^ 2 + 2 * Q * y * z + R * z ^ 2) =
        (P * y + Q * z) ^ 2 + D * z ^ 2 := by
      nlinarith [hdet]
    by_cases hz : z = 0
    · subst hz
      have hy : y ≠ 0 := hne.resolve_right (not_not.mpr rfl)
      have hy2 : 0 < y ^ 2 := by positivity
      nlinarith
    · have hz2 : 0 < z ^ 2 := by positivity
      have hsq : 0 ≤ (P * y + Q * z) ^ 2 := sq_nonneg _
      nlinarith
  have hex : ∃ m : ℕ, ∃ y z : ℤ, (y ≠ 0 ∨ z ≠ 0) ∧
      P * y ^ 2 + 2 * Q * y * z + R * z ^ 2 = (m : ℤ) := by
    refine ⟨P.toNat, 1, 0, Or.inl one_ne_zero, ?_⟩
    simp [Int.toNat_of_nonneg hP.le]
  classical
  let m := Nat.find hex
  obtain ⟨y₀, z₀, hne₀, hval₀⟩ := Nat.find_spec hex
  have hm_pos : 0 < (m : ℤ) := by
    rw [← hval₀]
    exact hpos y₀ z₀ hne₀
  have hm_min : ∀ y z : ℤ, (y ≠ 0 ∨ z ≠ 0) →
      (m : ℤ) ≤ P * y ^ 2 + 2 * Q * y * z + R * z ^ 2 := by
    intro y z hne
    have h1 : 0 < P * y ^ 2 + 2 * Q * y * z + R * z ^ 2 := hpos y z hne
    have h2 : m ≤ (P * y ^ 2 + 2 * Q * y * z + R * z ^ 2).toNat := by
      apply Nat.find_min' hex
      exact ⟨y, z, hne, by rw [Int.toNat_of_nonneg h1.le]⟩
    omega
  have hgcd : Int.gcd y₀ z₀ = 1 := by
    set g := Int.gcd y₀ z₀
    have hg_pos : 0 < g := by
      rcases hne₀ with hy | hz
      · exact Nat.pos_of_ne_zero (by simp [g, Int.gcd_eq_zero_iff, hy])
      · exact Nat.pos_of_ne_zero (by simp [g, Int.gcd_eq_zero_iff, hz])
    by_contra hg1
    have hg2 : 2 ≤ g := by omega
    obtain ⟨y₁, hy₁⟩ := Int.gcd_dvd_left y₀ z₀
    obtain ⟨z₁, hz₁⟩ := Int.gcd_dvd_right y₀ z₀
    change y₀ = (g : ℤ) * y₁ at hy₁
    change z₀ = (g : ℤ) * z₁ at hz₁
    have hne₁ : y₁ ≠ 0 ∨ z₁ ≠ 0 := by
      rcases hne₀ with hy | hz
      · left; intro h; subst h; simp at hy₁; exact hy hy₁
      · right; intro h; subst h; simp at hz₁; exact hz hz₁
    have hscale : P * y₀ ^ 2 + 2 * Q * y₀ * z₀ + R * z₀ ^ 2 =
        (g : ℤ) ^ 2 * (P * y₁ ^ 2 + 2 * Q * y₁ * z₁ + R * z₁ ^ 2) := by
      rw [hy₁, hz₁]; ring
    have hle := hm_min y₁ z₁ hne₁
    have hg2' : (4 : ℤ) ≤ (g : ℤ) ^ 2 := by
      have : (2 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg2
      nlinarith
    nlinarith
  have hbez : y₀ * Int.gcdA y₀ z₀ + z₀ * Int.gcdB y₀ z₀ = 1 := by
    have := Int.gcd_eq_gcd_ab y₀ z₀
    rw [hgcd] at this
    simpa using this.symm
  set a := Int.gcdA y₀ z₀
  set b := Int.gcdB y₀ z₀
  set Q' := P * y₀ * (-b) + Q * (y₀ * a + z₀ * (-b)) + R * z₀ * a
  set R' := P * (-b) ^ 2 + 2 * Q * (-b) * a + R * a ^ 2
  have hdet' : (m : ℤ) * R' - Q' ^ 2 = D := by
    rw [← hval₀, ← hdet]
    have h1 : y₀ * a - (-b) * z₀ = 1 := by linarith
    have h2 : (P * y₀ ^ 2 + 2 * Q * y₀ * z₀ + R * z₀ ^ 2) * R' - Q' ^ 2 =
        (P * R - Q ^ 2) * (y₀ * a - (-b) * z₀) ^ 2 := by
      dsimp [Q', R']; ring
    rw [h2, h1]; ring
  obtain ⟨k, hk⟩ := exists_nearest_mul (m : ℤ) Q' hm_pos
  have hne_k : y₀ * k - b ≠ 0 ∨ z₀ * k + a ≠ 0 := by
    by_contra h
    push Not at h
    have : -z₀ * (y₀ * k - b) + y₀ * (z₀ * k + a) = 0 := by rw [h.1, h.2]; ring
    linarith
  have hk_min : (m : ℤ) ≤ P * (y₀ * k - b) ^ 2 + 2 * Q * (y₀ * k - b) * (z₀ * k + a) +
      R * (z₀ * k + a) ^ 2 := hm_min _ _ hne_k
  have hk_eq : P * (y₀ * k - b) ^ 2 + 2 * Q * (y₀ * k - b) * (z₀ * k + a) +
      R * (z₀ * k + a) ^ 2 = (m : ℤ) * k ^ 2 + 2 * Q' * k + R' := by
    rw [← hval₀]
    dsimp [Q', R']; ring
  have hdet'' : (m : ℤ) * ((m : ℤ) * k ^ 2 + 2 * Q' * k + R') - (Q' + k * (m : ℤ)) ^ 2 = D := by
    linarith [hdet', show (m : ℤ) * ((m : ℤ) * k ^ 2 + 2 * Q' * k + R') - (Q' + k * (m : ℤ)) ^ 2 =
      (m : ℤ) * R' - Q' ^ 2 by ring]
  refine ⟨y₀, z₀, hne₀, by rw [hval₀]; exact hm_pos, ?_, hgcd⟩
  rw [hval₀]
  nlinarith

/-! ### Part 2: Unimodular reduction of positive definite ternary forms of det 1 -/

private def Q3 (A : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) : ℤ :=
  dotProduct v (A.mulVec v)

private lemma Q3_expand (A : Matrix (Fin 3) (Fin 3) ℤ) (hA : Aᵀ = A) (x y z : ℤ) :
    Q3 A ![x, y, z] =
      A 0 0 * x ^ 2 + 2 * A 0 1 * x * y + 2 * A 0 2 * x * z +
      A 1 1 * y ^ 2 + 2 * A 1 2 * y * z + A 2 2 * z ^ 2 := by
  have h10 : A 1 0 = A 0 1 := by
    have := congrFun (congrFun hA 0) 1
    simpa [transpose_apply] using this
  have h20 : A 2 0 = A 0 2 := by
    have := congrFun (congrFun hA 0) 2
    simpa [transpose_apply] using this
  have h21 : A 2 1 = A 1 2 := by
    have := congrFun (congrFun hA 1) 2
    simpa [transpose_apply] using this
  simp only [Q3, dotProduct, mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h10, h20, h21]
  ring

private lemma Q3_conj (A P : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) :
    Q3 (Pᵀ * A * P) v = Q3 A (P.mulVec v) := by
  calc Q3 (Pᵀ * A * P) v
      = v ⬝ᵥ (Pᵀ *ᵥ (A *ᵥ (P *ᵥ v))) := by simp [Q3, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (v ᵥ* Pᵀ) ⬝ᵥ (A *ᵥ (P *ᵥ v)) := by rw [Matrix.dotProduct_mulVec]
    _ = (P *ᵥ v) ⬝ᵥ (A *ᵥ (P *ᵥ v)) := by rw [Matrix.vecMul_transpose]

private lemma mulVec_ne_zero_of_det_eq_one {P : Matrix (Fin 3) (Fin 3) ℤ}
    (hdet : P.det = 1) {v : Fin 3 → ℤ} (hv : v ≠ 0) : P.mulVec v ≠ 0 := by
  intro h
  apply hv
  have h1 : (P.adjugate * P).mulVec v = 0 := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mulVec] at h1
  exact h1

private lemma extend_primitive_vec3 {v : Fin 3 → ℤ}
    (hcop : Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ, P.det = 1 ∧ P.mulVec ![1, 0, 0] = v := by
  set x := v 0
  set y := v 1
  set z := v 2
  set g := Int.gcd y z
  by_cases hg : g = 0
  · have hy : y = 0 := (Int.gcd_eq_zero_iff.mp hg).1
    have hz : z = 0 := (Int.gcd_eq_zero_iff.mp hg).2
    have hx : x.natAbs = 1 := by
      simpa [g, hg] using hcop
    have hxsq : x * x = 1 := by
      rcases Int.natAbs_eq x with h | h
      · rw [hx] at h; rw [h]; norm_num
      · rw [hx] at h; rw [h]; norm_num
    let P : Matrix (Fin 3) (Fin 3) ℤ := ![![x, 0, 0], ![0, x, 0], ![0, 0, 1]]
    refine ⟨P, ?_, ?_⟩
    · rw [Matrix.det_fin_three]
      simp [P, hxsq]
    · ext i; fin_cases i <;>
        simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, x, y, z, hy, hz]
  · obtain ⟨y₁, hy₁⟩ := Int.gcd_dvd_left y z
    obtain ⟨z₁, hz₁⟩ := Int.gcd_dvd_right y z
    change y = (g : ℤ) * y₁ at hy₁
    change z = (g : ℤ) * z₁ at hz₁
    have hgcd_yz : Int.gcd y₁ z₁ = 1 := by
      have hg_pos : 0 < g := Nat.pos_of_ne_zero hg
      have h1 : g * Int.gcd y₁ z₁ = g := by
        calc g * Int.gcd y₁ z₁ = Int.gcd ((g : ℤ) * y₁) ((g : ℤ) * z₁) := by
              rw [Int.gcd_mul_left]; simp
          _ = Int.gcd y z := by rw [← hy₁, ← hz₁]
          _ = g := rfl
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using h1)
    have hbez1 : y₁ * Int.gcdA y₁ z₁ + z₁ * Int.gcdB y₁ z₁ = 1 := by
      have := Int.gcd_eq_gcd_ab y₁ z₁
      rw [hgcd_yz] at this
      simpa using this.symm
    have hbez2 : x * Int.gcdA x (g : ℤ) + (g : ℤ) * Int.gcdB x (g : ℤ) = 1 := by
      have hxg : Int.gcd x (g : ℤ) = 1 := by simpa [g] using hcop
      have := Int.gcd_eq_gcd_ab x (g : ℤ)
      rw [hxg] at this
      simpa using this.symm
    set u := -Int.gcdB y₁ z₁
    set w := Int.gcdA y₁ z₁
    set r := -Int.gcdB x (g : ℤ)
    set s := Int.gcdA x (g : ℤ)
    let P : Matrix (Fin 3) (Fin 3) ℤ :=
      ![![x, r, 0], ![(g : ℤ) * y₁, s * y₁, u], ![(g : ℤ) * z₁, s * z₁, w]]
    refine ⟨P, ?_, ?_⟩
    · rw [Matrix.det_fin_three]
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have h1 : y₁ * w - z₁ * u = 1 := by dsimp [u, w]; linarith
      have h2 : x * s - (g : ℤ) * r = 1 := by dsimp [r, s]; linarith
      calc x * (s * y₁) * w - x * u * (s * z₁) - r * ((g : ℤ) * y₁) * w +
            r * u * ((g : ℤ) * z₁) + 0 * ((g : ℤ) * y₁) * (s * z₁) -
            0 * (s * y₁) * ((g : ℤ) * z₁)
          = (x * s - (g : ℤ) * r) * (y₁ * w - z₁ * u) := by ring
        _ = 1 := by rw [h1, h2]; ring
    · ext i
      fin_cases i
      · simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three, x]
      · simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        exact hy₁.symm
      · simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        exact hz₁.symm

private lemma unimodular_reduction_of_00_eq_one {A₁ : Matrix (Fin 3) (Fin 3) ℤ}
    (hA₁_sym : A₁ᵀ = A₁) (hA₁_det : A₁.det = 1) (hA₁_00 : A₁ 0 0 = 1)
    (hP_pos : 0 < A₁ 1 1 - A₁ 0 1 ^ 2) :
    ∃ W : Matrix (Fin 3) (Fin 3) ℤ, W.det = 1 ∧ Wᵀ * A₁ * W = 1 := by
  set b := A₁ 0 1
  set c := A₁ 0 2
  set d := A₁ 1 1
  set e := A₁ 1 2
  set f := A₁ 2 2
  have h10 : A₁ 1 0 = b := by
    have := congrFun (congrFun hA₁_sym 0) 1; simpa [transpose_apply, b] using this
  have h20 : A₁ 2 0 = c := by
    have := congrFun (congrFun hA₁_sym 0) 2; simpa [transpose_apply, c] using this
  have h21 : A₁ 2 1 = e := by
    have := congrFun (congrFun hA₁_sym 1) 2; simpa [transpose_apply, e] using this
  set P := d - b ^ 2
  set Q' := e - b * c
  set R := f - c ^ 2
  have hPRQ1 : P * R - Q' ^ 2 = 1 := by
    have hdet := hA₁_det
    rw [Matrix.det_fin_three, hA₁_00, h10, h20, h21] at hdet
    dsimp [P, Q', R, b, c, d, e, f] at hdet ⊢
    linarith
  let P₂ : Matrix (Fin 3) (Fin 3) ℤ := ![![1, -b, -c], ![0, 1, 0], ![0, 0, 1]]
  have hP₂_det : P₂.det = 1 := by
    rw [Matrix.det_fin_three]; simp [P₂]
  let A₂ := P₂ᵀ * A₁ * P₂
  have hA₂_eq : A₂ = ![![1, 0, 0], ![0, P, Q'], ![0, Q', R]] := by
    ext i j
    simp only [A₂, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [P₂, hA₁_00, h10, h20, h21, P, Q', R, b, c, d, e, f] <;> ring
  obtain ⟨y₁, z₁, _, hm₁_pos, hm₁_le, hgcd₁⟩ := binary_min_le hP_pos one_pos hPRQ1
  have hm₁_eq : P * y₁ ^ 2 + 2 * Q' * y₁ * z₁ + R * z₁ ^ 2 = 1 := by nlinarith
  have hbez : y₁ * Int.gcdA y₁ z₁ + z₁ * Int.gcdB y₁ z₁ = 1 := by
    have := Int.gcd_eq_gcd_ab y₁ z₁
    rw [hgcd₁] at this
    simpa using this.symm
  set α := Int.gcdA y₁ z₁
  set β := Int.gcdB y₁ z₁
  let P₃ : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, y₁, -β], ![0, z₁, α]]
  have hP₃_det : P₃.det = 1 := by
    rw [Matrix.det_fin_three]; simp [P₃]; linarith
  let A₃ := P₃ᵀ * A₂ * P₃
  set q'' := P * y₁ * (-β) + Q' * (y₁ * α + z₁ * (-β)) + R * z₁ * α
  set r'' := P * (-β) ^ 2 + 2 * Q' * (-β) * α + R * α ^ 2
  have hA₃_eq : A₃ = ![![1, 0, 0], ![0, 1, q''], ![0, q'', r'']] := by
    ext i j
    simp only [A₃, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [P₃, hA₂_eq, q'', r''] <;>
      linarith [hm₁_eq]
  have hr''_eq : r'' - q'' ^ 2 = 1 := by
    have hdet3 : A₃.det = 1 := by
      simp [A₃, A₂, Matrix.det_mul, Matrix.det_transpose, hP₃_det, hP₂_det, hA₁_det]
    rw [Matrix.det_fin_three] at hdet3
    simp [hA₃_eq] at hdet3
    linarith
  let P₄ : Matrix (Fin 3) (Fin 3) ℤ := ![![1, 0, 0], ![0, 1, -q''], ![0, 0, 1]]
  have hP₄_det : P₄.det = 1 := by rw [Matrix.det_fin_three]; simp [P₄]
  refine ⟨P₂ * P₃ * P₄, ?_, ?_⟩
  · simp [Matrix.det_mul, hP₂_det, hP₃_det, hP₄_det]
  · have hassoc : (P₂ * P₃ * P₄)ᵀ * A₁ * (P₂ * P₃ * P₄) = P₄ᵀ * A₃ * P₄ := by
      simp only [A₃, A₂, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hassoc]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [P₄, hA₃_eq] <;>
      linarith [hr''_eq]

private lemma unimodular_reduction_3d {A : Matrix (Fin 3) (Fin 3) ℤ}
    (hA : Aᵀ = A) (hdet : A.det = 1) (hpos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < Q3 A v) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, U.det = 1 ∧ Uᵀ * A * U = 1 := by
  have hex : ∃ m : ℕ, ∃ v : Fin 3 → ℤ, v ≠ 0 ∧ Q3 A v = (m : ℤ) := by
    have h0 : (![1, 0, 0] : Fin 3 → ℤ) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    have hp := hpos ![1, 0, 0] h0
    exact ⟨(Q3 A ![1, 0, 0]).toNat, ![1, 0, 0], h0, by rw [Int.toNat_of_nonneg hp.le]⟩
  classical
  let a := Nat.find hex
  obtain ⟨v₀, hv₀, hval₀⟩ := Nat.find_spec hex
  have ha_pos : 0 < (a : ℤ) := by rw [← hval₀]; exact hpos v₀ hv₀
  have ha_min : ∀ v : Fin 3 → ℤ, v ≠ 0 → (a : ℤ) ≤ Q3 A v := by
    intro v hv
    have hp := hpos v hv
    have hle : a ≤ (Q3 A v).toNat := Nat.find_min' hex ⟨v, hv, by rw [Int.toNat_of_nonneg hp.le]⟩
    omega
  have hv₀_prim : Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (v₀ 2)) = 1 := by
    set g := Int.gcd (v₀ 0) (Int.gcd (v₀ 1) (v₀ 2))
    have hg_pos : 0 < g := by
      by_contra h
      have hg0 : g = 0 := by omega
      have h0 : v₀ 0 = 0 := (Int.gcd_eq_zero_iff.mp hg0).1
      have h12 : Int.gcd (v₀ 1) (v₀ 2) = 0 := by
        have := (Int.gcd_eq_zero_iff.mp hg0).2
        exact_mod_cast this
      have h1 : v₀ 1 = 0 := (Int.gcd_eq_zero_iff.mp h12).1
      have h2 : v₀ 2 = 0 := (Int.gcd_eq_zero_iff.mp h12).2
      apply hv₀
      ext i; fin_cases i <;> assumption
    by_contra hg1
    have hg2 : 2 ≤ g := by omega
    have hd0 : (g : ℤ) ∣ v₀ 0 := Int.gcd_dvd_left _ _
    have hd12 : (g : ℤ) ∣ (Int.gcd (v₀ 1) (v₀ 2) : ℤ) := Int.gcd_dvd_right _ _
    have hd1 : (g : ℤ) ∣ v₀ 1 := dvd_trans hd12 (Int.gcd_dvd_left _ _)
    have hd2 : (g : ℤ) ∣ v₀ 2 := dvd_trans hd12 (Int.gcd_dvd_right _ _)
    obtain ⟨w0, hw0⟩ := hd0
    obtain ⟨w1, hw1⟩ := hd1
    obtain ⟨w2, hw2⟩ := hd2
    let w : Fin 3 → ℤ := ![w0, w1, w2]
    have hv_eq : v₀ = (g : ℤ) • w := by
      ext i; fin_cases i <;> simp [w, hw0, hw1, hw2]
    have hw_ne : w ≠ 0 := by
      intro h; apply hv₀; rw [hv_eq, h, smul_zero]
    have hscale : Q3 A v₀ = (g : ℤ) ^ 2 * Q3 A w := by
      rw [hv_eq]
      simp only [Q3, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    have hle := ha_min w hw_ne
    have hg2' : (4 : ℤ) ≤ (g : ℤ) ^ 2 := by
      have : (2 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hg2
      nlinarith
    nlinarith
  obtain ⟨P₁, hP₁_det, hP₁_col⟩ := extend_primitive_vec3 hv₀_prim
  let A₁ := P₁ᵀ * A * P₁
  have hA₁_sym : A₁ᵀ = A₁ := by
    simp [A₁, Matrix.transpose_mul, Matrix.mul_assoc, hA]
  have hA₁_det : A₁.det = 1 := by
    simp [A₁, Matrix.det_mul, Matrix.det_transpose, hP₁_det, hdet]
  have hA₁_min : ∀ v : Fin 3 → ℤ, v ≠ 0 → (a : ℤ) ≤ Q3 A₁ v := by
    intro v hv
    rw [Q3_conj]
    exact ha_min _ (mulVec_ne_zero_of_det_eq_one hP₁_det hv)
  have hA₁_00 : A₁ 0 0 = (a : ℤ) := by
    have h1 : Q3 A₁ ![1, 0, 0] = A₁ 0 0 := by
      rw [Q3_expand A₁ hA₁_sym]; ring
    rw [← h1, Q3_conj, hP₁_col, hval₀]
  set b := A₁ 0 1
  set c := A₁ 0 2
  set d := A₁ 1 1
  set e := A₁ 1 2
  set f := A₁ 2 2
  have h10 : A₁ 1 0 = b := by
    have := congrFun (congrFun hA₁_sym 0) 1; simpa [transpose_apply, b] using this
  have h20 : A₁ 2 0 = c := by
    have := congrFun (congrFun hA₁_sym 0) 2; simpa [transpose_apply, c] using this
  have h21 : A₁ 2 1 = e := by
    have := congrFun (congrFun hA₁_sym 1) 2; simpa [transpose_apply, e] using this
  set P := (a : ℤ) * d - b ^ 2
  set Q' := (a : ℤ) * e - b * c
  set R := (a : ℤ) * f - c ^ 2
  have hPRQ : P * R - Q' ^ 2 = (a : ℤ) := by
    have hdet_exp : (a : ℤ) * (d * f - e * e) - b * (b * f - e * c) + c * (b * e - d * c) = 1 := by
      have := hA₁_det
      rw [Matrix.det_fin_three, hA₁_00, h10, h20, h21] at this
      dsimp [b, c, d, e, f] at this ⊢
      linarith
    dsimp [P, Q', R]
    nlinarith [hdet_exp]
  have hP_pos : 0 < P := by
    have hne : (![-b, (a : ℤ), 0] : Fin 3 → ℤ) ≠ 0 := by
      intro h; have := congrFun h 1; simp at this; omega
    have hq := hA₁_min ![-b, (a : ℤ), 0] hne
    have hexp : (a : ℤ) * Q3 A₁ ![-b, (a : ℤ), 0] = P * (a : ℤ) ^ 2 := by
      rw [Q3_expand A₁ hA₁_sym, hA₁_00]
      dsimp [P, b, c, d, e, f]; ring
    nlinarith
  obtain ⟨y₀, z₀, hne₀, hm₂_pos, hm₂_le, _⟩ := binary_min_le hP_pos ha_pos hPRQ
  set m₂ := P * y₀ ^ 2 + 2 * Q' * y₀ * z₀ + R * z₀ ^ 2
  obtain ⟨x₀, hx₀⟩ := exists_nearest_mul (a : ℤ) (b * y₀ + c * z₀) ha_pos
  have hv_ne : (![x₀, y₀, z₀] : Fin 3 → ℤ) ≠ 0 := by
    intro h
    rcases hne₀ with hy | hz
    · exact hy (by have := congrFun h 1; simpa using this)
    · exact hz (by have := congrFun h 2; simpa using this)
  have hv_min := hA₁_min ![x₀, y₀, z₀] hv_ne
  have hcomp : (a : ℤ) * Q3 A₁ ![x₀, y₀, z₀] =
      ((a : ℤ) * x₀ + b * y₀ + c * z₀) ^ 2 + m₂ := by
    rw [Q3_expand A₁ hA₁_sym, hA₁_00]
    dsimp [m₂, P, Q', R, b, c, d, e, f]; ring
  have h3a2 : 3 * (a : ℤ) ^ 2 ≤ 4 * m₂ := by
    have h4 : 4 * (a : ℤ) ^ 2 ≤ 4 * (a : ℤ) * Q3 A₁ ![x₀, y₀, z₀] := by
      nlinarith only [hv_min, ha_pos]
    have h5 : 4 * ((a : ℤ) * x₀ + b * y₀ + c * z₀) ^ 2 =
        (2 * ((b * y₀ + c * z₀) + x₀ * (a : ℤ))) ^ 2 := by
      ring
    linarith only [hcomp, hx₀, h4, h5]
  have ha_eq_one : (a : ℤ) = 1 := by
    have h27 : 27 * (a : ℤ) ^ 4 ≤ 64 * (a : ℤ) := by nlinarith only [h3a2, hm₂_le]
    have h27' : 27 * (a : ℤ) ^ 3 ≤ 64 := by nlinarith only [h27, ha_pos]
    by_contra h
    have ha2 : 2 ≤ (a : ℤ) := by omega
    have ha2' : 4 ≤ (a : ℤ) ^ 2 := by nlinarith only [ha2]
    nlinarith only [h27', ha2, ha2']
  have hA₁_00_one : A₁ 0 0 = 1 := by rw [hA₁_00, ha_eq_one]
  have hP_pos_one : 0 < A₁ 1 1 - A₁ 0 1 ^ 2 := by
    have : P = A₁ 1 1 - A₁ 0 1 ^ 2 := by dsimp [P, b, d]; rw [ha_eq_one]; ring
    linarith
  obtain ⟨W, hW_det, hWAW⟩ := unimodular_reduction_of_00_eq_one hA₁_sym hA₁_det hA₁_00_one hP_pos_one
  refine ⟨P₁ * W, ?_, ?_⟩
  · simp [Matrix.det_mul, hP₁_det, hW_det]
  · calc (P₁ * W)ᵀ * A * (P₁ * W) = Wᵀ * A₁ * W := by
          simp only [A₁, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := hWAW

/-! ### Part 3: Constructing a positive definite det-1 matrix with (0,0)-entry n -/

private lemma modEq_coprime {a b m : ℕ} (h : a ≡ b [MOD m]) (hb : b.Coprime m) :
    a.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hb.gcd_eq_one

private lemma exists_sq_neg_inv_mod_prime {q n : ℕ} (hq : q.Prime) (hcop : n.Coprime q)
    (hJ : jacobiSym (-(n : ℤ)) q = 1) :
    ∃ e : ℤ, (q : ℤ) ∣ (n : ℤ) * e ^ 2 + 1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have hsq : IsSquare ((-(n : ℤ) : ℤ) : ZMod q) := ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hn_ne : (n : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ n := (ZMod.natCast_eq_zero_iff n q).mp h
    have : q ∣ n.gcd q := Nat.dvd_gcd hd dvd_rfl
    rw [hcop.gcd_eq_one] at this
    exact hq.not_dvd_one this
  let u : ZMod q := r * (n : ZMod q)⁻¹
  have hu : (n : ZMod q) * u ^ 2 + 1 = 0 := by
    have hr' : r * r = -(n : ZMod q) := by simpa using hr.symm
    calc (n : ZMod q) * u ^ 2 + 1
        = (n : ZMod q) * (r * r) * ((n : ZMod q)⁻¹ * (n : ZMod q)⁻¹) + 1 := by
            dsimp [u]; ring
      _ = (n : ZMod q) * (-(n : ZMod q)) * ((n : ZMod q)⁻¹ * (n : ZMod q)⁻¹) + 1 := by
            rw [hr']
      _ = -((n : ZMod q) * (n : ZMod q)⁻¹) * ((n : ZMod q) * (n : ZMod q)⁻¹) + 1 := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hn_ne]; ring
  refine ⟨u.val, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [ZMod.natCast_zmod_val] using hu

private lemma exists_prime_crt {m k a b : ℕ} (hm : m ≠ 0) (hk : k ≠ 0)
    (hmk : m.Coprime k) (ham : a.Coprime m) (hbk : b.Coprime k) :
    ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD m] ∧ p ≡ b [MOD k] := by
  let r := Nat.chineseRemainder hmk a b
  have hr_cop : r.val.Coprime (m * k) := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨modEq_coprime r.property.1 ham, modEq_coprime r.property.2 hbk⟩
  obtain ⟨p, _, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 0 (Nat.mul_ne_zero hm hk) hr_cop
  refine ⟨p, hp, ?_, ?_⟩
  · exact (hmod.of_dvd (dvd_mul_right m k)).trans r.property.1
  · exact (hmod.of_dvd (dvd_mul_left k m)).trans r.property.2

private lemma exists_matrix_params {n : ℕ} (hn_pos : 0 < n) (hn4 : ¬ 4 ∣ n) (hn7 : n % 8 ≠ 7) :
    ∃ p d e f : ℤ, 0 < p ∧ (n : ℤ) * d - 1 = p ∧ f * p - (n : ℤ) * e ^ 2 = 1 := by
  have hmod8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by omega
  rcases hmod8 with h1 | h2 | h3 | h5 | h6
  · -- Case n % 8 = 1 (so n % 4 = 1, odd)
    have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
    have hcop4 : n.Coprime 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.coprime_two_right.mpr hn_odd).pow_right 2
    have hcop_sub : (n - 1).Coprime n := by
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    obtain ⟨p, hp, hpm, hp4⟩ :=
      exists_prime_crt (b := 1) (by omega) (by norm_num) hcop4 hcop_sub (by decide)
    have hp4' : p % 4 = 1 := by simpa [Nat.ModEq] using hp4
    have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
    have hd_dvd : n ∣ p + 1 := by
      have h1' : p + 1 ≡ (n - 1) + 1 [MOD n] := hpm.add_right 1
      rw [Nat.sub_add_cancel hn_pos] at h1'
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1')
    obtain ⟨d, hd⟩ := hd_dvd
    have hJ : jacobiSym (-(n : ℤ)) p = 1 := by
      rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hp_odd,
        ZMod.χ₄_nat_one_mod_four hp4', one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' hn_odd hp4']
      have hmod_z : (p : ℤ) % (n : ℤ) = (-1 : ℤ) % (n : ℤ) := by
        rw [← Int.ModEq]
        have : (p : ℤ) + 1 = (n : ℤ) * (d : ℤ) := by exact_mod_cast hd
        exact Int.modEq_iff_dvd.mpr ⟨-(d : ℤ), by linarith⟩
      rw [jacobiSym.mod_left' hmod_z, jacobiSym.at_neg_one hn_odd,
        ZMod.χ₄_nat_one_mod_four (by omega)]
    have hcop_np : n.Coprime p := (modEq_coprime hpm hcop_sub).symm
    obtain ⟨e, he⟩ := exists_sq_neg_inv_mod_prime hp hcop_np hJ
    obtain ⟨f, hf⟩ := he
    refine ⟨p, d, e, f, by exact_mod_cast hp.pos, by omega, by linarith⟩
  · -- Case n % 8 = 2 (so n = 2 * m with m % 4 = 1)
    set m := n / 2
    have hnm : n = 2 * m := by omega
    have hm_pos : 0 < m := by omega
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    have hcop8 : m.Coprime 8 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
      exact (Nat.coprime_two_right.mpr hm_odd).pow_right 3
    have hcop_sub : (m - 1).Coprime m := by
      have : m = (m - 1) + 1 := by omega
      conv_rhs => rw [this]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    obtain ⟨p, hp, hpm, hp8⟩ :=
      exists_prime_crt (b := 1) (by omega) (by norm_num) hcop8 hcop_sub (by decide)
    have hp8' : p % 8 = 1 := by simpa [Nat.ModEq] using hp8
    have hp4' : p % 4 = 1 := by omega
    have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
    have hm_dvd : m ∣ p + 1 := by
      have h1' : p + 1 ≡ (m - 1) + 1 [MOD m] := hpm.add_right 1
      rw [Nat.sub_add_cancel hm_pos] at h1'
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1')
    have h2_dvd : 2 ∣ p + 1 := by omega
    have hn_dvd : n ∣ p + 1 := by
      rw [hnm]
      exact (Nat.coprime_two_left.mpr hm_odd).mul_dvd_of_dvd_of_dvd h2_dvd hm_dvd
    obtain ⟨d, hd⟩ := hn_dvd
    have hJ : jacobiSym (-(n : ℤ)) p = 1 := by
      have hn_eq : (-(n : ℤ)) = (-1 : ℤ) * 2 * (m : ℤ) := by omega
      rw [hn_eq, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_one_mod_four hp4',
        jacobiSym.at_two hp_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      have hp2 : p % 2 ≠ 0 := by omega
      simp only [hp2, ite_false, hp8', one_mul]
      norm_num
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hp4']
      obtain ⟨d', hd'⟩ := hm_dvd
      have hmod_z : (p : ℤ) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
        rw [← Int.ModEq]
        have : (p : ℤ) + 1 = (m : ℤ) * (d' : ℤ) := by exact_mod_cast hd'
        exact Int.modEq_iff_dvd.mpr ⟨-(d' : ℤ), by linarith⟩
      rw [jacobiSym.mod_left' hmod_z, jacobiSym.at_neg_one hm_odd,
        ZMod.χ₄_nat_one_mod_four (by omega)]
    have hcop_np : n.Coprime p := by
      rw [hnm, Nat.coprime_mul_iff_left]
      exact ⟨Nat.coprime_two_left.mpr hp_odd, (modEq_coprime hpm hcop_sub).symm⟩
    obtain ⟨e, he⟩ := exists_sq_neg_inv_mod_prime hp hcop_np hJ
    obtain ⟨f, hf⟩ := he
    refine ⟨p, d, e, f, by exact_mod_cast hp.pos, by omega, by linarith⟩
  · -- Case n % 8 = 3 (so p = 2 * q with q prime, q % 4 = 1, 2 * q ≡ -1 [MOD n])
    have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
    have hcop4 : n.Coprime 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.coprime_two_right.mpr hn_odd).pow_right 2
    set a := (n - 1) / 2
    have h2a : 2 * a + 1 = n := by omega
    have hcop_a : a.Coprime n := by
      rw [← h2a, Nat.coprime_iff_gcd_eq_one]
      have := Nat.gcd_add_mul_right_right 1 a 2
      simp [add_comm, mul_comm] at this ⊢
    obtain ⟨q, hq, hqm, hq4⟩ :=
      exists_prime_crt (b := 1) (by omega) (by norm_num) hcop4 hcop_a (by decide)
    have hq4' : q % 4 = 1 := by simpa [Nat.ModEq] using hq4
    have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
    have hd_dvd : n ∣ 2 * q + 1 := by
      have h1' : 2 * q + 1 ≡ 2 * a + 1 [MOD n] := (hqm.mul_left 2).add_right 1
      rw [h2a] at h1'
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1')
    obtain ⟨d, hd⟩ := hd_dvd
    have hJ : jacobiSym (-(n : ℤ)) q = 1 := by
      rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hq_odd,
        ZMod.χ₄_nat_one_mod_four hq4', one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' hn_odd hq4']
      have h2q : jacobiSym (2 * (q : ℤ)) n = -1 := by
        have hmod_z : (2 * (q : ℤ)) % (n : ℤ) = (-1 : ℤ) % (n : ℤ) := by
          rw [← Int.ModEq]
          have : 2 * (q : ℤ) + 1 = (n : ℤ) * (d : ℤ) := by exact_mod_cast hd
          exact Int.modEq_iff_dvd.mpr ⟨-(d : ℤ), by linarith⟩
        rw [jacobiSym.mod_left' hmod_z, jacobiSym.at_neg_one hn_odd,
          ZMod.χ₄_nat_three_mod_four (by omega)]
      rw [jacobiSym.mul_left, jacobiSym.at_two hn_odd, ZMod.χ₈_nat_eq_if_mod_eight] at h2q
      have hn2 : n % 2 ≠ 0 := by omega
      simp only [hn2, ite_false, h3] at h2q
      norm_num at h2q
      linarith
    have hcop_nq : n.Coprime q := (modEq_coprime hqm hcop_a).symm
    obtain ⟨e₀, he₀⟩ := exists_sq_neg_inv_mod_prime hq hcop_nq hJ
    let e : ℤ := if e₀ % 2 = 0 then e₀ + (q : ℤ) else e₀
    have he_odd : e % 2 = 1 := by
      dsimp [e]
      split_ifs with h
      · have : (q : ℤ) % 2 = 1 := by omega
        omega
      · omega
    have he_q : (q : ℤ) ∣ (n : ℤ) * e ^ 2 + 1 := by
      dsimp [e]
      split_ifs
      · obtain ⟨k, hk⟩ := he₀
        refine ⟨k + 2 * (n : ℤ) * e₀ + (n : ℤ) * (q : ℤ), ?_⟩
        nlinarith [hk]
      · exact he₀
    have he_2 : (2 : ℤ) ∣ (n : ℤ) * e ^ 2 + 1 := by
      set ke := e / 2
      set kn := (n : ℤ) / 2
      have he_eq : e = 2 * ke + 1 := by omega
      have hn_eq : (n : ℤ) = 2 * kn + 1 := by omega
      refine ⟨kn * (2 * ke + 1) ^ 2 + 2 * ke ^ 2 + 2 * ke + 1, ?_⟩
      rw [he_eq, hn_eq]; ring
    have hcop_2q : IsCoprime (2 : ℤ) (q : ℤ) := by
      exact_mod_cast (Nat.coprime_two_left.mpr hq_odd)
    obtain ⟨f, hf⟩ := hcop_2q.mul_dvd he_2 he_q
    refine ⟨2 * (q : ℤ), d, e, f, by omega, by omega, by linarith⟩
  · -- Case n % 8 = 5 (identical to n % 8 = 1)
    have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
    have hcop4 : n.Coprime 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.coprime_two_right.mpr hn_odd).pow_right 2
    have hcop_sub : (n - 1).Coprime n := by
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    obtain ⟨p, hp, hpm, hp4⟩ :=
      exists_prime_crt (b := 1) (by omega) (by norm_num) hcop4 hcop_sub (by decide)
    have hp4' : p % 4 = 1 := by simpa [Nat.ModEq] using hp4
    have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
    have hd_dvd : n ∣ p + 1 := by
      have h1' : p + 1 ≡ (n - 1) + 1 [MOD n] := hpm.add_right 1
      rw [Nat.sub_add_cancel hn_pos] at h1'
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1')
    obtain ⟨d, hd⟩ := hd_dvd
    have hJ : jacobiSym (-(n : ℤ)) p = 1 := by
      rw [neg_eq_neg_one_mul, jacobiSym.mul_left, jacobiSym.at_neg_one hp_odd,
        ZMod.χ₄_nat_one_mod_four hp4', one_mul,
        jacobiSym.quadratic_reciprocity_one_mod_four' hn_odd hp4']
      have hmod_z : (p : ℤ) % (n : ℤ) = (-1 : ℤ) % (n : ℤ) := by
        rw [← Int.ModEq]
        have : (p : ℤ) + 1 = (n : ℤ) * (d : ℤ) := by exact_mod_cast hd
        exact Int.modEq_iff_dvd.mpr ⟨-(d : ℤ), by linarith⟩
      rw [jacobiSym.mod_left' hmod_z, jacobiSym.at_neg_one hn_odd,
        ZMod.χ₄_nat_one_mod_four (by omega)]
    have hcop_np : n.Coprime p := (modEq_coprime hpm hcop_sub).symm
    obtain ⟨e, he⟩ := exists_sq_neg_inv_mod_prime hp hcop_np hJ
    obtain ⟨f, hf⟩ := he
    refine ⟨p, d, e, f, by exact_mod_cast hp.pos, by omega, by linarith⟩
  · -- Case n % 8 = 6 (so n = 2 * m with m % 4 = 3; take p ≡ 5 [MOD 8])
    set m := n / 2
    have hnm : n = 2 * m := by omega
    have hm_pos : 0 < m := by omega
    have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
    have hcop8 : m.Coprime 8 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
      exact (Nat.coprime_two_right.mpr hm_odd).pow_right 3
    have hcop_sub : (m - 1).Coprime m := by
      have : m = (m - 1) + 1 := by omega
      conv_rhs => rw [this]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    obtain ⟨p, hp, hpm, hp8⟩ :=
      exists_prime_crt (b := 5) (by omega) (by norm_num) hcop8 hcop_sub (by decide)
    have hp8' : p % 8 = 5 := by simpa [Nat.ModEq] using hp8
    have hp4' : p % 4 = 1 := by omega
    have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
    have hm_dvd : m ∣ p + 1 := by
      have h1' : p + 1 ≡ (m - 1) + 1 [MOD m] := hpm.add_right 1
      rw [Nat.sub_add_cancel hm_pos] at h1'
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h1')
    have h2_dvd : 2 ∣ p + 1 := by omega
    have hn_dvd : n ∣ p + 1 := by
      rw [hnm]
      exact (Nat.coprime_two_left.mpr hm_odd).mul_dvd_of_dvd_of_dvd h2_dvd hm_dvd
    obtain ⟨d, hd⟩ := hn_dvd
    have hJ : jacobiSym (-(n : ℤ)) p = 1 := by
      have hn_eq : (-(n : ℤ)) = (-1 : ℤ) * 2 * (m : ℤ) := by omega
      rw [hn_eq, jacobiSym.mul_left, jacobiSym.mul_left,
        jacobiSym.at_neg_one hp_odd, ZMod.χ₄_nat_one_mod_four hp4',
        jacobiSym.at_two hp_odd, ZMod.χ₈_nat_eq_if_mod_eight]
      have hp2 : p % 2 ≠ 0 := by omega
      simp only [hp2, ite_false, hp8', one_mul]
      norm_num
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd hp4']
      obtain ⟨d', hd'⟩ := hm_dvd
      have hmod_z : (p : ℤ) % (m : ℤ) = (-1 : ℤ) % (m : ℤ) := by
        rw [← Int.ModEq]
        have : (p : ℤ) + 1 = (m : ℤ) * (d' : ℤ) := by exact_mod_cast hd'
        exact Int.modEq_iff_dvd.mpr ⟨-(d' : ℤ), by linarith⟩
      rw [jacobiSym.mod_left' hmod_z, jacobiSym.at_neg_one hm_odd,
        ZMod.χ₄_nat_three_mod_four (by omega)]
      norm_num
    have hcop_np : n.Coprime p := by
      rw [hnm, Nat.coprime_mul_iff_left]
      exact ⟨Nat.coprime_two_left.mpr hp_odd, (modEq_coprime hpm hcop_sub).symm⟩
    obtain ⟨e, he⟩ := exists_sq_neg_inv_mod_prime hp hcop_np hJ
    obtain ⟨f, hf⟩ := he
    refine ⟨p, d, e, f, by exact_mod_cast hp.pos, by omega, by linarith⟩

end OMA_H1

open Matrix in
theorem OMA.solution : OMA.R_oeis_a271724_R1.H1 := by
  intro n hn3 hn4 hn7
  have hn_pos : 0 < n := by omega
  obtain ⟨p, d, e, f, hp_pos, hnd, hfp⟩ := OMA_H1.exists_matrix_params hn_pos hn4 hn7
  let A : Matrix (Fin 3) (Fin 3) ℤ := ![![(n : ℤ), 1, 0], ![1, d, e], ![0, e, f]]
  have hA_sym : Aᵀ = A := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA_det : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [A]
    calc (n : ℤ) * d * f - (n : ℤ) * e * e - f
        = f * ((n : ℤ) * d - 1) - (n : ℤ) * e ^ 2 := by ring
      _ = 1 := by rw [hnd, hfp]
  have hA_pos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < OMA_H1.Q3 A v := by
    intro v hv
    have hv_eq : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    have hq : (n : ℤ) * p * OMA_H1.Q3 A v =
        p * ((n : ℤ) * v 0 + v 1) ^ 2 + (p * v 1 + (n : ℤ) * e * v 2) ^ 2 + (n : ℤ) * v 2 ^ 2 := by
      conv_lhs => rw [hv_eq]
      rw [OMA_H1.Q3_expand A hA_sym]
      simp [A]
      have hnd' : (n : ℤ) * d = p + 1 := by linarith
      have hfp' : f * p = (n : ℤ) * e ^ 2 + 1 := by linarith
      calc (n : ℤ) * p * ((n : ℤ) * v 0 ^ 2 + 2 * v 0 * v 1 + d * v 1 ^ 2 +
              2 * e * v 1 * v 2 + f * v 2 ^ 2)
          = (n : ℤ) ^ 2 * p * v 0 ^ 2 + 2 * (n : ℤ) * p * v 0 * v 1 +
            p * ((n : ℤ) * d) * v 1 ^ 2 + 2 * (n : ℤ) * p * e * v 1 * v 2 +
            (n : ℤ) * (f * p) * v 2 ^ 2 := by ring
        _ = (n : ℤ) ^ 2 * p * v 0 ^ 2 + 2 * (n : ℤ) * p * v 0 * v 1 +
            p * (p + 1) * v 1 ^ 2 + 2 * (n : ℤ) * p * e * v 1 * v 2 +
            (n : ℤ) * ((n : ℤ) * e ^ 2 + 1) * v 2 ^ 2 := by rw [hnd', hfp']
        _ = p * ((n : ℤ) * v 0 + v 1) ^ 2 + (p * v 1 + (n : ℤ) * e * v 2) ^ 2 +
            (n : ℤ) * v 2 ^ 2 := by ring
    have hnp_pos : 0 < (n : ℤ) * p := by positivity
    by_contra hle
    push Not at hle
    have hsum_le : p * ((n : ℤ) * v 0 + v 1) ^ 2 + (p * v 1 + (n : ℤ) * e * v 2) ^ 2 +
        (n : ℤ) * v 2 ^ 2 ≤ 0 := by nlinarith [hq, hnp_pos, hle]
    have h1 : 0 ≤ p * ((n : ℤ) * v 0 + v 1) ^ 2 := by positivity
    have h2 : 0 ≤ (p * v 1 + (n : ℤ) * e * v 2) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (n : ℤ) * v 2 ^ 2 := by positivity
    have hv2 : v 2 = 0 := by nlinarith
    have hv1 : v 1 = 0 := by
      have : (p * v 1 + (n : ℤ) * e * v 2) ^ 2 = 0 := by linarith
      rw [hv2] at this
      have : p * v 1 = 0 := by nlinarith
      exact (mul_eq_zero.mp this).resolve_left (by omega)
    have hv0 : v 0 = 0 := by
      have : p * ((n : ℤ) * v 0 + v 1) ^ 2 = 0 := by linarith
      rw [hv1] at this
      have : ((n : ℤ) * v 0 + 0) ^ 2 = 0 := (mul_eq_zero.mp this).resolve_left (by omega)
      have : (n : ℤ) * v 0 = 0 := by nlinarith
      exact (mul_eq_zero.mp this).resolve_left (by omega)
    apply hv
    ext i; fin_cases i <;> assumption
  obtain ⟨U, hU_det, hUAU⟩ := OMA_H1.unimodular_reduction_3d hA_sym hA_det hA_pos
  let V := U.adjugate
  have hUV : U * V = 1 := by
    simp [V, Matrix.mul_adjugate, hU_det]
  have hVV : Vᵀ * V = A := by
    calc Vᵀ * V = Vᵀ * 1 * V := by simp
      _ = Vᵀ * (Uᵀ * A * U) * V := by rw [hUAU]
      _ = (U * V)ᵀ * A * (U * V) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A := by rw [hUV]; simp
  have hV_det : V.det = 1 := by
    have h1 : (U * V).det = 1 := by rw [hUV]; simp
    rw [Matrix.det_mul, hU_det, one_mul] at h1
    exact h1
  refine ⟨(V 0 0).natAbs, (V 1 0).natAbs, (V 2 0).natAbs, ?_, ?_⟩
  · have h00 : (Vᵀ * V) 0 0 = (n : ℤ) := by
      rw [hVV]; rfl
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h00
    have hsq : ((V 0 0).natAbs : ℤ) ^ 2 + ((V 1 0).natAbs : ℤ) ^ 2 + ((V 2 0).natAbs : ℤ) ^ 2 =
        (n : ℤ) := by
      simpa [sq, Int.natAbs_sq] using h00
    exact_mod_cast hsq
  · set g := (V 0 0).natAbs.gcd ((V 1 0).natAbs.gcd (V 2 0).natAbs)
    have hd0 : (g : ℤ) ∣ V 0 0 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd1 : (g : ℤ) ∣ V 1 0 :=
      Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hd2 : (g : ℤ) ∣ V 2 0 :=
      Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have hdg : (g : ℤ) ∣ V.det := by
      rw [Matrix.det_fin_three]
      have hterm0 : (g : ℤ) ∣ V 0 0 * (V 1 1 * V 2 2 - V 1 2 * V 2 1) := dvd_mul_of_dvd_left hd0 _
      have hterm1 : (g : ℤ) ∣ V 1 0 * (V 0 1 * V 2 2 - V 0 2 * V 2 1) := dvd_mul_of_dvd_left hd1 _
      have hterm2 : (g : ℤ) ∣ V 2 0 * (V 0 1 * V 1 2 - V 0 2 * V 1 1) := dvd_mul_of_dvd_left hd2 _
      have hrew : V 0 0 * V 1 1 * V 2 2 - V 0 0 * V 1 2 * V 2 1 - V 0 1 * V 1 0 * V 2 2 +
          V 0 1 * V 1 2 * V 2 0 + V 0 2 * V 1 0 * V 2 1 - V 0 2 * V 1 1 * V 2 0 =
          V 0 0 * (V 1 1 * V 2 2 - V 1 2 * V 2 1) -
          V 1 0 * (V 0 1 * V 2 2 - V 0 2 * V 2 1) +
          V 2 0 * (V 0 1 * V 1 2 - V 0 2 * V 1 1) := by ring
      rw [hrew]
      exact dvd_add (dvd_sub hterm0 hterm1) hterm2
    rw [hV_det] at hdg
    have hg1 : g ∣ 1 := Int.natCast_dvd_natCast.mp hdg
    exact Nat.dvd_one.mp hg1
