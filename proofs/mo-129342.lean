import OMAStatements.S_mo_129342
import Mathlib

/-!
# Pairing columns of a realified complex matrix

Part 1. Let `J` be the matrix of the complex structure. `H = realify A B` and its transpose commute
with `J`, hence so do `H Hᵀ + a`, its inverse (which is `0` when the determinant vanishes) and the
covariance `C`. Also `C` is symmetric. The entry `(inl i, inl i)` of `C J = J C` then reads
`C (inl i) (inr i) = -C (inr i) (inl i) = -C (inl i) (inr i)`.

Part 2. For the example, `G = A + i B` is a `6 x 6` complex matrix made of two `3 x 3` blocks
`1 + i (Z - Zᵀ)` (with `Z` the cyclic shift) coupled by `(1 + i)/3` times the all-ones matrix.
* `Kq` is the realification of `(1 + G* G)⁻¹`; the kernel checks `Kq (1 + Hqᵀ Hq) = 1` (`F1`).
* By the push-through identity, `K (1 + Hᵀ H) = 1` gives `(H Hᵀ + 1)⁻¹ = 1 - H K Hᵀ` and then
  `covariance H 1 = K` (`cov_eq`).
* In `Kq`, every index `i` has minors `minor i j` that are smallest exactly for the two partners
  `j` joined to `i` by an imaginary part inside its block (entries `± 2/13`, against `1/26` and
  `± 1/12` elsewhere). The matching `m0` pairs every index with such a partner, so it minimises
  every factor of the cost at once (`F5`), hence the cost.
* A paired matching cannot use such partners throughout: if `x₁` goes to `y₂` then `y₁` goes to
  `x₂`, and both best partners `y₁, y₂` of `x₃` are taken; similarly if `x₁` goes to `y₃`
  (`F6`, a finite check). So some factor is strictly larger and the cost is strictly larger.
-/

namespace OMA.B129342

open OMA.S_mo_129342 Matrix

/-- Real part of the complex matrix `G` of the example. -/
def Aq : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 1/3, 1/3, 1/3;
     0, 1, 0, 1/3, 1/3, 1/3;
     0, 0, 1, 1/3, 1/3, 1/3;
     1/3, 1/3, 1/3, 1, 0, 0;
     1/3, 1/3, 1/3, 0, 1, 0;
     1/3, 1/3, 1/3, 0, 0, 1]

/-- Imaginary part of the complex matrix `G` of the example. -/
def Bq : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, 1, -1, 1/3, 1/3, 1/3;
     -1, 0, 1, 1/3, 1/3, 1/3;
     1, -1, 0, 1/3, 1/3, 1/3;
     -1/3, -1/3, -1/3, 0, 1, -1;
     -1/3, -1/3, -1/3, -1, 0, 1;
     -1/3, -1/3, -1/3, 1, -1, 0]

/-- Real part of `(1 + G* G)⁻¹`. -/
def Pq : Matrix (Fin 6) (Fin 6) ℚ :=
  !![11/26, 1/26, 1/26, -1/12, -1/12, -1/12;
     1/26, 11/26, 1/26, -1/12, -1/12, -1/12;
     1/26, 1/26, 11/26, -1/12, -1/12, -1/12;
     -1/12, -1/12, -1/12, 11/26, 1/26, 1/26;
     -1/12, -1/12, -1/12, 1/26, 11/26, 1/26;
     -1/12, -1/12, -1/12, 1/26, 1/26, 11/26]

/-- Imaginary part of `(1 + G* G)⁻¹`. -/
def Qq : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, -2/13, 2/13, -1/12, -1/12, -1/12;
     2/13, 0, -2/13, -1/12, -1/12, -1/12;
     -2/13, 2/13, 0, -1/12, -1/12, -1/12;
     1/12, 1/12, 1/12, 0, -2/13, 2/13;
     1/12, 1/12, 1/12, 2/13, 0, -2/13;
     1/12, 1/12, 1/12, -2/13, 2/13, 0]

def Hq : Matrix (V 6) (V 6) ℚ := fromBlocks Aq (-Bq) Bq Aq

def Kq : Matrix (V 6) (V 6) ℚ := fromBlocks Pq (-Qq) Qq Pq

def minorQ (i j : V 6) : ℚ := Kq i i * Kq j j - Kq i j * Kq j i

/-- The optimal matching: `x₁y₂, x₂y₃, x₃y₁, x₄y₅, x₅y₆, x₆y₄`. -/
def m0 : V 6 → V 6
  | .inl i => .inr (![1, 2, 0, 4, 5, 3] i)
  | .inr j => .inl (![2, 0, 1, 5, 3, 4] j)

theorem F1 : ∀ i j : V 6,
    (Kq * (1 + Hqᵀ * Hq)) i j = if i = j then 1 else 0 := by
  decide +kernel

theorem F1' : Kq * (1 + Hqᵀ * Hq) = 1 := by
  ext i j
  rw [F1 i j, Matrix.one_apply]

theorem F2 : ∀ p : V 6 × V 6, Kq p.1 p.2 = 0 ↔ p.2 = flip p.1 := by
  decide +kernel

theorem F3 : ∀ i j : V 6, i ≠ j → 0 < minorQ i j := by
  decide +kernel

theorem F4 : (∀ x : V 6, m0 (m0 x) = x) ∧ ∀ x : V 6, m0 x ≠ x := by
  decide +kernel

theorem F5 : ∀ i j : V 6, j ≠ i → minorQ i (m0 i) ≤ minorQ i j := by
  decide +kernel

set_option synthInstance.maxSize 8192 in
theorem F6 : ∀ a b c : V 6,
    (a ≠ Sum.inl 0 ∧ minorQ (Sum.inl 0) a ≤ minorQ (Sum.inl 0) (m0 (Sum.inl 0))) →
    (b ≠ Sum.inl 1 ∧ minorQ (Sum.inl 1) b ≤ minorQ (Sum.inl 1) (m0 (Sum.inl 1))) →
    (c ≠ Sum.inl 2 ∧ minorQ (Sum.inl 2) c ≤ minorQ (Sum.inl 2) (m0 (Sum.inl 2))) →
    a ≠ b → a ≠ c → b ≠ c →
    (flip a = Sum.inl 1 → b = Sum.inr 0) → (flip a = Sum.inl 2 → c = Sum.inr 0) → False := by
  decide +kernel

/-- The matrix of the complex structure. -/
def Jm (R : Type) [CommRing R] (n : ℕ) : Matrix (V n) (V n) R := fromBlocks 0 (-1) 1 0

theorem realify_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    realify A B * Jm ℝ n = Jm ℝ n * realify A B := by
  unfold realify Jm
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

theorem realify_transpose {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (realify A B)ᵀ = realify Aᵀ (-Bᵀ) := by
  unfold realify
  rw [Matrix.fromBlocks_transpose]
  simp

theorem inv_comm {m : Type} [Fintype m] [DecidableEq m] (N J : Matrix m m ℝ)
    (h : N * J = J * N) : N⁻¹ * J = J * N⁻¹ := by
  by_cases hd : IsUnit N.det
  · calc N⁻¹ * J = N⁻¹ * J * (N * N⁻¹) := by rw [Matrix.mul_nonsing_inv N hd, Matrix.mul_one]
      _ = N⁻¹ * (J * N) * N⁻¹ := by simp only [Matrix.mul_assoc]
      _ = N⁻¹ * (N * J) * N⁻¹ := by rw [h]
      _ = (N⁻¹ * N) * J * N⁻¹ := by simp only [Matrix.mul_assoc]
      _ = J * N⁻¹ := by rw [Matrix.nonsing_inv_mul N hd, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit N hd, Matrix.zero_mul, Matrix.mul_zero]

theorem cov_comm {n : ℕ} (H J : Matrix (V n) (V n) ℝ) (a : ℝ) (h1 : H * J = J * H)
    (h2 : Hᵀ * J = J * Hᵀ) : covariance H a * J = J * covariance H a := by
  have e1 : H * Hᵀ * J = J * (H * Hᵀ) := by
    calc H * Hᵀ * J = H * (Hᵀ * J) := Matrix.mul_assoc _ _ _
      _ = H * (J * Hᵀ) := by rw [h2]
      _ = (H * J) * Hᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (J * H) * Hᵀ := by rw [h1]
      _ = J * (H * Hᵀ) := Matrix.mul_assoc _ _ _
  have hN : (H * Hᵀ + a • (1 : Matrix (V n) (V n) ℝ)) * J =
      J * (H * Hᵀ + a • (1 : Matrix (V n) (V n) ℝ)) := by
    rw [Matrix.add_mul, Matrix.mul_add, e1]
    simp
  have hI := inv_comm _ J hN
  have e2 : Hᵀ * (H * Hᵀ + a • (1 : Matrix (V n) (V n) ℝ))⁻¹ * H * J =
      J * (Hᵀ * (H * Hᵀ + a • (1 : Matrix (V n) (V n) ℝ))⁻¹ * H) := by
    generalize (H * Hᵀ + a • (1 : Matrix (V n) (V n) ℝ))⁻¹ = X at hI ⊢
    calc Hᵀ * X * H * J = Hᵀ * X * (H * J) := Matrix.mul_assoc _ _ _
      _ = Hᵀ * X * (J * H) := by rw [h1]
      _ = Hᵀ * (X * J) * H := by simp only [Matrix.mul_assoc]
      _ = Hᵀ * (J * X) * H := by rw [hI]
      _ = (Hᵀ * J) * X * H := by simp only [Matrix.mul_assoc]
      _ = (J * Hᵀ) * X * H := by rw [h2]
      _ = J * (Hᵀ * X * H) := by simp only [Matrix.mul_assoc]
  unfold covariance
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, e2]

theorem cov_symm {n : ℕ} (H : Matrix (V n) (V n) ℝ) (a : ℝ) :
    (covariance H a)ᵀ = covariance H a := by
  have hNt : (H * Hᵀ + a • (1 : Matrix (V n) (V n) ℝ))ᵀ =
      H * Hᵀ + a • (1 : Matrix (V n) (V n) ℝ) := by
    simp [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul]
  unfold covariance
  calc (1 - Hᵀ * (H * Hᵀ + a • (1 : Matrix (V n) (V n) ℝ))⁻¹ * H)ᵀ
      = 1 - (Hᵀ * (H * Hᵀ + a • (1 : Matrix (V n) (V n) ℝ))⁻¹ * H)ᵀ := by
        rw [Matrix.transpose_sub, Matrix.transpose_one]
    _ = 1 - Hᵀ * (((H * Hᵀ + a • (1 : Matrix (V n) (V n) ℝ))⁻¹)ᵀ * Hᵀᵀ) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul]
    _ = 1 - Hᵀ * ((H * Hᵀ + a • (1 : Matrix (V n) (V n) ℝ))⁻¹ * H) := by
        rw [Matrix.transpose_nonsing_inv, hNt, Matrix.transpose_transpose]
    _ = 1 - Hᵀ * (H * Hᵀ + a • (1 : Matrix (V n) (V n) ℝ))⁻¹ * H := by
        rw [Matrix.mul_assoc]

theorem part1 : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (i : Fin n),
    covariance (realify A B) a (.inl i) (.inr i) = 0 := by
  intro n A B a i
  have h1 := realify_comm A B
  have h2 : (realify A B)ᵀ * Jm ℝ n = Jm ℝ n * (realify A B)ᵀ := by
    rw [realify_transpose]
    exact realify_comm _ _
  have hc := cov_comm (realify A B) (Jm ℝ n) a h1 h2
  have hs := cov_symm (realify A B) a
  generalize covariance (realify A B) a = C at hc hs ⊢
  have e1 := congrFun (congrFun hc (Sum.inl i)) (Sum.inl i)
  have e2 := congrFun (congrFun hs (Sum.inl i)) (Sum.inr i)
  rw [Matrix.transpose_apply] at e2
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Jm, Matrix.one_apply] at e1
  linarith

/-- If `K (1 + Hᵀ H) = 1` then the covariance with parameter `1` is `K`. -/
theorem cov_eq {n : ℕ} (H K : Matrix (V n) (V n) ℝ) (hK : K * (1 + Hᵀ * H) = 1) :
    covariance H 1 = K := by
  have hK' : (1 + Hᵀ * H) * K = 1 := mul_eq_one_comm.mp hK
  have e1 : Hᵀ * H * K = 1 - K := by
    rw [Matrix.add_mul, Matrix.one_mul] at hK'
    rw [← hK']
    abel
  have e2 : K * (Hᵀ * H) = 1 - K := by
    rw [Matrix.mul_add, Matrix.mul_one] at hK
    rw [← hK]
    abel
  have e4 : H * Hᵀ * (H * K * Hᵀ) = H * Hᵀ - H * K * Hᵀ := by
    calc H * Hᵀ * (H * K * Hᵀ) = H * (Hᵀ * H * K) * Hᵀ := by simp only [Matrix.mul_assoc]
      _ = H * (1 - K) * Hᵀ := by rw [e1]
      _ = H * Hᵀ - H * K * Hᵀ := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hinv : (H * Hᵀ + (1 : ℝ) • (1 : Matrix (V n) (V n) ℝ))⁻¹ = 1 - H * K * Hᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [one_smul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, e4]
    abel
  have e3 : Hᵀ * (1 - H * K * Hᵀ) * H = Hᵀ * H - Hᵀ * H * K * (Hᵀ * H) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  unfold covariance
  rw [hinv, e3, e1, Matrix.sub_mul, Matrix.one_mul, e2]
  abel

theorem hH : realify (Aq.map (Rat.castHom ℝ)) (Bq.map (Rat.castHom ℝ)) =
    Hq.map (Rat.castHom ℝ) := by
  unfold realify Hq
  rw [Matrix.fromBlocks_map]
  congr 1
  ext i j
  simp

theorem hKH : (Kq.map (Rat.castHom ℝ)) *
    (1 + (Hq.map (Rat.castHom ℝ))ᵀ * (Hq.map (Rat.castHom ℝ))) = 1 := by
  have h2 := congrArg (Rat.castHom ℝ).mapMatrix F1'
  rw [map_mul, map_add, map_one, map_mul] at h2
  exact h2

theorem hCov : covariance (realify (Aq.map (Rat.castHom ℝ)) (Bq.map (Rat.castHom ℝ))) 1 =
    Kq.map (Rat.castHom ℝ) := by
  rw [hH]
  exact cov_eq _ _ hKH

theorem minor_cast (C : Matrix (V 6) (V 6) ℝ) (hC : ∀ i j, C i j = ((Kq i j : ℚ) : ℝ))
    (i j : V 6) : minor C i j = ((minorQ i j : ℚ) : ℝ) := by
  unfold minor minorQ
  rw [hC i i, hC j j, hC i j, hC j i]
  push_cast
  ring

theorem props (C : Matrix (V 6) (V 6) ℝ) (hC : ∀ i j, C i j = ((Kq i j : ℚ) : ℝ)) :
    (∀ i j, C i j = 0 ↔ j = flip i) ∧
    (∀ i j, i ≠ j → 0 < minor C i j) ∧
    ∃ m, matching m ∧ (∀ m', matching m' → costSq C m ≤ costSq C m') ∧
      (∀ m', matching m' → paired m' → costSq C m < costSq C m') := by
  have hpos : ∀ i j : V 6, i ≠ j → 0 < minor C i j := by
    intro i j hij
    rw [minor_cast C hC]
    exact_mod_cast F3 i j hij
  refine ⟨?_, hpos, m0, ⟨F4.1, F4.2⟩, ?_, ?_⟩
  · intro i j
    rw [hC]
    exact Rat.cast_eq_zero.trans (F2 (i, j))
  · intro m' hm'
    unfold costSq
    apply Finset.prod_le_prod
    · intro i _
      exact (hpos i (m0 i) (F4.2 i).symm).le
    · intro i _
      rw [minor_cast C hC, minor_cast C hC]
      exact_mod_cast F5 i (m' i) (hm'.2 i)
  · intro m' hm' hp
    unfold costSq
    apply Finset.prod_lt_prod
    · intro i _
      exact hpos i (m0 i) (F4.2 i).symm
    · intro i _
      rw [minor_cast C hC, minor_cast C hC]
      exact_mod_cast F5 i (m' i) (hm'.2 i)
    · by_contra hcon
      have key : ∀ i : V 6, minorQ i (m' i) ≤ minorQ i (m0 i) := by
        intro i
        have h : minor C i (m' i) ≤ minor C i (m0 i) :=
          not_lt.mp (fun hlt => hcon ⟨i, Finset.mem_univ i, hlt⟩)
        rw [minor_cast C hC, minor_cast C hC] at h
        exact_mod_cast h
      have hinj : Function.Injective m' := hm'.1.injective
      have hfl : m' (flip (m' (Sum.inl 0))) = Sum.inr 0 := by
        have h := hp (m' (Sum.inl 0))
        rw [hm'.1 (Sum.inl 0)] at h
        exact h
      exact F6 (m' (Sum.inl 0)) (m' (Sum.inl 1)) (m' (Sum.inl 2))
        ⟨hm'.2 _, key _⟩ ⟨hm'.2 _, key _⟩ ⟨hm'.2 _, key _⟩
        (fun h => absurd (hinj h) (by decide)) (fun h => absurd (hinj h) (by decide))
        (fun h => absurd (hinj h) (by decide))
        (fun h => by rw [h] at hfl; exact hfl) (fun h => by rw [h] at hfl; exact hfl)

end OMA.B129342

open OMA.S_mo_129342 OMA.B129342 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_129342.main := by
  refine ⟨part1, Aq.map (Rat.castHom ℝ), Bq.map (Rat.castHom ℝ), ?_⟩
  exact props _ (fun i j => by rw [hCov]; rfl)
