import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R2
import Mathlib

namespace OMA.U4
open Finset

theorem cs_step {X Y : Type*} [Fintype X] [Fintype Y] (A : X → ℝ) (B : X → Y → ℝ)
    (hA : ∀ x, |A x| ≤ 1) :
    (∑ x, A x * ∑ y, B x y) ^ 2 ≤
      (Fintype.card X : ℝ) * ∑ q : X × Y × Y, B q.1 q.2.1 * B q.1 q.2.2 := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X) A (fun x => ∑ y, B x y)
  have h2 : ∑ x, A x ^ 2 ≤ (Fintype.card X : ℝ) := by
    calc ∑ x, A x ^ 2 ≤ ∑ _x : X, (1 : ℝ) := Finset.sum_le_sum (fun x _ => by
            have := hA x
            rw [abs_le] at this
            nlinarith [this.1, this.2])
      _ = Fintype.card X := by simp
  have h3 : ∑ x, (∑ y, B x y) ^ 2 = ∑ q : X × Y × Y, B q.1 q.2.1 * B q.1 q.2.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
  have h4 : 0 ≤ ∑ x, (∑ y, B x y) ^ 2 := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  calc (∑ x, A x * ∑ y, B x y) ^ 2 ≤ (∑ x, A x ^ 2) * ∑ x, (∑ y, B x y) ^ 2 := h1
    _ ≤ Fintype.card X * ∑ x, (∑ y, B x y) ^ 2 := mul_le_mul_of_nonneg_right h2 h4
    _ = _ := by rw [h3]

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb

theorem rot1 {G : Type*} [Fintype G] (F : G → G → ℝ) :
    ∑ a, ∑ b1, F a b1 = ∑ b1, ∑ a, F a b1 := by
  exact Finset.sum_comm

theorem rot2 {G : Type*} [Fintype G] (F : G → G → G → ℝ) :
    ∑ a, ∑ b1, ∑ b2, F a b1 b2 = ∑ b1, ∑ b2, ∑ a, F a b1 b2 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b1 _ => rot1 (fun a b2 => F a b1 b2))

theorem rot3 {G : Type*} [Fintype G] (F : G → G → G → G → ℝ) :
    ∑ a, ∑ b1, ∑ b2, ∑ b3, F a b1 b2 b3 = ∑ b1, ∑ b2, ∑ b3, ∑ a, F a b1 b2 b3 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b1 _ => rot2 (fun a b2 b3 => F a b1 b2 b3))

theorem rot4 {G : Type*} [Fintype G] (F : G → G → G → G → G → ℝ) :
    ∑ a, ∑ b1, ∑ b2, ∑ b3, ∑ b4, F a b1 b2 b3 b4 = ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ a, F a b1 b2 b3 b4 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b1 _ => rot3 (fun a b2 b3 b4 => F a b1 b2 b3 b4))

def E0 (G : Type*) : (G × G × G) × G × G ≃ (G × G × G × G) × G where
  toFun q := ((q.2.1, q.2.2, q.1.2.1, q.1.2.2), q.1.1)
  invFun r := ((r.2, r.1.2.2.1, r.1.2.2.2), r.1.1, r.1.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def E1 (G : Type*) : (G × G × G × G) × G × G ≃ (G × G × G × G × G) × G where
  toFun q := ((q.1.1, q.1.2.1, q.2.1, q.2.2, q.1.2.2.2), q.1.2.2.1)
  invFun r := ((r.1.1, r.1.2.1, r.2, r.1.2.2.2.2), r.1.2.2.1, r.1.2.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def E2 (G : Type*) : (G × G × G × G × G) × G × G ≃ (G × G × G × G × G × G) × G where
  toFun q := ((q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.2.1, q.2.2), q.1.2.2.2.2)
  invFun r := ((r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.2), r.1.2.2.2.2.1, r.1.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def EF (G : Type*) : (G × G × G × G × G × G) × G × G ≃ G × G × G × G × G × G × G × G where
  toFun q := (q.1.2.2.1, q.1.2.2.2.2.1, q.2.1, q.1.1, q.1.2.1, q.1.2.2.2.1, q.1.2.2.2.2.2, q.2.2)
  invFun r := ((r.2.2.2.1, r.2.2.2.2.1, r.1, r.2.2.2.2.2.1, r.2.1, r.2.2.2.2.2.2.1), r.2.2.1, r.2.2.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem box {G : Type*} [Fintype G] (F0 F1 F2 F3 : G → G → G → ℝ) (K : G → G → G → G → ℝ)
    (h0 : ∀ a0 a1 a2, |F0 a0 a1 a2| ≤ 1) (h1 : ∀ a0 a1 a2, |F1 a0 a1 a2| ≤ 1) (h2 : ∀ a0 a1 a2, |F2 a0 a1 a2| ≤ 1) (h3 : ∀ a0 a1 a2, |F3 a0 a1 a2| ≤ 1) :
    (∑ x : G × G × G, (F0 x.1 x.2.1 x.2.2) * ∑ y, F1 y x.2.1 x.2.2 * F2 y x.1 x.2.2 * F3 y x.1 x.2.1 * K y x.1 x.2.1 x.2.2) ^ 16 ≤
      (Fintype.card G : ℝ) ^ 56 *
      ∑ y1, ∑ y2, ∑ y3, ∑ y0, ∑ z0, ∑ z1, ∑ z2, ∑ z3, 
        (K y0 y1 y2 y3 * K y0 y1 z2 y3 * K y0 z1 y2 y3 * K y0 z1 z2 y3 * K z0 y1 y2 y3 * K z0 y1 z2 y3 * K z0 z1 y2 y3 * K z0 z1 z2 y3) * (K y0 y1 y2 z3 * K y0 y1 z2 z3 * K y0 z1 y2 z3 * K y0 z1 z2 z3 * K z0 y1 y2 z3 * K z0 y1 z2 z3 * K z0 z1 y2 z3 * K z0 z1 z2 z3) := by
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set S0 := ∑ x : G × G × G, (F0 x.1 x.2.1 x.2.2) * ∑ y, F1 y x.2.1 x.2.2 * F2 y x.1 x.2.2 * F3 y x.1 x.2.1 * K y x.1 x.2.1 x.2.2 with hS0
  have s0 := cs_step (X := G × G × G) (Y := G) (fun x => F0 x.1 x.2.1 x.2.2)
    (fun x y => F1 y x.2.1 x.2.2 * F2 y x.1 x.2.2 * F3 y x.1 x.2.1 * K y x.1 x.2.1 x.2.2)
    (fun x => (h0 _ _ _))
  simp only [Fintype.card_prod, Nat.cast_mul] at s0
  set S1 := ∑ x : G × G × G × G, (F1 x.1 x.2.2.1 x.2.2.2 * F1 x.2.1 x.2.2.1 x.2.2.2) * ∑ y, F2 x.1 y x.2.2.2 * F3 x.1 y x.2.2.1 * K x.1 y x.2.2.1 x.2.2.2 * F2 x.2.1 y x.2.2.2 * F3 x.2.1 y x.2.2.1 * K x.2.1 y x.2.2.1 x.2.2.2 with hS1
  have e0 : ∑ q : (G × G × G) × G × G, (F1 q.2.1 q.1.2.1 q.1.2.2 * F2 q.2.1 q.1.1 q.1.2.2 * F3 q.2.1 q.1.1 q.1.2.1 * K q.2.1 q.1.1 q.1.2.1 q.1.2.2) * (F1 q.2.2 q.1.2.1 q.1.2.2 * F2 q.2.2 q.1.1 q.1.2.2 * F3 q.2.2 q.1.1 q.1.2.1 * K q.2.2 q.1.1 q.1.2.1 q.1.2.2) = S1 := by
    rw [hS1]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (E0 G) _ _ (fun q => ?_)
    rcases q with ⟨⟨y1, y2, y3⟩, y0, z0⟩
    simp only [E0, Equiv.coe_fn_mk]
    ring
  rw [e0, ← hn] at s0
  have s1 := cs_step (X := G × G × G × G) (Y := G) (fun x => F1 x.1 x.2.2.1 x.2.2.2 * F1 x.2.1 x.2.2.1 x.2.2.2)
    (fun x y => F2 x.1 y x.2.2.2 * F3 x.1 y x.2.2.1 * K x.1 y x.2.2.1 x.2.2.2 * F2 x.2.1 y x.2.2.2 * F3 x.2.1 y x.2.2.1 * K x.2.1 y x.2.2.1 x.2.2.2)
    (fun x => abs_mul_le_one (h1 _ _ _) (h1 _ _ _))
  simp only [Fintype.card_prod, Nat.cast_mul] at s1
  set S2 := ∑ x : G × G × G × G × G, (F2 x.1 x.2.2.1 x.2.2.2.2 * F2 x.1 x.2.2.2.1 x.2.2.2.2 * F2 x.2.1 x.2.2.1 x.2.2.2.2 * F2 x.2.1 x.2.2.2.1 x.2.2.2.2) * ∑ y, F3 x.1 x.2.2.1 y * K x.1 x.2.2.1 y x.2.2.2.2 * F3 x.1 x.2.2.2.1 y * K x.1 x.2.2.2.1 y x.2.2.2.2 * F3 x.2.1 x.2.2.1 y * K x.2.1 x.2.2.1 y x.2.2.2.2 * F3 x.2.1 x.2.2.2.1 y * K x.2.1 x.2.2.2.1 y x.2.2.2.2 with hS2
  have e1 : ∑ q : (G × G × G × G) × G × G, (F2 q.1.1 q.2.1 q.1.2.2.2 * F3 q.1.1 q.2.1 q.1.2.2.1 * K q.1.1 q.2.1 q.1.2.2.1 q.1.2.2.2 * F2 q.1.2.1 q.2.1 q.1.2.2.2 * F3 q.1.2.1 q.2.1 q.1.2.2.1 * K q.1.2.1 q.2.1 q.1.2.2.1 q.1.2.2.2) * (F2 q.1.1 q.2.2 q.1.2.2.2 * F3 q.1.1 q.2.2 q.1.2.2.1 * K q.1.1 q.2.2 q.1.2.2.1 q.1.2.2.2 * F2 q.1.2.1 q.2.2 q.1.2.2.2 * F3 q.1.2.1 q.2.2 q.1.2.2.1 * K q.1.2.1 q.2.2 q.1.2.2.1 q.1.2.2.2) = S2 := by
    rw [hS2]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (E1 G) _ _ (fun q => ?_)
    rcases q with ⟨⟨y0, z0, y2, y3⟩, y1, z1⟩
    simp only [E1, Equiv.coe_fn_mk]
    ring
  rw [e1, ← hn] at s1
  have s2 := cs_step (X := G × G × G × G × G) (Y := G) (fun x => F2 x.1 x.2.2.1 x.2.2.2.2 * F2 x.1 x.2.2.2.1 x.2.2.2.2 * F2 x.2.1 x.2.2.1 x.2.2.2.2 * F2 x.2.1 x.2.2.2.1 x.2.2.2.2)
    (fun x y => F3 x.1 x.2.2.1 y * K x.1 x.2.2.1 y x.2.2.2.2 * F3 x.1 x.2.2.2.1 y * K x.1 x.2.2.2.1 y x.2.2.2.2 * F3 x.2.1 x.2.2.1 y * K x.2.1 x.2.2.1 y x.2.2.2.2 * F3 x.2.1 x.2.2.2.1 y * K x.2.1 x.2.2.2.1 y x.2.2.2.2)
    (fun x => abs_mul_le_one (abs_mul_le_one (abs_mul_le_one (h2 _ _ _) (h2 _ _ _)) (h2 _ _ _)) (h2 _ _ _))
  simp only [Fintype.card_prod, Nat.cast_mul] at s2
  set S3 := ∑ x : G × G × G × G × G × G, (F3 x.1 x.2.2.1 x.2.2.2.2.1 * F3 x.1 x.2.2.1 x.2.2.2.2.2 * F3 x.1 x.2.2.2.1 x.2.2.2.2.1 * F3 x.1 x.2.2.2.1 x.2.2.2.2.2 * F3 x.2.1 x.2.2.1 x.2.2.2.2.1 * F3 x.2.1 x.2.2.1 x.2.2.2.2.2 * F3 x.2.1 x.2.2.2.1 x.2.2.2.2.1 * F3 x.2.1 x.2.2.2.1 x.2.2.2.2.2) * ∑ y, K x.1 x.2.2.1 x.2.2.2.2.1 y * K x.1 x.2.2.1 x.2.2.2.2.2 y * K x.1 x.2.2.2.1 x.2.2.2.2.1 y * K x.1 x.2.2.2.1 x.2.2.2.2.2 y * K x.2.1 x.2.2.1 x.2.2.2.2.1 y * K x.2.1 x.2.2.1 x.2.2.2.2.2 y * K x.2.1 x.2.2.2.1 x.2.2.2.2.1 y * K x.2.1 x.2.2.2.1 x.2.2.2.2.2 y with hS3
  have e2 : ∑ q : (G × G × G × G × G) × G × G, (F3 q.1.1 q.1.2.2.1 q.2.1 * K q.1.1 q.1.2.2.1 q.2.1 q.1.2.2.2.2 * F3 q.1.1 q.1.2.2.2.1 q.2.1 * K q.1.1 q.1.2.2.2.1 q.2.1 q.1.2.2.2.2 * F3 q.1.2.1 q.1.2.2.1 q.2.1 * K q.1.2.1 q.1.2.2.1 q.2.1 q.1.2.2.2.2 * F3 q.1.2.1 q.1.2.2.2.1 q.2.1 * K q.1.2.1 q.1.2.2.2.1 q.2.1 q.1.2.2.2.2) * (F3 q.1.1 q.1.2.2.1 q.2.2 * K q.1.1 q.1.2.2.1 q.2.2 q.1.2.2.2.2 * F3 q.1.1 q.1.2.2.2.1 q.2.2 * K q.1.1 q.1.2.2.2.1 q.2.2 q.1.2.2.2.2 * F3 q.1.2.1 q.1.2.2.1 q.2.2 * K q.1.2.1 q.1.2.2.1 q.2.2 q.1.2.2.2.2 * F3 q.1.2.1 q.1.2.2.2.1 q.2.2 * K q.1.2.1 q.1.2.2.2.1 q.2.2 q.1.2.2.2.2) = S3 := by
    rw [hS3]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (E2 G) _ _ (fun q => ?_)
    rcases q with ⟨⟨y0, z0, y1, z1, y3⟩, y2, z2⟩
    simp only [E2, Equiv.coe_fn_mk]
    ring
  rw [e2, ← hn] at s2
  have s3 := cs_step (X := G × G × G × G × G × G) (Y := G) (fun x => F3 x.1 x.2.2.1 x.2.2.2.2.1 * F3 x.1 x.2.2.1 x.2.2.2.2.2 * F3 x.1 x.2.2.2.1 x.2.2.2.2.1 * F3 x.1 x.2.2.2.1 x.2.2.2.2.2 * F3 x.2.1 x.2.2.1 x.2.2.2.2.1 * F3 x.2.1 x.2.2.1 x.2.2.2.2.2 * F3 x.2.1 x.2.2.2.1 x.2.2.2.2.1 * F3 x.2.1 x.2.2.2.1 x.2.2.2.2.2)
    (fun x y => K x.1 x.2.2.1 x.2.2.2.2.1 y * K x.1 x.2.2.1 x.2.2.2.2.2 y * K x.1 x.2.2.2.1 x.2.2.2.2.1 y * K x.1 x.2.2.2.1 x.2.2.2.2.2 y * K x.2.1 x.2.2.1 x.2.2.2.2.1 y * K x.2.1 x.2.2.1 x.2.2.2.2.2 y * K x.2.1 x.2.2.2.1 x.2.2.2.2.1 y * K x.2.1 x.2.2.2.1 x.2.2.2.2.2 y)
    (fun x => abs_mul_le_one (abs_mul_le_one (abs_mul_le_one (abs_mul_le_one (abs_mul_le_one (abs_mul_le_one (abs_mul_le_one (h3 _ _ _) (h3 _ _ _)) (h3 _ _ _)) (h3 _ _ _)) (h3 _ _ _)) (h3 _ _ _)) (h3 _ _ _)) (h3 _ _ _))
  simp only [Fintype.card_prod, Nat.cast_mul] at s3
  set S4 := ∑ y1, ∑ y2, ∑ y3, ∑ y0, ∑ z0, ∑ z1, ∑ z2, ∑ z3, 
        (K y0 y1 y2 y3 * K y0 y1 z2 y3 * K y0 z1 y2 y3 * K y0 z1 z2 y3 * K z0 y1 y2 y3 * K z0 y1 z2 y3 * K z0 z1 y2 y3 * K z0 z1 z2 y3) * (K y0 y1 y2 z3 * K y0 y1 z2 z3 * K y0 z1 y2 z3 * K y0 z1 z2 z3 * K z0 y1 y2 z3 * K z0 y1 z2 z3 * K z0 z1 y2 z3 * K z0 z1 z2 z3) with hS4
  have e3 : ∑ q : (G × G × G × G × G × G) × G × G, (K q.1.1 q.1.2.2.1 q.1.2.2.2.2.1 q.2.1 * K q.1.1 q.1.2.2.1 q.1.2.2.2.2.2 q.2.1 * K q.1.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.2.1 * K q.1.1 q.1.2.2.2.1 q.1.2.2.2.2.2 q.2.1 * K q.1.2.1 q.1.2.2.1 q.1.2.2.2.2.1 q.2.1 * K q.1.2.1 q.1.2.2.1 q.1.2.2.2.2.2 q.2.1 * K q.1.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.2.1 * K q.1.2.1 q.1.2.2.2.1 q.1.2.2.2.2.2 q.2.1) * (K q.1.1 q.1.2.2.1 q.1.2.2.2.2.1 q.2.2 * K q.1.1 q.1.2.2.1 q.1.2.2.2.2.2 q.2.2 * K q.1.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.2.2 * K q.1.1 q.1.2.2.2.1 q.1.2.2.2.2.2 q.2.2 * K q.1.2.1 q.1.2.2.1 q.1.2.2.2.2.1 q.2.2 * K q.1.2.1 q.1.2.2.1 q.1.2.2.2.2.2 q.2.2 * K q.1.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.2.2 * K q.1.2.1 q.1.2.2.2.1 q.1.2.2.2.2.2 q.2.2) = S4 := by
    rw [hS4]
    simp only [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (EF G) _ _ (fun q => ?_)
    rcases q with ⟨⟨y0, z0, y1, z1, y2, z2⟩, y3, z3⟩
    simp only [EF, Equiv.coe_fn_mk]
  rw [e3, ← hn] at s3
  have t3 : S3 ^ 2 ≤ n ^ 6 * S4 := by
    calc S3 ^ 2 ≤ n * (n * (n * (n * (n * n)))) * S4 := s3
      _ = _ := by ring
  have t2 : S2 ^ 4 ≤ n ^ 16 * S4 := by
    have a : (S2 ^ 2) ^ 2 ≤ (n * (n * (n * (n * n))) * S3) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg S2) s2 2
    have b : n ^ 10 * S3 ^ 2 ≤ n ^ 10 * (n ^ 6 * S4) :=
      mul_le_mul_of_nonneg_left t3 (pow_nonneg hn0 _)
    calc S2 ^ 4 = (S2 ^ 2) ^ 2 := by ring
      _ ≤ (n * (n * (n * (n * n))) * S3) ^ 2 := a
      _ = n ^ 10 * S3 ^ 2 := by ring
      _ ≤ n ^ 10 * (n ^ 6 * S4) := b
      _ = _ := by ring
  have t1 : S1 ^ 8 ≤ n ^ 32 * S4 := by
    have a : (S1 ^ 2) ^ 4 ≤ (n * (n * (n * n)) * S2) ^ 4 :=
      pow_le_pow_left₀ (sq_nonneg S1) s1 4
    have b : n ^ 16 * S2 ^ 4 ≤ n ^ 16 * (n ^ 16 * S4) :=
      mul_le_mul_of_nonneg_left t2 (pow_nonneg hn0 _)
    calc S1 ^ 8 = (S1 ^ 2) ^ 4 := by ring
      _ ≤ (n * (n * (n * n)) * S2) ^ 4 := a
      _ = n ^ 16 * S2 ^ 4 := by ring
      _ ≤ n ^ 16 * (n ^ 16 * S4) := b
      _ = _ := by ring
  have t0 : S0 ^ 16 ≤ n ^ 56 * S4 := by
    have a : (S0 ^ 2) ^ 8 ≤ (n * (n * n) * S1) ^ 8 :=
      pow_le_pow_left₀ (sq_nonneg S0) s0 8
    have b : n ^ 24 * S1 ^ 8 ≤ n ^ 24 * (n ^ 32 * S4) :=
      mul_le_mul_of_nonneg_left t1 (pow_nonneg hn0 _)
    calc S0 ^ 16 = (S0 ^ 2) ^ 8 := by ring
      _ ≤ (n * (n * n) * S1) ^ 8 := a
      _ = n ^ 24 * S1 ^ 8 := by ring
      _ ≤ n ^ 24 * (n ^ 32 * S4) := b
      _ = _ := by ring
  exact t0

def V {p : ℕ} (f : ZMod p → ℝ) (x h1 h2 h3 h4 : ZMod p) : ℝ :=
  f x * f (x + h1) * f (x + h2) * f (x + h1 + h2) * f (x + h3) * f (x + h1 + h3) * f (x + h2 + h3) * f (x + h1 + h2 + h3) * f (x + h4) * f (x + h1 + h4) * f (x + h2 + h4) * f (x + h1 + h2 + h4) * f (x + h3 + h4) * f (x + h1 + h3 + h4) * f (x + h2 + h3 + h4) * f (x + h1 + h2 + h3 + h4)

theorem bij_affine {p : ℕ} [Fact p.Prime] (c t : ZMod p) (hc : c ≠ 0) :
    Function.Bijective (fun y : ZMod p => c * y + t) :=
  Finite.injective_iff_bijective.mp (fun y y' h => by
    have h' : c * y = c * y' := add_right_cancel h
    exact mul_left_cancel₀ hc h')

theorem bij_scale_sub {p : ℕ} [Fact p.Prime] (c t : ZMod p) (hc : c ≠ 0) :
    Function.Bijective (fun y : ZMod p => c * (y - t)) :=
  Finite.injective_iff_bijective.mp (fun y y' h => by
    have h' : y - t = y' - t := mul_left_cancel₀ hc h
    exact sub_left_injective h')

theorem unfold_box {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (c0 c1 c2 c3 : ZMod p)
    (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (hc3 : c3 ≠ 0) :
    ∑ y1 : ZMod p, ∑ y2 : ZMod p, ∑ y3 : ZMod p, ∑ y0 : ZMod p, ∑ z0 : ZMod p, ∑ z1 : ZMod p, ∑ z2 : ZMod p, ∑ z3 : ZMod p, 
      (f (c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3))) * f (c0 * y0 + (c1 * y1 + (c2 * z2 + c3 * y3))) * f (c0 * y0 + (c1 * z1 + (c2 * y2 + c3 * y3))) * f (c0 * y0 + (c1 * z1 + (c2 * z2 + c3 * y3))) * f (c0 * z0 + (c1 * y1 + (c2 * y2 + c3 * y3))) * f (c0 * z0 + (c1 * y1 + (c2 * z2 + c3 * y3))) * f (c0 * z0 + (c1 * z1 + (c2 * y2 + c3 * y3))) * f (c0 * z0 + (c1 * z1 + (c2 * z2 + c3 * y3)))) * (f (c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * z3))) * f (c0 * y0 + (c1 * y1 + (c2 * z2 + c3 * z3))) * f (c0 * y0 + (c1 * z1 + (c2 * y2 + c3 * z3))) * f (c0 * y0 + (c1 * z1 + (c2 * z2 + c3 * z3))) * f (c0 * z0 + (c1 * y1 + (c2 * y2 + c3 * z3))) * f (c0 * z0 + (c1 * y1 + (c2 * z2 + c3 * z3))) * f (c0 * z0 + (c1 * z1 + (c2 * y2 + c3 * z3))) * f (c0 * z0 + (c1 * z1 + (c2 * z2 + c3 * z3))))
    = (p : ℝ) ^ 3 * ∑ x, ∑ h1, ∑ h2, ∑ h3, ∑ h4, V f x h1 h2 h3 h4 := by
  have hW : ∀ y1 y2 y3 y0 z0 z1 z2 z3 : ZMod p,
      (f (c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3))) * f (c0 * y0 + (c1 * y1 + (c2 * z2 + c3 * y3))) * f (c0 * y0 + (c1 * z1 + (c2 * y2 + c3 * y3))) * f (c0 * y0 + (c1 * z1 + (c2 * z2 + c3 * y3))) * f (c0 * z0 + (c1 * y1 + (c2 * y2 + c3 * y3))) * f (c0 * z0 + (c1 * y1 + (c2 * z2 + c3 * y3))) * f (c0 * z0 + (c1 * z1 + (c2 * y2 + c3 * y3))) * f (c0 * z0 + (c1 * z1 + (c2 * z2 + c3 * y3)))) * (f (c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * z3))) * f (c0 * y0 + (c1 * y1 + (c2 * z2 + c3 * z3))) * f (c0 * y0 + (c1 * z1 + (c2 * y2 + c3 * z3))) * f (c0 * y0 + (c1 * z1 + (c2 * z2 + c3 * z3))) * f (c0 * z0 + (c1 * y1 + (c2 * y2 + c3 * z3))) * f (c0 * z0 + (c1 * y1 + (c2 * z2 + c3 * z3))) * f (c0 * z0 + (c1 * z1 + (c2 * y2 + c3 * z3))) * f (c0 * z0 + (c1 * z1 + (c2 * z2 + c3 * z3))))
      = V f (c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3))) (c0 * (z0 - y0)) (c1 * (z1 - y1)) (c2 * (z2 - y2)) (c3 * (z3 - y3)) := by
    intro y1 y2 y3 y0 z0 z1 z2 z3
    have a1 : c0 * y0 + (c1 * y1 + (c2 * z2 + c3 * y3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c2 * (z2 - y2) := by ring
    have a2 : c0 * y0 + (c1 * z1 + (c2 * y2 + c3 * y3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c1 * (z1 - y1) := by ring
    have a3 : c0 * y0 + (c1 * z1 + (c2 * z2 + c3 * y3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c1 * (z1 - y1) + c2 * (z2 - y2) := by ring
    have a4 : c0 * z0 + (c1 * y1 + (c2 * y2 + c3 * y3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c0 * (z0 - y0) := by ring
    have a5 : c0 * z0 + (c1 * y1 + (c2 * z2 + c3 * y3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c0 * (z0 - y0) + c2 * (z2 - y2) := by ring
    have a6 : c0 * z0 + (c1 * z1 + (c2 * y2 + c3 * y3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c0 * (z0 - y0) + c1 * (z1 - y1) := by ring
    have a7 : c0 * z0 + (c1 * z1 + (c2 * z2 + c3 * y3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c0 * (z0 - y0) + c1 * (z1 - y1) + c2 * (z2 - y2) := by ring
    have a8 : c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * z3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c3 * (z3 - y3) := by ring
    have a9 : c0 * y0 + (c1 * y1 + (c2 * z2 + c3 * z3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c2 * (z2 - y2) + c3 * (z3 - y3) := by ring
    have a10 : c0 * y0 + (c1 * z1 + (c2 * y2 + c3 * z3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c1 * (z1 - y1) + c3 * (z3 - y3) := by ring
    have a11 : c0 * y0 + (c1 * z1 + (c2 * z2 + c3 * z3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c1 * (z1 - y1) + c2 * (z2 - y2) + c3 * (z3 - y3) := by ring
    have a12 : c0 * z0 + (c1 * y1 + (c2 * y2 + c3 * z3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c0 * (z0 - y0) + c3 * (z3 - y3) := by ring
    have a13 : c0 * z0 + (c1 * y1 + (c2 * z2 + c3 * z3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c0 * (z0 - y0) + c2 * (z2 - y2) + c3 * (z3 - y3) := by ring
    have a14 : c0 * z0 + (c1 * z1 + (c2 * y2 + c3 * z3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c0 * (z0 - y0) + c1 * (z1 - y1) + c3 * (z3 - y3) := by ring
    have a15 : c0 * z0 + (c1 * z1 + (c2 * z2 + c3 * z3)) = c0 * y0 + (c1 * y1 + (c2 * y2 + c3 * y3)) + c0 * (z0 - y0) + c1 * (z1 - y1) + c2 * (z2 - y2) + c3 * (z3 - y3) := by ring
    rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]
    simp only [V]
    ring
  simp_rw [hW]
  have s4 : ∀ (x h1 h2 h3 y : ZMod p),
      ∑ z, V f x h1 h2 h3 (c3 * (z - y)) = ∑ h4, V f x h1 h2 h3 h4 :=
    fun x h1 h2 h3 y => Fintype.sum_bijective _ (bij_scale_sub c3 y hc3)
      (fun z => V f x h1 h2 h3 (c3 * (z - y))) (fun h4 => V f x h1 h2 h3 h4) (fun _ => rfl)
  simp_rw [s4]
  have s3 : ∀ (x h1 h2 y : ZMod p),
      ∑ z, ∑ h4, V f x h1 h2 (c2 * (z - y)) h4 = ∑ h3, ∑ h4, V f x h1 h2 h3 h4 :=
    fun x h1 h2 y => Fintype.sum_bijective _ (bij_scale_sub c2 y hc2)
      (fun z => ∑ h4, V f x h1 h2 (c2 * (z - y)) h4) (fun h3 => ∑ h4, V f x h1 h2 h3 h4) (fun _ => rfl)
  simp_rw [s3]
  have s2 : ∀ (x h1 y : ZMod p),
      ∑ z, ∑ h3, ∑ h4, V f x h1 (c1 * (z - y)) h3 h4 = ∑ h2, ∑ h3, ∑ h4, V f x h1 h2 h3 h4 :=
    fun x h1 y => Fintype.sum_bijective _ (bij_scale_sub c1 y hc1)
      (fun z => ∑ h3, ∑ h4, V f x h1 (c1 * (z - y)) h3 h4) (fun h2 => ∑ h3, ∑ h4, V f x h1 h2 h3 h4) (fun _ => rfl)
  simp_rw [s2]
  have s1 : ∀ (x y : ZMod p),
      ∑ z, ∑ h2, ∑ h3, ∑ h4, V f x (c0 * (z - y)) h2 h3 h4 = ∑ h1, ∑ h2, ∑ h3, ∑ h4, V f x h1 h2 h3 h4 :=
    fun x y => Fintype.sum_bijective _ (bij_scale_sub c0 y hc0)
      (fun z => ∑ h2, ∑ h3, ∑ h4, V f x (c0 * (z - y)) h2 h3 h4) (fun h1 => ∑ h2, ∑ h3, ∑ h4, V f x h1 h2 h3 h4) (fun _ => rfl)
  simp_rw [s1]
  have s0 : ∀ t : ZMod p,
      ∑ y0, ∑ h1, ∑ h2, ∑ h3, ∑ h4, V f (c0 * y0 + t) h1 h2 h3 h4 = ∑ x, ∑ h1, ∑ h2, ∑ h3, ∑ h4, V f x h1 h2 h3 h4 :=
    fun t => Fintype.sum_bijective _ (bij_affine c0 t hc0)
      (fun y0 => ∑ h1, ∑ h2, ∑ h3, ∑ h4, V f (c0 * y0 + t) h1 h2 h3 h4)
      (fun x => ∑ h1, ∑ h2, ∑ h3, ∑ h4, V f x h1 h2 h3 h4) (fun _ => rfl)
  simp_rw [s0]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem gvn {p : ℕ} [Fact p.Prime] (e0 e1 e2 e3 e4 : ZMod p)
    (hm0 : e4 - e0 ≠ 0) (hm1 : e4 - e1 ≠ 0) (hm2 : e4 - e2 ≠ 0) (hm3 : e4 - e3 ≠ 0) (h01 : e0 - e1 ≠ 0)
    (k0 k1 k2 k3 f : ZMod p → ℝ) (b0 : ∀ x, |k0 x| ≤ 1) (b1 : ∀ x, |k1 x| ≤ 1) (b2 : ∀ x, |k2 x| ≤ 1) (b3 : ∀ x, |k3 x| ≤ 1) :
    (∑ a, ∑ d, k0 (a + e0 * d) * k1 (a + e1 * d) * k2 (a + e2 * d) * k3 (a + e3 * d) * f (a + e4 * d)) ^ 16 ≤
      (p : ℝ) ^ 27 * ∑ x, ∑ h1, ∑ h2, ∑ h3, ∑ h4, V f x h1 h2 h3 h4 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ : ZMod p → ZMod p → ℝ :=
    fun a d => k0 (a + e0 * d) * k1 (a + e1 * d) * k2 (a + e2 * d) * k3 (a + e3 * d) * f (a + e4 * d) with hΦ
  set Lam := ∑ a, ∑ d, Φ a d with hLam
  have hbox := box (G := ZMod p)
    (fun y1 y2 y3 => k0 ((e0 - e1) * y1 + ((e0 - e2) * y2 + (e0 - e3) * y3)))
    (fun y0 y2 y3 => k1 ((e1 - e0) * y0 + ((e1 - e2) * y2 + (e1 - e3) * y3)))
    (fun y0 y1 y3 => k2 ((e2 - e0) * y0 + ((e2 - e1) * y1 + (e2 - e3) * y3)))
    (fun y0 y1 y2 => k3 ((e3 - e0) * y0 + ((e3 - e1) * y1 + (e3 - e2) * y2)))
    (fun y0 y1 y2 y3 => f ((e4 - e0) * y0 + ((e4 - e1) * y1 + ((e4 - e2) * y2 + (e4 - e3) * y3))))
    (fun _ _ _ => b0 _) (fun _ _ _ => b1 _) (fun _ _ _ => b2 _) (fun _ _ _ => b3 _)
  beta_reduce at hbox
  rw [unfold_box f _ _ _ _ hm0 hm1 hm2 hm3, ZMod.card] at hbox
  have hC : ∑ x : ZMod p × ZMod p × ZMod p, (k0 ((e0 - e1) * x.1 + ((e0 - e2) * x.2.1 + (e0 - e3) * x.2.2))) * ∑ y, k1 ((e1 - e0) * y + ((e1 - e2) * x.2.1 + (e1 - e3) * x.2.2)) * k2 ((e2 - e0) * y + ((e2 - e1) * x.1 + (e2 - e3) * x.2.2)) * k3 ((e3 - e0) * y + ((e3 - e1) * x.1 + (e3 - e2) * x.2.1)) * f ((e4 - e0) * y + ((e4 - e1) * x.1 + ((e4 - e2) * x.2.1 + (e4 - e3) * x.2.2))) =
      (p : ℝ) ^ 2 * Lam := by
    simp only [Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    have hT : ∀ y1 y2 y3 y0 : ZMod p,
        k0 ((e0 - e1) * y1 + ((e0 - e2) * y2 + (e0 - e3) * y3)) * (k1 ((e1 - e0) * y0 + ((e1 - e2) * y2 + (e1 - e3) * y3)) * k2 ((e2 - e0) * y0 + ((e2 - e1) * y1 + (e2 - e3) * y3)) * k3 ((e3 - e0) * y0 + ((e3 - e1) * y1 + (e3 - e2) * y2)) * f ((e4 - e0) * y0 + ((e4 - e1) * y1 + ((e4 - e2) * y2 + (e4 - e3) * y3)))) =
        Φ ((e0 - e1) * y1 + (((e0 - e2) * y2 + (e0 - e3) * y3) - e0 * (1 * y0 + (y1 + (y2 + y3))))) (1 * y0 + (y1 + (y2 + y3))) := by
      intro y1 y2 y3 y0
      have a0 : (e0 - e1) * y1 + ((e0 - e2) * y2 + (e0 - e3) * y3) = (e0 - e1) * y1 + (((e0 - e2) * y2 + (e0 - e3) * y3) - e0 * (1 * y0 + (y1 + (y2 + y3)))) + e0 * (1 * y0 + (y1 + (y2 + y3))) := by ring
      have a1 : (e1 - e0) * y0 + ((e1 - e2) * y2 + (e1 - e3) * y3) = (e0 - e1) * y1 + (((e0 - e2) * y2 + (e0 - e3) * y3) - e0 * (1 * y0 + (y1 + (y2 + y3)))) + e1 * (1 * y0 + (y1 + (y2 + y3))) := by ring
      have a2 : (e2 - e0) * y0 + ((e2 - e1) * y1 + (e2 - e3) * y3) = (e0 - e1) * y1 + (((e0 - e2) * y2 + (e0 - e3) * y3) - e0 * (1 * y0 + (y1 + (y2 + y3)))) + e2 * (1 * y0 + (y1 + (y2 + y3))) := by ring
      have a3 : (e3 - e0) * y0 + ((e3 - e1) * y1 + (e3 - e2) * y2) = (e0 - e1) * y1 + (((e0 - e2) * y2 + (e0 - e3) * y3) - e0 * (1 * y0 + (y1 + (y2 + y3)))) + e3 * (1 * y0 + (y1 + (y2 + y3))) := by ring
      have a4 : (e4 - e0) * y0 + ((e4 - e1) * y1 + ((e4 - e2) * y2 + (e4 - e3) * y3)) = (e0 - e1) * y1 + (((e0 - e2) * y2 + (e0 - e3) * y3) - e0 * (1 * y0 + (y1 + (y2 + y3)))) + e4 * (1 * y0 + (y1 + (y2 + y3))) := by ring
      rw [a0, a1, a2, a3, a4]
      simp only [hΦ]
      ring
    simp_rw [hT]
    have t0 : ∀ y1 y2 y3 : ZMod p,
        ∑ y0, Φ ((e0 - e1) * y1 + (((e0 - e2) * y2 + (e0 - e3) * y3) - e0 * (1 * y0 + (y1 + (y2 + y3))))) (1 * y0 + (y1 + (y2 + y3))) = ∑ d, Φ ((e0 - e1) * y1 + (((e0 - e2) * y2 + (e0 - e3) * y3) - e0 * d)) d :=
      fun y1 y2 y3 => Fintype.sum_bijective _ (bij_affine 1 (y1 + (y2 + y3)) one_ne_zero)
        (fun y0 => Φ ((e0 - e1) * y1 + (((e0 - e2) * y2 + (e0 - e3) * y3) - e0 * (1 * y0 + (y1 + (y2 + y3))))) (1 * y0 + (y1 + (y2 + y3))))
        (fun d => Φ ((e0 - e1) * y1 + (((e0 - e2) * y2 + (e0 - e3) * y3) - e0 * d)) d) (fun _ => rfl)
    simp_rw [t0]
    rw [rot3]
    have t1 : ∀ t d : ZMod p, ∑ y1, Φ ((e0 - e1) * y1 + t) d = ∑ a, Φ a d :=
      fun t d => Fintype.sum_bijective _ (bij_affine (e0 - e1) t h01)
        (fun y1 => Φ ((e0 - e1) * y1 + t) d) (fun a => Φ a d) (fun _ => rfl)
    have hLam' : ∑ d, ∑ a, Φ a d = Lam := by rw [hLam]; exact Finset.sum_comm
    simp_rw [t1, hLam']
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  rw [hC] at hbox
  have hpow : (0 : ℝ) < (p : ℝ) ^ 32 := by positivity
  have h8 : (p : ℝ) ^ 32 * Lam ^ 16 ≤
      (p : ℝ) ^ 32 * ((p : ℝ) ^ 27 * ∑ x, ∑ h1, ∑ h2, ∑ h3, ∑ h4, V f x h1 h2 h3 h4) := by
    calc (p : ℝ) ^ 32 * Lam ^ 16 = ((p : ℝ) ^ 2 * Lam) ^ 16 := by ring
      _ ≤ _ := hbox
      _ = _ := by ring
  exact le_of_mul_le_mul_left h8 hpow

theorem core {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E)
    (α : ℝ) (hα : α = (E.card : ℝ) / (p : ℝ)) (ι f : ZMod p → ℝ)
    (hι : ∀ x, ι x = if x ∈ E then (1 : ℝ) else 0) (hf : ∀ x, f x = ι x - α)
    (h2 : 2 ≤ α ^ 4 * (p : ℝ)) :
    (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤ ∑ x, ∑ h1, ∑ h2, ∑ h3, ∑ h4, V f x h1 h2 h3 h4 := by
  have hp : p.Prime := Fact.out
  have hn : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hEne : E ≠ univ := by
    intro h
    apply hfree
    exact ⟨0, 1, one_ne_zero, fun i _ => by rw [h]; exact mem_univ _⟩
  have hcard : E.card + 1 ≤ p := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hEne)
    rw [Finset.card_univ, ZMod.card] at this
    omega
  have hcardR : (E.card : ℝ) + 1 ≤ p := by exact_mod_cast hcard
  have hα1 : α ≤ 1 := by rw [hα, div_le_one hn]; linarith
  have n1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have n2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    have hpq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    have hpR : (p : ℝ) = 2 := by exact_mod_cast hpq
    have hαle : α ≤ 1 / 2 := by rw [hα, hpR, div_le_iff₀ (by norm_num)]; linarith
    have := pow_le_pow_left₀ hα0 hαle 4
    rw [hpR] at h2
    norm_num at this
    linarith
  have n3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
    have hpq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd
    have hpR : (p : ℝ) = 3 := by exact_mod_cast hpq
    have hαle : α ≤ 2 / 3 := by rw [hα, hpR, div_le_iff₀ (by norm_num)]; linarith
    have := pow_le_pow_left₀ hα0 hαle 4
    rw [hpR] at h2
    norm_num at this
    linarith
  have n4 : (4 : ZMod p) ≠ 0 := by
    have h : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h]; exact mul_ne_zero n2 n2
  have bι : ∀ x, |ι x| ≤ 1 := by
    intro x
    rw [hι]
    by_cases hx : x ∈ E <;> simp [hx]
  set c : ZMod p → ℝ := fun _ => α with hc
  have bc : ∀ x, |c x| ≤ 1 := fun x => abs_le.mpr ⟨by simp only [hc]; linarith, hα1⟩
  have ιmem : ∀ x, ι x ≠ 0 → x ∈ E := by
    intro x hx
    by_contra hne
    apply hx
    rw [hι]
    simp [hne]
  have hcount : ∑ a, ∑ d, ι (a + 0 * d) * ι (a + 1 * d) * ι (a + 2 * d) * ι (a + 3 * d) * ι (a + 4 * d) = (E.card : ℝ) := by
    have hin : ∀ a : ZMod p, ∑ d, ι (a + 0 * d) * ι (a + 1 * d) * ι (a + 2 * d) * ι (a + 3 * d) * ι (a + 4 * d) = ι a := by
      intro a
      rw [Finset.sum_eq_single 0]
      · simp only [mul_zero, add_zero]
        rw [hι]
        by_cases ha : a ∈ E <;> simp [ha]
      · intro d _ hd
        by_contra hne
        have q5 := mul_ne_zero_iff.mp hne
        have q4 := mul_ne_zero_iff.mp q5.1
        have q3 := mul_ne_zero_iff.mp q4.1
        have q2 := mul_ne_zero_iff.mp q3.1
        apply hfree
        refine ⟨a, d, hd, fun i hi => ?_⟩
        interval_cases i
        · simpa using ιmem _ q2.1
        · simpa using ιmem _ q2.2
        · simpa using ιmem _ q3.2
        · simpa using ιmem _ q4.2
        · simpa using ιmem _ q5.2
      · intro h
        exact absurd (mem_univ _) h
    simp_rw [hin, hι]
    simp
  set T4 := ∑ a, ∑ d, ι (a + 0 * d) * ι (a + 1 * d) * ι (a + 2 * d) * ι (a + 3 * d) * f (a + 4 * d) with hT4
  set T3 := ∑ a, ∑ d, ι (a + 0 * d) * ι (a + 1 * d) * ι (a + 2 * d) * c (a + 4 * d) * f (a + 3 * d) with hT3
  set T2 := ∑ a, ∑ d, ι (a + 0 * d) * ι (a + 1 * d) * c (a + 3 * d) * c (a + 4 * d) * f (a + 2 * d) with hT2
  set T1 := ∑ a, ∑ d, ι (a + 0 * d) * c (a + 2 * d) * c (a + 3 * d) * c (a + 4 * d) * f (a + 1 * d) with hT1
  set T0 := ∑ a, ∑ d, c (a + 1 * d) * c (a + 2 * d) * c (a + 3 * d) * c (a + 4 * d) * f (a + 0 * d) with hT0
  have htel : ∑ a, ∑ d, ι (a + 0 * d) * ι (a + 1 * d) * ι (a + 2 * d) * ι (a + 3 * d) * ι (a + 4 * d) =
      T4 + T3 + T2 + T1 + T0 + (p : ℝ) ^ 2 * α ^ 5 := by
    have hconst : (p : ℝ) ^ 2 * α ^ 5 = ∑ _a : ZMod p, ∑ _d : ZMod p, α ^ 5 := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    rw [hconst, hT4, hT3, hT2, hT1, hT0]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun d _ => ?_))
    simp only [hf, hc]
    ring
  set U := ∑ x, ∑ h1, ∑ h2, ∑ h3, ∑ h4, V f x h1 h2 h3 h4 with hU
  have dd : ∀ a b : ZMod p, a ≠ 0 → b = a → b ≠ 0 := fun a b ha hb => hb ▸ ha
  have g4 : T4 ^ 16 ≤ (p : ℝ) ^ 27 * U :=
    gvn 0 1 2 3 4 (dd 4 ((4 : ZMod p) - 0) n4 (by norm_num)) (dd 3 ((4 : ZMod p) - 1) n3 (by norm_num)) (dd 2 ((4 : ZMod p) - 2) n2 (by norm_num)) (dd 1 ((4 : ZMod p) - 3) n1 (by norm_num)) (dd (-1) ((0 : ZMod p) - 1) (neg_ne_zero.mpr n1) (by norm_num)) ι ι ι ι f bι bι bι bι
  have g3 : T3 ^ 16 ≤ (p : ℝ) ^ 27 * U :=
    gvn 0 1 2 4 3 (dd 3 ((3 : ZMod p) - 0) n3 (by norm_num)) (dd 2 ((3 : ZMod p) - 1) n2 (by norm_num)) (dd 1 ((3 : ZMod p) - 2) n1 (by norm_num)) (dd (-1) ((3 : ZMod p) - 4) (neg_ne_zero.mpr n1) (by norm_num)) (dd (-1) ((0 : ZMod p) - 1) (neg_ne_zero.mpr n1) (by norm_num)) ι ι ι c f bι bι bι bc
  have g2 : T2 ^ 16 ≤ (p : ℝ) ^ 27 * U :=
    gvn 0 1 3 4 2 (dd 2 ((2 : ZMod p) - 0) n2 (by norm_num)) (dd 1 ((2 : ZMod p) - 1) n1 (by norm_num)) (dd (-1) ((2 : ZMod p) - 3) (neg_ne_zero.mpr n1) (by norm_num)) (dd (-2) ((2 : ZMod p) - 4) (neg_ne_zero.mpr n2) (by norm_num)) (dd (-1) ((0 : ZMod p) - 1) (neg_ne_zero.mpr n1) (by norm_num)) ι ι c c f bι bι bc bc
  have g1 : T1 ^ 16 ≤ (p : ℝ) ^ 27 * U :=
    gvn 0 2 3 4 1 (dd 1 ((1 : ZMod p) - 0) n1 (by norm_num)) (dd (-1) ((1 : ZMod p) - 2) (neg_ne_zero.mpr n1) (by norm_num)) (dd (-2) ((1 : ZMod p) - 3) (neg_ne_zero.mpr n2) (by norm_num)) (dd (-3) ((1 : ZMod p) - 4) (neg_ne_zero.mpr n3) (by norm_num)) (dd (-2) ((0 : ZMod p) - 2) (neg_ne_zero.mpr n2) (by norm_num)) ι c c c f bι bc bc bc
  have g0 : T0 ^ 16 ≤ (p : ℝ) ^ 27 * U :=
    gvn 1 2 3 4 0 (dd (-1) ((0 : ZMod p) - 1) (neg_ne_zero.mpr n1) (by norm_num)) (dd (-2) ((0 : ZMod p) - 2) (neg_ne_zero.mpr n2) (by norm_num)) (dd (-3) ((0 : ZMod p) - 3) (neg_ne_zero.mpr n3) (by norm_num)) (dd (-4) ((0 : ZMod p) - 4) (neg_ne_zero.mpr n4) (by norm_num)) (dd (-1) ((1 : ZMod p) - 2) (neg_ne_zero.mpr n1) (by norm_num)) c c c c f bc bc bc bc
  rw [hcount] at htel
  have hcardα : (E.card : ℝ) = α * p := ((eq_div_iff hn.ne').mp hα).symm
  have hM : (p : ℝ) ^ 2 * α ^ 5 / 2 ≤ (p : ℝ) ^ 2 * α ^ 5 - E.card := by
    have h := mul_le_mul_of_nonneg_left h2 (mul_nonneg hα0 hn.le)
    have e : α * (p : ℝ) * (α ^ 4 * p) = (p : ℝ) ^ 2 * α ^ 5 := by ring
    rw [hcardα]
    linarith
  set M := (p : ℝ) ^ 2 * α ^ 5 - E.card with hMdef
  have hM0 : 0 ≤ (p : ℝ) ^ 2 * α ^ 5 / 10 := by positivity
  have key : ∀ T : ℝ, T ≤ -(M / 5) → T ^ 16 ≤ (p : ℝ) ^ 27 * U →
      ((p : ℝ) ^ 2 * α ^ 5 / 10) ^ 16 ≤ (p : ℝ) ^ 27 * U := by
    intro T hT hTU
    have h1 : (p : ℝ) ^ 2 * α ^ 5 / 10 ≤ -T := by linarith
    have h2' := pow_le_pow_left₀ hM0 h1 16
    have h3 : (-T) ^ 16 = T ^ 16 := by ring
    linarith
  have hfin : ((p : ℝ) ^ 2 * α ^ 5 / 10) ^ 16 ≤ (p : ℝ) ^ 27 * U := by
    by_cases c4 : T4 ≤ -(M / 5)
    · exact key T4 c4 g4
    by_cases c3 : T3 ≤ -(M / 5)
    · exact key T3 c3 g3
    by_cases c2 : T2 ≤ -(M / 5)
    · exact key T2 c2 g2
    by_cases c1 : T1 ≤ -(M / 5)
    · exact key T1 c1 g1
    by_cases c0 : T0 ≤ -(M / 5)
    · exact key T0 c0 g0
    exfalso
    linarith [not_le.mp c4, not_le.mp c3, not_le.mp c2, not_le.mp c1, not_le.mp c0]
  have hpow : (0 : ℝ) < (p : ℝ) ^ 27 := by positivity
  have e : ((p : ℝ) ^ 2 * α ^ 5 / 10) ^ 16 =
      (p : ℝ) ^ 27 * ((p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16) := by
    ring
  rw [e] at hfin
  exact le_of_mul_le_mul_left hfin hpow

end OMA.U4

namespace OMA.U4
open Finset

theorem bridge {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    ∑ x, ∑ h1, ∑ h2, ∑ h3, ∑ h4, V f x h1 h2 h3 h4 =
    ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) *
          f (x + h₁ + h₂ + h₃ + h₄))) := by
  rw [rot4]
  refine sum_congr rfl fun h₁ _ => sum_congr rfl fun h₂ _ => sum_congr rfl fun h₃ _ =>
    sum_congr rfl fun h₄ _ => sum_congr rfl fun x _ => ?_
  simp only [V]
  ring

end OMA.U4


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2_H2_R2.H1 := by
  intro p _ E hfree α f h2
  have key := OMA.U4.core E hfree α rfl (fun x => if x ∈ E then (1 : ℝ) else 0) f
    (fun _ => rfl) (fun _ => rfl) h2
  exact le_trans key (le_of_eq (OMA.U4.bridge f))
