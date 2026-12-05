import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1
import Mathlib

namespace OMA.S14G
open Finset

lemma abs_mul_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb

lemma cs {A B : Type} [Fintype A] [Fintype B] (H : A → B → ℝ) (u : B → ℝ) (hu : ∀ b, |u b| ≤ 1) :
    (∑ b, ∑ a, u b * H a b) ^ 2 ≤ (Fintype.card B : ℝ) * ∑ b, ∑ a, ∑ a', H a b * H a' b := by
  have h1 : (∑ b, ∑ a, u b * H a b) = ∑ b, u b * ∑ a, H a b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
  have h2 : ∀ b, ∑ a, ∑ a', H a b * H a' b = (∑ a, H a b) ^ 2 := by
    intro b
    rw [sq, Finset.sum_mul_sum]
  rw [h1]
  simp_rw [h2]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun b => ∑ a, H a b)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun b _ => sq_nonneg _)
  calc ∑ b, u b ^ 2 ≤ ∑ _b : B, (1:ℝ) := Finset.sum_le_sum fun b _ => by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hu b)
    _ = Fintype.card B := by simp

end OMA.S14G
namespace OMA.S14G
open Finset

lemma csn3 {A B1 B2 B3 : Type} [Fintype A] [Fintype B1] [Fintype B2] [Fintype B3]
    (H : A → B1 → B2 → B3 → ℝ) (u : B1 → B2 → B3 → ℝ) (hu : ∀ b1 b2 b3, |u b1 b2 b3| ≤ 1) :
    (∑ b1, ∑ b2, ∑ b3, ∑ a, u b1 b2 b3 * H a b1 b2 b3) ^ 2 ≤
      ((Fintype.card B1 : ℝ) * ((Fintype.card B2 : ℝ) * ((Fintype.card B3 : ℝ)))) * ∑ b1, ∑ b2, ∑ b3, ∑ a, ∑ a', H a b1 b2 b3 * H a' b1 b2 b3 := by
  have := cs (fun a (b : B1 × B2 × B3) => H a b.1 b.2.1 b.2.2) (fun b => u b.1 b.2.1 b.2.2)
    (fun b => hu b.1 b.2.1 b.2.2)
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] using this

lemma csn4 {A B1 B2 B3 B4 : Type} [Fintype A] [Fintype B1] [Fintype B2] [Fintype B3] [Fintype B4]
    (H : A → B1 → B2 → B3 → B4 → ℝ) (u : B1 → B2 → B3 → B4 → ℝ) (hu : ∀ b1 b2 b3 b4, |u b1 b2 b3 b4| ≤ 1) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ a, u b1 b2 b3 b4 * H a b1 b2 b3 b4) ^ 2 ≤
      ((Fintype.card B1 : ℝ) * ((Fintype.card B2 : ℝ) * ((Fintype.card B3 : ℝ) * ((Fintype.card B4 : ℝ))))) * ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ a, ∑ a', H a b1 b2 b3 b4 * H a' b1 b2 b3 b4 := by
  have := cs (fun a (b : B1 × B2 × B3 × B4) => H a b.1 b.2.1 b.2.2.1 b.2.2.2) (fun b => u b.1 b.2.1 b.2.2.1 b.2.2.2)
    (fun b => hu b.1 b.2.1 b.2.2.1 b.2.2.2)
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] using this

lemma csn5 {A B1 B2 B3 B4 B5 : Type} [Fintype A] [Fintype B1] [Fintype B2] [Fintype B3] [Fintype B4] [Fintype B5]
    (H : A → B1 → B2 → B3 → B4 → B5 → ℝ) (u : B1 → B2 → B3 → B4 → B5 → ℝ) (hu : ∀ b1 b2 b3 b4 b5, |u b1 b2 b3 b4 b5| ≤ 1) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ a, u b1 b2 b3 b4 b5 * H a b1 b2 b3 b4 b5) ^ 2 ≤
      ((Fintype.card B1 : ℝ) * ((Fintype.card B2 : ℝ) * ((Fintype.card B3 : ℝ) * ((Fintype.card B4 : ℝ) * ((Fintype.card B5 : ℝ)))))) * ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ a, ∑ a', H a b1 b2 b3 b4 b5 * H a' b1 b2 b3 b4 b5 := by
  have := cs (fun a (b : B1 × B2 × B3 × B4 × B5) => H a b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2) (fun b => u b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2)
    (fun b => hu b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2)
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] using this

lemma csn6 {A B1 B2 B3 B4 B5 B6 : Type} [Fintype A] [Fintype B1] [Fintype B2] [Fintype B3] [Fintype B4] [Fintype B5] [Fintype B6]
    (H : A → B1 → B2 → B3 → B4 → B5 → B6 → ℝ) (u : B1 → B2 → B3 → B4 → B5 → B6 → ℝ) (hu : ∀ b1 b2 b3 b4 b5 b6, |u b1 b2 b3 b4 b5 b6| ≤ 1) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ a, u b1 b2 b3 b4 b5 b6 * H a b1 b2 b3 b4 b5 b6) ^ 2 ≤
      ((Fintype.card B1 : ℝ) * ((Fintype.card B2 : ℝ) * ((Fintype.card B3 : ℝ) * ((Fintype.card B4 : ℝ) * ((Fintype.card B5 : ℝ) * ((Fintype.card B6 : ℝ))))))) * ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, ∑ a, ∑ a', H a b1 b2 b3 b4 b5 b6 * H a' b1 b2 b3 b4 b5 b6 := by
  have := cs (fun a (b : B1 × B2 × B3 × B4 × B5 × B6) => H a b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2) (fun b => u b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2)
    (fun b => hu b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 b.2.2.2.2.2)
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] using this

lemma rot1 {Y : Type} [Fintype Y] (g : Y → Y → ℝ) :
    ∑ c, ∑ a1, g c a1 = ∑ a1, ∑ c, g c a1 :=
  Finset.sum_comm

lemma rot2 {Y : Type} [Fintype Y] (g : Y → Y → Y → ℝ) :
    ∑ c, ∑ a1, ∑ a2, g c a1 a2 = ∑ a1, ∑ a2, ∑ c, g c a1 a2 :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun a1 _ => rot1 (fun c a2 => g c a1 a2))

lemma rot3 {Y : Type} [Fintype Y] (g : Y → Y → Y → Y → ℝ) :
    ∑ c, ∑ a1, ∑ a2, ∑ a3, g c a1 a2 a3 = ∑ a1, ∑ a2, ∑ a3, ∑ c, g c a1 a2 a3 :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun a1 _ => rot2 (fun c a2 a3 => g c a1 a2 a3))

lemma rot4 {Y : Type} [Fintype Y] (g : Y → Y → Y → Y → Y → ℝ) :
    ∑ c, ∑ a1, ∑ a2, ∑ a3, ∑ a4, g c a1 a2 a3 a4 = ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ c, g c a1 a2 a3 a4 :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun a1 _ => rot3 (fun c a2 a3 a4 => g c a1 a2 a3 a4))

lemma rot5 {Y : Type} [Fintype Y] (g : Y → Y → Y → Y → Y → Y → ℝ) :
    ∑ c, ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, g c a1 a2 a3 a4 a5 = ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ c, g c a1 a2 a3 a4 a5 :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun a1 _ => rot4 (fun c a2 a3 a4 a5 => g c a1 a2 a3 a4 a5))

lemma rot6 {Y : Type} [Fintype Y] (g : Y → Y → Y → Y → Y → Y → Y → ℝ) :
    ∑ c, ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6, g c a1 a2 a3 a4 a5 a6 = ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6, ∑ c, g c a1 a2 a3 a4 a5 a6 :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun a1 _ => rot5 (fun c a2 a3 a4 a5 a6 => g c a1 a2 a3 a4 a5 a6))

lemma chain4 (n X1 X2 X3 X4 X5 : ℝ) (hn : 0 ≤ n)
    (s1 : X1 ^ 2 ≤ (n * (n * (n))) * X2)
    (s2 : X2 ^ 2 ≤ (n * (n * (n * (n)))) * X3)
    (s3 : X3 ^ 2 ≤ (n * (n * (n * (n * (n))))) * X4)
    (s4 : X4 ^ 2 ≤ (n * (n * (n * (n * (n * (n)))))) * X5)
    : X1 ^ 16 ≤ n ^ 56 * X5 := by
  have e1 : X1 ^ 2 ≤ n ^ 3 * X2 := by
    calc X1 ^ 2 ≤ (n * (n * (n))) * X2 := s1
      _ = n ^ 3 * X2 := by ring
  have e2 : (X1 ^ 2) ^ 2 ≤ n ^ 10 * X3 := by
    calc (X1 ^ 2) ^ 2 ≤ (n ^ 3 * X2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) e1 2
      _ = n ^ 6 * X2 ^ 2 := by ring
      _ ≤ n ^ 6 * ((n * (n * (n * (n)))) * X3) := mul_le_mul_of_nonneg_left s2 (pow_nonneg hn _)
      _ = n ^ 10 * X3 := by ring
  have e3 : ((X1 ^ 2) ^ 2) ^ 2 ≤ n ^ 25 * X4 := by
    calc ((X1 ^ 2) ^ 2) ^ 2 ≤ (n ^ 10 * X3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) e2 2
      _ = n ^ 20 * X3 ^ 2 := by ring
      _ ≤ n ^ 20 * ((n * (n * (n * (n * (n))))) * X4) := mul_le_mul_of_nonneg_left s3 (pow_nonneg hn _)
      _ = n ^ 25 * X4 := by ring
  have e4 : (((X1 ^ 2) ^ 2) ^ 2) ^ 2 ≤ n ^ 56 * X5 := by
    calc (((X1 ^ 2) ^ 2) ^ 2) ^ 2 ≤ (n ^ 25 * X4) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) e3 2
      _ = n ^ 50 * X4 ^ 2 := by ring
      _ ≤ n ^ 50 * ((n * (n * (n * (n * (n * (n)))))) * X5) := mul_le_mul_of_nonneg_left s4 (pow_nonneg hn _)
      _ = n ^ 56 * X5 := by ring
  calc X1 ^ 16 = (((X1 ^ 2) ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ _ := e4

set_option maxHeartbeats 4000000 in
lemma box4 {Y : Type} [Fintype Y] (F : Y → Y → Y → Y → ℝ) (u1 u2 u3 u4 : Y → Y → Y → ℝ)
    (h1 : ∀ b1 b2 b3, |u1 b1 b2 b3| ≤ 1)
    (h2 : ∀ b1 b2 b3, |u2 b1 b2 b3| ≤ 1)
    (h3 : ∀ b1 b2 b3, |u3 b1 b2 b3| ≤ 1)
    (h4 : ∀ b1 b2 b3, |u4 b1 b2 b3| ≤ 1)
    : (∑ y4, ∑ y3, ∑ y2, ∑ y1, (u1 y2 y3 y4) * (F y1 y2 y3 y4 * u2 y1 y3 y4 * u3 y1 y2 y4 * u4 y1 y2 y3)) ^ 16 ≤
      (Fintype.card Y : ℝ) ^ 56 *
      ∑ y1, ∑ z1, ∑ y2, ∑ z2, ∑ y3, ∑ z3, ∑ y4, ∑ z4, (F y1 y2 y3 y4 * F y1 y2 z3 y4 * F y1 z2 y3 y4 * F y1 z2 z3 y4 * F z1 y2 y3 y4 * F z1 y2 z3 y4 * F z1 z2 y3 y4 * F z1 z2 z3 y4) * (F y1 y2 y3 z4 * F y1 y2 z3 z4 * F y1 z2 y3 z4 * F y1 z2 z3 z4 * F z1 y2 y3 z4 * F z1 y2 z3 z4 * F z1 z2 y3 z4 * F z1 z2 z3 z4) := by
  set n : ℝ := (Fintype.card Y : ℝ) with hn
  have s1 := csn3 (fun y1 y4 y3 y2 => F y1 y2 y3 y4 * u2 y1 y3 y4 * u3 y1 y2 y4 * u4 y1 y2 y3)
    (fun y4 y3 y2 => u1 y2 y3 y4) (fun y4 y3 y2 => (h1 _ _ _))
  have r1 : (∑ y4, ∑ y3, ∑ y2, ∑ y1, ∑ z1, (F y1 y2 y3 y4 * u2 y1 y3 y4 * u3 y1 y2 y4 * u4 y1 y2 y3) * (F z1 y2 y3 y4 * u2 z1 y3 y4 * u3 z1 y2 y4 * u4 z1 y2 y3))
      = ∑ y4, ∑ y3, ∑ y1, ∑ z1, ∑ y2, (u2 y1 y3 y4 * u2 z1 y3 y4) * (F y1 y2 y3 y4 * u3 y1 y2 y4 * u4 y1 y2 y3 * F z1 y2 y3 y4 * u3 z1 y2 y4 * u4 z1 y2 y3) := by
    refine Finset.sum_congr rfl fun y4 _ => Finset.sum_congr rfl fun y3 _ => ?_
    rw [rot2]
    refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun z1 _ => Finset.sum_congr rfl fun y2 _ => ?_
    ring
  rw [r1] at s1
  have s2 := csn4 (fun y2 y4 y3 y1 z1 => F y1 y2 y3 y4 * u3 y1 y2 y4 * u4 y1 y2 y3 * F z1 y2 y3 y4 * u3 z1 y2 y4 * u4 z1 y2 y3)
    (fun y4 y3 y1 z1 => u2 y1 y3 y4 * u2 z1 y3 y4) (fun y4 y3 y1 z1 => (abs_mul_le (h2 _ _ _) (h2 _ _ _)))
  have r2 : (∑ y4, ∑ y3, ∑ y1, ∑ z1, ∑ y2, ∑ z2, (F y1 y2 y3 y4 * u3 y1 y2 y4 * u4 y1 y2 y3 * F z1 y2 y3 y4 * u3 z1 y2 y4 * u4 z1 y2 y3) * (F y1 z2 y3 y4 * u3 y1 z2 y4 * u4 y1 z2 y3 * F z1 z2 y3 y4 * u3 z1 z2 y4 * u4 z1 z2 y3))
      = ∑ y4, ∑ y1, ∑ z1, ∑ y2, ∑ z2, ∑ y3, (u3 y1 y2 y4 * u3 y1 z2 y4 * u3 z1 y2 y4 * u3 z1 z2 y4) * (F y1 y2 y3 y4 * u4 y1 y2 y3 * F y1 z2 y3 y4 * u4 y1 z2 y3 * F z1 y2 y3 y4 * u4 z1 y2 y3 * F z1 z2 y3 y4 * u4 z1 z2 y3) := by
    refine Finset.sum_congr rfl fun y4 _ => ?_
    rw [rot4]
    refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun z1 _ => Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun z2 _ => Finset.sum_congr rfl fun y3 _ => ?_
    ring
  rw [r2] at s2
  have s3 := csn5 (fun y3 y4 y1 z1 y2 z2 => F y1 y2 y3 y4 * u4 y1 y2 y3 * F y1 z2 y3 y4 * u4 y1 z2 y3 * F z1 y2 y3 y4 * u4 z1 y2 y3 * F z1 z2 y3 y4 * u4 z1 z2 y3)
    (fun y4 y1 z1 y2 z2 => u3 y1 y2 y4 * u3 y1 z2 y4 * u3 z1 y2 y4 * u3 z1 z2 y4) (fun y4 y1 z1 y2 z2 => (abs_mul_le (abs_mul_le (abs_mul_le (h3 _ _ _) (h3 _ _ _)) (h3 _ _ _)) (h3 _ _ _)))
  have r3 : (∑ y4, ∑ y1, ∑ z1, ∑ y2, ∑ z2, ∑ y3, ∑ z3, (F y1 y2 y3 y4 * u4 y1 y2 y3 * F y1 z2 y3 y4 * u4 y1 z2 y3 * F z1 y2 y3 y4 * u4 z1 y2 y3 * F z1 z2 y3 y4 * u4 z1 z2 y3) * (F y1 y2 z3 y4 * u4 y1 y2 z3 * F y1 z2 z3 y4 * u4 y1 z2 z3 * F z1 y2 z3 y4 * u4 z1 y2 z3 * F z1 z2 z3 y4 * u4 z1 z2 z3))
      = ∑ y1, ∑ z1, ∑ y2, ∑ z2, ∑ y3, ∑ z3, ∑ y4, (u4 y1 y2 y3 * u4 y1 y2 z3 * u4 y1 z2 y3 * u4 y1 z2 z3 * u4 z1 y2 y3 * u4 z1 y2 z3 * u4 z1 z2 y3 * u4 z1 z2 z3) * (F y1 y2 y3 y4 * F y1 y2 z3 y4 * F y1 z2 y3 y4 * F y1 z2 z3 y4 * F z1 y2 y3 y4 * F z1 y2 z3 y4 * F z1 z2 y3 y4 * F z1 z2 z3 y4) := by
    rw [rot6]
    refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun z1 _ => Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun z2 _ => Finset.sum_congr rfl fun y3 _ => Finset.sum_congr rfl fun z3 _ => Finset.sum_congr rfl fun y4 _ => ?_
    ring
  rw [r3] at s3
  have s4 := csn6 (fun y4 y1 z1 y2 z2 y3 z3 => F y1 y2 y3 y4 * F y1 y2 z3 y4 * F y1 z2 y3 y4 * F y1 z2 z3 y4 * F z1 y2 y3 y4 * F z1 y2 z3 y4 * F z1 z2 y3 y4 * F z1 z2 z3 y4)
    (fun y1 z1 y2 z2 y3 z3 => u4 y1 y2 y3 * u4 y1 y2 z3 * u4 y1 z2 y3 * u4 y1 z2 z3 * u4 z1 y2 y3 * u4 z1 y2 z3 * u4 z1 z2 y3 * u4 z1 z2 z3) (fun y1 z1 y2 z2 y3 z3 => (abs_mul_le (abs_mul_le (abs_mul_le (abs_mul_le (abs_mul_le (abs_mul_le (abs_mul_le (h4 _ _ _) (h4 _ _ _)) (h4 _ _ _)) (h4 _ _ _)) (h4 _ _ _)) (h4 _ _ _)) (h4 _ _ _)) (h4 _ _ _)))
  have r4 : (∑ y1, ∑ z1, ∑ y2, ∑ z2, ∑ y3, ∑ z3, ∑ y4, ∑ z4, (F y1 y2 y3 y4 * F y1 y2 z3 y4 * F y1 z2 y3 y4 * F y1 z2 z3 y4 * F z1 y2 y3 y4 * F z1 y2 z3 y4 * F z1 z2 y3 y4 * F z1 z2 z3 y4) * (F y1 y2 y3 z4 * F y1 y2 z3 z4 * F y1 z2 y3 z4 * F y1 z2 z3 z4 * F z1 y2 y3 z4 * F z1 y2 z3 z4 * F z1 z2 y3 z4 * F z1 z2 z3 z4))
      = ∑ y1, ∑ z1, ∑ y2, ∑ z2, ∑ y3, ∑ z3, ∑ y4, ∑ z4, (F y1 y2 y3 y4 * F y1 y2 z3 y4 * F y1 z2 y3 y4 * F y1 z2 z3 y4 * F z1 y2 y3 y4 * F z1 y2 z3 y4 * F z1 z2 y3 y4 * F z1 z2 z3 y4) * (F y1 y2 y3 z4 * F y1 y2 z3 z4 * F y1 z2 y3 z4 * F y1 z2 z3 z4 * F z1 y2 y3 z4 * F z1 y2 z3 z4 * F z1 z2 y3 z4 * F z1 z2 z3 z4) := rfl
  simp only [← hn] at s1 s2 s3 s4
  exact chain4 n _ _ _ _ _ (Nat.cast_nonneg _) s1 s2 s3 s4

noncomputable def L4 {p : ℕ} [Fact p.Prime] (g0 g1 g2 g3 g4 : ZMod p → ℝ) : ℝ :=
  ∑ x, ∑ d, g0 x * g1 (x + d) * g2 (x + 2 * d) * g3 (x + 3 * d) * g4 (x + 4 * d)

noncomputable def Phi4 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (x h₁ h₂ h₃ h₄ : ZMod p) : ℝ :=
  (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))

lemma shift_sum4 {p : ℕ} [Fact p.Prime] (y : ZMod p) (G : ZMod p → ℝ) : ∑ y', G y' = ∑ h, G (y + h) :=
  (Equiv.sum_comp (Equiv.addLeft y) G).symm

set_option maxHeartbeats 4000000 in
lemma gvn4 {p : ℕ} [Fact p.Prime] (n2 : (2 : ZMod p) ≠ 0) (n3 : (3 : ZMod p) ≠ 0) (n4 : (4 : ZMod p) ≠ 0)
    (f g1 g2 g3 g4 : ZMod p → ℝ) (hg1 : ∀ x, |g1 x| ≤ 1) (hg2 : ∀ x, |g2 x| ≤ 1) (hg3 : ∀ x, |g3 x| ≤ 1) (hg4 : ∀ x, |g4 x| ≤ 1) :
    (L4 f g1 g2 g3 g4) ^ 16 ≤ (p : ℝ) ^ 27 * ∑ h1, ∑ h2, ∑ h3, ∑ h4, ∑ x, Phi4 f x h1 h2 h3 h4 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨a2, e2⟩ : ∃ a : ZMod p, 2 * a = 1 := ⟨2⁻¹, mul_inv_cancel₀ n2⟩
  obtain ⟨a3, e3⟩ : ∃ a : ZMod p, 3 * a = 1 := ⟨3⁻¹, mul_inv_cancel₀ n3⟩
  obtain ⟨a4, e4⟩ : ∃ a : ZMod p, 4 * a = 1 := ⟨4⁻¹, mul_inv_cancel₀ n4⟩
  have h1a : (1 - a2 : ZMod p) ≠ 0 := by
    intro h0
    have ha1 : a2 = 1 := by linear_combination -h0
    rw [ha1, mul_one] at e2
    have : (1 : ZMod p) = 0 := by linear_combination e2
    exact one_ne_zero this
  have hbox := box4 (fun y1 y2 y3 y4 : ZMod p => f (y1 + y2 + y3 + y4))
    (fun y2 y3 y4 => g1 ((1 - a2) * y2 + (1 - a3) * y3 + (1 - a4) * y4))
    (fun y1 y3 y4 => g2 ((-1) * y1 + (1 - 2 * a3) * y3 + (1 - 2 * a4) * y4))
    (fun y1 y2 y4 => g3 ((-2) * y1 + (1 - 3 * a2) * y2 + (1 - 3 * a4) * y4))
    (fun y1 y2 y3 => g4 ((-3) * y1 + (1 - 4 * a2) * y2 + (1 - 4 * a3) * y3))
    (fun _ _ _ => hg1 _) (fun _ _ _ => hg2 _) (fun _ _ _ => hg3 _) (fun _ _ _ => hg4 _)
  simp only [ZMod.card] at hbox
  have hA : (∑ y4 : ZMod p, ∑ y3 : ZMod p, ∑ y2 : ZMod p, ∑ y1 : ZMod p, (g1 ((1 - a2) * y2 + (1 - a3) * y3 + (1 - a4) * y4)) * (f (y1 + y2 + y3 + y4) * g2 ((-1) * y1 + (1 - 2 * a3) * y3 + (1 - 2 * a4) * y4) * g3 ((-2) * y1 + (1 - 3 * a2) * y2 + (1 - 3 * a4) * y4) * g4 ((-3) * y1 + (1 - 4 * a2) * y2 + (1 - 4 * a3) * y3))) = p * (p * (L4 f g1 g2 g3 g4)) := by
    have hy : ∀ y4 y3 : ZMod p, (∑ y2 : ZMod p, ∑ y1 : ZMod p, (g1 ((1 - a2) * y2 + (1 - a3) * y3 + (1 - a4) * y4)) * (f (y1 + y2 + y3 + y4) * g2 ((-1) * y1 + (1 - 2 * a3) * y3 + (1 - 2 * a4) * y4) * g3 ((-2) * y1 + (1 - 3 * a2) * y2 + (1 - 3 * a4) * y4) * g4 ((-3) * y1 + (1 - 4 * a2) * y2 + (1 - 4 * a3) * y3))) = L4 f g1 g2 g3 g4 := by
      intro y4 y3
      have e1 : ∀ y2 : ZMod p, (∑ y1 : ZMod p, (g1 ((1 - a2) * y2 + (1 - a3) * y3 + (1 - a4) * y4)) * (f (y1 + y2 + y3 + y4) * g2 ((-1) * y1 + (1 - 2 * a3) * y3 + (1 - 2 * a4) * y4) * g3 ((-2) * y1 + (1 - 3 * a2) * y2 + (1 - 3 * a4) * y4) * g4 ((-3) * y1 + (1 - 4 * a2) * y2 + (1 - 4 * a3) * y3)))
          = ∑ x : ZMod p, f x * g1 (x + ((1 - a2) * y2 + (-x + ((1 - a3) * y3 + (1 - a4) * y4)))) * g2 (x + 2 * ((1 - a2) * y2 + (-x + ((1 - a3) * y3 + (1 - a4) * y4)))) * g3 (x + 3 * ((1 - a2) * y2 + (-x + ((1 - a3) * y3 + (1 - a4) * y4)))) * g4 (x + 4 * ((1 - a2) * y2 + (-x + ((1 - a3) * y3 + (1 - a4) * y4)))) := by
        intro y2
        refine Fintype.sum_equiv (Equiv.addRight (y2 + y3 + y4)) _ _ (fun y1 => ?_)
        simp only [Equiv.coe_addRight]
        have ex : y1 + y2 + y3 + y4 = y1 + (y2 + y3 + y4) := by ring
        have ed1 : (1 - a2) * y2 + (1 - a3) * y3 + (1 - a4) * y4 = y1 + (y2 + y3 + y4) + ((1 - a2) * y2 + (-(y1 + (y2 + y3 + y4)) + ((1 - a3) * y3 + (1 - a4) * y4))) := by ring
        have ed2 : (-1) * y1 + (1 - 2 * a3) * y3 + (1 - 2 * a4) * y4 = y1 + (y2 + y3 + y4) + 2 * ((1 - a2) * y2 + (-(y1 + (y2 + y3 + y4)) + ((1 - a3) * y3 + (1 - a4) * y4))) := by
          linear_combination y2 * e2
        have ed3 : (-2) * y1 + (1 - 3 * a2) * y2 + (1 - 3 * a4) * y4 = y1 + (y2 + y3 + y4) + 3 * ((1 - a2) * y2 + (-(y1 + (y2 + y3 + y4)) + ((1 - a3) * y3 + (1 - a4) * y4))) := by
          linear_combination y3 * e3
        have ed4 : (-3) * y1 + (1 - 4 * a2) * y2 + (1 - 4 * a3) * y3 = y1 + (y2 + y3 + y4) + 4 * ((1 - a2) * y2 + (-(y1 + (y2 + y3 + y4)) + ((1 - a3) * y3 + (1 - a4) * y4))) := by
          linear_combination y4 * e4
        rw [ex, ed1, ed2, ed3, ed4]
        ring
      simp_rw [e1]
      rw [Finset.sum_comm]
      unfold L4
      refine Finset.sum_congr rfl fun x _ => ?_
      have hbij : Function.Bijective (fun y2 : ZMod p => (1 - a2) * y2 + (-x + ((1 - a3) * y3 + (1 - a4) * y4))) := by
        apply Finite.injective_iff_bijective.mp
        intro y y' hyy
        exact mul_left_cancel₀ h1a (add_right_cancel hyy)
      exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
    simp_rw [hy]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hB : (∑ y1 : ZMod p, ∑ z1 : ZMod p, ∑ y2 : ZMod p, ∑ z2 : ZMod p, ∑ y3 : ZMod p, ∑ z3 : ZMod p, ∑ y4 : ZMod p, ∑ z4 : ZMod p, (f (y1 + y2 + y3 + y4) * f (y1 + y2 + z3 + y4) * f (y1 + z2 + y3 + y4) * f (y1 + z2 + z3 + y4) * f (z1 + y2 + y3 + y4) * f (z1 + y2 + z3 + y4) * f (z1 + z2 + y3 + y4) * f (z1 + z2 + z3 + y4)) * (f (y1 + y2 + y3 + z4) * f (y1 + y2 + z3 + z4) * f (y1 + z2 + y3 + z4) * f (y1 + z2 + z3 + z4) * f (z1 + y2 + y3 + z4) * f (z1 + y2 + z3 + z4) * f (z1 + z2 + y3 + z4) * f (z1 + z2 + z3 + z4)))
      = (p : ℝ) ^ 3 * (∑ h1, ∑ h2, ∑ h3, ∑ h4, ∑ x, Phi4 f x h1 h2 h3 h4) := by
    have hT : (∑ y1 : ZMod p, ∑ z1 : ZMod p, ∑ y2 : ZMod p, ∑ z2 : ZMod p, ∑ y3 : ZMod p, ∑ z3 : ZMod p, ∑ y4 : ZMod p, ∑ z4 : ZMod p, (f (y1 + y2 + y3 + y4) * f (y1 + y2 + z3 + y4) * f (y1 + z2 + y3 + y4) * f (y1 + z2 + z3 + y4) * f (z1 + y2 + y3 + y4) * f (z1 + y2 + z3 + y4) * f (z1 + z2 + y3 + y4) * f (z1 + z2 + z3 + y4)) * (f (y1 + y2 + y3 + z4) * f (y1 + y2 + z3 + z4) * f (y1 + z2 + y3 + z4) * f (y1 + z2 + z3 + z4) * f (z1 + y2 + y3 + z4) * f (z1 + y2 + z3 + z4) * f (z1 + z2 + y3 + z4) * f (z1 + z2 + z3 + z4)))
        = ∑ y1 : ZMod p, ∑ h1 : ZMod p, ∑ y2 : ZMod p, ∑ h2 : ZMod p, ∑ y3 : ZMod p, ∑ h3 : ZMod p, ∑ y4 : ZMod p, ∑ h4 : ZMod p, Phi4 f (y1 + y2 + y3 + y4) h1 h2 h3 h4 := by
      refine Finset.sum_congr rfl fun y1 _ => ?_
      rw [shift_sum4 y1]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      refine Finset.sum_congr rfl fun y2 _ => ?_
      rw [shift_sum4 y2]
      refine Finset.sum_congr rfl fun h2 _ => ?_
      refine Finset.sum_congr rfl fun y3 _ => ?_
      rw [shift_sum4 y3]
      refine Finset.sum_congr rfl fun h3 _ => ?_
      refine Finset.sum_congr rfl fun y4 _ => ?_
      rw [shift_sum4 y4]
      refine Finset.sum_congr rfl fun h4 _ => ?_
      simp only [Phi4, add_comm, add_left_comm]
      ring
    rw [hT]
    have hin : ∀ y1 h1 y2 h2 y3 h3 : ZMod p, (∑ y4 : ZMod p, ∑ h4 : ZMod p, Phi4 f (y1 + y2 + y3 + y4) h1 h2 h3 h4)
        = ∑ x : ZMod p, ∑ h4 : ZMod p, Phi4 f x h1 h2 h3 h4 := fun y1 h1 y2 h2 y3 h3 =>
      Equiv.sum_comp (Equiv.addLeft (y1 + y2 + y3)) (fun x => ∑ h4 : ZMod p, Phi4 f x h1 h2 h3 h4)
    simp_rw [hin]
    have c2 : ∀ h1 h2 : ZMod p, (∑ y3 : ZMod p, ∑ h3 : ZMod p, ∑ x : ZMod p, ∑ h4 : ZMod p, Phi4 f x h1 h2 h3 h4) = (p : ℝ) ^ 1 * (∑ h3 : ZMod p, ∑ x : ZMod p, ∑ h4 : ZMod p, Phi4 f x h1 h2 h3 h4) := by
      intro h1 h2
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    have c1 : ∀ h1 : ZMod p, (∑ y2 : ZMod p, ∑ h2 : ZMod p, ∑ y3 : ZMod p, ∑ h3 : ZMod p, ∑ x : ZMod p, ∑ h4 : ZMod p, Phi4 f x h1 h2 h3 h4) = (p : ℝ) ^ 2 * (∑ h2 : ZMod p, ∑ h3 : ZMod p, ∑ x : ZMod p, ∑ h4 : ZMod p, Phi4 f x h1 h2 h3 h4) := by
      intro h1
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      simp_rw [c2]
      rw [← Finset.mul_sum]
      ring
    have c0 : (∑ y1 : ZMod p, ∑ h1 : ZMod p, ∑ y2 : ZMod p, ∑ h2 : ZMod p, ∑ y3 : ZMod p, ∑ h3 : ZMod p, ∑ x : ZMod p, ∑ h4 : ZMod p, Phi4 f x h1 h2 h3 h4) = (p : ℝ) ^ 3 * (∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ h3 : ZMod p, ∑ x : ZMod p, ∑ h4 : ZMod p, Phi4 f x h1 h2 h3 h4) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      simp_rw [c1]
      rw [← Finset.mul_sum]
      ring
    rw [c0]
    refine congrArg (fun t : ℝ => (p : ℝ) ^ 3 * t) ?_
    refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h2 _ => Finset.sum_congr rfl fun h3 _ => ?_
    exact Finset.sum_comm
  rw [hA, hB] at hbox
  have hpk : (0 : ℝ) < (p : ℝ) ^ 32 := pow_pos hp _
  have : (p : ℝ) ^ 32 * (L4 f g1 g2 g3 g4) ^ 16 ≤ (p : ℝ) ^ 32 * ((p : ℝ) ^ 27 * (∑ h1, ∑ h2, ∑ h3, ∑ h4, ∑ x, Phi4 f x h1 h2 h3 h4)) := by
    calc (p : ℝ) ^ 32 * (L4 f g1 g2 g3 g4) ^ 16 = (p * (p * (L4 f g1 g2 g3 g4))) ^ 16 := by ring
      _ ≤ _ := hbox
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hpk

lemma L4_split {p : ℕ} [Fact p.Prime] (A g1 g2 g3 g4 : ZMod p → ℝ) (α : ℝ) :
    L4 A g1 g2 g3 g4 = L4 (fun x => A x - α) g1 g2 g3 g4 + α * L4 (fun _ => 1) g1 g2 g3 g4 := by
  unfold L4
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

lemma L4_shift {p : ℕ} [Fact p.Prime] (g1 g2 g3 g4 : ZMod p → ℝ) :
    L4 (fun _ => 1) g1 g2 g3 g4 = L4 g1 g2 g3 g4 (fun _ => 1) := by
  unfold L4
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ (fun x => ?_)
  simp only [Equiv.coe_addRight]
  have e2 : x + 2 * d = x + d + d := by ring
  have e3 : x + 3 * d = x + d + 2 * d := by ring
  have e4 : x + 4 * d = x + d + 3 * d := by ring
  rw [e2, e3, e4]
  ring

lemma L4_pair {p : ℕ} [Fact p.Prime] (A : ZMod p → ℝ) :
    L4 (fun _ => 1) A A (fun _ => 1) (fun _ => 1) = (∑ x, A x) * (∑ x, A x) := by
  unfold L4
  have e1 : ∀ x : ZMod p, (∑ d : ZMod p, (1:ℝ) * A (x + d) * A (x + 2 * d) * 1 * 1)
      = ∑ u : ZMod p, A u * A (2 * u - x) := by
    intro x
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun d => ?_)
    simp only [Equiv.coe_addLeft]
    have e : 2 * (x + d) - x = x + 2 * d := by ring
    rw [e]
    ring
  simp_rw [e1]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.subLeft (2 * u)) A

lemma pow16 {t m : ℝ} (hm : 0 ≤ m) (h : t ≤ -m) : m ^ 16 ≤ t ^ 16 := by
  have : m ^ 16 ≤ (-t) ^ 16 := pow_le_pow_left₀ hm (by linarith) 16
  calc m ^ 16 ≤ (-t) ^ 16 := this
    _ = t ^ 16 := by ring

lemma descale4 {α R q : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hq : 0 ≤ q) (h : α * R ≤ -q) : R ≤ -q := by
  have hR : R ≤ 0 := by
    by_contra h0
    have : 0 < α * R := mul_pos hα0 (not_le.mp h0)
    linarith
  have h1 := mul_nonneg (sub_nonneg.mpr hα1) (neg_nonneg.mpr hR)
  have h3 : (1 - α) * (-R) = -R + α * R := by ring
  linarith

set_option maxHeartbeats 4000000 in
lemma final4 {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E)
    (hα : 2 ≤ ((E.card : ℝ) / (p : ℝ)) ^ 4 * (p : ℝ)) :
    (p : ℝ) ^ 5 * (((E.card : ℝ) / (p : ℝ)) ^ 5 / 10) ^ 16 ≤
      ∑ h1, ∑ h2, ∑ h3, ∑ h4, ∑ x, Phi4 (fun x => (if x ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (p : ℝ)) x h1 h2 h3 h4 := by
  classical
  have hpp : p.Prime := Fact.out
  have hp : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  set c : ℝ := (E.card : ℝ) with hc
  set α : ℝ := c / p with hαdef
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hα0 : 0 ≤ α := div_nonneg hc0 hp.le
  have hcp : c ≤ p - 1 := by
    have hne : E ≠ Finset.univ := by
      intro hE
      apply hfree
      refine ⟨0, 1, one_ne_zero, fun i _ => ?_⟩
      rw [hE]
      exact Finset.mem_univ _
    have hlt : E.card < (Finset.univ : Finset (ZMod p)).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
    rw [Finset.card_univ, ZMod.card] at hlt
    have : (E.card : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    linarith
  have hα1 : α ≤ 1 := by
    rw [hαdef, div_le_one hp]
    linarith
  have hαpos : 0 < α := by
    by_contra h0
    have : α = 0 := le_antisymm (not_lt.mp h0) hα0
    rw [this] at hα
    norm_num at hα
  have hsmall : ∀ q : ℕ, (q = 2 ∨ q = 3) → p ≠ q := by
    rintro q hq rfl
    have hq' : ((p : ℕ) : ℝ) = 2 ∨ ((p : ℕ) : ℝ) = 3 := by
      rcases hq with h | h <;> simp [h]
    have hαle : α ≤ (p - 1) / p := by
      rw [hαdef]
      exact div_le_div_of_nonneg_right hcp hp.le
    have h3 : α ^ 4 ≤ ((p - 1 : ℝ) / p) ^ 4 := pow_le_pow_left₀ hα0 hαle 4
    have h4 : α ^ 4 * p ≤ ((p - 1 : ℝ) / p) ^ 4 * p := mul_le_mul_of_nonneg_right h3 hp.le
    rcases hq' with h | h <;> rw [h] at h4 hα <;> norm_num at h4 <;> linarith
  have n2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hsmall 2 (Or.inl rfl) ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp this)
  have n3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
    exact hsmall 3 (Or.inr rfl) ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp this)
  have n4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have h22 : (2 : ZMod p) * 2 = 0 := by rw [← h]; norm_num
    exact n2 (mul_self_eq_zero.mp h22)
  set A : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0 with hA
  have hA1 : ∀ x, |A x| ≤ 1 := by
    intro x
    simp only [hA]
    split_ifs <;> simp
  have hone : ∀ x : ZMod p, |(fun _ : ZMod p => (1:ℝ)) x| ≤ 1 := fun x => by simp
  have hsumA : ∑ x, A x = c := by
    simp [hA, hc]
  have hAAAA : L4 A A A A A = c := by
    rw [← hsumA]
    unfold L4
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single 0]
    · simp only [mul_zero, add_zero, hA]
      split_ifs <;> simp
    · intro d _ hd
      by_contra hne
      apply hfree
      refine ⟨x, d, hd, fun i hi => ?_⟩
      have hx0 : x ∈ E := by
        by_contra hx
        exact hne (by simp [hA, hx])
      have hx1 : x + d ∈ E := by
        by_contra hx
        exact hne (by simp [hA, hx])
      have hx2 : x + 2 * d ∈ E := by
        by_contra hx
        exact hne (by simp [hA, hx])
      have hx3 : x + 3 * d ∈ E := by
        by_contra hx
        exact hne (by simp [hA, hx])
      have hx4 : x + 4 * d ∈ E := by
        by_contra hx
        exact hne (by simp [hA, hx])
      interval_cases i
      · simpa using hx0
      · simpa using hx1
      · simpa using hx2
      · simpa using hx3
      · simpa using hx4
    · intro h
      exact absurd (Finset.mem_univ _) h
  set f : ZMod p → ℝ := fun x => A x - α with hf
  have hid : c = L4 f A A A A + α * (L4 f A A A (fun _ => 1) + α * (L4 f A A (fun _ => 1) (fun _ => 1) + α * (c * c))) := by
    calc c = L4 A A A A A := hAAAA.symm
      _ = L4 f A A A A + α * (L4 (fun _ => 1) A A A A) := by rw [L4_split A A A A A α]
      _ = L4 f A A A A + α * (L4 A A A A (fun _ => 1)) := by rw [L4_shift]
      _ = L4 f A A A A + α * (L4 f A A A (fun _ => 1) + α * (L4 (fun _ => 1) A A A (fun _ => 1))) := by rw [L4_split A A A A (fun _ => 1) α]
      _ = L4 f A A A A + α * (L4 f A A A (fun _ => 1) + α * (L4 A A A (fun _ => 1) (fun _ => 1))) := by rw [L4_shift]
      _ = L4 f A A A A + α * (L4 f A A A (fun _ => 1) + α * (L4 f A A (fun _ => 1) (fun _ => 1) + α * (L4 (fun _ => 1) A A (fun _ => 1) (fun _ => 1)))) := by rw [L4_split A A A (fun _ => 1) (fun _ => 1) α]
      _ = L4 f A A A A + α * (L4 f A A A (fun _ => 1) + α * (L4 f A A (fun _ => 1) (fun _ => 1) + α * (c * c))) := by rw [L4_pair, hsumA]
  have g1 := gvn4 n2 n3 n4 f A A A A hA1 hA1 hA1 hA1
  have g2 := gvn4 n2 n3 n4 f A A A (fun _ => 1) hA1 hA1 hA1 hone
  have g3 := gvn4 n2 n3 n4 f A A (fun _ => 1) (fun _ => 1) hA1 hA1 hone hone
  have hcα : c = α * p := by
    rw [hαdef]
    field_simp
  set m : ℝ := α ^ 5 * p ^ 2 / 6 with hm
  have hq0 : 0 ≤ α ^ 5 * (p : ℝ) ^ 2 := mul_nonneg (pow_nonneg hα0 5) (pow_nonneg hp.le 2)
  have hm0 : 0 ≤ m := div_nonneg hq0 (by norm_num)
  have r1 : L4 f A A A A + α * (L4 f A A A (fun _ => 1) + α * (L4 f A A (fun _ => 1) (fun _ => 1))) ≤ -(3 * m) := by
    have e : L4 f A A A A + α * (L4 f A A A (fun _ => 1) + α * (L4 f A A (fun _ => 1) (fun _ => 1))) = α * p - α ^ 5 * p ^ 2 := by
      have := hid
      rw [hcα] at this
      linear_combination -this
    rw [e, hm]
    have h1 : α * p * 2 ≤ α * p * (α ^ 4 * p) := mul_le_mul_of_nonneg_left hα (mul_nonneg hα0 hp.le)
    have h2 : α * p * (α ^ 4 * p) = α ^ 5 * p ^ 2 := by ring
    linarith
  have hmE : m ^ 16 ≤ (p : ℝ) ^ 27 * (∑ h1, ∑ h2, ∑ h3, ∑ h4, ∑ x, Phi4 f x h1 h2 h3 h4) := by
    by_cases hc1 : L4 f A A A A ≤ -m
    · exact (pow16 hm0 hc1).trans g1
    have r2 : L4 f A A A (fun _ => 1) + α * (L4 f A A (fun _ => 1) (fun _ => 1)) ≤ -(2 * m) :=
      descale4 hαpos hα1 (mul_nonneg (by norm_num) hm0) (by linarith)
    by_cases hc2 : L4 f A A A (fun _ => 1) ≤ -m
    · exact (pow16 hm0 hc2).trans g2
    have r3 : L4 f A A (fun _ => 1) (fun _ => 1) ≤ -(1 * m) :=
      descale4 hαpos hα1 (mul_nonneg (by norm_num) hm0) (by linarith)
    exact (pow16 hm0 (by linarith)).trans g3
  have hpe : (0 : ℝ) < (p : ℝ) ^ 27 := pow_pos hp 27
  have hfin : (p : ℝ) ^ 27 * ((p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16) ≤ (p : ℝ) ^ 27 * (∑ h1, ∑ h2, ∑ h3, ∑ h4, ∑ x, Phi4 f x h1 h2 h3 h4) := by
    refine le_trans ?_ hmE
    have e : (p : ℝ) ^ 27 * ((p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16) = (α ^ 5 * p ^ 2 / 10) ^ 16 := by ring
    rw [e, hm]
    exact pow_le_pow_left₀ (div_nonneg hq0 (by norm_num)) (by linarith) 16
  exact le_of_mul_le_mul_left hfin hpe
end OMA.S14G

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R1.H1 := by
  intro p _ E hfree
  exact OMA.S14G.final4 E hfree
