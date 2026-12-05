import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2_H2_R1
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

lemma cs2 {A B1 B2 : Type} [Fintype A] [Fintype B1] [Fintype B2] (H : A → B1 → B2 → ℝ)
    (u : B1 → B2 → ℝ) (hu : ∀ b1 b2, |u b1 b2| ≤ 1) :
    (∑ b1, ∑ b2, ∑ a, u b1 b2 * H a b1 b2) ^ 2 ≤
      ((Fintype.card B1 : ℝ) * Fintype.card B2) * ∑ b1, ∑ b2, ∑ a, ∑ a', H a b1 b2 * H a' b1 b2 := by
  have := cs (fun a (b : B1 × B2) => H a b.1 b.2) (fun b => u b.1 b.2) (fun b => hu b.1 b.2)
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] using this

lemma cs3 {A B1 B2 B3 : Type} [Fintype A] [Fintype B1] [Fintype B2] [Fintype B3]
    (H : A → B1 → B2 → B3 → ℝ) (u : B1 → B2 → B3 → ℝ) (hu : ∀ b1 b2 b3, |u b1 b2 b3| ≤ 1) :
    (∑ b1, ∑ b2, ∑ b3, ∑ a, u b1 b2 b3 * H a b1 b2 b3) ^ 2 ≤
      ((Fintype.card B1 : ℝ) * (Fintype.card B2 * Fintype.card B3)) *
        ∑ b1, ∑ b2, ∑ b3, ∑ a, ∑ a', H a b1 b2 b3 * H a' b1 b2 b3 := by
  have := cs (fun a (b : B1 × B2 × B3) => H a b.1 b.2.1 b.2.2) (fun b => u b.1 b.2.1 b.2.2)
    (fun b => hu b.1 b.2.1 b.2.2)
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] using this

lemma cs4 {A B1 B2 B3 B4 : Type} [Fintype A] [Fintype B1] [Fintype B2] [Fintype B3] [Fintype B4]
    (H : A → B1 → B2 → B3 → B4 → ℝ) (u : B1 → B2 → B3 → B4 → ℝ)
    (hu : ∀ b1 b2 b3 b4, |u b1 b2 b3 b4| ≤ 1) :
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ a, u b1 b2 b3 b4 * H a b1 b2 b3 b4) ^ 2 ≤
      ((Fintype.card B1 : ℝ) * (Fintype.card B2 * (Fintype.card B3 * Fintype.card B4))) *
        ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ a, ∑ a', H a b1 b2 b3 b4 * H a' b1 b2 b3 b4 := by
  have := cs (fun a (b : B1 × B2 × B3 × B4) => H a b.1 b.2.1 b.2.2.1 b.2.2.2)
    (fun b => u b.1 b.2.1 b.2.2.1 b.2.2.2) (fun b => hu b.1 b.2.1 b.2.2.1 b.2.2.2)
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] using this

lemma sw4 {Y : Type} [Fintype Y] (f : Y → Y → Y → Y → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ b, ∑ a, f a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm

lemma sw3 {Y : Type} [Fintype Y] (g : Y → Y → Y → ℝ) :
    ∑ c, ∑ a, ∑ b, g c a b = ∑ a, ∑ b, ∑ c, g c a b := by
  calc ∑ c, ∑ a, ∑ b, g c a b = ∑ a, ∑ c, ∑ b, g c a b := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, g c a b := Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- three Cauchy-Schwarz steps -/
lemma box3 {Y : Type} [Fintype Y] (F : Y → Y → Y → ℝ) (u1 u2 u3 : Y → Y → ℝ)
    (h1 : ∀ a b, |u1 a b| ≤ 1) (h2 : ∀ a b, |u2 a b| ≤ 1) (h3 : ∀ a b, |u3 a b| ≤ 1) :
    (∑ y2, ∑ y3, ∑ y1, u1 y2 y3 * (F y1 y2 y3 * u2 y1 y3 * u3 y1 y2)) ^ 8 ≤
      (Fintype.card Y : ℝ) ^ 18 *
      ∑ y1, ∑ y1', ∑ y2, ∑ y2', ∑ y3, ∑ y3',
        (F y1 y2 y3 * F y1' y2 y3 * (F y1 y2' y3 * F y1' y2' y3)) *
        (F y1 y2 y3' * F y1' y2 y3' * (F y1 y2' y3' * F y1' y2' y3')) := by
  set n : ℝ := (Fintype.card Y : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have s1 := cs2 (fun y1 y2 y3 => F y1 y2 y3 * u2 y1 y3 * u3 y1 y2) u1 h1
  have r1 : (∑ y2, ∑ y3, ∑ y1, ∑ y1', (F y1 y2 y3 * u2 y1 y3 * u3 y1 y2) * (F y1' y2 y3 * u2 y1' y3 * u3 y1' y2))
      = ∑ y1, ∑ y1', ∑ y3, ∑ y2, (u2 y1 y3 * u2 y1' y3) * (F y1 y2 y3 * u3 y1 y2 * (F y1' y2 y3 * u3 y1' y2)) := by
    rw [sw4]
    refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y1' _ =>
      Finset.sum_congr rfl fun y3 _ => Finset.sum_congr rfl fun y2 _ => ?_
    ring
  have s2 := cs3 (fun y2 y1 y1' y3 => F y1 y2 y3 * u3 y1 y2 * (F y1' y2 y3 * u3 y1' y2))
    (fun y1 y1' y3 => u2 y1 y3 * u2 y1' y3) (fun y1 y1' y3 => abs_mul_le (h2 _ _) (h2 _ _))
  have r2 : (∑ y1, ∑ y1', ∑ y3, ∑ y2, ∑ y2', (F y1 y2 y3 * u3 y1 y2 * (F y1' y2 y3 * u3 y1' y2)) *
        (F y1 y2' y3 * u3 y1 y2' * (F y1' y2' y3 * u3 y1' y2')))
      = ∑ y1, ∑ y1', ∑ y2, ∑ y2', ∑ y3, (u3 y1 y2 * u3 y1' y2 * (u3 y1 y2' * u3 y1' y2')) *
        (F y1 y2 y3 * F y1' y2 y3 * (F y1 y2' y3 * F y1' y2' y3)) := by
    refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y1' _ => ?_
    rw [sw3]
    refine Finset.sum_congr rfl fun y2 _ => Finset.sum_congr rfl fun y2' _ =>
      Finset.sum_congr rfl fun y3 _ => ?_
    ring
  have s3 := cs4 (fun y3 y1 y1' y2 y2' => F y1 y2 y3 * F y1' y2 y3 * (F y1 y2' y3 * F y1' y2' y3))
    (fun y1 y1' y2 y2' => u3 y1 y2 * u3 y1' y2 * (u3 y1 y2' * u3 y1' y2'))
    (fun y1 y1' y2 y2' => abs_mul_le (abs_mul_le (h3 _ _) (h3 _ _)) (abs_mul_le (h3 _ _) (h3 _ _)))
  simp only [← hn] at s1 s2 s3
  rw [r1] at s1
  rw [r2] at s2
  set T := ∑ y2, ∑ y3, ∑ y1, u1 y2 y3 * (F y1 y2 y3 * u2 y1 y3 * u3 y1 y2) with hT
  set T2 := ∑ y1, ∑ y1', ∑ y3, ∑ y2, (u2 y1 y3 * u2 y1' y3) * (F y1 y2 y3 * u3 y1 y2 * (F y1' y2 y3 * u3 y1' y2)) with hT2
  set T3 := ∑ y1, ∑ y1', ∑ y2, ∑ y2', ∑ y3, (u3 y1 y2 * u3 y1' y2 * (u3 y1 y2' * u3 y1' y2')) *
        (F y1 y2 y3 * F y1' y2 y3 * (F y1 y2' y3 * F y1' y2' y3)) with hT3
  set T4 := ∑ y1, ∑ y1', ∑ y2, ∑ y2', ∑ y3, ∑ y3',
        (F y1 y2 y3 * F y1' y2 y3 * (F y1 y2' y3 * F y1' y2' y3)) *
        (F y1 y2 y3' * F y1' y2 y3' * (F y1 y2' y3' * F y1' y2' y3')) with hT4
  have e1 : (T ^ 2) ^ 2 ≤ (n * n * T2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) s1 2
  have e2 : (T ^ 2) ^ 2 ≤ n ^ 7 * T3 := by
    calc (T ^ 2) ^ 2 ≤ (n * n * T2) ^ 2 := e1
      _ = n ^ 4 * T2 ^ 2 := by ring
      _ ≤ n ^ 4 * (n * (n * n) * T3) := mul_le_mul_of_nonneg_left s2 (by positivity)
      _ = n ^ 7 * T3 := by ring
  calc T ^ 8 = ((T ^ 2) ^ 2) ^ 2 := by ring
    _ ≤ (n ^ 7 * T3) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) e2 2
    _ = n ^ 14 * T3 ^ 2 := by ring
    _ ≤ n ^ 14 * (n * (n * (n * n)) * T4) := mul_le_mul_of_nonneg_left s3 (by positivity)
    _ = n ^ 18 * T4 := by ring
end OMA.S14G
namespace OMA.S14G
open Finset

noncomputable def L {p : ℕ} [Fact p.Prime] (g0 g1 g2 g3 : ZMod p → ℝ) : ℝ :=
  ∑ x, ∑ d, g0 x * g1 (x + d) * g2 (x + 2 * d) * g3 (x + 3 * d)

noncomputable def Phi {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (x h₁ h₂ h₃ : ZMod p) : ℝ :=
  f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

lemma shift_sum {p : ℕ} [Fact p.Prime] (y : ZMod p) (G : ZMod p → ℝ) : ∑ y', G y' = ∑ h, G (y + h) :=
  (Equiv.sum_comp (Equiv.addLeft y) G).symm

lemma gvn {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0) (h3 : (3 : ZMod p) ≠ 0)
    (f g1 g2 g3 : ZMod p → ℝ) (hg1 : ∀ x, |g1 x| ≤ 1) (hg2 : ∀ x, |g2 x| ≤ 1) (hg3 : ∀ x, |g3 x| ≤ 1) :
    (L f g1 g2 g3) ^ 8 ≤ (p : ℝ) ^ 12 * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Phi f x h₁ h₂ h₃ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨a, ha⟩ : ∃ a : ZMod p, 2 * a = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2⟩
  obtain ⟨b, hb⟩ : ∃ b : ZMod p, 3 * b = 1 := ⟨3⁻¹, mul_inv_cancel₀ h3⟩
  have h1a : (1 - a : ZMod p) ≠ 0 := by
    intro h0
    have ha1 : a = 1 := by linear_combination -h0
    rw [ha1, mul_one] at ha
    have : (1 : ZMod p) = 0 := by linear_combination ha
    exact one_ne_zero this
  have hbox := box3 (fun y1 y2 y3 : ZMod p => f (y1 + y2 + y3))
    (fun y2 y3 => g1 ((1 - a) * y2 + (1 - b) * y3))
    (fun y1 y3 => g2 (-y1 + (1 - 2 * b) * y3))
    (fun y1 y2 => g3 (-2 * y1 + (1 - 3 * a) * y2))
    (fun _ _ => hg1 _) (fun _ _ => hg2 _) (fun _ _ => hg3 _)
  simp only [ZMod.card] at hbox
  -- (A)
  have hA : (∑ y2 : ZMod p, ∑ y3 : ZMod p, ∑ y1 : ZMod p, g1 ((1 - a) * y2 + (1 - b) * y3) *
      (f (y1 + y2 + y3) * g2 (-y1 + (1 - 2 * b) * y3) * g3 (-2 * y1 + (1 - 3 * a) * y2)))
      = p * L f g1 g2 g3 := by
    rw [Finset.sum_comm]
    have hy3 : ∀ y3 : ZMod p, (∑ y2 : ZMod p, ∑ y1 : ZMod p, g1 ((1 - a) * y2 + (1 - b) * y3) *
      (f (y1 + y2 + y3) * g2 (-y1 + (1 - 2 * b) * y3) * g3 (-2 * y1 + (1 - 3 * a) * y2)))
        = L f g1 g2 g3 := by
      intro y3
      have e1 : ∀ y2 : ZMod p, (∑ y1 : ZMod p, g1 ((1 - a) * y2 + (1 - b) * y3) *
          (f (y1 + y2 + y3) * g2 (-y1 + (1 - 2 * b) * y3) * g3 (-2 * y1 + (1 - 3 * a) * y2)))
          = ∑ x : ZMod p, f x * g1 (x + ((1 - a) * y2 + (-x + (1 - b) * y3))) *
              g2 (x + 2 * ((1 - a) * y2 + (-x + (1 - b) * y3))) *
              g3 (x + 3 * ((1 - a) * y2 + (-x + (1 - b) * y3))) := by
        intro y2
        refine Fintype.sum_equiv (Equiv.addRight (y2 + y3)) _ _ (fun y1 => ?_)
        simp only [Equiv.coe_addRight]
        have ex : y1 + y2 + y3 = y1 + (y2 + y3) := by ring
        have ed1 : (1 - a) * y2 + (1 - b) * y3
            = y1 + (y2 + y3) + ((1 - a) * y2 + (-(y1 + (y2 + y3)) + (1 - b) * y3)) := by ring
        have ed2 : -y1 + (1 - 2 * b) * y3
            = y1 + (y2 + y3) + 2 * ((1 - a) * y2 + (-(y1 + (y2 + y3)) + (1 - b) * y3)) := by
          linear_combination y2 * ha
        have ed3 : -2 * y1 + (1 - 3 * a) * y2
            = y1 + (y2 + y3) + 3 * ((1 - a) * y2 + (-(y1 + (y2 + y3)) + (1 - b) * y3)) := by
          linear_combination y3 * hb
        rw [ex, ed1, ed2, ed3]
        ring
      simp_rw [e1]
      rw [Finset.sum_comm]
      unfold L
      refine Finset.sum_congr rfl fun x _ => ?_
      have hbij : Function.Bijective (fun y2 : ZMod p => (1 - a) * y2 + (-x + (1 - b) * y3)) := by
        apply Finite.injective_iff_bijective.mp
        intro y y' hyy
        exact mul_left_cancel₀ h1a (add_right_cancel hyy)
      exact Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
    simp_rw [hy3]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  -- (B)
  have hB : (∑ y1 : ZMod p, ∑ y1' : ZMod p, ∑ y2 : ZMod p, ∑ y2' : ZMod p, ∑ y3 : ZMod p, ∑ y3' : ZMod p,
        (f (y1 + y2 + y3) * f (y1' + y2 + y3) * (f (y1 + y2' + y3) * f (y1' + y2' + y3))) *
        (f (y1 + y2 + y3') * f (y1' + y2 + y3') * (f (y1 + y2' + y3') * f (y1' + y2' + y3'))))
      = p * (p * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Phi f x h₁ h₂ h₃) := by
    have hT4 : (∑ y1 : ZMod p, ∑ y1' : ZMod p, ∑ y2 : ZMod p, ∑ y2' : ZMod p, ∑ y3 : ZMod p, ∑ y3' : ZMod p,
        (f (y1 + y2 + y3) * f (y1' + y2 + y3) * (f (y1 + y2' + y3) * f (y1' + y2' + y3))) *
        (f (y1 + y2 + y3') * f (y1' + y2 + y3') * (f (y1 + y2' + y3') * f (y1' + y2' + y3'))))
        = ∑ y1 : ZMod p, ∑ h1 : ZMod p, ∑ y2 : ZMod p, ∑ h2 : ZMod p, ∑ y3 : ZMod p, ∑ h3 : ZMod p,
            Phi f (y1 + y2 + y3) h1 h2 h3 := by
      refine Finset.sum_congr rfl fun y1 _ => ?_
      rw [shift_sum y1]
      refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun y2 _ => ?_
      rw [shift_sum y2]
      refine Finset.sum_congr rfl fun h2 _ => Finset.sum_congr rfl fun y3 _ => ?_
      rw [shift_sum y3]
      refine Finset.sum_congr rfl fun h3 _ => ?_
      simp only [Phi, add_comm, add_left_comm]
      ring
    rw [hT4]
    have hin : ∀ y1 h1 y2 h2 : ZMod p, (∑ y3 : ZMod p, ∑ h3 : ZMod p, Phi f (y1 + y2 + y3) h1 h2 h3)
        = ∑ x : ZMod p, ∑ h3 : ZMod p, Phi f x h1 h2 h3 := fun y1 h1 y2 h2 =>
      Equiv.sum_comp (Equiv.addLeft (y1 + y2)) (fun x => ∑ h3 : ZMod p, Phi f x h1 h2 h3)
    simp_rw [hin]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    congr 1
    have : ∀ h1 : ZMod p, (∑ _y2 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p, Phi f x h1 h2 h3)
        = p * ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p, Phi f x h1 h2 h3 := by
      intro h1
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    simp_rw [this]
    rw [← Finset.mul_sum]
    congr 1
    exact (sw3 (fun x h1 h2 => ∑ h3 : ZMod p, Phi f x h1 h2 h3)).symm
  rw [hA, hB] at hbox
  have hp8 : (0 : ℝ) < (p : ℝ) ^ 8 := by positivity
  have : (p : ℝ) ^ 8 * (L f g1 g2 g3) ^ 8 ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 12 * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Phi f x h₁ h₂ h₃) := by
    calc (p : ℝ) ^ 8 * (L f g1 g2 g3) ^ 8 = (p * L f g1 g2 g3) ^ 8 := by ring
      _ ≤ _ := hbox
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hp8
end OMA.S14G
namespace OMA.S14G
open Finset

lemma L_split {p : ℕ} [Fact p.Prime] (A g1 g2 g3 : ZMod p → ℝ) (α : ℝ) :
    L A g1 g2 g3 = L (fun x => A x - α) g1 g2 g3 + α * L (fun _ => 1) g1 g2 g3 := by
  unfold L
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

lemma L_shift {p : ℕ} [Fact p.Prime] (A : ZMod p → ℝ) :
    L (fun _ => 1) A A A = L A A A (fun _ => 1) := by
  unfold L
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ (fun x => ?_)
  simp only [Equiv.coe_addRight]
  have e1 : x + 2 * d = x + d + d := by ring
  have e2 : x + 3 * d = x + d + 2 * d := by ring
  rw [e1, e2]
  ring

lemma L_pair {p : ℕ} [Fact p.Prime] (A : ZMod p → ℝ) :
    L (fun _ => 1) A A (fun _ => 1) = (∑ x, A x) * (∑ x, A x) := by
  unfold L
  have e1 : ∀ x : ZMod p, (∑ d : ZMod p, (1:ℝ) * A (x + d) * A (x + 2 * d) * 1)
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

lemma pow8 {t m : ℝ} (hm : 0 ≤ m) (h : t ≤ -m) : m ^ 8 ≤ t ^ 8 := by
  have : m ^ 8 ≤ (-t) ^ 8 := pow_le_pow_left₀ hm (by linarith) 8
  calc m ^ 8 ≤ (-t) ^ 8 := this
    _ = t ^ 8 := by ring

lemma final {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E)
    (hα : 2 ≤ ((E.card : ℝ) / (p : ℝ)) ^ 3 * (p : ℝ)) :
    (p : ℝ) ^ 4 * (((E.card : ℝ) / (p : ℝ)) ^ 4 / 8) ^ 8 ≤
      ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Phi (fun x => (if x ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (p : ℝ)) x h₁ h₂ h₃ := by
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
  -- small primes
  have hsmall : ∀ q : ℕ, (q = 2 ∨ q = 3) → p ≠ q := by
    rintro q hq rfl
    have hq' : ((p : ℕ) : ℝ) = 2 ∨ ((p : ℕ) : ℝ) = 3 := by
      rcases hq with h | h <;> simp [h]
    have hαle : α ≤ (p - 1) / p := by
      rw [hαdef]
      exact div_le_div_of_nonneg_right hcp hp.le
    have h3 : α ^ 3 ≤ ((p - 1 : ℝ) / p) ^ 3 := pow_le_pow_left₀ hα0 hαle 3
    have h4 : α ^ 3 * p ≤ ((p - 1 : ℝ) / p) ^ 3 * p := mul_le_mul_of_nonneg_right h3 hp.le
    rcases hq' with h | h <;> rw [h] at h4 hα <;> norm_num at h4 <;> linarith
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
    exact hsmall 2 (Or.inl rfl) ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp this)
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact_mod_cast h)
    exact hsmall 3 (Or.inr rfl) ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp this)
  set A : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0 with hA
  have hA1 : ∀ x, |A x| ≤ 1 := by
    intro x
    simp only [hA]
    split_ifs <;> simp
  have hone : ∀ x : ZMod p, |(fun _ : ZMod p => (1:ℝ)) x| ≤ 1 := fun x => by simp
  have hsumA : ∑ x, A x = c := by
    simp [hA, hc]
  have hAAAA : L A A A A = c := by
    rw [← hsumA]
    unfold L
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
      interval_cases i
      · simpa using hx0
      · simpa using hx1
      · simpa using hx2
      · simpa using hx3
    · intro h
      exact absurd (Finset.mem_univ _) h
  set f : ZMod p → ℝ := fun x => A x - α with hf
  set L1 := L f A A A with hL1
  set L2 := L f A A (fun _ => 1) with hL2
  have hid : c = L1 + α * (L2 + α * (c * c)) := by
    calc c = L A A A A := hAAAA.symm
      _ = L1 + α * L (fun _ => 1) A A A := L_split A A A A α
      _ = L1 + α * L A A A (fun _ => 1) := by rw [L_shift]
      _ = L1 + α * (L2 + α * L (fun _ => 1) A A (fun _ => 1)) := by rw [L_split A A A (fun _ => 1) α]
      _ = L1 + α * (L2 + α * (c * c)) := by rw [L_pair, hsumA]
  have g1 := gvn h2 h3 f A A A hA1 hA1 hA1
  have g2 := gvn h2 h3 f A A (fun _ => 1) hA1 hA1 hone
  rw [← hL1] at g1
  rw [← hL2] at g2
  set S := ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Phi f x h₁ h₂ h₃ with hS
  have hcα : c = α * p := by
    rw [hαdef]
    field_simp
  set m : ℝ := α ^ 4 * p ^ 2 / 4 with hm
  have hq0 : 0 ≤ α ^ 4 * (p : ℝ) ^ 2 := mul_nonneg (pow_nonneg hα0 4) (pow_nonneg hp.le 2)
  have hm0 : 0 ≤ m := div_nonneg hq0 (by norm_num)
  have hkey : L1 + α * L2 ≤ -(2 * m) := by
    have e : L1 + α * L2 = α * p - α ^ 4 * p ^ 2 := by
      have := hid
      rw [hcα] at this
      linear_combination -this
    rw [e, hm]
    have : α * p * 2 ≤ α * p * (α ^ 3 * p) := mul_le_mul_of_nonneg_left hα (mul_nonneg hα0 hp.le)
    nlinarith
  have hm8 : m ^ 8 ≤ (p : ℝ) ^ 12 * S := by
    by_cases hc1 : L1 ≤ -m
    · exact (pow8 hm0 hc1).trans g1
    · have h5 : α * L2 ≤ -m := by linarith
      have h6 : L2 ≤ -m := by
        by_contra h7
        have h8 : -m < L2 := not_le.mp h7
        by_cases h9 : 0 ≤ L2
        · have : 0 ≤ α * L2 := mul_nonneg hα0 h9
          have : m = 0 := by linarith
          linarith
        · have : L2 ≤ α * L2 := by nlinarith
          linarith
      exact (pow8 hm0 h6).trans g2
  have hp12 : (0 : ℝ) < (p : ℝ) ^ 12 := pow_pos hp 12
  have hfin : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤ (p : ℝ) ^ 12 * S := by
    refine le_trans ?_ hm8
    have e : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) = (α ^ 4 * p ^ 2 / 8) ^ 8 := by ring
    rw [e, hm]
    exact pow_le_pow_left₀ (div_nonneg hq0 (by norm_num)) (by linarith) 8
  exact le_of_mul_le_mul_left hfin hp12
end OMA.S14G

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R2_H2_R1.H1 := by
  intro p _ E hfree
  exact OMA.S14G.final E hfree
