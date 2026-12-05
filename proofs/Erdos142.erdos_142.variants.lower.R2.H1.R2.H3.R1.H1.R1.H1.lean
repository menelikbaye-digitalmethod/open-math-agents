import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1
import Mathlib

/-!
# Generalized von Neumann `U^3` counting inequality for 4-APs on `ZMod p`

Writing `ind = f + α` (with `∑ f = 0`, `|ind| ≤ 1`, `0 ≤ α ≤ 1`), the difference
`Λ(ind, ind, ind, ind) - α^4 p^2` telescopes to `Λ(f, ind, ind, ind) + α Λ(f, ind, ind, 1)`
(the remaining two terms vanish identically since `∑ f = 0`). Three applications of
Cauchy–Schwarz on `ZMod p` (using `2 ≠ 0` and `3 ≠ 0` for primes `p ≥ 5`) bound each term's
8th power by `p^12 * U^3(f)`, giving `(T_0 + T_1)^8 ≤ 2^8 p^12 U^3(f) ≤ 15^8 p^12 U^3(f)`.
-/

namespace OMA.E142_R2_R2_R1_R1_H1

open Finset

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (hb : ∀ i, |b i| ≤ 1) :
    (∑ i : ι, b i * a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) b a
  have hb2 : ∑ i : ι, (b i) ^ 2 ≤ (Fintype.card ι : ℝ) := by
    calc ∑ i : ι, (b i) ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have := hb i
            rw [abs_le] at this
            nlinarith
      _ = (Fintype.card ι : ℝ) := by simp
  have ha2 : 0 ≤ ∑ i : ι, (a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hcs.trans (mul_le_mul_of_nonneg_right hb2 ha2)

private lemma sum_shift {G : Type*} [AddCommGroup G] [Fintype G] (c : G) (φ : G → ℝ) :
    ∑ x : G, φ (x + c) = ∑ x : G, φ x :=
  Equiv.sum_comp (Equiv.addRight c) φ

private lemma sum_neg_shift {G : Type*} [AddCommGroup G] [Fintype G] (c : G) (φ : G → ℝ) :
    ∑ x : G, φ (c - x) = ∑ x : G, φ x := by
  have h := Equiv.sum_comp (Equiv.subLeft c) φ
  simpa using h

private lemma sum_mul_unit {p : ℕ} [Fact p.Prime] (k : ZMod p) (hk : k ≠ 0) (φ : ZMod p → ℝ) :
    ∑ x : ZMod p, φ (k * x) = ∑ x : ZMod p, φ x :=
  Equiv.sum_comp (Equiv.mulLeft₀ k hk) φ

private lemma gvn_U3 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (f g1 g2 g3 : ZMod p → ℝ)
    (hg1 : ∀ x, |g1 x| ≤ 1) (hg2 : ∀ x, |g2 x| ≤ 1) (hg3 : ∀ x, |g3 x| ≤ 1) :
    (∑ x : ZMod p, ∑ d : ZMod p, f x * g1 (x + d) * g2 (x + 2 * d) * g3 (x + 3 * d)) ^ 8 ≤
      (p : ℝ) ^ 12 *
        (∑ x : ZMod p, ∑ u1 : ZMod p, ∑ u2 : ZMod p, ∑ u3 : ZMod p,
          f x * f (x + u1) * f (x + u2) * f (x + u3) *
            f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3)) := by
  have hp_card : (Fintype.card (ZMod p) : ℝ) = (p : ℝ) := by simp [ZMod.card]
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  -- Step 1: Group by z = x + 3*d, eliminate g3
  let F1 (h1 y : ZMod p) : ℝ := f y * f (y + 3 * h1)
  let G1 (h1 y : ZMod p) : ℝ := g1 y * g1 (y + 2 * h1)
  let G2 (h1 y : ZMod p) : ℝ := g2 y * g2 (y + h1)
  have hG1 : ∀ h1 y, |G1 h1 y| ≤ 1 := fun h1 y => by
    dsimp only [G1]; rw [abs_mul]; nlinarith [hg1 y, hg1 (y + 2 * h1), abs_nonneg (g1 y), abs_nonneg (g1 (y + 2 * h1))]
  have hG2 : ∀ h1 y, |G2 h1 y| ≤ 1 := fun h1 y => by
    dsimp only [G2]; rw [abs_mul]; nlinarith [hg2 y, hg2 (y + h1), abs_nonneg (g2 y), abs_nonneg (g2 (y + h1))]
  have hstep1 :
      (∑ x : ZMod p, ∑ d : ZMod p, f x * g1 (x + d) * g2 (x + 2 * d) * g3 (x + 3 * d)) ^ 2 ≤
        (p : ℝ) * ∑ h1 : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
          F1 h1 x * G1 h1 (x + d) * G2 h1 (x + 2 * d) := by
    have hrew1 : (∑ x : ZMod p, ∑ d : ZMod p, f x * g1 (x + d) * g2 (x + 2 * d) * g3 (x + 3 * d)) =
        ∑ z : ZMod p, g3 z * (∑ d : ZMod p, f (z - 3 * d) * g1 (z - 2 * d) * g2 (z - d)) := by
      rw [Finset.sum_comm]
      have hinner (d : ZMod p) :
          (∑ x : ZMod p, f x * g1 (x + d) * g2 (x + 2 * d) * g3 (x + 3 * d)) =
            ∑ z : ZMod p, g3 z * (f (z - 3 * d) * g1 (z - 2 * d) * g2 (z - d)) := by
        rw [← sum_shift (3 * d) (fun z => g3 z * (f (z - 3 * d) * g1 (z - 2 * d) * g2 (z - d)))]
        refine Finset.sum_congr rfl fun x _ => ?_
        have h1 : x + 3 * d - 3 * d = x := by ring
        have h2 : x + 3 * d - 2 * d = x + d := by ring
        have h3 : x + 3 * d - d = x + 2 * d := by ring
        rw [h1, h2, h3]; ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [hrew1]
    have hcs1 := sq_sum_le_card_mul_sum_sq (fun z => ∑ d : ZMod p, f (z - 3 * d) * g1 (z - 2 * d) * g2 (z - d)) g3 hg3
    rw [hp_card] at hcs1
    have hexpand1 : (∑ z : ZMod p, (∑ d : ZMod p, f (z - 3 * d) * g1 (z - 2 * d) * g2 (z - d)) ^ 2) =
        ∑ h1 : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p, F1 h1 x * G1 h1 (x + d) * G2 h1 (x + 2 * d) := by
      have hsq : ∀ z : ZMod p, (∑ d : ZMod p, f (z - 3 * d) * g1 (z - 2 * d) * g2 (z - d)) ^ 2 =
          ∑ d : ZMod p, ∑ h1 : ZMod p,
            (f (z - 3 * d) * f (z - 3 * d + 3 * h1)) *
            (g1 (z - 2 * d) * g1 (z - 2 * d + 2 * h1)) *
            (g2 (z - d) * g2 (z - d + h1)) := by
        intro z
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        rw [← sum_neg_shift d (fun d' => (f (z - 3 * d) * g1 (z - 2 * d) * g2 (z - d)) *
            (f (z - 3 * d') * g1 (z - 2 * d') * g2 (z - d')))]
        refine Finset.sum_congr rfl fun h1 _ => ?_
        have a1 : z - 3 * (d - h1) = z - 3 * d + 3 * h1 := by ring
        have a2 : z - 2 * (d - h1) = z - 2 * d + 2 * h1 := by ring
        have a3 : z - (d - h1) = z - d + h1 := by ring
        rw [a1, a2, a3]; ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (∑ z : ZMod p, F1 h1 (z - 3 * d) * G1 h1 (z - 2 * d) * G2 h1 (z - d)) = _
      rw [← sum_shift (3 * d) (fun z => F1 h1 (z - 3 * d) * G1 h1 (z - 2 * d) * G2 h1 (z - d))]
      refine Finset.sum_congr rfl fun x _ => ?_
      have b1 : x + 3 * d - 3 * d = x := by ring
      have b2 : x + 3 * d - 2 * d = x + d := by ring
      have b3 : x + 3 * d - d = x + 2 * d := by ring
      rw [b1, b2, b3]
    rwa [← hexpand1]
  -- Step 2: Group by (h1, z = x + 2*d), eliminate G2
  let F2 (h1 h2 y : ZMod p) : ℝ := F1 h1 y * F1 h1 (y + 2 * h2)
  let H1 (h1 h2 y : ZMod p) : ℝ := G1 h1 y * G1 h1 (y + h2)
  have hH1 : ∀ h1 h2 y, |H1 h1 h2 y| ≤ 1 := fun h1 h2 y => by
    dsimp only [H1]; rw [abs_mul]; nlinarith [hG1 h1 y, hG1 h1 (y + h2), abs_nonneg (G1 h1 y), abs_nonneg (G1 h1 (y + h2))]
  have hstep2 :
      (∑ h1 : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p, F1 h1 x * G1 h1 (x + d) * G2 h1 (x + 2 * d)) ^ 2 ≤
        (p : ℝ) ^ 2 * ∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
          F2 h1 h2 x * H1 h1 h2 (x + d) := by
    have hrew2 : (∑ h1 : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p, F1 h1 x * G1 h1 (x + d) * G2 h1 (x + 2 * d)) =
        ∑ q : ZMod p × ZMod p, G2 q.1 q.2 * (∑ d : ZMod p, F1 q.1 (q.2 - 2 * d) * G1 q.1 (q.2 - d)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Finset.sum_comm]
      have hinner (d : ZMod p) :
          (∑ x : ZMod p, F1 h1 x * G1 h1 (x + d) * G2 h1 (x + 2 * d)) =
            ∑ z : ZMod p, G2 h1 z * (F1 h1 (z - 2 * d) * G1 h1 (z - d)) := by
        rw [← sum_shift (2 * d) (fun z => G2 h1 z * (F1 h1 (z - 2 * d) * G1 h1 (z - d)))]
        refine Finset.sum_congr rfl fun x _ => ?_
        have a1 : x + 2 * d - 2 * d = x := by ring
        have a2 : x + 2 * d - d = x + d := by ring
        rw [a1, a2]; ring
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [hrew2]
    have hcs2 := sq_sum_le_card_mul_sum_sq
      (fun q : ZMod p × ZMod p => ∑ d : ZMod p, F1 q.1 (q.2 - 2 * d) * G1 q.1 (q.2 - d))
      (fun q : ZMod p × ZMod p => G2 q.1 q.2) (fun q => hG2 q.1 q.2)
    have hcard2 : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by
      rw [Fintype.card_prod]; push_cast; rw [hp_card]; ring
    rw [hcard2] at hcs2
    have hexpand2 : (∑ q : ZMod p × ZMod p, (∑ d : ZMod p, F1 q.1 (q.2 - 2 * d) * G1 q.1 (q.2 - d)) ^ 2) =
        ∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p, F2 h1 h2 x * H1 h1 h2 (x + d) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      have hsq : ∀ z : ZMod p, (∑ d : ZMod p, F1 h1 (z - 2 * d) * G1 h1 (z - d)) ^ 2 =
          ∑ d : ZMod p, ∑ h2 : ZMod p,
            F2 h1 h2 (z - 2 * d) * H1 h1 h2 (z - d) := by
        intro z
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        rw [← sum_neg_shift d (fun d' => (F1 h1 (z - 2 * d) * G1 h1 (z - d)) *
            (F1 h1 (z - 2 * d') * G1 h1 (z - d')))]
        refine Finset.sum_congr rfl fun h2 _ => ?_
        have a1 : z - 2 * (d - h2) = z - 2 * d + 2 * h2 := by ring
        have a2 : z - (d - h2) = z - d + h2 := by ring
        dsimp only [F2, H1]; rw [a1, a2]; ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h2 _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← sum_shift (2 * d) (fun z => F2 h1 h2 (z - 2 * d) * H1 h1 h2 (z - d))]
      refine Finset.sum_congr rfl fun x _ => ?_
      have b1 : x + 2 * d - 2 * d = x := by ring
      have b2 : x + 2 * d - d = x + d := by ring
      rw [b1, b2]
    rwa [← hexpand2]
  -- Step 3: Group by (h1, h2, z = x + d), eliminate H1
  have hstep3 :
      (∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p, F2 h1 h2 x * H1 h1 h2 (x + d)) ^ 2 ≤
        (p : ℝ) ^ 4 * ∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p,
          F2 h1 h2 x * F2 h1 h2 (x + h3) := by
    have hrew3 : (∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p, F2 h1 h2 x * H1 h1 h2 (x + d)) =
        ∑ q : (ZMod p × ZMod p) × ZMod p, H1 q.1.1 q.1.2 q.2 * (∑ x : ZMod p, F2 q.1.1 q.1.2 x) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h2 _ => ?_
      rw [Finset.sum_comm]
      have hinner (x : ZMod p) :
          (∑ d : ZMod p, F2 h1 h2 x * H1 h1 h2 (x + d)) =
            ∑ z : ZMod p, H1 h1 h2 z * F2 h1 h2 x := by
        rw [← sum_shift x (fun z => H1 h1 h2 z * F2 h1 h2 x)]
        refine Finset.sum_congr rfl fun d _ => by rw [add_comm x d, mul_comm]
      rw [Finset.sum_comm]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    rw [hrew3]
    have hcs3 := sq_sum_le_card_mul_sum_sq
      (fun q : (ZMod p × ZMod p) × ZMod p => ∑ x : ZMod p, F2 q.1.1 q.1.2 x)
      (fun q : (ZMod p × ZMod p) × ZMod p => H1 q.1.1 q.1.2 q.2) (fun q => hH1 q.1.1 q.1.2 q.2)
    have hcard3 : (Fintype.card ((ZMod p × ZMod p) × ZMod p) : ℝ) = (p : ℝ) ^ 3 := by
      rw [Fintype.card_prod, Fintype.card_prod]; push_cast; rw [hp_card]; ring
    rw [hcard3] at hcs3
    have hexpand3 :
        (∑ q : (ZMod p × ZMod p) × ZMod p, (∑ x : ZMod p, F2 q.1.1 q.1.2 x) ^ 2) =
          (p : ℝ) * ∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p,
            F2 h1 h2 x * F2 h1 h2 (x + h3) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h2 _ => ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp_card]
      congr 1
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      rw [← sum_shift x (fun y => F2 h1 h2 x * F2 h1 h2 y)]
      refine Finset.sum_congr rfl fun h3 _ => by rw [add_comm h3 x]
    rw [hexpand3] at hcs3
    linarith [show (p : ℝ) ^ 3 * ((p : ℝ) * ∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p,
        F2 h1 h2 x * F2 h1 h2 (x + h3)) =
        (p : ℝ) ^ 4 * ∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p,
          F2 h1 h2 x * F2 h1 h2 (x + h3) by ring]
  -- Step 4: Combine Steps 1-3 and reindex (3*h1, 2*h2, h3) -> (u1, u2, u3)
  have hcomb :
      (∑ x : ZMod p, ∑ d : ZMod p, f x * g1 (x + d) * g2 (x + 2 * d) * g3 (x + 3 * d)) ^ 8 ≤
        (p : ℝ) ^ 12 * ∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p,
          F2 h1 h2 x * F2 h1 h2 (x + h3) := by
    set S0 := ∑ x : ZMod p, ∑ d : ZMod p, f x * g1 (x + d) * g2 (x + 2 * d) * g3 (x + 3 * d)
    set S1 := ∑ h1 : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p, F1 h1 x * G1 h1 (x + d) * G2 h1 (x + 2 * d)
    set S2 := ∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p, F2 h1 h2 x * H1 h1 h2 (x + d)
    set S3 := ∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p, F2 h1 h2 x * F2 h1 h2 (x + h3)
    have h4 : S0 ^ 4 ≤ (p : ℝ) ^ 4 * S2 := by
      have hsq1 : (S0 ^ 2) ^ 2 ≤ ((p : ℝ) * S1) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hstep1 2
      calc S0 ^ 4 = (S0 ^ 2) ^ 2 := by ring
        _ ≤ ((p : ℝ) * S1) ^ 2 := hsq1
        _ = (p : ℝ) ^ 2 * S1 ^ 2 := by ring
        _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 * S2) := mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
        _ = (p : ℝ) ^ 4 * S2 := by ring
    have h8 : S0 ^ 8 ≤ (p : ℝ) ^ 12 * S3 := by
      have hsq2 : (S0 ^ 4) ^ 2 ≤ ((p : ℝ) ^ 4 * S2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h4 2
      calc S0 ^ 8 = (S0 ^ 4) ^ 2 := by ring
        _ ≤ ((p : ℝ) ^ 4 * S2) ^ 2 := hsq2
        _ = (p : ℝ) ^ 8 * S2 ^ 2 := by ring
        _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 4 * S3) := mul_le_mul_of_nonneg_left hstep3 (by positivity)
        _ = (p : ℝ) ^ 12 * S3 := by ring
    exact h8
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hU3_eq :
      (∑ h1 : ZMod p, ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ h3 : ZMod p, F2 h1 h2 x * F2 h1 h2 (x + h3)) =
        ∑ x : ZMod p, ∑ u1 : ZMod p, ∑ u2 : ZMod p, ∑ u3 : ZMod p,
          f x * f (x + u1) * f (x + u2) * f (x + u3) *
            f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3) := by
    have hterm : ∀ h1 h2 x u3 : ZMod p,
        F2 h1 h2 x * F2 h1 h2 (x + u3) =
          f x * f (x + 3 * h1) * f (x + 2 * h2) * f (x + u3) *
            f (x + 3 * h1 + 2 * h2) * f (x + 3 * h1 + u3) *
            f (x + 2 * h2 + u3) * f (x + 3 * h1 + 2 * h2 + u3) := by
      intro h1 h2 x u3
      dsimp only [F2, F1]
      have a1 : x + 2 * h2 + 3 * h1 = x + 3 * h1 + 2 * h2 := by ring
      have a2 : x + u3 + 3 * h1 = x + 3 * h1 + u3 := by ring
      have a3 : x + u3 + 2 * h2 = x + 2 * h2 + u3 := by ring
      have a4 : x + 2 * h2 + u3 + 3 * h1 = x + 3 * h1 + 2 * h2 + u3 := by ring
      rw [a1, a2, a3, a4]; ring
    simp_rw [hterm]
    rw [sum_mul_unit (3 : ZMod p) h3ne (fun u1 => ∑ h2 : ZMod p, ∑ x : ZMod p, ∑ u3 : ZMod p,
        f x * f (x + u1) * f (x + 2 * h2) * f (x + u3) *
          f (x + u1 + 2 * h2) * f (x + u1 + u3) *
          f (x + 2 * h2 + u3) * f (x + u1 + 2 * h2 + u3))]
    have hinner1 (u1 : ZMod p) :
        (∑ h2 : ZMod p, ∑ x : ZMod p, ∑ u3 : ZMod p,
          f x * f (x + u1) * f (x + 2 * h2) * f (x + u3) *
            f (x + u1 + 2 * h2) * f (x + u1 + u3) *
            f (x + 2 * h2 + u3) * f (x + u1 + 2 * h2 + u3)) =
        ∑ u2 : ZMod p, ∑ x : ZMod p, ∑ u3 : ZMod p,
          f x * f (x + u1) * f (x + u2) * f (x + u3) *
            f (x + u1 + u2) * f (x + u1 + u3) *
            f (x + u2 + u3) * f (x + u1 + u2 + u3) :=
      sum_mul_unit (2 : ZMod p) h2ne (fun u2 => ∑ x : ZMod p, ∑ u3 : ZMod p,
        f x * f (x + u1) * f (x + u2) * f (x + u3) *
          f (x + u1 + u2) * f (x + u1 + u3) *
          f (x + u2 + u3) * f (x + u1 + u2 + u3))
    simp_rw [hinner1]
    conv_lhs => arg 2; ext u1; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rwa [hU3_eq] at hcomb

theorem gvn_counting_4ap : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1.H1 := by
  intro p _ hp5 E
  dsimp only
  set α : ℝ := (E.card : ℝ) / (p : ℝ)
  set ind : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  set f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hE_le_p : (E.card : ℝ) ≤ (p : ℝ) := by
    have : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
    simpa [ZMod.card] using (Nat.cast_le (α := ℝ)).mpr this
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : α ≤ 1 := (div_le_one hp_pos).mpr hE_le_p
  have hind_abs : ∀ x, |ind x| ≤ 1 := fun x => by
    dsimp only [ind]; split_ifs <;> norm_num
  have hsum_f : ∑ x : ZMod p, f x = 0 := by
    have hsum_ind : ∑ x : ZMod p, ind x = (E.card : ℝ) := by
      simp [ind]
    have hsum_α : ∑ _x : ZMod p, α = (E.card : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      dsimp only [α]; field_simp [hp_pos.ne']
    calc ∑ x : ZMod p, f x = (∑ x : ZMod p, ind x) - (∑ _x : ZMod p, α) := by
            simp only [f, ind, Finset.sum_sub_distrib]
      _ = 0 := by rw [hsum_ind, hsum_α, sub_self]
  let T0 := ∑ x : ZMod p, ∑ d : ZMod p, f x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)
  let T1 := ∑ x : ZMod p, ∑ d : ZMod p, f x * ind (x + d) * ind (x + 2 * d) * (1 : ℝ)
  have htelescope :
      (∑ x : ZMod p, ∑ d : ZMod p, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) -
        α ^ 4 * (p : ℝ) ^ 2 = T0 + α * T1 := by
    have hα4 : α ^ 4 * (p : ℝ) ^ 2 = ∑ _x : ZMod p, ∑ _d : ZMod p, α * α * α * α := by
      simp [ZMod.card]; ring
    rw [hα4]
    have hT2 : (∑ x : ZMod p, ∑ d : ZMod p, α * α * f (x + 2 * d) * ind (x + 3 * d)) = 0 := by
      have hswap : (∑ x : ZMod p, ∑ d : ZMod p, α * α * f (x + 2 * d) * ind (x + 3 * d)) =
          α * α * (∑ y : ZMod p, f y) * (∑ z : ZMod p, ind z) := by
        rw [Finset.sum_comm]
        have hinner (d : ZMod p) :
            (∑ x : ZMod p, α * α * f (x + 2 * d) * ind (x + 3 * d)) =
              ∑ y : ZMod p, α * α * f y * ind (y + d) := by
          rw [← sum_shift (2 * d) (fun y => α * α * f y * ind (y + d))]
          refine Finset.sum_congr rfl fun x _ => by
            have : x + 2 * d + d = x + 3 * d := by ring
            rw [this]
        simp_rw [hinner]
        rw [Finset.sum_comm]
        have hinner2 (y : ZMod p) :
            (∑ d : ZMod p, α * α * f y * ind (y + d)) =
              (α * α * f y) * (∑ z : ZMod p, ind z) := by
          rw [← Finset.mul_sum]
          congr 1
          have := sum_shift y ind
          simpa [add_comm] using this
        simp_rw [hinner2, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hswap, hsum_f, mul_zero, zero_mul]
    have hT3 : (∑ x : ZMod p, ∑ d : ZMod p, α * α * α * f (x + 3 * d)) = 0 := by
      rw [Finset.sum_comm]
      have hinner (d : ZMod p) : (∑ x : ZMod p, α * α * α * f (x + 3 * d)) = 0 := by
        rw [← Finset.mul_sum, sum_shift (3 * d) f, hsum_f, mul_zero]
      simp [hinner]
    have hT1_eq : α * T1 = ∑ x : ZMod p, ∑ d : ZMod p, α * f (x + d) * ind (x + 2 * d) * ind (x + 3 * d) := by
      dsimp only [T1]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← sum_shift d (fun y => α * (f y * ind (y + d) * ind (y + 2 * d) * 1))]
      refine Finset.sum_congr rfl fun x _ => by
        have a1 : x + d + d = x + 2 * d := by ring
        have a2 : x + d + 2 * d = x + 3 * d := by ring
        rw [a1, a2]; ring
    have hdiff : (∑ x : ZMod p, ∑ d : ZMod p, ind x * ind (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) -
        (∑ _x : ZMod p, ∑ _d : ZMod p, α * α * α * α) =
        T0 + (∑ x : ZMod p, ∑ d : ZMod p, α * f (x + d) * ind (x + 2 * d) * ind (x + 3 * d)) +
        (∑ x : ZMod p, ∑ d : ZMod p, α * α * f (x + 2 * d) * ind (x + 3 * d)) +
        (∑ x : ZMod p, ∑ d : ZMod p, α * α * α * f (x + 3 * d)) := by
      dsimp only [T0]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
      have hf : ∀ z, ind z = f z + α := fun z => by dsimp only [f, ind]; ring
      rw [hf x, hf (x + d), hf (x + 2 * d), hf (x + 3 * d)]; ring
    rw [hdiff, hT2, hT3, ← hT1_eq]; ring
  rw [htelescope]
  set U3 := ∑ x : ZMod p, ∑ u1 : ZMod p, ∑ u2 : ZMod p, ∑ u3 : ZMod p,
    f x * f (x + u1) * f (x + u2) * f (x + u3) *
      f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3)
  have hT0 : T0 ^ 8 ≤ (p : ℝ) ^ 12 * U3 := gvn_U3 hp5 f ind ind ind hind_abs hind_abs hind_abs
  have hT1 : T1 ^ 8 ≤ (p : ℝ) ^ 12 * U3 :=
    gvn_U3 hp5 f ind ind (fun _ => 1) hind_abs hind_abs (fun _ => by norm_num)
  have hαT1 : (α * T1) ^ 8 ≤ (p : ℝ) ^ 12 * U3 := by
    have hα8 : α ^ 8 ≤ 1 := by
      calc α ^ 8 ≤ 1 ^ 8 := pow_le_pow_left₀ hα0 hα1 8
        _ = 1 := one_pow 8
    calc (α * T1) ^ 8 = α ^ 8 * T1 ^ 8 := mul_pow α T1 8
      _ ≤ 1 * T1 ^ 8 := mul_le_mul_of_nonneg_right hα8 (by positivity)
      _ = T1 ^ 8 := one_mul _
      _ ≤ (p : ℝ) ^ 12 * U3 := hT1
  have hU3_nonneg : 0 ≤ (p : ℝ) ^ 12 * U3 := le_trans (by positivity) hT0
  have hadd8 : ∀ a b : ℝ, (a + b) ^ 8 ≤ 128 * (a ^ 8 + b ^ 8) := fun a b => by
    have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have h2 : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
      have hsq : ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
      have hab : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
      nlinarith
    have hsq2 : ((a + b) ^ 4) ^ 2 ≤ (8 * (a ^ 4 + b ^ 4)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have hab4 : (a ^ 4 + b ^ 4) ^ 2 ≤ 2 * (a ^ 8 + b ^ 8) := by nlinarith [sq_nonneg (a ^ 4 - b ^ 4)]
    nlinarith
  calc (T0 + α * T1) ^ 8
      ≤ 128 * (T0 ^ 8 + (α * T1) ^ 8) := hadd8 T0 (α * T1)
    _ ≤ 128 * ((p : ℝ) ^ 12 * U3 + (p : ℝ) ^ 12 * U3) := by linarith
    _ = 256 * ((p : ℝ) ^ 12 * U3) := by ring
    _ ≤ (15 : ℝ) ^ 8 * ((p : ℝ) ^ 12 * U3) := by nlinarith
    _ = (15 : ℝ) ^ 8 * (p : ℝ) ^ 12 * U3 := by ring

end OMA.E142_R2_R2_R1_R1_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1.H1 :=
  OMA.E142_R2_R2_R1_R1_H1.gvn_counting_4ap
