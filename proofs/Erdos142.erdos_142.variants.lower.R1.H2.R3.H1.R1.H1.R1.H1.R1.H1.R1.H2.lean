import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Additive quadruples in the large derivative spectrum (step `H2`)

For `f : ZMod p → ℝ` bounded by 1 whose U^3 cube sum is at least `η p^4`, the large spectrum
`Γ = {(h, ξ) : Φ(h, ξ) ≥ (η/2) p^2}`, `Φ(h, ξ) = |∑_x f(x) f(x+h) e(xξ/p)|^2`, has at most `2/η` points in every
fibre, at least `(η/2) p` points, and at least `(η^4/16) p^3` additive quadruples.

Write `K4 y k u = f(y) f(y+k) f(y+u) f(y+u+k)`.
* `Phi_eq`: `Φ(k, ξ) = ∑_u (∑_y K4 y k u) e(uξ/p)`.
* `sum_Phi_le` (Parseval): `∑_ξ Φ(k, ξ) = p ∑_y (f(y) f(y+k))^2 ≤ p^2`; this is the fibre bound.
* `sum_all_Phi_sq`: `∑_{k,ξ} Φ(k, ξ)^2 = p` times the cube sum, so the large spectrum carries
  `∑_Γ Φ^2 ≥ (η/2) p^5`, hence `W = ∑_Γ Φ ≥ (η/2) p^3` and `|Γ| ≥ (η/2) p`.
* `gowers_energy` (Gowers 1998): `W = ∑_{u,y} f(y) f(y+u) T(u,y)` with
  `T(u,y) = ∑_{γ ∈ Γ} f(y+γ.1) f(y+γ.1+u) e(u γ.2/p)`, so `W^2 ≤ p^2 ∑ |T|^2 = p^2 ∑_{γ,γ' ∈ Γ} Φ(γ - γ')`
  (`W_sq_le`, `sum_normSq_TT`), and Cauchy-Schwarz over the differences (`energy_cs`) with `∑ Φ^2 ≤ p^5`
  gives `W^4 ≤ p^9 E(Γ)`.
-/

namespace E142Gowers

open Finset

section General

lemma sum_rot {ι : Type*} [Fintype ι] (G : ι → ι → ι → ι → ℝ) :
    ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, G x h₁ h₂ h₃ = ∑ h₃, ∑ x, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ := by
  calc ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, G x h₁ h₂ h₃ = ∑ x, ∑ h₁, ∑ h₃, ∑ h₂, G x h₁ h₂ h₃ :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₁ _ => Finset.sum_comm))
    _ = ∑ x, ∑ h₃, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ h₃, ∑ x, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ := Finset.sum_comm

lemma sum_swap4 {ι κ : Type*} (s : Finset ι) (t : Finset κ) (G : ι → ι → κ → κ → ℂ) :
    ∑ u ∈ s, ∑ y ∈ s, ∑ γ ∈ t, ∑ γ' ∈ t, G u y γ γ'
      = ∑ γ ∈ t, ∑ γ' ∈ t, ∑ u ∈ s, ∑ y ∈ s, G u y γ γ' := by
  calc ∑ u ∈ s, ∑ y ∈ s, ∑ γ ∈ t, ∑ γ' ∈ t, G u y γ γ'
      = ∑ u ∈ s, ∑ γ ∈ t, ∑ y ∈ s, ∑ γ' ∈ t, G u y γ γ' :=
        Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
    _ = ∑ γ ∈ t, ∑ u ∈ s, ∑ y ∈ s, ∑ γ' ∈ t, G u y γ γ' := Finset.sum_comm
    _ = ∑ γ ∈ t, ∑ u ∈ s, ∑ γ' ∈ t, ∑ y ∈ s, G u y γ γ' :=
        Finset.sum_congr rfl (fun γ _ => Finset.sum_congr rfl (fun u _ => Finset.sum_comm))
    _ = ∑ γ ∈ t, ∑ γ' ∈ t, ∑ u ∈ s, ∑ y ∈ s, G u y γ γ' :=
        Finset.sum_congr rfl (fun γ _ => Finset.sum_comm)

lemma sum_card_filter_eq {β : Type*} (A : Finset β) (R : β → β → Prop) [DecidableRel R] :
    ∑ v ∈ A, (A.filter (fun a => R a v)).card = ((A ×ˢ A).filter (fun q => R q.1 q.2)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_product]
  exact Finset.sum_comm

lemma abs_mul_le_one' {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hx (abs_nonneg _) hy

/-- Cauchy-Schwarz over the differences of a finite set: the energy bounds the sum of `Φ (γ - γ')`. -/
lemma energy_cs {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α] (Γ : Finset α)
    (Φ : α → ℝ) :
    (∑ γ ∈ Γ, ∑ γ' ∈ Γ, Φ (γ - γ')) ^ 2 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
        * ∑ d : α, Φ d ^ 2 := by
  have h1 : ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Φ (γ - γ')
      = ∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) * Φ d := by
    rw [← Finset.sum_product' Γ Γ (fun γ γ' => Φ (γ - γ')),
      ← Finset.sum_fiberwise' (Γ ×ˢ Γ) (fun q : α × α => q.1 - q.2) Φ]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2n : ∑ d : α, ((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card ^ 2
      ≤ (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    have e1 : ∑ d : α, ((Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d)).card ^ 2
        = ∑ d : α, ∑ _q ∈ (Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d),
            ((Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d)).card := by
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.sum_const, smul_eq_mul, sq]
    have e2 := Finset.sum_fiberwise' (Γ ×ˢ Γ) (fun q : α × α => q.1 - q.2)
      (fun d => ((Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d)).card)
    have e3 := sum_card_filter_eq (Γ ×ˢ Γ) (fun q u : α × α => q.1 - q.2 = u.1 - u.2)
    have e4 : (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun w : (α × α) × (α × α) => w.1.1 - w.1.2 = w.2.1 - w.2.2)).card
        ≤ (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
          (fun q : (α × α) × (α × α) => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
      refine Finset.card_le_card_of_injOn
        (fun w : (α × α) × (α × α) => ((w.1.1, w.2.2), (w.2.1, w.1.2))) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_product] at hw
        obtain ⟨⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩, hd⟩ := hw
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
          Finset.mem_product]
        exact ⟨⟨⟨h11, h22⟩, ⟨h21, h12⟩⟩, sub_eq_sub_iff_add_eq_add.mp hd⟩
      · intro w _ w' _ h
        have h1 := (Prod.mk.injEq _ _ _ _).mp h
        have h2 := (Prod.mk.injEq _ _ _ _).mp h1.1
        have h3 := (Prod.mk.injEq _ _ _ _).mp h1.2
        exact Prod.ext (Prod.ext h2.1 h3.2) (Prod.ext h3.1 h2.2)
    rw [e1, e2, e3]
    exact e4
  have h2 : ∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) ^ 2
      ≤ ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    exact_mod_cast h2n
  rw [h1]
  calc (∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) * Φ d) ^ 2
      ≤ (∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) ^ 2)
          * ∑ d : α, Φ d ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
          * ∑ d : α, Φ d ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg (fun d _ => sq_nonneg _))

end General

section Char

variable {p : ℕ} [Fact p.Prime]

lemma exp_eq_stdAddChar (t : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma norm_char (t : ZMod p) : ‖(ZMod.stdAddChar t : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma conj_char (t : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar t : ℂ) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_char t)]

lemma sum_char (t : ZMod p) :
    ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ) = if t = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) t (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  have h' : ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ)
      = ∑ x : ZMod p, (ZMod.stdAddChar (x * t) : ℂ) :=
    Finset.sum_congr rfl (fun ξ _ => by rw [mul_comm])
  rw [h', h]
  split_ifs
  · rfl
  · exact Nat.cast_zero

lemma card_zmod_real : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
  rw [Finset.card_univ, ZMod.card]

lemma plancherel (c d : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (∑ u : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, (d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (p : ℂ) * ∑ u : ZMod p, ((c u * d u : ℝ) : ℂ) := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  have h : ∀ v : ZMod p, ∑ ξ : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ) *
        ((d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (c u : ℂ) * (d v : ℂ) * (if u - v = 0 then (p : ℂ) else 0) := by
    intro v
    rw [← sum_char (u - v), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    have h3 : (ZMod.stdAddChar (u * ξ) : ℂ) * ZMod.stdAddChar (-(v * ξ))
        = ZMod.stdAddChar ((u - v) * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination (c u : ℂ) * (d v : ℂ) * h3
  simp_rw [h]
  rw [Finset.sum_eq_single u]
  · rw [sub_self, if_pos rfl]
    push_cast
    ring
  · intro v _ hv
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hv)), mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ u) h'

lemma normSq_expand (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        (∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (-(y * ξ))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]

lemma normSq_fourier (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
  rw [normSq_expand, Finset.mul_sum]
  have h2 : ∀ y : ZMod p, (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        ((a y : ℂ) * ZMod.stdAddChar (-(y * ξ)))
      = ∑ u : ZMod p, ((a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
    intro y
    rw [Finset.sum_mul]
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun u => ?_)).symm
    have h3 : (ZMod.stdAddChar ((y + u) * ξ) : ℂ) * ZMod.stdAddChar (-(y * ξ))
        = ZMod.stdAddChar (u * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [Equiv.coe_addLeft, Complex.ofReal_mul]
    linear_combination (-(a y : ℂ) * (a (y + u) : ℂ)) * h3
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]

lemma parseval (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2
      = (p : ℝ) * ∑ y : ZMod p, a y ^ 2 := by
  have h : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ y : ZMod p, a y ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [normSq_expand]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

lemma fourth_moment (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2
      = (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) ^ 2 := by
  have key : ∀ ξ : ZMod p,
      (((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ)
      = (∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, ((∑ y : ZMod p, a y * a (y + v) : ℝ) : ℂ)
          * ZMod.stdAddChar (-(v * ξ))) := by
    intro ξ
    have h1 := normSq_fourier a ξ
    have h2 : (starRingEnd ℂ)
          ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
        = ∑ v : ZMod p, ((∑ y : ZMod p, a y * a (y + v) : ℝ) : ℂ)
          * ZMod.stdAddChar (-(v * ξ)) := by
      rw [h1, map_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]
    rw [Complex.conj_ofReal] at h2
    rw [← h1, ← h2]
    push_cast
    ring
  have h : ((∑ ξ : ZMod p,
        (‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [key]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

/-- the squared derivative Fourier coefficient -/
noncomputable def Phi (f : ZMod p → ℝ) (k ξ : ZMod p) : ℝ :=
  ‖∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2

/-- the four-fold kernel -/
noncomputable def K4 (f : ZMod p → ℝ) (y k u : ZMod p) : ℝ :=
  f y * f (y + k) * (f (y + u) * f (y + u + k))

/-- Gowers' auxiliary sum -/
noncomputable def TT (f : ZMod p → ℝ) (Γ : Finset (ZMod p × ZMod p)) (u y : ZMod p) : ℂ :=
  ∑ γ ∈ Γ, ((f (y + γ.1) * f (y + γ.1 + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * γ.2)

lemma Phi_nonneg (f : ZMod p → ℝ) (k ξ : ZMod p) : 0 ≤ Phi f k ξ := by
  unfold Phi
  positivity

lemma Phi_eq (f : ZMod p → ℝ) (k ξ : ZMod p) :
    ((Phi f k ξ : ℝ) : ℂ)
      = ∑ u : ZMod p, ((∑ y : ZMod p, K4 f y k u : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) :=
  normSq_fourier (fun x => f x * f (x + k)) ξ

lemma Phi_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (k ξ : ZMod p) :
    Phi f k ξ ≤ (p : ℝ) ^ 2 := by
  unfold Phi
  have h : ‖∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ)‖ ≤ (p : ℝ) := by
    calc ‖∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ)‖
        ≤ ∑ x : ZMod p, ‖((f x * f (x + k) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun x _ => ?_)
          rw [norm_mul, norm_char, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact abs_mul_le_one' (hf x) (hf (x + k))
      _ = (p : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_zmod_real]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma sum_Phi_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (k : ZMod p) :
    ∑ ξ : ZMod p, Phi f k ξ ≤ (p : ℝ) ^ 2 := by
  have h' : ∑ ξ : ZMod p, Phi f k ξ = (p : ℝ) * ∑ y : ZMod p, (f y * f (y + k)) ^ 2 :=
    parseval (fun x => f x * f (x + k))
  rw [h', sq]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∑ y : ZMod p, (f y * f (y + k)) ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) := by
        refine Finset.sum_le_sum (fun y _ => ?_)
        have h1 := abs_mul_le_one' (hf y) (hf (y + k))
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) h1
    _ = (p : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_zmod_real]

lemma sum_Phi_sq (f : ZMod p → ℝ) (k : ZMod p) :
    ∑ ξ : ZMod p, Phi f k ξ ^ 2 = (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, K4 f y k u) ^ 2 :=
  fourth_moment (fun x => f x * f (x + k))

lemma sq_sum_K4 (f : ZMod p → ℝ) (k u : ZMod p) :
    (∑ y : ZMod p, K4 f y k u) ^ 2
      = ∑ x : ZMod p, ∑ h₂ : ZMod p, K4 f x k u * K4 f (x + h₂) k u := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact (Fintype.sum_equiv (Equiv.addLeft x) (fun h₂ => K4 f x k u * K4 f (x + h₂) k u)
    (fun z => K4 f x k u * K4 f z k u) (fun _ => rfl)).symm

lemma u3_eq (f : ZMod p → ℝ) :
    ∑ k : ZMod p, ∑ u : ZMod p, (∑ y : ZMod p, K4 f y k u) ^ 2 =
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  rw [sum_rot]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp_rw [sq_sum_K4]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₁ _ =>
    Finset.sum_congr rfl (fun h₂ _ => ?_)))
  unfold K4
  rw [add_right_comm x h₂ h₁]
  ring

/-- the total fourth moment is `p` times the cube sum -/
lemma sum_all_Phi_sq (f : ZMod p → ℝ) :
    ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ^ 2 = (p : ℝ) *
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  rw [Fintype.sum_prod_type, ← u3_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => sum_Phi_sq f k)

lemma sum_all_Phi_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ≤ (p : ℝ) ^ 3 := by
  rw [Fintype.sum_prod_type]
  calc ∑ k : ZMod p, ∑ ξ : ZMod p, Phi f k ξ ≤ ∑ _k : ZMod p, (p : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun k _ => sum_Phi_le f hf k)
    _ = (p : ℝ) ^ 3 := by
        rw [Finset.sum_const, nsmul_eq_mul, card_zmod_real]
        ring

lemma sum_all_Phi_sq_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ^ 2 ≤ (p : ℝ) ^ 5 := by
  calc ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ^ 2
      ≤ ∑ γ : ZMod p × ZMod p, (p : ℝ) ^ 2 * Phi f γ.1 γ.2 := by
        refine Finset.sum_le_sum (fun γ _ => ?_)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (Phi_le f hf γ.1 γ.2) (Phi_nonneg f γ.1 γ.2)
    _ = (p : ℝ) ^ 2 * ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 := by rw [Finset.mul_sum]
    _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (sum_all_Phi_le f hf) (by positivity)
    _ = (p : ℝ) ^ 5 := by ring

lemma W_eq (f : ZMod p → ℝ) (Γ : Finset (ZMod p × ZMod p)) :
    ((∑ γ ∈ Γ, Phi f γ.1 γ.2 : ℝ) : ℂ) =
      ∑ u : ZMod p, ∑ y : ZMod p, ((f y * f (y + u) : ℝ) : ℂ) * TT f Γ u y := by
  rw [Complex.ofReal_sum]
  simp_rw [Phi_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  unfold TT
  simp_rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun γ _ => ?_))
  unfold K4
  rw [add_right_comm y u γ.1]
  push_cast
  ring

lemma W_sq_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (Γ : Finset (ZMod p × ZMod p)) :
    (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 2
      ≤ (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 := by
  have hW0 : 0 ≤ ∑ γ ∈ Γ, Phi f γ.1 γ.2 :=
    Finset.sum_nonneg (fun γ _ => Phi_nonneg f γ.1 γ.2)
  have h1 : ∑ γ ∈ Γ, Phi f γ.1 γ.2 ≤ ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ := by
    have h2 : ‖((∑ γ ∈ Γ, Phi f γ.1 γ.2 : ℝ) : ℂ)‖
        ≤ ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ := by
      rw [W_eq f Γ]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun u _ => ?_))
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun y _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |f y * f (y + u)| * ‖TT f Γ u y‖ ≤ 1 * ‖TT f Γ u y‖ :=
            mul_le_mul_of_nonneg_right (abs_mul_le_one' (hf y) (hf (y + u))) (norm_nonneg _)
        _ = ‖TT f Γ u y‖ := one_mul _
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW0] at h2
  have h3 : (∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖) ^ 2
      ≤ (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p × ZMod p)))
      (f := fun q => ‖TT f Γ q.1 q.2‖)
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.sum_prod_type,
      Fintype.sum_prod_type] at hcs
    calc (∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖) ^ 2
        ≤ ((p * p : ℕ) : ℝ) * ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 := hcs
      _ = (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 := by
          push_cast
          ring
  calc (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 2 ≤ (∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖) ^ 2 :=
        pow_le_pow_left₀ hW0 h1 2
    _ ≤ _ := h3

lemma sum_normSq_TT (f : ZMod p → ℝ) (Γ : Finset (ZMod p × ZMod p)) :
    ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2
      = ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2) := by
  have hT : ∀ u y : ZMod p, ((‖TT f Γ u y‖ ^ 2 : ℝ) : ℂ) =
      ∑ γ ∈ Γ, ∑ γ' ∈ Γ,
        ((f (y + γ.1) * f (y + γ.1 + u) * (f (y + γ'.1) * f (y + γ'.1 + u)) : ℝ) : ℂ)
          * ZMod.stdAddChar (u * (γ.2 - γ'.2)) := by
    intro u y
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold TT
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun γ _ => Finset.sum_congr rfl (fun γ' _ => ?_))
    rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]
    have h3 : (ZMod.stdAddChar (u * γ.2) : ℂ) * ZMod.stdAddChar (-(u * γ'.2))
        = ZMod.stdAddChar (u * (γ.2 - γ'.2)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    push_cast
    linear_combination ((f (y + γ.1) : ℂ) * (f (y + γ.1 + u) : ℂ) *
      ((f (y + γ'.1) : ℂ) * (f (y + γ'.1 + u) : ℂ))) * h3
  have h : ((∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 : ℝ) : ℂ)
      = ((∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum]
    simp_rw [hT, Phi_eq]
    rw [sum_swap4]
    refine Finset.sum_congr rfl (fun γ _ => Finset.sum_congr rfl (fun γ' _ =>
      Finset.sum_congr rfl (fun u _ => ?_)))
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 2
    refine Fintype.sum_equiv (Equiv.addRight γ'.1) _ _ (fun y => ?_)
    have e1 : y + γ'.1 + (γ.1 - γ'.1) = y + γ.1 := by ring
    have e2 : y + γ'.1 + u + (γ.1 - γ'.1) = y + γ.1 + u := by ring
    simp only [Equiv.coe_addRight, K4]
    rw [e1, e2]
    ring
  exact_mod_cast h

/-- Gowers: the fourth power of the spectral mass is at most `p^9` times the additive energy. -/
lemma gowers_energy (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (Γ : Finset (ZMod p × ZMod p)) :
    (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 4 ≤ (p : ℝ) ^ 9 *
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  have h1 := W_sq_le f hf Γ
  rw [sum_normSq_TT] at h1
  have h2 := energy_cs Γ (fun d : ZMod p × ZMod p => Phi f d.1 d.2)
  have h3 := sum_all_Phi_sq_le f hf
  have hS0 : 0 ≤ ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2) :=
    Finset.sum_nonneg (fun γ _ => Finset.sum_nonneg (fun γ' _ => Phi_nonneg f _ _))
  have hE0 : (0 : ℝ) ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) :=
    Nat.cast_nonneg _
  have h2' : (∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2)) ^ 2 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
        * (p : ℝ) ^ 5 :=
    le_trans h2 (mul_le_mul_of_nonneg_left h3 hE0)
  calc (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 4 = ((∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 2 * ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (p : ℝ) ^ 4 * (∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2)) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 4 *
        (((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
          * (p : ℝ) ^ 5) := mul_le_mul_of_nonneg_left h2' (by positivity)
    _ = _ := by ring

theorem h2_main (f : ZMod p → ℝ) (η : ℝ) (hf : ∀ x, |f x| ≤ 1) (hη : 0 < η)
    (hU : η * (p : ℝ) ^ 4 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) :
    ∃ Γ : Finset (ZMod p × ZMod p),
      (∀ u ∈ Γ, (η / 2) * (p : ℝ) ^ 2 ≤ Phi f u.1 u.2) ∧
      (∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 2 / η) ∧
      (η / 2) * (p : ℝ) ≤ (Γ.card : ℝ) ∧
      (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Finset (ZMod p × ZMod p), Γ = Finset.univ.filter
      (fun γ : ZMod p × ZMod p => η / 2 * (p : ℝ) ^ 2 ≤ Phi f γ.1 γ.2) := ⟨_, rfl⟩
  have hmem : ∀ γ : ZMod p × ZMod p, γ ∈ Γ ↔ η / 2 * (p : ℝ) ^ 2 ≤ Phi f γ.1 γ.2 := by
    intro γ
    rw [hΓ, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  -- total fourth moment
  have hS2 : η * (p : ℝ) ^ 5 ≤ ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ^ 2 := by
    rw [sum_all_Phi_sq]
    calc η * (p : ℝ) ^ 5 = (p : ℝ) * (η * (p : ℝ) ^ 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hU hp.le
  have hS1 := sum_all_Phi_le f hf
  -- split into the large spectrum and its complement
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod p × ZMod p))
    (fun γ : ZMod p × ZMod p => η / 2 * (p : ℝ) ^ 2 ≤ Phi f γ.1 γ.2)
    (fun γ => Phi f γ.1 γ.2 ^ 2)
  rw [← hΓ] at hsplit
  have hsmall : ∑ γ ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun γ : ZMod p × ZMod p => ¬ η / 2 * (p : ℝ) ^ 2 ≤ Phi f γ.1 γ.2), Phi f γ.1 γ.2 ^ 2
      ≤ η / 2 * (p : ℝ) ^ 5 := by
    calc ∑ γ ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun γ : ZMod p × ZMod p => ¬ η / 2 * (p : ℝ) ^ 2 ≤ Phi f γ.1 γ.2), Phi f γ.1 γ.2 ^ 2
        ≤ ∑ γ ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter
          (fun γ : ZMod p × ZMod p => ¬ η / 2 * (p : ℝ) ^ 2 ≤ Phi f γ.1 γ.2),
            η / 2 * (p : ℝ) ^ 2 * Phi f γ.1 γ.2 := by
          refine Finset.sum_le_sum (fun γ hγ => ?_)
          rw [sq]
          exact mul_le_mul_of_nonneg_right (not_le.mp (Finset.mem_filter.mp hγ).2).le
            (Phi_nonneg f γ.1 γ.2)
      _ ≤ ∑ γ : ZMod p × ZMod p, η / 2 * (p : ℝ) ^ 2 * Phi f γ.1 γ.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun γ _ _ => mul_nonneg (by positivity) (Phi_nonneg f γ.1 γ.2))
      _ = η / 2 * (p : ℝ) ^ 2 * ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 := by
          rw [Finset.mul_sum]
      _ ≤ η / 2 * (p : ℝ) ^ 2 * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = η / 2 * (p : ℝ) ^ 5 := by ring
  have hbig : η / 2 * (p : ℝ) ^ 5 ≤ ∑ γ ∈ Γ, Phi f γ.1 γ.2 ^ 2 := by linarith
  -- spectral mass and size of Γ
  have hW : η / 2 * (p : ℝ) ^ 3 ≤ ∑ γ ∈ Γ, Phi f γ.1 γ.2 := by
    have h1 : ∑ γ ∈ Γ, Phi f γ.1 γ.2 ^ 2 ≤ (p : ℝ) ^ 2 * ∑ γ ∈ Γ, Phi f γ.1 γ.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun γ _ => ?_)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (Phi_le f hf γ.1 γ.2) (Phi_nonneg f γ.1 γ.2)
    have h2 : (p : ℝ) ^ 2 * (η / 2 * (p : ℝ) ^ 3) ≤ (p : ℝ) ^ 2 * ∑ γ ∈ Γ, Phi f γ.1 γ.2 := by
      calc (p : ℝ) ^ 2 * (η / 2 * (p : ℝ) ^ 3) = η / 2 * (p : ℝ) ^ 5 := by ring
        _ ≤ _ := hbig.trans h1
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hcard : η / 2 * (p : ℝ) ≤ (Γ.card : ℝ) := by
    have h1 : ∑ γ ∈ Γ, Phi f γ.1 γ.2 ^ 2 ≤ (Γ.card : ℝ) * (p : ℝ) ^ 4 := by
      calc ∑ γ ∈ Γ, Phi f γ.1 γ.2 ^ 2 ≤ ∑ _γ ∈ Γ, (p : ℝ) ^ 4 := by
            refine Finset.sum_le_sum (fun γ _ => ?_)
            calc Phi f γ.1 γ.2 ^ 2 ≤ ((p : ℝ) ^ 2) ^ 2 :=
                  pow_le_pow_left₀ (Phi_nonneg f γ.1 γ.2) (Phi_le f hf γ.1 γ.2) 2
              _ = (p : ℝ) ^ 4 := by ring
        _ = (Γ.card : ℝ) * (p : ℝ) ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (η / 2 * (p : ℝ)) * (p : ℝ) ^ 4 ≤ (Γ.card : ℝ) * (p : ℝ) ^ 4 := by
      calc (η / 2 * (p : ℝ)) * (p : ℝ) ^ 4 = η / 2 * (p : ℝ) ^ 5 := by ring
        _ ≤ _ := hbig.trans h1
    exact le_of_mul_le_mul_right h2 (by positivity)
  refine ⟨Γ, fun u hu => (hmem u).mp hu, ?_, hcard, ?_⟩
  · -- at most 2/η points in each fibre
    intro h
    have hinj : ∀ u ∈ Γ.filter (fun u : ZMod p × ZMod p => u.1 = h),
        ∀ v ∈ Γ.filter (fun u : ZMod p × ZMod p => u.1 = h), u.2 = v.2 → u = v := by
      intro u hu v hv huv
      exact Prod.ext ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) huv
    have h1 : ((Γ.filter (fun u : ZMod p × ZMod p => u.1 = h)).card : ℝ)
        * (η / 2 * (p : ℝ) ^ 2) ≤ (p : ℝ) ^ 2 := by
      calc ((Γ.filter (fun u : ZMod p × ZMod p => u.1 = h)).card : ℝ) * (η / 2 * (p : ℝ) ^ 2)
          = ∑ _u ∈ Γ.filter (fun u : ZMod p × ZMod p => u.1 = h), η / 2 * (p : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Γ.filter (fun u : ZMod p × ZMod p => u.1 = h), Phi f h u.2 := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            have hu' := Finset.mem_filter.mp hu
            have h3 := (hmem u).mp hu'.1
            rw [hu'.2] at h3
            exact h3
        _ = ∑ ξ ∈ (Γ.filter (fun u : ZMod p × ZMod p => u.1 = h)).image Prod.snd,
              Phi f h ξ := (Finset.sum_image hinj).symm
        _ ≤ ∑ ξ : ZMod p, Phi f h ξ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun ξ _ _ => Phi_nonneg f h ξ)
        _ ≤ (p : ℝ) ^ 2 := sum_Phi_le f hf h
    rw [le_div_iff₀ hη]
    have h2 : (((Γ.filter (fun u : ZMod p × ZMod p => u.1 = h)).card : ℝ) * η) * (p : ℝ) ^ 2
        ≤ 2 * (p : ℝ) ^ 2 := by
      calc (((Γ.filter (fun u : ZMod p × ZMod p => u.1 = h)).card : ℝ) * η) * (p : ℝ) ^ 2
          = 2 * (((Γ.filter (fun u : ZMod p × ZMod p => u.1 = h)).card : ℝ)
              * (η / 2 * (p : ℝ) ^ 2)) := by ring
        _ ≤ 2 * (p : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  · -- additive energy
    have hG := gowers_energy f hf Γ
    have hW4 : (η / 2 * (p : ℝ) ^ 3) ^ 4 ≤ (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hW 4
    have h1 : (p : ℝ) ^ 9 * (η ^ 4 / 16 * (p : ℝ) ^ 3) ≤ (p : ℝ) ^ 9 *
        ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
      calc (p : ℝ) ^ 9 * (η ^ 4 / 16 * (p : ℝ) ^ 3) = (η / 2 * (p : ℝ) ^ 3) ^ 4 := by ring
        _ ≤ _ := hW4.trans hG
    exact le_of_mul_le_mul_left h1 (by positivity)

end Char

end E142Gowers

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro p _ f η hf hη hU
  obtain ⟨Γ, h1, h2, h3, h4⟩ := E142Gowers.h2_main f η hf hη hU
  refine ⟨Γ, ?_, h2, h3, h4⟩
  intro u hu
  have h5 := h1 u hu
  unfold E142Gowers.Phi at h5
  simp_rw [E142Gowers.exp_eq_stdAddChar]
  exact h5
