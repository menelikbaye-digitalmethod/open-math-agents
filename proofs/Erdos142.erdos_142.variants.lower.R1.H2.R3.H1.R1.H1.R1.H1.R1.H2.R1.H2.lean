import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace OMA.S18g
open Finset
theorem pars {p : ℕ} [Fact p.Prime] (G : ZMod p → ℝ) :
    ∑ r : ZMod p, ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r)‖ ^ 2
      = p * ∑ x : ZMod p, G x ^ 2 := by
  have key : ∑ r : ZMod p, (∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r)) *
      (starRingEnd ℂ) (∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r))
      = (p : ℂ) * ∑ x : ZMod p, (G x : ℂ) ^ 2 := by
    simp_rw [map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    have h1 : ∀ y : ZMod p, ∑ r : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * r) *
        ((G y : ℂ) * ZMod.stdAddChar (-(y * r)))
        = (G x : ℂ) * (G y : ℂ) * (if x - y = 0 then (p : ℂ) else 0) := by
      intro y
      have h2 := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) (x - y)
        (ZMod.isPrimitive_stdAddChar p)
      rw [ZMod.card] at h2
      have h3 : (if x - y = 0 then (p : ℂ) else 0)
          = ∑ r : ZMod p, ZMod.stdAddChar (N := p) (r * (x - y)) := by
        rw [h2]; split_ifs <;> simp
      rw [h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : r * (x - y) = x * r + -(y * r) := by ring
      rw [this, AddChar.map_add_eq_mul]; ring
    simp_rw [h1]
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hy
      have : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      simp [this]
    · simp
  have h4 : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h4] at key
  have := congrArg Complex.re key
  rw [← Complex.ofReal_sum] at this
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re] at this
  exact this
theorem afour {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (r : ZMod p) :
    ∑ a : ZMod p, ((∑ x : ZMod p, g x * g (x + a) : ℝ) : ℂ) * ZMod.stdAddChar (a * r)
      = ((‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * r)‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
  simp only [map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun a => ?_
  simp only [Equiv.coe_addLeft]
  have : a * r = -(x * r) + (x + a) * r := by ring
  rw [this, AddChar.map_add_eq_mul]; ring
theorem fourth {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ r : ZMod p, (‖∑ x : ZMod p, (g x : ℂ) * ZMod.stdAddChar (x * r)‖ ^ 2) ^ 2
      = p * ∑ a : ZMod p, (∑ x : ZMod p, g x * g (x + a)) ^ 2 := by
  have h1 := pars (fun a : ZMod p => ∑ x : ZMod p, g x * g (x + a))
  simp_rw [afour] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
theorem sq_le_one {a : ℝ} (ha : |a| ≤ 1) : a ^ 2 ≤ 1 := by
  rw [abs_le] at ha; nlinarith [ha.1, ha.2]
theorem m1 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hb
noncomputable def W {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h r : ZMod p) : ℝ :=
  ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * r)‖ ^ 2
noncomputable def A {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h u : ZMod p) : ℝ :=
  ∑ x : ZMod p, (f x * f (x + h)) * (f (x + u) * f (x + u + h))
theorem W_nonneg {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h r : ZMod p) : 0 ≤ W f h r := by
  unfold W; positivity
theorem L1 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h r : ZMod p) :
    ∑ u : ZMod p, (A f h u : ℂ) * ZMod.stdAddChar (u * r) = (W f h r : ℂ) := by
  have := afour (fun x => f x * f (x + h)) r
  simpa [A, W] using this
theorem sumW {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (h : ZMod p) :
    ∑ r : ZMod p, W f h r ≤ (p : ℝ) ^ 2 := by
  have h1 := pars (fun x => f x * f (x + h))
  have h2 : ∑ x : ZMod p, (f x * f (x + h)) ^ 2 ≤ p := by
    calc ∑ x : ZMod p, (f x * f (x + h)) ^ 2 ≤ ∑ x : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => sq_le_one (m1 (hf _) (hf _))
      _ = p := by simp
  have h3 : ∑ r : ZMod p, W f h r = p * ∑ x : ZMod p, (f x * f (x + h)) ^ 2 := by
    simpa [W] using h1
  rw [h3, pow_two]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  exact mul_le_mul_of_nonneg_left h2 hp
theorem W_le {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (h r : ZMod p) :
    W f h r ≤ (p : ℝ) ^ 2 :=
  le_trans (Finset.single_le_sum (fun s _ => W_nonneg f h s) (Finset.mem_univ r)) (sumW f hf h)
theorem A_abs_le {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (h u : ZMod p) :
    |A f h u| ≤ p := by
  unfold A
  calc |∑ x : ZMod p, (f x * f (x + h)) * (f (x + u) * f (x + u + h))|
      ≤ ∑ x : ZMod p, |(f x * f (x + h)) * (f (x + u) * f (x + u + h))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : ZMod p, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => m1 (m1 (hf _) (hf _)) (m1 (hf _) (hf _))
    _ = p := by simp
theorem sumW2 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h : ZMod p) :
    ∑ r : ZMod p, W f h r ^ 2 = p * ∑ u : ZMod p, A f h u ^ 2 := by
  have := fourth (fun x => f x * f (x + h))
  simpa [A, W] using this
theorem sumW2_le {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (h : ZMod p) :
    ∑ r : ZMod p, W f h r ^ 2 ≤ (p : ℝ) ^ 4 := by
  rw [sumW2]
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h1 : ∑ u : ZMod p, A f h u ^ 2 ≤ ∑ u : ZMod p, (p : ℝ) ^ 2 :=
    Finset.sum_le_sum fun u _ => by
      have := A_abs_le f hf h u
      rw [abs_le] at this
      nlinarith [this.1, this.2]
  have h2 : ∑ u : ZMod p, (p : ℝ) ^ 2 = (p : ℝ) ^ 3 := by
    simp; ring
  rw [h2] at h1
  calc (p : ℝ) * ∑ u : ZMod p, A f h u ^ 2 ≤ p * (p : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left h1 hp
    _ = (p : ℝ) ^ 4 := by ring
end OMA.S18g
namespace OMA.S18g
open Finset
theorem A_alt {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h t : ZMod p) :
    A f h t = ∑ x : ZMod p, (f x * f (x + t)) * (f (x + h) * f (x + h + t)) := by
  unfold A
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_right_comm x t h]; ring
theorem A_shift {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (h h' t : ZMod p) :
    ∑ x : ZMod p, (f (x + h) * f (x + h + t)) * (f (x + h') * f (x + h' + t))
      = A f (h' - h) t := by
  unfold A
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ fun x => ?_
  simp only [Equiv.coe_addRight]
  rw [show x + h + (h' - h) = x + h' by ring, show x + h + t + (h' - h) = x + h' + t by ring]
  ring
noncomputable def K {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (i : ZMod p × ZMod p) : ℝ :=
  f i.2 * f (i.2 + i.1)
noncomputable def V {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (u i : ZMod p × ZMod p) : ℂ :=
  ((f (i.2 + u.1) * f (i.2 + u.1 + i.1) : ℝ) : ℂ) * ZMod.stdAddChar (i.1 * u.2)
theorem stepA {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (u : ZMod p × ZMod p) :
    (W f u.1 u.2 : ℂ) = ∑ i : ZMod p × ZMod p, (K f i : ℂ) * V f u i := by
  rw [← L1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [A_alt, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [K, V]
  push_cast
  ring
theorem E1 {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (u u' : ZMod p × ZMod p) :
    ∑ i : ZMod p × ZMod p, V f u i * (starRingEnd ℂ) (V f u' i)
      = (W f (u'.1 - u.1) (u.2 - u'.2) : ℂ) := by
  rw [← L1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← A_shift f u.1 u'.1 t, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [V, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
  have : t * (u.2 - u'.2) = t * u.2 + -(t * u'.2) := by ring
  rw [this, AddChar.map_add_eq_mul]
  push_cast
  ring
theorem S_le {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (Γ : Finset (ZMod p × ZMod p)) :
    (∑ u ∈ Γ, W f u.1 u.2) ^ 2
      ≤ (p : ℝ) ^ 2 * ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) := by
  have stepB : ((∑ u ∈ Γ, W f u.1 u.2 : ℝ) : ℂ)
      = ∑ i : ZMod p × ZMod p, (K f i : ℂ) * ∑ u ∈ Γ, V f u i := by
    rw [Complex.ofReal_sum]
    simp_rw [stepA, Finset.mul_sum]
    rw [Finset.sum_comm]
  have stepC : (∑ u ∈ Γ, W f u.1 u.2) ^ 2
      ≤ (∑ i : ZMod p × ZMod p, K f i ^ 2) * ∑ i : ZMod p × ZMod p, ‖∑ u ∈ Γ, V f u i‖ ^ 2 := by
    have h1 : |∑ u ∈ Γ, W f u.1 u.2|
        ≤ ∑ i : ZMod p × ZMod p, |K f i| * ‖∑ u ∈ Γ, V f u i‖ := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, stepB]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p × ZMod p))
      (fun i => |K f i|) (fun i => ‖∑ u ∈ Γ, V f u i‖)
    simp only [sq_abs] at h2
    calc (∑ u ∈ Γ, W f u.1 u.2) ^ 2 = |∑ u ∈ Γ, W f u.1 u.2| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ i : ZMod p × ZMod p, |K f i| * ‖∑ u ∈ Γ, V f u i‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ _ := h2
  have stepD : ∑ i : ZMod p × ZMod p, K f i ^ 2 ≤ (p : ℝ) ^ 2 := by
    calc ∑ i : ZMod p × ZMod p, K f i ^ 2 ≤ ∑ i : ZMod p × ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => sq_le_one (m1 (hf _) (hf _))
      _ = (p : ℝ) ^ 2 := by simp [pow_two]
  have stepE : ∑ i : ZMod p × ZMod p, ‖∑ u ∈ Γ, V f u i‖ ^ 2
      = ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) := by
    have h4 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
      intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h5 : ((∑ i : ZMod p × ZMod p, ‖∑ u ∈ Γ, V f u i‖ ^ 2 : ℝ) : ℂ)
        = ((∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [h4, map_sum, Finset.sum_mul_sum]
      rw [Finset.sum_comm, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun u' _ => E1 f u u'
    exact_mod_cast h5
  calc (∑ u ∈ Γ, W f u.1 u.2) ^ 2
      ≤ (∑ i : ZMod p × ZMod p, K f i ^ 2) * ∑ i : ZMod p × ZMod p, ‖∑ u ∈ Γ, V f u i‖ ^ 2 := stepC
    _ ≤ (p : ℝ) ^ 2 * ∑ i : ZMod p × ZMod p, ‖∑ u ∈ Γ, V f u i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right stepD (Finset.sum_nonneg fun i _ => by positivity)
    _ = _ := by rw [stepE]
theorem sumW2_all {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ d : ZMod p × ZMod p, W f d.1 d.2 ^ 2 ≤ (p : ℝ) ^ 5 := by
  rw [Fintype.sum_prod_type]
  calc ∑ h : ZMod p, ∑ r : ZMod p, W f h r ^ 2 ≤ ∑ h : ZMod p, (p : ℝ) ^ 4 :=
        Finset.sum_le_sum fun h _ => sumW2_le f hf h
    _ = (p : ℝ) ^ 5 := by simp; ring
theorem energy {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (Γ : Finset (ZMod p × ZMod p)) :
    (∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2)) ^ 2
      ≤ (p : ℝ) ^ 5 * ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
          (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  classical
  set s : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) := Γ ×ˢ Γ with hs
  set φ : (ZMod p × ZMod p) × (ZMod p × ZMod p) → ZMod p × ZMod p :=
    fun P => (P.2.1 - P.1.1, P.1.2 - P.2.2) with hφ
  set N : ZMod p × ZMod p → ℕ := fun b => (s.filter (fun P => φ P = b)).card with hN
  have hT : ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2)
      = ∑ b ∈ s.image φ, (N b : ℝ) * W f b.1 b.2 := by
    rw [← Finset.sum_product', ← hs]
    have := Finset.sum_comp (s := s) (fun b : ZMod p × ZMod p => W f b.1 b.2) φ
    simp only [nsmul_eq_mul] at this
    exact this
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (s.image φ) (fun b => (N b : ℝ))
    (fun b => W f b.1 b.2)
  have hW : ∑ b ∈ s.image φ, W f b.1 b.2 ^ 2 ≤ (p : ℝ) ^ 5 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun b _ _ => by positivity)) (sumW2_all f hf)
  have hNN : ∑ b ∈ s.image φ, (N b : ℝ) ^ 2
      = (((s ×ˢ s).filter (fun q => φ q.2 = φ q.1)).card : ℝ) := by
    have h1 := Finset.sum_comp (s := s) (fun b : ZMod p × ZMod p => (N b : ℝ)) φ
    simp only [nsmul_eq_mul] at h1
    have h2 : ∑ b ∈ s.image φ, (N b : ℝ) ^ 2 = ∑ P ∈ s, (N (φ P) : ℝ) := by
      rw [h1]
      exact Finset.sum_congr rfl fun b _ => by rw [pow_two]
    have hnat : ((s ×ˢ s).filter (fun q => φ q.2 = φ q.1)).card = ∑ P ∈ s, N (φ P) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [hN]
      rw [Finset.card_filter]
    rw [h2, hnat]
    push_cast
    rfl
  have hQ : ((s ×ˢ s).filter (fun q => φ q.2 = φ q.1)).card
      ≤ (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    refine Finset.card_le_card_of_injOn (fun q => ((q.1.2, q.2.1), (q.1.1, q.2.2))) ?_ ?_
    · intro q hq
      simp only [Finset.coe_filter, Finset.mem_product, hs, hφ,
        Prod.mk.injEq] at hq ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hq
      refine ⟨⟨⟨h2, h3⟩, h1, h4⟩, ?_⟩
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add]; linear_combination -h5
      · simp only [Prod.snd_add]; linear_combination h6
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      exact Prod.ext (Prod.ext h3 h1) (Prod.ext h2 h4)
  rw [hT]
  have hp5 : (0 : ℝ) ≤ (p : ℝ) ^ 5 := by positivity
  calc (∑ b ∈ s.image φ, (N b : ℝ) * W f b.1 b.2) ^ 2
      ≤ (∑ b ∈ s.image φ, (N b : ℝ) ^ 2) * ∑ b ∈ s.image φ, W f b.1 b.2 ^ 2 := hCS
    _ ≤ (((s ×ˢ s).filter (fun q => φ q.2 = φ q.1)).card : ℝ) * (p : ℝ) ^ 5 := by
        rw [hNN]
        exact mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
    _ ≤ ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
          * (p : ℝ) ^ 5 := by
        have : (((s ×ˢ s).filter (fun q => φ q.2 = φ q.1)).card : ℝ)
            ≤ ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
              (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by exact_mod_cast hQ
        exact mul_le_mul_of_nonneg_right this hp5
    _ = _ := by ring
end OMA.S18g
namespace OMA.S18g
open Finset
theorem expform {p : ℕ} [Fact p.Prime] (j : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℕ) : ℂ) / (p : ℂ)) = ZMod.stdAddChar j := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
theorem U3_eq {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) :
    ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
      = ∑ h : ZMod p, ∑ a : ZMod p, A f h a ^ 2 := by
  have hsw : ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
      = ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ x : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
    calc _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p, ∑ h₂ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ h₃ : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun h _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hsw]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun a _ => ?_
  rw [pow_two]
  unfold A
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun b => ?_
  simp only [Equiv.coe_addLeft]
  rw [add_right_comm x b a]
  ring
theorem main_lemma {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ)
    (hf : ∀ x, |f x| ≤ 1) (hη : 0 < η)
    (hU : η * (p : ℝ) ^ 4 ≤ ∑ h : ZMod p, ∑ a : ZMod p, A f h a ^ 2)
    (Γ : Finset (ZMod p × ZMod p))
    (hΓ : ∀ u : ZMod p × ZMod p, u ∈ Γ ↔ (η / 2) * (p : ℝ) ^ 2 ≤ W f u.1 u.2) :
    (∀ h : ZMod p, ((Γ.filter (fun u => u.1 = h)).card : ℝ) ≤ 2 / η) ∧
    (η / 2) * (p : ℝ) ≤ (Γ.card : ℝ) ∧
    (η ^ 4 / 16) * (p : ℝ) ^ 3 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hc : 0 < (η / 2) * (p : ℝ) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : ((Γ.filter (fun u => u.1 = h)).card : ℝ) * ((η / 2) * (p : ℝ) ^ 2)
        ≤ ∑ u ∈ Γ.filter (fun u => u.1 = h), W f u.1 u.2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun u hu => (hΓ u).mp (Finset.mem_filter.mp hu).1
    have h2 : ∑ u ∈ Γ.filter (fun u => u.1 = h), W f u.1 u.2 ≤ ∑ r : ZMod p, W f h r := by
      have e1 : ∑ u ∈ Γ.filter (fun u => u.1 = h), W f u.1 u.2
          = ∑ r ∈ (Γ.filter (fun u => u.1 = h)).image Prod.snd, W f h r := by
        rw [Finset.sum_image]
        · exact Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
        · intro u hu u' hu' hsnd
          have a1 := (Finset.mem_filter.mp hu).2
          have a2 := (Finset.mem_filter.mp hu').2
          exact Prod.ext (a1.trans a2.symm) hsnd
      rw [e1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun r _ _ => W_nonneg f h r)
    have h3 := sumW f hf h
    rw [le_div_iff₀ hη]
    have h4 : ((Γ.filter (fun u => u.1 = h)).card : ℝ) * ((η / 2) * (p : ℝ) ^ 2) ≤ (p : ℝ) ^ 2 :=
      le_trans h1 (le_trans h2 h3)
    have h5 : ((Γ.filter (fun u => u.1 = h)).card : ℝ) * η * (p : ℝ) ^ 2 ≤ 2 * (p : ℝ) ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_right h5 hp2
  ·
    have hW4 : η * (p : ℝ) ^ 5 ≤ ∑ d : ZMod p × ZMod p, W f d.1 d.2 ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [sumW2]
      rw [← Finset.mul_sum]
      calc η * (p : ℝ) ^ 5 = p * (η * (p : ℝ) ^ 4) := by ring
        _ ≤ p * ∑ h : ZMod p, ∑ a : ZMod p, A f h a ^ 2 := mul_le_mul_of_nonneg_left hU hp.le
    have hW1 : ∑ d : ZMod p × ZMod p, W f d.1 d.2 ≤ (p : ℝ) ^ 3 := by
      rw [Fintype.sum_prod_type]
      calc ∑ h : ZMod p, ∑ r : ZMod p, W f h r ≤ ∑ h : ZMod p, (p : ℝ) ^ 2 :=
            Finset.sum_le_sum fun h _ => sumW f hf h
        _ = (p : ℝ) ^ 3 := by simp; ring
    have hsplit : ∑ d : ZMod p × ZMod p, W f d.1 d.2 ^ 2
        = ∑ d ∈ Γ, W f d.1 d.2 ^ 2
          + ∑ d ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun d => d ∉ Γ), W f d.1 d.2 ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun d => d ∈ Γ)]
      congr 1
      exact Finset.sum_congr (by ext d; simp) fun _ _ => rfl
    have hsmall : ∑ d ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun d => d ∉ Γ),
        W f d.1 d.2 ^ 2 ≤ (η / 2) * (p : ℝ) ^ 5 := by
      calc ∑ d ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun d => d ∉ Γ), W f d.1 d.2 ^ 2
          ≤ ∑ d ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun d => d ∉ Γ),
              ((η / 2) * (p : ℝ) ^ 2) * W f d.1 d.2 := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd' : ¬ (η / 2) * (p : ℝ) ^ 2 ≤ W f d.1 d.2 :=
              fun hh => (Finset.mem_filter.mp hd).2 ((hΓ d).mpr hh)
            have h0 := W_nonneg f d.1 d.2
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (le_of_lt (not_le.mp hd')) h0
        _ ≤ ∑ d : ZMod p × ZMod p, ((η / 2) * (p : ℝ) ^ 2) * W f d.1 d.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun d _ _ => mul_nonneg hc.le (W_nonneg f d.1 d.2))
        _ = ((η / 2) * (p : ℝ) ^ 2) * ∑ d : ZMod p × ZMod p, W f d.1 d.2 := by
            rw [Finset.mul_sum]
        _ ≤ ((η / 2) * (p : ℝ) ^ 2) * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hW1 hc.le
        _ = (η / 2) * (p : ℝ) ^ 5 := by ring
    have hbig : (η / 2) * (p : ℝ) ^ 5 ≤ ∑ d ∈ Γ, W f d.1 d.2 ^ 2 := by linarith
    have hS2 : ∑ d ∈ Γ, W f d.1 d.2 ^ 2 ≤ (p : ℝ) ^ 2 * ∑ d ∈ Γ, W f d.1 d.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (W_le f hf d.1 d.2) (W_nonneg f d.1 d.2)
    have hS : (η / 2) * (p : ℝ) ^ 3 ≤ ∑ d ∈ Γ, W f d.1 d.2 := by
      have : (p : ℝ) ^ 2 * ((η / 2) * (p : ℝ) ^ 3) ≤ (p : ℝ) ^ 2 * ∑ d ∈ Γ, W f d.1 d.2 := by
        calc (p : ℝ) ^ 2 * ((η / 2) * (p : ℝ) ^ 3) = (η / 2) * (p : ℝ) ^ 5 := by ring
          _ ≤ _ := le_trans hbig hS2
      exact le_of_mul_le_mul_left this hp2
    refine ⟨?_, ?_⟩
    · have h1 : ∑ d ∈ Γ, W f d.1 d.2 ≤ (Γ.card : ℝ) * (p : ℝ) ^ 2 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun d _ => W_le f hf d.1 d.2
      have h2 : ((η / 2) * (p : ℝ)) * (p : ℝ) ^ 2 ≤ (Γ.card : ℝ) * (p : ℝ) ^ 2 := by
        calc ((η / 2) * (p : ℝ)) * (p : ℝ) ^ 2 = (η / 2) * (p : ℝ) ^ 3 := by ring
          _ ≤ _ := le_trans hS h1
      exact le_of_mul_le_mul_right h2 hp2
    · have hS0 : 0 ≤ ∑ d ∈ Γ, W f d.1 d.2 := Finset.sum_nonneg fun d _ => W_nonneg f d.1 d.2
      have hT0 : 0 ≤ ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun u' _ => W_nonneg f _ _
      have hSle := S_le f hf Γ
      have hen := energy f hf Γ
      have hc3 : 0 ≤ (η / 2) * (p : ℝ) ^ 3 := by positivity
      have h1 : ((η / 2) * (p : ℝ) ^ 3) ^ 2 ≤ (∑ d ∈ Γ, W f d.1 d.2) ^ 2 :=
        pow_le_pow_left₀ hc3 hS 2
      have h2 : ((η / 2) * (p : ℝ) ^ 3) ^ 2
          ≤ (p : ℝ) ^ 2 * ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) := le_trans h1 hSle
      have h3 : (η / 2) ^ 2 * (p : ℝ) ^ 4 ≤ ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) := by
        have : (p : ℝ) ^ 2 * ((η / 2) ^ 2 * (p : ℝ) ^ 4)
            ≤ (p : ℝ) ^ 2 * ∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2) := by
          calc (p : ℝ) ^ 2 * ((η / 2) ^ 2 * (p : ℝ) ^ 4) = ((η / 2) * (p : ℝ) ^ 3) ^ 2 := by ring
            _ ≤ _ := h2
        exact le_of_mul_le_mul_left this hp2
      have hc4 : 0 ≤ (η / 2) ^ 2 * (p : ℝ) ^ 4 := by positivity
      have h4 : ((η / 2) ^ 2 * (p : ℝ) ^ 4) ^ 2
          ≤ (∑ u ∈ Γ, ∑ u' ∈ Γ, W f (u'.1 - u.1) (u.2 - u'.2)) ^ 2 := pow_le_pow_left₀ hc4 h3 2
      have h5 := le_trans h4 hen
      have hp5 : (0 : ℝ) < (p : ℝ) ^ 5 := by positivity
      have h6 : (p : ℝ) ^ 5 * ((η ^ 4 / 16) * (p : ℝ) ^ 3)
          ≤ (p : ℝ) ^ 5 * ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
              (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
        calc (p : ℝ) ^ 5 * ((η ^ 4 / 16) * (p : ℝ) ^ 3) = ((η / 2) ^ 2 * (p : ℝ) ^ 4) ^ 2 := by ring
          _ ≤ _ := h5
      exact le_of_mul_le_mul_left h6 hp5
end OMA.S18g
namespace OMA.S18u
open Finset
theorem peel {p : ℕ} [Fact p.Prime] (n : ℕ) (g : ZMod p → ℝ) (x : ZMod p) :
    ∑ h : Fin (n + 1) → ZMod p, ∏ ω : Fin (n + 1) → Bool,
        g (x + ∑ r : Fin (n + 1), if ω r then h r else 0)
    = ∑ t : ZMod p, ∑ h' : Fin n → ZMod p, ∏ ω' : Fin n → Bool,
        (g (x + ∑ r : Fin n, if ω' r then h' r else 0) *
          g (x + (∑ r : Fin n, if ω' r then h' r else 0) + t)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ZMod p)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun h' _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).prod_comp, Fintype.prod_prod_type,
    Fintype.prod_bool, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω' _ => ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true,
    Bool.false_eq_true, if_false, zero_add]
  rw [mul_comm]
  congr 2
  ring
noncomputable def FF {p : ℕ} [Fact p.Prime] (n : ℕ) (f : ZMod p → ℝ) (h' : Fin n → ZMod p)
    (y : ZMod p) : ℝ :=
  ∏ ω' : Fin n → Bool, f (y + ∑ r : Fin n, if ω' r then h' r else 0)
theorem FF_abs {p : ℕ} [Fact p.Prime] (n : ℕ) (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (h' : Fin n → ZMod p) (y : ZMod p) : |FF n f h' y| ≤ 1 := by
  unfold FF
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hf _)
theorem split3 {p : ℕ} [Fact p.Prime] (n : ℕ) (f : ZMod p → ℝ) (x : ZMod p) :
    ∑ h : Fin (n + 3) → ZMod p, ∏ ω : Fin (n + 3) → Bool,
        f (x + ∑ r : Fin (n + 3), if ω r then h r else 0)
    = ∑ t₁ : ZMod p, ∑ t₂ : ZMod p, ∑ t₃ : ZMod p, ∑ h' : Fin n → ZMod p,
        FF n f h' x * FF n f h' (x + t₁) * FF n f h' (x + t₂) * FF n f h' (x + t₁ + t₂) *
        FF n f h' (x + t₃) * FF n f h' (x + t₁ + t₃) * FF n f h' (x + t₂ + t₃) *
        FF n f h' (x + t₁ + t₂ + t₃) := by
  rw [peel (n + 2) f x]
  refine Finset.sum_congr rfl fun t₁ _ => ?_
  have h2 := peel (n + 1) (fun y => f y * f (y + t₁)) x
  beta_reduce at h2
  rw [h2]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  have h3 := peel n (fun y => (f y * f (y + t₁)) * (f (y + t₂) * f (y + t₂ + t₁))) x
  beta_reduce at h3
  rw [h3]
  refine Finset.sum_congr rfl fun t₃ _ => Finset.sum_congr rfl fun h' _ => ?_
  unfold FF
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω' _ => ?_
  have e1 : ∀ a : ZMod p, x + (∑ r : Fin n, if ω' r then h' r else 0) + a
      = x + a + ∑ r : Fin n, if ω' r then h' r else 0 := fun a => by ring
  have e2 : ∀ a b : ZMod p, x + (∑ r : Fin n, if ω' r then h' r else 0) + a + b
      = x + b + a + ∑ r : Fin n, if ω' r then h' r else 0 := fun a b => by ring
  have e3 : ∀ a b c : ZMod p, x + (∑ r : Fin n, if ω' r then h' r else 0) + a + b + c
      = x + c + b + a + ∑ r : Fin n, if ω' r then h' r else 0 := fun a b c => by ring
  rw [e3, e2, e2, e2, e1, e1, e1]
  ring
theorem U3_le {p : ℕ} [Fact p.Prime] (F : ZMod p → ℝ) (hF : ∀ x, |F x| ≤ 1) :
    ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        F x * F (x + h₁) * F (x + h₂) * F (x + h₁ + h₂) *
        F (x + h₃) * F (x + h₁ + h₃) * F (x + h₂ + h₃) * F (x + h₁ + h₂ + h₃)
      ≤ (p : ℝ) ^ 4 := by
  have h1 : ∀ x h₁ h₂ h₃ : ZMod p, F x * F (x + h₁) * F (x + h₂) * F (x + h₁ + h₂) *
        F (x + h₃) * F (x + h₁ + h₃) * F (x + h₂ + h₃) * F (x + h₁ + h₂ + h₃) ≤ 1 := by
    intro x h₁ h₂ h₃
    refine le_trans (le_abs_self _) ?_
    exact OMA.S18g.m1 (OMA.S18g.m1 (OMA.S18g.m1 (OMA.S18g.m1 (OMA.S18g.m1 (OMA.S18g.m1
      (OMA.S18g.m1 (hF _) (hF _)) (hF _)) (hF _)) (hF _)) (hF _)) (hF _)) (hF _)
  calc _ ≤ ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => h1 x a b c
    _ = (p : ℝ) ^ 4 := by simp; ring
end OMA.S18u
open OMA.S18u Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro s hs p _ f η hf hη hU
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 3 := ⟨s - 3, by omega⟩
  have hn : n + 3 - 3 = n := by omega
  generalize hm : n + 3 - 3 = m
  rw [hn] at hm
  subst hm
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ : (Fin n → ZMod p) → ℝ := fun h' =>
    ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
      FF n f h' x * FF n f h' (x + h₁) * FF n f h' (x + h₂) * FF n f h' (x + h₁ + h₂) *
      FF n f h' (x + h₃) * FF n f h' (x + h₁ + h₃) * FF n f h' (x + h₂ + h₃) *
      FF n f h' (x + h₁ + h₂ + h₃) with hΦ
  have hcube : ∑ x : ZMod p, ∑ h : Fin (n + 3) → ZMod p,
        ∏ ω : Fin (n + 3) → Bool, f (x + ∑ r : Fin (n + 3), if ω r then h r else 0)
      = ∑ h' : Fin n → ZMod p, Φ h' := by
    simp_rw [split3, hΦ]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  rw [hcube] at hU
  have hΦle : ∀ h', Φ h' ≤ (p : ℝ) ^ 4 := fun h' => U3_le _ (FF_abs n f hf h')
  set Hout : Finset (Fin n → ZMod p) :=
    (univ : Finset (Fin n → ZMod p)).filter (fun h' => (η / 2) * (p : ℝ) ^ 4 ≤ Φ h') with hHout
  have hcardall : ((univ : Finset (Fin n → ZMod p)).card : ℝ) = (p : ℝ) ^ n := by
    simp [ZMod.card]
  refine ⟨Hout, ?_, ?_⟩
  · have hsplit : ∑ h' : Fin n → ZMod p, Φ h'
        = ∑ h' ∈ Hout, Φ h'
          + ∑ h' ∈ (univ : Finset (Fin n → ZMod p)).filter (fun h' => h' ∉ Hout), Φ h' := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun h' => h' ∈ Hout)]
      congr 1
      exact Finset.sum_congr (by ext d; simp) fun _ _ => rfl
    have h1 : ∑ h' ∈ Hout, Φ h' ≤ (Hout.card : ℝ) * (p : ℝ) ^ 4 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun h' _ => hΦle h'
    have h2 : ∑ h' ∈ (univ : Finset (Fin n → ZMod p)).filter (fun h' => h' ∉ Hout), Φ h'
        ≤ (p : ℝ) ^ n * ((η / 2) * (p : ℝ) ^ 4) := by
      calc _ ≤ ∑ h' ∈ (univ : Finset (Fin n → ZMod p)).filter (fun h' => h' ∉ Hout),
              (η / 2) * (p : ℝ) ^ 4 := by
            refine Finset.sum_le_sum fun h' hh => ?_
            have : h' ∉ Hout := (Finset.mem_filter.mp hh).2
            rw [hHout, Finset.mem_filter] at this
            exact le_of_lt (not_le.mp fun hle => this ⟨Finset.mem_univ _, hle⟩)
        _ ≤ ∑ h' : Fin n → ZMod p, (η / 2) * (p : ℝ) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => by positivity)
        _ = (p : ℝ) ^ n * ((η / 2) * (p : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardall]
    have h3 : η * (p : ℝ) ^ (n + 3 + 1) = 2 * ((p : ℝ) ^ n * ((η / 2) * (p : ℝ) ^ 4)) := by ring
    have hp4 : (0 : ℝ) < (p : ℝ) ^ 4 := by positivity
    have h4 : ((η / 2) * (p : ℝ) ^ n) * (p : ℝ) ^ 4 ≤ (Hout.card : ℝ) * (p : ℝ) ^ 4 := by
      have : ((η / 2) * (p : ℝ) ^ n) * (p : ℝ) ^ 4 = (p : ℝ) ^ n * ((η / 2) * (p : ℝ) ^ 4) := by
        ring
      linarith
    exact le_of_mul_le_mul_right h4 hp4
  · intro h' hh'
    have hh : (η / 2) * (p : ℝ) ^ 4 ≤ Φ h' := (Finset.mem_filter.mp hh').2
    intro F
    have hFabs : ∀ x, |F x| ≤ 1 := fun x => FF_abs n f hf h' x
    have hU3 : (η / 2) * (p : ℝ) ^ 4 ≤ ∑ h : ZMod p, ∑ a : ZMod p, OMA.S18g.A F h a ^ 2 := by
      rw [← OMA.S18g.U3_eq F]
      exact hh
    obtain ⟨h1, h2, h3⟩ := OMA.S18g.main_lemma F (η / 2) hFabs (by positivity) hU3
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun u => ((η / 2) / 2) * (p : ℝ) ^ 2 ≤ OMA.S18g.W F u.1 u.2))
      (fun u => by simp)
    refine ⟨(Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun u => ((η / 2) / 2) * (p : ℝ) ^ 2 ≤ OMA.S18g.W F u.1 u.2), ?_, ?_, ?_, ?_⟩
    · intro u hu
      simp_rw [OMA.S18g.expform]
      have := (Finset.mem_filter.mp hu).2
      have e : (η / 4) * (p : ℝ) ^ 2 = ((η / 2) / 2) * (p : ℝ) ^ 2 := by ring
      rw [e]
      exact this
    · intro h
      have := h1 h
      have e : (4 : ℝ) / η = 2 / (η / 2) := by field_simp; ring
      rw [e]
      convert this
    · have e : (η / 4) * (p : ℝ) = ((η / 2) / 2) * (p : ℝ) := by ring
      rw [e]
      exact h2
    · convert h3
