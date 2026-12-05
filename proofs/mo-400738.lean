import OMAStatements.S_mo_400738
import Mathlib

/-!
Proof for mo-400738. No Witt extension theorem is used. For a quadratic form q over ZMod 2 with
nondegenerate polar form B the needed isometries are written down directly:
* if B v w = B v w' = 1, the Eichler (Siegel) transformation
  x ↦ x + (B x d + q d * B x v) • v + B x v • d with d = w + w' fixes v and sends w to w';
* if B v w = B v w' = 0 and B w w' = 1, the reflection x ↦ x + B x a • a with a = w + w' does it;
* if B v w = B v w' = 0 and B w w' = 0, there is a singular w'' orthogonal to v with
  B w w'' = B w' w'' = 1, and two reflections do it.
-/

namespace OMA.P400738

open OMA.S_mo_400738

theorem z2 (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

section abs

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem vadd_self (x : V) : x + x = 0 := by
  have h : (2 : ZMod 2) • x = 0 := by
    rw [show (2 : ZMod 2) = 0 from by decide, zero_smul]
  rwa [two_smul] at h

/-- A quadratic form over ZMod 2 with nondegenerate alternating polar form. -/
structure QB (q : V → ZMod 2) (B : LinearMap.BilinForm (ZMod 2) V) : Prop where
  polar : ∀ x y, q (x + y) = q x + q y + B x y
  alt : ∀ x, B x x = 0
  nondeg : ∀ u, u ≠ 0 → ∃ a, B u a = 1

variable {q : V → ZMod 2} {B : LinearMap.BilinForm (ZMod 2) V}

theorem QB.symm (h : QB q B) (x y : V) : B x y = B y x := by
  have h1 := h.polar x y
  have h2 := h.polar y x
  rw [add_comm y x] at h2
  rw [h1] at h2
  linear_combination h2

theorem QB.zero (h : QB q B) : q 0 = 0 := by
  have h1 := h.polar 0 0
  simp only [add_zero, map_zero, LinearMap.zero_apply] at h1
  exact left_eq_add.mp h1

theorem QB.smul (h : QB q B) (c : ZMod 2) (x : V) : q (c • x) = c * q x := by
  rcases z2 c with rfl | rfl
  · simp [h.zero]
  · simp

/-- Reflection in a nonsingular vector. -/
theorem exists_refl (h : QB q B) (a : V) (ha : q a = 1) :
    ∃ g : V ≃ₗ[ZMod 2] V, (∀ x, q (g x) = q x) ∧ ∀ x, g x = x + B x a • a := by
  let f : V →ₗ[ZMod 2] V := LinearMap.id + (B.flip a).smulRight a
  have hf : ∀ x, f x = x + B x a • a := by
    intro x
    simp [f]
  have hinv : Function.Involutive f := by
    intro x
    rw [hf, hf]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.alt, smul_eq_mul,
      mul_zero, add_zero]
    rw [add_assoc, vadd_self, add_zero]
  refine ⟨LinearEquiv.ofInvolutive f hinv, ?_, ?_⟩
  · intro x
    change q (f x) = q x
    rw [hf, h.polar, h.smul, ha]
    simp only [map_smul, smul_eq_mul, mul_one]
    generalize B x a = β
    generalize q x = ξ
    revert β ξ
    decide
  · intro x
    exact hf x

/-- Eichler transformation for a singular v and a vector d orthogonal to v. -/
theorem exists_eich (h : QB q B) (v d : V) (hv : q v = 0) (hvd : B v d = 0) :
    ∃ g : V ≃ₗ[ZMod 2] V, (∀ x, q (g x) = q x) ∧
      ∀ x, g x = x + ((B x d + q d * B x v) • v + B x v • d) := by
  have hdv : B d v = 0 := by rw [h.symm, hvd]
  let f : V →ₗ[ZMod 2] V :=
    LinearMap.id + ((B.flip d + q d • B.flip v).smulRight v + (B.flip v).smulRight d)
  have hf : ∀ x, f x = x + ((B x d + q d * B x v) • v + B x v • d) := by
    intro x
    simp [f]
  have hinv : Function.Involutive f := by
    intro x
    rw [hf (f x), hf x]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h.alt, smul_eq_mul,
      mul_zero, add_zero, hvd, hdv]
    rw [add_assoc, vadd_self, add_zero]
  refine ⟨LinearEquiv.ofInvolutive f hinv, ?_, ?_⟩
  · intro x
    change q (f x) = q x
    rw [hf, h.polar, h.polar, h.smul, h.smul, hv]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvd,
      mul_zero, add_zero, zero_add]
    generalize B x d = α
    generalize B x v = β
    generalize q d = δ
    generalize q x = ξ
    revert α β δ ξ
    decide
  · intro x
    exact hf x

/-- One reflection moves w to w' when they are singular and not orthogonal. -/
theorem refl_move (h : QB q B) (v w w' : V) (qw : q w = 0) (qw' : q w' = 0)
    (hvw : B v w = 0) (hvw' : B v w' = 0) (hww' : B w w' = 1) :
    ∃ g : V ≃ₗ[ZMod 2] V, (∀ x, q (g x) = q x) ∧ g v = v ∧ g w = w' := by
  have ha : q (w + w') = 1 := by rw [h.polar, qw, qw', hww']; simp
  obtain ⟨g, hg, hgx⟩ := exists_refl h (w + w') ha
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hgx]; simp [hvw, hvw']
  · rw [hgx]
    simp only [map_add, h.alt, hww', zero_add, one_smul]
    rw [← add_assoc, vadd_self, zero_add]

/-- A vector outside {0, v} is separated from v by a functional B · a. -/
theorem exists_sep (h : QB q B) (v u : V) (hu0 : u ≠ 0) (huv : u ≠ v) :
    ∃ a, B v a = 0 ∧ B u a = 1 := by
  obtain ⟨a1, h1⟩ := h.nondeg u hu0
  rcases z2 (B v a1) with h2 | h2
  · exact ⟨a1, h2, h1⟩
  have hne : u + v ≠ 0 := by
    intro h0
    apply huv
    have : u + v + v = v := by rw [h0, zero_add]
    rwa [add_assoc, vadd_self, add_zero] at this
  obtain ⟨a2, h3⟩ := h.nondeg (u + v) hne
  simp only [map_add, LinearMap.add_apply] at h3
  rcases z2 (B v a2) with h4 | h4
  · refine ⟨a2, h4, ?_⟩
    rw [h4, add_zero] at h3
    exact h3
  · refine ⟨a1 + a2, ?_, ?_⟩
    · rw [map_add, h2, h4]; decide
    · rw [h4] at h3
      have h5 : B u a2 = 0 := by
        generalize B u a2 = t at h3
        revert t
        decide
      rw [map_add, h1, h5, add_zero]

theorem abs_main (h : QB q B) (v w w' : V) (qv : q v = 0)
    (qw : q w = 0) (hw0 : w ≠ 0) (hwv : w ≠ v)
    (qw' : q w' = 0) (hw0' : w' ≠ 0) (hwv' : w' ≠ v) (hB : B v w = B v w') :
    ∃ g : V ≃ₗ[ZMod 2] V, (∀ x, q (g x) = q x) ∧ g v = v ∧ g w = w' := by
  rcases z2 (B v w) with h0 | h1
  · -- orthogonal case
    have h0' : B v w' = 0 := by rw [← hB, h0]
    rcases z2 (B w w') with hww | hww
    · -- find c with B v c = 0, B w c = 1, B w' c = 1
      have hc : ∃ c, B v c = 0 ∧ B w c = 1 ∧ B w' c = 1 := by
        obtain ⟨a1, ha1, hb1⟩ := exists_sep h v w hw0 hwv
        obtain ⟨a3, ha3, hb3⟩ := exists_sep h v w' hw0' hwv'
        rcases z2 (B w' a1) with e1 | e1
        · rcases z2 (B w a3) with e3 | e3
          · refine ⟨a1 + a3, ?_, ?_, ?_⟩
            · rw [map_add, ha1, ha3, add_zero]
            · rw [map_add, hb1, e3, add_zero]
            · rw [map_add, e1, hb3, zero_add]
          · exact ⟨a3, ha3, e3, hb3⟩
        · exact ⟨a1, ha1, hb1, e1⟩
      obtain ⟨c, hc1, hc2, hc3⟩ := hc
      have hw'w : B w' w = 0 := by rw [h.symm, hww]
      have hcw : B c w = 1 := by rw [h.symm, hc2]
      -- the intermediate singular vector
      have q2 : q (c + q c • w) = 0 := by
        rw [h.polar, h.smul, qw, map_smul, smul_eq_mul, hcw]
        generalize q c = t
        revert t
        decide
      have hv2 : B v (c + q c • w) = 0 := by
        rw [map_add, map_smul, hc1, h0]; simp
      have hw2 : B w (c + q c • w) = 1 := by
        rw [map_add, map_smul, hc2, h.alt]; simp
      have hw2' : B (c + q c • w) w' = 1 := by
        rw [h.symm, map_add, map_smul, hc3, hw'w]; simp
      obtain ⟨g1, hg1, hg1v, hg1w⟩ := refl_move h v w (c + q c • w) qw q2 h0 hv2 hw2
      obtain ⟨g2, hg2, hg2v, hg2w⟩ := refl_move h v (c + q c • w) w' q2 qw' hv2 h0' hw2'
      refine ⟨g1.trans g2, ?_, ?_, ?_⟩
      · intro x
        rw [LinearEquiv.trans_apply, hg2, hg1]
      · rw [LinearEquiv.trans_apply, hg1v, hg2v]
      · rw [LinearEquiv.trans_apply, hg1w, hg2w]
    · exact refl_move h v w w' qw qw' h0 h0' hww
  · -- non-orthogonal case
    have h1' : B v w' = 1 := by rw [← hB, h1]
    have hvd : B v (w + w') = 0 := by rw [map_add, h1, h1']; decide
    obtain ⟨g, hg, hgx⟩ := exists_eich h v (w + w') qv hvd
    refine ⟨g, hg, ?_, ?_⟩
    · rw [hgx, hvd, h.alt]; simp
    · rw [hgx]
      have e1 : B w v = 1 := by rw [h.symm, h1]
      have e2 : B w (w + w') + q (w + w') * B w v = 0 := by
        rw [map_add, h.alt, h.polar, qw, qw', e1]
        generalize B w w' = t
        revert t
        decide
      rw [e2, e1, zero_smul, zero_add, one_smul, ← add_assoc, vadd_self, zero_add]

end abs

section concrete

/-- The polar form of q+ as a bilinear form. -/
def Bm (m : ℕ) : LinearMap.BilinForm (ZMod 2) (V m) :=
  LinearMap.mk₂ (ZMod 2) (fun p p' => ∑ i, (p.1 i * p'.2 i + p.2 i * p'.1 i))
    (by intro x y z; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring)
    (by intro c x y; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring)
    (by intro x y z; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring)
    (by intro c x y; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring)

theorem Bm_apply (m : ℕ) (p p' : V m) :
    Bm m p p' = ∑ i, (p.1 i * p'.2 i + p.2 i * p'.1 i) := rfl

theorem qb (m : ℕ) : QB (q m) (Bm m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [Bm_apply]
    unfold q
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro x
    rw [Bm_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_comm (x.2 i)]
    exact CharTwo.add_self_eq_zero _
  · intro u hu
    have hex : ∃ i, u.1 i ≠ 0 ∨ u.2 i ≠ 0 := by
      by_contra hno
      push_neg at hno
      apply hu
      ext i
      · exact (hno i).1
      · exact (hno i).2
    obtain ⟨i, hi | hi⟩ := hex
    · refine ⟨(0, Pi.single i 1), ?_⟩
      rw [Bm_apply]
      simp only [Pi.zero_apply, mul_zero, add_zero, Pi.single_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rcases z2 (u.1 i) with e | e
      · exact absurd e hi
      · exact e
    · refine ⟨(Pi.single i 1, 0), ?_⟩
      rw [Bm_apply]
      simp only [Pi.zero_apply, mul_zero, zero_add, Pi.single_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rcases z2 (u.2 i) with e | e
      · exact absurd e hi
      · exact e

theorem b_eq (m : ℕ) (x y : V m) : b m x y = Bm m x y := by
  unfold b
  rw [(qb m).polar]
  ring

end concrete

end OMA.P400738

theorem OMA.solution : type_of% @OMA.S_mo_400738.main := by
  intro m v w w' hv qv qw hw0 hwv qw' hw0' hwv'
  constructor
  · rintro ⟨g, hg, hgv, hgw⟩
    have e : OMA.S_mo_400738.b m (g v) (g w) = OMA.S_mo_400738.b m v w := by
      unfold OMA.S_mo_400738.b
      rw [← map_add, hg, hg, hg]
    rw [← e, hgv, hgw]
  · intro hb
    rw [OMA.P400738.b_eq, OMA.P400738.b_eq] at hb
    exact OMA.P400738.abs_main (OMA.P400738.qb m) v w w' qv qw hw0 hwv qw' hw0' hwv' hb
