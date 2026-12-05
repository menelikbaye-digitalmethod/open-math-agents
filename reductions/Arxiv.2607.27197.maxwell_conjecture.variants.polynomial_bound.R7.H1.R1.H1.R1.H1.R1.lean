import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1

/-! A small head-strength perturbation makes the data nonneutral. Baire
category then provides a head position avoiding both exceptional sets. -/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1_H1_R1

open Arxiv.«2607.27197» Filter Set
open scoped BigOperators

private theorem continuous_head {X : Type*} [TopologicalSpace X] {n : ℕ}
    (a : Fin n → X) : Continuous (fun b : X => (Fin.cons b a : Fin (n + 1) → X)) := by
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [Fin.cons_zero] using (continuous_id' : Continuous (fun b : X => b))
  · simpa only [Fin.cons_succ] using (continuous_const : Continuous (fun _ : X => a i))

/-- Non-Morse equilibria occur on a meagre set of positions of the head site. -/
def H1 : Prop :=
  ∀ (n : ℕ) (q₀ : ℝ) (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    q₀ ≠ 0 → (∀ j, q j ≠ 0) → q₀ + (∑ j, q j) ≠ 0 → Function.Injective a →
    IsMeagre {b : EuclideanSpace ℝ (Fin 3) | Function.Injective (Fin.cons b a) ∧
      ∃ x ∈ equilibria (Fin.cons q₀ q) (Fin.cons b a),
        ¬ HasNondegenerateHessianAt (potential (Fin.cons q₀ q) (Fin.cons b a)) x}

/-- Two distinct Morse equilibria have equal values on a meagre set of
positions of the head site. -/
def H2 : Prop :=
  ∀ (n : ℕ) (q₀ : ℝ) (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    q₀ ≠ 0 → (∀ j, q j ≠ 0) → q₀ + (∑ j, q j) ≠ 0 → Function.Injective a →
    IsMeagre {b : EuclideanSpace ℝ (Fin 3) | Function.Injective (Fin.cons b a) ∧
      ∃ x ∈ nondegenerateEquilibria (Fin.cons q₀ q) (Fin.cons b a),
        ∃ y ∈ nondegenerateEquilibria (Fin.cons q₀ q) (Fin.cons b a),
          x ≠ y ∧ potential (Fin.cons q₀ q) (Fin.cons b a) x =
            potential (Fin.cons q₀ q) (Fin.cons b a) y}

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1.H1 := by
  classical
  intro hMorse hValues n hn
  cases n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    intro q₀ a₀ ha₀ hq₀ U hU hp
    let q := Fin.tail q₀
    let a := Fin.tail a₀
    have hqa : ∀ j, q j ≠ 0 := fun j => hq₀ j.succ
    have hsites := Fin.cons_injective_iff.mp (show Function.Injective (Fin.cons (a₀ 0) a) by
      simpa only [a, Fin.cons_self_tail] using ha₀)
    let chargeMap (t : ℝ) := ((Fin.cons t q : Fin (n + 1) → ℝ), a₀)
    have hchargeCont : Continuous chargeMap := (continuous_head q).prodMk continuous_const
    let C := chargeMap ⁻¹' U ∩ {t : ℝ | t ≠ 0}
    have hCopen : IsOpen C := (hU.preimage hchargeCont).inter isOpen_ne
    have hCmem : q₀ 0 ∈ C := ⟨by simpa only [Set.mem_preimage, chargeMap, q, Fin.cons_self_tail] using hp, hq₀ 0⟩
    obtain ⟨t, htC, htne⟩ := (dense_compl_singleton (-(∑ j, q j))).inter_open_nonempty C
      hCopen ⟨q₀ 0, hCmem⟩
    have ht0 : t ≠ 0 := htC.2
    have htQ : t + (∑ j, q j) ≠ 0 := fun h => htne (by
      exact Set.mem_singleton_iff.mpr (eq_neg_of_add_eq_zero_left h))
    let bMap (b : EuclideanSpace ℝ (Fin 3)) :
        (Fin (n + 1) → ℝ) × (Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :=
      (Fin.cons t q, Fin.cons b a)
    have hbCont : Continuous bMap := continuous_const.prodMk (continuous_head a)
    let B := bMap ⁻¹' U ∩ (Set.range a)ᶜ
    have hBopen : IsOpen B :=
      (hU.preimage hbCont).inter (Set.finite_range a).isClosed.isOpen_compl
    have hBmem : a₀ 0 ∈ B := ⟨by simpa only [Set.mem_preimage, bMap, chargeMap, a, Fin.cons_self_tail] using htC.1, hsites.1⟩
    have hm := hMorse n t q a ht0 hqa htQ hsites.2
    have hv := hValues n t q a ht0 hqa htQ hsites.2
    have hResidual := hm.union hv
    rw [IsMeagre] at hResidual
    obtain ⟨b, hbB, hbGood⟩ := (dense_of_mem_residual hResidual).inter_open_nonempty B
      hBopen ⟨a₀ 0, hBmem⟩
    have hbInj : Function.Injective (Fin.cons b a) := Fin.cons_injective_iff.mpr ⟨hbB.2, hsites.2⟩
    have hnd : ∀ z ∈ equilibria (Fin.cons t q) (Fin.cons b a),
        HasNondegenerateHessianAt (potential (Fin.cons t q) (Fin.cons b a)) z := by
      intro z hz
      by_contra hz'
      exact hbGood (Or.inl ⟨hbInj, z, hz, hz'⟩)
    refine ⟨Fin.cons t q, Fin.cons b a, hbB.1, hbInj, ?_, ?_, hnd, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.cons_zero] using ht0
      · simpa only [Fin.cons_succ] using hqa i
    · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using htQ
    · intro x hx y hy heq
      by_contra h
      exact hbGood (Or.inr ⟨hbInj, x, ⟨hx, hnd x hx⟩, y, ⟨hy, hnd y hy⟩, h, heq⟩)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R7_H1_R1_H1_R1_H1_R1
