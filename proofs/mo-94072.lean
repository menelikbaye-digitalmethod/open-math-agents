import OMAStatements.S_mo_94072
import Mathlib

namespace OMA.S_mo_94072
open MvPolynomial

theorem key_aux {F : Type} [Field F] [IsAlgClosed F] {n r : ℕ}
    (f : Fin n → MvPolynomial (Fin r) F) (s : Fin r → Fin n) (hs : ∀ i, f (s i) = X i)
    (g : (Fin r → F) → (Fin n → F)) (hg : ∀ a i, g a i = eval a (f i)) :
    (vanishingIdeal F (Set.range g)).IsPrime ∧
    ringKrullDim (MvPolynomial (Fin n) F ⧸ vanishingIdeal F (Set.range g)) = (r : WithBot ℕ∞) := by
  haveI : Infinite F := IsAlgClosed.instInfinite
  let φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin r) F := aeval f
  have hev : ∀ (a : Fin r → F) (p : MvPolynomial (Fin n) F),
      eval (g a) p = eval a (φ p) := by
    intro a p
    induction p using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [φ, hp, hg] 
  have hker : vanishingIdeal F (Set.range g) = RingHom.ker φ.toRingHom := by
    ext p
    rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
    have e : ∀ (x : Fin n → F) (q : MvPolynomial (Fin n) F), aeval x q = eval x q := fun x q => by
      rw [← coe_aeval_eq_eval]; rfl
    try simp only [e]
    constructor
    · intro h
      apply MvPolynomial.funext
      intro a
      have := h (g a) ⟨a, rfl⟩
      rw [hev] at this
      simpa using this
    · rintro h x ⟨a, rfl⟩
      rw [hev, show (φ p) = 0 from h]; simp
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => exact ⟨C c, by simp [φ]⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | mul_X p i hp =>
      obtain ⟨a, ha⟩ := hp
      exact ⟨a * X (s i), by rw [map_mul, ha]; simp [φ, hs]⟩
  rw [hker]
  refine ⟨RingHom.ker_isPrime _, ?_⟩
  have e := RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) hsurj
  rw [ringKrullDim_eq_of_ringEquiv e, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  simp
end OMA.S_mo_94072
open OMA.S_mo_94072
open MvPolynomial


theorem OMA.solution : type_of% @OMA.S_mo_94072.main := by
  intro h
  haveI : Infinite ℂ := inferInstance
  let g1 : (Fin 2 → ℂ) → (Fin 3 → ℂ) := fun a => ![a 0, a 0 * a 1, a 1]
  let f1 : Fin 3 → MvPolynomial (Fin 2) ℂ := ![X 0, X 0 * X 1, X 1]
  have k1 := key_aux f1 ![0, 2] (by intro i; fin_cases i <;> simp [f1]) g1
    (by intro a i; fin_cases i <;> simp [g1, f1])
  have hV : Set.range g1 = zeroLocus ℂ (Ideal.span {(X 2 * X 0 - X 1 : MvPolynomial (Fin 3) ℂ)}) := by
    ext x
    rw [mem_zeroLocus_iff]
    constructor
    · rintro ⟨a, rfl⟩ p hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hp
      rw [map_mul]
      have h0 : eval (g1 a) (X 2 * X 0 - X 1 : MvPolynomial (Fin 3) ℂ) = 0 := by
        simp [g1]; first | done | ring
      first
        | (rw [h0, mul_zero])
        | (simp only [coe_aeval_eq_eval]; rw [h0, mul_zero])
        | (simp [g1]; first | done | (right; ring) | ring)
    · intro hx
      have := hx _ (Ideal.subset_span rfl)
      have h' : x 2 * x 0 - x 1 = 0 := by simpa using this
      refine ⟨![x 0, x 2], ?_⟩
      ext i; fin_cases i
      · change x 0 = x 0; rfl
      · change x 0 * x 2 = x 1; linear_combination h'
      · change x 2 = x 2; rfl
  have hmn : 2 ≤ 3 := by norm_num
  have himg : proj hmn '' Set.range g1 = {y | y 0 ≠ 0 ∨ y 1 = 0} := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      show proj hmn (g1 a) 0 ≠ 0 ∨ proj hmn (g1 a) 1 = 0
      have e0 : proj hmn (g1 a) 0 = a 0 := rfl
      have e1 : proj hmn (g1 a) 1 = a 0 * a 1 := rfl
      rw [e0, e1]
      by_cases h0 : a 0 = 0
      · right; simp [h0]
      · left; exact h0
    · intro hy
      by_cases h0 : y 0 = 0
      · have h1 : y 1 = 0 := by
          rcases (hy : y 0 ≠ 0 ∨ y 1 = 0) with h | h
          · exact absurd h0 h
          · exact h
        refine ⟨g1 ![0, 0], ⟨_, rfl⟩, ?_⟩
        ext i; fin_cases i <;> simp [proj, g1, Fin.castLE, h0, h1]
      · refine ⟨g1 ![y 0, y 1 / y 0], ⟨_, rfl⟩, ?_⟩
        ext i; fin_cases i
        · rfl
        · show y 0 * (y 1 / y 0) = y 1
          exact mul_div_cancel₀ (y 1) h0
  have k2 := key_aux (fun i : Fin 2 => (X i : MvPolynomial (Fin 2) ℂ)) id (by simp)
    (id : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (by simp)
  have hI : vanishingIdeal ℂ (proj hmn '' Set.range g1) = vanishingIdeal ℂ (Set.range (id : (Fin 2 → ℂ) → (Fin 2 → ℂ))) := by
    rw [himg]
    ext p
    simp only [mem_vanishingIdeal_iff]
    constructor
    · intro hp
      have : p * X 0 = 0 := by
        apply MvPolynomial.funext
        intro y
        by_cases h0 : y 0 = 0
        · rw [eval_mul, eval_X, h0, mul_zero, map_zero]
        · have hq : eval y p = 0 := by
            have := hp y (Or.inl h0)
            simpa [coe_aeval_eq_eval] using this
          rw [eval_mul, hq, zero_mul, map_zero]
      have hp0 : p = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h (X_ne_zero _)
      subst hp0; simp
    · intro hp y _
      exact hp y ⟨y, rfl⟩
  let g3 : (Fin 1 → ℂ) → (Fin 3 → ℂ) := fun a => ![0, 0, a 0]
  let f3 : Fin 3 → MvPolynomial (Fin 1) ℂ := ![0, 0, X 0]
  have k3 := key_aux f3 ![2] (by intro i; fin_cases i; simp [f3]) g3
    (by intro a i; fin_cases i <;> simp [g3, f3])
  have hF : Set.range g1 ∩ proj hmn ⁻¹' {proj hmn (g1 0)} = Set.range g3 := by
    ext x
    constructor
    · rintro ⟨⟨a, rfl⟩, hx⟩
      have h0 := congrFun hx 0
      have h1 := congrFun hx 1
      simp [proj, g1, Fin.castLE] at h0 h1
      refine ⟨![g1 a 2], ?_⟩
      ext i; fin_cases i <;> simp [g3, g1, Fin.castLE] at * <;> simp [h0, h1]
    · rintro ⟨a, rfl⟩
      refine ⟨⟨![0, a 0], ?_⟩, ?_⟩
      · ext i; fin_cases i <;> simp [g1, g3]
      · ext i; fin_cases i <;> simp [proj, g1, g3, Fin.castLE]
  have := h ℂ 3 2 hmn (Set.range g1) 2 2 ⟨_, hV⟩ k1.1
    (by unfold dim; exact k1.2)
    (by unfold dim; rw [hI]; exact k2.2) (proj hmn (g1 0)) ⟨g1 0, ⟨0, rfl⟩, rfl⟩
  unfold dim at this
  rw [hF, k3.2] at this
  norm_num at this
