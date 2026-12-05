import OMAStatements.S_mo_353294
import Mathlib
open OMA.S_mo_353294

theorem OMA.solution : type_of% @OMA.S_mo_353294.main := by
  classical
  constructor
  · intro h
    let f : P := MvPolynomial.X 1 - MvPolynomial.X 0
    have hs : ∃ a : Fin 2 → ℝ, ∀ g ∈ ({f} : Finset P), MvPolynomial.aeval a g = 0 := by
      refine ⟨fun _ => 0, ?_⟩
      intro g hg
      have : g = f := Finset.mem_singleton.mp hg
      simp [this, f]
    obtain ⟨p, hp, hm⟩ := h {f} hs
    let e : P →ₐ[ℝ] Polynomial ℝ := MvPolynomial.aeval (fun _ => Polynomial.X)
    have hk : Ideal.span (↑({f} : Finset P) : Set P) ≤ RingHom.ker e.toRingHom := by
      apply Ideal.span_le.mpr
      intro g hg
      have : g = f := Finset.mem_singleton.mp hg
      change e g = 0
      simp [this, e, f]
    have hz := hk hm
    change e (Polynomial.aeval (MvPolynomial.X 0) p) = 0 at hz
    rw [← Polynomial.aeval_algHom_apply] at hz
    apply hp
    simpa [e, Polynomial.aeval_X_left] using hz
  · intro n F c r q hr hq hm hl
    let B := Metric.closedBall c r
    letI : IsClosed B := Metric.isClosed_closedBall
    letI : CompleteSpace B := IsClosed.completeSpace_coe
    letI : Nonempty B := ⟨⟨c, by simpa [B] using hr⟩⟩
    let T : B → B := fun x => ⟨x.val - (fun i => MvPolynomial.eval x.val (F i)), hm x.val x.property⟩
    have ht : ContractingWith q T := by
      constructor
      · exact hq
      · apply lipschitzWith_iff_dist_le_mul.mpr
        intro x y
        exact hl x.val x.property y.val y.property
    let z := ht.fixedPoint T
    have hz : T z = z := ht.fixedPoint_isFixedPt
    refine ⟨z.val, z.property, ?_, ?_⟩
    · intro i
      have he := congrArg (fun b : B => b.val i) hz
      change z.val i - MvPolynomial.eval z.val (F i) = z.val i at he
      linarith
    · intro x hx
      have he := ht.dist_fixedPoint_le (⟨x, hx⟩ : B)
      change dist x z.val ≤ dist x (x - (fun i => MvPolynomial.eval x (F i))) / (1 - (q : ℝ)) at he
      simpa only [dist_eq_norm, sub_sub_cancel] using he
