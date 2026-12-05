import OMAStatements.S_mo_485041
import Mathlib
open OMA.S_mo_485041
 theorem OMA.solution : type_of% @OMA.S_mo_485041.main := by
  intro N d hN hd
  have hpos : 0 < N := by omega
  have hdpos : 0 < d := by omega
  let z : Fin N := ⟨0, hpos⟩
  let o : Fin N := ⟨1, by omega⟩
  let e : Fin N → Fin d := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hd⟩
  have he : Function.Injective e := by
    intro i j h
    apply Fin.ext
    have hv := congrArg (@Fin.val d) h
    exact hv
  let A : Fin N → Fin d → ℝ := fun i k => if k = e i then 1 else 0
  let B : Fin N → Fin d → ℝ := fun _ k => if k = ⟨0, hdpos⟩ then 1 else 0
  have ha : gram A = 1 := by
    ext i j
    simp [gram, A, Matrix.one_apply, he.eq_iff, eq_comm]
  have hb : gram B = (fun _ _ => 1) := by
    ext i j
    simp [gram, B]
  have hunitA : ∀ i, ∑ k, A i k * A i k = 1 := by
    intro i
    have := congrFun (congrFun ha i) i
    simpa [gram] using this
  have hunitB : ∀ i, ∑ k, B i k * B i k = 1 := by
    intro i
    simp [B]
  have heA : ∀ t, eigen (gram A) t ↔ t = 1 := by
    intro t
    rw [ha]
    constructor
    · rintro ⟨x, hx, hx'⟩
      have hex : ∃ i, x i ≠ 0 := by
        by_contra h
        apply hx
        ext i
        simpa using not_exists.mp h i
      obtain ⟨i, hi⟩ := hex
      have hh := congrFun hx' i
      simp only [Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hh
      exact (mul_right_cancel₀ hi (by simpa using hh)).symm
    · intro ht
      subst t
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h
        have := congrFun h z
        norm_num at this
      · simp
  have heB : ∀ t, eigen (gram B) t ↔ t = 0 ∨ t = (N : ℝ) := by
    intro t
    rw [hb]
    constructor
    · rintro ⟨x, hx, hx'⟩
      have hh : ∀ i, (∑ j, x j) = t * x i := by
        intro i
        simpa [Matrix.mulVec, dotProduct] using congrFun hx' i
      by_cases ht : t = 0
      · exact Or.inl ht
      · right
        have hc : ∀ i, x i = x z := by
          intro i
          exact mul_left_cancel₀ ht ((hh i).symm.trans (hh z))
        have hz : x z ≠ 0 := by
          intro hz
          apply hx
          ext i
          simpa [hz] using hc i
        have hs := hh z
        simp_rw [hc] at hs
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
        exact (mul_right_cancel₀ hz hs).symm
    · intro ht
      rcases ht with ht | ht
      · subst t
        let x : Fin N → ℝ := fun i => (if i = z then 1 else 0) - (if i = o then 1 else 0)
        have hzo : z ≠ o := by intro h; have := congrArg Fin.val h; simp [z, o] at this
        refine ⟨x, ?_, ?_⟩
        · intro h
          have := congrFun h z
          simp [x, hzo] at this
        · ext i
          simp [Matrix.mulVec, dotProduct, x, Finset.sum_sub_distrib]
      · subst t
        refine ⟨fun _ => 1, ?_, ?_⟩
        · intro h
          have := congrFun h z
          norm_num at this
        · ext i
          simp [Matrix.mulVec, dotProduct]
  let X : Bool → Fin N → Fin d → ℝ := fun b => if b then B else A
  have hunitX : ∀ b i, ∑ k, X b i k * X b i k = 1 := by
    intro b i
    cases b <;> simp [X, hunitA, hunitB]
  have hneq : X false ≠ X true := by
    intro h
    have hg : gram (X false) = gram (X true) := congrArg gram h
    have hentry := congrArg (fun M => M z o) hg
    have hzo : z ≠ o := by
      intro hzo
      have hv := congrArg Fin.val hzo
      simp [z, o] at hv
    simp [X, ha, hb, Matrix.one_apply, hzo] at hentry
  refine ⟨X, hunitX, ?_, ?_, hneq, ?_, ?_⟩
  · simpa [X] using ha
  · simpa [X] using hb
  · intro t
    simpa [X] using heA t
  · intro t
    simpa [X] using heB t
