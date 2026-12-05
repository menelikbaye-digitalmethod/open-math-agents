import OMAStatements.S_mo_335651
import Mathlib

namespace OMA.P335651

open OMA.S_mo_335651

theorem injIcc (g : ℝ → ℝ) (M : ℝ) (hg : Continuous g)
    (hd : ∀ t : ℝ, |t| < M → deriv g t ≠ 0) : Set.InjOn g (Set.Icc (-M) M) := by
  have hs : Convex ℝ (Set.Ioo (-M) M) := convex_Ioo _ _
  have hder : ∀ x ∈ Set.Ioo (-M) M, HasDerivWithinAt g (deriv g x) (Set.Ioo (-M) M) x := by
    intro x hx
    have hx' : |x| < M := abs_lt.mpr ⟨hx.1, hx.2⟩
    exact (differentiableAt_of_deriv_ne_zero (hd x hx')).hasDerivAt.hasDerivWithinAt
  have hne : ∀ x ∈ Set.Ioo (-M) M, deriv g x ≠ 0 := by
    intro x hx
    exact hd x (abs_lt.mpr ⟨hx.1, hx.2⟩)
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hs hder hne with h | h
  · apply StrictAntiOn.injOn
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hg.continuousOn
    rw [interior_Icc]
    exact h
  · apply StrictMonoOn.injOn
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hg.continuousOn
    rw [interior_Icc]
    exact h

theorem ptb (M q : ℕ) (hq : 0 < q) (k : Fin (2 * M * q + 1)) :
    ((k : ℕ) : ℝ) / q - M ∈ Set.Icc (-(M : ℝ)) M := by
  have h1 : (k : ℕ) ≤ 2 * M * q := by omega
  have h2 : ((k : ℕ) : ℝ) ≤ 2 * M * q := by exact_mod_cast h1
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h3 : ((k : ℕ) : ℝ) / q ≤ 2 * M := by
    rw [div_le_iff₀ hqr]
    linarith
  have h4 : 0 ≤ ((k : ℕ) : ℝ) / q := by positivity
  constructor <;> linarith

end OMA.P335651

theorem OMA.solution : type_of% @OMA.S_mo_335651.main := by
  intro n M F hF hd q hq
  classical
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have key : (OMA.S_mo_335651.zeros F M q).card ≤
      (Finset.univ : Finset (Fin n → Fin (2 * M * q + 1))).card := by
    apply Finset.card_le_card_of_injOn (fun v => Fin.tail v)
    · intro a _
      simp
    · intro v hv v' hv' htail
      simp only [OMA.S_mo_335651.zeros, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hv hv'
      have htail' : Fin.tail v = Fin.tail v' := htail
      set z : Fin n → ℝ := Fin.tail (OMA.S_mo_335651.point v) with hz
      have hz' : z = Fin.tail (OMA.S_mo_335651.point v') := by
        rw [hz]
        funext i
        simp only [Fin.tail, OMA.S_mo_335651.point]
        rw [show v i.succ = v' i.succ from congrFun htail' i]
      have hzb : ∀ i, |z i| ≤ M := by
        intro i
        have := OMA.P335651.ptb M q hq (v i.succ)
        simp only [hz, Fin.tail, OMA.S_mo_335651.point]
        exact abs_le.mpr ⟨this.1, this.2⟩
      let g : ℝ → ℝ := fun s => F (Fin.cons s z)
      have hgc : Continuous g := by
        apply hF.comp
        apply continuous_pi
        intro i
        cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero]; exact continuous_id
        | succ j => simpa using continuous_const
      have hinj := OMA.P335651.injIcc g M hgc (fun t ht => hd z t hzb ht)
      have e1 : g (OMA.S_mo_335651.point v 0) = 0 := by
        simp only [g, hz]
        rw [Fin.cons_self_tail]
        exact hv
      have e2 : g (OMA.S_mo_335651.point v' 0) = 0 := by
        simp only [g, hz']
        rw [Fin.cons_self_tail]
        exact hv'
      have h0 : OMA.S_mo_335651.point v 0 = OMA.S_mo_335651.point v' 0 :=
        hinj (OMA.P335651.ptb M q hq (v 0)) (OMA.P335651.ptb M q hq (v' 0)) (e1.trans e2.symm)
      simp only [OMA.S_mo_335651.point] at h0
      have h0' : ((v 0 : ℕ) : ℝ) = ((v' 0 : ℕ) : ℝ) := by
        have := h0
        field_simp at this
        linarith
      have hv0 : v 0 = v' 0 := Fin.ext (by exact_mod_cast h0')
      rw [← Fin.cons_self_tail v, ← Fin.cons_self_tail v', hv0, htail']
  refine key.trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← mul_pow]
  apply Nat.pow_le_pow_left
  nlinarith
