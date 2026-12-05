import OMAStatements.S_mo_299912
import Mathlib
namespace OMA.S_mo_299912
noncomputable def param {K : Type} [Field K] (t : K) : Points K := by
 classical
 exact if t = 1 then none else some ⟨(t^2-1, t*(t^2-1)), by dsimp; ring⟩
lemma count (K : Type) [Field K] [Fintype K] (h2 : (2 : K) ≠ 0) : Nat.card (Points K) = Fintype.card K := by
 classical
 have hm : (-1 : K) ≠ 1 := by
  intro h
  apply h2
  linear_combination -h
 have root : ∀ s : K, s ≠ 1 → s^2-1=0 → s = -1 := by
  intro s hs hz
  have hh : (s-1)*(s+1)=0 := by linear_combination hz
  rcases mul_eq_zero.mp hh with h | h
  · exact False.elim (hs (by linear_combination h))
  · linear_combination h
 have hp : Function.Bijective (@param K _) := by
  constructor
  · intro s t h
    by_cases hs : s = 1
    · subst s
      by_contra ht
      simp [param, Ne.symm ht] at h
    · by_cases ht : t = 1
      · subst t; simp [param, hs] at h
      · have he : (s^2-1, s*(s^2-1)) = (t^2-1, t*(t^2-1)) := by
          simpa [param, hs, ht] using congrArg (Option.map Subtype.val) h
        have hx := congrArg Prod.fst he
        have hy := congrArg Prod.snd he
        dsimp at hx hy
        by_cases hz : s^2-1 = 0
        · exact (root s hs hz).trans (root t ht (hx.symm.trans hz)).symm
        · apply (mul_right_cancel₀ hz)
          simpa only [← hx] using hy
  · intro p
    cases p with
    | none => exact ⟨1, by simp [param]⟩
    | some p =>
      obtain ⟨⟨x,y⟩, he⟩ := p
      dsimp at he
      by_cases hx : x = 0
      · subst x
        have hy : y = 0 := by simpa using he
        subst y
        exact ⟨-1, by simp [param, hm]⟩
      · have ht : (y/x)^2 = x+1 := by
          rw [div_pow]
          apply (div_eq_iff (pow_ne_zero 2 hx)).2
          linear_combination he
        have hn : y/x ≠ 1 := by
          intro h
          rw [h] at ht
          apply hx
          linear_combination -ht
        refine ⟨y/x, ?_⟩
        rw [param, if_neg hn]
        apply congrArg some
        apply Subtype.ext
        dsimp
        ext
        · linear_combination ht
        · rw [show (y/x)^2-1=x by linear_combination ht]
          exact div_mul_cancel₀ y hx
 rw [← Nat.card_eq_fintype_card]
 exact Nat.card_congr (Equiv.ofBijective param hp).symm
end OMA.S_mo_299912
theorem OMA.solution : type_of% @OMA.S_mo_299912.main := by
 constructor
 · exact OMA.S_mo_299912.count
 · intro k K _ _ _ _ _ h
   rw [OMA.S_mo_299912.count K h]
   exact Module.card_eq_pow_finrank
