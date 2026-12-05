import OMAStatements.S_mo_223235
import Mathlib
open OMA.S_mo_223235
private lemma eqn (a b c x y : ℂ) : Swaps a b c x y ↔ x*y*c+(x+y)*(-a)+(-b)=0 := by
  unfold Swaps
  constructor
  · intro h
    linear_combination -h.1
  · intro h
    constructor <;> linear_combination -h
private lemma rows (z : Fin 6 → ℂ) (p : OMA.S_mo_223235.Ordering) (v : Fin 3 → ℂ) :
    (triples z p).mulVec v = 0 ↔
    Swaps (-v 1) (-v 2) (v 0) (z (p 0)) (z (p 1)) ∧
    Swaps (-v 1) (-v 2) (v 0) (z (p 2)) (z (p 3)) ∧
    Swaps (-v 1) (-v 2) (v 0) (z (p 4)) (z (p 5)) := by
  simp only [eqn, neg_neg, funext_iff, Fin.forall_fin_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_three, triples, rowQ]
  simp
private lemma regular (a b c x y u w : ℂ) (h : Swaps a b c x y) (j : Swaps a b c u w)
    (hxu : x ≠ u) (hxw : x ≠ w) (hyu : y ≠ u) (hyw : y ≠ w)
    (hn : ¬(a=0 ∧ b=0 ∧ c=0)) : a^2+b*c ≠ 0 := by
  intro bad
  by_cases hc : c = 0
  · subst c
    have ha : a=0 := by simpa using bad
    subst a
    exact hn ⟨rfl, by simpa using h.1, rfl⟩
  have f : ∀ X Y, Swaps a b c X Y → (c*X-a)*(c*Y-a)=0 := by
    intro X Y H
    linear_combination -c * H.1 + bad
  have aux : ∀ X Y : ℂ, c*X-a=0 → c*Y-a=0 → X=Y := by
    intro X Y H J
    apply mul_left_cancel₀ hc
    linear_combination H-J
  rcases mul_eq_zero.mp (f _ _ h) with H|H <;> rcases mul_eq_zero.mp (f _ _ j) with J|J
  · exact hxu (aux _ _ H J)
  · exact hxw (aux _ _ H J)
  · exact hyu (aux _ _ H J)
  · exact hyw (aux _ _ H J)
theorem OMA.solution : type_of% @OMA.S_mo_223235.main := by
  intro z hz
  classical
  rw [hermite, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨v,hv,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    obtain ⟨H,J,K⟩ := (rows z p v).mp hk
    have distinct : ∀ {i j : Fin 6}, i ≠ j → z (p i) ≠ z (p j) := by
      intro i j hij heq
      exact hij (p.injective (hz heq))
    have h02 : z (p 0) ≠ z (p 2) := distinct (by decide)
    have h03 : z (p 0) ≠ z (p 3) := distinct (by decide)
    have h12 : z (p 1) ≠ z (p 2) := distinct (by decide)
    have h13 : z (p 1) ≠ z (p 3) := distinct (by decide)
    refine ⟨-v 1,-v 2,v 0,regular _ _ _ _ _ _ _ H J h02 h03 h12 h13 ?_,p,hp,H,J,K⟩
    intro hh
    apply hv
    funext i
    fin_cases i <;> simp_all
  · rintro ⟨a,b,c,hn,p,hp,H,J,K⟩
    refine ⟨p,hp,Matrix.exists_mulVec_eq_zero_iff.mp ⟨![c,-a,-b],?_,(rows ..).mpr ?_⟩⟩
    · intro h
      have hc := congrFun h 0
      have ha := congrFun h 1
      simp at hc ha
      exact hn (by simp [hc,ha])
    · simpa using And.intro H (And.intro J K)
