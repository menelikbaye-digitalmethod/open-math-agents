import OMAStatements.S_mo_21860
import Mathlib
open OMA.S_mo_21860
private noncomputable def rep {G X : Type} [Group G] (t : Copies G X) : G ≃ X := t.property.choose
private theorem rep_spec {G X : Type} [Group G] (t : Copies G X) (a b : G) :
    t.val (rep t a) (rep t b) = rep t (a * b) := t.property.choose_spec a b
private def table {G X : Type} [Group G] (e : G ≃ X) : Copies G X :=
  ⟨fun x y => e (e.symm x * e.symm y), e, by simp⟩
private theorem table_eq {G X : Type} [Group G] {t : Copies G X} {e : G ≃ X}
    (h : ∀ a b, t.val (e a) (e b) = e (a * b)) : table e = t := by
  apply Subtype.ext
  funext x y
  simpa [table] using (h (e.symm x) (e.symm y)).symm
private noncomputable def labels {G X : Type} [Group G] :
    Copies G X × (G ≃* G) ≃ (G ≃ X) := by
  classical
  let f : Copies G X × (G ≃* G) → (G ≃ X) :=
    fun z => (z.2 : G ≃ G).trans (rep z.1)
  have ht (t : Copies G X) (a : G ≃* G) : table (f (t,a)) = t := by
    apply table_eq
    intro x y
    change t.val (rep t (a x)) (rep t (a y)) = rep t (a (x*y))
    rw [rep_spec t (a x) (a y), a.map_mul]
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨t,a⟩ ⟨u,b⟩ h
    have he := congrArg table h
    rw [ht, ht] at he
    subst u
    congr 1
    ext x
    exact (rep t).injective (Equiv.congr_fun h x)
  · intro e
    let t := table e
    let r := rep t
    let a : G ≃* G := { e.trans r.symm with
      map_mul' := by
        intro x y
        apply r.injective
        change r (r.symm (e (x*y))) = r (r.symm (e x) * r.symm (e y))
        rw [← rep_spec t (r.symm (e x)) (r.symm (e y))]
        change r (r.symm (e (x*y))) = t.val (r (r.symm (e x))) (r (r.symm (e y)))
        simp [t, table] }
    refine ⟨(t,a), ?_⟩
    ext x
    change r (r.symm (e x)) = e x
    simp

theorem OMA.solution : type_of% @OMA.S_mo_21860.main := by
  classical
  intro p n hp G inst ft hc
  let X := Fin (p^n)
  let e : G ≃ X := Fintype.equivOfCardEq (by simpa [X] using hc)
  have h := Nat.card_congr (labels.trans (Equiv.equivCongr e (Equiv.refl X)))
  rw [Nat.card_prod] at h
  have hcard : Nat.card (X ≃ X) = (p^n).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    simp [X]
  rw [hcard] at h
  have hq : (Nat.card (Copies G X) : ℚ) * Nat.card (G ≃* G) = (p^n).factorial := by
    exact_mod_cast h
  have hn : (Nat.card (G ≃* G) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := G ≃* G)).ne'
  change (Nat.card (Copies G X) : ℚ) / _ = _ / _ / _
  rw [eq_div_iff hn]
  rw [div_mul_eq_mul_div, hq]
