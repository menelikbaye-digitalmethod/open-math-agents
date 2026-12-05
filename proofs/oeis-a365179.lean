import OMAStatements.S_oeis_a365179

namespace OMA.A365179

abbrev C₂ := Multiplicative (Fin 2)

lemma cross_eq_one {A B : Type} [Group A] [Group B]
    (h : (Nat.card A).Coprime (Nat.card B)) (f : A →* B) (x : A) : f x = 1 :=
  orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes h
    ((orderOf_map_dvd f x).trans (orderOf_dvd_natCard x)) (orderOf_dvd_natCard (f x))

lemma card_aut_prod (G : Type) [Group G] (hg : Nat.card G = 729) :
    Nat.card (MulAut G) = Nat.card (MulAut (G × C₂)) := by
  have hc : Nat.card C₂ = 2 := Nat.card_fin 2
  have cop : (Nat.card G).Coprime (Nat.card C₂) := by rw [hg, hc]; decide
  have left (e : MulAut (G × C₂)) (x : G) : e (x, 1) = ((e (x, 1)).1, 1) := by
    exact Prod.ext rfl (cross_eq_one cop
      ((MonoidHom.snd G C₂).comp (e.toMonoidHom.comp (MonoidHom.inl G C₂))) x)
  have right (e : MulAut (G × C₂)) (b : C₂) : e (1, b) = (1, b) := by
    have hf : (e (1, b)).1 = 1 := cross_eq_one cop.symm
      ((MonoidHom.fst G C₂).comp (e.toMonoidHom.comp (MonoidHom.inr G C₂))) b
    refine Prod.ext hf ?_
    apply (show ∀ a b : C₂, (a = 1 ↔ b = 1) → a = b by decide)
    simpa only [Prod.ext_iff, Prod.fst_one, Prod.snd_one, hf, eq_self, true_and] using
      (e.map_eq_one_iff (x := (1, b)))
  apply Nat.card_eq_of_bijective (fun e : MulAut G => e.prodCongr (MulEquiv.refl C₂))
  constructor
  · intro e f h
    apply MulEquiv.ext
    intro x
    exact congrArg (fun k : MulAut (G × C₂) => (k (x, 1)).1) h
  · intro e
    let f := (MonoidHom.fst G C₂).comp (e.toMonoidHom.comp (MonoidHom.inl G C₂))
    let g : MulAut G :=
      { f with
        invFun := fun y => (e.symm (y, 1)).1
        left_inv := by
          intro x
          change (e.symm ((e (x, 1)).1, 1)).1 = x
          rw [← left e x, e.symm_apply_apply]
        right_inv := by
          intro y
          change (e ((e.symm (y, 1)).1, 1)).1 = y
          rw [← left e.symm y, e.apply_symm_apply] }
    refine ⟨g, MulEquiv.ext ?_⟩
    rintro ⟨x, b⟩
    change ((e (x, 1)).1, b) = e (x, b)
    have h := map_mul e (x, 1) (1, b)
    rw [left e x, right e b] at h
    simpa using h.symm

end OMA.A365179

open OMA.A365179 OMA.S_oeis_a365179

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365179.main) := by
  rintro ⟨hex, hsize⟩
  obtain ⟨G, instG, finG, _, haut⟩ := (hex 2 (by decide)).1
  have size := (hsize 2 (by decide)).1
  have hg := size G haut
  norm_num [a, Nat.nth_prime_one_eq_three] at hg
  have hp := size (G × C₂) ((card_aut_prod G hg).symm.trans haut)
  have hc : Nat.card C₂ = 2 := Nat.card_fin 2
  norm_num [Nat.card_prod, hc, hg, a, Nat.nth_prime_one_eq_three] at hp
