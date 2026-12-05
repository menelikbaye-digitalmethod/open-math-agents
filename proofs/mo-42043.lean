import OMAStatements.S_mo_42043
import Mathlib
open OMA.S_mo_42043
private theorem kills {n : ℕ} (q : Pairs n) (k : ℕ) :
    (∀ x : Model q, k • x = 0) ↔ q.val.2 ∣ k := by
  constructor
  · intro h
    have hh := congrArg Prod.snd (h (0, 1))
    change k • (1 : ZMod q.val.2) = 0 at hh
    rw [nsmul_eq_mul, mul_one] at hh
    exact (ZMod.natCast_eq_zero_iff ..).mp hh
  · intro h x
    apply Prod.ext
    · change k • x.1 = 0
      rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff ..).mpr (q.property.2.trans h), zero_mul]
    · change k • x.2 = 0
      rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff ..).mpr h, zero_mul]
private theorem divides {n} (q r : Pairs n) (e : Model q ≃+ Model r) : r.val.2 ∣ q.val.2 := by
  apply (kills r _).mp
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← map_nsmul, (kills q _).mpr (dvd_refl _) x, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_42043.main := by
  classical
  intro n hn
  have tr (q : Pairs n) : Nonempty (Fin n ≃ Model q) := by
    have hc : Nat.card (Model q) = n := by simpa [Model, Nat.card_prod, Nat.card_zmod] using q.property.1
    letI := Nat.finite_of_card_ne_zero (hc ▸ hn.ne')
    letI := Fintype.ofFinite (Model q)
    apply Fintype.card_eq.mp
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hc]
  let t (q : Pairs n) := (tr q).some
  let law (q : Pairs n) := (t q).addGroup
  apply Cardinal.mk_le_of_injective (f := fun q => Quotient.mk (isoRel n) (law q))
  intro q r he
  obtain ⟨d⟩ := Quotient.exact he
  let eqv (a : Pairs n) : @AddEquiv (Fin n) (Model a) (law a).toAdd _ := (t a).addEquiv
  let v := @AddEquiv.symm _ _ (law q).toAdd _ (eqv q)
  let w := @AddEquiv.trans _ _ _ _ (law q).toAdd (law r).toAdd v d
  let e := @AddEquiv.trans _ _ _ _ (law r).toAdd _ w (eqv r)
  have hb := Nat.dvd_antisymm (divides r q e.symm) (divides q r e)
  have hprod := q.property.1.trans r.property.1.symm
  rw [hb] at hprod
  have hpos : 0 < r.val.2 := by
    by_contra! hz
    have hh := r.property.1
    rw [show r.val.2 = 0 by omega, Nat.mul_zero] at hh
    omega
  exact Subtype.ext (Prod.ext (Nat.eq_of_mul_eq_mul_right hpos hprod) hb)
