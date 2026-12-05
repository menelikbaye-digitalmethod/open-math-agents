import OMAStatements.S_oeis_a079243
import Mathlib

/-!
An associative operation with `xy = yx → x = y` is a rectangular band.
* `x` commutes with `xx`, so `xx = x`.
* `x` commutes with `xyx`, so `xyx = x`.
* `xyz = (xzx) y (zxz) = (xz)(xyz)(xz) = xz`.

Fix `e`. Then `x ↦ (xe, ex)` is a bijection `S ≃ Se × eS`, under which the operation is
`(a, b)(c, d) = (a, d)`. Hence an admissible operation is determined up to isomorphism by
`r = |Se|`, which divides `n`. Conversely every divisor `d` of `n` is realised by the rectangular
band `Fin d × Fin (n/d)`. So the isomorphism classes correspond to the divisors of `n`.
-/

namespace OMA.P079243

open OMA.S_oeis_a079243 Finset

variable {n : ℕ}

section Band

variable {op : Fin n → Fin n → Fin n} (hA : IsAssoc op) (hC : IsAntiComm op)
include hA hC

lemma idem (x : Fin n) : op x x = x := by
  by_contra h
  exact hC (op x x) x h (by rw [hA])

lemma xyx (x y : Fin n) : op (op x y) x = x := by
  by_contra h
  apply hC _ _ h
  have l : op (op (op x y) x) x = op (op x y) x := by rw [hA (op x y) x x, idem hA hC]
  have r : op x (op (op x y) x) = op (op x y) x := by
    rw [← hA x (op x y) x, ← hA x x y, idem hA hC]
  exact l.trans r.symm

lemma rect (x y z : Fin n) : op (op x y) z = op x z := by
  have e1 : x = op (op x z) x := (xyx hA hC x z).symm
  have e2 : z = op (op z x) z := (xyx hA hC z x).symm
  calc op (op x y) z = op (op (op (op x z) x) y) (op (op z x) z) := by rw [← e1, ← e2]
    _ = op (op (op x z) (op (op x y) z)) (op x z) := by
        have hA' : ∀ a b c, op (op a b) c = op a (op b c) := hA
        simp only [hA']
    _ = op x z := xyx hA hC (op x z) (op (op x y) z)

end Band

/-- The number of "rows" `|Se|` of an operation, for a base point `e`. -/
def rows (op : Fin n → Fin n → Fin n) (e : Fin n) : ℕ := #(univ.image fun x => op x e)

lemma rows_indep {op : Fin n → Fin n → Fin n} (hA : IsAssoc op) (hC : IsAntiComm op)
    (e e' : Fin n) : rows op e = rows op e' := by
  unfold rows
  apply card_nbij' (fun y => op y e') (fun z => op z e)
  · intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨x, mem_univ _, (rect hA hC x e e').symm⟩
  · intro z hz
    obtain ⟨x, -, rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨x, mem_univ _, (rect hA hC x e' e).symm⟩
  · intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.mp hy
    dsimp only
    simp only [← (show ∀ a b c, op (op a b) c = op a (op b c) from hA), rect hA hC, idem hA hC]
  · intro z hz
    obtain ⟨x, -, rfl⟩ := mem_image.mp hz
    dsimp only
    simp only [← (show ∀ a b c, op (op a b) c = op a (op b c) from hA), rect hA hC, idem hA hC]

/-- The decomposition `S ≃ Se × eS`. -/
def decomp {op : Fin n → Fin n → Fin n} (hA : IsAssoc op) (hC : IsAntiComm op) (e : Fin n) :
    Fin n ≃ (univ.image fun x => op x e) × (univ.image fun x => op e x) where
  toFun x := (⟨op x e, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩,
    ⟨op e x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩)
  invFun p := op p.1.1 p.2.1
  left_inv x := by
    simp only [← (show ∀ a b c, op (op a b) c = op a (op b c) from hA), rect hA hC, idem hA hC]
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨u, -, rfl⟩ := mem_image.mp ha
    obtain ⟨v, -, rfl⟩ := mem_image.mp hb
    ext
    · simp only [← (show ∀ a b c, op (op a b) c = op a (op b c) from hA), rect hA hC, idem hA hC]
    · simp only [← (show ∀ a b c, op (op a b) c = op a (op b c) from hA), rect hA hC, idem hA hC]

lemma decomp_mul {op : Fin n → Fin n → Fin n} (hA : IsAssoc op) (hC : IsAntiComm op)
    (e a b : Fin n) :
    decomp hA hC e (op a b) = ((decomp hA hC e a).1, (decomp hA hC e b).2) := by
  ext
  · simp only [decomp, Equiv.coe_fn_mk, ← (show ∀ a b c, op (op a b) c = op a (op b c) from hA), rect hA hC, idem hA hC]
  · simp only [decomp, Equiv.coe_fn_mk, ← (show ∀ a b c, op (op a b) c = op a (op b c) from hA), rect hA hC, idem hA hC]

lemma card_eq {op : Fin n → Fin n → Fin n} (hA : IsAssoc op) (hC : IsAntiComm op) (e : Fin n) :
    n = rows op e * #(univ.image fun x => op e x) := by
  have := Fintype.card_congr (decomp hA hC e)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at this
  exact this

/-- Two admissible operations with the same number of rows are isomorphic. -/
lemma iso_of_rows {op op' : Fin n → Fin n → Fin n} (hA : IsAssoc op) (hC : IsAntiComm op)
    (hA' : IsAssoc op') (hC' : IsAntiComm op') (e : Fin n) (h : rows op e = rows op' e) :
    Iso op op' := by
  have hn : 0 < n := Fin.pos e
  have hr : 0 < rows op e := by
    unfold rows
    exact card_pos.mpr ⟨op e e, mem_image.mpr ⟨e, mem_univ _, rfl⟩⟩
  have hc : #(univ.image fun x => op e x) = #(univ.image fun x => op' e x) := by
    have h1 := card_eq hA hC e
    have h2 := card_eq hA' hC' e
    have h3 := h1.symm.trans h2
    rw [h] at h3
    exact Nat.eq_of_mul_eq_mul_left (h ▸ hr) h3
  let φ : (univ.image fun x => op x e) ≃ (univ.image fun x => op' x e) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact h)
  let ψ : (univ.image fun x => op e x) ≃ (univ.image fun x => op' e x) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hc)
  refine ⟨(decomp hA hC e).trans ((Equiv.prodCongr φ ψ).trans (decomp hA' hC' e).symm), ?_⟩
  intro a b
  apply (decomp hA' hC' e).injective
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, decomp_mul hA hC, decomp_mul hA' hC',
    Equiv.prodCongr_apply, Prod.map]

lemma rows_iso {op op' : Fin n → Fin n → Fin n} (hA' : IsAssoc op') (hC' : IsAntiComm op')
    (e : Fin n) (hiso : Iso op op') : rows op e = rows op' e := by
  obtain ⟨σ, hσ⟩ := hiso
  rw [rows_indep hA' hC' e (σ e)]
  unfold rows
  have : (univ.image fun x => op' x (σ e)) = (univ.image fun x => op x e).image σ := by
    rw [image_image]
    ext z
    simp only [mem_image, mem_univ, true_and, Function.comp_apply, hσ]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨σ.symm x, by simp⟩
    · rintro ⟨x, rfl⟩
      exact ⟨σ x, rfl⟩
  rw [this, card_image_of_injective _ σ.injective]

/-- The rectangular band `α × β` transported to `Fin n` along `E`. -/
def bandOf {α β : Type} (E : Fin n ≃ α × β) : Fin n → Fin n → Fin n :=
  fun x y => E.symm ((E x).1, (E y).2)

lemma bandOf_assoc {α β : Type} (E : Fin n ≃ α × β) : IsAssoc (bandOf E) := by
  intro x y z
  simp only [bandOf, Equiv.apply_symm_apply]

lemma bandOf_anti {α β : Type} (E : Fin n ≃ α × β) : IsAntiComm (bandOf E) := by
  intro x y hxy h
  apply hxy
  simp only [bandOf, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  exact E.injective (Prod.ext h.1 h.2.symm)

lemma bandOf_rows {α β : Type} [Fintype α] [DecidableEq α] (E : Fin n ≃ α × β) (e : Fin n) :
    rows (bandOf E) e = Fintype.card α := by
  unfold rows
  have : (univ.image fun x => bandOf E x e) = univ.image fun i : α => E.symm (i, (E e).2) := by
    ext z
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(E x).1, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨E.symm (i, (E e).2), by simp only [bandOf, Equiv.apply_symm_apply]⟩
  rw [this, card_image_of_injective _ (fun i j h => by simpa using h), card_univ]

/-- The equivalence `Fin n ≃ Fin d × Fin (n / d)`. -/
def splitEquiv (d : ℕ) (hd : d ∣ n) : Fin n ≃ Fin d × Fin (n / d) :=
  (finCongr (Nat.mul_div_cancel' hd).symm).trans finProdFinEquiv.symm

theorem main' (hn : 1 < n) : a n = (Nat.divisors n).card := by
  have e0 : Fin n := ⟨0, by omega⟩
  -- the invariant `rows`, on the quotient
  let F : Quot (fun p q : Admissible n => Iso p.1 q.1) → n.divisors :=
    Quot.lift (fun p => ⟨rows p.1 e0, Nat.mem_divisors.mpr ⟨⟨_, card_eq p.2.1 p.2.2.2.2 e0⟩,
      by omega⟩⟩)
      (fun p q h => Subtype.ext (rows_iso q.2.1 q.2.2.2.2 e0 h))
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      induction x using Quot.ind with
      | mk p =>
        induction y using Quot.ind with
        | mk q =>
          apply Quot.sound
          exact iso_of_rows p.2.1 p.2.2.2.2 q.2.1 q.2.2.2.2 e0 (congrArg Subtype.val hxy)
    · rintro ⟨d, hd⟩
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hA := bandOf_assoc (splitEquiv d hdn)
      have hC := bandOf_anti (splitEquiv d hdn)
      have hnc : ¬ IsComm (bandOf (splitEquiv d hdn)) := by
        intro h
        have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
        exact hC _ _ h01 (h _ _ h01)
      have hna : ¬ IsAntiAssoc (bandOf (splitEquiv d hdn)) := fun h => h e0 e0 e0 (hA e0 e0 e0)
      refine ⟨Quot.mk _ ⟨bandOf (splitEquiv d hdn), hA, hnc, hna, hC⟩, Subtype.ext ?_⟩
      show rows (bandOf (splitEquiv d hdn)) e0 = d
      rw [bandOf_rows, Fintype.card_fin]
  unfold a
  rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card, Fintype.card_coe]

end OMA.P079243

theorem OMA.solution : type_of% @OMA.S_oeis_a079243.main := fun _ hn => OMA.P079243.main' hn
