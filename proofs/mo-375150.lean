import OMAStatements.S_mo_375150

/-!
Disproof of MathOverflow 375150 ("Two simple cases of quantifier elimination for Heyting algebras").

Both elimination questions have negative answers, witnessed by the 5-element Heyting subalgebra
`SmallH = {(0, 0), (1, 1), (2, 1), (1, 2), (2, 2)}` of the 9-element Heyting algebra
`BigH = Fin 3 × Fin 3` (equivalently, `WithBot (Bool × Bool)` embedded in `Fin 3 × Fin 3`, or the
upsets `{0, 12, 13, 14, 15}` inside the upsets of the disjoint union of two 2-element chains):

1. For `(p, p') = ((2, 1), (1, 2))`, `BigH` has witnesses `q = (0, 1)` and `q' = (1, 0)` with
   `q ⊔ qᶜ = (2, 1)`, `q' ⊔ q'ᶜ = (1, 2)`, and `q ⊓ q' = (0, 0) = ⊥`, whereas `SmallH` has none.
2. For `(p, q) = ((2, 1), (1, 1))`, `BigH` has witness `x = (0, 1)` with
   `(q ⊓ x) ⊔ (q ⊓ x)ᶜ = (2, 1)`, whereas `SmallH` has none.

Since quantifier-free first-order formulas have the same truth value across the embedding
`SmallH ↪ BigH`, neither existential formula is equivalent to a quantifier-free formula in the
language of Heyting algebras. Both negative results (`not_canEliminatePair` and
`not_canEliminateMeet`) are proved individually below.
-/

namespace OMA.S_mo_375150_Proof

open OMA.S_mo_375150 FirstOrder Language

/-- The 9-element Heyting algebra `Fin 3 × Fin 3`. -/
abbrev BigH : Type := Fin 3 × Fin 3

lemma fin3_himp (a b : Fin 3) : a ⇨ b = if a ≤ b then (2 : Fin 3) else b := by
  apply le_antisymm
  · by_cases h : a ≤ b
    · rw [if_pos h]
      exact le_top
    · rw [if_neg h]
      have h1 : (a ⇨ b) ⊓ a ≤ b := le_himp_iff.mp le_rfl
      by_cases h2 : a ≤ a ⇨ b
      · exfalso
        exact h ((inf_eq_right.mpr h2).symm.trans_le h1)
      · have h3 : a ⇨ b ≤ a := le_of_not_ge h2
        exact (inf_eq_left.mpr h3).symm.trans_le h1
  · rw [le_himp_iff]
    by_cases h : a ≤ b
    · rw [if_pos h]
      exact inf_le_right.trans h
    · rw [if_neg h]
      exact inf_le_left

lemma fin3_compl (a : Fin 3) : aᶜ = if a = 0 then (2 : Fin 3) else 0 := by
  rw [← himp_bot, fin3_himp]
  change (if a ≤ 0 then (2 : Fin 3) else 0) = if a = 0 then 2 else 0
  simp

/-- Membership predicate for the 5-element Heyting subalgebra of `Fin 3 × Fin 3`. -/
def inSmall (x : BigH) : Prop :=
  x = (0, 0) ∨ (1 ≤ x.1 ∧ 1 ≤ x.2)

lemma inSmall_bot : inSmall (⊥ : BigH) := Or.inl rfl

lemma inSmall_top : inSmall (⊤ : BigH) := Or.inr ⟨by decide, by decide⟩

lemma inSmall_inf {x y : BigH} (hx : inSmall x) (hy : inSmall y) : inSmall (x ⊓ y) := by
  rcases hx with rfl | ⟨hx1, hx2⟩
  · exact Or.inl (bot_inf_eq y)
  · rcases hy with rfl | ⟨hy1, hy2⟩
    · exact Or.inl (inf_bot_eq x)
    · exact Or.inr ⟨le_inf hx1 hy1, le_inf hx2 hy2⟩

lemma inSmall_sup {x y : BigH} (hx : inSmall x) (hy : inSmall y) : inSmall (x ⊔ y) := by
  rcases hx with rfl | ⟨hx1, hx2⟩
  · change inSmall ((⊥ : BigH) ⊔ y)
    rw [bot_sup_eq]
    exact hy
  · exact Or.inr ⟨hx1.trans le_sup_left, hx2.trans le_sup_left⟩

lemma inSmall_himp {x y : BigH} (hx : inSmall x) (hy : inSmall y) : inSmall (x ⇨ y) := by
  rcases hx with rfl | ⟨hx1, hx2⟩
  · change inSmall ((⊥ : BigH) ⇨ y)
    rw [bot_himp]
    exact inSmall_top
  · rcases hy with rfl | ⟨hy1, hy2⟩
    · apply Or.inl
      apply Prod.ext
      · change x.1 ⇨ (0 : Fin 3) = 0
        rw [fin3_himp]
        have hnot : ¬ x.1 ≤ 0 := by omega
        rw [if_neg hnot]
      · change x.2 ⇨ (0 : Fin 3) = 0
        rw [fin3_himp]
        have hnot : ¬ x.2 ≤ 0 := by omega
        rw [if_neg hnot]
    · apply Or.inr
      constructor
      · change 1 ≤ x.1 ⇨ y.1
        rw [fin3_himp]
        split_ifs
        · decide
        · exact hy1
      · change 1 ≤ x.2 ⇨ y.2
        rw [fin3_himp]
        split_ifs
        · decide
        · exact hy2

lemma inSmall_compl {x : BigH} (hx : inSmall x) : inSmall xᶜ := by
  rw [← himp_bot]
  exact inSmall_himp hx inSmall_bot

/-- The 5-element Heyting subalgebra `{(0, 0), (1, 1), (2, 1), (1, 2), (2, 2)}` of `BigH`. -/
abbrev SmallH : Type := { x : BigH // inSmall x }

noncomputable instance : HeytingAlgebra SmallH where
  bot := ⟨⊥, inSmall_bot⟩
  top := ⟨⊤, inSmall_top⟩
  inf a b := ⟨a.1 ⊓ b.1, inSmall_inf a.2 b.2⟩
  sup a b := ⟨a.1 ⊔ b.1, inSmall_sup a.2 b.2⟩
  himp a b := ⟨a.1 ⇨ b.1, inSmall_himp a.2 b.2⟩
  compl a := ⟨a.1ᶜ, inSmall_compl a.2⟩
  le_sup_left a b := le_sup_left (a := a.1) (b := b.1)
  le_sup_right a b := le_sup_right (a := a.1) (b := b.1)
  sup_le a b c ha hb := sup_le (a := a.1) (b := b.1) (c := c.1) ha hb
  inf_le_left a b := inf_le_left (a := a.1) (b := b.1)
  inf_le_right a b := inf_le_right (a := a.1) (b := b.1)
  le_inf a b c hb hc := show a.1 ≤ b.1 ⊓ c.1 from _root_.le_inf hb hc
  bot_le a := bot_le (a := a.1)
  le_top a := le_top (a := a.1)
  le_himp_iff a b c := le_himp_iff (a := a.1) (b := b.1) (c := c.1)
  himp_bot a := Subtype.ext (himp_bot a.1)

/-- The canonical embedding `SmallH ↪ BigH` in `heytingLanguage`. -/
def smallEmb : heytingLanguage.Embedding SmallH BigH where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_fun' := by
    intro n f x
    cases f <;> rfl
  map_rel' := by
    intro n r
    exact Empty.elim r

lemma realize_smallEmb {φ : heytingLanguage.Formula (Fin 2)} (hqf : φ.IsQF) (a b : SmallH) :
    φ.Realize ![a.1, b.1] ↔ φ.Realize ![a, b] := by
  simp only [Formula.Realize]
  have h := BoundedFormula.IsQF.realize_embedding hqf smallEmb
    (v := ![a, b]) (xs := @default (Fin 0 → SmallH) Unique.instInhabited)
  have hv : (⇑smallEmb ∘ ![a, b]) = ![a.1, b.1] := by
    funext i
    fin_cases i <;> rfl
  have hxs : (⇑smallEmb ∘ (@default (Fin 0 → SmallH) Unique.instInhabited)) =
      @default (Fin 0 → BigH) Unique.instInhabited := by
    funext i
    exact Fin.elim0 i
  rw [hv, hxs] at h
  exact h

lemma small_em_val (x : SmallH) :
    (x ⊔ xᶜ).1 = if x.1 = (0, 0) then (2, 2) else x.1 := by
  rcases x.2 with hx0 | ⟨hx1, hx2⟩
  · rw [if_pos hx0]
    apply Prod.ext
    · change x.1.1 ⊔ x.1.1ᶜ = 2
      rw [hx0, fin3_compl]
      decide
    · change x.1.2 ⊔ x.1.2ᶜ = 2
      rw [hx0, fin3_compl]
      decide
  · have hne : x.1 ≠ (0, 0) := by
      intro h
      simp [h] at hx1
    rw [if_neg hne]
    apply Prod.ext
    · change x.1.1 ⊔ x.1.1ᶜ = x.1.1
      rw [fin3_compl, if_neg (by omega)]
      exact sup_bot_eq x.1.1
    · change x.1.2 ⊔ x.1.2ᶜ = x.1.2
      rw [fin3_compl, if_neg (by omega)]
      exact sup_bot_eq x.1.2

def pSmall : SmallH := ⟨(2, 1), Or.inr ⟨by decide, by decide⟩⟩
def p'Small : SmallH := ⟨(1, 2), Or.inr ⟨by decide, by decide⟩⟩
def qSmall : SmallH := ⟨(1, 1), Or.inr ⟨by decide, by decide⟩⟩

lemma big_pair_witness :
    ∃ q q' : BigH,
      pSmall.1 = q ⊔ qᶜ ∧ p'Small.1 = q' ⊔ q'ᶜ ∧ q ⊓ q' = ⊥ := by
  refine ⟨(0, 1), (1, 0), ?_, ?_, ?_⟩
  · apply Prod.ext
    · change (2 : Fin 3) = (0 : Fin 3) ⊔ (0 : Fin 3)ᶜ
      rw [fin3_compl]
      decide
    · change (1 : Fin 3) = (1 : Fin 3) ⊔ (1 : Fin 3)ᶜ
      rw [fin3_compl]
      decide
  · apply Prod.ext
    · change (1 : Fin 3) = (1 : Fin 3) ⊔ (1 : Fin 3)ᶜ
      rw [fin3_compl]
      decide
    · change (2 : Fin 3) = (0 : Fin 3) ⊔ (0 : Fin 3)ᶜ
      rw [fin3_compl]
      decide
  · apply Prod.ext <;> decide

lemma small_no_pair_witness :
    ¬ ∃ q q' : SmallH, pSmall = q ⊔ qᶜ ∧ p'Small = q' ⊔ q'ᶜ ∧ q ⊓ q' = ⊥ := by
  rintro ⟨q, q', hq, hq', hdisj⟩
  have hq_val : q.1 = (2, 1) := by
    have h := congrArg Subtype.val hq
    rw [small_em_val] at h
    split_ifs at h with h0
    · exfalso
      exact (by decide : ((2, 1) : BigH) ≠ (2, 2)) h
    · exact h.symm
  have hq'_val : q'.1 = (1, 2) := by
    have h := congrArg Subtype.val hq'
    rw [small_em_val] at h
    split_ifs at h with h0
    · exfalso
      exact (by decide : ((1, 2) : BigH) ≠ (2, 2)) h
    · exact h.symm
  have hd := congrArg Subtype.val hdisj
  change q.1 ⊓ q'.1 = (0, 0) at hd
  rw [hq_val, hq'_val] at hd
  exact (by decide : ((2, 1) : BigH) ⊓ (1, 2) ≠ (0, 0)) hd

lemma big_meet_witness :
    ∃ x : BigH, pSmall.1 = (qSmall.1 ⊓ x) ⊔ (qSmall.1 ⊓ x)ᶜ := by
  refine ⟨(0, 1), ?_⟩
  have hinf : qSmall.1 ⊓ (0, 1) = ((0, 1) : BigH) := by
    apply Prod.ext <;> decide
  rw [hinf]
  apply Prod.ext
  · change (2 : Fin 3) = (0 : Fin 3) ⊔ (0 : Fin 3)ᶜ
    rw [fin3_compl]
    decide
  · change (1 : Fin 3) = (1 : Fin 3) ⊔ (1 : Fin 3)ᶜ
    rw [fin3_compl]
    decide

lemma small_no_meet_witness :
    ¬ ∃ x : SmallH, pSmall = (qSmall ⊓ x) ⊔ (qSmall ⊓ x)ᶜ := by
  rintro ⟨x, hx⟩
  have h := congrArg Subtype.val hx
  rw [small_em_val] at h
  rcases x.2 with hx0 | ⟨hx1, hx2⟩
  · have hinf : (qSmall ⊓ x).1 = (0, 0) := by
      change (1, 1) ⊓ x.1 = (0, 0)
      rw [hx0]
      exact inf_bot_eq _
    rw [if_pos hinf] at h
    exact (by decide : ((2, 1) : BigH) ≠ (2, 2)) h
  · have hinf : (qSmall ⊓ x).1 = (1, 1) := by
      apply Prod.ext
      · exact inf_eq_left.mpr hx1
      · exact inf_eq_left.mpr hx2
    rw [if_neg (by rw [hinf]; decide), hinf] at h
    exact (by decide : ((2, 1) : BigH) ≠ (1, 1)) h

/-- Negative answer to the first elimination question. -/
theorem not_canEliminatePair : ¬ CanEliminatePair := by
  rintro ⟨φ, hqf, hφ⟩
  have hBig : φ.Realize ![pSmall.1, p'Small.1] :=
    (hφ BigH pSmall.1 p'Small.1).mpr big_pair_witness
  have hSmall : φ.Realize ![pSmall, p'Small] :=
    (realize_smallEmb hqf pSmall p'Small).mp hBig
  exact small_no_pair_witness ((hφ SmallH pSmall p'Small).mp hSmall)

/-- Negative answer to the second elimination question (update). -/
theorem not_canEliminateMeet : ¬ CanEliminateMeet := by
  rintro ⟨ψ, hqf, hψ⟩
  have hBig : ψ.Realize ![pSmall.1, qSmall.1] :=
    (hψ BigH pSmall.1 qSmall.1).mpr big_meet_witness
  have hSmall : ψ.Realize ![pSmall, qSmall] :=
    (realize_smallEmb hqf pSmall qSmall).mp hBig
  exact small_no_meet_witness ((hψ SmallH pSmall qSmall).mp hSmall)

end OMA.S_mo_375150_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375150.main) := by
  rintro ⟨hp, hm⟩
  exact (⟨OMA.S_mo_375150_Proof.not_canEliminatePair hp,
    OMA.S_mo_375150_Proof.not_canEliminateMeet hm⟩ : False ∧ False).1
