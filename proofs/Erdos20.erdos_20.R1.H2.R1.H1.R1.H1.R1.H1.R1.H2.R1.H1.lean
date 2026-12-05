import OMAReductions.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Proof of `Erdos20.erdos_20.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1`

Proves the single-network 2D crossing wire-length lower bound `4 * m ≤ ∑ e, width e * dist`:
1. Any cut `S ⊆ Fin nv` separating `{(0, false), (1, b)}` from `{(0, true), (1, !b)}` factors
   the `2^(2m) × 2^(2m)` identity matrix through `ℂ^(2^W_cut)`, forcing `2 * m ≤ W_cut` by
   `LinearMap.finrank_le_finrank_of_injective`.
2. Finite breakpoint induction over `Finset ℝ` integrates the pointwise cut bound `2 * m` across
   `[-1, 1]` for both diagonal coordinates `φ₁(p) = p 0 + p 1` and `φ₂(p) = p 0 - p 1`, giving
   `4 * m ≤ ∑ e, width e * |φ_i(src e) - φ_i(dst e)|`.
3. Adding both diagonal inequalities and using `|dx + dy| + |dx - dy| ≤ 2 * √(dx^2 + dy^2)`
   yields `8 * m ≤ 2 * ∑ e, width e * dist (pos (src e)) (pos (dst e))`.
-/

namespace OMA.Erdos20SingleNetH1

open scoped Classical

private lemma card_le_of_identity_factor {α β : Type} [Fintype α] [Fintype β]
    (A : α → β → ℂ) (B : β → α → ℂ)
    (hAB : ∀ x y : α, ∑ z : β, A x z * B z y = if x = y then 1 else 0) :
    Fintype.card α ≤ Fintype.card β := by
  let L : (α → ℂ) →ₗ[ℂ] (β → ℂ) :=
    { toFun := fun f z => ∑ x : α, f x * A x z
      map_add' := fun f g => by
        funext z
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext z
        simp [Finset.mul_sum, mul_assoc] }
  let R : (β → ℂ) →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun g y => ∑ z : β, g z * B z y
      map_add' := fun f g => by
        funext y
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext y
        simp [Finset.mul_sum, mul_assoc] }
  have hRL : Function.LeftInverse R L := by
    intro f
    funext y
    change ∑ z : β, (∑ x : α, f x * A x z) * B z y = f y
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hAB]
    simp
  have hfin := LinearMap.finrank_le_finrank_of_injective hRL.injective
  rwa [Module.finrank_pi, Module.finrank_pi] at hfin

private lemma cut_width_ge {m nv ne : ℕ} (src dst : Fin ne → Fin nv) (width : Fin ne → ℕ)
    (attach : Fin 2 × Bool → Fin nv)
    (tbl : ∀ v : Fin nv,
      (∀ e : {e : Fin ne // src e = v ∨ dst e = v}, Fin (width e.1) → Bool) →
      ({p : Fin 2 × Bool // attach p = v} → Fin m → Bool) → ℂ)
    (hten : ∀ x : Fin 2 × Bool → Fin m → Bool,
      (if ∀ i : Fin 2, x (i, false) = x (i, true) then (1 : ℂ) else 0) =
        ∑ z : ∀ e : Fin ne, Fin (width e) → Bool,
          ∏ v : Fin nv, tbl v (fun e => z e.1) (fun p => x p.1))
    (S : Finset (Fin nv)) (flip : Fin 2 → Bool)
    (hS_in : ∀ i : Fin 2, attach (i, flip i) ∈ S)
    (hS_out : ∀ i : Fin 2, attach (i, !(flip i)) ∉ S) :
    2 * m ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin ne =>
      (src e ∈ S ∧ dst e ∉ S) ∨ (src e ∉ S ∧ dst e ∈ S)), width e := by
  let isCut : Fin ne → Prop := fun e => (src e ∈ S ∧ dst e ∉ S) ∨ (src e ∉ S ∧ dst e ∈ S)
  let Ecut := {e : Fin ne // isCut e}
  let Ein := {e : Fin ne // src e ∈ S ∧ dst e ∈ S}
  let Eout := {e : Fin ne // src e ∉ S ∧ dst e ∉ S}
  let Zc := ∀ e : Ecut, Fin (width e.1) → Bool
  let Zi := ∀ e : Ein, Fin (width e.1) → Bool
  let Zo := ∀ e : Eout, Fin (width e.1) → Bool
  let combine (zc : Zc) (zi : Zi) (zo : Zo) : ∀ e : Fin ne, Fin (width e) → Bool := fun e =>
    if h1 : isCut e then zc ⟨e, h1⟩
    else if h2 : src e ∈ S ∧ dst e ∈ S then zi ⟨e, h2⟩
    else zo ⟨e, by
      constructor
      · intro hs
        by_cases hd : dst e ∈ S
        · exact h2 ⟨hs, hd⟩
        · exact h1 (Or.inl ⟨hs, hd⟩)
      · intro hd
        by_cases hs : src e ∈ S
        · exact h2 ⟨hs, hd⟩
        · exact h1 (Or.inr ⟨hs, hd⟩)⟩
  let eEquiv : (∀ e : Fin ne, Fin (width e) → Bool) ≃ Zc × Zi × Zo :=
    { toFun := fun z => (fun e => z e.1, fun e => z e.1, fun e => z e.1)
      invFun := fun ⟨zc, zi, zo⟩ => combine zc zi zo
      left_inv := fun z => by
        funext e
        dsimp only [combine]
        split_ifs <;> rfl
      right_inv := fun ⟨zc, zi, zo⟩ => by
        refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_) (funext fun e => ?_))
        · dsimp only [combine]; rw [dif_pos e.2]
        · dsimp only [combine]
          have hnc : ¬ isCut e.1 := by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [exact h e.2.2; exact h e.2.1]
          rw [dif_neg hnc, dif_pos e.2]
        · dsimp only [combine]
          have hnc : ¬ isCut e.1 := by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> [exact e.2.1 h; exact e.2.2 h]
          have hni : ¬ (src e.1 ∈ S ∧ dst e.1 ∈ S) := fun h => e.2.1 h.1
          rw [dif_neg hnc, dif_neg hni] }
  let pairInput (x y : Fin 2 → Fin m → Bool) : Fin 2 × Bool → Fin m → Bool := fun p =>
    if p.2 = flip p.1 then x p.1 else y p.1
  have hpair_eq : ∀ x y : Fin 2 → Fin m → Bool,
      (∀ i : Fin 2, pairInput x y (i, false) = pairInput x y (i, true)) ↔ x = y := by
    intro x y
    constructor
    · intro h
      funext i
      have hi := h i
      dsimp only [pairInput] at hi
      cases hf : flip i <;> simp [hf] at hi
      · exact hi
      · exact hi.symm
    · rintro rfl i
      dsimp only [pairInput]
      cases flip i <;> rfl
  let zIn (zc : Zc) (zi : Zi) (v : Fin nv) (hv : v ∈ S)
      (e : {e : Fin ne // src e = v ∨ dst e = v}) : Fin (width e.1) → Bool :=
    if h1 : isCut e.1 then zc ⟨e.1, h1⟩
    else zi ⟨e.1, by
      rcases e.2 with hs | hd
      · refine ⟨by rwa [hs], ?_⟩
        by_contra hnd
        exact h1 (Or.inl ⟨by rwa [hs], hnd⟩)
      · refine ⟨?_, by rwa [hd]⟩
        by_contra hns
        exact h1 (Or.inr ⟨hns, by rwa [hd]⟩)⟩
  let zOut (zc : Zc) (zo : Zo) (v : Fin nv) (hv : v ∉ S)
      (e : {e : Fin ne // src e = v ∨ dst e = v}) : Fin (width e.1) → Bool :=
    if h1 : isCut e.1 then zc ⟨e.1, h1⟩
    else zo ⟨e.1, by
      rcases e.2 with hs | hd
      · refine ⟨by rwa [hs], ?_⟩
        by_contra hdd
        exact h1 (Or.inr ⟨by rwa [hs], hdd⟩)
      · refine ⟨?_, by rwa [hd]⟩
        by_contra hss
        exact h1 (Or.inl ⟨hss, by rwa [hd]⟩)⟩
  let A (x : Fin 2 → Fin m → Bool) (zc : Zc) : ℂ :=
    ∑ zi : Zi, ∏ v ∈ S.attach, tbl v.1 (zIn zc zi v.1 v.2) (fun p => x p.1.1)
  let B (zc : Zc) (y : Fin 2 → Fin m → Bool) : ℂ :=
    ∑ zo : Zo, ∏ v ∈ Sᶜ.attach, tbl v.1 (zOut zc zo v.1 (Finset.mem_compl.mp v.2)) (fun p => y p.1.1)
  have hAB : ∀ x y : Fin 2 → Fin m → Bool,
      ∑ zc : Zc, A x zc * B zc y = if x = y then 1 else 0 := by
    intro x y
    have hlhs := hten (pairInput x y)
    have hiff := hpair_eq x y
    rw [show (if ∀ i : Fin 2, pairInput x y (i, false) = pairInput x y (i, true) then (1 : ℂ) else 0) =
      (if x = y then (1 : ℂ) else 0) by simp [hiff]] at hlhs
    rw [hlhs]
    rw [Fintype.sum_equiv eEquiv _
      (fun t => ∏ v : Fin nv, tbl v (fun e => combine t.1 t.2.1 t.2.2 e.1)
        (fun p => pairInput x y p.1))
      (fun z => by
        have hz : combine (eEquiv z).1 (eEquiv z).2.1 (eEquiv z).2.2 = z := eEquiv.left_inv z
        simp only [hz])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun zc _ => ?_
    rw [Fintype.sum_prod_type]
    have hprod_split : ∀ (zi : Zi) (zo : Zo),
        (∏ v : Fin nv, tbl v (fun e => combine zc zi zo e.1) (fun p => pairInput x y p.1)) =
        (∏ v ∈ S.attach, tbl v.1 (zIn zc zi v.1 v.2) (fun p => x p.1.1)) *
        (∏ v ∈ Sᶜ.attach, tbl v.1 (zOut zc zo v.1 (Finset.mem_compl.mp v.2)) (fun p => y p.1.1)) := by
      intro zi zo
      rw [← Finset.prod_mul_prod_compl S]
      congr 1
      · rw [← Finset.prod_attach S]
        refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ => ?_
        refine congr (congrArg (tbl v) ?_) ?_
        · funext e
          dsimp only [combine, zIn]
          by_cases h1 : isCut e.1
          · rw [dif_pos h1, dif_pos h1]
          · rw [dif_neg h1, dif_neg h1]
            have h2 : src e.1 ∈ S ∧ dst e.1 ∈ S := by
              rcases e.2 with hs | hd
              · refine ⟨by rwa [hs], ?_⟩
                by_contra hnd; exact h1 (Or.inl ⟨by rwa [hs], hnd⟩)
              · refine ⟨?_, by rwa [hd]⟩
                by_contra hns; exact h1 (Or.inr ⟨hns, by rwa [hd]⟩)
            rw [dif_pos h2]
        · funext ⟨⟨i, b⟩, hp⟩
          dsimp only [pairInput]
          have hb : b = flip i := by
            by_contra hne
            have hbang : b = !(flip i) := by cases b <;> cases hf : flip i <;> simp_all
            rw [hbang] at hp
            exact hS_out i (by rwa [hp])
          rw [if_pos hb]
      · rw [← Finset.prod_attach Sᶜ]
        refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ => ?_
        have hvn : v ∉ S := Finset.mem_compl.mp hv
        refine congr (congrArg (tbl v) ?_) ?_
        · funext e
          dsimp only [combine, zOut]
          by_cases h1 : isCut e.1
          · rw [dif_pos h1, dif_pos h1]
          · rw [dif_neg h1, dif_neg h1]
            have h2 : ¬ (src e.1 ∈ S ∧ dst e.1 ∈ S) := by
              rintro ⟨hs_in, hd_in⟩
              rcases e.2 with hs | hd
              · rw [hs] at hs_in; exact hvn hs_in
              · rw [hd] at hd_in; exact hvn hd_in
            rw [dif_neg h2]
        · funext ⟨⟨i, b⟩, hp⟩
          dsimp only [pairInput]
          have hb : b ≠ flip i := by
            intro heq
            rw [heq] at hp
            have h := hS_in i
            rw [hp] at h
            exact hvn h
          rw [if_neg hb]
    simp_rw [hprod_split, ← Finset.mul_sum, ← Finset.sum_mul]
    rfl
  have hcard := card_le_of_identity_factor A B (fun x y => by convert hAB x y)
  have hcardL : Fintype.card (Fin 2 → Fin m → Bool) = 2 ^ (2 * m) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, mul_comm]
  have hcardR : Fintype.card Zc =
      2 ^ ∑ e ∈ Finset.univ.filter isCut, width e := by
    dsimp only [Zc]
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    exact (Finset.sum_subtype (Finset.univ.filter isCut) (by simp) width).symm
  rw [hcardL, hcardR] at hcard
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hcard

private lemma interval_cut_sum {nv ne : ℕ} (w : Fin ne → ℝ) (hw : ∀ e, 0 ≤ w e)
    (f : Fin nv → ℝ) (src dst : Fin ne → Fin nv) (C : ℝ)
    (hcut : ∀ t : ℝ, -1 < t → t < 1 →
      C ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin ne =>
        (t < f (src e) ∧ ¬ t < f (dst e)) ∨ (¬ t < f (src e) ∧ t < f (dst e))), w e) :
    ∀ (B : Finset ℝ) (a b : ℝ), -1 ≤ a → a ≤ b → b ≤ 1 →
      (∀ v : Fin nv, a < f v → f v < b → f v ∈ B) →
      C * (b - a) ≤ ∑ e : Fin ne, w e *
        (max a (min b (max (f (src e)) (f (dst e)))) -
         max a (min b (min (f (src e)) (f (dst e))))) := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro a b ha hab hb hB
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · let t := (a + b) / 2
      have ht1 : -1 < t := by dsimp [t]; linarith
      have ht2 : t < 1 := by dsimp [t]; linarith
      have hct := hcut t ht1 ht2
      have hba : 0 < b - a := by linarith
      have hno : ∀ v : Fin nv, f v ≤ a ∨ b ≤ f v := by
        intro v
        by_contra h
        push Not at h
        exact Finset.notMem_empty _ (hB v h.1 h.2)
      calc C * (b - a)
          ≤ (∑ e ∈ Finset.univ.filter (fun e : Fin ne =>
              (t < f (src e) ∧ ¬ t < f (dst e)) ∨ (¬ t < f (src e) ∧ t < f (dst e))), w e) *
              (b - a) := mul_le_mul_of_nonneg_right hct hba.le
        _ = ∑ e ∈ Finset.univ.filter (fun e : Fin ne =>
              (t < f (src e) ∧ ¬ t < f (dst e)) ∨ (¬ t < f (src e) ∧ t < f (dst e))),
              w e * (b - a) := Finset.sum_mul ..
        _ ≤ ∑ e : Fin ne, w e *
              (max a (min b (max (f (src e)) (f (dst e)))) -
               max a (min b (min (f (src e)) (f (dst e))))) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun e _ => ?_
            split_ifs with hcross
            · rcases hno (src e) with hs | hs <;> rcases hno (dst e) with hd | hd
              · exfalso
                rcases hcross with ⟨h, _⟩ | ⟨_, h⟩ <;> dsimp [t] at h <;> linarith
              · have hmax : max (f (src e)) (f (dst e)) = f (dst e) := max_eq_right (by linarith)
                have hmin : min (f (src e)) (f (dst e)) = f (src e) := min_eq_left (by linarith)
                rw [hmax, hmin, min_eq_left hd, max_eq_right hab,
                  min_eq_right (le_trans hs hab), max_eq_left hs]
              · have hmax : max (f (src e)) (f (dst e)) = f (src e) := max_eq_left (by linarith)
                have hmin : min (f (src e)) (f (dst e)) = f (dst e) := min_eq_right (by linarith)
                rw [hmax, hmin, min_eq_left hs, max_eq_right hab,
                  min_eq_right (le_trans hd hab), max_eq_left hd]
              · exfalso
                rcases hcross with ⟨_, h⟩ | ⟨h, _⟩ <;> dsimp [t] at h <;> linarith
            · refine mul_nonneg (hw e) ?_
              have hle : min (f (src e)) (f (dst e)) ≤ max (f (src e)) (f (dst e)) :=
                le_trans (min_le_left _ _) (le_max_left _ _)
              have hle' : max a (min b (min (f (src e)) (f (dst e)))) ≤
                  max a (min b (max (f (src e)) (f (dst e)))) :=
                max_le_max_left a (min_le_min_left b hle)
              linarith
  | insert c B hc ih =>
    intro a b ha hab hb hB
    by_cases hcb : a < c ∧ c < b
    · have h1 := ih a c ha hcb.1.le (le_trans hcb.2.le hb) fun v hv1 hv2 => by
        have hm := hB v hv1 (lt_trans hv2 hcb.2)
        rcases Finset.mem_insert.mp hm with heq | hm'
        · linarith
        · exact hm'
      have h2 := ih c b (le_trans ha hcb.1.le) hcb.2.le hb fun v hv1 hv2 => by
        have hm := hB v (lt_trans hcb.1 hv1) hv2
        rcases Finset.mem_insert.mp hm with heq | hm'
        · linarith
        · exact hm'
      have hadd : C * (b - a) = C * (c - a) + C * (b - c) := by ring
      rw [hadd]
      refine (add_le_add h1 h2).trans_eq ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← mul_add]
      congr 1
      set p := min (f (src e)) (f (dst e))
      set q := max (f (src e)) (f (dst e))
      have hpq : p ≤ q := le_trans (min_le_left _ _) (le_max_left _ _)
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · refine ih a b ha hab hb fun v hv1 hv2 => ?_
      have hm := hB v hv1 hv2
      rcases Finset.mem_insert.mp hm with heq | hm'
      · exfalso; exact hcb ⟨heq ▸ hv1, heq ▸ hv2⟩
      · exact hm'

private lemma abs_sum_add_sub_le_two_dist (u v : EuclideanSpace ℝ (Fin 2)) :
    |(u 0 + u 1) - (v 0 + v 1)| + |(u 0 - u 1) - (v 0 - v 1)| ≤ 2 * dist u v := by
  have hsq : (|(u 0 + u 1) - (v 0 + v 1)| + |(u 0 - u 1) - (v 0 - v 1)|) ^ 2 ≤
      (2 * dist u v) ^ 2 := by
    have hdist : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp [Real.dist_eq, sq_abs]
    have h4 : (2 * dist u v) ^ 2 = 4 * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
      rw [mul_pow, hdist]; ring
    rw [h4]
    set dx := u 0 - v 0
    set dy := u 1 - v 1
    have e1 : (u 0 + u 1) - (v 0 + v 1) = dx + dy := by dsimp [dx, dy]; ring
    have e2 : (u 0 - u 1) - (v 0 - v 1) = dx - dy := by dsimp [dx, dy]; ring
    rw [e1, e2]
    rcases le_or_gt 0 (dx + dy) with h1 | h1 <;> rcases le_or_gt 0 (dx - dy) with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]; nlinarith [sq_nonneg dy]
    · rw [abs_of_nonneg h1, abs_of_neg h2]; nlinarith [sq_nonneg dx]
    · rw [abs_of_neg h1, abs_of_nonneg h2]; nlinarith [sq_nonneg dx]
    · rw [abs_of_neg h1, abs_of_neg h2]; nlinarith [sq_nonneg dy]
  have hnn1 : 0 ≤ |(u 0 + u 1) - (v 0 + v 1)| + |(u 0 - u 1) - (v 0 - v 1)| := by positivity
  have hnn2 : 0 ≤ 2 * dist u v := by positivity
  nlinarith

end OMA.Erdos20SingleNetH1

open OMA.Erdos20SingleNetH1 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos20_erdos_20_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m nv ne src dst width attach pos tbl hatt hten
  let f1 : Fin nv → ℝ := fun v => pos v 0 + pos v 1
  let f2 : Fin nv → ℝ := fun v => pos v 0 - pos v 1
  have hbound : ∀ (f : Fin nv → ℝ) (flip : Fin 2 → Bool),
      (∀ i : Fin 2, f (attach (i, flip i)) = 1) →
      (∀ i : Fin 2, f (attach (i, !(flip i))) = -1) →
      4 * (m : ℝ) ≤ ∑ e : Fin ne, (width e : ℝ) * |f (src e) - f (dst e)| := by
    intro f flip h1 hm1
    have hcut : ∀ t : ℝ, -1 < t → t < 1 →
        (2 * (m : ℝ)) ≤ ∑ e ∈ Finset.univ.filter (fun e : Fin ne =>
          (t < f (src e) ∧ ¬ t < f (dst e)) ∨ (¬ t < f (src e) ∧ t < f (dst e))),
          (width e : ℝ) := by
      intro t ht1 ht2
      let S := Finset.univ.filter (fun v : Fin nv => t < f v)
      have hcutN := cut_width_ge src dst width attach tbl hten S flip
        (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [h1 i]; exact ht2⟩)
        (fun i => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hm1 i]
          linarith)
      have hfeq : Finset.univ.filter (fun e : Fin ne =>
            (src e ∈ S ∧ dst e ∉ S) ∨ (src e ∉ S ∧ dst e ∈ S)) =
          Finset.univ.filter (fun e : Fin ne =>
            (t < f (src e) ∧ ¬ t < f (dst e)) ∨ (¬ t < f (src e) ∧ t < f (dst e))) := by
        ext e
        simp [S]
      rw [hfeq] at hcutN
      exact_mod_cast hcutN
    have hint := interval_cut_sum (fun e => (width e : ℝ)) (fun e => Nat.cast_nonneg _)
      f src dst (2 * (m : ℝ)) hcut (Finset.univ.image f) (-1) 1 le_rfl (by norm_num) le_rfl
      (fun v _ _ => Finset.mem_image_of_mem f (Finset.mem_univ v))
    have h4m : 4 * (m : ℝ) = (2 * (m : ℝ)) * (1 - (-1)) := by ring
    rw [h4m]
    refine hint.trans (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    set u := f (src e)
    set v := f (dst e)
    rcases le_total u v with huv | hvu
    · rw [max_eq_right huv, min_eq_left huv, abs_of_nonpos (sub_nonpos.mpr huv)]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · rw [max_eq_left hvu, min_eq_right hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]
      simp only [max_def, min_def]
      split_ifs <;> linarith
  have hf1 : 4 * (m : ℝ) ≤ ∑ e : Fin ne, (width e : ℝ) * |f1 (src e) - f1 (dst e)| := by
    refine hbound f1 (fun _ => false) (fun i => ?_) (fun i => ?_)
    · fin_cases i <;> simp [f1, hatt]
    · fin_cases i <;> simp [f1, hatt]
  have hf2 : 4 * (m : ℝ) ≤ ∑ e : Fin ne, (width e : ℝ) * |f2 (src e) - f2 (dst e)| := by
    refine hbound f2 (fun i => decide (i = 1)) (fun i => ?_) (fun i => ?_)
    · fin_cases i <;> simp [f2, hatt]
    · fin_cases i <;> simp [f2, hatt]
  have hsum : 8 * (m : ℝ) ≤
      2 * ∑ e : Fin ne, (width e : ℝ) * dist (pos (src e)) (pos (dst e)) := by
    calc 8 * (m : ℝ)
        ≤ (∑ e : Fin ne, (width e : ℝ) * |f1 (src e) - f1 (dst e)|) +
          (∑ e : Fin ne, (width e : ℝ) * |f2 (src e) - f2 (dst e)|) := by linarith
      _ = ∑ e : Fin ne, (width e : ℝ) * (|f1 (src e) - f1 (dst e)| + |f2 (src e) - f2 (dst e)|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => by ring
      _ ≤ ∑ e : Fin ne, (width e : ℝ) * (2 * dist (pos (src e)) (pos (dst e))) :=
          Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (abs_sum_add_sub_le_two_dist _ _) (Nat.cast_nonneg _)
      _ = 2 * ∑ e : Fin ne, (width e : ℝ) * dist (pos (src e)) (pos (dst e)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by ring
  linarith
