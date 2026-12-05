import OMAStatements.S_mo_290942

/-!
# Proof of MathOverflow 290942: Homotopies between faces of the standard simplex

For `i < j` in `Fin (m + 2)`:
- Pointwise on `Fin (m + 1)`, `j.succAbove x ≤ i.succAbove x`, with strict inequality at `x = ⟨i.val, _⟩`.
- By naturality along vertex inclusions `⦋0⦌ ⟶ ⦋k⦌`, any morphism
  `h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1]` is uniquely determined on each `k`-simplex
  `z = (z.1, z.2)` at vertex `t` by `(SSet.ι₀ ≫ h)` when `z.2 t = 0` and `(SSet.ι₁ ≫ h)` when
  `z.2 t = 1`.
- Evaluating at the `1`-simplex `(const x, edge 0 1)` with `x = ⟨i.val, _⟩` rules out a homotopy
  from `δ i` to `δ j` since `i.succAbove x = i + 1 > i = j.succAbove x`.
- Conversely, `z ↦ (fun t => if z.2 t = 0 then j.succAbove (z.1 t) else i.succAbove (z.1 t))`
  defines the unique homotopy from `δ j` to `δ i`, and is surjective on `k`-simplices for every `k`.
-/

universe u

namespace OMA.P_mo_290942

open CategoryTheory MonoidalCategory Simplicial Opposite

private lemma succAbove_le_succAbove_of_lt {m : ℕ} {i j : Fin (m + 2)} (hij : i < j)
    (x : Fin (m + 1)) : j.succAbove x ≤ i.succAbove x := by
  change (j.succAbove x).val ≤ (i.succAbove x).val
  have hlt : i.val < j.val := hij
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  · simp
  · simp
  · simp [Fin.lt_def] at h1 h2; omega
  · simp

private lemma vertex_eval_eq_zero {m k : ℕ}
    (h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1])
    (a : Fin (m + 2)) (h0 : SSet.ι₀ ≫ h = SSet.stdSimplex.δ a)
    (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋k⦌) (t : Fin (k + 1)) (hzt : z.2 t = 0) :
    (h.app (op ⦋k⦌) z) t = a.succAbove (z.1 t) := by
  let pt : ⦋0⦌ ⟶ ⦋k⦌ := SimplexCategory.const ⦋0⦌ ⦋k⦌ t
  have hnat := ConcreteCategory.congr_hom (h.naturality pt.op) z
  have hmap : ((Δ[m] ⊗ Δ[1] : SSet.{u}).map pt.op z) =
      SSet.ι₀.app (op ⦋0⦌) (SSet.stdSimplex.const m (z.1 t) (op ⦋0⦌)) := by
    apply Prod.ext
    · apply SSet.stdSimplex.ext; intro s; fin_cases s; rfl
    · apply SSet.stdSimplex.ext; intro s; fin_cases s; exact hzt
  have hlhs : (h.app (op ⦋0⦌) (((Δ[m] ⊗ Δ[1] : SSet.{u}).map pt.op) z)) 0 =
      a.succAbove (z.1 t) := by
    rw [hmap]
    change ((SSet.ι₀ ≫ h).app (op ⦋0⦌) (SSet.stdSimplex.const m (z.1 t) (op ⦋0⦌))) 0 = _
    rw [h0]
    rfl
  have hrhs : ((Δ[m + 1] : SSet.{u}).map pt.op (h.app (op ⦋k⦌) z)) 0 = (h.app (op ⦋k⦌) z) t := rfl
  have heq : (h.app (op ⦋0⦌) (((Δ[m] ⊗ Δ[1] : SSet.{u}).map pt.op) z)) 0 =
      ((Δ[m + 1] : SSet.{u}).map pt.op (h.app (op ⦋k⦌) z)) 0 :=
    congrArg (fun x => x 0) hnat
  rw [← hrhs, ← heq, hlhs]

private lemma vertex_eval_eq_one {m k : ℕ}
    (h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1])
    (a : Fin (m + 2)) (h1 : SSet.ι₁ ≫ h = SSet.stdSimplex.δ a)
    (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋k⦌) (t : Fin (k + 1)) (hzt : z.2 t = 1) :
    (h.app (op ⦋k⦌) z) t = a.succAbove (z.1 t) := by
  let pt : ⦋0⦌ ⟶ ⦋k⦌ := SimplexCategory.const ⦋0⦌ ⦋k⦌ t
  have hnat := ConcreteCategory.congr_hom (h.naturality pt.op) z
  have hmap : ((Δ[m] ⊗ Δ[1] : SSet.{u}).map pt.op z) =
      SSet.ι₁.app (op ⦋0⦌) (SSet.stdSimplex.const m (z.1 t) (op ⦋0⦌)) := by
    apply Prod.ext
    · apply SSet.stdSimplex.ext; intro s; fin_cases s; rfl
    · apply SSet.stdSimplex.ext; intro s; fin_cases s; exact hzt
  have hlhs : (h.app (op ⦋0⦌) (((Δ[m] ⊗ Δ[1] : SSet.{u}).map pt.op) z)) 0 =
      a.succAbove (z.1 t) := by
    rw [hmap]
    change ((SSet.ι₁ ≫ h).app (op ⦋0⦌) (SSet.stdSimplex.const m (z.1 t) (op ⦋0⦌))) 0 = _
    rw [h1]
    rfl
  have hrhs : ((Δ[m + 1] : SSet.{u}).map pt.op (h.app (op ⦋k⦌) z)) 0 = (h.app (op ⦋k⦌) z) t := rfl
  have heq : (h.app (op ⦋0⦌) (((Δ[m] ⊗ Δ[1] : SSet.{u}).map pt.op) z)) 0 =
      ((Δ[m + 1] : SSet.{u}).map pt.op (h.app (op ⦋k⦌) z)) 0 :=
    congrArg (fun x => x 0) hnat
  rw [← hrhs, ← heq, hlhs]

private def canonicalHom {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) :
    (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1] where
  app := fun k => TypeCat.ofHom fun (z : (Δ[m] ⊗ Δ[1] : SSet.{u}).obj k) =>
    SSet.stdSimplex.objMk (n := ⦋m + 1⦌) (m := k)
      ⟨fun t =>
        let z1 : (Δ[m] : SSet.{u}) _⦋k.unop.len⦌ := z.1
        let z2 : (Δ[1] : SSet.{u}) _⦋k.unop.len⦌ := z.2
        if z2 t = 0 then j.succAbove (z1 t) else i.succAbove (z1 t), by
        intro t₁ t₂ ht
        let z1 : (Δ[m] : SSet.{u}) _⦋k.unop.len⦌ := z.1
        let z2 : (Δ[1] : SSet.{u}) _⦋k.unop.len⦌ := z.2
        have h1 : z1 t₁ ≤ z1 t₂ := SSet.stdSimplex.monotone_apply z1 ht
        have h2 : z2 t₁ ≤ z2 t₂ := SSet.stdSimplex.monotone_apply z2 ht
        change (if z2 t₁ = 0 then j.succAbove (z1 t₁) else i.succAbove (z1 t₁)) ≤
          (if z2 t₂ = 0 then j.succAbove (z1 t₂) else i.succAbove (z1 t₂))
        by_cases hz1 : z2 t₁ = 0 <;> by_cases hz2 : z2 t₂ = 0
        · simp only [hz1, hz2, ↓reduceIte]
          exact j.succAboveOrderEmb.monotone h1
        · simp only [hz1, hz2, ↓reduceIte]
          exact (j.succAboveOrderEmb.monotone h1).trans (succAbove_le_succAbove_of_lt hij (z1 t₂))
        · exfalso
          have hval : (z2 t₁).val ≤ (z2 t₂).val := h2
          have hne : (z2 t₁).val ≠ 0 := fun h0 => hz1 (Fin.ext h0)
          have h0 : (z2 t₂).val = 0 := congrArg Fin.val hz2
          omega
        · simp only [hz1, hz2, ↓reduceIte]
          exact i.succAboveOrderEmb.monotone h1⟩
  naturality := fun _ _ _ => by
    apply ConcreteCategory.hom_ext
    intro z
    apply SSet.stdSimplex.ext
    intro t
    rfl

private lemma canonicalHom_ι₀ {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) :
    SSet.ι₀ ≫ canonicalHom.{u} hij = SSet.stdSimplex.δ j := by
  apply NatTrans.ext
  funext ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro t
  change (if (SSet.ι₀.app (op ⦋k⦌) x).2 t = 0 then j.succAbove ((SSet.ι₀.app (op ⦋k⦌) x).1 t)
      else i.succAbove ((SSet.ι₀.app (op ⦋k⦌) x).1 t)) = j.succAbove (x t)
  simp

private lemma canonicalHom_ι₁ {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) :
    SSet.ι₁ ≫ canonicalHom.{u} hij = SSet.stdSimplex.δ i := by
  apply NatTrans.ext
  funext ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.stdSimplex.ext
  intro t
  change (if (SSet.ι₁.app (op ⦋k⦌) x).2 t = 0 then j.succAbove ((SSet.ι₁.app (op ⦋k⦌) x).1 t)
      else i.succAbove ((SSet.ι₁.app (op ⦋k⦌) x).1 t)) = i.succAbove (x t)
  simp

private lemma eq_canonicalHom {m : ℕ} {i j : Fin (m + 2)} (hij : i < j)
    (h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1])
    (h0 : SSet.ι₀ ≫ h = SSet.stdSimplex.δ j)
    (h1 : SSet.ι₁ ≫ h = SSet.stdSimplex.δ i) :
    h = canonicalHom.{u} hij := by
  apply NatTrans.ext
  funext ⟨⟨k⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.stdSimplex.ext
  intro t
  change (h.app (op ⦋k⦌) z) t =
    if z.2 t = 0 then j.succAbove (z.1 t) else i.succAbove (z.1 t)
  by_cases hz : z.2 t = 0
  · simp only [hz, ↓reduceIte]
    exact vertex_eval_eq_zero h j h0 z t hz
  · have hz1 : z.2 t = 1 := by
      apply Fin.ext
      have hlt : (z.2 t).val < 2 := (z.2 t).isLt
      have hne : (z.2 t).val ≠ 0 := fun h0 => hz (Fin.ext h0)
      change (z.2 t).val = 1
      omega
    simp only [hz, ↓reduceIte]
    exact vertex_eval_eq_one h i h1 z t hz1

private lemma canonicalHom_surjective {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) (k : ℕ) :
    Function.Surjective ((canonicalHom.{u} hij).app (op ⦋k⦌)) := by
  intro u
  have hij' : i.val < j.val := hij
  let f : (Δ[m] : SSet.{u}) _⦋k⦌ :=
    SSet.stdSimplex.objMk (n := ⦋m⦌) (m := op ⦋k⦌)
      ⟨fun t => if hle : (u t).val ≤ i.val then
          ⟨(u t).val, by change (u t).val < m + 1; omega⟩
        else
          ⟨(u t).val - 1, by change (u t).val - 1 < m + 1; have := (u t).isLt; omega⟩, by
        intro t₁ t₂ ht
        have hu : (u t₁).val ≤ (u t₂).val := SSet.stdSimplex.monotone_apply u ht
        change (if hle : (u t₁).val ≤ i.val then (⟨(u t₁).val, _⟩ : Fin (m + 1)) else _).val ≤
          (if hle : (u t₂).val ≤ i.val then (⟨(u t₂).val, _⟩ : Fin (m + 1)) else _).val
        split_ifs <;> dsimp only <;> omega⟩
  let g : (Δ[1] : SSet.{u}) _⦋k⦌ :=
    SSet.stdSimplex.objMk (n := ⦋1⦌) (m := op ⦋k⦌)
      ⟨fun t => if (u t).val ≤ i.val then (0 : Fin 2) else (1 : Fin 2), by
        intro t₁ t₂ ht
        have hu : (u t₁).val ≤ (u t₂).val := SSet.stdSimplex.monotone_apply u ht
        dsimp only
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exact by decide
        · omega
        · exact le_rfl⟩
  refine ⟨(f, g), ?_⟩
  apply SSet.stdSimplex.ext
  intro t
  change (if g t = 0 then j.succAbove (f t) else i.succAbove (f t)) = u t
  apply Fin.ext
  by_cases hle : u t ≤ i
  · have hle' : (u t).val ≤ i.val := hle
    have hg : g t = 0 := by simp [g, hle]
    have hf : (f t).val = (u t).val := by simp [f, hle]
    rw [if_pos hg]
    unfold Fin.succAbove
    have hlt : (f t).castSucc < j := by
      change (f t).val < j.val; omega
    simp [hlt, hf]
  · have hgt' : i.val < (u t).val := lt_of_not_ge hle
    have hg : g t ≠ 0 := by simp [g, hle]
    have hf : (f t).val = (u t).val - 1 := by simp [f, hle]
    rw [if_neg hg]
    unfold Fin.succAbove
    have hnlt : ¬ (f t).castSucc < i := by
      change ¬ (f t).val < i.val; omega
    simp [hnlt, hf]
    omega

private lemma no_forward_hom {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) :
    ¬ ∃ h : (Δ[m] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[m + 1],
      SSet.ι₀ ≫ h = SSet.stdSimplex.δ i ∧ SSet.ι₁ ≫ h = SSet.stdSimplex.δ j := by
  rintro ⟨h, h0, h1⟩
  have hij' : i.val < j.val := hij
  let x : Fin (m + 1) := ⟨i.val, by omega⟩
  let z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
    (SSet.stdSimplex.const m x (op ⦋1⦌), SSet.stdSimplex.edge 1 0 1 (by decide))
  have hz0 : z.2 0 = 0 := rfl
  have hz1 : z.2 1 = 1 := rfl
  have hev0 : (h.app (op ⦋1⦌) z) 0 = i.succAbove x :=
    vertex_eval_eq_zero h i h0 z 0 hz0
  have hev1 : (h.app (op ⦋1⦌) z) 1 = j.succAbove x :=
    vertex_eval_eq_one h j h1 z 1 hz1
  have hmono : (h.app (op ⦋1⦌) z) 0 ≤ (h.app (op ⦋1⦌) z) 1 :=
    SSet.stdSimplex.monotone_apply (h.app (op ⦋1⦌) z) (by decide : (0 : Fin 2) ≤ 1)
  rw [hev0, hev1] at hmono
  have hval : (i.succAbove x).val ≤ (j.succAbove x).val := hmono
  have hi_val : (i.succAbove x).val = i.val + 1 := by
    unfold Fin.succAbove
    simp [x]
  have hj_val : (j.succAbove x).val = i.val := by
    unfold Fin.succAbove
    simp [x, hij]
  omega

private lemma main_proof : type_of% @OMA.S_mo_290942.main.{u} := by
  intro m i j hij
  refine ⟨no_forward_hom.{u} hij, ?_, ?_⟩
  · exact ⟨canonicalHom.{u} hij, ⟨canonicalHom_ι₀.{u} hij, canonicalHom_ι₁.{u} hij⟩,
      fun h ⟨h0, h1⟩ => eq_canonicalHom.{u} hij h h0 h1⟩
  · intro h h0 h1 k
    rw [eq_canonicalHom.{u} hij h h0 h1]
    exact canonicalHom_surjective.{u} hij k

end OMA.P_mo_290942

theorem OMA.solution : type_of% @OMA.S_mo_290942.main :=
  OMA.P_mo_290942.main_proof
