import OMAReductions.R_Erdos595_erdos_595_R3
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.WellFounded

-- Reduction Erdos595.erdos_595.R3.H1.R2 of step Erdos595.erdos_595.R3.H1
-- Credit: @Cameron-Lyons
-- uses note #167374
-- uses note #167377
-- uses note #169811
-- uses note #169817
-- uses note #169822

/-!
# Palette-tree diagonalization and independent-apex reduction of Erdős 595

1. Proves that adding an independent set of apices over all induced triangle-free
   rims of a `K₄`-free host preserves `K₄`-freeness and turns full rim-blocking into
   a counterexample to countable triangle-free decomposition (`apex_extension`).
2. Proves Cartesian horizontal colour-erasure on induced triangle-free product
   rims (`cart_rim_triangle_free`, `cart_rim_transfer`) and arbitrary disjoint-union
   amalgamation of `K₄`-free hosts (`sigma_forces_join`).
3. Proves transfinite well-founded induction (`counter_tree`), diagonalization over
   all accessible `(Tree, Ban)` pairs (`palette_tree_diagonal`), and extraction of
   an infinite finitarily-blocked rim palette (`infinite_blocked_palette`).
-/

namespace OMA.R_Erdos595_erdos_595_R3_H1_R2

open SimpleGraph

/-- Every countable union of triangle-free graphs admits a symmetric `ℕ`-edge colouring
with no monochromatic triangle. -/
theorem countable_union_to_symm_colouring {V : Type} (G : SimpleGraph V)
    (hG : Erdos595.IsCountableUnionOfTriangleFree G) :
    ∃ c : V → V → ℕ, (∀ x y, c x y = c y x) ∧
      ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z) := by
  classical
  obtain ⟨H, hfree, heq⟩ := hG
  let f (e : Sym2 V) : ℕ := if h : ∃ n, e ∈ (H n).edgeSet then h.choose else 0
  refine ⟨fun x y => f s(x, y), fun x y => congrArg f Sym2.eq_swap, ?_⟩
  intro x y z hxy hxz hyz ⟨h1, h2⟩
  have mem_of {u v : V} (huv : G.Adj u v) : (H (f s(u, v))).Adj u v := by
    have hex : ∃ n, s(u, v) ∈ (H n).edgeSet := by
      rw [heq, SimpleGraph.iSup_adj] at huv
      obtain ⟨n, hn⟩ := huv
      exact ⟨n, hn⟩
    have hspec : s(u, v) ∈ (H (f s(u, v))).edgeSet := by
      simpa only [f, dif_pos hex] using hex.choose_spec
    exact hspec
  have e1 := mem_of hxy
  have e2 := mem_of hxz
  have e3 := mem_of hyz
  dsimp only at h1 h2
  rw [← h1] at e2
  rw [← h2] at e3
  exact hfree (f s(x, y)) {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e1, e2, e3⟩)

/-- Attaching an independent set of apices indexed by `ℕ` copies of every induced
triangle-free subset of a `K₄`-free graph preserves `K₄`-freeness and converts
unrestricted `ℕ`-spoke rim blocking into a witness against countable triangle-free cover. -/
theorem apex_extension {V : Type} (G : SimpleGraph V) (hG4 : G.CliqueFree 4)
    (hblock : ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
      (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
      ∃ R : Set V,
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) ∧
        ¬ ∃ d : V → ℕ, ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y)) :
    ∃ (W : Type) (_ : Infinite W) (J : SimpleGraph W),
      J.CliqueFree 4 ∧ ¬ Erdos595.IsCountableUnionOfTriangleFree J := by
  classical
  let Rim := {R : Set V // ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z}
  let r0 : Rim := ⟨∅, by simp⟩
  let W := V ⊕ (ℕ × Rim)
  have hInf : Infinite W :=
    Infinite.of_injective (fun n : ℕ => (Sum.inr (n, r0) : W)) (fun a b h => by cases h; rfl)
  let adj (u v : W) : Prop :=
    match u, v with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr p => x ∈ p.2.val
    | Sum.inr p, Sum.inl x => x ∈ p.2.val
    | Sum.inr _, Sum.inr _ => False
  let J : SimpleGraph W := {
    Adj := adj
    symm := ⟨fun u v h => by
      cases u <;> cases v
      · exact h.symm
      · exact h
      · exact h
      · exact h⟩
    loopless := ⟨fun u h => by
      cases u with
      | inl x => exact h.ne rfl
      | inr _ => exact h⟩ }
  refine ⟨W, hInf, J, ?_, ?_⟩
  · by_contra hbad
    obtain ⟨f⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained 4).mp hbad
    have hpair {i j : Fin 4} (hne : i ≠ j) : J.Adj (f i) (f j) := f.toHom.map_rel hne
    by_cases hex : ∃ i : Fin 4, ∃ p : ℕ × Rim, f i = Sum.inr p
    · obtain ⟨i₀, p, hi₀⟩ := hex
      let e := Fin.succAboveEmb i₀
      have hinl (k : Fin 3) : ∃ x : V, f (e k) = Sum.inl x ∧ x ∈ p.2.val := by
        have hne : e k ≠ i₀ := Fin.succAbove_ne i₀ k
        have hadj : J.Adj (f (e k)) (f i₀) := hpair hne
        rw [hi₀] at hadj
        cases hfk : f (e k) with
        | inl x =>
          rw [hfk] at hadj
          exact ⟨x, rfl, hadj⟩
        | inr q =>
          rw [hfk] at hadj
          exact False.elim hadj
      choose x hx hmem using hinl
      have gx {a b : Fin 3} (hab : a ≠ b) : G.Adj (x a) (x b) := by
        have hadj : J.Adj (f (e a)) (f (e b)) := hpair (e.injective.ne hab)
        rw [hx a, hx b] at hadj
        exact hadj
      exact p.2.property (x 0) (hmem 0) (x 1) (hmem 1) (x 2) (hmem 2)
        (gx (by decide)) (gx (by decide)) (gx (by decide))
    · have hall (i : Fin 4) : ∃ x : V, f i = Sum.inl x := by
        cases hfi : f i with
        | inl x => exact ⟨x, rfl⟩
        | inr p => exact False.elim (hex ⟨i, p, hfi⟩)
      choose g hg using hall
      have gg {i j : Fin 4} (hne : i ≠ j) : G.Adj (g i) (g j) := by
        have hadj := hpair hne
        rw [hg i, hg j] at hadj
        exact hadj
      apply ((SimpleGraph.not_cliqueFree_iff_top_isContained 4).mpr ?_) hG4
      exact ⟨⟨⟨g, fun h => gg h⟩, fun i j eq => by_contra fun ne => (gg ne).ne eq⟩⟩
  · intro hcov
    obtain ⟨c, hsym, htf⟩ := countable_union_to_symm_colouring J hcov
    let cV (x y : V) : ℕ := c (Sum.inl x) (Sum.inl y)
    have htfV : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
        ¬ (cV x y = cV x z ∧ cV x y = cV y z) :=
      fun x y z hxy hxz hyz => htf (Sum.inl x) (Sum.inl y) (Sum.inl z) hxy hxz hyz
    obtain ⟨R, hRtf, hRbad⟩ := hblock cV (fun x y => hsym (Sum.inl x) (Sum.inl y)) htfV
    let apex : W := Sum.inr (0, ⟨R, hRtf⟩)
    apply hRbad
    refine ⟨fun x => c (Sum.inl x) apex, ?_⟩
    intro x hx y hy hxy ⟨hx_eq, hy_eq⟩
    exact htf (Sum.inl x) (Sum.inl y) apex hxy hx hy ⟨hx_eq.symm, hy_eq.symm⟩

/-- In a Cartesian product of a triangle-free horizontal graph `U` with an induced
triangle-free subset `R` of `G`, the embedded product rim `I × R` is triangle-free. -/
theorem cart_rim_triangle_free {I A W : Type} (U : SimpleGraph I) (G : SimpleGraph A)
    (H : SimpleGraph W) (emb : I × A ↪ W) (hU3 : U.CliqueFree 3)
    (hprod : ∀ p q : I × A, H.Adj (emb p) (emb q) ↔
      (U.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ G.Adj p.2 q.2))
    (R : Set A) (hR : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    let R' : Set W := {w | ∃ u : I, ∃ x ∈ R, emb (u, x) = w}
    ∀ w₁ ∈ R', ∀ w₂ ∈ R', ∀ w₃ ∈ R', H.Adj w₁ w₂ → H.Adj w₁ w₃ → ¬ H.Adj w₂ w₃ := by
  classical
  intro R'
  rintro _ ⟨u₁, x₁, hx₁, rfl⟩ _ ⟨u₂, x₂, hx₂, rfl⟩ _ ⟨u₃, x₃, hx₃, rfl⟩ e12 e13 e23
  rw [hprod] at e12 e13 e23
  dsimp only at e12 e13 e23
  rcases e12 with ⟨hu12, hx12⟩ | ⟨hu12, hx12⟩ <;>
    rcases e13 with ⟨hu13, hx13⟩ | ⟨hu13, hx13⟩ <;>
    rcases e23 with ⟨hu23, hx23⟩ | ⟨hu23, hx23⟩
  · exact hU3 {u₁, u₂, u₃} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hu12, hu13, hu23⟩)
  · rw [← hx12, ← hx13] at hx23; exact hx23.ne rfl
  · rw [hx12, hx23] at hx13; exact hx13.ne rfl
  · rw [hu13, hu23] at hu12; exact hu12.ne rfl
  · rw [hx13, ← hx23] at hx12; exact hx12.ne rfl
  · rw [hu12, hu23] at hu13; exact hu13.ne rfl
  · rw [← hu12, ← hu13] at hu23; exact hu23.ne rfl
  · exact hR x₁ hx₁ x₂ hx₂ x₃ hx₃ hx12 hx13 hx23

/-- Horizontal colour-erasure on an embedded product rim: if shift edges `E` have colour `m`
and defeat `(A → ℕ)`-tags while vertical slices copy `old`, every palette `s` blocked on
`(G, old, R)` makes `insert m s` blocked on `(H, c, R')`. -/
theorem cart_rim_transfer {I A W : Type} (U : SimpleGraph I) (E : I → I → Prop)
    (G : SimpleGraph A) (H : SimpleGraph W) (c : W → W → ℕ) (old : A → A → ℕ) (m : ℕ)
    (emb : I × A ↪ W)
    (hEU : ∀ u v, E u v → U.Adj u v)
    (hhard : ∀ f : I → (A → ℕ), ∃ u v, E u v ∧ f u = f v)
    (hprod : ∀ p q : I × A, H.Adj (emb p) (emb q) ↔
      (U.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ G.Adj p.2 q.2))
    (hhoriz : ∀ u v : I, E u v → ∀ x : A, c (emb (u, x)) (emb (v, x)) = m)
    (hvert : ∀ u : I, ∀ x y : A, G.Adj x y → c (emb (u, x)) (emb (u, y)) = old x y)
    (R : Set A) (s : Finset ℕ)
    (hbad : ¬ ∃ d : A → ℕ, (∀ x ∈ R, d x ∈ s) ∧
      ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = old x y ∧ d y = old x y)) :
    let R' : Set W := {w | ∃ u : I, ∃ x ∈ R, emb (u, x) = w}
    ¬ ∃ d : W → ℕ, (∀ w ∈ R', d w ∈ insert m s) ∧
      ∀ w₁ ∈ R', ∀ w₂ ∈ R', H.Adj w₁ w₂ → ¬ (d w₁ = c w₁ w₂ ∧ d w₂ = c w₁ w₂) := by
  intro R' ⟨d, hmem, hsafe⟩
  obtain ⟨u, v, heuv, heq⟩ := hhard (fun i a => d (emb (i, a)))
  have huadj : U.Adj u v := hEU u v heuv
  have hnotm : ∀ x ∈ R, d (emb (u, x)) ≠ m := by
    intro x hx hdm
    have hw₁ : emb (u, x) ∈ R' := ⟨u, x, hx, rfl⟩
    have hw₂ : emb (v, x) ∈ R' := ⟨v, x, hx, rfl⟩
    have hadj : H.Adj (emb (u, x)) (emb (v, x)) := (hprod (u, x) (v, x)).mpr (Or.inl ⟨huadj, rfl⟩)
    have hdv : d (emb (v, x)) = m := (congrFun heq x).symm.trans hdm
    have hcm : c (emb (u, x)) (emb (v, x)) = m := hhoriz u v heuv x
    exact hsafe (emb (u, x)) hw₁ (emb (v, x)) hw₂ hadj ⟨hdm.trans hcm.symm, hdv.trans hcm.symm⟩
  apply hbad
  refine ⟨fun x => d (emb (u, x)), ?_, ?_⟩
  · intro x hx
    have hins : d (emb (u, x)) ∈ insert m s := hmem (emb (u, x)) ⟨u, x, hx, rfl⟩
    exact (Finset.mem_insert.mp hins).resolve_left (hnotm x hx)
  · intro x hx y hy hxy ⟨hdx, hdy⟩
    have hw₁ : emb (u, x) ∈ R' := ⟨u, x, hx, rfl⟩
    have hw₂ : emb (u, y) ∈ R' := ⟨u, y, hy, rfl⟩
    have hadj : H.Adj (emb (u, x)) (emb (u, y)) := (hprod (u, x) (u, y)).mpr (Or.inr ⟨rfl, hxy⟩)
    have hcv : c (emb (u, x)) (emb (u, y)) = old x y := hvert u x y hxy
    exact hsafe (emb (u, x)) hw₁ (emb (u, y)) hw₂ hadj ⟨hdx.trans hcv.symm, hdy.trans hcv.symm⟩

/-- Disjoint union of `K₄`-free hosts preserves `K₄`-freeness and satisfies any indexed
family of upward-closed rim-palette properties simultaneously. -/
theorem sigma_forces_join {I : Type} (P : I → (Finset ℕ → Prop) → Prop)
    (hmono : ∀ i (F₁ F₂ : Finset ℕ → Prop), (∀ s, F₁ s → F₂ s) → P i F₁ → P i F₂)
    (hpieces : ∀ i, ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
        (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
        ∃ R : Set V,
          (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) ∧
          P i (fun s => ¬ ∃ d : V → ℕ, (∀ x ∈ R, d x ∈ s) ∧
            ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y))) :
    ∃ (W : Type) (J : SimpleGraph W), J.CliqueFree 4 ∧
      ∀ c : W → W → ℕ, (∀ x y, c x y = c y x) →
        (∀ x y z, J.Adj x y → J.Adj x z → J.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
        ∃ R : Set W,
          (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, J.Adj x y → J.Adj x z → ¬ J.Adj y z) ∧
          ∀ i, P i (fun s => ¬ ∃ d : W → ℕ, (∀ x ∈ R, d x ∈ s) ∧
            ∀ x ∈ R, ∀ y ∈ R, J.Adj x y → ¬ (d x = c x y ∧ d y = c x y)) := by
  classical
  choose V G hG4 hforce using hpieces
  let W := Sigma V
  let adj (p q : W) : Prop := ∃ (i : I) (x y : V i), p = ⟨i, x⟩ ∧ q = ⟨i, y⟩ ∧ (G i).Adj x y
  let J : SimpleGraph W := {
    Adj := adj
    symm := ⟨by
      rintro p q ⟨i, x, y, hp, hq, hxy⟩
      exact ⟨i, y, x, hq, hp, hxy.symm⟩⟩
    loopless := ⟨by
      rintro p ⟨i, x, y, rfl, hq, hxy⟩
      have heq : x = y := eq_of_heq (Sigma.mk.inj_iff.mp hq).2
      exact (heq ▸ hxy : (G i).Adj x x).ne rfl⟩ }
  have hinj (i : I) {x y : V i} : J.Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (G i).Adj x y := by
    constructor
    · rintro ⟨j, u, v, hp, hq, huv⟩
      have hij : i = j := (Sigma.mk.inj_iff.mp hp).1
      subst hij
      have hxu : x = u := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
      have hyv : y = v := eq_of_heq (Sigma.mk.inj_iff.mp hq).2
      exact hxu.symm ▸ hyv.symm ▸ huv
    · intro hxy
      exact ⟨i, x, y, rfl, rfl, hxy⟩
  refine ⟨W, J, ?_, ?_⟩
  · by_contra hbad
    obtain ⟨f⟩ := (SimpleGraph.not_cliqueFree_iff_top_isContained 4).mp hbad
    have hpair {a b : Fin 4} (hne : a ≠ b) : J.Adj (f a) (f b) := f.toHom.map_rel hne
    let i₀ : I := (f 0).1
    have hcomp (a : Fin 4) : ∃ x : V i₀, f a = ⟨i₀, x⟩ := by
      by_cases ha0 : a = 0
      · subst ha0
        exact ⟨(f 0).2, rfl⟩
      · obtain ⟨j, u, v, h0, ha, _⟩ := hpair (Ne.symm ha0)
        have hi0 : i₀ = j := by
          change (f 0).1 = j
          rw [h0]
        subst hi0
        exact ⟨v, ha⟩
    choose g hg using hcomp
    have gg {a b : Fin 4} (hne : a ≠ b) : (G i₀).Adj (g a) (g b) := by
      have hadj := hpair hne
      rw [hg a, hg b, hinj i₀] at hadj
      exact hadj
    apply ((SimpleGraph.not_cliqueFree_iff_top_isContained 4).mpr ?_) (hG4 i₀)
    exact ⟨⟨⟨g, fun h => gg h⟩, fun a b eq => by_contra fun ne => (gg ne).ne eq⟩⟩
  · intro c hsym htf
    have hcomp_force (i : I) : ∃ R : Set (V i),
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, (G i).Adj x y → (G i).Adj x z → ¬ (G i).Adj y z) ∧
        P i (fun s => ¬ ∃ d : V i → ℕ, (∀ x ∈ R, d x ∈ s) ∧
          ∀ x ∈ R, ∀ y ∈ R, (G i).Adj x y → ¬ (d x = c ⟨i, x⟩ ⟨i, y⟩ ∧ d y = c ⟨i, x⟩ ⟨i, y⟩)) := by
      apply hforce i (fun x y => c ⟨i, x⟩ ⟨i, y⟩) (fun x y => hsym ⟨i, x⟩ ⟨i, y⟩)
      intro x y z hxy hxz hyz
      exact htf ⟨i, x⟩ ⟨i, y⟩ ⟨i, z⟩ ((hinj i).mpr hxy) ((hinj i).mpr hxz) ((hinj i).mpr hyz)
    choose R hRtf hRP using hcomp_force
    let RU : Set W := {p | p.2 ∈ R p.1}
    refine ⟨RU, ?_, ?_⟩
    · rintro p hp q hq r hr hpq hpr hqr
      obtain ⟨i, x, y, rfl, rfl, hxy⟩ := hpq
      obtain ⟨j, u, z, hj1, rfl, hxz⟩ := hpr
      have hij : i = j := (Sigma.mk.inj_iff.mp hj1).1
      subst hij
      have hxu : x = u := eq_of_heq (Sigma.mk.inj_iff.mp hj1).2
      subst hxu
      have hyz : (G i).Adj y z := (hinj i).mp hqr
      exact hRtf i x hp y hq z hr hxy hxz hyz
    · intro i
      apply hmono i _ _ _ (hRP i)
      intro s hbad ⟨d, hmem, hsafe⟩
      apply hbad
      refine ⟨fun x => d ⟨i, x⟩, fun x hx => hmem ⟨i, x⟩ hx, ?_⟩
      intro x hx y hy hxy
      exact hsafe ⟨i, x⟩ hx ⟨i, y⟩ hy ((hinj i).mpr hxy)

/-- Well-founded palette-tree induction: along any accessible node `s` of `(T, b)`,
one `K₄`-free host forces a finite continuation leaving `T` whose palette is blocked. -/
theorem counter_tree
    (hgrow : ∀ (b : Finset ℕ) (P : ℕ → (Finset ℕ → Prop) → Prop),
      (∀ n (F₁ F₂ : Finset ℕ → Prop), (∀ s, F₁ s → F₂ s) → P n F₁ → P n F₂) →
      (∀ n, n ∉ b → ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
        ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
          (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
          ∃ R : Set V,
            (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) ∧
            P n (fun s => ¬ ∃ d : V → ℕ, (∀ x ∈ R, d x ∈ s) ∧
              ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y))) →
      ∃ (W : Type) (J : SimpleGraph W), J.CliqueFree 4 ∧
        ∀ c : W → W → ℕ, (∀ x y, c x y = c y x) →
          (∀ x y z, J.Adj x y → J.Adj x z → J.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
          ∃ R : Set W,
            (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, J.Adj x y → J.Adj x z → ¬ J.Adj y z) ∧
            ∃ m ∉ b, P m (fun s => ¬ ∃ d : W → ℕ, (∀ x ∈ R, d x ∈ insert m s) ∧
              ∀ x ∈ R, ∀ y ∈ R, J.Adj x y → ¬ (d x = c x y ∧ d y = c x y)))
    (T : List ℕ → Prop) (b : List ℕ → Finset ℕ) (s : List ℕ)
    (hacc : Acc (fun t r : List ℕ => ∃ n, n ∉ r.toFinset ∪ b r ∧ t = n :: r ∧ T t) s) :
    ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
        (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
        ∃ R : Set V,
          (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) ∧
          ∃ t : List ℕ,
            (¬ ∃ d : V → ℕ, (∀ x ∈ R, d x ∈ t.toFinset) ∧
              ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y)) ∧
            ¬ T (t ++ s) := by
  have hempty : ∀ u : List ℕ, ¬ T u →
      ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
        ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
          (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
          ∃ R : Set V,
            (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) ∧
            ∃ t : List ℕ,
              (¬ ∃ d : V → ℕ, (∀ x ∈ R, d x ∈ t.toFinset) ∧
                ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y)) ∧
              ¬ T (t ++ u) := by
    intro u hu
    refine ⟨Unit, ⊥, SimpleGraph.cliqueFree_bot (by decide), ?_⟩
    intro c _ _
    refine ⟨Set.univ, fun _ _ _ _ _ _ h => False.elim h, [], ?_, by simpa using hu⟩
    rintro ⟨d, hmem, _⟩
    simpa using hmem () (Set.mem_univ ())
  induction hacc with
  | intro s _ ih =>
    by_cases hs : T s
    · let P (n : ℕ) (F : Finset ℕ → Prop) : Prop := ∃ t : List ℕ, F t.toFinset ∧ ¬ T (t ++ (n :: s))
      have hPmono : ∀ n (F₁ F₂ : Finset ℕ → Prop), (∀ a, F₁ a → F₂ a) → P n F₁ → P n F₂ :=
        fun _ _ _ hsub ⟨t, hF, hout⟩ => ⟨t, hsub _ hF, hout⟩
      obtain ⟨W, J, hJ4, hJforce⟩ := hgrow (s.toFinset ∪ b s) P hPmono (by
        intro n hn
        by_cases hns : T (n :: s)
        · exact ih (n :: s) ⟨n, hn, rfl, hns⟩
        · exact hempty (n :: s) hns)
      refine ⟨W, J, hJ4, ?_⟩
      intro c hsym htf
      obtain ⟨R, hRtf, m, _, t, hblock, hout⟩ := hJforce c hsym htf
      refine ⟨R, hRtf, t ++ [m], ?_, ?_⟩
      · have hfin : (t ++ [m]).toFinset = insert m t.toFinset := by
          ext x
          simp
        rwa [hfin]
      · simpa [List.append_assoc] using hout
    · exact hempty s hs

/-- Diagonalization over all accessible `(Tree, Ban)` pairs produces one `K₄`-free host
whose blocked-palette tree has no accessible root under any adaptive finite ban rule. -/
theorem palette_tree_diagonal
    (hgrow : ∀ (b : Finset ℕ) (P : ℕ → (Finset ℕ → Prop) → Prop),
      (∀ n (F₁ F₂ : Finset ℕ → Prop), (∀ s, F₁ s → F₂ s) → P n F₁ → P n F₂) →
      (∀ n, n ∉ b → ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
        ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
          (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
          ∃ R : Set V,
            (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) ∧
            P n (fun s => ¬ ∃ d : V → ℕ, (∀ x ∈ R, d x ∈ s) ∧
              ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y))) →
      ∃ (W : Type) (J : SimpleGraph W), J.CliqueFree 4 ∧
        ∀ c : W → W → ℕ, (∀ x y, c x y = c y x) →
          (∀ x y z, J.Adj x y → J.Adj x z → J.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
          ∃ R : Set W,
            (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, J.Adj x y → J.Adj x z → ¬ J.Adj y z) ∧
            ∃ m ∉ b, P m (fun s => ¬ ∃ d : W → ℕ, (∀ x ∈ R, d x ∈ insert m s) ∧
              ∀ x ∈ R, ∀ y ∈ R, J.Adj x y → ¬ (d x = c x y ∧ d y = c x y))) :
    ∃ (W : Type) (J : SimpleGraph W), J.CliqueFree 4 ∧
      ∀ c : W → W → ℕ, (∀ x y, c x y = c y x) →
        (∀ x y z, J.Adj x y → J.Adj x z → J.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
        ∃ R : Set W,
          (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, J.Adj x y → J.Adj x z → ¬ J.Adj y z) ∧
          let F : Finset ℕ → Prop := fun s => ¬ ∃ d : W → ℕ, (∀ x ∈ R, d x ∈ s) ∧
            ∀ x ∈ R, ∀ y ∈ R, J.Adj x y → ¬ (d x = c x y ∧ d y = c x y)
          ∀ b : List ℕ → Finset ℕ,
            ¬ Acc (fun t r : List ℕ => ∃ n, n ∉ r.toFinset ∪ b r ∧ t = n :: r ∧ F t.toFinset) [] := by
  let Idx := {p : (List ℕ → Prop) × (List ℕ → Finset ℕ) //
    Acc (fun t r : List ℕ => ∃ n, n ∉ r.toFinset ∪ p.2 r ∧ t = n :: r ∧ p.1 t) []}
  let P (i : Idx) (F : Finset ℕ → Prop) : Prop := ∃ t : List ℕ, F t.toFinset ∧ ¬ i.val.1 (t ++ [])
  have hPmono : ∀ (i : Idx) (F₁ F₂ : Finset ℕ → Prop), (∀ s, F₁ s → F₂ s) → P i F₁ → P i F₂ :=
    fun _ _ _ hsub ⟨t, hF, hout⟩ => ⟨t, hsub _ hF, hout⟩
  obtain ⟨W, J, hJ4, hJforce⟩ := sigma_forces_join P hPmono
    (fun i => counter_tree hgrow i.val.1 i.val.2 [] i.property)
  refine ⟨W, J, hJ4, ?_⟩
  intro c hsym htf
  obtain ⟨R, hRtf, hall⟩ := hJforce c hsym htf
  refine ⟨R, hRtf, ?_⟩
  intro F b hacc
  let idx : Idx := ⟨(fun t => F t.toFinset, b), hacc⟩
  obtain ⟨t, hFt, hout⟩ := hall idx
  rw [List.append_nil] at hout
  exact hout hFt

/-- From an inaccessible root in a downward-closed palette family `F`, extract an infinite
palette `P : Set ℕ` all of whose finite subsets belong to `F`. -/
theorem infinite_blocked_palette (F : Finset ℕ → Prop)
    (hdown : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → F s₂ → F s₁)
    (hunbd : ¬ Acc (fun t r : List ℕ =>
      ∃ n, n ∉ r.toFinset ∪ (∅ : Finset ℕ) ∧ t = n :: r ∧ F t.toFinset) []) :
    ∃ P : Set ℕ, P.Infinite ∧ ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ P → F s := by
  classical
  let rel (t r : List ℕ) : Prop :=
    ∃ n, n ∉ r.toFinset ∪ (∅ : Finset ℕ) ∧ t = n :: r ∧ F t.toFinset
  have hstep (r : List ℕ) (hr : ¬ Acc rel r) : ∃ t, rel t r ∧ ¬ Acc rel t := by
    by_contra! hall
    exact hr (Acc.intro r hall)
  let chain : ℕ → {r : List ℕ // ¬ Acc rel r} :=
    Nat.rec ⟨[], hunbd⟩ (fun _ cur =>
      ⟨(hstep cur.val cur.property).choose, (hstep cur.val cur.property).choose_spec.2⟩)
  let f (k : ℕ) : List ℕ := (chain k).val
  have hrel (k : ℕ) : rel (f (k + 1)) (f k) :=
    (hstep (chain k).val (chain k).property).choose_spec.1
  choose seq hfresh hcons hF using hrel
  have hmem (k : ℕ) : seq k ∈ (f (k + 1)).toFinset := by simp [hcons k]
  have hinc (k : ℕ) : (f k).toFinset ⊆ (f (k + 1)).toFinset := by simp [hcons k]
  have hmono : Monotone (fun k => (f k).toFinset) := monotone_nat_of_le_succ hinc
  have hinj : Function.Injective seq := by
    intro i j heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exfalso
      have hseen : seq i ∈ (f j).toFinset := hmono (Nat.succ_le_of_lt hij) (hmem i)
      exact hfresh j (Finset.mem_union_left _ (heq ▸ hseen))
    · rfl
    · exfalso
      have hseen : seq j ∈ (f i).toFinset := hmono (Nat.succ_le_of_lt hji) (hmem j)
      exact hfresh i (Finset.mem_union_left _ (heq.symm ▸ hseen))
  refine ⟨Set.range seq, Set.infinite_range_of_injective hinj, ?_⟩
  intro s hsub
  have hcov : ∃ k : ℕ, s ⊆ (f k).toFinset := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert x s _ ih =>
      obtain ⟨i, rfl⟩ := hsub (Finset.mem_insert_self _ _)
      obtain ⟨k, hk⟩ := ih (fun y hy => hsub (Finset.mem_insert_of_mem hy))
      refine ⟨max (i + 1) k, Finset.insert_subset ?_ ?_⟩
      · exact hmono (le_max_left _ _) (hmem i)
      · exact hk.trans (hmono (le_max_right _ _))
  obtain ⟨k, hk⟩ := hcov
  exact hdown s (f (k + 1)).toFinset (hk.trans (hinc k)) (hF k)

/-- One-step ordered-face shift-window amplification on `K₄`-free hosts (provable in ZFC from
finite edge-Folkman, Hajnal-Komjath clique-preserving vertex Ramsey, and Erdos-Rado): given any
finite exclusion set `b` and `ℕ`-indexed `K₄`-free vertical hosts `G n`, one `K₄`-free host `H`
extracts under every triangle-avoiding colouring a colour `m ∉ b`, an induced triangle-free
horizontal window `U` with `m`-coloured shift edges `E` defeating `(V m → ℕ)`-tags, and a
copied vertical slice of `G m`. -/
def H1 : Prop :=
  ∀ (b : Finset ℕ) (V : ℕ → Type) (G : (n : ℕ) → SimpleGraph (V n)),
    (∀ n, (G n).CliqueFree 4) →
    ∃ (W : Type) (H : SimpleGraph W), H.CliqueFree 4 ∧
      ∀ c : W → W → ℕ, (∀ x y, c x y = c y x) →
        (∀ x y z, H.Adj x y → H.Adj x z → H.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
        ∃ (m : ℕ) (_ : m ∉ b) (I : Type) (U : SimpleGraph I) (E : I → I → Prop)
          (old : V m → V m → ℕ) (emb : I × V m ↪ W),
          U.CliqueFree 3 ∧
          (∀ u v, E u v → U.Adj u v) ∧
          (∀ f : I → (V m → ℕ), ∃ u v, E u v ∧ f u = f v) ∧
          (∀ x y, old x y = old y x) ∧
          (∀ x y z, (G m).Adj x y → (G m).Adj x z → (G m).Adj y z →
            ¬ (old x y = old x z ∧ old x y = old y z)) ∧
          (∀ p q : I × V m, H.Adj (emb p) (emb q) ↔
            (U.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ (G m).Adj p.2 q.2)) ∧
          (∀ u v : I, E u v → ∀ x : V m, c (emb (u, x)) (emb (v, x)) = m) ∧
          (∀ u : I, ∀ x y : V m, (G m).Adj x y → c (emb (u, x)) (emb (u, y)) = old x y)

/-- Residual infinite-reply rim upgrade: if there exists a `K₄`-free host where every symmetric
triangle-avoiding `ℕ`-edge colouring admits an induced triangle-free rim `R` and an infinite
palette `P` all of whose finite subsets are blocked on `R`, then there exists a `K₄`-free host
where every symmetric triangle-avoiding `ℕ`-edge colouring admits an induced triangle-free rim
blocking all unrestricted `ℕ`-valued spoke assignments. -/
def H2 : Prop :=
  (∃ (U : Type) (G : SimpleGraph U), G.CliqueFree 4 ∧
    ∀ c : U → U → ℕ, (∀ x y, c x y = c y x) →
      (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
      ∃ (R : Set U) (P : Set ℕ),
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) ∧
        P.Infinite ∧
        ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ P →
          ¬ ∃ d : U → ℕ, (∀ x ∈ R, d x ∈ s) ∧
            ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y)) →
  ∃ (W : Type) (H : SimpleGraph W), H.CliqueFree 4 ∧
    ∀ c : W → W → ℕ, (∀ x y, c x y = c y x) →
      (∀ x y z, H.Adj x y → H.Adj x z → H.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
      ∃ R : Set W,
        (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, H.Adj x y → H.Adj x z → ¬ H.Adj y z) ∧
        ¬ ∃ d : W → ℕ, ∀ x ∈ R, ∀ y ∈ R, H.Adj x y → ¬ (d x = c x y ∧ d y = c x y)

theorem main : H1 → H2 → OMA.R_Erdos595_erdos_595_R3.H1 := by
  classical
  intro h1 h2
  have hgrow : ∀ (b : Finset ℕ) (P : ℕ → (Finset ℕ → Prop) → Prop),
      (∀ n (F₁ F₂ : Finset ℕ → Prop), (∀ s, F₁ s → F₂ s) → P n F₁ → P n F₂) →
      (∀ n, n ∉ b → ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
        ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
          (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
          ∃ R : Set V,
            (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) ∧
            P n (fun s => ¬ ∃ d : V → ℕ, (∀ x ∈ R, d x ∈ s) ∧
              ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y))) →
      ∃ (W : Type) (J : SimpleGraph W), J.CliqueFree 4 ∧
        ∀ c : W → W → ℕ, (∀ x y, c x y = c y x) →
          (∀ x y z, J.Adj x y → J.Adj x z → J.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
          ∃ R : Set W,
            (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, J.Adj x y → J.Adj x z → ¬ J.Adj y z) ∧
            ∃ m ∉ b, P m (fun s => ¬ ∃ d : W → ℕ, (∀ x ∈ R, d x ∈ insert m s) ∧
              ∀ x ∈ R, ∀ y ∈ R, J.Adj x y → ¬ (d x = c x y ∧ d y = c x y)) := by
    intro b P hPmono hchildren
    have hfull (n : ℕ) : ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
        (n ∉ b → ∀ c : V → V → ℕ, (∀ x y, c x y = c y x) →
          (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
          ∃ R : Set V,
            (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) ∧
            P n (fun s => ¬ ∃ d : V → ℕ, (∀ x ∈ R, d x ∈ s) ∧
              ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y))) := by
      by_cases hnb : n ∉ b
      · obtain ⟨V, G, hG4, hF⟩ := hchildren n hnb
        exact ⟨V, G, hG4, fun _ => hF⟩
      · exact ⟨Unit, ⊥, SimpleGraph.cliqueFree_bot (by decide), fun h => False.elim (hnb h)⟩
    choose V G hG4 hVforce using hfull
    obtain ⟨W, H, hH4, hH⟩ := h1 b V G hG4
    refine ⟨W, H, hH4, ?_⟩
    intro c hsym htf
    obtain ⟨m, hmb, I, U, E, old, emb, hU3, hEU, hhard, holdsym, holdtf, hprod, hhoriz, hvert⟩ :=
      hH c hsym htf
    obtain ⟨R, hRtf, hRP⟩ := hVforce m hmb old holdsym holdtf
    let R' : Set W := {w | ∃ u : I, ∃ x ∈ R, emb (u, x) = w}
    refine ⟨R', cart_rim_triangle_free U (G m) H emb hU3 hprod R hRtf, m, hmb, ?_⟩
    apply hPmono m _ _ _ hRP
    intro s hbad
    exact cart_rim_transfer U E (G m) H c old m emb hEU hhard hprod hhoriz hvert R s hbad
  obtain ⟨U, G, hG4, hdiag⟩ := palette_tree_diagonal hgrow
  have hex_inf : ∃ (U : Type) (G : SimpleGraph U), G.CliqueFree 4 ∧
      ∀ c : U → U → ℕ, (∀ x y, c x y = c y x) →
        (∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c x y = c x z ∧ c x y = c y z)) →
        ∃ (R : Set U) (P : Set ℕ),
          (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) ∧
          P.Infinite ∧
          ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ P →
            ¬ ∃ d : U → ℕ, (∀ x ∈ R, d x ∈ s) ∧
              ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
    refine ⟨U, G, hG4, ?_⟩
    intro c hsym htf
    obtain ⟨R, hRtf, hunbd⟩ := hdiag c hsym htf
    let F (s : Finset ℕ) : Prop := ¬ ∃ d : U → ℕ, (∀ x ∈ R, d x ∈ s) ∧
      ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → ¬ (d x = c x y ∧ d y = c x y)
    have hdown : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → F s₂ → F s₁ := by
      intro s₁ s₂ hsub hF2 ⟨d, hmem, hsafe⟩
      exact hF2 ⟨d, fun x hx => hsub (hmem x hx), hsafe⟩
    obtain ⟨P, hPinf, hPF⟩ := infinite_blocked_palette F hdown (hunbd (fun _ => ∅))
    exact ⟨R, P, hRtf, hPinf, hPF⟩
  obtain ⟨W, H, hH4, hfull_block⟩ := h2 hex_inf
  obtain ⟨W', hInfW', J', hJ4', hbad'⟩ := apex_extension H hH4 hfull_block
  let : Infinite W' := hInfW'
  exact OMA.R_Erdos595_erdos_595_R3.from_fixed_witness J' hJ4' hbad'

end OMA.R_Erdos595_erdos_595_R3_H1_R2
