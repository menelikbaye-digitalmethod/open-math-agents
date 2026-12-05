import OMAStatements.S_aist_three_mols_order_10
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases

/-!
# Completing eight common transversals at order ten

Two different cells conflict when they share a row, a column or an entry of
either fixed square. A proper ten-coloring is exactly a common Latin mate.
After retaining eight disjoint common transversals, the other twenty cells
can be completed precisely when their conflict graph has no odd closed walk.

The transversal-partition method is classical. See Egan and Wanless,
"Enumeration of MOLS of small order", Sections 1 and 8, and Bright, Keita
and Stevens, "Myrvold's Results on Orthogonal Triples of 10 x 10 Latin
Squares", Section 2. The platform statement is by yakataN.
The existence of a suitable configuration of eight classes remains open.

Credit: @bdolan02
-/

namespace OMA.R_aist_three_mols_order_10_R1

open OMA.S_aist_three_mols_order_10
open SimpleGraph

/-- Complete a fixed pair from eight colors and a residual graph with even closed walks. -/
def H1 : Prop :=
  ∀ (A B : Fin 10 → Fin 10 → Fin 10) (G : SimpleGraph (Fin 10 × Fin 10))
    (D : Set (Fin 10 × Fin 10)),
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨
      A x.1 x.2 = A y.1 y.2 ∨ B x.1 x.2 = B y.1 y.2)) →
    (G.induce Dᶜ).Colorable 8 →
    (∀ u, ∀ w : (G.induce D).Walk u u, Even w.length) →
    ∃ M, IsLatin M ∧ Orthogonal A M ∧ Orthogonal B M

/-- Find an orthogonal pair and eight common transversals leaving a bipartite remainder. -/
def H2 : Prop :=
  ∃ (A B : Fin 10 → Fin 10 → Fin 10) (G : SimpleGraph (Fin 10 × Fin 10))
    (D : Set (Fin 10 × Fin 10)),
    IsLatin A ∧ IsLatin B ∧ Orthogonal A B ∧
    (∀ x y, G.Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨
      A x.1 x.2 = A y.1 y.2 ∨ B x.1 x.2 = B y.1 y.2)) ∧
    (∀ r, ∃ a b : Fin 10, a ≠ b ∧ ∀ c, (r, c) ∈ D ↔ c = a ∨ c = b) ∧
    (G.induce Dᶜ).Colorable 8 ∧
    ∀ u, ∀ w : (G.induce D).Walk u u, Even w.length

/-- A completion using the two spare labels restricts to a two-coloring on those cells. -/
theorem residual_coloring {V : Type} (G : SimpleGraph V) (D : Set V)
    (F : G.Coloring (Fin 10)) (high : ∀ v : D, 8 ≤ (F v.1).val) :
    (G.induce D).Colorable 2 := by
  let g (v : D) : Fin 2 := ⟨(F v.1).val - 8, by have := (F v.1).isLt; omega⟩
  refine ⟨⟨g, ?_⟩⟩
  intro x y hxy
  change g x ≠ g y
  intro heq
  apply F.valid (show G.Adj x.1 y.1 from hxy)
  apply Fin.ext
  have he := congrArg Fin.val heq
  change (F x.1).val - 8 = (F y.1).val - 8 at he
  have hx := high x
  have hy := high y
  omega

/-- For a prescribed eight-coloring, test whether it extends without changing any label. -/
theorem extend_eight_iff {V : Type} (G : SimpleGraph V) (D : Set V)
    (f : (G.induce Dᶜ).Coloring (Fin 8)) :
    (∃ F : G.Coloring (Fin 10),
      (∀ v : (Dᶜ : Set V), F v.1 = Fin.castAdd 2 (f v)) ∧
      (∀ v : D, 8 ≤ (F v.1).val)) ↔
    ∀ u, ∀ w : (G.induce D).Walk u u, Even w.length := by
  classical
  constructor
  · rintro ⟨F, _, high⟩
    exact two_colorable_iff_forall_loop_even.mp (residual_coloring G D F high)
  intro heven
  obtain ⟨g⟩ := two_colorable_iff_forall_loop_even.mpr heven
  let labels (v : V) : Fin 8 ⊕ Fin 2 :=
    if hv : v ∈ D then .inr (g ⟨v, hv⟩) else .inl (f ⟨v, hv⟩)
  let F : G.Coloring (Fin 10) := ⟨fun v => finSumFinEquiv (labels v), by
    intro x y hxy
    change finSumFinEquiv (labels x) ≠ finSumFinEquiv (labels y)
    intro heq
    have hl := finSumFinEquiv.injective heq
    by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
    · exact g.valid (show (G.induce D).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
        (by simpa [labels, hx, hy] using hl)
    · simp [labels, hx, hy] at hl
    · simp [labels, hx, hy] at hl
    · exact f.valid (show (G.induce Dᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
        (by simpa [labels, hx, hy] using hl)⟩
  refine ⟨F, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h : v ∉ D := hv
    simp [F, labels, h]
    rfl
  · rintro ⟨v, hv⟩
    simp [F, labels, hv]
    exact Nat.le_add_right 8 (g ⟨v, hv⟩).val

/-- A ten-coloring gives row, column and both overlay bijections by finite injectivity. -/
theorem mate_of_coloring (A B : Fin 10 → Fin 10 → Fin 10)
    (G : SimpleGraph (Fin 10 × Fin 10))
    (hedge : ∀ x y, G.Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨
      A x.1 x.2 = A y.1 y.2 ∨ B x.1 x.2 = B y.1 y.2))
    (hcolor : G.Colorable 10) : ∃ M, IsLatin M ∧ Orthogonal A M ∧ Orthogonal B M := by
  obtain ⟨f⟩ := hcolor
  let M (r c : Fin 10) := f (r, c)
  refine ⟨M, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro r
    apply Finite.injective_iff_bijective.mp
    intro c d h
    by_contra hcd
    exact f.valid ((hedge (r, c) (r, d)).2
      ⟨fun he => hcd (congrArg Prod.snd he), Or.inl rfl⟩) h
  · intro c
    apply Finite.injective_iff_bijective.mp
    intro r s h
    by_contra hrs
    exact f.valid ((hedge (r, c) (s, c)).2
      ⟨fun he => hrs (congrArg Prod.fst he), Or.inr (Or.inl rfl)⟩) h
  · apply Finite.injective_iff_bijective.mp
    intro p q h
    by_contra hpq
    exact f.valid ((hedge p q).2
      ⟨hpq, Or.inr (Or.inr (Or.inl (congrArg Prod.fst h)))⟩) (congrArg Prod.snd h)
  · apply Finite.injective_iff_bijective.mp
    intro p q h
    by_contra hpq
    exact f.valid ((hedge p q).2
      ⟨hpq, Or.inr (Or.inr (Or.inr (congrArg Prod.fst h)))⟩) (congrArg Prod.snd h)

theorem completion : H1 := by
  intro A B G D hedge ⟨f⟩ hEven
  obtain ⟨F, _, _⟩ := (extend_eight_iff G D f).mpr hEven
  exact mate_of_coloring A B G hedge ⟨F⟩

theorem orthogonal_symm {n : ℕ} {A B : Fin n → Fin n → Fin n}
    (h : Orthogonal A B) : Orthogonal B A :=
  (Equiv.prodComm (Fin n) (Fin n)).bijective.comp h

theorem main : H1 → H2 → type_of% @OMA.S_aist_three_mols_order_10.main := by
  intro finish ⟨A, B, G, D, hA, hB, hAB, hedge, _, hEight, hEven⟩
  obtain ⟨M, hM, hAM, hBM⟩ := finish A B G D hedge hEight hEven
  refine ⟨![A, B, M], ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact hA | exact hB | exact hM
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact hAB | exact hAM | exact hBM
      | exact orthogonal_symm hAB | exact orthogonal_symm hAM | exact orthogonal_symm hBM

/-- Every triple supplies the eight classes, with two residual cells in every row. -/
theorem certificate_of_triple : (type_of% @OMA.S_aist_three_mols_order_10.main) → H2 := by
  rintro ⟨L, hLatin, hOrtho⟩
  let A := L 0
  let B := L 1
  let M := L 2
  have hM : IsLatin M := hLatin 2
  have hAM : Orthogonal A M := hOrtho 0 2 (by decide)
  have hBM : Orthogonal B M := hOrtho 1 2 (by decide)
  let G : SimpleGraph (Fin 10 × Fin 10) := {
    Adj := fun x y => x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2 ∨
      A x.1 x.2 = A y.1 y.2 ∨ B x.1 x.2 = B y.1 y.2)
    symm := by
      constructor
      rintro x y ⟨hne, h | h | h | h⟩
      · exact ⟨Ne.symm hne, Or.inl h.symm⟩
      · exact ⟨Ne.symm hne, Or.inr (Or.inl h.symm)⟩
      · exact ⟨Ne.symm hne, Or.inr (Or.inr (Or.inl h.symm))⟩
      · exact ⟨Ne.symm hne, Or.inr (Or.inr (Or.inr h.symm))⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let F : G.Coloring (Fin 10) := ⟨fun p => M p.1 p.2, by
    rintro ⟨r,c⟩ ⟨s,d⟩ ⟨hne, h | h | h | h⟩ hm
    · change r = s at h
      subst s
      exact hne (Prod.ext rfl ((hM.1 r).1 hm))
    · change c = d at h
      subst d
      exact hne (Prod.ext ((hM.2 c).1 hm) rfl)
    · exact hne (hAM.1 (Prod.ext h hm))
    · exact hne (hBM.1 (Prod.ext h hm))⟩
  let D : Set (Fin 10 × Fin 10) := {p | 8 ≤ (F p).val}
  refine ⟨A, B, G, D, hLatin 0, hLatin 1, hOrtho 0 1 (by decide), fun _ _ => Iff.rfl,
    ?_, ?_, two_colorable_iff_forall_loop_even.mp (residual_coloring G D F fun v => v.2)⟩
  · intro r
    obtain ⟨a, ha⟩ := (hM.1 r).2 8
    obtain ⟨b, hb⟩ := (hM.1 r).2 9
    refine ⟨a, b, fun he => (by decide : (8 : Fin 10) ≠ 9)
      (ha.symm.trans ((congrArg (M r) he).trans hb)), ?_⟩
    intro c
    change 8 ≤ (M r c).val ↔ c = a ∨ c = b
    constructor
    · intro hc
      have hx : M r c = 8 ∨ M r c = 9 := by omega
      exact hx.imp (fun h => (hM.1 r).1 (h.trans ha.symm))
        (fun h => (hM.1 r).1 (h.trans hb.symm))
    · rintro (rfl | rfl) <;> simp [ha, hb]
  · let f (v : (Dᶜ : Set (Fin 10 × Fin 10))) : Fin 8 :=
      ⟨(F v.1).val, Nat.lt_of_not_ge (show ¬ 8 ≤ (F v.1).val from v.2)⟩
    refine ⟨⟨f, ?_⟩⟩
    intro x y hxy
    change f x ≠ f y
    intro heq
    exact F.valid (show G.Adj x.1 y.1 from hxy)
      (Fin.ext (congrArg (fun z : Fin 8 => z.val) heq))

theorem criterion_iff : H2 ↔ type_of% @OMA.S_aist_three_mols_order_10.main :=
  ⟨main completion, certificate_of_triple⟩

end OMA.R_aist_three_mols_order_10_R1
