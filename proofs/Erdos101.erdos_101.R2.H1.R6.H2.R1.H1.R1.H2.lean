import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R1_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R6.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R6.H2.R1.H1.R1
-- Credit: @zzzfu411

/-! One witness per line. Choose for every line l of M a witness triple (x, y, z) with l = line x y.
The witness map is injective since it recovers l, so T, its image, has |M| elements and the line map
is injective on T. Each witness has z on line x y with x, y, z distinct, so any two of the three
points span the same line: two triples of T sharing two coordinates have the same line, hence are
equal, which is the explicit disjointness of T. -/

namespace OMA.W9Wit

open Finset SimpleGraph.TripartiteFromTriangles

/-- The Euclidean plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Two distinct points of the line through `a ≠ b` span that same line. -/
theorem line_eq {a b c d : E2} (hab : a ≠ b) (hcd : c ≠ d)
    (hc : c ∈ line[ℝ, a, b]) (hd : d ∈ line[ℝ, a, b]) : line[ℝ, c, d] = line[ℝ, a, b] := by
  have h1 : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  have h2 : Module.finrank ℝ (line[ℝ, c, d]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hcd)
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ c d) hc).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hc hd)
  · exact h2.trans h1.symm

/-- An affine combination `α • x + β • y` with `α + β = 1` lies on the line through `x, y`. -/
theorem mem_line {x y z : E2} {α β : ℝ} (hs : α + β = 1)
    (hz : α • x + β • y = z) : z ∈ line[ℝ, x, y] := by
  have h := AffineMap.lineMap_mem_affineSpan_pair β x y
  rwa [AffineMap.lineMap_apply_module, show 1 - β = α by linarith, hz] at h

theorem main {S : Finset (E2)}
    (M : Finset (AffineSubspace ℝ (E2))) (a b : S → S → ℝˣ)
    (h : ∀ l ∈ M, ∃ x y z : S, l = line[ℝ, (x : E2), (y : E2)] ∧
      (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (a x z : ℝ) + (b y z : ℝ) = 1 ∧
        (a x z : ℝ) • (x : E2) + (b y z : ℝ) • (y : E2) = (z : E2))) :
    ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ M.card ≤ T.card ∧
      (T : Set (S × S × S)).InjOn
        (fun e => line[ℝ, (e.1 : E2), (e.2.1 : E2)]) ∧
      ∀ e ∈ T, line[ℝ, (e.1 : E2), (e.2.1 : E2)] ∈ M ∧
        (e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
          (a e.1 e.2.2 : ℝ) • (e.1 : E2) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : E2)
            = (e.2.2 : E2)) := by
  classical
  choose fx fy fz hw using fun l : M => h l.1 l.2
  let f : M → S × S × S := fun l => (fx l, fy l, fz l)
  have hline : ∀ l : M, line[ℝ, ((f l).1 : E2), ((f l).2.1 : E2)] = l.1 :=
    fun l => (hw l).1.symm
  have hfinj : Function.Injective f := by
    intro l1 l2 h12
    apply Subtype.ext
    rw [← hline l1, ← hline l2, h12]
  set T := M.attach.image f with hT
  have hmemT : ∀ e ∈ T, ∃ l : M, f l = e := by
    intro e he
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 he
    exact ⟨l, hl⟩
  have hInj : (T : Set (S × S × S)).InjOn
      (fun e => line[ℝ, (e.1 : E2), (e.2.1 : E2)]) := by
    intro e1 h1 e2 h2 heq
    obtain ⟨l1, rfl⟩ := hmemT e1 (Finset.mem_coe.1 h1)
    obtain ⟨l2, rfl⟩ := hmemT e2 (Finset.mem_coe.1 h2)
    have : l1 = l2 := Subtype.ext (by rw [← hline l1, ← hline l2]; exact heq)
    rw [this]
  have hP : ∀ e ∈ T, line[ℝ, (e.1 : E2), (e.2.1 : E2)] ∈ M ∧
      (e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : E2) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : E2)
          = (e.2.2 : E2)) := by
    intro e he
    obtain ⟨l, rfl⟩ := hmemT e he
    exact ⟨(hline l).symm ▸ l.2, (hw l).2⟩
  -- the third point of a triple lies on the triple's line
  have hz : ∀ e ∈ T, (e.2.2 : E2) ∈
      line[ℝ, (e.1 : E2), (e.2.1 : E2)] := fun e he =>
    mem_line (hP e he).2.2.2.2.1 (hP e he).2.2.2.2.2
  have hne : ∀ {u v : S}, u ≠ v → (u : E2) ≠ v :=
    fun huv h => huv (Subtype.ext h)
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_, hInj, hP⟩
  · intro x y z x' h1 h2
    have e1 := hP _ h1
    have e2 := hP _ h2
    have l1 : line[ℝ, (y : E2), (z : E2)] = line[ℝ, (x : E2), (y : E2)] :=
      line_eq (hne e1.2.1) (hne e1.2.2.2.1) (right_mem_affineSpan_pair ℝ _ _) (hz _ h1)
    have l2 : line[ℝ, (y : E2), (z : E2)] = line[ℝ, (x' : E2), (y : E2)] :=
      line_eq (hne e2.2.1) (hne e2.2.2.2.1) (right_mem_affineSpan_pair ℝ _ _) (hz _ h2)
    have := hInj (Finset.mem_coe.2 h1) (Finset.mem_coe.2 h2) (l1.symm.trans l2)
    exact congrArg Prod.fst this
  · intro x y z y' h1 h2
    have e1 := hP _ h1
    have e2 := hP _ h2
    have l1 : line[ℝ, (x : E2), (z : E2)] = line[ℝ, (x : E2), (y : E2)] :=
      line_eq (hne e1.2.1) (hne e1.2.2.1) (left_mem_affineSpan_pair ℝ _ _) (hz _ h1)
    have l2 : line[ℝ, (x : E2), (z : E2)] = line[ℝ, (x : E2), (y' : E2)] :=
      line_eq (hne e2.2.1) (hne e2.2.2.1) (left_mem_affineSpan_pair ℝ _ _) (hz _ h2)
    have := hInj (Finset.mem_coe.2 h1) (Finset.mem_coe.2 h2) (l1.symm.trans l2)
    exact congrArg (fun e => e.2.1) this
  · intro x y z z' h1 h2
    have := hInj (Finset.mem_coe.2 h1) (Finset.mem_coe.2 h2) rfl
    exact congrArg (fun e => e.2.2) this
  · rw [hT, Finset.card_image_of_injective _ hfinj, Finset.card_attach]

end OMA.W9Wit

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1_H1_R1.H2 := by
  intro S M a b P h
  exact OMA.W9Wit.main M a b h
