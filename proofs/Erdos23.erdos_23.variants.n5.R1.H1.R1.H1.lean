import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1
import Mathlib

namespace E23Clebsch
open Finset SimpleGraph
open scoped Classical

private def mask (i : Fin 5) : ℕ := ![15, 14, 13, 11, 7] i

private def color (j : Fin 5) (u : Fin 16) : Bool :=
  let w := u.val &&& mask j
  w.testBit 0 ^^ w.testBit 1 ^^ w.testBit 2 ^^ w.testBit 3

private theorem one_uncut : ∀ u v : Fin 16,
    (let d := u.val ^^^ v.val; d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 15) →
    ((univ : Finset (Fin 5)).filter fun j => color j u = color j v).card = 1 := by
  decide

private def mono {V : Type*} (f : V → Bool) (e : Sym2 V) : Prop :=
  ∀ u ∈ e, ∀ v ∈ e, f u = f v

private theorem mono_pair {V : Type*} (f : V → Bool) (u v : V) :
    mono f s(u,v) ↔ f u = f v := by
  constructor
  · intro h
    exact h u (Sym2.mem_mk_left _ _) v (Sym2.mem_mk_right _ _)
  · intro h a ha b hb
    rcases Sym2.mem_iff.1 ha with rfl | rfl <;>
      rcases Sym2.mem_iff.1 hb with rfl | rfl
    · rfl
    · exact h
    · exact h.symm
    · rfl

private noncomputable def bad {V : Type*} (f : V → Bool) (E : Finset (Sym2 V)) : ℕ := by
  classical
  exact (E.filter (mono f)).card

private theorem bad_sum {V : Type*} (f : V → Bool) (E : Finset (Sym2 V)) :
    bad f E = ∑ e ∈ E, (if mono f e then 1 else 0 : ℕ) := by
  classical
  simp [bad]

private theorem bad_congr {V : Type*} {f g : V → Bool} {E : Finset (Sym2 V)}
    (h : ∀ e ∈ E, ∀ v ∈ e, f v = g v) : bad f E = bad g E := by
  classical
  rw [bad_sum, bad_sum]
  apply sum_congr rfl
  intro e he
  have hm : mono f e ↔ mono g e := by
    constructor
    · intro hmono u hu v hv
      rw [← h e he u hu, ← h e he v hv]
      exact hmono u hu v hv
    · intro hmono u hu v hv
      rw [h e he u hu, h e he v hv]
      exact hmono u hu v hv
  simp [hm]

private theorem bad_sdiff_add {V : Type*} [DecidableEq (Sym2 V)] (f : V → Bool) {E D : Finset (Sym2 V)}
    (hD : D ⊆ E) : bad f (E \ D) + bad f D = bad f E := by
  classical
  simp only [bad_sum]
  exact sum_sdiff hD

private theorem choose_core {V : Type*} (C : Finset (Sym2 V)) (label : V → Fin 16)
    (hC : ∀ u v : V, s(u,v) ∈ C →
      let d := (label u).val ^^^ (label v).val
      d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 15) :
    ∃ t : Fin 5, 5 * bad (color t ∘ label) C ≤ C.card := by
  classical
  have sum_eq : ∑ t : Fin 5, bad (color t ∘ label) C = C.card := by
    simp_rw [bad_sum]
    rw [sum_comm]
    calc
      _ = ∑ _e ∈ C, (1 : ℕ) := by
        apply sum_congr rfl
        intro e he
        induction e using Sym2.inductionOn with
        | _ u v =>
          simp_rw [mono_pair, Function.comp_apply]
          rw [sum_boole]
          exact one_uncut _ _ (hC u v he)
      _ = _ := by simp
  obtain ⟨t, _, ht⟩ := exists_min_image univ (fun t : Fin 5 => bad (color t ∘ label) C)
    univ_nonempty
  refine ⟨t, ?_⟩
  have hsum : (∑ _j : Fin 5, bad (color t ∘ label) C) ≤
      ∑ j : Fin 5, bad (color j ∘ label) C :=
    sum_le_sum fun j hj => ht j hj
  simpa [sum_eq] using hsum

private def put {V : Type*} [DecidableEq V] (c : V → Bool) (x : V) (b : Bool) (v : V) :
    Bool := if v = x then b else c v

private def putTwo {V : Type*} [DecidableEq V] (c : V → Bool) (x y : V)
    (b d : Bool) : V → Bool := put (put c x b) y d

/-- Opposite choices for the two exceptional vertices give each subsequent edge
at most one monochromatic appearance. -/
private theorem opposite_edge {V : Type*} [DecidableEq V] (c : V → Bool) {x y : V} (hxy : x ≠ y)
    (e : Sym2 V) (hne : ∀ u, e ≠ s(u,u)) (hD : x ∈ e ∨ y ∈ e) :
    ((if mono (putTwo c x y false true) e then 1 else 0 : ℕ) +
     (if mono (putTwo c x y true false) e then 1 else 0)) ≤ 1 := by
  classical
  rcases hD with hx | hy
  · obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.1 hx
    have hux : u ≠ x := by intro h; exact hne _ (by rw [h])
    by_cases huy : u = y
    · subst u
      simp [mono_pair, putTwo, put, hxy]
    · cases h : c u <;> simp [mono_pair, putTwo, put, hxy, hux, huy, h]
  · obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.1 hy
    have huy : u ≠ y := by intro h; exact hne _ (by rw [h])
    by_cases hux : u = x
    · subst u
      simp [mono_pair, putTwo, put, hxy]
    · cases h : c u <;> simp [mono_pair, putTwo, put, huy, hux, h]

private theorem small_exceptional {V : Type*} [DecidableEq V] (c : V → Bool)
    {x y : V} (hxy : x ≠ y) (D : Finset (Sym2 V))
    (noLoop : ∀ e ∈ D, ∀ u, e ≠ s(u,u)) (hD : ∀ e ∈ D, x ∈ e ∨ y ∈ e) :
    ∃ b d : Bool, 2 * bad (putTwo c x y b d) D ≤ D.card := by
  classical
  have hsum : bad (putTwo c x y false true) D + bad (putTwo c x y true false) D ≤ D.card := by
    rw [bad_sum, bad_sum, ← sum_add_distrib]
    calc
      _ ≤ ∑ _e ∈ D, (1 : ℕ) := sum_le_sum fun e he =>
        opposite_edge c hxy e (noLoop e he) (hD e he)
      _ = _ := by simp
  by_cases h : bad (putTwo c x y false true) D ≤ bad (putTwo c x y true false) D
  · exact ⟨false,true,by omega⟩
  · exact ⟨true,false,by omega⟩

private theorem star_score {V : Type*} [DecidableEq V] (c : V → Bool) (x : V) (I : Finset (Sym2 V))
    (hx : ∀ e ∈ I, x ∈ e) (noLoop : ∀ e ∈ I, e ≠ s(x,x)) :
    ∃ b : Bool, 2 * bad (put c x b) I ≤ I.card := by
  classical
  have hsum : bad (put c x false) I + bad (put c x true) I = I.card := by
    rw [bad_sum, bad_sum, ← sum_add_distrib]
    calc
      _ = ∑ _e ∈ I, (1 : ℕ) := by
        apply sum_congr rfl
        intro e he
        obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.1 (hx e he)
        have hux : u ≠ x := by intro h; exact noLoop _ he (by rw [h])
        cases h : c u <;> simp [mono_pair, put, hux, h]
      _ = _ := by simp
  by_cases h : bad (put c x false) I ≤ bad (put c x true) I
  · exact ⟨false, by omega⟩
  · exact ⟨true, by omega⟩

end E23Clebsch

namespace E23Clebsch
open Finset SimpleGraph
open scoped Classical

/-- The Clebsch core and the two exceptional stars admit a 25-edge remainder. -/
theorem cut_exists (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (x y : Fin 25) (label : Fin 25 → Fin 16) (hxy : x ≠ y) (hsize : G.edgeFinset.card ≤ 92)
    (hx : G.degree x ≤ 13) (hy : G.degree y ≤ 13)
    (hlabel : ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
      let d := (label u).val ^^^ (label v).val
      d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 15) :
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25 := by
  classical
  let X := G.incidenceFinset x
  let Y := G.incidenceFinset y
  let D := X ∪ Y
  let C := G.edgeFinset \ D
  have hsubset : D ⊆ G.edgeFinset := union_subset (G.incidenceFinset_subset _) (G.incidenceFinset_subset _)
  have hinc {e : Sym2 (Fin 25)} {u : Fin 25} :
      e ∈ G.incidenceFinset u ↔ e ∈ G.edgeFinset ∧ u ∈ e := by
    rw [G.incidenceFinset_eq_filter, mem_filter]
  have hDmem (e : Sym2 (Fin 25)) (he : e ∈ D) : x ∈ e ∨ y ∈ e :=
    (mem_union.1 he).imp (fun h => (hinc.1 h).2) (fun h => (hinc.1 h).2)
  have noLoop (e : Sym2 (Fin 25)) (he : e ∈ D) (u : Fin 25) : e ≠ s(u,u) := by
    rintro rfl
    exact G.ne_of_adj (show G.Adj u u by simpa using hsubset he) rfl
  have hCavoid (e : Sym2 (Fin 25)) (he : e ∈ C) (u : Fin 25) (hu : u ∈ e) :
      u ≠ x ∧ u ≠ y := by
    obtain ⟨heG, heD⟩ := mem_sdiff.1 he
    constructor
    · rintro rfl
      exact heD (mem_union_left _ (hinc.2 ⟨heG, hu⟩))
    · rintro rfl
      exact heD (mem_union_right _ (hinc.2 ⟨heG, hu⟩))
  obtain ⟨t, hcore⟩ := choose_core C label (fun u v he => by
    have ⟨hux,huy⟩ := hCavoid _ he _ (Sym2.mem_mk_left _ _)
    have ⟨hvx,hvy⟩ := hCavoid _ he _ (Sym2.mem_mk_right _ _)
    exact hlabel u v hux huy hvx hvy (by simpa using (mem_sdiff.1 he).1))
  let c := color t ∘ label
  have core_const (b d : Bool) : bad (putTwo c x y b d) C = bad c C := by
    apply bad_congr
    intro e he v hv
    obtain ⟨hvx,hvy⟩ := hCavoid _ he _ hv
    simp [putTwo,put,hvx,hvy]
  have hcardX : X.card ≤ 13 := by simpa [X] using hx
  have hcardY : Y.card ≤ 13 := by simpa [Y] using hy
  have hDle : D.card ≤ 26 := (card_union_le X Y).trans (by omega)
  have hparts : C.card + D.card = G.edgeFinset.card := card_sdiff_add_card_eq_card hsubset
  have exists_colors : ∃ b d, bad (putTwo c x y b d) G.edgeFinset ≤ 25 := by
    by_cases hs : D.card ≤ 25
    · obtain ⟨b,d,hd⟩ := small_exceptional c hxy D noLoop hDmem
      refine ⟨b,d,?_⟩
      have hsum := bad_sdiff_add (putTwo c x y b d) hsubset
      change bad (putTwo c x y b d) C + bad (putTwo c x y b d) D = _ at hsum
      rw [core_const] at hsum
      change 5 * bad c C ≤ C.card at hcore
      omega
    · have hD26 : D.card = 26 := by omega
      have hinter := card_union_add_card_inter X Y
      change D.card + (X ∩ Y).card = X.card + Y.card at hinter
      have hdis : Disjoint X Y :=
        disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 (by omega))
      obtain ⟨b,hb⟩ := star_score c x X (fun e he => (hinc.1 he).2)
        (fun e he => noLoop e (mem_union_left _ he) x)
      obtain ⟨d,hd⟩ := star_score c y Y (fun e he => (hinc.1 he).2)
        (fun e he => noLoop e (mem_union_right _ he) y)
      let f := putTwo c x y b d
      have fX : bad f X = bad (put c x b) X := by
        apply bad_congr
        intro e he v hv
        have hny : v ≠ y := by
          rintro rfl
          exact disjoint_left.1 hdis he (hinc.2 ⟨(hinc.1 he).1,hv⟩)
        simp [f,putTwo,put,hny]
      have fY : bad f Y = bad (put c y d) Y := by
        apply bad_congr
        intro e he v hv
        have hnx : v ≠ x := by
          rintro rfl
          exact disjoint_left.1 hdis (hinc.2 ⟨(hinc.1 he).1,hv⟩) he
        simp [f,putTwo,put,hnx]
      have hsumD : bad f D = bad f X + bad f Y := by
        simp only [bad_sum, D, sum_union hdis]
      rw [fX,fY] at hsumD
      have hsum := bad_sdiff_add f hsubset
      change bad f C + bad f D = _ at hsum
      rw [show bad f C = bad c C from core_const _ _] at hsum
      change 5 * bad c C ≤ C.card at hcore
      refine ⟨b,d,?_⟩
      change bad f G.edgeFinset ≤ 25
      omega
  obtain ⟨b,d,hbd⟩ := exists_colors
  let f := putTwo c x y b d
  let S : Finset (Fin 25) := univ.filter fun v => f v = true
  refine ⟨S,?_⟩
  have eq : (G.edgeFinset.filter (fun e => ∀ u ∈ e, ∀ v ∈ e, (u ∈ S ↔ v ∈ S))) =
      G.edgeFinset.filter (mono f) := by
    apply filter_congr
    intro e _
    unfold mono
    simp only [S,mem_filter,mem_univ,true_and]
    constructor
    · intro h u hu v hv
      have he := h u hu v hv
      cases h₁ : f u <;> cases h₂ : f v <;> simp_all
    · intro h u hu v hv
      rw [h u hu v hv]
  rw [eq]
  exact hbd

end E23Clebsch

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1.H1 :=
  E23Clebsch.cut_exists
