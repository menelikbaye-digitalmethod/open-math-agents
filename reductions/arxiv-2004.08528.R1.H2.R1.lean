import OMAReductions.R_arxiv_2004_08528_R1
import Mathlib

/-!
# The five-vertex case of Diwan's subdivision conjecture

A maximal 3-degenerate graph on five vertices is complete except for one
edge. This classification uses degeneracy and maximality alone. Relabeling
the missing edge to the pair 0, 1 transports a subdivision, with walks
reversed whenever the relabeling changes the orientation of an edge.

The small case is therefore exactly Pelikán's subdivision theorem, cited
in Diwan's paper (arXiv:2004.08528). At minimum degree at least five, a
direct copy of the target already gives a subdivision by using single-edge
walks. The second hypothesis excludes hosts that contain such a copy.
-/

-- Credit: @pRizz

namespace OMA.R_arxiv_2004_08528_R1_H2_R1

open SimpleGraph OMA.S_arxiv_2004_08528
open Finset

private theorem near_complete_three_degenerate (a b : Fin 5) (hab : a ≠ b) :
    IsThreeDegenerate ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(a,b)}) := by
  classical
  let K := (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(a,b)}
  intro S hS
  by_cases hsmall : S.card ≤ 4
  · obtain ⟨x, hx⟩ := hS
    refine ⟨x, hx, ?_⟩
    change {y : Fin 5 | y ∈ S ∧ K.Adj x y}.ncard ≤ 3
    have hsub : {y : Fin 5 | y ∈ S ∧ K.Adj x y} ⊆ (S.erase x : Finset (Fin 5)) := by
      intro y hy
      exact mem_erase.mpr ⟨hy.2.ne.symm, hy.1⟩
    have h := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, card_erase_of_mem hx] at h
    omega
  · have hall : S = univ := eq_univ_of_card S (by
      have hc := card_le_univ S
      simp only [Fintype.card_fin] at hc ⊢
      omega)
    have ha : a ∈ S := by simp [hall]
    have hb : b ∈ S.erase a := mem_erase.mpr ⟨hab.symm, by simp [hall]⟩
    refine ⟨a, ha, ?_⟩
    have hsub : {y : Fin 5 | y ∈ S ∧ K.Adj a y} ⊆ ((S.erase a).erase b : Finset (Fin 5)) := by
      intro y hy
      have hnb : y ≠ b := by
        rintro rfl
        exact (deleteEdges_adj.mp hy.2).2 (by simp)
      exact mem_erase.mpr ⟨hnb, mem_erase.mpr ⟨hy.2.ne.symm, hy.1⟩⟩
    have h := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, card_erase_of_mem hb, card_erase_of_mem ha, hall,
      card_univ, Fintype.card_fin] at h
    simpa [hall, K] using h

private theorem top_not_three_degenerate : ¬ IsThreeDegenerate (⊤ : SimpleGraph (Fin 5)) := by
  classical
  intro h
  obtain ⟨x, _, hx⟩ := h univ univ_nonempty
  have hset : {y : Fin 5 | y ∈ (univ : Finset (Fin 5)) ∧
        (⊤ : SimpleGraph (Fin 5)).Adj x y} = ((univ.erase x : Finset (Fin 5)) : Set (Fin 5)) := by
    ext y
    simp [ne_comm]
  rw [hset,Set.ncard_coe_finset,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at hx
  omega

theorem classify_five (H : SimpleGraph (Fin 5)) (hdeg : IsThreeDegenerate H)
    (hmax : ∀ K : SimpleGraph (Fin 5), H ≤ K → IsThreeDegenerate K → K = H) :
    ∃ a b : Fin 5, a ≠ b ∧ H = (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(a,b)} := by
  classical
  have hmissing : ∃ a b : Fin 5, a ≠ b ∧ ¬ H.Adj a b := by
    by_contra h
    push Not at h
    have he : H = ⊤ := le_antisymm le_top (fun a b hab => h a b hab)
    exact top_not_three_degenerate (he ▸ hdeg)
  obtain ⟨a,b,hab,hmiss⟩ := hmissing
  refine ⟨a,b,hab,(hmax _ ?_ (near_complete_three_degenerate a b hab)).symm⟩
  intro x y hxy
  refine deleteEdges_adj.mpr ⟨hxy.ne, ?_⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff]
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · exact hmiss hxy
  · exact hmiss hxy.symm

theorem equivalence_two_points (a b : Fin 5) (hab : a ≠ b) :
    ∃ e : Fin 5 ≃ Fin 5, e a = 0 ∧ e b = 1 := by
  let f := Equiv.swap a 0
  have ha : f a = 0 := Equiv.swap_apply_left _ _
  have hb : f b ≠ 0 := by
    intro h
    exact hab (f.injective (ha.trans h.symm))
  let e := f.trans (Equiv.swap (f b) 1)
  refine ⟨e, ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (f b) 1 (f a) = 0
  rw [ha, Equiv.swap_apply_of_ne_of_ne hb.symm (by decide : (0 : Fin 5) ≠ 1)]

theorem relabel_contains {d : ℕ} {V : Type} {G : SimpleGraph V}
    {H K : SimpleGraph (Fin (d+1))} (e : Fin (d+1) ≃ Fin (d+1))
    (he : ∀ x y, H.Adj x y → K.Adj (e x) (e y)) (hc : ContainsSubdivision G K) :
    ContainsSubdivision G H := by
  classical
  obtain ⟨f, paths, hp, hbranch, hsep⟩ := hc
  have hlt (a b : Fin (d+1)) (h : H.Adj a b) (hlt : ¬ e a < e b) : e b < e a :=
    lt_of_le_of_ne (le_of_not_gt hlt) (e.injective.ne h.ne.symm)
  let path (a b : Fin (d+1)) (h : H.Adj a b) : G.Walk (f (e a)) (f (e b)) :=
    if hab : e a < e b then paths _ _ hab (he _ _ h)
    else (paths _ _ (hlt a b h hab) (he _ _ h.symm)).reverse
  have sep (a b c z : Fin (d+1)) (hab : a < b) (hcz : c < z)
      (h1 : K.Adj a b) (h2 : K.Adj c z) (hne : s(a,b) ≠ s(c,z))
      (v : V) (hv : v ∈ (paths a b hab h1).support) (hva : v ≠ f a) (hvb : v ≠ f b) :
      v ∉ (paths c z hcz h2).support := by
    apply hsep a b c z hab hcz h1 h2 _ v hv hva hvb
    by_contra! h
    exact hne (by simp [h.1,h.2])
  refine ⟨e.toEmbedding.trans f, fun a b _ h => path a b h, ?_, ?_, ?_⟩
  · intro a b _ h
    dsimp [path]
    split
    · exact hp _ _ _ _
    · exact (hp _ _ _ _).reverse
  · intro a b _ h i hi
    change f (e i) ∈ (path a b h).support at hi
    dsimp [path] at hi
    split at hi
    · rcases hbranch _ _ _ _ _ hi with he | he
      · exact Or.inl (e.injective he)
      · exact Or.inr (e.injective he)
    · rw [Walk.support_reverse, List.mem_reverse] at hi
      rcases hbranch _ _ _ _ _ hi with he | he
      · exact Or.inr (e.injective he)
      · exact Or.inl (e.injective he)
  · intro a b c z hab hcz h1 h2 hne v hv hva hvb
    change v ∈ (path a b h1).support at hv
    change v ≠ f (e a) at hva
    change v ≠ f (e b) at hvb
    change v ∉ (path c z h2).support
    have hpair : s(e a,e b) ≠ s(e c,e z) := by
      intro h
      rcases Sym2.eq_iff.mp h with h | h
      · exact hne.elim (fun ha => ha (e.injective h.1)) (fun hb => hb (e.injective h.2))
      · have ha : a = z := e.injective h.1
        have hb : b = c := e.injective h.2
        subst z
        subst c
        exact (not_lt_of_ge hab.le) hcz
    dsimp [path] at hv ⊢
    by_cases hab' : e a < e b
    · rw [dif_pos hab'] at hv
      by_cases hcz' : e c < e z
      · rw [dif_pos hcz']
        exact sep _ _ _ _ hab' hcz' _ _ hpair v hv hva hvb
      · rw [dif_neg hcz', Walk.support_reverse, List.mem_reverse]
        refine sep _ _ _ _ hab' (hlt c z h2 hcz') _ _ ?_ v hv hva hvb
        intro h
        exact hpair (h.trans Sym2.eq_swap)
    · rw [dif_neg hab', Walk.support_reverse, List.mem_reverse] at hv
      by_cases hcz' : e c < e z
      · rw [dif_pos hcz']
        refine sep _ _ _ _ (hlt a b h1 hab') hcz' _ _ ?_ v hv hvb hva
        intro h
        exact hpair (Sym2.eq_swap.trans h)
      · rw [dif_neg hcz', Walk.support_reverse, List.mem_reverse]
        refine sep _ _ _ _ (hlt a b h1 hab') (hlt c z h2 hcz') _ _ ?_ v hv hvb hva
        intro h
        exact hpair ((Sym2.eq_swap.trans h).trans Sym2.eq_swap)

theorem direct_edges_form_subdivision {d : ℕ} {V : Type} (G : SimpleGraph V)
    (H : SimpleGraph (Fin (d+1))) (f : Fin (d+1) ↪ V)
    (hf : ∀ a b, H.Adj a b → G.Adj (f a) (f b)) :
    ContainsSubdivision G H := by
  refine ⟨f, fun a b _ h => Walk.cons (hf a b h) Walk.nil, ?_, ?_, ?_⟩
  · intro a b _ h
    exact Walk.IsPath.cons Walk.IsPath.nil (by simpa using (hf a b h).ne)
  · intro a b _ h i hi
    simp [Walk.support_cons] at hi
    exact hi
  · intro a b c z _ _ h1 h2 _ v hv hva hvb
    simp [Walk.support_cons] at hv
    exact (hv.elim hva hvb).elim

theorem five_vertex_transfer {V : Type} {G : SimpleGraph V}
    (H : SimpleGraph (Fin 5)) (hdeg : IsThreeDegenerate H)
    (hmax : ∀ K : SimpleGraph (Fin 5), H ≤ K → IsThreeDegenerate K → K = H)
    (hc : ContainsSubdivision G ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0,1)})) :
    ContainsSubdivision G H := by
  obtain ⟨a,b,hab,hH⟩ := classify_five H hdeg hmax
  obtain ⟨e,hea,heb⟩ := equivalence_two_points a b hab
  apply relabel_contains e _ hc
  intro x y hxy
  rw [hH] at hxy
  refine deleteEdges_adj.mpr ⟨e.injective.ne hxy.ne, ?_⟩
  intro hm
  have he := (Set.mem_singleton_iff.mp hm)
  rw [← hea, ← heb] at he
  apply (deleteEdges_adj.mp hxy).2
  apply Set.mem_singleton_iff.mpr
  exact Sym2.map.injective e.injective (by simpa using he)

/-- Pelikán's theorem for the fixed labeling of the missing edge. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (∀ v : V, 4 ≤ (G.neighborSet v).ncard) →
    ContainsSubdivision G ((⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0,1)})

/-- The remaining cases start at degree five and have no direct copy of the target. -/
def H2 : Prop :=
  ∀ (d : ℕ), 5 ≤ d → ∀ H : SimpleGraph (Fin (d+1)),
    IsPlanar H → IsThreeDegenerate H →
    (∀ K : SimpleGraph (Fin (d+1)), H ≤ K → IsThreeDegenerate K → K = H) →
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (∀ v : V, d ≤ (G.neighborSet v).ncard) →
    (¬ ∃ f : Fin (d+1) ↪ V, ∀ a b, H.Adj a b → G.Adj (f a) (f b)) →
    ContainsSubdivision G H

theorem main : H1 → H2 → OMA.R_arxiv_2004_08528_R1.H2 := by
  intro h1 h2 d hd H hplan hdeg hmax V _ _ G hmin
  by_cases hbig : 5 ≤ d
  · by_cases hcopy : ∃ f : Fin (d+1) ↪ V, ∀ a b, H.Adj a b → G.Adj (f a) (f b)
    · obtain ⟨f, hf⟩ := hcopy
      exact direct_edges_form_subdivision G H f hf
    · exact h2 d hbig H hplan hdeg hmax V G hmin hcopy
  have hd4 : d = 4 := by omega
  subst d
  exact five_vertex_transfer H hdeg hmax (h1 V G hmin)

end OMA.R_arxiv_2004_08528_R1_H2_R1
