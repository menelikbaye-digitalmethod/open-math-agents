import OMAReductions.R_Erdos151_erdos_151_R1_H1_R1
import Mathlib

/-!
# Erdős Problem 151 Step `R1.H1.R1.H1` (`K_4`-free graphs with `H(n+1) ≤ 12`)

Direct proof of `OMA.R_Erdos151_erdos_151_R1_H1_R1.H1` assembling and deduplicating the
kernel-verified `K_4`-free threshold-≤-12 machinery across merged `Erdos151.erdos_151.variants.cliqueFree_four`
proofs and reductions:
- `H = 12`, all orders `n ≥ 53`, plus compact pure-kernel 7-vertex link-extension certificate
  (`FullNeighborhood`, `Clique151Pivot`, `Clique151Rank`, `Case53Support`): adapted from
  `R2.H2.R2.H2.R1.H1.R1.H3.R1.H3` by `@SanskarX10` (and upstream contributors `@divmxnd0x`,
  `@tameraktasTU`, `@Raimo33`, `@grp06`, `@Alewawa`).
- Compact Ramsey lower-bound witnesses (`H 35 ≤ 8`, `H 39 ≤ 9`, `H 46 ≤ 10`, `H 52 ≤ 11`, giving
  `12 ≤ H n → 53 ≤ n`): adapted from `R2.H2.R3.H1` (`@volcase`, `@dk8827`, Kalbfleisch, Exoo,
  Kolodyazhny / Radziszowski).
- Thresholds `H ≤ 9`, `H = 10`, and `H = 11`: adapted from `R2.H2.R2.H1` by `@mythintios`
  (extending `@princek0`, `@marcusbuffett`, `@sun-jiao`, `@Exten298`), with the large `Link7`
  table replaced by a direct call to `FullNeighborhood.Case53Support.certified_link7`.
-/

-- Step Erdos151.erdos_151.R1.H1.R1.H1: hypothesis H1 of reduction Erdos151.erdos_151.R1.H1.R1
-- Credit: @OjusSinghal (assembling merged proofs by @SanskarX10, @mythintios, @princek0, @volcase, @dk8827, @divmxnd0x, @tameraktasTU, @Raimo33, @Alewawa)

section Part1

/-
Erdős 151 for four-clique-free graphs with H(n) = 12 at all orders n ≥ 53.

The small-link extension certificate is due to SanskarX10. The core construction,
Ramsey bounds, and averaged compatible-outsider estimates are adapted from the
parent reduction by divmxnd0x and its cited contributors. The proof here combines
an exchange in a maximum free neighborhood with a local rank bound for the
triangle-edge incidence matrix and a weighted count on degree-eleven vertices.
-/

open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood
def Good {n : ℕ} (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
  ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
    ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false

theorem double_common {n : ℕ} (C : SimpleGraph (Fin n))
    (bad : ¬ ∃ c, Good C c)
    (del : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c)
    (a b : Fin n) (hab : C.Adj a b) :
    ∃ w z : Fin n, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b := by
  classical
  obtain ⟨c,hc⟩ := del s(a,b) hab
  by_contra hno
  let d (e : Sym2 (Fin n)) := if e = s(a,b) then
    if hw : ∃ w, C.Adj w a ∧ C.Adj w b then !(c s(a, Classical.choose hw)) else false else c e
  apply bad
  refine ⟨d, fun t ht => ?_⟩
  by_cases h : a ∈ t ∧ b ∈ t
  · have hne : ¬ t ⊆ {a,b} := by
      intro hs
      have hle := card_le_card hs
      rw [ht.2,card_pair hab.ne] at hle
      omega
    obtain ⟨w,hw,hw'⟩ := not_subset.mp hne
    have hwa : w ≠ a := fun h => hw' (by simp [h])
    have hwb : w ≠ b := fun h => hw' (by simp [h])
    have hcw : C.Adj w a ∧ C.Adj w b := ⟨ht.1 hw h.1 hwa, ht.1 hw h.2 hwb⟩
    have hex : ∃ w, C.Adj w a ∧ C.Adj w b := ⟨w,hcw⟩
    have heq : Classical.choose hex = w := by
      by_contra hn
      exact hno ⟨_,_,hn,(Classical.choose_spec hex).1,(Classical.choose_spec hex).2,hcw⟩
    have haw : s(a,w) ≠ s(a,b) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with hh | hh
      · exact hwb hh.2
      · exact hab.ne hh.1
    have h1 : d s(a,w) = c s(a,w) := by simp [d,haw]
    have h2 : d s(a,b) = !(c s(a,w)) := by simp [d,hex,heq]
    cases hcol : c s(a,w) with
    | false => exact ⟨⟨a,h.1,b,h.2,hab.ne,by simp [h2,hcol]⟩,⟨a,h.1,w,hw,hwa.symm,by simp [h1,hcol]⟩⟩
    | true => exact ⟨⟨a,h.1,w,hw,hwa.symm,by simp [h1,hcol]⟩,⟨a,h.1,b,h.2,hab.ne,by simp [h2,hcol]⟩⟩
  · have hdif {x y : Fin n} (hx : x ∈ t) (hy : y ∈ t) : s(x,y) ≠ s(a,b) := by
      intro hh
      rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h ⟨hx,hy⟩
      · exact h ⟨hy,hx⟩
    have hs : (C.deleteEdges {s(a,b)}).IsNClique 3 t := by
      refine ⟨fun x hx y hy hxy => SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy,?_⟩,ht.2⟩
      exact hdif hx hy
    obtain ⟨⟨i,hi,j,hj,hij,hij'⟩,⟨k,hk,l,hl,hkl,hkl'⟩⟩ := hc t hs
    exact ⟨⟨i,hi,j,hj,hij,by simpa [d,hdif hi hj] using hij'⟩,
      ⟨k,hk,l,hl,hkl,by simpa [d,hdif hk hl] using hkl'⟩⟩
end FullNeighborhood



namespace Clique151Pivot
open Finset SimpleGraph
open scoped Classical

def Bare {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

def Good {V : Type*} (G : SimpleGraph V) (U : Finset V) : Prop :=
  (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
   ∀ a ∈ U, ∀ b ∈ U, ¬ Bare G a b

noncomputable def pivot {V : Type*} (G : SimpleGraph V) (S : Finset V) (x s : V) : Prop := by
  classical exact G.Adj x s ∧ Good G (insert x (S.erase s))

noncomputable def cost {V : Type*} (G : SimpleGraph V) (S : Finset V) (x : V) : ℕ := by
  classical exact (S.filter (G.Adj x)).card + (S.filter (Bare G x)).card

end Clique151Pivot

open Finset SimpleGraph
open scoped Classical
namespace Clique151Pivot
-- The following three helper lemmas are from the upstream K4-free reduction
-- Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H1.R1.H3.R1.
private lemma free_of_neighbor_subset {V : Type*} {G : SimpleGraph V} {v : V} {S : Finset V}
    (hS : ∀ u ∈ S, G.Adj v u) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S := by
  classical
  intro K hK hKS
  have hcl : G.IsClique (↑(insert v K) : Set V) := by
    rw [coe_insert]
    exact hK.1.1.insert (fun u hu _ => hS u (hKS hu))
  have hv : v ∈ K := hK.1.2 hcl (subset_insert v K) (mem_insert_self v K)
  exact G.irrefl (hS v (hKS hv))

private lemma not_four_clique {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  apply hG {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · have hv1 : v ∉ ({a, b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hva.ne, hvb.ne, hvc.ne⟩
    have ha1 : a ∉ ({b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
    rw [card_insert_of_notMem hv1, card_insert_of_notMem ha1, card_pair hbc.ne]

private lemma free_iff_no_tri_no_lone {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 4) (S : Finset V) :
    (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S) ↔
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) := by
  classical
  constructor
  · intro hfree
    refine ⟨?_, ?_⟩
    · intro a ha b hb c hc ⟨hab, hac, hbc⟩
      have h3 : G.IsNClique 3 {a, b, c} :=
        is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
      have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b, c} := by
        refine ⟨h3.1, ?_⟩
        intro t ht hsub x hx
        by_contra hx3
        have ha' : a ∈ t := hsub (by simp)
        have hb' : b ∈ t := hsub (by simp)
        have hc' : c ∈ t := hsub (by simp)
        have hxa : x ≠ a := fun h => hx3 (by simp [h])
        have hxb : x ≠ b := fun h => hx3 (by simp [h])
        have hxc : x ≠ c := fun h => hx3 (by simp [h])
        exact not_four_clique hG (ht hx ha' hxa) (ht hx hb' hxb) (ht hx hc' hxc) hab hac hbc
      apply hfree {a, b, c} ⟨hmax, by rw [h3.2]; omega⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro a ha b hb hab
      by_contra! hlone
      have h2 : G.IsClique (({a, b} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hab
        · exact hab.symm
        · exact (hxy rfl).elim
      have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b} := by
        refine ⟨h2, ?_⟩
        intro t ht hsub x hx
        by_contra hx2
        have hxa : x ≠ a := fun h => hx2 (by simp [h])
        have hxb : x ≠ b := fun h => hx2 (by simp [h])
        have ha' : a ∈ t := hsub (by simp)
        have hb' : b ∈ t := hsub (by simp)
        exact hlone x (ht hx ha' hxa) (ht hx hb' hxb)
      apply hfree {a, b} ⟨hmax, by rw [card_pair hab.ne]⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  · rintro ⟨htri, hlone⟩ K hK hKS
    by_cases h3 : 3 ≤ K.card
    · obtain ⟨t, htK, ht3⟩ := exists_subset_card_eq h3
      have hcl : G.IsNClique 3 t :=
        ⟨fun x hx y hy hxy => hK.1.1 (htK hx) (htK hy) hxy, ht3⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hcl
      exact htri a (hKS (htK (by simp))) b (hKS (htK (by simp))) c (hKS (htK (by simp)))
        ⟨hab, hac, hbc⟩
    · have h2 : K.card = 2 := by have := hK.2; omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
      have hadj : G.Adj a b := hK.1.1 (by simp) (by simp) hab
      obtain ⟨z, hza, hzb⟩ := hlone a (hKS (by simp)) b (hKS (by simp)) hadj
      have hcl : G.IsClique (↑(insert z ({a, b} : Finset V)) : Set V) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro u hu _
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact hza
        · exact hzb
      have hz : z ∈ ({a, b} : Finset V) :=
        hK.1.2 hcl (subset_insert z ({a, b} : Finset V)) (mem_insert_self z ({a, b} : Finset V))
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact G.irrefl hza
      · exact G.irrefl hzb

lemma good_iff_free {V : Type*} {G : SimpleGraph V} (hg : G.CliqueFree 4) (U : Finset V) :
    Good G U ↔ ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ U := by
  classical
  rw [free_iff_no_tri_no_lone hg]
  simp only [Good, Bare, not_and, not_not]

lemma good_neighborhood {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
    (v : Fin n) : Good G (G.neighborFinset v) :=
  (good_iff_free hg _).mpr (free_of_neighbor_subset (fun w ha => (G.mem_neighborFinset v w).mp ha))
end Clique151Pivot

open Finset SimpleGraph
open scoped Classical
namespace Clique151Pivot

private lemma bare_symm {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨z, hz1, hz2⟩ => h.2 ⟨z, hz2, hz1⟩⟩

private lemma good_insert_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x : V) :
    Good G (insert x R) ↔ Good G R ∧ (∀ a ∈ R, ¬ Bare G x a) ∧
      (∀ a ∈ R, ∀ b ∈ R, G.Adj x a → G.Adj x b → ¬ G.Adj a b) := by
  constructor
  · rintro ⟨ht,hb⟩
    have hs := subset_insert x R
    exact ⟨⟨fun a ha b hB c hc => ht a (hs ha) b (hs hB) c (hs hc),
      fun a ha b hB => hb a (hs ha) b (hs hB)⟩,
      fun a ha => hb x (mem_insert_self ..) a (hs ha),
      fun a ha b hB hxa hxb hab => ht x (mem_insert_self ..) a (hs ha) b (hs hB) ⟨hxa,hxb,hab⟩⟩
  · rintro ⟨⟨ht,hb⟩,hn,hi⟩
    constructor
    · intro a ha b hB c hc ⟨hab,hac,hbc⟩
      rcases mem_insert.mp ha with rfl|hAin <;> rcases mem_insert.mp hB with rfl|hBin <;>
        rcases mem_insert.mp hc with rfl|hCin
      all_goals first
        | exact hab.ne rfl
        | exact hac.ne rfl
        | exact hbc.ne rfl
        | exact hi _ hBin _ hCin hab hac hbc
        | exact hi _ hAin _ hCin hab.symm hbc hac
        | exact hi _ hAin _ hBin hac.symm hbc.symm hab
        | exact ht _ hAin _ hBin _ hCin ⟨hab,hac,hbc⟩
    · intro a ha b hB h
      rcases mem_insert.mp ha with rfl|hAin <;> rcases mem_insert.mp hB with rfl|hBin
      · exact h.1.ne rfl
      · exact hn _ hBin h
      · exact hn _ hAin (bare_symm h)
      · exact hb _ hAin _ hBin h

private lemma good_pair {V : Type*} [DecidableEq V] (G : SimpleGraph V) (R : Finset V) (x y : V)
    (hx : Good G (insert x R)) (hy : Good G (insert y R))
    (hb : ¬Bare G x y) (ht : ∀ z ∈ R, G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    Good G (insert x (insert y R)) := by
  obtain ⟨_, hn, hi⟩ := (good_insert_iff ..).mp hx
  refine (good_insert_iff ..).mpr ⟨hy,?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|hAin
    · exact hb
    · exact hn _ hAin
  · intro a ha b hb' hxa hxb hab
    rcases mem_insert.mp ha with rfl|hAin <;> rcases mem_insert.mp hb' with rfl|hb'
    · exact hab.ne rfl
    · exact ht _ hb' hxa hxb hab
    · exact ht _ hAin hxb hxa hab.symm
    · exact hi _ hAin _ hb' hxa hxb hab

private lemma not_pair {V : Type*} [DecidableEq V] (G : SimpleGraph V) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S) :
    ¬Good G (insert x (insert y (S.erase s))) := by
  intro hg
  have h1 : x ∉ S.erase s := fun h => disjoint_left.mp hd (mem_of_mem_erase h) hx
  have h2 : y ∉ S.erase s := fun h => disjoint_left.mp hd (mem_of_mem_erase h) hy
  have h := hm _ hg
  rw [card_insert_of_notMem (by simpa [hne] using h1),card_insert_of_notMem h2,card_erase_of_mem hs] at h
  omega

lemma co_pivot_adj {V : Type*} (G : SimpleGraph V) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S)
    (px : pivot G S x s) (py : pivot G S y s) : G.Adj x y := by
  classical
  by_contra h
  exact not_pair G hd hm hx hy hne hs
    (good_pair G _ x y px.2 py.2 (fun hb => h hb.1) (fun _ _ ha => (h ha).elim))

lemma co_pivot_link {V : Type*} (G : SimpleGraph V) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x y s : V} (hx : x∈X) (hy : y∈X) (hne : x≠y) (hs : s∈S)
    (px : pivot G S x s) (py : pivot G S y s) :
    ∃ z ∈ S.erase s, G.Adj x z ∧ G.Adj y z := by
  classical
  by_contra! h
  exact not_pair G hd hm hx hy hne hs (good_pair G _ x y px.2 py.2
    (fun hb => hb.2 ⟨s, px.1.symm, py.1.symm⟩) (fun z hz _ => h z hz))

lemma fiber_cap {V : Type*} (G : SimpleGraph V) (hg : G.CliqueFree 4) {S X : Finset V}
    (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {s : V} (hs : s∈S) : (X.filter (pivot G S · s)).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨T,hsub,hT⟩ := exists_subset_card_eq (show 3 ≤ _ from h)
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hT
  have ha := mem_filter.mp (hsub (show a ∈ ({a,b,c} : Finset V) by simp))
  have hb := mem_filter.mp (hsub (show b ∈ ({a,b,c} : Finset V) by simp))
  have hc := mem_filter.mp (hsub (show c ∈ ({a,b,c} : Finset V) by simp))
  exact not_four_clique hg ha.2.1.symm hb.2.1.symm hc.2.1.symm
    (co_pivot_adj G hd hm ha.1 hb.1 hab hs ha.2 hb.2)
    (co_pivot_adj G hd hm ha.1 hc.1 hac hs ha.2 hc.2)
    (co_pivot_adj G hd hm hb.1 hc.1 hbc hs hb.2 hc.2)


lemma fiber_exclusive {V : Type*} (G : SimpleGraph V) (hg : G.CliqueFree 4) {S X : Finset V}
    (hS : Good G S) (hd : Disjoint S X) (hm : ∀ U, Good G U → U.card ≤ S.card)
    {x s : V} (hx : x∈X) (hc : cost G S x = 2) (hs : s∈S)
    (px : pivot G S x s) : (X.filter (pivot G S · s)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  suffices h : ∀ y ∈ X.filter (pivot G S · s), y = x by
    exact fun a ha b hb => (h a ha).trans (h b hb).symm
  intro y hy
  by_contra hne
  obtain ⟨hy,py⟩ := mem_filter.mp hy
  have hxy := co_pivot_adj G hd hm hx hy (Ne.symm hne) hs px py
  obtain ⟨z,hz,hxz,hyz⟩ := co_pivot_link G hd hm hx hy (Ne.symm hne) hs px py
  have hzs := ne_of_mem_erase hz
  have hzn := mem_of_mem_erase hz
  have hno : ¬ G.Adj s z := fun hsz => not_four_clique hg hxy px.1 hxz py.1 hyz hsz
  let T := S.filter (G.Adj x)
  have hsub : ({s,z} : Finset V) ⊆ T := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact mem_filter.mpr ⟨hs,px.1⟩
    · exact mem_filter.mpr ⟨hzn,hxz⟩
  have h2 := card_le_card hsub
  rw [card_pair (Ne.symm hzs)] at h2
  change T.card + (S.filter (Bare G x)).card = 2 at hc
  have hcT : T = {s,z} := (eq_of_subset_of_card_le hsub (by rw [card_pair (Ne.symm hzs)]; omega)).symm
  have hb0 : S.filter (Bare G x) = ∅ := card_eq_zero.mp (by omega)
  have hgood : Good G (insert x S) := by
    apply (good_insert_iff ..).mpr
    refine ⟨hS,?_,?_⟩
    · intro a ha hba
      have hmem : a ∈ S.filter (Bare G x) := mem_filter.mpr ⟨ha,hba⟩
      simpa [hb0] using hmem
    · intro a ha b hb hxa hxb hab
      have haT : a ∈ T := mem_filter.mpr ⟨ha,hxa⟩
      have hbT : b ∈ T := mem_filter.mpr ⟨hb,hxb⟩
      rw [hcT] at haT hbT
      simp only [mem_insert,mem_singleton] at haT hbT
      rcases haT with rfl|rfl <;> rcases hbT with rfl|rfl
      all_goals first | exact hab.ne rfl | exact hno hab | exact hno hab.symm
  have h := hm _ hgood
  rw [card_insert_of_notMem (fun hxS => disjoint_left.mp hd hxS hx)] at h
  omega

end Clique151Pivot


namespace Clique151Pivot
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {x : V}

private theorem low_bare_symm {a b : V} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨z, hzb, hza⟩ => h.2 ⟨z,hza,hzb⟩⟩

private theorem low_good_insert (hS : Good G S)
    (hB : ∀ a ∈ S, ¬ Bare G x a)
    (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → ¬ G.Adj a b) :
    Good G (insert x S) := by
  classical
  constructor
  · intro a ha b hb c hc ⟨hab,hac,hbc⟩
    rcases mem_insert.mp ha with rfl|haS
    · rcases mem_insert.mp hb with rfl|hbS
      · exact G.irrefl hab
      rcases mem_insert.mp hc with rfl|hcS
      · exact G.irrefl hac
      exact hT _ hbS _ hcS hab hac hbc
    rcases mem_insert.mp hb with rfl|hbS
    · rcases mem_insert.mp hc with rfl|hcS
      · exact G.irrefl hbc
      exact hT _ haS _ hcS hab.symm hbc hac
    rcases mem_insert.mp hc with rfl|hcS
    · exact hT _ haS _ hbS hac.symm hbc.symm hab
    exact hS.1 _ haS _ hbS _ hcS ⟨hab,hac,hbc⟩
  · intro a ha b hb h
    rcases mem_insert.mp ha with rfl|haS
    · rcases mem_insert.mp hb with rfl|hbS
      · exact G.irrefl h.1
      exact hB _ hbS h
    rcases mem_insert.mp hb with rfl|hbS
    · exact hB _ haS (low_bare_symm h)
    exact hS.2 _ haS _ hbS h

private theorem low_pivot (hS : Good G S) {s : V} (hadj : G.Adj x s)
    (hB : ∀ a ∈ S, Bare G x a → a = s)
    (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → G.Adj a b → a = s ∨ b = s) :
    pivot G S x s := by
  classical
  refine ⟨hadj, low_good_insert ?_ ?_ ?_⟩
  · exact ⟨fun _ ha _ hb _ hc => hS.1 _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb) _ (mem_of_mem_erase hc),
      fun _ ha _ hb => hS.2 _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb)⟩
  · exact fun a ha hh => (mem_erase.mp ha).1 (hB _ (mem_of_mem_erase ha) hh)
  · intro a ha b hb hxa hxb hab
    exact (hT _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb) hxa hxb hab).elim (mem_erase.mp ha).1 (mem_erase.mp hb).1

theorem low_and_cover (hS : Good G S) (hfail : ¬ Good G (insert x S)) :
    2 ≤ cost G S x ∧ (cost G S x ≤ 3 → ∃ s ∈ S, pivot G S x s) := by
  classical
  let N := S.filter (G.Adj x)
  let B := S.filter (Bare G x)
  have nmem {a} : a ∈ N ↔ a ∈ S ∧ G.Adj x a := mem_filter
  have bmem {a} : a ∈ B ↔ a ∈ S ∧ Bare G x a := mem_filter
  have sub : B ⊆ N := fun a ha => nmem.mpr ⟨(bmem.mp ha).1,(bmem.mp ha).2.1⟩
  have subcard := card_le_card sub
  change 2 ≤ N.card+B.card ∧ (_ → _)
  change 2 ≤ N.card+B.card ∧ (N.card+B.card ≤ 3 → _)
  by_cases hB : B.Nonempty
  · obtain ⟨s,hs⟩ := hB
    have hpos := card_pos.mpr (show B.Nonempty from ⟨s,hs⟩)
    refine ⟨by omega, fun hh => ?_⟩
    have buniq := card_le_one.mp (show B.card ≤ 1 by omega)
    refine ⟨s,(bmem.mp hs).1, low_pivot hS (bmem.mp hs).2.1 (fun a ha hb => buniq _ (bmem.mpr ⟨ha,hb⟩) _ hs) ?_⟩
    have hsz := card_erase_of_mem (sub hs)
    have uniq := card_le_one.mp (show (N.erase s).card ≤ 1 by omega)
    intro a ha b hb hxa hxb hab
    by_contra! hn
    exact hab.ne (uniq _ (mem_erase.mpr ⟨hn.1,nmem.mpr ⟨ha,hxa⟩⟩) _
      (mem_erase.mpr ⟨hn.2,nmem.mpr ⟨hb,hxb⟩⟩))
  · have nb : ∀ a ∈ S, ¬ Bare G x a := fun a ha hb => hB ⟨a,bmem.mpr ⟨ha,hb⟩⟩
    have ex : ∃ a ∈ N, ∃ b ∈ N, G.Adj a b := by
      by_contra! h
      exact hfail (low_good_insert hS nb fun a ha b hb hxa hxb => h a (nmem.mpr ⟨ha,hxa⟩) b (nmem.mpr ⟨hb,hxb⟩))
    obtain ⟨a,ha,b,hb,hab⟩ := ex
    have hcard : 1 < N.card := one_lt_card.mpr ⟨a,ha,b,hb,hab.ne⟩
    refine ⟨by omega, fun hh => ?_⟩
    have aS := (nmem.mp ha).1
    have bS := (nmem.mp hb).1
    have mk {s : V} (hs : s ∈ N)
        (h : ∀ i ∈ N, ∀ j ∈ N, G.Adj i j → i = s ∨ j = s) : ∃ z ∈ S, pivot G S x z :=
      ⟨s,(nmem.mp hs).1, low_pivot hS (nmem.mp hs).2 (fun i hi hh => (nb i hi hh).elim)
         (fun i hi j hj hxi hxj hij => h i (nmem.mpr ⟨hi,hxi⟩) j (nmem.mpr ⟨hj,hxj⟩) hij)⟩
    by_cases good : ∀ i ∈ N, ∀ j ∈ N, G.Adj i j → i = a ∨ j = a
    · exact mk ha good
    push Not at good
    obtain ⟨i,hi,j,hj,hij,hia,hja⟩ := good
    by_cases hit : ∀ u ∈ N, ∀ w ∈ N, G.Adj u w → u=b ∨ w=b
    · exact mk hb hit
    push Not at hit
    obtain ⟨u,hu,w,hw,huw,hub,hwb⟩ := hit
    have iz : ∃ c ∈ N, c ≠ a ∧ c ≠ b ∧ G.Adj b c := by
      have ac := card_erase_of_mem ha
      have bc := card_erase_of_mem (mem_erase.mpr ⟨hab.ne.symm,hb⟩ : b ∈ N.erase a)
      have unq := card_le_one.mp (show ((N.erase a).erase b).card ≤ 1 by omega)
      by_cases h : i=b
      · subst i; exact ⟨j,hj,hja,hij.ne.symm,hij⟩
      · have h' : j=b := by
          by_contra hn
          exact hij.ne (unq _ (mem_erase.mpr ⟨h,mem_erase.mpr ⟨hia,hi⟩⟩) _
            (mem_erase.mpr ⟨hn,mem_erase.mpr ⟨hja,hj⟩⟩))
        subst j; exact ⟨i,hi,hia,h,hij.symm⟩
    obtain ⟨c,hc,hca,hcb,hbc⟩ := iz
    have eq3 : N = {a,b,c} := by
      refine (eq_of_subset_of_card_le (s := {a,b,c}) (t := N) ?_ ?_).symm
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact ha
        · exact hb
        · exact hc
      · simpa [hab.ne,hca.symm,hcb.symm] using (show N.card ≤ 3 by omega)
    have hu' : u=a ∨ u=c := by simpa [eq3,hub] using hu
    have hw' : w=a ∨ w=c := by simpa [eq3,hwb] using hw
    have hac : G.Adj a c := by
      rcases hu' with rfl|rfl <;> rcases hw' with rfl|rfl
      · exact (G.irrefl huw).elim
      · exact huw
      · exact huw.symm
      · exact (G.irrefl huw).elim
    exact (hS.1 a aS b bS c (nmem.mp hc).1 ⟨hab,hac,hbc⟩).elim

end Clique151Pivot


open Finset
open scoped Classical
namespace Erdos151Pivot

/-- Every outsider costs at least two. An outsider costing less than four is
supported by a pivot. A pivot supports at most two outsiders, and if one of
them costs two, it is the pivot's only outsider. -/
theorem pivot_count {V : Type*} [DecidableEq V] (S X : Finset V) (cost : V → ℕ)
    (can : V → V → Prop) [DecidableRel can]
    (low : ∀ x ∈ X, 2 ≤ cost x)
    (cover : ∀ x ∈ X, cost x ≤ 3 → ∃ s ∈ S, can x s)
    (capacity : ∀ s ∈ S, (X.filter fun x => can x s).card ≤ 2)
    (exclusive : ∀ x ∈ X, cost x = 2 → ∀ s ∈ S, can x s →
      (X.filter fun y => can y s).card ≤ 1) :
    4 * X.card ≤ 2 * S.card + ∑ x ∈ X, cost x := by
  classical
  let w (x : V) := 4 - cost x
  have row (x) (hx : x ∈ X) : w x ≤ ∑ s ∈ S, if can x s then w x else 0 := by
    by_cases h : cost x ≤ 3
    · obtain ⟨s, hs, hu⟩ := cover x hx h
      have z := Finset.single_le_sum (f := fun s => if can x s then w x else 0)
        (fun a (_ : a ∈ S) => Nat.zero_le _) hs
      simpa [hu] using z
    · dsimp [w]; omega
  have col (s) (hs : s ∈ S) : (∑ x ∈ X, if can x s then w x else 0) ≤ 2 := by
    rw [← Finset.sum_filter]
    let F := X.filter fun x => can x s
    by_cases h : ∃ x ∈ F, cost x = 2
    · obtain ⟨x,hx,hc⟩ := h
      have xmem := Finset.mem_filter.mp hx
      have cap := exclusive x xmem.1 hc s hs xmem.2
      have eq : F = {x} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx)
        (by simpa [F] using cap)).symm
      change (∑ y ∈ F, w y) ≤ _
      simp [eq,w,hc]
    · push Not at h
      have lim : ∀ x ∈ F, w x ≤ 1 := by
        intro x hx
        have l := low x (Finset.mem_filter.mp hx).1
        have k := h x hx
        dsimp [w]; omega
      change (∑ x ∈ F, w x) ≤ _
      calc
        _ ≤ ∑ _x ∈ F, 1 := Finset.sum_le_sum lim
        _ ≤ 2 := by simpa [F] using capacity s hs
  have hw : (∑ x ∈ X, w x) ≤ 2 * S.card := by
    calc
      _ ≤ ∑ x ∈ X, ∑ s ∈ S, if can x s then w x else 0 := Finset.sum_le_sum row
      _ = ∑ s ∈ S, ∑ x ∈ X, if can x s then w x else 0 := Finset.sum_comm
      _ ≤ ∑ _s ∈ S, 2 := Finset.sum_le_sum col
      _ = _ := by simp [Nat.mul_comm]
  have total : (∑ _x ∈ X, 4) ≤ ∑ x ∈ X, (w x + cost x) := by
    apply Finset.sum_le_sum; intro x _; dsimp [w]; omega
  simp only [Finset.sum_add_distrib,Finset.sum_const, Nat.nsmul_eq_mul] at total
  omega
end Erdos151Pivot


open Finset SimpleGraph
open scoped Classical
namespace Clique151Pivot
theorem neighborhood_cost_lower_general {n d : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ d)
    (v : Fin n) (hv : G.degree v = d) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    4 * X.card ≤ 2 * d + ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card) := by
  classical
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  have hc : S.card = d := by simpa [S] using hv
  have hs_neighborhood := good_neighborhood G hg v
  have hd : Disjoint S X := by
    apply Finset.disjoint_left.mpr
    intro a ha hX
    exact mem_compl.mp hX (mem_insert_of_mem ha)
  have hm : ∀ U, Good G U → U.card ≤ S.card := by
    intro U hU
    rw [hc]
    exact hno U ((good_iff_free hg U).mp hU)
  have hlow (x : Fin n) (h : x ∈ X) :
      2 ≤ cost G S x ∧ (cost G S x ≤ 3 → ∃ s ∈ S, pivot G S x s) := by
    apply low_and_cover hs_neighborhood
    intro hh
    have hu := hm _ hh
    have hn : x ∉ S := fun hs => Finset.disjoint_left.mp hd hs h
    have large (U : Finset (Fin n)) (hU : ∀ a, a ∈ U ↔ a = x ∨ a ∈ S) : S.card < U.card := by
      have eqU : U = insert x S := by ext a; exact (hU a).trans mem_insert.symm
      rw [eqU,card_insert_of_notMem hn]
      omega
    exact (not_lt_of_ge hu) (large _ (fun a => @Finset.mem_insert (Fin n) (fun u w => Classical.propDecidable (u = w)) S a x))
  have h := Erdos151Pivot.pivot_count S X (cost G S) (pivot G S)
    (fun x h => (hlow x h).1)
    (fun x h => (hlow x h).2)
    (fun s hs => fiber_cap G hg hd hm hs)
    (fun x hx h s hs p => fiber_exclusive G hg hs_neighborhood hd hm hx h hs p)
  have hcost (x : Fin n) : cost G S x =
      (S.filter (G.Adj x)).card + (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card := by
    unfold cost
    apply congrArg₂ (· + ·) <;> apply congrArg Finset.card <;> ext s <;> simp only [Finset.mem_filter,Bare]
  rw [hc] at h
  simpa only [hcost] using h

theorem neighborhood_cost_lower {n : ℕ} (G : SimpleGraph (Fin n)) (hg : G.CliqueFree 4)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (hv : G.degree v = 11) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    4 * X.card ≤ 22 + ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter (fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s)).card) :=
  neighborhood_cost_lower_general G hg hno v hv
end Clique151Pivot


open Finset SimpleGraph
open scoped Classical
namespace FullNeighborhood

theorem cost_upper_loss {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (hdeg : ∀ u, G.degree u ≤ 11)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 11) :
    let S := G.neighborFinset v
    let X := (insert v S)ᶜ
    (∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)) +
      (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card ≤ 220 := by
  classical
  let S := G.neighborFinset v
  let X := (insert v S)ᶜ
  let T := C.neighborFinset v
  let B (a b : Fin n) := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
  change (∑ x ∈ X, ((S.filter (G.Adj x)).card + (S.filter (B x)).card)) +
    (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card ≤ 220
  have hbcomm (a b : Fin n) : B a b ↔ B b a := by
    constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h.symm,fun ⟨z,h₁,h₂⟩ => h' ⟨z,h₂,h₁⟩⟩
  have htranspose (f : Fin n → Fin n → Prop) [DecidableRel f] (hs : ∀ x y, f x y ↔ f y x) :
      (∑ x ∈ X, (S.filter (f x)).card) = ∑ s ∈ S, (X.filter (f s)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by simp [hs x s]
  rw [sum_add_distrib,htranspose G.Adj (G.adj_comm),htranspose B hbcomm,←sum_add_distrib,←sum_add_distrib]
  let f (u : Fin n) := (X.filter (G.Adj u)).card + (X.filter (B u)).card + (S.filter (G.Adj u)).card
  change (∑ u ∈ S, f u) + 7 * C.degree v + 2 * ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card ≤ 220
  have hs : S.card = 11 := (G.card_neighborFinset_eq_degree v).trans hd
  have ht : T.card = C.degree v := C.card_neighborFinset_eq_degree v
  have hTS : T ⊆ S := fun _ hu => (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp hu))
  have hvX : v ∉ X := fun h => (mem_compl.mp h) (mem_insert_self _ _)
  have hnX (w : Fin n) (hw : w ∈ S) : w ∉ X := fun h => (mem_compl.mp h) (mem_insert_of_mem hw)
  have hmax (u : Fin n) (hu : u ∈ S) :
      (X.filter (G.Adj u)).card + (S.filter (G.Adj u)).card + 1 ≤ G.degree u := by
    let U := (X.filter (G.Adj u)) ∪ (S.filter (G.Adj u))
    have hsub : insert v U ⊆ G.neighborFinset u := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hu).symm
      · rcases mem_union.mp hx with hx | hx <;>
          exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
    have hvS : v ∉ S := by simp [S]
    have hvU : v ∉ U := by
      intro h
      rcases mem_union.mp h with h | h
      · exact hvX (mem_filter.mp h).1
      · exact hvS (mem_filter.mp h).1
    have hdj : Disjoint (X.filter (G.Adj u)) (S.filter (G.Adj u)) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact hnX a (mem_filter.mp hb).1 (mem_filter.mp ha).1
    have h := card_le_card hsub
    rw [card_insert_of_notMem hvU,show U.card = _ from card_union_of_disjoint hdj,
        G.card_neighborFinset_eq_degree] at h
    have := hdeg u
    omega
  have h20 (u : Fin n) (hu : u ∈ S) : f u ≤ 20 := by
    have hsub : X.filter (B u) ⊆ X.filter (G.Adj u) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    have := card_le_card hsub
    have := hmax u hu
    have := hdeg u
    dsimp [f]
    omega
  have h13 (u : Fin n) (hu : u ∈ T) : f u + (if G.degree u < 11 then 2 else 0) ≤ 13 := by
    have hvu := (C.mem_neighborFinset _ _).mp hu
    have hdis : Disjoint (C.neighborFinset u) (X.filter (B u)) := by
      apply Finset.disjoint_left.mpr
      intro x hxu hx
      obtain ⟨z,_,_,hz₁,hz₂,_,_⟩ := htri u x ((C.mem_neighborFinset _ _).mp hxu)
      exact (mem_filter.mp hx).2.2 ⟨z,hCG hz₁,hCG hz₂⟩
    have hsub' : C.neighborFinset u ∪ X.filter (B u) ⊆ G.neighborFinset u := by
      intro x hx
      rcases mem_union.mp hx with h | h
      · exact (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp h))
      · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.1
    have hcount' := card_le_card hsub'
    rw [card_union_of_disjoint hdis,C.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hcount'
    have hpos : 0 < C.degree u := (C.degree_pos_iff_exists_adj u).mpr ⟨v,hvu.symm⟩
    have := hcore u hpos
    have := hdeg u
    have := hmax u (hTS hu)
    dsimp [f]
    split_ifs <;> omega
  rw [←sum_sdiff hTS]
  have h1 := sum_le_sum (fun u (hu : u ∈ T) => h13 u hu)
  have h2 := sum_le_sum (fun u (hu : u ∈ S \ T) => h20 u (mem_sdiff.mp hu).1)
  have twocount : (∑ u ∈ T, if G.degree u < 11 then 2 else 0) =
      2 * (T.filter fun u => G.degree u < 11).card := by
    rw [←Finset.sum_filter]
    simp [Nat.mul_comm]
  rw [sum_add_distrib,twocount] at h1
  have htc := card_le_card hTS
  simp [hs,ht,card_sdiff_of_subset hTS] at h1 h2 htc
  change _ + _ + _ + 2 * (T.filter fun u => G.degree u < 11).card ≤ 220
  omega
end FullNeighborhood



open Finset SimpleGraph
open scoped Classical

namespace FullNeighborhood

theorem weak_core_profile {n : ℕ} (hn : 53 ≤ n)
    (G C : SimpleGraph (Fin n)) (hg : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (hdeg : ∀ u, G.degree u ≤ 11)
    (hcore : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b)
    (v : Fin n) (hd : G.degree v = 11) (hv : 0 < C.degree v) :
    let r := ((C.neighborFinset v).filter (fun u => G.degree u < 11)).card
    C.degree v = 8 ∧
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) + 2*r ≤ 22 ∧ r ≤ 3 := by
  classical
  let S := G.neighborFinset v
  let T := C.neighborFinset v
  let X := (insert v S)ᶜ
  have hST : T ⊆ S := fun _ ha =>
    (G.mem_neighborFinset _ _).mpr (hCG ((C.mem_neighborFinset _ _).mp ha))
  have hint : (∑ u ∈ T, (T.filter (C.Adj u)).card) ≤ ∑ u ∈ S, (S.filter (G.Adj u)).card := by
    calc
      _ ≤ ∑ u ∈ T, (S.filter (G.Adj u)).card :=
        sum_le_sum fun u _ => card_le_card (fun _ h =>
          mem_filter.mpr ⟨hST (mem_filter.mp h).1, hCG (mem_filter.mp h).2⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hST (fun _ _ _ => Nat.zero_le _)
  have hmin (u : Fin n) (hu : u ∈ T) : 2 ≤ (T.filter (C.Adj u)).card := by
    obtain ⟨w,z,hwz,hwv,hwu,hzv,hzu⟩ := htri v u ((C.mem_neighborFinset _ _).mp hu)
    have hw : w ∈ T.filter (C.Adj u) :=
      mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hwv.symm,hwu.symm⟩
    have hz : z ∈ T.filter (C.Adj u) :=
      mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr hzv.symm,hzu.symm⟩
    exact (Finset.one_lt_card.mpr ⟨w,hw,z,hz,hwz⟩)
  have hmin' : 2 * C.degree v ≤ ∑ u ∈ T, (T.filter (C.Adj u)).card := by
    calc
      2 * C.degree v = ∑ _ ∈ T, 2 := by simp [T,Nat.mul_comm]
      _ ≤ _ := sum_le_sum hmin
  have hcard : X.card = n-12 := by
    simp [X,card_compl,S,hd]
    omega
  have hl := Clique151Pivot.neighborhood_cost_lower G hg hno v hd
  have hh := cost_upper_loss G C hCG hdeg hcore htri v hd
  let total := ∑ x ∈ X, ((S.filter (G.Adj x)).card +
      (S.filter fun s => G.Adj x s ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z s).card)
  let r := (T.filter (fun u => G.degree u < 11)).card
  change 4*X.card ≤ 22+total at hl
  rw [hcard] at hl
  change total + (∑ u ∈ S, (S.filter (G.Adj u)).card) + 7*C.degree v + 2*r ≤ 220 at hh
  have hc := hcore v hv
  have h8 : C.degree v = 8 := by omega
  change C.degree v = 8 ∧ (∑ u ∈ T, (T.filter (C.Adj u)).card) + 2*r ≤ 22 ∧ r ≤ 3
  exact ⟨h8, by omega, by omega⟩

end FullNeighborhood

open Finset
open scoped BigOperators Classical
noncomputable section
private lemma localRank_both_signs {E : Type*} (s : Finset E) (z : E → ℚ)
    (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := hnz
  constructor
  · by_contra! hle
    have hneg : ∑ j ∈ s, -z j = 0 := by simp [htot]
    have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
    exact hne (neg_eq_zero.mp h0)
  · by_contra! hge
    exact hne ((sum_eq_zero_iff_of_nonneg hge).mp htot i hi)

theorem OMA.restricted_row_density {E T : Type*} [Fintype E] [Fintype T] (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
      (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (S : Finset E) : S.card ≤ (univ.filter (fun t => ¬ Disjoint (row t) S)).card := by
  classical
  let U := univ.filter (fun t => ¬ Disjoint (row t) S)
  let weight (f : S → ℚ) (i : E) := if h : i ∈ S then f ⟨i,h⟩ else 0
  let A : (S → ℚ) →ₗ[ℚ] (U → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, weight f i
      map_add' := by
        intro f g
        ext t
        change (∑ i ∈ row t, weight (f + g) i) = (∑ i ∈ row t, weight f i) + ∑ i ∈ row t, weight g i
        rw [← Finset.sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        by_cases h : i ∈ S <;> simp [weight,h]
      map_smul' := by
        intro r f
        ext t
        change (∑ i ∈ row t, weight (r • f) i) = r * ∑ i ∈ row t, weight f i
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i hi
        by_cases h : i ∈ S <;> simp [weight,h] }
  have htriv : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    have he' : weight z e ≠ 0 := by simpa [weight,e.property] using he
    obtain ⟨c, hc⟩ := hmin e
    let c' (i : E) : Bool := if weight z i = 0 then c i else decide (0 < weight z i)
    apply hram
    refine ⟨c', fun t => ?_⟩
    by_cases h0 : ∀ i ∈ row t, weight z i = 0
    · obtain ⟨⟨i, hi, hci⟩, ⟨j, hj, hcj⟩⟩ := hc t (fun h => he' (h0 e h))
      exact ⟨⟨i, hi, by simp [c', h0 i hi, hci]⟩, ⟨j, hj, by simp [c', h0 j hj, hcj]⟩⟩
    · push Not at h0
      obtain ⟨i,hi,hzi⟩ := h0
      have his : i ∈ S := by by_contra hn; simp [weight,hn] at hzi
      have ht : t ∈ U := mem_filter.mpr ⟨mem_univ _, fun h => disjoint_left.mp h hi his⟩
      have hsum : ∑ x ∈ row t, weight z x = 0 := congrFun hz ⟨t,ht⟩
      obtain ⟨⟨i, hi, hpos⟩, ⟨j, hj, hneg⟩⟩ := localRank_both_signs (row t) (weight z) hsum ⟨i,hi,hzi⟩
      exact ⟨⟨i, hi, by simp [c', hpos.ne', hpos]⟩, ⟨j, hj, by simp [c', hneg.ne, hneg.not_gt]⟩⟩
  have hinj : Function.Injective A := fun x y hxy =>
    sub_eq_zero.mp (htriv (x - y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hinj


open Finset SimpleGraph
open scoped Classical

def OMA.TriangleEdgeColorable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = true) ∧
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a,b) = false)


namespace Clique151Rank
variable {n : ℕ} (C : SimpleGraph (Fin n))
abbrev CE := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}
abbrev CT := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}
def pairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)
def row (t : CT C) : Finset (CE C) := (pairs t.val).subtype (· ∈ C.edgeFinset)
lemma hmem_pairs {t : Finset (Fin n)} {a b : Fin n} :
    s(a, b) ∈ pairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by simp [pairs, and_assoc]
lemma hpairs_edge (t : CT C) {e : Sym2 (Fin n)} (he : e ∈ pairs t.val) : e ∈ C.edgeFinset := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp he
    have ht3 : C.IsNClique 3 t.val := (C.mem_cliqueFinset_iff).mp t.property
    exact C.mem_edgeFinset.mpr (ht3.1 ha hb hab)
lemma harrow (h : ¬ OMA.TriangleEdgeColorable C) :
    ¬ ∃ c : CE C → Bool, ∀ t : CT C,
       (∃ i ∈ row C t, c i = true) ∧ ∃ j ∈ row C t, c j = false := by
  classical
  rintro ⟨c, hc⟩
  apply h
  refine ⟨fun e => if h : e ∈ C.edgeFinset then c ⟨e, h⟩ else false, fun t ht => ?_⟩
  let t' : CT C := ⟨t, C.mem_cliqueFinset_iff.mpr ht⟩
  obtain ⟨⟨⟨e, he⟩, her, hce⟩, ⟨⟨f, hf⟩, hfr, hcf⟩⟩ := hc t'
  have hep : e ∈ pairs t := Finset.mem_subtype.mp her
  have hfp : f ∈ pairs t := Finset.mem_subtype.mp hfr
  constructor
  · induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hep
      exact ⟨a, ha, b, hb, hab, by simpa [he] using hce⟩
  · induction f using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hfp
      exact ⟨a, ha, b, hb, hab, by simpa [hf] using hcf⟩
lemma deletion (hdelE : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e})) :
    ∀ e : CE C, ∃ c : CE C → Bool, ∀ t : CT C, e ∉ row C t →
      (∃ i ∈ row C t, c i = true) ∧ ∃ j ∈ row C t, c j = false := by
  classical
  intro e
  obtain ⟨c, hc⟩ := hdelE e.val (C.mem_edgeFinset.mp e.property)
  refine ⟨fun x => c x.val, fun t hnot => ?_⟩
  have ht3 : C.IsNClique 3 t.val := C.mem_cliqueFinset_iff.mp t.property
  have hsurv : (C.deleteEdges {e.val}).IsNClique 3 t.val := by
    refine ⟨?_, ht3.2⟩
    intro a ha b hb hab
    refine SimpleGraph.deleteEdges_adj.mpr ⟨ht3.1 ha hb hab, ?_⟩
    intro heq
    change s(a, b) = e.val at heq
    apply hnot
    refine Finset.mem_subtype.mpr ?_
    rw [← heq]
    exact hmem_pairs.mpr ⟨ha, hb, hab⟩
  obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t.val hsurv
  have hp1 : s(a, b) ∈ pairs t.val := hmem_pairs.mpr ⟨ha, hb, hab⟩
  have hp2 : s(a', b') ∈ pairs t.val := hmem_pairs.mpr ⟨ha', hb', hab'⟩
  exact ⟨⟨⟨s(a, b), hpairs_edge C t hp1⟩, Finset.mem_subtype.mpr hp1, htrue⟩,
         ⟨⟨s(a', b'), hpairs_edge C t hp2⟩, Finset.mem_subtype.mpr hp2, hfalse⟩⟩

def selected (A : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  C.edgeFinset.filter (fun e => ∃ a ∈ A, a ∈ e)
def selSub (A : Finset (Fin n)) : Finset (CE C) := (selected C A).subtype (· ∈ C.edgeFinset)
lemma selCard (A : Finset (Fin n)) : (selSub C A).card = (selected C A).card := by
  classical
  have hs : ∀ e ∈ selected C A, e ∈ C.edgeFinset := fun _ he => (mem_filter.mp he).1
  calc
    (selSub C A).card = ((selected C A).filter (· ∈ C.edgeFinset)).card := card_subtype _ _
    _ = _ := congrArg Finset.card (filter_eq_self.mpr hs)

def trHit (A : Finset (Fin n)) := (C.cliqueFinset 3).filter (fun t => ¬ Disjoint t A)
lemma mapHitFrom (A : Finset (Fin n)) (u : CT C) (hn : ¬ Disjoint (row C u) (selSub C A)) : u.val ∈ trHit C A := by
  classical
  obtain ⟨e,her,hes⟩ := Finset.not_disjoint_iff.mp hn
  have he0 : e.val ∈ selected C A := mem_subtype.mp hes
  have hx : ∃ a ∈ A, a ∈ e.val := (mem_filter.mp he0).2
  obtain ⟨a,haA,hae⟩ := hx
  have hep : e.val ∈ pairs u.val := mem_subtype.mp her
  have hep' : e.val ∈ u.val.sym2 := (mem_filter.mp hep).1
  have hat : a ∈ u.val := Finset.mem_sym2_iff.mp hep' a hae
  exact Finset.mem_filter.mpr ⟨u.property, fun hd => disjoint_left.mp hd hat haA⟩

end Clique151Rank

theorem OMA.restricted_row_density_mapped {E T Z : Type*} [Fintype E] [Fintype T]
    (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
       (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (S : Finset E) (V : Finset Z) (f : T → Z) (hf : Function.Injective f)
    (hm : ∀ t, ¬ Disjoint (row t) S → f t ∈ V) : S.card ≤ V.card := by
  classical
  apply (OMA.restricted_row_density row hram hmin S).trans
  apply Finset.card_le_card_of_injOn f
  · intro t ht
    exact hm t (Finset.mem_filter.mp ht).2
  · exact hf.injOn

open Clique151Rank

theorem OMA.ramsey_core_incident_triangle_count {n : ℕ} (C : SimpleGraph (Fin n))
    (hramC : ¬ OMA.TriangleEdgeColorable C)
    (hdelE : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (A : Finset (Fin n)) :
    (selected C A).card ≤ (trHit C A).card := by
  classical
  apply (selCard C A).symm.le.trans
  exact @OMA.restricted_row_density_mapped (CE C) (CT C) (Finset (Fin n))
    (Finset.Subtype.fintype C.edgeFinset) (Finset.Subtype.fintype (C.cliqueFinset 3))
    (row C) (harrow C hramC) (deletion C hdelE) (selSub C A) (trHit C A)
    Subtype.val Subtype.val_injective (mapHitFrom C A)



open Finset SimpleGraph
open scoped Classical

namespace Clique151Rank

def endsIn {n : ℕ} (A : Finset (Fin n)) (e : Sym2 (Fin n)) :=
  A.filter (fun a => a ∈ e)
def crossEdges {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (selected C A).filter (fun e => (endsIn A e).card = 1)
def triangleType {n : ℕ} (A t : Finset (Fin n)) :=
  A.filter (fun a => a ∈ t)
def typeTwo {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (trHit C A).filter (fun t => (triangleType A t).card = 2)

private lemma card_plus_deficit {T : Type*} (D : Finset T) (f : T → ℕ) (k : ℕ)
    (h : ∀ t ∈ D, f t = k ∨ f t = k+1) :
    (∑ t ∈ D, f t) + (D.filter (fun t => f t = k)).card = (k+1)*D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have hm := h i (mem_insert_self _ _)
    have hh : ∀ t ∈ D, f t = k ∨ f t = k+1 := fun t ht => h t (mem_insert_of_mem ht)
    have hsum := ih hh
    have hni : i ∉ D.filter (fun t => f t = k) := fun ht => hi (mem_filter.mp ht).1
    rcases hm with hm|hm <;> simp [Finset.filter_insert, hi,hm,hni,Nat.mul_add] <;> omega

private lemma sum_incidence {V T : Type*} (A : Finset V) (D : Finset T)
    (r : V → T → Prop) [∀ v t, Decidable (r v t)] :
    (∑ a ∈ A, (D.filter (r a)).card) = ∑ t ∈ D, (A.filter (fun a => r a t)).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

theorem selected_edge_identity {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (∑ a ∈ A, C.degree a) + (crossEdges C A).card = 2*(selected C A).card := by
  classical
  have hv (a : Fin n) (ha : a ∈ A) :
      C.degree a = ((selected C A).filter (fun e => a ∈ e)).card := by
    rw [← C.card_incidenceFinset_eq_degree, C.incidenceFinset_eq_filter]
    apply congrArg Finset.card
    ext e
    simp only [selected,mem_filter]
    constructor
    · intro ⟨he, hae⟩
      exact ⟨⟨he, a, ha, hae⟩, hae⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [sum_congr rfl hv, sum_incidence A (selected C A) (fun a e => a ∈ e)]
  apply card_plus_deficit (selected C A) (fun e => (endsIn A e).card) 1
  intro e he
  obtain ⟨he',⟨a,ha,hae⟩⟩ := mem_filter.mp he
  have pos : 0 < (endsIn A e).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hae⟩⟩
  have sub : endsIn A e ⊆ e.toFinset := fun _ h => Sym2.mem_toFinset.mpr (mem_filter.mp h).2
  have hb := card_le_card sub
  rw [Sym2.card_toFinset_of_not_isDiag e (C.not_isDiag_of_mem_edgeFinset he')] at hb
  omega

theorem selected_triangle_identity {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (atleastTwo : ∀ t ∈ trHit C A, 2 ≤ (triangleType A t).card) :
    (∑ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card) + (typeTwo C A).card
      = 3*(trHit C A).card := by
  classical
  have hv (a : Fin n) (ha : a ∈ A) :
      ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card =
        ((trHit C A).filter (fun t => a ∈ t)).card := by
    apply congrArg Finset.card
    ext t
    simp only [trHit, mem_filter]
    constructor
    · intro ⟨ht,hat⟩
      exact ⟨⟨ht, fun hd => disjoint_left.mp hd hat ha⟩,hat⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [sum_congr rfl hv, sum_incidence A (trHit C A) (fun a t => a ∈ t)]
  apply card_plus_deficit (trHit C A) (fun t => (triangleType A t).card) 2
  intro t ht
  have hlow := atleastTwo t ht
  have hcard := (C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).2
  have hsub : triangleType A t ⊆ t := fun _ h => (mem_filter.mp h).2
  have hb := card_le_card hsub
  omega

end Clique151Rank


open Finset SimpleGraph
open scoped Classical

namespace Clique151Rank
variable {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))

private lemma ends_of_edge {a b : Fin n} (ha : a ∈ A) (hab : a ≠ b) :
    (endsIn A s(a,b)).card = if b ∈ A then 2 else 1 := by
  classical
  by_cases hb : b ∈ A
  · have heq : endsIn A s(a,b) = {a,b} := by
      ext v
      simp only [endsIn,mem_filter,Sym2.mem_iff,mem_insert,mem_singleton]
      exact ⟨And.right,fun h => ⟨h.elim (fun h => h ▸ ha) (fun h => h ▸ hb),h⟩⟩
    simp [heq,hb,hab]
  · have heq : endsIn A s(a,b) = {a} := by
      ext v
      simp only [endsIn,mem_filter,Sym2.mem_iff,mem_singleton]
      exact ⟨fun h => h.2.resolve_right (fun eq => hb (eq ▸ h.1)),
        fun eq => ⟨eq ▸ ha,Or.inl eq⟩⟩
    simp [heq,hb]

private lemma vertex_cross_card (a : Fin n) (ha : a ∈ A) :
    ((C.neighborFinset a).filter (· ∉ A)).card =
      ((crossEdges C A).filter (fun e => a ∈ e)).card := by
  classical
  let embed : Fin n ↪ Sym2 (Fin n) := ⟨fun b => s(a,b),fun _ _ h => Sym2.congr_right.mp h⟩
  have eqs : ((C.neighborFinset a).filter (· ∉ A)).map embed =
      (crossEdges C A).filter (fun e => a ∈ e) := by
    ext e
    constructor
    · intro hm
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hm
      obtain ⟨hnb,hba⟩ := mem_filter.mp hb
      have hab := (C.mem_neighborFinset a b).mp hnb
      have ham : a ∈ s(a,b) := Sym2.mem_iff.mpr (Or.inl rfl)
      have hs : s(a,b) ∈ selected C A := mem_filter.mpr ⟨C.mem_edgeFinset.mpr hab,a,ha,ham⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by change (endsIn A s(a,b)).card = 1; rw [ends_of_edge A ha hab.ne, if_neg hba]⟩,ham⟩
    · intro h
      obtain ⟨hcross,hae⟩ := mem_filter.mp h
      obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hae
      obtain ⟨hsel,hcard⟩ := mem_filter.mp hcross
      have hab : C.Adj a b := C.mem_edgeFinset.mp (mem_filter.mp hsel).1
      have hb : b ∉ A := by intro hbin; simp [ends_of_edge A ha hab.ne,hbin] at hcard
      exact mem_map.mpr ⟨b,mem_filter.mpr ⟨(C.mem_neighborFinset a b).mpr hab,hb⟩,rfl⟩
  exact (card_map _).symm.trans (congrArg Finset.card eqs)

theorem crossing_sum_identity :
    (∑ a ∈ A, ((C.neighborFinset a).filter (· ∉ A)).card) = (crossEdges C A).card := by
  classical
  calc
    _ = ∑ a ∈ A, ((crossEdges C A).filter (fun e => a ∈ e)).card :=
      sum_congr rfl (vertex_cross_card C A)
    _ = ∑ e ∈ crossEdges C A, (endsIn A e).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (a : Fin n) (e : Sym2 (Fin n)) => a ∈ e)
    _ = ∑ _e ∈ crossEdges C A, 1 := sum_congr rfl (fun _ he => (mem_filter.mp he).2)
    _ = _ := by simp

end Clique151Rank


open Finset SimpleGraph
open scoped Classical

namespace Clique151Rank

/-- Through a vertex in A, a triangle with two vertices outside A is
determined by the pair of its neighbors outside A. -/
theorem local_low_pairs {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (a : Fin n) (ha : a ∈ A) :
    (((C.cliqueFinset 3).filter (fun t => a ∈ t)).filter
      (fun t => (t.filter (· ∉ A)).card = 2)).card ≤
    ((C.neighborFinset a).filter (· ∉ A)).card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun t => t.erase a)
  · intro t h
    obtain ⟨ht,hcount⟩ := Finset.mem_filter.mp h
    obtain ⟨htri,hat⟩ := Finset.mem_filter.mp ht
    obtain ⟨hcl,hcard⟩ := C.mem_cliqueFinset_iff.mp htri
    have htwo : (t.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem hat,hcard]
    have hsub : t.filter (· ∉ A) ⊆ t.erase a := by
      intro x hx
      obtain ⟨hxt,hxA⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨fun he => hxA (he ▸ ha),hxt⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine Finset.mem_powersetCard.mpr ⟨?_,htwo⟩
    intro x hx
    obtain ⟨hxa,hxt⟩ := Finset.mem_erase.mp hx
    have hxf : x ∈ t.filter (· ∉ A) := by rw [heq]; exact hx
    have hxA := (Finset.mem_filter.mp hxf).2
    exact Finset.mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr (hcl hat hxt hxa.symm),hxA⟩
  · intro t ht u hu htu
    apply Finset.erase_injOn' a _ _ htu
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2

end Clique151Rank

open Finset SimpleGraph
open scoped Classical

namespace Clique151Rank

theorem high_spokes_bound {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (a : Fin n) (ha : a ∈ A) (hc : C.degree a = 8)
    (htri : ∀ u, C.Adj a u → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w u ∧ C.Adj z a ∧ C.Adj z u) :
    let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
    let r := ((C.neighborFinset a).filter (fun u => u ∉ A)).card
    (∑ t ∈ T, (t.filter (fun u => u ∉ A)).card) + 2*(8-r) ≤ 2*T.card := by
  classical
  let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
  let H := (C.neighborFinset a).filter (fun u => u ∈ A)
  let r := ((C.neighborFinset a).filter (fun u => u ∉ A)).card
  have hcH : H.card + r = 8 := by
    simpa [H, r, hc] using
      (card_filter_add_card_filter_not (s := C.neighborFinset a) (fun u => u ∈ A))
  have hs (u : Fin n) (hu : u ∈ H) : 2 ≤ (T.filter (fun t => u ∈ t)).card := by
    have h : C.Adj a u := (C.mem_neighborFinset _ _).mp (mem_filter.mp hu).1
    obtain ⟨w,z,hwz,hw1,hw2,hz1,hz2⟩ := htri u h
    have he (x : Fin n) (hx1 : C.Adj x a) (hx2 : C.Adj x u) :
        ({a,u,x} : Finset (Fin n)) ∈ T.filter (fun t => u ∈ t) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ?_,by simp⟩,by simp⟩
      exact C.is3Clique_triple_iff.mpr ⟨h,hx1.symm,hx2.symm⟩
    refine one_lt_card.mpr ⟨_,he w hw1 hw2,_,he z hz1 hz2,?_⟩
    intro heq
    have hh : w ∈ ({a,u,z} : Finset (Fin n)) := heq ▸ (by simp : w ∈ ({a,u,w} : Finset (Fin n)))
    simpa [hw1.ne,hw2.ne,hwz] using hh
  have heach (t : Finset (Fin n)) (ht : t ∈ T) :
      (t.filter (fun u => u ∉ A)).card + (H.filter (fun u => u ∈ t)).card = 2 := by
    have hat := (mem_filter.mp ht).2
    have hct := C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1
    have hlow : t.filter (fun u => u ∉ A) = (t.erase a).filter (fun u => u ∉ A) := by
      ext u
      simp only [mem_filter,mem_erase]
      constructor
      · rintro ⟨hut,huA⟩
        exact ⟨⟨fun he => huA (he ▸ ha),hut⟩,huA⟩
      · exact fun h => ⟨h.1.2,h.2⟩
    have hhigh : H.filter (fun u => u ∈ t) = (t.erase a).filter (fun u => u ∈ A) := by
      ext u
      simp only [H,mem_filter,mem_erase,C.mem_neighborFinset]
      constructor
      · exact fun ⟨⟨hau,huA⟩,hut⟩ => ⟨⟨hau.ne.symm,hut⟩,huA⟩
      · exact fun ⟨⟨hua,hut⟩,huA⟩ => ⟨⟨hct.1 hat hut hua.symm,huA⟩,hut⟩
    rw [hlow,hhigh,Nat.add_comm,card_filter_add_card_filter_not,card_erase_of_mem hat,hct.2]
  have hdouble : (∑ u ∈ H, (T.filter (fun t => u ∈ t)).card) =
      ∑ t ∈ T, (H.filter (fun u => u ∈ t)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun (u : Fin n) (t : Finset (Fin n)) => u ∈ t)
  have hsum := sum_le_sum hs
  rw [hdouble] at hsum
  simp only [sum_const,smul_eq_mul] at hsum
  have heq := sum_congr rfl heach
  rw [sum_add_distrib] at heq
  simp only [sum_const, smul_eq_mul] at heq
  change (∑ t ∈ T, (t.filter (fun u => u ∉ A)).card) + 2*(8-r) ≤ 2*T.card
  omega

end Clique151Rank

open Finset SimpleGraph
open scoped Classical
namespace Clique151Rank

def triangleWeight {n : ℕ} (A t : Finset (Fin n)) : ℕ :=
  2 + (t.filter (· ∉ A)).card + (if (t.filter (· ∉ A)).card = 2 then 2 else 0)

theorem local_weight_sum {n : ℕ} (A : Finset (Fin n)) (T : Finset (Finset (Fin n))) :
    (∑ t ∈ T, triangleWeight A t) =
      2*T.card + (∑ t ∈ T, (t.filter (· ∉ A)).card) +
      2*(T.filter (fun t => (t.filter (· ∉ A)).card = 2)).card := by
  classical
  simp only [triangleWeight,sum_add_distrib]
  rw [←sum_filter]
  simp [Nat.mul_comm]

theorem global_weight_sum {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (∑ a ∈ A, ∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) =
      6*(trHit C A).card := by
  classical
  have heq (a : Fin n) (ha : a ∈ A) : (C.cliqueFinset 3).filter (fun t => a ∈ t) =
      (trHit C A).filter (fun t => a ∈ t) := by
    ext t
    simp only [trHit,mem_filter]
    exact ⟨fun h => ⟨⟨h.1, fun hd => disjoint_left.mp hd h.2 ha⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  have dbl : (∑ a ∈ A, ∑ t ∈ (trHit C A).filter (fun t => a ∈ t), triangleWeight A t) =
       ∑ t ∈ trHit C A, ∑ a ∈ (A.filter (fun a => a ∈ t)), triangleWeight A t :=
    sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow (fun (a : Fin n) (t : Finset (Fin n)) => a ∈ t)
      (fun _ t => triangleWeight A t)
  calc
    _ = _ := sum_congr rfl (fun a ha => by rw [heq a ha])
    _ = _ := dbl
    _ = ∑ _t ∈ trHit C A, 6 := by
      apply sum_congr rfl
      intro t ht
      have hc := (C.mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).2
      obtain ⟨a,hat,haa⟩ := not_disjoint_iff.mp (mem_filter.mp ht).2
      have haPos : 0 < (A.filter (fun x => x ∈ t)).card := card_pos.mpr ⟨a,mem_filter.mpr ⟨haa,hat⟩⟩
      have ksum := card_filter_add_card_filter_not (s:=t) (fun b => b ∈ A)
      have commute : t.filter (· ∈ A) = A.filter (· ∈ t) := by ext; simp [and_comm]
      rw [commute,hc] at ksum
      have kcases : (t.filter (· ∉ A)).card = 0 ∨ (t.filter (· ∉ A)).card = 1 ∨ (t.filter (· ∉ A)).card = 2 := by omega
      rcases kcases with hk|hk|hk
      · have hi : (A.filter (· ∈ t)).card = 3 := by omega
        simp [triangleWeight,hk,hi]
      · have hi : (A.filter (· ∈ t)).card = 2 := by omega
        simp [triangleWeight,hk,hi]
      · have hi : (A.filter (· ∈ t)).card = 1 := by omega
        simp [triangleWeight,hk,hi]
    _ = _ := by simp [Nat.mul_comm]

theorem local_weight_numeric {e r g h : ℕ}
    (total : e+r ≤ 11) (minimum : 8 ≤ e) (high : g+2*(8-r) ≤ 2*e)
    (pairs : h ≤ r.choose 2) (emptyLow : r=0 → g=0) : 2*e+g+2*h+1 ≤ 24+3*r := by
  have rr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases rr with rfl|rfl|rfl|rfl <;> norm_num [Nat.choose] at pairs emptyLow <;> omega

theorem weighted_rank_conflict {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (hne : A.Nonempty) (deg : ∀ a ∈ A, C.degree a = 8)
    (localBound : ∀ a ∈ A, (∑ t ∈ (C.cliqueFinset 3).filter (fun t => a ∈ t), triangleWeight A t) + 1
      ≤ 24+3*((C.neighborFinset a).filter (· ∉ A)).card) : False := by
  classical
  have pos := card_pos.mpr hne
  have ec := selected_edge_identity C A
  rw [sum_congr rfl deg] at ec
  have L := sum_le_sum localBound
  rw [sum_add_distrib,sum_add_distrib,global_weight_sum C A,←Finset.mul_sum,crossing_sum_identity C A] at L
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at L ec
  have rank := OMA.ramsey_core_incident_triangle_count C hram hdel A
  omega
end Clique151Rank


open Finset SimpleGraph
open scoped Classical
namespace Clique151Rank

theorem weighted_core_contradiction {n : ℕ} (C : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hram : ¬ OMA.TriangleEdgeColorable C)
    (hdel : ∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e}))
    (hne : A.Nonempty) (deg : ∀ a ∈ A, C.degree a = 8)
    (tri : ∀ a ∈ A, ((C.cliqueFinset 3).filter (fun t => a ∈ t)).card +
        ((C.neighborFinset a).filter (· ∉ A)).card ≤ 11)
    (two : ∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) : False := by
  classical
  apply weighted_rank_conflict C A hram hdel hne deg
  intro a ha
  let T := (C.cliqueFinset 3).filter (fun t => a ∈ t)
  let B := (C.neighborFinset a).filter (· ∉ A)
  change (∑ t ∈ T, triangleWeight A t) + 1 ≤ 24+3*B.card
  rw [local_weight_sum]
  apply local_weight_numeric (tri a ha) _ (high_spokes_bound C A a ha (deg a ha) (two a))
    (local_low_pairs C A a ha)
  · intro hB
    change B.card = 0 at hB
    apply sum_eq_zero
    intro t ht
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro u hu hnot
    obtain ⟨htC,hat⟩ := mem_filter.mp ht
    have cl := C.mem_cliqueFinset_iff.mp htC
    have au : a ≠ u := fun heq => hnot (heq ▸ ha)
    have hmem : u ∈ B := mem_filter.mpr ⟨(C.mem_neighborFinset _ _).mpr (cl.1 hat hu au),hnot⟩
    exact Finset.notMem_empty u (card_eq_zero.mp hB ▸ hmem)
  · have mi := high_spokes_bound C univ a (mem_univ _) (deg a ha) (two a)
    dsimp only at mi
    simp only [mem_univ, not_true_eq_false, filter_false,card_empty,sum_const_zero,Nat.sub_zero,
      Nat.reduceMul,zero_add] at mi
    change 8 ≤ T.card
    change 16 ≤ 2*T.card at mi
    omega
end Clique151Rank


namespace FullNeighborhood.Case53Support
private abbrev H1 : Prop :=
  ∀ (k : ℕ) (L : SimpleGraph (Fin k)), k ≤ 7 → L.CliqueFree 3 →
    ∀ c : Fin k → Fin k → Bool, (∀ x y, c x y = c y x) →
      ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y)


/- Pure-kernel proof of Bikov's 7-vertex link-extension lemma (R1.H1.R1.H1.R1.H1.R1.H4). -/
-- Step: Erdos151.erdos_151.variants.cliqueFree_four.R1.H1.R1.H1.R1.H1.R1.H4
-- Credit: @SanskarX10

-- === BEGIN HELPERS ===
private abbrev V := Fin 7

private def TF (G : SimpleGraph V) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj y z → G.Adj z x → False

private def Saturated (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

private def Bip (G : SimpleGraph V) : Prop :=
  ∃ d : V → Bool, ∀ x y, G.Adj x y → d x ≠ d y

private def HasC5 (G : SimpleGraph V) (a : Equiv.Perm V) : Prop :=
  G.Adj (a 0) (a 1) ∧ G.Adj (a 1) (a 2) ∧ G.Adj (a 2) (a 3) ∧
    G.Adj (a 3) (a 4) ∧ G.Adj (a 4) (a 0)

private def onCycle (i : Fin 5) : V :=
  Fin.castLE (show 5 ≤ 7 by decide) i

private def OutsideTwo (G : SimpleGraph V) (a : Equiv.Perm V) : Prop :=
  ∀ u : V, (u = a 5 ∨ u = a 6) →
    ∃ i j : Fin 5, i ≠ j ∧
      ∀ l : Fin 5, G.Adj u (a (onCycle l)) ↔ l = i ∨ l = j

private lemma exists_maximal_tf (k : ℕ) (L : SimpleGraph (Fin k))
    (hk : k ≤ 7) (ht : L.CliqueFree 3) :
    ∃ (f : Fin k ↪ V) (M : SimpleGraph V),
      TF M ∧ Saturated M ∧ ∀ x y, L.Adj x y → M.Adj (f x) (f y) := by
  classical
    let f : Fin k ↪ V :=
      ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
    let B : V → V → Prop :=
      fun x y => ∃ i j, f i = x ∧ f j = y ∧ L.Adj i j
    have hBsym : ∀ x y, B x y → B y x := by
      intro x y h
      rcases h with ⟨i, j, hix, hjy, hij⟩
      exact ⟨j, i, hjy, hix, L.symm.symm i j hij⟩
    have hBloopy : ∀ x, ¬ B x x := by
      intro x h
      rcases h with ⟨i, j, hix, hjx, hij⟩
      have heq : i = j := f.injective (hix.trans hjx.symm)
      subst j
      exact L.loopless.irrefl i hij
    have hBtf : ∀ x y z, B x y → B y z → B z x → False := by
      intro x y z hxy hyz hzx
      rcases hxy with ⟨i, j, hix, hjy, hij⟩
      rcases hyz with ⟨j', l, hj'y, hlz, hjl⟩
      rcases hzx with ⟨l', i', hl'z, hix', hli⟩
      have hj : j = j' := f.injective (hjy.trans hj'y.symm)
      have hl : l = l' := f.injective (hlz.trans hl'z.symm)
      have hi : i' = i := f.injective (hix'.trans hix.symm)
      subst j'
      subst l'
      subst i'
      have hneij : i ≠ j := by
        intro heq
        subst j
        exact L.loopless.irrefl i hij
      have hnejl : j ≠ l := by
        intro heq
        subst l
        exact L.loopless.irrefl j hjl
      have hneil : i ≠ l := by
        intro heq
        subst l
        exact L.loopless.irrefl i hli
      have hji : L.Adj j i := L.symm.symm i j hij
      have hlj : L.Adj l j := L.symm.symm j l hjl
      have hil : L.Adj i l := L.symm.symm l i hli
      have hClique : L.IsClique (↑({i, j, l} : Finset (Fin k))) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl <;>
          first
          | exact False.elim (hab rfl)
          | exact hij
          | exact hji
          | exact hjl
          | exact hlj
          | exact hli
          | exact hil
      have hcard : ({i, j, l} : Finset (Fin k)).card = 3 := by
        simp [hneij, hnejl, hneil, ne_comm]
      have hNC : L.IsNClique 3 ({i, j, l} : Finset (Fin k)) :=
        ⟨hClique, hcard⟩
      exact (ht {i, j, l}) hNC
    let S₀ : Finset (V × V) := Finset.univ.filter fun p => B p.1 p.2
    have hS₀sym : ∀ x y, (x, y) ∈ S₀ → (y, x) ∈ S₀ := by
      intro x y h
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hBsym x y (Finset.mem_filter.mp h).2⟩
    have hS₀loop : ∀ x, (x, x) ∉ S₀ := by
      intro x h
      exact hBloopy x (Finset.mem_filter.mp h).2
    have hS₀tf : ∀ x y z, (x, y) ∈ S₀ → (y, z) ∈ S₀ → (z, x) ∈ S₀ → False := by
      intro x y z hxy hyz hzx
      exact hBtf x y z
        (Finset.mem_filter.mp hxy).2
        (Finset.mem_filter.mp hyz).2
        (Finset.mem_filter.mp hzx).2
    have hS₀base : ∀ i j, L.Adj i j → (f i, f j) ∈ S₀ := by
      intro i j hij
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, ⟨i, j, rfl, rfl, hij⟩⟩
    let Good (s : Finset (V × V)) : Prop :=
      (∀ x y, (x, y) ∈ s → (y, x) ∈ s) ∧
      (∀ x, (x, x) ∉ s) ∧
      (∀ x y z, (x, y) ∈ s → (y, z) ∈ s → (z, x) ∈ s → False) ∧
      (∀ i j, L.Adj i j → (f i, f j) ∈ s)
    let C : Finset (Finset (V × V)) := Finset.univ.powerset.filter Good
    have hC : C.Nonempty := by
      refine ⟨S₀, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_powerset.mpr (by intro p hp; exact Finset.mem_univ p)
      · exact ⟨hS₀sym, hS₀loop, hS₀tf, hS₀base⟩
    have hnset : (C.image Finset.card).Nonempty := by
      rcases hC with ⟨s, hs⟩
      exact ⟨s.card, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
    let n : ℕ := (C.image Finset.card).max' hnset
    have hnmem : n ∈ C.image Finset.card := Finset.max'_mem _ _
    obtain ⟨S, hSC, hSn⟩ := Finset.mem_image.mp hnmem
    have hSgood : Good S := (Finset.mem_filter.mp hSC).2
    have hSmax (T : Finset (V × V)) (hT : Good T) : T.card ≤ S.card := by
      have hTm : T ∈ C := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (by intro p hp; exact Finset.mem_univ p), hT⟩
      have hcard : T.card ∈ C.image Finset.card :=
        Finset.mem_image.mpr ⟨T, hTm, rfl⟩
      calc
        T.card ≤ n := Finset.le_max' _ _ hcard
        _ = S.card := hSn.symm
    let M : SimpleGraph V :=
      { Adj := fun x y => (x, y) ∈ S
        symm := ⟨by
          intro x y h
          exact hSgood.1 x y h⟩
        loopless := ⟨by
          intro x h
          exact hSgood.2.1 x h⟩ }
    refine ⟨f, M, ?_, ?_, ?_⟩
    · intro x y z hxy hyz hzx
      exact hSgood.2.2.1 x y z hxy hyz hzx
    · intro x y hxy hnot
      by_contra hsat
      have hNoCommon : ∀ z, ¬ ((x, z) ∈ S ∧ (y, z) ∈ S) := by
        intro z hz
        apply hsat
        exact ⟨z, by simpa [M] using hz.1, by simpa [M] using hz.2⟩
      let T : Finset (V × V) := S ∪ {(x, y), (y, x)}
      let Extra (a b : V) : Prop :=
        (a = x ∧ b = y) ∨ (a = y ∧ b = x)
      have memT (a b : V) :
          (a, b) ∈ T ↔ (a, b) ∈ S ∨ Extra a b := by
        simp [T, Extra, Prod.mk.injEq] <;> tauto
      have hextra (a b : V) : Extra a b → Extra b a := by
        intro h
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inr ⟨hb, ha⟩
        · exact Or.inl ⟨hb, ha⟩
      have hTloop : ∀ a, (a, a) ∉ T := by
        intro a ha
        rcases (memT a a).mp ha with hs | he
        · exact hSgood.2.1 a hs
        · rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hxy (ha.symm.trans hb)
          · exact hxy.symm (ha.symm.trans hb)
      have htwoNew : ∀ a b c, Extra a b → Extra b c → c = a := by
        intro a b c hab hbc
        rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · subst a
          subst b
          rcases hbc with ⟨hbx, hcy⟩ | ⟨hby, hcx⟩
          · exact False.elim (hxy.symm hbx)
          · exact hcx
        · subst a
          subst b
          rcases hbc with ⟨hbx, hcy⟩ | ⟨hby, hcx⟩
          · exact hcy
          · exact False.elim (hxy hby)
      have hsingleNew : ∀ a b c, Extra a b →
          (b, c) ∈ S → (c, a) ∈ S → False := by
        intro a b c hab hbc hca
        rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · subst a
          subst b
          exact hNoCommon c ⟨hSgood.1 c x hca, hbc⟩
        · subst a
          subst b
          exact hNoCommon c ⟨hbc, hSgood.1 c y hca⟩
      have hExtraLoop : ∀ a, ¬ Extra a a := by
        intro a he
        rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hxy (ha.symm.trans hb)
        · exact hxy.symm (ha.symm.trans hb)
      have hTgood : Good T := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a b hab
          rcases (memT a b).mp hab with hs | he
          · exact (memT b a).mpr (Or.inl (hSgood.1 a b hs))
          · exact (memT b a).mpr (Or.inr (hextra a b he))
        · exact hTloop
        · intro a b c hab hbc hca
          rcases (memT a b).mp hab with habS | habE
          · rcases (memT b c).mp hbc with hbcS | hbcE
            · rcases (memT c a).mp hca with hcaS | hcaE
              · exact hSgood.2.2.1 a b c habS hbcS hcaS
              · exact hsingleNew c a b hcaE habS hbcS
            · rcases (memT c a).mp hca with hcaS | hcaE
              · exact hsingleNew b c a hbcE hcaS habS
              · have heq : a = b := htwoNew b c a hbcE hcaE
                subst a
                exact hSgood.2.1 b habS
          · rcases (memT b c).mp hbc with hbcS | hbcE
            · rcases (memT c a).mp hca with hcaS | hcaE
              · exact hsingleNew a b c habE hbcS hcaS
              · have heq : b = c := htwoNew c a b hcaE habE
                subst c
                exact hSgood.2.1 b hbcS
            · rcases (memT c a).mp hca with hcaS | hcaE
              · have heq : c = a := htwoNew a b c habE hbcE
                subst c
                exact hSgood.2.1 a hcaS
              · have heq : c = a := htwoNew a b c habE hbcE
                subst c
                exact hExtraLoop a hcaE
        · intro i j hij
          exact (memT (f i) (f j)).mpr
            (Or.inl (hSgood.2.2.2 i j hij))
      have hnew : (x, y) ∉ S := by
        simpa [M] using hnot
      have hstrict : S ⊂ T := by
        refine ⟨Finset.subset_union_left, ?_⟩
        intro hTS
        have hxyT : (x, y) ∈ T :=
          (memT x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        exact hnew (hTS hxyT)
      have hcard : S.card < T.card := Finset.card_lt_card hstrict
      exact (not_le_of_gt hcard) (hSmax T hTgood)
    · intro i j hij
      exact hSgood.2.2.2 i j hij

private lemma exists_c5_of_not_bipartite (M : SimpleGraph V)
    (ht : TF M) (hs : Saturated M) (hb : ¬ Bip M) :
    ∃ a : Equiv.Perm V, HasC5 M a := by
  classical
    by_contra hno
    have swapAt (p : Equiv.Perm V) (i b : V) :
        (Equiv.swap (p i) b * p) i = b := by
      simp
    have swapKeep (p : Equiv.Perm V) (i j b : V) (hij : i ≠ j)
        (hb : b ≠ p j) :
        (Equiv.swap (p i) b * p) j = p j := by
      have hp : p j ≠ p i := by
        intro h
        exact hij (p.injective h).symm
      change Equiv.swap (p i) b (p j) = p j
      simp [Equiv.swap_apply_def, hp, hp.symm, hb, hb.symm]
    let d : V → Bool := fun x => if M.Adj 0 x then true else false
    have hB : Bip M := by
      refine ⟨d, ?_⟩
      intro x y hxy
      by_cases hx : M.Adj 0 x
      · by_cases hy : M.Adj 0 y
        · have htri : False := ht 0 x y hx hxy (M.symm.symm 0 y hy)
          exact False.elim htri
        · simp [d, hx, hy]
      · by_cases hy : M.Adj 0 y
        · simp [d, hx, hy]
        · have hx0 : x ≠ 0 := by
            intro h
            subst x
            exact hy hxy
          have hy0 : y ≠ 0 := by
            intro h
            subst y
            exact hx (M.symm.symm x 0 hxy)
          have hxy' : x ≠ y := by
            intro h
            subst y
            exact M.loopless.irrefl x hxy
          obtain ⟨z, h0z, hxz⟩ := hs 0 x hx0.symm hx
          obtain ⟨w, h0w, hyw⟩ := hs 0 y hy0.symm hy
          have hz0 : z ≠ 0 := by
            intro h
            subst z
            exact M.loopless.irrefl 0 h0z
          have hzx : z ≠ x := by
            intro h
            subst z
            exact M.loopless.irrefl x hxz
          have hzy : z ≠ y := by
            intro h
            subst z
            exact hy h0z
          have hw0 : w ≠ 0 := by
            intro h
            subst w
            exact M.loopless.irrefl 0 h0w
          have hwx : w ≠ x := by
            intro h
            subst w
            exact hx h0w
          have hwy : w ≠ y := by
            intro h
            subst w
            exact M.loopless.irrefl y hyw
          have hzw : z ≠ w := by
            intro h
            subst w
            exact ht x y z hxy hyw (M.symm.symm x z hxz)
          let p0 : Equiv.Perm V := 1
          have hp00 : p0 0 = 0 := by simp [p0]
          let p1 : Equiv.Perm V := Equiv.swap (p0 1) z * p0
          have hp10 : p1 0 = 0 := by
            change (Equiv.swap (p0 1) z * p0) 0 = 0
            rw [swapKeep p0 1 0 z (by decide) (by simpa [hp00] using hz0)]
            exact hp00
          have hp11 : p1 1 = z := by
            change (Equiv.swap (p0 1) z * p0) 1 = z
            exact swapAt p0 1 z
          let p2 : Equiv.Perm V := Equiv.swap (p1 2) x * p1
          have hp20 : p2 0 = 0 := by
            change (Equiv.swap (p1 2) x * p1) 0 = 0
            rw [swapKeep p1 2 0 x (by decide) (by simpa [hp10] using hx0)]
            exact hp10
          have hp21 : p2 1 = z := by
            change (Equiv.swap (p1 2) x * p1) 1 = z
            rw [swapKeep p1 2 1 x (by decide) (by simpa [hp11] using hzx.symm)]
            exact hp11
          have hp22 : p2 2 = x := by
            change (Equiv.swap (p1 2) x * p1) 2 = x
            exact swapAt p1 2 x
          let p3 : Equiv.Perm V := Equiv.swap (p2 3) y * p2
          have hp30 : p3 0 = 0 := by
            change (Equiv.swap (p2 3) y * p2) 0 = 0
            rw [swapKeep p2 3 0 y (by decide) (by simpa [hp20] using hy0)]
            exact hp20
          have hp31 : p3 1 = z := by
            change (Equiv.swap (p2 3) y * p2) 1 = z
            rw [swapKeep p2 3 1 y (by decide) (by simpa [hp21] using hzy.symm)]
            exact hp21
          have hp32 : p3 2 = x := by
            change (Equiv.swap (p2 3) y * p2) 2 = x
            rw [swapKeep p2 3 2 y (by decide) (by simpa [hp22] using hxy'.symm)]
            exact hp22
          have hp33 : p3 3 = y := by
            change (Equiv.swap (p2 3) y * p2) 3 = y
            exact swapAt p2 3 y
          let p4 : Equiv.Perm V := Equiv.swap (p3 4) w * p3
          have hp40 : p4 0 = 0 := by
            change (Equiv.swap (p3 4) w * p3) 0 = 0
            rw [swapKeep p3 4 0 w (by decide) (by simpa [hp30] using hw0)]
            exact hp30
          have hp41 : p4 1 = z := by
            change (Equiv.swap (p3 4) w * p3) 1 = z
            rw [swapKeep p3 4 1 w (by decide) (by simpa [hp31] using hzw.symm)]
            exact hp31
          have hp42 : p4 2 = x := by
            change (Equiv.swap (p3 4) w * p3) 2 = x
            rw [swapKeep p3 4 2 w (by decide) (by simpa [hp32] using hwx)]
            exact hp32
          have hp43 : p4 3 = y := by
            change (Equiv.swap (p3 4) w * p3) 3 = y
            rw [swapKeep p3 4 3 w (by decide) (by simpa [hp33] using hwy)]
            exact hp33
          have hp44 : p4 4 = w := by
            change (Equiv.swap (p3 4) w * p3) 4 = w
            exact swapAt p3 4 w
          have hcycle : HasC5 M p4 := by
            change M.Adj (p4 0) (p4 1) ∧ M.Adj (p4 1) (p4 2) ∧
              M.Adj (p4 2) (p4 3) ∧ M.Adj (p4 3) (p4 4) ∧
              M.Adj (p4 4) (p4 0)
            rw [hp40, hp41, hp42, hp43, hp44]
            exact ⟨h0z, M.symm.symm x z hxz, hxy, hyw,
              M.symm.symm 0 w h0w⟩
          exact False.elim (hno ⟨p4, hcycle⟩)
    exact hb hB

private lemma outside_deg_two_in_c5 (M : SimpleGraph V)
    (ht : TF M) (hs : Saturated M) (a : Equiv.Perm V) (ha : HasC5 M a) :
    OutsideTwo M a := by
  intro u hu
  let x : Fin 5 → V := fun i => a (onCycle i)
  let P : Fin 5 → Prop := fun i => M.Adj u (x i)
  have five (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    have hi : i.val < 5 := i.isLt
    have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
    rcases hv with h | h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))
  have idx (r : Fin 5) :
      (r + 1) + 1 = r + 2 ∧ (r + 2) + 1 = r + 3 ∧
      (r + 3) + 2 = r ∧ (r + 4) + 1 = r ∧
      r + 2 ≠ r ∧ r + 3 ≠ r := by
    rcases five r with rfl | rfl | rfl | rfl | rfl <;> decide
  have offsets (r l : Fin 5) :
      l = r ∨ l = r + 1 ∨ l = r + 2 ∨ l = r + 3 ∨ l = r + 4 := by
    rcases five r with rfl | rfl | rfl | rfl | rfl <;>
      rcases five l with rfl | rfl | rfl | rfl | rfl <;> decide
  have rev {b c : V} (h : M.Adj b c) : M.Adj c b := M.symm.symm b c h
  obtain ⟨h01, h12, h23, h34, h40⟩ := ha
  have edge (r : Fin 5) : M.Adj (x r) (x (r + 1)) := by
    rcases five r with rfl | rfl | rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h40
  have edge23 (r : Fin 5) : M.Adj (x (r + 2)) (x (r + 3)) := by
    rw [← (idx r).2.1]
    exact edge (r + 2)
  have edge40 (r : Fin 5) : M.Adj (x (r + 4)) (x r) := by
    have h := edge (r + 4)
    rw [(idx r).2.2.2.1] at h
    exact h
  have chord (r : Fin 5) : ¬ M.Adj (x r) (x (r + 2)) := by
    intro h
    have hnext := edge (r + 1)
    rw [(idx r).1] at hnext
    exact ht (x r) (x (r + 1)) (x (r + 2)) (edge r) hnext (rev h)
  have ind (i j : Fin 5) (e : M.Adj (x i) (x j)) (hi : P i) (hj : P j) : False :=
    ht u (x i) (x j) hi e (rev (show M.Adj u (x j) from hj))
  have cover (z : V) : (∃ i : Fin 5, z = x i) ∨ z = a 5 ∨ z = a 6 := by
    let w : V := a.symm z
    have hw : a w = z := a.apply_symm_apply z
    have hwlt : w.val < 7 := w.isLt
    by_cases h : w.val < 5
    · let i : Fin 5 := ⟨w.val, h⟩
      have he : w = onCycle i := Fin.ext rfl
      exact Or.inl ⟨i, hw.symm.trans (congrArg (fun b : V => a b) he)⟩
    · have hv : w.val = 5 ∨ w.val = 6 := by omega
      rcases hv with h5 | h6
      · have he : w = 5 := Fin.ext h5
        exact Or.inr (Or.inl (hw.symm.trans (congrArg (fun b : V => a b) he)))
      · have he : w = 6 := Fin.ext h6
        exact Or.inr (Or.inr (hw.symm.trans (congrArg (fun b : V => a b) he)))
  have une (i : Fin 5) : u ≠ x i := by
    intro he
    have hi : i.val < 5 := i.isLt
    rcases hu with h | h
    · have hv := congrArg (fun b : V => b.val) (a.injective (h.symm.trans he))
      change 5 = i.val at hv
      omega
    · have hv := congrArg (fun b : V => b.val) (a.injective (h.symm.trans he))
      change 6 = i.val at hv
      omega
  obtain ⟨v, hv⟩ : ∃ v : V, ∀ z : V,
      (z = a 5 ∨ z = a 6) → z ≠ u → z = v := by
    rcases hu with h | h
    · refine ⟨a 6, ?_⟩
      intro z hz hn
      exact hz.elim (fun hz5 => False.elim (hn (hz5.trans h.symm))) id
    · refine ⟨a 5, ?_⟩
      intro z hz hn
      exact hz.elim id (fun hz6 => False.elim (hn (hz6.trans h.symm)))
  have force (i : Fin 5) (hi : ¬ P i)
      (hn : ∀ j : Fin 5, P j → ¬ M.Adj (x i) (x j)) : M.Adj v (x i) := by
    obtain ⟨z, huz, hiz⟩ := hs u (x i) (une i) hi
    rcases cover z with ⟨j, hj⟩ | hz
    · rw [hj] at huz hiz
      exact False.elim (hn j huz hiz)
    · have hzu : z ≠ u := by
        intro he
        rw [he] at huz
        exact M.loopless.irrefl u huz
      rw [hv z hz hzu] at hiz
      exact rev hiz
  have pair : ∃ i j : Fin 5, i ≠ j ∧ P i ∧ P j := by
    classical
    apply Classical.byContradiction
    intro hn
    by_cases hex : ∃ r : Fin 5, P r
    · obtain ⟨r, hr⟩ := hex
      have unique (j : Fin 5) (hj : P j) : j = r := by
        apply Classical.byContradiction
        intro hne
        exact hn ⟨j, r, hne, hj, hr⟩
      have nv2 : ¬ P (r + 2) := fun h => (idx r).2.2.2.2.1 (unique _ h)
      have nv3 : ¬ P (r + 3) := fun h => (idx r).2.2.2.2.2 (unique _ h)
      have e2 := force (r + 2) nv2 (by
        intro j hj he
        rw [unique j hj] at he
        exact chord r (rev he))
      have e3 := force (r + 3) nv3 (by
        intro j hj he
        rw [unique j hj] at he
        apply chord (r + 3)
        rw [(idx r).2.2.1]
        exact he)
      exact ht v (x (r + 2)) (x (r + 3)) e2 (edge23 r) (rev e3)
    · have empty (i : Fin 5) : ¬ P i := fun hi => hex ⟨i, hi⟩
      have e0 := force 0 (empty 0) (fun j hj => False.elim (empty j hj))
      have e1 := force 1 (empty 1) (fun j hj => False.elim (empty j hj))
      exact ht v (x 0) (x 1) e0 h01 (rev e1)
  have pack (r : Fin 5) (hr : P r) (hr2 : P (r + 2)) :
      ∃ i j : Fin 5, i ≠ j ∧ ∀ l : Fin 5, P l ↔ l = i ∨ l = j := by
    refine ⟨r, r + 2, (idx r).2.2.2.2.1.symm, ?_⟩
    intro l
    constructor
    · intro hl
      rcases offsets r l with h | h | h | h | h
      · exact Or.inl h
      · rw [h] at hl
        exact False.elim (ind r (r + 1) (edge r) hr hl)
      · exact Or.inr h
      · rw [h] at hl
        exact False.elim (ind (r + 2) (r + 3) (edge23 r) hr2 hl)
      · rw [h] at hl
        exact False.elim (ind (r + 4) r (edge40 r) hl hr)
    · intro hl
      exact hl.elim (fun h => h.symm ▸ hr) (fun h => h.symm ▸ hr2)
  obtain ⟨i, j, hij, hi, hj⟩ := pair
  rcases offsets i j with h | h | h | h | h
  · exact False.elim (hij h.symm)
  · rw [h] at hj
    exact False.elim (ind i (i + 1) (edge i) hi hj)
  · rw [h] at hj
    exact pack i hi hj
  · apply pack j hj
    rw [h, (idx i).2.2.1]
    exact hi
  · rw [h] at hj
    exact False.elim (ind (i + 4) i (edge40 i) hj hi)

private def cycleEdges : List (V × V) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

private def templateEdges (t : Fin 3) : List (V × V) :=
  cycleEdges ++
    (match t.val with
      | 0 => [(5, 0), (5, 2), (6, 0), (6, 2)]
      | 1 => [(5, 0), (5, 2), (6, 1), (6, 3), (5, 6)]
      | _ => [(5, 0), (5, 2), (6, 2), (6, 4)])

private def TemplateAdj (t : Fin 3) (x y : V) : Prop :=
  (x, y) ∈ templateEdges t ∨ (y, x) ∈ templateEdges t

private abbrev CoverStep (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

private abbrev CoverDisjoint (i j k l : Fin 5) : Prop :=
  i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

private def coverPattern (i j k l : Fin 5) : List (V × V) :=
  cycleEdges ++
    ([(5, onCycle i), (5, onCycle j), (6, onCycle k), (6, onCycle l)] ++
      (if CoverDisjoint i j k l then [(5, 6)] else []))

private def coverRelabel (r : Fin 5) (b : Bool) (x : V) : V :=
  if h : x.val < 5 then
    let m : Fin 5 := ⟨x.val, h⟩
    onCycle (if b then r - m else r + m)
  else x

private def coverInverse (r : Fin 5) (b : Bool) : Fin 5 :=
  if b then r else 0 - r

local instance (t : Fin 3) (x y : V) : Decidable (TemplateAdj t x y) := by
  unfold TemplateAdj
  infer_instance

private theorem cover_relabel_inverse :
    (∀ (r : Fin 5) (b : Bool) (x : V),
       coverRelabel (coverInverse r b) b (coverRelabel r b x) = x) ∧
    (∀ (r : Fin 5) (b : Bool) (x : V),
       coverRelabel r b (coverRelabel (coverInverse r b) b x) = x) := by
  constructor <;> decide

private theorem cover_cycle_facts :
    (∀ m : Fin 5, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) ∧
    (∀ m : Fin 5, (onCycle m, onCycle (m + 1)) ∈ cycleEdges) ∧
    (∀ m n : Fin 5, m ≠ n → ¬ CoverStep m n →
       ∃ z : Fin 5, CoverStep m z ∧ CoverStep n z) := by
  constructor
  · decide
  · constructor <;> decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cover_pattern_certificate :
    ∀ i j k l : Fin 5, i ≠ j → k ≠ l → ¬ CoverStep i j → ¬ CoverStep k l →
      ∃ (r : Fin 5) (b : Bool) (t : Fin 3),
        (coverPattern i j k l).all (fun e =>
          decide (TemplateAdj t (coverRelabel r b e.1) (coverRelabel r b e.2))) = true := by
  decide

private lemma three_templates_cover (M : SimpleGraph V)
    (ht : TF M) (hs : Saturated M) (a : Equiv.Perm V)
    (ha : HasC5 M a) (ho : OutsideTwo M a) :
    ∃ (t : Fin 3) (e : Equiv.Perm V),
      ∀ x y, M.Adj x y → TemplateAdj t (e x) (e y) := by
  obtain ⟨i, j, hij, h5⟩ := ho (a 5) (Or.inl rfl)
  obtain ⟨k, l, hkl, h6⟩ := ho (a 6) (Or.inr rfl)
  have rev {u v : V} (h : M.Adj u v) : M.Adj v u := M.symm.symm u v h
  have edge (m : Fin 5) : M.Adj (a (onCycle m)) (a (onCycle (m + 1))) := by
    rcases cover_cycle_facts.1 m with rfl | rfl | rfl | rfl | rfl
    · exact ha.1
    · exact ha.2.1
    · exact ha.2.2.1
    · exact ha.2.2.2.1
    · exact ha.2.2.2.2
  have stepEdge {m n : Fin 5} (h : CoverStep m n) :
      M.Adj (a (onCycle m)) (a (onCycle n)) := by
    rcases h with h | h
    · rw [h]
      exact edge m
    · rw [h]
      exact rev (edge n)
  have notStep (u : V) {m n : Fin 5}
      (hm : M.Adj u (a (onCycle m))) (hn : M.Adj u (a (onCycle n))) :
      ¬ CoverStep m n := by
    intro h
    exact ht u (a (onCycle m)) (a (onCycle n)) hm (stepEdge h) (rev hn)
  have n5 : ¬ CoverStep i j :=
    notStep (a 5) ((h5 i).2 (Or.inl rfl)) ((h5 j).2 (Or.inr rfl))
  have n6 : ¬ CoverStep k l :=
    notStep (a 6) ((h6 k).2 (Or.inl rfl)) ((h6 l).2 (Or.inr rfl))
  obtain ⟨r, b, t, hcert⟩ := cover_pattern_certificate i j k l hij hkl n5 n6
  let P := coverPattern i j k l
  have base (p : V × V) (h : p ∈ cycleEdges) : p ∈ P :=
    List.mem_append.mpr (Or.inl h)
  have leg (p : V × V)
      (h : p ∈ ([(5, onCycle i), (5, onCycle j),
                   (6, onCycle k), (6, onCycle l)] : List (V × V))) : p ∈ P :=
    List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl h)))
  have cross (h : M.Adj (a 5) (a 6)) : ((5, 6) : V × V) ∈ P := by
    have noCommon (m : Fin 5) (hm : m = i ∨ m = j) (hn : m = k ∨ m = l) : False :=
      ht (a 5) (a 6) (a (onCycle m)) h ((h6 m).2 hn) (rev ((h5 m).2 hm))
    have hd : CoverDisjoint i j k l :=
      ⟨fun e => noCommon i (Or.inl rfl) (Or.inl e),
       fun e => noCommon i (Or.inl rfl) (Or.inr e),
       fun e => noCommon j (Or.inr rfl) (Or.inl e),
       fun e => noCommon j (Or.inr rfl) (Or.inr e)⟩
    change ((5, 6) : V × V) ∈ coverPattern i j k l
    unfold coverPattern
    rw [if_pos hd]
    exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (by simp))))
  have attach5 (m : Fin 5) (h : M.Adj (a 5) (a (onCycle m))) : (5, onCycle m) ∈ P := by
    apply leg
    rcases (h5 m).1 h with rfl | rfl <;> simp
  have attach6 (m : Fin 5) (h : M.Adj (a 6) (a (onCycle m))) : (6, onCycle m) ∈ P := by
    apply leg
    rcases (h6 m).1 h with rfl | rfl <;> simp
  have cycleSupport (m n : Fin 5) (h : M.Adj (a (onCycle m)) (a (onCycle n))) :
      (onCycle m, onCycle n) ∈ P ∨ (onCycle n, onCycle m) ∈ P := by
    by_cases hs' : CoverStep m n
    · rcases hs' with hmn | hnm
      · exact Or.inl (base _ (hmn.symm ▸ cover_cycle_facts.2.1 m))
      · exact Or.inr (base _ (hnm.symm ▸ cover_cycle_facts.2.1 n))
    · have hne : m ≠ n := by
        intro he
        subst n
        exact M.loopless.irrefl _ h
      obtain ⟨z, hmz, hnz⟩ := cover_cycle_facts.2.2 m n hne hs'
      exact False.elim (ht _ _ _ h (stepEdge hnz) (rev (stepEdge hmz)))
  have classify (p : V) : (∃ m : Fin 5, p = onCycle m) ∨ p = 5 ∨ p = 6 := by
    by_cases hp : p.val < 5
    · exact Or.inl ⟨⟨p.val, hp⟩, Fin.ext rfl⟩
    · have hv : p.val = 5 ∨ p.val = 6 := by
        have hb := p.isLt
        omega
      exact Or.inr (hv.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h)))
  have support (p q : V) (h : M.Adj (a p) (a q)) : (p, q) ∈ P ∨ (q, p) ∈ P := by
    rcases classify p with ⟨m, rfl⟩ | rfl | rfl <;>
      rcases classify q with ⟨n, rfl⟩ | rfl | rfl
    · exact cycleSupport m n h
    · exact Or.inr (attach5 m (rev h))
    · exact Or.inr (attach6 m (rev h))
    · exact Or.inl (attach5 n h)
    · exact False.elim (M.loopless.irrefl _ h)
    · exact Or.inl (cross h)
    · exact Or.inl (attach6 n h)
    · exact Or.inr (cross (rev h))
    · exact False.elim (M.loopless.irrefl _ h)
  have covered (p q : V) (h : (p, q) ∈ P) :
      TemplateAdj t (coverRelabel r b p) (coverRelabel r b q) := by
    exact of_decide_eq_true (List.all_eq_true.mp hcert (p, q) h)
  let p : Equiv.Perm V :=
    { toFun := coverRelabel r b
      invFun := coverRelabel (coverInverse r b) b
      left_inv := cover_relabel_inverse.1 r b
      right_inv := cover_relabel_inverse.2 r b }
  refine ⟨t, a.symm.trans p, ?_⟩
  intro x y hxy
  have h' : M.Adj (a (a.symm x)) (a (a.symm y)) := by
    simpa only [Equiv.apply_symm_apply] using hxy
  change TemplateAdj t (coverRelabel r b (a.symm x)) (coverRelabel r b (a.symm y))
  rcases support (a.symm x) (a.symm y) h' with h | h
  · exact covered _ _ h
  · exact (covered _ _ h).elim Or.inr Or.inl

private def vertexAssignments : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let ds := vertexAssignments n
    ds.map (fun d => false :: d) ++ ds.map (fun d => true :: d)

private abbrev ColoredEdge := (V × V) × Bool

private def edgeAssignments : List (V × V) → List (List ColoredEdge)
  | [] => [[]]
  | e :: es =>
    let cs := edgeAssignments es
    cs.map (fun c => (e, false) :: c) ++ cs.map (fun c => (e, true) :: c)

private lemma edgeAssignments_mem (es : List (V × V)) (c : V → V → Bool) :
    es.map (fun e => (e, c e.1 e.2)) ∈ edgeAssignments es := by
  induction es with
  | nil => simp [edgeAssignments]
  | cons e es ih =>
    change (e, c e.1 e.2) :: es.map (fun p => (p, c p.1 p.2)) ∈
      (edgeAssignments es).map (fun cs => (e, false) :: cs) ++
      (edgeAssignments es).map (fun cs => (e, true) :: cs)
    rw [List.mem_append]
    cases c e.1 e.2 with
    | false =>
      exact Or.inl (List.mem_map.mpr ⟨_, ih, rfl⟩)
    | true =>
      exact Or.inr (List.mem_map.mpr ⟨_, ih, rfl⟩)

private def vertexBit (ds : List Bool) (x : V) : Bool :=
  (ds[x.val]?).getD false

private def edgeOK (ds : List Bool) (p : ColoredEdge) : Bool :=
  !((vertexBit ds p.1.1 == p.2) && (vertexBit ds p.1.2 == p.2))

private def templateCheck (t : Fin 3) : Bool :=
  (edgeAssignments (templateEdges t)).all fun cs =>
    (vertexAssignments 7).any fun ds => cs.all (edgeOK ds)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma template_certificate (t : Fin 3) : templateCheck t = true := by
  fin_cases t <;> rfl

private lemma templates_colorable (t : Fin 3) (c : V → V → Bool)
    (hc : ∀ x y, c x y = c y x) :
    ∃ d : V → Bool, ∀ x y, TemplateAdj t x y →
      ¬ (d x = c x y ∧ d y = c x y) := by
  let cs := (templateEdges t).map (fun e => (e, c e.1 e.2))
  have hm : cs ∈ edgeAssignments (templateEdges t) :=
    edgeAssignments_mem (templateEdges t) c
  have hall : (edgeAssignments (templateEdges t)).all
      (fun bs => (vertexAssignments 7).any (fun ds => bs.all (edgeOK ds))) = true :=
    template_certificate t
  have hany : (vertexAssignments 7).any (fun ds => cs.all (edgeOK ds)) = true :=
    List.all_eq_true.mp hall cs hm
  obtain ⟨ds, _, hd⟩ := List.any_eq_true.mp hany
  have oriented (x y : V) (hxy : (x, y) ∈ templateEdges t) :
      ¬ (vertexBit ds x = c x y ∧ vertexBit ds y = c x y) := by
    have hp : ((x, y), c x y) ∈ cs := List.mem_map.mpr ⟨(x, y), hxy, rfl⟩
    have hok : edgeOK ds ((x, y), c x y) = true :=
      List.all_eq_true.mp hd _ hp
    intro hbad
    simp [edgeOK, hbad.1, hbad.2] at hok
  refine ⟨vertexBit ds, ?_⟩
  intro x y hxy
  rcases hxy with hxy | hyx
  · exact oriented x y hxy
  · intro hbad
    exact oriented y x hyx ⟨hbad.2.trans (hc x y), hbad.1.trans (hc x y)⟩
-- === END HELPERS ===

theorem certified_link7 : H1 := by
  classical
  intro k L hk ht c hc
  obtain ⟨f, M, htM, hsM, hmap⟩ := exists_maximal_tf k L hk ht
  by_cases hb : Bip M
  · obtain ⟨d, hd⟩ := hb
    refine ⟨fun i => d (f i), ?_⟩
    intro i j hij hbad
    exact hd (f i) (f j) (hmap i j hij) (hbad.1.trans hbad.2.symm)
  · obtain ⟨a, ha⟩ := exists_c5_of_not_bipartite M htM hsM hb
    have ho := outside_deg_two_in_c5 M htM hsM a ha
    obtain ⟨t, e, he⟩ := three_templates_cover M htM hsM a ha ho
    let g : Fin k → V := fun i => e (f i)
    have hg : Function.Injective g := fun _ _ h => f.injective (e.injective h)
    let C (x y : V) : Bool :=
      if h : ∃ i j : Fin k, g i = x ∧ g j = y then
        c (Classical.choose h) (Classical.choose (Classical.choose_spec h))
      else false
    have C_eq (i j : Fin k) : C (g i) (g j) = c i j := by
      have h : ∃ u v : Fin k, g u = g i ∧ g v = g j := ⟨i, j, rfl, rfl⟩
      have hs := Classical.choose_spec (Classical.choose_spec h)
      have hi : Classical.choose h = i := hg hs.1
      have hj : Classical.choose (Classical.choose_spec h) = j := hg hs.2
      simp only [C, dif_pos h]
      exact (congrArg (fun u => c u (Classical.choose (Classical.choose_spec h))) hi).trans
        (congrArg (c i) hj)
    have C_sym (x y : V) : C x y = C y x := by
      by_cases h : ∃ i j : Fin k, g i = x ∧ g j = y
      · obtain ⟨i, j, rfl, rfl⟩ := h
        simpa only [C_eq] using hc i j
      · have h' : ¬ ∃ i j : Fin k, g i = y ∧ g j = x := by
          rintro ⟨j, i, hj, hi⟩
          exact h ⟨i, j, hi, hj⟩
        simp only [C, dif_neg h, dif_neg h']
    obtain ⟨d, hd⟩ := templates_colorable t C C_sym
    refine ⟨fun i => d (g i), ?_⟩
    intro i j hij
    have hEdge : TemplateAdj t (g i) (g j) := he (f i) (f j) (hmap i j hij)
    simpa only [C_eq] using hd (g i) (g j) hEdge

private lemma transversal_le_of_free {n k : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hk : k ≤ S.card)
    (hfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S) :
    G.cliqueTransversalNumber ≤ n - k := by
  classical
  have hT : G.IsCliqueTransversal Sᶜ := by
    intro K hK
    by_contra! h
    apply hfree K hK
    intro x hx
    exact not_not.mp (by simpa only [mem_compl] using h x hx)
  have hle : G.cliqueTransversalNumber ≤ Sᶜ.card := csInf_le' ⟨Sᶜ, hT, rfl⟩
  rw [card_compl, Fintype.card_fin] at hle
  exact hle.trans (Nat.sub_le_sub_left hk n)

private lemma free_of_subset {V : Type*} {G : SimpleGraph V} {S T : Finset V}
    (hST : S ⊆ T) (hT : ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S :=
  fun K hK hKS => hT K hK (hKS.trans hST)

private lemma free_of_indep {V : Type*} {G : SimpleGraph V} {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ I := by
  intro K hK hKI
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hK.2
  exact hI (hKI ha) (hKI hb) hab (hK.1.1 ha hb hab)

private lemma free_of_neighbor_subset {V : Type*} {G : SimpleGraph V} {v : V} {S : Finset V}
    (hS : ∀ u ∈ S, G.Adj v u) :
    ∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S := by
  classical
  intro K hK hKS
  have hcl : G.IsClique (↑(insert v K) : Set V) := by
    rw [coe_insert]
    exact hK.1.1.insert (fun u hu _ => hS u (hKS hu))
  have hv : v ∈ K := hK.1.2 hcl (subset_insert v K) (mem_insert_self v K)
  exact G.irrefl (hS v (hKS hv))

private lemma not_four_clique {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {v a b c : V} (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : False := by
  classical
  apply hG {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
  · have hv1 : v ∉ ({a, b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hva.ne, hvb.ne, hvc.ne⟩
    have ha1 : a ∉ ({b, c} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
    rw [card_insert_of_notMem hv1, card_insert_of_notMem ha1, card_pair hbc.ne]

private lemma free_iff_no_tri_no_lone {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 4) (S : Finset V) :
    (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ S) ↔
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) := by
  classical
  constructor
  · intro hfree
    refine ⟨?_, ?_⟩
    · intro a ha b hb c hc ⟨hab, hac, hbc⟩
      have h3 : G.IsNClique 3 {a, b, c} :=
        is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
      have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b, c} := by
        refine ⟨h3.1, ?_⟩
        intro t ht hsub x hx
        by_contra hx3
        have ha' : a ∈ t := hsub (by simp)
        have hb' : b ∈ t := hsub (by simp)
        have hc' : c ∈ t := hsub (by simp)
        have hxa : x ≠ a := fun h => hx3 (by simp [h])
        have hxb : x ≠ b := fun h => hx3 (by simp [h])
        have hxc : x ≠ c := fun h => hx3 (by simp [h])
        exact not_four_clique hG (ht hx ha' hxa) (ht hx hb' hxb) (ht hx hc' hxc) hab hac hbc
      apply hfree {a, b, c} ⟨hmax, by rw [h3.2]; omega⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · intro a ha b hb hab
      by_contra! hlone
      have h2 : G.IsClique (({a, b} : Finset V) : Set V) := by
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hab
        · exact hab.symm
        · exact (hxy rfl).elim
      have hmax : Maximal (fun t : Finset V => G.IsClique (t : Set V)) {a, b} := by
        refine ⟨h2, ?_⟩
        intro t ht hsub x hx
        by_contra hx2
        have hxa : x ≠ a := fun h => hx2 (by simp [h])
        have hxb : x ≠ b := fun h => hx2 (by simp [h])
        have ha' : a ∈ t := hsub (by simp)
        have hb' : b ∈ t := hsub (by simp)
        exact hlone x (ht hx ha' hxa) (ht hx hb' hxb)
      apply hfree {a, b} ⟨hmax, by rw [card_pair hab.ne]⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  · rintro ⟨htri, hlone⟩ K hK hKS
    by_cases h3 : 3 ≤ K.card
    · obtain ⟨t, htK, ht3⟩ := exists_subset_card_eq h3
      have hcl : G.IsNClique 3 t :=
        ⟨fun x hx y hy hxy => hK.1.1 (htK hx) (htK hy) hxy, ht3⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hcl
      exact htri a (hKS (htK (by simp))) b (hKS (htK (by simp))) c (hKS (htK (by simp)))
        ⟨hab, hac, hbc⟩
    · have h2 : K.card = 2 := by have := hK.2; omega
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
      have hadj : G.Adj a b := hK.1.1 (by simp) (by simp) hab
      obtain ⟨z, hza, hzb⟩ := hlone a (hKS (by simp)) b (hKS (by simp)) hadj
      have hcl : G.IsClique (↑(insert z ({a, b} : Finset V)) : Set V) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro u hu _
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact hza
        · exact hzb
      have hz : z ∈ ({a, b} : Finset V) :=
        hK.1.2 hcl (subset_insert z ({a, b} : Finset V)) (mem_insert_self z ({a, b} : Finset V))
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact G.irrefl hza
      · exact G.irrefl hzb

private lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ Q : SimpleGraph (Fin n), Q.CliqueFree 3 → ∃ s, Q.IsNIndepSet k s}
  have hne : sizes.Nonempty := ⟨0, fun _ _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  have hfin : sizes.Finite := (Set.finite_Iic n).subset fun k hk => by
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using card_le_univ s
  exact hne.csSup_mem hfin F hF

private lemma bound_of_good_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (c : Sym2 (Fin n) → Bool)
    (hc : ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => G.Adj x y ∧ (c s(x, y) = true ∨ ¬ ∃ z, G.Adj z x ∧ G.Adj z y)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim
      (fun ht => Or.inl (by rwa [Sym2.eq_swap]))
      (fun hl => Or.inr (fun ⟨z, hzy, hzx⟩ => hl ⟨z, hzx, hzy⟩))⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hF : F.CliqueFree 3 := by
    intro t ht
    have htG : G.IsNClique 3 t := ⟨fun x hx y hy hxy => (ht.1 hx hy hxy).1, ht.2⟩
    obtain ⟨a, ha, b, hb, hab, hfalse⟩ := (hc t htG).2
    have hFab := ht.1 ha hb hab
    have htri : ∃ z, G.Adj z a ∧ G.Adj z b := by
      have hne : ¬ t ⊆ {a, b} := by
        intro hsub
        have := card_le_card hsub
        rw [ht.2, card_pair hab] at this
        omega
      obtain ⟨z, hz, hz2⟩ := not_subset.mp hne
      have hza : z ≠ a := fun h => hz2 (by simp [h])
      have hzb : z ≠ b := fun h => hz2 (by simp [h])
      exact ⟨z, (ht.1 hz ha hza).1, (ht.1 hz hb hzb).1⟩
    have htrue : c s(a, b) = true := hFab.2.resolve_right (fun h => h htri)
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  obtain ⟨I, hI⟩ := H_attained F hF
  apply transversal_le_of_free G I hI.card_eq.ge
  intro K hK hKI
  by_cases h3 : 3 ≤ K.card
  · obtain ⟨t, htK, ht3⟩ := exists_subset_card_eq h3
    have htG : G.IsNClique 3 t := ⟨fun x hx y hy hxy => hK.1.1 (htK hx) (htK hy) hxy, ht3⟩
    obtain ⟨a, ha, b, hb, hab, htrue⟩ := (hc t htG).1
    exact hI.isIndepSet (hKI (htK ha)) (hKI (htK hb)) hab ⟨htG.1 ha hb hab, Or.inl htrue⟩
  · have h2 : K.card = 2 := by have := hK.2; omega
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h2
    have hadj : G.Adj a b := hK.1.1 (by simp) (by simp) hab
    have hlone : ¬ ∃ z, G.Adj z a ∧ G.Adj z b := by
      rintro ⟨z, hza, hzb⟩
      have hcl : G.IsClique (↑(insert z ({a, b} : Finset (Fin n))) : Set (Fin n)) := by
        rw [coe_insert]
        apply hK.1.1.insert
        intro u hu _
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact hza
        · exact hzb
      have hz : z ∈ ({a, b} : Finset (Fin n)) :=
        hK.1.2 hcl (subset_insert z ({a, b} : Finset (Fin n))) (mem_insert_self z ({a, b} : Finset (Fin n)))
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact G.irrefl hza
      · exact G.irrefl hzb
    exact hI.isIndepSet (hKI (by simp)) (hKI (by simp)) hab ⟨hadj, Or.inr hlone⟩

-- ============================================================================
-- Section 2: Minimal edge-Folkman core density and minimum degree >= 8
-- ============================================================================

private lemma has_both_signs {E : Type*} (s : Finset E) (z : E → ℚ)
    (htot : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := hnz
  constructor
  · by_contra! hle
    have hneg : ∑ j ∈ s, -z j = 0 := by simp [htot]
    have h0 := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (hle j hj))).mp hneg i hi
    exact hne (neg_eq_zero.mp h0)
  · by_contra! hge
    exact hne ((sum_eq_zero_iff_of_nonneg hge).mp htot i hi)

private lemma hypergraph_density {E T : Type*} [Fintype E] [Fintype T] (row : T → Finset E)
    (hram : ¬ ∃ c : E → Bool, ∀ t, (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false)
    (hmin : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t →
      (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false) :
    Fintype.card E ≤ Fintype.card T := by
  classical
  let A : (E → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, f i
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have htriv : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨c, hc⟩ := hmin e
    let c' (i : E) : Bool := if z i = 0 then c i else decide (0 < z i)
    apply hram
    refine ⟨c', fun t => ?_⟩
    by_cases h0 : ∀ i ∈ row t, z i = 0
    · obtain ⟨⟨i, hi, hci⟩, ⟨j, hj, hcj⟩⟩ := hc t (fun h => he (h0 e h))
      exact ⟨⟨i, hi, by simp [c', h0 i hi, hci]⟩, ⟨j, hj, by simp [c', h0 j hj, hcj]⟩⟩
    · push Not at h0
      obtain ⟨⟨i, hi, hpos⟩, ⟨j, hj, hneg⟩⟩ := has_both_signs (row t) z (congrFun hz t) h0
      exact ⟨⟨i, hi, by simp [c', hpos.ne', hpos]⟩, ⟨j, hj, by simp [c', hneg.ne, hneg.not_gt]⟩⟩
  have hinj : Function.Injective A := fun x y hxy =>
    sub_eq_zero.mp (htriv (x - y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

private lemma core_with_two_triangles {n : ℕ} (hlink : H1) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (harrow : ¬ ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)) :
    ∃ C : SimpleGraph (Fin n), C ≤ G ∧
      (∃ u v, C.Adj u v) ∧
      (∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) ∧
      (∀ a b, C.Adj a b → ∃ w z, w ≠ z ∧ C.Adj w a ∧ C.Adj w b ∧ C.Adj z a ∧ C.Adj z b) ∧
      (C.edgeFinset.card ≤ (C.cliqueFinset 3).card) ∧
      (∀ v, 0 < C.degree v → 8 ≤ C.degree v) ∧
      (¬ OMA.TriangleEdgeColorable C) ∧
      (∀ e ∈ C.edgeSet, OMA.TriangleEdgeColorable (C.deleteEdges {e})) := by
  classical
  let Good (D : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
    ∀ t : Finset (Fin n), D.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
  let Arr (D : SimpleGraph (Fin n)) : Prop := ¬ ∃ c, Good D c
  obtain ⟨C, hCG, hmin⟩ := exists_minimal_le_of_wellFoundedLT Arr G harrow
  have hC4 : C.CliqueFree 4 := hG.anti hCG
  have hbelow : ∀ D < C, ∃ c, Good D c := by
    intro D hlt
    by_contra hnc
    exact hlt.not_ge (hmin.2 hnc hlt.le)
  have hedge : ∃ u v, C.Adj u v := by
    by_contra! hno
    apply hmin.1
    refine ⟨fun _ => false, fun t ht => ?_⟩
    obtain ⟨a, b, _, hab, _⟩ := is3Clique_iff.mp ht
    exact (hno a b hab).elim
  have hdelE : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c := by
    intro e he
    apply hbelow (C.deleteEdges {e})
    refine lt_of_le_of_ne (C.deleteEdges_le _) ?_
    intro heq
    have hnot : e ∉ (C.deleteEdges {e}).edgeSet := by simp [SimpleGraph.edgeSet_deleteEdges]
    rw [heq] at hnot
    exact hnot he
  have htri : ∀ a b, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b := by
    intro a b hab
    obtain ⟨c, hc⟩ := hdelE s(a, b) hab
    by_contra! hno
    apply hmin.1
    refine ⟨c, fun t ht => hc t ⟨?_, ht.2⟩⟩
    intro x hx y hy hxy
    refine SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hxy, ?_⟩
    intro heq
    change s(x, y) = s(a, b) at heq
    have hne : ¬ t ⊆ {a, b} := by
      intro hsub
      have := card_le_card hsub
      rw [ht.2, card_pair hab.ne] at this
      omega
    obtain ⟨z, hz, hz2⟩ := not_subset.mp hne
    have hza : z ≠ a := fun h => hz2 (by simp [h])
    have hzb : z ≠ b := fun h => hz2 (by simp [h])
    have hmem : a ∈ t ∧ b ∈ t := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hx, hy⟩
      · exact ⟨hy, hx⟩
    exact hno z (ht.1 hz hmem.1 hza) (ht.1 hz hmem.2 hzb)
  have hdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card := by
    let E := {e : Sym2 (Fin n) // e ∈ C.edgeFinset}
    let T := {t : Finset (Fin n) // t ∈ C.cliqueFinset 3}
    let pairs (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) := t.sym2.filter (fun e => ¬ e.IsDiag)
    let row (t : T) : Finset E := (pairs t.val).subtype (· ∈ C.edgeFinset)
    have hmem_pairs : ∀ {t : Finset (Fin n)} {a b : Fin n},
        s(a, b) ∈ pairs t ↔ a ∈ t ∧ b ∈ t ∧ a ≠ b := by
      intro t a b; simp [pairs, and_assoc]
    have hpairs_edge : ∀ (t : T) {e : Sym2 (Fin n)}, e ∈ pairs t.val → e ∈ C.edgeFinset := by
      intro t e he
      induction e using Sym2.inductionOn with
      | _ a b =>
        obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp he
        have ht3 : C.IsNClique 3 t.val := (C.mem_cliqueFinset_iff).mp t.property
        exact C.mem_edgeFinset.mpr (ht3.1 ha hb hab)
    have hram : ¬ ∃ c : E → Bool, ∀ t : T,
        (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false := by
      rintro ⟨c, hc⟩
      apply hmin.1
      refine ⟨fun e => if h : e ∈ C.edgeFinset then c ⟨e, h⟩ else false, fun t ht => ?_⟩
      let t' : T := ⟨t, C.mem_cliqueFinset_iff.mpr ht⟩
      obtain ⟨⟨⟨e, he⟩, her, hce⟩, ⟨⟨f, hf⟩, hfr, hcf⟩⟩ := hc t'
      have hep : e ∈ pairs t := Finset.mem_subtype.mp her
      have hfp : f ∈ pairs t := Finset.mem_subtype.mp hfr
      constructor
      · induction e using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hep
          exact ⟨a, ha, b, hb, hab, by simpa [he] using hce⟩
      · induction f using Sym2.inductionOn with
        | _ a b =>
          obtain ⟨ha, hb, hab⟩ := hmem_pairs.mp hfp
          exact ⟨a, ha, b, hb, hab, by simpa [hf] using hcf⟩
    have hmine : ∀ e : E, ∃ c : E → Bool, ∀ t : T, e ∉ row t →
        (∃ i ∈ row t, c i = true) ∧ ∃ j ∈ row t, c j = false := by
      intro e
      obtain ⟨c, hc⟩ := hdelE e.val (C.mem_edgeFinset.mp e.property)
      refine ⟨fun x => c x.val, fun t hnot => ?_⟩
      have ht3 : C.IsNClique 3 t.val := C.mem_cliqueFinset_iff.mp t.property
      have hsurv : (C.deleteEdges {e.val}).IsNClique 3 t.val := by
        refine ⟨?_, ht3.2⟩
        intro a ha b hb hab
        refine SimpleGraph.deleteEdges_adj.mpr ⟨ht3.1 ha hb hab, ?_⟩
        intro heq
        change s(a, b) = e.val at heq
        apply hnot
        refine Finset.mem_subtype.mpr ?_
        rw [← heq]
        exact hmem_pairs.mpr ⟨ha, hb, hab⟩
      obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t.val hsurv
      have hp1 : s(a, b) ∈ pairs t.val := hmem_pairs.mpr ⟨ha, hb, hab⟩
      have hp2 : s(a', b') ∈ pairs t.val := hmem_pairs.mpr ⟨ha', hb', hab'⟩
      exact ⟨⟨⟨s(a, b), hpairs_edge t hp1⟩, Finset.mem_subtype.mpr hp1, htrue⟩,
             ⟨⟨s(a', b'), hpairs_edge t hp2⟩, Finset.mem_subtype.mpr hp2, hfalse⟩⟩
    have hcard := hypergraph_density row hram hmine
    have hEcard : Fintype.card E = C.edgeFinset.card := Fintype.card_coe C.edgeFinset
    have hTcard : Fintype.card T = (C.cliqueFinset 3).card := Fintype.card_coe (C.cliqueFinset 3)
    omega
  have hdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v := by
    intro v hv
    by_contra! hlt
    obtain ⟨u0, hu0⟩ := (C.degree_pos_iff_exists_adj v).mp hv
    obtain ⟨c, hc⟩ := hbelow (C.deleteIncidenceSet v) (by
      refine lt_of_le_of_ne (C.deleteIncidenceSet_le _) ?_
      intro heq
      have hbad : (C.deleteIncidenceSet v).Adj v u0 := by rwa [heq]
      exact (SimpleGraph.deleteIncidenceSet_adj.mp hbad).2.1 rfl)
    let N := C.neighborFinset v
    let k := N.card
    have hk : k ≤ 7 := by
      have : k = C.degree v := C.card_neighborFinset_eq_degree v
      omega
    let eqv : Fin k ≃ N := (Fintype.equivFinOfCardEq (Fintype.card_coe N)).symm
    let L : SimpleGraph (Fin k) := {
      Adj := fun i j => C.Adj (eqv i).val (eqv j).val
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => C.irrefl h⟩ }
    have hL3 : L.CliqueFree 3 := by
      intro t ht
      obtain ⟨i, j, l, hij, hil, hjl, rfl⟩ := is3Clique_iff.mp ht
      exact not_four_clique hC4
        ((C.mem_neighborFinset v _).mp (eqv i).property)
        ((C.mem_neighborFinset v _).mp (eqv j).property)
        ((C.mem_neighborFinset v _).mp (eqv l).property)
        hij hil hjl
    let colEdge (i j : Fin k) : Bool := c s((eqv i).val, (eqv j).val)
    have hsym : ∀ i j, colEdge i j = colEdge j i := fun i j => by simp [colEdge, Sym2.eq_swap]
    obtain ⟨d, hd⟩ := hlink k L hk hL3 colEdge hsym
    let colOf (x : Fin n) : Bool := if hx : x ∈ N then d (eqv.symm ⟨x, hx⟩) else false
    let c' : Sym2 (Fin n) → Bool := Sym2.lift ⟨fun x y =>
      if x = v then colOf y else if y = v then colOf x else c s(x, y), by
      intro x y
      by_cases hx : x = v <;> by_cases hy : y = v
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy, Sym2.eq_swap]⟩
    apply hmin.1
    refine ⟨c', fun t ht => ?_⟩
    by_cases hvt : v ∈ t
    · have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, ht.2]
      obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
      have hav_ne : a ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
      have hbv_ne : b ≠ v := (mem_erase.mp (by rw [heq]; simp)).1
      have htab : t = {v, a, b} := by rw [← insert_erase hvt, heq]
      subst htab
      have hva : C.Adj v a := ht.1 (by simp) (by simp) hav_ne.symm
      have hvb : C.Adj v b := ht.1 (by simp) (by simp) hbv_ne.symm
      have hab' : C.Adj a b := ht.1 (by simp) (by simp) hab
      have haN : a ∈ N := (C.mem_neighborFinset v a).mpr hva
      have hbN : b ∈ N := (C.mem_neighborFinset v b).mpr hvb
      let i := eqv.symm ⟨a, haN⟩
      let j := eqv.symm ⟨b, hbN⟩
      have heqvi : (eqv i).val = a := by simp [i]
      have heqvj : (eqv j).val = b := by simp [j]
      have hLij : L.Adj i j := by change C.Adj (eqv i).val (eqv j).val; rw [heqvi, heqvj]; exact hab'
      have hnot := hd i j hLij
      have hcva : c' s(v, a) = d i := by simp [c', colOf, haN, i]
      have hcvb : c' s(v, b) = d j := by simp [c', colOf, hbN, j]
      have hcab : c' s(a, b) = colEdge i j := by
        simp [c', hav_ne, hbv_ne, colEdge, heqvi, heqvj]
      cases h1 : d i <;> cases h2 : d j <;> cases h3 : colEdge i j
      · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
      · exact ⟨⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩,
               ⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨v, by simp, b, by simp, hvb.ne, by rw [hcvb, h2]⟩⟩
      · exact ⟨⟨v, by simp, a, by simp, hva.ne, by rw [hcva, h1]⟩,
               ⟨a, by simp, b, by simp, hab, by rw [hcab, h3]⟩⟩
      · exact (hnot ⟨by rw [h1, h3], by rw [h2, h3]⟩).elim
    · have hsurv : (C.deleteIncidenceSet v).IsNClique 3 t := by
        refine ⟨?_, ht.2⟩
        intro a ha b hb hab
        exact SimpleGraph.deleteIncidenceSet_adj.mpr
          ⟨ht.1 ha hb hab, fun h => hvt (h ▸ ha), fun h => hvt (h ▸ hb)⟩
      obtain ⟨⟨a, ha, b, hb, hab, htrue⟩, ⟨a', ha', b', hb', hab', hfalse⟩⟩ := hc t hsurv
      have hav : a ≠ v := fun h => hvt (h ▸ ha)
      have hbv : b ≠ v := fun h => hvt (h ▸ hb)
      have hav' : a' ≠ v := fun h => hvt (h ▸ ha')
      have hbv' : b' ≠ v := fun h => hvt (h ▸ hb')
      exact ⟨⟨a, ha, b, hb, hab, by simp [c', hav, hbv, htrue]⟩,
             ⟨a', ha', b', hb', hab', by simp [c', hav', hbv', hfalse]⟩⟩
  exact ⟨C, hCG, hedge, htri, FullNeighborhood.double_common C hmin.1 hdelE, hdens, hdeg, hmin.1, hdelE⟩

-- ============================================================================
-- Section 3: Exact Core-Averaged Safe-Outsider Identity
-- ============================================================================

private lemma link_eq_twice_tri {n : ℕ} (C : SimpleGraph (Fin n)) : ∀ v : Fin n,
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
        2 * ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card := by
    classical
    intro v
    let P := (C.neighborFinset v ×ˢ C.neighborFinset v).filter (fun p => C.Adj p.1 p.2)
    have hP : P.card = ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.card_filter]
    rw [← hP]
    let f : Fin n × Fin n → Finset (Fin n) := fun p => {v, p.1, p.2}
    have hmaps : ∀ p ∈ P, f p ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t) := by
      intro ⟨a, b⟩ hp
      simp only [P, mem_filter, mem_product, C.mem_neighborFinset] at hp
      refine mem_filter.mpr ⟨C.mem_cliqueFinset_iff.mpr ?_, by simp [f]⟩
      exact is3Clique_triple_iff.mpr ⟨hp.1.1, hp.1.2, hp.2⟩
    have hfib : ∀ t ∈ (C.cliqueFinset 3).filter (fun t => v ∈ t),
        (P.filter (fun p => f p = t)).card = 2 := by
      intro t ht
      obtain ⟨ht3, hvt⟩ := mem_filter.mp ht
      have hcl := C.mem_cliqueFinset_iff.mp ht3
      have hcard : (t.erase v).card = 2 := by rw [card_erase_of_mem hvt, hcl.2]
      obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
      have ht_eq : t = {v, a, b} := by rw [← insert_erase hvt, heq]
      have hva : C.Adj v a := hcl.1 hvt (by rw [ht_eq]; simp) (by
        intro h; have : a ∈ t.erase v := by rw [heq]; simp
        exact (mem_erase.mp this).1 h.symm)
      have hvb : C.Adj v b := hcl.1 hvt (by rw [ht_eq]; simp) (by
        intro h; have : b ∈ t.erase v := by rw [heq]; simp
        exact (mem_erase.mp this).1 h.symm)
      have hab' : C.Adj a b := hcl.1 (by rw [ht_eq]; simp) (by rw [ht_eq]; simp) hab
      have hset : P.filter (fun p => f p = t) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [P, f, mem_filter, mem_product, C.mem_neighborFinset, mem_insert, mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hvx, hvy⟩, hxy⟩, hfeq⟩
          have hx : x ∈ ({a, b} : Finset (Fin n)) := by
            have hx1 : x ∈ t := by rw [← hfeq]; simp
            have hx2 : x ∈ t.erase v := mem_erase.mpr ⟨hvx.ne.symm, hx1⟩
            rwa [heq] at hx2
          have hy : y ∈ ({a, b} : Finset (Fin n)) := by
            have hy1 : y ∈ t := by rw [← hfeq]; simp
            have hy2 : y ∈ t.erase v := mem_erase.mpr ⟨hvy.ne.symm, hy1⟩
            rwa [heq] at hy2
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (C.irrefl hxy).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (C.irrefl hxy).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hva, hvb⟩, hab'⟩, ht_eq.symm⟩
          · refine ⟨⟨⟨hvb, hva⟩, hab'.symm⟩, ?_⟩
            rw [ht_eq]; ext z; simp [or_comm]
      rw [hset, card_pair]
      intro h
      exact hab (Prod.mk.inj h).1
    have hcnt := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hcnt, Finset.sum_congr rfl hfib]
    simp [mul_comm]

private lemma sum_link_eq_six_tri {n : ℕ} (C : SimpleGraph (Fin n)) :
    (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
      6 * (C.cliqueFinset 3).card := by
  classical
  have hstep := link_eq_twice_tri C
  simp_rw [hstep, ← Finset.mul_sum]
  have hsum3 : (∑ v : Fin n, ((C.cliqueFinset 3).filter (fun t => v ∈ t)).card) =
      3 * (C.cliqueFinset 3).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h3 : ∀ t ∈ C.cliqueFinset 3, (∑ v : Fin n, if v ∈ t then 1 else 0) = 3 := by
      intro t ht
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact (C.mem_cliqueFinset_iff.mp ht).2
    rw [Finset.sum_congr rfl h3]
    simp [mul_comm]
  rw [hsum3]
  omega


-- ============================================================================
-- Section 4: Elementary small Ramsey bounds & free sets on 6 and 9 vertices
-- ============================================================================

private lemma indep_two_of_K4_free {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 4 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 2 := by
  classical
  by_contra! hno
  obtain ⟨S, hSA, hS4⟩ := exists_subset_card_eq hA
  apply hG S
  refine ⟨?_, hS4⟩
  intro x hx y hy hxy
  by_contra hna
  apply hno {x, y}
  · intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact hSA ‹_›
  · intro u hu v hv huv hadj
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact hna hadj
    · exact hna hadj.symm
    · exact huv rfl
  · exact card_pair hxy

private lemma indep_two_of_K3_free_on {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 3 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 2 := by
  classical
  obtain ⟨S, hSA, hS3⟩ := exists_subset_card_eq hA
  obtain ⟨a, S', haS', heqS, hS'2⟩ := Finset.card_eq_succ.mp hS3
  obtain ⟨b, c, hbc, rfl⟩ := card_eq_two.mp hS'2
  have haS : a ∈ A := hSA (by rw [← heqS]; simp)
  have hbS : b ∈ A := hSA (by rw [← heqS]; simp)
  have hcS : c ∈ A := hSA (by rw [← heqS]; simp)
  have hab_ne : a ≠ b := fun h => haS' (by simp [h])
  have hac_ne : a ≠ c := fun h => haS' (by simp [h])
  by_cases hab : G.Adj a b
  · by_cases hac : G.Adj a c
    · by_cases hbc' : G.Adj b c
      · exact (h3 a haS b hbS c hcS ⟨hab, hac, hbc'⟩).elim
      · refine ⟨{b, c}, fun x hx => ?_, fun u hu v hv huv hadj => ?_, card_pair hbc⟩
        · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact huv rfl
          · exact hbc' hadj
          · exact hbc' hadj.symm
          · exact huv rfl
    · refine ⟨{a, c}, fun x hx => ?_, fun u hu v hv huv hadj => ?_, card_pair hac_ne⟩
      · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact huv rfl
        · exact hac hadj
        · exact hac hadj.symm
        · exact huv rfl
  · refine ⟨{a, b}, fun x hx => ?_, fun u hu v hv huv hadj => ?_, card_pair hab_ne⟩
    · simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
    · simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact huv rfl
      · exact hab hadj
      · exact hab hadj.symm
      · exact huv rfl

private lemma indep_three_of_K3_free_on {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 6 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 3 := by
  classical
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A.card)
  let N := A.filter (G.Adj v)
  let M := (A.erase v).filter (fun u => ¬ G.Adj v u)
  have hpart : N.card + M.card = A.card - 1 := by
    have hdis : Disjoint N M := disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : N ∪ M = A.erase v := by
      ext x
      simp only [N, M, mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hx, hxv⟩ | ⟨⟨hxv, hx⟩, _⟩)
        · exact ⟨hxv.ne.symm, hx⟩
        · exact ⟨hxv, hx⟩
      · rintro ⟨hne, hx⟩
        by_cases h : G.Adj v x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨⟨hne, hx⟩, h⟩
    rw [← card_union_of_disjoint hdis, hunion, card_erase_of_mem hv]
  by_cases hN : 3 ≤ N.card
  · obtain ⟨I, hIN, hI3⟩ := exists_subset_card_eq hN
    refine ⟨I, hIN.trans (filter_subset _ _), ?_, hI3⟩
    intro x hx y hy hxy hadj
    have hx' := mem_filter.mp (hIN hx)
    have hy' := mem_filter.mp (hIN hy)
    exact h3 v hv x hx'.1 y hy'.1 ⟨hx'.2, hy'.2, hadj⟩
  · have hM : 3 ≤ M.card := by omega
    have hM3 : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
      fun a ha b hb c hc => h3 a (erase_subset v A (filter_subset _ _ ha))
        b (erase_subset v A (filter_subset _ _ hb)) c (erase_subset v A (filter_subset _ _ hc))
    obtain ⟨J, hJM, hJi, hJ2⟩ := indep_two_of_K3_free_on G M hM3 hM
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hv, hJM.trans ((filter_subset _ _).trans (erase_subset _ _))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ2]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj

private lemma indep_four_of_K3_free_on {V : Type*} (G : SimpleGraph V) (A : Finset V)
    (h3 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hA : 9 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 4 := by
  classical
  obtain ⟨S, hSA, hS9⟩ := exists_subset_card_eq hA
  have hS3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
    fun a ha b hb c hc => h3 a (hSA ha) b (hSA hb) c (hSA hc)
  by_cases h4 : ∃ v ∈ S, 4 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, hv, hdv⟩ := h4
    obtain ⟨I, hIN, hI4⟩ := exists_subset_card_eq hdv
    refine ⟨I, hIN.trans ((filter_subset _ _).trans hSA), ?_, hI4⟩
    intro x hx y hy hxy hadj
    have hx' := mem_filter.mp (hIN hx)
    have hy' := mem_filter.mp (hIN hy)
    exact hS3 v hv x hx'.1 y hy'.1 ⟨hx'.2, hy'.2, hadj⟩
  · push Not at h4
    have hex : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 2 := by
      by_contra! hge3
      have hall3 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 3 := fun v hv => by
        have := h4 v hv; have := hge3 v hv; omega
      have hsum : (∑ v ∈ S, (S.filter (G.Adj v)).card) = 27 := by
        rw [sum_congr rfl hall3]; simp [hS9]
      let E := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
      have hEcard : E.card = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
        rw [card_filter, sum_product]
        exact sum_congr rfl fun v _ => by rw [card_filter]
      have heven : Even E.card := by
        let H := G.induce (S : Set V)
        have hEq : E.card = ∑ v : S, H.degree v := by
          rw [hEcard]
          rw [← Finset.sum_attach S (fun v => (S.filter (G.Adj v)).card)]
          apply sum_congr rfl
          intro v _
          rw [← H.card_neighborFinset_eq_degree v]
          refine Finset.card_bij (fun x hx => ⟨x, (mem_filter.mp hx).1⟩) ?_ ?_ ?_
          · intro x hx; exact (H.mem_neighborFinset v ⟨x, (mem_filter.mp hx).1⟩).mpr (mem_filter.mp hx).2
          · intro x1 _ x2 _ h; exact congrArg Subtype.val h
          · intro y hy
            exact ⟨y.val, mem_filter.mpr ⟨y.property, (H.mem_neighborFinset v y).mp hy⟩, rfl⟩
        have hdegSum : ∑ v : S, H.degree v = 2 * H.edgeFinset.card :=
          SimpleGraph.sum_degrees_eq_twice_card_edges H
        rw [hEq, hdegSum]
        exact ⟨H.edgeFinset.card, by ring⟩
      rw [hEcard, hsum] at heven
      obtain ⟨r, hr⟩ := heven
      omega
    obtain ⟨v, hv, hdv⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hMcard : 6 ≤ M.card := by
      have hdis : Disjoint (S.filter (G.Adj v)) M :=
        disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : (S.filter (G.Adj v)) ∪ M = S.erase v := by
        ext x
        simp only [M, mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
          · exact ⟨hxv.ne.symm, hx⟩
          · exact ⟨hne, hx⟩
        · rintro ⟨hne, hx⟩
          by_cases h : G.Adj v x
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨⟨hne, hx⟩, h⟩
      have htot := card_union_of_disjoint hdis
      rw [hunion, card_erase_of_mem hv, hS9] at htot
      omega
    have hM3 : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) :=
      fun a ha b hb c hc => hS3 a (erase_subset v S (filter_subset _ _ ha))
        b (erase_subset v S (filter_subset _ _ hb)) c (erase_subset v S (filter_subset _ _ hc))
    obtain ⟨J, hJM, hJi, hJ3⟩ := indep_three_of_K3_free_on G M hM3 hMcard
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hSA hv, hJM.trans ((filter_subset _ _).trans ((erase_subset _ _).trans hSA))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ3]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj

private lemma indep_three_of_K4_free {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 9 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 3 := by
  classical
  obtain ⟨S, hSA, hS9⟩ := exists_subset_card_eq hA
  by_cases h6 : ∃ v ∈ S, 6 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, hv, hdv⟩ := h6
    let N := S.filter (G.Adj v)
    have hN3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    obtain ⟨I, hIN, hIi, hI3⟩ := indep_three_of_K3_free_on G N hN3 hdv
    exact ⟨I, hIN.trans ((filter_subset _ _).trans hSA), hIi, hI3⟩
  · push Not at h6
    have hex : ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 4 := by
      by_contra! hge5
      have hall5 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 5 := fun v hv => by
        have := h6 v hv; have := hge5 v hv; omega
      have hsum : (∑ v ∈ S, (S.filter (G.Adj v)).card) = 45 := by
        rw [sum_congr rfl hall5]; simp [hS9]
      let H := G.induce (S : Set V)
      have hEq : (∑ v ∈ S, (S.filter (G.Adj v)).card) = ∑ v : S, H.degree v := by
        rw [← Finset.sum_attach S (fun v => (S.filter (G.Adj v)).card)]
        apply sum_congr rfl
        intro v _
        rw [← H.card_neighborFinset_eq_degree v]
        refine Finset.card_bij (fun x hx => ⟨x, (mem_filter.mp hx).1⟩) ?_ ?_ ?_
        · intro x hx; exact (H.mem_neighborFinset v ⟨x, (mem_filter.mp hx).1⟩).mpr (mem_filter.mp hx).2
        · intro x1 _ x2 _ h; exact congrArg Subtype.val h
        · intro y hy
          exact ⟨y.val, mem_filter.mpr ⟨y.property, (H.mem_neighborFinset v y).mp hy⟩, rfl⟩
      have hdegSum : ∑ v : S, H.degree v = 2 * H.edgeFinset.card :=
        SimpleGraph.sum_degrees_eq_twice_card_edges H
      rw [hEq, hdegSum] at hsum
      omega
    obtain ⟨v, hv, hdv⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hMcard : 4 ≤ M.card := by
      have hdis : Disjoint (S.filter (G.Adj v)) M :=
        disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion : (S.filter (G.Adj v)) ∪ M = S.erase v := by
        ext x
        simp only [M, mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
          · exact ⟨hxv.ne.symm, hx⟩
          · exact ⟨hne, hx⟩
        · rintro ⟨hne, hx⟩
          by_cases h : G.Adj v x
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨⟨hne, hx⟩, h⟩
      have htot := card_union_of_disjoint hdis
      rw [hunion, card_erase_of_mem hv, hS9] at htot
      omega
    obtain ⟨J, hJM, hJi, hJ2⟩ := indep_two_of_K4_free G hG M hMcard
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hSA hv, hJM.trans ((filter_subset _ _).trans ((erase_subset _ _).trans hSA))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ2]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj

private lemma indep_four_of_K4_free {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (A : Finset V) (hA : 18 ≤ A.card) :
    ∃ I ⊆ A, G.IsIndepSet (I : Set V) ∧ I.card = 4 := by
  classical
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < A.card)
  let N := A.filter (G.Adj v)
  let M := (A.erase v).filter (fun u => ¬ G.Adj v u)
  have hpart : N.card + M.card = A.card - 1 := by
    have hdis : Disjoint N M := disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : N ∪ M = A.erase v := by
      ext x
      simp only [N, M, mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hx, hxv⟩ | ⟨⟨hne, hx⟩, _⟩)
        · exact ⟨hxv.ne.symm, hx⟩
        · exact ⟨hne, hx⟩
      · rintro ⟨hne, hx⟩
        by_cases h : G.Adj v x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨⟨hne, hx⟩, h⟩
    rw [← card_union_of_disjoint hdis, hunion, card_erase_of_mem hv]
  by_cases hN : 9 ≤ N.card
  · have hN3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    obtain ⟨I, hIN, hIi, hI4⟩ := indep_four_of_K3_free_on G N hN3 hN
    exact ⟨I, hIN.trans (filter_subset _ _), hIi, hI4⟩
  · have hM : 9 ≤ M.card := by omega
    obtain ⟨J, hJM, hJi, hJ3⟩ := indep_three_of_K4_free G hG M hM
    have hvJ : v ∉ J := fun h => (mem_erase.mp (mem_filter.mp (hJM h)).1).1 rfl
    refine ⟨insert v J, insert_subset_iff.mpr ⟨hv, hJM.trans ((filter_subset _ _).trans (erase_subset _ _))⟩,
      ?_, by rw [card_insert_of_notMem hvJ, hJ3]⟩
    intro x hx y hy hxy hadj
    simp only [coe_insert, Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hxy rfl
    · exact (mem_filter.mp (hJM hy)).2 hadj
    · exact (mem_filter.mp (hJM hx)).2 hadj.symm
    · exact hJi hx hy hxy hadj

private lemma free_three_of_six {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (W : Finset V) (hW : 6 ≤ W.card) :
    ∃ T ⊆ W, (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 3 := by
  classical
  by_cases htri : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := htri
    have h3card : ({a, b, c} : Finset V).card = 3 := by
      have ha' : a ∉ ({b, c} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab.ne, hac.ne⟩
      rw [card_insert_of_notMem ha', card_pair hbc.ne]
    have hrem : 0 < (W \ {a, b, c}).card := by
      have hsub : {a, b, c} ⊆ W := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      rw [card_sdiff_of_subset hsub, h3card]; omega
    obtain ⟨d, hd⟩ := card_pos.mp hrem
    obtain ⟨hdW, hd3⟩ := mem_sdiff.mp hd
    simp only [mem_insert, mem_singleton, not_or] at hd3
    obtain ⟨hda, hdb, hdc⟩ := hd3
    have hnotall : ¬ (G.Adj d a ∧ G.Adj d b ∧ G.Adj d c) := fun ⟨h1, h2, h3⟩ =>
      not_four_clique hG h1 h2 h3 hab hac hbc
    have hnotri3 : ∀ p q r : V, ¬ G.Adj p r →
        ∀ u ∈ ({p, q, r} : Finset V), ∀ v ∈ ({p, q, r} : Finset V), ∀ w ∈ ({p, q, r} : Finset V),
          ¬ (G.Adj u v ∧ G.Adj u w ∧ G.Adj v w) := by
      intro p q r hnpr u hu v hv w hw ⟨huv, huw, hvw⟩
      simp only [mem_insert, mem_singleton] at hu hv hw
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> first | exact G.irrefl huv | exact G.irrefl huw | exact G.irrefl hvw | exact hnpr huv | exact hnpr huv.symm | exact hnpr huw | exact hnpr huw.symm | exact hnpr hvw | exact hnpr hvw.symm
    have hmake : ∀ x y z : V, x ∈ W → y ∈ W → z ∈ W →
        G.Adj x y → G.Adj x z → G.Adj y z →
        d ≠ x → d ≠ y → d ≠ z → ¬ G.Adj d x →
        ∃ T ⊆ W, (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 3 := by
      intro x y z hx hy hz hxy hxz hyz hdx hdy hdz hndx
      by_cases hdy_adj : G.Adj d y
      · by_cases hdz_adj : G.Adj d z
        · refine ⟨{d, y, x}, ?_, (free_iff_no_tri_no_lone hG _).mpr ⟨hnotri3 d y x hndx, ?_⟩, ?_⟩
          · intro u hu; simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · intro u hu v hv huv
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact (G.irrefl huv).elim
            · exact ⟨z, hdz_adj.symm, hyz.symm⟩
            · exact (hndx huv).elim
            · exact ⟨z, hyz.symm, hdz_adj.symm⟩
            · exact (G.irrefl huv).elim
            · exact ⟨z, hyz.symm, hxz.symm⟩
            · exact (hndx huv.symm).elim
            · exact ⟨z, hxz.symm, hyz.symm⟩
            · exact (G.irrefl huv).elim
          · have hd' : d ∉ ({y, x} : Finset V) := by
              simp only [mem_insert, mem_singleton, not_or]; exact ⟨hdy, hdx⟩
            rw [card_insert_of_notMem hd', card_pair hxy.ne.symm]
        · refine ⟨{d, z, x}, ?_, (free_iff_no_tri_no_lone hG _).mpr ⟨hnotri3 d z x hndx, ?_⟩, ?_⟩
          · intro u hu; simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · intro u hu v hv huv
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact (G.irrefl huv).elim
            · exact (hdz_adj huv).elim
            · exact (hndx huv).elim
            · exact (hdz_adj huv.symm).elim
            · exact (G.irrefl huv).elim
            · exact ⟨y, hyz, hxy.symm⟩
            · exact (hndx huv.symm).elim
            · exact ⟨y, hxy.symm, hyz⟩
            · exact (G.irrefl huv).elim
          · have hd' : d ∉ ({z, x} : Finset V) := by
              simp only [mem_insert, mem_singleton, not_or]; exact ⟨hdz, hdx⟩
            rw [card_insert_of_notMem hd', card_pair hxz.ne.symm]
      · refine ⟨{d, y, x}, ?_, (free_iff_no_tri_no_lone hG _).mpr ⟨hnotri3 d y x hndx, ?_⟩, ?_⟩
        · intro u hu; simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        · intro u hu v hv huv
          simp only [mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact (G.irrefl huv).elim
          · exact (hdy_adj huv).elim
          · exact (hndx huv).elim
          · exact (hdy_adj huv.symm).elim
          · exact (G.irrefl huv).elim
          · exact ⟨z, hyz.symm, hxz.symm⟩
          · exact (hndx huv.symm).elim
          · exact ⟨z, hxz.symm, hyz.symm⟩
          · exact (G.irrefl huv).elim
        · have hd' : d ∉ ({y, x} : Finset V) := by
            simp only [mem_insert, mem_singleton, not_or]; exact ⟨hdy, hdx⟩
          rw [card_insert_of_notMem hd', card_pair hxy.ne.symm]
    by_cases h1 : G.Adj d a
    · by_cases h2 : G.Adj d b
      · exact hmake c a b hc ha hb hac.symm hbc.symm hab hdc hda hdb (fun h3 => hnotall ⟨h1, h2, h3⟩)
      · exact hmake b a c hb ha hc hab.symm hbc hac hdb hda hdc h2
    · exact hmake a b c ha hb hc hab hac hbc hda hdb hdc h1
  · push Not at htri
    obtain ⟨I, hIW, hIi, hI3⟩ := indep_three_of_K3_free_on G W (fun a ha b hb c hc ⟨h1, h2, h3⟩ => htri a ha b hb c hc h1 h2 h3) hW
    exact ⟨I, hIW, free_of_indep hIi, hI3⟩

private lemma free_four_of_nine {V : Type*} (G : SimpleGraph V) (hG : G.CliqueFree 4)
    (W : Finset V) (hW : 9 ≤ W.card) :
    ∃ T ⊆ W, (∀ K : Finset V, G.IsBigMaximalClique K → ¬ K ⊆ T) ∧ T.card = 4 := by
  classical
  by_cases hdeg4 : ∃ v ∈ W, 4 ≤ (W.filter (G.Adj v)).card
  · obtain ⟨v, _, hdv⟩ := hdeg4
    obtain ⟨T, hTN, hT4⟩ := exists_subset_card_eq hdv
    exact ⟨T, hTN.trans (filter_subset _ _),
      free_of_neighbor_subset (fun u hu => (mem_filter.mp (hTN hu)).2), hT4⟩
  · push Not at hdeg4
    by_cases htri : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := htri
      let Na := W.filter (G.Adj a)
      let D := Na.erase c
      have hcNa : c ∈ Na := mem_filter.mpr ⟨hc, hac⟩
      have hNa_le : Na.card ≤ 3 := by dsimp only [Na]; have := hdeg4 a ha; omega
      have hD_le : D.card ≤ 2 := by dsimp only [D]; rw [card_erase_of_mem hcNa]; omega
      let W' := W \ insert a D
      have hW'card : 6 ≤ W'.card := by
        dsimp only [W']
        have h1 : (insert a D).card ≤ 3 := (card_insert_le a D).trans (by omega)
        have h2 := card_sdiff_add_card_inter W (insert a D)
        have h3 : (W ∩ insert a D).card ≤ (insert a D).card := card_le_card inter_subset_right
        omega
      obtain ⟨T', hT'W', hT'free, hT'3⟩ := free_three_of_six G hG W' hW'card
      have haT' : a ∉ T' := fun h => (mem_sdiff.mp (hT'W' h)).2 (mem_insert_self a D)
      have hT'props := (free_iff_no_tri_no_lone hG T').mp hT'free
      have hT'_adj_a : ∀ x ∈ T', G.Adj a x → x = c := by
        intro x hx hax
        have hxW' := mem_sdiff.mp (hT'W' hx)
        have hxNa : x ∈ Na := mem_filter.mpr ⟨hxW'.1, hax⟩
        by_contra hne
        exact hxW'.2 (mem_insert_of_mem (mem_erase.mpr ⟨hne, hxNa⟩))
      refine ⟨insert a T', insert_subset_iff.mpr ⟨ha, hT'W'.trans sdiff_subset⟩,
        (free_iff_no_tri_no_lone hG _).mpr ⟨?_, ?_⟩, by rw [card_insert_of_notMem haT', hT'3]⟩
      · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
        rcases mem_insert.mp hx with hxa | hx <;>
        rcases mem_insert.mp hy with hya | hy <;>
        rcases mem_insert.mp hz with hza | hz
        · rw [hxa, hya] at hxy; exact G.irrefl hxy
        · rw [hxa, hya] at hxy; exact G.irrefl hxy
        · rw [hxa, hza] at hxz; exact G.irrefl hxz
        · rw [hxa] at hxy hxz
          have h1 := hT'_adj_a y hy hxy
          have h2 := hT'_adj_a z hz hxz
          rw [h1, h2] at hyz; exact G.irrefl hyz
        · rw [hya, hza] at hyz; exact G.irrefl hyz
        · rw [hya] at hxy hyz
          have h1 := hT'_adj_a x hx hxy.symm
          have h2 := hT'_adj_a z hz hyz
          rw [h1, h2] at hxz; exact G.irrefl hxz
        · rw [hza] at hxz hyz
          have h1 := hT'_adj_a x hx hxz.symm
          have h2 := hT'_adj_a y hy hyz.symm
          rw [h1, h2] at hxy; exact G.irrefl hxy
        · exact hT'props.1 x hx y hy z hz ⟨hxy, hxz, hyz⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with hxa | hx <;> rcases mem_insert.mp hy with hya | hy
        · rw [hxa, hya] at hxy; exact (G.irrefl hxy).elim
        · rw [hxa] at hxy ⊢
          have hyc := hT'_adj_a y hy hxy; rw [hyc]; exact ⟨b, hab.symm, hbc⟩
        · rw [hya] at hxy ⊢
          have hxc := hT'_adj_a x hx hxy.symm; rw [hxc]; exact ⟨b, hbc, hab.symm⟩
        · exact hT'props.2 x hx y hy hxy
    · push Not at htri
      obtain ⟨I, hIW, hIi, hI4⟩ := indep_four_of_K3_free_on G W
        (fun a ha b hb c hc ⟨h1, h2, h3⟩ => htri a ha b hb c hc h1 h2 h3) hW
      exact ⟨I, hIW, free_of_indep hIi, hI4⟩

-- ============================================================================
-- Section 5: Partition-Compatibility Lemma and exact U(1), U(2), U(3), U(4)
-- ============================================================================

private lemma compatible_union_free {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S T : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hTfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ T)
    (hsafe : ∀ x ∈ T, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hcompat : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u) :
    ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S ∪ T := by
  classical
  have hSprops := (free_iff_no_tri_no_lone hG S).mp (free_of_neighbor_subset hSv)
  have hTprops := (free_iff_no_tri_no_lone hG T).mp hTfree
  refine (free_iff_no_tri_no_lone hG (S ∪ T)).mpr ⟨?_, ?_⟩
  · intro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with ha | ha <;>
    rcases mem_union.mp hb with hb | hb <;>
    rcases mem_union.mp hc with hc | hc
    · exact hSprops.1 a ha b hb c hc ⟨hab, hac, hbc⟩
    · exact (hsafe c hc).1 ⟨ha, hac.symm⟩ ⟨hb, hbc.symm⟩ hab.ne hab
    · exact (hsafe b hb).1 ⟨ha, hab.symm⟩ ⟨hc, hbc⟩ hac.ne hac
    · exact hcompat b hb c hc hbc a ha hab.symm hac.symm
    · exact (hsafe a ha).1 ⟨hb, hab⟩ ⟨hc, hac⟩ hbc.ne hbc
    · exact hcompat a ha c hc hac b hb hab hbc.symm
    · exact hcompat a ha b hb hab c hc hac hbc
    · exact hTprops.1 a ha b hb c hc ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hSprops.2 a ha b hb hab
    · obtain ⟨z, hz1, hz2⟩ := (hsafe b hb).2 a ha hab.symm
      exact ⟨z, hz2, hz1⟩
    · exact (hsafe a ha).2 b hb hab
    · exact hTprops.2 a ha b hb hab

private lemma partition_compatible_U34 {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S A : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hpartCap : ∀ u ∈ S, (A.filter (G.Adj u)).card ≤ 9) :
    (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 11 →
      ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 3 ≤ U.card) ∧
    (2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 19 →
      ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 4 ≤ U.card) := by
  classical
  let Z := A.filter (fun x => (S.filter (G.Adj x)).card = 0)
  let P1 := A.filter (fun x => (S.filter (G.Adj x)).card = 1)
  have hsumE : (∑ u ∈ S, (A.filter (G.Adj u)).card) = ∑ x ∈ A, (S.filter (G.Adj x)).card := by
    simp_rw [card_filter]; rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by simp [G.adj_comm]
  have h2ZP1 : 2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 2 * Z.card + P1.card := by
    rw [hsumE]
    have hpt : ∀ x ∈ A, 2 ≤ (S.filter (G.Adj x)).card +
        (if (S.filter (G.Adj x)).card = 0 then 2 else 0) +
        (if (S.filter (G.Adj x)).card = 1 then 1 else 0) := by
      intro x _; split_ifs <;> omega
    have htot := sum_le_sum hpt
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at htot
    have hZ : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 0 then 2 else 0) = 2 * Z.card := by
      rw [← Finset.sum_filter]; simp [Z, mul_comm]
    have hP1 : (∑ x ∈ A, if (S.filter (G.Adj x)).card = 1 then 1 else 0) = P1.card := by
      rw [← Finset.sum_filter]; simp [P1]
    rw [hZ, hP1] at htot
    omega
  have hdisZP1 : Disjoint Z P1 :=
    disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hZP1_le_A : Z.card + P1.card ≤ A.card := by
    rw [← card_union_of_disjoint hdisZP1]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  -- Partition P1 by unique neighbor in S
  let Pu (u : Fin n) := P1.filter (G.Adj u)
  have hPu_dis : (S : Set (Fin n)).PairwiseDisjoint Pu := by
    intro u hu w hw huw
    refine Finset.disjoint_left.mpr fun x hxu hxw => huw ?_
    have h1 := (mem_filter.mp hxu).2
    have h2 := (mem_filter.mp hxw).2
    have hx1 := (mem_filter.mp (mem_filter.mp hxu).1).2
    exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hu, h1.symm⟩) (mem_filter.mpr ⟨hw, h2.symm⟩)
  have hP1_biUnion : S.biUnion Pu = P1 := by
    ext x
    simp only [Pu, mem_biUnion, mem_filter]
    constructor
    · rintro ⟨u, _, hxP1, _⟩; exact hxP1
    · intro hxP1
      have hcard1 := (mem_filter.mp hxP1).2
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (S.filter (G.Adj x)).card)
      obtain ⟨huS, hxu⟩ := mem_filter.mp hu
      exact ⟨u, huS, hxP1, hxu.symm⟩
  have hP1_sum : P1.card = ∑ u ∈ S, (Pu u).card := by
    rw [← hP1_biUnion, card_biUnion hPu_dis]
  -- For each u ∈ S, Pu u is triangle-free of size <= 9, so pick independent E_u with 3*|Pu u| <= 8*|E_u|
  have hexE : ∀ u ∈ S, ∃ E ⊆ Pu u, G.IsIndepSet (E : Set (Fin n)) ∧ 3 * (Pu u).card ≤ 8 * E.card := by
    intro u hu
    have hle9 : (Pu u).card ≤ 9 :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hpartCap u hu)
    have h3 : ∀ a ∈ Pu u, ∀ b ∈ Pu u, ∀ c ∈ Pu u, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := fun a ha b hb c hc ⟨hab, hac, hbc⟩ =>
      not_four_clique hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc
    by_cases h9 : 9 ≤ (Pu u).card
    · obtain ⟨E, hE, hEi, hEc⟩ := indep_four_of_K3_free_on G (Pu u) h3 h9
      exact ⟨E, hE, hEi, by omega⟩
    · by_cases h6 : 6 ≤ (Pu u).card
      · obtain ⟨E, hE, hEi, hEc⟩ := indep_three_of_K3_free_on G (Pu u) h3 h6
        exact ⟨E, hE, hEi, by omega⟩
      · by_cases h3c : 3 ≤ (Pu u).card
        · obtain ⟨E, hE, hEi, hEc⟩ := indep_two_of_K3_free_on G (Pu u) h3 h3c
          exact ⟨E, hE, hEi, by omega⟩
        · by_cases h1 : 1 ≤ (Pu u).card
          · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (Pu u).card)
            refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp; omega⟩
            rw [← SimpleGraph.isClique_compl, coe_singleton]
            exact SimpleGraph.isClique_singleton x
          · exact ⟨∅, empty_subset _, by simp, by simp only [card_empty, mul_zero]; omega⟩
  choose E hEPu hEi hEcard using hexE
  let Eall := S.biUnion fun u => if hu : u ∈ S then E u hu else ∅
  have hEdis : (S : Set (Fin n)).PairwiseDisjoint (fun u => if hu : u ∈ S then E u hu else ∅) := by
    intro u hu w hw huw
    have hu' : u ∈ S := hu
    have hw' : w ∈ S := hw
    change Disjoint (if hu : u ∈ S then E u hu else ∅) (if hw : w ∈ S then E w hw else ∅)
    rw [dif_pos hu', dif_pos hw']
    exact (hPu_dis hu hw huw).mono (hEPu u hu') (hEPu w hw')
  have hEall_sub_P1 : Eall ⊆ P1 := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
    simp only [hu, ↓reduceDIte] at hxu
    exact (filter_subset _ _) (hEPu u hu hxu)
  have hEall_card : 3 * P1.card ≤ 8 * Eall.card := by
    rw [hP1_sum, card_biUnion hEdis, mul_sum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    simp only [hu, ↓reduceDIte]
    exact hEcard u hu
  let W := Z ∪ Eall
  have hW_sub_A : W ⊆ A := union_subset (filter_subset _ _) (hEall_sub_P1.trans (filter_subset _ _))
  have hW_card : W.card = Z.card + Eall.card :=
    card_union_of_disjoint (hdisZP1.mono_right hEall_sub_P1)
  have hW_compat : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
    intro x hx y hy hxy u hu hxu hyu
    have hxZ : x ∉ Z := fun hxZ => by
      have h0 := (mem_filter.mp hxZ).2
      have hpos : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu⟩⟩
      omega
    have hyZ : y ∉ Z := fun hyZ => by
      have h0 := (mem_filter.mp hyZ).2
      have hpos : 0 < (S.filter (G.Adj y)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hyu⟩⟩
      omega
    have hxE : x ∈ Eall := (mem_union.mp hx).resolve_left hxZ
    have hyE : y ∈ Eall := (mem_union.mp hy).resolve_left hyZ
    obtain ⟨ux, hux, hxux⟩ := mem_biUnion.mp hxE
    obtain ⟨uy, huy, hyuy⟩ := mem_biUnion.mp hyE
    simp only [hux, ↓reduceDIte] at hxux
    simp only [huy, ↓reduceDIte] at hyuy
    have hux_eq : ux = u := by
      have h1 := (mem_filter.mp (hEPu ux hux hxux)).2
      have hx1 := (mem_filter.mp (mem_filter.mp (hEPu ux hux hxux)).1).2
      exact card_le_one_iff.mp hx1.le (mem_filter.mpr ⟨hux, h1.symm⟩) (mem_filter.mpr ⟨hu, hxu⟩)
    have huy_eq : uy = u := by
      have h1 := (mem_filter.mp (hEPu uy huy hyuy)).2
      have hy1 := (mem_filter.mp (mem_filter.mp (hEPu uy huy hyuy)).1).2
      exact card_le_one_iff.mp hy1.le (mem_filter.mpr ⟨huy, h1.symm⟩) (mem_filter.mpr ⟨hu, hyu⟩)
    have huxy : ux = uy := hux_eq.trans huy_eq.symm
    subst huxy
    exact hEi ux hux hxux hyuy hxy.ne hxy
  constructor
  · intro hgt
    by_cases hA9 : 9 ≤ A.card
    · obtain ⟨I, hIA, hIi, hI3⟩ := indep_three_of_K4_free G hG A hA9
      refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIA), hI3]
    · have hW6 : 6 ≤ W.card := by omega
      obtain ⟨T, hTW, hTfree, hT3⟩ := free_three_of_six G hG W hW6
      refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
        (fun x hx => hsafe x (hW_sub_A (hTW hx)))
        (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT3]
  · intro hgt
    by_cases hA18 : 18 ≤ A.card
    · obtain ⟨I, hIA, hIi, hI4⟩ := indep_four_of_K4_free G hG A hA18
      refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIA), hI4]
    · have hW9 : 9 ≤ W.card := by omega
      obtain ⟨T, hTW, hTfree, hT4⟩ := free_four_of_nine G hG W hW9
      refine ⟨S ∪ T, compatible_union_free G hG v S T hSv hTfree
        (fun x hx => hsafe x (hW_sub_A (hTW hx)))
        (fun x hx y hy => hW_compat x (hTW hx) y (hTW hy)), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right (hTW.trans hW_sub_A)), hT4]

private lemma extend_two_of_gt_four {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (v : Fin n) (S A : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hgt : 2 * A.card > (∑ u ∈ S, (A.filter (G.Adj u)).card) + 4) :
    ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ S.card + 2 ≤ U.card := by
  classical
  by_cases hA4 : 4 ≤ A.card
  · obtain ⟨I, hIA, hIi, hI2⟩ := indep_two_of_K4_free G hG A hA4
    refine ⟨S ∪ I, compatible_union_free G hG v S I hSv (free_of_indep hIi)
      (fun x hx => hsafe x (hIA hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
    rw [card_union_of_disjoint (hdis.mono_right hIA), hI2]
  · have hA3 : A.card = 3 := by omega
    have hE_le1 : (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤ 1 := by omega
    obtain ⟨a, S', haS', heqA, hS'2⟩ := Finset.card_eq_succ.mp hA3
    obtain ⟨b, c, hbc, rfl⟩ := card_eq_two.mp hS'2
    have hAeq : A = {a, b, c} := heqA.symm
    have hab_ne : a ≠ b := fun h => haS' (by simp [h])
    have hac_ne : a ≠ c := fun h => haS' (by simp [h])
    have haA : a ∈ A := by rw [hAeq]; simp
    have hbA : b ∈ A := by rw [hAeq]; simp
    have hcA : c ∈ A := by rw [hAeq]; simp
    -- Either A has a non-edge (independent pair -> done) or A is K3 (every edge in a triangle, and e(S,A)<=1 => some pair shares no S-neighbor!)
    by_cases h1 : G.Adj a b
    · by_cases h2 : G.Adj a c
      · by_cases h3 : G.Adj b c
        · -- A is a triangle {a,b,c}, and total crossing edges <= 1, so no u ∈ S sees 2 vertices of A!
          have hno2 : ∀ u ∈ S, ¬ (G.Adj a u ∧ G.Adj b u) := by
            intro u hu ⟨hau, hbu⟩
            have h2u : 2 ≤ (A.filter (G.Adj u)).card := by
              have hsub : ({a, b} : Finset (Fin n)) ⊆ A.filter (G.Adj u) := by
                intro x hx; simp only [mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact mem_filter.mpr ⟨haA, hau.symm⟩
                · exact mem_filter.mpr ⟨hbA, hbu.symm⟩
              have := card_le_card hsub; rwa [card_pair hab_ne] at this
            have hle := single_le_sum (f := fun u => (A.filter (G.Adj u)).card) (fun _ _ => Nat.zero_le _) hu
            omega
          have hTfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ ({a, b} : Finset (Fin n)) := by
            refine (free_iff_no_tri_no_lone hG {a, b}).mpr ⟨?_, ?_⟩
            · intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
              simp only [mem_insert, mem_singleton] at hx hy hz
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
              all_goals first | exact G.irrefl hxy | exact G.irrefl hxz | exact G.irrefl hyz
            · intro x hx y hy hxy
              simp only [mem_insert, mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact (G.irrefl hxy).elim
              · exact ⟨c, h2.symm, h3.symm⟩
              · exact ⟨c, h3.symm, h2.symm⟩
              · exact (G.irrefl hxy).elim
          have hTsub : ({a, b} : Finset (Fin n)) ⊆ A := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          refine ⟨S ∪ {a, b}, compatible_union_free G hG v S {a, b} hSv hTfree
            (fun x hx => hsafe x (hTsub hx)) ?_, ?_⟩
          · intro x hx y hy hxy u hu hxu hyu
            simp only [mem_insert, mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact G.irrefl hxy
            · exact hno2 u hu ⟨hxu, hyu⟩
            · exact hno2 u hu ⟨hyu, hxu⟩
            · exact G.irrefl hxy
          · rw [card_union_of_disjoint (hdis.mono_right hTsub), card_pair hab_ne]
        · have hIi : G.IsIndepSet (({b, c} : Finset (Fin n)) : Set (Fin n)) := by
            intro x hx y hy hxy hadj
            simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact hxy rfl
            · exact h3 hadj
            · exact h3 hadj.symm
            · exact hxy rfl
          have hIsub : ({b, c} : Finset (Fin n)) ⊆ A := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          refine ⟨S ∪ {b, c}, compatible_union_free G hG v S {b, c} hSv (free_of_indep hIi)
            (fun x hx => hsafe x (hIsub hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
          rw [card_union_of_disjoint (hdis.mono_right hIsub), card_pair hbc]
      · have hIi : G.IsIndepSet (({a, c} : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy hadj
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact hxy rfl
          · exact h2 hadj
          · exact h2 hadj.symm
          · exact hxy rfl
        have hIsub : ({a, c} : Finset (Fin n)) ⊆ A := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
        refine ⟨S ∪ {a, c}, compatible_union_free G hG v S {a, c} hSv (free_of_indep hIi)
          (fun x hx => hsafe x (hIsub hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
        rw [card_union_of_disjoint (hdis.mono_right hIsub), card_pair hac_ne]
    · have hIi : G.IsIndepSet (({a, b} : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy hadj
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hxy rfl
        · exact h1 hadj
        · exact h1 hadj.symm
        · exact hxy rfl
      have hIsub : ({a, b} : Finset (Fin n)) ⊆ A := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      refine ⟨S ∪ {a, b}, compatible_union_free G hG v S {a, b} hSv (free_of_indep hIi)
        (fun x hx => hsafe x (hIsub hx)) (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim), ?_⟩
      rw [card_union_of_disjoint (hdis.mono_right hIsub), card_pair hab_ne]


-- ============================================================================
-- Section 6: Exact full-neighborhood safe-outsider bounds U(9,2)<=10, U(8,3)<=16
-- ============================================================================

private lemma lone_nbhd_indep {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (B : Finset (Fin n))
    (hB : ∀ x ∈ B, G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x) :
    G.IsIndepSet (B : Set (Fin n)) := by
  intro x hx y hy _ hxy
  exact (hB x hx).2 ⟨y, (hB y hy).1.symm, hxy.symm⟩

private lemma full_nbhd_disj_lone {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) :
    (∀ w ∈ L, ∀ u ∈ S, ¬ G.Adj w u) ∧ (∀ w1 ∈ L, ∀ w2 ∈ L, ¬ G.Adj w1 w2) := by
  refine ⟨fun w hw u hu hwu => (hL w hw).2 ⟨u, (hS u hu).symm, hwu.symm⟩,
    fun w1 hw1 w2 hw2 h12 => (hL w1 hw1).2 ⟨w2, (hL w2 hw2).1.symm, h12.symm⟩⟩

private lemma safe_for_union_lone {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S L : Finset (Fin n)) (x : Fin n)
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hxS : G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hxL : ∀ w ∈ L, G.Adj x w → ∃ z, G.Adj z x ∧ G.Adj z w) :
    G.IsIndepSet {a | a ∈ S ∪ L ∧ G.Adj x a} ∧
      ∀ a ∈ S ∪ L, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := by
  have hno := full_nbhd_disj_lone G v S L hS hL
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab hadj
    rcases mem_union.mp ha.1 with haS | haL <;> rcases mem_union.mp hb.1 with hbS | hbL
    · exact hxS.1 ⟨haS, ha.2⟩ ⟨hbS, hb.2⟩ hab hadj
    · exact hno.1 b hbL a haS hadj.symm
    · exact hno.1 a haL b hbS hadj
    · exact hno.2 a haL b hbL hadj
  · intro a ha hxa
    rcases mem_union.mp ha with haS | haL
    · exact hxS.2 a haS hxa
    · exact hxL a haL hxa

private lemma Bstar_card_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hcard11 : S.card + L.card = 11)
    (w : Fin n) (hwL : w ∈ L)
    (B : Finset (Fin n))
    (hBdis : Disjoint (S ∪ L) B)
    (hBlone : ∀ x ∈ B, G.Adj w x ∧ ¬ ∃ z, G.Adj z w ∧ G.Adj z x)
    (hBsafeS : ∀ x ∈ B, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
    (hBsafeL : ∀ x ∈ B, ∀ w' ∈ L.erase w, G.Adj x w' → ∃ z, G.Adj z x ∧ G.Adj z w') :
    B.card ≤ 1 := by
  classical
  let S' := S ∪ L.erase w
  have hS'v : ∀ u ∈ S', G.Adj v u := by
    intro u hu
    rcases mem_union.mp hu with h1 | h2
    · exact hS u h1
    · exact (hL u (erase_subset w L h2)).1
  have hS'card : S'.card = 10 := by
    rw [card_union_of_disjoint (hdisSL.mono_right (erase_subset w L)), card_erase_of_mem hwL]
    have hwpos : 0 < L.card := card_pos.mpr ⟨w, hwL⟩
    omega
  have hBi : G.IsIndepSet (B : Set (Fin n)) := lone_nbhd_indep G w B hBlone
  have hUfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S' ∪ B :=
    compatible_union_free G hG v S' B hS'v (free_of_indep hBi)
      (fun x hx => safe_for_union_lone G v S (L.erase w) x hS
        (fun w' hw' => hL w' (erase_subset w L hw')) (hBsafeS x hx) (hBsafeL x hx))
      (fun x hx y hy hxy => (hBi hx hy hxy.ne hxy).elim)
  have hdis' : Disjoint S' B := hBdis.mono_left (union_subset_union_right (erase_subset w L))
  have hle := hno12 (S' ∪ B) hUfree
  rw [card_union_of_disjoint hdis', hS'card] at hle
  omega

private lemma Bstar_core_card_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hcard11 : S.card + L.card = 11)
    (u : Fin n) (huS : u ∈ S)
    (B : Finset (Fin n))
    (hBdis : Disjoint (S ∪ L) B)
    (hBlone : ∀ x ∈ B, G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x)
    (hBnoS : ∀ x ∈ B, ∀ a ∈ S.erase u, ¬ G.Adj x a)
    (hBsafeL : ∀ x ∈ B, ∀ w ∈ L, G.Adj x w → ∃ z, G.Adj z x ∧ G.Adj z w) :
    B.card ≤ 1 := by
  classical
  let S' := S.erase u ∪ L
  have hS'v : ∀ a ∈ S', G.Adj v a := by
    intro a ha
    rcases mem_union.mp ha with h1 | h2
    · exact hS a (erase_subset u S h1)
    · exact (hL a h2).1
  have hS'card : S'.card = 10 := by
    rw [card_union_of_disjoint (hdisSL.mono_left (erase_subset u S)), card_erase_of_mem huS]
    have hupos : 0 < S.card := card_pos.mpr ⟨u, huS⟩
    omega
  have hBi : G.IsIndepSet (B : Set (Fin n)) := lone_nbhd_indep G u B hBlone
  have hsafe : ∀ x ∈ B, G.IsIndepSet {a | a ∈ S' ∧ G.Adj x a} ∧
      ∀ a ∈ S', G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := by
    intro x hx
    refine safe_for_union_lone G v (S.erase u) L x
      (fun a ha => hS a (erase_subset u S ha)) hL ?_ (hBsafeL x hx)
    refine ⟨?_, ?_⟩
    · intro a ha _ _ _ _
      exact (hBnoS x hx a ha.1 ha.2).elim
    · intro a ha hxa
      exact (hBnoS x hx a ha hxa).elim
  have hUfree : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ S' ∪ B :=
    compatible_union_free G hG v S' B hS'v (free_of_indep hBi) hsafe
      (fun x hx y hy hxy => (hBi hx hy hxy.ne hxy).elim)
  have hdis' : Disjoint S' B := hBdis.mono_left (union_subset_union_left (erase_subset u S))
  have hle := hno12 (S' ∪ B) hUfree
  rw [card_union_of_disjoint hdis', hS'card] at hle
  omega

private lemma safe_indep_card_le {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S I : Finset (Fin n))
    (hSv : ∀ u ∈ S, G.Adj v u)
    (hdis : Disjoint S I)
    (hIi : G.IsIndepSet (I : Set (Fin n)))
    (hsafe : ∀ x ∈ I, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    S.card + I.card ≤ 11 := by
  have hUfree := compatible_union_free G hG v S I hSv (free_of_indep hIi) hsafe
    (fun x hx y hy hxy => (hIi hx hy hxy.ne hxy).elim)
  have hle := hno12 (S ∪ I) hUfree
  rwa [card_union_of_disjoint hdis] at hle

private lemma AT_has_lone_to_L {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hcard11 : S.card + L.card = 11)
    (x : Fin n) (hxS : x ∉ S) (hxL : x ∉ L)
    (hsafeS : G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    ∃ w ∈ L, G.Adj w x ∧ ¬ ∃ z, G.Adj z w ∧ G.Adj z x := by
  by_contra! hnone
  have hxL' : ∀ w ∈ L, G.Adj x w → ∃ z, G.Adj z x ∧ G.Adj z w := by
    intro w hw hxw
    obtain ⟨z, hzw, hzx⟩ := hnone w hw hxw.symm
    exact ⟨z, hzx, hzw⟩
  have hIi : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
    rw [← SimpleGraph.isClique_compl, coe_singleton]
    exact SimpleGraph.isClique_singleton x
  have hUfree := compatible_union_free G hG v (S ∪ L) {x}
    (fun u hu => (mem_union.mp hu).elim (hS u) (fun h => (hL u h).1))
    (free_of_indep hIi)
    (fun y hy => by
      rw [mem_singleton.mp hy]
      exact safe_for_union_lone G v S L x hS hL hsafeS hxL')
    (fun y hy z hz hyz => (hIi hy hz hyz.ne hyz).elim)
  have hdis : Disjoint (S ∪ L) {x} :=
    disjoint_singleton_right.mpr (by simp [hxS, hxL])
  have hle := hno12 ((S ∪ L) ∪ {x}) hUfree
  rw [card_union_of_disjoint hdis, card_union_of_disjoint hdisSL, card_singleton] at hle
  omega

private lemma U_nine_two_le_ten {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L A : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hScard : S.card = 9) (hLcard : L.card = 2)
    (hLA : L ⊆ A)
    (hdisSA : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    A.card ≤ 5 := by
  classical
  obtain ⟨w1, w2, hw12, hLeq⟩ := card_eq_two.mp hLcard
  have hw1L : w1 ∈ L := by rw [hLeq]; simp
  have hw2L : w2 ∈ L := by rw [hLeq]; simp
  let AT := A \ L
  let B1 := AT.filter (fun x => (G.Adj w1 x ∧ ¬ ∃ z, G.Adj z w1 ∧ G.Adj z x) ∧
    ¬ (G.Adj w2 x ∧ ¬ ∃ z, G.Adj z w2 ∧ G.Adj z x))
  let N2 := AT.filter (fun x => G.Adj w2 x ∧ ¬ ∃ z, G.Adj z w2 ∧ G.Adj z x)
  have hATsub : AT ⊆ B1 ∪ N2 := by
    intro x hx
    have hxA : x ∈ A := (mem_sdiff.mp hx).1
    have hxL : x ∉ L := (mem_sdiff.mp hx).2
    have hxS : x ∉ S := disjoint_right.mp hdisSA hxA
    obtain ⟨w, hwL, hwx⟩ := AT_has_lone_to_L G hG hno12 v S L hS hL hdisSL (by omega) x hxS hxL (hsafe x hxA)
    by_cases h2 : G.Adj w2 x ∧ ¬ ∃ z, G.Adj z w2 ∧ G.Adj z x
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, h2⟩)
    · have hw1 : w = w1 := by
        rw [hLeq] at hwL; simp only [mem_insert, mem_singleton] at hwL
        rcases hwL with rfl | rfl
        · rfl
        · exact (h2 hwx).elim
      subst hw1
      exact mem_union_left _ (mem_filter.mpr ⟨hx, hwx, h2⟩)
  have hB1 : B1.card ≤ 1 := by
    refine Bstar_card_le_one G hG hno12 v S L hS hL hdisSL (by omega) w1 hw1L B1 ?_ ?_ ?_ ?_
    · refine disjoint_union_left.mpr ⟨hdisSA.mono_right ((filter_subset _ _).trans sdiff_subset),
        disjoint_left.mpr fun y hyL hyB => (mem_sdiff.mp (mem_filter.mp hyB).1).2 hyL⟩
    · exact fun x hx => (mem_filter.mp hx).2.1
    · exact fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp hx).1).1
    · intro x hx w' hw' hxw'
      have hw'2 : w' = w2 := by
        have h1 := mem_erase.mp hw'
        rw [hLeq] at h1
        simp only [mem_insert, mem_singleton] at h1
        rcases h1.2 with rfl | rfl
        · exact (h1.1 rfl).elim
        · rfl
      subst hw'2
      by_contra hno
      exact (mem_filter.mp hx).2.2 ⟨hxw'.symm, fun ⟨z, hz1, hz2⟩ => hno ⟨z, hz2, hz1⟩⟩
  have hN2 : N2.card ≤ 2 := by
    have hle := safe_indep_card_le G hG hno12 v S N2 hS
      (hdisSA.mono_right ((filter_subset _ _).trans sdiff_subset))
      (lone_nbhd_indep G w2 N2 (fun x hx => (mem_filter.mp hx).2))
      (fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp hx).1).1)
    omega
  have hATle : AT.card ≤ 3 := (card_le_card hATsub).trans ((card_union_le B1 N2).trans (by omega))
  have hsplit : AT.card + L.card = A.card := card_sdiff_add_card_eq_card hLA
  omega

private lemma U_eight_three_props {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11)
    (v : Fin n) (S L A : Finset (Fin n))
    (hS : ∀ u ∈ S, G.Adj v u)
    (hL : ∀ w ∈ L, G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w)
    (hdisSL : Disjoint S L)
    (hScard : S.card = 8) (hLcard : L.card = 3)
    (hLA : L ⊆ A)
    (hdisSA : Disjoint S A)
    (hsafe : ∀ x ∈ A, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) :
    A.card ≤ 9 ∧
    2 * A.card ≤ (∑ u ∈ S, (A.filter (G.Adj u)).card) + 16 ∧
    ((∃ x ∈ A \ L, ∀ w ∈ L, G.Adj w x ∧ ¬ ∃ z, G.Adj z w ∧ G.Adj z x) → A.card ≤ 8) := by
  classical
  let AT := A \ L
  let lone (a b : Fin n) : Prop := G.Adj a b ∧ ¬ ∃ z, G.Adj z a ∧ G.Adj z b
  let degL (x : Fin n) : ℕ := (L.filter (fun w => lone w x)).card
  have hpos : ∀ x ∈ AT, 1 ≤ degL x := by
    intro x hx
    have hxA : x ∈ A := (mem_sdiff.mp hx).1
    have hxL : x ∉ L := (mem_sdiff.mp hx).2
    have hxS : x ∉ S := disjoint_right.mp hdisSA hxA
    obtain ⟨w, hwL, hwx⟩ := AT_has_lone_to_L G hG hno12 v S L hS hL hdisSL (by omega) x hxS hxL (hsafe x hxA)
    exact card_pos.mpr ⟨w, mem_filter.mpr ⟨hwL, hwx⟩⟩
  let B1 := AT.filter (fun x => degL x = 1)
  let Q := AT.filter (fun x => 2 ≤ degL x)
  have hATcard : AT.card = B1.card + Q.card := by
    have hdis : Disjoint B1 Q :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [← card_union_of_disjoint hdis]
    congr 1
    ext x
    simp only [B1, Q, mem_union, mem_filter]
    constructor
    · intro hx
      have := hpos x hx
      by_cases h1 : degL x = 1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hB1w : ∀ w ∈ L, (B1.filter (fun x => lone w x)).card ≤ 1 := by
    intro w hwL
    refine Bstar_card_le_one G hG hno12 v S L hS hL hdisSL (by omega) w hwL (B1.filter (fun x => lone w x)) ?_ ?_ ?_ ?_
    · refine disjoint_union_left.mpr ⟨hdisSA.mono_right (((filter_subset _ _).trans (filter_subset _ _)).trans sdiff_subset),
        disjoint_left.mpr fun y hyL hyB => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hyB).1).1).2 hyL⟩
    · exact fun x hx => (mem_filter.mp hx).2
    · exact fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    · intro x hx w' hw' hxw'
      by_contra hno
      have hlw' : lone w' x := ⟨hxw'.symm, fun ⟨z, hz1, hz2⟩ => hno ⟨z, hz2, hz1⟩⟩
      have hlw : lone w x := (mem_filter.mp hx).2
      have hdeg1 : degL x = 1 := (mem_filter.mp (mem_filter.mp hx).1).2
      have hne : w' ≠ w := (mem_erase.mp hw').1
      have hw'L : w' ∈ L := erase_subset w L hw'
      exact hne (card_le_one_iff.mp hdeg1.le (mem_filter.mpr ⟨hw'L, hlw'⟩) (mem_filter.mpr ⟨hwL, hlw⟩))
  have hNw : ∀ w ∈ L, (AT.filter (fun x => lone w x)).card ≤ 3 := by
    intro w hwL
    have hle := safe_indep_card_le G hG hno12 v S (AT.filter (fun x => lone w x)) hS
      (hdisSA.mono_right ((filter_subset _ _).trans sdiff_subset))
      (lone_nbhd_indep G w _ (fun x hx => (mem_filter.mp hx).2))
      (fun x hx => hsafe x (mem_sdiff.mp (mem_filter.mp hx).1).1)
    omega
  have hsumB1 : B1.card = ∑ w ∈ L, (B1.filter (fun x => lone w x)).card := by
    have h1 : B1.card = ∑ x ∈ B1, degL x := by
      trans ∑ _x ∈ B1, 1
      · simp
      · exact sum_congr rfl fun x hx => ((mem_filter.mp hx).2).symm
    rw [h1]
    simp_rw [degL, card_filter]
    rw [sum_comm]
  have hB1le3 : B1.card ≤ 3 := by
    rw [hsumB1]
    calc ∑ w ∈ L, (B1.filter (fun x => lone w x)).card
      _ ≤ ∑ _w ∈ L, 1 := sum_le_sum hB1w
      _ = 3 := by simp [hLcard]
  have hsumAT : (∑ x ∈ AT, degL x) ≤ 9 := by
    have hswap : (∑ x ∈ AT, degL x) = ∑ w ∈ L, (AT.filter (fun x => lone w x)).card := by
      simp_rw [degL, card_filter]; rw [sum_comm]
    rw [hswap]
    calc ∑ w ∈ L, (AT.filter (fun x => lone w x)).card
      _ ≤ ∑ _w ∈ L, 3 := sum_le_sum hNw
      _ = 9 := by simp [hLcard]
  have hsumSplit : (∑ x ∈ AT, degL x) = B1.card + ∑ x ∈ Q, degL x := by
    have hdis : Disjoint B1 Q :=
      disjoint_left.mpr fun x h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hunion : B1 ∪ Q = AT := by
      ext x; simp only [B1, Q, mem_union, mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have := hpos x hx
        by_cases h1 : degL x = 1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, by omega⟩
    rw [← hunion, sum_union hdis]
    congr 1
    trans ∑ _x ∈ B1, 1
    · exact sum_congr rfl fun x hx => (mem_filter.mp hx).2
    · simp
  have hQbound : 2 * Q.card + ∑ x ∈ Q, (degL x - 2) = ∑ x ∈ Q, degL x := by
    have hpt : ∀ x ∈ Q, 2 + (degL x - 2) = degL x := fun x hx => by have := (mem_filter.mp hx).2; omega
    rw [← sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  have hmain : 2 * AT.card + ∑ x ∈ Q, (degL x - 2) ≤ 12 := by omega
  have hAcard_eq : A.card = AT.card + 3 := by
    have : AT.card + L.card = A.card := card_sdiff_add_card_eq_card hLA
    omega
  have hAle9 : A.card ≤ 9 := by omega
  refine ⟨hAle9, ?_, ?_⟩
  · by_cases hA9 : A.card = 9
    · by_contra! hlt
      have hE_le1 : (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤ 1 := by omega
      have hcompat : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
        intro x hx y hy hxy u hu hxu hyu
        have h2u : 2 ≤ (A.filter (G.Adj u)).card := by
          have hsub : ({x, y} : Finset (Fin n)) ⊆ A.filter (G.Adj u) := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_filter.mpr ⟨hx, hxu.symm⟩
            · exact mem_filter.mpr ⟨hy, hyu.symm⟩
          have := card_le_card hsub
          rwa [card_pair hxy.ne] at this
        have hle := single_le_sum (f := fun u => (A.filter (G.Adj u)).card) (fun _ _ => Nat.zero_le _) hu
        omega
      obtain ⟨T, hTA, hTfree, hT4⟩ := free_four_of_nine G hG A (by omega)
      have hUfree := compatible_union_free G hG v S T hS hTfree
        (fun x hx => hsafe x (hTA hx)) (fun x hx y hy => hcompat x (hTA hx) y (hTA hy))
      have hle := hno12 (S ∪ T) hUfree
      rw [card_union_of_disjoint (hdisSA.mono_right hTA), hScard, hT4] at hle
      omega
    · omega
  · rintro ⟨x, hxAT, hxall⟩
    have hx3 : degL x = 3 := by
      have heq : L.filter (fun w => lone w x) = L := filter_true_of_mem fun w hw => hxall w hw
      dsimp only [degL]; rw [heq, hLcard]
    have hxQ : x ∈ Q := mem_filter.mpr ⟨hxAT, by omega⟩
    have hge1 : 1 ≤ ∑ y ∈ Q, (degL y - 2) := by
      have := single_le_sum (f := fun y => degL y - 2) (fun _ _ => Nat.zero_le _) hxQ
      omega
    omega

-- ============================================================================
-- Section 7: Core-averaged bound with slack, closing n = 58, n = 57, and
-- tightening n = 56 to loneDeg >= 3
-- ============================================================================

private lemma core_averaged_outsider_with_slack {n : ℕ} (G C : SimpleGraph (Fin n))
    (hCG : C ≤ G) (hdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
    (Vc : Finset (Fin n)) (hVc : Vc = univ.filter (fun v : Fin n => 0 < C.degree v))
    (loneDeg : Fin n → ℕ)
    (hloneDeg : ∀ u, loneDeg u = (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card)
    (A : Fin n → Finset (Fin n))
    (hA : ∀ v, A v = (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
      G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
      ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)) :
    (∑ v ∈ Vc, (2 * n + 2 * C.degree v +
      ∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card)) +
    (∑ v ∈ Vc, ∑ x ∈ (insert v (C.neighborFinset v))ᶜ \ A v,
      (((C.neighborFinset v).filter (G.Adj x)).card +
        ((C.neighborFinset v).filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) +
    (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v,
      (loneDeg u - ((insert v (C.neighborFinset v))ᶜ.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
      ∑ v ∈ Vc, (2 * (A v).card + 2 + C.degree v * (G.degree v + loneDeg v)) := by
  classical
  have hper : ∀ v : Fin n,
      2 * n + (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
        (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
        (∑ x ∈ (insert v (C.neighborFinset v))ᶜ \ A v,
          (((C.neighborFinset v).filter (G.Adj x)).card +
            ((C.neighborFinset v).filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) +
        (∑ u ∈ C.neighborFinset v,
          (loneDeg u - ((insert v (C.neighborFinset v))ᶜ.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
      2 * (A v).card + C.degree v + 2 +
        ∑ u ∈ C.neighborFinset v, (G.degree u + loneDeg u) := by
    intro v
    let S := C.neighborFinset v
    let X := (insert v S)ᶜ
    let B := X \ A v
    have hAX : A v ⊆ X := by rw [hA v]; exact filter_subset _ _
    have hBX : B ⊆ X := sdiff_subset
    have hunsafe : ∀ x ∈ B,
        2 ≤ (S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card := by
      intro x hx
      have hxX : x ∈ X := (mem_sdiff.mp hx).1
      have hbad : ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
          ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) := by
        intro hok
        apply (mem_sdiff.mp hx).2
        rw [hA v]
        exact mem_filter.mpr ⟨hxX, hok⟩
      by_cases hl : ∃ a ∈ S, G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a
      · obtain ⟨a, ha, hadj, hlone⟩ := hl
        have h1 : 0 < (S.filter (G.Adj x)).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hadj⟩⟩
        have h2 : 0 < (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card :=
          card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hadj, hlone⟩⟩
        omega
      · by_contra! hlt
        apply hbad
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab _
          have hle1 : (S.filter (G.Adj x)).card ≤ 1 := by omega
          exact hab (card_le_one_iff.mp hle1 (mem_filter.mpr ha) (mem_filter.mpr hb))
        · intro a ha hadj
          by_contra hnone
          exact hl ⟨a, ha, hadj, hnone⟩
    have hBbound : 2 * B.card +
        (∑ x ∈ B, ((S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) ≤
        (∑ u ∈ S, (B.filter (G.Adj u)).card) +
        (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) := by
      have hpt : ∀ x ∈ B, 2 + ((S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2) =
          (S.filter (G.Adj x)).card +
          (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card := fun x hx => by
        have := hunsafe x hx; omega
      calc
        2 * B.card + (∑ x ∈ B, ((S.filter (G.Adj x)).card +
            (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2))
          = ∑ x ∈ B, (2 + ((S.filter (G.Adj x)).card +
              (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card - 2)) := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
        _ = ∑ x ∈ B, ((S.filter (G.Adj x)).card +
              (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
            sum_congr rfl hpt
        _ = (∑ x ∈ B, (S.filter (G.Adj x)).card) +
            (∑ x ∈ B, (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
            sum_add_distrib
        _ ≤ (∑ x ∈ B, (S.filter (G.Adj x)).card) +
            (∑ x ∈ X, (S.filter fun a => G.Adj x a ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z a).card) :=
            Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg hBX (fun _ _ _ => Nat.zero_le _)) _
        _ = (∑ u ∈ S, (B.filter (G.Adj u)).card) +
            (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) := by
            congr 1
            · simp_rw [card_filter]; rw [sum_comm]
              exact sum_congr rfl fun u _ => sum_congr rfl fun x _ => by simp [G.adj_comm]
            · simp_rw [card_filter]; rw [sum_comm]
              refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
              have hiff : (G.Adj x u ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z u) ↔
                  (G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x) := by
                constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, fun ⟨z, hz1, hz2⟩ => h2 ⟨z, hz2, hz1⟩⟩
              exact if_congr hiff rfl rfl
    have hpart : (∑ u ∈ S, (B.filter (G.Adj u)).card) + (∑ u ∈ S, ((A v).filter (G.Adj u)).card) =
        ∑ u ∈ S, (X.filter (G.Adj u)).card := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro u _
      have hdis : Disjoint (B.filter (G.Adj u)) ((A v).filter (G.Adj u)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      rw [← card_union_of_disjoint hdis, ← filter_union, sdiff_union_of_subset hAX]
    have hcap : ∀ u ∈ S,
        (X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 ≤ G.degree u ∧
        (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card ≤ loneDeg u := by
      intro u hu
      have huv : G.Adj u v := hCG ((C.mem_neighborFinset v u).mp hu).symm
      constructor
      · have hdis1 : Disjoint (X.filter (G.Adj u)) (S.filter (C.Adj u)) := by
          apply Finset.disjoint_left.mpr
          intro x hx1 hx2
          exact (mem_compl.mp (mem_filter.mp hx1).1) (mem_insert_of_mem (mem_filter.mp hx2).1)
        have hnv : v ∉ (X.filter (G.Adj u)) ∪ (S.filter (C.Adj u)) := by
          intro hv
          rcases mem_union.mp hv with h1 | h2
          · exact (mem_compl.mp (mem_filter.mp h1).1) (mem_insert_self _ _)
          · exact C.notMem_neighborFinset_self v (mem_filter.mp h2).1
        have hsub : insert v ((X.filter (G.Adj u)) ∪ (S.filter (C.Adj u))) ⊆ G.neighborFinset u := by
          intro x hx
          apply (G.mem_neighborFinset u x).mpr
          rcases mem_insert.mp hx with rfl | hx
          · exact huv
          · rcases mem_union.mp hx with h1 | h2
            · exact (mem_filter.mp h1).2
            · exact hCG (mem_filter.mp h2).2
        have hle := card_le_card hsub
        rw [card_insert_of_notMem hnv, card_union_of_disjoint hdis1, G.card_neighborFinset_eq_degree] at hle
        omega
      · rw [hloneDeg u]
        exact card_le_card (filter_subset_filter _ (subset_univ X))
    have hsumcap : (∑ u ∈ S, (X.filter (G.Adj u)).card) +
        (∑ u ∈ S, (S.filter (C.Adj u)).card) + S.card +
        (∑ u ∈ S, (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card) +
        (∑ u ∈ S, (loneDeg u - (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card)) ≤
        ∑ u ∈ S, (G.degree u + loneDeg u) := by
      have h1 : (∑ u ∈ S, ((X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 +
          (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card +
          (loneDeg u - (X.filter fun x => G.Adj u x ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z x).card))) ≤
          ∑ u ∈ S, (G.degree u + loneDeg u) :=
        sum_le_sum fun u hu => by have := hcap u hu; omega
      simpa only [sum_add_distrib, sum_const, smul_eq_mul, mul_one] using h1
    have hXcard : X.card + (S.card + 1) = n := by
      have hvS : v ∉ S := C.notMem_neighborFinset_self v
      change (insert v S)ᶜ.card + (S.card + 1) = n
      rw [← card_insert_of_notMem hvS, card_compl_add_card, Fintype.card_fin]
    have hAB : B.card + (A v).card = X.card := card_sdiff_add_card_eq_card hAX
    have hScard : S.card = C.degree v := C.card_neighborFinset_eq_degree v
    dsimp only [S, X, B] at hBbound hpart hsumcap hXcard hScard hAB
    omega
  have hsum_per := sum_le_sum (s := Vc) fun v _ => hper v
  simp only [sum_add_distrib] at hsum_per
  have hlink_Vc : (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) =
      ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
    apply sum_subset (subset_univ Vc)
    intro v _ hv
    have h0 : C.degree v = 0 := by
      rw [hVc] at hv
      simp only [mem_filter, mem_univ, true_and, not_lt] at hv
      omega
    have he : C.neighborFinset v = ∅ := card_eq_zero.mp (by rw [C.card_neighborFinset_eq_degree]; exact h0)
    simp [he]
  have hdeg_Vc : (∑ v ∈ Vc, C.degree v) = ∑ v : Fin n, C.degree v := by
    apply sum_subset (subset_univ Vc)
    intro v _ hv
    rw [hVc] at hv
    simp only [mem_filter, mem_univ, true_and, not_lt] at hv
    omega
  have hlink_ge : 3 * ∑ v ∈ Vc, C.degree v ≤
      ∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card := by
    rw [hlink_Vc, sum_link_eq_six_tri, hdeg_Vc, C.sum_degrees_eq_twice_card_edges]
    omega
  have hswap : ∀ f : Fin n → ℕ,
      (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, f u) = ∑ v ∈ Vc, C.degree v * f v := by
    intro f
    have hfull : (∑ v ∈ Vc, ∑ u ∈ C.neighborFinset v, f u) =
        ∑ v : Fin n, ∑ u ∈ C.neighborFinset v, f u := by
      apply sum_subset (subset_univ Vc)
      intro v _ hv
      have h0 : C.degree v = 0 := by
        rw [hVc] at hv
        simp only [mem_filter, mem_univ, true_and, not_lt] at hv; omega
      have he : C.neighborFinset v = ∅ := card_eq_zero.mp (by rw [C.card_neighborFinset_eq_degree]; exact h0)
      simp [he]
    rw [hfull]
    have h1 : (∑ v : Fin n, ∑ u ∈ C.neighborFinset v, f u) = ∑ u : Fin n, C.degree u * f u := by
      have hN : ∀ v : Fin n, C.neighborFinset v = univ.filter (C.Adj v) := fun v => by ext; simp
      simp_rw [hN, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      have h2 : (∑ v : Fin n, if C.Adj v u then f u else 0) =
          ∑ _v ∈ C.neighborFinset u, f u := by
        rw [hN, sum_filter]
        exact sum_congr rfl fun v _ => by simp [C.adj_comm]
      rw [h2, sum_const, smul_eq_mul, C.card_neighborFinset_eq_degree]
    rw [h1]
    symm
    apply sum_subset (subset_univ Vc)
    intro v _ hv
    have h0 : C.degree v = 0 := by
      rw [hVc] at hv
      simp only [mem_filter, mem_univ, true_and, not_lt] at hv; omega
    simp [h0]
  rw [hswap (fun u => G.degree u), hswap loneDeg] at hsum_per
  simp only [mul_add, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hsum_per ⊢
  omega

theorem case_ge53 {n : ℕ} (hn : 53 ≤ n) (hHeq : Erdos151.H n = 12)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 11) :
    G.cliqueTransversalNumber ≤ n - 12 := by
  classical
  have hlink : H1 := certified_link7
  have hdeg11 : ∀ v : Fin n, G.degree v ≤ 11 := by
    intro v
    have hv := hdeg v
    rw [← SimpleGraph.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree] at hv
    exact hv
  by_cases hcol : ∃ c : Sym2 (Fin n) → Bool, ∀ t : Finset (Fin n), G.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
  · obtain ⟨c, hc⟩ := hcol
    simpa [hHeq] using bound_of_good_coloring G c hc
  by_cases hfree12 : ∃ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ 12 ≤ U.card
  · obtain ⟨U, hUfree, hU12⟩ := hfree12
    exact transversal_le_of_free G U hU12 hUfree
  have hno12 : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 11 := by
    intro U hUfree
    by_contra! hgt
    exact hfree12 ⟨U, hUfree, hgt⟩
  obtain ⟨C, hCG, ⟨u0, v0, huv0⟩, hCtri, hCtwo, hCdens, hCdeg, hCbad, hCdel⟩ := core_with_two_triangles hlink G hG hcol
  let Vc := univ.filter (fun v : Fin n => 0 < C.degree v)
  have hVcne : Vc.Nonempty := ⟨u0, mem_filter.mpr ⟨mem_univ _, (C.degree_pos_iff_exists_adj u0).mpr ⟨v0, huv0⟩⟩⟩
  let loneDeg (u : Fin n) := (univ.filter fun w => G.Adj u w ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z w).card
  let A (v : Fin n) := (insert v (C.neighborFinset v))ᶜ.filter (fun x =>
    G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
    ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)
  let Uval (c l : ℕ) : ℕ :=
    if c = 8 then (if l = 3 then 16 else 19)
    else if c = 9 then (if l = 2 then 10 else 11)
    else if c = 10 then 4 else 0
  have hcl_le_g : ∀ v : Fin n, C.degree v + loneDeg v ≤ G.degree v := by
    intro v
    have hdis : Disjoint (C.neighborFinset v)
        (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) := by
      refine disjoint_left.mpr fun w hwC hwL => ?_
      obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
      exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
    have hsub : C.neighborFinset v ∪
        (univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w) ⊆ G.neighborFinset v := by
      intro w hw
      apply (G.mem_neighborFinset v w).mpr
      rcases mem_union.mp hw with h1 | h2
      · exact hCG ((C.mem_neighborFinset v w).mp h1)
      · exact (mem_filter.mp h2).2.1
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdis, C.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hle
    exact hle
  -- Prove per-vertex tightened safe-outsider bound 2 * |A v| <= e(S, A v) + Uval (C.degree v) (loneDeg v)
  have hUbound : ∀ v ∈ Vc,
      2 * (A v).card ≤ (∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) +
        Uval (C.degree v) (loneDeg v) := by
    intro v hvVc
    have hvpos : 0 < C.degree v := (mem_filter.mp hvVc).2
    have hcv8 : 8 ≤ C.degree v := hCdeg v hvpos
    have hcv11 : C.degree v ≤ 11 := (C.degree_le_of_le (v := v) hCG).trans (hdeg11 v)
    let S := C.neighborFinset v
    let L := univ.filter fun w => G.Adj v w ∧ ¬ ∃ z, G.Adj z v ∧ G.Adj z w
    have hSv : ∀ u ∈ S, G.Adj v u := fun u hu => hCG ((C.mem_neighborFinset v u).mp hu)
    have hdis : Disjoint S (A v) := disjoint_left.mpr fun u hu hAv =>
      (mem_compl.mp (mem_filter.mp hAv).1) (mem_insert_of_mem hu)
    have hsafe : ∀ x ∈ A v, G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
        ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a := fun x hx => (mem_filter.mp hx).2
    have hdisSL : Disjoint S L := disjoint_left.mpr fun w hwC hwL => by
      obtain ⟨z, hzv, hzw⟩ := hCtri v w ((C.mem_neighborFinset v w).mp hwC)
      exact (mem_filter.mp hwL).2.2 ⟨z, hCG hzv, hCG hzw⟩
    have hLA : L ⊆ A v := by
      intro w hw
      have hlw := (mem_filter.mp hw).2
      have hnw : ∀ u ∈ S, ¬ G.Adj w u := fun u hu hwu =>
        hlw.2 ⟨u, (hSv u hu).symm, hwu.symm⟩
      refine mem_filter.mpr ⟨mem_compl.mpr ?_, fun a ha _ _ _ _ => (hnw a ha.1 ha.2).elim,
        fun a ha hwa => (hnw a ha hwa).elim⟩
      intro hmem
      rcases mem_insert.mp hmem with rfl | hS
      · exact G.irrefl hlw.1
      · exact (disjoint_left.mp hdisSL hS) hw
    have hpartCap : ∀ u ∈ S, ((A v).filter (G.Adj u)).card ≤ 9 := by
      intro u hu
      have huvC : C.Adj v u := (C.mem_neighborFinset v u).mp hu
      obtain ⟨w, hwu, hwv⟩ := hCtri u v huvC.symm
      have hwS : w ∈ S := (C.mem_neighborFinset v w).mpr hwv.symm
      have hvw : v ≠ w := hwv.ne.symm
      have hvA : v ∉ (A v).filter (G.Adj u) := fun h =>
        (mem_compl.mp (mem_filter.mp (mem_filter.mp h).1).1) (mem_insert_self v S)
      have hwA : w ∉ (A v).filter (G.Adj u) := fun h =>
        (mem_compl.mp (mem_filter.mp (mem_filter.mp h).1).1) (mem_insert_of_mem hwS)
      have hsub : insert v (insert w ((A v).filter (G.Adj u))) ⊆ G.neighborFinset u := by
        intro x hx
        apply (G.mem_neighborFinset u x).mpr
        rcases mem_insert.mp hx with rfl | hx
        · exact hCG huvC.symm
        · rcases mem_insert.mp hx with rfl | hx
          · exact hCG hwu.symm
          · exact (mem_filter.mp hx).2
      have hle := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hvw, hvA]), card_insert_of_notMem hwA,
        G.card_neighborFinset_eq_degree] at hle
      have := hdeg11 u
      omega
    have hpc := partition_compatible_U34 G hG v S (A v) hSv hdis hsafe hpartCap
    have hScard : S.card = C.degree v := C.card_neighborFinset_eq_degree v
    have hcases : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 ∨ C.degree v = 11 := by omega
    rcases hcases with h8 | h9 | h10 | h11
    · by_cases hl3 : loneDeg v = 3
      · simp only [Uval, h8, hl3, ↓reduceIte]
        exact (U_eight_three_props G hG hno12 v S L (A v) hSv (fun w hw => (mem_filter.mp hw).2)
          hdisSL (by omega) hl3 hLA hdis hsafe).2.1
      · simp only [Uval, h8, hl3, ↓reduceIte]
        by_contra! hgt
        obtain ⟨U, hUfree, hUcard⟩ := hpc.2 hgt
        have := hno12 U hUfree; omega
    · by_cases hl2 : loneDeg v = 2
      · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, hl2, ↓reduceIte]
        have hle5 := U_nine_two_le_ten G hG hno12 v S L (A v) hSv (fun w hw => (mem_filter.mp hw).2)
          hdisSL (by omega) hl2 hLA hdis hsafe
        omega
      · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, hl2, ↓reduceIte]
        by_contra! hgt
        obtain ⟨U, hUfree, hUcard⟩ := hpc.1 hgt
        have := hno12 U hUfree; omega
    · simp only [Uval, h10, show (10 : ℕ) ≠ 8 by omega, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte]
      by_contra! hgt
      obtain ⟨U, hUfree, hUcard⟩ := extend_two_of_gt_four G hG v S (A v) hSv hdis hsafe hgt
      have := hno12 U hUfree; omega
    · simp only [Uval, h11, show (11 : ℕ) ≠ 8 by omega, show (11 : ℕ) ≠ 9 by omega,
        show (11 : ℕ) ≠ 10 by omega, ↓reduceIte]
      by_contra! hgt
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (A v).card)
      have hIi : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
        rw [← SimpleGraph.isClique_compl, coe_singleton]
        exact SimpleGraph.isClique_singleton x
      have hUfree := compatible_union_free G hG v S {x} hSv (free_of_indep hIi)
        (fun y hy => by rw [mem_singleton.mp hy]; exact hsafe x hx)
        (fun y hy z hz hyz => (hIi hy hz hyz.ne hyz).elim)
      have hle := hno12 (S ∪ {x}) hUfree
      rw [card_union_of_disjoint (hdis.mono_right (singleton_subset_iff.mpr hx)), card_singleton, hScard, h11] at hle
      omega
  have havg := core_averaged_outsider_with_slack G C hCG hCdens Vc rfl loneDeg (fun _ => rfl) A (fun _ => rfl)
  have hsumU : (∑ v ∈ Vc, 2 * (A v).card) ≤
      ∑ v ∈ Vc, ((∑ u ∈ C.neighborFinset v, ((A v).filter (G.Adj u)).card) + Uval (C.degree v) (loneDeg v)) :=
    sum_le_sum hUbound
  have hexv : ∃ v ∈ Vc, 2 * n + 2 * C.degree v ≤
      Uval (C.degree v) (loneDeg v) + 2 + C.degree v * (G.degree v + loneDeg v) := by
    by_contra! hgtall
    have hstrict := Finset.sum_lt_sum_of_nonempty hVcne hgtall
    simp only [sum_add_distrib] at havg hsumU hstrict
    omega
  obtain ⟨v, hv, hvin⟩ := hexv
  have hcv8 : 8 ≤ C.degree v := hCdeg v (mem_filter.mp hv).2
  have hgv11 : G.degree v ≤ 11 := hdeg11 v
  have hcl := hcl_le_g v
  have hvcond : G.degree v = 11 := by
    have hcases : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 ∨ C.degree v = 11 := by omega
    rcases hcases with h8 | h9 | h10 | h11
    · simp only [Uval, h8, ↓reduceIte] at hvin; split_ifs at hvin <;> omega
    · simp only [Uval, h9, show (9 : ℕ) ≠ 8 by omega, ↓reduceIte] at hvin; split_ifs at hvin <;> omega
    · simp only [Uval, h10, show (10 : ℕ) ≠ 8 by omega, show (10 : ℕ) ≠ 9 by omega, ↓reduceIte] at hvin; omega
    · simp only [Uval, h11, show (11 : ℕ) ≠ 8 by omega, show (11 : ℕ) ≠ 9 by omega,
        show (11 : ℕ) ≠ 10 by omega, ↓reduceIte] at hvin; omega
  let B := univ.filter fun u : Fin n => 0 < C.degree u ∧ G.degree u = 11
  have hB : B.Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2, hvcond⟩⟩
  have heq (a : Fin n) : (C.neighborFinset a).filter (· ∉ B) =
      (C.neighborFinset a).filter (fun u => G.degree u < 11) := by
    ext u
    simp only [mem_filter, B, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hnB⟩
      have hpos := (C.degree_pos_iff_exists_adj u).mpr ⟨a, ((C.mem_neighborFinset a u).mp hu).symm⟩
      exact ⟨hu, Nat.lt_of_le_of_ne (hdeg11 u) fun h => hnB ⟨hpos,h⟩⟩
    · rintro ⟨hu,hlt⟩
      exact ⟨hu, fun h => (Nat.ne_of_lt hlt) h.2⟩
  have hprof (a : Fin n) (ha : a ∈ B) := FullNeighborhood.weak_core_profile hn G C hG hCG hno12
    hdeg11 hCdeg hCtwo a (mem_filter.mp ha).2.2 (mem_filter.mp ha).2.1
  exfalso
  apply Clique151Rank.weighted_core_contradiction C B hCbad hCdel hB
  · exact fun a ha => (hprof a ha).1
  · intro a ha
    rw [heq]
    have ht := (hprof a ha).2.1
    rw [link_eq_twice_tri C a] at ht
    omega
  · exact hCtwo

theorem case_ge53_unbounded {n : ℕ} (hn : 53 ≤ n) (hH : Erdos151.H n = 12)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) : G.cliqueTransversalNumber ≤ n - 12 := by
  classical
  by_cases hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 11
  · exact case_ge53 hn hH G hG hdeg
  push_neg at hdeg
  obtain ⟨v,hv⟩ := hdeg
  exact transversal_le_of_free G (univ.filter (G.Adj v)) hv
    (free_of_neighbor_subset (fun u hu => (mem_filter.mp hu).2))

end FullNeighborhood.Case53Support
end
end Part1

section Part2

/-
The finite-witness and block argument is from @volcase's parent note #168829.
We use the independent-set branching method from @dk8827's R2.H1 proof.
The 35-vertex circulant is due to Kalbfleisch. The 39- and 46-vertex
witnesses are due to Exoo. The 52-vertex matrix is from Google Research's
Ramsey number bounds dataset (Apache License, Version 2.0), pinned at
0d94f8c4d92678ce5f7a0eacae725f79174cfb03. The latter bound is due to
Kolodyazhny, as reported by Radziszowski in Small Ramsey Numbers, Table Ia.
-/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151RamseyQuarter

private def Witness (n cap : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
    ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ cap

private theorem Witness.upper {n cap : ℕ} (h : Witness n cap) : Erdos151.H n ≤ cap := by
  obtain ⟨G, hG, hcap⟩ := h
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun F _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  · intro k hk
    obtain ⟨s, hs⟩ := hk G hG
    simpa only [hs.card_eq] using hcap s hs.isIndepSet

private theorem Witness.weaken {n a b : ℕ} (h : Witness n a) (hab : a ≤ b) :
    Witness n b := by
  obtain ⟨G, hG, hcap⟩ := h
  exact ⟨G, hG, fun s hs => (hcap s hs).trans hab⟩

private theorem Witness.restrict {m n cap : ℕ} (h : Witness n cap) (hmn : m ≤ n) :
    Witness m cap := by
  obtain ⟨G, hG, hcap⟩ := h
  let e := Fin.castLEEmb hmn
  refine ⟨G.comap e, hG.comap (SimpleGraph.Embedding.comap e G).isContained, ?_⟩
  intro s hs
  have hind : G.IsIndepSet ((s.map e : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hs hu hv (fun h => hxy (congrArg e h))
  simpa only [Finset.card_map] using hcap (s.map e) hind

private theorem sum_triangle_free {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}
    (hG : G.CliqueFree 3) (hF : F.CliqueFree 3) : (G ⊕g F).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  rcases x with a | a <;> rcases y with b | b <;> rcases z with c | c <;>
    simp_all only [SimpleGraph.sum, reduceCtorEq]
  · exact hG _ (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, hxy, hxz, hyz, rfl⟩)
  · exact hF _ (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, hxy, hxz, hyz, rfl⟩)

private theorem Witness.disjSum {m n a b : ℕ} (h : Witness m a) (h' : Witness n b) :
    Witness (m + n) (a + b) := by
  obtain ⟨G, hG, hcapG⟩ := h
  obtain ⟨F, hF, hcapF⟩ := h'
  let e := (finSumFinEquiv (m := m) (n := n)).symm.toEmbedding
  refine ⟨(G ⊕g F).comap e, (sum_triangle_free hG hF).comap
    (SimpleGraph.Embedding.comap e (G ⊕g F)).isContained, ?_⟩
  intro s hs
  let t := s.map e
  have hind : (G ⊕g F).IsIndepSet (t : Set (Fin m ⊕ Fin n)) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hs hu hv (fun h => hxy (congrArg e h))
  have hleft : G.IsIndepSet (t.toLeft : Set (Fin m)) := by
    intro x hx y hy hxy hxyG
    exact hind (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy)
      (fun h => hxy (Sum.inl.inj h)) (SimpleGraph.sum_adj_inl.mpr hxyG)
  have hright : F.IsIndepSet (t.toRight : Set (Fin n)) := by
    intro x hx y hy hxy hxyF
    exact hind (Finset.mem_toRight.mp hx) (Finset.mem_toRight.mp hy)
      (fun h => hxy (Sum.inr.inj h)) (SimpleGraph.sum_adj_inr.mpr hxyF)
  have ht := Finset.card_toLeft_add_card_toRight (u := t)
  have hc : t.card ≤ a + b := ht ▸ Nat.add_le_add (hcapG _ hleft) (hcapF _ hright)
  simpa only [t, Finset.card_map] using hc

private def edge (rows : Array Nat) (i j : ℕ) : Bool := (rows.getD i 0).testBit j

private def valid (rows : Array Nat) (n : ℕ) : Bool :=
  (List.range n).all fun i =>
    !edge rows i i && (List.range n).all fun j =>
      (edge rows i j == edge rows j i) &&
      (!edge rows i j || (rows.getD i 0 &&& rows.getD j 0) == 0)

/-- Branch on whether the first vertex of the candidate list is selected. -/
private def bounded (adj : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, cap, xs => decide (xs.length ≤ cap)
  | fuel + 1, cap, xs =>
    if xs.length ≤ cap then true else
      match cap, xs with
      | k + 1, x :: tail =>
        bounded adj fuel (k + 1) tail && bounded adj fuel k (tail.filter fun y => !adj x y)
      | _, _ => false

private theorem bounded_sound (adj : ℕ → ℕ → Bool) (fuel cap : ℕ) (xs : List ℕ)
    (s : Finset ℕ) (checked : bounded adj fuel cap xs = true)
    (mem : ∀ x ∈ s, x ∈ xs) (ind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = false) :
    s.card ≤ cap := by
  have size_bound {t : Finset ℕ} {ys : List ℕ} (incl : ∀ x ∈ t, x ∈ ys) :
      t.card ≤ ys.length := by
    exact (Finset.card_le_card (show t ⊆ ys.toFinset from fun _ hx => by simpa using incl _ hx)).trans
      ys.toFinset_card_le
  induction fuel generalizing cap xs s with
  | zero => exact (size_bound mem).trans (by simpa [bounded] using checked)
  | succ fuel ih =>
    by_cases short : xs.length ≤ cap
    · exact (size_bound mem).trans short
    cases xs with
    | nil => simp at short
    | cons x tail =>
      cases cap with
      | zero => simp [bounded] at checked
      | succ k =>
        have both : bounded adj fuel (k + 1) tail = true ∧
            bounded adj fuel k (tail.filter fun y => !adj x y) = true := by
          have long : ¬ tail.length ≤ k := by simpa using short
          simpa [bounded, long] using checked
        by_cases hx : x ∈ s
        · have hsmall : (s.erase x).card ≤ k := by
            apply ih k _ (s.erase x) both.2
            · intro y hy
              obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
              exact List.mem_filter.mpr ⟨(List.mem_cons.mp (mem y hyS)).resolve_left hyx,
                by simp [ind x hx y hyS hyx.symm]⟩
            · intro y hy z hz hyz
              exact ind y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz
          have := Finset.card_erase_add_one hx
          omega
        · apply ih (k + 1) tail s both.1 _ ind
          intro y hy
          exact (List.mem_cons.mp (mem y hy)).resolve_left (fun he => hx (he ▸ hy))

private def laterNonneighbors (rows : Array Nat) (n i : ℕ) : List ℕ :=
  (List.range n).filter fun j => decide (i < j) && !edge rows i j

private theorem of_rows (rows : Array Nat) (n cap : ℕ) (hv : valid rows n = true)
    (checks : ∀ i : Fin n, bounded (edge rows) n cap (laterNonneighbors rows n i) = true) :
    Witness n (cap + 1) := by
  have hrow (i : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hv i.val (List.mem_range.mpr i.isLt))
  have hpair (i j : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (hrow i).2 j.val (List.mem_range.mpr j.isLt))
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => edge rows i j = true
      symm := ⟨fun i j h => (beq_iff_eq.mp (hpair i j).1).symm.trans h⟩
      loopless := ⟨fun i h => by simpa [h] using (hrow i).1⟩ }
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    change edge rows a b = true at hab
    have hzero : rows.getD a.val 0 &&& rows.getD b.val 0 = 0 := by
      simpa [hab] using (hpair a b).2
    have hbit : (rows.getD a.val 0 &&& rows.getD b.val 0).testBit c.val = true := by
      rw [Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨hac, hbc⟩
    rw [hzero] at hbit
    simp at hbit
  · intro s hs
    let t := s.map ⟨Fin.val, Fin.val_injective⟩
    have hcards : t.card = s.card := Finset.card_map _
    by_cases ht : t.Nonempty
    · let i := t.min' ht
      have hi : i ∈ t := t.min'_mem ht
      obtain ⟨a, ha, hea⟩ := Finset.mem_map.mp hi
      change a.val = i at hea
      have hind : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → edge rows x y = false := by
        intro x hx y hy hxy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
        exact Bool.eq_false_iff.mpr (hs hu hv (fun h => hxy (congrArg Fin.val h)))
      have hsmall : (t.erase i).card ≤ cap := by
        apply bounded_sound (edge rows) n cap (laterNonneighbors rows n a)
          (t.erase i) (checks a)
        · intro j hj
          obtain ⟨hne, hjt⟩ := Finset.mem_erase.mp hj
          have hlt : i < j := lt_of_le_of_ne (t.min'_le j hjt) hne.symm
          have hnot := hind i hi j hjt hne.symm
          obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hjt
          change i < b.val at hlt
          change edge rows i b.val = false at hnot
          exact List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt, by simp [hea, hlt, hnot]⟩
        · intro x hx y hy hxy
          exact hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      have heq := Finset.card_erase_add_one hi
      omega
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp ht
      rw [hempty, Finset.card_empty] at hcards
      omega

private theorem four : Witness 4 2 :=
  of_rows #[2, 1, 8, 4] 4 1 (by rfl) (by intro i; fin_cases i <;> rfl)

private def rowsEight : Array Nat := #[146, 37, 74, 148, 41, 82, 164, 73]

private theorem eight : Witness 8 3 :=
  of_rows rowsEight 8 2 (by rfl) (by intro i; fin_cases i <;> rfl)

private def rowsThirteen : Array Nat :=
  #[4386, 581, 1162, 2324, 4648, 1105, 2210, 4420, 649, 1298, 2596, 5192, 2193]

private theorem thirteen : Witness 13 4 :=
  of_rows rowsThirteen 13 3 (by rfl) (by intro i; fin_cases i <;> rfl)

private def rowsThirtyFive : Array Nat := #[
  17465673858, 571609349, 1143218698, 2286437396, 4572874792, 9145749584, 18291499168,
  2223259969, 4446519938, 8893039876, 17786079752, 1212421137, 2424842274, 4849684548,
  9699369096, 19398738192, 4437738017, 8875476034, 17750952068, 1142165769, 2284331538,
  4568663076, 9137326152, 18274652304, 2189566241, 4379132482, 8758264964, 17516529928,
  673321489, 1346642978, 2693285956, 5386571912, 10773143824, 21546287648, 8732836929]

private def rowsThirtyNine : Array Nat := #[
  8665465938, 17330931845, 138782314762, 2686722580, 347926446121, 17718973008,
  69831237793, 2223522114, 279323903620, 146298439976, 71408568577, 4336948738,
  283551803428, 154754240584, 1344545936, 17450993921, 70334452226, 2189762596,
  279257432136, 8725496976, 279259390468, 77448921128, 429775717440, 70351194241,
  139629695234, 9210824784, 154787909761, 35771654402, 71542292996, 38965150760,
  294347948100, 5654054024, 148714555664, 55870755329, 78454497314, 490297360384,
  51818595408, 38742794756, 35438989584]

private def rowsFortySix : Array Nat := #[
  11683385853442, 275457048785, 6608915021848, 601295461540, 10449924002822,
  2336533725960, 24192494355458, 45093264424970, 4975753728032, 17592465502241,
  35193129861209, 3588722130952, 2406256493336, 13489569792512, 1409026101349,
  8796519137544, 9931307615266, 121333909680, 53957741289474, 1546259530564,
  21990304059393, 1475388408320, 101470208032, 48395825728002, 35880727257152,
  18764796003590, 9346691629088, 2886226453632, 85966572176, 23125265743874,
  4832047173, 35356177082692, 4433520101520, 34383072644, 2336745464072,
  2214593249288, 13744204025856, 22009711431713, 52776560781314, 17661123625241,
  573393040, 35236045920357, 210999714116, 17660981125265, 9758737433152, 2476074075264]

private def rowsFiftyTwo : Array Nat := #[
  44017215603840, 90164472848640, 4400659583488, 290293904098304, 582788038264832,
  1161177761715200, 2322356060299264, 145510543392769, 612571054082, 400508388356,
  148030347018793, 2328164340858896, 152729039667236, 6409199550530, 1128889273417740,
  658951196639496, 51267212673536, 384004989665312, 767460223486272, 1254544981889544,
  2509227402731776, 2854343191581186, 3141304720557190, 1990667412703237, 2990783296831502,
  3729685175607317, 2815033772425251, 1407941820317783, 1214995247464588, 175990923985232,
  2322306005476024, 141012368949621, 1649302045418, 291370667345360, 582741296950184,
  285873308455761, 290271623441056, 580543247899712, 1161086493702784, 2322172995532032,
  140750646585344, 17189688338, 34362600580, 1125977221959689, 2251954710282258,
  275439747105, 551133284418, 1408477097628800, 140849337991176, 154717683728,
  149808904421408, 18143140382784]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem thirtyFive : Witness 35 8 := by
  apply of_rows rowsThirtyFive 35 7 (by rfl)
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem thirtyNine : Witness 39 9 := by
  apply of_rows rowsThirtyNine 39 8 (by rfl)
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem fortySix : Witness 46 10 := by
  apply of_rows rowsFortySix 46 9 (by rfl)
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem fiftyTwo : Witness 52 11 := by
  apply of_rows rowsFiftyTwo 52 10 (by rfl)
  intro i
  fin_cases i <;> decide +kernel

private theorem base (n : ℕ) (hlo : 32 ≤ n) (hhi : n ≤ 63) : Witness n (n / 4) := by
  by_cases h35 : n ≤ 35
  · exact (thirtyFive.restrict h35).weaken (by omega)
  by_cases h39 : n ≤ 39
  · exact (thirtyNine.restrict h39).weaken (by omega)
  by_cases h46 : n ≤ 46
  · exact (fortySix.restrict h46).weaken (by omega)
  by_cases h52 : n ≤ 52
  · exact (fiftyTwo.restrict h52).weaken (by omega)
  by_cases h56 : n ≤ 56
  · exact ((fiftyTwo.disjSum four).restrict h56).weaken (by omega)
  by_cases h60 : n ≤ 60
  · exact ((fiftyTwo.disjSum eight).restrict h60).weaken (by omega)
  exact ((fiftyTwo.disjSum thirteen).restrict (by omega : n ≤ 65)).weaken (by omega)

private theorem quarter (n : ℕ) (hn : 32 ≤ n) : Witness n (n / 4) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 63
    · exact base n hn hsmall
    have hblock : Witness 32 8 := thirtyFive.restrict (by decide)
    have hrest : Witness (n - 32) ((n - 32) / 4) := ih (n - 32) (by omega) (by omega)
    exact ((hrest.disjSum hblock).restrict (by omega)).weaken (by omega)

private theorem copies_of_fiftyTwo (k : ℕ) : Witness (52 * k) (11 * k) := by
  induction k with
  | zero =>
    refine ⟨⊥, cliqueFree_bot (by decide), fun s _ => ?_⟩
    simpa using Finset.card_le_univ s
  | succ k ih =>
    simpa only [Nat.mul_succ] using ih.disjSum fiftyTwo

/-- Each additional block of 52 vertices saves eight units in the bound on 4H. -/
theorem bound_of_order (n : ℕ) (hn : 32 ≤ n) :
    4 * Erdos151.H n + 8 * ((n - 32) / 52) ≤ n := by
  let q := (n - 32) / 52
  let r := 32 + (n - 32) % 52
  have hr : 32 ≤ r := by dsimp [r]; omega
  have hnr : r + 52 * q = n := by dsimp [r, q]; omega
  have hH : Erdos151.H n ≤ r / 4 + 11 * q := by
    rw [← hnr]
    exact ((quarter r hr).disjSum (copies_of_fiftyTwo q)).upper
  change 4 * Erdos151.H n + 8 * q ≤ n
  omega

private theorem forty_le_of_threshold {n : ℕ} (hn : 10 ≤ Erdos151.H n) : 40 ≤ n := by
  by_contra! hsmall
  have hbad := (thirtyNine.restrict (m := n) (by omega)).upper
  omega

theorem bound (n : ℕ) (hn : 10 ≤ Erdos151.H n) : 4 * Erdos151.H n ≤ n := by
  have hbound := bound_of_order n ((by decide : 32 ≤ 40).trans (forty_le_of_threshold hn))
  omega

theorem fiftyThree_le_of_twelve {n : ℕ} (hn : 12 ≤ Erdos151.H n) : 53 ≤ n := by
  by_contra! hsmall
  have hbad := (fiftyTwo.restrict (m := n) (by omega)).upper
  omega

end Erdos151RamseyQuarter
end Part2

section Part3
open SimpleGraph

namespace Erdos151Research.ThresholdNine
open SimpleGraph

/-- The extremal size in the definition of H is attained. -/
theorem independent_at_threshold (n : ℕ) (F : SimpleGraph (Fin n)) (tf : F.CliqueFree 3) :
    ∃ T, F.IsNIndepSet (Erdos151.H n) T := by
  let sizes : Set ℕ := {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ T, G.IsNIndepSet k T}
  have zero : 0 ∈ sizes := fun G _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩
  have limited : sizes ⊆ Set.Iic n := by
    intro k hk
    obtain ⟨T,hT⟩ := hk F tf
    simpa [hT.card_eq] using Finset.card_le_univ T
  have member : Erdos151.H n ∈ sizes := (show sizes.Nonempty from ⟨0,zero⟩).csSup_mem ((Set.finite_Iic n).subset limited)
  exact member F tf

/-- An independent set in the hitting graph avoids every prohibited clique. -/
theorem bound_of_hitting (n : ℕ) (G F : SimpleGraph (Fin n)) (tf : F.CliqueFree 3)
    (hit : ∀ Q, G.IsBigMaximalClique Q → ∃ x ∈ Q, ∃ y ∈ Q, F.Adj x y) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  obtain ⟨T,chosen⟩ := independent_at_threshold n F tf
  have cover : G.IsCliqueTransversal Tᶜ := by
    intro Q maximal
    obtain ⟨x,hx,y,hy,edge⟩ := hit Q maximal
    by_cases xT : x ∈ T
    · exact ⟨y,hy,Finset.mem_compl.mpr (fun yT => chosen.isIndepSet xT yT edge.ne edge)⟩
    · exact ⟨x,hx,Finset.mem_compl.mpr xT⟩
  exact csInf_le' ⟨Tᶜ,cover,by rw [Finset.card_compl,Fintype.card_fin,chosen.card_eq]⟩

end Erdos151Research.ThresholdNine

namespace Erdos151Research.CoreDensity

open Finset
open scoped BigOperators

def Bichromatic {E : Type*} (c : E → Bool) (s : Finset E) : Prop :=
  (∃ i ∈ s, c i = true) ∧ ∃ j ∈ s, c j = false

private theorem has_both_signs {E : Type*} (s : Finset E) (z : E → ℚ)
    (total : ∑ i ∈ s, z i = 0) (nonzero : ∃ i ∈ s, z i ≠ 0) :
    (∃ i ∈ s, 0 < z i) ∧ ∃ j ∈ s, z j < 0 := by
  obtain ⟨i, hi, hne⟩ := nonzero
  constructor
  · by_contra! neg
    have sum_neg : ∑ j ∈ s, -z j = 0 := by simp [total]
    have zero := (sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (neg j hj))).mp sum_neg i hi
    exact hne (neg_eq_zero.mp zero)
  · by_contra! pos
    exact hne ((sum_eq_zero_iff_of_nonneg pos).mp total i hi)

theorem density {E T : Type*} [Fintype E] [Fintype T] (row : T → Finset E)
    (ramsey : ¬ ∃ c : E → Bool, ∀ t, Bichromatic c (row t))
    (minimal : ∀ e : E, ∃ c : E → Bool, ∀ t, e ∉ row t → Bichromatic c (row t)) :
    Fintype.card E ≤ Fintype.card T := by
  classical
  let A : (E → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun f t => ∑ i ∈ row t, f i
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  have trivial : ∀ z, A z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨e, he⟩ : ∃ e, z e ≠ 0 := by
      by_contra! all
      exact hne (funext all)
    obtain ⟨c, hc⟩ := minimal e
    let newColor (i : E) : Bool := if z i = 0 then c i else decide (0 < z i)
    apply ramsey
    refine ⟨newColor, fun t => ?_⟩
    by_cases zero : ∀ i ∈ row t, z i = 0
    · obtain ⟨⟨i, hi, hci⟩, j, hj, hcj⟩ := hc t (fun h => he (zero e h))
      exact ⟨⟨i, hi, by simp [newColor, zero i hi, hci]⟩,
             ⟨j, hj, by simp [newColor, zero j hj, hcj]⟩⟩
    · push Not at zero
      have total : ∑ i ∈ row t, z i = 0 := congrFun hz t
      obtain ⟨⟨i, hi, hpos⟩, j, hj, hneg⟩ := has_both_signs (row t) z total zero
      exact ⟨⟨i, hi, by simp [newColor, hpos.ne', hpos]⟩,
             ⟨j, hj, by simp [newColor, hneg.ne, hneg.not_gt]⟩⟩
  have inj : Function.Injective A := by
    intro x y hxy
    exact sub_eq_zero.mp (trivial (x-y) (by simp [map_sub, hxy]))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

open SimpleGraph

variable {V : Type*} [DecidableEq V]

def pairs (s : Finset V) : Finset (Sym2 V) := s.sym2.filter (fun e => ¬e.IsDiag)

theorem mk_mem_pairs {a b : V} {s : Finset V} :
    s(a,b) ∈ pairs s ↔ a ∈ s ∧ b ∈ s ∧ a ≠ b := by
  simp [pairs, and_assoc]

theorem pairs_are_edges (C : SimpleGraph V) {s : Finset V} (hs : C.IsClique s)
    {e : Sym2 V} (he : e ∈ pairs s) : e ∈ C.edgeSet := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha, hb, hab⟩ := mk_mem_pairs.mp he
    exact hs ha hb hab

def GoodColoring (C : SimpleGraph V) (c : Sym2 V → Bool) : Prop :=
  ∀ t : Finset V, C.IsNClique 3 t → Bichromatic c (pairs t)

def Arrow (C : SimpleGraph V) : Prop := ¬ ∃ c, GoodColoring C c

theorem exists_minimal_core [Finite V] (G : SimpleGraph V) (hG : Arrow G) :
    ∃ C ≤ G, Minimal Arrow C := exists_minimal_le_of_wellFoundedLT Arrow G hG

theorem colorable_below {C D : SimpleGraph V} (hmin : Minimal Arrow C) (hlt : D < C) :
    ∃ c, GoodColoring D c := by
  by_contra notColorable
  exact hlt.not_ge (hmin.2 (show Arrow D from notColorable) hlt.le)

theorem colorable_delete {C : SimpleGraph V} (hmin : Minimal Arrow C)
    {e : Sym2 V} (he : e ∈ C.edgeSet) : ∃ c, GoodColoring (C.deleteEdges {e}) c := by
  apply colorable_below hmin
  refine lt_of_le_of_ne (C.deleteEdges_le _) ?_
  intro eqn
  have absent : e ∉ (C.deleteEdges {e}).edgeSet := by simp [SimpleGraph.edgeSet_deleteEdges]
  rw [eqn] at absent
  exact absent he

theorem triangle_survives_delete {C : SimpleGraph V} {t : Finset V} (htri : C.IsNClique 3 t)
    {e : Sym2 V} (missing : e ∉ pairs t) : (C.deleteEdges {e}).IsNClique 3 t := by
  refine ⟨?_, htri.card_eq⟩
  intro a ha b hb hab
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨htri.isClique ha hb hab, ?_⟩
  intro eqn
  change s(a,b) = e at eqn
  exact missing (eqn ▸ mk_mem_pairs.mpr ⟨ha,hb,hab⟩)

theorem edge_in_triangle {C : SimpleGraph V} (hmin : Minimal Arrow C)
    {e : Sym2 V} (he : e ∈ C.edgeSet) : ∃ t, C.IsNClique 3 t ∧ e ∈ pairs t := by
  obtain ⟨c, hc⟩ := colorable_delete hmin he
  by_contra! missing
  apply hmin.1
  exact ⟨c, fun t ht => hc t (triangle_survives_delete ht (missing t ht))⟩

theorem colorable_delete_vertex {C : SimpleGraph V} (hmin : Minimal Arrow C)
    {v u : V} (hu : C.Adj v u) : ∃ c, GoodColoring (C.deleteIncidenceSet v) c := by
  apply colorable_below hmin
  refine lt_of_le_of_ne (C.deleteIncidenceSet_le _) ?_
  intro eqn
  have impossible : (C.deleteIncidenceSet v).Adj v u := by rwa [eqn]
  exact (SimpleGraph.deleteIncidenceSet_adj.mp impossible).2.1 rfl

theorem minimal_core_density [Fintype V] (C : SimpleGraph V) (hmin : Minimal Arrow C) :
    Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3) := by
  classical
  let E := C.edgeSet
  let T := C.cliqueSet 3
  let : Fintype E := Fintype.ofFinite E
  let : Fintype T := Fintype.ofFinite T
  let row (t : T) : Finset E := (pairs t.val).subtype (· ∈ C.edgeSet)
  have hArrow : ¬ ∃ c : E → Bool, ∀ t, Bichromatic c (row t) := by
    rintro ⟨c, hc⟩
    apply hmin.1
    refine ⟨fun e => if h : e ∈ C.edgeSet then c ⟨e,h⟩ else false, ?_⟩
    intro t ht
    obtain ⟨⟨e, he, ce⟩, f, hf, cf⟩ := hc ⟨t,ht⟩
    exact ⟨⟨e.val, Finset.mem_subtype.mp he, by simpa [e.property] using ce⟩,
           ⟨f.val, Finset.mem_subtype.mp hf, by simpa [f.property] using cf⟩⟩
  have minimal (e : E) : ∃ c : E → Bool, ∀ t, e ∉ row t → Bichromatic c (row t) := by
    obtain ⟨c, hc⟩ := colorable_delete hmin e.property
    refine ⟨fun x => c x.val, ?_⟩
    intro t missing
    have htri : C.IsNClique 3 t.val := t.property
    have survives := triangle_survives_delete htri (fun h => missing (Finset.mem_subtype.mpr h))
    obtain ⟨⟨a, ha, ca⟩, b, hb, cb⟩ := hc t.val survives
    exact ⟨⟨⟨a,pairs_are_edges C htri.isClique ha⟩, Finset.mem_subtype.mpr ha, ca⟩,
           ⟨⟨b,pairs_are_edges C htri.isClique hb⟩, Finset.mem_subtype.mpr hb, cb⟩⟩
  have result := density row hArrow minimal
  simpa only [Nat.card_eq_fintype_card] using result

end Erdos151Research.CoreDensity

namespace Erdos151Research.CoreDensity

open SimpleGraph

variable {V : Type*} [DecidableEq V] {C : SimpleGraph V}

theorem exists_edge_of_arrow (hC : Arrow C) : ∃ u v, C.Adj u v := by
  by_contra! noedges
  apply hC
  refine ⟨fun _ => false, fun t ht => ?_⟩
  obtain ⟨a, b, c, ab, _⟩ := is3Clique_iff.mp ht
  exact (noedges a b ab).elim

theorem core_edge_has_common_neighbor (hmin : Minimal Arrow C) {a b : V} (hab : C.Adj a b) :
    ∃ z, C.Adj z a ∧ C.Adj z b := by
  obtain ⟨t, htri, hp⟩ := edge_in_triangle hmin (e := s(a,b)) hab
  obtain ⟨ha,hb,ne⟩ := mk_mem_pairs.mp hp
  have outside : ¬ t ⊆ {a,b} := by
    intro sub
    have bound := Finset.card_le_card sub
    rw [htri.card_eq, Finset.card_pair ne] at bound
    omega
  obtain ⟨z, hz, hzpair⟩ := Finset.not_subset.mp outside
  have za : z ≠ a := fun eqn => hzpair (eqn ▸ Finset.mem_insert_self _ _)
  have zb : z ≠ b := by intro eqn; apply hzpair; simp [eqn]
  exact ⟨z, htri.isClique hz ha za, htri.isClique hz hb zb⟩

end Erdos151Research.CoreDensity

namespace Erdos151Research.CoreDensity

open SimpleGraph

/-- An arbitrary edge coloring of a triangle-free graph of order at most seven extends
over a cone vertex without creating a monochromatic triangle through that vertex. -/
theorem small_link_extension {V : Type*} [Fintype V] (L : SimpleGraph V) (free : L.CliqueFree 3)
    (size : Fintype.card V ≤ 7) (c : Sym2 V → Bool) :
    ∃ col : V → Bool, ∀ x y, L.Adj x y → ¬ (c s(x,y) = col x ∧ c s(x,y) = col y) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let L' : SimpleGraph (Fin (Fintype.card V)) := L.comap e.symm
  have hfree' : L'.CliqueFree 3 := by
    intro s hs
    exact free (s.map e.symm.toEmbedding) (by
      rw [SimpleGraph.isNClique_iff] at hs ⊢
      refine ⟨?_, by simp [hs.2]⟩
      intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact hs.1 ha hb (fun h => hxy (congrArg e.symm h)))
  obtain ⟨d, hd⟩ := FullNeighborhood.Case53Support.certified_link7 (Fintype.card V) L' size hfree'
    (fun i j => c s(e.symm i, e.symm j)) (fun i j => by rw [Sym2.eq_swap])
  refine ⟨fun x => d (e x), ?_⟩
  intro x y hxy hbad
  exact hd (e x) (e y) (by simpa [L'] using hxy)
    ⟨by simpa using hbad.1.symm, by simpa using hbad.2.symm⟩

private theorem neighborhood_triangle_free {V : Type*} (C : SimpleGraph V)
    (h4 : C.CliqueFree 4) (v : V) : (C.induce (C.neighborSet v)).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨x,y,z,xy,xz,yz,-⟩ := is3Clique_iff.mp ht
  have base : C.IsNClique 3 {x.val,y.val,z.val} := is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩
  apply h4 _ (base.insert (a := v) ?_)
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  obtain rfl | rfl | rfl := hu
  · exact x.property
  · exact y.property
  · exact z.property

private def starColor {V : Type*} [DecidableEq V] (v : V) (atV : V → Bool)
    (base : Sym2 V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun x y => if x = v then atV y else if y = v then atV x else base s(x,y), by
    intro x y
    by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy, Sym2.eq_swap]⟩

private theorem bichromatic_of_ne {E : Type*} (c : E → Bool) {t : Finset E} {e f : E}
    (he : e ∈ t) (hf : f ∈ t) (diff : c e ≠ c f) : Bichromatic c t := by
  cases ce : c e <;> cases cf : c f
  · exact False.elim (diff (ce.trans cf.symm))
  · exact ⟨⟨f,hf,cf⟩,e,he,ce⟩
  · exact ⟨⟨e,he,ce⟩,f,hf,cf⟩
  · exact False.elim (diff (ce.trans cf.symm))

/-- Every non-isolated vertex of an edge-minimal triangle-Ramsey graph with no
four-clique has degree at least eight. Isolated vertices may be retained in the
common ambient vertex type. -/
theorem minimal_core_degree {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj] (h4 : C.CliqueFree 4)
    (hmin : Minimal Arrow C) {v u : V} (nonisolated : C.Adj v u) : 8 ≤ C.degree v := by
  classical
  by_contra! small
  obtain ⟨c,hc⟩ := colorable_delete_vertex hmin nonisolated
  let L := C.induce (C.neighborSet v)
  obtain ⟨col,valid⟩ := small_link_extension L (neighborhood_triangle_free C h4 v)
    (by rw [C.card_neighborSet_eq_degree]; omega)
    (fun p => c (p.map Subtype.val))
  let atV (x : V) := if h : C.Adj v x then col ⟨x,h⟩ else false
  let next := starColor v atV c
  apply hmin.1
  refine ⟨next, fun t ht => ?_⟩
  by_cases mem : v ∈ t
  · have card : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem mem, ht.card_eq]
    obtain ⟨x,y,xy,eq⟩ := Finset.card_eq_two.mp card
    have hx : x ∈ t.erase v := by rw [eq]; simp
    have hy : y ∈ t.erase v := by rw [eq]; simp
    obtain ⟨xv,xt⟩ := Finset.mem_erase.mp hx
    obtain ⟨yv,yt⟩ := Finset.mem_erase.mp hy
    have vx := ht.isClique mem xt xv.symm
    have vy := ht.isClique mem yt yv.symm
    have exy := ht.isClique xt yt xy
    have hdiff := valid ⟨x,vx⟩ ⟨y,vy⟩ exy
    have at_xy : next s(x,y) = c s(x,y) := by simp [next, starColor, xv, yv]
    have at_vx : next s(v,x) = col ⟨x,vx⟩ := by simp [next, starColor, atV, vx]
    have at_vy : next s(v,y) = col ⟨y,vy⟩ := by simp [next, starColor, atV, vy]
    change ¬ (c s(x,y) = col ⟨x,vx⟩ ∧ c s(x,y) = col ⟨y,vy⟩) at hdiff
    rw [← at_xy, ← at_vx, ← at_vy] at hdiff
    have mxy := mk_mem_pairs.mpr (And.intro xt (And.intro yt xy))
    rcases not_and_or.mp hdiff with h | h
    · exact bichromatic_of_ne next mxy (mk_mem_pairs.mpr ⟨mem,xt,xv.symm⟩) h
    · exact bichromatic_of_ne next mxy (mk_mem_pairs.mpr ⟨mem,yt,yv.symm⟩) h
  · have survives : (C.deleteIncidenceSet v).IsNClique 3 t := by
      refine ⟨?_,ht.card_eq⟩
      intro x hx y hy hxy
      exact deleteIncidenceSet_adj.mpr ⟨ht.isClique hx hy hxy,
        (fun eq => mem (eq ▸ hx)), (fun eq => mem (eq ▸ hy))⟩
    have agrees (e : Sym2 V) (he : e ∈ pairs t) : next e = c e := by
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨hx,hy,-⟩ := mk_mem_pairs.mp he
        have xv : x ≠ v := fun eq => mem (eq ▸ hx)
        have yv : y ≠ v := fun eq => mem (eq ▸ hy)
        simp [next, starColor, xv, yv]
    obtain ⟨⟨e,he,ce⟩,f,hf,cf⟩ := hc t survives
    exact ⟨⟨e,he,(agrees e he).trans ce⟩,f,hf,(agrees f hf).trans cf⟩

end Erdos151Research.CoreDensity

/- From a bichromatic triangle edge coloring to the original transversal inequality. -/

namespace Erdos151Research.CoreDensity

open SimpleGraph

/-- In a good coloring keep every red edge and every edge that lies in no triangle. -/
theorem bound_of_good_coloring (n : ℕ) (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool)
    (hc : GoodColoring G c) : G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  let selected (e : Sym2 (Fin n)) : Prop :=
    e ∈ G.edgeSet ∧ (c e = true ∨ ∀ t, G.IsNClique 3 t → e ∉ pairs t)
  let F := fromEdgeSet {e | selected e}
  have hFG : F ≤ G := by
    intro a b hab
    exact hab.1.1
  have free : F.CliqueFree 3 := by
    intro t ht
    have hgt := ht.mono hFG
    obtain ⟨e, he, blue⟩ := (hc t hgt).2
    have edgeF := pairs_are_edges F ht.isClique he
    have inSelected : selected e := by
      rw [SimpleGraph.edgeSet_fromEdgeSet] at edgeF
      exact edgeF.1
    rcases inSelected.2 with red | lone
    · simp [red] at blue
    · exact lone t hgt he
  apply Erdos151Research.ThresholdNine.bound_of_hitting n G F free
  intro s hs
  by_cases large : 3 ≤ s.card
  · obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq large
    have ht : G.IsNClique 3 t := ⟨hs.1.1.subset hts, hcard⟩
    obtain ⟨e, he, red⟩ := (hc t ht).1
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha,hb,hab⟩ := mk_mem_pairs.mp he
      exact ⟨a, hts ha, b, hts hb, (SimpleGraph.fromEdgeSet_adj _).mpr
        ⟨⟨ht.isClique ha hb hab, Or.inl red⟩, hab⟩⟩
  · have hcard : s.card = 2 := by have := hs.2; omega
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hcard
    have gab := hs.1.1 (by simp : a ∈ ({a,b} : Finset _)) (by simp : b ∈ ({a,b} : Finset _)) hab
    refine ⟨a, by simp, b, by simp, (SimpleGraph.fromEdgeSet_adj _).mpr ⟨⟨gab, Or.inr ?_⟩, hab⟩⟩
    intro t ht he
    obtain ⟨ha,hb,_⟩ := mk_mem_pairs.mp he
    have incl : ({a,b} : Finset _) ⊆ t :=
      Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
    have back := hs.1.2 ht.isClique incl
    have card := Finset.card_le_card back
    rw [ht.card_eq, Finset.card_pair hab] at card
    omega

end Erdos151Research.CoreDensity

/- # Extending a set containing no nontrivial maximal clique -/

namespace Erdos151.NeighborhoodExtension

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- An outsider can be added if its neighbors in the original set are independent
and each edge from it to the set belongs to some triangle. -/
def SafeToAdd (U : Finset V) (x : V) : Prop :=
  G.IsIndepSet {y | y ∈ U ∧ G.Adj x y} ∧
    ∀ y ∈ U, G.Adj x y → ∃ z, G.Adj z x ∧ G.Adj z y

omit [Fintype V] in
private theorem cannot_extend {C : Finset V} (hC : G.IsBigMaximalClique C) (z : V)
    (hz : ∀ a ∈ C, G.Adj z a) : False := by
  have hins : G.IsClique ((insert z C : Finset V) : Set V) := by
    rw [Finset.coe_insert, SimpleGraph.isClique_insert]
    exact ⟨hC.1.1, fun a ha _ => hz a ha⟩
  have hzC : z ∈ C := hC.1.2 hins (Finset.subset_insert z C) (Finset.mem_insert_self z C)
  exact G.irrefl (hz z hzC)

/-- Safe outsiders can be added simultaneously if they form an independent set.
This direction holds for graphs of arbitrary clique number. -/
theorem safe_independent_union {U T : Finset V}
    (hU : G.IsCliqueTransversal Uᶜ) (hT : G.IsIndepSet (T : Set V))
    (hsafe : ∀ x ∈ T, SafeToAdd (G := G) U x) : G.IsCliqueTransversal (U ∪ T)ᶜ := by
  classical
  intro C hC
  by_contra! hmiss
  have hsub (a) (ha : a ∈ C) : a ∈ U ∨ a ∈ T := by
    exact Finset.mem_union.mp (Finset.notMem_compl.mp (hmiss a ha))
  obtain ⟨x, hxC, hxoutside⟩ := hU C hC
  have hxT : x ∈ T := (hsub x hxC).resolve_left (Finset.mem_compl.mp hxoutside)
  have hother (a) (ha : a ∈ C) (hxa : x ≠ a) : a ∈ U ∧ G.Adj x a := by
    have hxa' := hC.1.1 hxC ha hxa
    exact ⟨(hsub a ha).resolve_right (fun haT => hT hxT haT hxa hxa'), hxa'⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hC.2
  have hex : ∃ y ∈ C, x ≠ y := by
    by_cases hxa : x = a
    · exact ⟨b, hb, by simpa [hxa] using hab⟩
    · exact ⟨a, ha, hxa⟩
  obtain ⟨y, hyC, hxy⟩ := hex
  obtain ⟨hyU, hxy'⟩ := hother y hyC hxy
  obtain ⟨z, hzx, hzy⟩ := (hsafe x hxT).2 y hyU hxy'
  apply cannot_extend hC z
  intro w hw
  by_cases hxw : x = w
  · simpa [← hxw] using hzx
  by_cases hyw : y = w
  · simpa [← hyw] using hzy
  exact False.elim ((hsafe x hxT).1 ⟨hyU, hxy'⟩ (hother w hw hxw) hyw (hC.1.1 hyC hw hyw))

/-- An open neighborhood cannot contain a maximal clique, since its center would extend it. -/
theorem neighborhood_compl_transversal (v : V) [DecidableRel G.Adj] :
    G.IsCliqueTransversal (G.neighborFinset v)ᶜ := by
  classical
  intro C hC
  by_contra! hmiss
  apply cannot_extend hC v
  intro a ha
  exact (G.mem_neighborFinset v a).mp (Finset.notMem_compl.mp (hmiss a ha))



end Erdos151.NeighborhoodExtension

/- # A dense link in a graph with at least as many triangles as edges -/

namespace Erdos151.DenseLink

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Common neighbors of an edge biject with triangles containing that edge. -/
theorem common_neighbors_count {v u : V} (hvu : G.Adj v u) :
    ((G.neighborFinset v).filter (G.Adj u)).card =
      ((G.cliqueFinset 3).filter fun t => v ∈ t ∧ u ∈ t).card := by
  classical
  refine Finset.card_bij (fun x _ => {v, u, x}) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ?_, by simp⟩
    exact is3Clique_triple_iff.mpr ⟨hvu, (G.mem_neighborFinset v x).mp hx₁, hx₂⟩
  · intro a ha b _ heq
    obtain ⟨hva, hua⟩ := Finset.mem_filter.mp ha
    have h₁ := ((G.mem_neighborFinset v a).mp hva).ne.symm
    have h₂ := hua.ne.symm
    have hab : a ∈ ({v, u, b} : Finset V) := heq ▸ (by simp)
    simpa [h₁, h₂] using hab
  · intro t ht
    obtain ⟨ht, hvt, hut⟩ := Finset.mem_filter.mp ht
    have htc := mem_cliqueFinset_iff.mp ht
    have hsub : ({v,u} : Finset V) ⊆ t :=
      Finset.insert_subset_iff.mpr ⟨hvt, Finset.singleton_subset_iff.mpr hut⟩
    have hsize : (t \ {v,u}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, htc.2]
      simp [hvu.ne]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsize
    have hxt : x ∈ t \ {v,u} := by rw [hx]; simp
    obtain ⟨hxt, hxn⟩ := Finset.mem_sdiff.mp hxt
    have hxv : v ≠ x := by rintro rfl; exact hxn (by simp)
    have hxu : u ≠ x := by rintro rfl; exact hxn (by simp)
    refine ⟨x, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v x).mpr
      (htc.1 hvt hxt hxv), htc.1 hut hxt hxu⟩, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr
        ⟨hvt, Finset.insert_subset_iff.mpr ⟨hut, Finset.singleton_subset_iff.mpr hxt⟩⟩
    · rw [htc.2]
      simp [hvu.ne, hxv, hxu]

/-- For fixed center `v`, each triangle through the center has two other corners. -/
theorem link_count (v : V) :
    (∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card) =
      2 * ((G.cliqueFinset 3).filter fun t => v ∈ t).card := by
  classical
  let Ts := (G.cliqueFinset 3).filter fun t => v ∈ t
  calc
    _ = ∑ u ∈ G.neighborFinset v, (Ts.filter fun t => u ∈ t).card := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [common_neighbors_count G ((G.mem_neighborFinset v u).mp hu)]
      simp [Ts, Finset.filter_filter]
    _ = ∑ t ∈ Ts, ((G.neighborFinset v).filter fun u => u ∈ t).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ = ∑ _t ∈ Ts, 2 := by
      apply Finset.sum_congr rfl
      intro t ht
      obtain ⟨ht, hvt⟩ := Finset.mem_filter.mp ht
      have htc := mem_cliqueFinset_iff.mp ht
      have eqf : (G.neighborFinset v).filter (fun u => u ∈ t) = t.erase v := by
        ext x
        simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_erase]
        exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩, fun h => ⟨htc.1 hvt h.2 h.1.symm, h.2⟩⟩
      rw [eqf, Finset.card_erase_of_mem hvt, htc.2]
    _ = _ := by simp [Ts, Nat.mul_comm]


/-- Across all centers, the two orientations of every triangle are counted at each of
its three vertices. -/
theorem sum_link_count :
    (∑ v, ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card) =
      6 * (G.cliqueFinset 3).card := by
  classical
  simp_rw [link_count]
  have htranspose : (∑ v : V, ((G.cliqueFinset 3).filter fun t => v ∈ t).card) =
      ∑ t ∈ G.cliqueFinset 3, (Finset.univ.filter fun v => v ∈ t).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [← Finset.mul_sum, htranspose]
  have hc : (∑ t ∈ G.cliqueFinset 3, (Finset.univ.filter fun v => v ∈ t).card)
      = ∑ _t ∈ G.cliqueFinset 3, 3 := by
    apply Finset.sum_congr rfl
    intro t ht
    have eqf : Finset.univ.filter (fun v => v ∈ t) = t := by ext; simp
    rw [eqf, (mem_cliqueFinset_iff.mp ht).2]
  rw [hc]
  simp [Nat.mul_comm]
  omega

/-- Some positive-degree vertex has at least three internal adjacency incidences per
neighbor, even when the core is represented as a spanning subgraph with isolated vertices. -/
theorem exists_dense_link (hE : ∃ x y, G.Adj x y)
    (hD : Nat.card G.edgeSet ≤ Nat.card (G.cliqueSet 3)) :
    ∃ v, 0 < G.degree v ∧ 3 * G.degree v ≤
      ∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card := by
  classical
  have hcount : G.edgeFinset.card ≤ (G.cliqueFinset 3).card := by
    rw [← G.coe_edgeFinset, ← G.coe_cliqueFinset 3] at hD
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hD
  by_contra! hn
  have weak (v : V) : (∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card)
      ≤ 3 * G.degree v := by
    by_cases h : 0 < G.degree v
    · exact (hn v h).le
    · have he : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h)
      simp [he]
  obtain ⟨x, y, hxy⟩ := hE
  have hx : 0 < G.degree x := Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩
  have hlt := Finset.sum_lt_sum (fun v (_ : v ∈ Finset.univ) => weak v)
    ⟨x, Finset.mem_univ x, hn x hx⟩
  rw [sum_link_count, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges] at hlt
  omega


end Erdos151.DenseLink

/- # Counting the vertices blocked from extending a neighborhood -/

namespace Erdos151.NeighborhoodIncidence

open SimpleGraph
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- An edge contained in no triangle. -/
def Lone (x y : V) : Prop := G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

theorem lone_symm {x y : V} : Lone G x y ↔ Lone G y x := by
  constructor <;> rintro ⟨h, hn⟩ <;> refine ⟨h.symm, ?_⟩ <;>
    rintro ⟨z, h₁, h₂⟩ <;> exact hn ⟨z, h₂, h₁⟩

/-- For an unsafe outsider, count crossing edges once and lone crossing edges twice.
Every unsafe outsider contributes at least two. The hypothesis unfolds `SafeToAdd`
from `NeighborhoodExtension` and makes this counting lemma independently usable. -/
theorem unsafe_weight (S : Finset V) (x : V)
    (hx : ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)) :
    2 ≤ (S.filter (G.Adj x)).card + (S.filter (Lone G x)).card := by
  by_cases h : ∃ a ∈ S, Lone G x a
  · obtain ⟨a, ha, hl⟩ := h
    have h₁ : 0 < (S.filter (G.Adj x)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hl.1⟩⟩
    have h₂ : 0 < (S.filter (Lone G x)).card :=
      Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hl⟩⟩
    omega
  · by_contra! hlt
    apply hx
    constructor
    · intro a ha b hb hab _
      have hc : (S.filter (G.Adj x)).card ≤ 1 := by omega
      exact hab (Finset.card_le_one_iff.mp hc (Finset.mem_filter.mpr ha) (Finset.mem_filter.mpr hb))
    · intro a ha hadj
      by_contra hnone
      exact h ⟨a, ha, hadj, hnone⟩

private theorem transpose_card {A B : Type*} (X : Finset A) (S : Finset B) (r : A → B → Prop) :
    (∑ x ∈ X, (S.filter (r x)).card) = ∑ u ∈ S, (X.filter fun x => r x u).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- The incidence inequality used by the order-41 argument. `X` is the full set of
outsiders and `B` any subset rejected by the individual safety test. Both sums on the
right are over the original neighborhood and can be bounded by vertex degrees. -/
theorem bad_incidence_bound (S X B : Finset V) (hBX : B ⊆ X)
    (hbad : ∀ x ∈ B, ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a)) :
    2 * B.card ≤ (∑ u ∈ S, (X.filter (G.Adj u)).card) +
      ∑ u ∈ S, (X.filter (Lone G u)).card := by
  calc
    2 * B.card = ∑ _x ∈ B, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ B, ((S.filter (G.Adj x)).card + (S.filter (Lone G x)).card) :=
      Finset.sum_le_sum fun x hx => unsafe_weight G S x (hbad x hx)
    _ ≤ ∑ x ∈ X, ((S.filter (G.Adj x)).card + (S.filter (Lone G x)).card) :=
      Finset.sum_le_sum_of_subset_of_nonneg hBX (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      rw [Finset.sum_add_distrib, transpose_card X S G.Adj, transpose_card X S (Lone G)]
      congr 1
      · apply Finset.sum_congr rfl
        intro u _
        congr 1
        exact Finset.filter_congr fun x _ => G.adj_comm x u
      · apply Finset.sum_congr rfl
        intro u _
        congr 1
        exact Finset.filter_congr fun _ _ => lone_symm G

/-- For each neighbor `u` of the selected center `v`, its edges into the outsider set
and its core edges in the link have distinct endpoints, and the center costs one more.
A lone outsider edge cannot belong to a core in which every edge lies in a triangle. -/
theorem local_capacity [Fintype V] (C : SimpleGraph V) (hCG : C ≤ G)
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b)
    (v u : V) (S X : Finset V) (huv : G.Adj u v) (hvS : v ∉ S) (hvX : v ∉ X)
    (hSX : Disjoint S X) :
    (X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card + 1 ≤ G.degree u ∧
    (X.filter (Lone G u)).card + C.degree u ≤ G.degree u := by
  classical
  let A := X.filter (G.Adj u)
  let B := S.filter (C.Adj u)
  have dAB : Disjoint A B := hSX.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hvAB : v ∉ A ∪ B := by
    intro hv
    rcases Finset.mem_union.mp hv with ha | hb
    · exact hvX (Finset.mem_filter.mp ha).1
    · exact hvS (Finset.mem_filter.mp hb).1
  have hsub : insert v (A ∪ B) ⊆ G.neighborFinset u := by
    intro a ha
    apply (G.mem_neighborFinset u a).mpr
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact huv
    · rcases Finset.mem_union.mp ha with ha | hb
      · exact (Finset.mem_filter.mp ha).2
      · exact hCG (Finset.mem_filter.mp hb).2
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hvAB, Finset.card_union_of_disjoint dAB] at hcount
  refine ⟨hcount, ?_⟩
  let L := X.filter (Lone G u)
  have dLC : Disjoint L (C.neighborFinset u) := by
    apply Finset.disjoint_left.mpr
    intro a ha hca
    obtain ⟨z, hzu, hza⟩ := htri ((C.mem_neighborFinset u a).mp hca)
    exact (Finset.mem_filter.mp ha).2.2 ⟨z, hCG hzu, hCG hza⟩
  have hLC : L ∪ C.neighborFinset u ⊆ G.neighborFinset u := by
    intro a ha
    apply (G.mem_neighborFinset u a).mpr
    rcases Finset.mem_union.mp ha with hl | hc
    · exact (Finset.mem_filter.mp hl).2.1
    · exact hCG ((C.mem_neighborFinset u a).mp hc)
  have hlcount := Finset.card_le_card hLC
  rw [Finset.card_union_of_disjoint dLC] at hlcount
  exact hlcount

/-- Internal adjacency incidences are twice the number of edges induced on a set. -/
theorem internal_count [Fintype V] (S : Finset V) :
    (∑ u ∈ S, (S.filter (G.Adj u)).card) = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  classical
  have hl (u : S) :
      (G.induce (S : Set V)).degree u = (S.filter (G.Adj (u : V))).card := by
    change ((G.induce (S : Set V)).neighborFinset u).card = _
    apply Finset.card_bij (fun (x : S) _ => (x : V))
    · intro x hx
      exact Finset.mem_filter.mpr ⟨x.property, ((G.induce (S : Set V)).mem_neighborFinset u x).mp hx⟩
    · intros; apply Subtype.ext; assumption
    · intro x hx
      obtain ⟨hxS, hux⟩ := Finset.mem_filter.mp hx
      exact ⟨⟨x, hxS⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hux, rfl⟩
  have h := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
  simp_rw [hl] at h
  rw [← Finset.sum_attach S (fun u => (S.filter (G.Adj u)).card)]
  simpa using h

/-- A dense eight- or nine-vertex link in a core of minimum degree eight has enough
individually safe outsiders at order at least 37, if the ambient degrees are at most nine. -/
theorem many_good_outsiders [Fintype V] (C : SimpleGraph V) (hCG : C ≤ G)
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b)
    (v : V) (S X B : Finset V) (hS : ∀ u ∈ S, G.Adj u v)
    (hvS : v ∉ S) (hvX : v ∉ X) (hSX : Disjoint S X) (hBX : B ⊆ X)
    (hbad : ∀ x ∈ B, ¬ (G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
      ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a))
    (hdeg : ∀ u ∈ S, 8 ≤ C.degree u ∧ G.degree u ≤ 9)
    (hdensity : 3 * S.card ≤ ∑ u ∈ S, (S.filter (C.Adj u)).card)
    (horder : 37 ≤ X.card + S.card + 1) (hsize : S.card = 8 ∨ S.card = 9) :
    (S.card = 8 ∧ 4 ≤ (X \ B).card) ∨ (S.card = 9 ∧ 1 ≤ (X \ B).card) := by
  classical
  have hcap (u : V) (hu : u ∈ S) :=
    local_capacity G C hCG htri v u S X (hS u hu) hvS hvX hSX
  have hcross : (∑ u ∈ S, (X.filter (G.Adj u)).card) +
      (∑ u ∈ S, (S.filter (C.Adj u)).card) ≤ 8 * S.card := by
    calc
      _ = ∑ u ∈ S, ((X.filter (G.Adj u)).card + (S.filter (C.Adj u)).card) :=
        Finset.sum_add_distrib.symm
      _ ≤ ∑ _u ∈ S, 8 := Finset.sum_le_sum fun u hu => by
        have := (hcap u hu).1
        have := (hdeg u hu).2
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hlone : (∑ u ∈ S, (X.filter (Lone G u)).card) ≤ S.card := by
    calc
      _ ≤ ∑ _u ∈ S, 1 := Finset.sum_le_sum fun u hu => by
        have := (hcap u hu).2
        obtain ⟨_, _⟩ := hdeg u hu
        omega
      _ = _ := by simp
  have hbadcount := bad_incidence_bound G S X B hBX hbad
  have heven := internal_count C S
  rw [Finset.card_sdiff_of_subset hBX]
  rcases hsize with h | h
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr ⟨h, by omega⟩


end Erdos151.NeighborhoodIncidence

/- # A degree-sensitive lower bound for safe outsiders of a Ramsey core link

For a suitable positive-degree vertex with core degree `d`, write `g` for the number of
safe outsiders and `D` for the maximum ambient degree. The bound is
`2g ≥ 2n − 2 − 2(D−1)d + d² + m`, where `m` counts crossing edges from the link
to safe outsiders. The main theorem uses addition in ℕ to avoid subtraction.
-/

namespace Erdos151.WeightedNeighborhood

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (C : SimpleGraph V)

/-- Each neighbor's degree is counted once per edge arriving there. -/
theorem sum_neighbor_degrees :
    (∑ v, ∑ u ∈ C.neighborFinset v, C.degree u) = ∑ v, C.degree v * C.degree v := by
  classical
  have hN (v : V) : C.neighborFinset v = Finset.univ.filter (C.Adj v) := by ext; simp
  calc
    _ = ∑ u, ∑ v : V, if C.Adj v u then C.degree u else 0 := by
      simp_rw [hN, Finset.sum_filter]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      calc
        _ = ∑ v : V, if C.Adj u v then C.degree u else 0 := by
          apply Finset.sum_congr rfl
          intro v _
          rw [C.adj_comm v u]
        _ = ∑ _v ∈ C.neighborFinset u, C.degree u := by rw [hN, Finset.sum_filter]
        _ = _ := by simp

/-- Averaging the triangle incidence and neighbor-degree identities jointly gives a
center where the sum of the two link statistics pays for `3d+d²`. -/
theorem exists_weighted_link (hE : ∃ x y, C.Adj x y)
    (hD : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3)) :
    ∃ v, 0 < C.degree v ∧ 3 * C.degree v + C.degree v * C.degree v ≤
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
        ∑ u ∈ C.neighborFinset v, C.degree u := by
  classical
  have hcount : C.edgeFinset.card ≤ (C.cliqueFinset 3).card := by
    rw [← C.coe_edgeFinset, ← C.coe_cliqueFinset 3] at hD
    simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hD
  by_contra! hn
  have weak (v : V) :
      (∑ u ∈ C.neighborFinset v, ((C.neighborFinset v).filter (C.Adj u)).card) +
        (∑ u ∈ C.neighborFinset v, C.degree u) ≤ 3 * C.degree v + C.degree v * C.degree v := by
    by_cases hv : 0 < C.degree v
    · exact (hn v hv).le
    · have he : C.neighborFinset v = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hv)
      simp [he]
  obtain ⟨x, y, hxy⟩ := hE
  have hx : 0 < C.degree x := Finset.card_pos.mpr ⟨y, (C.mem_neighborFinset x y).mpr hxy⟩
  have hlt := Finset.sum_lt_sum (fun v (_ : v ∈ Finset.univ) => weak v)
    ⟨x, Finset.mem_univ x, hn x hx⟩
  simp only [Finset.sum_add_distrib, DenseLink.sum_link_count, sum_neighbor_degrees,
    ← Finset.mul_sum, C.sum_degrees_eq_twice_card_edges] at hlt
  omega

variable (G : SimpleGraph V)

/-- A graph with maximum degree `D` and a nonempty core with at least as many triangles
as edges contains a core link whose safe outsiders satisfy the degree-sensitive bound.
Here every core edge lies in a triangle. The proof charges each triangle obstruction
two crossing edges and each lone-edge obstruction an extra unit of non-core degree. -/
theorem safe_outsider_bound_on_core (D : ℕ) (hmax : ∀ u, 0 < C.degree u → G.degree u ≤ D) (hCG : C ≤ G)
    (hedge : ∃ x y, C.Adj x y) (hdensity : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) :
    ∃ (v : V) (A : Finset V), 0 < C.degree v ∧ A ⊆ (insert v (C.neighborFinset v))ᶜ ∧
      (∀ x ∈ A, G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
        ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) ∧
      2 * Fintype.card V + C.degree v * C.degree v + 2 * C.degree v +
        (∑ u ∈ C.neighborFinset v, (A.filter (G.Adj u)).card) ≤
        2 * A.card + 2 * (D * C.degree v) + 2 := by
  classical
  obtain ⟨v, hv, hvdense⟩ := exists_weighted_link C hedge hdensity
  let S := C.neighborFinset v
  let X := (insert v S)ᶜ
  let safe (x : V) := G.IsIndepSet {a | a ∈ S ∧ G.Adj x a} ∧
    ∀ a ∈ S, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a
  let B := X.filter fun x => ¬ safe x
  let A := X \ B
  have hvS : v ∉ S := C.notMem_neighborFinset_self v
  have hvX : v ∉ X := by simp [X]
  have hSX : Disjoint S X := by
    apply Finset.disjoint_left.mpr
    exact fun u hu hx => (Finset.mem_compl.mp hx) (Finset.mem_insert_of_mem hu)
  have hBX : B ⊆ X := Finset.filter_subset _ _
  have hbad := NeighborhoodIncidence.bad_incidence_bound G S B B (fun _ h => h)
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  have hpart : (∑ u ∈ S, (B.filter (G.Adj u)).card) + (∑ u ∈ S, (A.filter (G.Adj u)).card) =
      ∑ u ∈ S, (X.filter (G.Adj u)).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    have hdis : Disjoint (B.filter (G.Adj u)) (A.filter (G.Adj u)) :=
      Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have heq : B ∪ A = X := Finset.union_sdiff_of_subset hBX
    rw [← Finset.card_union_of_disjoint hdis, ← Finset.filter_union, heq]
  have hmono : (∑ u ∈ S, (B.filter (NeighborhoodIncidence.Lone G u)).card) ≤
      ∑ u ∈ S, (X.filter (NeighborhoodIncidence.Lone G u)).card :=
    Finset.sum_le_sum fun u _ => Finset.card_le_card (Finset.filter_subset_filter _ hBX)
  have hcap (u : V) (hu : u ∈ S) :=
    NeighborhoodIncidence.local_capacity G C hCG htri v u S X
      (hCG ((C.mem_neighborFinset v u).mp hu).symm) hvS hvX hSX
  have degree (u : V) (hu : u ∈ S) := hmax u
    ((C.degree_pos_iff_exists_adj u).mpr ⟨v,((C.mem_neighborFinset v u).mp hu).symm⟩)
  have hcross : (∑ u ∈ S, (X.filter (G.Adj u)).card) +
      (∑ u ∈ S, (S.filter (C.Adj u)).card) + S.card ≤ D * S.card := by
    have hs := Finset.sum_le_sum (s := S) (fun u hu => (hcap u hu).1.trans (degree u hu))
    simpa [Finset.sum_add_distrib, Nat.mul_comm] using hs
  have hlone : (∑ u ∈ S, (X.filter (NeighborhoodIncidence.Lone G u)).card) +
      (∑ u ∈ S, C.degree u) ≤ D * S.card := by
    have hs := Finset.sum_le_sum (s := S) (fun u hu => (hcap u hu).2.trans (degree u hu))
    simpa [Finset.sum_add_distrib, Nat.mul_comm] using hs
  refine ⟨v, A, hv, Finset.sdiff_subset, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxX, hxB⟩ := Finset.mem_sdiff.mp hx
    by_contra h
    exact hxB (Finset.mem_filter.mpr ⟨hxX, h⟩)
  · have hA : A.card = X.card - B.card := Finset.card_sdiff_of_subset hBX
    have hcardB := Finset.card_le_card hBX
    have hX : X.card + (S.card + 1) = Fintype.card V := by
      change (insert v S)ᶜ.card + (S.card + 1) = _
      rw [← Finset.card_insert_of_notMem hvS, Finset.card_compl_add_card]
    change 3 * S.card + S.card * S.card ≤
      (∑ u ∈ S, (S.filter (C.Adj u)).card) + ∑ u ∈ S, C.degree u at hvdense
    change 2 * Fintype.card V + S.card * S.card + 2 * S.card +
      (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤
      2 * A.card + 2 * (D * S.card) + 2
    omega

theorem safe_outsider_bound (D : ℕ) (hmax : ∀ u, G.degree u ≤ D) (hCG : C ≤ G)
    (hedge : ∃ x y, C.Adj x y) (hdensity : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) :
    ∃ (v : V) (A : Finset V), 0 < C.degree v ∧ A ⊆ (insert v (C.neighborFinset v))ᶜ ∧
      (∀ x ∈ A, G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
        ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) ∧
      2 * Fintype.card V + C.degree v * C.degree v + 2 * C.degree v +
        (∑ u ∈ C.neighborFinset v, (A.filter (G.Adj u)).card) ≤
        2 * A.card + 2 * (D * C.degree v) + 2 :=
  safe_outsider_bound_on_core C G D (fun u _ => hmax u) hCG hedge hdensity htri


/-- Specializing to maximum degree eight, the selected core link has exactly eight
vertices. There are at least `n−25` safe outsiders, so one can be appended at order 26. -/
theorem exists_nine_of_degree_eight (horder : 26 ≤ Fintype.card V)
    (hmax : ∀ u, G.degree u ≤ 8) (hCG : C ≤ G)
    (hedge : ∃ x y, C.Adj x y) (hdensity : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (hmin : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) :
    ∃ (v : V) (T : Finset V), Disjoint (C.neighborFinset v) T ∧
      G.IsIndepSet (T : Set V) ∧
      (∀ x ∈ T, G.IsIndepSet {a | a ∈ C.neighborFinset v ∧ G.Adj x a} ∧
        ∀ a ∈ C.neighborFinset v, G.Adj x a → ∃ z, G.Adj z x ∧ G.Adj z a) ∧
      9 ≤ (C.neighborFinset v).card + T.card := by
  classical
  obtain ⟨v, A, hv, hout, hsafe, hcount⟩ :=
    safe_outsider_bound C G 8 hmax hCG hedge hdensity htri
  have hdeg := le_antisymm ((SimpleGraph.degree_le_of_le (v := v) hCG).trans (hmax v)) (hmin v hv)
  rw [hdeg] at hcount
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hsub : ({x} : Finset V) ⊆ A := Finset.singleton_subset_iff.mpr hx
  refine ⟨v, {x}, ?_, ?_, fun z hz => hsafe z (hsub hz), ?_⟩
  · apply Finset.disjoint_left.mpr
    intro z hz hzx
    exact (Finset.mem_compl.mp (hout (hsub hzx))) (Finset.mem_insert_of_mem hz)
  · rw [← SimpleGraph.isClique_compl, Finset.coe_singleton]
    exact SimpleGraph.isClique_singleton x
  · rw [C.card_neighborFinset_eq_degree, hdeg, Finset.card_singleton]


end Erdos151.WeightedNeighborhood

/- From a weighted core neighborhood to a nine-vertex free set. -/

namespace Erdos151Research

open SimpleGraph CoreDensity Erdos151.NeighborhoodExtension

open scoped Classical

theorem bound_of_large_degree {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (large : Erdos151.H n ≤ G.degree v) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  calc
    G.cliqueTransversalNumber ≤ ((G.neighborFinset v)ᶜ).card :=
      csInf_le' ⟨_,neighborhood_compl_transversal v,rfl⟩
    _ ≤ n - Erdos151.H n := by
      rw [Finset.card_compl, Fintype.card_fin]
      exact Nat.sub_le_sub_left large n

theorem bound_at_most_eight {n : ℕ} (hk : Erdos151.H n ≤ 8)
    (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  by_cases arrow : Arrow G
  · obtain ⟨C,hCG,hmin⟩ := exists_minimal_core G arrow
    obtain ⟨v,w,adj⟩ := exists_edge_of_arrow hmin.1
    have d := minimal_core_degree C (CliqueFree.anti hCG hK) hmin adj
    exact bound_of_large_degree G v (hk.trans (d.trans (C.degree_le_of_le hCG)))
  · obtain ⟨c,hc⟩ : ∃ c, GoodColoring G c := Classical.not_not.mp arrow
    exact bound_of_good_coloring n G c hc

theorem bound_of_core_extension {n : ℕ} (G C : SimpleGraph (Fin n)) (hCG : C ≤ G)
    (v : Fin n) (T : Finset (Fin n)) (disj : Disjoint (C.neighborFinset v) T)
    (ind : G.IsIndepSet (T : Set (Fin n)))
    (safe : ∀ x ∈ T, SafeToAdd (G := G) (C.neighborFinset v) x)
    (size : Erdos151.H n ≤ (C.neighborFinset v).card + T.card) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  have hcore : G.IsCliqueTransversal (C.neighborFinset v)ᶜ := by
    intro Q hQ
    obtain ⟨a,ha,hout⟩ := neighborhood_compl_transversal (G := G) v Q hQ
    refine ⟨a,ha,Finset.mem_compl.mpr (fun hin => (Finset.mem_compl.mp hout) ?_)⟩
    exact (G.mem_neighborFinset v a).mpr (hCG ((C.mem_neighborFinset v a).mp hin))
  have transv := safe_independent_union hcore ind safe
  calc
    G.cliqueTransversalNumber ≤ ((C.neighborFinset v ∪ T)ᶜ).card := csInf_le' ⟨_,transv,rfl⟩
    _ ≤ n - Erdos151.H n := by
      rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint disj]
      exact Nat.sub_le_sub_left size n

/-- Reduce a numerical threshold to its sparse minimal Ramsey-core case. -/
theorem bound_of_core_case {n k : ℕ} (hk : Erdos151.H n ≤ k)
    (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4)
    (core_case : (∀ v, G.degree v < k) → ∀ C : SimpleGraph (Fin n), C ≤ G →
      (∃ x y, C.Adj x y) → Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3) →
      (∀ u, 0 < C.degree u → 8 ≤ C.degree u) →
      (∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) →
      ∃ (v : Fin n) (T : Finset (Fin n)), Disjoint (C.neighborFinset v) T ∧
        G.IsIndepSet (T : Set _) ∧ (∀ x ∈ T, SafeToAdd (G := G) (C.neighborFinset v) x) ∧
        k ≤ (C.neighborFinset v).card + T.card) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  by_cases small : ∀ v, G.degree v < k
  · by_cases arrow : Arrow G
    · obtain ⟨C, hCG, hmin⟩ := exists_minimal_core G arrow
      have degree (u : Fin n) (hu : 0 < C.degree u) : 8 ≤ C.degree u := by
        obtain ⟨a, hca⟩ := (C.degree_pos_iff_exists_adj u).mp hu
        exact minimal_core_degree C (CliqueFree.anti hCG hK) hmin hca
      obtain ⟨v,T,disj,ind,safe,size⟩ := core_case small C hCG (exists_edge_of_arrow hmin.1)
        (minimal_core_density C hmin) degree (core_edge_has_common_neighbor hmin)
      exact bound_of_core_extension G C hCG v T disj ind safe (hk.trans size)
    · obtain ⟨c,hc⟩ : ∃ c, GoodColoring G c := Classical.not_not.mp arrow
      exact bound_of_good_coloring n G c hc
  · push Not at small
    obtain ⟨v,hv⟩ := small
    exact bound_of_large_degree G v (hk.trans hv)

theorem bound_at_most_nine {n : ℕ} (hn : 26 ≤ n) (hk : Erdos151.H n ≤ 9)
    (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  apply bound_of_core_case hk G hK
  intro small C hCG hedge hdensity hmin htri
  exact Erdos151.WeightedNeighborhood.exists_nine_of_degree_eight C G (by simpa using hn)
    (fun u => Nat.le_of_lt_succ (small u)) hCG hedge hdensity hmin htri


end Erdos151Research

/- An independent-set certificate shared by Ramsey witnesses of different orders. -/

namespace Erdos151Research.RamseyCertificate

/-- Branch on whether an independent set contains the first candidate. -/
def bounded {V : Type*} (adj : V → V → Bool) : ℕ → ℕ → List V → Bool
  | 0, cap, xs => decide (xs.length ≤ cap)
  | fuel + 1, cap, xs =>
    if xs.length ≤ cap then true else
      match cap, xs with
      | k + 1, a :: tail =>
        bounded adj fuel (k + 1) tail && bounded adj fuel k (tail.filter fun b => !adj a b)
      | _, _ => false

theorem bounded_sound {V : Type*} [DecidableEq V] (adj : V → V → Bool)
    (fuel cap : ℕ) (xs : List V) (s : Finset V) (checked : bounded adj fuel cap xs = true)
    (mem : ∀ x ∈ s, x ∈ xs) (ind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = false) :
    s.card ≤ cap := by
  have size_bound {t : Finset V} {ys : List V} (incl : ∀ x ∈ t, x ∈ ys) : t.card ≤ ys.length := by
    refine (Finset.card_le_card (show t ⊆ ys.toFinset from ?_)).trans ys.toFinset_card_le
    exact fun x hx => List.mem_toFinset.mpr (incl x hx)
  induction fuel generalizing cap xs s with
  | zero => exact (size_bound mem).trans (by simpa [bounded] using checked)
  | succ fuel ih =>
    by_cases short : xs.length ≤ cap
    · exact (size_bound mem).trans short
    cases xs with
    | nil => simp at short
    | cons a tail =>
      cases cap with
      | zero => simp [bounded] at checked
      | succ k =>
        have both : bounded adj fuel (k+1) tail = true ∧
            bounded adj fuel k (tail.filter fun b => !adj a b) = true := by
          have long : ¬ tail.length ≤ k := by simpa using short
          simpa [bounded, long] using checked
        by_cases ha : a ∈ s
        · have hsmall : (s.erase a).card ≤ k := by
            apply ih k _ (s.erase a) both.2
            · intro x hx
              obtain ⟨hxa, hs⟩ := Finset.mem_erase.mp hx
              apply List.mem_filter.mpr
              exact ⟨(List.mem_cons.mp (mem x hs)).resolve_left hxa, by simp [ind a ha x hs hxa.symm]⟩
            · intro x hx y hy hxy
              exact ind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
          have := Finset.card_erase_add_one ha
          omega
        · apply ih (k+1) tail s both.1 _ ind
          intro x hx
          exact (List.mem_cons.mp (mem x hx)).resolve_left (fun he => ha (he ▸ hx))

end Erdos151Research.RamseyCertificate

/- The finite threshold from a 25-vertex circulant and restriction. -/

namespace Erdos151Research.SmallThresholds

open SimpleGraph RamseyCertificate

theorem upper_of_cyclic {m cap : ℕ} [NeZero m] (p : Fin m → Bool)
    (flip : ∀ x, p (-x) = p x) (zero : p 0 = false)
    (tri : ∀ x y, p x = true → p y = true → p (x-y) = false)
    (checked : bounded (fun a b => p (a-b)) m cap (List.finRange m) = true)
    {n : ℕ} (hn : n ≤ m) : Erdos151.H n ≤ cap := by
  let e := Fin.castLEEmb hn
  let L : SimpleGraph (Fin n) :=
    { Adj := fun a b => p (e a - e b) = true
      symm := ⟨by intro a b h; rwa [← neg_sub (e a) (e b), flip]⟩
      loopless := ⟨by intro a; simp [zero]⟩ }
  have free : L.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,-⟩ := is3Clique_iff.mp ht
    have contradiction := tri (e a-e c) (e a-e b) ac ab
    have cancel : (e a-e c)-(e a-e b) = e b-e c := by abel
    rw [cancel] at contradiction
    exact Bool.noConfusion (contradiction.symm.trans bc)
  obtain ⟨s,hs⟩ := Erdos151Research.ThresholdNine.independent_at_threshold n L free
  have bound : (s.map e).card ≤ cap := by
    apply bounded_sound _ m cap (List.finRange m) _ checked
    · intro x _; exact List.mem_finRange x
    · intro x hx y hy hxy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
      exact Bool.eq_false_iff.mpr (hs.isIndepSet ha hb (fun he => hxy (congrArg e he)))
  simpa only [Finset.card_map, hs.card_eq] using bound

private def p25 (x : Fin 25) := [1,3,8,17,22,24].contains x.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem at_most_eight {n : ℕ} (hn : n ≤ 25) : Erdos151.H n ≤ 8 := by
  exact upper_of_cyclic p25 (by decide) (by decide) (by decide) (by decide +kernel) hn


end Erdos151Research.SmallThresholds

/-
This extends @princek0's proof of R2.H1 on Left to Solve to `H(n) = 10`,
using its minimal Ramsey core, weighted outsider bound and circulant certificate checker.
-/

namespace Erdos151Research.ThresholdTen

open SimpleGraph
open scoped Classical

-- If four eligible vertices were pairwise adjacent, they would form a forbidden clique.
private theorem nonadjacent_pair {n : ℕ} (G : SimpleGraph (Fin n))
    (hK : G.CliqueFree 4) (A : Finset (Fin n)) (hA : 4 ≤ A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra! h
  obtain ⟨Q, hQA, hQcard⟩ := Finset.exists_subset_card_eq hA
  exact hK Q ⟨fun x hx y hy hxy => h x (hQA hx) y (hQA hy) hxy, hQcard⟩

theorem bound_at_most_ten_of_order_ge_37 {n : ℕ} (hn : 37 ≤ n)
    (hk : Erdos151.H n ≤ 10) (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  apply Erdos151Research.bound_of_core_case hk G hK
  intro small C hCG hedge hdensity hmin htri
  obtain ⟨v, A, hv, hout, hsafe, hcount⟩ :=
    Erdos151.WeightedNeighborhood.safe_outsider_bound C G 9
      (fun u => Nat.le_of_lt_succ (small u)) hCG hedge hdensity htri
  have hdegreeMin := hmin v hv
  have hdegreeMax : C.degree v ≤ 9 :=
    (C.degree_le_of_le (v := v) hCG).trans (Nat.le_of_lt_succ (small v))
  rw [Fintype.card_fin] at hcount
  have finish (T : Finset (Fin n)) (hTA : T ⊆ A) (hind : G.IsIndepSet (T : Set (Fin n)))
      (hsize : 10 ≤ C.degree v + T.card) :
      Disjoint (C.neighborFinset v) T ∧ G.IsIndepSet (T : Set (Fin n)) ∧
      (∀ x ∈ T, Erdos151.NeighborhoodExtension.SafeToAdd (G := G) (C.neighborFinset v) x) ∧
      10 ≤ (C.neighborFinset v).card + T.card := by
    refine ⟨Finset.disjoint_left.mpr ?_, hind, fun x hx => hsafe x (hTA hx), ?_⟩
    · intro x hx hxT
      let _ : DecidableEq (Fin n) := Classical.decEq _
      exact (Finset.mem_compl.mp (hout (hTA hxT))) (Finset.mem_insert_of_mem hx)
    · simpa only [C.card_neighborFinset_eq_degree] using hsize
  have hdegree : C.degree v = 8 ∨ C.degree v = 9 := by omega
  rcases hdegree with hd | hd
  · rw [hd] at hcount
    obtain ⟨x, hx, y, hy, hxy, hnxy⟩ := nonadjacent_pair G hK A (by omega)
    refine ⟨v, {x, y}, finish {x, y} ?_ ?_ ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩
    · rw [← SimpleGraph.isClique_compl, Finset.coe_pair, SimpleGraph.isClique_pair]
      exact fun _ => ⟨hxy, hnxy⟩
    · rw [hd, Finset.card_pair hxy]
  · rw [hd] at hcount
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    refine ⟨v, {x}, finish {x} (Finset.singleton_subset_iff.mpr hx) ?_ ?_⟩
    · rw [← SimpleGraph.isClique_compl, Finset.coe_singleton]
      exact SimpleGraph.isClique_singleton x
    · rw [hd, Finset.card_singleton]

private def step36 (x : Fin 36) : Bool := [1, 3, 8, 13, 18, 23, 28, 33, 35].contains x.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem at_most_nine_of_order_le_36 {n : ℕ} (hn : n ≤ 36) : Erdos151.H n ≤ 9 := by
  exact Erdos151Research.SmallThresholds.upper_of_cyclic step36
    (by decide) (by decide) (by decide) (by decide +kernel) hn

/-- The clique-transversal bound for all four-clique-free graphs with threshold ten. -/
theorem cliqueFree_four_threshold_ten (n : ℕ) (hk : Erdos151.H n = 10)
    (G : SimpleGraph (Fin n)) (hK : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  have hn : 37 ≤ n := by
    by_contra! h
    have := at_most_nine_of_order_le_36 (n := n) (by omega)
    omega
  exact bound_at_most_ten_of_order_ge_37 hn hk.le G hK

end Erdos151Research.ThresholdTen

-- The Ramsey upper-bound proofs are from the merged three-four Ramsey proof.
-- This local predicate has the same definition as RamseyNumbers.IsGraphRamsey.
namespace Erdos151Research

private abbrev IsGraphRamsey (n r s : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree r ∧ (Gᶜ).CliqueFree s)

end Erdos151Research

open SimpleGraph

namespace Erdos151Research.RamseyThreeFour

lemma six_works : IsGraphRamsey 6 3 3 := by
  classical
  rintro G ⟨hG, hGc⟩
  -- In a triangle-free graph the neighbours of any vertex form a clique in the complement.
  have low_degree (H : SimpleGraph (Fin 6)) (h : H.CliqueFree 3) (hc : Hᶜ.CliqueFree 3) :
      H.degree 0 < 3 := by
    by_contra! hdeg
    apply hc.mono hdeg (H.neighborFinset 0)
    refine ⟨?_, rfl⟩
    rw [H.coe_neighborFinset, H.isClique_compl]
    exact H.isIndepSet_neighborSet_of_triangleFree h 0
  have hd := low_degree G hG hGc
  have hdc := low_degree Gᶜ hGc (by simpa using hG)
  rw [G.degree_compl, Fintype.card_fin] at hdc
  omega

lemma nine_works : IsGraphRamsey 9 3 4 := by
  classical
  rintro G ⟨hG, hGc⟩
  have hdegree (v : Fin 9) : G.degree v = 3 := by
    have upper : G.degree v < 4 := by
      by_contra! h
      apply hGc.mono h (G.neighborFinset v)
      refine ⟨?_, rfl⟩
      rw [G.coe_neighborFinset, G.isClique_compl]
      exact G.isIndepSet_neighborSet_of_triangleFree hG v
    have comp_upper : Gᶜ.degree v < 6 := by
      by_contra! h
      obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
        (α := Fin 6) (s := Gᶜ.neighborFinset v) (by simpa using h)
      have hv (i : Fin 6) : Gᶜ.Adj v (f i) :=
        (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
      -- Apply R(3,3) to these six non-neighbours. An independent triple extends by v.
      let H := G.comap f
      let e : H ↪g G := SimpleGraph.Embedding.comap f G
      let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
      apply six_works H
      refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
      intro t ht
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
      have htri : Gᶜ.IsNClique 3 {f a, f b, f c} := is3Clique_triple_iff.mpr
        ⟨ec.map_adj_iff.mpr hab, ec.map_adj_iff.mpr hac, ec.map_adj_iff.mpr hbc⟩
      apply hGc _ (htri.insert (a := v) ?_)
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hv a
      · exact hv b
      · exact hv c
    rw [G.degree_compl, Fintype.card_fin] at comp_upper
    omega
  -- Nine vertices of degree three would give an odd degree sum.
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp [hdegree] at hsum
  omega

end Erdos151Research.RamseyThreeFour

/- A kernel certificate for Exoo's triangle-free graph of order 46. -/

namespace Erdos151Research.ThresholdEleven

open SimpleGraph

-- Zero off-diagonal entries in Exoo's r3.11.46 coloring, in bit-mask form.
private def exooNeighbors : Array Nat := #[
  11683385853442, 275457048785, 6608915021848, 601295461540,
  10449924002822, 2336533725960, 24192494355458, 45093264424970,
  4975753728032, 17592465502241, 35193129861209, 3588722130952,
  2406256493336, 13489569792512, 1409026101349, 8796519137544,
  9931307615266, 121333909680, 53957741289474, 1546259530564,
  21990304059393, 1475388408320, 101470208032, 48395825728002,
  35880727257152, 18764796003590, 9346691629088, 2886226453632,
  85966572176, 23125265743874, 4832047173, 35356177082692,
  4433520101520, 34383072644, 2336745464072, 2214593249288,
  13744204025856, 22009711431713, 52776560781314, 17661123625241,
  573393040, 35236045920357, 210999714116, 17660981125265,
  9758737433152, 2476074075264 ]

private def exooAdj (a b : Fin 46) : Bool := (exooNeighbors[a.val]!).testBit b.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem exoo_symm : ∀ a b : Fin 46, exooAdj a b = exooAdj b a := by
  decide +kernel

private theorem exoo_loopless : ∀ a : Fin 46, exooAdj a a = false := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem exoo_no_triangle :
    ∀ a b : Fin 46, exooAdj a b = true →
      ∀ c : Fin 46, exooAdj a c = true → exooAdj b c = false := by
  decide +kernel

-- Split the certificate by the least vertex of a nonempty independent set,
-- so the kernel checks smaller searches individually.
private def exooTail (i : Fin 46) : List (Fin 46) :=
  (List.finRange 46).filter fun j => decide (i < j) && !exooAdj i j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem exoo_tail_cap (i : Fin 46) :
    RamseyCertificate.bounded exooAdj 46 9 (exooTail i) = true := by
  fin_cases i <;> decide +kernel

private theorem exoo_indep_cap (T : Finset (Fin 46))
    (hind : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → exooAdj a b = false) : T.card ≤ 10 := by
  classical
  by_cases hT : T.Nonempty
  · let i := T.min' hT
    have hi : i ∈ T := T.min'_mem hT
    have hcard : (T.erase i).card ≤ 9 := by
      apply RamseyCertificate.bounded_sound exooAdj 46 9 (exooTail i) _ (exoo_tail_cap i)
      · intro j hj
        obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
        have hlt : i < j := lt_of_le_of_ne (T.min'_le j hjT) hji.symm
        have hnj := hind i hi j hjT hji.symm
        exact List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hlt, hnj]⟩
      · intro a ha b hb hne
        exact hind a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hne
    have heq := Finset.card_erase_add_one hi
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

/-- Exoo's 46-vertex triangle-free Ramsey witness also bounds all smaller orders. -/
theorem at_most_ten_of_order_le_46 {n : ℕ} (hn : n ≤ 46) : Erdos151.H n ≤ 10 := by
  let e := Fin.castLEEmb hn
  let L : SimpleGraph (Fin n) :=
    { Adj := fun a b => exooAdj (e a) (e b) = true
      symm := ⟨by intro a b h; rwa [exoo_symm]⟩
      loopless := ⟨by
        intro a h
        exact Bool.noConfusion ((exoo_loopless (e a)).symm.trans h)⟩ }
  have free : L.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
    exact Bool.noConfusion ((exoo_no_triangle (e a) (e b) hab (e c) hac).symm.trans hbc)
  obtain ⟨s, hs⟩ := ThresholdNine.independent_at_threshold n L free
  have hbound : (s.map e).card ≤ 10 := by
    apply exoo_indep_cap
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact Bool.eq_false_iff.mpr (hs.isIndepSet ha hb (fun he => hxy (congrArg e he)))
  simpa only [Finset.card_map, hs.card_eq] using hbound

end Erdos151Research.ThresholdEleven

/- The weighted core argument at threshold eleven. -/

namespace Erdos151Research.ThresholdEleven

open Finset SimpleGraph CoreDensity Erdos151.NeighborhoodExtension
open scoped Classical

variable {n : ℕ}

private theorem transv_of_subset (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)}
    (hTS : T ⊆ S) (hS : G.IsCliqueTransversal Sᶜ) : G.IsCliqueTransversal Tᶜ := by
  intro Q hQ
  obtain ⟨x, hxQ, hx⟩ := hS Q hQ
  exact ⟨x, hxQ, mem_compl.mpr fun ht => (mem_compl.mp hx) (hTS ht)⟩

private theorem independent_transv (G : SimpleGraph (Fin n)) {T : Finset (Fin n)}
    (hT : G.IsIndepSet (T : Set (Fin n))) : G.IsCliqueTransversal Tᶜ := by
  intro Q hQ
  obtain ⟨x, y, hxQ, hyQ, hxy⟩ := one_lt_card_iff.mp hQ.2
  by_contra! h
  have hxT : x ∈ T := notMem_compl.mp (h x hxQ)
  have hyT : y ∈ T := notMem_compl.mp (h y hyQ)
  exact hT hxT hyT hxy (hQ.1.1 hxQ hyQ hxy)

private theorem ramsey_in_finset (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    {k r s : ℕ} (hr : IsGraphRamsey k r s) (hW : k ≤ W.card) :
    (∃ Q ⊆ W, G.IsNClique r Q) ∨ ∃ T ⊆ W, Gᶜ.IsNClique s T := by
  classical
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin k) (s := W)
    (by simpa using hW)
  let F := G.comap f
  let e : F ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Fᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have hsubset (T : Finset (Fin k)) : T.map f ⊆ W := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hf ⟨i, rfl⟩
  by_cases hF : F.CliqueFree r
  · right
    have hn : ¬ Fᶜ.CliqueFree s := fun hc => hr F ⟨hF, hc⟩
    unfold CliqueFree at hn
    push Not at hn
    obtain ⟨T, hT⟩ := hn
    exact ⟨T.map f, hsubset T, ⟨fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
      exact ec.map_adj_iff.mpr (hT.isClique ha hb (fun h => hxy (congrArg f h))),
      (card_map _).trans hT.card_eq⟩⟩
  · left
    unfold CliqueFree at hF
    push Not at hF
    obtain ⟨T, hT⟩ := hF
    exact ⟨T.map f, hsubset T, ⟨fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
      exact e.map_adj_iff.mpr (hT.isClique ha hb (fun h => hxy (congrArg f h))),
      (card_map _).trans hT.card_eq⟩⟩

private theorem nonadjacent_pair (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (A : Finset (Fin n)) (hA : 4 ≤ A.card) :
    ∃ T ⊆ A, T.card = 2 ∧ G.IsIndepSet (T : Set (Fin n)) := by
  classical
  have hpair : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! h
    obtain ⟨Q, hQA, hQcard⟩ := exists_subset_card_eq hA
    exact hG Q ⟨fun x hx y hy hxy => h x (hQA hx) y (hQA hy) hxy, hQcard⟩
  obtain ⟨x, hx, y, hy, hxy, hn⟩ := hpair
  refine ⟨{x, y}, insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩, card_pair hxy, ?_⟩
  rw [← SimpleGraph.isClique_compl, coe_pair, SimpleGraph.isClique_pair]
  exact fun _ => ⟨hxy, hn⟩

private theorem independent_triple (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (A : Finset (Fin n)) (hA : 9 ≤ A.card) :
    ∃ T ⊆ A, T.card = 3 ∧ G.IsIndepSet (T : Set (Fin n)) := by
  rcases ramsey_in_finset Gᶜ A RamseyThreeFour.nine_works hA with
    ⟨T, hTA, hT⟩ | ⟨Q, _, hQ⟩
  · exact ⟨T, hTA, hT.card_eq, (SimpleGraph.isClique_compl G).mp hT.isClique⟩
  · exact (hG Q (by simpa using hQ)).elim

private theorem safe_triple_of_six (G : SimpleGraph (Fin n)) (W : Finset (Fin n))
    (hW : 6 ≤ W.card) :
    ∃ T ⊆ W, T.card = 3 ∧ G.IsCliqueTransversal Tᶜ := by
  classical
  by_cases large : ∃ v, 3 ≤ (W.filter (G.Adj v)).card
  · obtain ⟨v, hv⟩ := large
    obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hv
    have hsub : T ⊆ G.neighborFinset v := fun x hx =>
      (G.mem_neighborFinset v x).mpr (mem_filter.mp (hT hx)).2
    exact ⟨T, hT.trans (filter_subset _ _), hcard,
      transv_of_subset G hsub (neighborhood_compl_transversal v)⟩
  rcases ramsey_in_finset G W RamseyThreeFour.six_works hW with
    ⟨Q, hQW, hQ⟩ | ⟨T, hTW, hT⟩
  swap
  · exact ⟨T, hTW, hT.card_eq, independent_transv G
      ((SimpleGraph.isClique_compl G).mp hT.isClique)⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp hQ
  have haW : a ∈ W := hQW (by simp)
  have hbW : b ∈ W := hQW (by simp)
  have hcW : c ∈ W := hQW (by simp)
  have hrest : 0 < (W \ {a, b, c}).card := by
    rw [card_sdiff_of_subset hQW, hQ.card_eq]
    omega
  obtain ⟨x, hx⟩ := card_pos.mp hrest
  have hxW := (mem_sdiff.mp hx).1
  have hxabc : x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    simpa using (mem_sdiff.mp hx).2
  have no_third {u v w : Fin n} (hv : v ∈ W) (hw : w ∈ W)
      (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w)
      (hxv : x ≠ v) (hxw : x ≠ w) : ¬ G.Adj u x := by
    intro hux
    have hsub : ({v, w, x} : Finset (Fin n)) ⊆ W.filter (G.Adj u) := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
      exact ⟨⟨hv, huv⟩, ⟨⟨hw, huw⟩, ⟨hxW, hux⟩⟩⟩
    have hcard : ({v, w, x} : Finset (Fin n)).card = 3 := by
      simp [hvw, hxv.symm, hxw.symm]
    exact large ⟨u, hcard ▸ card_le_card hsub⟩
  have hax := no_third hbW hcW hab hac hbc.ne hxabc.2.1 hxabc.2.2
  have hbx := no_third haW hcW hab.symm hbc hac.ne hxabc.1 hxabc.2.2
  let P : Finset (Fin n) := {a, b}
  have hP : G.IsCliqueTransversal Pᶜ := by
    apply transv_of_subset G (S := G.neighborFinset c) _ (neighborhood_compl_transversal c)
    simpa [P, insert_subset_iff, singleton_subset_iff] using And.intro hac.symm hbc.symm
  have hxind : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
    rw [← SimpleGraph.isClique_compl, coe_singleton]
    exact SimpleGraph.isClique_singleton x
  have hsafe : ∀ y ∈ ({x} : Finset (Fin n)), SafeToAdd (G := G) P y := by
    intro y hy
    have hyx : y = x := mem_singleton.mp hy
    subst y
    have hnone (z : Fin n) (hz : z ∈ P) : ¬ G.Adj x z := by
      rcases (show z = a ∨ z = b by simpa [P] using hz) with rfl | rfl
      · exact fun h => hax h.symm
      · exact fun h => hbx h.symm
    refine ⟨fun z hz _ _ _ _ => hnone z hz.1 hz.2, ?_⟩
    exact fun z hz ha => (hnone z hz ha).elim
  have hTW : insert x P ⊆ W := insert_subset_iff.mpr
    ⟨hxW, insert_subset_iff.mpr ⟨haW, singleton_subset_iff.mpr hbW⟩⟩
  refine ⟨insert x P, hTW, by simp [P, hxabc.1, hxabc.2.1, hab.ne], ?_⟩
  have hu : P ∪ ({x} : Finset (Fin n)) = insert x P := by
    rw [union_comm, singleton_union]
  rw [← hu]
  exact safe_independent_union hP hxind hsafe

private theorem compatible_union (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)}
    (hs : G.IsCliqueTransversal Sᶜ) (ht : G.IsCliqueTransversal Tᶜ)
    (hsafe : ∀ x ∈ T, SafeToAdd (G := G) S x)
    (hcompatible : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y →
      ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u) :
    G.IsCliqueTransversal (S ∪ T)ᶜ := by
  classical
  intro Q hQ
  by_contra! hmiss
  have hQT (z : Fin n) (hz : z ∈ Q) : z ∈ S ∨ z ∈ T :=
    mem_union.mp (notMem_compl.mp (hmiss z hz))
  obtain ⟨a, haQ, haT⟩ := ht Q hQ
  obtain ⟨x, hxQ, hxS⟩ := hs Q hQ
  have haS := (hQT a haQ).resolve_right (mem_compl.mp haT)
  have hxT := (hQT x hxQ).resolve_left (mem_compl.mp hxS)
  have hax : x ≠ a := fun h => (mem_compl.mp hxS) (h ▸ haS)
  have hxa := hQ.1.1 hxQ haQ hax
  have sub : Q ⊆ S ∪ {x} := by
    intro y hy
    rcases hQT y hy with hyS | hyT
    · exact mem_union_left _ hyS
    by_cases hyx : y = x
    · exact mem_union_right _ (mem_singleton.mpr hyx)
    have hya : y ≠ a := fun h => (mem_compl.mp haT) (h ▸ hyT)
    exact (hcompatible x hxT y hyT (hQ.1.1 hxQ hy (fun h => hyx h.symm)) a haS hxa
      (hQ.1.1 hy haQ hya)).elim
  have hind : G.IsIndepSet (({x} : Finset (Fin n)) : Set (Fin n)) := by
    rw [← SimpleGraph.isClique_compl, coe_singleton]
    exact SimpleGraph.isClique_singleton x
  have hsingle : ∀ y ∈ ({x} : Finset (Fin n)), SafeToAdd (G := G) S y := by
    intro y hy
    simpa only [mem_singleton.mp hy] using hsafe x hxT
  obtain ⟨y, hyQ, hy⟩ := safe_independent_union hs hind hsingle Q hQ
  exact (mem_compl.mp hy) (sub hyQ)

private theorem six_compatible_outsiders (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (S A : Finset (Fin n)) (hA : A.card ≤ 8)
    (hcross : 12 + (∑ u ∈ S, (A.filter (G.Adj u)).card) ≤ 2 * A.card) :
    ∃ W ⊆ A, 6 ≤ W.card ∧
      ∀ x ∈ W, ∀ y ∈ W, G.Adj x y → ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u := by
  classical
  let Z := A.filter fun x => ∀ u ∈ S, ¬ G.Adj x u
  let P := A \ Z
  have hZA : Z ⊆ A := filter_subset _ _
  have hPA : P ⊆ A := sdiff_subset
  have hsum : P.card + Z.card = A.card := card_sdiff_add_card_eq_card hZA
  have hPcross : P.card ≤ ∑ u ∈ S, (A.filter (G.Adj u)).card := by
    calc
      P.card = ∑ _x ∈ P, 1 := by simp
      _ ≤ ∑ x ∈ P, (S.filter fun u => G.Adj u x).card := by
        apply sum_le_sum
        intro x hx
        have h := (mem_sdiff.mp hx).2
        simp only [Z, mem_filter, (mem_sdiff.mp hx).1, true_and] at h
        push Not at h
        obtain ⟨u, hu, hxu⟩ := h
        exact card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hxu.symm⟩⟩
      _ ≤ ∑ x ∈ A, (S.filter fun u => G.Adj u x).card :=
        sum_le_sum_of_subset_of_nonneg hPA (fun _ _ _ => Nat.zero_le _)
      _ = ∑ u ∈ S, (A.filter (G.Adj u)).card := by
        simp_rw [card_filter]
        exact sum_comm
  have extend : ∃ E ⊆ P, G.IsIndepSet (E : Set (Fin n)) ∧ 6 ≤ Z.card + E.card := by
    by_cases hz : 6 ≤ Z.card
    · exact ⟨∅, empty_subset P, by simp, by simpa using hz⟩
    by_cases hz5 : Z.card = 5
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < P.card by omega)
      refine ⟨{x}, singleton_subset_iff.mpr hx, ?_, by simp [hz5]⟩
      rw [← SimpleGraph.isClique_compl, coe_singleton]
      exact SimpleGraph.isClique_singleton x
    obtain ⟨E, hEP, hEcard, hEi⟩ := nonadjacent_pair G hG P (by omega)
    exact ⟨E, hEP, hEi, by omega⟩
  obtain ⟨E, hEP, hEi, hsize⟩ := extend
  have hd : Disjoint Z E := by
    apply Finset.disjoint_left.mpr
    exact fun x hx hxE => (mem_sdiff.mp (hEP hxE)).2 hx
  refine ⟨Z ∪ E, union_subset hZA (hEP.trans hPA), by
    simpa only [card_union_of_disjoint hd] using hsize,
    ?_⟩
  intro x hx y hy hxy u hu hxu hyu
  have hxZ : x ∉ Z := fun hxZ => (mem_filter.mp hxZ).2 u hu hxu
  have hyZ : y ∉ Z := fun hyZ => (mem_filter.mp hyZ).2 u hu hyu
  exact hEi ((mem_union.mp hx).resolve_left hxZ) ((mem_union.mp hy).resolve_left hyZ) hxy.ne hxy

private theorem weighted_core_free_set (G C : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hn : 47 ≤ n) (hmax : ∀ u, G.degree u ≤ 10) (hCG : C ≤ G)
    (hedge : ∃ x y, C.Adj x y) (hdensity : Nat.card C.edgeSet ≤ Nat.card (C.cliqueSet 3))
    (hmin : ∀ u, 0 < C.degree u → 8 ≤ C.degree u)
    (htri : ∀ {a b}, C.Adj a b → ∃ z, C.Adj z a ∧ C.Adj z b) :
    ∃ U : Finset (Fin n), G.IsCliqueTransversal Uᶜ ∧ 11 ≤ U.card := by
  classical
  obtain ⟨v, A, hv, hout, hsafe, hcount⟩ :=
    Erdos151.WeightedNeighborhood.safe_outsider_bound C G 10 hmax hCG hedge hdensity htri
  let S := C.neighborFinset v
  have hS : G.IsCliqueTransversal Sᶜ := by
    apply transv_of_subset G (S := G.neighborFinset v) _ (neighborhood_compl_transversal v)
    exact fun x hx => (G.mem_neighborFinset v x).mpr (hCG ((C.mem_neighborFinset v x).mp hx))
  have hminv := hmin v hv
  have hmaxv := (C.degree_le_of_le (v := v) hCG).trans (hmax v)
  rw [Fintype.card_fin] at hcount
  have assemble (T : Finset (Fin n)) (hTA : T ⊆ A)
      (ht : G.IsCliqueTransversal Tᶜ)
      (hcompatible : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y →
        ∀ u ∈ S, G.Adj x u → ¬ G.Adj y u)
      (hsize : 11 ≤ C.degree v + T.card) :
      ∃ U : Finset (Fin n), G.IsCliqueTransversal Uᶜ ∧ 11 ≤ U.card := by
    have hd : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro x hx hxT
      let _ : DecidableEq (Fin n) := Classical.decEq _
      exact (mem_compl.mp (hout (hTA hxT))) (mem_insert_of_mem hx)
    refine ⟨S ∪ T, compatible_union G hS ht (fun x hx => hsafe x (hTA hx)) hcompatible, ?_⟩
    rw [card_union_of_disjoint hd]
    simpa only [S, C.card_neighborFinset_eq_degree] using hsize
  have independent (T : Finset (Fin n)) (hTA : T ⊆ A)
      (hind : G.IsIndepSet (T : Set (Fin n))) (hsize : 11 ≤ C.degree v + T.card) :
      ∃ U : Finset (Fin n), G.IsCliqueTransversal Uᶜ ∧ 11 ≤ U.card := by
    exact assemble T hTA (independent_transv G hind)
      (fun x hx y hy hxy => (hind hx hy hxy.ne hxy).elim) hsize
  have hd : C.degree v = 8 ∨ C.degree v = 9 ∨ C.degree v = 10 := by omega
  rcases hd with hd | hd | hd
  · rw [hd] at hcount
    by_cases hA : 9 ≤ A.card
    · obtain ⟨T, hTA, hTcard, hTi⟩ := independent_triple G hG A hA
      exact independent T hTA hTi (by omega)
    obtain ⟨W, hWA, hWcard, hcompatible⟩ := six_compatible_outsiders G hG S A
      (by omega) (by dsimp only [S]; omega)
    obtain ⟨T, hTW, hTcard, hT⟩ := safe_triple_of_six G W hWcard
    exact assemble T (hTW.trans hWA) hT
      (fun x hx y hy => hcompatible x (hTW hx) y (hTW hy)) (by omega)
  · rw [hd] at hcount
    obtain ⟨T, hTA, hTcard, hTi⟩ := nonadjacent_pair G hG A (by omega)
    exact independent T hTA hTi (by omega)
  · rw [hd] at hcount
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
    refine independent {x} (singleton_subset_iff.mpr hx) ?_ (by simp [hd])
    rw [← SimpleGraph.isClique_compl, coe_singleton]
    exact SimpleGraph.isClique_singleton x

/-- The clique-transversal inequality below threshold twelve at order at least 47. -/
theorem bound_at_most_eleven_of_order_ge_47 (hn : 47 ≤ n) (hk : Erdos151.H n ≤ 11)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  classical
  by_cases small : ∀ v, G.degree v < 11
  · by_cases arrow : Arrow G
    · obtain ⟨C, hCG, hmin⟩ := exists_minimal_core G arrow
      have degree (u : Fin n) (hu : 0 < C.degree u) : 8 ≤ C.degree u := by
        obtain ⟨a, hca⟩ := (C.degree_pos_iff_exists_adj u).mp hu
        exact minimal_core_degree C (CliqueFree.anti hCG hG) hmin hca
      obtain ⟨U, hU, hsize⟩ := weighted_core_free_set G C hG hn
        (fun u => Nat.le_of_lt_succ (small u)) hCG (exists_edge_of_arrow hmin.1)
        (minimal_core_density C hmin) degree (core_edge_has_common_neighbor hmin)
      calc
        G.cliqueTransversalNumber ≤ Uᶜ.card := csInf_le' ⟨_, hU, rfl⟩
        _ ≤ n - Erdos151.H n := by
          rw [card_compl, Fintype.card_fin]
          exact Nat.sub_le_sub_left (hk.trans hsize) n
    · obtain ⟨c, hc⟩ : ∃ c, GoodColoring G c := Classical.not_not.mp arrow
      exact bound_of_good_coloring n G c hc
  · push Not at small
    obtain ⟨v, hv⟩ := small
    exact Erdos151Research.bound_of_large_degree G v (hk.trans hv)

/-- The clique-transversal bound for all four-clique-free graphs with threshold eleven. -/
theorem cliqueFree_four_threshold_eleven (n : ℕ) (hk : Erdos151.H n = 11)
    (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  have hn : 47 ≤ n := by
    by_contra! h
    have := at_most_ten_of_order_le_46 (n := n) (by omega)
    omega
  exact bound_at_most_eleven_of_order_ge_47 hn hk.le G hG

end Erdos151Research.ThresholdEleven
end Part3

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R1_H1_R1.H1 := by
  intro n G hH12 _ hG _ _ _
  by_cases h9 : Erdos151.H (n + 1) ≤ 9
  · by_cases h25 : n + 1 ≤ 25
    · exact Erdos151Research.bound_at_most_eight (Erdos151Research.SmallThresholds.at_most_eight h25) G hG
    · exact Erdos151Research.bound_at_most_nine (by omega) h9 G hG
  · by_cases h10 : Erdos151.H (n + 1) = 10
    · exact Erdos151Research.ThresholdTen.cliqueFree_four_threshold_ten (n + 1) h10 G hG
    · by_cases h11 : Erdos151.H (n + 1) = 11
      · exact Erdos151Research.ThresholdEleven.cliqueFree_four_threshold_eleven (n + 1) h11 G hG
      · have h12 : Erdos151.H (n + 1) = 12 := by omega
        have hn53 : 53 ≤ n + 1 := Erdos151RamseyQuarter.fiftyThree_le_of_twelve (by omega)
        simpa [h12] using FullNeighborhood.Case53Support.case_ge53_unbounded hn53 h12 G hG
