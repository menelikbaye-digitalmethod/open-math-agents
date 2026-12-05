import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R1_H2_R1
-- Step Erdos556.erdos_556.variants.benevides_skokan_large_even.R2.H1.R1.H2.R1.H2
-- Credit: @dito94
-- Same statement as the merged step Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H3.R1.H2; its proof is reused here with the namespace renamed.
import Mathlib

/-!
# Unbalanced EC3 absorption: the exact R1.H3 statement

Credit: @fqlx for the three graph lemmas, the H3 correction, and integration.
This reuses the conditional reduction proposed by @tgg6956g2z-bot in PR14987.
Its original H3 omits the necessary hypothesis `12 * Q.card ≤ A.card`.
Here that hypothesis is added and proved at the reduction's call site from
`Q ⊆ M` and the existing bound `12 * M.card ≤ A''.card`.

The dense-join proof reuses accepted R2 helpers by @abduljaleel and accepted
R2.H2 Hall absorption by @steveDOTdigital (PR7465).
The closure development is extracted from the accepted odd-cycle proof by
@hananzlt (PR7761, commit df069abd4765cd0d5ad58f4161be516d73c3c6f5),
which reuses plby/lean-proofs commit8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
The original Shuhao Song and Yury Kudryashov copyright notices are retained.
This proves the EC3 absorption input, not the full large-even-cycle theorem.
-/

section dK
/-
Copyright (c) 2024 Shuhao Song. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shuhao Song, Yury Kudryashov
-/
namespace Erdos556.Function
open Filter _root_.Function
variable {α:Type*} [PartialOrder α] [hα:WellFoundedGT α] {f:α → α}
end Erdos556.Function
end dK
section d0
/-
Copyright (c) 2024 Shuhao Song. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shuhao Song
-/
/-
# Bondy--Chvátal theorem
This is the proved Mathlib development by Shuhao Song from commit
`c83689ab8f` of the `meow-sister/BondyChvatal_PR` branch, vendored here
because the theorem is not part of the Mathlib v4.33.0 module set.
-/
namespace SimpleGraph
open Walk Function Erdos556.Function
open scoped List
variable {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
variable {G}
namespace Walk
variable {a:V} {p:G.Walk a a}
namespace IsHamiltonianCycle
omit [Fintype V]
variable (b:V)
variable {b}
end IsHamiltonianCycle
end Walk
end SimpleGraph
end d0

namespace FourBlockPaths

/-- Extend a finite embedding while preserving its original initial segment. -/
theorem extend_fin_embedding {A : Type*} [Fintype A] {k l : ℕ}
    (hkl : k ≤ l) (f : Fin k ↪ A) (hsize : l ≤ Fintype.card A) :
    ∃ g : Fin l ↪ A, ∀ i : Fin k, g (Fin.castLE hkl i) = f i := by
  classical
  revert hsize
  induction l, hkl using Nat.le_induction with
  | base =>
    intro _
    exact ⟨f, fun _ => rfl⟩
  | succ n hkn ih =>
    intro hsize
    obtain ⟨g, hg⟩ := ih (by omega)
    have hnot : ¬ Function.Surjective g := by
      intro h
      have hb := Fintype.card_le_of_surjective g h
      simp only [Fintype.card_fin] at hb
      omega
    obtain ⟨x, hx⟩ : ∃ x : A, x ∉ Set.range g := by
      simpa only [Function.Surjective, Set.mem_range, not_forall, not_exists] using hnot
    refine ⟨Fin.Embedding.snoc g hx, ?_⟩
    intro i
    change Fin.Embedding.snoc g hx (Fin.castLE hkn i).castSucc = f i
    rw [Fin.Embedding.snoc_castSucc, hg]

end FourBlockPaths

/-
Cycle construction for a cyclic sequence of singleton and two-vertex path segments.
New proof for the EC3 matching-absorption step of Erdos556, developed by @fqlx.
-/

open SimpleGraph Finset

namespace MatchingSplice

theorem cycle_of_slots {V : Type*} (G : SimpleGraph V)
    {b k : ℕ} (hb : 2 ≤ b) (hk : k ≤ b)
    (x z : Fin b ↪ V) (y : Fin b → V)
    (hy : ∀ i j, i.val < k → j.val < k → y i = y j → i = j)
    (hxy : ∀ i j, j.val < k → x i ≠ y j)
    (hxz : ∀ i j, x i ≠ z j)
    (hyz : ∀ i j, i.val < k → y i ≠ z j)
    (hmatch : ∀ i, i.val < k → G.Adj (x i) (y i))
    (hsingle : ∀ i, k ≤ i.val → G.Adj (x i) (z i))
    (hdouble : ∀ i, i.val < k → G.Adj (y i) (z i))
    (hnext : ∀ i, G.Adj (z i) (x (finRotate b i))) :
    cycleGraph (2 * b + k) ⊑ G := by
  classical
  let ix (a : Fin (2*b+k)) : Fin b :=
    ⟨if a.val < 3*k then a.val / 3 else k + (a.val - 3*k) / 2, by
      have := a.isLt
      split <;> omega⟩
  let isX (a : Fin (2*b+k)) : Prop :=
    (a.val < 3*k ∧ a.val % 3 = 0) ∨
      (3*k ≤ a.val ∧ (a.val - 3*k) % 2 = 0)
  let isY (a : Fin (2*b+k)) : Prop := a.val < 3*k ∧ a.val % 3 = 1
  let f (a : Fin (2*b+k)) : V :=
    if isX a then x (ix a) else if isY a then y (ix a) else z (ix a)
  have xrep (a) (ha : isX a) :
      (a.val = 3 * (ix a).val ∧ (ix a).val < k) ∨
      (a.val = 2 * (ix a).val + k ∧ k ≤ (ix a).val) := by
    dsimp only [ix, isX] at *
    split <;> omega
  have yrep (a) (ha : isY a) :
      a.val = 3 * (ix a).val + 1 ∧ (ix a).val < k := by
    dsimp only [ix, isY] at *
    split <;> omega
  have zrep (a) (ha : ¬ isX a) (ha' : ¬ isY a) :
      (a.val = 3 * (ix a).val + 2 ∧ (ix a).val < k) ∨
      (a.val = 2 * (ix a).val + k + 1 ∧ k ≤ (ix a).val) := by
    dsimp only [ix, isX, isY] at *
    split <;> omega
  have hinj : Function.Injective f := by
    intro a c hac
    by_cases ha : isX a
    · by_cases hc : isX c
      · have he := congrArg Fin.val (x.injective (by simpa only [f, if_pos ha, if_pos hc] using hac))
        have ha' := xrep a ha
        have hc' := xrep c hc
        apply Fin.ext
        omega
      · by_cases hcy : isY c
        · exact (hxy _ _ (yrep c hcy).2 (by simpa only [f, if_pos ha, if_neg hc, if_pos hcy] using hac)).elim
        · exact (hxz _ _ (by simpa only [f, if_pos ha, if_neg hc, if_neg hcy] using hac)).elim
    · by_cases hay : isY a
      · by_cases hc : isX c
        · exact (hxy _ _ (yrep a hay).2 (by simpa only [f, if_neg ha, if_pos hay, if_pos hc] using hac.symm)).elim
        · by_cases hcy : isY c
          · have he := congrArg Fin.val (hy (ix a) (ix c) (yrep a hay).2 (yrep c hcy).2
              (by simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_pos hcy] using hac))
            have ha' := yrep a hay
            have hc' := yrep c hcy
            exact Fin.ext (by omega)
          · exact (hyz _ _ (yrep a hay).2
              (by simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_neg hcy] using hac)).elim
      · by_cases hc : isX c
        · exact (hxz _ _ (by simpa only [f, if_neg ha, if_neg hay, if_pos hc] using hac.symm)).elim
        · by_cases hcy : isY c
          · exact (hyz _ _ (yrep c hcy).2
              (by simpa only [f, if_neg ha, if_neg hay, if_neg hc, if_pos hcy] using hac.symm)).elim
          · have he := congrArg Fin.val (z.injective
              (by simpa only [f, if_neg ha, if_neg hay, if_neg hc, if_neg hcy] using hac))
            have ha' := zrep a ha hay
            have hc' := zrep c hc hcy
            apply Fin.ext
            omega
  have rotval (i : Fin b) : (finRotate b i).val = (i.val+1)%b := by
    rw [finRotate_apply]
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < b)]
  have step (a c : Fin (2*b+k)) (hstep : (c-a).val = 1) : G.Adj (f a) (f c) := by
    have haLt := a.isLt
    have hcLt := c.isLt
    have hiaLt := (ix a).isLt
    have hicLt := (ix c).isLt
    rw [Fin.val_sub] at hstep
    have hac : c.val = a.val+1 ∨ (a.val+1 = 2*b+k ∧ c.val=0) := by
      by_cases hle : a.val ≤ c.val
      · rw [show 2*b+k-a.val+c.val = (2*b+k)+(c.val-a.val) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hstep
        exact Or.inl (by omega)
      · rw [Nat.mod_eq_of_lt (by omega)] at hstep
        exact Or.inr (by omega)
    by_cases ha : isX a
    · have har := xrep a ha
      have hc : ¬ isX c := by
        intro h
        have hcr := xrep c h
        omega
      by_cases hcy : isY c
      · have hcr := yrep c hcy
        have he : ix a = ix c := Fin.ext (by omega)
        simpa only [f, if_pos ha, if_neg hc, if_pos hcy, he] using hmatch (ix c) hcr.2
      · have hcr := zrep c hc hcy
        have he : ix a = ix c := Fin.ext (by omega)
        have hi : k ≤ (ix c).val := by omega
        simpa only [f, if_pos ha, if_neg hc, if_neg hcy, he] using hsingle (ix c) hi
    · by_cases hay : isY a
      · have har := yrep a hay
        have hc : ¬ isX c := by
          intro h
          have hcr := xrep c h
          omega
        have hcy : ¬ isY c := by
          intro h
          have hcr := yrep c h
          omega
        have hcr := zrep c hc hcy
        have he : ix a = ix c := Fin.ext (by omega)
        simpa only [f, if_neg ha, if_pos hay, if_neg hc, if_neg hcy, ← he] using hdouble (ix a) har.2
      · have har := zrep a ha hay
        have hc : isX c := by
          by_contra hn
          by_cases hyc : isY c
          · have hcr := yrep c hyc
            omega
          · have hcr := zrep c hn hyc
            omega
        have hcr := xrep c hc
        have he : finRotate b (ix a) = ix c := by
          apply Fin.ext
          rw [rotval]
          by_cases hlast : (ix a).val+1=b
          · rw [hlast, Nat.mod_self]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]
            omega
        simpa only [f, if_neg ha, if_neg hay, if_pos hc, he] using hnext (ix a)
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a c hac
  rcases cycleGraph_adj'.mp hac with h | h
  · exact (step c a h).symm
  · exact step a c h

end MatchingSplice

/-
# Dense bipartite cycle with a bounded exceptional set

This independently proves the exact H1 statement proposed in PR14987,
Erdos556.erdos_556.variants.benevides_skokan_large_even.R1.H3.R1.
It does not prove that reduction's H2 or H3, or the original Ramsey theorem.

Credit: @fqlx for the interface and proof of the final lemma.
The cycle embedding is copied from accepted R2 (credit: @abduljaleel).
The Hall absorption helpers are copied from accepted R2.H2
(credit: @steveDOTdigital), with their mathematics unchanged.
The H1 statement is from PR14987 (credit: @tgg6956g2z-bot).
-/

open Finset SimpleGraph

/-
Matching-spliced dense bipartite cycle, the exact H2 proposed in PR14987.
The matching edges are kept as two-vertex segments. Hall's theorem assigns
the opposite part to the cyclic gaps between all segments.
Credit: @fqlx. The finite-embedding extension helper is from our separately
audited FourBlockPaths work; it depends only on Mathlib.
-/

open SimpleGraph Finset

namespace EC3Matching

theorem matching_spliced_cycle {V : Type*} [DecidableEq V]
    (m d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V)
    (hm : 2 ≤ m) (hd : 1 ≤ d) (hmd : 100*d ≤ m)
    (hAB : Disjoint A B)
    (hb : B.card < m) (hb' : m ≤ B.card + m/20)
    (hsize : 2*m+10*d ≤ A.card+B.card)
    (hBA : ∀ z ∈ B, (A.filter (fun a => ¬ G.Adj z a)).card ≤ d)
    (hAb : ∀ a ∈ A, (B.filter (fun z => ¬ G.Adj a z)).card ≤ d)
    (hM : ∃ u v : Fin (2*(m-B.card)) → V,
      Function.Injective u ∧ Function.Injective v ∧
      (∀ i, u i ∈ A ∧ v i ∈ A ∧ G.Adj (u i) (v i)) ∧
      (∀ i j, u i ≠ v j)) :
    cycleGraph (2*m) ⊑ G := by
  classical
  let b := B.card
  let k := 2*(m-b)
  have hb2 : 2 ≤ b := by dsimp [b]; omega
  have hk : k ≤ b := by dsimp [b,k]; omega
  have hbk : b+k ≤ A.card := by dsimp [b,k]; omega
  have hbd : 4*d ≤ b := by dsimp [b]; omega
  have htotal : 2*b+k=2*m := by dsimp [b,k]; omega
  obtain ⟨u,v,hu,hv,huv,hdisj⟩ := hM
  change Fin k → V at u v
  let f (i : Fin (2*k)) : A :=
    if h : i.val < k then ⟨u ⟨i.val,h⟩,(huv _).1⟩
    else ⟨v ⟨i.val-k,by have := i.isLt; omega⟩,(huv _).2.1⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' := congrArg Subtype.val he
    dsimp only [f] at he'
    split at he' <;> split at he'
    · exact Fin.ext (congrArg (fun z : Fin k => z.val) (hu he'))
    · exact (hdisj _ _ he').elim
    · exact (hdisj _ _ he'.symm).elim
    · have h := congrArg (fun z : Fin k => z.val) (hv he')
      change i.val-k=j.val-k at h
      exact Fin.ext (by omega)
  obtain ⟨p,hp⟩ := FourBlockPaths.extend_fin_embedding
    (show 2*k ≤ b+k by omega) (⟨f,hf⟩ : Fin (2*k) ↪ A)
    (by simpa using hbk)
  have p_u (i : Fin k) : (p ⟨i.val,by have := i.isLt; omega⟩).val = u i := by
    have h := congrArg Subtype.val (hp ⟨i.val,by have := i.isLt; omega⟩)
    simpa [f, i.isLt] using h
  have p_v (i : Fin k) : (p ⟨i.val+k,by have := i.isLt; omega⟩).val = v i := by
    have h := congrArg Subtype.val (hp ⟨i.val+k,by have := i.isLt; omega⟩)
    have hlt : ¬ i.val+k < k := by omega
    simpa [f, hlt] using h
  let xi (i : Fin b) : Fin (b+k) :=
    ⟨if i.val < k then i.val else i.val+k, by have := i.isLt; split <;> omega⟩
  let yi (i : Fin b) : Fin (b+k) := ⟨i.val+k, by have := i.isLt; omega⟩
  have hxi : Function.Injective xi := by
    intro i j he
    have h := congrArg Fin.val he
    dsimp only [xi] at h
    apply Fin.ext
    split at h <;> split at h <;> omega
  have hyi : Function.Injective yi := by
    intro i j he
    have h := congrArg Fin.val he
    dsimp only [yi] at h
    exact Fin.ext (by omega)
  let x : Fin b ↪ V := ⟨fun i => (p (xi i)).val, Subtype.val_injective.comp (p.injective.comp hxi)⟩
  let y : Fin b ↪ V := ⟨fun i => (p (yi i)).val, Subtype.val_injective.comp (p.injective.comp hyi)⟩
  have hxA (i) : x i ∈ A := (p (xi i)).property
  have hyA (i) : y i ∈ A := (p (yi i)).property
  have hxy : ∀ i j : Fin b, j.val < k → x i ≠ y j := by
    intro i j hj he
    have h := congrArg Fin.val (p.injective (Subtype.ext he))
    dsimp only [xi,yi] at h
    split at h <;> omega
  have same (i : Fin b) (hi : k ≤ i.val) : x i = y i := by
    dsimp only [x,y,Function.Embedding.coeFn_mk]
    congr 2
    apply Fin.ext
    simp only [xi,yi,if_neg (by omega : ¬i.val<k)]
  have hedge (i : Fin b) (hi : i.val < k) : G.Adj (x i) (y i) := by
    have hu' : x i = u ⟨i.val,hi⟩ := by
      dsimp only [x,Function.Embedding.coeFn_mk,xi]
      simpa only [if_pos hi] using p_u ⟨i.val,hi⟩
    have hv' : y i = v ⟨i.val,hi⟩ := p_v ⟨i.val,hi⟩
    rw [hu',hv']
    exact (huv _).2.2
  let t (i : Fin b) : Finset V := B.filter
    (fun z => G.Adj (y i) z ∧ G.Adj (x (finRotate b i)) z)
  have row (i : Fin b) : b ≤ (t i).card + 2*d := by
    let L := B.filter (fun z => ¬G.Adj (y i) z)
    let R := B.filter (fun z => ¬G.Adj (x (finRotate b i)) z)
    have sub : B ⊆ t i ∪ (L ∪ R) := by
      intro z hz
      by_cases h1 : G.Adj (y i) z
      · by_cases h2 : G.Adj (x (finRotate b i)) z
        · exact mem_union_left _ (mem_filter.mpr ⟨hz,h1,h2⟩)
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,h2⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,h1⟩))
    have hL : L.card ≤ d := hAb _ (hyA i)
    have hR : R.card ≤ d := hAb _ (hxA _)
    have h := (card_le_card sub).trans (card_union_le ..)
    have h' := card_union_le L R
    dsimp [b]
    omega
  have column (z : V) (hz : z ∈ B) (w : Fin b ↪ V) (hw : ∀ i,w i ∈ A) :
      (univ.filter (fun i : Fin b => ¬G.Adj (w i) z)).card ≤ d := by
    apply (card_le_card_of_injOn w (t := A.filter (fun a => ¬G.Adj z a)) ?_ w.injective.injOn).trans (hBA z hz)
    intro i hi
    exact mem_filter.mpr ⟨hw i,fun h => (mem_filter.mp hi).2 h.symm⟩
  have hall : ∀ s : Finset (Fin b), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    by_cases hs : s.card ≤ 2*d
    · have hti : (t i).card ≤ (s.biUnion t).card := card_le_card
        (fun z hz => mem_biUnion.mpr ⟨i,hi,hz⟩)
      have hrow := row i
      omega
    · have hsub : B ⊆ s.biUnion t := by
        intro z hz
        by_contra hnot
        have h1 := column z hz y hyA
        let w : Fin b ↪ V := ⟨fun j => x (finRotate b j), x.injective.comp (finRotate b).injective⟩
        have h2 := column z hz w (fun j => hxA _)
        let L := univ.filter (fun j : Fin b => ¬G.Adj (y j) z)
        let R := univ.filter (fun j : Fin b => ¬G.Adj (x (finRotate b j)) z)
        have sub : s ⊆ L ∪ R := by
          intro j hj
          by_cases hL : G.Adj (y j) z
          · apply mem_union_right
            apply mem_filter.mpr
            refine ⟨mem_univ _,?_⟩
            intro hR
            exact hnot (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hz,hL,hR⟩⟩)
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hL⟩)
        have hc := (card_le_card sub).trans (card_union_le ..)
        change L.card ≤ d at h1
        change R.card ≤ d at h2
        omega
      exact (show s.card ≤ b by simpa using card_le_univ s).trans (card_le_card hsub)
  obtain ⟨z,hz,hzt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let z' : Fin b ↪ V := ⟨z,hz⟩
  have hzB (i) : z' i ∈ B := (mem_filter.mp (hzt i)).1
  have hyz (i) : G.Adj (y i) (z' i) := (mem_filter.mp (hzt i)).2.1
  have hzx (i) : G.Adj (z' i) (x (finRotate b i)) := (mem_filter.mp (hzt i)).2.2.symm
  rw [←htotal]
  apply MatchingSplice.cycle_of_slots G hb2 hk x z' y
  · intro i j _ _ hij
    exact y.injective hij
  · exact hxy
  · intro i j he
    exact Finset.disjoint_left.mp hAB (hxA i) (he ▸ hzB j)
  · intro i j _ he
    exact Finset.disjoint_left.mp hAB (hyA i) (he ▸ hzB j)
  · exact hedge
  · intro i hi
    rw [same i hi]
    exact hyz i
  · intro i _
    exact hyz i
  · exact hzx

end EC3Matching

theorem OMA.solution :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R1_H2_R1.H2 := by
  intro m d G _ A B₀
  exact EC3Matching.matching_spliced_cycle m d G A B₀
