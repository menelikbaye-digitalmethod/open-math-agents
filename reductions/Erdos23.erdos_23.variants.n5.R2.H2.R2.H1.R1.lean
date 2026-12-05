import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2

/-! Reduce the order-23 upper bound to a five-class integer inequality and
maximal triangle-free graphs for which deleting any one vertex still leaves
a graph that does not map to the pentagon. The cut calculation specializes
the one-vertex argument of the order-25 reduction in PR 7245. The ordered
edge conversion follows PR 114203 and the deletion identity is from PR 4581. -/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R1
open Finset SimpleGraph
open scoped Classical

/-- The five possible cuts after removing a vertex, with 22 vertices left. -/
def H1 : Prop := ∀ a t : Fin 5 → ℕ, (∑ i, a i) = 22 → t ≤ a →
  ∃ i, a i*a (i+1) + min (t i+t (i+1)+t (i+3)) (t (i+2)+t (i+4)) ≤ 20+t i*t (i+1)

/-- Maximal graphs whose every one-vertex deletion fails to map to the pentagon. -/
def H2 : Prop := ∀ G : SimpleGraph (Fin 23),
  Maximal (fun T : SimpleGraph (Fin 23) => T.CliqueFree 3) G →
  (∀ x : Fin 23, ¬ ∃ g : Fin 23 → Fin 5, ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
    g u+1=g v ∨ g v+1=g u) →
  ∃ c : Fin 23 → Bool, (∑ i, ∑ j,
    if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 20

lemma exceptional (cert : H1) (G : SimpleGraph (Fin 23)) (tri : G.CliqueFree 3)
    (x : Fin 23) (g : Fin 23 → Fin 5)
    (hom : ∀ u v, u ≠ x → v ≠ x → G.Adj u v → g u+1=g v ∨ g v+1=g u) :
    ∃ f : Fin 23 → Bool, (∑ u, ∑ v, if G.Adj u v ∧ f u=f v then 1 else 0) ≤ (40:ℕ) := by
  classical
  let W := univ.erase x
  let tag (i : Fin 5) (u : Fin 23) : ℕ := if g u=i then 1 else 0
  let nbr (i : Fin 5) (u : Fin 23) : ℕ := if G.Adj x u then tag i u else 0
  let a (i : Fin 5) := ∑ u ∈ W, tag i u
  let t (i : Fin 5) := ∑ u ∈ W, nbr i u
  have total : ∑ i, a i = 22 := by
    dsimp [a]
    rw [sum_comm]
    simp [tag,W]
  have sub (i u) : nbr i u ≤ tag i u := by by_cases h : G.Adj x u <;> simp [nbr,h]
  obtain ⟨i,small⟩ := cert a t total (fun i => sum_le_sum fun u _ => sub i u)
  let paint (i j : Fin 5) : Bool := decide (j=i ∨ j=i+1 ∨ j=i+3)
  have onlyPair : ∀ i j k : Fin 5, (j+1=k ∨ k+1=j) → paint i j=paint i k →
      (j=i ∧ k=i+1) ∨ (j=i+1 ∧ k=i) := by decide
  let col (u : Fin 23) := paint i (g u)
  let cost (u v : Fin 23) : ℕ := if G.Adj u v ∧ col u=col v then 1 else 0
  have bound (u) (hu : u∈W) (v) (hv : v∈W) :
      cost u v + (nbr i u*nbr (i+1) v + nbr (i+1) u*nbr i v) ≤
      tag i u*tag (i+1) v + tag (i+1) u*tag i v := by
    by_cases good : G.Adj u v ∧ col u=col v
    · have no : ¬(G.Adj x u ∧ G.Adj x v) :=
        fun h => tri _ (is3Clique_triple_iff.mpr ⟨h.1,h.2,good.1⟩)
      have vanish (j k : Fin 5) : nbr j u*nbr k v = 0 := by
        by_cases e : G.Adj x u
        · simp [nbr,e, show ¬G.Adj x v from fun ev => no ⟨e,ev⟩]
        · simp [nbr,e]
      rw [vanish,vanish]
      rcases onlyPair i _ _ (hom _ _ (mem_erase.mp hu).1 (mem_erase.mp hv).1 good.1) good.2 with hh|hh <;>
        simp [cost,good,tag,hh.1,hh.2]
    · simp only [cost,if_neg good,zero_add]
      exact Nat.add_le_add (Nat.mul_le_mul (sub ..) (sub ..)) (Nat.mul_le_mul (sub ..) (sub ..))
  have box (p q : Fin 23 → ℕ) :
      (∑ u ∈ W, ∑ v ∈ W, p u*q v) = (∑ u ∈ W,p u)*(∑ v ∈ W,q v) := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
  have core := sum_le_sum (s := W) (fun u hu => sum_le_sum (s := W) (fun v hv => bound u hu v hv))
  simp only [sum_add_distrib,box] at core
  change _ + (t i*t (i+1)+t (i+1)*t i) ≤ a i*a (i+1)+a (i+1)*a i at core
  rw [Nat.mul_comm (t (i+1)), Nat.mul_comm (a (i+1))] at core
  let count (b : Bool) := ∑ u ∈ W, if G.Adj x u ∧ b=col u then (1:ℕ) else 0
  have rows : ∀ i j : Fin 5,
      (if true=paint i j then 1 else 0) =
        (if j=i then 1 else 0)+(if j=i+1 then 1 else 0)+(if j=i+3 then 1 else (0:ℕ)) ∧
      (if false=paint i j then 1 else 0) =
        (if j=i+2 then 1 else 0)+(if j=i+4 then 1 else (0:ℕ)) := by decide
  have ct : count true = t i + t (i+1) + t (i+3) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj x u
    · simpa [col,tag,nbr,h] using (rows i (g u)).1
    · simp [h,nbr]
  have cf : count false = t (i+2)+t (i+4) := by
    simp only [count,t,←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases h : G.Adj x u
    · simpa [col,tag,nbr,h] using (rows i (g u)).2
    · simp [h,nbr]
  obtain ⟨b,hb⟩ : ∃ b, count b = min (t i + t (i+1)+t (i+3)) (t (i+2)+t (i+4)) := by
    rw [←ct,←cf]
    rcases le_total (count true) (count false) with h|h
    · exact ⟨true,(min_eq_left h).symm⟩
    · exact ⟨false,(min_eq_right h).symm⟩
  let f (u : Fin 23) := if u=x then b else col u
  let w (u v : Fin 23) : ℕ := if G.Adj u v ∧ f u=f v then 1 else 0
  have sy (u v) : w u v=w v u := by simp [w,G.adj_comm u v,eq_comm]
  have parts := OMA.R_Erdos23_erdos_23_variants_n5_R2.erase_total univ (mem_univ x) w sy (by simp [w])
  have row : (∑ u ∈ W,w x u) = count b := by
    apply sum_congr rfl
    intro u hu
    simp [w,f,(mem_erase.mp hu).1]
  have keep : (∑ u ∈ W,∑ v ∈ W,w u v) = ∑ u ∈ W,∑ v ∈ W,cost u v := by
    apply sum_congr rfl
    intro u hu
    apply sum_congr rfl
    intro v hv
    simp [w,cost,f,(mem_erase.mp hu).1,(mem_erase.mp hv).1]
  change (∑ u,∑ v,w u v) = (∑ u ∈ W,∑ v ∈ W,w u v)+2*(∑ u ∈ W,w x u) at parts
  rw [keep,row,hb] at parts
  exact ⟨f,by change (∑ u,∑ v,w u v) ≤ 40; omega⟩

private lemma twice_cost (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] (c : Fin 23 → Bool) :
    (∑ i,∑ j, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) =
    2 * ∑ i,∑ j, if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0 := by
  let w (i j : Fin 23) := if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0
  have split (i j) : (if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)=w i j+w j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [w,h,not_lt_of_gt h]
    · simp [w]
    · simp [w,h,not_lt_of_gt h,G.adj_comm j i,eq_comm (a:=c j) (b:=c i)]
  change _ = 2 * ∑ i,∑ j, w i j
  simp_rw [split,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => w j i)]
  omega


theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2.H1 := by
  intro cert rest K tri
  obtain ⟨G,sub,maximal⟩ := Finite.exists_le_maximal (p:=fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) tri
  have cut : ∃ c : Fin 23 → Bool, (∑ i, ∑ j,
      if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 20 := by
    by_cases h : ∃ (x : Fin 23) (g : Fin 23 → Fin 5), ∀ u v, u ≠ x → v ≠ x → G.Adj u v →
        g u+1=g v ∨ g v+1=g u
    · obtain ⟨x,g,hom⟩ := h
      obtain ⟨c,hc⟩ := exceptional cert G maximal.1 x g hom
      have hh := twice_cost G c
      exact ⟨c,by omega⟩
    · exact rest G maximal (fun x ⟨g,hg⟩ => h ⟨x,g,hg⟩)
  obtain ⟨c,hc⟩ := cut
  refine ⟨c,le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) hc⟩
  by_cases h : i<j ∧ K.Adj i j ∧ c i=c j
  · rw [if_pos h,if_pos ⟨h.1,sub h.2.1,h.2.2⟩]
  · rw [if_neg h]
    exact Nat.zero_le _

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H1_R1
