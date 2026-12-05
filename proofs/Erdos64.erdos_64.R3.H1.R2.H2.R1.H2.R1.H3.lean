import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1

import Mathlib.Algebra.BigOperators.Fin

/-!
# Girth with one-sided degree deficit

Every bipartite graph on 2 to 68 vertices with total deficit at most four
from degree three, concentrated in one colour, contains a 4-, 6-, 8- or
16-cycle. With girth at least ten the cycle supplied is a 16-cycle.

More precisely, if all four cycles are absent, the full-degree side A and the
opposite side B satisfy 39 ≤ |A| + D and 117 ≤ 3|B| + 4D, with D the actual
total degree deficit. In particular the corresponding verified order limits are
77, 75, 73, 70 and 68 as D rises from zero to four.

The rooted tree and disjoint path lemmas come from the parent reduction.
The counts here charge deficiencies at distinct levels only once and do
not assume the graph is connected.
-/

namespace CleanHexGeometry
open SimpleGraph Finset OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.SmallCycles
open scoped Classical

/-- A signed, rooted Moore bound. The contribution of a degree excess (or a
negative defect) at distances zero through three is respectively 10, 5, 2, 1.
There is no bound on the graph order or its degrees in this inequality. -/
theorem colorMooreBound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool) (x : V)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) :
    let w := fun n : ℕ => if n = 0 then (10 : ℤ) else if n = 1 then 5 else if n = 2 then 2 else if n = 3 then 1 else 0
    31 + (∑ v, w (G.dist x v) * ((G.degree v : ℤ) - 3)) ≤
      ((univ.filter (fun v => c v = c x)).card : ℤ) := by
  classical
  let S := fun n => univ.filter (fun v => G.dist x v = n)
  let D := fun v => (G.degree v : ℤ) - 3
  let w := fun n : ℕ => if n = 0 then (10 : ℤ) else if n = 1 then 5 else if n = 2 then 2 else if n = 3 then 1 else 0
  change 31 + (∑ v, w (G.dist x v) * D v) ≤ _
  have zero : S 0 = {x} := by
    ext v
    simp only [S, mem_filter, mem_univ, true_and, mem_singleton]
    exact (conn x v).dist_eq_zero_iff.trans eq_comm
  have first : S 1 = G.neighborFinset x := by ext v; simp [S]
  have recur (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) :
      ((S (i+1)).card : ℤ) = 2 * (S i).card + ∑ v ∈ S i, D v := by
    have natEq := sphereRecurrence G conn c x i lo (fun v p hp => by have := short v p hp; omega)
    change (S (i+1)).card + (S i).card = ∑ v ∈ S i, G.degree v at natEq
    have intEq : ((S (i+1)).card : ℤ) + (S i).card = ∑ v ∈ S i, (G.degree v : ℤ) := by
      exact_mod_cast natEq
    simp [D, Finset.sum_sub_distrib]
    omega
  have eq1 := recur 1 (by decide) (by decide)
  have eq2 := recur 2 (by decide) (by decide)
  have eq3 := recur 3 (by decide) (by decide)
  change ((S 2).card : ℤ) = _ at eq1
  change ((S 3).card : ℤ) = _ at eq2
  change ((S 4).card : ℤ) = _ at eq3
  have layer (i : ℕ) : (∑ v, if G.dist x v = i then D v else 0) = ∑ v ∈ S i, D v := by
    rw [← Finset.sum_filter]
  have coeff (v : V) : w (G.dist x v) * D v =
      10 * (if G.dist x v = 0 then D v else 0) + 5 * (if G.dist x v = 1 then D v else 0) +
      2 * (if G.dist x v = 2 then D v else 0) + (if G.dist x v = 3 then D v else 0) := by
    dsimp only [w]; split_ifs <;> omega
  have total : (∑ v, w (G.dist x v) * D v) =
      10 * D x + 5 * (∑ v ∈ S 1, D v) + 2 * (∑ v ∈ S 2, D v) + ∑ v ∈ S 3, D v := by
    simp_rw [coeff, Finset.sum_add_distrib, ← Finset.mul_sum, layer, zero, Finset.sum_singleton]
  have disj (i j : ℕ) (ne : i ≠ j) : Disjoint (S i) (S j) := by
    exact disjoint_left.mpr (by simp [S]; grind)
  have size : (S 0).card + (S 2).card + (S 4).card ≤ (univ.filter (fun v => c v = c x)).card := by
    rw [← card_union_of_disjoint (disj 0 2 (by decide)), ← card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨disj 0 4 (by decide), disj 2 4 (by decide)⟩)]
    apply card_le_card
    intro v hv
    apply mem_filter.mpr
    refine ⟨mem_univ _, ((evenDistIff c (conn x v)).mp ?_).symm⟩
    simp only [S, mem_union, mem_filter, mem_univ, true_and] at hv
    rcases hv with (h|h)|h <;> rw [h] <;> decide
  have degree1 : (S 1).card = G.degree x := by rw [first, card_neighborFinset_eq_degree]
  rw [zero, card_singleton] at size
  rw [total]
  dsimp only [D] at *
  omega

end CleanHexGeometry

namespace CleanHexGeometry
open SimpleGraph Finset OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.SmallCycles
open scoped Classical

theorem paidBranchGrowth {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool) {u a : V} (ua : G.Adj u a) (i : ℕ) (hi : i ≤ 2)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) :
    let T := fun j => univ.filter (fun z => G.dist u z = j+1 ∧ G.dist a z = j)
    2 * (T i).card ≤ (T (i+1)).card + ∑ z ∈ T i, (3 - G.degree z) := by
  classical
  let T := fun j => univ.filter (fun z => G.dist u z = j+1 ∧ G.dist a z = j)
  change 2 * (T i).card ≤ (T (i+1)).card + ∑ z ∈ T i, (3 - G.degree z)
  have mem {j z} : z ∈ T j ↔ G.dist u z = j+1 ∧ G.dist a z = j := by simp [T]
  have forward (z : V) (hz : z ∈ T i) : 2 ≤ ((T (i+1)).filter (G.Adj z)).card + (3 - G.degree z) := by
    obtain ⟨du, da⟩ := mem.mp hz
    obtain ⟨b, hb, uniq⟩ := uniquePredecessor (conn u z) du
      (fun v p hp => by have := short v p hp; omega)
    have incl : (G.neighborFinset z).erase b ⊆ (T (i+1)).filter (G.Adj z) := by
      intro w hw
      obtain ⟨ne, e⟩ := Finset.mem_erase.mp hw
      have zw := (G.mem_neighborFinset z w).mp e
      have diff := adjacentLevels c (conn u z) zw
      have up : G.dist u w = i+2 := by
        by_contra fail
        exact ne (uniq w ⟨zw, by omega⟩)
      have delta := adjacentLevels c (conn a z) zw
      have ref := adjacentLevels c (conn w u) ua
      rw [G.dist_comm (u := w) (v := u), G.dist_comm (u := w) (v := a)] at ref
      exact mem_filter.mpr ⟨mem.mpr ⟨up, by omega⟩, zw⟩
    have low := Finset.pred_card_le_card_erase (s := G.neighborFinset z) (a := b)
    rw [card_neighborFinset_eq_degree] at low
    have := card_le_card incl
    omega
  have backward (w : V) (hw : w ∈ T (i+1)) :
      ((T i).filter (fun z => G.Adj z w)).card ≤ 1 := by
    obtain ⟨b, _, uniq⟩ := uniquePredecessor (conn u w) (mem.mp hw).1
      (fun v p hp => by have := short v p hp; omega)
    apply card_le_one.mpr
    intro z hz z' hz'
    obtain ⟨zT, e⟩ := mem_filter.mp hz
    obtain ⟨zT', e'⟩ := mem_filter.mp hz'
    exact (uniq z ⟨e.symm, (mem.mp zT).1⟩).trans (uniq z' ⟨e'.symm, (mem.mp zT').1⟩).symm
  have left := Finset.sum_le_sum (s := T i) forward
  have right := Finset.sum_le_sum (s := T (i+1)) backward
  have cross := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := T i) (t := T (i+1)) G.Adj
  change (∑ z ∈ T i, ((T (i+1)).filter (G.Adj z)).card) =
    ∑ w ∈ T (i+1), ((T i).filter (fun z => G.Adj z w)).card at cross
  simp only [sum_const, smul_eq_mul, Nat.mul_one] at left right
  rw [sum_add_distrib, cross] at left
  omega

/-- One first-step cone has eight available leaf slots. Missing degrees
at its first three levels cost respectively four, two and one slots. -/
theorem paidEight {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (c : G.Coloring Bool) {u a : V} (ua : G.Adj u a)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) :
    let T := fun j => univ.filter (fun z => G.dist u z = j+1 ∧ G.dist a z = j)
    let loss := fun j => ∑ z ∈ T j, (3 - G.degree z)
    8 ≤ min 8 (T 3).card + 4 * loss 0 + 2 * loss 1 + loss 2 := by
  classical
  let T := fun (j : ℕ) => univ.filter (fun z => G.dist u z = j+1 ∧ G.dist a z = j)
  let loss := fun j => ∑ z ∈ T j, (3 - G.degree z)
  change 8 ≤ min 8 (T 3).card + 4 * loss 0 + 2 * loss 1 + loss 2
  have base : 1 ≤ (T 0).card := Finset.card_pos.mpr ⟨a, by simp [T, ua]⟩
  have grow (i : ℕ) (hi : i ≤ 2) : 2 * (T i).card ≤ (T (i+1)).card + loss i :=
    paidBranchGrowth G conn c ua i hi short
  have p := grow 0 (by decide)
  have q := grow 1 (by decide)
  have r := grow 2 (by decide)
  change 2 * (T 0).card ≤ (T 1).card + loss 0 at p
  change 2 * (T 1).card ≤ (T 2).card + loss 1 at q
  change 2 * (T 2).card ≤ (T 3).card + loss 2 at r
  omega

/-- For uneven first splits it suffices that the four capped cone sizes
sum to more than the pool size plus one cone capacity. -/
theorem cappedCross {V : Type*} {U A B C D : Finset V} {k : ℕ}
    (size : U.card + k < min k A.card + min k B.card + min k C.card + min k D.card)
    (ai : A ⊆ U) (bi : B ⊆ U) (ci : C ⊆ U) (di : D ⊆ U)
    (ab : Disjoint A B) (cd : Disjoint C D) :
    ((∃ z ∈ A, z ∈ C) ∧ (∃ w ∈ B, w ∈ D)) ∨
    ((∃ z ∈ A, z ∈ D) ∧ (∃ w ∈ B, w ∈ C)) := by
  classical
  have hits (X Y Z : Finset V) (xi : X ⊆ U) (yi : Y ⊆ U) (zi : Z ⊆ U)
      (xy : Disjoint X Y) (big : U.card < X.card + Y.card + Z.card) :
      (∃ z ∈ Z, z ∈ X) ∨ (∃ z ∈ Z, z ∈ Y) := by
    by_contra! miss
    have dis : Disjoint (X ∪ Y) Z := by
      apply Finset.disjoint_left.mpr
      intro z hz zz
      exact (mem_union.mp hz).elim (miss.1 z zz) (miss.2 z zz)
    have h := card_le_card (union_subset (union_subset xi yi) zi)
    rw [card_union_of_disjoint dis, card_union_of_disjoint xy] at h
    omega
  have ac := hits C D A ci di ai cd (by omega)
  have bc := hits C D B ci di bi cd (by omega)
  have ca := hits A B C ai bi ci ab (by omega)
  have da := hits A B D ai bi di ab (by omega)
  grind
end CleanHexGeometry

namespace CleanHexGeometry
open SimpleGraph Finset OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.SmallCycles
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def cone (u a : V) (j : ℕ) : Finset V := Finset.univ.filter (fun z => G.dist u z = j+1 ∧ G.dist a z = j)
def deficit (z : V) := 3 - G.degree z

/-- First neighbours and their pairs of forward children. -/
structure Fan (h : V) (k : ℕ) where
  root : Fin k ↪ V
  first : ∀ i : Fin k, Fin 2 ↪ V
  edge : ∀ i, G.Adj h (root i)
  child : ∀ i j, G.Adj (root i) (first i j)
  forward : ∀ i j, first i j ≠ h
  floor : ∀ i j, 3 ≤ G.degree (first i j)

variable {G} {h : V} {k : ℕ} (f : Fan G h k)
abbrev Fan.sector (p : Fin k × Fin 2) (j : ℕ) := cone G (f.root p.1) (f.first p.1 p.2) j
abbrev Fan.loss (p : Fin k × Fin 2) (j : ℕ) := ∑ z ∈ f.sector p j, deficit G z
abbrev Fan.slots (p : Fin k × Fin 2) := min 8 (f.sector p 3).card

theorem sectorDepth (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    {p : Fin k × Fin 2} {j : ℕ} (hj : j ≤ 3) {z : V} (mem : z ∈ f.sector p j) :
    G.dist h z = j + 2 := by
  obtain ⟨du,da⟩ := (mem_filter.mp mem).2
  exact coneDistance conn c short (f.edge _) (f.child ..) (f.forward _ _) hj du da

theorem sectorDisjoint (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    {p q : Fin k × Fin 2} (ne : p ≠ q) {j : ℕ} (hj : j ≤ 2) :
    Disjoint (f.sector p j) (f.sector q j) := by
  apply Finset.disjoint_left.mpr
  intro z zp zq
  obtain ⟨up,ap⟩ := (mem_filter.mp zp).2
  obtain ⟨uq,aq⟩ := (mem_filter.mp zq).2
  have dz := sectorDepth f conn c short (by omega : j ≤ 3) zp
  have roots : p.1 = q.1 := f.root.injective (sameFirst conn short (f.edge _) (f.edge _) (i := j+1)
    (by omega) (by omega) up uq)
  rcases p with ⟨i,a⟩
  rcases q with ⟨l,b⟩
  change i = l at roots
  subst l
  apply ne
  have ab := (f.first i).injective (sameFirst conn short (f.child i a) (f.child i b) (by omega) up ap aq)
  exact Prod.ext rfl ab

theorem totalLoss (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) (j : ℕ) (hj : j ≤ 2) :
    (∑ p, f.loss p j) ≤ ∑ v, deficit G v := by
  classical
  have dis : ((univ : Finset (Fin k × Fin 2)) : Set (Fin k × Fin 2)).PairwiseDisjoint
      (fun p => f.sector p j) := fun p _ q _ pq => sectorDisjoint f conn c short pq hj
  change (∑ p, ∑ z ∈ f.sector p j, deficit G z) ≤ _
  rw [← Finset.sum_biUnion dis]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)

theorem sectorZeroLoss (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    (p : Fin k × Fin 2) : f.loss p 0 = 0 := by
  apply sum_eq_zero
  intro z hz
  have da := (mem_filter.mp hz).2.2
  have ez := (conn _ _).dist_eq_zero_iff.mp da
  subst z
  exact Nat.sub_eq_zero_of_le (f.floor ..)

theorem sectorPaid (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) (p : Fin k × Fin 2) :
    8 ≤ f.slots p + 2 * f.loss p 1 + f.loss p 2 := by
  have cost := paidEight G conn c (f.child p.1 p.2) short
  change 8 ≤ f.slots p + 4 * f.loss p 0 + 2 * f.loss p 1 + f.loss p 2 at cost
  rw [sectorZeroLoss f conn c short p] at cost
  omega

theorem evenSectorLoss (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    (floor : ∀ v, c v = c h → 3 ≤ G.degree v) (p : Fin k × Fin 2) : f.loss p 2 = 0 := by
  apply sum_eq_zero
  intro z hz
  have dz := sectorDepth f conn c short (by decide : 2 ≤ 3) hz
  have eq := (evenDistIff c (conn h z)).mp (by rw [dz]; decide)
  exact Nat.sub_eq_zero_of_le (floor z eq.symm)

theorem oddSectorLoss (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    (floor : ∀ v, c v ≠ c h → 3 ≤ G.degree v) (p : Fin k × Fin 2) : f.loss p 1 = 0 := by
  apply sum_eq_zero
  intro z hz
  have dz := sectorDepth f conn c short (by decide : 1 ≤ 3) hz
  apply Nat.sub_eq_zero_of_le (floor z ?_)
  intro e
  have ev := (evenDistIff c (conn h z)).mpr e.symm
  rw [dz] at ev
  exact (by decide : ¬Even (1+2 : ℕ)) ev

theorem pairGivesCycle (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    {i j : Fin k} (ij : i ≠ j)
    (big : (univ.filter (fun z => G.dist h z = 5)).card + 8 <
      f.slots (i,0) + f.slots (i,1) + f.slots (j,0) + f.slots (j,1)) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 16 := by
  classical
  let U := univ.filter (fun z => G.dist h z = 5)
  have within (p : Fin k × Fin 2) : f.sector p 3 ⊆ U := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,sectorDepth f conn c short (by decide : 3 ≤ 3) hz⟩
  have sep (i : Fin k) : Disjoint (f.sector (i,0) 3) (f.sector (i,1) 3) := by
    apply Finset.disjoint_left.mpr
    intro z z0 z1
    obtain ⟨dx,da⟩ := (mem_filter.mp z0).2
    have db := (mem_filter.mp z1).2.2
    exact (by decide : (0:Fin 2) ≠ 1) ((f.first i).injective
      (sameFirst conn short (f.child i 0) (f.child i 1) (by decide : 3 ≤ 3) dx da db))
  have mk {a b : Fin 2} (ab : a ≠ b)
      (both : (∃ z ∈ f.sector (i,0) 3, z ∈ f.sector (j,a) 3) ∧
        (∃ w ∈ f.sector (i,1) 3, w ∈ f.sector (j,b) 3)) :
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 16 := by
    obtain ⟨⟨z,iz,jz⟩,w,iw,jw⟩ := both
    refine ⟨z,crossingSixteen conn c short (f.edge i) (f.edge j) (f.root.injective.ne ij)
      (f.child i 0) (f.child i 1) (f.forward _ _) (f.forward _ _) ((f.first i).injective.ne (by decide))
      (f.child j a) (f.child j b) (f.forward _ _) (f.forward _ _) ((f.first j).injective.ne ab)
      (mem_filter.mp iz).2 (mem_filter.mp iw).2 (mem_filter.mp jz).2 (mem_filter.mp jw).2⟩
  exact (cappedCross big (within _) (within _) (within _) (within _) (sep i) (sep j)).elim
    (mk (by decide)) (mk (by decide))

end
end CleanHexGeometry

namespace CleanHexGeometry
open SimpleGraph Finset OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.SmallCycles
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem sphereSlots (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) (h : V)
    (root : 3 ≤ G.degree h) (clean : ∀ z, G.Adj h z → 3 ≤ G.degree z) :
    let S := fun j => univ.filter (fun z => G.dist h z = j)
    15 + (S 5).card ≤ (univ.filter (fun z => c z ≠ c h)).card + ∑ z ∈ S 2, deficit G z := by
  classical
  let S := fun j => univ.filter (fun z => G.dist h z = j)
  change 15 + (S 5).card ≤ _ + ∑ z ∈ S 2, deficit G z
  have one : S 1 = G.neighborFinset h := by ext z; simp [S]
  have size : 3 ≤ (S 1).card := by simpa [one] using root
  have recu (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 2) :
      (S (j+1)).card + (S j).card = ∑ z ∈ S j, G.degree z :=
    sphereRecurrence G conn c h j lo (fun v p hp => by have := short v p hp; omega)
  have first := Finset.sum_le_sum (s := S 1) (fun z hz => clean z
    ((G.mem_neighborFinset ..).mp (one ▸ hz)))
  simp only [sum_const, smul_eq_mul] at first
  have second := Finset.sum_le_sum (s := S 2) (fun z _ =>
    (show 3 ≤ G.degree z + deficit G z by unfold deficit; omega))
  simp only [sum_const, smul_eq_mul, sum_add_distrib] at second
  have r1 := recu 1 (by decide) (by decide)
  have r2 := recu 2 (by decide) (by decide)
  change (S 2).card + (S 1).card = _ at r1
  change (S 3).card + (S 2).card = _ at r2
  have disj (i j : ℕ) (ij : i ≠ j) : Disjoint (S i) (S j) := by
    apply Finset.disjoint_left.mpr
    intro z zi zj
    exact ij (((mem_filter.mp zi).2).symm.trans (mem_filter.mp zj).2)
  have incl : ((S 1 ∪ S 3) ∪ S 5) ⊆ univ.filter (fun z => c z ≠ c h) := by
    intro z hz
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun eq => ?_⟩
    have e := (evenDistIff c (conn h z)).mpr eq.symm
    simp only [S,mem_union,mem_filter,mem_univ,true_and] at hz
    obtain ⟨m,em⟩ := e
    omega
  have cnt := card_le_card incl
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨disj 1 5 (by decide),
    disj 3 5 (by decide)⟩), card_union_of_disjoint (disj 1 3 (by decide))] at cnt
  omega

/-- In the absence of a sixteen-cycle, the three pairs of branches give a
fifth-sphere lower bound that retains the actual total deficit. -/
theorem threeBranchLowerBound (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    {h : V} (f : Fan G h 3) (floor : ∀ v, c v = c h → 3 ≤ G.degree v)
    (none : ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 16) :
    72 ≤ 3 * (univ.filter (fun z => G.dist h z = 5)).card + 4 * ∑ v, deficit G v := by
  classical
  have each (p : Fin 3 × Fin 2) : 8 ≤ f.slots p + 2 * f.loss p 1 := by
    have b := sectorPaid f conn c short p
    rw [evenSectorLoss f conn c short floor p] at b
    omega
  have tot := sum_le_sum (s := (univ : Finset (Fin 3 × Fin 2))) (fun p _ => each p)
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, card_univ, Fintype.card_prod,
    Fintype.card_fin] at tot
  have cost := totalLoss f conn c short 1 (by decide)
  have sum : 48 ≤ (∑ p, f.slots p) + 2 * ∑ v, deficit G v := by omega
  rw [Fintype.sum_prod_type] at sum
  simp only [Fin.sum_univ_three,Fin.sum_univ_two] at sum
  have small (i j : Fin 3) (ne : i ≠ j) :
      f.slots (i,0) + f.slots (i,1) + f.slots (j,0) + f.slots (j,1) ≤
        (univ.filter (fun z => G.dist h z = 5)).card + 8 := by
    by_contra! big
    exact none (pairGivesCycle f conn c short ne (by omega))
  have x := small 0 1 (by decide)
  have y := small 0 2 (by decide)
  have z := small 1 2 (by decide)
  omega

/-- Distance-two deficits and the particular distance-four deficits used for
the terminal counts are disjoint charges to the same budget. -/
theorem separateLosses (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    {h : V} {k : ℕ} (f : Fan G h k) :
    (∑ z ∈ univ.filter (fun z => G.dist h z = 2), deficit G z) +
      (∑ p, f.loss p 2) ≤ ∑ z, deficit G z := by
  classical
  let S := univ.filter (fun z => G.dist h z = 2)
  let T := univ.biUnion (fun p => f.sector p 2)
  have dis : ((univ : Finset (Fin k × Fin 2)) : Set (Fin k × Fin 2)).PairwiseDisjoint
      (fun p => f.sector p 2) := fun p _ q _ pq => sectorDisjoint f conn c short pq (by decide)
  change (∑ z ∈ S, deficit G z) + (∑ p, ∑ z ∈ f.sector p 2, deficit G z) ≤ _
  rw [← Finset.sum_biUnion dis]
  have apart : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro z zS zT
    obtain ⟨p,_,member⟩ := mem_biUnion.mp zT
    have four := sectorDepth f conn c short (by decide : 2 ≤ 3) member
    have two : G.dist h z = 2 := (mem_filter.mp zS).2
    omega
  exact (Finset.sum_union apart (f := deficit G)).ge.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp))

/-- Two branches charge deficits at depths two and four only once. -/
theorem twoBranchLowerBound (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    {h : V} (f : Fan G h 2) (floor : ∀ v, c v ≠ c h → 3 ≤ G.degree v)
    (none : ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 16) :
    24 + (∑ z ∈ univ.filter (fun z => G.dist h z = 2), deficit G z) ≤
      (univ.filter (fun z => G.dist h z = 5)).card + ∑ v, deficit G v := by
  classical
  have each (p : Fin 2 × Fin 2) : 8 ≤ f.slots p + f.loss p 2 := by
    have b := sectorPaid f conn c short p
    rw [oddSectorLoss f conn c short floor p] at b
    omega
  have tot := sum_le_sum (s := (univ : Finset (Fin 2 × Fin 2))) (fun p _ => each p)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_prod,
    Fintype.card_fin] at tot
  have cost := separateLosses conn c short f
  have sum : 32 + (∑ z ∈ univ.filter (fun z => G.dist h z = 2), deficit G z) ≤
      (∑ p, f.slots p) + ∑ v, deficit G v := by omega
  rw [Fintype.sum_prod_type] at sum
  simp only [Fin.sum_univ_two] at sum
  by_contra! small
  apply none (pairGivesCycle f conn c short (i := 0) (j := 1) (by decide) (by omega))

end
end CleanHexGeometry

namespace CleanHexGeometry
open SimpleGraph Finset OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.SmallCycles
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem selectVertices {k : ℕ} (S : Finset V) (enough : k ≤ S.card) :
    ∃ e : Fin k ↪ V, ∀ i, e i ∈ S := by
  obtain ⟨T, sub, card⟩ := Finset.exists_subset_card_eq enough
  let e := (T.equivFinOfCardEq card).symm.toEmbedding
  exact ⟨e.trans (Function.Embedding.subtype (· ∈ T)),fun i => sub (e i).property⟩

theorem buildFan {h : V} {k : ℕ} (R : Finset V) (enough : k ≤ R.card)
    (rows : ∀ u ∈ R, G.Adj h u ∧ 3 ≤ G.degree u ∧ ∀ a, G.Adj u a → a ≠ h → 3 ≤ G.degree a) :
    Nonempty (Fan G h k) := by
  classical
  obtain ⟨root,mem⟩ := selectVertices R enough
  have next (i : Fin k) : ∃ e : Fin 2 ↪ V, ∀ j, e j ∈ (G.neighborFinset (root i)).erase h := by
    apply selectVertices
    have bound := pred_card_le_card_erase (s := G.neighborFinset (root i)) (a := h)
    rw [card_neighborFinset_eq_degree] at bound
    have := (rows _ (mem i)).2.1
    omega
  choose child inside using next
  have spec (i j) : G.Adj (root i) (child i j) ∧ child i j ≠ h := by
    simpa only [mem_erase,mem_neighborFinset,and_comm] using inside i j
  exact ⟨⟨root,child,fun i => (rows _ (mem i)).1,fun i j => (spec i j).1,
    fun i j => (spec i j).2,fun i j => (rows _ (mem i)).2.2 _ (spec i j).1 (spec i j).2⟩⟩

/-- A bound for the healthy colour class, independent of graph order. -/
theorem healthySide (conn : G.Connected) (c : G.Coloring Bool)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    (x : V) (floor : ∀ v, c v = c x → 3 ≤ G.degree v)
    (budget : (∑ v, deficit G v) ≤ 4) :
    11 ≤ (univ.filter (fun v => c v = c x)).card := by
  classical
  let weight (n : ℕ) : ℤ := if n = 0 then 10 else if n = 1 then 5 else if n = 2 then 2 else if n = 3 then 1 else 0
  have moore := colorMooreBound G conn c x short
  change 31 + ∑ v, weight (G.dist x v) * ((G.degree v : ℤ)-3) ≤ _ at moore
  have term (v : V) (_ : v ∈ (univ : Finset V)) :
      -(5 : ℤ) * (deficit G v : ℤ) ≤ weight (G.dist x v) * ((G.degree v : ℤ)-3) := by
    by_cases good : 3 ≤ G.degree v
    · have zero : deficit G v = 0 := Nat.sub_eq_zero_of_le good
      rw [zero]
      dsimp only [weight]
      split_ifs <;> omega
    · have ne : x ≠ v := by rintro rfl; exact good (floor x rfl)
      have dist := (conn x v).pos_dist_of_ne ne
      have eq : (deficit G v : ℤ) = 3 - (G.degree v : ℤ) := by
        unfold deficit; omega
      rw [eq]
      dsimp only [weight]
      split_ifs <;> omega
  have sum := sum_le_sum term
  rw [← Finset.mul_sum] at sum
  have cap : (∑ v, (deficit G v : ℤ)) ≤ 4 := by exact_mod_cast budget
  omega

theorem uniqueShortCommon (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    {a b x y : V} (ab : a ≠ b) (ax : G.Adj a x) (bx : G.Adj b x)
    (ay : G.Adj a y) (by' : G.Adj b y) : x = y := by
  by_contra ne
  let p := Walk.cons ax bx.symm.toWalk
  let q := Walk.cons ay by'.symm.toWalk
  have hp : p.IsPath := by simp [p, Adj.toWalk, ax.ne, ab, bx.ne.symm]
  have hq : q.IsPath := by simp [q, Adj.toWalk, ay.ne, ab, by'.ne.symm]
  obtain ⟨r, hr, len⟩ := OMA.R_Erdos64_erdos_64_R3_H1_R2.joinTerminalPaths p q hp hq (by
    intro z l h
    simp only [p, q, Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons] at l h
    grind) (by change 3 ≤ 2 + 2; decide)
  have e : r.length = 4 := len
  have := short a r hr
  omega

theorem crowdedBound (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    (P : Finset V) (cap : P.card ≤ 8) :
    (univ.filter (fun v => 2 ≤ ((G.neighborFinset v) ∩ P).card)).card ≤ 28 := by
  classical
  let Q := univ.filter (fun v => 2 ≤ ((G.neighborFinset v) ∩ P).card)
  have ex (q : Q) : ∃ R ⊆ G.neighborFinset q.val ∩ P, R.card = 2 :=
    exists_subset_card_eq (mem_filter.mp q.property).2
  choose R sub size using ex
  have inj : Function.Injective R := by
    intro x y eq
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by rw [size x]; decide : 1 < (R x).card)
    have p (v) (m : v ∈ R x) : G.Adj v x.val ∧ G.Adj v y.val := by
      have h₁ := (mem_inter.mp (sub x m)).1
      have h₂ := (mem_inter.mp (sub y (eq ▸ m))).1
      exact ⟨((G.mem_neighborFinset ..).mp h₁).symm, ((G.mem_neighborFinset ..).mp h₂).symm⟩
    exact Subtype.ext (uniqueShortCommon short ab (p a ha).1 (p b hb).1 (p a ha).2 (p b hb).2)
  have dest (q : Q) : R q ∈ P.powersetCard 2 :=
    mem_powersetCard.mpr ⟨fun _ m => (mem_inter.mp (sub q m)).2,size q⟩
  let phi : Q → P.powersetCard 2 := fun q => ⟨R q,dest q⟩
  have cnt := Fintype.card_le_of_injective phi (fun x y e => inj (congrArg Subtype.val e))
  simp only [Fintype.card_coe,card_powersetCard] at cnt
  exact cnt.trans ((Nat.choose_le_choose 2 cap).trans_eq (by decide))

end
end CleanHexGeometry

namespace CleanHexGeometry
open SimpleGraph Finset OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.SmallCycles
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Separate color classes are forced to be large, independently of the graph order. -/
theorem connectedPartBounds (conn : G.Connected) (c : G.Coloring Bool)
    (b : Bool) (existsHealthy : ∃ v, c v = b)
    (floor : ∀ v, c v = b → 3 ≤ G.degree v)
    (budget : (∑ v, deficit G v) ≤ 4)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    (none : ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 16) :
    39 ≤ (univ.filter (fun v => c v = b)).card + ∑ v, deficit G v ∧
    117 ≤ 3 * (univ.filter (fun v => c v ≠ b)).card + 4 * ∑ v, deficit G v := by
  classical
  let A := univ.filter (fun v => c v = b)
  let B := univ.filter (fun v => c v ≠ b)
  let F := univ.filter (fun v => G.degree v < 3)
  let P := F.biUnion (fun v => G.neighborFinset v)
  have fsize : F.card ≤ 4 := by
    have count := Finset.sum_le_sum (s := F) (fun v hv =>
      (show 1 ≤ deficit G v by have := (mem_filter.mp hv).2; unfold deficit; omega))
    simp only [sum_const, smul_eq_mul,Nat.mul_one] at count
    exact (count.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp))).trans budget
  have psize : P.card ≤ 8 := by
    have each (u : V) (hu : u ∈ F) : (G.neighborFinset u).card ≤ 2 := by
      rw [card_neighborFinset_eq_degree]
      exact Nat.le_of_lt_succ (mem_filter.mp hu).2
    have bound := card_biUnion_le_card_mul F (fun v => G.neighborFinset v) 2 each
    change (F.biUnion (fun v => G.neighborFinset v)).card ≤ 8
    omega
  have clean (u : V) (up : u ∉ P) (v : V) (uv : G.Adj u v) : 3 ≤ G.degree v := by
    by_contra! low
    apply up
    exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,low⟩,(G.mem_neighborFinset ..).mpr uv.symm⟩
  have color2 (h u a : V) (hu : G.Adj h u) (ua : G.Adj u a) : c h = c a := by
    have e := c.valid hu
    have e' := c.valid ua
    exact (show ∀ x y z : Bool, x ≠ y → y ≠ z → x = z by decide) _ _ _ e e'
  have opposite : 117 ≤ 3 * B.card + 4 * ∑ v, deficit G v := by
    obtain ⟨x,hx⟩ := existsHealthy
    have asize := healthySide conn c short x (fun v hv => floor v (hv.trans hx)) budget
    rw [hx] at asize
    have outside : ¬ A ⊆ P := fun sub => by have := card_le_card sub; change 11 ≤ A.card at asize; omega
    obtain ⟨h,ha,hp⟩ := Finset.not_subset.mp outside
    have hc := (mem_filter.mp ha).2
    have root := floor h hc
    obtain ⟨f⟩ := buildFan (k := 3) (G.neighborFinset h) (by simpa using root) (by
      intro u m
      have hu := (G.mem_neighborFinset ..).mp m
      exact ⟨hu, clean h hp u hu,fun a ua _ => floor a ((color2 h u a hu ua).symm.trans hc)⟩)
    have pool := sphereSlots conn c short h root (clean h hp)
    have free : ∑ z ∈ univ.filter (fun z => G.dist h z = 2), deficit G z = 0 := by
      apply sum_eq_zero
      intro z hz
      have d := (mem_filter.mp hz).2
      have eq := (evenDistIff c (conn h z)).mp (by rw [d]; decide)
      exact Nat.sub_eq_zero_of_le (floor z (eq.symm.trans hc))
    dsimp only at pool
    rw [free,hc] at pool
    change 15 + _ ≤ B.card + 0 at pool
    have depth := threeBranchLowerBound conn c short f (fun v eq => floor v (eq.trans hc)) none
    omega
  refine ⟨?_, opposite⟩
  let Q := univ.filter (fun v => 2 ≤ (G.neighborFinset v ∩ P).card)
  have qsize : Q.card ≤ 28 := crowdedBound short P psize
  have outside : ¬ B ⊆ F ∪ Q := by
    intro sub
    have cnt := (card_le_card sub).trans (card_union_le ..)
    omega
  obtain ⟨h,hb,hm⟩ := Finset.not_subset.mp outside
  have hc := (mem_filter.mp hb).2
  have hF : h ∉ F := fun m => hm (mem_union_left _ m)
  have hQ : h ∉ Q := fun m => hm (mem_union_right _ m)
  have root : 3 ≤ G.degree h := by simpa [F] using hF
  have few : (G.neighborFinset h ∩ P).card ≤ 1 := by simpa [Q] using hQ
  let R := G.neighborFinset h \ P
  have enough : 2 ≤ R.card := by
    have part := card_sdiff_add_card_inter (G.neighborFinset h) P
    rw [card_neighborFinset_eq_degree] at part
    change 2 ≤ (G.neighborFinset h \ P).card
    omega
  have opp {v : V} (neq : c v ≠ c h) : c v = b := by
    exact (show ∀ x y z : Bool, x ≠ y → y ≠ z → x = z by decide) _ _ _ neq hc
  obtain ⟨f⟩ := buildFan R enough (by
    intro u m
    obtain ⟨un,up⟩ := mem_sdiff.mp m
    have hu := (G.mem_neighborFinset ..).mp un
    exact ⟨hu,floor u (opp (c.valid hu).symm),fun a ua _ => clean u up a ua⟩)
  have pool := sphereSlots conn c short h root (fun z e => floor z (opp (c.valid e).symm))
  dsimp only at pool
  have eq : univ.filter (fun z => c z ≠ c h) = A := by
    ext z
    simp only [A,mem_filter,mem_univ,true_and]
    exact ⟨opp,fun e eq => hc (eq.symm.trans e)⟩
  rw [eq] at pool
  have depth := twoBranchLowerBound conn c short f (fun v ne => floor v (opp ne)) none
  change 39 ≤ A.card + ∑ v, deficit G v
  omega

end
end CleanHexGeometry

namespace CleanHexGeometry
open SimpleGraph Finset
open scoped Classical

/-- Component sizes and their deficits both embed monotonically in the full graph. -/
theorem oneSidedPartBounds {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring Bool) (b : Bool) (live : 2 ≤ Fintype.card V)
    (floor : ∀ v, c v = b → 3 ≤ G.degree v)
    (budget : (∑ v, (3 - G.degree v)) ≤ 4)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    (none : ¬ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 16) :
    39 ≤ (univ.filter (fun v => c v = b)).card + ∑ v, (3 - G.degree v) ∧
    117 ≤ 3 * (univ.filter (fun v => c v ≠ b)).card + 4 * ∑ v, (3 - G.degree v) := by
  classical
  have ex : ∃ x, c x = b := by
    by_contra! no
    have zero (v : V) : G.degree v = 0 := by
      rw [← card_neighborFinset_eq_degree,Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have co := c.valid ((G.mem_neighborFinset ..).mp hu)
      have vne := no v
      have une := no u
      exact co ((show ∀ x y z : Bool, x ≠ z → y ≠ z → x = y by decide) _ _ _ vne une)
    simp only [zero,Nat.sub_zero,sum_const,smul_eq_mul,card_univ] at budget
    omega
  obtain ⟨x,hx⟩ := ex
  let C := G.connectedComponentMk x
  let S := C.supp
  let K := G.induce S
  let : DecidableRel K.Adj := inferInstanceAs (DecidableRel (G.induce S).Adj)
  let inc : K →g G := C.toSimpleGraph_hom
  let ck : K.Coloring Bool := c.comp inc
  have same (v : S) : K.degree v = G.degree v.val :=
    G.degree_induce_of_neighborSet_subset (fun _ e => C.mem_supp_of_adj_mem_supp v.property e)
  have charged : (∑ v : S, deficit K v) ≤ ∑ v, (3 - G.degree v) := by
    change (∑ v : S, (3 - K.degree v)) ≤ ∑ v, (3 - G.degree v)
    simp_rw [same]
    rw [← Finset.sum_subtype S.toFinset (by simp) (fun z => 3 - G.degree z)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
  have lift {v : S} {p : K.Walk v v} (hp : p.IsCycle) : (p.map inc).IsCycle :=
    (Walk.isCycle_map_iff_of_injective (show Function.Injective inc from Subtype.val_injective)).mpr hp
  have minimal (v : S) (p : K.Walk v v) (hp : p.IsCycle) : 8 < p.length := by
    simpa using short _ (p.map inc) (lift hp)
  have xm : x ∈ S := by change G.connectedComponentMk x = C; rfl
  have avoids : ¬ ∃ (v : S) (p : K.Walk v v), p.IsCycle ∧ p.length = 16 := by
    rintro ⟨v, p, hp, len⟩
    exact none ⟨v.val, p.map inc, lift hp, (p.length_map inc).trans len⟩
  have bounds := connectedPartBounds K C.connected_toSimpleGraph ck b ⟨⟨x,xm⟩,hx⟩
    (fun v eq => (same v).ge.trans' (floor v.val eq)) (charged.trans budget) minimal avoids
  have count (P : Bool → Prop) [DecidablePred P] :
      (univ.filter (fun v : S => P (ck v))).card ≤ (univ.filter (fun v : V => P (c v))).card := by
    apply card_le_card_of_injOn (fun v : S => v.val)
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
    · exact fun _ _ _ _ e => Subtype.ext e
  obtain ⟨left, right⟩ := bounds
  have cardA := count (· = b)
  have cardB := count (· ≠ b)
  constructor <;> omega

/-- The total-size consequence keeps the exact deficit. For deficits zero through
four this guarantees a sixteen-cycle through orders 77, 75, 73, 70 and 68. -/
theorem oneSidedSixteenOfOrder {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring Bool) (b : Bool) (live : 2 ≤ Fintype.card V)
    (floor : ∀ v, c v = b → 3 ≤ G.degree v) (budget : (∑ v, (3 - G.degree v)) ≤ 4)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length)
    (size : Fintype.card V + (∑ v, (3 - G.degree v)) + 4 * (∑ v, (3 - G.degree v)) / 3 < 78) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 16 := by
  classical
  by_contra none
  obtain ⟨left, right⟩ := oneSidedPartBounds G c b live floor budget short none
  let A := univ.filter (fun v => c v = b)
  let B := univ.filter (fun v => c v ≠ b)
  have comp : B = Aᶜ := by ext v; simp [A, B]
  have count := Finset.card_compl_add_card A
  rw [← comp] at count
  change 39 ≤ A.card + _ at left
  change 117 ≤ 3 * B.card + _ at right
  omega

/-- The original 68-vertex formulation follows from the adaptive bound. -/
theorem oneSidedSixteen {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring Bool) (b : Bool) (live : 2 ≤ Fintype.card V) (cap : Fintype.card V ≤ 68)
    (floor : ∀ v, c v = b → 3 ≤ G.degree v)
    (budget : (∑ v, (3 - G.degree v)) ≤ 4)
    (short : ∀ v (p : G.Walk v v), p.IsCycle → 8 < p.length) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 16 := by
  exact oneSidedSixteenOfOrder G c b live floor budget short (by omega)

end CleanHexGeometry

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1.H3 := by
  intro V fin G dec c b live cap floor budget short
  exact CleanHexGeometry.oneSidedSixteen G c b live cap floor budget short
