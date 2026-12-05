import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2
import Mathlib.Combinatorics.Colex
import Mathlib.Tactic.FinCases

/-! Split the seeded clique cover by the vertex covering coordinate 15 in the
unique clique containing the star 15 and the pair 576. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1

open Finset
open scoped BigOperators

private def stars : Finset (Finset (Fin 16)) :=
  {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}

private def vertices : Finset (Finset (Fin 16)) :=
  stars ∪ (Finset.univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1

private abbrev Vertex := ↥vertices
private abbrev Cliques := Fin 111 → Finset Vertex

private def seed : Finset (Finset Nat) :=
  {{34,132,1808,10305,53256}, {17,72,6432,17026,41988}, {15,240,5120,8704,18432,33024},
    {15,1808,4224,8224,16448,34816}, {15,1088,6432,8320,16400,33280},
    {240,513,2056,4098,16640,41988}, {240,257,516,3072,8194,53256}, {20,264,5120,10305,17026,32800}}

private def code (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, (2 : Nat)^i.val
private def mask (v : Vertex) : Nat := code v.val

private def Cover (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  P.card = 95 ∧
  (Finset.univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
  (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
  ∀ x y : Vertex, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
    (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)

private def Seeded (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  ∀ b ∈ seed, ∃ p ∈ P, (K p).image mask = b

private def Case (r : Nat) : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques), Cover P K ∧ Seeded P K ∧
    ∃ p ∈ P, ({15, 576, r} : Finset Nat) ⊆ (K p).image mask

private def left : Vertex := ⟨{0, 1, 2, 3}, mem_union.mpr (Or.inl (by simp [stars]))⟩

private def right : Vertex := ⟨{6, 9}, by
  apply mem_union.mpr
  right
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide⟩, ?_⟩
  intro s hs
  simp only [stars, mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

private theorem mask_injective : Function.Injective mask := by
  intro v w same
  have recover (x : Vertex) : (mask x).bitIndices.toFinset = x.val.image Fin.val := by
    rw [mask, code, ← Finset.sum_image (s := x.val) (g := Fin.val) (f := fun i => 2 ^ i)
      (fun _ _ _ _ h => Fin.ext h)]
    exact Finset.toFinset_bitIndices_sum_two_pow _
  apply Subtype.ext
  have h := (recover v).symm.trans ((congrArg (fun n : Nat => n.bitIndices.toFinset) same).trans (recover w))
  exact Finset.image_injective (fun _ _ h => Fin.ext h) h

private theorem vertex_size (v : Vertex) :
    v.val.card = 2 + (if v.val ∈ stars then 2 else 0) := by
  by_cases hv : v.val ∈ stars
  · have size (s : Finset (Fin 16)) (hs : s ∈ stars) : s.card = 4 := by
      simp only [stars, mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simpa [hv] using size _ hv
  · have row := (mem_union.mp v.property).resolve_left hv
    simpa [hv] using (mem_powersetCard.mp (mem_filter.mp row).1).2

private theorem covers_coordinate {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p : Fin 111} (hp : p ∈ P) (i : Fin 16) : ∃ v ∈ K p, i ∈ v.val := by
  have disjoint : Set.PairwiseDisjoint (K p : Set Vertex) Subtype.val := by
    intro x hx y hy ne
    exact (h.2.2.2 x y ne).2 p hp hx hy
  have weight := h.2.2.1 p hp
  have total : ((K p).biUnion Subtype.val).card = 16 := by
    rw [card_biUnion disjoint]
    simp only [vertex_size, sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
    rw [← sum_filter]
    simp only [sum_const, Nat.nsmul_eq_mul]
    omega
  have all : (K p).biUnion Subtype.val = Finset.univ := by
    apply eq_univ_of_card
    simpa using total
  exact mem_biUnion.mp (all ▸ mem_univ i)

set_option maxRecDepth 8192 in
private theorem no_seed_pivot : ∀ b ∈ seed, ¬ (mask left ∈ b ∧ mask right ∈ b) := by decide

private theorem avoid_seed {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K) (s : Seeded P K)
    {p : Fin 111} (hp : p ∈ P) (hl : left ∈ K p) (hr : right ∈ K p)
    {x y : Vertex} (ne : x ≠ y) (hx : x ∈ K p) (hy : y ∈ K p) :
    ∀ b ∈ seed, ¬ (mask x ∈ b ∧ mask y ∈ b) := by
  intro b hb hxy
  obtain ⟨q, hq, block⟩ := s b hb
  have at_q (v : Vertex) (hv : mask v ∈ b) : v ∈ K q := by
    rw [← block] at hv
    obtain ⟨w, hw, eq⟩ := mem_image.mp hv
    exact mask_injective eq ▸ hw
  have apart := (h.2.2.2 x y ne).2 p hp hx hy
  obtain ⟨_, _, unique⟩ := (h.2.2.2 x y ne).1.mp apart
  have eq := (unique p ⟨hp, hx, hy⟩).trans (unique q ⟨hq, at_q x hxy.1, at_q y hxy.2⟩).symm
  subst q
  exact no_seed_pivot b hb ⟨block ▸ mem_image_of_mem mask hl, block ▸ mem_image_of_mem mask hr⟩

private theorem pair_choices : ∀ j : Fin 16, j ≠ 15 →
    (∀ s ∈ stars, (({15, j} : Finset (Fin 16)) ∩ s).card ≤ 1) →
    Disjoint left.val {15, j} → Disjoint right.val {15, j} →
    (∀ b ∈ seed, ¬ (mask left ∈ b ∧ code {15, j} ∈ b)) →
    code {15, j} = 32784 ∨ code {15, j} = 32800 ∨ code {15, j} = 32896 := by
  intro j
  fin_cases j <;> intro different row dl dr noSeed
  · exact ((by decide : ¬ Disjoint left.val {15, 0}) dl).elim
  · exact ((by decide : ¬ Disjoint left.val {15, 1}) dl).elim
  · exact ((by decide : ¬ Disjoint left.val {15, 2}) dl).elim
  · exact ((by decide : ¬ Disjoint left.val {15, 3}) dl).elim
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (by decide))
  · exact ((by decide : ¬ Disjoint right.val {15, 6}) dr).elim
  · exact Or.inr (Or.inr (by decide))
  · have hb : ({15,240,5120,8704,18432,33024} : Finset Nat) ∈ seed := by simp [seed]
    exact (noSeed _ hb ⟨by decide, by decide⟩).elim
  · exact ((by decide : ¬ Disjoint right.val {15, 9}) dr).elim
  · have h := row {2,10,13,15} (by simp [stars])
    exact ((by decide : ¬ (({15,10} : Finset (Fin 16)) ∩ {2,10,13,15}).card ≤ 1) h).elim
  · have hb : ({15,1808,4224,8224,16448,34816} : Finset Nat) ∈ seed := by simp [seed]
    exact (noSeed _ hb ⟨by decide, by decide⟩).elim
  · have h := row {3,12,14,15} (by simp [stars])
    exact ((by decide : ¬ (({15,12} : Finset (Fin 16)) ∩ {3,12,14,15}).card ≤ 1) h).elim
  · have h := row {2,10,13,15} (by simp [stars])
    exact ((by decide : ¬ (({15,13} : Finset (Fin 16)) ∩ {2,10,13,15}).card ≤ 1) h).elim
  · have h := row {3,12,14,15} (by simp [stars])
    exact ((by decide : ¬ (({15,14} : Finset (Fin 16)) ∩ {3,12,14,15}).card ≤ 1) h).elim
  · exact (different rfl).elim

private theorem choices (v : Vertex) (hit : (15 : Fin 16) ∈ v.val)
    (hl : Disjoint left.val v.val) (hr : Disjoint right.val v.val)
    (hsl : ∀ b ∈ seed, ¬ (mask left ∈ b ∧ mask v ∈ b)) :
    mask v = 32784 ∨ mask v = 32800 ∨ mask v = 32896 := by
  have no_star (s : Finset (Fin 16)) (hs : s ∈ stars) :
      ¬ ((15 : Fin 16) ∈ s ∧ Disjoint left.val s) := by
    simp only [stars, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have row := (mem_union.mp v.property).resolve_left (fun hs => no_star _ hs ⟨hit, hl⟩)
  have size := (mem_powersetCard.mp (mem_filter.mp row).1).2
  have one : (v.val.erase 15).card = 1 := by rw [card_erase_of_mem hit, size]
  obtain ⟨j, hj⟩ := card_eq_one.mp one
  have hj_in : j ∈ v.val.erase 15 := by simp [hj]
  have eq : v.val = {15, j} := by rw [← insert_erase hit, hj]
  have good := (mem_filter.mp row).2
  unfold mask at hsl ⊢
  rw [eq] at good hl hr hsl ⊢
  exact pair_choices j (mem_erase.mp hj_in).1 good hl hr hsl

set_option maxRecDepth 8192 in
private theorem split : Case 32784 → Case 32800 → Case 32896 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3
  change ¬ ∃ (P : Finset (Fin 111)) (K : Cliques), Cover P K ∧ Seeded P K
  rintro ⟨P, K, cover, seeded⟩
  have different : left ≠ right := by
    intro eq
    have hit : (0 : Fin 16) ∈ left.val := by simp [left]
    rw [eq] at hit
    exact (by decide : (0 : Fin 16) ∉ right.val) hit
  have meet := (cover.2.2.2 left right different).1.mp (by decide)
  obtain ⟨p, ⟨hp, hl, hr⟩, _⟩ := meet
  obtain ⟨v, hv, hit⟩ := covers_coordinate cover hp 15
  have lv : left ≠ v := fun eq => (by decide : (15 : Fin 16) ∉ left.val) (eq ▸ hit)
  have rv : right ≠ v := fun eq => (by decide : (15 : Fin 16) ∉ right.val) (eq ▸ hit)
  have allowed : mask v = 32784 ∨ mask v = 32800 ∨ mask v = 32896 :=
    choices v hit ((cover.2.2.2 left v lv).2 p hp hl hv)
      ((cover.2.2.2 right v rv).2 p hp hr hv)
      (avoid_seed cover seeded hp hl hr lv hl hv)
  have dispatch (r : Nat) (eq : mask v = r) (bad : Case r) : False := by
    apply bad
    refine ⟨P, K, cover, seeded, p, hp, ?_⟩
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact mem_image_of_mem mask hl
    · exact mem_image_of_mem mask hr
    · exact eq ▸ mem_image_of_mem mask hv
  rcases allowed with a | b | c
  · exact dispatch _ a h1
  · exact dispatch _ b h2
  · exact dispatch _ c h3

def H1 : Prop := Case 32784
def H2 : Prop := Case 32800
def H3 : Prop := Case 32896

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2.H2 := split

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1
