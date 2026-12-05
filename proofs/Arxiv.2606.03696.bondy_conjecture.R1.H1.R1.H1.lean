import OMAReductions.R_Arxiv_2606_03696_bondy_conjecture_R1_H1_R1
import Mathlib

/-!
Nikoghosyan's longest-cycle bound, arXiv:0905.1394v1, Theorem 1 (2009).
This file proves the registered child
Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1.
The argument uses an extremal family of disjoint paths off a longest cycle,
counts its terminal degrees, and bounds their attachments to the cycle.
-/

/- Component: spreading/Spreading.lean -/
namespace W07Niko

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- A path of maximum length in its ambient graph bounds both endpoint degrees. -/
theorem longest_path_start_degree [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : G.Walk u v) (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length) :
    G.degree u ≤ P.length := by
  classical
  have hsub : G.neighborFinset u ⊆ P.support.toFinset.erase u := by
    intro w hw
    have hadj := (G.mem_neighborFinset u w).mp hw
    apply Finset.mem_erase.mpr
    refine ⟨hadj.ne.symm, List.mem_toFinset.mpr ?_⟩
    by_contra h
    have hs := hmax (P.cons hadj.symm) ((Walk.cons_isPath_iff hadj.symm P).mpr ⟨hP, h⟩)
    simp at hs
  have hc := Finset.card_le_card hsub
  have hu : u ∈ P.support.toFinset := List.mem_toFinset.mpr P.start_mem_support
  simpa [Finset.card_erase_of_mem hu, List.toFinset_card_of_nodup hP.support_nodup,
    Walk.length_support] using hc

theorem longest_path_end_degree [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (P : G.Walk u v) (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length) :
    G.degree v ≤ P.length := by
  simpa using longest_path_start_degree P.reverse (P.isPath_reverse_iff.mpr hP)
    (fun Q hQ ↦ by simpa using hmax Q hQ)

/-- A rooted leg of a spreading, with the terminal vertex carried as part of the data. -/
structure Leg (G : SimpleGraph V) (base : V) where
  tip : V
  path : G.Walk base tip
  simple : path.IsPath

namespace Leg

def trivial (x : V) : Leg G x := ⟨x, .nil, .nil⟩

def extend (L : Leg G u) {w : V} (h : G.Adj L.tip w) (hw : w ∉ L.path.support) :
    Leg G u := ⟨w, L.path.concat h, L.simple.concat hw h⟩

end Leg

variable {I : Type*} {base : I → V}

structure Spreading (G : SimpleGraph V) (base : I → V) where
  leg : (i : I) → Leg G (base i)
  separate : ∀ ⦃i j : I⦄, i ≠ j → ∀ ⦃x : V⦄,
    x ∈ (leg i).path.support → x ∉ (leg j).path.support

namespace Spreading

def trivial (hb : Function.Injective base) : Spreading G base where
  leg i := Leg.trivial (base i)
  separate := by
    intro i j hne x hi hj
    have h₁ : x = base i := by simpa [Leg.trivial] using hi
    have h₂ : x = base j := by simpa [Leg.trivial] using hj
    exact hne (hb (h₁.symm.trans h₂))

noncomputable def active [Fintype I] (S : Spreading G base) : ℕ :=
  ∑ i, if (S.leg i).path.length = 0 then 0 else 1

noncomputable def total [Fintype I] (S : Spreading G base) : ℕ :=
  ∑ i, (S.leg i).path.length

def Extremal [Fintype I] (S : Spreading G base) : Prop :=
  (∀ T : Spreading G base, T.active ≤ S.active) ∧
    ∀ T : Spreading G base, T.active = S.active → T.total ≤ S.total

lemma active_le [Fintype I] (S : Spreading G base) : S.active ≤ Fintype.card I := by
  calc
    S.active ≤ ∑ _i : I, 1 := Finset.sum_le_sum (fun i _ ↦ by split <;> omega)
    _ = _ := by simp

lemma total_le [Fintype I] [Fintype V] (S : Spreading G base) :
    S.total ≤ Fintype.card I * Fintype.card V := by
  classical
  calc
    S.total ≤ ∑ _i : I, Fintype.card V := by
      apply Finset.sum_le_sum
      intro i _
      have h := Finset.card_le_univ (S.leg i).path.support.toFinset
      rw [List.toFinset_card_of_nodup (S.leg i).simple.support_nodup, Walk.length_support] at h
      omega
    _ = _ := by simp

lemma exists_extremal [Fintype I] [Fintype V] (hb : Function.Injective base) :
    ∃ S : Spreading G base, S.Extremal := by
  classical
  let A (n : ℕ) := ∃ S : Spreading G base, S.active = n
  let a := Nat.findGreatest A (Fintype.card I)
  let S₀ : Spreading G base := trivial hb
  obtain ⟨S₁, h₁⟩ : A a :=
    Nat.findGreatest_spec S₀.active_le (show A S₀.active from ⟨S₀, rfl⟩)
  let B (n : ℕ) := ∃ S : Spreading G base, S.active = a ∧ S.total = n
  let b := Nat.findGreatest B (Fintype.card I * Fintype.card V)
  obtain ⟨S, hS, hT⟩ : B b :=
    Nat.findGreatest_spec S₁.total_le (show B S₁.total from ⟨S₁, h₁, rfl⟩)
  refine ⟨S, ?_, ?_⟩
  · intro T
    rw [hS]
    exact Nat.le_findGreatest T.active_le (show A T.active from ⟨T, rfl⟩)
  · intro T h
    rw [hT]
    exact Nat.le_findGreatest T.total_le (show B T.total from ⟨T, h.trans hS, rfl⟩)

/-- Replace one disjoint leg, leaving all other legs unchanged. -/
noncomputable def replace [DecidableEq I] (S : Spreading G base) (i : I)
    (L : Leg G (base i)) (disj : ∀ j ≠ i, ∀ x ∈ L.path.support, x ∉ (S.leg j).path.support) :
    Spreading G base where
  leg := Function.update S.leg i L
  separate := by
    intro j k hjk x hj hk
    by_cases hji : j = i
    · subst j
      rw [Function.update_self] at hj
      rw [Function.update_of_ne hjk.symm] at hk
      exact disj k hjk.symm x hj hk
    · rw [Function.update_of_ne hji] at hj
      by_cases hki : k = i
      · subst k
        rw [Function.update_self] at hk
        exact disj j hji x hk hj
      · rw [Function.update_of_ne hki] at hk
        exact S.separate hjk hj hk

lemma replace_stat [Fintype I] [DecidableEq I] (S : Spreading G base) (i : I)
    (L : Leg G (base i)) (disj) (f : ℕ → ℕ) :
    (∑ j, f (((S.replace i L disj).leg j).path.length)) + f ((S.leg i).path.length) =
      (∑ j, f ((S.leg j).path.length)) + f L.path.length := by
  let T := S.replace i L disj
  change (∑ j, f ((T.leg j).path.length)) + _ = _ + _
  have eq : ∑ j ∈ Finset.univ.erase i, f ((T.leg j).path.length) =
      ∑ j ∈ Finset.univ.erase i, f ((S.leg j).path.length) := by
    apply Finset.sum_congr rfl
    intro j hj
    change f ((Function.update S.leg i L j).path.length) = _
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [← Finset.sum_erase_add _ (fun j ↦ f ((T.leg j).path.length)) (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j ↦ f ((S.leg j).path.length)) (Finset.mem_univ i), eq]
  change _ + f ((Function.update S.leg i L i).path.length) + _ = _
  rw [Function.update_self]
  omega

/-- Every neighbor of an extremal terminal lies on some leg of the spreading. -/
theorem neighbor_covered [Fintype I] (S : Spreading G base) (hS : S.Extremal)
    (i : I) {w : V} (h : G.Adj (S.leg i).tip w) :
    ∃ j, w ∈ (S.leg j).path.support := by
  classical
  by_contra! hw
  let L := (S.leg i).extend h (hw i)
  have disj : ∀ j ≠ i, ∀ x ∈ L.path.support, x ∉ (S.leg j).path.support := by
    intro j hji x hx hj
    have hx' : x ∈ (S.leg i).path.support ∨ x = w := by
      simpa [L, Leg.extend, Walk.support_concat] using hx
    rcases hx' with hxi | rfl
    · exact S.separate hji.symm hxi hj
    · exact hw j hj
  let T := S.replace i L disj
  have h₁ := S.replace_stat i L disj (fun n ↦ if n=0 then 0 else 1)
  change T.active + _ = S.active + _ at h₁
  have h₂ := S.replace_stat i L disj id
  change T.total + _ = S.total + _ at h₂
  have inc : L.path.length = (S.leg i).path.length + 1 := by simp [L, Leg.extend]
  rw [inc] at h₁ h₂
  simp only [id_eq, Nat.succ_ne_zero, ↓reduceIte] at h₁ h₂
  have ha := hS.1 T
  by_cases z : (S.leg i).path.length = 0
  · simp [z] at h₁
    omega
  · simp [z] at h₁
    have ht := hS.2 T (by omega)
    omega

def truncate (S : Spreading G base) (m : ℕ) : Spreading G base where
  leg i := ⟨_, (S.leg i).path.take m, (S.leg i).simple.take m⟩
  separate := by
    intro i j h x hx hy
    rw [Walk.support_take] at hx hy
    exact S.separate h (List.mem_of_mem_take hx) (List.mem_of_mem_take hy)

lemma trunc_active [Fintype I] (S : Spreading G base) : (S.truncate 1).active = S.active := by
  simp [active, truncate, Walk.take_length]

/-- Maximizing the number of nontrivial legs already saturates every trivial root. -/
lemma trivial_neighbor_covered [Fintype I] (S : Spreading G base)
    (hmax : ∀ T : Spreading G base, T.active ≤ S.active) (i : I)
    (hz : (S.leg i).path.length = 0) {w : V} (hadj : G.Adj (S.leg i).tip w) :
    ∃ j, w ∈ (S.leg j).path.support := by
  classical
  by_contra! hw
  let L := (S.leg i).extend hadj (hw i)
  have disj : ∀ j ≠ i, ∀ x ∈ L.path.support, x ∉ (S.leg j).path.support := by
    intro j hji x hx hj
    have hx' : x ∈ (S.leg i).path.support ∨ x = w := by
      simpa [L, Leg.extend, Walk.support_concat] using hx
    rcases hx' with hxi | rfl
    · exact S.separate hji.symm hxi hj
    · exact hw j hj
  let T := S.replace i L disj
  have h₁ := S.replace_stat i L disj (fun n ↦ if n=0 then 0 else 1)
  change T.active + _ = S.active + _ at h₁
  have inc : L.path.length = (S.leg i).path.length + 1 := by simp [L, Leg.extend]
  simp [inc, hz] at h₁
  have ha := hmax T
  omega

/-- Every neighbor of a trivial leg lies on a root or a first edge of the spreading. -/
lemma trivial_neighbor_mem_prefix [Fintype I] (S : Spreading G base) (hS : S.Extremal) (i : I)
    (hz : (S.leg i).path.length = 0) {w : V} (hadj : G.Adj (base i) w) :
    ∃ j, w ∈ ((S.leg j).path.take 1).support := by
  let T := S.truncate 1
  have hT : ∀ U : Spreading G base, U.active ≤ T.active := by
    intro U
    simpa [T, trunc_active] using hS.1 U
  have h0 : (T.leg i).path.length = 0 := by simp [T, truncate, Walk.take_length, hz]
  have ht : (T.leg i).tip = base i := by
    have eq := Walk.eq_of_length_eq_zero h0
    exact eq.symm
  exact T.trivial_neighbor_covered hT i h0 (by rw [ht]; exact hadj)

/-- Inside the leg of a neighbor of a trivial root, that neighbor is in the first edge. -/
lemma trivial_neighbor_own_prefix [Fintype I] (S : Spreading G base) (hS : S.Extremal)
    {i j : I} (hz : (S.leg i).path.length = 0) {w : V} (hw : w ∈ (S.leg j).path.support)
    (hadj : G.Adj (base i) w) : w ∈ ((S.leg j).path.take 1).support := by
  obtain ⟨k, hk⟩ := S.trivial_neighbor_mem_prefix hS i hz hadj
  by_cases eq : k = j
  · subst k
    exact hk
  · rw [Walk.support_take] at hk
    exact False.elim (S.separate eq (List.mem_of_mem_take hk) hw)

lemma mem_prefix_one {z : V} (Q : G.Walk u v) (h : z ∈ (Q.take 1).support) :
    z = u ∨ (z = Q.getVert 1 ∧ Q.length ≠ 0) := by
  cases Q with
  | nil =>
    rw [Walk.support_take] at h
    simpa using h
  | cons e T =>
    rw [Walk.support_take, Walk.support_cons] at h
    simp only [List.take_succ_cons, List.mem_cons] at h
    rcases h with rfl | ht
    · exact Or.inl rfl
    · cases T <;> simp_all

/-- The columns incident with a trivial base in the first-edge bipartite incidence count. -/
noncomputable def incidentLegs [Fintype I] (S : Spreading G base) (i : I) : Finset I := by
  classical
  exact Finset.univ.filter fun j ↦ (S.leg j).path.length ≠ 0 ∧
    G.Adj (base i) ((S.leg j).path.getVert 1)

lemma mem_incidentLegs [Fintype I] (S : Spreading G base) {i j : I} :
    j ∈ S.incidentLegs i ↔ (S.leg j).path.length ≠ 0 ∧ G.Adj (base i) ((S.leg j).path.getVert 1) := by
  classical
  simp [incidentLegs]

lemma trivial_degree [Fintype V] [Fintype I] [DecidableRel G.Adj]
    (S : Spreading G base) (hS : S.Extremal) (i : I) (hz : (S.leg i).path.length = 0) :
    G.degree (base i) ≤ (Fintype.card I - 1) + (S.incidentLegs i).card := by
  classical
  let R := (Finset.univ.erase i).image base
  let T := (S.incidentLegs i).image fun j ↦ (S.leg j).path.getVert 1
  have sub : G.neighborFinset (base i) ⊆ R ∪ T := by
    intro w hw
    have adj := (G.mem_neighborFinset (base i) w).mp hw
    obtain ⟨j, hj⟩ := S.trivial_neighbor_mem_prefix hS i hz adj
    rcases mem_prefix_one (S.leg j).path hj with h | ⟨h, hn⟩
    · have hji : j ≠ i := by
        intro eq
        subst j
        exact adj.ne h.symm
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, by simpa using hji, h.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j, S.mem_incidentLegs.mpr ⟨hn, h ▸ adj⟩, h.symm⟩)
  calc
    G.degree (base i) ≤ (R ∪ T).card := Finset.card_le_card sub
    _ ≤ R.card + T.card := Finset.card_union_le ..
    _ ≤ (Finset.univ.erase i).card + (S.incidentLegs i).card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = _ := by simp

noncomputable def contacts (S : Spreading G base) (i j : I) : Finset V := by
  classical
  exact (S.leg j).path.support.toFinset.filter (G.Adj (S.leg i).tip)

lemma mem_contacts (S : Spreading G base) {i j : I} {x : V} :
    x ∈ S.contacts i j ↔ x ∈ (S.leg j).path.support ∧ G.Adj (S.leg i).tip x := by
  classical
  simp [contacts]

/-- A farthest contact in a foreign leg yields as many distinct steps as there are contacts. -/
lemma foreign_contact_route (S : Spreading G base) {i j : I} (hne : i ≠ j)
    (hn : (S.contacts i j).Nonempty) :
    ∃ Q : G.Walk (base j) (S.leg i).tip, Q.IsPath ∧ (S.contacts i j).card ≤ Q.length ∧
      ∀ x ∈ Q.support, x = (S.leg i).tip ∨ x ∈ (S.leg j).path.support := by
  classical
  let P := (S.leg j).path
  let R := fun k ↦ G.Adj (S.leg i).tip (P.getVert k)
  obtain ⟨w, hw⟩ := hn
  obtain ⟨hwP, hadj⟩ := S.mem_contacts.mp hw
  obtain ⟨k, hk, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hwP
  let n := Nat.findGreatest R P.length
  have hnR : R n := Nat.findGreatest_spec hkl (by simpa only [R, P, hk] using hadj : R k)
  let T := P.take n
  have hcard : (S.contacts i j).card ≤ T.length + 1 := by
    have sub : S.contacts i j ⊆ T.support.toFinset := by
      intro x hx
      obtain ⟨hxP, hxa⟩ := S.mem_contacts.mp hx
      obtain ⟨l, hl, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hxP
      have hln : l ≤ n := Nat.le_findGreatest hle (by simpa only [R, P, hl] using hxa : R l)
      apply List.mem_toFinset.mpr
      have mm := T.getVert_mem_support l
      simpa [T, Walk.take_getVert, Nat.min_eq_right hln, P, hl] using mm
    have hc := Finset.card_le_card sub
    have hs : T.IsPath := (S.leg j).simple.take n
    rwa [List.toFinset_card_of_nodup hs.support_nodup, Walk.length_support] at hc
  have ht : (S.leg i).tip ∉ T.support := by
    intro hm
    rw [show T.support = P.support.take (n+1) from Walk.support_take ..] at hm
    exact S.separate hne (S.leg i).path.end_mem_support (List.mem_of_mem_take hm)
  refine ⟨T.concat hnR.symm, ((S.leg j).simple.take n).concat ht _, ?_, ?_⟩
  · simpa using hcard
  · intro x hx
    rw [Walk.support_concat] at hx
    rcases List.mem_append.mp hx with hx | hx
    · apply Or.inr
      rw [show T.support = P.support.take (n+1) from Walk.support_take ..] at hx
      exact List.mem_of_mem_take hx
    · exact Or.inl (by simpa using hx)

lemma own_contacts_card (S : Spreading G base) (i : I) :
    (S.contacts i i).card ≤ (S.leg i).path.length := by
  classical
  let L := S.leg i
  have sub : S.contacts i i ⊆ L.path.support.toFinset.erase L.tip := by
    intro w hw
    obtain ⟨h₁, h₂⟩ := S.mem_contacts.mp hw
    exact Finset.mem_erase.mpr ⟨h₂.ne.symm, List.mem_toFinset.mpr h₁⟩
  have hm : L.tip ∈ L.path.support.toFinset := List.mem_toFinset.mpr L.path.end_mem_support
  have hc := Finset.card_le_card sub
  simpa [Finset.card_erase_of_mem hm, List.toFinset_card_of_nodup L.simple.support_nodup,
    Walk.length_support, L] using hc

lemma degree_eq_sum_contacts [Fintype V] [Fintype I] [DecidableRel G.Adj]
    (S : Spreading G base) (hS : S.Extremal) (i : I) :
    G.degree (S.leg i).tip = ∑ j, (S.contacts i j).card := by
  classical
  have ht : G.neighborFinset (S.leg i).tip = Finset.univ.biUnion (S.contacts i) := by
    ext x
    rw [G.mem_neighborFinset, Finset.mem_biUnion]
    constructor
    · intro h
      obtain ⟨j, hj⟩ := S.neighbor_covered hS i h
      exact ⟨j, Finset.mem_univ j, S.mem_contacts.mpr ⟨hj, h⟩⟩
    · rintro ⟨j, -, hj⟩
      exact (S.mem_contacts.mp hj).2
  change (G.neighborFinset (S.leg i).tip).card = _
  rw [ht, Finset.card_biUnion]
  intro j _ k _ hjk
  exact Finset.disjoint_left.mpr fun _ hj hk ↦
    S.separate hjk (S.mem_contacts.mp hj).1 (S.mem_contacts.mp hk).1

end Spreading

lemma path_append_one_intersection {x y z : V} {Q : G.Walk x y} {R : G.Walk y z}
    (hQ : Q.IsPath) (hR : R.IsPath)
    (meet : ∀ w ∈ Q.support, w ∈ R.support → w = y) : (Q.append R).IsPath := by
  apply Walk.IsPath.mk'
  rw [Walk.support_append, List.nodup_append']
  refine ⟨hQ.support_nodup, hR.support_nodup.tail, ?_⟩
  intro w hw hw'
  have hy : w = y := meet w hw (List.mem_of_mem_tail hw')
  have nd := hR.support_nodup
  rw [← R.cons_tail_support, List.nodup_cons] at nd
  exact nd.1 (hy ▸ hw')

end W07Niko

/- Component: cycle/CycleBounds.lean -/
namespace W07Niko

open SimpleGraph Finset
open scoped BigOperators

section Arc

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {a x y u v : V}

/-- Every simple cycle is bounded by the circumference; the finite bound comes
from the distinct vertices of its tail. -/
theorem cycle_length_le_circumference {C : G.Walk a a} (hC : C.IsCycle) :
    C.length ≤ G.circumference := by
  apply le_csSup (s := G.cycleLengths)
  · refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨b, W, hW, rfl⟩
    simpa [List.length_tail, Walk.length_support] using hW.support_nodup.length_le_card
  · exact ⟨a, C, hC, rfl⟩

/-- The other arc of a longest cycle, joined to an external path and its two
attachment edges, cannot produce a longer cycle. -/
theorem detour_le_arc {C : G.Walk a a} (hmax : C.length = G.circumference)
    {R : G.Walk y x} (hR : R.IsPath) {Q : G.Walk u v} (hQ : Q.IsPath)
    (hsep : Q.support.Disjoint R.support) (hxy : x ≠ y)
    (hxu : G.Adj x u) (hvy : G.Adj v y) :
    Q.length + 2 + R.length ≤ C.length := by
  have hx : x ∉ Q.support := fun h => List.disjoint_left.mp hsep h R.end_mem_support
  have hy : y ∉ Q.support := fun h => List.disjoint_left.mp hsep h R.start_mem_support
  let D := Walk.cons hxu (Q.concat hvy)
  have hD : D.IsPath := (hQ.concat hy hvy).cons (h := hxu) (by simp [hx, hxy])
  have hyt : y ∉ R.support.tail := by
    have t := hR.support_nodup
    rw [← R.cons_tail_support, List.nodup_cons] at t
    exact t.1
  have hd : D.support.tail.Disjoint R.support.tail := by
    rw [List.disjoint_left]
    intro z hz hzR
    simp [D] at hz
    rcases hz with h | rfl
    · exact List.disjoint_left.mp hsep h (List.mem_of_mem_tail hzR)
    · exact hyt hzR
  have hc := hD.isCycle_append hR hd (Or.inl (by simp [D]))
  have bound := cycle_length_le_circumference hc
  rw [← hmax] at bound
  simp [D] at bound
  omega

/-- If only one cycle vertex is marked, two different outside terminals
attached to it still make a genuine cycle. -/
theorem returning_detour_le_cycle {C : G.Walk a a} (hmax : C.length = G.circumference)
    {Q : G.Walk u v} (hQ : Q.IsPath) (hx : x ∉ Q.support)
    (hxu : G.Adj x u) (hvx : G.Adj v x) (hpos : 1 ≤ Q.length) :
    Q.length + 2 ≤ C.length := by
  let D := Walk.cons hxu (Q.concat hvx)
  have hc : D.IsCycle := by
    refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, ?_⟩
    · simpa [D] using hQ.concat hx hvx
    · simp [D]; omega
  have h := cycle_length_le_circumference hc
  rw [← hmax] at h
  simp [D] at h
  omega

end Arc

section Counts

private theorem card_le_span (s : Finset ℕ) (hs : s.Nonempty) :
    s.card ≤ s.max' hs + 1 - s.min' hs := by
  rw [← Nat.card_Icc]
  apply Finset.card_le_card
  exact fun i hi => Finset.mem_Icc.mpr ⟨s.min'_le i hi, s.le_max' i hi⟩

/-- Two nonempty sets of positions on an external path force a long crossing
between some member of the first and some member of the second. -/
theorem fiber_pair_bound (s t : Finset ℕ) (hs : s.Nonempty) (ht : t.Nonempty)
    (gap : ℕ) (cross : ∀ i ∈ s, ∀ j ∈ t, Nat.dist i j + 2 ≤ gap) :
    s.card + t.card + 2 ≤ 2 * gap := by
  have h₁ := cross _ (s.max'_mem hs) _ (t.min'_mem ht)
  have h₂ := cross _ (s.min'_mem hs) _ (t.max'_mem ht)
  have sa := card_le_span s hs
  have ta := card_le_span t ht
  have sb := s.min'_le _ (s.max'_mem hs)
  have tb := t.min'_le _ (t.max'_mem ht)
  unfold Nat.dist at h₁ h₂
  omega

/-- Sum the local spacing inequalities between successive marked positions on
a line. The extreme weights occur once; the others occur twice. -/
theorem weighted_line (s : Finset ℕ) (w : ℕ → ℕ) (hne : s.Nonempty)
    (gaps : ∀ x ∈ s, ∀ y ∈ s, x < y → w x + w y ≤ 2 * (y-x)) :
    2 * ∑ x ∈ s, w x ≤
      2 * (s.max' hne - s.min' hne) + w (s.min' hne) + w (s.max' hne) := by
  induction s using Finset.induction_on_max with
  | empty => simp at hne
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [two_mul]
    · have hmax := ha _ (s.max'_mem hs)
      have hmin := ha _ (s.min'_mem hs)
      have hin : a ∉ s := fun h => (ha a h).false
      have old := ih hs (fun x hx y hy hxy =>
        gaps x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
      have link := gaps _ (Finset.mem_insert_of_mem (s.max'_mem hs)) a (by simp) hmax
      have ord := s.min'_le _ (s.max'_mem hs)
      simp only [Finset.sum_insert hin, Finset.max'_insert _ _ hs,
        Finset.min'_insert _ _ hs, max_eq_left hmax.le, min_eq_right hmin.le]
      omega

/-- Close the previous line of inequalities by the wrapping arc. -/
theorem weighted_circle (s : Finset ℕ) (w : ℕ → ℕ) (L : ℕ)
    (single : ∀ x ∈ s, w x ≤ L)
    (gaps : ∀ x ∈ s, ∀ y ∈ s, x < y →
      w x + w y ≤ 2*(y-x) ∧ w x + w y ≤ 2*(L-(y-x)))
    (inside : ∀ x ∈ s, x < L) : ∑ x ∈ s, w x ≤ L := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have fr := s.min'_mem hs
  have lr := s.max'_mem hs
  have ord := s.min'_le _ lr
  have chain := weighted_line s w hs (fun x hx y hy hxy => (gaps x hx y hy hxy).1)
  rcases ord.eq_or_lt with eq | lt
  · have only := single _ fr
    rw [← eq] at chain
    omega
  · have back := (gaps _ fr _ lr lt).2
    have b := inside _ lr
    omega

end Counts


section CycleIndices

variable {V : Type*} {G : SimpleGraph V}

private def indexedWalk (f : ℕ → V) (adj : ∀ i, G.Adj (f i) (f (i+1))) :
    (m : ℕ) → G.Walk (f 0) (f m)
  | 0 => Walk.nil
  | m+1 => (indexedWalk f adj m).concat (adj m)

private theorem indexedWalk_length (f : ℕ → V) (adj : ∀ i, G.Adj (f i) (f (i+1)))
    (m : ℕ) : (indexedWalk f adj m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [indexedWalk, ih]

private theorem indexedWalk_mem {f : ℕ → V} (adj : ∀ i, G.Adj (f i) (f (i+1)))
    {m : ℕ} {z : V} (hz : z ∈ (indexedWalk f adj m).support) :
    ∃ i ≤ m, f i = z := by
  induction m with
  | zero =>
    have h : z = f 0 := by simpa [indexedWalk] using hz
    exact ⟨0, by omega, h.symm⟩
  | succ m ih =>
    simp [indexedWalk] at hz
    rcases hz with h | rfl
    · obtain ⟨i, hi, hh⟩ := ih h
      exact ⟨i, by omega, hh⟩
    · exact ⟨m+1, le_rfl, rfl⟩

private theorem indexedWalk_isPath {f : ℕ → V} (adj : ∀ i, G.Adj (f i) (f (i+1)))
    {m : ℕ} (inj : ∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j) :
    (indexedWalk f adj m).IsPath := by
  induction m with
  | zero => simp [indexedWalk]
  | succ m ih =>
    apply Walk.IsPath.concat (ih (fun i hi j hj => inj i (by omega) j (by omega))) _ (adj m)
    intro hm
    obtain ⟨i, hi, he⟩ := indexedWalk_mem adj hm
    have := inj i (by omega) (m+1) le_rfl he
    omega

/-- An arc starting at position s runs d edges forward, modulo the cycle
length. All its vertices are on the original cycle; it is a path if it
traverses fewer than a full turn. -/
theorem exists_cyclic_arc {a : V} {C : G.Walk a a} (hC : C.IsCycle)
    (s d : ℕ) (hd : d < C.length) :
    ∃ R : G.Walk (C.getVert (s % C.length)) (C.getVert ((s+d) % C.length)),
      R.IsPath ∧ R.length = d ∧ ∀ z ∈ R.support, z ∈ C.support := by
  let f (i : ℕ) := C.getVert ((s+i) % C.length)
  have pos : 0 < C.length := by have := hC.three_le_length; omega
  have adj (i : ℕ) : G.Adj (f i) (f (i+1)) := by
    let j := (s+i) % C.length
    have hj : j < C.length := Nat.mod_lt _ pos
    have hh := C.adj_getVert_succ hj
    have hnext : (s+(i+1)) % C.length = (j+1) % C.length := by
      dsimp [j]
      rw [← Nat.add_assoc, Nat.mod_add_mod]
    change G.Adj (C.getVert j) (C.getVert ((s+(i+1)) % C.length))
    rw [hnext]
    by_cases hj' : j+1 = C.length
    · simpa [hj'] using hh
    · rwa [Nat.mod_eq_of_lt (by omega)]
  have hinj : ∀ i ≤ d, ∀ j ≤ d, f i = f j → i = j := by
    intro i hi j hj he
    have mi := Nat.mod_lt (s+i) pos
    have mj := Nat.mod_lt (s+j) pos
    have eq := hC.getVert_injOn'
      (by change (s+i)%C.length ≤ C.length-1; omega)
      (by change (s+j)%C.length ≤ C.length-1; omega) he
    exact (Nat.ModEq.add_left_cancel' s eq).eq_of_lt_of_lt (by omega) (by omega)
  let R := indexedWalk f adj d
  refine ⟨R.copy (by simp [f]) rfl, ?_, ?_, ?_⟩
  · simpa [R] using indexedWalk_isPath adj hinj
  · simpa [R] using indexedWalk_length f adj d
  · intro z hz
    simp only [Walk.support_copy] at hz
    obtain ⟨i, _, rfl⟩ := indexedWalk_mem adj hz
    exact C.getVert_mem_support _

/-- Both arcs between distinct positions are simple paths, with the two
complementary lengths needed in the cycle replacement estimate. -/
theorem exists_pair_arcs {a : V} {C : G.Walk a a} (hC : C.IsCycle)
    {i j : ℕ} (hij : i < j) (hj : j < C.length) :
    (∃ R : G.Walk (C.getVert i) (C.getVert j),
      R.IsPath ∧ R.length = j-i ∧ ∀ z ∈ R.support, z ∈ C.support) ∧
    (∃ R : G.Walk (C.getVert j) (C.getVert i),
      R.IsPath ∧ R.length = C.length-(j-i) ∧ ∀ z ∈ R.support, z ∈ C.support) := by
  have hi : i < C.length := by omega
  constructor
  · obtain ⟨R, hp, hl, hs⟩ := exists_cyclic_arc hC i (j-i) (by omega)
    have l : i % C.length = i := Nat.mod_eq_of_lt hi
    have r : (i+(j-i)) % C.length = j := by rw [show i+(j-i)=j by omega, Nat.mod_eq_of_lt hj]
    exact ⟨R.copy (congrArg C.getVert l) (congrArg C.getVert r),
      by simpa using hp, by simpa using hl, by simpa using hs⟩
  · obtain ⟨R, hp, hl, hs⟩ := exists_cyclic_arc hC j (C.length-(j-i)) (by omega)
    have l : j % C.length = j := Nat.mod_eq_of_lt hj
    have r : (j+(C.length-(j-i))) % C.length = i := by
      rw [show j+(C.length-(j-i))=i+C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    exact ⟨R.copy (congrArg C.getVert l) (congrArg C.getVert r),
      by simpa using hp, by simpa using hl, by simpa using hs⟩

end CycleIndices


section Attachments

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {a : V} {r : ℕ}

/-- The terminal-to-terminal walks furnished by disjoint paths attached to
the ordered vertices of an external path. -/
def TerminalRoutes (C : G.Walk a a) (w : Fin r → V) : Prop :=
  ∀ i j, ∃ Q : G.Walk (w i) (w j), Q.IsPath ∧
    (∀ z ∈ Q.support, z ∉ C.support) ∧ Nat.dist i.val j.val ≤ Q.length

def terminalFiber (w : Fin r → V) (x : V) : Finset (Fin r) :=
  Finset.univ.filter fun i => G.Adj x (w i)

private theorem card_fin_le_span (s : Finset (Fin r)) (hs : s.Nonempty) :
    s.card ≤ (s.max' hs).val + 1 - (s.min' hs).val := by
  rw [← Fin.card_Icc]
  exact Finset.card_le_card (fun i hi => Finset.mem_Icc.mpr ⟨s.min'_le i hi, s.le_max' i hi⟩)

private theorem fiber_pair_fin (s t : Finset (Fin r)) (hs : s.Nonempty) (ht : t.Nonempty)
    (gap : ℕ) (cross : ∀ i ∈ s, ∀ j ∈ t, Nat.dist i.val j.val + 2 ≤ gap) :
    s.card + t.card + 2 ≤ 2 * gap := by
  have h₁ := cross _ (s.max'_mem hs) _ (t.min'_mem ht)
  have h₂ := cross _ (s.min'_mem hs) _ (t.max'_mem ht)
  have sa := card_fin_le_span s hs
  have ta := card_fin_le_span t ht
  have sb : (s.min' hs).val ≤ (s.max' hs).val := s.min'_le _ (s.max'_mem hs)
  have tb : (t.min' ht).val ≤ (t.max' ht).val := t.min'_le _ (t.max'_mem ht)
  unfold Nat.dist at h₁ h₂
  omega

theorem one_fiber_bound {C : G.Walk a a} (hC : C.IsCycle) (hmax : C.length = G.circumference)
    {w : Fin r → V} (routes : TerminalRoutes C w) {x : V} (hx : x ∈ C.support)
    (h : (terminalFiber (G := G) w x).Nonempty) : (terminalFiber (G := G) w x).card + 1 ≤ C.length := by
  let s := terminalFiber (G := G) w x
  have hlen := hC.three_le_length
  by_cases small : s.card ≤ 1
  · change s.card + 1 ≤ C.length
    omega
  let lo := s.min' h
  let hi := s.max' h
  have hl : lo ∈ s := s.min'_mem h
  have hh : hi ∈ s := s.max'_mem h
  have ord : lo.val ≤ hi.val := s.min'_le _ hh
  have span : s.card ≤ hi.val + 1 - lo.val := card_fin_le_span s h
  obtain ⟨Q, path, avoid, dist⟩ := routes lo hi
  rw [Nat.dist_eq_sub_of_le ord] at dist
  have hxy : G.Adj x (w lo) := (Finset.mem_filter.mp hl).2
  have hyx : G.Adj (w hi) x := ((Finset.mem_filter.mp hh).2).symm
  have detour := returning_detour_le_cycle hmax path (fun hxQ => avoid x hxQ hx)
    hxy hyx (by omega)
  change s.card + 1 ≤ C.length
  omega

theorem fiber_gaps {C : G.Walk a a} (hC : C.IsCycle) (hmax : C.length = G.circumference)
    {w : Fin r → V} (routes : TerminalRoutes C w) {i j : ℕ} (hij : i < j) (hj : j < C.length)
    (hiN : (terminalFiber (G := G) w (C.getVert i)).Nonempty) (hjN : (terminalFiber (G := G) w (C.getVert j)).Nonempty) :
    let score (k : ℕ) := (terminalFiber (G := G) w (C.getVert k)).card+1
    score i + score j ≤ 2*(j-i) ∧ score i + score j ≤ 2*(C.length-(j-i)) := by
  have hi : i < C.length := by omega
  have hne : C.getVert i ≠ C.getVert j := fun eq =>
    hij.ne (hC.getVert_injOn' (by change i ≤ C.length - 1; omega)
      (by change j ≤ C.length - 1; omega) eq)
  obtain ⟨⟨F, fpath, flen, fsub⟩, ⟨B, bpath, blen, bsub⟩⟩ := exists_pair_arcs hC hij hj
  have both (k : Fin r) (hk : k ∈ terminalFiber (G := G) w (C.getVert i))
      (l : Fin r) (hl : l ∈ terminalFiber (G := G) w (C.getVert j)) :
      Nat.dist k.val l.val + 2 ≤ j-i ∧ Nat.dist k.val l.val + 2 ≤ C.length-(j-i) := by
    have ak : G.Adj (C.getVert i) (w k) := (Finset.mem_filter.mp hk).2
    have al : G.Adj (C.getVert j) (w l) := (Finset.mem_filter.mp hl).2
    obtain ⟨Q, path, avoid, dist⟩ := routes k l
    have sepB : Q.support.Disjoint B.support :=
      List.disjoint_left.mpr fun z hz hzB => avoid z hz (bsub z hzB)
    have bound₁ := detour_le_arc hmax bpath path sepB hne ak al.symm
    obtain ⟨Q', path', avoid', dist'⟩ := routes l k
    have sepF : Q'.support.Disjoint F.support :=
      List.disjoint_left.mpr fun z hz hzF => avoid' z hz (fsub z hzF)
    have bound₂ := detour_le_arc hmax fpath path' sepF hne.symm al ak.symm
    rw [Nat.dist_comm] at dist'
    omega
  have left := fiber_pair_fin _ _ hiN hjN (j-i) (fun k hk l hl => (both k hk l hl).1)
  have right := fiber_pair_fin _ _ hiN hjN (C.length-(j-i)) (fun k hk l hl => (both k hk l hl).2)
  dsimp
  omega

def markedPositions (C : G.Walk a a) (w : Fin r → V) : Finset ℕ :=
  (Finset.range C.length).filter fun j => (terminalFiber (G := G) w (C.getVert j)).Nonempty

theorem marked_positions_bound {C : G.Walk a a} (hC : C.IsCycle)
    (hmax : C.length = G.circumference) {w : Fin r → V} (routes : TerminalRoutes C w) :
    ∑ j ∈ markedPositions C w, ((terminalFiber (G := G) w (C.getVert j)).card + 1) ≤ C.length := by
  apply weighted_circle
  · intro j hj
    exact one_fiber_bound hC hmax routes (C.getVert_mem_support j) (Finset.mem_filter.mp hj).2
  · intro i hi j hj hij
    have hi' := Finset.mem_filter.mp hi
    have hj' := Finset.mem_filter.mp hj
    exact fiber_gaps hC hmax routes hij (Finset.mem_range.mp hj'.1) hi'.2 hj'.2
  · intro j hj
    exact Finset.mem_range.mp (Finset.mem_filter.mp hj).1


/-- Count a predicate using exactly one position for each vertex of a cycle. -/
theorem card_cycle_positions {C : G.Walk a a} (hC : C.IsCycle) (P : V → Prop)
    [DecidablePred P] :
    ((Finset.range C.length).filter fun j => P (C.getVert j)).card =
      (C.support.toFinset.filter P).card := by
  let s := (Finset.range C.length).filter fun j => P (C.getVert j)
  have himage : s.image C.getVert = C.support.toFinset.filter P := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨by simpa using C.getVert_mem_support j,
        (Finset.mem_filter.mp hj).2⟩
    · intro hx
      obtain ⟨hxs, hP⟩ := Finset.mem_filter.mp hx
      obtain ⟨j, hval, hle⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hxs)
      rcases hle.eq_or_lt with heq | hlt
      · subst j
        have h0 : C.getVert 0 = x := by simpa using hval
        have pos := hC.three_le_length
        exact Finset.mem_image.mpr ⟨0,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0.symm ▸ hP⟩, h0⟩
      · exact Finset.mem_image.mpr ⟨j,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hval.symm ▸ hP⟩, hval⟩
  have hinj : Set.InjOn C.getVert s := by
    intro i hi j hj eq
    have il := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have jl := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact hC.getVert_injOn' (by change i ≤ C.length - 1; omega)
      (by change j ≤ C.length - 1; omega) eq
  change s.card = _
  rw [← himage, Finset.card_image_of_injOn hinj]

def onCycleNeighbors (C : G.Walk a a) (v : V) : Finset V :=
  C.support.toFinset.filter fun x => G.Adj x v

/-- Nikoghosyan's attachment estimate, with the outside-path length condition
made explicit as terminal routes. -/
theorem attachments_bound {C : G.Walk a a} (hC : C.IsCycle)
    (hmax : C.length = G.circumference) {w : Fin r → V} (routes : TerminalRoutes C w) :
    (∑ i, (onCycleNeighbors C (w i)).card) +
      (Finset.univ.biUnion fun i => onCycleNeighbors C (w i)).card ≤ C.length := by
  let f (j : ℕ) := terminalFiber (G := G) w (C.getVert j)
  have marked : (markedPositions C w).card =
      (Finset.univ.biUnion fun i => onCycleNeighbors C (w i)).card := by
    rw [markedPositions, card_cycle_positions hC (fun x => (terminalFiber (G := G) w x).Nonempty)]
    congr 1
    ext x
    simp [onCycleNeighbors, terminalFiber, Finset.filter_nonempty_iff, exists_and_left]
  have totals : (∑ j ∈ markedPositions C w, (f j).card) =
      ∑ i, (onCycleNeighbors C (w i)).card := by
    calc
      _ = ∑ j ∈ Finset.range C.length, (f j).card := by
        rw [markedPositions, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        change (if (f j).Nonempty then (f j).card else 0) = _
        by_cases h : (f j).Nonempty
        · simp [h]
        · simp [Finset.not_nonempty_iff_eq_empty.mp h]
      _ = ∑ j ∈ Finset.range C.length, ∑ i : Fin r,
          (if G.Adj (C.getVert j) (w i) then 1 else 0 : ℕ) := by
        simp [f, terminalFiber]
      _ = ∑ i : Fin r, ∑ j ∈ Finset.range C.length,
          (if G.Adj (C.getVert j) (w i) then 1 else 0 : ℕ) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [Finset.sum_boole, Nat.cast_id, onCycleNeighbors] using
          card_cycle_positions hC (fun x => G.Adj x (w i))
  have m := marked_positions_bound hC hmax routes
  change (∑ j ∈ markedPositions C w, ((f j).card + 1)) ≤ C.length at m
  rw [Finset.sum_add_distrib, totals, Finset.sum_const, smul_eq_mul, mul_one, marked] at m
  exact m


/-- Forget the induced-subgraph type of simple paths disjoint from the cycle. -/
theorem routes_of_induced {C : G.Walk a a} {s : Set V}
    (outside : ∀ x ∈ s, x ∉ C.support) {w : Fin r → s}
    (routes : ∀ i j, ∃ Q : (G.induce s).Walk (w i) (w j),
      Q.IsPath ∧ Nat.dist i.val j.val ≤ Q.length) :
    TerminalRoutes C (fun i => (w i).val) := by
  intro i j
  obtain ⟨Q, hQ, hlen⟩ := routes i j
  let e : G.induce s ↪g G := SimpleGraph.Embedding.induce s
  have hmap : ∀ x ∈ (Q.map e.toHom).support, x ∉ C.support := by
    rw [Walk.support_map]
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact outside v v.property
  have lmap : Nat.dist i.val j.val ≤ (Q.map e.toHom).length := by
    rw [Walk.length_map]
    exact hlen
  exact ⟨Q.map e.toHom, hQ.map e.injective, hmap, lmap⟩

/-- Split the ambient degree of an outside vertex into the neighbors on the
cycle and those in the induced graph on its complement. -/
theorem degree_split_cycle {C : G.Walk a a}
    {s : Set V} [Fintype s] [DecidablePred (· ∈ s)]
    (hs : ∀ x, x ∈ s ↔ x ∉ C.support) (v : s) :
    G.degree v.val = (onCycleNeighbors C v.val).card + (G.induce s).degree v := by
  have inside : onCycleNeighbors C v.val = (G.neighborFinset v.val).filter (· ∈ C.support) := by
    ext x
    simp [onCycleNeighbors, G.adj_comm, and_comm]
  have outside : G.neighborFinset v.val ∩ s.toFinset =
      (G.neighborFinset v.val).filter (· ∉ C.support) := by
    ext x
    simp [hs]
  have deq : (G.induce s).degree v = ((G.neighborFinset v.val).filter (· ∉ C.support)).card := by
    change ((G.induce s).neighborFinset v).card = _
    have eq : ((G.induce s).neighborFinset v).map (Function.Embedding.subtype (· ∈ s)) =
        (G.neighborFinset v.val).filter (· ∉ C.support) := by
      rw [← outside]
      ext x
      constructor
      · intro hx
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
        have adj : G.Adj v.val z.val := ((G.induce s).mem_neighborFinset _ _).mp hz
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj, Set.mem_toFinset.mpr z.property⟩
      · intro hx
        obtain ⟨ha, hs'⟩ := Finset.mem_inter.mp hx
        let z : s := ⟨x, Set.mem_toFinset.mp hs'⟩
        exact Finset.mem_map.mpr ⟨z, ((G.induce s).mem_neighborFinset _ _).mpr
          ((G.mem_neighborFinset _ _).mp ha), rfl⟩
    exact (Finset.card_map _).symm.trans (congrArg Finset.card eq)
  rw [inside, deq, Finset.card_filter_add_card_filter_not]
  rfl

end Attachments
end W07Niko

/- Component: theory/SpineDetours.lean -/
namespace W07Niko

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v w : V}

/-- Two simple walks whose only common vertex is their junction form a simple walk. -/
theorem append_path_if_meet_at_joint (A : G.Walk u v) (B : G.Walk v w)
    (ha : A.IsPath) (hb : B.IsPath)
    (meet : ∀ x ∈ A.support, x ∈ B.support → x = v) : (A.append B).IsPath := by
  apply Walk.IsPath.mk'
  rw [Walk.support_append_eq_support_dropLast_append, List.nodup_append']
  have hs : (A.support.dropLast ++ [v]).Nodup := by simpa using ha.support_nodup
  obtain ⟨hn,_,hd⟩ := List.nodup_append'.mp hs
  refine ⟨hn,hb.support_nodup,?_⟩
  intro x hx hx'
  have eq := meet x (List.mem_of_mem_dropLast hx) hx'
  exact hd hx (by simp [eq])

theorem spine_take_index (P : G.Walk u v) (i : ℕ) {x : V} (hx : x ∈ (P.take i).support) :
    ∃ k ≤ i, P.getVert k = x := by
  obtain ⟨t,ht,_⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  exact ⟨min i t, Nat.min_le_left _ _, by simpa only [Walk.take_getVert] using ht⟩

theorem spine_drop_index (P : G.Walk u v) {i : ℕ} (hi : i ≤ P.length)
    {x : V} (hx : x ∈ (P.drop i).support) :
    ∃ k, i ≤ k ∧ k ≤ P.length ∧ P.getVert k = x := by
  obtain ⟨t,ht,htlen⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [Walk.drop_length] at htlen
  exact ⟨i+t,by omega,by omega, by simpa only [Walk.drop_getVert] using ht⟩

theorem longest_spine_detour_gaps (P : G.Walk u v) (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    {i j : ℕ} (hij : i < j) (hj : j ≤ P.length)
    (D : G.Walk (P.getVert i) (P.getVert j)) (hD : D.IsPath)
    (meet : ∀ x ∈ D.support, x ∈ P.support → x = P.getVert i ∨ x = P.getVert j) :
    i + D.length ≤ j ∧ D.length-1 ≤ i ∧ D.length-1 ≤ P.length-j := by
  have hi : i ≤ P.length := by omega
  have hinj {a b : ℕ} (ha : a ≤ P.length) (hb : b ≤ P.length)
      (h : P.getVert a = P.getVert b) : a = b :=
    hP.getVert_injOn ha hb h
  have hne : P.getVert i ≠ P.getVert j := fun h => hij.ne (hinj hi hj h)
  have hpos : 0 < D.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)
  have left := append_path_if_meet_at_joint (P.take i) D (hP.take i) hD (by
    intro x hx hx'
    obtain ⟨k,hk,rfl⟩ := spine_take_index P i hx
    rcases meet _ hx' (P.getVert_mem_support k) with h | h
    · exact h
    · have := hinj (by omega) hj h
      omega)
  have splice := append_path_if_meet_at_joint ((P.take i).append D) (P.drop j)
      left (hP.drop j) (by
    intro x hx hx'
    obtain ⟨t,hjt,ht,rfl⟩ := spine_drop_index P hj hx'
    rcases (Walk.mem_support_append_iff _ _).mp hx with h | h
    · obtain ⟨k,hk,he⟩ := spine_take_index P i h
      have := hinj (by omega) ht he
      omega
    · rcases meet _ h (P.getVert_mem_support t) with he | he
      · have := hinj ht hi he
        omega
      · exact he)
  have first := hmax _ splice
  simp only [Walk.length_append, Walk.take_length, Nat.min_eq_left hi,
    Walk.drop_length] at first
  have Dstart {t : ℕ} (ht : t ≤ D.length) (e : D.getVert t = P.getVert i) : t = 0 := by
    exact hD.getVert_injOn ht (Nat.zero_le D.length) (by simpa only [Walk.getVert_zero] using e)
  have Dend {t : ℕ} (ht : t ≤ D.length) (e : D.getVert t = P.getVert j) : t = D.length := by
    exact hD.getVert_injOn ht (show D.length ≤ D.length from le_rfl) (by simpa only [Walk.getVert_length] using e)
  have leftExtension := append_path_if_meet_at_joint (D.take (D.length-1)).reverse (P.drop i)
      ((D.take _).isPath_reverse_iff.mpr (hD.take _)) (hP.drop _) (by
    intro x hx hx'
    simp only [Walk.support_reverse, List.mem_reverse] at hx
    obtain ⟨k,hk,rfl⟩ := spine_take_index D _ hx
    obtain ⟨r,hir,hr,he⟩ := spine_drop_index P hi hx'
    have hm := meet _ (D.getVert_mem_support k) (he ▸ P.getVert_mem_support r)
    rcases hm with h | h
    · exact h
    · have := Dend (by omega) h
      omega)
  have second := hmax _ leftExtension
  simp only [Walk.length_append, Walk.length_reverse, Walk.take_length, 
    Nat.min_eq_left (Nat.sub_le D.length 1), Walk.drop_length] at second
  have rightExtension := append_path_if_meet_at_joint (P.take j) (D.drop 1).reverse
      (hP.take j) ((D.drop _).isPath_reverse_iff.mpr (hD.drop _)) (by
    intro x hx hx'
    simp only [Walk.support_reverse, List.mem_reverse] at hx'
    obtain ⟨k,hk,hk',rfl⟩ := spine_drop_index D hpos hx'
    obtain ⟨r,hr,he⟩ := spine_take_index P _ hx
    have hm := meet _ (D.getVert_mem_support k) (he ▸ P.getVert_mem_support r)
    rcases hm with h | h
    · have := Dstart hk' h
      omega
    · exact h)
  have third := hmax _ rightExtension
  simp only [Walk.length_append, Walk.length_reverse, Walk.take_length, 
    Nat.min_eq_left hj, Walk.drop_length] at third
  omega


/-- Detours of certified minimum length bound both the ordinary and the
wrap gap used in the finite contact sum. -/
theorem longest_spine_detour_pair (P : G.Walk u v) (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    {i j : ℕ} (hij : i < j) (hj : j ≤ P.length)
    (D : G.Walk (P.getVert i) (P.getVert j)) (hD : D.IsPath)
    (meet : ∀ x ∈ D.support, x ∈ P.support → x = P.getVert i ∨ x = P.getVert j)
    {d : ℕ} (hd : d ≤ D.length) :
    i+d ≤ j ∧ j+d ≤ i+(P.length+1) := by
  obtain ⟨h₁,h₂,h₃⟩ := longest_spine_detour_gaps P hP hmax hij hj D hD meet
  omega

/-- An external leg rooted on a longest path cannot run past either end of
the spine; joining the leg to each of the two subpaths proves both bounds. -/
theorem longest_spine_leg_bounds (P : G.Walk u v) (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    {i : ℕ} (hi : i ≤ P.length) (D : G.Walk (P.getVert i) w) (hD : D.IsPath)
    (meet : ∀ x ∈ D.support, x ∈ P.support → x = P.getVert i) :
    D.length ≤ i ∧ D.length ≤ P.length-i ∧ 2*D.length ≤ P.length := by
  have ha := append_path_if_meet_at_joint (P.take i) D (hP.take _) hD (by
    intro x hx hd
    obtain ⟨t,_,rfl⟩ := spine_take_index P i hx
    exact meet _ hd (P.getVert_mem_support t))
  have hb := append_path_if_meet_at_joint D.reverse (P.drop i)
    (D.isPath_reverse_iff.mpr hD) (hP.drop _) (by
    intro x hx hd
    obtain ⟨t,_,_,rfl⟩ := spine_drop_index P hi hd
    exact meet _ (by simpa only [Walk.support_reverse,List.mem_reverse] using hx)
      (P.getVert_mem_support t))
  have a := hmax _ ha
  have b := hmax _ hb
  simp only [Walk.length_append, Walk.take_length, Nat.min_eq_left hi] at a
  simp only [Walk.length_append, Walk.length_reverse, Walk.drop_length] at b
  omega

end W07Niko

/- Component: theory/ContactArithmetic.lean -/
namespace Nikoghosyan.Contacts

structure Contact where
  pos : ℕ
  wt : ℕ
  color : Bool
  deriving DecidableEq

def flip (x y : Contact) : ℕ := if x.color = y.color then 0 else 1

def step (k : ℕ) (x y : Contact) : ℕ := x.wt + y.wt + k * flip x y

def lastFrom (x : Contact) : List Contact → Contact
  | [] => x
  | y :: ys => lastFrom y ys

/-- Bounds on the ordinary gaps in the order along the original path. -/
def Forward (k : ℕ) (x : Contact) : List Contact → Prop
  | [] => True
  | y :: ys => x.pos + step k x y ≤ y.pos ∧ Forward k y ys

def total (xs : List Contact) : ℕ := (xs.map Contact.wt).sum

/-- The cost from x through the listed internal contacts to z. -/
def cost (k : ℕ) (x : Contact) : List Contact → Contact → ℕ
  | [], z => step k x z
  | y :: ys, z => step k x y + cost k y ys z

def changes (x : Contact) : List Contact → Contact → ℕ
  | [], z => flip x z
  | y :: ys, z => flip x y + changes y ys z

theorem cost_eq (k : ℕ) (x : Contact) (xs : List Contact) (z : Contact) :
    cost k x xs z = x.wt + z.wt + 2 * total xs + k * changes x xs z := by
  induction xs generalizing x with
  | nil => simp [cost, step, total, changes]
  | cons y ys ih =>
    simp only [cost, step, changes, total, List.map_cons, List.sum_cons]
    rw [ih]
    unfold total
    ring

theorem forward_cost (k n : ℕ) (x : Contact) (xs : List Contact) (z : Contact)
    (hf : Forward k x xs)
    (hw : (lastFrom x xs).pos + step k (lastFrom x xs) z ≤ z.pos + n) :
    x.pos + cost k x xs z ≤ z.pos + n := by
  induction xs generalizing x with
  | nil => simpa [cost, lastFrom] using hw
  | cons y ys ih =>
    obtain ⟨hxy, hy⟩ := hf
    have less := ih y hy (by simpa [lastFrom] using hw)
    simp only [cost]
    omega

theorem flip_triangle (x y z : Contact) : flip x z ≤ flip x y + flip y z := by
  rcases x with ⟨i,w,a⟩
  rcases y with ⟨j,v,b⟩
  rcases z with ⟨l,u,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [flip]

theorem changes_ge_flip (x : Contact) (xs : List Contact) (z : Contact) :
    flip x z ≤ changes x xs z := by
  induction xs generalizing x with
  | nil => simp [changes]
  | cons y ys ih =>
    exact (flip_triangle x y z).trans (Nat.add_le_add_left (ih y) _)

theorem changes_via (x : Contact) (xs : List Contact) (z v : Contact)
    (hv : v ∈ x :: xs) : flip x v + flip v z ≤ changes x xs z := by
  induction xs generalizing x with
  | nil =>
    simp only [List.mem_singleton] at hv
    subst v
    simp [changes, flip]
  | cons y ys ih =>
    rcases List.mem_cons.mp hv with rfl | h
    · simpa [flip] using changes_ge_flip v (y :: ys) z
    · have ht := flip_triangle x y v
      have hy := ih y h
      simp only [changes]
      omega

/-- The doubled sum of contact weights plus the actual color-change cost is
at most the length of the original path plus one. -/
theorem weighted_cycle (k p : ℕ) (x : Contact) (xs : List Contact)
    (hf : Forward k x xs)
    (hw : (lastFrom x xs).pos + step k (lastFrom x xs) x ≤ x.pos + (p+1)) :
    2 * total (x :: xs) + k * changes x xs x ≤ p+1 := by
  have h := forward_cost k (p+1) x xs x hf hw
  rw [cost_eq] at h
  simp only [total, List.map_cons, List.sum_cons] at h ⊢
  omega

/-- If both colors occur in cyclic order there are at least two transitions. -/
theorem mixed_weighted_cycle (k p : ℕ) (x : Contact) (xs : List Contact)
    (hf : Forward k x xs)
    (hw : (lastFrom x xs).pos + step k (lastFrom x xs) x ≤ x.pos + (p+1))
    (mixed : ∃ v ∈ x :: xs, v.color ≠ x.color) :
    2 * total (x :: xs) + 2 * k ≤ p+1 := by
  obtain ⟨v,hv,hc⟩ := mixed
  have hc' : x.color ≠ v.color := Ne.symm hc
  have h := changes_via x xs x v hv
  simp [flip, hc, hc'] at h
  have hmul : 2*k ≤ k*changes x xs x := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left k h
  exact (Nat.add_le_add_left hmul _).trans (weighted_cycle k p x xs hf hw)

/-- Numeric conclusion when a leg of length at least two has a foreign
tip-neighbor contact. The B contacts include its base. -/
theorem long_mixed_degree (p l deg b foreign : ℕ) (hl : 2 ≤ l)
    (hd : deg ≤ l+foreign)
    (hg : 2*(foreign+b+1)+2*(l-1) ≤ p+1) : deg+b ≤ p := by omega

theorem long_sole_degree (p l deg b : ℕ) (hd : deg ≤ l)
    (hleg : 2*l ≤ p) (hg : 2*b ≤ p) : deg+b ≤ p := by omega

theorem unit_degree (p deg b : ℕ) (hg : 2*deg ≤ p+1)
    (hb : b+1 ≤ deg) : deg+b ≤ p := by omega


private theorem step_comm (k : ℕ) (x y : Contact) : step k x y = step k y x := by
  simp [step, flip, eq_comm, Nat.add_comm]

private theorem lastFrom_mem (x : Contact) (xs : List Contact) : lastFrom x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [lastFrom]
  | cons y ys ih => exact List.mem_cons_of_mem _ (ih y)

private theorem forward_of_pairs (k : ℕ) (x : Contact) (xs : List Contact)
    (hs : (x :: xs).Pairwise (fun a b => a.pos < b.pos))
    (hg : ∀ a ∈ x :: xs, ∀ b ∈ x :: xs, a.pos < b.pos → a.pos + step k a b ≤ b.pos) :
    Forward k x xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    have hx := List.pairwise_cons.mp hs
    refine ⟨hg x (by simp) y (by simp) (hx.1 y (by simp)), ih y hx.2 ?_⟩
    exact fun a ha b hb => hg a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

private theorem cycle_of_pairs (k p : ℕ) (cs : List Contact) (hn : 2 ≤ cs.length)
    (hs : cs.Pairwise (fun a b => a.pos < b.pos))
    (hg : ∀ a ∈ cs, ∀ b ∈ cs, a.pos < b.pos →
      a.pos + step k a b ≤ b.pos ∧ b.pos + step k a b ≤ a.pos + (p+1)) :
    2 * total cs ≤ p+1 ∧
    (∀ a ∈ cs, ∀ b ∈ cs, a.color ≠ b.color → 2 * total cs + 2*k ≤ p+1) := by
  rcases cs with _ | ⟨x, _ | ⟨y,ys⟩⟩
  · simp at hn
  · simp at hn
  have hf := forward_of_pairs k x (y :: ys) hs (fun a ha b hb h => (hg a ha b hb h).1)
  let z := lastFrom x (y :: ys)
  have hz : z ∈ y :: ys := lastFrom_mem y ys
  have hlt : x.pos < z.pos := (List.pairwise_cons.mp hs).1 z hz
  have hw : z.pos + step k z x ≤ x.pos + (p+1) := by
    rw [step_comm]
    exact (hg x (by simp) z (List.mem_cons_of_mem _ hz) hlt).2
  constructor
  · have h := weighted_cycle k p x (y :: ys) hf hw
    omega
  · intro a ha b hb hab
    apply mixed_weighted_cycle k p x (y :: ys) hf hw
    by_cases ha' : a.color = x.color
    · exact ⟨b,hb, fun h => hab (ha'.trans h.symm)⟩
    · exact ⟨a,ha,ha'⟩

/-- Sum the detour constraints by sorting the finite set of contact indices.
The second inequality for each pair is the wrap bound from the two path ends. -/
theorem finset_gap_bounds {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (pos wt : ι → ℕ) (col : ι → Bool) (k p : ℕ)
    (hn : 2 ≤ S.card) (hpos : StrictMono pos)
    (hg : ∀ a ∈ S, ∀ b ∈ S, a < b →
      let d := wt a + wt b + (if col a = col b then 0 else k)
      pos a + d ≤ pos b ∧ pos b + d ≤ pos a + (p+1)) :
    2 * (∑ i ∈ S, wt i) ≤ p+1 ∧
    (∀ a ∈ S, ∀ b ∈ S, col a ≠ col b → 2*(∑ i ∈ S, wt i)+2*k ≤ p+1) := by
  classical
  let label : ι → Contact := fun i => ⟨pos i,wt i,col i⟩
  let cs := (S.sort (· ≤ ·)).map label
  have hm : ∀ x, x ∈ cs ↔ ∃ i ∈ S, label i = x := by
    intro x
    simp [cs]
  have hs : cs.Pairwise (fun a b => a.pos < b.pos) :=
    List.pairwise_map.mpr (S.sortedLT_sort.pairwise.imp (fun h => hpos h))
  have hg' : ∀ a ∈ cs, ∀ b ∈ cs, a.pos < b.pos →
      a.pos + step k a b ≤ b.pos ∧ b.pos + step k a b ≤ a.pos + (p+1) := by
    intro a ha b hb h
    obtain ⟨i,hi,rfl⟩ := (hm _).mp ha
    obtain ⟨j,hj,rfl⟩ := (hm _).mp hb
    have h' := hg i hi j hj (hpos.lt_iff_lt.mp h)
    by_cases he : col i = col j <;> simpa [label,step,flip,he] using h'
  have hw : total cs = ∑ i ∈ S, wt i := by
    have h := Finset.sum_map_toList S wt
    simpa [total, cs, label, List.map_map, Function.comp_def] using
      ((S.sort_perm_toList (· ≤ ·)).map wt).sum_eq.trans h
  have H := cycle_of_pairs k p cs (by simpa [cs] using hn) hs hg'
  rw [hw] at H
  refine ⟨H.1,?_⟩
  intro i hi j hj h
  exact H.2 (label i) ((hm _).mpr ⟨i,hi,rfl⟩) (label j) ((hm _).mpr ⟨j,hj,rfl⟩) h


/-- The single-color bound, covering both a singleton marked base and a longer set.
This version takes the tip's actual degree as the sum of the weights. -/
theorem unit_leg_contact_bound {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (u : ι) (pos wt : ι → ℕ) (p deg b : ℕ) (hu : u ∈ S) (hu1 : wt u = 1)
    (hpos : StrictMono pos) (hp : 1 ≤ p)
    (hdeg : deg = ∑ i ∈ S, wt i) (hb : b+1 ≤ deg)
    (hg : ∀ a ∈ S, ∀ c ∈ S, a<c →
      pos a + (wt a + wt c) ≤ pos c ∧ pos c + (wt a + wt c) ≤ pos a + (p+1)) :
    deg+b ≤ p := by
  classical
  by_cases h : 2 ≤ S.card
  · have g := finset_gap_bounds S pos wt (fun _ => false) 0 p h hpos (by simpa using hg)
    exact unit_degree p deg b (hdeg ▸ g.1) hb
  · have he : ({u} : Finset ι) = S := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hu) (by simpa using (show S.card ≤ 1 by omega))
    rw [← he] at hdeg
    simp only [Finset.sum_singleton, hu1] at hdeg
    omega

/-- Two-color contact inequality for a positive leg of length at least two.
A marks foreign tip contacts. B consists of the trivial bases adjacent to the
first vertex. The anchor is an additional contact of the second color. -/
theorem long_leg_contact_bound {ι : Type*} [LinearOrder ι] (A B : Finset ι)
    (u : ι) (pos wt : ι → ℕ) (p l deg : ℕ)
    (huA : u ∉ A) (huB : u ∉ B) (hAB : Disjoint A B)
    (hpos : StrictMono pos) (hl : 2 ≤ l) (hleg : 2*l ≤ p)
    (hdeg : deg ≤ l + ∑ i ∈ A, wt i)
    (hg : ∀ a ∈ A ∪ insert u B, ∀ b ∈ A ∪ insert u B, a<b →
      let val := fun i => if i ∈ A then wt i else 1
      let col := fun i => decide (i ∈ A)
      let d := val a + val b + if col a = col b then 0 else l-1
      pos a + d ≤ pos b ∧ pos b + d ≤ pos a + (p+1)) :
    deg+B.card ≤ p := by
  classical
  let S := A ∪ insert u B
  let val := fun i => if i ∈ A then wt i else 1
  let col := fun i => decide (i ∈ A)
  have hdis : Disjoint A (insert u B) := by
    apply Finset.disjoint_left.mpr
    intro i hi h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact huA hi
    · exact Finset.disjoint_left.mp hAB hi h
  have htotal : (∑ i ∈ S, val i) = (∑ i ∈ A, wt i) + B.card + 1 := by
    rw [Finset.sum_union hdis]
    have h₁ : (∑ i ∈ A, val i) = ∑ i ∈ A, wt i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [val,hi]
    have h₂ : (∑ i ∈ insert u B, val i) = (insert u B).card := by
      calc
        _ = ∑ _i ∈ insert u B, 1 := by
          apply Finset.sum_congr rfl
          intro i hi
          have hh : i ∉ A := fun h => Finset.disjoint_left.mp hdis h hi
          simp [val,hh]
        _ = _ := by simp
    rw [h₁,h₂,Finset.card_insert_of_notMem huB]
    omega
  have huS : u ∈ S := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  by_cases ha : A.Nonempty
  · obtain ⟨a,ha⟩ := ha
    have haS : a ∈ S := Finset.mem_union_left _ ha
    have hn : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨a,haS,u,huS,fun h => huA (h ▸ ha)⟩
    have h := (finset_gap_bounds S pos val col (l-1) p hn hpos hg).2 a haS u huS
      (by simp [col,ha,huA])
    rw [htotal] at h
    exact long_mixed_degree _ _ _ _ _ hl hdeg h
  · have hA : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    have hdeg' : deg ≤ l := by simpa [hA] using hdeg
    by_cases hB : B.Nonempty
    · obtain ⟨b,hb⟩ := hB
      have hbS : b ∈ S := Finset.mem_union_right _ (Finset.mem_insert_of_mem hb)
      have hn : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨b,hbS,u,huS,fun h => huB (h ▸ hb)⟩
      have h := (finset_gap_bounds S pos val col (l-1) p hn hpos hg).1
      rw [htotal] at h
      simp only [hA,Finset.sum_empty,zero_add] at h
      exact long_sole_degree p l deg B.card hdeg' hleg (by omega)
    · have : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      simp only [this,Finset.card_empty,Nat.add_zero]
      omega

end Nikoghosyan.Contacts

/- Component: spreading/ContactRoutes.lean -/
namespace W07Niko
open SimpleGraph
namespace Spreading

variable {V I : Type*} {G : SimpleGraph V} {base : I → V}

/-- The part of a branch available to a spoke. On the distinguished branch, only the base is
available; all its remaining vertices are reserved for joining the two types of contacts. -/
def zone (S : Spreading G base) (i j : I) : Set V :=
  {x | x ∈ (S.leg j).path.support ∧ (j = i → x = base i)}

def corridor (S : Spreading G base) (i : I) : Set V :=
  {x | x ∈ (S.leg i).path.support.tail}

lemma base_mem_zone (S : Spreading G base) (i j : I) : base j ∈ S.zone i j :=
  ⟨(S.leg j).path.start_mem_support, fun eq ↦ congrArg base eq⟩

lemma zones_disjoint (S : Spreading G base) (i : I) {j k : I} (hne : j ≠ k) :
    Disjoint (S.zone i j) (S.zone i k) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ S.separate hne hx.1 hy.1

lemma zone_corridor_disjoint (S : Spreading G base) (i j : I) :
    Disjoint (S.zone i j) (S.corridor i) := by
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  by_cases hji : j = i
  · have heq := hx.2 hji
    have hnd := (S.leg i).simple.support_nodup
    rw [← (S.leg i).path.cons_tail_support, List.nodup_cons] at hnd
    change x ∈ (S.leg i).path.support.tail at hy
    rw [heq] at hy
    exact hnd.1 hy
  · exact S.separate hji hx.1 (List.mem_of_mem_tail hy)

def hub (S : Spreading G base) (i : I) (tip : Bool) : V :=
  if tip then (S.leg i).tip else (S.leg i).path.getVert 1

lemma hub_mem_corridor (S : Spreading G base) (i : I) (ha : (S.leg i).path.length ≠ 0)
    (t : Bool) : S.hub i t ∈ S.corridor i := by
  let L := (S.leg i).path
  have hnil : ¬ L.Nil := by simpa [L] using ha
  change S.hub i t ∈ L.support.tail
  rw [← L.support_tail_of_not_nil hnil]
  cases t
  · exact L.tail.start_mem_support
  · exact L.tail.end_mem_support

structure Spoke (S : Spreading G base) (i j : I) (t : Bool) where
  route : G.Walk (base j) (S.hub i t)
  simple : route.IsPath
  confined : ∀ x ∈ route.support, x = S.hub i t ∨ x ∈ S.zone i j

lemma exists_A_spoke (S : Spreading G base) {i j : I} (hne : i ≠ j)
    (hn : (S.contacts i j).Nonempty) :
    ∃ W : S.Spoke i j true, (S.contacts i j).card ≤ W.route.length := by
  obtain ⟨Q, hQ, hlen, hsup⟩ := S.foreign_contact_route hne hn
  refine ⟨⟨Q, hQ, ?_⟩, hlen⟩
  intro x hx
  rcases hsup x hx with eq | hm
  · exact Or.inl eq
  · exact Or.inr ⟨hm, fun h ↦ (hne h.symm).elim⟩

def BSpoke (S : Spreading G base) {i j : I} (h : G.Adj (base j) (S.hub i false)) :
    S.Spoke i j false where
  route := h.toWalk
  simple := Walk.IsPath.of_adj h
  confined := by
    intro x hx
    rw [h.support_toWalk] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact hx.elim (fun e ↦ Or.inr (e ▸ S.base_mem_zone i j)) Or.inl

/-- The two types of spokes meet opposite ends of the pivot's leg, except for its initial edge. -/
lemma exists_corridor_connector (S : Spreading G base) (i : I)
    (ha : (S.leg i).path.length ≠ 0) (s t : Bool) :
    ∃ R : G.Walk (S.hub i s) (S.hub i t), R.IsPath ∧
      R.length = (if s = t then 0 else (S.leg i).path.length - 1) ∧
      ∀ x ∈ R.support, x ∈ S.corridor i := by
  let L := (S.leg i).path
  have hnil : ¬ L.Nil := by simpa [L] using ha
  have hs : L.tail.IsPath := Walk.IsPath.mk' <| by
    rw [L.support_tail_of_not_nil hnil]
    exact (S.leg i).simple.support_nodup.tail
  have sub : ∀ x ∈ L.tail.support, x ∈ S.corridor i := by
    intro x hx
    rwa [L.support_tail_of_not_nil hnil] at hx
  have hsrev : ∀ x ∈ L.tail.reverse.support, x ∈ S.corridor i := by
    simpa only [Walk.support_reverse, List.mem_reverse] using sub
  by_cases e : s = t
  · subst t
    exact ⟨.nil, .nil, by simp, by simpa using S.hub_mem_corridor i ha s⟩
  · cases s <;> cases t <;> simp_all only [Bool.false_eq_true, Bool.true_eq_false, ne_eq,
      not_true_eq_false, not_false_eq_true, reduceIte]
    · exact ⟨L.tail, hs, L.length_tail, sub⟩
    · exact ⟨L.tail.reverse, L.tail.isPath_reverse_iff.mpr hs, (Walk.length_reverse L.tail).trans L.length_tail, hsrev⟩

/-- Two distinct-contact spokes joined along the reserved corridor make a simple detour. -/
lemma exists_two_spoke_detour (S : Spreading G base) {i j k : I}
    (ha : (S.leg i).path.length ≠ 0) (hjk : j ≠ k) {s t : Bool}
    (J : S.Spoke i j s) (K : S.Spoke i k t) :
    ∃ D : G.Walk (base j) (base k), D.IsPath ∧
      D.length = J.route.length + K.route.length +
        (if s = t then 0 else (S.leg i).path.length - 1) ∧
      ∀ x ∈ D.support, x ∈ S.zone i j ∨ x ∈ S.zone i k ∨ x ∈ S.corridor i := by
  obtain ⟨R, hR, lenR, subR⟩ := S.exists_corridor_connector i ha s t
  have disj := Set.disjoint_left.mp (S.zone_corridor_disjoint i j)
  have disk := Set.disjoint_left.mp (S.zone_corridor_disjoint i k)
  have disjk := Set.disjoint_left.mp (S.zones_disjoint i hjk)
  have hJR : (J.route.append R).IsPath := by
    apply path_append_one_intersection J.simple hR
    intro x hx hr
    exact (J.confined x hx).resolve_right (fun hz ↦ disj hz (subR x hr))
  let D := (J.route.append R).append K.route.reverse
  have hm : D.IsPath := by
    apply path_append_one_intersection hJR (K.route.isPath_reverse_iff.mpr K.simple)
    intro x hx hy
    have hy' : x ∈ K.route.support := by simpa using hy
    apply (K.confined x hy').resolve_right
    intro hk
    rcases (J.route.mem_support_append_iff R).mp hx with hJ | hR'
    · rcases J.confined x hJ with eq | hj
      · exact disk hk (eq ▸ S.hub_mem_corridor i ha s)
      · exact disjk hj hk
    · exact disk hk (subR x hR')
  refine ⟨D, hm, ?_, ?_⟩
  · simp [D, lenR, Nat.add_right_comm]
  · intro x hx
    rcases ((J.route.append R).mem_support_append_iff K.route.reverse).mp hx with h | h
    · rcases (J.route.mem_support_append_iff R).mp h with hj | hr
      · rcases J.confined x hj with eq | hz
        · exact Or.inr <| Or.inr (eq ▸ S.hub_mem_corridor i ha s)
        · exact Or.inl hz
      · exact Or.inr <| Or.inr (subR x hr)
    · rcases K.confined x (by simpa using h) with eq | hz
      · exact Or.inr <| Or.inr (eq ▸ S.hub_mem_corridor i ha t)
      · exact Or.inr (Or.inl hz)

end Spreading
end W07Niko

/- Component: spreading/PivotData.lean -/
namespace W07Niko
open SimpleGraph
namespace Spreading
variable {V I : Type*} {G : SimpleGraph V} {base : I → V}

variable [Fintype I]

noncomputable def foreignBases (S : Spreading G base) (i : I) : Finset I := by
  classical
  exact Finset.univ.filter fun j ↦ i ≠ j ∧ (S.contacts i j).Nonempty

@[simp] lemma mem_foreignBases (S : Spreading G base) {i j : I} :
    j ∈ S.foreignBases i ↔ i ≠ j ∧ (S.contacts i j).Nonempty := by
  classical
  simp [foreignBases]

noncomputable def trivialRows (S : Spreading G base) (i : I) : Finset I := by
  classical
  exact Finset.univ.filter fun j ↦ (S.leg j).path.length = 0 ∧ G.Adj (base j) (S.hub i false)

lemma mem_trivialRows (S : Spreading G base) {i j : I} :
    j ∈ S.trivialRows i ↔ (S.leg j).path.length = 0 ∧ G.Adj (base j) (S.hub i false) := by
  classical
  simp [trivialRows]

omit [Fintype I] in
lemma base_injective (S : Spreading G base) : Function.Injective base := by
  intro i j h
  by_contra ne
  exact S.separate ne (S.leg i).path.start_mem_support (by rw [h]; exact (S.leg j).path.start_mem_support)

omit [Fintype I] in
lemma base_adj_hub (S : Spreading G base) {i : I} (h : (S.leg i).path.length ≠ 0) :
    G.Adj (base i) (S.hub i false) := by
  have a := (S.leg i).path.adj_getVert_succ (show 0 < (S.leg i).path.length by omega)
  simpa [hub] using a

omit [Fintype I] in
lemma tip_not_prefix_one (S : Spreading G base) {i : I} (hl : 2 ≤ (S.leg i).path.length) :
    (S.leg i).tip ∉ ((S.leg i).path.take 1).support := by
  let P := (S.leg i).path
  intro hm
  obtain ⟨n, hn, hnl⟩ := Walk.mem_support_iff_exists_getVert.mp hm
  have eq : P.getVert (min 1 n) = P.getVert P.length := by
    simpa only [Walk.take_getVert, Walk.getVert_length] using hn
  have hinj := (S.leg i).simple.getVert_injOn
  have idx : min 1 n = P.length := hinj (show min 1 n ∈ {k | k ≤ P.length} by
    change min 1 n ≤ P.length
    exact (Nat.min_le_left _ _).trans (by dsimp [P]; omega))
    (show P.length ∈ {k | k ≤ P.length} by exact Nat.le_refl _) eq
  have q := Nat.min_le_left 1 n
  dsimp [P] at idx
  omega

lemma foreign_not_trivial (S : Spreading G base) (hS : S.Extremal) {i j : I}
    (hl : 2 ≤ (S.leg i).path.length) (hj : j ∈ S.foreignBases i) :
    (S.leg j).path.length ≠ 0 := by
  rintro hj0
  have hs : (S.leg j).path.support = [base j] :=
    Walk.nil_iff_support_eq.mp (by simpa using hj0)
  obtain ⟨w, hw⟩ := (S.mem_foreignBases.mp hj).2
  obtain ⟨hw₁, hw₂⟩ := S.mem_contacts.mp hw
  have heq : w = base j := by simpa [hs] using hw₁
  have hpre := S.trivial_neighbor_own_prefix hS hj0 (S.leg i).path.end_mem_support
    (heq ▸ hw₂.symm)
  exact S.tip_not_prefix_one hl hpre

lemma A_B_disjoint (S : Spreading G base) (hS : S.Extremal) {i : I}
    (hl : 2 ≤ (S.leg i).path.length) :
    Disjoint (S.foreignBases i) (S.trivialRows i) :=
  Finset.disjoint_left.mpr fun _ hj hk ↦
    S.foreign_not_trivial hS hl hj (S.mem_trivialRows.mp hk).1

lemma degree_eq_own_add_foreign [Fintype V] [DecidableRel G.Adj]
    (S : Spreading G base) (hS : S.Extremal) (i : I) :
    G.degree (S.leg i).tip = (S.contacts i i).card +
      ∑ j ∈ S.foreignBases i, (S.contacts i j).card := by
  classical
  have inc : i ∉ S.foreignBases i := by simp
  have hu : insert i (S.foreignBases i) ⊆ Finset.univ := Finset.subset_univ _
  have hzero : ∀ j ∈ (Finset.univ : Finset I), j ∉ insert i (S.foreignBases i) →
      (S.contacts i j).card = 0 := by
    intro j _ hn
    have neq : i ≠ j := fun h ↦ hn (by simp [h])
    have hn' : ¬ (S.contacts i j).Nonempty := fun h ↦
      hn (Finset.mem_insert_of_mem (S.mem_foreignBases.mpr ⟨neq,h⟩))
    simpa using hn'
  rw [S.degree_eq_sum_contacts hS, ← Finset.sum_subset hu hzero, Finset.sum_insert inc]

omit [Fintype I] in
lemma unit_hub_eq_tip (S : Spreading G base) {i : I} (hl : (S.leg i).path.length = 1) :
    S.hub i false = (S.leg i).tip := by
  exact (S.leg i).path.getVert_of_length_le hl.le

omit [Fintype I] in
lemma unit_own_card (S : Spreading G base) {i : I} (hl : (S.leg i).path.length = 1) :
    (S.contacts i i).card = 1 := by
  have le := S.own_contacts_card i
  have adj := (S.leg i).path.adj_of_length_eq_one hl
  have hm := S.mem_contacts.mpr ⟨(S.leg i).path.start_mem_support, adj.symm⟩
  have pos := Finset.card_pos.mpr (show (S.contacts i i).Nonempty from ⟨_,hm⟩)
  omega

lemma unit_B_card [Fintype V] [DecidableRel G.Adj] (S : Spreading G base) {i : I}
    (hl : (S.leg i).path.length = 1) :
    (S.trivialRows i).card + 1 ≤ G.degree (S.leg i).tip := by
  classical
  have hbad : i ∉ S.trivialRows i := fun h ↦ by
    have hz := (S.mem_trivialRows.mp h).1
    omega
  let T := insert i (S.trivialRows i)
  have sub : T.image base ⊆ G.neighborFinset (S.leg i).tip := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    apply (G.mem_neighborFinset ..).mpr
    rcases Finset.mem_insert.mp hj with rfl | hb
    · exact ((S.leg j).path.adj_of_length_eq_one hl).symm
    · have ha := (S.mem_trivialRows.mp hb).2
      rw [S.unit_hub_eq_tip hl] at ha
      exact ha.symm
  have hh := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ S.base_injective] at hh
  change (insert i (S.trivialRows i)).card ≤ _ at hh
  rwa [Finset.card_insert_of_notMem hbad] at hh

end Spreading
end W07Niko

/- Component: cycle/SpreadingRoutes.lean -/
namespace W07Niko

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- An arm of a spreading over a path can meet the spine only at its own root. -/
theorem spreading_meets_spine {P : G.Walk u v}
    (S : Spreading G (fun i : Fin (P.length+1) => P.getVert i.val))
    (i : Fin (P.length+1)) {x : V} (hx : x ∈ (S.leg i).path.support) (hp : x ∈ P.support) :
    x = P.getVert i.val := by
  obtain ⟨n, heq, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hp
  let k : Fin (P.length+1) := ⟨n, by omega⟩
  have hk : x ∈ (S.leg k).path.support := heq ▸ (S.leg k).path.start_mem_support
  have hki : k = i := by by_contra h; exact S.separate h hk hx
  exact heq.symm.trans (congrArg (fun t : Fin (P.length+1) => P.getVert t.val) hki)

private theorem exists_spine_segment {P : G.Walk u v} (hP : P.IsPath)
    (i j : Fin (P.length+1)) (hij : i ≤ j) :
    ∃ M : G.Walk (P.getVert i.val) (P.getVert j.val), M.IsPath ∧
      M.length = j.val - i.val ∧ ∀ x ∈ M.support, x ∈ P.support := by
  have hij' : i.val ≤ j.val := hij
  have hj : j.val ≤ P.length := by omega
  let T := P.take j.val
  let D := T.drop i.val
  have hs : T.getVert i.val = P.getVert i.val := by simp [T, Nat.min_eq_right hij']
  refine ⟨D.copy hs rfl, ?_, ?_, ?_⟩
  · simpa [D, T] using (hP.take j.val).drop i.val
  · simp [D, T, Nat.min_eq_left hj]
  · intro x hx
    simp only [Walk.support_copy, D, T, Walk.drop_support_eq_support_drop_min, Walk.support_take] at hx
    exact List.mem_of_mem_take (List.mem_of_mem_drop hx)

private theorem spreading_route_in_order {P : G.Walk u v} (hP : P.IsPath)
    (S : Spreading G (fun i : Fin (P.length+1) => P.getVert i.val))
    (i j : Fin (P.length+1)) (hij : i < j) :
    ∃ Q : G.Walk (S.leg i).tip (S.leg j).tip,
      Q.IsPath ∧ Nat.dist i.val j.val ≤ Q.length := by
  obtain ⟨M, hM, hlen, sub⟩ := exists_spine_segment hP i j hij.le
  let L := (S.leg i).path.reverse
  let R := (S.leg j).path
  have hL : L.IsPath := (S.leg i).path.isPath_reverse_iff.mpr (S.leg i).simple
  have first : (L.append M).IsPath := path_append_one_intersection hL hM (by
    intro x hx hx'
    exact spreading_meets_spine S i (by simpa [L] using hx) (sub x hx'))
  have second : ((L.append M).append R).IsPath := path_append_one_intersection first (S.leg j).simple (by
    intro x hx hx'
    rcases (Walk.mem_support_append_iff L M).mp hx with h | h
    · exact (S.separate hij.ne (by simpa [L] using h) hx').elim
    · exact spreading_meets_spine S j hx' (sub x h))
  refine ⟨(L.append M).append R, second, ?_⟩
  simp only [Walk.length_append, hlen, Nat.dist_eq_sub_of_le (show i.val ≤ j.val from hij.le)]
  omega

/-- Travel from either tip down one arm, along the spine, and up the other.
The spine segment alone realizes the distance between the root positions. -/
theorem spreading_terminal_routes {P : G.Walk u v} (hP : P.IsPath)
    (S : Spreading G (fun i : Fin (P.length+1) => P.getVert i.val))
    (i j : Fin (P.length+1)) :
    ∃ Q : G.Walk (S.leg i).tip (S.leg j).tip,
      Q.IsPath ∧ Nat.dist i.val j.val ≤ Q.length := by
  rcases lt_trichotomy i j with h | h | h
  · exact spreading_route_in_order hP S i j h
  · subst j
    exact ⟨Walk.nil, Walk.IsPath.nil, by simp⟩
  · obtain ⟨Q, hQ, hlen⟩ := spreading_route_in_order hP S j i h
    exact ⟨Q.reverse, Q.isPath_reverse_iff.mpr hQ, by simpa [Nat.dist_comm i.val j.val] using hlen⟩

end W07Niko

/- Component: cycle/SpokeGaps.lean -/
namespace W07Niko

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Every two weighted spokes give ordinary and wrap gap inequalities on the
longest spine. A change in spoke type contributes the interior of the pivot arm. -/
theorem spoke_pair_gap {P : G.Walk u v} (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (S : Spreading G (fun i : Fin (P.length+1) => P.getVert i.val))
    {i j k : Fin (P.length+1)} (ha : (S.leg i).path.length ≠ 0) (hjk : j < k)
    {s t : Bool} (J : S.Spoke i j s) (K : S.Spoke i k t)
    {a b : ℕ} (hJ : a ≤ J.route.length) (hK : b ≤ K.route.length) :
    let d := a+b+(if s=t then 0 else (S.leg i).path.length-1)
    j.val+d ≤ k.val ∧ k.val+d ≤ j.val+(P.length+1) := by
  obtain ⟨D, hD, hlen, sub⟩ := S.exists_two_spoke_detour ha hjk.ne J K
  have meet (x : V) (hx : x ∈ D.support) (hp : x ∈ P.support) :
      x = P.getVert j.val ∨ x = P.getVert k.val := by
    rcases sub x hx with h | h | h
    · exact Or.inl (spreading_meets_spine S j h.1 hp)
    · exact Or.inr (spreading_meets_spine S k h.1 hp)
    · change x ∈ (S.leg i).path.support.tail at h
      have eq := spreading_meets_spine S i (List.mem_of_mem_tail h) hp
      have nd := (S.leg i).simple.support_nodup
      rw [← (S.leg i).path.cons_tail_support, List.nodup_cons] at nd
      rw [eq] at h
      exact (nd.1 h).elim
  apply longest_spine_detour_pair P hP hmax (show j.val < k.val from hjk) (by omega) D hD meet
  omega

theorem pivot_twice_length_le {P : G.Walk u v} (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (S : Spreading G (fun i : Fin (P.length+1) => P.getVert i.val))
    (i : Fin (P.length+1)) : 2*(S.leg i).path.length ≤ P.length :=
  (longest_spine_leg_bounds P hP hmax (show i.val ≤ P.length by omega)
    (S.leg i).path (S.leg i).simple (fun _ hx hp => spreading_meets_spine S i hx hp)).2.2

end W07Niko

/- Component: theory/IncidenceBalance.lean -/
namespace W07Niko.Spreading

open SimpleGraph

variable {V I : Type*} {G : SimpleGraph V} {base : I → V}

/-- The same adjacency pairs are counted from each active first vertex and
from each trivial base. The parent uses the equality to cancel the excess
term in the trivial endpoints' degree bound. -/
theorem incidence_balance [Fintype I] [DecidableEq I] (S : Spreading G base)
    (activeIndices : Finset I)
    (ha : ∀ i, i ∈ activeIndices ↔ (S.leg i).path.length ≠ 0) :
    (∑ i ∈ activeIndices, (S.trivialRows i).card) =
      ∑ j ∈ Finset.univ \ activeIndices, (S.incidentLegs j).card := by
  classical
  let R : I → I → Prop := fun i j => G.Adj (base j) ((S.leg i).path.getVert 1)
  have rows (i : I) : S.trivialRows i = (Finset.univ \ activeIndices).bipartiteAbove R i := by
    ext j
    simp [mem_trivialRows, Finset.bipartiteAbove, ha, R, hub]
  have columns (j : I) : S.incidentLegs j = activeIndices.bipartiteBelow R j := by
    ext i
    simp [mem_incidentLegs, Finset.bipartiteBelow, ha, R]
  simp_rw [rows, columns]
  exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R

end W07Niko.Spreading

/- Component: spreading/LongPivot.lean -/
namespace W07Niko

open SimpleGraph
namespace Spreading

variable {V I : Type*} {G : SimpleGraph V} {base : I → V}

lemma long_contact_spoke [Fintype I] [DecidableEq I] (S : Spreading G base) {i j : I}
    (hi : (S.leg i).path.length ≠ 0) (hj : j ∈ S.foreignBases i ∪ insert i (S.trivialRows i)) :
    ∃ W : S.Spoke i j (decide (j ∈ S.foreignBases i)),
      (if j ∈ S.foreignBases i then (S.contacts i j).card else 1) ≤ W.route.length := by
  by_cases hA : j ∈ S.foreignBases i
  · obtain ⟨hn, hne⟩ := S.mem_foreignBases.mp hA
    have ht : decide (j ∈ S.foreignBases i) = true := decide_eq_true hA
    rw [ht, if_pos hA]
    exact S.exists_A_spoke hn hne
  · have hB := (Finset.mem_union.mp hj).resolve_left hA
    have adj : G.Adj (base j) (S.hub i false) := by
      rcases Finset.mem_insert.mp hB with rfl | h
      · exact S.base_adj_hub hi
      · exact (S.mem_trivialRows.mp h).2
    have ht : decide (j ∈ S.foreignBases i) = false := decide_eq_false hA
    rw [ht, if_neg hA]
    exact ⟨S.BSpoke adj, show 1 ≤ adj.toWalk.length by simp⟩

end Spreading

variable {V : Type*} {G : SimpleGraph V}

theorem long_pivot_degree {u v : V} [Fintype V] [DecidableRel G.Adj] {P : G.Walk u v}
    (hP : P.IsPath) (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (S : Spreading G (fun i : Fin (P.length+1) ↦ P.getVert i.val)) (hS : S.Extremal)
    (i : Fin (P.length+1)) (hl : 2 ≤ (S.leg i).path.length) :
    G.degree (S.leg i).tip + (S.trivialRows i).card ≤ P.length := by
  classical
  have hA : i ∉ S.foreignBases i := by simp
  have hB : i ∉ S.trivialRows i := fun h ↦ by
    obtain ⟨h0,_⟩ := S.mem_trivialRows.mp h
    omega
  apply Nikoghosyan.Contacts.long_leg_contact_bound (S.foreignBases i) (S.trivialRows i) i
      Fin.val (fun j ↦ (S.contacts i j).card) P.length (S.leg i).path.length
      (G.degree (S.leg i).tip) hA hB (S.A_B_disjoint hS hl) (fun _ _ h ↦ h) hl
      (pivot_twice_length_le hP hmax S i)
  · rw [S.degree_eq_own_add_foreign hS i]
    exact Nat.add_le_add_right (S.own_contacts_card i) _
  · intro a ha b hb hab
    have hi : (S.leg i).path.length ≠ 0 := by omega
    obtain ⟨J, hJ⟩ := S.long_contact_spoke hi ha
    obtain ⟨K, hK⟩ := S.long_contact_spoke hi hb
    exact spoke_pair_gap hP hmax S hi hab J K hJ hK

end W07Niko

/- Component: cycle/UnitLeg.lean -/
namespace W07Niko

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u v : V}

/-- A pivot leg with exactly one edge pays for the trivial bases adjacent to
its endpoint. All contact spokes join at this same endpoint. -/
theorem unit_leg_degree_bound {P : G.Walk u v} (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (S : Spreading G (fun i : Fin (P.length+1) => P.getVert i.val)) (hS : S.Extremal)
    (i : Fin (P.length+1)) (hl : (S.leg i).path.length = 1) :
    G.degree (S.leg i).tip + (S.trivialRows i).card ≤ P.length := by
  classical
  let A := S.foreignBases i
  let B := insert i A
  let wt (j : Fin (P.length+1)) := (S.contacts i j).card
  have ha : (S.leg i).path.length ≠ 0 := by omega
  have hi : i ∉ A := by simp [A]
  have own : wt i = 1 := S.unit_own_card hl
  have spoke (j : Fin (P.length+1)) (hj : j ∈ B) :
      ∃ t : Bool, ∃ J : S.Spoke i j t, wt j ≤ J.route.length := by
    rcases Finset.mem_insert.mp hj with rfl | hj
    · let J := S.BSpoke (S.base_adj_hub ha)
      refine ⟨false, J, ?_⟩
      simp [J, Spreading.BSpoke, own]
    · obtain ⟨hne, hnon⟩ := S.mem_foreignBases.mp hj
      obtain ⟨J, hJ⟩ := S.exists_A_spoke hne hnon
      exact ⟨true, J, hJ⟩
  refine Nikoghosyan.Contacts.unit_leg_contact_bound B i Fin.val wt P.length _ _
      (Finset.mem_insert_self _ _) own (fun _ _ h => h) ?_ ?_ (S.unit_B_card hl) ?_
  · have := pivot_twice_length_le hP hmax S i
    omega
  · rw [show B = insert i A from rfl, Finset.sum_insert hi]
    exact S.degree_eq_own_add_foreign hS i
  · intro j hj k hk hjk
    obtain ⟨s, J, hJ⟩ := spoke j hj
    obtain ⟨t, K, hK⟩ := spoke k hk
    have pair := spoke_pair_gap hP hmax S ha hjk J K hJ hK
    simpa [hl] using pair

end W07Niko

/- Component: IntegrationArithmetic.lean -/
namespace W07Niko

open scoped BigOperators

theorem degree_sum_from_active_inactive {I : Type*} [Fintype I] [DecidableEq I]
    (active : Finset I) (d b e : I → ℕ) (p : ℕ)
    (ha : ∀ i ∈ active, d i + b i ≤ p)
    (hi : ∀ i ∉ active, d i ≤ p + e i)
    (balance : (∑ i ∈ active, b i) = ∑ i ∈ Finset.univ \ active, e i) :
    ∑ i, d i ≤ Fintype.card I * p := by
  classical
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    show d i + (if i ∈ active then b i else 0) ≤
      p + (if i ∈ active then 0 else e i) from by
        by_cases h : i ∈ active
        · simpa [h] using ha i h
        · simpa [h] using hi i h)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at total
  have hb : (∑ i, if i ∈ active then b i else 0) = ∑ i ∈ active, b i := by
    simp
  have he : (∑ i, if i ∈ active then 0 else e i) =
      ∑ i ∈ Finset.univ \ active, e i := by
    calc
      _ = ∑ i, if i ∉ active then e i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ active <;> simp [h]
      _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp
  rw [hb, he, ← balance] at total
  omega

theorem circumference_from_degree_and_incidence
    (m δ c unionSize : ℕ) (hm : 0 < m) (d z : Fin m → ℕ)
    (degree : ∀ i, δ ≤ d i + z i)
    (outside : (∑ i, d i) ≤ m * (m - 1))
    (packing : (∑ i, z i) + unionSize ≤ c)
    (inside_union : ∀ i, z i ≤ unionSize) :
    ((m : ℝ) + 1) * ((δ : ℝ) + 1 - m) ≤ c := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    norm_num
  have degreeR (i : Fin m) : (δ : ℝ) ≤ (d i : ℝ) + (z i : ℝ) := by
    exact_mod_cast degree i
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => degreeR i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at total
  have outsideR : (∑ i, (d i : ℝ)) ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast outside
  rw [hsub] at outsideR
  have packingR : (∑ i, (z i : ℝ)) + unionSize ≤ c := by
    exact_mod_cast packing
  have memberR (i : Fin m) : (z i : ℝ) ≤ unionSize := by
    exact_mod_cast inside_union i
  have unionR := Finset.sum_le_sum (s := Finset.univ) (fun i _ => memberR i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at unionR
  have support_lower : (δ : ℝ) + 1 - m ≤ unionSize := by
    nlinarith
  nlinarith

end W07Niko

/- Component: spreading/DegreeSum.lean -/
namespace W07Niko

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {u v : V}

/-- The correction from trivial roots is paid for by the positive legs, so the terminal
degrees in the outside graph have average at most the length of the longest spine. -/
theorem spreading_degree_sum {P : G.Walk u v} (hP : P.IsPath)
    (hmax : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (S : Spreading G (fun i : Fin (P.length + 1) ↦ P.getVert i.val)) (hS : S.Extremal) :
    (∑ i, G.degree (S.leg i).tip) ≤ (P.length + 1) * P.length := by
  classical
  let A := Finset.univ.filter fun i ↦ (S.leg i).path.length ≠ 0
  have memA (i) : i ∈ A ↔ (S.leg i).path.length ≠ 0 := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  have pos (i) (hi : i ∈ A) : G.degree (S.leg i).tip + (S.trivialRows i).card ≤ P.length := by
    have hn := (memA i).mp hi
    by_cases hu : (S.leg i).path.length = 1
    · exact unit_leg_degree_bound hP hmax S hS i hu
    · exact long_pivot_degree hP hmax S hS i (by omega)
  have zero (i) (hi : i ∉ A) : G.degree (S.leg i).tip ≤ P.length + (S.incidentLegs i).card := by
    have hz : (S.leg i).path.length = 0 := Classical.byContradiction (fun h ↦ hi ((memA i).mpr h))
    have he : P.getVert i.val = (S.leg i).tip := Walk.eq_of_length_eq_zero hz
    have h := S.trivial_degree hS i hz
    rw [← he]
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using h
  simpa only [Fintype.card_fin] using
    degree_sum_from_active_inactive A (fun i ↦ G.degree (S.leg i).tip)
      (fun i ↦ (S.trivialRows i).card) (fun i ↦ (S.incidentLegs i).card) P.length
      pos zero (S.incidence_balance A memA)

end W07Niko

/- Component: Target.lean -/
open SimpleGraph Arxiv.«2606.03696»
open scoped BigOperators

/-- Nikoghosyan's longest-cycle bound, stated exactly as the registered child.
The extremal spreading controls degrees outside the cycle; its terminal routes
then pack the incidences on the longest cycle. -/
theorem OMA.solution : OMA.R_Arxiv_2606_03696_bondy_conjecture_R1_H1_R1.H1 := by
  classical
  intro V _ _ G _ a C hC hlong u v P hP hmaxSupport
  let base : Fin (P.length + 1) → offWalk C := fun i => P.getVert i.val
  have hb : Function.Injective base := by
    intro i j h
    apply Fin.ext
    exact hP.getVert_injOn (Nat.le_of_lt_succ i.isLt)
      (Nat.le_of_lt_succ j.isLt) h
  obtain ⟨S, hS⟩ := W07Niko.Spreading.exists_extremal
    (G := G.induce (offWalk C)) hb
  have hmax {x y : offWalk C} (Q : (G.induce (offWalk C)).Walk x y)
      (hQ : Q.IsPath) : Q.length ≤ P.length := by
    have h := hmaxSupport x y Q hQ
    simpa only [Walk.length_support, Nat.add_le_add_iff_right] using h
  have outside := W07Niko.spreading_degree_sum hP hmax S hS
  let d : Fin (P.length + 1) → ℕ := fun i => (G.induce (offWalk C)).degree (S.leg i).tip
  let z : Fin (P.length + 1) → ℕ :=
    fun i => (W07Niko.onCycleNeighbors C (S.leg i).tip.val).card
  let U := Finset.univ.biUnion fun i => W07Niko.onCycleNeighbors C (S.leg i).tip.val
  have degree (i : Fin (P.length + 1)) : G.minDegree ≤ d i + z i := by
    have h := G.minDegree_le_degree (S.leg i).tip.val
    rw [W07Niko.degree_split_cycle (s := offWalk C) (fun _ => Iff.rfl)] at h
    simpa only [d, z, Nat.add_comm] using h
  have routes := W07Niko.routes_of_induced (C := C) (s := offWalk C)
    (fun _ hx => hx) (W07Niko.spreading_terminal_routes hP S)
  have packing : (∑ i, z i) + U.card ≤ C.length :=
    W07Niko.attachments_bound hC hlong routes
  have member (i : Fin (P.length + 1)) : z i ≤ U.card := by
    apply Finset.card_le_card
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
  have result := W07Niko.circumference_from_degree_and_incidence
    (P.length + 1) G.minDegree C.length U.card (by omega) d z degree
    (by simpa only [Nat.add_sub_cancel] using outside) packing member
  simpa only [Walk.length_support] using result
