import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1
import Mathlib

/-! A swap argument for Erdos 151 (K_4-free) that does not need an edge colouring.

The colouring route builds a triangle-free graph F (the edges in no triangle plus the red
edges) all of whose independent sets contain no maximal clique of G. Such an F exists exactly
when G has a red-blue edge colouring with no monochromatic triangle.

Here F only has to work for one independent set. F may be any triangle-free graph on the
vertices of G (pairs that are not edges of G are allowed) that contains every edge of G lying
in no triangle. A triangle t of G may span no edge of F, provided some x in t has an
F-neighbour p of smaller rank whose other F-neighbours are F-neighbours of t minus x.
Call such a pair (F, r) a swap structure.

H1 is a statement about triangle-free graphs alone: for any rank function there is an
independent set of size at least H n in which no vertex can be traded for a lower-ranked
neighbour. It is proved below as `rank_minimal` (take an independent set of size at least
H n with the least rank sum). Given a swap structure, that set contains no maximal clique of
G, which gives the bound (`swap_bound`).

H2 is the parent step restricted to graphs with no swap structure. A red-blue colouring with
no monochromatic triangle is a swap structure in which every triangle spans an edge of F,
so the graphs left in H2 all force a monochromatic triangle. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2

/-- Every triangle-free graph on n vertices has, for every rank function, an independent set
of size at least H n in which no vertex can be traded for a lower-ranked neighbour: such a
neighbour always has a second neighbour in the set. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)), F.CliqueFree 3 → ∀ r : Fin n → ℕ,
    ∃ J : Finset (Fin n), F.IsIndepSet (J : Set (Fin n)) ∧ Erdos151.H n ≤ J.card ∧
      ∀ x ∈ J, ∀ p, F.Adj x p → r p < r x → ∃ q ∈ J, q ≠ x ∧ F.Adj p q

/-- The parent step for graphs that admit no swap structure. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ S : Finset (Fin n), S.Nonempty ∧
      ∀ v ∈ S, 7 ≤ (S.filter (G.Adj v)).card) →
    (¬ ∃ (F : SimpleGraph (Fin n)) (r : Fin n → ℕ), F.CliqueFree 3 ∧
      (∀ u v, G.Adj u v → (∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) → F.Adj u v) ∧
      ∀ t : Finset (Fin n), G.IsNClique 3 t → F.IsIndepSet (t : Set (Fin n)) →
        ∃ x ∈ t, ∃ p, F.Adj x p ∧ r p < r x ∧
          ∀ q, F.Adj p q → q = x ∨ ∃ y ∈ t, y ≠ x ∧ F.Adj y q) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

section Proof

/-- The supremum defining H n is attained. -/
theorem H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  have hne : ({k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} :
      Set ℕ).Nonempty := ⟨0, fun G _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  have hfin : ({k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} :
      Set ℕ).Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using Finset.card_le_univ s
  exact (hne.csSup_mem hfin) F hF

/-- H1: an independent set of size at least H n with the least rank sum admits no trade. -/
theorem rank_minimal : H1 := by
  intro n F hF r
  obtain ⟨s0, hs0⟩ := H_attained F hF
  have hCne : ((univ : Finset (Finset (Fin n))).filter
      (fun J : Finset (Fin n) => F.IsIndepSet (J : Set (Fin n)) ∧ Erdos151.H n ≤ J.card)).Nonempty :=
    ⟨s0, by simp [hs0.isIndepSet, hs0.card_eq]⟩
  obtain ⟨J, hJC, hJmin⟩ := exists_min_image _ (fun J : Finset (Fin n) => ∑ v ∈ J, r v) hCne
  obtain ⟨hJind, hJcard⟩ := (mem_filter.mp hJC).2
  refine ⟨J, hJind, hJcard, ?_⟩
  intro x hxJ p hxp hr
  by_contra! hno
  have hpJ : p ∉ J := fun hp => hJind hxJ hp (F.ne_of_adj hxp) hxp
  have hpE : p ∉ J.erase x := fun hp => hpJ (mem_of_mem_erase hp)
  have hind : F.IsIndepSet (↑(insert p (J.erase x)) : Set (Fin n)) := by
    rw [coe_insert, isIndepSet_iff, Set.pairwise_insert]
    refine ⟨hJind.mono (by exact_mod_cast erase_subset x J), ?_⟩
    intro b hb _
    have hbJ : b ∈ J := mem_of_mem_erase (by exact_mod_cast hb)
    have hbx : b ≠ x := ne_of_mem_erase (by exact_mod_cast hb)
    exact ⟨hno b hbJ hbx, fun h => hno b hbJ hbx h.symm⟩
  have hcard : (insert p (J.erase x)).card = J.card := by
    rw [card_insert_of_notMem hpE, card_erase_add_one hxJ]
  have hmem : insert p (J.erase x) ∈ (univ : Finset (Finset (Fin n))).filter
      (fun J : Finset (Fin n) => F.IsIndepSet (J : Set (Fin n)) ∧ Erdos151.H n ≤ J.card) :=
    mem_filter.mpr ⟨mem_univ _, hind, hcard ▸ hJcard⟩
  have hsum : ∑ v ∈ insert p (J.erase x), r v < ∑ v ∈ J, r v := by
    rw [sum_insert hpE, ← add_sum_erase J r hxJ]
    omega
  exact absurd (hJmin _ hmem) (not_le.mpr hsum)

/-- A swap structure gives the clique transversal bound. -/
theorem swap_bound (h1 : H1) {n : ℕ} (G F : SimpleGraph (Fin n)) (hG : G.CliqueFree 4)
    (hF : F.CliqueFree 3)
    (hL : ∀ u v, G.Adj u v → (∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) → F.Adj u v)
    (r : Fin n → ℕ)
    (hX : ∀ t : Finset (Fin n), G.IsNClique 3 t → F.IsIndepSet (t : Set (Fin n)) →
      ∃ x ∈ t, ∃ p, F.Adj x p ∧ r p < r x ∧
        ∀ q, F.Adj p q → q = x ∨ ∃ y ∈ t, y ≠ x ∧ F.Adj y q) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  obtain ⟨J, hJind, hJcard, hJloc⟩ := h1 n F hF r
  have hT : G.IsCliqueTransversal Jᶜ := by
    intro t ht
    by_contra! hsub
    have htJ : t ⊆ J := fun v hv => by simpa using hsub v hv
    obtain ⟨⟨hcl, hmax⟩, h2⟩ := ht
    have h3 : t.card ≤ 3 := by
      by_contra! h4
      obtain ⟨u, hut, hu⟩ := exists_subset_card_eq (show 4 ≤ t.card by omega)
      exact hG u ⟨hcl.subset (by exact_mod_cast hut), hu⟩
    rcases (show t.card = 2 ∨ t.card = 3 by omega) with hc | hc
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
      have hGab : G.Adj a b := hcl (by simp) (by simp) hab
      have hlone : ∀ w, ¬ (G.Adj a w ∧ G.Adj b w) := by
        rintro w ⟨haw, hbw⟩
        have hcl' : G.IsClique (↑(insert w ({a, b} : Finset (Fin n))) : Set (Fin n)) := by
          rw [coe_insert]
          refine hcl.insert ?_
          intro z hz _
          simp only [coe_insert, coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact haw.symm
          · exact hbw.symm
        have hw : w ∈ ({a, b} : Finset (Fin n)) :=
          hmax hcl' (subset_insert _ _) (mem_insert_self _ _)
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact G.irrefl haw
        · exact G.irrefl hbw
      exact hJind (htJ (by simp)) (htJ (by simp)) hab (hL a b hGab hlone)
    · have htind : F.IsIndepSet (t : Set (Fin n)) := hJind.mono (by exact_mod_cast htJ)
      obtain ⟨x, hxt, p, hxp, hr, hnb⟩ := hX t ⟨hcl, hc⟩ htind
      obtain ⟨q, hqJ, hqx, hpq⟩ := hJloc x (htJ hxt) p hxp hr
      rcases hnb q hpq with h | ⟨y, hyt, -, hyq⟩
      · exact hqx h
      · exact hJind (htJ hyt) hqJ (F.ne_of_adj hyq) hyq
  calc cliqueTransversalNumber G ≤ Jᶜ.card := Nat.sInf_le ⟨Jᶜ, hT, rfl⟩
    _ = n - J.card := by rw [card_compl, Fintype.card_fin]
    _ ≤ n - Erdos151.H n := Nat.sub_le_sub_left hJcard n

end Proof

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1.H1 := by
  intro h1 h2 n G hG hdeg hcore
  by_cases hs : ∃ (F : SimpleGraph (Fin n)) (r : Fin n → ℕ), F.CliqueFree 3 ∧
      (∀ u v, G.Adj u v → (∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) → F.Adj u v) ∧
      ∀ t : Finset (Fin n), G.IsNClique 3 t → F.IsIndepSet (t : Set (Fin n)) →
        ∃ x ∈ t, ∃ p, F.Adj x p ∧ r p < r x ∧
          ∀ q, F.Adj p q → q = x ∨ ∃ y ∈ t, y ≠ x ∧ F.Adj y q
  · obtain ⟨F, r, hF, hL, hX⟩ := hs
    exact swap_bound h1 G F hG hF hL r hX
  · exact h2 n G hG hdeg hcore hs

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2
