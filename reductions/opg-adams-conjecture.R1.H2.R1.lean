import OMAReductions.R_opg_adams_conjecture_R1
import Mathlib

-- Reduction opg-adams-conjecture.R1.H2.R1
-- of step opg-adams-conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Directed 3-cycle existence, minimum cycle in/out-degree 2, `5 ≤ n`, and strong-connectivity split for `opg-adams-conjecture.R1.H2`

We unconditionally prove for every non-transitive tournament `(Fin n, adj)` satisfying the `H2`
hypothesis (no vertex on a cycle has unique in-neighbor or unique out-neighbor):
1. **Directed 3-cycle (`exists_three_cycle`):** non-transitivity yields `x, y, z : Fin n` with
   `adj x y`, `adj y z`, `adj z x`, and `([x, y, z].zip ([x, y, z].rotate 1)).toFinset ∈ cycles adj`.
2. **Minimum in-degree and out-degree at least 2 on every cycle vertex (`two_le_deg_on_cycle`):**
   every vertex `b` appearing on a cycle `C ∈ cycles adj` has at least one in-neighbor and one
   out-neighbor on `C`; ruling out unique in/out-neighbors forces both `in-degree(b) ≥ 2` and
   `out-degree(b) ≥ 2`.
3. **Order lower bound (`five_le_n`):** applying (1) and (2) gives disjoint `{x}`, in-neighbors of
   `x` (≥ 2), and out-neighbors of `x` (≥ 2), forcing `5 ≤ n`.
4. **Strong-connectivity dichotomy (`exists_cut_of_not_strong`):**
   - `H1`: strongly connected tournaments (`5 ≤ n`, `∀ u v, Relation.ReflTransGen adj u v`, the
     irreducible core of Ádám's conjecture);
   - `H2`: non-strongly-connected tournaments (`5 ≤ n`, admitting a nontrivial cut `S` with all
     arcs directed from `S` to `Sᶜ`).
-/

namespace OMA.R_opg_adams_conjecture_R1_H2_R1

open OMA.S_opg_adams_conjecture

private theorem exists_three_cycle {n : ℕ} {adj : Fin n → Fin n → Prop}
    (hirr : ∀ i, ¬ adj i i) (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (hnt : ¬ ∀ x y z, adj x y → adj y z → adj x z) :
    ∃ x y z : Fin n, adj x y ∧ adj y z ∧ adj z x ∧
      ([x, y, z].zip ([x, y, z].rotate 1)).toFinset ∈ cycles adj := by
  push Not at hnt
  obtain ⟨x, y, z, hxy, hyz, hnxz⟩ := hnt
  have hne_xy : x ≠ y := fun h => hirr x (h ▸ hxy)
  have hne_yz : y ≠ z := fun h => hirr y (h ▸ hyz)
  have hne_xz : x ≠ z := by
    intro hxz; subst hxz
    exact (htour x y hne_xy).mp hxy hyz
  have hzx : adj z x := (htour z x hne_xz.symm).mpr hnxz
  refine ⟨x, y, z, hxy, hyz, hzx, ?_⟩
  refine ⟨[x, y, z], ?_, by simp, ?_, rfl⟩
  · simp [hne_xy, hne_xz, hne_yz]
  · intro p hp
    simp only [List.rotate_cons_succ, List.rotate_zero, List.nil_append, List.cons_append,
      List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hxy
    · exact hyz
    · exact hzx

private theorem mem_snd_zip_rotate {α : Type*} :
    ∀ (l : List α) (b : α), b ∈ l → ∃ p ∈ l.zip (l.rotate 1), p.2 = b := by
  intro l b hb
  have hlen : (l.rotate 1).length = l.length := List.length_rotate l 1
  have hmem_rot : b ∈ l.rotate 1 := (List.mem_rotate).mpr hb
  obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hmem_rot
  have hi_l : i < l.length := hlen ▸ hi
  refine ⟨(l[i]'hi_l, (l.rotate 1)[i]'hi), ?_, hbi⟩
  exact List.mem_iff_getElem.mpr ⟨i, by simp [hlen, hi_l], by simp⟩

private theorem two_le_deg_on_cycle {n : ℕ} {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (hno1 : ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))))
    {b : Fin n} (hb : ∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) :
    2 ≤ (Finset.univ.filter fun x => adj x b).card ∧
    2 ≤ (Finset.univ.filter fun y => adj b y).card := by
  obtain ⟨C, hC, p, hpC, hpb⟩ := hb
  obtain ⟨l, hnodup, hlen, hadj_l, rfl⟩ := hC
  have hp_zip : p ∈ l.zip (l.rotate 1) := List.mem_toFinset.mp hpC
  have hout_one : adj b p.2 := by rw [← hpb]; exact hadj_l p hp_zip
  have hb_mem_l : b ∈ l := by
    rw [← hpb]
    exact (List.of_mem_zip hp_zip).1
  obtain ⟨q, hq_zip, hqb⟩ := mem_snd_zip_rotate l b hb_mem_l
  have hin_one : adj q.1 b := by rw [← hqb]; exact hadj_l q hq_zip
  have hno_uniq_in : ¬ ∃ a, ∀ x, adj x b ↔ x = a := fun h => hno1 ⟨b, ⟨_, ⟨l, hnodup, hlen, hadj_l, rfl⟩, p, hpC, hpb⟩, Or.inl h⟩
  have hno_uniq_out : ¬ ∃ c, ∀ y, adj b y ↔ y = c := fun h => hno1 ⟨b, ⟨_, ⟨l, hnodup, hlen, hadj_l, rfl⟩, p, hpC, hpb⟩, Or.inr h⟩
  constructor
  · by_contra hlt
    have hq_mem : q.1 ∈ Finset.univ.filter fun x => adj x b := by simp [hin_one]
    have hcard_pos : 1 ≤ (Finset.univ.filter fun x => adj x b).card := Finset.card_pos.mpr ⟨q.1, hq_mem⟩
    have hcard1 : (Finset.univ.filter fun x => adj x b).card = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    apply hno_uniq_in
    refine ⟨a, fun x => ?_⟩
    have : x ∈ Finset.univ.filter (fun x => adj x b) ↔ x ∈ ({a} : Finset (Fin n)) := by rw [ha]
    simpa using this
  · by_contra hlt
    have hp_mem : p.2 ∈ Finset.univ.filter fun y => adj b y := by simp [hout_one]
    have hcard_pos : 1 ≤ (Finset.univ.filter fun y => adj b y).card := Finset.card_pos.mpr ⟨p.2, hp_mem⟩
    have hcard1 : (Finset.univ.filter fun y => adj b y).card = 1 := by omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
    apply hno_uniq_out
    refine ⟨c, fun y => ?_⟩
    have : y ∈ Finset.univ.filter (fun y => adj b y) ↔ y ∈ ({c} : Finset (Fin n)) := by rw [hc]
    simpa using this

private theorem five_le_n {n : ℕ} {adj : Fin n → Fin n → Prop} [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (hnt : ¬ ∀ x y z, adj x y → adj y z → adj x z)
    (hno1 : ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c)))) : 5 ≤ n := by
  obtain ⟨x, y, z, hxy, hyz, hzx, hC⟩ := exists_three_cycle hirr htour hnt
  have hx_cyc : ∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = x :=
    ⟨_, hC, (x, y), by simp, rfl⟩
  obtain ⟨hin, hout⟩ := two_le_deg_on_cycle hno1 hx_cyc
  set I := Finset.univ.filter fun w => adj w x
  set O := Finset.univ.filter fun w => adj x w
  have hdisj : Disjoint I O := by
    rw [Finset.disjoint_left]
    intro w hwI hwO
    simp only [I, O, Finset.mem_filter, Finset.mem_univ, true_and] at hwI hwO
    have hwx : w ≠ x := fun h => hirr x (h ▸ hwI)
    exact (htour w x hwx).mp hwI hwO
  have hx_not_IO : x ∉ I ∪ O := by
    simp [I, O, hirr]
  have hcard_le : (insert x (I ∪ O)).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem hx_not_IO, Finset.card_union_of_disjoint hdisj,
      Fintype.card_fin] at hcard_le
  omega

private theorem exists_cut_of_not_strong {n : ℕ} {adj : Fin n → Fin n → Prop}
    (htour : ∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i))
    (hns : ¬ ∀ u v : Fin n, Relation.ReflTransGen adj u v) :
    ∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ x ∈ S, ∀ y ∉ S, adj x y := by
  classical
  push Not at hns
  obtain ⟨u, v, huv⟩ := hns
  let T : Finset (Fin n) := Finset.univ.filter fun w => Relation.ReflTransGen adj u w
  refine ⟨Tᶜ, ?_, ?_, ?_⟩
  · refine ⟨v, ?_⟩
    simp [T, huv]
  · refine ⟨u, ?_⟩
    simp only [Finset.mem_compl, T, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact Relation.ReflTransGen.refl
  · intro x hx y hy
    simp only [Finset.mem_compl, T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx hy
    have hxy : x ≠ y := fun h => hx (h ▸ hy)
    exact (htour x y hxy).mpr (fun hyx => hx (hy.tail hyx))

/-- Ádám's conjecture for strongly connected tournaments (`5 ≤ n`, every cycle vertex has in-degree
and out-degree at least `2`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), 5 ≤ n →
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    (∀ u v : Fin n, Relation.ReflTransGen adj u v) →
    ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

/-- Ádám's conjecture for non-strongly-connected tournaments (`5 ≤ n`, admitting a nontrivial cut
`S` with all arcs directed from `S` to `Sᶜ`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), 5 ≤ n →
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ x ∈ S, ∀ y ∉ S, adj x y) →
    ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R1.H2 := by
  classical
  intro hstrong hcut n adj hirr htour hnt hno1
  have hn5 : 5 ≤ n := five_le_n hirr htour hnt hno1
  by_cases hs : ∀ u v : Fin n, Relation.ReflTransGen adj u v
  · exact hstrong n adj hn5 hirr htour hs hno1
  · exact hcut n adj hn5 hirr htour hnt (exists_cut_of_not_strong htour hs) hno1

end OMA.R_opg_adams_conjecture_R1_H2_R1
