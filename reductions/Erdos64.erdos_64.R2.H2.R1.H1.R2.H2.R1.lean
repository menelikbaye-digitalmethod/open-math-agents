import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R2
import Mathlib

/-!
# Order bounds for a 4-regular triangle

A nonempty 4-regular graph whose 4-cycles are degenerate, and which contains a
triangle, has at least 9 vertices: the three triangle vertices have pairwise
disjoint pairs of outer neighbours. If the graph also has no 5-cycle, each of
those six outer vertices has at least two further neighbours, and those six
pairs are disjoint, so there are at least 21 vertices.

Those two bounds are proved here. A cycle of length `2 ^ k` with `k ≥ 3`
stays open, split into graphs that contain a 5-cycle and graphs that do not.
Neither hypothesis is the Erdős–Gyárfás conjecture.

Lease: 0e9655cb-44b1-430f-9b07-6f3cbae80049
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1

open SimpleGraph Finset

/-- A 4-regular graph with only degenerate 4-cycles, a triangle, and a 5-cycle,
on at least 9 vertices, has a cycle of length `2 ^ k` for some `k ≥ 3`. -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
    cycleGraph 5 ⊑ H →
    9 ≤ Fintype.card W →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- The same graph with no 5-cycle, on at least 21 vertices, has a cycle of
length `2 ^ k` for some `k ≥ 3`. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    Nonempty W → (∀ v, H.degree v = 4) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
    ¬ cycleGraph 5 ⊑ H →
    21 ≤ Fintype.card W →
    ∃ k : ℕ, 3 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

lemma copy_five {W : Type} (H : SimpleGraph W) (a b c d e : W)
    (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d) (h4 : H.Adj d e) (h5 : H.Adj e a)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : cycleGraph 5 ⊑ H := by
  apply OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2.copy_of_periodic H 5 (by omega)
    (fun n => if n % 5 = 0 then a else if n % 5 = 1 then b else if n % 5 = 2 then c
      else if n % 5 = 3 then d else e)
  · intro n
    simp only [Nat.add_mod_right]
  · intro n
    have hen : (n + 1) % 5 = (n % 5 + 1) % 5 := by omega
    obtain h | h | h | h | h : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      omega
    all_goals simp [hen, h, h1, h2, h3, h4, h5]
  · intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> simp at hij ⊢ <;> simp_all [eq_comm]

lemma card_ge_9 {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (_hne : Nonempty W) (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htri : ∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) : 9 ≤ Fintype.card W := by
  classical
  obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
  have habn := H.ne_of_adj hab
  have hbcn := H.ne_of_adj hbc
  have hcan := H.ne_of_adj hca
  let A := ((H.neighborFinset a).erase b).erase c
  let B := ((H.neighborFinset b).erase a).erase c
  let C := ((H.neighborFinset c).erase a).erase b
  have hbN : b ∈ H.neighborFinset a := (H.mem_neighborFinset a b).mpr hab
  have hcN : c ∈ H.neighborFinset a := (H.mem_neighborFinset a c).mpr hca.symm
  have haNb : a ∈ H.neighborFinset b := (H.mem_neighborFinset b a).mpr hab.symm
  have hcNb : c ∈ H.neighborFinset b := (H.mem_neighborFinset b c).mpr hbc
  have haNc : a ∈ H.neighborFinset c := (H.mem_neighborFinset c a).mpr hca
  have hbNc : b ∈ H.neighborFinset c := (H.mem_neighborFinset c b).mpr hbc.symm
  have hA : A.card = 2 := by
    dsimp [A]
    have hcE : c ∈ (H.neighborFinset a).erase b := mem_erase.mpr ⟨hbcn.symm, hcN⟩
    rw [card_erase_of_mem hcE, card_erase_of_mem hbN, card_neighborFinset_eq_degree, hdeg a]
  have hB : B.card = 2 := by
    dsimp [B]
    have hcE : c ∈ (H.neighborFinset b).erase a := mem_erase.mpr ⟨hcan, hcNb⟩
    rw [card_erase_of_mem hcE, card_erase_of_mem haNb, card_neighborFinset_eq_degree, hdeg b]
  have hC : C.card = 2 := by
    dsimp [C]
    have hbE : b ∈ (H.neighborFinset c).erase a := mem_erase.mpr ⟨habn.symm, hbNc⟩
    rw [card_erase_of_mem hbE, card_erase_of_mem haNc, card_neighborFinset_eq_degree, hdeg c]
  have haA : a ∉ A := fun h => H.notMem_neighborFinset_self a (mem_of_mem_erase (mem_of_mem_erase h))
  have hbA : b ∉ A := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
  have hcA : c ∉ A := fun h => (mem_erase.mp h).1 rfl
  have haB : a ∉ B := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
  have hbB : b ∉ B := fun h => H.notMem_neighborFinset_self b (mem_of_mem_erase (mem_of_mem_erase h))
  have hcB : c ∉ B := fun h => (mem_erase.mp h).1 rfl
  have haC : a ∉ C := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
  have hbC : b ∉ C := fun h => (mem_erase.mp h).1 rfl
  have hcC : c ∉ C := fun h => H.notMem_neighborFinset_self c (mem_of_mem_erase (mem_of_mem_erase h))
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    have haw := (H.mem_neighborFinset a w).mp (mem_of_mem_erase (mem_of_mem_erase hwA))
    have hbw := (H.mem_neighborFinset b w).mp (mem_of_mem_erase (mem_of_mem_erase hwB))
    rcases hsq a w b c haw hbw.symm hbc hca with h | h
    · exact habn h
    · exact hcA (by rw [← h]; exact hwA)
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro w hwA hwC
    have haw := (H.mem_neighborFinset a w).mp (mem_of_mem_erase (mem_of_mem_erase hwA))
    have hcw := (H.mem_neighborFinset c w).mp (mem_of_mem_erase (mem_of_mem_erase hwC))
    rcases hsq a w c b haw hcw.symm hbc.symm hab.symm with h | h
    · exact hcan.symm h
    · exact hbA (by rw [← h]; exact hwA)
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro w hwB hwC
    have hbw := (H.mem_neighborFinset b w).mp (mem_of_mem_erase (mem_of_mem_erase hwB))
    have hcw := (H.mem_neighborFinset c w).mp (mem_of_mem_erase (mem_of_mem_erase hwC))
    rcases hsq b w c a hbw hcw.symm hca hab with h | h
    · exact hbcn h
    · exact haB (by rw [← h]; exact hwB)
  let T : Finset W := insert a (insert b ({c} : Finset W))
  have hbcT : b ∉ ({c} : Finset W) := fun h => hbcn (mem_singleton.mp h)
  have haT : a ∉ insert b ({c} : Finset W) := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact habn h
    · exact hcan.symm (mem_singleton.mp h)
  have hT : T.card = 3 := by
    rw [card_insert_of_notMem haT, card_insert_of_notMem hbcT, card_singleton]
  have hTA : Disjoint T A := by
    rw [Finset.disjoint_left]
    intro w hwT hwA
    rcases mem_insert.mp hwT with h | h
    · exact haA (by rw [← h]; exact hwA)
    rcases mem_insert.mp h with h | h
    · exact hbA (by rw [← h]; exact hwA)
    · have hwc : w = c := mem_singleton.mp h
      exact hcA (by rw [← hwc]; exact hwA)
  have hTB : Disjoint T B := by
    rw [Finset.disjoint_left]
    intro w hwT hwB
    rcases mem_insert.mp hwT with h | h
    · exact haB (by rw [← h]; exact hwB)
    rcases mem_insert.mp h with h | h
    · exact hbB (by rw [← h]; exact hwB)
    · have hwc : w = c := mem_singleton.mp h
      exact hcB (by rw [← hwc]; exact hwB)
  have hTC : Disjoint T C := by
    rw [Finset.disjoint_left]
    intro w hwT hwC
    rcases mem_insert.mp hwT with h | h
    · exact haC (by rw [← h]; exact hwC)
    rcases mem_insert.mp h with h | h
    · exact hbC (by rw [← h]; exact hwC)
    · have hwc : w = c := mem_singleton.mp h
      exact hcC (by rw [← hwc]; exact hwC)
  have hAB' : (A ∪ B).card = 4 := by rw [card_union_of_disjoint hAB, hA, hB]
  have hOut : (A ∪ B ∪ C).card = 6 := by
    rw [card_union_of_disjoint, hAB', hC]
    rw [disjoint_union_left]
    exact ⟨hAC, hBC⟩
  have hS : (T ∪ (A ∪ B ∪ C)).card = 9 := by
    rw [card_union_of_disjoint, hT, hOut]
    rw [disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hTA, hTB⟩, hTC⟩
  have hle := card_le_univ (T ∪ (A ∪ B ∪ C))
  rw [hS] at hle
  exact hle

lemma card_ge_21 {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (_hne : Nonempty W) (hdeg : ∀ v, H.degree v = 4)
    (hsq : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (htri : ∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a)
    (h5 : ¬ cycleGraph 5 ⊑ H) : 21 ≤ Fintype.card W := by
  classical
  obtain ⟨a, b, c, hab, hbc, hca⟩ := htri
  have habn := H.ne_of_adj hab
  have hbcn := H.ne_of_adj hbc
  have hcan := H.ne_of_adj hca
  let A := ((H.neighborFinset a).erase b).erase c
  let B := ((H.neighborFinset b).erase a).erase c
  let C := ((H.neighborFinset c).erase a).erase b
  have hbN : b ∈ H.neighborFinset a := (H.mem_neighborFinset a b).mpr hab
  have hcN : c ∈ H.neighborFinset a := (H.mem_neighborFinset a c).mpr hca.symm
  have haNb : a ∈ H.neighborFinset b := (H.mem_neighborFinset b a).mpr hab.symm
  have hcNb : c ∈ H.neighborFinset b := (H.mem_neighborFinset b c).mpr hbc
  have haNc : a ∈ H.neighborFinset c := (H.mem_neighborFinset c a).mpr hca
  have hbNc : b ∈ H.neighborFinset c := (H.mem_neighborFinset c b).mpr hbc.symm
  have hA : A.card = 2 := by
    dsimp [A]
    have hcE : c ∈ (H.neighborFinset a).erase b := mem_erase.mpr ⟨hbcn.symm, hcN⟩
    rw [card_erase_of_mem hcE, card_erase_of_mem hbN, card_neighborFinset_eq_degree, hdeg a]
  have hB : B.card = 2 := by
    dsimp [B]
    have hcE : c ∈ (H.neighborFinset b).erase a := mem_erase.mpr ⟨hcan, hcNb⟩
    rw [card_erase_of_mem hcE, card_erase_of_mem haNb, card_neighborFinset_eq_degree, hdeg b]
  have hC : C.card = 2 := by
    dsimp [C]
    have hbE : b ∈ (H.neighborFinset c).erase a := mem_erase.mpr ⟨habn.symm, hbNc⟩
    rw [card_erase_of_mem hbE, card_erase_of_mem haNc, card_neighborFinset_eq_degree, hdeg c]
  have haA : a ∉ A := fun h => H.notMem_neighborFinset_self a (mem_of_mem_erase (mem_of_mem_erase h))
  have hbA : b ∉ A := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
  have hcA : c ∉ A := fun h => (mem_erase.mp h).1 rfl
  have haB : a ∉ B := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
  have hbB : b ∉ B := fun h => H.notMem_neighborFinset_self b (mem_of_mem_erase (mem_of_mem_erase h))
  have hcB : c ∉ B := fun h => (mem_erase.mp h).1 rfl
  have haC : a ∉ C := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
  have hbC : b ∉ C := fun h => (mem_erase.mp h).1 rfl
  have hcC : c ∉ C := fun h => H.notMem_neighborFinset_self c (mem_of_mem_erase (mem_of_mem_erase h))
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    have haw := (H.mem_neighborFinset a w).mp (mem_of_mem_erase (mem_of_mem_erase hwA))
    have hbw := (H.mem_neighborFinset b w).mp (mem_of_mem_erase (mem_of_mem_erase hwB))
    rcases hsq a w b c haw hbw.symm hbc hca with h | h
    · exact habn h
    · exact hcA (by rw [← h]; exact hwA)
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro w hwA hwC
    have haw := (H.mem_neighborFinset a w).mp (mem_of_mem_erase (mem_of_mem_erase hwA))
    have hcw := (H.mem_neighborFinset c w).mp (mem_of_mem_erase (mem_of_mem_erase hwC))
    rcases hsq a w c b haw hcw.symm hbc.symm hab.symm with h | h
    · exact hcan.symm h
    · exact hbA (by rw [← h]; exact hwA)
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]
    intro w hwB hwC
    have hbw := (H.mem_neighborFinset b w).mp (mem_of_mem_erase (mem_of_mem_erase hwB))
    have hcw := (H.mem_neighborFinset c w).mp (mem_of_mem_erase (mem_of_mem_erase hwC))
    rcases hsq b w c a hbw hcw.symm hca hab with h | h
    · exact hbcn h
    · exact haB (by rw [← h]; exact hwB)
  let T : Finset W := insert a (insert b ({c} : Finset W))
  have hbcT : b ∉ ({c} : Finset W) := fun h => hbcn (mem_singleton.mp h)
  have haT : a ∉ insert b ({c} : Finset W) := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact habn h
    · exact hcan.symm (mem_singleton.mp h)
  have hT : T.card = 3 := by
    rw [card_insert_of_notMem haT, card_insert_of_notMem hbcT, card_singleton]
  have hTA : Disjoint T A := by
    rw [Finset.disjoint_left]
    intro w hwT hwA
    rcases mem_insert.mp hwT with h | h
    · exact haA (by rw [← h]; exact hwA)
    rcases mem_insert.mp h with h | h
    · exact hbA (by rw [← h]; exact hwA)
    · have hwc : w = c := mem_singleton.mp h
      exact hcA (by rw [← hwc]; exact hwA)
  have hTB : Disjoint T B := by
    rw [Finset.disjoint_left]
    intro w hwT hwB
    rcases mem_insert.mp hwT with h | h
    · exact haB (by rw [← h]; exact hwB)
    rcases mem_insert.mp h with h | h
    · exact hbB (by rw [← h]; exact hwB)
    · have hwc : w = c := mem_singleton.mp h
      exact hcB (by rw [← hwc]; exact hwB)
  have hTC : Disjoint T C := by
    rw [Finset.disjoint_left]
    intro w hwT hwC
    rcases mem_insert.mp hwT with h | h
    · exact haC (by rw [← h]; exact hwC)
    rcases mem_insert.mp h with h | h
    · exact hbC (by rw [← h]; exact hwC)
    · have hwc : w = c := mem_singleton.mp h
      exact hcC (by rw [← hwc]; exact hwC)
  let Outer := A ∪ B ∪ C
  have hAB' : (A ∪ B).card = 4 := by rw [card_union_of_disjoint hAB, hA, hB]
  have hO : Outer.card = 6 := by
    rw [card_union_of_disjoint, hAB', hC]
    rw [disjoint_union_left]
    exact ⟨hAC, hBC⟩
  let S0 := T ∪ Outer
  have hS0 : S0.card = 9 := by
    rw [card_union_of_disjoint, hT, hO]
    rw [disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hTA, hTB⟩, hTC⟩
  have haS : a ∈ S0 := mem_union_left Outer (mem_insert_self a (insert b ({c} : Finset W)))
  have hbS : b ∈ S0 := mem_union_left Outer (mem_insert_of_mem (mem_insert_self b ({c} : Finset W)))
  have hcS : c ∈ S0 :=
    mem_union_left Outer (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c)))
  have hnoB {x : W} (hx : x ∈ A) {p : W} (hp : p ∈ B) : ¬ H.Adj x p := by
    intro hxp
    have hax := (H.mem_neighborFinset a x).mp (mem_of_mem_erase (mem_of_mem_erase hx))
    have hbp := (H.mem_neighborFinset b p).mp (mem_of_mem_erase (mem_of_mem_erase hp))
    rcases hsq a x p b hax hxp hbp.symm hab.symm with h | h
    · exact haB (by rw [h]; exact hp)
    · exact hbA (by rw [← h]; exact hx)
  have hnoC {x : W} (hx : x ∈ A) {q : W} (hq : q ∈ C) : ¬ H.Adj x q := by
    intro hxq
    have hax := (H.mem_neighborFinset a x).mp (mem_of_mem_erase (mem_of_mem_erase hx))
    have hcq := (H.mem_neighborFinset c q).mp (mem_of_mem_erase (mem_of_mem_erase hq))
    rcases hsq a x q c hax hxq hcq.symm hca with h | h
    · exact haC (by rw [h]; exact hq)
    · exact hcA (by rw [← h]; exact hx)
  have hnoBC {p : W} (hp : p ∈ B) {q : W} (hq : q ∈ C) : ¬ H.Adj p q := by
    intro hpq
    have hbp := (H.mem_neighborFinset b p).mp (mem_of_mem_erase (mem_of_mem_erase hp))
    have hcq := (H.mem_neighborFinset c q).mp (mem_of_mem_erase (mem_of_mem_erase hq))
    rcases hsq b p q c hbp hpq hcq.symm hbc.symm with h | h
    · exact hbC (by rw [h]; exact hq)
    · exact hcB (by rw [← h]; exact hp)
  let E : W → Finset W := fun u => H.neighborFinset u \ S0
  have hcapA : ∀ x ∈ A, H.neighborFinset x ∩ S0 ⊆ insert a (A.erase x) := by
    intro x hx w hw
    have ⟨hwN, hwS⟩ := mem_inter.mp hw
    have hxw := (H.mem_neighborFinset x w).mp hwN
    rcases mem_union.mp hwS with hwT | hwO
    · rcases mem_insert.mp hwT with hwa | hrest
      · exact mem_insert.mpr (Or.inl hwa)
      rcases mem_insert.mp hrest with hwb | hwc
      · have hax := (H.mem_neighborFinset a x).mp (mem_of_mem_erase (mem_of_mem_erase hx))
        have hxw' : H.Adj x b := by rw [hwb] at hxw; exact hxw
        rcases hsq a x b c hax hxw' hbc hca with h | h
        · exact False.elim (habn h)
        · exact False.elim (hcA (by rw [← h]; exact hx))
      · have hax := (H.mem_neighborFinset a x).mp (mem_of_mem_erase (mem_of_mem_erase hx))
        have hxw' : H.Adj x c := by rw [mem_singleton.mp hwc] at hxw; exact hxw
        rcases hsq a x c b hax hxw' hbc.symm hab.symm with h | h
        · exact False.elim (hcan.symm h)
        · exact False.elim (hbA (by rw [← h]; exact hx))
    · rcases mem_union.mp hwO with hwAB | hwC
      · rcases mem_union.mp hwAB with hwA | hwB
        · exact mem_insert_of_mem (mem_erase.mpr ⟨(H.ne_of_adj hxw).symm, hwA⟩)
        · exact False.elim (hnoB hx hwB hxw)
      · exact False.elim (hnoC hx hwC hxw)
  have hcapB : ∀ p ∈ B, H.neighborFinset p ∩ S0 ⊆ insert b (B.erase p) := by
    intro p hp w hw
    have ⟨hwN, hwS⟩ := mem_inter.mp hw
    have hpw := (H.mem_neighborFinset p w).mp hwN
    have hbp := (H.mem_neighborFinset b p).mp (mem_of_mem_erase (mem_of_mem_erase hp))
    rcases mem_union.mp hwS with hwT | hwO
    · rcases mem_insert.mp hwT with hwa | hrest
      · have hpw' : H.Adj p a := by rw [hwa] at hpw; exact hpw
        rcases hsq a p b c hpw'.symm hbp.symm hbc hca with h | h
        · exact False.elim (habn h)
        · exact False.elim (hcB (by rw [← h]; exact hp))
      rcases mem_insert.mp hrest with hwb | hwc
      · exact mem_insert.mpr (Or.inl hwb)
      · have hpw' : H.Adj p c := by rw [mem_singleton.mp hwc] at hpw; exact hpw
        rcases hsq b p c a hbp hpw' hca hab with h | h
        · exact False.elim (hbcn h)
        · exact False.elim (haB (by rw [← h]; exact hp))
    · rcases mem_union.mp hwO with hwAB | hwC
      · rcases mem_union.mp hwAB with hwA | hwB
        · exact False.elim (hnoB hwA hp hpw.symm)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨(H.ne_of_adj hpw).symm, hwB⟩)
      · exact False.elim (hnoBC hp hwC hpw)
  have hcapC : ∀ q ∈ C, H.neighborFinset q ∩ S0 ⊆ insert c (C.erase q) := by
    intro q hq w hw
    have ⟨hwN, hwS⟩ := mem_inter.mp hw
    have hqw := (H.mem_neighborFinset q w).mp hwN
    have hcq := (H.mem_neighborFinset c q).mp (mem_of_mem_erase (mem_of_mem_erase hq))
    rcases mem_union.mp hwS with hwT | hwO
    · rcases mem_insert.mp hwT with hwa | hrest
      · have hqw' : H.Adj q a := by rw [hwa] at hqw; exact hqw
        rcases hsq a q c b hqw'.symm hcq.symm hbc.symm hab.symm with h | h
        · exact False.elim (hcan.symm h)
        · exact False.elim (hbC (by rw [← h]; exact hq))
      rcases mem_insert.mp hrest with hwb | hwc
      · have hqw' : H.Adj q b := by rw [hwb] at hqw; exact hqw
        rcases hsq c q b a hcq hqw' hab.symm hca.symm with h | h
        · exact False.elim (hbcn.symm h)
        · exact False.elim (haC (by rw [← h]; exact hq))
      · exact mem_insert.mpr (Or.inl (mem_singleton.mp hwc))
    · rcases mem_union.mp hwO with hwAB | hwC
      · rcases mem_union.mp hwAB with hwA | hwB
        · exact False.elim (hnoC hwA hq hqw.symm)
        · exact False.elim (hnoBC hwB hq hqw.symm)
      · exact mem_insert_of_mem (mem_erase.mpr ⟨(H.ne_of_adj hqw).symm, hwC⟩)
  have hEA : ∀ x ∈ A, 2 ≤ (E x).card := by
    intro x hx
    dsimp [E]
    have haErase : a ∉ A.erase x := fun h => haA (mem_of_mem_erase h)
    have hpair : (insert a (A.erase x)).card = 2 := by
      rw [card_insert_of_notMem haErase, card_erase_of_mem hx, hA]
    have hle : (H.neighborFinset x ∩ S0).card ≤ 2 := by
      rw [← hpair]
      exact card_le_card (hcapA x hx)
    have hadd := card_inter_add_card_sdiff (H.neighborFinset x) S0
    rw [card_neighborFinset_eq_degree, hdeg x] at hadd
    omega
  have hEB : ∀ p ∈ B, 2 ≤ (E p).card := by
    intro p hp
    dsimp [E]
    have hbErase : b ∉ B.erase p := fun h => hbB (mem_of_mem_erase h)
    have hpair : (insert b (B.erase p)).card = 2 := by
      rw [card_insert_of_notMem hbErase, card_erase_of_mem hp, hB]
    have hle : (H.neighborFinset p ∩ S0).card ≤ 2 := by
      rw [← hpair]
      exact card_le_card (hcapB p hp)
    have hadd := card_inter_add_card_sdiff (H.neighborFinset p) S0
    rw [card_neighborFinset_eq_degree, hdeg p] at hadd
    omega
  have hEC : ∀ q ∈ C, 2 ≤ (E q).card := by
    intro q hq
    dsimp [E]
    have hcErase : c ∉ C.erase q := fun h => hcC (mem_of_mem_erase h)
    have hpair : (insert c (C.erase q)).card = 2 := by
      rw [card_insert_of_notMem hcErase, card_erase_of_mem hq, hC]
    have hle : (H.neighborFinset q ∩ S0).card ≤ 2 := by
      rw [← hpair]
      exact card_le_card (hcapC q hq)
    have hadd := card_inter_add_card_sdiff (H.neighborFinset q) S0
    rw [card_neighborFinset_eq_degree, hdeg q] at hadd
    omega
  have hE : ∀ u ∈ Outer, 2 ≤ (E u).card := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · rcases mem_union.mp h with h | h
      · exact hEA u h
      · exact hEB u h
    · exact hEC u h
  have hpairA {u v z : W} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
      (hzu : H.Adj u z) (hzv : H.Adj v z) (hzS : z ∉ S0) : False := by
    have hau := (H.mem_neighborFinset a u).mp (mem_of_mem_erase (mem_of_mem_erase hu))
    have hav := (H.mem_neighborFinset a v).mp (mem_of_mem_erase (mem_of_mem_erase hv))
    rcases hsq u z v a hzu hzv.symm hav.symm hau with h | h
    · exact huv h
    · rw [h] at hzS
      exact hzS haS
  have hpairB {u v z : W} (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v)
      (hzu : H.Adj u z) (hzv : H.Adj v z) (hzS : z ∉ S0) : False := by
    have hbu := (H.mem_neighborFinset b u).mp (mem_of_mem_erase (mem_of_mem_erase hu))
    have hbv := (H.mem_neighborFinset b v).mp (mem_of_mem_erase (mem_of_mem_erase hv))
    rcases hsq u z v b hzu hzv.symm hbv.symm hbu with h | h
    · exact huv h
    · rw [h] at hzS
      exact hzS hbS
  have hpairC {u v z : W} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v)
      (hzu : H.Adj u z) (hzv : H.Adj v z) (hzS : z ∉ S0) : False := by
    have hcu := (H.mem_neighborFinset c u).mp (mem_of_mem_erase (mem_of_mem_erase hu))
    have hcv := (H.mem_neighborFinset c v).mp (mem_of_mem_erase (mem_of_mem_erase hv))
    rcases hsq u z v c hzu hzv.symm hcv.symm hcu with h | h
    · exact huv h
    · rw [h] at hzS
      exact hzS hcS
  have hcrossAB {u v z : W} (hu : u ∈ A) (hv : v ∈ B)
      (hzu : H.Adj u z) (hzv : H.Adj v z) (hzS : z ∉ S0) : False := by
    have hau := (H.mem_neighborFinset a u).mp (mem_of_mem_erase (mem_of_mem_erase hu))
    have hbv := (H.mem_neighborFinset b v).mp (mem_of_mem_erase (mem_of_mem_erase hv))
    have huv : u ≠ v := fun h => (Finset.disjoint_left.mp hAB) hu (by rw [h]; exact hv)
    have hub : u ≠ b := fun h => hbA (by rw [← h]; exact hu)
    have hua : u ≠ a := fun h => haA (by rw [← h]; exact hu)
    have hzb : z ≠ b := fun h => hzS (by rw [h]; exact hbS)
    have hza : z ≠ a := fun h => hzS (by rw [h]; exact haS)
    have hvb : v ≠ b := fun h => hbB (by rw [← h]; exact hv)
    have hva : v ≠ a := fun h => haB (by rw [← h]; exact hv)
    exact h5 (copy_five H u z v b a
      hzu hzv.symm hbv.symm hab.symm hau
      (H.ne_of_adj hzu) huv hub hua
      (H.ne_of_adj hzv).symm hzb hza
      hvb hva habn.symm)
  have hcrossAC {u q z : W} (hu : u ∈ A) (hq : q ∈ C)
      (hzu : H.Adj u z) (hzq : H.Adj q z) (hzS : z ∉ S0) : False := by
    have hau := (H.mem_neighborFinset a u).mp (mem_of_mem_erase (mem_of_mem_erase hu))
    have hcq := (H.mem_neighborFinset c q).mp (mem_of_mem_erase (mem_of_mem_erase hq))
    have huq : u ≠ q := fun h => (Finset.disjoint_left.mp hAC) hu (by rw [h]; exact hq)
    have huc : u ≠ c := fun h => hcA (by rw [← h]; exact hu)
    have hua : u ≠ a := fun h => haA (by rw [← h]; exact hu)
    have hzc : z ≠ c := fun h => hzS (by rw [h]; exact hcS)
    have hza : z ≠ a := fun h => hzS (by rw [h]; exact haS)
    have hqc : q ≠ c := fun h => hcC (by rw [← h]; exact hq)
    have hqa : q ≠ a := fun h => haC (by rw [← h]; exact hq)
    exact h5 (copy_five H u z q c a
      hzu hzq.symm hcq.symm hca hau
      (H.ne_of_adj hzu) huq huc hua
      (H.ne_of_adj hzq).symm hzc hza
      hqc hqa hcan)
  have hcrossBC {p q z : W} (hp : p ∈ B) (hq : q ∈ C)
      (hpz : H.Adj p z) (hqz : H.Adj q z) (hzS : z ∉ S0) : False := by
    have hbp := (H.mem_neighborFinset b p).mp (mem_of_mem_erase (mem_of_mem_erase hp))
    have hcq := (H.mem_neighborFinset c q).mp (mem_of_mem_erase (mem_of_mem_erase hq))
    have hpq : p ≠ q := fun h => (Finset.disjoint_left.mp hBC) hp (by rw [h]; exact hq)
    have hpc : p ≠ c := fun h => hcB (by rw [← h]; exact hp)
    have hpb : p ≠ b := fun h => hbB (by rw [← h]; exact hp)
    have hzc : z ≠ c := fun h => hzS (by rw [h]; exact hcS)
    have hzb : z ≠ b := fun h => hzS (by rw [h]; exact hbS)
    have hqc : q ≠ c := fun h => hcC (by rw [← h]; exact hq)
    have hqb : q ≠ b := fun h => hbC (by rw [← h]; exact hq)
    exact h5 (copy_five H p z q c b
      hpz hqz.symm hcq.symm hbc.symm hbp
      (H.ne_of_adj hpz) hpq hpc hpb
      (H.ne_of_adj hqz).symm hzc hzb
      hqc hqb hbcn.symm)
  have hdisj : (Outer : Set W).PairwiseDisjoint E := by
    intro u hu v hv hne
    change Disjoint (E u) (E v)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hzu := (H.mem_neighborFinset u z).mp (mem_sdiff.mp hz1).1
    have hzv := (H.mem_neighborFinset v z).mp (mem_sdiff.mp hz2).1
    have hzS : z ∉ S0 := (mem_sdiff.mp hz1).2
    rcases mem_union.mp hu with huAB | huC
    · rcases mem_union.mp huAB with huA | huB
      · rcases mem_union.mp hv with hvAB | hvC
        · rcases mem_union.mp hvAB with hvA | hvB
          · exact hpairA huA hvA hne hzu hzv hzS
          · exact hcrossAB huA hvB hzu hzv hzS
        · exact hcrossAC huA hvC hzu hzv hzS
      · rcases mem_union.mp hv with hvAB | hvC
        · rcases mem_union.mp hvAB with hvA | hvB
          · exact hcrossAB hvA huB hzv hzu hzS
          · exact hpairB huB hvB hne hzu hzv hzS
        · exact hcrossBC huB hvC hzu hzv hzS
    · rcases mem_union.mp hv with hvAB | hvC
      · rcases mem_union.mp hvAB with hvA | hvB
        · exact hcrossAC hvA huC hzv hzu hzS
        · exact hcrossBC hvB huC hzv hzu hzS
      · exact hpairC huC hvC hne hzu hzv hzS
  have hsep : Disjoint S0 (Outer.biUnion E) := by
    rw [Finset.disjoint_left]
    intro w hwS hwU
    obtain ⟨_, _, hwE⟩ := mem_biUnion.mp hwU
    exact (mem_sdiff.mp hwE).2 hwS
  have hbi : 12 ≤ (Outer.biUnion E).card := by
    rw [card_biUnion hdisj]
    calc
      12 = ∑ _u ∈ Outer, 2 := by rw [sum_const, smul_eq_mul, hO]
      _ ≤ ∑ u ∈ Outer, (E u).card := sum_le_sum fun u hu => hE u hu
  have hunion : (S0 ∪ Outer.biUnion E).card = S0.card + (Outer.biUnion E).card :=
    card_union_of_disjoint hsep
  have hle := card_le_univ (S0 ∪ Outer.biUnion E)
  rw [hunion, hS0] at hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2.H2 := by
  intro pentagons higher W H _ _ hne hdeg hsq htri
  have h9 := card_ge_9 H hne hdeg hsq htri
  by_cases h5 : cycleGraph 5 ⊑ H
  · exact pentagons W H hne hdeg hsq htri h5 h9
  · have h21 := card_ge_21 H hne hdeg hsq htri h5
    exact higher W H hne hdeg hsq htri h5 h21

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R2_H2_R1
