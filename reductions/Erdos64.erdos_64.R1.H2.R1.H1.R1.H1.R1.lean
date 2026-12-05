import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R1
import Mathlib

/-!
# Girth split of the connected bridgeless cubic case, with the pentagon-covered case isolated

A 4-cycle closes the step at once. Otherwise the graph has a triangle (H2), or girth at least
six (H4), or girth five. In girth five either every edge lies on a pentagon (H1) or some edge
lies on none (H3). H1 needs neither connectivity nor bridgelessness: two pentagons through a
common edge that leave it by different vertices at both ends span an 8-cycle, and at a vertex
of degree three whose edges all lie on pentagons such a pair always exists.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1

open SimpleGraph

/-- Cubic graphs of girth at least five in which every edge lies on a pentagon. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ a b, G.Adj a b → ∃ x y z, G.Adj b x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∃ a b x y z, G.Adj a b ∧ G.Adj b x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z a) →
    (∃ a b, G.Adj a b ∧ ¬ ∃ x y z, G.Adj b x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H4 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ a b x y z, G.Adj a b → G.Adj b x → G.Adj x y → G.Adj y z → ¬ G.Adj z a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Four vertices in a ring with both diagonals distinct give a 4-cycle. -/
theorem c4_walk {V : Type*} {G : SimpleGraph V} {a x b y : V} (h1 : G.Adj a x) (h2 : G.Adj x b) (h3 : G.Adj b y)
    (h4 : G.Adj y a) (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.length = 4 := by
  refine ⟨.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), ?_, rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [Walk.tail_cons]
    apply (Walk.isPath_copy _ _ _).mpr
    simp [Walk.cons_isPath_iff, h2.ne, h3.ne, h4.ne, h1.ne.symm, hab.symm, hxy]
  · simp

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1.H1
  intro V G _ _ hconn hcubic hbr
  by_cases hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y
  swap
  · simp only [not_forall, not_or] at hc4
    obtain ⟨a, x, b, y, e1, e2, e3, e4, hab, hxy⟩ := hc4
    obtain ⟨c, hc, hl⟩ := c4_walk e1 e2 e3 e4 hab hxy
    exact ⟨2, a, c, le_rfl, hc, by rw [hl]; norm_num⟩
  by_cases htri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a
  swap
  · simp only [not_forall, not_not] at htri
    obtain ⟨a, b, c, e1, e2, e3⟩ := htri
    exact h2 V G hconn hcubic hbr hc4 ⟨a, b, c, e1, e2, e3⟩
  by_cases h5 : ∃ a b x y z, G.Adj a b ∧ G.Adj b x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z a
  swap
  · exact h4 V G hconn hcubic hbr htri hc4
      (fun a b x y z e1 e2 e3 e4 e5 => h5 ⟨a, b, x, y, z, e1, e2, e3, e4, e5⟩)
  by_cases hcov : ∀ a b, G.Adj a b → ∃ x y z, G.Adj b x ∧ G.Adj x y ∧ G.Adj y z ∧ G.Adj z a
  · exact h1 V G hconn.nonempty hcubic htri hc4 hcov
  · simp only [not_forall] at hcov
    obtain ⟨a, b, hab, hno⟩ := hcov
    exact h3 V G hconn hcubic hbr htri hc4 h5 ⟨a, b, hab, hno⟩

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1
