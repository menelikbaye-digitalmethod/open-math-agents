import Mathlib
/-! # Is a closed set with orbit capacity zero automatically thin?
https://mathoverflow.net/questions/139433

We use additive notation (without assuming commutativity). Amenability is
expressed by the given left Følner sequence, using the overlap criterion.
-/
namespace OMA.S_mo_139433
open Set Filter
open scoped Topology

noncomputable def tally {G : Type} (s : Finset G) (p : G → Prop) : ℕ := by
  classical
  exact (s.filter p).card

def Folner {G : Type} [AddGroup G] (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧ ∀ g : G, Tendsto (fun n =>
    (tally (F n) (fun a => -g + a ∈ F n) : ℝ) / (F n).card) atTop (𝓝 1)

noncomputable def capacity {G X : Type} (act : G → X → X) (F : ℕ → Finset G) (A : Set X) : ℝ :=
  limsup (fun n => (sSup (range (fun x => tally (F n) (fun g => act g x ∈ A))) : ℕ) / ((F n).card : ℝ)) atTop

def Thin {G X : Type} [TopologicalSpace X] (act : G → X → X) (A : Set X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ (m : ℕ) (V : Fin m → Set X) (g : Fin m → G),
    (∀ i, IsOpen (V i)) ∧ A ⊆ ⋃ i, V i ∧ (∀ i, act (g i) '' V i ⊆ U) ∧ Pairwise (fun i j => Disjoint (act (g i) '' V i) (act (g j) '' V j))

theorem main : ∀ (G X : Type) [AddGroup G] [Countable G] [Infinite G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (act : G → X → X), (∀ x, act 0 x = x) → (∀ g h x, act (g+h) x = act g (act h x)) → (∀ g, Continuous (act g)) →
    ∀ (F : ℕ → Finset G), Folner F → ∀ A : Set X, IsClosed A → capacity act F A = 0 → Thin act A := by sorry
end OMA.S_mo_139433
