import OMAStatements.S_arxiv_2403_19573

/-!
The first obligation asks whether the stable coloring counts recover the sorted
arm lengths of a spider with at least 75 vertices, for fixed order and arm count.
The second asks whether those counts recognize its order and number of arms and
give the other tree a spider presentation. The third concerns pairs with no
large spider. The reduction transports colorings across graph isomorphisms,
recovers the total arm length from a presentation, and builds an isomorphism
between the original trees when the arm lengths agree.

On each arm the position with index zero is adjacent to the hub. Consecutive
positions on the same arm are adjacent. Each displayed coloring weight uses
the global shift by one in the canonical statement.
-/

open SimpleGraph
open OMA.S_arxiv_2403_19573
namespace OMA.R_arxiv_2403_19573_R1

/-- Recover the sorted positive arm lengths with order and number of arms fixed. -/
def H1 : Prop :=
  let model (r : ℕ) (a : Fin r → ℕ) : SimpleGraph (Option (Σ i, Fin (a i))) :=
    SimpleGraph.fromRel (fun u v =>
      (∃ (i : Fin r) (p : Fin (a i)), p.val = 0 ∧ u = none ∧ v = some ⟨i,p⟩) ∨
      (∃ (i : Fin r) (p q : Fin (a i)), p.val + 1 = q.val ∧ u = some ⟨i,p⟩ ∧ v = some ⟨i,q⟩))
  let count (r : ℕ) (a : Fin r → ℕ) (d : ℕ) :=
    Nat.card {c : (model r a).Coloring (Fin (d+1)) // (∑ v, (c v).val) + 1 = d}
  ∀ (r : ℕ) (a b : Fin r → ℕ), 3 ≤ r → Monotone a → Monotone b →
    (∀ i, 0 < a i) → (∀ i, 0 < b i) → (∑ i, a i) = ∑ i, b i →
    75 ≤ 1 + ∑ i, a i → (∀ d, count r a d = count r b d) → a = b

/-- Starting from a large spider, recognize the order and a spider presentation of
the other tree with the same number of arms. -/
def H2 : Prop :=
  let model (r : ℕ) (a : Fin r → ℕ) : SimpleGraph (Option (Σ i, Fin (a i))) :=
    SimpleGraph.fromRel (fun u v =>
      (∃ (i : Fin r) (p : Fin (a i)), p.val = 0 ∧ u = none ∧ v = some ⟨i,p⟩) ∨
      (∃ (i : Fin r) (p q : Fin (a i)), p.val + 1 = q.val ∧ u = some ⟨i,p⟩ ∧ v = some ⟨i,q⟩))
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)), G.IsTree → H.IsTree →
    ∀ (r : ℕ) (a : Fin r → ℕ), 3 ≤ r → Monotone a → (∀ i, 0 < a i) →
    75 ≤ 1 + ∑ i, a i → Nonempty (G ≃g model r a) →
    (∀ d, principalCoeff G d = principalCoeff H d) →
    m = n ∧ ∃ b : Fin r → ℕ, Monotone b ∧ (∀ i, 0 < b i) ∧ Nonempty (H ≃g model r b)

/-- Distinguish pairs for which neither tree has a spider presentation of order at least 75. -/
def H3 : Prop :=
  let model (r : ℕ) (a : Fin r → ℕ) : SimpleGraph (Option (Σ i, Fin (a i))) :=
    SimpleGraph.fromRel (fun u v =>
      (∃ (i : Fin r) (p : Fin (a i)), p.val = 0 ∧ u = none ∧ v = some ⟨i,p⟩) ∨
      (∃ (i : Fin r) (p q : Fin (a i)), p.val + 1 = q.val ∧ u = some ⟨i,p⟩ ∧ v = some ⟨i,q⟩))
  let large {s : ℕ} (T : SimpleGraph (Fin s)) : Prop :=
    ∃ (r : ℕ) (a : Fin r → ℕ), 3 ≤ r ∧ Monotone a ∧
      (∀ i, 0 < a i) ∧ 75 ≤ 1 + ∑ i, a i ∧ Nonempty (T ≃g model r a)
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)), G.IsTree → H.IsTree →
    ¬ large G → ¬ large H → (∀ d, principalCoeff G d = principalCoeff H d) → Nonempty (G ≃g H)

/-- An isomorphism reindexes the entire coloring fiber, including its weight constraint. -/
theorem transport_weight_card {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ) :
    Nat.card {c : G.Coloring (Fin (d+1)) // (∑ v, (c v).val) + 1 = d} =
    Nat.card {c : H.Coloring (Fin (d+1)) // (∑ v, (c v).val) + 1 = d} := by
  apply Nat.card_congr
  let p := SimpleGraph.coloringCongr e (Equiv.refl (Fin (d+1)))
  apply p.subtypeEquiv
  intro c
  change ((∑ v, (c v).val) + 1 = d) ↔ ((∑ w, (c (e.symm w)).val) + 1 = d)
  have he : (∑ w, (c (e.symm w)).val) = ∑ v, (c v).val :=
    Equiv.sum_comp e.symm.toEquiv (fun v => (c v).val)
  rw [he]

theorem principalCoeff_invariant {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (e : G ≃g H) (d : ℕ) : principalCoeff G d = principalCoeff H d :=
  transport_weight_card e d

theorem arm_carrier_order {m r : ℕ} (a : Fin r → ℕ) (e : Fin m ≃ Option (Σ i, Fin (a i))) :
    m = 1 + ∑ i, a i := by
  simpa [Fintype.card_sigma, Nat.add_comm] using Fintype.card_congr e

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2403_19573.main := by
  intro recover recognize residual m n G H treeG treeH counts
  let model (r : ℕ) (a : Fin r → ℕ) : SimpleGraph (Option (Σ i, Fin (a i))) :=
    SimpleGraph.fromRel (fun u v =>
      (∃ (i : Fin r) (p : Fin (a i)), p.val = 0 ∧ u = none ∧ v = some ⟨i,p⟩) ∨
      (∃ (i : Fin r) (p q : Fin (a i)), p.val + 1 = q.val ∧ u = some ⟨i,p⟩ ∧ v = some ⟨i,q⟩))
  let large {s : ℕ} (T : SimpleGraph (Fin s)) : Prop :=
    ∃ (r : ℕ) (a : Fin r → ℕ), 3 ≤ r ∧ Monotone a ∧
      (∀ i, 0 < a i) ∧ 75 ≤ 1 + ∑ i, a i ∧ Nonempty (T ≃g model r a)
  have from_spider {u v : ℕ} (P : SimpleGraph (Fin u)) (Q : SimpleGraph (Fin v))
      (pT : P.IsTree) (qT : Q.IsTree) (pL : large P)
      (eq : ∀ d, principalCoeff P d = principalCoeff Q d) : Nonempty (P ≃g Q) := by
    obtain ⟨r,a,hr,ma,pa,order,⟨e⟩⟩ := pL
    obtain ⟨uv,b,mb,pb,⟨f⟩⟩ := recognize u v P Q pT qT r a hr ma pa order ⟨e⟩ eq
    have aN := arm_carrier_order a e.toEquiv
    have bN := arm_carrier_order b f.toEquiv
    have same : (∑ i, a i) = ∑ i, b i := by omega
    have same_counts (d : ℕ) :
        Nat.card {c : (model r a).Coloring (Fin (d+1)) // (∑ x, (c x).val) + 1 = d} =
        Nat.card {c : (model r b).Coloring (Fin (d+1)) // (∑ x, (c x).val) + 1 = d} :=
      (transport_weight_card e d).symm.trans ((eq d).trans (transport_weight_card f d))
    have matched : a = b := recover r a b hr ma mb pa pb same order same_counts
    subst b
    exact ⟨e.trans f.symm⟩
  by_cases gL : large G
  · exact from_spider G H treeG treeH gL counts
  by_cases hL : large H
  · obtain ⟨e⟩ := from_spider H G treeH treeG hL (fun d => (counts d).symm)
    exact ⟨e.symm⟩
  exact residual m n G H treeG treeH gL hL counts

end OMA.R_arxiv_2403_19573_R1

