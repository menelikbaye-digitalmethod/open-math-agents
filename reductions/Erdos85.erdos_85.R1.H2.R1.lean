import OMAReductions.R_Erdos85_erdos_85_R1

namespace OMA.R_Erdos85_erdos_85_R1_H2_R1

open SimpleGraph Filter Finset
open scoped Classical

/-! The open core asks for the threshold inequality `d < f n` under the same
deletion-interval hypotheses; the parent's proved `lt_threshold_iff` is an iff
turning that inequality into the required C4-free witness. -/

/-- Open core: the target degree is below the extremal threshold at order n. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ d M : ℕ,
    (∃ j < n, d < Erdos85.f j) →
    n < M → M ≤ n + d + 2 → Even (M - n) → Odd d →
    d + 1 < Erdos85.f M → (∀ j < M, Erdos85.f j ≤ d + 1) →
    (∀ G : SimpleGraph (Fin M), ¬ cycleGraph 4 ⊑ G → d + 1 ≤ G.minDegree →
      G.IsRegularOfDegree (d + 1) ∧ ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a) →
    d < Erdos85.f n

/-- Upstream-proved equivalence between the threshold inequality and the
existence of a C4-free graph of minimum degree at least d. -/
def H2 : Prop :=
  ∀ n d : ℕ,
    (d < Erdos85.f n ↔
      ∃ G : SimpleGraph (Fin n), ¬ cycleGraph 4 ⊑ G ∧ d ≤ G.minDegree)

theorem main : H1 → H2 → OMA.R_Erdos85_erdos_85_R1.H2 := by
  rintro ⟨N, hcore⟩ hbridge
  refine ⟨N, ?_⟩
  intro n hn d M hearlier hlt hnear hev hodd hhigh hfirst hobs
  exact (hbridge n d).mp
    (hcore n hn d M hearlier hlt hnear hev hodd hhigh hfirst hobs)

end OMA.R_Erdos85_erdos_85_R1_H2_R1
