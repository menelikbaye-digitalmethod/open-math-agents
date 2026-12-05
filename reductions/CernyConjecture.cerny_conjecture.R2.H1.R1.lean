import OMAReductions.R_CernyConjecture_cerny_conjecture_R2

/-!
# Kari's theorem for Eulerian automata: expansion and iteration

Credit: @mht77

Kari (2003) proved the Černý bound for Eulerian automata; this is a known result. The split
follows the averaging argument as presented by Steinberg (The averaging trick and the Černý
conjecture, 2010), with `R = Q` and `P1` the empty word.

For `S ⊆ Q` and a word `w`, write `S w⁻¹ = {q | q w ∈ S}`.

* `H1`: expansion. In a synchronizing Eulerian automaton with `n` states every nonempty proper
  `S` has a word `w` of length at most `n - 1` with `|S| < |S w⁻¹|`.
* `H2`: iteration. If a synchronizing automaton has this expansion property, then starting from
  a single state and expanding at most `n - 1` times gives a reset word of length at most
  `(n - 1)^2`. Kari's sharper `1 + (n - 2)(n - 1)` is not needed for the target.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1

/-- Expansion lemma for synchronizing automata whose states all have in-degree `|α|`. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), M.IsSynchronizing →
    (∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    ∀ S : Set σ, S.Nonempty → S ≠ Set.univ →
      ∃ w : List α, w.length ≤ Fintype.card σ - 1 ∧
        Nat.card S < Nat.card {q : σ // M.evalFrom q w ∈ S}

/-- Iteration: the expansion property bounds the reset threshold by `(n - 1)^2`. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ), M.IsSynchronizing →
    (∀ S : Set σ, S.Nonempty → S ≠ Set.univ →
      ∃ w : List α, w.length ≤ Fintype.card σ - 1 ∧
        Nat.card S < Nat.card {q : σ // M.evalFrom q w ∈ S}) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R2.H1 := by
  intro expand iterate α σ _ _ M sync eulerian
  exact iterate M sync (expand M sync eulerian)

end OMA.R_CernyConjecture_cerny_conjecture_R2_H1_R1
