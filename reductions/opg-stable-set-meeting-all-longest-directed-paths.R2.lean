import OMAStatements.S_opg_stable_set_meeting_all_longest_directed_paths

/-!
# Laborde–Payan–Xuong: split off acyclic digraphs

After transporting the finite vertex type to `Fin N`:
H1 is the case of acyclic digraphs. There the sources form a stable set, and every longest
directed path starts at a source: an arc `u → p 0` with `u` off the path could be prepended,
and `u` on the path would close a directed cycle.
H2 is the remaining case: loopless digraphs containing a directed cycle.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2

open OMA.S_opg_stable_set_meeting_all_longest_directed_paths

/-- Acyclic digraphs. -/
def H1 : Prop :=
  ∀ (N : ℕ) (D : Digraph (Fin N)), (∀ v, ¬ Relation.TransGen D.Adj v v) →
    ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Fin N), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S

/-- Loopless digraphs with a directed cycle. -/
def H2 : Prop :=
  ∀ (N : ℕ) (D : Digraph (Fin N)), (∀ v, ¬ D.Adj v v) → (∃ v, Relation.TransGen D.Adj v v) →
    ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Fin N), IsDirectedPath D p →
        (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) →
        ∃ i, p i ∈ S

theorem main :
    H1 → H2 → type_of% @OMA.S_opg_stable_set_meeting_all_longest_directed_paths.main := by
  intro h1 h2 V _ D hl
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let D' : Digraph (Fin N) := ⟨fun a b => D.Adj (e.symm a) (e.symm b)⟩
  have key : ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D'.Adj u v) ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Fin N), IsDirectedPath D' p →
        (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D' q → m ≤ n) →
        ∃ i, p i ∈ S := by
    by_cases hc : ∃ v, Relation.TransGen D'.Adj v v
    · exact h2 N D' (fun v => hl _) hc
    · exact h1 N D' (fun v h => hc ⟨v, h⟩)
  obtain ⟨S, hS, hP⟩ := key
  refine ⟨e ⁻¹' S, ?_, ?_⟩
  · intro u hu v hv huv hadj
    exact hS hu hv (e.injective.ne huv) (by simpa [D'] using hadj)
  · intro n p hp hmax
    have hp' : IsDirectedPath D' (e ∘ p) :=
      ⟨e.injective.comp hp.1, fun i => by simpa [D'] using hp.2 i⟩
    have hmax' : ∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D' q → m ≤ n := by
      intro m q hq
      exact hmax m (e.symm ∘ q) ⟨e.symm.injective.comp hq.1, fun i => hq.2 i⟩
    obtain ⟨i, hi⟩ := hP n (e ∘ p) hp' hmax'
    exact ⟨i, hi⟩

end OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2
