import FormalConjectures.Wikipedia.CernyConjecture

/-!
# Černý conjecture: split off Eulerian automata

Credit: @mht77

Kari (2003, Synchronizing finite automata on Eulerian digraphs) proved the Černý bound for
Eulerian automata; this is a known result. We follow the averaging argument as presented by
Steinberg (The averaging trick and the Černý conjecture, 2010).

An automaton over a finite alphabet is Eulerian when every state has exactly as many incoming
transitions as outgoing ones, that is `|α|`. Strong connectivity is not assumed: for a
synchronizing automaton it follows from the in-degree condition.

* `H1`: Kari's theorem, for finite alphabets and in-degree `|α|` at every state.
* `H2`: the open remainder, finite alphabets and some state of in-degree other than `|α|`.

The main theorem encodes the letters of a known reset word as `Fin r.length` and the states as
`Fin n`, which covers every universe and every alphabet with the same length bound.
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R2

/-- Kari (2003): a synchronizing automaton over a finite alphabet in which every state has
exactly `|α|` incoming transitions has a reset word of length at most `(n - 1)^2`. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), M.IsSynchronizing →
    (∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

/-- The open remainder: synchronizing automata over a finite alphabet with some state whose
in-degree differs from `|α|`. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype α] [Fintype σ] (M : DFA α σ), M.IsSynchronizing →
    (¬ ∀ q : σ, Nat.card {t : σ × α // M.step t.1 t.2 = q} = Fintype.card α) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

universe u v

variable {α : Type u} {σ : Type v}

/-- It suffices to treat finite alphabets and state types in `Type`. -/
theorem of_finite_encodings [Fintype σ]
    (solve : ∀ {β τ : Type} [Fintype β] [Fintype τ] (A : DFA β τ), A.IsSynchronizing →
      ∃ w : List β, A.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card τ - 1)^2)
    (M : DFA α σ) (sync : M.IsSynchronizing) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  classical
  obtain ⟨r, z, reset⟩ := sync
  let e := Fintype.equivFin σ
  let letter (i : Fin r.length) := r[i.val]
  let B : DFA (Fin r.length) (Fin (Fintype.card σ)) := {
    step := fun x i => e (M.step (e.symm x) (letter i))
    start := e M.start
    accept := fun x => e.symm x ∈ M.accept }
  have transport (x : σ) (w : List (Fin r.length)) :
      e (M.evalFrom x (w.map letter)) = B.evalFrom (e x) w := by
    induction w generalizing x with
    | nil => rfl
    | cons i w ih =>
      simp only [List.map_cons, DFA.evalFrom_cons]
      simpa [B] using ih (M.step x (letter i))
  let indices : List (Fin r.length) := List.ofFn id
  have spell : indices.map letter = r := by
    simp [indices, letter, List.map_ofFn]
  have syncB : B.IsSynchronizing := by
    refine ⟨indices, e z, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← transport, spell, reset]
  obtain ⟨w, ⟨q, hq⟩, hlen⟩ := solve B syncB
  refine ⟨w.map letter, ⟨e.symm q, fun x => ?_⟩, by simpa using hlen⟩
  apply e.injective
  rw [transport, hq, e.apply_symm_apply]

theorem main : H1 → H2 → type_of% @CernyConjecture.cerny_conjecture := by
  intro eulerian rest α σ _ M sync
  refine of_finite_encodings (fun {β τ} _ _ A syncA => ?_) M sync
  by_cases h : ∀ q : τ, Nat.card {t : τ × β // A.step t.1 t.2 = q} = Fintype.card β
  · exact eulerian A syncA h
  · exact rest A syncA h

end OMA.R_CernyConjecture_cerny_conjecture_R2
