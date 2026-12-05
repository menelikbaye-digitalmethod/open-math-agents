import FormalConjectures.ErdosProblems.«743»

-- Reduction Erdos743.erdos_743.R1 of Erdős Problem 743
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Gyárfás' tree packing conjecture, split by the shape of the trees.

Proved here: if every `T k` (`2 ≤ k ≤ n`) is a star, the trees pack. Send the centre of `T k` to
`k - 1` and its other vertices onto `0, …, k - 2` (a transposition of `Fin k` followed by the
inclusion into `Fin n`). Every edge of the image of `T k` then contains `k - 1` and has both ends at
most `k - 1`, so the images of `T k` and `T l` with `k < l` share no edge (an edge of the second
contains `l - 1 > k - 1`). These are the stars `{k - 1} × {0, …, k - 2}` partitioning `K_n`.

`H1` is the rest of the stars-or-paths theorem of Gyárfás and Lehel (1978), and `H2` is the open case
where some tree is neither a star nor a path.
-/

namespace OMA.R_Erdos743_erdos_743_R1

open SimpleGraph Erdos743

/-- Gyárfás and Lehel (1978): the conjecture holds when every tree is a star or a path. Stated for
the families with at least one tree that is not a star (the all-stars case is proved below). -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧
      ((∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k))) →
    (∃ k ∈ Set.Icc 2 n, ¬ ∃ c : Fin k, T k = starGraph c) →
    IsPacking n (Set.Icc 2 n) T

/-- The open core: families in which some tree is neither a star nor a path. -/
def H2 : Prop :=
  ∀ n : ℕ, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
    (∃ k ∈ Set.Icc 2 n, (¬ ∃ c : Fin k, T k = starGraph c) ∧ IsEmpty (T k ≃g pathGraph k)) →
    IsPacking n (Set.Icc 2 n) T

/-- Every edge of the image of the star `T k` contains the vertex `k - 1`, and all its vertices
are at most `k - 1`. -/
lemma star_edge {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (c : Fin k) (e : Sym2 (Fin n))
    (he : e ∈ ((starGraph c).map fun x : Fin k =>
      (⟨(Equiv.swap c ⟨k - 1, by omega⟩ x).val, by omega⟩ : Fin n)).edgeSet) :
    (∃ v ∈ e, v.val = k - 1) ∧ ∀ v ∈ e, v.val ≤ k - 1 := by
  induction e using Sym2.ind with
  | _ a b =>
  rw [mem_edgeSet, map_adj'] at he
  obtain ⟨-, x, y, hxy, rfl, rfl⟩ := he
  rw [starGraph_adj] at hxy
  refine ⟨?_, ?_⟩
  · rcases hxy.2 with rfl | rfl
    · exact ⟨_, Sym2.mem_mk_left _ _, by simp⟩
    · exact ⟨_, Sym2.mem_mk_right _ _, by simp⟩
  · intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · have := (Equiv.swap c ⟨k - 1, by omega⟩ x).isLt
      dsimp only
      omega
    · have := (Equiv.swap c ⟨k - 1, by omega⟩ y).isLt
      dsimp only
      omega

lemma stars_pack (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hstar : ∀ k ∈ Set.Icc 2 n, ∃ c : Fin k, T k = starGraph c) :
    IsPacking n (Set.Icc 2 n) T := by
  choose c hc using hstar
  refine ⟨fun k x => ⟨(Equiv.swap (c k k.2) ⟨k.1 - 1, by have := k.2.1; omega⟩ x).val,
    by have := k.2.2; omega⟩, ?_, ?_⟩
  · intro k x y hxy
    have h := congrArg Fin.val hxy
    exact (Equiv.swap (c k k.2) _).injective (Fin.ext h)
  · intro k l hkl
    rw [Set.disjoint_left]
    intro e hek hel
    rw [hc k k.2] at hek
    rw [hc l l.2] at hel
    obtain ⟨-, hk2⟩ := star_edge k.2.1 k.2.2 (c k k.2) e hek
    obtain ⟨⟨v, hv, hvl⟩, -⟩ := star_edge l.2.1 l.2.2 (c l l.2) e hel
    have := hk2 v hv
    have := k.2.1
    omega

theorem main : H1 → H2 → type_of% @Erdos743.erdos_743 := by
  intro h1 h2 n T hT
  by_cases hs : ∀ k ∈ Set.Icc 2 n, ∃ c : Fin k, T k = starGraph c
  · exact stars_pack n T hs
  · push Not at hs
    obtain ⟨k, hk, hks⟩ := hs
    by_cases hsp : ∀ k ∈ Set.Icc 2 n,
        (∃ c : Fin k, T k = starGraph c) ∨ Nonempty (T k ≃g pathGraph k)
    · exact h1 n T (fun k hk => ⟨hT k hk, hsp k hk⟩) ⟨k, hk, by simpa using hks⟩
    · push Not at hsp
      obtain ⟨k', hk', hns, hnp⟩ := hsp
      exact h2 n T hT ⟨k', hk', by simpa using hns, hnp⟩

end OMA.R_Erdos743_erdos_743_R1
