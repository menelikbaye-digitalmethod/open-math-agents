import FormalConjectures.ErdosProblems.«554»

/-!
Lower bound: label the vertices `x < n * 2 ^ k` by numbers and colour `x y` with the least `i` such that `x` and `y`
lie in the same block of length `n * 2 ^ (i + 1)`. A connected set in colour `0` stays inside one block of length
`2 * n`, too small for the cycle; a colour `i > 0` is two-coloured by the parity of the block of length `n * 2 ^ i`.
Finiteness: a vertex count argument produces, for every total `r`, cliques in all colours whose sizes add up to `r`.

Reused from the incumbent: the reduction through `le_csInf` with nonemptiness from Ramsey's theorem; replacing
`k` by `k + 1`; the binary-label colouring on blocks of size `2 * n` with one colour for equal labels; the
colour-`0` case by walk induction along `cycleGraph_preconnected` and an injection into `Fin (2 * n)`; the other
colours by a two-colouring against `chromaticNumber_cycleGraph_of_odd`; `EdgeLabeling.mk` and `labelGraph_adj`.
New here: the block colouring through `sInf` of division equalities, and the single-induction Ramsey argument.
-/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos554.erdos_554.variants.lower_bound := by
  rintro n hn (_ | k) l
  · omega
  refine le_csInf ?_ fun N h ↦ by_contra fun l ↦ ?_
  · have ⟨N, H⟩ : ∃ N, ∀ {m} (C : TopEdgeLabeling (Fin m) (Fin (k + 1))) (V : Finset _),
        N < #V → ∃ h : _ → ℕ, ∑ i, h i = (k + 1) * (2 * n + 1) ∧
          ∀ i, ∃ S ⊆ V, (C.labelGraph i).IsNClique (h i) S := by
      induction (k + 1) * (2 * n + 1) with
      | zero => exact ⟨0, fun _ _ _ ↦ ⟨0, by simp, fun _ ↦ ⟨∅, by simp⟩⟩⟩
      | succ r H =>
        have ⟨N, H⟩ := H
        refine ⟨(k + 1) * N + 1, fun C V l ↦ ?_⟩
        have ⟨v, q⟩ := card_pos.1 (by omega : 0 < #V)
        choose f g using fun x ↦ show ∃ i, v ≠ x → (C.labelGraph i).Adj v x by
          by_cases v = x <;> simp [*]
        have ⟨i, _, p⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
          (s := V.erase v) (t := univ) (f := f) (n := N) (by simp) (by simp [q]; omega)
        obtain ⟨h, rfl, p⟩ := H C _ p
        refine ⟨h + Pi.single i 1, by simp [sum_add_distrib], fun j ↦ ?_⟩
        have ⟨S, a, b⟩ := p j
        obtain rfl | e := eq_or_ne j i
        · exact ⟨insert v S, by grind, by simpa using b.insert (by grind)⟩
        · exact ⟨S, by grind, by simpa [e]⟩
    exact ⟨N + 1, fun C ↦
      have ⟨h, a, b⟩ := H C univ (by simp)
      have ⟨i, _, q⟩ := exists_le_of_sum_le univ_nonempty (f := fun _ ↦ 2 * n + 1) (g := h)
        (by simp [a])
      have ⟨_, _, s⟩ := b i
      ⟨i, .mono_left le_top ((not_cliqueFree_iff_top_isContained _).1 (·.mono q _ s))⟩⟩
  let S (x y : Fin N) := {i | x.1 / (n * 2 ^ (i + 1)) = y / (n * 2 ^ (i + 1))}
  have u x y : k ∈ S x y := by
    simp [S, fun x : Fin N ↦ Nat.div_eq_of_lt (by omega : x.1 < n * 2 ^ (k + 1))]
  obtain ⟨i, ⟨f, g⟩, t⟩ := h (.mk (fun x y _ ↦ ⟨sInf (S x y), Nat.lt_succ_of_le (Nat.sInf_le (u x y))⟩)
    fun _ _ _ ↦ by simp only [S, eq_comm])
  have a {v w} (q : (cycleGraph (2 * n + 1)).Adj v w) : IsLeast (S (f v) (f w)) i := by
    obtain ⟨_, rfl⟩ := (TopEdgeLabeling.labelGraph_adj _ _).1 (g q)
    exact isLeast_csInf ⟨k, u _ _⟩
  obtain ⟨_ | j, _⟩ := i
  · have c v w : 0 ∈ S (f v) (f w) := by
      have ⟨p⟩ := cycleGraph_preconnected v w
      induction p with
      | nil => rfl
      | cons q _ p => exact (a q).1.trans p
    have := Fintype.card_le_of_injective
      (fun v ↦ (⟨_, Nat.mod_lt (f v) (by omega)⟩ : Fin (n * 2)))
      fun v w e ↦ t (Fin.ext (Nat.ext_div_mod (c v w) (Fin.mk.inj e)))
    simp at this
    omega
  · have := (Coloring.mk (fun v ↦ f v / n / 2 ^ (j + 1) % 2 = 0) fun q ↦ by
      have ⟨b, c⟩ := a q
      have c := mt (@c j) (by simp)
      simp only [S, Set.mem_setOf_eq, pow_succ _ (j + 1), ← Nat.div_div_eq_div_mul] at b c
      grind).colorable.chromaticNumber_le
    rw [chromaticNumber_cycleGraph_of_odd _ (by omega) ⟨n, rfl⟩] at this
    norm_num at this
