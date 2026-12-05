import FormalConjectures.GreensOpenProblems.«22»

/-!
# Moreira's theorem: monochromatic `{x, x + y, x * y}`

For every finite colouring of `ℕ` there are infinitely many pairs `(x, y)` such that `x`, `x + y`
and `x * y` have the same colour (J. Moreira, *Monochromatic sums and products in `ℕ`*,
Ann. of Math. 185 (2017), 1069–1090).

Argument. Zorn's lemma gives a minimal proper shift-invariant filter `F` on `ℕ`; for an ultrafilter
`p ≤ F` and `B ∈ p`, the set of `i` with `B - i ∈ p` is syndetic (otherwise a limit of shifts of `p`
generates a shift-invariant filter below `F` that contains `Bᶜ`). Colouring `i` by its gap and using
Mathlib's `exists_mono_homothetic_copy` gives a step `y` with `z + y * s + const ∈ B` for `p`-many `z`
and all `s ≤ m * m`. Take a maximal set `T` of colours `t` for which some `u ∣ m` has
`c (u * (z + k + N + 1)) = t` on a `p`-large set; the step `m ↦ m * y * m` adds the colour of
`m * y * m * (z + ...)`, which by maximality was already in `T`, and this yields the pair.

Reused from the incumbent proof (based on Moreira's argument): the iteration over colours already
used, with `m = u * Y` and shifts by `Y * Y`, so that `x = u * z`, `x * y = m' * z`; the step
a large set contains, for one `y`, large many progressions `z + i * y` with `i ≤ m * m` (there by
Hales–Jewett for piecewise syndetic sets); and the reduction to `x > N` by `Set.Infinite.of_image` and
`Set.infinite_of_forall_exists_gt`. The piecewise syndetic sets, their partition regularity and the
Hales–Jewett computation of the incumbent are replaced by the minimal filter.
-/

open Filter

theorem OMA.solution : type_of% @Green22.green_22.variants.moreira_infinite := by
  refine fun r c => .of_image Prod.fst <| Set.infinite_of_forall_exists_gt fun N => ?_
  have ⟨F, ⟨_, g⟩, l⟩ := zorn_le₀ (α := (Filter ℕ)ᵒᵈ) {F : Filter ℕ | F.NeBot ∧ ∀ n, F.map (· + n) ≤ F}
    fun C h i => ⟨@sInf (Filter ℕ) _ C, ⟨sInf_neBot_of_directed i.directedOn fun j => (h j).1.ne rfl,
      fun n => le_sInf fun G j => (map_mono (sInf_le j)).trans ((h j).2 n)⟩, fun _ => @sInf_le (Filter ℕ) _ _ _⟩
  have ⟨p, q⟩ := Ultrafilter.exists_le (α := ℕ) F
  have ⟨T, ⟨m, o, k, B, v, h⟩, w⟩ := {T : Set (Fin r) | ∃ m > 0, ∃ k, ∃ B ∈ p, ∀ t ∈ T, ∃ u, u ∣ m ∧ ∀ z ∈ B,
    c (u * (z + k + N + 1)) = t}.toFinite.exists_maximal ⟨∅, 1, one_pos, 0, _, univ_mem, by simp⟩
  have ⟨b, d⟩ : ∃ b, ∀ i, ∃ n : Fin b, ∀ᶠ z : ℕ in p, z + (i + n) ∈ B := by
    by_contra! d
    choose i d using d
    have e A : A ∈ ⨆ n, atTop.bind (fun b => map (· + (i b + n)) p) ↔
      ∀ n, ∀ᶠ b in atTop, ∀ᶠ z in p, z + (i b + n) ∈ A := mem_iSup
    exact p.compl_mem_iff_notMem.1 (q (l ⟨⟨fun h => ((e ∅).1 (empty_mem_iff_bot.2 h) 0).exists.elim fun _ => p.empty_notMem⟩,
        fun a A h => (e _).2 fun n => by simpa [add_assoc] using (e A).1 h (n + a)⟩
      (fun A h => (e A).2 fun n => .of_forall fun b => q (g _ h))
      ((e Bᶜ).2 fun n => (eventually_gt_atTop n).mono fun b h => d b ⟨n, h⟩))) v
  choose f d using d
  have ⟨y, j, x, n, a⟩ := Combinatorics.exists_mono_homothetic_copy (.Iic (m * m)) f
  have ⟨t, i⟩ := (p.map fun z => c (m * y * m * (z + (x + n + k) + N + 1))).eq_pure_of_finite
  have D := (tendsto_pure.1 (congrArg Ultrafilter.toFilter i).le).and ((Finset.eventually_all _).2 fun s h => a s h ▸ d (y • s + x))
  have ⟨z, i, s⟩ := p.nonempty_of_mem D
  obtain ⟨u, ⟨Y, rfl⟩, e⟩ := h t <| w ⟨m * y * m, by positivity, _, _, D, Set.forall_mem_insert.2
    ⟨⟨_, dvd_rfl, fun _ => And.left⟩, fun t i => (h t i).imp fun u h => ⟨h.1.mul_left _, fun z i => by
      simpa [add_assoc] using h.2 _ (i.2 0 (by simp))⟩⟩⟩ (Set.subset_insert t T) (.inl rfl)
  simp at o
  cases o
  have R := e _ (s 0 (by simp))
  exact ⟨_, ⟨(_, Y * y * (u * Y)), ⟨by positivity, by positivity, R.trans (by rw [← i]; ring_nf),
    R.trans (by rw [← e _ (s (Y * Y) (Finset.mem_Iic.2 (Nat.mul_self_le_mul_self (by nlinarith))))]; ring_nf)⟩, rfl⟩, by nlinarith⟩
