import FormalConjectures.ErdosProblems.«805»

/-!
Erdős Problem 805, Alon–Sudakov upper bound. Shortened from the proof by @senamakel, which formalizes
Alon and Sudakov (J. Graph Theory 2007, Theorem 2.2 and the Claim of Section 4).

Reused from that proof: the argument as a whole. In a graph where every `s`-set holds an independent
`2h`-set, a double count of `s`-sets over pairs (`h`-set `X`, independent `h`-set in its common
non-neighbourhood) gives an independent `h`-set with large common non-neighbourhood; iterating `r`
times gives an independent set of size `r * h` in any large `W` (`A`); disjoint such sets are collected
with the bound `#C ≤ j` on cliques `C`, via `C \ I` and `C ∩ I` (`M`); parameters `h = t / 2` and
`r ~ log n / (const * log log n)`, and the real estimates via `exp (log n) = n`.

Changed here: the counting step and the iteration are one induction by contradiction with a nested union
bound; the binomial ratio lemma is replaced by `Nat.choose_mul` with crude power and factorial bounds;
only `h` independent sets are collected; `t ≤ s` and `#U < s` come from the hypothesis on `G`; the only
asymptotic input is `log log n ≥ 200`.
-/
open Finset

theorem OMA.solution : type_of% @Erdos805.erdos_805.variants.alon_sudakov := by
  refine ⟨1 / 400, by simp, ?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 200] with n e
  classical
  rintro ⟨G, H⟩
  change 200 ≤ Real.log (Real.log n) at e
  have p : 0 < Real.log n := (Real.log_natCast_nonneg n).lt_of_ne' fun h ↦ by norm_num [h] at e
  have a := Real.exp_log p
  have b : Real.exp (Real.log n) = n := Real.exp_log (by by_contra!; simp_all)
  generalize Real.log (Real.log n) = l at *
  generalize Real.log n = L at *
  have q := Real.quadratic_le_exp_of_nonneg (x := l) (by linarith)
  have f := Nat.floor_le (show 0 ≤ 1 / 400 * L ^ 3 / l by positivity)
  have g := Nat.le_ceil L
  generalize ⌊(_ : ℝ)⌋₊ = s at *
  generalize ⌈L⌉₊ = t at *
  have ⟨r, c, d⟩ : ∃ r : ℕ, L / (42 * l) ≤ r ∧ r < L / (42 * l) + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have : 0 < 42 * l := by linarith
  rw [le_div_iff₀ (by linarith)] at f
  rw [div_le_iff₀ this] at c
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ this] at d
  have P : s ^ (7 * r + 2) ≤ n := by
    rw [← Nat.cast_le (α := ℝ), ← b, Nat.cast_pow]
    calc _ ≤ (L ^ 3) ^ (7 * r + 2) := by gcongr; nlinarith [pow_pos p 3]
      _ = Real.exp ((3 * (7 * r + 2) : ℕ) * l) := by rw [Real.exp_nat_mul, a, pow_mul]
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; nlinarith)
  have u : t ≤ s := by
    have ⟨S, _, v⟩ := exists_subset_card_eq (show s ≤ #(univ : Finset (Fin n)) by simpa using (Nat.le_self_pow (by omega) s).trans P)
    have ⟨_, I, a, b, _⟩ := H S v
    exact v ▸ b.trans (card_le_card a)
  have : 4 ≤ t := by rify; nlinarith
  have ⟨h, p, q, o⟩ : ∃ h, 0 < h ∧ 2 * h ≤ t ∧ t ≤ 3 * h := ⟨t / 2, by omega⟩
  have A r (W : Finset (Fin n)) (w : s ^ (7 * r + 1) ≤ #W) : ∃ I ⊆ W, r * h ≤ #I ∧ G.IsIndepSet I := by
    induction r generalizing W with
    | zero => exact ⟨∅, by simp⟩
    | succ r i =>
      by_contra! N
      let A (X : Finset (Fin n)) := {v ∈ W | ∀ x ∈ X, x ≠ v ∧ ¬G.Adj x v}
      let K := (#W - 2 * h).choose (s - 2 * h)
      have c {X Y} (y : Y ⊆ A X) : #(X ∪ Y) = #X + #Y :=
        card_union_of_disjoint (disjoint_left.2 (by grind))
      have k : powersetCard s W ⊆ {X ∈ powersetCard h W | #(A X) ≤ s ^ (7 * r + 1)}.biUnion fun X ↦
          (powersetCard h (A X)).biUnion fun Y ↦ {S ∈ powersetCard s W | X ∪ Y ⊆ S} := by
        intro S b
        have ⟨d, e⟩ := mem_powersetCard.1 b
        have ⟨_, I, f, g, j⟩ := H S e
        have ⟨X, x, l⟩ := exists_subset_card_eq (show h ≤ #I by omega)
        have ⟨Y, y, m⟩ := exists_subset_card_eq (show h ≤ #(I \ X) by
          rw [card_sdiff_of_subset x]; omega)
        have o := x.trans (f.trans d)
        simp only [mem_biUnion, mem_filter, mem_powersetCard]
        refine ⟨X, ⟨⟨o, l⟩, ?_⟩, Y, ⟨fun v z ↦ ?_, m⟩, ⟨d, e⟩, by grind⟩
        · by_contra! z
          have ⟨J, a, b, z⟩ := i _ z.le
          refine N (X ∪ J) (by grind) (by rw [c a]; linarith) ?_
          push_cast
          have : Std.Symm (¬G.Adj · ·) := ⟨fun _ _ a b ↦ a b.symm⟩
          exact Set.pairwise_union_of_symm.2 ⟨j.mono x, z, fun v b w z _ ↦ ((mem_filter.1 (a z)).2 v b).2⟩
        · have ⟨a, b⟩ := mem_sdiff.1 (y z)
          refine mem_filter.2 ⟨d (f a), fun w z ↦ ?_⟩
          have : w ≠ v := by grind
          exact ⟨this, j (x z) a this⟩
      have k := ((card_powersetCard s W).ge.trans (card_le_card k)).trans ((card_biUnion_le_card_mul _ _ ((s ^ (7 * r + 1)) ^ h * K) fun X x ↦
        (card_biUnion_le_card_mul _ _ K fun Y y ↦ ?_).trans (Nat.mul_le_mul_right _ ?_)).trans
          (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ((card_powersetCard _ _).trans_le (Nat.choose_le_pow _ _)))))
      · have f : s ≤ #W := (Nat.le_self_pow (by omega) s).trans w
        have : (#W).choose (2 * h) ≤ #W ^ h * ((s ^ (7 * r + 1)) ^ h * s ^ (2 * h)) := by
          refine le_of_mul_le_mul_right ?_ (Nat.choose_pos (show s - 2 * h ≤ #W - 2 * h by omega))
          rw [← Nat.choose_mul (q.trans u)]
          exact (Nat.mul_le_mul k (Nat.choose_le_pow s _)).trans_eq (by ring)
        have := (Nat.pow_sub_le_descFactorial #W (2 * h)).trans_eq (Nat.descFactorial_eq_factorial_mul_choose _ _) |>.trans (Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (q.trans u) _)) this)
        have : (#W + 1 - 2 * h) ^ 2 ≤ #W * s ^ (7 * r + 5) := by
          rw [← Nat.pow_le_pow_iff_left p.ne', ← pow_mul]
          exact this.trans_eq (by ring)
        have : s ≤ s ^ (7 * r + 5) := Nat.le_self_pow (by omega) s
        have e : 8 * s ^ (7 * r + 5) ≤ #W := by
          convert (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ s by omega) 3)).trans (w.trans_eq' ?_) using 1; ring
        have d : #W ≤ 2 * (#W + 1 - 2 * h) := by omega
        nlinarith [Nat.mul_le_mul d d, Nat.mul_le_mul_left #W e, show 0 < #W by omega]
      · have ⟨y, z⟩ := mem_powersetCard.1 y
        have := c y
        simp only [mem_filter, mem_powersetCard] at x
        rw [card_filter_powersetCard_subset _ _ _ (by grind) (by omega), this, x.1.2, z, ← two_mul]
      · rw [card_powersetCard]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (mem_filter.1 x).2 _)
  have O {U : Finset (Fin n)} {j} (a : j ≤ h) (w : ∀ C ⊆ U, G.IsClique C → #C ≤ j) : #U < s := by
    by_contra! x
    have ⟨⟨C, x, y, z⟩, _⟩ := H.mono x U rfl
    grind
  have M j (y : j ≤ h) : ∃ U : Finset (Fin n), j * (r * h) ≤ #U ∧ ∀ C ⊆ U, G.IsClique C → #C ≤ j := by
    induction j with
    | zero => exact ⟨∅, by simp⟩
    | succ j i =>
      have ⟨U, v, w⟩ := i (by omega)
      have := O (by omega) w
      have ⟨I, x, o, k⟩ := A r Uᶜ (by
        rw [card_compl, Fintype.card_fin]
        have : s ≤ s ^ (7 * r + 1) := Nat.le_self_pow (by omega) s
        have : _ * 2 ≤ s ^ (7 * r + 2) := Nat.mul_le_mul_left (s ^ (7 * r + 1)) (by omega)
        omega)
      refine ⟨U ∪ I, ?_, fun C y z ↦ ?_⟩
      · rw [card_union_of_disjoint (le_compl_iff_disjoint_left.1 x)]
        linarith
      · have := w (C \ I) (by grind) (z.subset (by simp))
        have : #(C ∩ I) ≤ 1 := card_le_one.2 fun a b c d ↦ by
          rw [mem_inter] at b d
          by_contra e
          exact k b.2 d.2 e (z b.1 d.1 e)
        grind
  have ⟨U, v, w⟩ := M h le_rfl
  have := O le_rfl w
  rify at *
  nlinarith [mul_le_mul (pow_le_pow_left₀ (by positivity) (g.trans o) 2) c (by positivity) (by positivity)]
