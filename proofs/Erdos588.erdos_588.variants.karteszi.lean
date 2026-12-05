import FormalConjectures.ErdosProblems.«588»

/-!
Kárteszi's grid construction, shortened. Reused from the incumbent (credit: @Genbox): projecting a
finite digit grid into the plane by two linear forms that keep points distinct and reflect
collinearity, the bound of `k` points on a line via a coordinate where two points differ, the
coordinate lines of the face with one coordinate zero, the spare points of the larger grid giving
every intermediate cardinality, the `n ^ 2` bound on determined lines (for `le_csSup` and
finiteness), and the choice of the dimension by `Nat.log k n` with the final logarithm estimate.

New: the forms are explicit. The abscissa is the base `k` value (a natural number), the ordinate
takes reals that are linearly independent over the rationals; the collinearity determinant is then
a rational relation, so on a line a coordinate is constant or injective (`H`). Coordinate lines
are counted through the injection of (direction, word) into (line, digit), with no parametrization
of the line set.
-/

open Set Finset EuclideanGeometry Function
open scoped Affine

theorem OMA.solution : type_of% @Erdos588.erdos_588.variants.karteszi := by
  intro k hk
  have k0 : (4 : ℝ) ≤ k := mod_cast hk
  refine ⟨(2 * k ^ 3 : ℝ)⁻¹, by positivity, Filter.eventually_atTop.2 ⟨k, fun n hn => ?_⟩⟩
  let d := Nat.log k n
  have h₁ : k ^ d ≤ n := Nat.pow_log_le_self k (by omega)
  have h₂ : n < k ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) n
  obtain ⟨e, li⟩ := (Module.le_rank_iff (R := ℚ) (M := ℝ) (n := d + 1)).1
    (Real.rank_rat_real ▸ (Cardinal.nat_lt_continuum _).le)
  let A := Fin (d + 1) → Fin k
  let w (i : Fin (d + 1)) : ℝ² := !₂[(k : ℝ) ^ i.1, e i]
  let P (a : A) := ∑ i, (a i : ℝ) • w i
  let F (a : A) : ℕ := finFunctionFinEquiv a
  have P0 a : P a 0 = F a := by simp [P, w, F]
  have I : Injective F := Fin.val_injective.comp finFunctionFinEquiv.injective
  have hP : Injective P := fun a b h => I (Nat.cast_injective ((P0 a).symm.trans (h ▸ P0 b)))
  have V (U : Set A) := ncard_image_of_injective U hP
  have H {x y z : A} {i} (n : x ≠ y) (h : P z ∈ line[ℝ, P x, P y]) (hi : x i = y i) : z i = x i := by
    obtain ⟨r, h⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 h
    have c := congr($h 0)
    have c' := congr($h 1)
    simp [AffineMap.lineMap_apply, P0] at c
    simp [AffineMap.lineMap_apply, P, w] at c'
    have := Fintype.linearIndependent_iff.1 li
      (fun j => ((F z : ℚ) - F x) * (y j - x j) + (F y - F x) * (x j - z j)) (by
        simp [Rat.smul_def, add_mul, sub_mul, mul_sub, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum]
        linear_combination (F y - F x : ℝ) * c' - (∑ j, (y j : ℝ) * e j - ∑ j, (x j : ℝ) * e j) * c) i
    simp [hi, sub_eq_zero, I.ne n.symm, Fin.val_inj] at this
    exact hi ▸ this.symm
  have B (U : Set A) (h : Collinear ℝ (P '' U)) : U.ncard ≤ k := by
    by_contra! l
    obtain ⟨a, ha, b, hb, n⟩ := one_lt_ncard_iff_nontrivial.1 (by omega : 1 < U.ncard)
    obtain ⟨i, hi⟩ := ne_iff.1 n
    obtain ⟨x, hx, y, hy, n, e⟩ := exists_ne_map_eq_of_ncard_lt_of_maps_to
      (s := U) (t := .univ) (f := fun x => x i) (by simpa) fun _ _ => trivial
    have m {z} (hz : z ∈ U) := H n (h.mem_affineSpan_of_mem_of_ne
      ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩ ⟨z, hz, rfl⟩ (hP.ne n)) e
    exact hi ((m ha).trans (m hb).symm)
  let z : Fin k := ⟨0, by omega⟩
  let o : Fin k := ⟨1, by omega⟩
  let c (a : Fin d → Fin k) : A := Fin.cons z a
  let Y (q : Fin d × (Fin d → Fin k)) := update (c q.2) q.1.succ
  have hY q : Injective (Y q) := update_injective _ _
  have zo : z ≠ o := by simp [z, o]
  let l q := line[ℝ, P (Y q z), P (Y q o)]
  have M q t : P (Y q t) ∈ l q := by
    have E t : P (Y q t) = (t : ℝ) • w q.1.succ + ∑ j ∈ Finset.univ \ {q.1.succ}, (c q.2 j : ℝ) • w j := by
      simp [P, Y, apply_update (fun j (x : Fin k) => (x : ℝ) • w j), sum_update_of_mem]
    refine mem_affineSpan_pair_iff_exists_lineMap_eq.2 ⟨t, ?_⟩
    simp [E, z, o, AffineMap.lineMap_apply]
  obtain ⟨S, g, -, hS⟩ := Set.exists_subsuperset_card_eq
    (n := n) (Set.subset_univ (.range c))
    (by rw [ncard_range_of_injective (Fin.cons_right_injective (α := fun _ => Fin k) z)]; simpa)
    (by simpa [A] using h₂.le)
  have m q t : Y q t ∈ S := g ⟨_, Fin.cons_update ..⟩
  have N T : linesWithPointsFor k T ⊆ (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2]) '' T ×ˢ T := by
    rintro _ ⟨⟨x, hx, y, hy, -, rfl⟩, -⟩
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have f : (P '' S).Finite := toFinite _
  have X : (linesWithPointsFor k (P '' S)).ncard ≤ Erdos588.numLinesWithPointsMax k n := by
    refine le_csSup ⟨n * n, ?_⟩ ⟨_, by rwa [V], f, ?_, rfl⟩
    · rintro _ ⟨T, rfl, h, -, rfl⟩
      exact (ncard_le_ncard (N T) ((h.prod h).image _)).trans
        ((ncard_image_le (h.prod h)).trans_eq ncard_prod)
    · intro T h _ c
      obtain ⟨U, -, rfl⟩ := Set.subset_image_iff.1 h
      rw [V] at c
      exact fun h => by have := B U h; omega
  have Q : d * k ^ d ≤ (linesWithPointsFor k (P '' S)).ncard * k := by
    have := ncard_le_ncard_of_injOn (s := .univ)
      (t := linesWithPointsFor k (P '' S) ×ˢ (.univ : Set (Fin k))) (fun q => (l q, q.2 q.1)) ?_ ?_
      (((f.prod f).image _).subset (N _) |>.prod finite_univ)
    · simpa [ncard_prod] using this
    · refine fun q _ => ⟨⟨⟨_, ⟨_, m q z, rfl⟩, _, ⟨_, m q o, rfl⟩, (hP.comp (hY q)).ne zo, rfl⟩, ?_⟩, trivial⟩
      change (↑(l q) ∩ P '' S).ncard = k
      rw [← image_preimage_inter, V]
      refine (B _ ?_).antisymm ?_
      · refine Collinear.subset (s₂ := l q) (by rintro _ ⟨x, h, rfl⟩; exact h.1) ?_
        change Module.rank ℝ (l q).direction ≤ 1
        rw [direction_affineSpan]
        exact collinear_pair ..
      · simpa [ncard_range_of_injective (hY q)] using ncard_le_ncard
          (range_subset_iff.2 fun t => ⟨M q t, m q t⟩ : range (Y q) ⊆ P ⁻¹' l q ∩ S)
    · rintro ⟨i, a⟩ - ⟨j, b⟩ - h
      have v : a i = b j := congr(($h).2)
      replace h : l (i, a) = l (j, b) := congr(($h).1)
      have G {s} (n : s ≠ j) t : Y (i, a) t s.succ = b s := by
        simpa [Y, c, n] using H (i := s.succ) ((hY (j, b)).ne zo) (h.le (M (i, a) t)) (by simp [Y, n])
      obtain rfl : i = j := by
        by_contra n
        exact zo (by simpa [Y] using (G n z).trans (G n o).symm)
      ext s
      · rfl
      by_cases n : s = i
      · simp [n, v]
      · simpa [Y, c, n] using congr($(G n z).1)
  replace Q : (d : ℝ) * k ^ d ≤ Erdos588.numLinesWithPointsMax k n * k :=
    mod_cast Q.trans (Nat.mul_le_mul_right k X)
  have d0 : d + (1 : ℝ) ≤ 2 * d := by have := Nat.log_pos (by omega) hn; norm_cast; omega
  have nk : (n : ℝ) ≤ k ^ (d + 1) := mod_cast h₂.le
  have : 0 < n := by omega
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ (k : ℝ) ^ (d + 1) * Real.log (k ^ (d + 1)) := by gcongr
    _ ≤ (k : ℝ) ^ (d + 1) * ((2 * d) * k) := by
      rw [Real.log_pow]
      gcongr
      · exact_mod_cast d0
      · exact Real.log_le_self (by positivity)
    _ ≤ _ := by linear_combination 2 * (k : ℝ) ^ 2 * Q
