import FormalConjectures.ErdosProblems.«1190»

/-!
Mirsky--Newman. Suppose the sum of reciprocals is at least 1; let `N` be the largest modulus and
work modulo `N !`. The index pairs `(n, j)`, `j < N ! / n`, map injectively to `ZMod (N !)` by
`a n + j n` (disjointness), and there are at least `N !` of them, so this is a bijection. Sum the
additive character `1 ↦ ζ`, `ζ` a primitive `N`-th root of unity, over both sides: the whole group
gives `0`, each `n < N` gives a vanishing geometric sum, and `n = N` gives a nonzero term.

Reused from the incumbent proof (credited there to @LordMike): the overall strategy (common modulus
`L` divisible by all moduli, disjointness of the classes in `ZMod L`, the sum of reciprocals turned
into a cardinality comparison with `L`, equality forcing a partition of `ZMod L`), summing an
additive character of order the largest modulus, the vanishing of the total sum and of all classes
of smaller modulus, and the nonvanishing of the constant sum over the largest one.
New here: the explicit bijection from the index pairs (replacing fibre counting and unions),
`L = N !`, `zmodChar` of a primitive root, and geometric sums instead of shift invariance.
-/
open Nat Finset AddChar

theorem OMA.solution : type_of% @Erdos1190.erdos_1190.variants.lt_one := by
  intro m e S a H d
  by_contra! h
  obtain ⟨N, o, x⟩ := S.exists_max_image id (nonempty_of_sum_ne_zero (one_pos.trans_le h).ne')
  have D n (u : n ∈ S) : n ∣ N ! := dvd_factorial (by grind) (x n u)
  have : NeZero (N !) := ⟨N.factorial_ne_zero⟩
  have p := Complex.isPrimitiveRoot_exp N (by grind)
  have q := (p.pow_eq_one_iff_dvd _).2 (D N o)
  have i : Function.Injective fun p : Σ n : S, Fin (N ! / n) ↦ (a p.1 + p.2.1 • p.1 : ZMod (N !)) := by
    rintro ⟨⟨n, u⟩, j⟩ ⟨⟨t, v⟩, k⟩ g
    obtain rfl : n = t := by_contra fun w ↦ d n u t v w ⟨a n + j * n, by simp, by
      simpa [-ZMod.castHom_apply, ← ZMod.intCast_eq_intCast_iff] using congrArg (ZMod.castHom (D t v) (ZMod t)) g⟩
    have l (j : Fin (N ! / n)) := (Nat.lt_div_iff_mul_lt' (D n u) _).1 j.2
    simpa [Fin.ext_iff, ne_zero_of_lt (H n u)] using CharP.natCast_injOn_Iio (ZMod (N !)) _ (l j) (l k) (by simpa [mul_comm] using g)
  have c := (i.bijective_of_nat_card_le (by
    simp
    rw [S.sum_attach (N ! / ·), ← cast_le (α := ℝ), cast_sum,
      sum_congr rfl fun n u ↦ cast_div_charZero (D n u)]
    simpa [div_eq_mul_inv, ← mul_sum, factorial_pos])).sum_comp (zmodChar _ q)
  rw [sum_eq_zero_of_ne_one fun g ↦ p.ne_one (e.trans_lt (H N o)) (by simpa [g] using (zmodChar_apply' q 1).symm)] at c
  simp only [map_add_eq_mul, map_nsmul_eq_pow, zmodChar_apply', Fintype.sum_sigma, ← mul_sum] at c
  rw [Fintype.sum_eq_single ⟨N, o⟩, p.pow_eq_one] at c
  · simp [(val_isUnit _ _).ne_zero, N.self_le_factorial.not_gt] at c
    grind
  · rintro ⟨n, u⟩ w
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (p.pow_ne_one_of_pos_of_lt (by grind) (by grind)),
      ← pow_mul, Nat.mul_div_cancel' (D n u), q]
    simp
