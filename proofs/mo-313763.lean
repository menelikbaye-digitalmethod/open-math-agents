import OMAStatements.S_mo_313763

open OMA.S_mo_313763 MvPolynomial
open scoped Polynomial

noncomputable section

private abbrev R := MvPolynomial (Fin 4) ℚ
private abbrev P := ℚ[X]
private abbrev a : R := X 0
private abbrev b : R := X 1
private abbrev c : R := X 2
private abbrev d : R := X 3
private abbrev x : P := Polynomial.X
private abbrev y : P[X] := Polynomial.X

private def generators : Set R := {a - b, c - d, a * b - c * d}
private abbrev J : Ideal R := Ideal.span generators

private theorem mem_ab : a - b ∈ J := Ideal.subset_span (by simp [generators])
private theorem mem_cd : c - d ∈ J := Ideal.subset_span (by simp [generators])
private theorem mem_abcd : a * b - c * d ∈ J := Ideal.subset_span (by simp [generators])

private noncomputable def collapse : R →+* P[X] :=
  eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun i => if i.val < 2 then y else Polynomial.C x)

private noncomputable def liftBack : P[X] →+* R :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C c) a

private abbrev q := Ideal.Quotient.mk J

private theorem quotient_collapse (f : R) : q (liftBack (collapse f)) = q f := by
  have hab : q a = q b := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_ab
  have hcd : q c = q d := by
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact mem_cd
  have eq : q.comp (liftBack.comp collapse) = q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [collapse, liftBack, Polynomial.eval₂RingHom, Polynomial.eval₂_C]
    · intro i
      fin_cases i <;>
        simp [collapse, liftBack, Polynomial.eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.eval₂_X, hab, hcd]
  exact DFunLike.congr_fun eq f

private noncomputable def evalAt (s : P) : R →+* P :=
  (Polynomial.evalRingHom s).comp collapse

private theorem evalAt_apply (s : P) (f : R) :
    evalAt s f = (collapse f).eval s := rfl

private theorem eval_kills {s : P} (hs : s ^ 2 = x ^ 2) :
    J ≤ RingHom.ker (evalAt s) := by
  apply Ideal.span_le.mpr
  intro f hf
  simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl
  all_goals
    simp [RingHom.mem_ker, evalAt_apply, collapse, ← pow_two, hs]

private theorem x_ne : x ≠ 0 := Polynomial.X_ne_zero

private theorem mem_of_evals (f : R) (hp : evalAt x f = 0) (hm : evalAt (-x) f = 0) :
    f ∈ J := by
  let p := collapse f
  change p.eval x = 0 at hp
  change p.eval (-x) = 0 at hm
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr hp
  have hfactor : -x - x ≠ 0 := by
    intro h
    have e := congrArg (fun v : P => v.coeff 1) h
    norm_num [Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_X] at e
  have hg0 : g.eval (-x) = 0 := by
    rw [hg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hm
    exact (mul_eq_zero.mp hm).resolve_left hfactor
  obtain ⟨k, hk⟩ := Polynomial.dvd_iff_isRoot.mpr hg0
  have hpoly : p = (y ^ 2 - (Polynomial.C x) ^ 2) * k := by
    rw [hg, hk, map_neg]
    ring
  have hJ : liftBack (y ^ 2 - (Polynomial.C x) ^ 2) ∈ J := by
    have hrewrite : a ^ 2 - c ^ 2 =
        a * (a - b) + (a * b - c * d) - c * (c - d) := by ring
    have hy : liftBack y = a := by
      exact Polynomial.eval₂_X (Polynomial.eval₂RingHom MvPolynomial.C c) a
    have hx : liftBack (Polynomial.C x) = c := by
      change Polynomial.eval₂ _ a (Polynomial.C x) = c
      rw [Polynomial.eval₂_C]
      exact Polynomial.eval₂_X MvPolynomial.C c
    rw [map_sub, map_pow, map_pow, hy, hx, hrewrite]
    exact J.sub_mem (J.add_mem (J.mul_mem_left _ mem_ab) mem_abcd)
      (J.mul_mem_left _ mem_cd)
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← quotient_collapse f]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change liftBack p ∈ J
  rw [hpoly, map_mul]
  exact J.mul_mem_right _ hJ

private theorem generated : GeneratedByBinomials J := by
  refine ⟨generators, rfl, ?_⟩
  intro f hf
  simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl
  · refine ⟨{0}, {1}, by decide, by decide, by decide, by simp⟩
  · refine ⟨{2}, {3}, by decide, by decide, by decide, by simp⟩
  · refine ⟨{0, 1}, {2, 3}, by decide, by decide, by decide, ?_⟩
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide)]
    simp

private theorem cellular : Cellular J := by
  intro i
  left
  intro f hf
  have test (s : P) (hs : s ^ 2 = x ^ 2) (hs0 : s ≠ 0) : evalAt s f = 0 := by
    have hz := eval_kills hs hf
    rw [RingHom.mem_ker, map_mul] at hz
    refine (mul_eq_zero.mp hz).resolve_right ?_
    fin_cases i <;>
      simp [evalAt_apply, collapse, hs0]
  exact mem_of_evals f (test x rfl x_ne)
    (test (-x) (by ring) (neg_ne_zero.mpr x_ne))

private theorem not_primary : ¬ J.IsPrimary := by
  intro h
  have hprod : (a - c) * (a + c) ∈ J := by
    apply mem_of_evals
    · simp [evalAt_apply, collapse]
    · simp [evalAt_apply, collapse]
  rcases (Ideal.isPrimary_iff.mp h).2 hprod with hleft | hright
  · have hz := eval_kills (s := -x) (by ring) hleft
    rw [RingHom.mem_ker] at hz
    simp [evalAt_apply, collapse] at hz
    have e := congrArg (fun v : P => v.coeff 1) hz
    norm_num [Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_X, Polynomial.coeff_zero] at e
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hright
    have hz := eval_kills (s := x) rfl hn
    rw [RingHom.mem_ker, map_pow] at hz
    have hz' := eq_zero_of_pow_eq_zero hz
    simp [evalAt_apply, collapse] at hz'

theorem OMA.solution : type_of% @OMA.S_mo_313763.main := by
  refine ⟨⟨J, generated, cellular, not_primary⟩, ?_⟩
  intro K _ n I _ _
  refine ⟨associatedPrimes.eq_singleton_of_isPrimary, fun h => Ideal.isPrimary_iff.mpr ⟨?_, ?_⟩⟩
  · have hm : I.radical ∈ associatedPrimes (MvPolynomial (Fin n) K)
        (MvPolynomial (Fin n) K ⧸ I) := by rw [h]; simp
    intro hi
    exact hm.1.ne_top (by simp [hi])
  · intro u v huv
    by_cases hu : u ∈ I
    · exact Or.inl hu
    · right
      have hz : v ∈ ⋃ p ∈ associatedPrimes (MvPolynomial (Fin n) K)
          (MvPolynomial (Fin n) K ⧸ I), (p : Set (MvPolynomial (Fin n) K)) := by
        rw [biUnion_associatedPrimes_eq_zero_divisors]
        refine ⟨Ideal.Quotient.mk I u, ?_, ?_⟩
        · simpa only [Ne, Ideal.Quotient.eq_zero_iff_mem]
        · change Ideal.Quotient.mk I v * Ideal.Quotient.mk I u = 0
          rw [← map_mul,
            Ideal.Quotient.eq_zero_iff_mem, mul_comm]
          exact huv
      simpa [h] using hz
