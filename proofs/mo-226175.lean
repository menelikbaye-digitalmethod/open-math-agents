import OMAStatements.S_mo_226175

/-!
# Refutation of MO 226175

Counterexample: take `R = MvPolynomial ℕ (ZMod 2)` (an integral domain of characteristic `2`),
`I = ℕ`, and `f i = Polynomial.C (MvPolynomial.X i) * (Polynomial.X ^ 2 - Polynomial.X)`.
Every integer `n` maps into `ZMod 2 ⊆ R` and satisfies `n ^ 2 - n = 0`, so `(f i).eval (n : R) = 0`
for all `i` and `n`. Hence for any `A ⊆ ℤ`, the quotient ideal in `R` is `⊥`, and `R ⧸ ⊥` is a
domain with only the two idempotents `0` and `1`. By contrast, in `R[X] ⧸ ⟨(f i)^2 - f i⟩`,
evaluating `X` at a root `y` of `Y^2 + Y + 1 = 0` in `B := (ZMod 2)[Y] ⧸ ⟨Y^2 + Y + 1⟩` (where
`y^2 - y = 1 ≠ 0`) and sending `MvPolynomial.X i ↦ 1`, `MvPolynomial.X k ↦ 0` (`k ≠ i`) separates
the pairwise distinct idempotent images of `f i`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_226175.main) := by
  intro hmain
  let R := MvPolynomial ℕ (ZMod 2)
  let f : ℕ → Polynomial R :=
    fun i => Polynomial.C (MvPolynomial.X i) * (Polynomial.X ^ 2 - Polynomial.X)
  have heval : ∀ (i : ℕ) (n : ℤ), ((f i).eval (n : R)) ^ 2 - (f i).eval (n : R) = 0 := by
    intro i n
    have hz : (n : ZMod 2) ^ 2 - (n : ZMod 2) = 0 := by
      have h2 : ∀ x : ZMod 2, x ^ 2 - x = 0 := by decide
      exact h2 _
    have hn : (n : R) ^ 2 - (n : R) = 0 := by
      have hcast : (n : R) = MvPolynomial.C (n : ZMod 2) := by
        simp [R]
      rw [hcast, ← map_pow, ← map_sub, hz, map_zero]
    have hfi : (f i).eval (n : R) = 0 := by
      simp [f, hn]
    rw [hfi]
    norm_num
  have hfin := hmain R ℕ f (fun A => by
    let J := Ideal.span {r : R | ∃ (i : ℕ) (n : ℤ), n ∈ A ∧
      r = ((f i).eval (n : R)) ^ 2 - (f i).eval (n : R)}
    have hbot : J = ⊥ := by
      rw [Ideal.span_eq_bot]
      rintro r ⟨i, n, _, rfl⟩
      exact heval i n
    have hsub : {e : R ⧸ J | IsIdempotentElem e} ⊆ {0, 1} := by
      intro e he
      rcases Ideal.Quotient.mk_surjective e with ⟨r, rfl⟩
      have he2 : Ideal.Quotient.mk J (r * (r - 1)) = 0 := by
        rw [map_mul, map_sub, map_one, mul_sub, mul_one, he.eq, sub_self]
      rw [Ideal.Quotient.eq_zero_iff_mem, hbot, Ideal.mem_bot, mul_eq_zero, sub_eq_zero] at he2
      rcases he2 with rfl | rfl
      · left; exact map_zero _
      · right; exact map_one _
    exact ((Set.finite_singleton (1 : R ⧸ J)).insert 0).subset hsub)
  let qPoly : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  let K := Ideal.span {qPoly}
  let B := Polynomial (ZMod 2) ⧸ K
  have hdeg : qPoly.natDegree = 2 := by
    dsimp [qPoly]
    compute_degree!
  have hne : (1 : B) ≠ 0 := by
    intro h10
    change Ideal.Quotient.mk K 1 = 0 at h10
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h10
    have hle := Polynomial.natDegree_le_of_dvd h10 one_ne_zero
    rw [Polynomial.natDegree_one, hdeg] at hle
    omega
  let y : B := Ideal.Quotient.mk K Polynomial.X
  have hy : y ^ 2 - y = 1 := by
    have hq : Ideal.Quotient.mk K qPoly = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hy0 : y ^ 2 + y + 1 = 0 := by
      simpa [y, qPoly, map_add, map_pow, map_one] using hq
    have hchar2 : ∀ b : B, b + b = 0 := by
      intro b
      have h2 : (2 : B) = 0 := by
        have hz2 : (1 : ZMod 2) + 1 = 0 := by decide
        have h2p : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
          rw [← Polynomial.C_1, ← map_add, hz2, map_zero]
        rw [← one_add_one_eq_two]
        change Ideal.Quotient.mk K (1 + 1) = 0
        rw [h2p, map_zero]
      calc
        b + b = 2 * b := (two_mul b).symm
        _ = 0 := by rw [h2, zero_mul]
    calc
      y ^ 2 - y = y ^ 2 + y + 1 - (y + y) - 1 := by ring
      _ = 0 - 0 - 1 := by rw [hy0, hchar2 y]
      _ = -1 := by ring
      _ = 1 := by
        have hneg : (-1 : B) = 1 := by
          rw [eq_comm, ← sub_eq_zero]
          simpa [sub_neg_eq_add] using hchar2 (1 : B)
        exact hneg
  let Jx := Ideal.span {p : Polynomial R | ∃ i : ℕ, p = (f i) ^ 2 - f i}
  let g : ℕ → Polynomial R ⧸ Jx := fun i => Ideal.Quotient.mk Jx (f i)
  have hidem : ∀ i : ℕ, g i ∈ {e : Polynomial R ⧸ Jx | IsIdempotentElem e} := by
    intro i
    change Ideal.Quotient.mk Jx (f i) * Ideal.Quotient.mk Jx (f i) = Ideal.Quotient.mk Jx (f i)
    rw [← sub_eq_zero, ← sq, ← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hneij
    let ψ : R →+* B :=
      MvPolynomial.eval₂Hom (algebraMap (ZMod 2) B) (fun k => if k = i then 1 else 0)
    let Φ : Polynomial R →+* B := Polynomial.eval₂RingHom ψ y
    have hΦf : ∀ k : ℕ, Φ (f k) = if k = i then 1 else 0 := by
      intro k
      have hψk : ψ (MvPolynomial.X k) = if k = i then 1 else 0 :=
        MvPolynomial.eval₂Hom_X' _ _ _
      simp [Φ, f, hψk, hy]
    have hker : Jx ≤ RingHom.ker Φ := by
      rw [Ideal.span_le]
      rintro p ⟨k, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, hΦf k]
      split_ifs <;> simp
    have hmem : f i - f j ∈ Jx := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
      exact hij
    have h0 : Φ (f i - f j) = 0 := hker hmem
    rw [map_sub, hΦf i, hΦf j, if_pos rfl, if_neg (Ne.symm hneij), sub_zero] at h0
    exact hne h0
  have hinf : Set.Infinite (Set.range g) := Set.infinite_range_of_injective hinj
  have hsubg : Set.range g ⊆ {e : Polynomial R ⧸ Jx | IsIdempotentElem e} := by
    rintro _ ⟨i, rfl⟩
    exact hidem i
  exact hinf (hfin.subset hsubg)
