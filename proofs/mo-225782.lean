import OMAStatements.S_mo_225782

/-!
Bruns and Vetter, *Determinantal Rings*, Theorem 7.2, proves that substitution by a
generic matrix product embeds the quotient by the minors into a polynomial ring.
https://doi.org/10.1007/BFb0080378

This proof uses the diagonal terms of the minors to reduce the monomials.
Coloring each surviving support by longest increasing chain gives a coefficient
that detects the largest surviving monomial after substitution.
-/

namespace OMA.S_mo_225782.Proof

open scoped BigOperators TensorProduct MonomialOrder
open MvPolynomial

noncomputable section

variable {k : Type*} [Field k] {m n r : ℕ}

private abbrev Cell (m n : ℕ) := Fin m × Fin n
private abbrev Target (m n r : ℕ) := Cell m r ⊕ Cell r n
private abbrev Exponent (m n : ℕ) := Cell m n →₀ ℕ

private def polynomialMap (k : Type*) [Field k] (m n r : ℕ) :
    MvPolynomial (Cell m n) k →ₐ[k] MvPolynomial (Target m n r) k :=
  aeval fun p =>
    ∑ c : Fin r, X (Sum.inl (p.1, c)) * X (Sum.inr (c, p.2))

private lemma kernel_eq :
    RingHom.ker (multiplicationMap k m n r).toRingHom =
      RingHom.ker (polynomialMap k m n r).toRingHom := by
  let e := tensorEquivSum k (Cell m r) (Cell r n) k
  have he (f : MvPolynomial (Cell m n) k) :
      e (multiplicationMap k m n r f) = polynomialMap k m n r f := by
    change (e.toAlgHom.comp (multiplicationMap k m n r)) f = _
    congr 1
    apply MvPolynomial.algHom_ext
    intro p
    change e (multiplicationMap k m n r (X p)) = polynomialMap k m n r (X p)
    simp only [multiplicationMap, polynomialMap, aeval_X, map_sum, e,
      tensorEquivSum_X_tmul_X]
  ext f
  change multiplicationMap k m n r f = 0 ↔ polynomialMap k m n r f = 0
  rw [← he, ← map_zero e]
  exact e.injective.eq_iff.symm

private lemma minors_le_kernel :
    minorIdeal k m n r ≤ RingHom.ker (polynomialMap k m n r).toRingHom := by
  classical
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨a, b⟩, rfl⟩
  change ((genericMatrix k m n).submatrix a b).det ∈
    RingHom.ker (polynomialMap k m n r).toRingHom
  rw [RingHom.mem_ker, RingHom.map_det]
  let A : Matrix (Fin (r + 1)) (Fin r) (MvPolynomial (Target m n r) k) :=
    Matrix.of fun i c => X (Sum.inl (a i, c))
  let B : Matrix (Fin r) (Fin (r + 1)) (MvPolynomial (Target m n r) k) :=
    Matrix.of fun c j => X (Sum.inr (c, b j))
  have hmatrix : (polynomialMap k m n r).toRingHom.mapMatrix
      ((genericMatrix k m n).submatrix a b) = A * B := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Matrix.submatrix_apply, polynomialMap, genericMatrix, Matrix.of_apply,
      aeval_X, Matrix.mul_apply, A, B]
  rw [hmatrix]
  by_contra h
  have hrank := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hrank
  omega

private abbrev exponentOrder : MonomialOrder (Cell m n) :=
  (MonomialOrder.lex : MonomialOrder (Fin m ×ₗ Fin n))

private abbrev cellBefore (p q : Cell m n) : Prop :=
  (toLex p : Fin m ×ₗ Fin n) < toLex q

private lemma cell_lt {p q : Cell m n} :
    cellBefore p q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) :=
  Prod.Lex.toLex_lt_toLex

private lemma exponent_lt {a b : Exponent m n} :
    a ≺[exponentOrder] b ↔ ∃ p, (∀ q, cellBefore q p → a q = b q) ∧ a p < b p :=
  Iff.rfl

private def rowSum (d : Exponent m n) (i : Fin m) : ℕ := ∑ j, d (i, j)
private def colSum (d : Exponent m n) (j : Fin n) : ℕ := ∑ i, d (i, j)

private lemma exists_gt_of_sum_eq {α : Type*} [Fintype α] [LinearOrder α]
    {f g : α → ℕ} {i : α} (hs : ∑ j, f j = ∑ j, g j)
    (he : ∀ j < i, f j = g j) (hi : f i < g i) :
    ∃ j > i, g j < f j := by
  classical
  by_contra! h
  have hle (j : α) : f j ≤ g j := by
    rcases lt_trichotomy j i with hj | rfl | hj
    · exact (he j hj).le
    · exact hi.le
    · exact h j hj
  exact (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hi⟩).ne hs

/-- With fixed margins, an antichain of positions gives the lexicographic minimum. -/
private lemma least_of_antichain {a b : Exponent m n}
    (ha : ∀ i l j t, i < l → j < t → a (i, j) ≠ 0 → a (l, t) = 0)
    (hr : ∀ i, rowSum a i = rowSum b i) (hc : ∀ j, colSum a j = colSum b j) :
    a ≼[exponentOrder] b := by
  by_contra! h
  obtain ⟨⟨i, j⟩, he, hi⟩ := exponent_lt.mp h
  obtain ⟨t, hjt, ht⟩ := exists_gt_of_sum_eq (hr i).symm
    (fun t ht => he (i, t) (cell_lt.mpr (Or.inr ⟨rfl, ht⟩))) hi
  obtain ⟨l, hil, hl⟩ := exists_gt_of_sum_eq (hc t)
    (fun l hl => (he (l, t) (cell_lt.mpr (Or.inl hl))).symm) ht
  exact (Nat.ne_of_gt (Nat.zero_lt_of_lt hl)) (ha i l j t hil hjt
    (Nat.ne_of_gt (Nat.zero_lt_of_lt hi)))

/-- With fixed margins, increasing positions give the lexicographic maximum. -/
private lemma greatest_of_increasing {a b : Exponent m n}
    (ha : ∀ i l j t, i < l → t < j → a (i, j) ≠ 0 → a (l, t) = 0)
    (hr : ∀ i, rowSum a i = rowSum b i) (hc : ∀ j, colSum a j = colSum b j) :
    b ≼[exponentOrder] a := by
  by_contra! h
  obtain ⟨⟨i, j⟩, he, hi⟩ := exponent_lt.mp h
  obtain ⟨t, hjt, ht⟩ := exists_gt_of_sum_eq (hr i)
    (fun t ht => he (i, t) (cell_lt.mpr (Or.inr ⟨rfl, ht⟩))) hi
  obtain ⟨l, hil, hl⟩ := exists_gt_of_sum_eq (hc j)
    (fun l hl => he (l, j) (cell_lt.mpr (Or.inl hl))) hi
  exact (Nat.ne_of_gt (Nat.zero_lt_of_lt hl)) (ha i l t j hil hjt
    (Nat.ne_of_gt (Nat.zero_lt_of_lt ht)))

private def avoidsChain (r : ℕ) (d : Exponent m n) : Prop :=
  ¬ ∃ (a : Fin (r + 1) ↪o Fin m) (b : Fin (r + 1) ↪o Fin n), ∀ i, d (a i, b i) ≠ 0

private def chainEndsAt (d : Exponent m n) (p : Cell m n) (s : ℕ) : Prop :=
  ∃ (a : Fin (s + 1) → Fin m) (b : Fin (s + 1) → Fin n),
    StrictMono a ∧ StrictMono b ∧ (∀ i, d (a i, b i) ≠ 0) ∧ (a (Fin.last s), b (Fin.last s)) = p

private lemma chain_length_lt {d : Exponent m n} {p : Cell m n} {s : ℕ}
    (hd : avoidsChain r d) (h : chainEndsAt d p s) : s < r := by
  by_contra! hrs
  obtain ⟨a, b, ha, hb, hs, _⟩ := h
  let f : Fin (r + 1) → Fin (s + 1) := Fin.castLE (Nat.succ_le_succ hrs)
  have hf : StrictMono f := fun _ _ h => h
  exact hd ⟨OrderEmbedding.ofStrictMono (a ∘ f) (ha.comp hf),
    OrderEmbedding.ofStrictMono (b ∘ f) (hb.comp hf), fun i => hs (f i)⟩

private lemma extend_chain {d : Exponent m n} {p q : Cell m n} {s : ℕ}
    (h : chainEndsAt d p s) (h₁ : p.1 < q.1) (h₂ : p.2 < q.2) (hq : d q ≠ 0) :
    chainEndsAt d q (s + 1) := by
  obtain ⟨a, b, ha, hb, hs, hp⟩ := h
  obtain rfl : (a (Fin.last s), b (Fin.last s)) = p := hp
  refine ⟨Fin.snoc a q.1, Fin.snoc b q.2, ?_, ?_, ?_, by simp⟩
  · simpa only [Fin.insertNth_last'] using Fin.strictMono_insertNth_last ha q.1 h₁
  · simpa only [Fin.insertNth_last'] using Fin.strictMono_insertNth_last hb q.2 h₂
  · intro i
    obtain ⟨i, rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · simpa using hs i
    · simpa using hq

private lemma exists_coloring {d : Exponent m n} (hr : 0 < r) (hd : avoidsChain r d) :
    ∃ color : Cell m n → Fin r,
      ∀ p q, p.1 < q.1 → p.2 < q.2 → d p ≠ 0 → d q ≠ 0 → color p ≠ color q := by
  classical
  let levels (p : Cell m n) : Finset (Fin r) := Finset.univ.filter (fun c => chainEndsAt d p c)
  have hn (p : Cell m n) (hp : d p ≠ 0) : (levels p).Nonempty := by
    refine ⟨⟨0, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change chainEndsAt d p 0
    refine ⟨fun _ => p.1, fun _ => p.2, ?_, ?_, fun _ => hp, rfl⟩ <;>
      intro i j hij <;> exfalso <;> omega
  let color (p : Cell m n) : Fin r :=
    if hp : d p ≠ 0 then (levels p).max' (hn p hp) else ⟨0, hr⟩
  have hmem (p : Cell m n) (hp : d p ≠ 0) : color p ∈ levels p := by
    simpa only [color, dif_pos hp] using Finset.max'_mem (levels p) (hn p hp)
  refine ⟨color, ?_⟩
  intro p q h₁ h₂ hp hq
  have he := extend_chain (Finset.mem_filter.mp (hmem p hp)).2 h₁ h₂ hq
  let c : Fin r := ⟨(color p : ℕ) + 1, chain_length_lt hd he⟩
  have hc : c ∈ levels q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
  have hle : c ≤ color q := by
    simpa only [color, dif_pos hq] using Finset.le_max' (levels q) c hc
  exact ne_of_lt (lt_of_lt_of_le (show color p < c from Nat.lt_succ_self _) hle)

private lemma rowSum_sum {α : Type*} [Fintype α] (f : α → Exponent m n) (i : Fin m) :
    rowSum (∑ t, f t) i = ∑ t, rowSum (f t) i := by
  simp only [rowSum, Finsupp.finsetSum_apply]
  exact Finset.sum_comm

private lemma colSum_sum {α : Type*} [Fintype α] (f : α → Exponent m n) (j : Fin n) :
    colSum (∑ t, f t) j = ∑ t, colSum (f t) j := by
  simp only [colSum, Finsupp.finsetSum_apply]
  exact Finset.sum_comm

private lemma rowSum_single (p : Cell m n) (e : ℕ) (i : Fin m) :
    rowSum (Finsupp.single p e) i = if p.1 = i then e else 0 := by
  classical
  rcases p with ⟨a, b⟩
  by_cases h : a = i
  · subst i
    simp [rowSum, Finsupp.single_apply]
  · simp [rowSum, Finsupp.single_apply, h, Ne.symm h]

private lemma colSum_single (p : Cell m n) (e : ℕ) (j : Fin n) :
    colSum (Finsupp.single p e) j = if p.2 = j then e else 0 := by
  classical
  rcases p with ⟨a, b⟩
  by_cases h : b = j
  · subst j
    simp [colSum, Finsupp.single_apply]
  · simp [colSum, Finsupp.single_apply, h, Ne.symm h]

private def permExponent {s : ℕ} (a : Fin s ↪o Fin m) (b : Fin s ↪o Fin n)
    (σ : Equiv.Perm (Fin s)) : Exponent m n :=
  ∑ i, Finsupp.single (a (σ i), b i) 1

private lemma permExponent_apply {s : ℕ} (a : Fin s ↪o Fin m) (b : Fin s ↪o Fin n)
    (σ : Equiv.Perm (Fin s)) (p : Cell m n) :
    permExponent a b σ p = if ∃ i, (a (σ i), b i) = p then 1 else 0 := by
  classical
  rw [permExponent, Finsupp.finsetSum_apply]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [hi]
    · intro j _ hj
      apply Finsupp.single_eq_of_ne
      intro h'
      exact hj (b.injective (congrArg Prod.snd (h'.symm.trans hi.symm)))
  · exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (fun hi => h ⟨i, hi.symm⟩)

private lemma permExponent_ne_zero {s : ℕ} (a : Fin s ↪o Fin m) (b : Fin s ↪o Fin n)
    (σ : Equiv.Perm (Fin s)) (p : Cell m n) :
    permExponent a b σ p ≠ 0 ↔ ∃ i, (a (σ i), b i) = p := by
  classical
  rw [permExponent_apply]
  split_ifs <;> simp_all

private lemma permExponent_lt {s : ℕ} (a : Fin s ↪o Fin m) (b : Fin s ↪o Fin n)
    {σ : Equiv.Perm (Fin s)} (hσ : σ ≠ 1) :
    permExponent a b σ ≺[exponentOrder] permExponent a b 1 := by
  classical
  apply lt_of_le_of_ne
  · apply greatest_of_increasing
    · intro i l j t hil ht hp
      by_contra hq
      obtain ⟨u, hu⟩ := (permExponent_ne_zero a b 1 (i, j)).mp hp
      obtain ⟨v, hv⟩ := (permExponent_ne_zero a b 1 (l, t)).mp hq
      simp only [Equiv.Perm.one_apply, Prod.mk.injEq] at hu hv
      have huv : u < v := a.strictMono.lt_iff_lt.mp (by simpa [hu.1, hv.1] using hil)
      exact (not_lt_of_ge (b.monotone huv.le)) (by simpa [hu.2, hv.2] using ht)
    · intro i
      simp only [permExponent, rowSum_sum, rowSum_single, Equiv.Perm.one_apply]
      exact (Equiv.sum_comp σ (fun j => if a j = i then 1 else 0)).symm
    · intro j
      simp only [permExponent, colSum_sum, colSum_single]
  · intro h
    have he := exponentOrder.toSyn.injective h
    apply hσ
    apply Equiv.ext
    intro i
    have hp := (permExponent_ne_zero a b σ (a (σ i), b i)).mpr ⟨i, rfl⟩
    rw [he] at hp
    obtain ⟨j, hj⟩ := (permExponent_ne_zero a b 1 (a (σ i), b i)).mp hp
    simp only [Equiv.Perm.one_apply, Prod.mk.injEq] at hj
    exact (a.injective hj.1).symm.trans (b.injective hj.2)

private lemma diagonal_le {s : ℕ} (d : Exponent m n)
    (a : Fin s ↪o Fin m) (b : Fin s ↪o Fin n) (hd : ∀ i, d (a i, b i) ≠ 0) :
    permExponent a b 1 ≤ d := by
  classical
  intro p
  rw [permExponent_apply]
  split_ifs with hp
  · obtain ⟨i, rfl⟩ := hp
    exact Nat.one_le_iff_ne_zero.mpr (hd i)
  · exact Nat.zero_le _

private lemma minor_expansion (a : Fin (r + 1) ↪o Fin m) (b : Fin (r + 1) ↪o Fin n) :
    ((genericMatrix k m n).submatrix a b).det =
      ∑ σ : Equiv.Perm (Fin (r + 1)), monomial (permExponent a b σ)
        (((Equiv.Perm.sign σ : ℤ) : k)) := by
  classical
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  rw [← map_intCast (C : k →+* MvPolynomial (Cell m n) k)]
  change C _ * (∏ i, X (a (σ i), b i)) = _
  rw [permExponent, monomial_sum_index]
  rfl

private def normalPolynomials (k : Type*) [Field k] (m n r : ℕ) :
    Submodule k (MvPolynomial (Cell m n) k) where
  carrier := {f | ∀ d, ¬ avoidsChain r d → coeff d f = 0}
  zero_mem' := fun d _ => coeff_zero d
  add_mem' := by
    intro f g hf hg d hd
    simp [coeff_add, hf d hd, hg d hd]
  smul_mem' := by
    intro c f hf d hd
    simp [coeff_smul, hf d hd]

private lemma monomial_mem_sup (d : Exponent m n) (c : k) :
    monomial d c ∈ (minorIdeal k m n r).restrictScalars k ⊔ normalPolynomials k m n r := by
  classical
  let S := (minorIdeal k m n r).restrictScalars k ⊔ normalPolynomials k m n r
  change monomial d c ∈ S
  have wf : WellFounded (fun a b : Exponent m n => a ≺[exponentOrder] b) :=
    InvImage.wf exponentOrder.toSyn wellFounded_lt
  revert c
  refine wf.induction (C := fun d => ∀ c : k, monomial d c ∈ S) d ?_
  intro d ih c
  by_cases hd : avoidsChain r d
  · apply (show normalPolynomials k m n r ≤ S from le_sup_right)
    intro e he
    rw [coeff_monomial]
    split_ifs with h
    · exact (he (h ▸ hd)).elim
    · rfl
  obtain ⟨a, b, hab⟩ := Classical.not_not.mp hd
  let t := permExponent a b 1
  let e := d - t
  have ht : e + t = d := tsub_add_cancel_of_le (diagonal_le d a b hab)
  let term (σ : Equiv.Perm (Fin (r + 1))) : MvPolynomial (Cell m n) k :=
    monomial (e + permExponent a b σ) (c * (((Equiv.Perm.sign σ : ℤ) : k)))
  have hm : monomial e c * ((genericMatrix k m n).submatrix a b).det =
      ∑ σ, term σ := by
    rw [minor_expansion, Finset.mul_sum]
    simp only [monomial_mul, term]
  have hmem : monomial e c * ((genericMatrix k m n).submatrix a b).det ∈ S := by
    apply (show (minorIdeal k m n r).restrictScalars k ≤ S from le_sup_left)
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(a, b), rfl⟩)
  have hrest : (∑ σ ∈ Finset.univ.erase 1, term σ) ∈ S := by
    refine Submodule.sum_mem S fun σ hs => ?_
    apply ih (e + permExponent a b σ)
    have hlt := permExponent_lt a b (Finset.mem_erase.mp hs).1
    obtain ⟨p, he, hlt⟩ := exponent_lt.mp hlt
    apply exponent_lt.mpr
    refine ⟨p, fun q hq => ?_, ?_⟩
    · rw [← ht, Finsupp.add_apply, Finsupp.add_apply, he q hq]
    · rw [← ht, Finsupp.add_apply, Finsupp.add_apply]
      exact Nat.add_lt_add_left hlt _
  have hone : term 1 = monomial d c := by simp [term, ← ht, t]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 1), hone] at hm
  rw [hm] at hmem
  exact (add_sub_cancel_left _ _).subst (S.sub_mem hmem hrest)

private lemma polynomial_mem_sup (f : MvPolynomial (Cell m n) k) :
    f ∈ (minorIdeal k m n r).restrictScalars k ⊔ normalPolynomials k m n r := by
  nth_rw 1 [f.as_sum]
  exact Submodule.sum_mem _ fun d _ => monomial_mem_sup d (coeff d f)

private abbrev Occurrence (d : Exponent m n) := Σ p : Cell m n, Fin (d p)

private lemma occurrence_sum (d : Exponent m n) :
    (∑ t : Occurrence d, Finsupp.single t.1 1) = d := by
  classical
  rw [Fintype.sum_sigma]
  calc
    (∑ p : Cell m n, ∑ _ : Fin (d p), Finsupp.single p 1) =
        ∑ p : Cell m n, Finsupp.single p (d p) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simpa using ((Finsupp.singleAddHom p : ℕ →+ Exponent m n).map_nsmul 1 (d p)).symm
    _ = d := Finsupp.univ_sum_single d

private def coloredExponent {d : Exponent m n} (f : Occurrence d → Fin r) (c : Fin r) :
    Exponent m n :=
  ∑ t, Finsupp.single t.1 (if f t = c then 1 else 0)

private def imageExponent {d : Exponent m n} (f : Occurrence d → Fin r) :
    Target m n r →₀ ℕ :=
  ∑ t, (Finsupp.single (Sum.inl (t.1.1, f t)) 1 +
    Finsupp.single (Sum.inr (f t, t.1.2)) 1)

private lemma coloredExponent_ne_zero {d : Exponent m n} (f : Occurrence d → Fin r)
    (c : Fin r) (p : Cell m n) :
    coloredExponent f c p ≠ 0 ↔ ∃ t, t.1 = p ∧ f t = c := by
  classical
  rw [coloredExponent, Finsupp.finsetSum_apply, ne_eq,
    Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun t : Occurrence d => Finsupp.single t.1 (if f t = c then 1 else 0) p)
      (fun _ _ => Nat.zero_le _)]
  push_neg
  apply exists_congr
  intro t
  by_cases hp : t.1 = p <;> by_cases hc : f t = c <;>
    simp [Finsupp.single_apply, hp, hc, Ne.symm]

private lemma coloredExponent_sum {d : Exponent m n} (f : Occurrence d → Fin r) :
    (∑ c, coloredExponent f c) = d := by
  classical
  calc
    (∑ c, coloredExponent f c) = ∑ t : Occurrence d, Finsupp.single t.1 1 := by
      simp only [coloredExponent]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_eq_single_of_mem (f t) (Finset.mem_univ _)]
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
    _ = d := occurrence_sum d

private lemma rowSum_coloredExponent {d : Exponent m n} (f : Occurrence d → Fin r)
    (c : Fin r) (i : Fin m) :
    rowSum (coloredExponent f c) i = imageExponent f (Sum.inl (i, c)) := by
  classical
  rw [coloredExponent, rowSum_sum, imageExponent, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hi : t.1.1 = i <;> by_cases hc : f t = c <;>
    simp [rowSum_single, Finsupp.single_apply, hi, hc, Ne.symm] <;> simp [rowSum]

private lemma colSum_coloredExponent {d : Exponent m n} (f : Occurrence d → Fin r)
    (c : Fin r) (j : Fin n) :
    colSum (coloredExponent f c) j = imageExponent f (Sum.inr (c, j)) := by
  classical
  rw [coloredExponent, colSum_sum, imageExponent, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hj : t.1.2 = j <;> by_cases hc : f t = c <;>
    simp [colSum_single, Finsupp.single_apply, hj, hc, Ne.symm] <;> simp [colSum]

/-- Fixed row and column sums for each color make antichain placements lexicographically least. -/
private lemma compare_placements {a b : Exponent m n} {color : Cell m n → Fin r}
    (hcolor : ∀ p q, p.1 < q.1 → p.2 < q.2 → a p ≠ 0 → a q ≠ 0 → color p ≠ color q)
    (g : Occurrence b → Fin r) (he : imageExponent (fun t : Occurrence a => color t.1) =
      imageExponent g) :
    a ≼[exponentOrder] b ∧
      (a = b → ∀ c, coloredExponent (fun t : Occurrence a => color t.1) c = coloredExponent g c) := by
  classical
  let f : Occurrence a → Fin r := fun t => color t.1
  have hle (c : Fin r) : coloredExponent f c ≼[exponentOrder] coloredExponent g c := by
    apply least_of_antichain
    · intro i l j t hi hj hp
      by_contra hq
      obtain ⟨u, hu, huc⟩ := (coloredExponent_ne_zero f c (i, j)).mp hp
      obtain ⟨v, hv, hvc⟩ := (coloredExponent_ne_zero f c (l, t)).mp hq
      exact hcolor u.1 v.1 (by simpa [hu, hv] using hi) (by simpa [hu, hv] using hj)
        (Nat.ne_of_gt (Nat.zero_lt_of_lt u.2.isLt)) (Nat.ne_of_gt (Nat.zero_lt_of_lt v.2.isLt))
        (huc.trans hvc.symm)
    · intro i
      rw [rowSum_coloredExponent, rowSum_coloredExponent, he]
    · intro j
      rw [colSum_coloredExponent, colSum_coloredExponent, he]
  have ha := (congrArg exponentOrder.toSyn (coloredExponent_sum f))
  have hb := (congrArg exponentOrder.toSyn (coloredExponent_sum g))
  rw [map_sum] at ha hb
  refine ⟨?_, ?_⟩
  · rw [← ha, ← hb]
    exact Finset.sum_le_sum fun c _ => hle c
  · intro hab c
    by_contra hne
    have hlt := lt_of_le_of_ne (hle c) (fun h => hne (exponentOrder.toSyn.injective h))
    have hsum := Finset.sum_lt_sum (fun c _ => hle c) ⟨c, Finset.mem_univ c, hlt⟩
    rw [ha, hb, hab] at hsum
    exact lt_irrefl _ hsum

private lemma unique_placement {d : Exponent m n} {color : Cell m n → Fin r}
    (g : Occurrence d → Fin r)
    (he : ∀ c, coloredExponent (fun t : Occurrence d => color t.1) c = coloredExponent g c) :
    g = (fun t => color t.1) := by
  funext t
  have ht := (coloredExponent_ne_zero g (g t) t.1).mpr ⟨t, rfl, rfl⟩
  rw [← he (g t)] at ht
  obtain ⟨u, hu, hc⟩ := (coloredExponent_ne_zero (fun t : Occurrence d => color t.1) (g t) t.1).mp ht
  exact hc.symm.trans (congrArg color hu)

private lemma polynomialMap_monomial (d : Exponent m n) (a : k) :
    polynomialMap k m n r (monomial d a) =
      ∑ f : Occurrence d → Fin r, monomial (imageExponent f) a := by
  classical
  have hmono : monomial d a = C a * ∏ t : Occurrence d, X t.1 := by
    change monomial d a = C a * ∏ t : Occurrence d, monomial (Finsupp.single t.1 1) 1
    rw [← monomial_sum_index, occurrence_sum]
  rw [hmono, map_mul, map_prod, polynomialMap, aeval_C]
  simp only [aeval_X]
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [imageExponent, monomial_sum_index]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  simp only [X, monomial_mul, mul_one]

private lemma normal_injectivity (hr : 0 < r) {f : MvPolynomial (Cell m n) k}
    (hf : f ∈ normalPolynomials k m n r) (hzero : polynomialMap k m n r f = 0) : f = 0 := by
  classical
  by_contra hn
  obtain ⟨d, hd, hmax⟩ :=
    Finset.exists_max_image f.support exponentOrder.toSyn (support_nonempty.mpr hn)
  have hcoeff := mem_support_iff.mp hd
  have hdnormal : avoidsChain r d := by
    by_contra h
    exact hcoeff (hf d h)
  obtain ⟨color, hcolor⟩ := exists_coloring hr hdnormal
  let g : Occurrence d → Fin r := fun t => color t.1
  let e := imageExponent g
  have hdcoeff : coeff e (polynomialMap k m n r (monomial d (coeff d f))) = coeff d f := by
    rw [polynomialMap_monomial, coeff_sum, Finset.sum_eq_single_of_mem g (Finset.mem_univ _)]
    · simp [e, coeff_monomial]
    · intro h _ hh
      have hne : imageExponent h ≠ e := by
        intro he
        exact hh (unique_placement h ((compare_placements hcolor h he.symm).2 rfl))
      simp [coeff_monomial, hne, Ne.symm hne]
  have hother (b : Exponent m n) (hb : b ∈ f.support) (hbd : b ≠ d) :
      coeff e (polynomialMap k m n r (monomial b (coeff b f))) = 0 := by
    rw [polynomialMap_monomial, coeff_sum]
    apply Finset.sum_eq_zero
    intro h _
    have hne : imageExponent h ≠ e := by
      intro he
      have hle := (compare_placements hcolor h he.symm).1
      exact hbd (exponentOrder.toSyn.injective (le_antisymm (hmax b hb) hle))
    simp [coeff_monomial, hne, Ne.symm hne]
  have h : coeff e (polynomialMap k m n r f) = coeff d f := by
    nth_rw 1 [f.as_sum]
    rw [map_sum, coeff_sum, Finset.sum_eq_single_of_mem d hd]
    · exact hdcoeff
    · exact hother
  rw [hzero, coeff_zero] at h
  exact hcoeff h.symm

private lemma kernel_le_minors (hr : 0 < r) :
    RingHom.ker (polynomialMap k m n r).toRingHom ≤ minorIdeal k m n r := by
  intro f hf
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp (polynomial_mem_sup (r := r) f)
  have hpzero : polynomialMap k m n r p = 0 := minors_le_kernel hp
  have hqzero : polynomialMap k m n r q = 0 := by
    have hs : polynomialMap k m n r (p + q) = 0 := by rw [hpq]; exact hf
    rwa [map_add, hpzero, zero_add] at hs
  have hqeq := normal_injectivity hr hq hqzero
  rw [← hpq, hqeq, add_zero]
  exact hp

end

end OMA.S_mo_225782.Proof

open OMA.S_mo_225782.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_225782.main := by
  intro k _ m n r _ _ hr
  have h := le_antisymm (minors_le_kernel (k := k) (m := m) (n := n) (r := r))
    (kernel_le_minors hr)
  exact ⟨h.symm ▸ RingHom.ker_isPrime (polynomialMap k m n r).toRingHom,
    h.trans kernel_eq.symm⟩
