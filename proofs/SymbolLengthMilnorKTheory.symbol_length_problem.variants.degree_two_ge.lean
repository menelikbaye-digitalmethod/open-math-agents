import FormalConjectures.Other.SymbolLengthMilnorKTheory

/-!
Lower bound m - 1 for the symbol length of K_2(C(x_1, ..., x_m))/p (Becher and Hoffmann, Proposition 4.5).

Reused from the incumbent proof: the overall strategy (view the polynomial ring as polynomials in x_1, ..., x_n
over C[x_0], take the exponents w_j of the leading monomial and the order v_i at x_0 = i of the leading
coefficient, extend them to the units of the fraction field, map K_2/p to Z/p by L(a) M(b) - M(a) L(b) for pairs
(L, M) with L among the w_j, evaluate on the sum of the symbols of x_0 - j and x_j, and compare ranks of a
2n x 2n block matrix factoring through dimension 2k); the fraction-field extension by a well-definedness
computation (exists_hom); the Steinberg case split on leading degrees (steinberg_of_trichotomy, tri); the map out
of MilnorK by RingQuot.lift and TensorAlgebra.lift into matrices (exists_symbol_map); and the identification of
rings by finSuccEquiv and optionEquivRight (lower_bound).

New here: one extension of a single vector-valued function (all w_j and v_i at once) instead of two families;
only leading degrees are compared, since when the leading coefficients do not cancel every w_j vanishes, so the
trichotomy for root multiplicities is not needed; 2 x 2 matrices over the dual numbers replace 4 x 4 matrices;
the test elements are pulled back along the ring isomorphism, so no renaming computation is needed;
the rank count is a separate lemma, with columns swapped to a block triangular matrix invertible by
isUnit_fromBlocks_zero, using the antisymmetry once.
-/

open MilnorK Polynomial

set_option maxHeartbeats 900000 in
theorem B {F ι κ} [Field F] [Fintype ι] [Fintype κ] {p} (L M : Fˣ → ZMod p)
    (l : ∀ a b, L (a * b) = L a + L b) (m : ∀ a b, M (a * b) = M a + M b) (s : ι → Fin 2 → Fˣ)
    (t : κ → Fin 2 → Fˣ) (e : ∑ i, symbol p (s i) = ∑ i, symbol p (t i))
    (h : ∀ a b : Fˣ, a.1 + b = 1 → L a * M b = M a * L b) :
    ∑ i, (L (s i 0) * M (s i 1) - L (s i 1) * M (s i 0)) =
      ∑ i, (L (t i 0) * M (t i 1) - L (t i 1) * M (t i 0)) := by
  let G := AddMonoidHom.mk' (fun a : Additive Fˣ ↦
    (!![L a.toMul • .eps, M a.toMul • 1; 0, -L a.toMul • .eps] : Matrix (Fin 2) (Fin 2) (DualNumber (ZMod p))))
    (by simp [l, m, add_smul, add_comm])
  let f : MilnorK F p →+* _ := RingQuot.lift ⟨(TensorAlgebra.lift ℤ G.toIntLinearMap).toRingHom, by
    rintro _ _ (⟨a, b, e⟩ | _) <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.natCast_apply, ← sub_eq_add_neg, sub_eq_zero]
    simp [h a b e]⟩
  let g : MilnorK F p →+ ZMod p := .mk' (fun x ↦ (f x 0 1).snd) (by simp)
  have q (s : Fin 2 → Fˣ) : g (symbol p s) = L (s 0) * M (s 1) - L (s 1) * M (s 0) := by
    have (a : Fˣ) : f (of p a) = G (.ofMul a) := by
      simp [f, of, RingQuot.lift_mkRingHom_apply]
    simp [g, this, symbol_succ, G]
    ring
  simpa only [map_sum, q] using congr(g $e)

theorem L {n k p} [Fact p.Prime] (h : Fin k → Fin 2 → Fin n ⊕ Fin n → ZMod p)
    (a : ∀ i r, ∑ t, (h t 0 (.inl i) * h t 1 r - h t 1 (.inl i) * h t 0 r) = -if r = .inr i then 1 else 0) : n ≤ k := by
  simp only [Finset.sum_sub_distrib] at a
  let X := Matrix.of fun r (t : Fin k × Fin 2) ↦ h t.1 t.2 r
  let Y := Matrix.of fun (t : Fin k × Fin 2) r ↦ (-1) ^ t.2.1 * h t.1 (t.2 + 1) (.swap r)
  have b r r' : (X * Y) r r' = ∑ t, h t 0 r * h t 1 r'.swap - ∑ t, h t 1 r * h t 0 r'.swap := by
    simp [X, Y, Matrix.mul_apply, Fintype.sum_prod_type, ← sub_eq_add_neg]
  have q : X * Y = .fromBlocks (-1) 0 (X * Y).toBlocks₂₁ 1 := by
    ext (i | i) (j | j)
    · simp [b, a, Matrix.one_apply, eq_comm]
    · simp [b, a]
    · rfl
    · simpa [b, mul_comm, Matrix.one_apply] using congr(-$(a j (.inr i)))
  have r := (X.rank_mul_le_left Y).trans X.rank_le_card_width
  rw [Matrix.rank_of_isUnit] at r
  · simp at r
    omega
  · rw [q, Matrix.isUnit_fromBlocks_zero₁₂]
    simp

set_option maxHeartbeats 900000 in
theorem P {n p R F} [Fact p.Prime] [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    (e : R ≃+* MvPolynomial (Fin n) ℂ[X]) : ∃ H : Fˣ → Fin n ⊕ Fin n → ZMod p,
      (∀ a b, H (a * b) = H a + H b) ∧ (∀ r, ∃ u, H u = Pi.single r 1) ∧
        ∀ j r (a b : Fˣ), a.1 + b = 1 → H a (.inl j) * H b r = H a r * H b (.inl j) := by
  classical
  have v : MonomialOrder (Fin n) := .lex
  obtain ⟨l, d⟩ : ∃ l : R → Fin n ⊕ Fin n → ZMod p, ∀ f, l f = Sum.elim (fun j ↦ (v.degree (e f) j : ZMod p))
    fun i : Fin n ↦ ((v.leadingCoeff (e f)).rootMultiplicity (i : ℂ) : ZMod p) := ⟨_, fun _ ↦ rfl⟩
  have hl f g (hf : f ≠ 0) (hg : g ≠ 0) : l (f * g) = l f + l g := by
    ext (_ | _) <;> simp [d, v.degree_mul (f := e f) (g := e g) (by simpa) (by simpa), rootMultiplicity_mul, hf, hg]
  have T f g j r : (l f - l (f + g)) (.inl j) * (l g - l (f + g)) r =
      (l f - l (f + g)) r * (l g - l (f + g)) (.inl j) := by
    rcases lt_trichotomy (v.toSyn (v.degree (e f))) (v.toSyn (v.degree (e g))) with h | h | h
    · simp [add_comm f, d, v.degree_add_of_lt h, v.leadingCoeff_add_of_lt h]
    · have h := v.toSyn.injective h
      by_cases c : v.leadingCoeff (e f) = -v.leadingCoeff (e g)
      · simp [d, h, c, ← count_roots, mul_comm]
      · have : v.degree (e f + e g) = v.degree (e g) := v.toSyn.injective <| le_antisymm
          (by simpa [h] using v.degree_add_le (f := e f) (g := e g))
          (v.le_degree (MvPolynomial.mem_support_iff.2 fun z ↦ c (eq_neg_of_add_eq_zero_left
            (by simpa [MonomialOrder.leadingCoeff, h] using z))))
        simp [d, h, this]
    · simp [d, v.degree_add_of_lt h, v.leadingCoeff_add_of_lt h]
  choose q h using fun u : Fˣ ↦ IsLocalization.surj (nonZeroDivisors R) u.1
  have z u : (q u).2.1 ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have w u : (q u).1 ≠ 0 := fun c ↦ by simpa [c, z] using h u
  obtain ⟨H, D⟩ : ∃ H : Fˣ → Fin n ⊕ Fin n → ZMod p, ∀ u, H u = l (q u).1 - l (q u).2 := ⟨_, fun _ ↦ rfl⟩
  have k {u : Fˣ} {n d} (hd : d ≠ 0) (i : u.1 * algebraMap R F d = algebraMap R F n) :
      H u = l n - l d := by
    have : n ≠ 0 := by
      rintro rfl
      simp_all
    rw [D, sub_eq_sub_iff_add_eq_add, ← hl _ _ (w u) hd, ← hl _ _ this (z u)]
    congr 1
    apply IsFractionRing.injective R F
    simp only [map_mul, ← i, ← h]
    ring
  refine ⟨H, fun a b ↦ ?_, fun r ↦ ?_, fun j r a b c ↦ ?_⟩
  · rw [k (mul_ne_zero (z a) (z b)) (n := (q a).1 * (q b).1) (by simp only [map_mul, ← h, Units.val_mul]; ring),
      hl _ _ (z a) (z b), hl _ _ (w a) (w b), add_sub_add_comm, D, D]
  · obtain ⟨f, c, i⟩ : ∃ f, f ≠ 0 ∧ l f = Pi.single r 1 := by
      rcases r with j | j
      · refine ⟨e.symm (.X j), by simp [MvPolynomial.X_ne_zero], ?_⟩
        ext (_ | _) <;> simp [d, ← count_roots, v.degree_X, Finsupp.single_apply, Pi.single_apply, eq_comm]
      · refine ⟨e.symm (.C (.X - .C (j : ℂ))), by simpa [-MvPolynomial.C_sub, -map_sub, -map_natCast] using X_sub_C_ne_zero (j : ℂ), ?_⟩
        ext (_ | _) <;> simp [d, -MvPolynomial.C_sub, -map_sub, -map_natCast, Pi.single_apply, rootMultiplicity_X_sub_C, Fin.val_inj]
    refine ⟨.mk0 (algebraMap R F f) (by simpa), ?_⟩
    rw [k (n := f) one_ne_zero (by simp), i]
    simpa using hl 1 1
  · rw [D a, k (u := b) (z a) (n := (q a).2 - (q a).1) (by rw [map_sub, ← h, eq_sub_of_add_eq' c]; ring)]
    simpa only [add_sub_cancel] using T (q a).1 ((q a).2 - (q a).1) j r

theorem OMA.solution : type_of% @SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_ge := by
  classical
  intro m hm p hp k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have := Fact.mk hp
  obtain ⟨H, a, u, t⟩ := P (p := p) (F := MvRatFunc (Fin (n + 1)) ℂ)
    ((MvPolynomial.renameEquiv ℂ (finSuccEquiv n)).trans (MvPolynomial.optionEquivRight ℂ (Fin n))).toRingEquiv
  choose u v using u
  obtain ⟨o, c, s, i⟩ := hk (∑ j, symbol p ![u (.inr j), u (.inl j)]) (sum_mem fun _ _ ↦ symbol_mem_grade _ _ _)
  refine (L (fun t c ↦ H (s t c)) fun j r ↦ (B (H · (.inl j)) (H · r) (by simp [a]) (by simp [a]) _ s i (t j r)).symm.trans ?_).trans c
  cases r <;> simp [v, Pi.single_apply, eq_comm]
