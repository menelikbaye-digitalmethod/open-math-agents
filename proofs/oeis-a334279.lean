import OMAStatements.S_oeis_a334279

/-!
# Disproof of OEIS A334279

The third conjectured identity in `OMA.S_oeis_a334279.main` claims
`P.coeff (2 * n - 1) = (a046092 (n - 1) : ℤ)` for all `n ≥ 1`, where `P` is the chromatic
polynomial of the 1-skeleton of the `n`-dimensional cross-polytope.

At `n = 2`, the graph `crossGraph 2` is the complete bipartite graph `K_{2,2} = C_4`, whose
chromatic polynomial is `P(x) = x^4 - 4 x^3 + 6 x^2 - 3 x`. Thus `P.coeff 3 = -4`, whereas
`a046092 (2 - 1) = 2 * 1 * 2 = 4`.
-/

namespace OMA.P_oeis_a334279

open Polynomial OMA.S_oeis_a334279

private noncomputable def P2 : Polynomial ℤ :=
  X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 - 3 * X

private abbrev ValidQuad (q : ℕ) :=
  {p : (Fin q × Fin q) × (Fin q × Fin q) //
    p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2}

private def coloringEquiv (q : ℕ) : (crossGraph 2).Coloring (Fin q) ≃ ValidQuad q where
  toFun c :=
    ⟨((c (0, false), c (0, true)), (c (1, false), c (1, true))),
      ⟨c.valid (show (0 : Fin 2) ≠ 1 by decide), c.valid (show (0 : Fin 2) ≠ 1 by decide),
       c.valid (show (0 : Fin 2) ≠ 1 by decide), c.valid (show (0 : Fin 2) ≠ 1 by decide)⟩⟩
  invFun p :=
    { toFun := fun
        | (0, false) => p.1.1.1
        | (0, true) => p.1.1.2
        | (1, false) => p.1.2.1
        | (1, true) => p.1.2.2
      map_rel' := by
        intro u v huv
        rcases u with ⟨i, bi⟩
        rcases v with ⟨j, bj⟩
        fin_cases i <;> fin_cases j <;> cases bi <;> cases bj
        all_goals
          first
          | exact absurd rfl huv
          | exact p.2.1
          | exact p.2.2.1
          | exact p.2.2.2.1
          | exact p.2.2.2.2
          | exact p.2.1.symm
          | exact p.2.2.1.symm
          | exact p.2.2.2.1.symm
          | exact p.2.2.2.2.symm }
  left_inv c := by
    ext ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl
  right_inv p := by
    rcases p with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hp⟩
    rfl

private lemma card_validQuad (q : ℕ) :
    (Fintype.card (ValidQuad q) : ℤ) = (q : ℤ) ^ 4 - 4 * (q : ℤ) ^ 3 + 6 * (q : ℤ) ^ 2 - 3 * (q : ℤ) := by
  have hcard : Fintype.card (ValidQuad q) =
      ∑ ab : Fin q × Fin q, (((Finset.univ : Finset (Fin q)).erase ab.1).erase ab.2).card ^ 2 := by
    rw [Fintype.card_subtype]
    have hfilt :
        Finset.univ.filter (fun p : (Fin q × Fin q) × (Fin q × Fin q) =>
          p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2) =
        (Finset.univ.sigma (fun ab : Fin q × Fin q =>
          (((Finset.univ : Finset (Fin q)).erase ab.1).erase ab.2) ×ˢ
            (((Finset.univ : Finset (Fin q)).erase ab.1).erase ab.2))).map
          ⟨fun x => (x.1, x.2), fun x y h => by
            cases x; cases y; cases h; rfl⟩ := by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_map,
        Finset.mem_sigma, Finset.mem_product, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨(a, b), (c, d)⟩, ⟨⟨h3.symm, h1.symm⟩, ⟨h4.symm, h2.symm⟩⟩, rfl⟩
      · rintro ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, ⟨⟨h3, h1⟩, ⟨h4, h2⟩⟩, heq⟩
        cases heq
        exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
    rw [hfilt, Finset.card_map, Finset.card_sigma]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Finset.card_product, sq]
  rw [hcard]
  have hterm : ∀ ab : Fin q × Fin q,
      (((Finset.univ : Finset (Fin q)).erase ab.1).erase ab.2).card =
        if ab.1 = ab.2 then q - 1 else q - 2 := by
    intro ⟨a, b⟩
    dsimp only
    split_ifs with h
    · subst h
      rw [Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    · have hb : b ∈ (Finset.univ : Finset (Fin q)).erase a :=
        Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
  have hsum :
      (∑ ab : Fin q × Fin q, (((Finset.univ : Finset (Fin q)).erase ab.1).erase ab.2).card ^ 2) =
        q * (q - 1) ^ 2 + (q * q - q) * (q - 2) ^ 2 := by
    simp only [hterm]
    have hsplit :
        (∑ ab : Fin q × Fin q, (if ab.1 = ab.2 then q - 1 else q - 2) ^ 2) =
          (∑ ab : Fin q × Fin q, if ab.1 = ab.2 then (q - 1) ^ 2 else 0) +
          (∑ ab : Fin q × Fin q, if ab.1 = ab.2 then 0 else (q - 2) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ab _ => ?_
      split_ifs <;> simp
    rw [hsplit]
    have hdiag : (∑ ab : Fin q × Fin q, if ab.1 = ab.2 then (q - 1) ^ 2 else 0) =
        q * (q - 1) ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp
    have hoff : (∑ ab : Fin q × Fin q, if ab.1 = ab.2 then 0 else (q - 2) ^ 2) =
        (q * q - q) * (q - 2) ^ 2 := by
      rw [← Finset.sum_filter_not_add_sum_filter (s := (Finset.univ : Finset (Fin q × Fin q)))
        (p := fun ab => ab.1 = ab.2)]
      have h1 : (∑ ab ∈ Finset.univ.filter (fun ab : Fin q × Fin q => ab.1 = ab.2),
          if ab.1 = ab.2 then 0 else (q - 2) ^ 2) = 0 :=
        Finset.sum_eq_zero fun ab hab => by simp [(Finset.mem_filter.mp hab).2]
      have h2 : (∑ ab ∈ Finset.univ.filter (fun ab : Fin q × Fin q => ¬ ab.1 = ab.2),
          if ab.1 = ab.2 then 0 else (q - 2) ^ 2) =
          (Finset.univ.filter (fun ab : Fin q × Fin q => ¬ ab.1 = ab.2)).card * (q - 2) ^ 2 := by
        rw [Finset.sum_congr rfl fun ab hab => if_neg (Finset.mem_filter.mp hab).2,
          Finset.sum_const, smul_eq_mul]
      have hcf : (Finset.univ.filter (fun ab : Fin q × Fin q => ab.1 = ab.2)).card = q := by
        have hbij : Finset.univ.filter (fun ab : Fin q × Fin q => ab.1 = ab.2) =
            Finset.univ.image (fun x : Fin q => (x, x)) := by
          ext ⟨a, b⟩
          simp [eq_comm]
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_univ, Fintype.card_fin]
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin q × Fin q))) (p := fun ab => ab.1 = ab.2)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hcf] at htot
      rw [h1, h2, add_zero]
      congr 1
      omega
    rw [hdiag, hoff]
  rw [hsum]
  rcases q with _ | _ | q
  · norm_num
  · norm_num
  · have hq1 : 1 ≤ q + 2 := by omega
    have hq2 : 2 ≤ q + 2 := by omega
    have hqq : q + 2 ≤ (q + 2) * (q + 2) := Nat.le_mul_self _
    push_cast [Nat.cast_sub hq1, Nat.cast_sub hq2, Nat.cast_sub hqq]
    ring

private lemma isChromatic_P2 : IsChromatic 2 P2 := by
  intro q
  rw [Nat.card_congr (coloringEquiv q), Nat.card_eq_fintype_card, card_validQuad]
  simp [P2]

private lemma P2_coeff_three : P2.coeff 3 = -4 := by
  unfold P2
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

end OMA.P_oeis_a334279

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334279.main) := by
  intro h
  have h2 := (h 2 (by omega) OMA.P_oeis_a334279.P2 OMA.P_oeis_a334279.isChromatic_P2).2.2
  rw [show 2 * 2 - 1 = 3 by omega, show 2 - 1 = 1 by omega,
    OMA.P_oeis_a334279.P2_coeff_three] at h2
  norm_num [OMA.S_oeis_a334279.a046092] at h2
