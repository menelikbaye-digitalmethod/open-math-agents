import OMAStatements.S_mo_434631

open OMA.S_mo_434631 Polynomial

private lemma encode_continuous (n : ℕ) : Continuous (encode n) := by
  have hc (k : ℕ) : Continuous (fun v : Fin (n + 1) → ℝ => (ofFn (n + 1) v).coeff k) := by
    by_cases hk : k < n + 1
    · simp only [ofFn_coeff_eq_val_of_lt _ hk]
      exact continuous_apply (⟨k, hk⟩ : Fin (n + 1))
    · simp only [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_lt hk)]
      exact continuous_const
  apply continuous_pi
  intro k
  simp only [encode, pow_two, coeff_mul]
  exact continuous_finsetSum _ fun p _ => (hc p.1).mul (hc p.2)

private lemma encode_eq (n : ℕ) (v w : Fin (n + 1) → ℝ) :
    encode n v = encode n w ↔ v = w ∨ v = -w := by
  constructor
  · intro he
    have hp (u : Fin (n + 1) → ℝ) : ((ofFn (n + 1) u) ^ 2).natDegree ≤ 2 * n :=
      natDegree_pow_le_of_le 2 (Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) u))
    have he' : (ofFn (n + 1) v)^2 = (ofFn (n + 1) w)^2 := by
      ext k
      by_cases hk : k < 2 * n + 1
      · exact congrFun he ⟨k, hk⟩
      · rw [coeff_eq_zero_of_natDegree_lt ((hp v).trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt ((hp w).trans_lt (by omega))]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with h | h
    · exact Or.inl (injective_ofFn _ h)
    · exact Or.inr (injective_ofFn _ (by simpa only [map_neg] using h))
  · rintro (h | h)
    · exact congrArg (encode n) h
    · have hs : (ofFn (n + 1) v)^2 = (ofFn (n + 1) w)^2 := by
        rw [h, map_neg, neg_sq]
      exact funext fun k => congrArg (fun p : ℝ[X] => p.coeff k.val) hs

private lemma unitSphere_compact (n : ℕ) : IsCompact (unitSphere n) := by
  have hc : Continuous (fun v : Fin (n + 1) → ℝ => ∑ i, (v i)^2) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi (fun _ : Fin (n + 1) => isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    (isClosed_singleton.preimage hc) ?_
  intro v hv i _
  have hsum : ∑ j, (v j)^2 = 1 := hv
  have hi : (v i)^2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  have hi' : (v i)^2 ≤ (1 : ℝ)^2 := by simpa only [one_pow] using hi
  exact abs_le.mp (by simpa only [abs_one] using sq_le_sq.mp hi')

theorem OMA.solution : type_of% @OMA.S_mo_434631.main := by
  intro n
  refine ⟨encode_continuous n, encode_eq n, ?_⟩
  let g (v : unitSphere n) := encode n v.val
  have hg (a b : unitSphere n) (hr : (antipodal n).r a b) : g a = g b :=
    (encode_eq n _ _).2 hr
  let f : RealProjective n → (Fin (2 * n + 1) → ℝ) := Quotient.lift g hg
  have hf : Continuous f :=
    (Continuous.comp (encode_continuous n) continuous_subtype_val).quotient_lift hg
  have hfi : Function.Injective f := by
    intro a b
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        intro hab
        exact Quotient.sound ((encode_eq n _ _).1 hab)
  have : CompactSpace (unitSphere n) := isCompact_iff_compactSpace.mp (unitSphere_compact n)
  exact ⟨f, (hf.isClosedEmbedding hfi).isEmbedding, fun _ => rfl⟩
