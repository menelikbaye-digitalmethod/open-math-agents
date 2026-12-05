import OMAReductions.R_arxiv_2502_17274_R1

/-!
Real-rootedness of `negativeUnitPolynomial n` from an interlacing statement.

Write `A m = ∑ j ∈ range (m + 1), scaledPower (m - j) (j + 1)`. Then
`negativeUnitPolynomial n = A n + A (n - 1) - scaledPower n (-1)`, and the second sum in the
definition is `A (n - 1)`.

* `H1`: `A (n - 1)` has `n - 1` distinct negative real roots.
* `H2`: at increasing real roots `r 0 < ... < r (n - 2)` of `A (n - 1)`, the polynomial
  `negativeUnitPolynomial n` has the sign of `(-1) ^ (n - 1 - i)` at `r i`.

The value at `0` is `2`, so the `n` points `r 0 < ... < r (n - 2) < 0` carry alternating signs
and the intermediate value theorem gives `n - 1` distinct real roots. The polynomial has real
coefficients and degree at most `n`, so a non-real root and its conjugate would make `n + 1`
distinct roots.
-/

namespace OMA.R_arxiv_2502_17274_R1_H1_R1

open OMA.S_arxiv_2502_17274 Polynomial

private lemma conj_eval (n : ℕ) (z : ℂ) :
    (negativeUnitPolynomial n).eval ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) ((negativeUnitPolynomial n).eval z) := by
  simp only [negativeUnitPolynomial, scaledPower, eval_sub, eval_add, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X, map_sub, map_add, map_sum, map_mul, map_pow, map_div₀,
    map_natCast, map_one, map_neg]

private lemma im_eval_real (n : ℕ) (x : ℝ) :
    ((negativeUnitPolynomial n).eval (x : ℂ)).im = 0 := by
  have h := conj_eval n (x : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

private lemma negUnit_eval_zero (n : ℕ) (hn : 1 ≤ n) :
    (negativeUnitPolynomial n).eval 0 = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [negativeUnitPolynomial, scaledPower, eval_sub, eval_add, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X]
  rw [Finset.sum_eq_single_of_mem (m + 1) (Finset.self_mem_range_succ (m + 1)),
    Finset.sum_eq_single_of_mem m (Finset.self_mem_range_succ m)]
  · rw [zero_pow (Nat.succ_ne_zero m)]
    simp
    norm_num
  · intro b hb hne
    have hb' := Finset.mem_range.mp hb
    rw [zero_pow (by omega), mul_zero]
  · intro b hb hne
    have hb' := Finset.mem_range.mp hb
    rw [zero_pow (by omega), mul_zero]

private lemma negUnit_natDegree_le (n : ℕ) : (negativeUnitPolynomial n).natDegree ≤ n := by
  unfold negativeUnitPolynomial scaledPower
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · exact natDegree_C_mul_X_pow_le _ _

private lemma ivt_sign (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) (hab : a < b)
    (h : g a * g b < 0) : ∃ x : ℝ, a < x ∧ x < b ∧ g x = 0 := by
  rcases lt_or_ge (g a) 0 with ha | ha
  · have hb : 0 < g b := pos_of_mul_neg_right h ha.le
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hab.le hg.continuousOn ⟨ha, hb⟩
    exact ⟨x, hx.1, hx.2, hx0⟩
  · have hb : g b < 0 := neg_of_mul_neg_right h ha
    have ha' : 0 < g a := lt_of_le_of_ne ha (by
      intro h0
      rw [← h0, zero_mul] at h
      exact lt_irrefl _ h)
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hab.le hg.continuousOn ⟨hb, ha'⟩
    exact ⟨x, hx.1, hx.2, hx0⟩

/-- A complex polynomial of degree at most `n` that commutes with conjugation and has `n - 1`
distinct real roots has only real roots. -/
private lemma real_of_many_real_roots (p : ℂ[X]) (n : ℕ) (hp : p ≠ 0) (hdeg : p.natDegree ≤ n)
    (hconj : ∀ z : ℂ, p.eval ((starRingEnd ℂ) z) = (starRingEnd ℂ) (p.eval z))
    (x : ℕ → ℝ) (hx : ∀ i j : ℕ, i < j → j < n - 1 → x i < x j)
    (hroot : ∀ i : ℕ, i < n - 1 → p.eval (x i : ℂ) = 0)
    (z : ℂ) (hz : p.eval z = 0) : z.im = 0 := by
  by_contra him
  have hzc : p.eval ((starRingEnd ℂ) z) = 0 := by rw [hconj, hz, map_zero]
  obtain ⟨S, hScard, hSreal, hSroot⟩ : ∃ S : Finset ℂ, S.card = n - 1 ∧
      (∀ w ∈ S, w.im = 0) ∧ (∀ w ∈ S, p.eval w = 0) := by
    refine ⟨(Finset.range (n - 1)).image fun i => (x i : ℂ), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      have hi' : i < n - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hi)
      have hj' : j < n - 1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
      have hij' : x i = x j := Complex.ofReal_injective hij
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hij' (hx i j h hj').ne
      · exact h
      · exact absurd hij' (hx j i h hi').ne'
    · intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      exact Complex.ofReal_im _
    · intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      exact hroot i (Finset.mem_range.mp hi)
  have hz1 : (starRingEnd ℂ) z ∉ S := by
    intro h
    have h' := hSreal _ h
    rw [Complex.conj_im] at h'
    exact him (by linarith)
  have hz2 : z ∉ insert ((starRingEnd ℂ) z) S := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · have h' := congrArg Complex.im h
      rw [Complex.conj_im] at h'
      exact him (by linarith)
    · exact him (hSreal _ h)
  have hsub : (insert z (insert ((starRingEnd ℂ) z) S)).val ⊆ p.roots := by
    refine Multiset.subset_iff.mpr fun w hw => ?_
    rw [Finset.mem_val, Finset.mem_insert, Finset.mem_insert] at hw
    rw [mem_roots hp, IsRoot.def]
    rcases hw with rfl | rfl | hw
    · exact hz
    · exact hzc
    · exact hSroot w hw
  have hcard := card_le_degree_of_subset_roots hsub
  rw [Finset.card_insert_of_notMem hz2, Finset.card_insert_of_notMem hz1, hScard] at hcard
  omega

/-- Alternating signs at `n` increasing real points give `n - 1` distinct real roots, which
forces every root to be real. -/
private lemma real_of_alternating (p : ℂ[X]) (n : ℕ) (hp : p ≠ 0) (hdeg : p.natDegree ≤ n)
    (hconj : ∀ z : ℂ, p.eval ((starRingEnd ℂ) z) = (starRingEnd ℂ) (p.eval z))
    (s : ℕ → ℝ) (hs : ∀ i j : ℕ, i < j → j ≤ n - 1 → s i < s j)
    (hsign : ∀ i : ℕ, i ≤ n - 1 → 0 < (-1 : ℝ) ^ (n - 1 - i) * (p.eval (s i : ℂ)).re)
    (z : ℂ) (hz : p.eval z = 0) : z.im = 0 := by
  have hgc : Continuous fun t : ℝ => (p.eval (t : ℂ)).re :=
    Complex.continuous_re.comp (p.continuous.comp Complex.continuous_ofReal)
  have him : ∀ t : ℝ, (p.eval (t : ℂ)).im = 0 := by
    intro t
    have h := hconj (t : ℂ)
    rw [Complex.conj_ofReal] at h
    exact Complex.conj_eq_iff_im.mp h.symm
  have hex : ∀ i : ℕ, ∃ y : ℝ, i < n - 1 → s i < y ∧ y < s (i + 1) ∧ p.eval (y : ℂ) = 0 := by
    intro i
    by_cases hi : i < n - 1
    · have h1 := hsign i hi.le
      have h2 := hsign (i + 1) (by omega)
      have he : n - 1 - i = (n - 1 - (i + 1)) + 1 := by omega
      rw [he] at h1
      have hk : ((-1 : ℝ) ^ (n - 1 - (i + 1))) * ((-1 : ℝ) ^ (n - 1 - (i + 1))) = 1 := by
        rw [← mul_pow]
        norm_num
      have hprod : (p.eval (s i : ℂ)).re * (p.eval (s (i + 1) : ℂ)).re < 0 := by
        have h12 := mul_pos h1 h2
        have e : (-1 : ℝ) ^ (n - 1 - (i + 1) + 1) * (p.eval (s i : ℂ)).re *
            ((-1 : ℝ) ^ (n - 1 - (i + 1)) * (p.eval (s (i + 1) : ℂ)).re) =
            -(((-1 : ℝ) ^ (n - 1 - (i + 1)) * (-1 : ℝ) ^ (n - 1 - (i + 1))) *
              ((p.eval (s i : ℂ)).re * (p.eval (s (i + 1) : ℂ)).re)) := by
          ring
        rw [e, hk, one_mul] at h12
        linarith
      obtain ⟨y, hy1, hy2, hy0⟩ := ivt_sign (fun t : ℝ => (p.eval (t : ℂ)).re) hgc (s i)
        (s (i + 1)) (hs i (i + 1) (by omega) (by omega)) hprod
      refine ⟨y, fun _ => ⟨hy1, hy2, ?_⟩⟩
      apply Complex.ext
      · rw [Complex.zero_re]
        exact hy0
      · rw [Complex.zero_im]
        exact him y
    · exact ⟨0, fun h => absurd h hi⟩
  choose y hy using hex
  have hy_lt : ∀ i j : ℕ, i < j → j < n - 1 → y i < y j := by
    intro i j hij hj
    have hi : i < n - 1 := by omega
    have h1 := (hy i hi).2.1
    have h2 := (hy j hj).1
    rcases Nat.lt_or_ge (i + 1) j with h | h
    · exact h1.trans ((hs (i + 1) j h hj.le).trans h2)
    · have hij' : i + 1 = j := by omega
      rw [hij'] at h1
      exact h1.trans h2
  exact real_of_many_real_roots p n hp hdeg hconj y hy_lt (fun i hi => (hy i hi).2.2) z hz

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ r : ℕ → ℝ,
  (∀ i j : ℕ, i < j → j < n - 1 → r i < r j) ∧
  ∀ i : ℕ, i < n - 1 → r i < 0 ∧
    (∑ j ∈ Finset.range n, scaledPower (n - 1 - j) ((j : ℂ) + 1)).IsRoot (r i : ℂ)

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ → ℝ,
  (∀ i j : ℕ, i < j → j < n - 1 → r i < r j) →
  (∀ i : ℕ, i < n - 1 →
    (∑ j ∈ Finset.range n, scaledPower (n - 1 - j) ((j : ℂ) + 1)).IsRoot (r i : ℂ)) →
  ∀ i : ℕ, i < n - 1 →
    0 < (-1 : ℝ) ^ (n - 1 - i) * ((negativeUnitPolynomial n).eval (r i : ℂ)).re

theorem main : H1 → H2 → OMA.R_arxiv_2502_17274_R1.H1 := by
  intro h1 h2 n hn z hz
  obtain ⟨r, hr_lt, hr⟩ := h1 n hn
  have hsign := h2 n hn r hr_lt (fun i hi => (hr i hi).2)
  have hp0 : negativeUnitPolynomial n ≠ 0 := by
    intro h0
    have h := negUnit_eval_zero n hn
    rw [h0, Polynomial.eval_zero] at h
    norm_num at h
  have hs : ∀ i j : ℕ, i < j → j ≤ n - 1 →
      (if i < n - 1 then r i else 0) < (if j < n - 1 then r j else 0) := by
    intro i j hij hj
    have hi : i < n - 1 := by omega
    by_cases hj' : j < n - 1
    · rw [if_pos hi, if_pos hj']
      exact hr_lt i j hij hj'
    · rw [if_pos hi, if_neg hj']
      exact (hr i hi).1
  have hsg : ∀ i : ℕ, i ≤ n - 1 → 0 < (-1 : ℝ) ^ (n - 1 - i) *
      ((negativeUnitPolynomial n).eval (((if i < n - 1 then r i else 0 : ℝ)) : ℂ)).re := by
    intro i hi
    by_cases hi' : i < n - 1
    · rw [if_pos hi']
      exact hsign i hi'
    · have hi'' : n - 1 - i = 0 := by omega
      rw [if_neg hi', hi'', pow_zero, one_mul, Complex.ofReal_zero, negUnit_eval_zero n hn]
      norm_num
  exact real_of_alternating (negativeUnitPolynomial n) n hp0 (negUnit_natDegree_le n)
    (conj_eval n) (fun i => if i < n - 1 then r i else 0) hs hsg z hz

end OMA.R_arxiv_2502_17274_R1_H1_R1
