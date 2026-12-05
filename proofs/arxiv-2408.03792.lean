import OMAStatements.S_arxiv_2408_03792

-- Lemma 5.2 and Theorem 5.3 (3) of arXiv:2408.03792. The coefficient of x1^k x2^l in
-- (x2+1)^m1 (x1+x2+1)^m2 is C(m2,k) C(m1+m2-k,l); log-concavity in x2 is log-concavity of a row
-- of Pascal's triangle, and in x1 it is that combined with Lemma 5.2.

open MvPolynomial

theorem OMA.aux52 (p l : ℕ) : p.choose l * (p + 2).choose l ≤ (p + 1).choose l ^ 2 := by
  rcases Nat.lt_or_ge p l with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  have h1 : p.choose l * (p + 1) = (p + 1).choose l * (p + 1 - l) := Nat.choose_mul_succ_eq p l
  have h2 : (p + 1).choose l * (p + 2) = (p + 2).choose l * (p + 2 - l) :=
    Nat.choose_mul_succ_eq (p + 1) l
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  have e1 : l + c + 1 - l = c + 1 := by omega
  have e2 : l + c + 2 - l = c + 2 := by omega
  rw [e1] at h1
  rw [e2] at h2
  have hpos : 0 < (l + c + 1) * (c + 2) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (l + c).choose l * (l + c + 2).choose l * ((l + c + 1) * (c + 2))
      = ((l + c).choose l * (l + c + 1)) * ((l + c + 2).choose l * (c + 2)) := by ring
    _ = ((l + c + 1).choose l * (c + 1)) * ((l + c + 1).choose l * (l + c + 2)) := by
        rw [h1, h2]
    _ = (l + c + 1).choose l ^ 2 * ((c + 1) * (l + c + 2)) := by ring
    _ ≤ (l + c + 1).choose l ^ 2 * ((l + c + 1) * (c + 2)) :=
        Nat.mul_le_mul_left _ (by nlinarith)

theorem OMA.auxRow (n l : ℕ) : n.choose l * n.choose (l + 2) ≤ n.choose (l + 1) ^ 2 := by
  rcases Nat.lt_or_ge n (l + 2) with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  have h1 : n.choose (l + 1) * (l + 1) = n.choose l * (n - l) := Nat.choose_succ_right_eq n l
  have h2 : n.choose (l + 1 + 1) * (l + 1 + 1) = n.choose (l + 1) * (n - (l + 1)) :=
    Nat.choose_succ_right_eq n (l + 1)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  have e1 : l + 2 + c - l = c + 2 := by omega
  have e2 : l + 2 + c - (l + 1) = c + 1 := by omega
  rw [e1] at h1
  rw [e2] at h2
  have hpos : 0 < (c + 2) * (l + 2) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (l + 2 + c).choose l * (l + 2 + c).choose (l + 2) * ((c + 2) * (l + 2))
      = ((l + 2 + c).choose l * (c + 2)) * ((l + 2 + c).choose (l + 1 + 1) * (l + 1 + 1)) := by
        ring
    _ = ((l + 2 + c).choose (l + 1) * (l + 1)) * ((l + 2 + c).choose (l + 1) * (c + 1)) := by
        rw [← h1, h2]
    _ = (l + 2 + c).choose (l + 1) ^ 2 * ((l + 1) * (c + 1)) := by ring
    _ ≤ (l + 2 + c).choose (l + 1) ^ 2 * ((c + 2) * (l + 2)) :=
        Nat.mul_le_mul_left _ (by nlinarith)

theorem OMA.auxExpand (m₁ m₂ : ℕ) :
    ((X 1 + 1) ^ m₁ * (X 0 + X 1 + 1) ^ m₂ : MvPolynomial (Fin 2) ℝ) =
      ∑ i ∈ Finset.range (m₂ + 1), ∑ j ∈ Finset.range (m₁ + m₂ - i + 1),
        monomial (Finsupp.single 0 i + Finsupp.single 1 j)
          ((m₂.choose i : ℝ) * ((m₁ + m₂ - i).choose j : ℝ)) := by
  rw [add_assoc, add_pow (X 0) (X 1 + 1) m₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : (X 1 + 1 : MvPolynomial (Fin 2) ℝ) ^ m₁ * (X 0 ^ i * (X 1 + 1) ^ (m₂ - i) * (m₂.choose i : MvPolynomial (Fin 2) ℝ))
      = X 0 ^ i * (m₂.choose i : MvPolynomial (Fin 2) ℝ) * (X 1 + 1) ^ (m₁ + m₂ - i) := by
    have : m₁ + m₂ - i = m₁ + (m₂ - i) := by omega
    rw [this, pow_add]
    ring
  rw [e, add_pow (X 1) 1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, X_pow_eq_monomial, X_pow_eq_monomial, ← C_eq_coe_nat, ← C_eq_coe_nat,
    C_apply, C_apply, monomial_mul, monomial_mul, monomial_mul]
  simp

theorem OMA.auxCoeff (m₁ m₂ : ℕ) (d : Fin 2 →₀ ℕ) :
    ((X 1 + 1) ^ m₁ * (X 0 + X 1 + 1) ^ m₂ : MvPolynomial (Fin 2) ℝ).coeff d =
      (m₂.choose (d 0) : ℝ) * ((m₁ + m₂ - d 0).choose (d 1) : ℝ) := by
  have key : ∀ i j : ℕ, (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j = d) ↔
      (i = d 0 ∧ j = d 1) := by
    intro i j
    constructor
    · intro h
      rw [← h]
      simp
    · rintro ⟨rfl, rfl⟩
      ext a
      fin_cases a <;> simp
  rw [OMA.auxExpand, coeff_sum]
  simp_rw [coeff_sum, coeff_monomial, key, ite_and]
  rw [Finset.sum_eq_single (d 0)]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single (d 1)]
    · simp only [↓reduceIte]
    · intro b _ hb
      rw [if_neg hb]
    · intro h
      simp only [↓reduceIte]
      have : m₁ + m₂ - d 0 < d 1 := by
        by_contra hc
        exact h (Finset.mem_range.mpr (by omega))
      simp [Nat.choose_eq_zero_of_lt this]
  · intro b _ hb
    simp [hb]
  · intro h
    have : m₂ < d 0 := by
      by_contra hc
      exact h (Finset.mem_range.mpr (by omega))
    simp [Nat.choose_eq_zero_of_lt this]

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_03792.main := by
  refine ⟨?_, ?_⟩
  · intro n k hk
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    exact OMA.aux52 p k
  intro m₁ m₂
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := OMA.auxCoeff m₁ m₂ 0
    rw [h] at h0
    simp at h0
  · intro d
    rw [OMA.auxCoeff]
    positivity
  · intro j d
    rw [OMA.auxCoeff, OMA.auxCoeff, OMA.auxCoeff]
    fin_cases j
    · have e0 : (d + Finsupp.single (0 : Fin 2) (2 : ℕ) : Fin 2 →₀ ℕ) 0 = d 0 + 2 := by simp
      have e1 : (d + Finsupp.single (0 : Fin 2) (2 : ℕ) : Fin 2 →₀ ℕ) 1 = d 1 := by simp
      have f0 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) 0 = d 0 + 1 := by simp
      have f1 : (d + Finsupp.single (0 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) 1 = d 1 := by simp
      simp only [Fin.zero_eta, e0, e1, f0, f1]
      have hN : m₂.choose (d 0) * (m₁ + m₂ - d 0).choose (d 1) *
          (m₂.choose (d 0 + 2) * (m₁ + m₂ - (d 0 + 2)).choose (d 1)) ≤
          (m₂.choose (d 0 + 1) * (m₁ + m₂ - (d 0 + 1)).choose (d 1)) ^ 2 := by
        rcases Nat.lt_or_ge m₂ (d 0 + 2) with h | h
        · simp [Nat.choose_eq_zero_of_lt h]
        obtain ⟨p, hp⟩ : ∃ p, m₁ + m₂ - (d 0 + 2) = p := ⟨_, rfl⟩
        have hp1 : m₁ + m₂ - (d 0 + 1) = p + 1 := by omega
        have hp2 : m₁ + m₂ - d 0 = p + 2 := by omega
        rw [hp, hp1, hp2]
        calc m₂.choose (d 0) * (p + 2).choose (d 1) * (m₂.choose (d 0 + 2) * p.choose (d 1))
            = (m₂.choose (d 0) * m₂.choose (d 0 + 2)) *
                (p.choose (d 1) * (p + 2).choose (d 1)) := by ring
          _ ≤ m₂.choose (d 0 + 1) ^ 2 * (p + 1).choose (d 1) ^ 2 :=
              Nat.mul_le_mul (OMA.auxRow m₂ (d 0)) (OMA.aux52 p (d 1))
          _ = (m₂.choose (d 0 + 1) * (p + 1).choose (d 1)) ^ 2 := by ring
      exact_mod_cast hN
    · have e0 : (d + Finsupp.single (1 : Fin 2) (2 : ℕ) : Fin 2 →₀ ℕ) 0 = d 0 := by simp
      have e1 : (d + Finsupp.single (1 : Fin 2) (2 : ℕ) : Fin 2 →₀ ℕ) 1 = d 1 + 2 := by simp
      have f0 : (d + Finsupp.single (1 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) 0 = d 0 := by simp
      have f1 : (d + Finsupp.single (1 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) 1 = d 1 + 1 := by simp
      simp only [Fin.mk_one, e0, e1, f0, f1]
      have hN : m₂.choose (d 0) * (m₁ + m₂ - d 0).choose (d 1) *
          (m₂.choose (d 0) * (m₁ + m₂ - d 0).choose (d 1 + 2)) ≤
          (m₂.choose (d 0) * (m₁ + m₂ - d 0).choose (d 1 + 1)) ^ 2 := by
        calc m₂.choose (d 0) * (m₁ + m₂ - d 0).choose (d 1) *
              (m₂.choose (d 0) * (m₁ + m₂ - d 0).choose (d 1 + 2))
            = m₂.choose (d 0) ^ 2 *
                ((m₁ + m₂ - d 0).choose (d 1) * (m₁ + m₂ - d 0).choose (d 1 + 2)) := by ring
          _ ≤ m₂.choose (d 0) ^ 2 * (m₁ + m₂ - d 0).choose (d 1 + 1) ^ 2 :=
              Nat.mul_le_mul_left _ (OMA.auxRow _ _)
          _ = (m₂.choose (d 0) * (m₁ + m₂ - d 0).choose (d 1 + 1)) ^ 2 := by ring
      exact_mod_cast hN
