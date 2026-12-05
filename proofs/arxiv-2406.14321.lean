import OMAStatements.S_arxiv_2406_14321
import Mathlib

-- Proposition 4.4, Corollary 4.5, Lemma 4.6 and Corollary 4.7 of arXiv:2406.14321.
-- Prop 4.4 is proved by a double induction from the Tartaglia recursion; Lemma 4.6 by showing
-- that the generating series of [Gr(j, j + d)] and of the signed [Gr(i, d + 1)] X^C(i,2) are
-- inverse power series. The two corollaries follow by evaluating at X = 1.

namespace OMA.Proof_arxiv_2406_14321

open OMA.S_arxiv_2406_14321 Polynomial

theorem gr_zero (n : ℕ) : gr 0 n = 1 := by
  cases n <;> rfl

theorem gr_succ_zero (i : ℕ) : gr (i + 1) 0 = 0 := rfl

theorem gr_succ_succ (i n : ℕ) :
    gr (i + 1) (n + 1) = gr i n + X ^ (i + 1) * gr (i + 1) n := rfl

theorem gr_of_lt : ∀ (n i : ℕ), n < i → gr i n = 0 := by
  intro n
  induction n with
  | zero =>
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rfl
  | succ n ih =>
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [gr_succ_succ, ih j (by omega), ih (j + 1) (by omega)]
    simp

theorem gr_self : ∀ n : ℕ, gr n n = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [gr_succ_succ, ih, gr_of_lt n (n + 1) (by omega)]; simp

theorem gr_tart : ∀ (n i : ℕ), gr (i + 1) (n + 1) = gr (i + 1) n + X ^ (n - i) * gr i n := by
  intro n
  induction n with
  | zero =>
    intro i
    rw [gr_succ_succ, gr_succ_zero]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp
    · rw [gr_of_lt 0 i hi]; simp
  | succ n ih =>
    intro i
    cases i with
    | zero =>
      have a := ih 0
      have c := gr_succ_succ 0 n
      rw [gr_succ_succ 0 (n + 1)]
      simp only [gr_zero, Nat.sub_zero] at a c ⊢
      linear_combination X * a - c
    | succ j =>
      have a := ih j
      have b := ih (j + 1)
      have c := gr_succ_succ j n
      have d := gr_succ_succ (j + 1) n
      rw [gr_succ_succ (j + 1) (n + 1)]
      by_cases hj : j + 1 ≤ n
      · have e1 : n - j = (n - (j + 1)) + 1 := by omega
        have e2 : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
        rw [e1] at a
        rw [e2]
        linear_combination a + X ^ (j + 1 + 1) * b - d - X ^ (n - (j + 1) + 1) * c
      · have hB := gr_of_lt n (j + 1) (by omega)
        have e1 : n - j = 0 := by omega
        have e2 : n + 1 - (j + 1) = 0 := by omega
        have e3 : n - (j + 1) = 0 := by omega
        rw [e1] at a
        rw [e3] at b
        rw [e2]
        linear_combination a + X ^ (j + 1 + 1) * b - d - c +
          (X ^ (j + 1 + 1) - X ^ (j + 1)) * hB

theorem eval_gr : ∀ (n i : ℕ), (gr i n).eval 1 = (n.choose i : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro i
    cases i with
    | zero => simp [gr_zero]
    | succ j => simp [gr_succ_zero]
  | succ n ih =>
    intro i
    cases i with
    | zero => simp [gr_zero]
    | succ j =>
      rw [gr_succ_succ, Nat.choose_succ_succ]
      simp [ih]

theorem hockey0 (γ : ℕ) : ∀ α : ℕ,
    ∑ k ∈ Finset.range (α + 1), gr γ (γ + α - k) * X ^ (k * (γ + 1)) =
      gr (γ + 1) (γ + 1 + α) := by
  intro α
  induction α with
  | zero => simp [gr_self]
  | succ α ih =>
    rw [Finset.sum_range_succ']
    have e : ∀ k ∈ Finset.range (α + 1),
        gr γ (γ + (α + 1) - (k + 1)) * X ^ ((k + 1) * (γ + 1)) =
          X ^ (γ + 1) * (gr γ (γ + α - k) * X ^ (k * (γ + 1))) := by
      intro k _
      have : γ + (α + 1) - (k + 1) = γ + α - k := by omega
      rw [this]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ih]
    have e3 : γ + 1 + (α + 1) = (γ + 1 + α) + 1 := by omega
    have e4 : γ + (α + 1) - 0 = γ + 1 + α := by omega
    rw [e3, gr_succ_succ, e4]
    ring

theorem hockey (γ : ℕ) : ∀ m α : ℕ,
    ∑ k ∈ Finset.range (α + 1), gr γ (γ + α - k) * gr m (m + k) * X ^ (k * (γ + 1)) =
      gr (γ + m + 1) (γ + m + 1 + α) := by
  intro m
  induction m with
  | zero =>
    intro α
    rw [← hockey0 γ α]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gr_zero]; ring
  | succ m ihm =>
    intro α
    induction α with
    | zero => simp [gr_self]
    | succ α ih =>
      have h1 := ihm (α + 1)
      rw [Finset.sum_range_succ'] at h1 ⊢
      have e : ∀ k ∈ Finset.range (α + 1),
          gr γ (γ + (α + 1) - (k + 1)) * gr (m + 1) (m + 1 + (k + 1)) *
              X ^ ((k + 1) * (γ + 1)) =
            gr γ (γ + (α + 1) - (k + 1)) * gr m (m + (k + 1)) * X ^ ((k + 1) * (γ + 1)) +
            X ^ (γ + m + 1 + 1) *
              (gr γ (γ + α - k) * gr (m + 1) (m + 1 + k) * X ^ (k * (γ + 1))) := by
        intro k _
        have e1 : γ + (α + 1) - (k + 1) = γ + α - k := by omega
        have e2 : m + 1 + (k + 1) = (m + 1 + k) + 1 := by omega
        have e5 : m + (k + 1) = m + 1 + k := by omega
        rw [e1, e2, gr_succ_succ, e5]
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
      have e6 : gr (m + 1) (m + 1 + 0) = 1 := by simpa using gr_self (m + 1)
      have e7 : gr m (m + 0) = 1 := by simpa using gr_self m
      rw [e6]
      rw [e7] at h1
      have e8 : γ + (m + 1) + 1 + (α + 1) = (γ + (m + 1) + 1 + α) + 1 := by omega
      rw [e8, gr_succ_succ]
      have e9 : γ + (m + 1) + 1 + α = γ + m + 1 + (α + 1) := by omega
      have e10 : γ + (m + 1) = γ + m + 1 := by omega
      rw [e9, e10, ← h1]
      ring

/-- Generating series of `[Gr(j, j + d)]`. -/
noncomputable def Hs (d : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun j => gr j (j + d)

/-- Generating series of `(-1)^i [Gr(i, d)] X^C(i,2)`. -/
noncomputable def Es (d : ℕ) : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun i => (-1) ^ i * gr i d * X ^ (i.choose 2)

theorem Hs_rec (d : ℕ) :
    Hs (d + 1) * (1 - PowerSeries.C (X ^ (d + 1) : Polynomial ℤ) * PowerSeries.X) = Hs d := by
  ext j
  cases j with
  | zero => simp [Hs, gr_zero]
  | succ j =>
    rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_succ_mul_X, mul_comm,
      PowerSeries.coeff_C_mul]
    simp only [Hs, PowerSeries.coeff_mk]
    have e1 : j + 1 + (d + 1) = (j + d + 1) + 1 := by omega
    have e2 : j + 1 + d = j + d + 1 := by omega
    have e3 : j + (d + 1) = j + d + 1 := by omega
    rw [e1, gr_tart, e2, e3]
    have e4 : j + d + 1 - j = d + 1 := by omega
    rw [e4]
    ring_nf

theorem Es_rec (d : ℕ) :
    Es (d + 1) = Es d * (1 - PowerSeries.C (X ^ d : Polynomial ℤ) * PowerSeries.X) := by
  ext i
  cases i with
  | zero => simp [Es, gr_zero]
  | succ i =>
    rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_succ_mul_X, mul_comm (Es d),
      PowerSeries.coeff_C_mul]
    simp only [Es, PowerSeries.coeff_mk]
    rw [gr_tart]
    have ec : (i + 1).choose 2 = i.choose 2 + i := by
      rw [Nat.choose_succ_succ]; simp; ring
    rw [ec]
    by_cases hi : i ≤ d
    · have e1 : X ^ d = (X ^ (d - i) * X ^ i : Polynomial ℤ) := by
        rw [← pow_add]; congr 1; omega
      rw [e1]
      ring_nf
    · rw [gr_of_lt d i (by omega), gr_of_lt d (i + 1) (by omega)]
      ring_nf

theorem Es_zero : Es 0 = 1 := by
  ext i
  cases i with
  | zero => simp [Es, gr_zero]
  | succ i => simp [Es, gr_succ_zero]

theorem HE : ∀ d : ℕ, Hs d * Es (d + 1) = 1 := by
  intro d
  induction d with
  | zero =>
    rw [Es_rec, Es_zero, one_mul]
    ext j
    cases j with
    | zero => simp [Hs, gr_zero]
    | succ j =>
      rw [mul_sub, mul_one, ← mul_assoc, map_sub, PowerSeries.coeff_succ_mul_X, mul_comm,
        PowerSeries.coeff_C_mul]
      simp [Hs, gr_self]
  | succ d ih =>
    rw [Es_rec (d + 1), mul_comm (Es (d + 1)), ← mul_assoc, Hs_rec, ih]

theorem Q (d k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1),
      gr j (j + d) * ((-1) ^ (k - j) * gr (k - j) (d + 1) * X ^ ((k - j).choose 2)) = 0 := by
  have h := congrArg (PowerSeries.coeff k) (HE d)
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (Hs d) * PowerSeries.coeff j (Es (d + 1))) k] at h
  simp only [Hs, Es, PowerSeries.coeff_mk] at h
  rw [h, PowerSeries.coeff_one, if_neg (by omega)]

theorem two_choose (n : ℕ) : (2 : ℤ) * (n.choose 2 : ℕ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    simp only [Nat.choose_one_right]
    linarith

end OMA.Proof_arxiv_2406_14321

open OMA.S_arxiv_2406_14321 OMA.Proof_arxiv_2406_14321 Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_14321.main := by
  have P44 : ∀ α γ g : ℕ, γ ≤ g →
      gr (g + 1) (g + 1 + α) =
        ∑ k ∈ Finset.range (α + 1),
          gr γ (γ + α - k) * gr (g - γ) (g - γ + k) * X ^ (k * (γ + 1)) := by
    intro α γ g h
    rw [hockey γ (g - γ) α]
    have : γ + (g - γ) = g := by omega
    rw [this]
  refine ⟨P44, ?_, ?_, ?_⟩
  · intro α γ g h
    have h1 := congrArg (Polynomial.eval 1) (P44 α γ g h)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, eval_gr, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one] at h1
    have h2 : ((g + 1 + α).choose (g + 1) : ℤ) =
        ((∑ k ∈ Finset.range (α + 1),
          (g - γ + k).choose (g - γ) * (γ + α - k).choose γ : ℕ) : ℤ) := by
      rw [h1]
      push_cast
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    exact_mod_cast h2
  · intro d k hd hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have h := congrArg Polynomial.toLaurent (Q d k hk)
    rw [map_sum, map_zero] at h
    have key : ∀ j ∈ Finset.range (k + 1),
        (-1 : LaurentPolynomial ℤ) ^ j * Polynomial.toLaurent (gr j (j + (d + 1) - 1)) *
          Polynomial.toLaurent (gr (k - j) (d + 1)) *
          LaurentPolynomial.T (((j.choose 2 : ℕ) : ℤ) - (j : ℤ) * ((k : ℤ) - 1)) =
        ((-1) ^ k * LaurentPolynomial.T (-((k.choose 2 : ℕ) : ℤ))) *
          Polynomial.toLaurent
            (gr j (j + d) * ((-1) ^ (k - j) * gr (k - j) (d + 1) * X ^ ((k - j).choose 2))) := by
      intro j hj
      have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
      have es : (-1 : LaurentPolynomial ℤ) ^ j = (-1) ^ k * (-1) ^ (k - j) := by
        rw [← pow_add]
        have : k + (k - j) = j + 2 * (k - j) := by omega
        rw [this, pow_add, pow_mul]; simp
      have ee : ((j.choose 2 : ℕ) : ℤ) - (j : ℤ) * ((k : ℤ) - 1) =
          -((k.choose 2 : ℕ) : ℤ) + (((k - j).choose 2 : ℕ) : ℤ) := by
        have a := two_choose j
        have b := two_choose k
        have c := two_choose (k - j)
        rw [Nat.cast_sub hjk] at c
        nlinarith
      have e0 : j + (d + 1) - 1 = j + d := by omega
      rw [ee, LaurentPolynomial.T_add, es, e0, map_mul, map_mul, map_mul, map_pow, map_neg,
        map_one, Polynomial.toLaurent_X_pow]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, h, mul_zero]
  · intro d k hk hkd
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have h := congrArg (Polynomial.eval 1) (Q d k hk)
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, eval_gr, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_zero] at h
    have key : ∀ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ j * ((j + (d + 1) - 1).choose j : ℤ) * ((d + 1).choose (k - j) : ℤ) =
        (-1) ^ k * (((j + d).choose j : ℤ) *
          ((-1) ^ (k - j) * ((d + 1).choose (k - j) : ℤ))) := by
      intro j hj
      have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
      have es : (-1 : ℤ) ^ j = (-1) ^ k * (-1) ^ (k - j) := by
        rw [← pow_add]
        have : k + (k - j) = j + 2 * (k - j) := by omega
        rw [this, pow_add, pow_mul]; simp
      have e0 : j + (d + 1) - 1 = j + d := by omega
      rw [es, e0]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, h, mul_zero]
