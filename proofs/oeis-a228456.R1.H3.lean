import OMAReductions.R_oeis_a228456_R1

-- Proof of oeis-a228456.R1.H3:
-- Every Hankel determinant a(4m+1) of A086618 satisfies a(4m+1) % 8 = 3.
-- Method: Forward Pascal transform H(b) = L * H(c) * L^T, parity decomposition
-- c(m) = C_m + 2 * g(m), Ballot Cholesky factorization H(C) = B * B^T,
-- explicit 1st column of B^{-1} via T^2 w = 0, and det(I + 2X) ≡ 1 + 2 tr(X) (mod 4).

namespace OeisA228456H3

open Finset Matrix BigOperators

private def c_seq (m : ℕ) : ℤ :=
  ∑ j ∈ range (m + 1), ((m.choose j * j.choose (m - j) * catalan j : ℕ) : ℤ)

private def g_seq (m : ℕ) : ℤ :=
  ∑ r ∈ Icc 1 m, ((m.choose (2 * r) * (2 * r - 1).choose (r - 1) * catalan (m - r) : ℕ) : ℤ)

private lemma choose_two_mul_self (r : ℕ) (hr : 1 ≤ r) :
    (2 * r).choose r = 2 * (2 * r - 1).choose (r - 1) := by
  cases r with
  | zero => omega
  | succ k =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.choose_succ_succ]
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
      have heq : 2 * k + 1 - k = k + 1 := by omega
      rw [heq] at this
      exact this
    rw [hsym]
    have h2 : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
    have h3 : k + 1 - 1 = k := by omega
    rw [h2, h3]
    omega

private lemma choose_mul_choose_eq (m r : ℕ) (hr : r ≤ m) :
    m.choose (m - r) * (m - r).choose r = m.choose (2 * r) * (2 * r).choose r := by
  by_cases h2r : 2 * r ≤ m
  · have hf1 : m.choose (m - r) * (m - r).choose r * (r.factorial * r.factorial * (m - 2 * r).factorial) =
        m.factorial := by
      have hA : m.choose (m - r) * ((m - r).factorial * r.factorial) = m.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show m - r ≤ m by omega)
        have heq : m - (m - r) = r := by omega
        rw [heq] at this
        linarith
      have hB : (m - r).choose r * (r.factorial * (m - 2 * r).factorial) = (m - r).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show r ≤ m - r by omega)
        have heq : m - r - r = m - 2 * r := by omega
        rw [heq] at this
        linarith
      calc m.choose (m - r) * (m - r).choose r * (r.factorial * r.factorial * (m - 2 * r).factorial)
          = m.choose (m - r) * ((m - r).choose r * (r.factorial * (m - 2 * r).factorial) * r.factorial) := by ring
        _ = m.choose (m - r) * ((m - r).factorial * r.factorial) := by rw [hB]
        _ = m.factorial := hA
    have hf2 : m.choose (2 * r) * (2 * r).choose r * (r.factorial * r.factorial * (m - 2 * r).factorial) =
        m.factorial := by
      have hA : m.choose (2 * r) * ((2 * r).factorial * (m - 2 * r).factorial) = m.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial h2r
        linarith
      have hB : (2 * r).choose r * (r.factorial * r.factorial) = (2 * r).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
        have heq : 2 * r - r = r := by omega
        rw [heq] at this
        linarith
      calc m.choose (2 * r) * (2 * r).choose r * (r.factorial * r.factorial * (m - 2 * r).factorial)
          = m.choose (2 * r) * ((2 * r).choose r * (r.factorial * r.factorial) * (m - 2 * r).factorial) := by ring
        _ = m.choose (2 * r) * ((2 * r).factorial * (m - 2 * r).factorial) := by rw [hB]
        _ = m.factorial := hA
    have hpos : 0 < r.factorial * r.factorial * (m - 2 * r).factorial := by positivity
    exact Nat.eq_of_mul_eq_mul_right hpos (hf1.trans hf2.symm)
  · have hA : (m - r).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hB : m.choose (2 * r) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hA, hB]

private lemma c_seq_eq (m : ℕ) : c_seq m = (catalan m : ℤ) + 2 * g_seq m := by
  unfold c_seq g_seq
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, Nat.choose_zero_right,
    one_mul, one_mul, add_comm]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun r _ => m - r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [mem_Icc] at hr
    simp only [mem_range]
    omega
  · intro r1 hr1 r2 hr2 h
    simp only [mem_Icc] at hr1 hr2
    omega
  · intro j hj
    simp only [mem_range] at hj
    refine ⟨m - j, ?_, by omega⟩
    simp only [mem_Icc]
    omega
  · intro r hr
    simp only [mem_Icc] at hr
    have heq : m - (m - r) = r := by omega
    rw [heq]
    have hcm := choose_mul_choose_eq m r hr.2
    have h2 := choose_two_mul_self r hr.1
    rw [h2] at hcm
    have hnat : m.choose (m - r) * (m - r).choose r * catalan (m - r) =
        2 * (m.choose (2 * r) * (2 * r - 1).choose (r - 1) * catalan (m - r)) := by
      rw [hcm]; ring
    exact_mod_cast hnat.symm

private lemma sum_choose_mul_choose_eq (M j : ℕ) (hj : j ≤ M) :
    ∑ t ∈ range (M - j + 1), (M - j).choose t * j.choose t = M.choose j := by
  have h1 := Nat.add_choose_eq (M - j) j j
  have heq : M - j + j = M := by omega
  rw [heq] at h1
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (M - j).choose x * j.choose y) j] at h1
  rw [h1]
  -- Wait: upper limit is j vs M - j; both vanish beyond min(j, M - j)
  have hL : ∑ t ∈ range (M - j + 1), (M - j).choose t * j.choose t =
      ∑ t ∈ range (M + 1), (M - j).choose t * j.choose t := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro t ht htn
    simp only [mem_range] at ht htn
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have hR : ∑ t ∈ range (j + 1), (M - j).choose t * j.choose (j - t) =
      ∑ t ∈ range (M + 1), (M - j).choose t * j.choose t := by
    trans (∑ t ∈ range (j + 1), (M - j).choose t * j.choose t)
    · refine Finset.sum_congr rfl ?_
      intro t ht
      simp only [mem_range] at ht
      rw [Nat.choose_symm (by omega)]
    · refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro t ht htn
      simp only [mem_range] at ht htn
      rw [Nat.choose_eq_zero_of_lt (show j < t by omega), mul_zero]
  rw [hL, hR]

private lemma binom_transform_c (M : ℕ) :
    ∑ m ∈ range (M + 1), ((M.choose m : ℕ) : ℤ) * c_seq m = OMA.S_oeis_a228456.b M := by
  unfold c_seq OMA.S_oeis_a228456.b
  simp_rw [Finset.mul_sum]
  -- Extend inner sum to range (M + 1) using choose = 0 for j > m
  have h1 : ∑ m ∈ range (M + 1), ∑ j ∈ range (m + 1),
      ((M.choose m : ℕ) : ℤ) * ((m.choose j * j.choose (m - j) * catalan j : ℕ) : ℤ) =
      ∑ m ∈ range (M + 1), ∑ j ∈ range (M + 1),
      ((M.choose m * m.choose j * j.choose (m - j) * catalan j : ℕ) : ℤ) := by
    refine Finset.sum_congr rfl ?_
    intro m hm
    simp only [mem_range] at hm
    trans (∑ j ∈ range (m + 1), ((M.choose m * m.choose j * j.choose (m - j) * catalan j : ℕ) : ℤ))
    · refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    · refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j hj hjn
      simp only [mem_range] at hj hjn
      rw [Nat.choose_eq_zero_of_lt (show m < j by omega)]
      simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp only [mem_range] at hj
  have hhj : j ≤ M := by omega
  have hinner : ∑ m ∈ range (M + 1), M.choose m * m.choose j * j.choose (m - j) * catalan j =
      M.choose j ^ 2 * catalan j := by
    have hsplit : ∑ m ∈ range (M + 1), M.choose m * m.choose j * j.choose (m - j) * catalan j =
        ∑ t ∈ range (M - j + 1), M.choose (j + t) * (j + t).choose j * j.choose t * catalan j := by
      symm
      refine Finset.sum_bij_ne_zero (fun t _ _ => j + t) ?_ ?_ ?_ ?_
      · intro t ht _
        simp only [mem_range] at ht ⊢
        omega
      · intro t1 _ _ t2 _ _ h; omega
      · intro m hm hnz
        simp only [mem_range] at hm
        have hjm : j ≤ m := by
          by_contra hlt
          have := Nat.choose_eq_zero_of_lt (show m < j by omega)
          simp [this] at hnz
        refine ⟨m - j, ?_, ?_, by omega⟩
        · simp only [mem_range]; omega
        · have heq : j + (m - j) = m := by omega
          rw [heq]; exact hnz
      · intro t _ _
        have heq : j + t - j = t := by omega
        rw [heq]
    rw [hsplit]
    have hfac : ∀ t ∈ range (M - j + 1),
        M.choose (j + t) * (j + t).choose j * j.choose t * catalan j =
        ((M - j).choose t * j.choose t) * (M.choose j * catalan j) := by
      intro t ht
      simp only [mem_range] at ht
      have hcm := Nat.choose_mul (n := M) (show j ≤ j + t by omega)
      have heq : j + t - j = t := by omega
      rw [heq] at hcm
      rw [hcm]
      ring
    rw [Finset.sum_congr rfl hfac, ← Finset.sum_mul, sum_choose_mul_choose_eq M j hhj]
    ring
  exact_mod_cast hinner

private lemma det_hankel_b_eq_c (n : ℕ) :
    OMA.S_oeis_a228456.a n = (Matrix.of fun i j : Fin (n + 1) => c_seq (i + j)).det := by
  unfold OMA.S_oeis_a228456.a
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i r => ((i.val.choose r.val : ℕ) : ℤ)
  let Hc : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j => c_seq (i + j)
  have hmul : L * Hc * Lᵀ = Matrix.of fun i j : Fin (n + 1) => OMA.S_oeis_a228456.b (i + j) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, L, Hc]
    simp_rw [Finset.sum_mul]
    rw [← binom_transform_c (i.val + j.val)]
    -- Rewrite double sum over r, s as sum over m = r + s using Chu-Vandermonde
    have h2 : ∑ x : Fin (n + 1), ∑ y : Fin (n + 1),
        ((i.val.choose y.val : ℕ) : ℤ) * c_seq (y.val + x.val) * ((j.val.choose x.val : ℕ) : ℤ) =
        ∑ m ∈ range (i.val + j.val + 1),
          (∑ r ∈ range (m + 1), ((i.val.choose r * j.val.choose (m - r) : ℕ) : ℤ)) * c_seq m := by
      rw [Finset.sum_comm]
      -- Switch from Fin (n+1) to range (i+1) and range (j+1)
      have hfin : ∑ y : Fin (n + 1), ∑ x : Fin (n + 1),
          ((i.val.choose y.val : ℕ) : ℤ) * c_seq (y.val + x.val) * ((j.val.choose x.val : ℕ) : ℤ) =
          ∑ r ∈ range (i.val + 1), ∑ s ∈ range (j.val + 1),
          ((i.val.choose r * j.val.choose s : ℕ) : ℤ) * c_seq (r + s) := by
        have hsub1 : ∀ y : Fin (n + 1),
            ∑ x : Fin (n + 1), ((i.val.choose y.val : ℕ) : ℤ) * c_seq (y.val + x.val) * ((j.val.choose x.val : ℕ) : ℤ) =
            ∑ s ∈ range (j.val + 1), ((i.val.choose y.val * j.val.choose s : ℕ) : ℤ) * c_seq (y.val + s) := by
          intro y
          rw [Fin.sum_univ_eq_sum_range (fun s => ((i.val.choose y.val : ℕ) : ℤ) * c_seq (y.val + s) * ((j.val.choose s : ℕ) : ℤ))]
          symm
          trans (∑ s ∈ range (j.val + 1), ((i.val.choose y.val : ℕ) : ℤ) * c_seq (y.val + s) * ((j.val.choose s : ℕ) : ℤ))
          · refine Finset.sum_congr rfl fun s _ => by push_cast; ring
          · refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
            intro s hs hsn
            simp only [mem_range] at hs hsn
            rw [Nat.choose_eq_zero_of_lt (show j.val < s by omega)]
            simp
        simp_rw [hsub1]
        rw [Fin.sum_univ_eq_sum_range (fun r => ∑ s ∈ range (j.val + 1), ((i.val.choose r * j.val.choose s : ℕ) : ℤ) * c_seq (r + s))]
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
        intro r hr hrn
        simp only [mem_range] at hr hrn
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [Nat.choose_eq_zero_of_lt (show i.val < r by omega)]
        simp
      rw [hfin]
      -- Group by m = r + s
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_product']
      symm
      rw [Finset.sum_sigma']
      refine Finset.sum_bij_ne_zero (fun p _ _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro p hp hnz
        simp only [mem_sigma, mem_range] at hp
        simp only [mem_product, mem_range]
        constructor
        · by_contra hlt
          have := Nat.choose_eq_zero_of_lt (show i.val < p.2 by omega)
          simp [this] at hnz
        · by_contra hlt
          have := Nat.choose_eq_zero_of_lt (show j.val < p.1 - p.2 by omega)
          simp [this] at hnz
      · intro p1 hp1 _ p2 hp2 _ h
        simp only [mem_sigma, mem_range] at hp1 hp2
        simp only [Prod.mk.injEq] at h
        exact Sigma.ext (by omega) (heq_of_eq h.1)
      · intro q hq hnz
        simp only [mem_product, mem_range] at hq
        refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_, ?_⟩
        · simp only [mem_sigma, mem_range]
          exact ⟨by omega, by omega⟩
        · have heq : q.1 + q.2 - q.1 = q.2 := by omega
          rw [heq]; exact hnz
        · exact Prod.ext rfl (by dsimp only; omega)
      · intro p hp _
        simp only [mem_sigma, mem_range] at hp
        have heq : p.2 + (p.1 - p.2) = p.1 := by omega
        rw [heq]
    rw [h2]
    refine Finset.sum_congr rfl ?_
    intro m _
    congr 1
    have hcv := Nat.add_choose_eq i.val j.val m
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun r s => i.val.choose r * j.val.choose s) m] at hcv
    exact_mod_cast hcv.symm
  rw [← hmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hdetL : L.det = 1 := by
    rw [← Matrix.det_transpose]
    have htri : Lᵀ.BlockTriangular id := by
      intro i j hij
      simp only [Matrix.transpose_apply, L, Matrix.of_apply]
      have hlt : j.val < i.val := hij
      rw [Nat.choose_eq_zero_of_lt hlt]
      rfl
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [L]
  rw [hdetL, one_mul, mul_one]

-- ============================================================================
-- Section 2: Elementary parity of g_seq (2 * i)
-- ============================================================================

private lemma two_dvd_catalan_even (t : ℕ) (ht : 1 ≤ t) : 2 ∣ catalan (2 * t) := by
  have h1 : (2 * t + 1) * catalan (2 * t) = (4 * t).choose (2 * t) := by
    have := succ_mul_catalan_eq_centralBinom (2 * t)
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    have heq : 2 * (2 * t) = 4 * t := by omega
    rw [heq] at this
    exact this
  have h2 : (4 * t).choose (2 * t) = 2 * (4 * t - 1).choose (2 * t - 1) := by
    have := choose_two_mul_self (2 * t) (by omega)
    have heq : 2 * (2 * t) = 4 * t := by omega
    rwa [heq] at this
  have hdvd : 2 ∣ (2 * t + 1) * catalan (2 * t) := by
    rw [h1, h2]; exact dvd_mul_right 2 _
  have hcop : Nat.Coprime 2 (2 * t + 1) := by
    rw [Nat.prime_two.coprime_iff_not_dvd]; omega
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma two_dvd_choose_odd (r : ℕ) (hr : 2 ≤ r) (hodd : Odd r) :
    2 ∣ (2 * r - 1).choose (r - 1) := by
  have hmul : r * (2 * r - 1).choose (r - 1) = (2 * r - 1) * (2 * (r - 1)).choose (r - 1) := by
    have hA : (2 * r - 1).choose (r - 1) * ((r - 1).factorial * r.factorial) = (2 * r - 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ 2 * r - 1 by omega)
      have heq : 2 * r - 1 - (r - 1) = r := by omega
      rw [heq] at this
      linarith
    have hB : (2 * (r - 1)).choose (r - 1) * ((r - 1).factorial * (r - 1).factorial) = (2 * (r - 1)).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ 2 * (r - 1) by omega)
      have heq : 2 * (r - 1) - (r - 1) = r - 1 := by omega
      rw [heq] at this
      linarith
    have hf1 : r.factorial = r * (r - 1).factorial := by
      cases r with | zero => omega | succ k => simp [Nat.factorial_succ]
    have hf2 : (2 * r - 1).factorial = (2 * r - 1) * (2 * (r - 1)).factorial := by
      have heq : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
      rw [heq, Nat.factorial_succ]
    have hpos : 0 < (r - 1).factorial * (r - 1).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc r * (2 * r - 1).choose (r - 1) * ((r - 1).factorial * (r - 1).factorial)
        = (2 * r - 1).choose (r - 1) * ((r - 1).factorial * (r * (r - 1).factorial)) := by ring
      _ = (2 * r - 1).choose (r - 1) * ((r - 1).factorial * r.factorial) := by rw [← hf1]
      _ = (2 * r - 1).factorial := hA
      _ = (2 * r - 1) * (2 * (r - 1)).factorial := hf2
      _ = (2 * r - 1) * ((2 * (r - 1)).choose (r - 1) * ((r - 1).factorial * (r - 1).factorial)) := by rw [← hB]
      _ = (2 * r - 1) * (2 * (r - 1)).choose (r - 1) * ((r - 1).factorial * (r - 1).factorial) := by ring
  have h2 := choose_two_mul_self (r - 1) (by omega)
  have hdvd : 2 ∣ r * (2 * r - 1).choose (r - 1) := by
    rw [hmul, h2]
    exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _
  have hcop : Nat.Coprime 2 r := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    obtain ⟨u, rfl⟩ := hodd
    omega
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma two_dvd_catalan_odd_step (i : ℕ) (hi : 3 ≤ i) (hodd : Odd i) :
    2 ∣ catalan (2 * i - 1) := by
  have h1 : (2 * i) * catalan (2 * i - 1) = (2 * (2 * i - 1)).choose (2 * i - 1) := by
    have := succ_mul_catalan_eq_centralBinom (2 * i - 1)
    rw [Nat.centralBinom_eq_two_mul_choose] at this
    have heq : 2 * i - 1 + 1 = 2 * i := by omega
    rwa [heq] at this
  have h2 := choose_two_mul_self (2 * i - 1) (by omega)
  have h3 : i * catalan (2 * i - 1) = (2 * (2 * i - 1) - 1).choose (2 * i - 1 - 1) := by
    rw [h2] at h1
    linarith
  have hdvd : 2 ∣ (2 * (2 * i - 1) - 1).choose (2 * i - 1 - 1) :=
    two_dvd_choose_odd (2 * i - 1) (by omega) ⟨i - 1, by omega⟩
  rw [← h3] at hdvd
  have hcop : Nat.Coprime 2 i := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    obtain ⟨u, rfl⟩ := hodd
    omega
  exact hcop.dvd_of_dvd_mul_left hdvd

private lemma g_seq_two_eq : g_seq 2 = 1 := by
  unfold g_seq
  have hIcc : Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by omega)]
  norm_num [catalan_zero, catalan_one, Nat.choose]

private lemma g_seq_two_mul_mod_two (i : ℕ) :
    g_seq (2 * i) % 2 = if i = 1 then 1 else 0 := by
  by_cases hi0 : i = 0
  · subst hi0; simp [g_seq]
  by_cases hi1 : i = 1
  · subst hi1; simp [g_seq_two_eq]
  have hi2 : 2 ≤ i := by omega
  simp only [hi1, ↓reduceIte]
  unfold g_seq
  rw [Int.emod_eq_zero_of_dvd]
  refine Finset.dvd_sum fun r hr => ?_
  simp only [mem_Icc] at hr
  norm_cast
  by_cases h2r : 2 * r ≤ 2 * i
  · by_cases hr1 : r = 1
    · subst hr1
      have hch : (2 * i).choose 2 = i * (2 * i - 1) := by
        rw [Nat.choose_two_right]
        have : 2 * i * (2 * i - 1) = 2 * (i * (2 * i - 1)) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
      simp only [mul_one, Nat.sub_self, Nat.choose_zero_right, hch]
      rcases Nat.even_or_odd i with ⟨u, hu⟩ | hodd
      · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
        exact ⟨u, by omega⟩
      · refine dvd_mul_of_dvd_right ?_ _
        exact two_dvd_catalan_odd_step i (by obtain ⟨u, rfl⟩ := hodd; omega) hodd
    · have hr2 : 2 ≤ r := by omega
      rcases Nat.even_or_odd r with ⟨u, hu⟩ | hodd
      · refine dvd_mul_of_dvd_right ?_ _
        have hdiff : 2 * i - r = 2 * (i - u) := by omega
        rw [hdiff]
        exact two_dvd_catalan_even (i - u) (by omega)
      · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
        exact two_dvd_choose_odd r hr2 hodd
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

-- ============================================================================
-- Section 3: Ballot / Catalan Cholesky factor B and 1st column of B^{-1}
-- ============================================================================

private def ballot : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | i + 1, 0 => ballot i 0 + ballot i 1
  | i + 1, k + 1 => ballot i k + 2 * ballot i (k + 1) + ballot i (k + 2)

private lemma ballot_eq_zero_of_lt : ∀ i k : ℕ, i < k → ballot i k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | i + 1, 0, h => by omega
  | i + 1, k + 1, h => by
    simp only [ballot]
    rw [ballot_eq_zero_of_lt i k (by omega),
        ballot_eq_zero_of_lt i (k + 1) (by omega),
        ballot_eq_zero_of_lt i (k + 2) (by omega)]
    ring

private lemma ballot_diag : ∀ i : ℕ, ballot i i = 1
  | 0 => rfl
  | i + 1 => by
    simp only [ballot]
    rw [ballot_diag i, ballot_eq_zero_of_lt i (i + 1) (by omega),
        ballot_eq_zero_of_lt i (i + 2) (by omega)]
    ring

-- Helper: ballot(i, k) = C(2i, i - k) - C(2i, i - k - 1) for k ≤ i
private def ballotClosed (i k : ℕ) : ℤ :=
  if k ≤ i then
    ((2 * i).choose (i - k) : ℤ) - (if k < i then ((2 * i).choose (i - k - 1) : ℤ) else 0)
  else 0

private lemma ballotClosed_eq_ballot : ∀ i k : ℕ, ballot i k = ballotClosed i k
  | 0, 0 => by simp [ballot, ballotClosed]
  | 0, k + 1 => by simp [ballot, ballotClosed]
  | i + 1, 0 => by
    simp only [ballot, ballotClosed_eq_ballot i 0, ballotClosed_eq_ballot i 1, ballotClosed]
    have h2 : 2 * (i + 1) = 2 * i + 2 := by omega
    rw [h2]
    cases i with
    | zero => decide
    | succ m =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.zero_lt_succ, Nat.sub_zero,
        Nat.add_sub_cancel, Nat.succ_le_succ_iff]
      cases m with
      | zero => decide
      | succ p =>
        have hlt : 1 < p + 2 := by omega
        simp only [hlt, ↓reduceIte]
        have hA : (2 * (p + 2) + 2).choose (p + 3) =
            (2 * (p + 2)).choose (p + 3) + 2 * (2 * (p + 2)).choose (p + 2) + (2 * (p + 2)).choose (p + 1) := by
          have e1 : 2 * (p + 2) + 2 = (2 * (p + 2) + 1) + 1 := by omega
          rw [e1, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ]
          ring
        have hB : (2 * (p + 2) + 2).choose (p + 2) =
            (2 * (p + 2)).choose (p + 2) + 2 * (2 * (p + 2)).choose (p + 1) + (2 * (p + 2)).choose p := by
          have e1 : 2 * (p + 2) + 2 = (2 * (p + 2) + 1) + 1 := by omega
          rw [e1, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ]
          ring
        have hsym : (2 * (p + 2)).choose (p + 3) = (2 * (p + 2)).choose (p + 1) := by
          have := Nat.choose_symm (show p + 1 ≤ 2 * (p + 2) by omega)
          have heq : 2 * (p + 2) - (p + 1) = p + 3 := by omega
          rw [heq] at this; exact this
        have heq2 : p + 1 - 1 = p := by omega
        have heq3 : p + 2 + 1 = p + 3 := rfl
        rw [heq2, heq3, hA, hB, hsym]
        push_cast; ring
  | i + 1, k + 1 => by
    simp only [ballot, ballotClosed_eq_ballot i k, ballotClosed_eq_ballot i (k + 1),
      ballotClosed_eq_ballot i (k + 2), ballotClosed]
    by_cases hki : k + 1 ≤ i + 1
    · simp only [hki, ↓reduceIte]
      have h2 : 2 * (i + 1) = 2 * i + 2 := by omega
      rw [h2]
      have hle0 : k ≤ i := by omega
      simp only [hle0, ↓reduceIte]
      have hsub : i + 1 - (k + 1) = i - k := by omega
      rw [hsub]
      -- General Pascal twice: C(N+2, r) = C(N, r) + 2*C(N, r-1) + C(N, r-2)
      -- Split on whether k = i, k + 1 = i, or k + 2 ≤ i
      by_cases hk0 : k = i
      · subst hk0
        have hn1 : ¬ (k + 1 ≤ k) := by omega
        have hn2 : ¬ (k + 2 ≤ k) := by omega
        simp [hn1, hn2]
      · by_cases hk1 : k + 1 = i
        · have hlt0 : k < i := by omega
          have hle1 : k + 1 ≤ i := by omega
          have hn1 : ¬ (k + 1 < i) := by omega
          have hn2 : ¬ (k + 2 ≤ i) := by omega
          have hlt2 : k + 1 < i + 1 := by omega
          simp only [hlt0, hle1, hn1, hn2, hlt2, ↓reduceIte]
          have hs1 : i - k = 1 := by omega
          have hs2 : i - (k + 1) = 0 := by omega
          rw [hs1, hs2]
          simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right, add_zero]
          push_cast; ring
        · have hlt0 : k < i := by omega
          have hle1 : k + 1 ≤ i := by omega
          have hlt1 : k + 1 < i := by omega
          have hle2 : k + 2 ≤ i := by omega
          have hlt2 : k + 1 < i + 1 := by omega
          simp only [hlt0, hle1, hlt1, hle2, hlt2, ↓reduceIte]
          -- Let r = i - k ≥ 2
          set r := i - k with hr_def
          have hr2 : 2 ≤ r := by omega
          have heq1 : i - (k + 1) = r - 1 := by omega
          have heq2 : i - (k + 2) = r - 2 := by omega
          rw [heq1, heq2]
          have hP1 : (2 * i + 2).choose r =
              (2 * i).choose r + 2 * (2 * i).choose (r - 1) + (2 * i).choose (r - 2) := by
            obtain ⟨q, hq⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
            rw [hq]
            have e1 : 2 * i + 2 = (2 * i + 1) + 1 := by omega
            have e2 : q + 2 - 1 = q + 1 := by omega
            have e3 : q + 2 - 2 = q := by omega
            rw [e1, e2, e3, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ]
            ring
          by_cases hk2 : k + 2 = i
          · have hn2 : ¬ (k + 2 < i) := by omega
            have hr_eq : r = 2 := by omega
            simp only [hn2, ↓reduceIte, hr_eq]
            rw [hr_eq] at hP1
            simp only [Nat.reduceSub, Nat.choose_zero_right, Nat.choose_one_right, sub_zero] at hP1 ⊢
            rw [hP1]
            push_cast; ring
          · have hlt3 : k + 2 < i := by omega
            simp only [hlt3, ↓reduceIte]
            have hr3 : 3 ≤ r := by omega
            have hP2 : (2 * i + 2).choose (r - 1) =
                (2 * i).choose (r - 1) + 2 * (2 * i).choose (r - 2) + (2 * i).choose (r - 3) := by
              obtain ⟨q, hq⟩ : ∃ q, r = q + 3 := ⟨r - 3, by omega⟩
              rw [hq]
              have e1 : 2 * i + 2 = (2 * i + 1) + 1 := by omega
              have e2 : q + 3 - 1 = q + 2 := by omega
              have e3 : q + 3 - 2 = q + 1 := by omega
              have e4 : q + 3 - 3 = q := by omega
              rw [e1, e2, e3, e4, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_succ_succ]
              ring
            have heq3 : r - 1 - 1 = r - 2 := by omega
            have heq4 : r - 2 - 1 = r - 3 := by omega
            rw [heq3, heq4, hP1, hP2]
            push_cast; ring
    · have hn0 : ¬ (k ≤ i) := by omega
      have hn1 : ¬ (k + 1 ≤ i) := by omega
      have hn2 : ¬ (k + 2 ≤ i) := by omega
      simp [hki, hn0, hn1, hn2]

private lemma ballot_zero (i : ℕ) : ballot i 0 = (catalan i : ℤ) := by
  rw [ballotClosed_eq_ballot]
  unfold ballotClosed
  cases i with
  | zero => simp [catalan_zero]
  | succ m =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.zero_lt_succ, Nat.sub_zero]
    have h1 : (m + 2) * catalan (m + 1) = (2 * (m + 1)).choose (m + 1) := by
      have := succ_mul_catalan_eq_centralBinom (m + 1)
      rw [Nat.centralBinom_eq_two_mul_choose] at this
      exact this
    have h2 : (2 * (m + 1)).choose (m + 1) = (2 * (m + 1)).choose m + catalan (m + 1) := by
      have hrel : (m + 2) * (2 * (m + 1)).choose m = (m + 1) * (2 * (m + 1)).choose (m + 1) := by
        have hA : (2 * (m + 1)).choose m * (m.factorial * (m + 2).factorial) = (2 * (m + 1)).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * (m + 1) by omega)
          have e1 : 2 * (m + 1) - m = m + 2 := by omega
          rw [e1] at this; linarith
        have hB : (2 * (m + 1)).choose (m + 1) * ((m + 1).factorial * (m + 1).factorial) = (2 * (m + 1)).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
          have e2 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
          rw [e2] at this; linarith
        have hpos : 0 < m.factorial * (m + 1).factorial := by positivity
        apply Nat.eq_of_mul_eq_mul_right hpos
        have hf1 : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
        have hf2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
        calc (m + 2) * (2 * (m + 1)).choose m * (m.factorial * (m + 1).factorial)
            = (2 * (m + 1)).choose m * (m.factorial * ((m + 2) * (m + 1).factorial)) := by ring
          _ = (2 * (m + 1)).choose m * (m.factorial * (m + 2).factorial) := by rw [← hf1]
          _ = (2 * (m + 1)).factorial := hA
          _ = (2 * (m + 1)).choose (m + 1) * ((m + 1).factorial * (m + 1).factorial) := hB.symm
          _ = (2 * (m + 1)).choose (m + 1) * (((m + 1) * m.factorial) * (m + 1).factorial) := by rw [← hf2]
          _ = (m + 1) * (2 * (m + 1)).choose (m + 1) * (m.factorial * (m + 1).factorial) := by ring
      have hmul : (m + 2) * (2 * (m + 1)).choose (m + 1) =
          (m + 2) * ((2 * (m + 1)).choose m + catalan (m + 1)) := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub, h2]
    push_cast; ring

-- Tridiagonal operator step: sum_k ballot(i+1, k) * f(k) = sum_k ballot(i, k) * (T f)(k)
private def tridiag (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0 + f 1
  | k + 1 => f k + 2 * f (k + 1) + f (k + 2)

private lemma sum_ballot_succ (i N : ℕ) (hN : i + 1 ≤ N) (f : ℕ → ℤ) :
    ∑ k ∈ range (N + 1), ballot (i + 1) k * f k =
    ∑ k ∈ range (N + 1), ballot i k * tridiag f k := by
  -- Both sides vanish for k > i + 1 / k > i, so work on range (i + 2)
  have hL : ∑ k ∈ range (N + 1), ballot (i + 1) k * f k =
      ∑ k ∈ range (i + 2), ballot (i + 1) k * f k := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro k hk hkn
    simp only [mem_range] at hk hkn
    rw [ballot_eq_zero_of_lt (i + 1) k (by omega), zero_mul]
  have hR : ∑ k ∈ range (N + 1), ballot i k * tridiag f k =
      ∑ k ∈ range (i + 1), ballot i k * tridiag f k := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro k hk hkn
    simp only [mem_range] at hk hkn
    rw [ballot_eq_zero_of_lt i k (by omega), zero_mul]
  rw [hL, hR]
  -- Expand LHS at k = 0 and k = t + 1
  rw [Finset.sum_range_succ']
  simp only [ballot, add_mul, Finset.sum_add_distrib]
  -- Shift the 2nd and 3rd sums to match ballot i k
  have hS2 : ∑ t ∈ range (i + 1), 2 * ballot i (t + 1) * f (t + 1) =
      ∑ k ∈ range (i + 1), ballot i k * (if k = 0 then 0 else 2 * f k) := by
    rw [Finset.sum_range_succ' (fun k => ballot i k * (if k = 0 then 0 else 2 * f k)) i]
    simp only [↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero]
    rw [Finset.sum_range_succ (fun t => 2 * ballot i (t + 1) * f (t + 1)) i]
    rw [ballot_eq_zero_of_lt i (i + 1) (by omega), mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hS3 : ∑ t ∈ range (i + 1), ballot i (t + 2) * f (t + 1) =
      ∑ k ∈ range (i + 1), ballot i k * (if k < 2 then 0 else f (k - 1)) := by
    cases i with
    | zero =>
      simp [ballot_eq_zero_of_lt]
    | succ m =>
      rw [Finset.sum_range_succ' (fun k => ballot (m + 1) k * (if k < 2 then 0 else f (k - 1))) (m + 1)]
      rw [Finset.sum_range_succ' (fun k => ballot (m + 1) (k + 1) * (if k + 1 < 2 then 0 else f (k + 1 - 1))) m]
      simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, ↓reduceIte, mul_zero, add_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [ballot_eq_zero_of_lt (m + 1) (m + 2) (by omega),
          ballot_eq_zero_of_lt (m + 1) (m + 3) (by omega)]
      simp only [zero_mul, add_zero]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hnot : ¬ (t + 2 < 2) := by omega
      have hsub : t + 2 - 1 = t + 1 := by omega
      simp [hnot, hsub]
  have hS0 : ballot i 0 * f 0 + ballot i 1 * f 0 =
      ∑ k ∈ range (i + 1), ballot i k * (if k = 0 then f 0 else if k = 1 then f 0 else 0) := by
    cases i with
    | zero =>
      simp [ballot_eq_zero_of_lt]
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.succ_ne_zero]
      have hrest : ∑ x ∈ range m, ballot (m + 1) (x + 1 + 1) *
          (if x + 1 + 1 = 1 then f 0 else 0) = 0 := by
        refine Finset.sum_eq_zero fun x _ => by simp
      rw [hrest, zero_add]; ring
  rw [hS0, hS2, hS3]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | zero => simp [tridiag]; ring
  | succ k' =>
    cases k' with
    | zero => simp [tridiag]; ring
    | succ k'' =>
      have h1 : ¬ (k'' + 2 < 2) := by omega
      have h2 : k'' + 2 - 1 = k'' + 1 := by omega
      simp [tridiag, h1, h2]; ring

private lemma ballot_inner_prod : ∀ i j N : ℕ, i ≤ N → j ≤ N →
    ∑ k ∈ range (N + 1), ballot i k * ballot j k = ballot (i + j) 0 := by
  intro i
  induction i with
  | zero =>
    intro j N _ _
    rw [Finset.sum_range_succ']
    have hrest : ∑ k ∈ range N, ballot 0 (k + 1) * ballot j (k + 1) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [ballot]
    rw [hrest, zero_add, ballot, one_mul, zero_add]
  | succ i ih =>
    intro j N hi hj
    have htr : tridiag (ballot j) = ballot (j + 1) := by
      funext k
      cases k with
      | zero => rfl
      | succ k' => rfl
    rw [sum_ballot_succ i N hi (ballot j), htr]
    have hN2 : ∑ k ∈ range (N + 1), ballot i k * ballot (j + 1) k =
        ∑ k ∈ range (N + 2), ballot i k * ballot (j + 1) k := by
      symm
      rw [Finset.sum_range_succ, ballot_eq_zero_of_lt i (N + 1) (by omega), zero_mul, add_zero]
    rw [hN2, ih (j + 1) (N + 1) (by omega) (by omega)]
    have heq : i + (j + 1) = i + 1 + j := by omega
    rw [heq]

private def w_vec (k : ℕ) : ℤ :=
  if k = 0 then 0 else (-1 : ℤ) ^ (k - 1) * ((k * (k + 1) / 2 : ℕ) : ℤ)

private lemma tridiag_w_vec (k : ℕ) : tridiag w_vec k = (-1 : ℤ) ^ k := by
  cases k with
  | zero => simp [tridiag, w_vec]
  | succ k' =>
    cases k' with
    | zero => simp [tridiag, w_vec]
    | succ m =>
      simp only [tridiag, w_vec, Nat.succ_ne_zero, ↓reduceIte]
      have he1 : m + 1 - 1 = m := by omega
      have he2 : m + 2 - 1 = m + 1 := by omega
      have he3 : m + 3 - 1 = m + 2 := by omega
      rw [he1, he2, he3]
      have hdiv1 : 2 * ((m + 1) * (m + 2) / 2) = (m + 1) * (m + 2) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
      have hdiv2 : 2 * ((m + 2) * (m + 3) / 2) = (m + 2) * (m + 3) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 2)).two_dvd
      have hdiv3 : 2 * ((m + 3) * (m + 4) / 2) = (m + 3) * (m + 4) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 3)).two_dvd
      have hz1 : (2 : ℤ) * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) = ((m + 1 : ℤ) * (m + 2)) := by
        exact_mod_cast hdiv1
      have hz2 : (2 : ℤ) * (((m + 2) * (m + 3) / 2 : ℕ) : ℤ) = ((m + 2 : ℤ) * (m + 3)) := by
        exact_mod_cast hdiv2
      have hz3 : (2 : ℤ) * (((m + 3) * (m + 4) / 2 : ℕ) : ℤ) = ((m + 3 : ℤ) * (m + 4)) := by
        exact_mod_cast hdiv3
      have hpow : (-1 : ℤ) ^ (m + 2) = (-1 : ℤ) ^ m := by
        rw [pow_succ, pow_succ]; ring
      have hpow1 : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by
        rw [pow_succ]; ring
      rw [hpow, hpow1]
      have htwice : 2 * ((-1 : ℤ) ^ m * (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) +
          2 * (-(-1 : ℤ) ^ m * (((m + 2) * (m + 3) / 2 : ℕ) : ℤ)) +
          (-1 : ℤ) ^ m * (((m + 3) * (m + 4) / 2 : ℕ) : ℤ)) = 2 * (-1 : ℤ) ^ m := by
        linear_combination (-1 : ℤ) ^ m * hz1 - 2 * (-1 : ℤ) ^ m * hz2 + (-1 : ℤ) ^ m * hz3
      have hsub1 : m + 1 + 1 = m + 2 := rfl
      have hsub2 : m + 1 + 2 = m + 3 := rfl
      have hsub4 : m + 3 + 1 = m + 4 := rfl
      simp only [hsub1, hsub2, hsub4]
      linarith

private lemma tridiag_alt (k : ℕ) : tridiag (fun j => (-1 : ℤ) ^ j) k = 0 := by
  cases k with
  | zero => simp [tridiag]
  | succ k' =>
    simp only [tridiag, pow_succ]
    ring

private lemma sum_ballot_w_vec (i N : ℕ) (hN : i ≤ N) :
    ∑ k ∈ range (N + 1), ballot i k * w_vec k = if i = 1 then 1 else 0 := by
  cases i with
  | zero =>
    rw [Finset.sum_range_succ']
    simp [ballot, w_vec]
  | succ i' =>
    rw [sum_ballot_succ i' N hN w_vec]
    have htw : tridiag w_vec = fun k => (-1 : ℤ) ^ k := funext tridiag_w_vec
    rw [htw]
    cases i' with
    | zero =>
      rw [Finset.sum_range_succ']
      simp [ballot]
    | succ i'' =>
      rw [sum_ballot_succ i'' N (by omega)]
      have hta : tridiag (fun j => (-1 : ℤ) ^ j) = fun _ => 0 := funext tridiag_alt
      rw [hta]
      simp


-- ============================================================================
-- Section 4: Lucas mod 2, central binomial mod 4, and g_seq(8k + 2) mod 4
-- ============================================================================

private lemma lucas_mod_two : ∀ n : ℕ,
    (∀ k : ℕ, (2 * n).choose (2 * k) % 2 = n.choose k % 2) ∧
    (∀ k : ℕ, (2 * n).choose (2 * k + 1) % 2 = 0) ∧
    (∀ k : ℕ, (2 * n + 1).choose (2 * k) % 2 = n.choose k % 2) ∧
    (∀ k : ℕ, (2 * n + 1).choose (2 * k + 1) % 2 = n.choose k % 2) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k; cases k with | zero => simp | succ k' => rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · intro k; rw [Nat.choose_eq_zero_of_lt (by omega)]
    · intro k; cases k with | zero => simp | succ k' => rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · intro k; cases k with | zero => simp | succ k' => rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  | succ m ih =>
    obtain ⟨hEE, hEO, hOE, hOO⟩ := ih
    have hEE' : ∀ k : ℕ, (2 * (m + 1)).choose (2 * k) % 2 = (m + 1).choose k % 2 := by
      intro k
      cases k with
      | zero => simp
      | succ k' =>
        have e1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        have e2 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
        rw [e1, e2, Nat.choose_succ_succ (2 * m + 1) (2 * k' + 1)]
        have e3 : (2 * k' + 1).succ = 2 * (k' + 1) := by omega
        rw [e3, Nat.add_mod, hOO k', hOE (k' + 1), Nat.choose_succ_succ]
        change (m.choose k' % 2 + m.choose (k' + 1) % 2) % 2 = (m.choose k' + m.choose (k' + 1)) % 2
        omega
    have hEO' : ∀ k : ℕ, (2 * (m + 1)).choose (2 * k + 1) % 2 = 0 := by
      intro k
      have e1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [e1, Nat.choose_succ_succ (2 * m + 1) (2 * k), Nat.add_mod, hOE k, hOO k]
      omega
    have hOE' : ∀ k : ℕ, (2 * (m + 1) + 1).choose (2 * k) % 2 = (m + 1).choose k % 2 := by
      intro k
      cases k with
      | zero => simp
      | succ k' =>
        have e2 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
        rw [e2, Nat.choose_succ_succ (2 * (m + 1)) (2 * k' + 1)]
        have e3 : (2 * k' + 1).succ = 2 * (k' + 1) := by omega
        rw [e3, Nat.add_mod, hEO' k', hEE' (k' + 1)]
        omega
    have hOO' : ∀ k : ℕ, (2 * (m + 1) + 1).choose (2 * k + 1) % 2 = (m + 1).choose k % 2 := by
      intro k
      rw [Nat.choose_succ_succ (2 * (m + 1)) (2 * k), Nat.add_mod, hEE' k, hEO' k]
      omega
    exact ⟨hEE', hEO', hOE', hOO'⟩

private lemma choose_two_mul_two_mul_mod_two (n k : ℕ) :
    (2 * n).choose (2 * k) % 2 = n.choose k % 2 := (lucas_mod_two n).1 k

private lemma choose_two_mul_two_mul_succ_mod_two (n k : ℕ) :
    (2 * n).choose (2 * k + 1) % 2 = 0 := (lucas_mod_two n).2.1 k

private lemma choose_two_mul_succ_two_mul_mod_two (n k : ℕ) :
    (2 * n + 1).choose (2 * k) % 2 = n.choose k % 2 := (lucas_mod_two n).2.2.1 k

private lemma choose_two_mul_succ_two_mul_succ_mod_two (n k : ℕ) :
    (2 * n + 1).choose (2 * k + 1) % 2 = n.choose k % 2 := (lucas_mod_two n).2.2.2 k

private lemma central_binom_eq_sum_sq (n : ℕ) :
    (2 * n).choose n = ∑ j ∈ range (n + 1), n.choose j ^ 2 := by
  have h1 := Nat.add_choose_eq n n n
  have e : n + n = 2 * n := by omega
  rw [e, Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => n.choose x * n.choose y) n] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  rw [Nat.choose_symm (by omega), sq]

private lemma sq_mod_four_eq_mod_two (x : ℕ) : x ^ 2 % 4 = x % 2 := by
  have h : x = 2 * (x / 2) + x % 2 := (Nat.div_add_mod x 2).symm
  have hlt : x % 2 < 2 := Nat.mod_lt x (by omega)
  set r := x % 2
  set q := x / 2
  rw [h]
  interval_cases r
  · have : (2 * q + 0) ^ 2 = 4 * (q * q) := by ring
    rw [this]; omega
  · have : (2 * q + 1) ^ 2 = 4 * (q * q + q) + 1 := by ring
    rw [this]; omega

private lemma central_binom_mod_four_eq_sum (n : ℕ) :
    (2 * n).choose n % 4 = (∑ j ∈ range (n + 1), n.choose j % 2) % 4 := by
  rw [central_binom_eq_sum_sq, Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq_mod_four_eq_mod_two]
  have : n.choose j % 2 < 2 := Nat.mod_lt _ (by omega)
  omega

private lemma central_binom_two_mul_mod_four (n : ℕ) :
    (4 * n).choose (2 * n) % 4 = (2 * n).choose n % 4 := by
  have e : 4 * n = 2 * (2 * n) := by omega
  rw [e, central_binom_mod_four_eq_sum (2 * n), central_binom_mod_four_eq_sum n]
  congr 1
  -- Split range (2 * n + 1) into even j = 2 * t and odd j = 2 * t + 1
  have hsplit : ∑ j ∈ range (2 * n + 1), (2 * n).choose j % 2 =
      (∑ t ∈ range (n + 1), (2 * n).choose (2 * t) % 2) +
      (∑ t ∈ range n, (2 * n).choose (2 * t + 1) % 2) := by
    induction n with
    | zero => simp
    | succ m _ =>
      clear e
      -- Prove for any general f : ℕ → ℕ
      have hgen : ∀ (N : ℕ) (f : ℕ → ℕ),
          ∑ j ∈ range (2 * N + 1), f j =
          (∑ t ∈ range (N + 1), f (2 * t)) + (∑ t ∈ range N, f (2 * t + 1)) := by
        intro N f
        induction N with
        | zero => simp
        | succ k ihk =>
          have e1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
          rw [e1, Finset.sum_range_succ, Finset.sum_range_succ, ihk,
              Finset.sum_range_succ (fun t => f (2 * t)) (k + 1),
              Finset.sum_range_succ (fun t => f (2 * t + 1)) k]
          have ea : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
          rw [ea]; ring
      exact hgen (m + 1) (fun j => (2 * (m + 1)).choose j % 2)
  rw [hsplit]
  have hodd : ∑ t ∈ range n, (2 * n).choose (2 * t + 1) % 2 = 0 :=
    Finset.sum_eq_zero fun t _ => choose_two_mul_two_mul_succ_mod_two n t
  rw [hodd, add_zero]
  refine Finset.sum_congr rfl fun t _ => choose_two_mul_two_mul_mod_two n t

private lemma catalan_eight_mul_add_one_mod_four (k : ℕ) :
    catalan (8 * k + 1) % 4 = (2 * k).choose k % 4 := by
  -- Step 1: (4k + 1) * catalan (8k + 1) = (16k + 1).choose (8k)
  have hcat : (4 * k + 1) * catalan (8 * k + 1) = (16 * k + 1).choose (8 * k) := by
    have h1 := succ_mul_catalan_eq_centralBinom (8 * k + 1)
    rw [Nat.centralBinom_eq_two_mul_choose] at h1
    have h2 := choose_two_mul_self (8 * k + 1) (by omega)
    have e1 : 2 * (8 * k + 1) - 1 = 16 * k + 1 := by omega
    have e2 : 8 * k + 1 - 1 = 8 * k := by omega
    rw [e1, e2] at h2
    rw [h2] at h1
    linarith
  -- Step 2: (8k + 1) * (16k + 1).choose (8k) = (16k + 1) * (16k).choose (8k)
  have hrel : (8 * k + 1) * (16 * k + 1).choose (8 * k) = (16 * k + 1) * (16 * k).choose (8 * k) := by
    have hA : (16 * k + 1).choose (8 * k) * ((8 * k).factorial * (8 * k + 1).factorial) = (16 * k + 1).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show 8 * k ≤ 16 * k + 1 by omega)
      have e : 16 * k + 1 - 8 * k = 8 * k + 1 := by omega
      rw [e] at this; linarith
    have hB : (16 * k).choose (8 * k) * ((8 * k).factorial * (8 * k).factorial) = (16 * k).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show 8 * k ≤ 16 * k by omega)
      have e : 16 * k - 8 * k = 8 * k := by omega
      rw [e] at this; linarith
    have hf1 : (8 * k + 1).factorial = (8 * k + 1) * (8 * k).factorial := Nat.factorial_succ (8 * k)
    have hf2 : (16 * k + 1).factorial = (16 * k + 1) * (16 * k).factorial := Nat.factorial_succ (16 * k)
    have hpos : 0 < (8 * k).factorial * (8 * k).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (8 * k + 1) * (16 * k + 1).choose (8 * k) * ((8 * k).factorial * (8 * k).factorial)
        = (16 * k + 1).choose (8 * k) * ((8 * k).factorial * ((8 * k + 1) * (8 * k).factorial)) := by ring
      _ = (16 * k + 1).choose (8 * k) * ((8 * k).factorial * (8 * k + 1).factorial) := by rw [← hf1]
      _ = (16 * k + 1).factorial := hA
      _ = (16 * k + 1) * (16 * k).factorial := hf2
      _ = (16 * k + 1) * ((16 * k).choose (8 * k) * ((8 * k).factorial * (8 * k).factorial)) := by rw [← hB]
      _ = (16 * k + 1) * (16 * k).choose (8 * k) * ((8 * k).factorial * (8 * k).factorial) := by ring
  -- Step 3: (16k).choose (8k) % 4 = (2k).choose k % 4
  have h16 : (16 * k).choose (8 * k) % 4 = (2 * k).choose k % 4 := by
    have a1 : (16 * k).choose (8 * k) % 4 = (8 * k).choose (4 * k) % 4 := by
      have e1 : 16 * k = 4 * (4 * k) := by omega
      have e2 : 8 * k = 2 * (4 * k) := by omega
      rw [e1, e2]; exact central_binom_two_mul_mod_four (4 * k)
    have a2 : (8 * k).choose (4 * k) % 4 = (4 * k).choose (2 * k) % 4 := by
      have e1 : 8 * k = 4 * (2 * k) := by omega
      have e2 : 4 * k = 2 * (2 * k) := by omega
      rw [e1, e2]; exact central_binom_two_mul_mod_four (2 * k)
    have a3 : (4 * k).choose (2 * k) % 4 = (2 * k).choose k % 4 :=
      central_binom_two_mul_mod_four k
    omega
  have hm1 : ((4 * k + 1) * catalan (8 * k + 1)) % 4 = catalan (8 * k + 1) % 4 := by
    rw [Nat.mul_mod]; have : (4 * k + 1) % 4 = 1 := by omega
    rw [this, one_mul, Nat.mod_mod]
  have hm2 : ((8 * k + 1) * (16 * k + 1).choose (8 * k)) % 4 = (16 * k + 1).choose (8 * k) % 4 := by
    rw [Nat.mul_mod]; have : (8 * k + 1) % 4 = 1 := by omega
    rw [this, one_mul, Nat.mod_mod]
  have hm3 : ((16 * k + 1) * (16 * k).choose (8 * k)) % 4 = (16 * k).choose (8 * k) % 4 := by
    rw [Nat.mul_mod]; have : (16 * k + 1) % 4 = 1 := by omega
    rw [this, one_mul, Nat.mod_mod]
  rw [← hm1, hcat, ← hm2, hrel, hm3, h16]

private lemma four_dvd_catalan_four_mul_add_two (t : ℕ) (ht : 1 ≤ t) :
    4 ∣ catalan (4 * t + 2) := by
  -- (4t + 3) * catalan (4t + 2) = (8t + 4).choose (4t + 2) = 2 * (8t + 3).choose (4t + 1)
  have h1 : (4 * t + 3) * catalan (4 * t + 2) = 2 * (8 * t + 3).choose (4 * t + 1) := by
    have ha := succ_mul_catalan_eq_centralBinom (4 * t + 2)
    rw [Nat.centralBinom_eq_two_mul_choose] at ha
    have hb := choose_two_mul_self (4 * t + 2) (by omega)
    have e1 : 2 * (4 * t + 2) - 1 = 8 * t + 3 := by omega
    have e2 : 4 * t + 2 - 1 = 4 * t + 1 := by omega
    rw [e1, e2] at hb
    rw [hb] at ha
    linarith
  -- (4t + 2) * (8t + 3).choose (4t + 1) = (8t + 3) * (8t + 2).choose (4t + 1)
  have h2 : (4 * t + 2) * (8 * t + 3).choose (4 * t + 1) = (8 * t + 3) * (8 * t + 2).choose (4 * t + 1) := by
    have hA : (8 * t + 3).choose (4 * t + 1) * ((4 * t + 1).factorial * (4 * t + 2).factorial) = (8 * t + 3).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show 4 * t + 1 ≤ 8 * t + 3 by omega)
      have e : 8 * t + 3 - (4 * t + 1) = 4 * t + 2 := by omega
      rw [e] at this; linarith
    have hB : (8 * t + 2).choose (4 * t + 1) * ((4 * t + 1).factorial * (4 * t + 1).factorial) = (8 * t + 2).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show 4 * t + 1 ≤ 8 * t + 2 by omega)
      have e : 8 * t + 2 - (4 * t + 1) = 4 * t + 1 := by omega
      rw [e] at this; linarith
    have hf1 : (4 * t + 2).factorial = (4 * t + 2) * (4 * t + 1).factorial := Nat.factorial_succ (4 * t + 1)
    have hf2 : (8 * t + 3).factorial = (8 * t + 3) * (8 * t + 2).factorial := Nat.factorial_succ (8 * t + 2)
    have hpos : 0 < (4 * t + 1).factorial * (4 * t + 1).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (4 * t + 2) * (8 * t + 3).choose (4 * t + 1) * ((4 * t + 1).factorial * (4 * t + 1).factorial)
        = (8 * t + 3).choose (4 * t + 1) * ((4 * t + 1).factorial * ((4 * t + 2) * (4 * t + 1).factorial)) := by ring
      _ = (8 * t + 3).choose (4 * t + 1) * ((4 * t + 1).factorial * (4 * t + 2).factorial) := by rw [← hf1]
      _ = (8 * t + 3).factorial := hA
      _ = (8 * t + 3) * (8 * t + 2).factorial := hf2
      _ = (8 * t + 3) * ((8 * t + 2).choose (4 * t + 1) * ((4 * t + 1).factorial * (4 * t + 1).factorial)) := by rw [← hB]
      _ = (8 * t + 3) * (8 * t + 2).choose (4 * t + 1) * ((4 * t + 1).factorial * (4 * t + 1).factorial) := by ring
  -- (8t + 2).choose (4t + 1) = 2 * (8t + 1).choose (4t), and 2 ∣ (8t + 1).choose (4t) by two_dvd_choose_odd
  have h3 : 4 ∣ (8 * t + 2).choose (4 * t + 1) := by
    have hc := choose_two_mul_self (4 * t + 1) (by omega)
    have e1 : 2 * (4 * t + 1) = 8 * t + 2 := by omega
    have e2 : 2 * (4 * t + 1) - 1 = 8 * t + 1 := by omega
    have e3 : 4 * t + 1 - 1 = 4 * t := by omega
    rw [e2, e3, e1] at hc
    have hd := two_dvd_choose_odd (4 * t + 1) (by omega) ⟨2 * t, by omega⟩
    have e4 : 2 * (4 * t + 1) - 1 = 8 * t + 1 := by omega
    have e5 : 4 * t + 1 - 1 = 4 * t := by omega
    rw [e4, e5] at hd
    obtain ⟨q, hq⟩ := hd
    exact ⟨q, by omega⟩
  have h2dvd : 2 ∣ (8 * t + 3).choose (4 * t + 1) := by
    have hd4 : 4 ∣ (4 * t + 2) * (8 * t + 3).choose (4 * t + 1) := by
      rw [h2]; exact dvd_mul_of_dvd_right h3 _
    obtain ⟨q, hq⟩ := hd4
    have h2' : 2 ∣ (2 * t + 1) * (8 * t + 3).choose (4 * t + 1) := ⟨q, by linarith⟩
    have hcop : Nat.Coprime 2 (2 * t + 1) := by rw [Nat.prime_two.coprime_iff_not_dvd]; omega
    exact hcop.dvd_of_dvd_mul_left h2'
  have h4mul : 4 ∣ (4 * t + 3) * catalan (4 * t + 2) := by
    rw [h1]
    obtain ⟨q, hq⟩ := h2dvd
    exact ⟨q, by omega⟩
  have hcop4 : Nat.Coprime 4 (4 * t + 3) := by
    have h2c : Nat.Coprime 2 (4 * t + 3) := by rw [Nat.prime_two.coprime_iff_not_dvd]; omega
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this]; exact h2c.pow_left 2
  exact hcop4.dvd_of_dvd_mul_left h4mul

private lemma two_dvd_choose_eight_add_two_of_mod_four (k r : ℕ) (hr : r % 4 = 2 ∨ r % 4 = 3) :
    2 ∣ (8 * k + 2).choose (2 * r) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  have e1 : 8 * k + 2 = 2 * (4 * k + 1) := by omega
  rw [e1, choose_two_mul_two_mul_mod_two]
  have e2 : 4 * k + 1 = 2 * (2 * k) + 1 := by omega
  rw [e2]
  rcases hr with hr2 | hr3
  · have er : r = 2 * (2 * (r / 4) + 1) := by omega
    rw [er, choose_two_mul_succ_two_mul_mod_two]
    exact choose_two_mul_two_mul_succ_mod_two k (r / 4)
  · have er : r = 2 * (2 * (r / 4) + 1) + 1 := by omega
    rw [er, choose_two_mul_succ_two_mul_succ_mod_two]
    exact choose_two_mul_two_mul_succ_mod_two k (r / 4)

private lemma g_seq_eight_mul_add_two_mod_four (k : ℕ) (hk : 1 ≤ k) :
    g_seq (8 * k + 2) % 4 = (((2 * k).choose k % 4 : ℕ) : ℤ) := by
  unfold g_seq
  have hmem1 : 1 ∈ Icc 1 (8 * k + 2) := by simp
  rw [← Finset.add_sum_erase _ _ hmem1]
  have hrest : (4 : ℤ) ∣ ∑ r ∈ (Icc 1 (8 * k + 2)).erase 1,
      (((8 * k + 2).choose (2 * r) * (2 * r - 1).choose (r - 1) * catalan (8 * k + 2 - r) : ℕ) : ℤ) := by
    refine Finset.dvd_sum fun r hr => ?_
    simp only [mem_erase, mem_Icc] at hr
    norm_cast
    by_cases h2r : 2 * r ≤ 8 * k + 2
    · have hlt : r % 4 < 4 := Nat.mod_lt r (by omega)
      have hrm : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
      rcases hrm with h0 | h1 | h2 | h3
      · -- r % 4 = 0: 4 ∣ catalan (8k + 2 - r)
        refine dvd_mul_of_dvd_right ?_ _
        have hdiff : 8 * k + 2 - r = 4 * (2 * k - r / 4) + 2 := by omega
        rw [hdiff]
        exact four_dvd_catalan_four_mul_add_two (2 * k - r / 4) (by omega)
      · -- r % 4 = 1 (r ≥ 5): 2 ∣ C(2r-1, r-1) and 2 ∣ catalan (8k + 2 - r)
        have hA : 2 ∣ (2 * r - 1).choose (r - 1) :=
          two_dvd_choose_odd r (by omega) ⟨2 * (r / 4), by omega⟩
        have hB : 2 ∣ catalan (8 * k + 2 - r) := by
          have hdiff : 8 * k + 2 - r = 2 * (4 * k + 1 - r / 2) - 1 := by omega
          rw [hdiff]
          exact two_dvd_catalan_odd_step (4 * k + 1 - r / 2) (by omega) ⟨2 * k - r / 4, by omega⟩
        obtain ⟨a, ha⟩ := hA
        obtain ⟨b, hb⟩ := hB
        exact ⟨(8 * k + 2).choose (2 * r) * a * b, by rw [ha, hb]; ring⟩
      · -- r % 4 = 2: 2 ∣ C(8k+2, 2r) and 2 ∣ catalan (8k + 2 - r)
        have hA : 2 ∣ (8 * k + 2).choose (2 * r) :=
          two_dvd_choose_eight_add_two_of_mod_four k r (Or.inl h2)
        have hB : 2 ∣ catalan (8 * k + 2 - r) := by
          have hdiff : 8 * k + 2 - r = 2 * (4 * k + 1 - r / 2) := by omega
          rw [hdiff]
          exact two_dvd_catalan_even (4 * k + 1 - r / 2) (by omega)
        obtain ⟨a, ha⟩ := hA
        obtain ⟨b, hb⟩ := hB
        exact ⟨a * (2 * r - 1).choose (r - 1) * b, by rw [ha, hb]; ring⟩
      · -- r % 4 = 3: 2 ∣ C(8k+2, 2r) and 2 ∣ C(2r-1, r-1)
        have hA : 2 ∣ (8 * k + 2).choose (2 * r) :=
          two_dvd_choose_eight_add_two_of_mod_four k r (Or.inr h3)
        have hB : 2 ∣ (2 * r - 1).choose (r - 1) :=
          two_dvd_choose_odd r (by omega) ⟨2 * (r / 4) + 1, by omega⟩
        obtain ⟨a, ha⟩ := hA
        obtain ⟨b, hb⟩ := hB
        exact ⟨a * b * catalan (8 * k + 2 - r), by rw [ha, hb]; ring⟩
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  obtain ⟨q, hq⟩ := hrest
  rw [hq, Int.add_mul_emod_self_left]
  -- Simplify r = 1 term
  have hch2 : (8 * k + 2).choose 2 = (4 * k + 1) * (8 * k + 1) := by
    rw [Nat.choose_two_right]
    have e : (8 * k + 2) * (8 * k + 2 - 1) = 2 * ((4 * k + 1) * (8 * k + 1)) := by
      have : 8 * k + 2 - 1 = 8 * k + 1 := by omega
      rw [this]; ring
    rw [e, Nat.mul_div_cancel_left _ (by omega)]
  have h1nat : ((8 * k + 2).choose (2 * 1) * (2 * 1 - 1).choose (1 - 1) * catalan (8 * k + 2 - 1)) % 4 =
      (2 * k).choose k % 4 := by
    have e1 : 2 * 1 = 2 := rfl
    have e2 : 2 * 1 - 1 = 1 := rfl
    have e3 : 1 - 1 = 0 := rfl
    have e4 : 8 * k + 2 - 1 = 8 * k + 1 := by omega
    rw [e1, e2, e3, e4, Nat.choose_zero_right, mul_one, hch2]
    rw [Nat.mul_mod]
    have hcoeff : ((4 * k + 1) * (8 * k + 1)) % 4 = 1 := by
      have : (4 * k + 1) * (8 * k + 1) = 4 * (8 * k * k + 3 * k) + 1 := by ring
      rw [this]; omega
    rw [hcoeff, one_mul, Nat.mod_mod, catalan_eight_mul_add_one_mod_four]
  exact_mod_cast h1nat

-- ============================================================================
-- Section 5: Ballot mod 2, support of S = U^T 1, and period-8 vector y_vec
-- ============================================================================

private lemma ballot_mod_two (i k : ℕ) (hki : k ≤ i) :
    ballot i k % 2 = ((i.choose ((i - k) / 2) % 2 : ℕ) : ℤ) := by
  rw [ballotClosed_eq_ballot]
  unfold ballotClosed
  simp only [hki, ↓reduceIte]
  by_cases hlt : k < i
  · simp only [hlt, ↓reduceIte]
    rcases Nat.even_or_odd (i - k) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have e1 : i - k = 2 * t := by omega
      have e2 : i - k - 1 = 2 * (t - 1) + 1 := by omega
      have e3 : (i - k) / 2 = t := by omega
      rw [e2, e3, e1]
      have hA := choose_two_mul_two_mul_mod_two i t
      have hB := choose_two_mul_two_mul_succ_mod_two i (t - 1)
      omega
    · have e1 : i - k = 2 * t + 1 := by omega
      have e2 : i - k - 1 = 2 * t := by omega
      have e3 : (i - k) / 2 = t := by omega
      rw [e2, e3, e1]
      have hA := choose_two_mul_two_mul_succ_mod_two i t
      have hB := choose_two_mul_two_mul_mod_two i t
      omega
  · have heq : k = i := by omega
    subst heq
    simp

private lemma ballot_four_mul_add_one_mod_two (r k : ℕ) (hk : k ≤ 4 * r + 1) :
    ballot (4 * r + 1) k % 2 = (((2 * r).choose (r - (k + 2) / 4) % 2 : ℕ) : ℤ) := by
  rw [ballot_mod_two (4 * r + 1) k hk]
  congr 1
  have ha : (k + 2) / 4 ≤ r := by omega
  set a := (k + 2) / 4
  set c := (k + 2) % 4
  have hc : c < 4 := Nat.mod_lt _ (by omega)
  have hdiv : (4 * r + 1 - k) / 2 = 2 * (r - a) + (3 - c) / 2 := by omega
  rw [hdiv]
  have e4 : 4 * r + 1 = 2 * (2 * r) + 1 := by omega
  rw [e4]
  have hd : (3 - c) / 2 = 0 ∨ (3 - c) / 2 = 1 := by omega
  rcases hd with h0 | h1
  · rw [h0, add_zero]
    exact choose_two_mul_succ_two_mul_mod_two (2 * r) (r - a)
  · rw [h1]
    exact choose_two_mul_succ_two_mul_succ_mod_two (2 * r) (r - a)

private def y_vec (k : ℕ) : ℤ :=
  if k % 8 = 5 ∨ k % 8 = 6 then 1 else 0

private lemma sum_choose_lt_half (r : ℕ) (_hr : 1 ≤ r) :
    2 * (∑ s ∈ range r, (2 * r).choose s) + (2 * r).choose r = 2 ^ (2 * r) := by
  have htot := Nat.sum_range_choose (2 * r)
  have hsplit : ∑ s ∈ range (2 * r + 1), (2 * r).choose s =
      (∑ s ∈ range r, (2 * r).choose s) + (2 * r).choose r +
      ∑ s ∈ range r, (2 * r).choose (r + 1 + s) := by
    have h1 : ∑ s ∈ range (2 * r + 1), (2 * r).choose s =
        (∑ s ∈ range (r + 1), (2 * r).choose s) +
        ∑ s ∈ range r, (2 * r).choose (r + 1 + s) := by
      have e : 2 * r + 1 = (r + 1) + r := by omega
      rw [e, Finset.sum_range_add]
    rw [h1, Finset.sum_range_succ]
  have hsym : ∑ s ∈ range r, (2 * r).choose (r + 1 + s) =
      ∑ s ∈ range r, (2 * r).choose s := by
    refine Finset.sum_bij (fun s _ => r - 1 - s) ?_ ?_ ?_ ?_
    · intro s hs; simp only [mem_range] at hs ⊢; omega
    · intro s1 hs1 s2 hs2 h; simp only [mem_range] at hs1 hs2; omega
    · intro t ht; simp only [mem_range] at ht; exact ⟨r - 1 - t, by simp; omega, by omega⟩
    · intro s hs
      simp only [mem_range] at hs
      have := Nat.choose_symm (show r + 1 + s ≤ 2 * r by omega)
      have e : 2 * r - (r + 1 + s) = r - 1 - s := by omega
      rw [e] at this
      exact this.symm
  rw [hsplit, hsym] at htot
  linarith

private lemma sum_ballot_y_vec_mod_two (r N : ℕ) (hN : 4 * r + 1 ≤ N) :
    (∑ k ∈ range (N + 1), ballot (4 * r + 1) k * y_vec k) % 2 =
    if r = 0 then 0 else ((((2 * r).choose r / 2) % 2 : ℕ) : ℤ) := by
  -- Restrict sum from range (N + 1) to range (4 * r + 2)
  have htrunc : ∑ k ∈ range (N + 1), ballot (4 * r + 1) k * y_vec k =
      ∑ k ∈ range (4 * r + 2), ballot (4 * r + 1) k * y_vec k := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro k hk hkn
    simp only [mem_range] at hk hkn
    rw [ballot_eq_zero_of_lt (4 * r + 1) k (by omega), zero_mul]
  rw [htrunc]
  cases r with
  | zero =>
    simp [y_vec, Finset.sum_range_succ]
  | succ r' =>
    set r := r' + 1
    have hr : 1 ≤ r := by omega
    simp only [show r ≠ 0 by omega, ↓reduceIte]
    -- Replace each term by ((2 * r).choose (r - (k + 2) / 4)) * y_vec k mod 2
    have hmod : (∑ k ∈ range (4 * r + 2), ballot (4 * r + 1) k * y_vec k) % 2 =
        (∑ k ∈ range (4 * r + 2), (((2 * r).choose (r - (k + 2) / 4) : ℕ) : ℤ) * y_vec k) % 2 := by
      rw [Finset.sum_int_mod]
      conv_rhs => rw [Finset.sum_int_mod]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [mem_range] at hk
      rw [Int.mul_emod, ballot_four_mul_add_one_mod_two r k (by omega), Int.natCast_emod, Nat.cast_ofNat, ← Int.mul_emod]
    rw [hmod]
    -- Biject nonzero terms {k < 4r+2 : k%8 = 5 ∨ k%8 = 6} with s ∈ range r via s = r - (k + 2) / 4
    have hbij : ∑ k ∈ range (4 * r + 2), (((2 * r).choose (r - (k + 2) / 4) : ℕ) : ℤ) * y_vec k =
        ∑ s ∈ range r, (((2 * r).choose s : ℕ) : ℤ) := by
      have hfilt : ∑ k ∈ range (4 * r + 2), (((2 * r).choose (r - (k + 2) / 4) : ℕ) : ℤ) * y_vec k =
          ∑ k ∈ (range (4 * r + 2)).filter (fun k => k % 8 = 5 ∨ k % 8 = 6),
            (((2 * r).choose (r - (k + 2) / 4) : ℕ) : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (range (4 * r + 2)) (fun k => k % 8 = 5 ∨ k % 8 = 6)]
        have hzero : ∑ k ∈ (range (4 * r + 2)).filter (fun k => ¬(k % 8 = 5 ∨ k % 8 = 6)),
            (((2 * r).choose (r - (k + 2) / 4) : ℕ) : ℤ) * y_vec k = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          simp only [mem_filter] at hk
          simp [y_vec, hk.2]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [mem_filter] at hk
        simp [y_vec, hk.2]
      rw [hfilt]
      refine Finset.sum_bij (fun k _ => r - (k + 2) / 4) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [mem_filter, mem_range] at hk ⊢
        omega
      · intro k1 hk1 k2 hk2 h
        simp only [mem_filter, mem_range] at hk1 hk2
        omega
      · intro s hs
        simp only [mem_range] at hs
        -- a = r - s ∈ [1, r]. If a is odd (a = 2b + 1), take k = 4a + 1 = 8b + 5.
        -- If a is even (a = 2b + 2), take k = 4a - 2 = 8b + 6.
        by_cases hodd : (r - s) % 2 = 1
        · refine ⟨4 * (r - s) + 1, ?_, ?_⟩
          · simp only [mem_filter, mem_range]; omega
          · omega
        · refine ⟨4 * (r - s) - 2, ?_, ?_⟩
          · simp only [mem_filter, mem_range]; omega
          · omega
      · intro k _; rfl
    rw [hbij]
    -- Now use 2 * (∑ s ∈ range r, (2r).choose s) + (2r).choose r = 2^(2r)
    have hsum := sum_choose_lt_half r hr
    have h2dvd : 2 ∣ (2 * r).choose r := by
      rw [choose_two_mul_self r hr]; exact dvd_mul_right 2 _
    have hpow : 4 ∣ 2 ^ (2 * r) := by
      have e : 2 ^ (2 * r) = 4 * 2 ^ (2 * r - 2) := by
        have h2r : 2 * r = 2 + (2 * r - 2) := by omega
        rw [h2r, pow_add]; norm_num
      exact ⟨2 ^ (2 * r - 2), e⟩
    have hnat : (∑ s ∈ range r, (2 * r).choose s) % 2 = ((2 * r).choose r / 2) % 2 := by
      obtain ⟨c, hc⟩ := h2dvd
      obtain ⟨p, hp⟩ := hpow
      have hdiv : (2 * r).choose r / 2 = c := by rw [hc, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv]
      omega
    have hcast : (∑ s ∈ range r, (((2 * r).choose s : ℕ) : ℤ)) =
        ((∑ s ∈ range r, (2 * r).choose s : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast]
    exact_mod_cast hnat

private lemma sum_y_vec_mod_two (m : ℕ) :
    (∑ k ∈ range (4 * m + 2), y_vec k) % 2 = ((m % 2 : ℕ) : ℤ) := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Nat.zero_mod, Nat.cast_zero, Finset.sum_range_succ, y_vec]
    decide
  | succ m' ih =>
    have e : 4 * (m' + 1) + 2 = (4 * m' + 2) + 4 := by omega
    rw [e, Finset.sum_range_add]
    have h4 : ∑ x ∈ range 4, y_vec (4 * m' + 2 + x) = 1 := by
      have h0 : 4 * m' + 2 + 0 = 4 * m' + 2 := by omega
      have h1 : 4 * m' + 2 + 1 = 4 * m' + 3 := by omega
      have h2 : 4 * m' + 2 + 2 = 4 * m' + 4 := by omega
      have h3 : 4 * m' + 2 + 3 = 4 * m' + 5 := by omega
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [h0, h1, h2, h3, y_vec]
      rcases Nat.even_or_odd m' with ⟨q, hq⟩ | ⟨q, hq⟩
      · subst hq
        have a0 : ¬ ((4 * (q + q) + 2) % 8 = 5 ∨ (4 * (q + q) + 2) % 8 = 6) := by omega
        have a1 : ¬ ((4 * (q + q) + 3) % 8 = 5 ∨ (4 * (q + q) + 3) % 8 = 6) := by omega
        have a2 : ¬ ((4 * (q + q) + 4) % 8 = 5 ∨ (4 * (q + q) + 4) % 8 = 6) := by omega
        have a3 : (4 * (q + q) + 5) % 8 = 5 ∨ (4 * (q + q) + 5) % 8 = 6 := by omega
        simp [a0, a1, a2, a3]
      · subst hq
        have a0 : (4 * (2 * q + 1) + 2) % 8 = 5 ∨ (4 * (2 * q + 1) + 2) % 8 = 6 := by omega
        have a1 : ¬ ((4 * (2 * q + 1) + 3) % 8 = 5 ∨ (4 * (2 * q + 1) + 3) % 8 = 6) := by omega
        have a2 : ¬ ((4 * (2 * q + 1) + 4) % 8 = 5 ∨ (4 * (2 * q + 1) + 4) % 8 = 6) := by omega
        have a3 : ¬ ((4 * (2 * q + 1) + 5) % 8 = 5 ∨ (4 * (2 * q + 1) + 5) % 8 = 6) := by omega
        simp [a0, a1, a2, a3]
    rw [h4, Int.add_emod, ih]
    rcases Nat.mod_two_eq_zero_or_one m' with hm | hm
    · have hm1 : (m' + 1) % 2 = 1 := by omega
      rw [hm, hm1]; norm_num
    · have hm1 : (m' + 1) % 2 = 0 := by omega
      rw [hm, hm1]; norm_num

private lemma w_vec_sq_mod_four (k : ℕ) :
    (w_vec k) ^ 2 % 4 = if k % 4 = 1 ∨ k % 4 = 2 then 1 else 0 := by
  cases k with
  | zero => simp [w_vec]
  | succ m =>
    simp only [w_vec, Nat.succ_ne_zero, ↓reduceIte]
    have hsign : ((-1 : ℤ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hmul : ((-1 : ℤ) ^ (m + 1 - 1) * (((m + 1) * (m + 1 + 1) / 2 : ℕ) : ℤ)) ^ 2 =
        ((((m + 1) * (m + 2) / 2) ^ 2 : ℕ) : ℤ) := by
      have e1 : m + 1 - 1 = m := rfl
      have e2 : m + 1 + 1 = m + 2 := rfl
      rw [e1, e2, mul_pow, hsign, one_mul]
      push_cast; rfl
    rw [hmul]
    have htri : ((m + 1) * (m + 2) / 2) % 2 = if (m + 1) % 4 = 1 ∨ (m + 1) % 4 = 2 then 1 else 0 := by
      have hq : m + 1 = 4 * ((m + 1) / 4) + (m + 1) % 4 := (Nat.div_add_mod (m + 1) 4).symm
      have hlt : (m + 1) % 4 < 4 := Nat.mod_lt _ (by omega)
      set r := (m + 1) % 4
      set q := (m + 1) / 4
      have hmul2 : (m + 1) * (m + 2) = (4 * q + r) * (4 * q + r + 1) := by rw [← hq]
      rw [hmul2]
      interval_cases r
      · have e : (4 * q + 0) * (4 * q + 0 + 1) = 2 * (2 * (q * (4 * q + 1))) := by ring
        rw [e, Nat.mul_div_cancel_left _ (by omega)]; simp
      · have e : (4 * q + 1) * (4 * q + 1 + 1) = 2 * (2 * (4 * q * q + 3 * q) + 1) := by ring
        rw [e, Nat.mul_div_cancel_left _ (by omega)]; simp
      · have e : (4 * q + 2) * (4 * q + 2 + 1) = 2 * (2 * (4 * q * q + 5 * q + 1) + 1) := by ring
        rw [e, Nat.mul_div_cancel_left _ (by omega)]; simp
      · have e : (4 * q + 3) * (4 * q + 3 + 1) = 2 * (2 * ((4 * q + 3) * (q + 1))) := by ring
        rw [e, Nat.mul_div_cancel_left _ (by omega)]; simp
    have hsq := sq_mod_four_eq_mod_two ((m + 1) * (m + 2) / 2)
    rw [htri] at hsq
    split_ifs at hsq ⊢ <;> exact_mod_cast hsq

private lemma sum_w_vec_sq_mod_four (m : ℕ) :
    (∑ k ∈ range (4 * m + 2), (w_vec k) ^ 2) % 4 = ((2 * m + 1) % 4 : ℤ) := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Finset.sum_range_succ, w_vec]
    norm_num
  | succ m' ih =>
    have e : 4 * (m' + 1) + 2 = (4 * m' + 2) + 4 := by omega
    rw [e, Finset.sum_range_add, Int.add_emod, ih]
    have h4 : (∑ x ∈ range 4, (w_vec (4 * m' + 2 + x)) ^ 2) % 4 = 2 := by
      rw [Finset.sum_int_mod]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 := w_vec_sq_mod_four (4 * m' + 2 + 0)
      have h1 := w_vec_sq_mod_four (4 * m' + 2 + 1)
      have h2 := w_vec_sq_mod_four (4 * m' + 2 + 2)
      have h3 := w_vec_sq_mod_four (4 * m' + 2 + 3)
      have c0 : (4 * m' + 2 + 0) % 4 = 1 ∨ (4 * m' + 2 + 0) % 4 = 2 := by omega
      have c1 : ¬ ((4 * m' + 2 + 1) % 4 = 1 ∨ (4 * m' + 2 + 1) % 4 = 2) := by omega
      have c2 : ¬ ((4 * m' + 2 + 2) % 4 = 1 ∨ (4 * m' + 2 + 2) % 4 = 2) := by omega
      have c3 : (4 * m' + 2 + 3) % 4 = 1 ∨ (4 * m' + 2 + 3) % 4 = 2 := by omega
      simp only [c0, c1, c2, c3, ↓reduceIte] at h0 h1 h2 h3
      rw [h0, h1, h2, h3]
      norm_num
    rw [h4]
    omega

-- Solve the upper-triangular system ∑_{r=a}^m C(2r, r - a) * s(m - r) ≡ 1 (mod 2)
private def s_coeff (m : ℕ) : ℕ → ℤ
  | d => 1 - ∑ t : Fin d, (((2 * (m - t.val)).choose (d - t.val) : ℕ) : ℤ) * s_coeff m t.val
termination_by d => d
decreasing_by exact t.isLt

private lemma sum_s_coeff_eq_one (m d : ℕ) :
    ∑ t ∈ range (d + 1), (((2 * (m - t)).choose (d - t) : ℕ) : ℤ) * s_coeff m t = 1 := by
  rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right]
  simp only [Nat.cast_one, one_mul]
  conv_lhs => rhs; unfold s_coeff
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun t => (((2 * (m - t)).choose (d - t) : ℕ) : ℤ) * s_coeff m t) d]
  ring

private lemma col_sum_U_mod_two_eq_zero (m : ℕ)
    (B U : Matrix (Fin (4 * m + 2)) (Fin (4 * m + 2)) ℤ)
    (hB : B = Matrix.of fun i j => ballot i.val j.val)
    (hUB : U * B = 1) (hBU : B * U = 1) :
    ∀ i : Fin (4 * m + 2), i.val % 4 ≠ 1 → (∑ k : Fin (4 * m + 2), U k i) % 2 = 0 := by
  let S : Fin (4 * m + 2) → ℤ := fun i => ∑ k : Fin (4 * m + 2), U k i
  let S' : Fin (4 * m + 2) → ℤ := fun i =>
    if i.val % 4 = 1 then s_coeff m (m - i.val / 4) else 0
  have hBTS : ∀ k : Fin (4 * m + 2), Bᵀ.mulVec S k = 1 := by
    intro k
    have hBTUT : Bᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUB, Matrix.transpose_one]
    have hS : S = Uᵀ.mulVec (fun _ => 1) := by
      ext i
      simp [S, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [hS, Matrix.mulVec_mulVec, hBTUT, Matrix.one_mulVec]
  have hBTS' : ∀ k : Fin (4 * m + 2), (Bᵀ.mulVec S' k) % 2 = 1 := by
    intro k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hB, Matrix.of_apply, S']
    -- Restrict sum to i with i.val % 4 = 1, i.e., i.val = 4 * r + 1 with r ∈ range (m + 1)
    have hsum1 : ∑ i : Fin (4 * m + 2), ballot i.val k.val * (if i.val % 4 = 1 then s_coeff m (m - i.val / 4) else 0) =
        ∑ r ∈ range (m + 1), ballot (4 * r + 1) k.val * s_coeff m (m - r) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (4 * m + 2) => i.val % 4 = 1)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (4 * m + 2) => ¬(i.val % 4 = 1)),
          ballot i.val k.val * (if i.val % 4 = 1 then s_coeff m (m - i.val / 4) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [mem_filter] at hi
        simp [hi.2]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun i _ => i.val / 4) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi; simp only [mem_range]; omega
      · intro i1 hi1 i2 hi2 h
        simp only [mem_filter, mem_univ, true_and] at hi1 hi2
        exact Fin.ext (by omega)
      · intro r hr
        simp only [mem_range] at hr
        refine ⟨⟨4 * r + 1, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [mem_filter, mem_univ, true_and]; omega
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        have heq : 4 * (i.val / 4) + 1 = i.val := by omega
        simp [hi, heq]
    rw [hsum1]
    set a := (k.val + 2) / 4
    have ha : a ≤ m := by omega
    -- Terms with r < a have 4*r + 1 < k.val so ballot (4*r + 1) k.val = 0
    -- Reindex r = m - t for t ∈ range (m - a + 1)
    have hsum2 : ∑ r ∈ range (m + 1), ballot (4 * r + 1) k.val * s_coeff m (m - r) =
        ∑ t ∈ range (m - a + 1), ballot (4 * (m - t) + 1) k.val * s_coeff m t := by
      symm
      refine Finset.sum_bij_ne_zero (fun t _ _ => m - t) ?_ ?_ ?_ ?_
      · intro t ht _; simp only [mem_range] at ht ⊢; omega
      · intro t1 ht1 _ t2 ht2 _ h; simp only [mem_range] at ht1 ht2; omega
      · intro r hr hnz
        simp only [mem_range] at hr
        have hra : a ≤ r := by
          by_contra hlt
          have hkl : 4 * r + 1 < k.val := by omega
          rw [ballot_eq_zero_of_lt (4 * r + 1) k.val hkl, zero_mul] at hnz
          exact hnz rfl
        refine ⟨m - r, by simp only [mem_range]; omega, ?_, by omega⟩
        have heq : m - (m - r) = r := by omega
        rw [heq]; exact hnz
      · intro t ht _
        simp only [mem_range] at ht
        have heq : m - (m - t) = t := by omega
        rw [heq]
    rw [hsum2, Finset.sum_int_mod]
    have hcong : ∑ t ∈ range (m - a + 1), (ballot (4 * (m - t) + 1) k.val * s_coeff m t) % 2 =
        ∑ t ∈ range (m - a + 1), ((((2 * (m - t)).choose (m - a - t) : ℕ) : ℤ) * s_coeff m t) % 2 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [mem_range] at ht
      have hk : k.val ≤ 4 * (m - t) + 1 := by omega
      rw [Int.mul_emod, ballot_four_mul_add_one_mod_two (m - t) k.val hk, Int.natCast_emod, Nat.cast_ofNat, ← Int.mul_emod]
      have hsub : m - t - (k.val + 2) / 4 = m - a - t := by omega
      rw [hsub]
    rw [hcong, ← Finset.sum_int_mod, sum_s_coeff_eq_one m (m - a)]
    norm_num
  -- Now Bᵀ * (S - S') is divisible by 2 in every entry, so S - S' = Uᵀ * (Bᵀ * (S - S')) is too!
  have hdiff : ∀ k : Fin (4 * m + 2), (2 : ℤ) ∣ Bᵀ.mulVec (S - S') k := by
    intro k
    have hlin : Bᵀ.mulVec (S - S') k = Bᵀ.mulVec S k - Bᵀ.mulVec S' k := by
      simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [hlin, hBTS k]
    have h2 := hBTS' k
    omega
  have hUTBT : Uᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, hBU, Matrix.transpose_one]
  intro i hi
  have hSS' : (S - S') i = Uᵀ.mulVec (Bᵀ.mulVec (S - S')) i := by
    rw [Matrix.mulVec_mulVec, hUTBT, Matrix.one_mulVec]
  have hdvd : (2 : ℤ) ∣ (S - S') i := by
    rw [hSS']
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hdiff k) _
  have hS'0 : S' i = 0 := by simp [S', hi]
  have : (S - S') i = S i := by simp [hS'0]
  rw [this] at hdvd
  exact Int.emod_eq_zero_of_dvd hdvd

-- ============================================================================
-- Section 6: det(1 + 2 • X) mod 8 and cancellation of t_2
-- ============================================================================

private lemma prod_one_add_two_mod_eight {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℤ) :
    (∏ i ∈ s, (1 + 2 * f i)) % 8 =
    (1 + 2 * ∑ i ∈ s, f i +
      4 * ∑ p ∈ (s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2), f p.1 * f p.2) % 8 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [Int.mul_emod, ih, ← Int.mul_emod]
    -- Relate pairs in (insert a s) ×ˢ (insert a s) with p.1 < p.2 to pairs in s ×ˢ s plus pairs involving a
    have hpairs : ∑ p ∈ ((insert a s) ×ˢ (insert a s)).filter (fun p : Fin n × Fin n => p.1 < p.2), f p.1 * f p.2 =
        (∑ p ∈ (s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2), f p.1 * f p.2) +
        f a * ∑ b ∈ s, f b := by
      -- Partition into {p ∈ s ×ˢ s | p.1 < p.2}, {(a, b) | b ∈ s, a < b}, {(b, a) | b ∈ s, b < a}
      have hset : ((insert a s) ×ˢ (insert a s)).filter (fun p : Fin n × Fin n => p.1 < p.2) =
          ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2)) ∪
          ((s.filter (fun b => a < b)).image (fun b => (a, b)) ∪
           (s.filter (fun b => b < a)).image (fun b => (b, a))) := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_product, mem_insert, mem_union, mem_image]
        constructor
        · rintro ⟨⟨rfl | hx, rfl | hy⟩, hlt⟩
          · exact absurd hlt (lt_irrefl _)
          · exact Or.inr (Or.inl ⟨y, ⟨hy, hlt⟩, rfl⟩)
          · exact Or.inr (Or.inr ⟨x, ⟨hx, hlt⟩, rfl⟩)
          · exact Or.inl ⟨⟨hx, hy⟩, hlt⟩
        · rintro (⟨⟨hx, hy⟩, hlt⟩ | ⟨b, ⟨hb, hlt⟩, h⟩ | ⟨b, ⟨hb, hlt⟩, h⟩)
          · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hlt⟩
          · cases h; exact ⟨⟨Or.inl rfl, Or.inr hb⟩, hlt⟩
          · cases h; exact ⟨⟨Or.inr hb, Or.inl rfl⟩, hlt⟩
      have hdisj1 : Disjoint
          ((s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2))
          ((s.filter (fun b => a < b)).image (fun b => (a, b)) ∪
           (s.filter (fun b => b < a)).image (fun b => (b, a))) := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [mem_filter, mem_product] at h1
        simp only [mem_union, mem_image, mem_filter] at h2
        rcases h2 with ⟨b, _, h⟩ | ⟨b, _, h⟩
        · cases h; exact ha h1.1.1
        · cases h; exact ha h1.1.2
      have hdisj2 : Disjoint
          ((s.filter (fun b => a < b)).image (fun b => (a, b)))
          ((s.filter (fun b => b < a)).image (fun b => (b, a))) := by
        rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2
        simp only [mem_image, mem_filter] at h1 h2
        obtain ⟨b1, hb1, e1⟩ := h1
        obtain ⟨b2, hb2, e2⟩ := h2
        cases e1; cases e2
        exact lt_irrefl _ hb1.2
      rw [hset, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      congr 1
      rw [Finset.sum_image (fun b1 _ b2 _ h => (Prod.mk.inj h).2),
          Finset.sum_image (fun b1 _ b2 _ h => (Prod.mk.inj h).1)]
      have hcomm : ∑ b ∈ s.filter (fun b => b < a), f b * f a =
          ∑ b ∈ s.filter (fun b => b < a), f a * f b :=
        Finset.sum_congr rfl fun b _ => mul_comm _ _
      rw [hcomm, ← Finset.sum_union]
      · have hpart : s.filter (fun b => a < b) ∪ s.filter (fun b => b < a) = s := by
          ext b
          simp only [mem_union, mem_filter]
          constructor
          · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
          · intro hb
            have hne : b ≠ a := fun h => ha (h ▸ hb)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inr ⟨hb, hlt⟩
            · exact Or.inl ⟨hb, hgt⟩
        rw [hpart, Finset.mul_sum]
      · rw [Finset.disjoint_left]
        intro b h1 h2
        simp only [mem_filter] at h1 h2
        exact lt_asymm h1.2 h2.2
    rw [hpairs]
    set S := ∑ i ∈ s, f i
    set E := ∑ p ∈ (s ×ˢ s).filter (fun p : Fin n × Fin n => p.1 < p.2), f p.1 * f p.2
    have hexp : (1 + 2 * f a) * (1 + 2 * S + 4 * E) =
        (1 + 2 * (f a + S) + 4 * (E + f a * S)) + 8 * (f a * E) := by ring
    rw [hexp]
    omega

private lemma det_one_add_two_smul_mod_eight {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) :
    (1 + (2 : ℤ) • X).det % 8 =
    (1 + 2 * Matrix.trace X +
      4 * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2),
        (X p.1 p.1 * X p.2 p.2 - X p.1 p.2 * X p.2 p.1)) % 8 := by
  classical
  rw [Matrix.det_apply]
  let pairs : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  let swaps : Finset (Equiv.Perm (Fin n)) := pairs.image (fun p => Equiv.swap p.1 p.2)
  have h1_not_swap : (1 : Equiv.Perm (Fin n)) ∉ swaps := by
    simp only [swaps, mem_image, pairs, mem_filter, mem_product, mem_univ, true_and]
    rintro ⟨⟨i, j⟩, hij, h⟩
    have := Equiv.congr_fun h i
    simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at this
    exact ne_of_lt hij this.symm
  -- Split univ into {1}, swaps, and the rest (support card ≥ 3)
  let keep : Finset (Equiv.Perm (Fin n)) := insert 1 swaps
  have hsub : keep ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hsub]
  -- Show every σ ∈ univ \ keep has at least 3 moved points, hence 8 ∣ term(σ)
  have hrest : (8 : ℤ) ∣ ∑ σ ∈ Finset.univ \ keep,
      Equiv.Perm.sign σ • ∏ i : Fin n, (1 + (2 : ℤ) • X) (σ i) i := by
    refine Finset.dvd_sum fun σ hσ => ?_
    simp only [mem_sdiff, mem_univ, true_and, keep, mem_insert, not_or] at hσ
    obtain ⟨hne1, hnswap⟩ := hσ
    let supp := Finset.univ.filter (fun i : Fin n => σ i ≠ i)
    have hge3 : 3 ≤ supp.card := by
      by_contra hlt
      have hle2 : supp.card ≤ 2 := by omega
      have hex : ∃ a : Fin n, σ a ≠ a := by
        by_contra hall; push Not at hall; exact hne1 (Equiv.ext hall)
      obtain ⟨a, ha⟩ := hex
      have ha_mem : a ∈ supp := by simp [supp, ha]
      have hba : σ a ≠ a := ha
      have hsb : σ (σ a) ≠ σ a := fun h => ha (σ.injective h)
      have hb_mem : σ a ∈ supp := by simp [supp, hsb]
      have hsub2 : ({a, σ a} : Finset (Fin n)) ⊆ supp := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hcard2 : ({a, σ a} : Finset (Fin n)).card = 2 := Finset.card_pair hba.symm
      have hcard_eq : supp.card = 2 := le_antisymm hle2 (hcard2 ▸ Finset.card_le_card hsub2)
      have hsupp_eq : supp = {a, σ a} := (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
      -- So σ(σ a) ∈ {a, σ a}, and σ(σ a) ≠ σ a, hence σ(σ a) = a!
      have hss_mem : σ (σ a) ∈ supp := by
        simp only [supp, mem_filter, mem_univ, true_and]
        intro h; exact hsb (σ.injective h)
      rw [hsupp_eq, mem_insert, mem_singleton] at hss_mem
      have hssa : σ (σ a) = a := hss_mem.resolve_right hsb
      -- Therefore σ = Equiv.swap a (σ a)
      have hσ_eq : σ = Equiv.swap a (σ a) := by
        ext x
        by_cases hxa : x = a
        · subst hxa; simp
        · by_cases hxb : x = σ a
          · subst hxb; rw [hssa, Equiv.swap_apply_right]
          · have hx_not : x ∉ supp := by rw [hsupp_eq]; simp [hxa, hxb]
            simp only [supp, mem_filter, mem_univ, true_and, not_not] at hx_not
            rw [hx_not, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      -- Contradiction with hnswap
      apply hnswap
      simp only [swaps, mem_image, pairs, mem_filter, mem_product, mem_univ, true_and]
      rcases lt_or_gt_of_ne hba.symm with hlt' | hgt'
      · exact ⟨(a, σ a), hlt', hσ_eq.symm⟩
      · exact ⟨(σ a, a), hgt', by rw [Equiv.swap_comm, ← hσ_eq]⟩
    -- Extract 3 distinct elements a, b, c ∈ supp
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < supp.card)
    let s1 := supp.erase a
    have hs1_sub : s1 ⊆ supp := Finset.erase_subset _ _
    have hs1_not : a ∉ s1 := Finset.notMem_erase _ _
    have hcard1 : 2 ≤ s1.card := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < s1.card)
    have hcard_s2 : 1 ≤ (s1.erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (s1.erase b).card)
    have hba : b ≠ a := fun h => hs1_not (h ▸ hb)
    have hca : c ≠ a := fun h => hs1_not (h ▸ (Finset.erase_subset _ _ hc))
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have h2 : ∀ x ∈ supp, (2 : ℤ) ∣ (1 + (2 : ℤ) • X) (σ x) x := by
      intro x hx
      simp only [supp, mem_filter, mem_univ, true_and] at hx
      simp only [Matrix.add_apply, Matrix.one_apply, hx, ↓reduceIte, zero_add,
        Matrix.smul_apply, smul_eq_mul]
      exact dvd_mul_right (2 : ℤ) _
    have h2a := h2 a ha
    have h2b := h2 b (hs1_sub hb)
    have h2c := h2 c (hs1_sub (Finset.erase_subset _ _ hc))
    have h8 : (8 : ℤ) ∣ ∏ k : Fin n, (1 + (2 : ℤ) • X) (σ k) k := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      have hb_m : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_m]
      have hc_m : c ∈ (Finset.univ.erase a).erase b :=
        Finset.mem_erase.mpr ⟨hcb, Finset.mem_erase.mpr ⟨hca, Finset.mem_univ _⟩⟩
      rw [← Finset.mul_prod_erase ((Finset.univ.erase a).erase b) _ hc_m]
      obtain ⟨qa, hqa⟩ := h2a
      obtain ⟨qb, hqb⟩ := h2b
      obtain ⟨qc, hqc⟩ := h2c
      rw [hqa, hqb, hqc]
      exact ⟨qa * qb * qc * ∏ x ∈ ((Finset.univ.erase a).erase b).erase c, (1 + (2 : ℤ) • X) (σ x) x, by ring⟩
    rw [Units.smul_def, zsmul_eq_mul]
    exact dvd_mul_of_dvd_right h8 _
  obtain ⟨q, hq⟩ := hrest
  rw [hq, add_comm, Int.add_mul_emod_self_left]
  -- Now evaluate ∑ σ ∈ keep = term(1) + ∑ σ ∈ swaps term(σ)
  rw [Finset.sum_insert h1_not_swap]
  have hterm1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) • ∏ i : Fin n, (1 + (2 : ℤ) • X) ((1 : Equiv.Perm (Fin n)) i) i =
      ∏ i : Fin n, (1 + 2 * X i i) := by
    simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq,
      Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
  rw [hterm1]
  -- Evaluate sum over swaps
  have hinj : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs, Equiv.swap p1.1 p1.2 = Equiv.swap p2.1 p2.2 → p1 = p2 := by
    intro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 h
    simp only [pairs, mem_filter, mem_product, mem_univ, true_and] at hp1 hp2
    have h1 := Equiv.congr_fun h a1
    simp only [Equiv.swap_apply_left] at h1
    by_cases ha : a1 = a2
    · subst ha
      rw [Equiv.swap_apply_left] at h1
      exact Prod.ext rfl h1
    · by_cases hb : a1 = b2
      · subst hb
        rw [Equiv.swap_apply_right] at h1
        exact absurd (lt_trans hp1 (h1 ▸ hp2)) (lt_irrefl a1)
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb] at h1
        exact absurd h1 (ne_of_gt hp1)
  have hswaps_mod : (∑ σ ∈ swaps, Equiv.Perm.sign σ • ∏ i : Fin n, (1 + (2 : ℤ) • X) (σ i) i) % 8 =
      (∑ p ∈ pairs, (-(4 * (X p.1 p.2 * X p.2 p.1)))) % 8 := by
    rw [Finset.sum_image hinj]
    rw [Finset.sum_int_mod]
    conv_rhs => rw [Finset.sum_int_mod]
    congr 1
    refine Finset.sum_congr rfl fun ⟨a, b⟩ hp => ?_
    simp only [pairs, mem_filter, mem_product, mem_univ, true_and] at hp
    have hne : a ≠ b := ne_of_lt hp
    rw [Equiv.Perm.sign_swap hne, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul]
    -- Factor out i = a and i = b from the product
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem]
    have ha_val : (1 + (2 : ℤ) • X) (Equiv.swap a b a) a = 2 * X b a := by
      simp only [Equiv.swap_apply_left, Matrix.add_apply, Matrix.one_apply, hne.symm,
        ↓reduceIte, zero_add, Matrix.smul_apply, smul_eq_mul]
    have hb_val : (1 + (2 : ℤ) • X) (Equiv.swap a b b) b = 2 * X a b := by
      simp only [Equiv.swap_apply_right, Matrix.add_apply, Matrix.one_apply, hne,
        ↓reduceIte, zero_add, Matrix.smul_apply, smul_eq_mul]
    rw [ha_val, hb_val]
    have hprod_odd : (∏ x ∈ (Finset.univ.erase a).erase b, (1 + (2 : ℤ) • X) (Equiv.swap a b x) x) % 2 = 1 := by
      have hcongr : ∏ x ∈ (Finset.univ.erase a).erase b, (1 + (2 : ℤ) • X) (Equiv.swap a b x) x =
          ∏ x ∈ (Finset.univ.erase a).erase b, (1 + 2 * X x x) := by
        refine Finset.prod_congr rfl fun x hx => ?_
        simp only [mem_erase] at hx
        rw [Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1]
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [hcongr]
      clear hcongr
      induction ((Finset.univ.erase a).erase b) using Finset.induction with
      | empty => simp
      | insert x s hxs ihs =>
        rw [Finset.prod_insert hxs, Int.mul_emod, ihs]
        omega
    set P := ∏ x ∈ (Finset.univ.erase a).erase b, (1 + (2 : ℤ) • X) (Equiv.swap a b x) x
    obtain ⟨t, ht⟩ : ∃ t : ℤ, P = 2 * t + 1 := ⟨P / 2, by omega⟩
    rw [ht]
    have hexp : -(2 * X b a * (2 * X a b * (2 * t + 1))) =
        -(4 * (X a b * X b a)) - 8 * (X a b * X b a * t) := by ring
    dsimp only
    rw [hexp]; omega
  rw [Int.add_emod, prod_one_add_two_mod_eight, hswaps_mod, ← Int.add_emod]
  have hcomb : (1 + 2 * ∑ i : Fin n, X i i + 4 * ∑ p ∈ pairs, X p.1 p.1 * X p.2 p.2) +
      ∑ p ∈ pairs, -(4 * (X p.1 p.2 * X p.2 p.1)) =
      1 + 2 * Matrix.trace X + 4 * ∑ p ∈ pairs, (X p.1 p.1 * X p.2 p.2 - X p.1 p.2 * X p.2 p.1) := by
    have htr : Matrix.trace X = ∑ i : Fin n, X i i := rfl
    have hsum : 4 * ∑ p ∈ pairs, X p.1 p.1 * X p.2 p.2 + ∑ p ∈ pairs, -(4 * (X p.1 p.2 * X p.2 p.1)) =
        4 * ∑ p ∈ pairs, (X p.1 p.1 * X p.2 p.2 - X p.1 p.2 * X p.2 p.1) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    linarith [htr, hsum]
  rw [hcomb]

private lemma det_conj_mod_eight {n : ℕ} (hn : 1 < n)
    (U G : Matrix (Fin n) (Fin n) ℤ)
    (hGsym : ∀ i j, G i j = G j i)
    (hGdiag : ∀ i : Fin n, G i i % 2 = if i.val = 1 then 1 else 0) :
    (1 + (2 : ℤ) • (U * G * Uᵀ)).det % 8 =
    (1 + 2 * ∑ i : Fin n, G i i * (∑ k : Fin n, U k i ^ 2) +
      4 * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2),
        G p.1 p.2 * (∑ k : Fin n, U k p.1) * (∑ k : Fin n, U k p.2)) % 8 := by
  let X := U * G * Uᵀ
  let pairs : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  let idx1 : Fin n := ⟨1, hn⟩
  rw [det_one_add_two_smul_mod_eight X]
  -- 1. Decompose trace X = A + 2 * t2
  have htr_eq : Matrix.trace X =
      (∑ i : Fin n, G i i * (∑ k : Fin n, U k i ^ 2)) +
      2 * ∑ p ∈ pairs, G p.1 p.2 * (∑ k : Fin n, U k p.1 * U k p.2) := by
    have h1 : Matrix.trace X = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, U k i * G i j * U k j := by
      simp only [Matrix.trace, Matrix.diag, X, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [h1]
    have hswap : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, U k i * G i j * U k j =
        ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          G p.1 p.2 * (∑ k : Fin n, U k p.1 * U k p.2) := by
      trans (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, U k i * G i j * U k j)
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    rw [hswap]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ) (fun p : Fin n × Fin n => p.1 = p.2)]
    have hdiag : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 = p.2),
        G p.1 p.2 * (∑ k : Fin n, U k p.1 * U k p.2) =
        ∑ i : Fin n, G i i * (∑ k : Fin n, U k i ^ 2) := by
      symm
      refine Finset.sum_bij (fun i _ => (i, i)) ?_ ?_ ?_ ?_
      · intro i _; simp
      · intro i1 _ i2 _ h; simpa using h
      · intro p hp; simp only [mem_filter, mem_product, mem_univ, true_and] at hp
        exact ⟨p.1, mem_univ _, Prod.ext rfl hp⟩
      · intro i _; simp only [sq]
    have hoff : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => ¬(p.1 = p.2)),
        G p.1 p.2 * (∑ k : Fin n, U k p.1 * U k p.2) =
        2 * ∑ p ∈ pairs, G p.1 p.2 * (∑ k : Fin n, U k p.1 * U k p.2) := by
      have hpart : (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => ¬(p.1 = p.2)) =
          pairs ∪ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1) := by
        ext ⟨i, j⟩; simp only [pairs, mem_filter, mem_product, mem_univ, true_and, mem_union]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint pairs ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
        simp only [pairs, mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
      rw [hpart, Finset.sum_union hdisj, two_mul]
      congr 1
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp; simp only [pairs, mem_filter, mem_product, mem_univ, true_and] at hp ⊢; exact hp
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨i, j⟩ hp; simp only [pairs, mem_filter, mem_product, mem_univ, true_and] at hp
        exact ⟨(j, i), by simp [hp], rfl⟩
      · intro ⟨i, j⟩ _
        dsimp only
        rw [hGsym i j]
        congr 1
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hdiag, hoff]
  -- 2. Show X k k % 2 = U k idx1 % 2 for all k
  have hXkk : ∀ k : Fin n, X k k % 2 = U k idx1 % 2 := by
    intro k
    have hdiff : (2 : ℤ) ∣ X k k - U k idx1 := by
      have h1 : X k k = (∑ i : Fin n, G i i * U k i ^ 2) +
          2 * ∑ p ∈ pairs, G p.1 p.2 * (U k p.1 * U k p.2) := by
        have hsum : X k k = ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
            G p.1 p.2 * (U k p.1 * U k p.2) := by
          simp only [X, Matrix.mul_apply, Matrix.transpose_apply]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm, Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hsum, ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ) (fun p : Fin n × Fin n => p.1 = p.2)]
        have hd : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 = p.2),
            G p.1 p.2 * (U k p.1 * U k p.2) = ∑ i : Fin n, G i i * U k i ^ 2 := by
          symm
          refine Finset.sum_bij (fun i _ => (i, i)) ?_ ?_ ?_ ?_
          · intro i _; simp
          · intro i1 _ i2 _ h; simpa using h
          · intro p hp; simp only [mem_filter, mem_product, mem_univ, true_and] at hp
            exact ⟨p.1, mem_univ _, Prod.ext rfl hp⟩
          · intro i _; simp only [sq]
        have ho : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => ¬(p.1 = p.2)),
            G p.1 p.2 * (U k p.1 * U k p.2) = 2 * ∑ p ∈ pairs, G p.1 p.2 * (U k p.1 * U k p.2) := by
          have hpart : (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => ¬(p.1 = p.2)) =
              pairs ∪ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1) := by
            ext ⟨i, j⟩; simp only [pairs, mem_filter, mem_product, mem_univ, true_and, mem_union]
            exact ne_iff_lt_or_gt
          have hdisj : Disjoint pairs ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
            rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
            simp only [pairs, mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
          rw [hpart, Finset.sum_union hdisj, two_mul]
          congr 1
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro ⟨i, j⟩ hp; simp only [pairs, mem_filter, mem_product, mem_univ, true_and] at hp ⊢; exact hp
          · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
          · intro ⟨i, j⟩ hp; simp only [pairs, mem_filter, mem_product, mem_univ, true_and] at hp
            exact ⟨(j, i), by simp [hp], rfl⟩
          · intro ⟨i, j⟩ _; dsimp only; rw [hGsym i j]; ring
        rw [hd, ho]
      rw [h1]
      have hsub : (∑ i : Fin n, G i i * U k i ^ 2) + 2 * ∑ p ∈ pairs, G p.1 p.2 * (U k p.1 * U k p.2) - U k idx1 =
          (G idx1 idx1 * U k idx1 ^ 2 - U k idx1) +
          (∑ i ∈ Finset.univ.erase idx1, G i i * U k i ^ 2) +
          2 * ∑ p ∈ pairs, G p.1 p.2 * (U k p.1 * U k p.2) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx1)]; ring
      rw [hsub]
      refine dvd_add (dvd_add ?_ ?_) (dvd_mul_right 2 _)
      · have hG1 : G idx1 idx1 % 2 = 1 := by simpa [idx1] using hGdiag idx1
        have hsq : (2 : ℤ) ∣ U k idx1 ^ 2 - U k idx1 := by
          have : U k idx1 ^ 2 - U k idx1 = U k idx1 * (U k idx1 - 1) := by ring
          rw [this]
          rcases Int.even_or_odd (U k idx1) with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t * (U k idx1 - 1), by rw [ht]; ring⟩
          · exact ⟨U k idx1 * t, by rw [ht]; ring⟩
        have : G idx1 idx1 * U k idx1 ^ 2 - U k idx1 =
            (G idx1 idx1 - 1) * U k idx1 ^ 2 + (U k idx1 ^ 2 - U k idx1) := by ring
        rw [this]
        have hG1d : (2 : ℤ) ∣ G idx1 idx1 - 1 := by omega
        exact dvd_add (dvd_mul_of_dvd_left hG1d _) hsq
      · refine Finset.dvd_sum fun i hi => ?_
        have hine : i.val ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hGi : G i i % 2 = 0 := by rw [hGdiag i, if_neg hine]
        exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hGi) _
    obtain ⟨q, hq⟩ := hdiff
    omega
  -- 3. Show X is symmetric and compute ∑_{p ∈ pairs} X p.1 p.2 mod 2
  have hXsym : ∀ k l : Fin n, X k l = X l k := by
    intro k l
    simp only [X, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hGsym i j]; ring
  have hsum_Xkl : ∑ q ∈ pairs, X q.1 q.2 =
      (∑ i : Fin n, G i i * (∑ q ∈ pairs, U q.1 i * U q.2 i)) +
      ∑ p ∈ pairs, G p.1 p.2 *
        ((∑ k : Fin n, U k p.1) * (∑ k : Fin n, U k p.2) - ∑ k : Fin n, U k p.1 * U k p.2) := by
    have h1 : ∑ q ∈ pairs, X q.1 q.2 =
        ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
          G p.1 p.2 * (∑ q ∈ pairs, U q.1 p.1 * U q.2 p.2) := by
      trans (∑ q ∈ pairs, ∑ i : Fin n, ∑ j : Fin n, G i j * (U q.1 i * U q.2 j))
      · refine Finset.sum_congr rfl fun q _ => ?_
        simp only [X, Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
        trans (∑ i : Fin n, ∑ j : Fin n, G i j * ∑ q ∈ pairs, U q.1 i * U q.2 j)
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
        · rw [Finset.sum_product]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ) (fun p : Fin n × Fin n => p.1 = p.2)]
    congr 1
    · symm
      refine Finset.sum_bij (fun i _ => (i, i)) ?_ ?_ ?_ ?_
      · intro i _; simp
      · intro i1 _ i2 _ h; simpa using h
      · intro p hp; simp only [mem_filter, mem_product, mem_univ, true_and] at hp
        exact ⟨p.1, mem_univ _, Prod.ext rfl hp⟩
      · intro i _; rfl
    · have hpart : (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => ¬(p.1 = p.2)) =
          pairs ∪ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1) := by
        ext ⟨i, j⟩; simp only [pairs, mem_filter, mem_product, mem_univ, true_and, mem_union]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint pairs ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
        rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
        simp only [pairs, mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
      rw [hpart, Finset.sum_union hdisj]
      have hrev : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1),
          G p.1 p.2 * (∑ q ∈ pairs, U q.1 p.1 * U q.2 p.2) =
          ∑ p ∈ pairs, G p.1 p.2 * (∑ q ∈ pairs, U q.1 p.2 * U q.2 p.1) := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro ⟨i, j⟩ hp; simp only [pairs, mem_filter, mem_product, mem_univ, true_and] at hp ⊢; exact hp
        · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro ⟨i, j⟩ hp; simp only [pairs, mem_filter, mem_product, mem_univ, true_and] at hp
          exact ⟨(j, i), by simp [hp], rfl⟩
        · intro ⟨i, j⟩ _; simp only [hGsym i j]
      rw [hrev, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_add]
      congr 1
      -- Show ∑_{q ∈ pairs} (U q.1 p.1 * U q.2 p.2 + U q.1 p.2 * U q.2 p.1) = S_{p.1} * S_{p.2} - ⟨u_{p.1}, u_{p.2}⟩
      have hprod : (∑ k : Fin n, U k p.1) * (∑ l : Fin n, U l p.2) =
          ∑ q ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)), U q.1 p.1 * U q.2 p.2 := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
      rw [hprod, ← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ) (fun q : Fin n × Fin n => q.1 = q.2)]
      have hqd : ∑ q ∈ (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin n × Fin n => q.1 = q.2),
          U q.1 p.1 * U q.2 p.2 = ∑ k : Fin n, U k p.1 * U k p.2 := by
        symm
        refine Finset.sum_bij (fun k _ => (k, k)) ?_ ?_ ?_ ?_
        · intro k _; simp
        · intro k1 _ k2 _ h; simpa using h
        · intro q hq; simp only [mem_filter, mem_product, mem_univ, true_and] at hq
          exact ⟨q.1, mem_univ _, Prod.ext rfl hq⟩
        · intro k _; rfl
      rw [hqd, add_sub_cancel_left]
      have hqpart : (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin n × Fin n => ¬(q.1 = q.2)) =
          pairs ∪ (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin n × Fin n => q.2 < q.1) := by
        ext ⟨i, j⟩; simp only [pairs, mem_filter, mem_product, mem_univ, true_and, mem_union]
        exact ne_iff_lt_or_gt
      have hqdisj : Disjoint pairs ((Finset.univ ×ˢ Finset.univ).filter (fun q : Fin n × Fin n => q.2 < q.1)) := by
        rw [Finset.disjoint_left]; intro ⟨i, j⟩ h1 h2
        simp only [pairs, mem_filter] at h1 h2; exact lt_asymm h1.2 h2.2
      rw [hqpart, Finset.sum_union hqdisj]
      congr 1
      refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hq; simp only [pairs, mem_filter, mem_product, mem_univ, true_and] at hq ⊢; exact hq
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨i, j⟩ hq; simp only [mem_filter, mem_product, mem_univ, true_and] at hq
        exact ⟨(j, i), by simp [pairs, hq], rfl⟩
      · intro ⟨i, j⟩ _; exact mul_comm _ _
  -- 4. Compare e2(X) mod 2 with t1 - t2 mod 2:
  -- e2(X) = ∑_{q ∈ pairs} (X q.1 q.1 * X q.2 q.2 - X q.1 q.2 * X q.2 q.1)
  -- Mod 2: ∑ X q.1 q.1 * X q.2 q.2 ≡ ∑ U q.1 idx1 * U q.2 idx1 (mod 2)
  -- And ∑ X q.1 q.2 * X q.2 q.1 = ∑ (X q.1 q.2)^2 ≡ ∑ X q.1 q.2
  --   ≡ (∑ U q.1 idx1 * U q.2 idx1) + t1 - t2 (mod 2)!
  -- So e2(X) ≡ -(t1 - t2) ≡ t1 + t2 (mod 2)!
  let t1 : ℤ := ∑ p ∈ pairs, G p.1 p.2 * (∑ k : Fin n, U k p.1) * (∑ k : Fin n, U k p.2)
  let t2 : ℤ := ∑ p ∈ pairs, G p.1 p.2 * (∑ k : Fin n, U k p.1 * U k p.2)
  have he2_mod2 : (∑ q ∈ pairs, (X q.1 q.1 * X q.2 q.2 - X q.1 q.2 * X q.2 q.1)) % 2 = (t1 + t2) % 2 := by
    have hdiag_m : (∑ q ∈ pairs, X q.1 q.1 * X q.2 q.2) % 2 = (∑ q ∈ pairs, U q.1 idx1 * U q.2 idx1) % 2 := by
      rw [Finset.sum_int_mod]
      conv_rhs => rw [Finset.sum_int_mod]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Int.mul_emod, hXkk q.1, hXkk q.2, ← Int.mul_emod]
    have hoff_m : (∑ q ∈ pairs, X q.1 q.2 * X q.2 q.1) % 2 = (∑ q ∈ pairs, X q.1 q.2) % 2 := by
      rw [Finset.sum_int_mod]
      conv_rhs => rw [Finset.sum_int_mod]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hXsym q.2 q.1, Int.mul_emod]
      have h01 : X q.1 q.2 % 2 = 0 ∨ X q.1 q.2 % 2 = 1 := by omega
      rcases h01 with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]; norm_num
    have hG1_m : (∑ i : Fin n, G i i * (∑ q ∈ pairs, U q.1 i * U q.2 i)) % 2 =
        (∑ q ∈ pairs, U q.1 idx1 * U q.2 idx1) % 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx1)]
      have hrest2 : (2 : ℤ) ∣ ∑ i ∈ Finset.univ.erase idx1, G i i * (∑ q ∈ pairs, U q.1 i * U q.2 i) := by
        refine Finset.dvd_sum fun i hi => ?_
        have hine : i.val ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hGi : G i i % 2 = 0 := by rw [hGdiag i, if_neg hine]
        exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero hGi) _
      obtain ⟨r, hr⟩ := hrest2
      rw [hr, Int.add_mul_emod_self_left]
      have hG1 : G idx1 idx1 % 2 = 1 := by simpa [idx1] using hGdiag idx1
      rw [Int.mul_emod, hG1, one_mul, Int.emod_emod]
    have ht12_eq : ∑ p ∈ pairs, G p.1 p.2 *
        ((∑ k : Fin n, U k p.1) * (∑ k : Fin n, U k p.2) - ∑ k : Fin n, U k p.1 * U k p.2) = t1 - t2 := by
      simp only [t1, t2, mul_sub, Finset.sum_sub_distrib, mul_assoc]
    rw [Finset.sum_sub_distrib, Int.sub_emod, hdiag_m, hoff_m, hsum_Xkl, ht12_eq, Int.add_emod, hG1_m]
    omega
  -- 5. Combine: 1 + 2 * (A + 2 * t2) + 4 * e2 ≡ 1 + 2 * A + 4 * t2 + 4 * (t1 + t2) ≡ 1 + 2 * A + 4 * t1 (mod 8)!
  rw [htr_eq]
  set A := ∑ i : Fin n, G i i * (∑ k : Fin n, U k i ^ 2)
  set E := ∑ p ∈ pairs, (X p.1 p.1 * X p.2 p.2 - X p.1 p.2 * X p.2 p.1)
  have h4E : (4 * E) % 8 = (4 * (t1 + t2)) % 8 := by omega
  have hgoal : (1 + 2 * (A + 2 * t2) + 4 * E) % 8 = (1 + 2 * A + 4 * t1) % 8 := by
    have : 1 + 2 * (A + 2 * t2) + 4 * E = (1 + 2 * A + 4 * t2) + 4 * E := by ring
    rw [this, Int.add_emod, h4E, ← Int.add_emod]
    have : (1 + 2 * A + 4 * t2) + 4 * (t1 + t2) = (1 + 2 * A + 4 * t1) + 8 * t2 := by ring
    rw [this]; omega
  exact hgoal

end OeisA228456H3

theorem OMA.solution : OMA.R_oeis_a228456_R1.H3 := by
  intro m
  open OeisA228456H3 Finset Matrix in
  set n := 4 * m + 1
  rw [det_hankel_b_eq_c]
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j => ballot i.val j.val
  let HC : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j => (catalan (i.val + j.val) : ℤ)
  let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of fun i j => g_seq (i.val + j.val)
  have hHc : (Matrix.of fun i j : Fin (n + 1) => c_seq (i.val + j.val)) = HC + (2 : ℤ) • G := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, HC, G]
    exact c_seq_eq (i.val + j.val)
  have hBBT : B * Bᵀ = HC := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, B, HC]
    rw [Fin.sum_univ_eq_sum_range (fun k => ballot i.val k * ballot j.val k)]
    rw [ballot_inner_prod i.val j.val n (by omega) (by omega), ballot_zero]
  have hdetB : B.det = 1 := by
    rw [← Matrix.det_transpose]
    have htri : Bᵀ.BlockTriangular id := fun i j hij => ballot_eq_zero_of_lt j.val i.val hij
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ => ballot_diag i.val
  have hunitB : IsUnit B.det := by rw [hdetB]; exact isUnit_one
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := B⁻¹
  have hBU : B * U = 1 := Matrix.mul_nonsing_inv B hunitB
  have hUB : U * B = 1 := Matrix.nonsing_inv_mul B hunitB
  have hBTUT : Bᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUB, Matrix.transpose_one]
  have hUTBT : Uᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, hBU, Matrix.transpose_one]
  have hfactor : HC + (2 : ℤ) • G = B * (1 + (2 : ℤ) • (U * G * Uᵀ)) * Bᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, hBBT]
    congr 1; congr 1; symm
    calc B * (U * G * Uᵀ) * Bᵀ
        = (B * U) * G * (Uᵀ * Bᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 * G * 1 := by rw [hBU, hUTBT]
      _ = G := by simp
  rw [hHc, hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetB, one_mul, mul_one]
  have hGsym : ∀ i j : Fin (n + 1), G i j = G j i := by
    intro i j; simp only [G, Matrix.of_apply, add_comm]
  have hGdiag : ∀ i : Fin (n + 1), G i i % 2 = if i.val = 1 then 1 else 0 := by
    intro i; simp only [G, Matrix.of_apply, ← two_mul]; exact g_seq_two_mul_mod_two i.val
  rw [det_conj_mod_eight (by omega : 1 < n + 1) U G hGsym hGdiag]
  -- S_i = ∑ k, U k i satisfies S_i % 2 = 0 whenever i.val % 4 ≠ 1
  have hS0 : ∀ i : Fin (n + 1), i.val % 4 ≠ 1 → (∑ k : Fin (n + 1), U k i) % 2 = 0 :=
    col_sum_U_mod_two_eq_zero m B U rfl hUB hBU
  -- 1. Show t1 % 2 = 0
  have ht1 : (2 : ℤ) ∣ ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2),
      G p.1 p.2 * (∑ k : Fin (n + 1), U k p.1) * (∑ k : Fin (n + 1), U k p.2) := by
    refine Finset.dvd_sum fun p hp => ?_
    simp only [mem_filter, mem_product, mem_univ, true_and] at hp
    by_cases h1 : p.1.val % 4 = 1
    · by_cases h2 : p.2.val % 4 = 1
      · -- Both p.1 and p.2 are ≡ 1 (mod 4) and p.1 < p.2, so p.1 + p.2 = 2 * q with q ≥ 3
        refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
        have hlt : p.1.val < p.2.val := hp
        have hev : p.1.val + p.2.val = 2 * ((p.1.val + p.2.val) / 2) := by omega
        have hq : (p.1.val + p.2.val) / 2 ≠ 1 := by omega
        have hGm : G p.1 p.2 % 2 = 0 := by
          simp only [G, Matrix.of_apply]
          rw [hev, g_seq_two_mul_mod_two, if_neg hq]
        exact Int.dvd_of_emod_eq_zero hGm
      · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (hS0 p.2 h2)) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (hS0 p.1 h1)) _) _
  -- 2. Show column 1 of U is w_vec
  let idx1 : Fin (n + 1) := ⟨1, by omega⟩
  have hcol1 : ∀ k : Fin (n + 1), U k idx1 = w_vec k.val := by
    let ucol : Fin (n + 1) → ℤ := fun k => U k idx1
    let wcol : Fin (n + 1) → ℤ := fun k => w_vec k.val
    have hBu : B.mulVec ucol = Pi.single idx1 1 := by
      ext i
      have := congr_fun (congr_fun hBU i) idx1
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, ucol, Matrix.one_apply, Pi.single_apply, eq_comm] using this
    have hBw : B.mulVec wcol = Pi.single idx1 1 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, wcol, Pi.single_apply]
      rw [Fin.sum_univ_eq_sum_range (fun k => ballot i.val k * w_vec k)]
      rw [sum_ballot_w_vec i.val n (by omega)]
      by_cases hi1 : i = idx1
      · subst hi1; simp [idx1]
      · have : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        simp [hi1, this]
    have heq : ucol = wcol := by
      calc ucol = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).mulVec ucol := by simp
        _ = (U * B).mulVec ucol := by rw [hUB]
        _ = U.mulVec (B.mulVec ucol) := by rw [Matrix.mulVec_mulVec]
        _ = U.mulVec (B.mulVec wcol) := by rw [hBu, hBw]
        _ = (U * B).mulVec wcol := by rw [← Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ).mulVec wcol := by rw [hUB]
        _ = wcol := by simp
    intro k; exact congr_fun heq k
  -- 3. Evaluate A(n) = ∑ i, G i i * (∑ k, U k i ^ 2) mod 4
  have hA : (∑ i : Fin (n + 1), G i i * (∑ k : Fin (n + 1), U k i ^ 2)) % 4 = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx1)]
    have hterm1 : (G idx1 idx1 * ∑ k : Fin (n + 1), U k idx1 ^ 2) % 4 = ((2 * m + 1) % 4 : ℤ) := by
      have hG1 : G idx1 idx1 = 1 := by simp only [G, Matrix.of_apply, idx1]; exact g_seq_two_eq
      rw [hG1, one_mul]
      have hsumw : ∑ k : Fin (n + 1), U k idx1 ^ 2 = ∑ k ∈ range (4 * m + 2), (w_vec k) ^ 2 := by
        simp_rw [hcol1]
        exact Fin.sum_univ_eq_sum_range (fun k => (w_vec k) ^ 2) (4 * m + 2)
      rw [hsumw]
      exact sum_w_vec_sq_mod_four m
    -- Compare ∑_{i ≠ idx1} G i i * (∑ k, U k i ^ 2) with 2 * ∑ i, (B.mulVec y) i * S i (mod 4)
    let ycol : Fin (n + 1) → ℤ := fun k => y_vec k.val
    let S : Fin (n + 1) → ℤ := fun i => ∑ k : Fin (n + 1), U k i
    have hsum_diff : (4 : ℤ) ∣ (∑ i ∈ Finset.univ.erase idx1, G i i * (∑ k : Fin (n + 1), U k i ^ 2)) -
        2 * ∑ i : Fin (n + 1), (B.mulVec ycol i) * S i := by
      -- First note (B.mulVec ycol) idx1 = 0
      have hBy1 : B.mulVec ycol idx1 = 0 := by
        simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, ycol, idx1]
        rw [Fin.sum_univ_eq_sum_range (fun k => ballot 1 k * y_vec k)]
        have : ∑ k ∈ range (n + 1), ballot 1 k * y_vec k = ∑ k ∈ range 2, ballot 1 k * y_vec k := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
          intro k hk hkn; simp only [mem_range] at hk hkn
          rw [ballot_eq_zero_of_lt 1 k (by omega), zero_mul]
        rw [this, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [y_vec]
        norm_num
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx1), hBy1, zero_mul, zero_add,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i hi => ?_
      have hine : i.val ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      have hsq_mod2 : (∑ k : Fin (n + 1), U k i ^ 2) % 2 = S i % 2 := by
        have hd : (2 : ℤ) ∣ (∑ k : Fin (n + 1), U k i ^ 2) - S i := by
          simp only [S, ← Finset.sum_sub_distrib]
          refine Finset.dvd_sum fun k _ => ?_
          have : U k i ^ 2 - U k i = U k i * (U k i - 1) := by ring
          rw [this]
          rcases Int.even_or_odd (U k i) with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact ⟨t * (U k i - 1), by rw [ht]; ring⟩
          · exact ⟨U k i * t, by rw [ht]; ring⟩
        obtain ⟨q, hq⟩ := hd; omega
      by_cases hi4 : i.val % 4 = 1
      · -- i.val = 4 * r + 1 with r ≥ 1
        set r := i.val / 4
        have hr1 : 1 ≤ r := by omega
        have hi_eq : i.val = 4 * r + 1 := by omega
        have hG4 : G i i % 4 = (((2 * r).choose r % 4 : ℕ) : ℤ) := by
          simp only [G, Matrix.of_apply, hi_eq]
          have e : 4 * r + 1 + (4 * r + 1) = 8 * r + 2 := by omega
          rw [e]
          exact g_seq_eight_mul_add_two_mod_four r hr1
        have h2dvd_c : 2 ∣ (2 * r).choose r := by
          rw [choose_two_mul_self r hr1]; exact dvd_mul_right 2 _
        have hG4' : G i i % 4 = 2 * ((((2 * r).choose r / 2) % 2 : ℕ) : ℤ) := by
          rw [hG4]
          obtain ⟨c, hc⟩ := h2dvd_c
          have hdiv : (2 * r).choose r / 2 = c := by rw [hc, Nat.mul_div_cancel_left _ (by omega)]
          rw [hdiv, hc]
          have : (2 * c) % 4 = 2 * (c % 2) := by omega
          exact_mod_cast this
        have hByi : (B.mulVec ycol i) % 2 = ((((2 * r).choose r / 2) % 2 : ℕ) : ℤ) := by
          simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, ycol, hi_eq]
          rw [Fin.sum_univ_eq_sum_range (fun k => ballot (4 * r + 1) k * y_vec k)]
          rw [sum_ballot_y_vec_mod_two r n (by omega), if_neg (by omega)]
        -- Now G i i ≡ 2 * (B.mulVec ycol i) (mod 4) and ∑ U k i ^ 2 ≡ S i (mod 2)
        -- Hence G i i * ∑ U k i ^ 2 ≡ 2 * (B.mulVec ycol i) * S i (mod 4)!
        have hG_eq_2B : (4 : ℤ) ∣ G i i - 2 * B.mulVec ycol i := by omega
        have hG_even : (2 : ℤ) ∣ G i i := by omega
        have hS_diff : (2 : ℤ) ∣ (∑ k : Fin (n + 1), U k i ^ 2) - S i := by omega
        have hsplit : G i i * (∑ k : Fin (n + 1), U k i ^ 2) - 2 * (B.mulVec ycol i * S i) =
            G i i * ((∑ k : Fin (n + 1), U k i ^ 2) - S i) + (G i i - 2 * B.mulVec ycol i) * S i := by ring
        rw [hsplit]
        obtain ⟨a, ha⟩ := hG_even
        obtain ⟨b, hb⟩ := hS_diff
        exact dvd_add ⟨a * b, by rw [ha, hb]; ring⟩ (dvd_mul_of_dvd_left hG_eq_2B _)
      · -- i.val % 4 ≠ 1: both S i and ∑ U k i ^ 2 are even, and G i i is even!
        have hSi : (2 : ℤ) ∣ S i := Int.dvd_of_emod_eq_zero (hS0 i hi4)
        have hSqi : (2 : ℤ) ∣ ∑ k : Fin (n + 1), U k i ^ 2 := by omega
        have hGi : (2 : ℤ) ∣ G i i := Int.dvd_of_emod_eq_zero (by rw [hGdiag i, if_neg hine])
        obtain ⟨a, ha⟩ := hGi
        obtain ⟨b, hb⟩ := hSqi
        obtain ⟨c, hc⟩ := hSi
        exact dvd_sub ⟨a * b, by rw [ha, hb]; ring⟩ ⟨B.mulVec ycol i * c, by rw [hc]; ring⟩
    -- Compute ∑ i, (B.mulVec ycol i) * S i = ∑ k, y_vec k
    have hdot : ∑ i : Fin (n + 1), (B.mulVec ycol i) * S i = ∑ k ∈ range (4 * m + 2), y_vec k := by
      have h1 : ∑ i : Fin (n + 1), (B.mulVec ycol i) * S i = ∑ k : Fin (n + 1), ycol k * (Bᵀ.mulVec S k) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      have hBTS : ∀ k : Fin (n + 1), Bᵀ.mulVec S k = 1 := by
        intro k
        have hS : S = Uᵀ.mulVec (fun _ => 1) := by
          ext i; simp [S, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [hS, Matrix.mulVec_mulVec, hBTUT, Matrix.one_mulVec]
      rw [h1]
      simp_rw [hBTS, mul_one]
      exact Fin.sum_univ_eq_sum_range y_vec (4 * m + 2)
    obtain ⟨q, hq⟩ := hsum_diff
    have hrest_eq : ∑ i ∈ Finset.univ.erase idx1, G i i * (∑ k : Fin (n + 1), U k i ^ 2) =
        2 * (∑ k ∈ range (4 * m + 2), y_vec k) + 4 * q := by linarith [hq, hdot]
    rw [Int.add_emod, hterm1, hrest_eq]
    have hy := sum_y_vec_mod_two m
    omega
  obtain ⟨q1, hq1⟩ := ht1
  rw [hq1]
  have hgoal : (1 + 2 * ∑ i : Fin (n + 1), G i i * (∑ k : Fin (n + 1), U k i ^ 2) + 4 * (2 * q1)) % 8 = 3 := by
    omega
  exact hgoal
