import OMAReductions.R_oeis_a228456_R1

-- Proof of oeis-a228456.R1.H2:
-- Every Hankel determinant a(n) of A086618 satisfies a(n) % 4 = 1 for n % 4 ≠ 1.
-- Method: Forward Pascal transform H(b) = L * H(c) * L^T, parity decomposition
-- c(m) = C_m + 2 * g(m), Ballot Cholesky factorization H(C) = B * B^T,
-- explicit 1st column of B^{-1} via T^2 w = 0, and det(I + 2X) ≡ 1 + 2 tr(X) (mod 4).

namespace OeisA228456H2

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
-- Section 4: det(1 + 2 • X) ≡ 1 + 2 * trace X (mod 4) and symmetric trace mod 2
-- ============================================================================

private lemma prod_one_add_two_mod_four {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∏ i ∈ s, (1 + 2 * f i)) % 4 = (1 + 2 * ∑ i ∈ s, f i) % 4 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [Int.mul_emod, ih, ← Int.mul_emod]
    have hexp : (1 + 2 * f a) * (1 + 2 * ∑ i ∈ s, f i) =
        (1 + 2 * (f a + ∑ i ∈ s, f i)) + 4 * (f a * ∑ i ∈ s, f i) := by ring
    rw [hexp]
    omega

private lemma det_one_add_two_smul_mod_four {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) :
    (1 + (2 : ℤ) • X).det % 4 = (1 + 2 * Matrix.trace X) % 4 := by
  rw [Matrix.det_apply]
  have h1 : (1 : Equiv.Perm (Fin n)) ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))) := Finset.mem_univ 1
  rw [← Finset.add_sum_erase _ _ h1]
  have hrest : (4 : ℤ) ∣ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin n)),
      Equiv.Perm.sign σ • ∏ i : Fin n, (1 + (2 : ℤ) • X) (σ i) i := by
    refine Finset.dvd_sum fun σ hσ => ?_
    have hne1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hex : ∃ i : Fin n, σ i ≠ i := by
      by_contra hall
      push Not at hall
      exact hne1 (Equiv.ext hall)
    obtain ⟨i, hi⟩ := hex
    have hj : σ (σ i) ≠ σ i := fun h => hi (σ.injective h)
    have hneij : σ i ≠ i := hi
    have h2i : (2 : ℤ) ∣ (1 + (2 : ℤ) • X) (σ i) i := by
      simp only [Matrix.add_apply, Matrix.one_apply, hi, ↓reduceIte, zero_add,
        Matrix.smul_apply, smul_eq_mul]
      exact dvd_mul_right (2 : ℤ) _
    have h2j : (2 : ℤ) ∣ (1 + (2 : ℤ) • X) (σ (σ i)) (σ i) := by
      simp only [Matrix.add_apply, Matrix.one_apply, hj, ↓reduceIte, zero_add,
        Matrix.smul_apply, smul_eq_mul]
      exact dvd_mul_right (2 : ℤ) _
    have h4 : (4 : ℤ) ∣ ∏ k : Fin n, (1 + (2 : ℤ) • X) (σ k) k := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hmem : σ i ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hneij, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hmem]
      rw [← mul_assoc]
      exact dvd_mul_of_dvd_left (mul_dvd_mul h2i h2j) _
    rw [Units.smul_def, zsmul_eq_mul]
    exact dvd_mul_of_dvd_right h4 _
  obtain ⟨q, hq⟩ := hrest
  rw [hq]
  simp only [map_one, one_smul, Equiv.Perm.coe_one, id_eq,
    Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
  rw [Int.add_mul_emod_self_left, prod_one_add_two_mod_four]
  rfl

private lemma trace_conj_symm_mod_two {n : ℕ} (U G : Matrix (Fin n) (Fin n) ℤ)
    (hG : ∀ i j, G i j = G j i) :
    Matrix.trace (U * G * Uᵀ) % 2 = (∑ k : Fin n, ∑ i : Fin n, U k i * G i i) % 2 := by
  have hdiff : (2 : ℤ) ∣ Matrix.trace (U * G * Uᵀ) - ∑ k : Fin n, ∑ i : Fin n, U k i * G i i := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    -- Split double sum into diagonal (i = j) and off-diagonal (i ≠ j)
    have hdiag : ∀ i : Fin n, (2 : ℤ) ∣ U k i * G i i * U k i - U k i * G i i := by
      intro i
      have : U k i * G i i * U k i - U k i * G i i = (U k i * (U k i - 1)) * G i i := by ring
      rw [this]
      have hev : (2 : ℤ) ∣ U k i * (U k i - 1) := by
        rcases Int.even_or_odd (U k i) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (U k i - 1), by rw [ht]; ring⟩
        · exact ⟨U k i * t, by rw [ht]; ring⟩
      exact dvd_mul_of_dvd_left hev _
    have hsplit : (∑ j : Fin n, ∑ i : Fin n, U k i * G i j * U k j) -
        (∑ i : Fin n, U k i * G i i) =
        (∑ i : Fin n, (U k i * G i i * U k i - U k i * G i i)) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
          U k p.1 * G p.1 p.2 * U k p.2 := by
      have hprod : ∑ j : Fin n, ∑ i : Fin n, U k i * G i j * U k j =
          ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
            U k p.1 * G p.1 p.2 * U k p.2 := by
        rw [Finset.sum_comm, Finset.sum_product]
      rw [hprod]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ ×ˢ Finset.univ)
          (fun p : Fin n × Fin n => p.1 = p.2)]
      have heqdiag : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 = p.2),
          U k p.1 * G p.1 p.2 * U k p.2 = ∑ i : Fin n, U k i * G i i * U k i := by
        symm
        refine Finset.sum_bij (fun i _ => (i, i)) ?_ ?_ ?_ ?_
        · intro i _; simp
        · intro i1 _ i2 _ h; simpa using h
        · intro p hp
          simp only [mem_filter, mem_product, mem_univ, true_and] at hp
          exact ⟨p.1, mem_univ _, Prod.ext rfl hp⟩
        · intro i _; rfl
      rw [heqdiag]
      simp only [Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    refine dvd_add (Finset.dvd_sum fun i _ => hdiag i) ?_
    -- Off-diagonal terms pair up: (i, j) with i < j and (j, i) with j > i
    have hoff : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
        U k p.1 * G p.1 p.2 * U k p.2 =
        2 * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2),
          U k p.1 * G p.1 p.2 * U k p.2 := by
      have hpart : (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) =
          (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2) ∪
          (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1) := by
        ext ⟨i, j⟩
        simp only [mem_filter, mem_product, mem_univ, true_and, mem_union]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint
          ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2))
          ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1)) := by
        rw [Finset.disjoint_left]
        intro ⟨i, j⟩ h1 h2
        simp only [mem_filter] at h1 h2
        exact lt_asymm h1.2 h2.2
      rw [hpart, Finset.sum_union hdisj, two_mul]
      congr 1
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp; simp only [mem_filter, mem_product, mem_univ, true_and] at hp ⊢; exact hp
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨i, j⟩ hp
        simp only [mem_filter, mem_product, mem_univ, true_and] at hp
        exact ⟨(j, i), by simp [hp], rfl⟩
      · intro ⟨i, j⟩ _
        simp only
        rw [hG i j]; ring
    rw [hoff]
    exact dvd_mul_right 2 _
  obtain ⟨q, hq⟩ := hdiff
  omega

private lemma sum_w_vec_mod_two (n : ℕ) :
    (∑ k ∈ range (n + 1), w_vec k) % 2 = if n % 4 = 1 then 1 else 0 := by
  induction n with
  | zero => simp [w_vec]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hw : w_vec (m + 1) % 2 = if (m + 1) % 4 = 1 ∨ (m + 1) % 4 = 2 then 1 else 0 := by
      simp only [w_vec, Nat.succ_ne_zero, ↓reduceIte]
      have hsign : (-1 : ℤ) ^ m % 2 = 1 := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have : (-1 : ℤ) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
          rw [this]; norm_num
        · have : (-1 : ℤ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
          rw [this]; norm_num
      have htri : ((m + 1) * (m + 2) / 2) % 2 = if (m + 1) % 4 = 1 ∨ (m + 1) % 4 = 2 then 1 else 0 := by
        have hq : m + 1 = 4 * ((m + 1) / 4) + (m + 1) % 4 := (Nat.div_add_mod (m + 1) 4).symm
        have hlt : (m + 1) % 4 < 4 := Nat.mod_lt _ (by omega)
        set r := (m + 1) % 4
        set q := (m + 1) / 4
        have hmul : (m + 1) * (m + 2) = (4 * q + r) * (4 * q + r + 1) := by rw [← hq]
        rw [hmul]
        interval_cases r
        · have : (4 * q + 0) * (4 * q + 0 + 1) / 2 = 2 * (q * (4 * q + 1)) := by
            have e : (4 * q + 0) * (4 * q + 0 + 1) = 2 * (2 * (q * (4 * q + 1))) := by ring
            rw [e, Nat.mul_div_cancel_left _ (by omega)]
          rw [this]; simp
        · have : (4 * q + 1) * (4 * q + 1 + 1) / 2 = 2 * (4 * q * q + 3 * q) + 1 := by
            have e : (4 * q + 1) * (4 * q + 1 + 1) = 2 * (2 * (4 * q * q + 3 * q) + 1) := by ring
            rw [e, Nat.mul_div_cancel_left _ (by omega)]
          rw [this]; simp
        · have : (4 * q + 2) * (4 * q + 2 + 1) / 2 = 2 * (4 * q * q + 5 * q + 1) + 1 := by
            have e : (4 * q + 2) * (4 * q + 2 + 1) = 2 * (2 * (4 * q * q + 5 * q + 1) + 1) := by ring
            rw [e, Nat.mul_div_cancel_left _ (by omega)]
          rw [this]; simp
        · have : (4 * q + 3) * (4 * q + 3 + 1) / 2 = 2 * ((4 * q + 3) * (q + 1)) := by
            have e : (4 * q + 3) * (4 * q + 3 + 1) = 2 * (2 * ((4 * q + 3) * (q + 1))) := by ring
            rw [e, Nat.mul_div_cancel_left _ (by omega)]
          rw [this]; simp
      have hsub : m + 1 - 1 = m := rfl
      have hadd : m + 1 + 1 = m + 2 := rfl
      rw [hsub, hadd, Int.mul_emod, hsign, one_mul, Int.emod_emod]
      exact_mod_cast htri
    rw [Int.add_emod, ih, hw]
    have hlt : m % 4 < 4 := Nat.mod_lt _ (by omega)
    have hm : (m + 1) % 4 = (m % 4 + 1) % 4 := by omega
    rw [hm]
    set r := m % 4
    interval_cases r <;> decide

end OeisA228456H2

theorem OMA.solution : OMA.R_oeis_a228456_R1.H2 := by
  intro n hn
  open OeisA228456H2 Finset Matrix in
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
    congr 1
    congr 1
    symm
    calc B * (U * G * Uᵀ) * Bᵀ
        = (B * U) * G * (Uᵀ * Bᵀ) := by simp only [Matrix.mul_assoc]
      _ = 1 * G * 1 := by rw [hBU, hUTBT]
      _ = G := by simp
  rw [hHc, hfactor, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetB, one_mul, mul_one]
  rw [det_one_add_two_smul_mod_four]
  have hGsym : ∀ i j : Fin (n + 1), G i j = G j i := by
    intro i j
    simp only [G, Matrix.of_apply, add_comm]
  have htr : Matrix.trace (U * G * Uᵀ) % 2 = (∑ k : Fin (n + 1), ∑ i : Fin (n + 1), U k i * G i i) % 2 :=
    trace_conj_symm_mod_two U G hGsym
  -- Evaluate the trace mod 2 using G i i = g_seq (2 * i) ≡ (if i = 1 then 1 else 0) (mod 2)
  have htr2 : Matrix.trace (U * G * Uᵀ) % 2 = if n % 4 = 1 then 1 else 0 := by
    rw [htr]
    by_cases hn0 : n = 0
    · subst hn0
      simp [G, g_seq]
    · have h1lt : 1 < n + 1 := by omega
      let idx1 : Fin (n + 1) := ⟨1, h1lt⟩
      -- Show sum_i U k i * G i i ≡ U k idx1 (mod 2)
      have hmod2 : (2 : ℤ) ∣ (∑ k : Fin (n + 1), ∑ i : Fin (n + 1), U k i * G i i) -
          (∑ k : Fin (n + 1), U k idx1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun k _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx1)]
        have hG1 : G idx1 idx1 = 1 := by
          simp only [G, Matrix.of_apply, idx1]
          exact g_seq_two_eq
        rw [hG1, mul_one, add_sub_cancel_left]
        refine Finset.dvd_sum fun i hi => ?_
        have hine : i.val ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hGi : G i i % 2 = 0 := by
          simp only [G, Matrix.of_apply, ← two_mul]
          rw [g_seq_two_mul_mod_two, if_neg hine]
        exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hGi) _
      -- Show U k idx1 = w_vec k.val via B * (fun k => U k idx1) = B * (fun k => w_vec k.val)
      have hcol : ∀ k : Fin (n + 1), U k idx1 = w_vec k.val := by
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
        intro k
        exact congr_fun heq k
      obtain ⟨q, hq⟩ := hmod2
      have hsumw : ∑ k : Fin (n + 1), U k idx1 = ∑ k ∈ range (n + 1), w_vec k := by
        simp_rw [hcol]
        exact Fin.sum_univ_eq_sum_range w_vec (n + 1)
      rw [hsumw] at hq
      have hsw := sum_w_vec_mod_two n
      omega
  have htr0 : Matrix.trace (U * G * Uᵀ) % 2 = 0 := by rw [htr2, if_neg hn]
  omega
