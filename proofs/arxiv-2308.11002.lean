import OMAStatements.S_arxiv_2308_11002

-- Problem: A note on some polynomial-factorial diophantine equations (arXiv:2308.11002),
-- Theorem 1.1.
-- Credit: @marcusbuffett
--
-- d > r: let n_j be the largest argument. If n_j > 2 (|b| + sum A_i) + 1, Bertrand gives a prime
-- p with n_j / 2 < p <= n_j and p > |b|, A_i; then v_p of the left side is the number of i with
-- n_i >= p, which lies in [1, r] and is not a multiple of d. So all n_i are bounded and |x| is
-- bounded by the left side, leaving finitely many solutions.
-- b < 0, d even: the left side is negative and x^d is not.
-- d <= r otherwise: d = 1 is trivial. For d >= 2 follow the paper: n_i = m for 0 < i < d,
-- n_0 = m + 1, n_i = 0 for i >= d, with m + 1 = d u, u = |R|^(d (2j+1) - 1) and
-- R = b P^(d-1) A_0 d, P = A_0 ... A_(d-1); then the left side is (m! P^(u-1) R^(2j+1))^d.

namespace OMA.P_arxiv_2308_11002
open OMA.S_arxiv_2308_11002

/-- The natural-number product `V = ∏ n_i! A_i^{n_i}`. -/
def V {r : ℕ} (A : Fin r → ℕ) (n : Fin r → ℕ) : ℕ := ∏ i, ((n i).factorial * A i ^ n i)

theorem V_cast {r : ℕ} (A : Fin r → ℕ) (n : Fin r → ℕ) :
    (∏ i, ((n i).factorial * A i ^ n i : ℤ)) = (V A n : ℤ) := by
  simp [V]

theorem V_pos {r : ℕ} (A : Fin r → ℕ) (hA : ∀ i, 0 < A i) (n : Fin r → ℕ) : 0 < V A n :=
  Finset.prod_pos fun i _ => Nat.mul_pos (Nat.factorial_pos _) (pow_pos (hA i) _)

/-- Valuation of one factor at a large prime. -/
theorem fact_factor (p k a : ℕ) (hp : p.Prime) (ha : 0 < a) (hap : a < p) (hk : k < 2 * p) :
    ((k.factorial * a ^ k).factorization p) = if p ≤ k then 1 else 0 := by
  have hpa : ¬ p ∣ a := fun h => by have := Nat.le_of_dvd ha h; omega
  have h1 : (a ^ k).factorization p = 0 := by
    rw [Nat.factorization_pow]; simp [Nat.factorization_eq_zero_of_not_dvd hpa]
  have hp2 := hp.two_le
  have hlog : Nat.log p k < 2 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.log_lt_of_lt_pow (by omega) (by nlinarith)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (pow_ne_zero _ (by omega)),
    Finsupp.add_apply, h1, add_zero, Nat.factorization_factorial hp hlog]
  simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_one]
  have hlt : k / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith)
  split_ifs with h
  · have : 1 ≤ k / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
    omega
  · exact Nat.div_eq_of_lt (by omega)

/-- Bound on the arguments of a solution when `d > r`. -/
theorem bound {r : ℕ} (hr : 0 < r) (b : ℤ) (hb : b ≠ 0) (A : Fin r → ℕ) (hA : ∀ i, 0 < A i)
    (d : ℕ) (hrd : r < d) (n : Fin r → ℕ) (x : ℤ) (h : b * (V A n : ℤ) = x ^ d) :
    ∀ i, n i ≤ 2 * (b.natAbs + ∑ j, A j) + 1 := by
  set M := b.natAbs + ∑ j, A j
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ n ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  intro i
  by_contra hcon
  push Not at hcon
  have hi := hj i (Finset.mem_univ _)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n j / 2) (by omega)
  have hMp : M < p := by omega
  have hbp : b.natAbs < p := by omega
  have hAp : ∀ i, A i < p := fun i => by
    have : A i ≤ ∑ j, A j := Finset.single_le_sum (fun j _ => Nat.zero_le (A j)) (Finset.mem_univ i)
    omega
  have hn2 : ∀ i, n i < 2 * p := fun i => by have := hj i (Finset.mem_univ _); omega
  have hnat : b.natAbs * V A n = x.natAbs ^ d := by
    have := congrArg Int.natAbs h
    rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
  have hVf : (V A n).factorization p = (Finset.univ.filter (fun i => p ≤ n i)).card := by
    rw [V, Nat.factorization_prod (fun i _ => Nat.mul_ne_zero (Nat.factorial_ne_zero _)
      (pow_ne_zero _ (hA i).ne')), Finset.sum_apply']
    simp_rw [fact_factor p _ _ hp (hA _) (hAp _) (hn2 _)]
    rw [Finset.sum_boole]; simp
  have hbf : (b.natAbs).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd => by
      have := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hd; omega
  have hval := congrArg (fun m => m.factorization p) hnat
  rw [Nat.factorization_mul (by omega) (V_pos A hA n).ne', Finsupp.add_apply, hbf, zero_add, hVf,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
  have hc1 : 1 ≤ (Finset.univ.filter (fun i => p ≤ n i)).card :=
    Finset.card_pos.mpr ⟨j, by simp; omega⟩
  have hc2 : (Finset.univ.filter (fun i => p ≤ n i)).card ≤ r := by
    calc _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_filter_le _ _
      _ = r := by simp
  rcases Nat.eq_zero_or_pos (x.natAbs.factorization p) with h0 | h0
  · rw [h0] at hval; omega
  · have : d ≤ d * x.natAbs.factorization p := Nat.le_mul_of_pos_right d h0
    omega

theorem finite_part {r : ℕ} (hr : 0 < r) (b : ℤ) (hb : b ≠ 0) (A : Fin r → ℕ)
    (hA : ∀ i, 0 < A i) (d : ℕ) (hd : 0 < d) (hrd : r < d) : (solutions r b A d).Finite := by
  set B := 2 * (b.natAbs + ∑ j, A j) + 1
  set K : ℤ := ((b.natAbs * ∏ i, (B.factorial * A i ^ B) : ℕ) : ℤ)
  refine ((Set.Finite.pi (t := fun _ : Fin r => Set.Iic B) (fun _ => Set.finite_Iic B)).prod
    (Set.finite_Icc (-K) K)).subset ?_
  rintro ⟨n, x⟩ hs
  have h : b * (V A n : ℤ) = x ^ d := by
    have := hs; simp only [solutions, Set.mem_setOf_eq, V_cast] at this; exact this
  have hn := bound hr b hb A hA d hrd n x h
  refine ⟨fun i _ => hn i, ?_⟩
  have hnat : b.natAbs * V A n = x.natAbs ^ d := by
    have := congrArg Int.natAbs h
    rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
  have hVle : V A n ≤ ∏ i, (B.factorial * A i ^ B) :=
    Finset.prod_le_prod' fun i _ => Nat.mul_le_mul (Nat.factorial_le (hn i))
      (Nat.pow_le_pow_right (hA i) (hn i))
  have hx : x.natAbs ≤ b.natAbs * ∏ i, (B.factorial * A i ^ B) := by
    calc x.natAbs ≤ x.natAbs ^ d := by
          rcases Nat.eq_zero_or_pos x.natAbs with h0 | h0
          · rw [h0]; exact Nat.zero_le _
          · exact Nat.le_self_pow hd.ne' _
      _ = b.natAbs * V A n := hnat.symm
      _ ≤ _ := Nat.mul_le_mul_left _ hVle
  have hx' : |x| ≤ K := by
    rw [← Int.natCast_natAbs]; simp only [K]; exact_mod_cast hx
  exact ⟨by linarith [neg_abs_le x], le_trans (le_abs_self x) hx'⟩

theorem empty_part {r : ℕ} (b : ℤ) (A : Fin r → ℕ) (hA : ∀ i, 0 < A i) (d : ℕ)
    (hb : b < 0) (hde : Even d) : solutions r b A d = ∅ := by
  ext ⟨n, x⟩
  simp only [solutions, Set.mem_setOf_eq, V_cast, Set.mem_empty_iff_false, iff_false]
  intro h
  have h1 : b * (V A n : ℤ) < 0 :=
    mul_neg_of_neg_of_pos hb (by exact_mod_cast V_pos A hA n)
  have h2 : 0 ≤ x ^ d := hde.pow_nonneg x
  linarith

theorem infinite_one {r : ℕ} (hr : 0 < r) (b : ℤ) (A : Fin r → ℕ) :
    (solutions r b A 1).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ =>
    ((fun _ => k : Fin r → ℕ), b * (V A (fun _ => k) : ℤ))) ?_ ?_
  · intro k k' hk
    have := congrFun (congrArg Prod.fst hk) ⟨0, hr⟩
    exact this
  · intro k
    simp only [solutions, Set.mem_setOf_eq, V_cast, pow_one]

theorem infinite_two {r : ℕ} (hr : 0 < r) (b : ℤ) (hb : b ≠ 0) (A : Fin r → ℕ)
    (hA : ∀ i, 0 < A i) (d : ℕ) (hd2 : 2 ≤ d) (hdr : d ≤ r) (hsign : ¬ (b < 0 ∧ Even d)) :
    (solutions r b A d).Infinite := by
  classical
  set T := Finset.univ.filter (fun i : Fin r => i.val < d) with hT
  have hTc : T.card = d := by rw [hT, Fin.card_filter_val_lt]; omega
  set i0 : Fin r := ⟨0, hr⟩
  have hi0 : i0 ∈ T := by simp [hT, i0]; omega
  set P : ℤ := ∏ i ∈ T, (A i : ℤ) with hP
  have hPpos : 0 < P := Finset.prod_pos fun i _ => by exact_mod_cast hA i
  set R : ℤ := b * P ^ (d - 1) * (A i0 : ℤ) * d with hR
  have hRabs : 2 ≤ R.natAbs := by
    have h1 : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb
    have h2 : 1 ≤ (P ^ (d - 1)).natAbs := Int.natAbs_pos.mpr (pow_pos hPpos _).ne'
    have h3 : 1 ≤ (A i0 : ℤ).natAbs := by simp only [Int.natAbs_natCast]; exact hA i0
    rw [hR, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul]
    simp only [Int.natAbs_natCast] at h3 ⊢
    have : 1 * 1 * 1 * 2 ≤ b.natAbs * (P ^ (d - 1)).natAbs * A i0 * d :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) hd2
    omega
  -- the family
  let e : ℕ → ℕ := fun j => d * (2 * j + 1) - 1
  let u : ℕ → ℕ := fun j => R.natAbs ^ e j
  have hu : ∀ j, 1 ≤ u j := fun j => Nat.one_le_pow _ _ (by omega)
  let m : ℕ → ℕ := fun j => d * u j - 1
  let n : ℕ → Fin r → ℕ := fun j i => if i.val < d then (if i = i0 then m j + 1 else m j) else 0
  let x : ℕ → ℤ := fun j => ((m j).factorial : ℤ) * P ^ (u j - 1) * R ^ (2 * j + 1)
  have hRu : ∀ j, R * (u j : ℤ) = R ^ (d * (2 * j + 1)) := by
    intro j
    have he : d * (2 * j + 1) = e j + 1 := by
      have : 1 ≤ d * (2 * j + 1) := by nlinarith
      simp only [e]
      omega
    simp only [u]
    push_cast
    rw [he, pow_succ]
    rcases le_or_gt 0 R with h0 | h0
    · rw [abs_of_nonneg h0]; ring
    · have hbneg : b < 0 := by
        by_contra hb0
        push Not at hb0
        have : 0 ≤ R := by
          rw [hR]; have : (0 : ℤ) ≤ (A i0 : ℤ) := by positivity
          have : (0 : ℤ) ≤ P ^ (d - 1) := (pow_pos hPpos _).le
          positivity
        linarith
      have hdo : Odd d := by
        rcases Nat.even_or_odd d with h | h
        · exact absurd ⟨hbneg, h⟩ hsign
        · exact h
      have hee : Even (e j) := by
        simp only [e]
        obtain ⟨k, hk⟩ := hdo
        refine ⟨d * j + k, ?_⟩
        rw [hk]
        have : (2 * k + 1) * (2 * j + 1) = 2 * ((2 * k + 1) * j + k) + 1 := by ring
        omega
      rw [hee.pow_abs]; ring
  have hi0d : (i0 : Fin r).val < d := by simp only [i0]; omega
  have hmu : ∀ j, m j + 1 = d * u j := fun j => by
    have := hu j
    have : 1 ≤ d * u j := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    simp only [m]; omega
  refine Set.infinite_of_injective_forall_mem (f := fun j => (n j, x j)) ?_ ?_
  · intro j j' hjj
    have h := congrFun (congrArg Prod.fst hjj) i0
    have h' : m j = m j' := by simpa [n, hi0d] using h
    have h2 : d * u j = d * u j' := by rw [← hmu, ← hmu, h']
    have h3 : u j = u j' := Nat.eq_of_mul_eq_mul_left (by omega) h2
    have h4 : e j = e j' := Nat.pow_right_injective hRabs h3
    simp only [e] at h4
    have h5 : d * (2 * j + 1) = d * (2 * j' + 1) := by
      have : 1 ≤ d * (2 * j + 1) := by nlinarith
      have : 1 ≤ d * (2 * j' + 1) := by nlinarith
      omega
    have := Nat.eq_of_mul_eq_mul_left (by omega) h5
    omega
  · intro j
    simp only [solutions, Set.mem_setOf_eq]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin r => ¬ i.val < d),
        (((n j i).factorial : ℤ) * (A i : ℤ) ^ (n j i)) = 1 :=
      Finset.prod_eq_one fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [n, if_neg hi]
    have h2 : ∀ i ∈ T, (((n j i).factorial : ℤ) * (A i : ℤ) ^ (n j i)) =
        (((m j).factorial : ℤ) * (A i : ℤ) ^ (m j)) *
          (if i = i0 then ((m j : ℤ) + 1) * A i0 else 1) := by
      intro i hi
      have hid : i.val < d := by simpa [hT] using hi
      by_cases hii : i = i0
      · subst hii
        simp only [n, if_pos hid, eq_self_iff_true, if_true]
        rw [Nat.factorial_succ]
        push_cast; ring
      · simp only [n, if_pos hid, if_neg hii, mul_one]
    have hsplit : ∏ i, (((n j i).factorial : ℤ) * (A i : ℤ) ^ (n j i)) =
        ((m j).factorial : ℤ) ^ d * P ^ (m j) * (((m j : ℤ) + 1) * A i0) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin r => i.val < d), h1,
        mul_one, ← hT, Finset.prod_congr rfl h2, Finset.prod_mul_distrib,
        Finset.prod_ite_eq' T i0, if_pos hi0, Finset.prod_mul_distrib, Finset.prod_const, hTc,
        Finset.prod_pow]
    rw [hsplit]
    have hm1 : ((m j : ℕ) : ℤ) + 1 = (d : ℤ) * (u j : ℤ) := by exact_mod_cast hmu j
    obtain ⟨v, hv⟩ : ∃ v, u j = v + 1 := ⟨u j - 1, by have := hu j; omega⟩
    have hPm : P ^ (m j) = (P ^ (u j - 1)) ^ d * P ^ (d - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have hmv : m j + 1 = d * (v + 1) := by rw [hmu, hv]
      rw [hv, Nat.add_sub_cancel]
      have : d * (v + 1) = v * d + (d - 1) + 1 := by
        have : 1 ≤ d := by omega
        zify [this]; ring
      omega
    simp only [x]
    have hRd : (R ^ (2 * j + 1)) ^ d = R * (u j : ℤ) := by
      rw [← pow_mul, mul_comm, hRu]
    rw [mul_pow, mul_pow, hRd, hPm, hm1, hR]
    ring

theorem main_proof (r : ℕ) (hr : 0 < r) (b : ℤ) (hb : b ≠ 0) (A : Fin r → ℕ)
    (hA : ∀ i, 0 < A i) (d : ℕ) (hd : 0 < d) :
    (r < d → (solutions r b A d).Finite) ∧
    (d ≤ r → b < 0 → Even d → solutions r b A d = ∅) ∧
    (d ≤ r → ¬ (b < 0 ∧ Even d) → (solutions r b A d).Infinite) := by
  refine ⟨fun h => finite_part hr b hb A hA d hd h, fun _ hb' he => empty_part b A hA d hb' he,
    fun hdr hs => ?_⟩
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · obtain rfl : d = 1 := by omega
    exact infinite_one hr b A
  · exact infinite_two hr b hb A hA d h2 hdr hs

end OMA.P_arxiv_2308_11002


theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11002.main :=
  OMA.P_arxiv_2308_11002.main_proof
