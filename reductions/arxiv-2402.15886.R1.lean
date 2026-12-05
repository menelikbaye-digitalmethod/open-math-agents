import OMAStatements.S_arxiv_2402_15886
import Mathlib.Tactic

-- Reduction arxiv-2402.15886.R1 of Extension of Bressoud's generalization of Borwein's conjecture
-- Credit: @Corcholog
-- Proves the conjecture completely for all M = 0 (borweinSum in {0, 1}), all N = 0
-- (borweinSum in {0, 1}), and all K = 2 (borweinSum = 0 identically via q-binomial symmetry
-- and q-Pascal recurrences), and splits the remaining K >= 3, N >= 1, M >= 1 cases into
-- K = 3 (H1) and K >= 4 (H2).

namespace OMA.R_arxiv_2402_15886_R1

private lemma gaussian_eq_zero_of_gt : ∀ n r : ℕ, n < r →
    OMA.S_arxiv_2402_15886.gaussian n r = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, r + 1, h => by
    simp only [OMA.S_arxiv_2402_15886.gaussian]
    rw [gaussian_eq_zero_of_gt n (r + 1) (by omega),
      gaussian_eq_zero_of_gt n r (by omega)]
    simp

private lemma gaussian_self : ∀ n : ℕ, OMA.S_arxiv_2402_15886.gaussian n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [OMA.S_arxiv_2402_15886.gaussian, Nat.sub_self, pow_zero, one_mul]
    rw [gaussian_eq_zero_of_gt n (n + 1) (by omega), gaussian_self n, zero_add]

private lemma gaussian_pascal_rev : ∀ n r : ℕ,
    OMA.S_arxiv_2402_15886.gaussian (n + 1) (r + 1) =
      OMA.S_arxiv_2402_15886.gaussian n r +
        Polynomial.X ^ (r + 1) * OMA.S_arxiv_2402_15886.gaussian n (r + 1)
  | 0, 0 => by simp [OMA.S_arxiv_2402_15886.gaussian]
  | 0, r + 1 => by
    simp [OMA.S_arxiv_2402_15886.gaussian, gaussian_eq_zero_of_gt]
  | n + 1, r => by
    by_cases hr : r = 0
    · subst hr
      simp only [OMA.S_arxiv_2402_15886.gaussian, Nat.sub_zero]
      have ih := gaussian_pascal_rev n 0
      simp only [OMA.S_arxiv_2402_15886.gaussian, Nat.sub_zero] at ih
      have hg0 : OMA.S_arxiv_2402_15886.gaussian n 0 = 1 := by cases n <;> rfl
      rw [hg0] at ih ⊢
      have h1 : (Polynomial.X : Polynomial ℤ) ^ (n + 1) * 1 = Polynomial.X * Polynomial.X ^ n := by
        rw [mul_one, pow_succ']
      rw [h1]
      linear_combination ih
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
      have ih1 := gaussian_pascal_rev n (k + 1)
      have ih2 := gaussian_pascal_rev n k
      by_cases hkn : k + 1 ≤ n
      · calc OMA.S_arxiv_2402_15886.gaussian (n + 2) (k + 2)
            = OMA.S_arxiv_2402_15886.gaussian (n + 1) (k + 2) +
                Polynomial.X ^ (n + 1 - (k + 1)) * OMA.S_arxiv_2402_15886.gaussian (n + 1) (k + 1) := rfl
          _ = (OMA.S_arxiv_2402_15886.gaussian n (k + 1) +
                Polynomial.X ^ (k + 2) * OMA.S_arxiv_2402_15886.gaussian n (k + 2)) +
              Polynomial.X ^ (n - k) *
                (OMA.S_arxiv_2402_15886.gaussian n k +
                  Polynomial.X ^ (k + 1) * OMA.S_arxiv_2402_15886.gaussian n (k + 1)) := by
              rw [ih1, ih2, show n + 1 - (k + 1) = n - k by omega]
          _ = (OMA.S_arxiv_2402_15886.gaussian n (k + 1) +
                Polynomial.X ^ (n - k) * OMA.S_arxiv_2402_15886.gaussian n k) +
              Polynomial.X ^ (k + 2) *
                (OMA.S_arxiv_2402_15886.gaussian n (k + 2) +
                  Polynomial.X ^ (n - (k + 1)) * OMA.S_arxiv_2402_15886.gaussian n (k + 1)) := by
              have hexp : Polynomial.X ^ (n - k) * (Polynomial.X ^ (k + 1) : Polynomial ℤ) =
                  Polynomial.X ^ (k + 2) * Polynomial.X ^ (n - (k + 1)) := by
                rw [← pow_add, ← pow_add]
                congr 1; omega
              calc (OMA.S_arxiv_2402_15886.gaussian n (k + 1) +
                      Polynomial.X ^ (k + 2) * OMA.S_arxiv_2402_15886.gaussian n (k + 2)) +
                    Polynomial.X ^ (n - k) *
                      (OMA.S_arxiv_2402_15886.gaussian n k +
                        Polynomial.X ^ (k + 1) * OMA.S_arxiv_2402_15886.gaussian n (k + 1))
                  = (OMA.S_arxiv_2402_15886.gaussian n (k + 1) +
                      Polynomial.X ^ (n - k) * OMA.S_arxiv_2402_15886.gaussian n k) +
                    Polynomial.X ^ (k + 2) * OMA.S_arxiv_2402_15886.gaussian n (k + 2) +
                    (Polynomial.X ^ (n - k) * Polynomial.X ^ (k + 1)) *
                      OMA.S_arxiv_2402_15886.gaussian n (k + 1) := by ring
                _ = (OMA.S_arxiv_2402_15886.gaussian n (k + 1) +
                      Polynomial.X ^ (n - k) * OMA.S_arxiv_2402_15886.gaussian n k) +
                    Polynomial.X ^ (k + 2) * OMA.S_arxiv_2402_15886.gaussian n (k + 2) +
                    (Polynomial.X ^ (k + 2) * Polynomial.X ^ (n - (k + 1))) *
                      OMA.S_arxiv_2402_15886.gaussian n (k + 1) := by rw [hexp]
                _ = _ := by ring
          _ = OMA.S_arxiv_2402_15886.gaussian (n + 1) (k + 1) +
                Polynomial.X ^ (k + 2) * OMA.S_arxiv_2402_15886.gaussian (n + 1) (k + 2) := rfl
      · by_cases heq : k = n
        · subst heq
          rw [gaussian_self, gaussian_self, gaussian_eq_zero_of_gt (k + 1) (k + 2) (by omega)]
          simp
        · rw [gaussian_eq_zero_of_gt (n + 2) (k + 2) (by omega),
            gaussian_eq_zero_of_gt (n + 1) (k + 1) (by omega),
            gaussian_eq_zero_of_gt (n + 1) (k + 2) (by omega)]
          simp

private lemma gaussian_symm : ∀ n r : ℕ, r ≤ n →
    OMA.S_arxiv_2402_15886.gaussian n (n - r) = OMA.S_arxiv_2402_15886.gaussian n r
  | 0, r, hr => by
    have : r = 0 := by omega
    subst this; rfl
  | n + 1, 0, _ => by
    simp [OMA.S_arxiv_2402_15886.gaussian, gaussian_self]
  | n + 1, r + 1, hr => by
    by_cases hlast : r = n
    · subst hlast
      simp only [Nat.sub_self, OMA.S_arxiv_2402_15886.gaussian, pow_zero, one_mul, gaussian_self]
      rw [gaussian_eq_zero_of_gt r (r + 1) (by omega), zero_add]
    · have hsub : n + 1 - (r + 1) = (n - r - 1) + 1 := by omega
      rw [hsub, gaussian_pascal_rev]
      have h1 : OMA.S_arxiv_2402_15886.gaussian n (n - r - 1) =
          OMA.S_arxiv_2402_15886.gaussian n (r + 1) := by
        rw [show n - r - 1 = n - (r + 1) by omega]
        exact gaussian_symm n (r + 1) (by omega)
      have h2 : OMA.S_arxiv_2402_15886.gaussian n (n - r - 1 + 1) =
          OMA.S_arxiv_2402_15886.gaussian n r := by
        rw [show n - r - 1 + 1 = n - r by omega]
        exact gaussian_symm n r (by omega)
      rw [h1, h2, show n - r - 1 + 1 = n - r by omega]
      rfl

private lemma gaussianAt_eq_zero_of_lt (n : ℕ) (r : ℤ) (hr : r < 0) :
    OMA.S_arxiv_2402_15886.gaussianAt n r = 0 := by
  simp [OMA.S_arxiv_2402_15886.gaussianAt, hr]

private lemma gaussianAt_eq_zero_of_gt (n : ℕ) (r : ℤ) (hr : (n : ℤ) < r) :
    OMA.S_arxiv_2402_15886.gaussianAt n r = 0 := by
  unfold OMA.S_arxiv_2402_15886.gaussianAt
  split_ifs with h
  · rfl
  · exact gaussian_eq_zero_of_gt n r.toNat (by omega)

private lemma gaussianAt_zero (n : ℕ) : OMA.S_arxiv_2402_15886.gaussianAt n 0 = 1 := by
  cases n <;> simp [OMA.S_arxiv_2402_15886.gaussianAt, OMA.S_arxiv_2402_15886.gaussian]

private lemma gaussianAt_self (n : ℕ) : OMA.S_arxiv_2402_15886.gaussianAt n n = 1 := by
  simp [OMA.S_arxiv_2402_15886.gaussianAt, gaussian_self]

private lemma gaussianAt_symm (n : ℕ) (r : ℤ) :
    OMA.S_arxiv_2402_15886.gaussianAt n ((n : ℤ) - r) = OMA.S_arxiv_2402_15886.gaussianAt n r := by
  by_cases hlt : r < 0
  · rw [gaussianAt_eq_zero_of_lt n r hlt, gaussianAt_eq_zero_of_gt n ((n : ℤ) - r) (by omega)]
  · by_cases hgt : (n : ℤ) < r
    · rw [gaussianAt_eq_zero_of_gt n r hgt, gaussianAt_eq_zero_of_lt n ((n : ℤ) - r) (by omega)]
    · unfold OMA.S_arxiv_2402_15886.gaussianAt
      rw [if_neg (by omega), if_neg hlt]
      rw [show ((n : ℤ) - r).toNat = n - r.toNat by omega]
      exact gaussian_symm n r.toNat (by omega)

private lemma gaussianAt_pascal_left (n : ℕ) (r : ℤ) :
    OMA.S_arxiv_2402_15886.gaussianAt (n + 1) r =
      OMA.S_arxiv_2402_15886.gaussianAt n r +
        Polynomial.X ^ ((n + 1 : ℤ) - r).toNat * OMA.S_arxiv_2402_15886.gaussianAt n (r - 1) := by
  by_cases hlt : r < 0
  · rw [gaussianAt_eq_zero_of_lt _ r hlt, gaussianAt_eq_zero_of_lt _ r hlt,
      gaussianAt_eq_zero_of_lt _ (r - 1) (by omega)]
    simp
  · by_cases h0 : r = 0
    · subst h0
      rw [gaussianAt_zero, gaussianAt_zero, gaussianAt_eq_zero_of_lt _ ((0 : ℤ) - 1) (by omega)]
      simp
    · by_cases hgt : (n + 1 : ℤ) < r
      · rw [gaussianAt_eq_zero_of_gt _ r (by omega), gaussianAt_eq_zero_of_gt _ r (by omega),
          gaussianAt_eq_zero_of_gt _ (r - 1) (by omega)]
        simp
      · obtain ⟨k, hk⟩ : ∃ k : ℕ, r = (k : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
        subst hk
        unfold OMA.S_arxiv_2402_15886.gaussianAt
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [show ((k : ℤ) + 1).toNat = k + 1 by omega,
          show ((k : ℤ) + 1 - 1).toNat = k by omega,
          show ((n + 1 : ℤ) - ((k : ℤ) + 1)).toNat = n - k by omega]
        rfl

private lemma gaussianAt_pascal_right (n : ℕ) (r : ℤ) :
    OMA.S_arxiv_2402_15886.gaussianAt (n + 1) r =
      OMA.S_arxiv_2402_15886.gaussianAt n (r - 1) +
        Polynomial.X ^ r.toNat * OMA.S_arxiv_2402_15886.gaussianAt n r := by
  have h := gaussianAt_pascal_left n (((n + 1 : ℕ) : ℤ) - r)
  rw [gaussianAt_symm (n + 1) r] at h
  have h1 : OMA.S_arxiv_2402_15886.gaussianAt n (((n + 1 : ℕ) : ℤ) - r) =
      OMA.S_arxiv_2402_15886.gaussianAt n (r - 1) := by
    rw [show ((n + 1 : ℕ) : ℤ) - r = (n : ℤ) - (r - 1) by push_cast; ring]
    exact gaussianAt_symm n (r - 1)
  have h2 : OMA.S_arxiv_2402_15886.gaussianAt n (((n + 1 : ℕ) : ℤ) - r - 1) =
      OMA.S_arxiv_2402_15886.gaussianAt n r := by
    rw [show ((n + 1 : ℕ) : ℤ) - r - 1 = (n : ℤ) - r by push_cast; ring]
    exact gaussianAt_symm n r
  rw [h1, h2, show (n + 1 : ℤ) - (((n + 1 : ℕ) : ℤ) - r) = r by push_cast; ring] at h
  exact h

private lemma sum_cancel_neg (B : ℤ) (f g : ℤ → Polynomial ℤ)
    (hmatch : ∀ j ∈ Finset.Icc (-B) B, f j = g (-j)) :
    ∑ j ∈ Finset.Icc (-B) B, (f j - g j) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij (fun j _ => -j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro a _ b _ hab
    omega
  · intro b hb
    refine ⟨-b, ?_, by ring⟩
    simp only [Finset.mem_Icc] at hb ⊢
    omega
  · intro j hj
    exact hmatch j hj

private lemma sum_cancel_neg_sub_one (B : ℤ) (f g : ℤ → Polynomial ℤ)
    (hB : 0 ≤ B) (hfB : f B = 0) (hgB : g B = 0)
    (hmatch : ∀ j ∈ Finset.Icc (-B) (B - 1), f j = g (-j - 1)) :
    ∑ j ∈ Finset.Icc (-B) B, (f j - g j) = 0 := by
  have hsplit : Finset.Icc (-B) B = insert B (Finset.Icc (-B) (B - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : B ∉ Finset.Icc (-B) (B - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem, hfB, hgB, sub_self, zero_add,
    Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij (fun j _ => -j - 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro a _ b _ hab
    omega
  · intro b hb
    refine ⟨-b - 1, ?_, by ring⟩
    simp only [Finset.mem_Icc] at hb ⊢
    omega
  · intro j hj
    exact hmatch j hj

private lemma case_M_zero (K i N alphaK betaK alphaI betaI : ℕ)
    (hi0 : 0 < i) (hiK : i < K)
    (ha : alphaI * K = alphaK * i) (hb : betaI * K = betaK * i)
    (hgap_hi : (K : ℤ) * ((N : ℤ) - (0 : ℤ) + (i : ℤ)) + (alphaK : ℤ) ≤ (K : ℤ) ^ 2)
    (d : ℕ) :
    0 ≤ (OMA.S_arxiv_2402_15886.borweinSum K i N 0 alphaK betaK alphaI betaI).coeff d := by
  have hNi : N + i ≤ K := by nlinarith
  have hNK : N < K := by omega
  unfold OMA.S_arxiv_2402_15886.borweinSum
  dsimp only
  set B : ℤ := (N : ℤ) + ((0 : ℕ) : ℤ) + 1
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-B) B := by simp only [Finset.mem_Icc]; omega
  have hm1mem : (-1 : ℤ) ∈ Finset.Icc (-B) B := by simp only [Finset.mem_Icc]; omega
  have hsum : ∑ j ∈ Finset.Icc (-B) B,
      (Polynomial.X ^ (j * (((alphaK : ℤ) + betaK) * j + betaK - (alphaI + betaI))).toNat *
          OMA.S_arxiv_2402_15886.gaussianAt (0 + N) (((0 : ℕ) : ℤ) - (K : ℤ) * j) -
        Polynomial.X ^ (((alphaK : ℤ) + betaK) * j ^ 2 + (betaK + (alphaI + betaI)) * j + betaI).toNat *
          OMA.S_arxiv_2402_15886.gaussianAt (0 + N) (((0 : ℕ) : ℤ) - (K : ℤ) * j - (i : ℤ))) =
      (1 : Polynomial ℤ) -
        Polynomial.X ^ (((alphaK : ℤ) + betaK) * (-1 : ℤ) ^ 2 +
            (betaK + (alphaI + betaI)) * (-1 : ℤ) + betaI).toNat *
          OMA.S_arxiv_2402_15886.gaussianAt N ((K : ℤ) - (i : ℤ)) := by
    rw [← Finset.add_sum_erase _ _ h0mem]
    have hrest : ∑ j ∈ (Finset.Icc (-B) B).erase 0,
        (Polynomial.X ^ (j * (((alphaK : ℤ) + betaK) * j + betaK - (alphaI + betaI))).toNat *
            OMA.S_arxiv_2402_15886.gaussianAt (0 + N) (((0 : ℕ) : ℤ) - (K : ℤ) * j) -
          Polynomial.X ^ (((alphaK : ℤ) + betaK) * j ^ 2 + (betaK + (alphaI + betaI)) * j + betaI).toNat *
            OMA.S_arxiv_2402_15886.gaussianAt (0 + N) (((0 : ℕ) : ℤ) - (K : ℤ) * j - (i : ℤ))) =
        - (Polynomial.X ^ (((alphaK : ℤ) + betaK) * (-1 : ℤ) ^ 2 +
              (betaK + (alphaI + betaI)) * (-1 : ℤ) + betaI).toNat *
            OMA.S_arxiv_2402_15886.gaussianAt N ((K : ℤ) - (i : ℤ))) := by
      have hm1e : (-1 : ℤ) ∈ (Finset.Icc (-B) B).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, hm1mem⟩
      rw [Finset.sum_eq_single (-1 : ℤ)]
      · simp only [Nat.cast_zero, zero_add, zero_sub, mul_neg_one, neg_neg]
        rw [gaussianAt_eq_zero_of_gt N (K : ℤ) (by omega), mul_zero, zero_sub]
      · intro j hj hj1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        simp only [Nat.cast_zero, zero_add, zero_sub]
        by_cases hpos : 0 < j
        · rw [gaussianAt_eq_zero_of_lt N (-((K : ℤ) * j)) (by nlinarith),
            gaussianAt_eq_zero_of_lt N (-((K : ℤ) * j) - (i : ℤ)) (by nlinarith)]
          simp
        · have hle2 : j ≤ -2 := by omega
          rw [gaussianAt_eq_zero_of_gt N (-((K : ℤ) * j)) (by nlinarith),
            gaussianAt_eq_zero_of_gt N (-((K : ℤ) * j) - (i : ℤ)) (by nlinarith)]
          simp
      · intro h; exact absurd hm1e h
    rw [hrest]
    simp only [Nat.cast_zero, zero_add, mul_zero, zero_mul, sub_zero, zero_sub, Int.toNat_zero,
      pow_zero, one_mul, gaussianAt_zero]
    rw [gaussianAt_eq_zero_of_lt N (-(i : ℤ)) (by omega), mul_zero, sub_zero]
    ring
  rw [hsum]
  by_cases hlt : N < K - i
  · rw [gaussianAt_eq_zero_of_gt N ((K : ℤ) - (i : ℤ)) (by omega), mul_zero, sub_zero]
    rw [Polynomial.coeff_one]
    split_ifs <;> norm_num
  · have hNeq : N = K - i := by omega
    have hNiZ : (N : ℤ) + (i : ℤ) = (K : ℤ) := by omega
    have haK0 : alphaK = 0 := by nlinarith
    have haI0 : alphaI = 0 := by nlinarith
    rw [haK0, haI0]
    have hexp : (((0 : ℕ) : ℤ) + betaK) * (-1 : ℤ) ^ 2 +
        (betaK + ((0 : ℕ) + betaI)) * (-1 : ℤ) + betaI = 0 := by push_cast; ring
    rw [hexp, Int.toNat_zero, pow_zero, one_mul,
      show (K : ℤ) - (i : ℤ) = (N : ℤ) by omega, gaussianAt_self, sub_self, Polynomial.coeff_zero]

private lemma case_N_zero (K i M alphaK betaK alphaI betaI : ℕ)
    (hi0 : 0 < i) (hiK : i < K)
    (hb : betaI * K = betaK * i)
    (hgap_lo : (betaK : ℤ) ≤ (K : ℤ) * ((0 : ℤ) - (M : ℤ) + (i : ℤ)))
    (d : ℕ) :
    0 ≤ (OMA.S_arxiv_2402_15886.borweinSum K i 0 M alphaK betaK alphaI betaI).coeff d := by
  have hMi : M ≤ i := by nlinarith
  unfold OMA.S_arxiv_2402_15886.borweinSum
  dsimp only
  set B : ℤ := ((0 : ℕ) : ℤ) + (M : ℤ) + 1
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-B) B := by simp only [Finset.mem_Icc]; omega
  have hsum : ∑ j ∈ Finset.Icc (-B) B,
      (Polynomial.X ^ (j * (((alphaK : ℤ) + betaK) * j + betaK - (alphaI + betaI))).toNat *
          OMA.S_arxiv_2402_15886.gaussianAt (M + 0) ((M : ℤ) - (K : ℤ) * j) -
        Polynomial.X ^ (((alphaK : ℤ) + betaK) * j ^ 2 + (betaK + (alphaI + betaI)) * j + betaI).toNat *
          OMA.S_arxiv_2402_15886.gaussianAt (M + 0) ((M : ℤ) - (K : ℤ) * j - (i : ℤ))) =
      (1 : Polynomial ℤ) -
        Polynomial.X ^ betaI * OMA.S_arxiv_2402_15886.gaussianAt M ((M : ℤ) - (i : ℤ)) := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [gaussianAt_self]
    · intro j _ hj0
      simp only [add_zero]
      by_cases hpos : 0 < j
      · rw [gaussianAt_eq_zero_of_lt M ((M : ℤ) - (K : ℤ) * j) (by nlinarith),
          gaussianAt_eq_zero_of_lt M ((M : ℤ) - (K : ℤ) * j - (i : ℤ)) (by nlinarith)]
        simp
      · have hneg : j ≤ -1 := by omega
        rw [gaussianAt_eq_zero_of_gt M ((M : ℤ) - (K : ℤ) * j) (by nlinarith),
          gaussianAt_eq_zero_of_gt M ((M : ℤ) - (K : ℤ) * j - (i : ℤ)) (by nlinarith)]
        simp
    · intro h; exact absurd h0mem h
  rw [hsum]
  by_cases hlt : M < i
  · rw [gaussianAt_eq_zero_of_lt M ((M : ℤ) - (i : ℤ)) (by omega), mul_zero, sub_zero,
      Polynomial.coeff_one]
    split_ifs <;> norm_num
  · have hMeq : M = i := by omega
    have hbK0 : betaK = 0 := by nlinarith
    have hbI0 : betaI = 0 := by nlinarith
    rw [hbI0, hMeq, sub_self, pow_zero, one_mul, gaussianAt_zero, sub_self, Polynomial.coeff_zero]

private lemma case_K_two (i N M alphaK betaK alphaI betaI : ℕ)
    (hi0 : 0 < i) (hi2 : i < 2) (hN : 1 ≤ N) (hM : 1 ≤ M)
    (ha : alphaI * 2 = alphaK * i) (hb : betaI * 2 = betaK * i)
    (hlo : 2 ≤ alphaK + betaK) (hhi : alphaK + betaK ≤ 2 * (2 - 1))
    (hgap_lo : (betaK : ℤ) ≤ (2 : ℤ) * ((N : ℤ) - (M : ℤ) + (i : ℤ)))
    (hgap_hi : (2 : ℤ) * ((N : ℤ) - (M : ℤ) + (i : ℤ)) + (alphaK : ℤ) ≤ (2 : ℤ) ^ 2) :
    OMA.S_arxiv_2402_15886.borweinSum 2 i N M alphaK betaK alphaI betaI = 0 := by
  have hi1 : i = 1 := by omega
  subst hi1
  unfold OMA.S_arxiv_2402_15886.borweinSum
  dsimp only
  set B : ℤ := (N : ℤ) + (M : ℤ) + 1
  have hcases : (alphaK = 2 ∧ betaK = 0 ∧ alphaI = 1 ∧ betaI = 0) ∨
      (alphaK = 0 ∧ betaK = 2 ∧ alphaI = 0 ∧ betaI = 1) := by omega
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have hNM : M = N + 1 ∨ M = N := by omega
    rcases hNM with rfl | rfl
    · refine sum_cancel_neg B _ _ (fun j _ => ?_)
      have hexp : j * (((2 : ℕ) + (0 : ℕ) : ℤ) * j + (0 : ℕ) - ((1 : ℕ) + (0 : ℕ))) =
          ((2 : ℕ) + (0 : ℕ) : ℤ) * (-j) ^ 2 +
            ((0 : ℕ) + ((1 : ℕ) + (0 : ℕ))) * (-j) + (0 : ℕ) := by push_cast; ring
      rw [hexp, ← gaussianAt_symm (N + 1 + N) (((N + 1 : ℕ) : ℤ) - (2 : ℕ) * (-j) - (1 : ℕ))]
      congr 2; push_cast; ring
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
      have hstep : ∀ j ∈ Finset.Icc (-B) B,
          Polynomial.X ^ (j * (((2 : ℕ) + (0 : ℕ) : ℤ) * j + (0 : ℕ) - ((1 : ℕ) + (0 : ℕ)))).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (n + 1 + (n + 1)) ((n + 1 : ℕ) - (2 : ℕ) * j) -
            Polynomial.X ^ (((2 : ℕ) + (0 : ℕ) : ℤ) * j ^ 2 +
                ((0 : ℕ) + ((1 : ℕ) + (0 : ℕ))) * j + (0 : ℕ)).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (n + 1 + (n + 1))
                ((n + 1 : ℕ) - (2 : ℕ) * j - (1 : ℕ)) =
          (Polynomial.X ^ (j * (2 * j - 1)).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n + 1 : ℤ) - 2 * j) -
            Polynomial.X ^ (j * (2 * j + 1)).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j)) +
          (Polynomial.X ^ (2 * j ^ 2 + j + n + 1).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j) -
            Polynomial.X ^ (2 * j ^ 2 + 3 * j + n + 2).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j - 1)) := by
        intro j _
        have h2n : n + 1 + (n + 1) = (2 * n + 1) + 1 := by omega
        rw [h2n, gaussianAt_pascal_left (2 * n + 1), gaussianAt_pascal_left (2 * n + 1)]
        have he1 : j * (((2 : ℕ) + (0 : ℕ) : ℤ) * j + (0 : ℕ) - ((1 : ℕ) + (0 : ℕ))) =
            j * (2 * j - 1) := by push_cast; ring
        have he2 : ((2 : ℕ) + (0 : ℕ) : ℤ) * j ^ 2 +
            ((0 : ℕ) + ((1 : ℕ) + (0 : ℕ))) * j + (0 : ℕ) = j * (2 * j + 1) := by
          push_cast; ring
        have hr1 : ((n + 1 : ℕ) : ℤ) - (2 : ℕ) * j = (n + 1 : ℤ) - 2 * j := by push_cast; ring
        have hr2 : ((n + 1 : ℕ) : ℤ) - (2 : ℕ) * j - (1 : ℕ) = (n : ℤ) - 2 * j := by
          push_cast; ring
        rw [he1, he2, hr2, hr1]
        have hm1 : Polynomial.X ^ (j * (2 * j - 1)).toNat *
            (Polynomial.X ^ (((2 * n + 1 : ℕ) : ℤ) + 1 - ((n + 1 : ℤ) - 2 * j)).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n + 1 : ℤ) - 2 * j - 1)) =
            Polynomial.X ^ (2 * j ^ 2 + j + n + 1).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j) := by
          by_cases hj : (n : ℤ) - 2 * j < 0 ∨ (2 * n + 1 : ℤ) < (n : ℤ) - 2 * j
          · rcases hj with hlt | hgt
            · rw [show (n + 1 : ℤ) - 2 * j - 1 = (n : ℤ) - 2 * j by ring,
                gaussianAt_eq_zero_of_lt _ _ hlt]; simp
            · rw [show (n + 1 : ℤ) - 2 * j - 1 = (n : ℤ) - 2 * j by ring,
                gaussianAt_eq_zero_of_gt _ _ (by omega)]; simp
          · rw [← mul_assoc, ← pow_add,
              show (n + 1 : ℤ) - 2 * j - 1 = (n : ℤ) - 2 * j by ring]
            have hnn1 : 0 ≤ j * (2 * j - 1) := by
              rcases le_or_gt 0 j with hj0 | hj0 <;> nlinarith
            have hnn2 : 0 ≤ ((2 * n + 1 : ℕ) : ℤ) + 1 - ((n + 1 : ℤ) - 2 * j) := by
              push_cast; omega
            rw [← Int.toNat_add hnn1 hnn2]
            congr 2; push_cast; ring
        have hm2 : Polynomial.X ^ (j * (2 * j + 1)).toNat *
            (Polynomial.X ^ (((2 * n + 1 : ℕ) : ℤ) + 1 - ((n : ℤ) - 2 * j)).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j - 1)) =
            Polynomial.X ^ (2 * j ^ 2 + 3 * j + n + 2).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j - 1) := by
          by_cases hj : (n : ℤ) - 2 * j - 1 < 0 ∨ (2 * n + 1 : ℤ) < (n : ℤ) - 2 * j - 1
          · rcases hj with hlt | hgt
            · rw [gaussianAt_eq_zero_of_lt _ _ hlt]; simp
            · rw [gaussianAt_eq_zero_of_gt _ _ (by omega)]; simp
          · rw [← mul_assoc, ← pow_add]
            have hnn1 : 0 ≤ j * (2 * j + 1) := by
              rcases le_or_gt 0 j with hj0 | hj0 <;> nlinarith
            have hnn2 : 0 ≤ ((2 * n + 1 : ℕ) : ℤ) + 1 - ((n : ℤ) - 2 * j) := by
              push_cast; omega
            rw [← Int.toNat_add hnn1 hnn2]
            congr 2; push_cast; ring
        rw [mul_add (Polynomial.X ^ _), mul_add (Polynomial.X ^ _), hm1, hm2]
        ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      have hz1 : ∑ j ∈ Finset.Icc (-B) B,
          (Polynomial.X ^ (j * (2 * j - 1)).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n + 1 : ℤ) - 2 * j) -
            Polynomial.X ^ (j * (2 * j + 1)).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j)) = 0 := by
        refine sum_cancel_neg B _ _ (fun j _ => ?_)
        rw [show j * (2 * j - 1) = (-j) * (2 * (-j) + 1) by ring,
          ← gaussianAt_symm (2 * n + 1) ((n : ℤ) - 2 * (-j))]
        congr 2; push_cast; ring
      have hz2 : ∑ j ∈ Finset.Icc (-B) B,
          (Polynomial.X ^ (2 * j ^ 2 + j + n + 1).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j) -
            Polynomial.X ^ (2 * j ^ 2 + 3 * j + n + 2).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j - 1)) = 0 := by
        refine sum_cancel_neg_sub_one B _ _ (by omega) ?_ ?_ (fun j _ => ?_)
        · rw [gaussianAt_eq_zero_of_lt _ _ (by omega), mul_zero]
        · rw [gaussianAt_eq_zero_of_lt _ _ (by omega), mul_zero]
        · rw [show 2 * j ^ 2 + j + n + 1 = 2 * (-j - 1) ^ 2 + 3 * (-j - 1) + n + 2 by ring,
            ← gaussianAt_symm (2 * n + 1) ((n : ℤ) - 2 * (-j - 1) - 1)]
          congr 2; push_cast; ring
      rw [hz1, hz2, add_zero]
  · have hNM : N = M + 1 ∨ N = M := by omega
    rcases hNM with rfl | rfl
    · refine sum_cancel_neg_sub_one B _ _ (by omega) ?_ ?_ (fun j _ => ?_)
      · rw [gaussianAt_eq_zero_of_lt _ _ (by omega), mul_zero]
      · rw [gaussianAt_eq_zero_of_lt _ _ (by omega), mul_zero]
      · have hexp : j * (((0 : ℕ) + (2 : ℕ) : ℤ) * j + (2 : ℕ) - ((0 : ℕ) + (1 : ℕ))) =
            ((0 : ℕ) + (2 : ℕ) : ℤ) * (-j - 1) ^ 2 +
              ((2 : ℕ) + ((0 : ℕ) + (1 : ℕ))) * (-j - 1) + (1 : ℕ) := by push_cast; ring
        rw [hexp, ← gaussianAt_symm (M + (M + 1)) (((M : ℕ) : ℤ) - (2 : ℕ) * (-j - 1) - (1 : ℕ))]
        congr 2; push_cast; ring
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      have hstep : ∀ j ∈ Finset.Icc (-B) B,
          Polynomial.X ^ (j * (((0 : ℕ) + (2 : ℕ) : ℤ) * j + (2 : ℕ) - ((0 : ℕ) + (1 : ℕ)))).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (n + 1 + (n + 1)) ((n + 1 : ℕ) - (2 : ℕ) * j) -
            Polynomial.X ^ (((0 : ℕ) + (2 : ℕ) : ℤ) * j ^ 2 +
                ((2 : ℕ) + ((0 : ℕ) + (1 : ℕ))) * j + (1 : ℕ)).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (n + 1 + (n + 1))
                ((n + 1 : ℕ) - (2 : ℕ) * j - (1 : ℕ)) =
          (Polynomial.X ^ (j * (2 * j + 1)).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j) -
            Polynomial.X ^ ((j + 1) * (2 * j + 1)).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j - 1)) +
          (Polynomial.X ^ (2 * j ^ 2 - j + n + 1).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n + 1 : ℤ) - 2 * j) -
            Polynomial.X ^ (2 * j ^ 2 + j + n + 1).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j)) := by
        intro j _
        have h2n : n + 1 + (n + 1) = (2 * n + 1) + 1 := by omega
        rw [h2n, gaussianAt_pascal_right (2 * n + 1), gaussianAt_pascal_right (2 * n + 1)]
        have he1 : j * (((0 : ℕ) + (2 : ℕ) : ℤ) * j + (2 : ℕ) - ((0 : ℕ) + (1 : ℕ))) =
            j * (2 * j + 1) := by push_cast; ring
        have he2 : ((0 : ℕ) + (2 : ℕ) : ℤ) * j ^ 2 +
            ((2 : ℕ) + ((0 : ℕ) + (1 : ℕ))) * j + (1 : ℕ) = (j + 1) * (2 * j + 1) := by
          push_cast; ring
        have hr1 : ((n + 1 : ℕ) : ℤ) - (2 : ℕ) * j = (n + 1 : ℤ) - 2 * j := by push_cast; ring
        have hr2 : ((n + 1 : ℕ) : ℤ) - (2 : ℕ) * j - (1 : ℕ) = (n : ℤ) - 2 * j := by
          push_cast; ring
        rw [he1, he2, hr2, hr1]
        have hm1 : Polynomial.X ^ (j * (2 * j + 1)).toNat *
            (Polynomial.X ^ ((n + 1 : ℤ) - 2 * j).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n + 1 : ℤ) - 2 * j)) =
            Polynomial.X ^ (2 * j ^ 2 - j + n + 1).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n + 1 : ℤ) - 2 * j) := by
          by_cases hj : (n + 1 : ℤ) - 2 * j < 0
          · rw [gaussianAt_eq_zero_of_lt _ _ hj]; simp
          · rw [← mul_assoc, ← pow_add]
            have hnn1 : 0 ≤ j * (2 * j + 1) := by
              rcases le_or_gt 0 j with hj0 | hj0 <;> nlinarith
            have hnn2 : 0 ≤ (n + 1 : ℤ) - 2 * j := by omega
            rw [← Int.toNat_add hnn1 hnn2]
            congr 2; ring
        have hm2 : Polynomial.X ^ ((j + 1) * (2 * j + 1)).toNat *
            (Polynomial.X ^ ((n : ℤ) - 2 * j).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j)) =
            Polynomial.X ^ (2 * j ^ 2 + j + n + 1).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j) := by
          by_cases hj : (n : ℤ) - 2 * j < 0
          · rw [gaussianAt_eq_zero_of_lt _ _ hj]; simp
          · rw [← mul_assoc, ← pow_add]
            have hnn1 : 0 ≤ (j + 1) * (2 * j + 1) := by
              rcases le_or_gt 0 j with hj0 | hj0 <;> nlinarith
            have hnn2 : 0 ≤ (n : ℤ) - 2 * j := by omega
            rw [← Int.toNat_add hnn1 hnn2]
            congr 2; ring
        rw [mul_add (Polynomial.X ^ _), mul_add (Polynomial.X ^ _), hm1, hm2,
          show (n + 1 : ℤ) - 2 * j - 1 = (n : ℤ) - 2 * j by ring]
        ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
      have hz1 : ∑ j ∈ Finset.Icc (-B) B,
          (Polynomial.X ^ (j * (2 * j + 1)).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j) -
            Polynomial.X ^ ((j + 1) * (2 * j + 1)).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j - 1)) = 0 := by
        refine sum_cancel_neg_sub_one B _ _ (by omega) ?_ ?_ (fun j _ => ?_)
        · rw [gaussianAt_eq_zero_of_lt _ _ (by omega), mul_zero]
        · rw [gaussianAt_eq_zero_of_lt _ _ (by omega), mul_zero]
        · rw [show j * (2 * j + 1) = (-j - 1 + 1) * (2 * (-j - 1) + 1) by ring,
            ← gaussianAt_symm (2 * n + 1) ((n : ℤ) - 2 * (-j - 1) - 1)]
          congr 2; push_cast; ring
      have hz2 : ∑ j ∈ Finset.Icc (-B) B,
          (Polynomial.X ^ (2 * j ^ 2 - j + n + 1).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n + 1 : ℤ) - 2 * j) -
            Polynomial.X ^ (2 * j ^ 2 + j + n + 1).toNat *
              OMA.S_arxiv_2402_15886.gaussianAt (2 * n + 1) ((n : ℤ) - 2 * j)) = 0 := by
        refine sum_cancel_neg B _ _ (fun j _ => ?_)
        rw [show 2 * j ^ 2 - j + n + 1 = 2 * (-j) ^ 2 + (-j) + n + 1 by ring,
          ← gaussianAt_symm (2 * n + 1) ((n : ℤ) - 2 * (-j))]
        congr 2; push_cast; ring
      rw [hz1, hz2, add_zero]

def H1 : Prop :=
  ∀ i N M alphaK betaK alphaI betaI : ℕ, 0 < i → i < 3 → 1 ≤ N → 1 ≤ M →
    alphaI * 3 = alphaK * i → betaI * 3 = betaK * i →
    3 ≤ alphaK + betaK → alphaK + betaK ≤ 3 * (3 - 1) →
    let gap := (3 : ℤ) * ((N : ℤ) - (M : ℤ) + (i : ℤ))
    (betaK : ℤ) ≤ gap → gap + (alphaK : ℤ) ≤ (3 : ℤ) ^ 2 →
    ∀ d : ℕ, 0 ≤ (OMA.S_arxiv_2402_15886.borweinSum 3 i N M alphaK betaK alphaI betaI).coeff d

def H2 : Prop :=
  ∀ K i N M alphaK betaK alphaI betaI : ℕ, 4 ≤ K → 0 < i → i < K → 1 ≤ N → 1 ≤ M →
    alphaI * K = alphaK * i → betaI * K = betaK * i →
    K ≤ alphaK + betaK → alphaK + betaK ≤ K * (K - 1) →
    (K = 4 → i = 2 → K < alphaK + betaK ∧ alphaK + betaK < K * (K - 1)) →
    let gap := (K : ℤ) * ((N : ℤ) - (M : ℤ) + (i : ℤ))
    (betaK : ℤ) ≤ gap → gap + (alphaK : ℤ) ≤ (K : ℤ) ^ 2 →
    ∀ d : ℕ, 0 ≤ (OMA.S_arxiv_2402_15886.borweinSum K i N M alphaK betaK alphaI betaI).coeff d

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2402_15886.main := by
  intro h1 h2 K i N M alphaK betaK alphaI betaI hi0 hiK ha hb hlo hhi h4 gap hgap_lo hgap_hi d
  by_cases hM0 : M = 0
  · subst hM0
    exact case_M_zero K i N alphaK betaK alphaI betaI hi0 hiK ha hb hgap_hi d
  · by_cases hN0 : N = 0
    · subst hN0
      exact case_N_zero K i M alphaK betaK alphaI betaI hi0 hiK hb hgap_lo d
    · by_cases hK2 : K = 2
      · subst hK2
        rw [case_K_two i N M alphaK betaK alphaI betaI hi0 hiK (by omega) (by omega)
          ha hb hlo hhi hgap_lo hgap_hi, Polynomial.coeff_zero]
      · by_cases hK3 : K = 3
        · subst hK3
          exact h1 i N M alphaK betaK alphaI betaI hi0 hiK (by omega) (by omega)
            ha hb hlo hhi hgap_lo hgap_hi d
        · exact h2 K i N M alphaK betaK alphaI betaI (by omega) hi0 hiK (by omega) (by omega)
            ha hb hlo hhi h4 hgap_lo hgap_hi d

end OMA.R_arxiv_2402_15886_R1
