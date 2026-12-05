import OMAStatements.S_oeis_a076043

-- Reduction oeis-a076043.R1 of A076043: a(1)=2; for n>1, a(n) is smallest squarefree number (greater than 1) not occurring earlier such that a(n) + a(n-1) is a square.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Existence and the tail of the greedy squarefree square-sum sequence

`H1` is the existence of the greedy listing. Its proof needs the classical theorem that
`k^2 - p` takes squarefree values for infinitely many `k` (Estermann's squarefree-value
sieve, including the reducible `k^2 - p` when `p` is a square); that theorem is not in
Mathlib, and the finite set of already used values removes only finitely many candidates,
so the least eligible value always exists. `H1` is strictly weaker than the target: it says
nothing about which squarefree numbers occur.

`H2` is the open dynamical core: every squarefree `m > 38` occurs in every greedy listing.

`main` proves the remaining finite part `m <= 38` inside this file: it computes the first
36 terms of the greedy sequence from the definition (each is forced by leastness) and
checks that all squarefree `m <= 38` occur among them.
-/

namespace OMA.R_oeis_a076043_R1

open OMA.S_oeis_a076043

/-- The greedy step: a candidate `cnext` that is eligible and below every smaller eligible
number is the next term. -/
lemma eq_next {a : ℕ → ℕ} (ha : IsGreedy a) {n cprev cnext : ℕ} (hn : 1 ≤ n)
    (hprev : a n = cprev)
    (hc1 : 1 < cnext) (hcsf : Squarefree cnext)
    (hcni : cnext ∉ (Finset.Icc 1 n).image a)
    (hcsum : IsSquare (cprev + cnext))
    (hmin : ∀ m : ℕ, 1 < m → m < cnext → Squarefree m →
      m ∉ (Finset.Icc 1 n).image a → ¬ IsSquare (cprev + m)) :
    a (n + 1) = cnext := by
  obtain ⟨helig, hleast⟩ := ha.2 n hn
  have helig_c : eligible ((Finset.Icc 1 n).image a) (a n) cnext :=
    ⟨hc1, hcsf, hcni, by simpa [hprev] using hcsum⟩
  have hle : a (n + 1) ≤ cnext := hleast cnext helig_c
  obtain ⟨ha1, hasf, hani, hasum⟩ := helig
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact (hmin (a (n + 1)) ha1 hlt hasf hani (by simpa [hprev] using hasum)).elim
  · exact heq

lemma p1 (a : ℕ → ℕ) (ha : IsGreedy a) : a 1 = 2 := ha.1

lemma p2 (a : ℕ → ℕ) (ha : IsGreedy a) : a 2 = 7 := by
  have himage : (Finset.Icc 1 1).image a = ({2} : Finset ℕ) := by
    rw [show (Finset.Icc 1 1) = ({1} : Finset ℕ) by decide]
    simp [p1 a ha]
  have hcsf : Squarefree 7 := by
    exact (by norm_num : Nat.Prime 7).squarefree
  refine eq_next (a := a) ha (n := 1) (cprev := 2) (cnext := 7) (by omega) (p1 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 4 ≤ k*k := by omega
    have hhigh : k*k ≤ 8 := by omega
    have hkge : 2 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 2 - 1 := by omega
      have h3 : k*k ≤ (2-1)*(2-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 2 := by
      by_contra h; push_neg at h
      have h2 : 2+1 ≤ k := by omega
      have h3 : (2+1)*(2+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 2 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (2:ℕ) ∈ ({2} : Finset ℕ)) hmni

lemma p3 (a : ℕ → ℕ) (ha : IsGreedy a) : a 3 = 29 := by
  have himage : (Finset.Icc 1 2).image a = ({2, 7} : Finset ℕ) := by
    rw [show (Finset.Icc 1 2) = ({1, 2} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha]
  have hcsf : Squarefree 29 := by
    exact (by norm_num : Nat.Prime 29).squarefree
  refine eq_next (a := a) ha (n := 2) (cprev := 7) (cnext := 29) (by omega) (p2 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 9 ≤ k*k := by omega
    have hhigh : k*k ≤ 35 := by omega
    have hkge : 3 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 3 - 1 := by omega
      have h3 : k*k ≤ (3-1)*(3-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 5 := by
      by_contra h; push_neg at h
      have h2 : 5+1 ≤ k := by omega
      have h3 : (5+1)*(5+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 2 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (2:ℕ) ∈ ({2, 7} : Finset ℕ)) hmni
    · have hm : m = 9 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 3 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 18 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 3 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)

lemma p4 (a : ℕ → ℕ) (ha : IsGreedy a) : a 4 = 35 := by
  have himage : (Finset.Icc 1 3).image a = ({2, 7, 29} : Finset ℕ) := by
    rw [show (Finset.Icc 1 3) = ({1, 2, 3} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha]
  have hcsf : Squarefree 35 := by
    rw [show (35:ℕ) = 5 * (7) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 5 (7))).2 ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩
  refine eq_next (a := a) ha (n := 3) (cprev := 29) (cnext := 35) (by omega) (p3 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 31 ≤ k*k := by omega
    have hhigh : k*k ≤ 63 := by omega
    have hkge : 6 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 6 - 1 := by omega
      have h3 : k*k ≤ (6-1)*(6-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 7 := by
      by_contra h; push_neg at h
      have h2 : 7+1 ≤ k := by omega
      have h3 : (7+1)*(7+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 7 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (7:ℕ) ∈ ({2, 7, 29} : Finset ℕ)) hmni
    · have hm : m = 20 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)

lemma p5 (a : ℕ → ℕ) (ha : IsGreedy a) : a 5 = 14 := by
  have himage : (Finset.Icc 1 4).image a = ({2, 7, 29, 35} : Finset ℕ) := by
    rw [show (Finset.Icc 1 4) = ({1, 2, 3, 4} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha]
  have hcsf : Squarefree 14 := by
    rw [show (14:ℕ) = 2 * (7) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 2 (7))).2 ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩
  refine eq_next (a := a) ha (n := 4) (cprev := 35) (cnext := 14) (by omega) (p4 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 37 ≤ k*k := by omega
    have hhigh : k*k ≤ 48 := by omega
    have hkge : 7 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 7 - 1 := by omega
      have h3 : k*k ≤ (7-1)*(7-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 6 := by
      by_contra h; push_neg at h
      have h2 : 6+1 ≤ k := by omega
      have h3 : (6+1)*(6+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    omega

lemma p6 (a : ℕ → ℕ) (ha : IsGreedy a) : a 6 = 11 := by
  have himage : (Finset.Icc 1 5).image a = ({2, 7, 29, 35, 14} : Finset ℕ) := by
    rw [show (Finset.Icc 1 5) = ({1, 2, 3, 4, 5} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha]
  have hcsf : Squarefree 11 := by
    exact (by norm_num : Nat.Prime 11).squarefree
  refine eq_next (a := a) ha (n := 5) (cprev := 14) (cnext := 11) (by omega) (p5 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 16 ≤ k*k := by omega
    have hhigh : k*k ≤ 24 := by omega
    have hkge : 4 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 4 - 1 := by omega
      have h3 : k*k ≤ (4-1)*(4-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 4 := by
      by_contra h; push_neg at h
      have h2 : 4+1 ≤ k := by omega
      have h3 : (4+1)*(4+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 2 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (2:ℕ) ∈ ({2, 7, 29, 35, 14} : Finset ℕ)) hmni

lemma p7 (a : ℕ → ℕ) (ha : IsGreedy a) : a 7 = 5 := by
  have himage : (Finset.Icc 1 6).image a = ({2, 7, 29, 35, 14, 11} : Finset ℕ) := by
    rw [show (Finset.Icc 1 6) = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha]
  have hcsf : Squarefree 5 := by
    exact (by norm_num : Nat.Prime 5).squarefree
  refine eq_next (a := a) ha (n := 6) (cprev := 11) (cnext := 5) (by omega) (p6 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 13 ≤ k*k := by omega
    have hhigh : k*k ≤ 15 := by omega
    have hkge : 4 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 4 - 1 := by omega
      have h3 : k*k ≤ (4-1)*(4-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 3 := by
      by_contra h; push_neg at h
      have h2 : 3+1 ≤ k := by omega
      have h3 : (3+1)*(3+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    omega

lemma p8 (a : ℕ → ℕ) (ha : IsGreedy a) : a 8 = 31 := by
  have himage : (Finset.Icc 1 7).image a = ({2, 7, 29, 35, 14, 11, 5} : Finset ℕ) := by
    rw [show (Finset.Icc 1 7) = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha]
  have hcsf : Squarefree 31 := by
    exact (by norm_num : Nat.Prime 31).squarefree
  refine eq_next (a := a) ha (n := 7) (cprev := 5) (cnext := 31) (by omega) (p7 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 7 ≤ k*k := by omega
    have hhigh : k*k ≤ 35 := by omega
    have hkge : 3 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 3 - 1 := by omega
      have h3 : k*k ≤ (3-1)*(3-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 5 := by
      by_contra h; push_neg at h
      have h2 : 5+1 ≤ k := by omega
      have h3 : (5+1)*(5+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 4 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 11 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (11:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5} : Finset ℕ)) hmni
    · have hm : m = 20 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)

lemma p9 (a : ℕ → ℕ) (ha : IsGreedy a) : a 9 = 33 := by
  have himage : (Finset.Icc 1 8).image a = ({2, 7, 29, 35, 14, 11, 5, 31} : Finset ℕ) := by
    rw [show (Finset.Icc 1 8) = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha]
  have hcsf : Squarefree 33 := by
    rw [show (33:ℕ) = 3 * (11) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 3 (11))).2 ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩
  refine eq_next (a := a) ha (n := 8) (cprev := 31) (cnext := 33) (by omega) (p8 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 33 ≤ k*k := by omega
    have hhigh : k*k ≤ 63 := by omega
    have hkge : 6 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 6 - 1 := by omega
      have h3 : k*k ≤ (6-1)*(6-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 7 := by
      by_contra h; push_neg at h
      have h2 : 7+1 ≤ k := by omega
      have h3 : (7+1)*(7+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 5 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (5:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31} : Finset ℕ)) hmni
    · have hm : m = 18 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 3 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)

lemma p10 (a : ℕ → ℕ) (ha : IsGreedy a) : a 10 = 3 := by
  have himage : (Finset.Icc 1 9).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33} : Finset ℕ) := by
    rw [show (Finset.Icc 1 9) = ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha]
  have hcsf : Squarefree 3 := by
    exact (by norm_num : Nat.Prime 3).squarefree
  refine eq_next (a := a) ha (n := 9) (cprev := 33) (cnext := 3) (by omega) (p9 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 35 ≤ k*k := by omega
    have hhigh : k*k ≤ 35 := by omega
    have hkge : 6 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 6 - 1 := by omega
      have h3 : k*k ≤ (6-1)*(6-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 5 := by
      by_contra h; push_neg at h
      have h2 : 5+1 ≤ k := by omega
      have h3 : (5+1)*(5+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    omega

lemma p11 (a : ℕ → ℕ) (ha : IsGreedy a) : a 11 = 6 := by
  have himage : (Finset.Icc 1 10).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3} : Finset ℕ) := by
    rw [show (Finset.Icc 1 10) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha]
  have hcsf : Squarefree 6 := by
    rw [show (6:ℕ) = 2 * (3) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 2 (3))).2 ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩
  refine eq_next (a := a) ha (n := 10) (cprev := 3) (cnext := 6) (by omega) (p10 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 5 ≤ k*k := by omega
    have hhigh : k*k ≤ 8 := by omega
    have hkge : 3 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 3 - 1 := by omega
      have h3 : k*k ≤ (3-1)*(3-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 2 := by
      by_contra h; push_neg at h
      have h2 : 2+1 ≤ k := by omega
      have h3 : (2+1)*(2+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    omega

lemma p12 (a : ℕ → ℕ) (ha : IsGreedy a) : a 12 = 10 := by
  have himage : (Finset.Icc 1 11).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6} : Finset ℕ) := by
    rw [show (Finset.Icc 1 11) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha]
  have hcsf : Squarefree 10 := by
    rw [show (10:ℕ) = 2 * (5) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 2 (5))).2 ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 5).squarefree⟩
  refine eq_next (a := a) ha (n := 11) (cprev := 6) (cnext := 10) (by omega) (p11 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 8 ≤ k*k := by omega
    have hhigh : k*k ≤ 15 := by omega
    have hkge : 3 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 3 - 1 := by omega
      have h3 : k*k ≤ (3-1)*(3-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 3 := by
      by_contra h; push_neg at h
      have h2 : 3+1 ≤ k := by omega
      have h3 : (3+1)*(3+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 3 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (3:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6} : Finset ℕ)) hmni

lemma p13 (a : ℕ → ℕ) (ha : IsGreedy a) : a 13 = 15 := by
  have himage : (Finset.Icc 1 12).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10} : Finset ℕ) := by
    rw [show (Finset.Icc 1 12) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha]
  have hcsf : Squarefree 15 := by
    rw [show (15:ℕ) = 3 * (5) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 3 (5))).2 ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 5).squarefree⟩
  refine eq_next (a := a) ha (n := 12) (cprev := 10) (cnext := 15) (by omega) (p12 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 12 ≤ k*k := by omega
    have hhigh : k*k ≤ 24 := by omega
    have hkge : 4 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 4 - 1 := by omega
      have h3 : k*k ≤ (4-1)*(4-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 4 := by
      by_contra h; push_neg at h
      have h2 : 4+1 ≤ k := by omega
      have h3 : (4+1)*(4+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 6 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (6:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10} : Finset ℕ)) hmni

lemma p14 (a : ℕ → ℕ) (ha : IsGreedy a) : a 14 = 21 := by
  have himage : (Finset.Icc 1 13).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15} : Finset ℕ) := by
    rw [show (Finset.Icc 1 13) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha]
  have hcsf : Squarefree 21 := by
    rw [show (21:ℕ) = 3 * (7) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 3 (7))).2 ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩
  refine eq_next (a := a) ha (n := 13) (cprev := 15) (cnext := 21) (by omega) (p13 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 17 ≤ k*k := by omega
    have hhigh : k*k ≤ 35 := by omega
    have hkge : 5 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 5 - 1 := by omega
      have h3 : k*k ≤ (5-1)*(5-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 5 := by
      by_contra h; push_neg at h
      have h2 : 5+1 ≤ k := by omega
      have h3 : (5+1)*(5+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 10 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (10:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15} : Finset ℕ)) hmni

lemma p15 (a : ℕ → ℕ) (ha : IsGreedy a) : a 15 = 43 := by
  have himage : (Finset.Icc 1 14).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21} : Finset ℕ) := by
    rw [show (Finset.Icc 1 14) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha]
  have hcsf : Squarefree 43 := by
    exact (by norm_num : Nat.Prime 43).squarefree
  refine eq_next (a := a) ha (n := 14) (cprev := 21) (cnext := 43) (by omega) (p14 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 23 ≤ k*k := by omega
    have hhigh : k*k ≤ 63 := by omega
    have hkge : 5 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 5 - 1 := by omega
      have h3 : k*k ≤ (5-1)*(5-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 7 := by
      by_contra h; push_neg at h
      have h2 : 7+1 ≤ k := by omega
      have h3 : (7+1)*(7+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 4 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 15 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (15:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21} : Finset ℕ)) hmni
    · have hm : m = 28 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)

lemma p16 (a : ℕ → ℕ) (ha : IsGreedy a) : a 16 = 38 := by
  have himage : (Finset.Icc 1 15).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43} : Finset ℕ) := by
    rw [show (Finset.Icc 1 15) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha]
  have hcsf : Squarefree 38 := by
    rw [show (38:ℕ) = 2 * (19) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 2 (19))).2 ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩
  refine eq_next (a := a) ha (n := 15) (cprev := 43) (cnext := 38) (by omega) (p15 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 45 ≤ k*k := by omega
    have hhigh : k*k ≤ 80 := by omega
    have hkge : 7 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 7 - 1 := by omega
      have h3 : k*k ≤ (7-1)*(7-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 8 := by
      by_contra h; push_neg at h
      have h2 : 8+1 ≤ k := by omega
      have h3 : (8+1)*(8+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 6 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (6:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43} : Finset ℕ)) hmni
    · have hm : m = 21 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (21:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43} : Finset ℕ)) hmni

lemma p17 (a : ℕ → ℕ) (ha : IsGreedy a) : a 17 = 26 := by
  have himage : (Finset.Icc 1 16).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38} : Finset ℕ) := by
    rw [show (Finset.Icc 1 16) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha]
  have hcsf : Squarefree 26 := by
    rw [show (26:ℕ) = 2 * (13) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 2 (13))).2 ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩
  refine eq_next (a := a) ha (n := 16) (cprev := 38) (cnext := 26) (by omega) (p16 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 40 ≤ k*k := by omega
    have hhigh : k*k ≤ 63 := by omega
    have hkge : 7 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 7 - 1 := by omega
      have h3 : k*k ≤ (7-1)*(7-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 7 := by
      by_contra h; push_neg at h
      have h2 : 7+1 ≤ k := by omega
      have h3 : (7+1)*(7+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 11 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (11:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38} : Finset ℕ)) hmni

lemma p18 (a : ℕ → ℕ) (ha : IsGreedy a) : a 18 = 23 := by
  have himage : (Finset.Icc 1 17).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26} : Finset ℕ) := by
    rw [show (Finset.Icc 1 17) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha]
  have hcsf : Squarefree 23 := by
    exact (by norm_num : Nat.Prime 23).squarefree
  refine eq_next (a := a) ha (n := 17) (cprev := 26) (cnext := 23) (by omega) (p17 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 28 ≤ k*k := by omega
    have hhigh : k*k ≤ 48 := by omega
    have hkge : 6 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 6 - 1 := by omega
      have h3 : k*k ≤ (6-1)*(6-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 6 := by
      by_contra h; push_neg at h
      have h2 : 6+1 ≤ k := by omega
      have h3 : (6+1)*(6+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 10 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (10:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26} : Finset ℕ)) hmni

lemma p19 (a : ℕ → ℕ) (ha : IsGreedy a) : a 19 = 13 := by
  have himage : (Finset.Icc 1 18).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23} : Finset ℕ) := by
    rw [show (Finset.Icc 1 18) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha]
  have hcsf : Squarefree 13 := by
    exact (by norm_num : Nat.Prime 13).squarefree
  refine eq_next (a := a) ha (n := 18) (cprev := 23) (cnext := 13) (by omega) (p18 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 25 ≤ k*k := by omega
    have hhigh : k*k ≤ 35 := by omega
    have hkge : 5 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 5 - 1 := by omega
      have h3 : k*k ≤ (5-1)*(5-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 5 := by
      by_contra h; push_neg at h
      have h2 : 5+1 ≤ k := by omega
      have h3 : (5+1)*(5+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 2 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (2:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23} : Finset ℕ)) hmni

lemma p20 (a : ℕ → ℕ) (ha : IsGreedy a) : a 20 = 51 := by
  have himage : (Finset.Icc 1 19).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13} : Finset ℕ) := by
    rw [show (Finset.Icc 1 19) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha]
  have hcsf : Squarefree 51 := by
    rw [show (51:ℕ) = 3 * (17) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 3 (17))).2 ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩
  refine eq_next (a := a) ha (n := 19) (cprev := 13) (cnext := 51) (by omega) (p19 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 15 ≤ k*k := by omega
    have hhigh : k*k ≤ 63 := by omega
    have hkge : 4 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 4 - 1 := by omega
      have h3 : k*k ≤ (4-1)*(4-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 7 := by
      by_contra h; push_neg at h
      have h2 : 7+1 ≤ k := by omega
      have h3 : (7+1)*(7+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 3 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (3:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13} : Finset ℕ)) hmni
    · have hm : m = 12 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 23 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (23:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13} : Finset ℕ)) hmni
    · have hm : m = 36 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)

lemma p21 (a : ℕ → ℕ) (ha : IsGreedy a) : a 21 = 30 := by
  have himage : (Finset.Icc 1 20).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51} : Finset ℕ) := by
    rw [show (Finset.Icc 1 20) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha]
  have hcsf : Squarefree 30 := by
    rw [show (30:ℕ) = 2 * (3 * (5)) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 2 (3 * (5)))).2 ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by norm_num : Nat.Coprime 3 (5))).2 ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 5).squarefree⟩⟩
  refine eq_next (a := a) ha (n := 20) (cprev := 51) (cnext := 30) (by omega) (p20 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 53 ≤ k*k := by omega
    have hhigh : k*k ≤ 80 := by omega
    have hkge : 8 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 8 - 1 := by omega
      have h3 : k*k ≤ (8-1)*(8-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 8 := by
      by_contra h; push_neg at h
      have h2 : 8+1 ≤ k := by omega
      have h3 : (8+1)*(8+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 13 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (13:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51} : Finset ℕ)) hmni

lemma p22 (a : ℕ → ℕ) (ha : IsGreedy a) : a 22 = 19 := by
  have himage : (Finset.Icc 1 21).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30} : Finset ℕ) := by
    rw [show (Finset.Icc 1 21) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha]
  have hcsf : Squarefree 19 := by
    exact (by norm_num : Nat.Prime 19).squarefree
  refine eq_next (a := a) ha (n := 21) (cprev := 30) (cnext := 19) (by omega) (p21 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 32 ≤ k*k := by omega
    have hhigh : k*k ≤ 48 := by omega
    have hkge : 6 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 6 - 1 := by omega
      have h3 : k*k ≤ (6-1)*(6-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 6 := by
      by_contra h; push_neg at h
      have h2 : 6+1 ≤ k := by omega
      have h3 : (6+1)*(6+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 6 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (6:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30} : Finset ℕ)) hmni

lemma p23 (a : ℕ → ℕ) (ha : IsGreedy a) : a 23 = 17 := by
  have himage : (Finset.Icc 1 22).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19} : Finset ℕ) := by
    rw [show (Finset.Icc 1 22) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha]
  have hcsf : Squarefree 17 := by
    exact (by norm_num : Nat.Prime 17).squarefree
  refine eq_next (a := a) ha (n := 22) (cprev := 19) (cnext := 17) (by omega) (p22 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 21 ≤ k*k := by omega
    have hhigh : k*k ≤ 35 := by omega
    have hkge : 5 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 5 - 1 := by omega
      have h3 : k*k ≤ (5-1)*(5-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 5 := by
      by_contra h; push_neg at h
      have h2 : 5+1 ≤ k := by omega
      have h3 : (5+1)*(5+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 6 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (6:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19} : Finset ℕ)) hmni

lemma p24 (a : ℕ → ℕ) (ha : IsGreedy a) : a 24 = 47 := by
  have himage : (Finset.Icc 1 23).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17} : Finset ℕ) := by
    rw [show (Finset.Icc 1 23) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha]
  have hcsf : Squarefree 47 := by
    exact (by norm_num : Nat.Prime 47).squarefree
  refine eq_next (a := a) ha (n := 23) (cprev := 17) (cnext := 47) (by omega) (p23 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 19 ≤ k*k := by omega
    have hhigh : k*k ≤ 63 := by omega
    have hkge : 5 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 5 - 1 := by omega
      have h3 : k*k ≤ (5-1)*(5-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 7 := by
      by_contra h; push_neg at h
      have h2 : 7+1 ≤ k := by omega
      have h3 : (7+1)*(7+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 8 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 19 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (19:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17} : Finset ℕ)) hmni
    · have hm : m = 32 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)

lemma p25 (a : ℕ → ℕ) (ha : IsGreedy a) : a 25 = 34 := by
  have himage : (Finset.Icc 1 24).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47} : Finset ℕ) := by
    rw [show (Finset.Icc 1 24) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha, p24 a ha]
  have hcsf : Squarefree 34 := by
    rw [show (34:ℕ) = 2 * (17) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 2 (17))).2 ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩
  refine eq_next (a := a) ha (n := 24) (cprev := 47) (cnext := 34) (by omega) (p24 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 49 ≤ k*k := by omega
    have hhigh : k*k ≤ 80 := by omega
    have hkge : 7 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 7 - 1 := by omega
      have h3 : k*k ≤ (7-1)*(7-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 8 := by
      by_contra h; push_neg at h
      have h2 : 8+1 ≤ k := by omega
      have h3 : (8+1)*(8+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 2 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (2:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47} : Finset ℕ)) hmni
    · have hm : m = 17 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (17:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47} : Finset ℕ)) hmni

lemma p26 (a : ℕ → ℕ) (ha : IsGreedy a) : a 26 = 66 := by
  have himage : (Finset.Icc 1 25).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34} : Finset ℕ) := by
    rw [show (Finset.Icc 1 25) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha, p24 a ha, p25 a ha]
  have hcsf : Squarefree 66 := by
    rw [show (66:ℕ) = 2 * (3 * (11)) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 2 (3 * (11)))).2 ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by norm_num : Nat.Coprime 3 (11))).2 ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩
  refine eq_next (a := a) ha (n := 25) (cprev := 34) (cnext := 66) (by omega) (p25 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 36 ≤ k*k := by omega
    have hhigh : k*k ≤ 99 := by omega
    have hkge : 6 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 6 - 1 := by omega
      have h3 : k*k ≤ (6-1)*(6-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 9 := by
      by_contra h; push_neg at h
      have h2 : 9+1 ≤ k := by omega
      have h3 : (9+1)*(9+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 2 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (2:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34} : Finset ℕ)) hmni
    · have hm : m = 15 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (15:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34} : Finset ℕ)) hmni
    · have hm : m = 30 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (30:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34} : Finset ℕ)) hmni
    · have hm : m = 47 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (47:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34} : Finset ℕ)) hmni

lemma p27 (a : ℕ → ℕ) (ha : IsGreedy a) : a 27 = 55 := by
  have himage : (Finset.Icc 1 26).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66} : Finset ℕ) := by
    rw [show (Finset.Icc 1 26) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha, p24 a ha, p25 a ha, p26 a ha]
  have hcsf : Squarefree 55 := by
    rw [show (55:ℕ) = 5 * (11) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 5 (11))).2 ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩
  refine eq_next (a := a) ha (n := 26) (cprev := 66) (cnext := 55) (by omega) (p26 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 68 ≤ k*k := by omega
    have hhigh : k*k ≤ 120 := by omega
    have hkge : 9 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 9 - 1 := by omega
      have h3 : k*k ≤ (9-1)*(9-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 10 := by
      by_contra h; push_neg at h
      have h2 : 10+1 ≤ k := by omega
      have h3 : (10+1)*(10+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 15 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (15:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66} : Finset ℕ)) hmni
    · have hm : m = 34 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (34:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66} : Finset ℕ)) hmni

lemma p28 (a : ℕ → ℕ) (ha : IsGreedy a) : a 28 = 89 := by
  have himage : (Finset.Icc 1 27).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55} : Finset ℕ) := by
    rw [show (Finset.Icc 1 27) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha, p24 a ha, p25 a ha, p26 a ha, p27 a ha]
  have hcsf : Squarefree 89 := by
    exact (by norm_num : Nat.Prime 89).squarefree
  refine eq_next (a := a) ha (n := 27) (cprev := 55) (cnext := 89) (by omega) (p27 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 57 ≤ k*k := by omega
    have hhigh : k*k ≤ 143 := by omega
    have hkge : 8 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 8 - 1 := by omega
      have h3 : k*k ≤ (8-1)*(8-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 11 := by
      by_contra h; push_neg at h
      have h2 : 11+1 ≤ k := by omega
      have h3 : (11+1)*(11+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 9 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 3 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 26 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (26:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55} : Finset ℕ)) hmni
    · have hm : m = 45 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 3 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 66 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (66:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55} : Finset ℕ)) hmni

lemma p29 (a : ℕ → ℕ) (ha : IsGreedy a) : a 29 = 107 := by
  have himage : (Finset.Icc 1 28).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89} : Finset ℕ) := by
    rw [show (Finset.Icc 1 28) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha, p24 a ha, p25 a ha, p26 a ha, p27 a ha, p28 a ha]
  have hcsf : Squarefree 107 := by
    exact (by norm_num : Nat.Prime 107).squarefree
  refine eq_next (a := a) ha (n := 28) (cprev := 89) (cnext := 107) (by omega) (p28 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 91 ≤ k*k := by omega
    have hhigh : k*k ≤ 195 := by omega
    have hkge : 10 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 10 - 1 := by omega
      have h3 : k*k ≤ (10-1)*(10-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 13 := by
      by_contra h; push_neg at h
      have h2 : 13+1 ≤ k := by omega
      have h3 : (13+1)*(13+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 11 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (11:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89} : Finset ℕ)) hmni
    · have hm : m = 32 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 55 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (55:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89} : Finset ℕ)) hmni
    · have hm : m = 80 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)

lemma p30 (a : ℕ → ℕ) (ha : IsGreedy a) : a 30 = 37 := by
  have himage : (Finset.Icc 1 29).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107} : Finset ℕ) := by
    rw [show (Finset.Icc 1 29) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha, p24 a ha, p25 a ha, p26 a ha, p27 a ha, p28 a ha, p29 a ha]
  have hcsf : Squarefree 37 := by
    exact (by norm_num : Nat.Prime 37).squarefree
  refine eq_next (a := a) ha (n := 29) (cprev := 107) (cnext := 37) (by omega) (p29 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 109 ≤ k*k := by omega
    have hhigh : k*k ≤ 143 := by omega
    have hkge : 11 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 11 - 1 := by omega
      have h3 : k*k ≤ (11-1)*(11-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 11 := by
      by_contra h; push_neg at h
      have h2 : 11+1 ≤ k := by omega
      have h3 : (11+1)*(11+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 14 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (14:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107} : Finset ℕ)) hmni

lemma p31 (a : ℕ → ℕ) (ha : IsGreedy a) : a 31 = 159 := by
  have himage : (Finset.Icc 1 30).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37} : Finset ℕ) := by
    rw [show (Finset.Icc 1 30) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha, p24 a ha, p25 a ha, p26 a ha, p27 a ha, p28 a ha, p29 a ha, p30 a ha]
  have hcsf : Squarefree 159 := by
    rw [show (159:ℕ) = 3 * (53) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 3 (53))).2 ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 53).squarefree⟩
  refine eq_next (a := a) ha (n := 30) (cprev := 37) (cnext := 159) (by omega) (p30 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 39 ≤ k*k := by omega
    have hhigh : k*k ≤ 195 := by omega
    have hkge : 7 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 7 - 1 := by omega
      have h3 : k*k ≤ (7-1)*(7-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 13 := by
      by_contra h; push_neg at h
      have h2 : 13+1 ≤ k := by omega
      have h3 : (13+1)*(13+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 12 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 27 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 3 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 44 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 63 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 3 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 84 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 107 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (107:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37} : Finset ℕ)) hmni
    · have hm : m = 132 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)

lemma p32 (a : ℕ → ℕ) (ha : IsGreedy a) : a 32 = 97 := by
  have himage : (Finset.Icc 1 31).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159} : Finset ℕ) := by
    rw [show (Finset.Icc 1 31) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha, p24 a ha, p25 a ha, p26 a ha, p27 a ha, p28 a ha, p29 a ha, p30 a ha, p31 a ha]
  have hcsf : Squarefree 97 := by
    exact (by norm_num : Nat.Prime 97).squarefree
  refine eq_next (a := a) ha (n := 31) (cprev := 159) (cnext := 97) (by omega) (p31 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 161 ≤ k*k := by omega
    have hhigh : k*k ≤ 255 := by omega
    have hkge : 13 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 13 - 1 := by omega
      have h3 : k*k ≤ (13-1)*(13-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 15 := by
      by_contra h; push_neg at h
      have h2 : 15+1 ≤ k := by omega
      have h3 : (15+1)*(15+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 10 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (10:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159} : Finset ℕ)) hmni
    · have hm : m = 37 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (37:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159} : Finset ℕ)) hmni
    · have hm : m = 66 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (66:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159} : Finset ℕ)) hmni

lemma p33 (a : ℕ → ℕ) (ha : IsGreedy a) : a 33 = 227 := by
  have himage : (Finset.Icc 1 32).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159, 97} : Finset ℕ) := by
    rw [show (Finset.Icc 1 32) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha, p24 a ha, p25 a ha, p26 a ha, p27 a ha, p28 a ha, p29 a ha, p30 a ha, p31 a ha, p32 a ha]
  have hcsf : Squarefree 227 := by
    exact (by norm_num : Nat.Prime 227).squarefree
  refine eq_next (a := a) ha (n := 32) (cprev := 97) (cnext := 227) (by omega) (p32 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 99 ≤ k*k := by omega
    have hhigh : k*k ≤ 323 := by omega
    have hkge : 10 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 10 - 1 := by omega
      have h3 : k*k ≤ (10-1)*(10-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 17 := by
      by_contra h; push_neg at h
      have h2 : 17+1 ≤ k := by omega
      have h3 : (17+1)*(17+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 3 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (3:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159, 97} : Finset ℕ)) hmni
    · have hm : m = 24 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 47 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (47:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159, 97} : Finset ℕ)) hmni
    · have hm : m = 72 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 99 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 3 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 128 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · have hm : m = 159 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (159:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159, 97} : Finset ℕ)) hmni
    · have hm : m = 192 := by omega
      rw [hm] at hmsf
      exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)

lemma p34 (a : ℕ → ℕ) (ha : IsGreedy a) : a 34 = 62 := by
  have himage : (Finset.Icc 1 33).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159, 97, 227} : Finset ℕ) := by
    rw [show (Finset.Icc 1 33) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha, p24 a ha, p25 a ha, p26 a ha, p27 a ha, p28 a ha, p29 a ha, p30 a ha, p31 a ha, p32 a ha, p33 a ha]
  have hcsf : Squarefree 62 := by
    rw [show (62:ℕ) = 2 * (31) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 2 (31))).2 ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 31).squarefree⟩
  refine eq_next (a := a) ha (n := 33) (cprev := 227) (cnext := 62) (by omega) (p33 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 229 ≤ k*k := by omega
    have hhigh : k*k ≤ 288 := by omega
    have hkge : 16 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 16 - 1 := by omega
      have h3 : k*k ≤ (16-1)*(16-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 16 := by
      by_contra h; push_neg at h
      have h2 : 16+1 ≤ k := by omega
      have h3 : (16+1)*(16+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 29 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (29:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159, 97, 227} : Finset ℕ)) hmni

lemma p35 (a : ℕ → ℕ) (ha : IsGreedy a) : a 35 = 59 := by
  have himage : (Finset.Icc 1 34).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159, 97, 227, 62} : Finset ℕ) := by
    rw [show (Finset.Icc 1 34) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha, p24 a ha, p25 a ha, p26 a ha, p27 a ha, p28 a ha, p29 a ha, p30 a ha, p31 a ha, p32 a ha, p33 a ha, p34 a ha]
  have hcsf : Squarefree 59 := by
    exact (by norm_num : Nat.Prime 59).squarefree
  refine eq_next (a := a) ha (n := 34) (cprev := 62) (cnext := 59) (by omega) (p34 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 64 ≤ k*k := by omega
    have hhigh : k*k ≤ 120 := by omega
    have hkge : 8 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 8 - 1 := by omega
      have h3 : k*k ≤ (8-1)*(8-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 10 := by
      by_contra h; push_neg at h
      have h2 : 10+1 ≤ k := by omega
      have h3 : (10+1)*(10+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 2 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (2:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159, 97, 227, 62} : Finset ℕ)) hmni
    · have hm : m = 19 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (19:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159, 97, 227, 62} : Finset ℕ)) hmni
    · have hm : m = 38 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (38:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159, 97, 227, 62} : Finset ℕ)) hmni

lemma p36 (a : ℕ → ℕ) (ha : IsGreedy a) : a 36 = 22 := by
  have himage : (Finset.Icc 1 35).image a = ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159, 97, 227, 62, 59} : Finset ℕ) := by
    rw [show (Finset.Icc 1 35) = ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35} : Finset ℕ) by decide]
    simp [p1 a ha, p2 a ha, p3 a ha, p4 a ha, p5 a ha, p6 a ha, p7 a ha, p8 a ha, p9 a ha, p10 a ha, p11 a ha, p12 a ha, p13 a ha, p14 a ha, p15 a ha, p16 a ha, p17 a ha, p18 a ha, p19 a ha, p20 a ha, p21 a ha, p22 a ha, p23 a ha, p24 a ha, p25 a ha, p26 a ha, p27 a ha, p28 a ha, p29 a ha, p30 a ha, p31 a ha, p32 a ha, p33 a ha, p34 a ha, p35 a ha]
  have hcsf : Squarefree 22 := by
    rw [show (22:ℕ) = 2 * (11) by norm_num]
    exact (Nat.squarefree_mul (by norm_num : Nat.Coprime 2 (11))).2 ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩
  refine eq_next (a := a) ha (n := 35) (cprev := 59) (cnext := 22) (by omega) (p35 a ha) ?_ hcsf ?_ ?_ ?_
  · decide
  · rw [himage]; decide
  · norm_num
  · intro m hm1 hm2 hmsf hmni hsq
    rw [himage] at hmni
    obtain ⟨k, hk⟩ := hsq
    have hlow : 61 ≤ k*k := by omega
    have hhigh : k*k ≤ 80 := by omega
    have hkge : 8 ≤ k := by
      by_contra h; push_neg at h
      have h2 : k ≤ 8 - 1 := by omega
      have h3 : k*k ≤ (8-1)*(8-1) := Nat.mul_le_mul h2 h2
      omega
    have hkle : k ≤ 8 := by
      by_contra h; push_neg at h
      have h2 : 8+1 ≤ k := by omega
      have h3 : (8+1)*(8+1) ≤ k*k := Nat.mul_le_mul h2 h2
      omega
    interval_cases k
    · have hm : m = 5 := by omega
      rw [hm] at hmni
      exact absurd (by decide : (5:ℕ) ∈ ({2, 7, 29, 35, 14, 11, 5, 31, 33, 3, 6, 10, 15, 21, 43, 38, 26, 23, 13, 51, 30, 19, 17, 47, 34, 66, 55, 89, 107, 37, 159, 97, 227, 62, 59} : Finset ℕ)) hmni

/-- Existence of the greedy listing (`k^2 - p` is squarefree infinitely often; Estermann). -/
def H1 : Prop := ∃ a : ℕ → ℕ, IsGreedy a

/-- The open tail: every squarefree `m > 38` occurs. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ m : ℕ, 38 < m → Squarefree m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076043.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := h1
  refine ⟨a, ha, ?_⟩
  intro m hm1 hmsf
  by_cases hm : m ≤ 38
  · interval_cases m
    · exact ⟨1, by norm_num, p1 a ha⟩
    · exact ⟨10, by norm_num, p10 a ha⟩
    · exfalso; exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exact ⟨7, by norm_num, p7 a ha⟩
    · exact ⟨11, by norm_num, p11 a ha⟩
    · exact ⟨2, by norm_num, p2 a ha⟩
    · exfalso; exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exfalso; exact absurd hmsf (by intro h; have hu := h 3 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exact ⟨12, by norm_num, p12 a ha⟩
    · exact ⟨6, by norm_num, p6 a ha⟩
    · exfalso; exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exact ⟨19, by norm_num, p19 a ha⟩
    · exact ⟨5, by norm_num, p5 a ha⟩
    · exact ⟨13, by norm_num, p13 a ha⟩
    · exfalso; exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exact ⟨23, by norm_num, p23 a ha⟩
    · exfalso; exact absurd hmsf (by intro h; have hu := h 3 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exact ⟨22, by norm_num, p22 a ha⟩
    · exfalso; exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exact ⟨14, by norm_num, p14 a ha⟩
    · exact ⟨36, by norm_num, p36 a ha⟩
    · exact ⟨18, by norm_num, p18 a ha⟩
    · exfalso; exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exfalso; exact absurd hmsf (by intro h; have hu := h 5 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exact ⟨17, by norm_num, p17 a ha⟩
    · exfalso; exact absurd hmsf (by intro h; have hu := h 3 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exfalso; exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exact ⟨3, by norm_num, p3 a ha⟩
    · exact ⟨21, by norm_num, p21 a ha⟩
    · exact ⟨8, by norm_num, p8 a ha⟩
    · exfalso; exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exact ⟨9, by norm_num, p9 a ha⟩
    · exact ⟨25, by norm_num, p25 a ha⟩
    · exact ⟨4, by norm_num, p4 a ha⟩
    · exfalso; exact absurd hmsf (by intro h; have hu := h 2 (by norm_num); rw [Nat.isUnit_iff] at hu; norm_num at hu)
    · exact ⟨30, by norm_num, p30 a ha⟩
    · exact ⟨16, by norm_num, p16 a ha⟩
  · exact h2 a ha m (by omega) hmsf

end OMA.R_oeis_a076043_R1
