import OMAStatements.S_oeis_a270616

-- Reduction oeis-a270616.R1 of A270616: Number of ordered ways to write n as the sum of a positive square, the square of a triangular number, and a generalized pentagonal
-- Credit: @julianibarz

namespace OMA.R_oeis_a270616_R1

open OMA.S_oeis_a270616
open scoped BigOperators

-- Check the 23 inputs excluded from the residual search.
def H1 : Prop :=
  ∀ n ∈ ({1, 2, 3, 5, 6, 7, 8, 16, 21, 29, 34, 35, 81, 146, 293, 354, 393,
    973, 1238, 4128, 5606, 5949, 10913} : Finset ℕ),
    0 < a n ∧ (n ∉ ({1, 8, 29, 34, 5949, 10913} : Finset ℕ) → 1 < a n)

-- The two reduced forms of discriminant -24 give the classical split-prime
-- criterion (D. A. Cox, Primes of the Form x² + ny², genus theory).
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 24 ∈ ({1, 5, 7, 11} : Finset ℕ) →
    ∃ u v : ℤ, (p : ℤ) = u ^ 2 + 6 * v ^ 2 ∨ (p : ℤ) = 2 * u ^ 2 + 3 * v ^ 2

-- Find two triangular indices with nonsquare residuals passing the prime-factor test.
def H3 : Prop :=
  ∀ n : ℕ, 0 < n →
    n ∉ ({1, 2, 3, 5, 6, 7, 8, 16, 21, 29, 34, 35, 81, 146, 293, 354, 393,
      973, 1238, 4128, 5606, 5949, 10913} : Finset ℕ) →
    ∃ j k : ℕ, j < k ∧ ∀ i ∈ ({j, k} : Finset ℕ),
      let m := 24 * (n - (i * (i + 1) / 2) ^ 2) + 1
      ¬ IsSquare m ∧ ∀ p ∈ m.primeFactors, Odd (m.factorization p) →
        p % 24 ∈ ({1, 5, 7, 11} : Finset ℕ)

section

private lemma form_mul {a b : ℤ}
    (ha : ∃ u v : ℤ, a = u ^ 2 + 6 * v ^ 2 ∨ a = 2 * u ^ 2 + 3 * v ^ 2)
    (hb : ∃ s t : ℤ, b = s ^ 2 + 6 * t ^ 2 ∨ b = 2 * s ^ 2 + 3 * t ^ 2) :
    ∃ x y : ℤ, a * b = x ^ 2 + 6 * y ^ 2 ∨ a * b = 2 * x ^ 2 + 3 * y ^ 2 := by
  obtain ⟨u, v, h₁ | h₁⟩ := ha
  all_goals obtain ⟨s, t, h₂ | h₂⟩ := hb
  · refine ⟨u * s - 6 * v * t, u * t + v * s, Or.inl ?_⟩
    rw [h₁, h₂]
    ring
  · refine ⟨u * s - 3 * v * t, u * t + 2 * v * s, Or.inr ?_⟩
    rw [h₁, h₂]
    ring
  · refine ⟨s * u - 3 * t * v, s * v + 2 * t * u, Or.inr ?_⟩
    rw [h₁, h₂]
    ring
  · refine ⟨2 * u * s + 3 * v * t, u * t - v * s, Or.inl ?_⟩
    rw [h₁, h₂]
    ring

private lemma form_square (u : ℤ) :
    ∃ x y : ℤ, u ^ 2 = x ^ 2 + 6 * y ^ 2 ∨ u ^ 2 = 2 * x ^ 2 + 3 * y ^ 2 :=
  ⟨u, 0, Or.inl (by simp)⟩

private lemma form_one :
    ∃ x y : ℤ, 1 = x ^ 2 + 6 * y ^ 2 ∨ 1 = 2 * x ^ 2 + 3 * y ^ 2 :=
  ⟨1, 0, Or.inl (by norm_num)⟩

private lemma form_of_factors (hprime : H2) (m : ℕ) (hm : m ≠ 0)
    (hfac : ∀ p ∈ m.primeFactors, Odd (m.factorization p) →
      p % 24 ∈ ({1, 5, 7, 11} : Finset ℕ)) :
    ∃ u v : ℤ, (m : ℤ) = u ^ 2 + 6 * v ^ 2 ∨ (m : ℤ) = 2 * u ^ 2 + 3 * v ^ 2 := by
  have hmprod : (m : ℤ) = ∏ p ∈ m.primeFactors, (p : ℤ) ^ m.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm
  rw [hmprod]
  refine Finset.prod_induction _
    (fun a : ℤ => ∃ u v : ℤ, a = u ^ 2 + 6 * v ^ 2 ∨ a = 2 * u ^ 2 + 3 * v ^ 2)
    (fun _ _ => form_mul) form_one ?_
  intro p hp
  rcases Nat.even_or_odd (m.factorization p) with ⟨e, he⟩ | hodd
  · rw [he, ← two_mul, pow_mul']
    exact form_square _
  · have h := hprime p (Nat.prime_of_mem_primeFactors hp) (hfac p hp hodd)
    generalize m.factorization p = e
    induction e with
    | zero => simpa using form_one
    | succ e ih => rw [pow_succ]; exact form_mul ih h

private lemma sq_emod (u d : ℤ) : u ^ 2 % d = (u % d) ^ 2 % d := by
  simpa only [sq] using Int.mul_emod u u d

private lemma sq_mod_three (u : ℤ) : u ^ 2 % 3 = 0 ∨ u ^ 2 % 3 = 1 := by
  rw [sq_emod]
  have hlo := Int.emod_nonneg u (by norm_num : (3 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos u (by norm_num : (0 : ℤ) < 3)
  interval_cases h : u % 3 <;> norm_num

private lemma sq_mod_four (u : ℤ) : u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
  rw [sq_emod]
  have hlo := Int.emod_nonneg u (by norm_num : (4 : ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos u (by norm_num : (0 : ℤ) < 4)
  interval_cases h : u % 4 <;> norm_num

private lemma even_second_coordinate {r : ℕ} {u v : ℤ}
    (h : 24 * (r : ℤ) + 1 = u ^ 2 + 6 * v ^ 2) : v % 2 = 0 := by
  have hmod : (u ^ 2 + 6 * v ^ 2) % 4 = 1 := by omega
  rw [Int.add_emod, Int.mul_emod 6 (v ^ 2) 4] at hmod
  by_contra hv
  have hv4 : v % 4 = 1 ∨ v % 4 = 3 := by omega
  have hv2 : v ^ 2 % 4 = 1 := by
    rw [sq_emod]
    rcases hv4 with h₁ | h₃
    · norm_num [h₁]
    · norm_num [h₃]
  rw [hv2] at hmod
  rcases sq_mod_four u with h₀ | h₁ <;> omega

private lemma pent_quad_eq (z : ℤ) : 24 * (z * (3 * z - 1) / 2) + 1 = (6 * z - 1) ^ 2 := by
  have hev : 2 ∣ z * (3 * z - 1) := by
    rcases Int.even_or_odd z with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (3 * (m + m) - 1), by ring⟩
    · exact ⟨(2 * m + 1) * (3 * m + 1), by ring⟩
  obtain ⟨m, hm⟩ := hev
  have hdiv : z * (3 * z - 1) / 2 = m := by
    rw [hm, Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [hdiv]
  linarith [show (6 * z - 1) ^ 2 = 12 * (z * (3 * z - 1)) + 1 by ring, hm]

private lemma pent_of_sq {g w : ℕ} (hsq : 24 * g + 1 = w ^ 2) :
    ∃ z : ℤ, (g : ℤ) = z * (3 * z - 1) / 2 := by
  have hmod : w ^ 2 % 6 = 1 := by omega
  have hrem : w % 6 = 1 ∨ w % 6 = 5 := by
    have hsq_mod : (w % 6) * (w % 6) % 6 = 1 := by
      rw [← Nat.mul_mod, ← sq]
      exact hmod
    have hlt : w % 6 < 6 := Nat.mod_lt w (by norm_num)
    interval_cases hr : w % 6 <;> simp_all
  have hsqZ : 24 * (g : ℤ) + 1 = (w : ℤ) ^ 2 := by exact_mod_cast hsq
  rcases hrem with h₁ | h₅
  · refine ⟨(1 - (w : ℤ)) / 6, ?_⟩
    have h6 : 6 * ((1 - (w : ℤ)) / 6) - 1 = -(w : ℤ) := by omega
    have hq := pent_quad_eq ((1 - (w : ℤ)) / 6)
    rw [h6, neg_sq] at hq
    linarith
  · refine ⟨((w : ℤ) + 1) / 6, ?_⟩
    have h6 : 6 * (((w : ℤ) + 1) / 6) - 1 = (w : ℤ) := by omega
    have hq := pent_quad_eq (((w : ℤ) + 1) / 6)
    rw [h6] at hq
    linarith

private lemma residual_rep (hprime : H2) (r : ℕ)
    (hns : ¬ IsSquare (24 * r + 1))
    (hfac : ∀ p ∈ (24 * r + 1).primeFactors, Odd ((24 * r + 1).factorization p) →
      p % 24 ∈ ({1, 5, 7, 11} : Finset ℕ)) :
    ∃ x g : ℕ, 0 < x ∧ (∃ z : ℤ, (g : ℤ) = z * (3 * z - 1) / 2) ∧ x ^ 2 + g = r := by
  obtain ⟨u, v, h | h⟩ := form_of_factors hprime (24 * r + 1) (by omega) hfac
  · push_cast at h
    have hev := even_second_coordinate h
    have hhalf : v = 2 * (v / 2) := by omega
    have heq : 24 * r + 1 = u.natAbs ^ 2 + 24 * (v / 2).natAbs ^ 2 := by
      zify
      rw [sq_abs, sq_abs]
      calc
        _ = u ^ 2 + 6 * v ^ 2 := h
        _ = _ := by
          conv_lhs => rw [hhalf]
          ring
    have hx : 0 < (v / 2).natAbs := by
      by_contra! hz
      apply hns
      refine ⟨u.natAbs, ?_⟩
      have hz' : (v / 2).natAbs = 0 := by omega
      simpa [hz', sq] using heq
    refine ⟨(v / 2).natAbs, r - (v / 2).natAbs ^ 2, hx,
      pent_of_sq (w := u.natAbs) ?_, by omega⟩
    omega
  · push_cast at h
    have hmod : (2 * u ^ 2) % 3 = 1 := by omega
    rw [Int.mul_emod] at hmod
    rcases sq_mod_three u with h₀ | h₁ <;> omega

private lemma tri_sq_strictMono : StrictMono (fun k : ℕ => (k * (k + 1) / 2) ^ 2) := by
  have hT : StrictMono (fun k : ℕ => k * (k + 1) / 2) :=
    strictMono_nat_of_lt_succ fun k => by
      have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
      rw [h, Nat.add_mul_div_right _ _ (by norm_num)]
      omega
  intro a b hab
  exact Nat.pow_lt_pow_left (hT hab) (by norm_num)

lemma repSet_finite (n : ℕ) : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  apply Set.Finite.subset ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n)))
  rintro ⟨s, t, g⟩ h
  simp only [Set.mem_ofPred_eq] at h
  rcases h with ⟨_, _, _, hsum⟩
  simp only [Set.mem_prod, Set.mem_Iic]
  omega

private lemma rep_at_index (hprime : H2) (n i : ℕ)
    (hns : ¬ IsSquare (24 * (n - (i * (i + 1) / 2) ^ 2) + 1))
    (hfac : let m := 24 * (n - (i * (i + 1) / 2) ^ 2) + 1
      ∀ p ∈ m.primeFactors, Odd (m.factorization p) → p % 24 ∈ ({1, 5, 7, 11} : Finset ℕ)) :
    ∃ s g, P n s ((i * (i + 1) / 2) ^ 2) g := by
  set t := (i * (i + 1) / 2) ^ 2
  have ht : t ≤ n := by
    by_contra! h
    apply hns
    rw [Nat.sub_eq_zero_of_le h.le]
    exact ⟨1, by norm_num⟩
  obtain ⟨x, g, hx, hg, hsum⟩ := residual_rep hprime (n - t) hns hfac
  exact ⟨x ^ 2, g, ⟨x, hx, rfl⟩, ⟨i, rfl⟩, hg, by omega⟩

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a270616.main := by
  intro hfinite hprime hsieve n hn
  by_cases hE : n ∈ ({1, 2, 3, 5, 6, 7, 8, 16, 21, 29, 34, 35, 81, 146, 293, 354, 393,
      973, 1238, 4128, 5606, 5949, 10913} : Finset ℕ)
  · obtain ⟨hpos, hmany⟩ := hfinite n hE
    refine ⟨hpos, fun hone => Classical.byContradiction fun hnot => ?_⟩
    have := hmany hnot
    omega
  · obtain ⟨j, k, hjk, hres⟩ := hsieve n hn hE
    obtain ⟨hnj, hfj⟩ := hres j (by simp)
    obtain ⟨hnk, hfk⟩ := hres k (by simp)
    obtain ⟨s₁, g₁, hp₁⟩ := rep_at_index hprime n j hnj hfj
    obtain ⟨s₂, g₂, hp₂⟩ := rep_at_index hprime n k hnk hfk
    have hcount : 1 < a n := by
      apply (Set.one_lt_ncard (repSet_finite n)).mpr
      refine ⟨(s₁, (j * (j + 1) / 2) ^ 2, g₁), hp₁,
        (s₂, (k * (k + 1) / 2) ^ 2, g₂), hp₂, ?_⟩
      intro heq
      exact (ne_of_lt (tri_sq_strictMono hjk)) (congrArg (fun t => t.2.1) heq)
    exact ⟨by omega, fun h => by omega⟩

end OMA.R_oeis_a270616_R1
