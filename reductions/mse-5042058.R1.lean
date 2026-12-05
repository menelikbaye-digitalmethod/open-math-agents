import OMAStatements.S_mse_5042058

-- Reduction mse-5042058.R1 of Are there infinitely many primes of the form $p + q + 1$ where $p$ and $q$ are (not necessarily distinct) primes?
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Idea: a prime r at least 7 has the required form exactly when the even number r - 1 is a
-- sum of two primes. If only finitely many primes had the form, every larger prime r would
-- give a Goldbach exception r - 1, so the exceptions up to x would be at least about the
-- number of primes up to x. H1 (the exceptional set is small) and H2 (there are many primes)
-- rule this out; the counting and the comparison of growth rates are proved in main.

namespace OMA.R_mse_5042058_R1

/-- The Goldbach exceptional set is small: for some `δ > 0`, the even numbers `4 ≤ n ≤ x`
that are not a sum of two primes number at most `C * x ^ (1 - δ)`
(Montgomery and Vaughan, The exceptional set in Goldbach's problem, Acta Arith. 27 (1975)). -/
def H1 : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x : ℕ,
    (({n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.ncard : ℕ) : ℝ) ≤ C * (x : ℝ) ^ (1 - δ)

/-- A weak form of Chebyshev's lower bound: for every `ε > 0` the number of primes up to `x`
is at least `c * x ^ (1 - ε)` for some `c > 0` and all `x ≥ 2`
(from `π(x) ≫ x / log x` and `log x ≪ x ^ ε`). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ x : ℕ, 2 ≤ x →
    c * (x : ℝ) ^ (1 - ε) ≤ (({p : ℕ | p ≤ x ∧ p.Prime}.ncard : ℕ) : ℝ)

/-- If every prime of the form `p + q + 1` is at most `B`, then the primes up to `x` number at
most `B + 8` plus the Goldbach exceptions up to `x`. -/
lemma count_bound (B : ℕ)
    (hB : B ∈ upperBounds {r : ℕ | r.Prime ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = p + q + 1})
    (x : ℕ) :
    {p : ℕ | p ≤ x ∧ p.Prime}.ncard ≤ (B + 8) +
      {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.ncard := by
  have hEfin : {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.Finite :=
    Set.Finite.subset (Set.finite_le_nat x) (fun n hn => hn.1)
  have hsub : {p : ℕ | p ≤ x ∧ p.Prime} ⊆
      (↑(Finset.range (B + 8)) : Set ℕ) ∪ (fun n => n + 1) ''
        {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q} := by
    rintro r ⟨hrx, hr⟩
    by_cases hrB : r < B + 8
    · left
      simpa using hrB
    · right
      have hodd : Odd r := hr.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hodd
      refine ⟨r - 1, ⟨by omega, ⟨k, by omega⟩, by omega, ?_⟩, ?_⟩
      · rintro ⟨p, q, hp, hq, hpq⟩
        have hmem : r ∈ {r : ℕ | r.Prime ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r = p + q + 1} :=
          ⟨hr, p, q, hp, hq, by omega⟩
        have := hB hmem
        omega
      · show r - 1 + 1 = r
        omega
  calc {p : ℕ | p ≤ x ∧ p.Prime}.ncard
      ≤ ((↑(Finset.range (B + 8)) : Set ℕ) ∪ (fun n => n + 1) ''
        {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}).ncard :=
        Set.ncard_le_ncard hsub ((Finset.finite_toSet _).union (hEfin.image _))
    _ ≤ (↑(Finset.range (B + 8)) : Set ℕ).ncard + ((fun n => n + 1) ''
        {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}).ncard := Set.ncard_union_le _ _
    _ ≤ (B + 8) + {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
          ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.ncard := by
        rw [Set.ncard_coe_finset, Finset.card_range]
        exact Nat.add_le_add_left (Set.ncard_image_le hEfin) _

theorem main : H1 → H2 → type_of% @OMA.S_mse_5042058.main := by
  rintro ⟨C, δ, hδ, hδ1, hE⟩ h2
  obtain ⟨c, hc, hP⟩ := h2 (δ / 2) (by linarith)
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hT : Filter.Tendsto (fun x : ℕ => (x : ℝ) ^ (δ / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨x, hxK, hx2⟩ :=
    ((hT.eventually_gt_atTop (((B : ℝ) + 8 + |C|) / c)).and
      (Filter.eventually_ge_atTop 2)).exists
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hA : (1 : ℝ) ≤ (x : ℝ) ^ (1 - δ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x)) (by linarith)
  have hsplit : (x : ℝ) ^ (1 - δ / 2) = (x : ℝ) ^ (1 - δ) * (x : ℝ) ^ (δ / 2) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have h1 := hP x hx2
  have h2 := hE x
  have h3 : (({p : ℕ | p ≤ x ∧ p.Prime}.ncard : ℕ) : ℝ) ≤ (B : ℝ) + 8 +
      (({n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.ncard : ℕ) : ℝ) := by
    exact_mod_cast count_bound B hB x
  rw [hsplit] at h1
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have hCA : C * (x : ℝ) ^ (1 - δ) ≤ |C| * (x : ℝ) ^ (1 - δ) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have h4 : c * ((x : ℝ) ^ (1 - δ) * (x : ℝ) ^ (δ / 2)) ≤
      ((B : ℝ) + 8 + |C|) * (x : ℝ) ^ (1 - δ) := by
    nlinarith
  rw [div_lt_iff₀ hc] at hxK
  have h5 : 0 < ((x : ℝ) ^ (δ / 2) * c - ((B : ℝ) + 8 + |C|)) * (x : ℝ) ^ (1 - δ) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

end OMA.R_mse_5042058_R1
