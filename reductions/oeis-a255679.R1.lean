import OMAStatements.S_oeis_a255679

/-!
Sufficient sparsity of small prime gaps leaves a triple of attainable
prime-counting values in the ratio 3:4:5. The three ranges for the candidate
indices are disjoint. The analytic input is a finite prefix with few small gaps.
-/

namespace OMA.R_oeis_a255679_R1

open Finset

/-- For each fixed gap threshold, some prefix has fewer than one small gap
per thirty positive prime indices. -/
def H1 : Prop :=
  let gap (i : ℕ) : ℕ := Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1)
  ∀ n : ℕ, 0 < n → ∃ N : ℕ, 0 < N ∧
    ((Icc 1 (30 * N)).filter fun i => gap i < n).card < N

/-- A prime-counting level with a long enough gap is attained at a positive multiple. -/
def H2 : Prop :=
  let gap (i : ℕ) : ℕ := Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1)
  ∀ n i : ℕ, 0 < n → 0 < i → n ≤ gap i →
    ∃ k : ℕ, 0 < k ∧ Nat.primeCounting (k * n) = i

private theorem triple (gap : ℕ → ℕ) {n N : ℕ}
    (hfew : ((Icc 1 (30 * N)).filter fun i => gap i < n).card < N) :
    ∃ t : ℕ, 0 < t ∧ n ≤ gap (3 * t) ∧ n ≤ gap (4 * t) ∧ n ≤ gap (5 * t) := by
  classical
  let S : Finset ℕ := Ioc (5 * N) (6 * N)
  let B : Finset ℕ := (Icc 1 (30 * N)).filter fun i => gap i < n
  by_contra h
  let pick (t : ℕ) : ℕ :=
    if gap (3 * t) < n then 3 * t else if gap (4 * t) < n then 4 * t else 5 * t
  have hmaps : Set.MapsTo pick (S : Set ℕ) (B : Set ℕ) := by
    intro t ht
    have ht' : 5 * N < t ∧ t ≤ 6 * N := mem_Ioc.mp ht
    change pick t ∈ B
    apply mem_filter.mpr
    by_cases h3 : gap (3 * t) < n
    · simp only [pick, if_pos h3]
      exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h3⟩
    by_cases h4 : gap (4 * t) < n
    · simp only [pick, if_neg h3, if_pos h4]
      exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h4⟩
    have h5 : gap (5 * t) < n :=
      Nat.lt_of_not_ge fun h5 => h ⟨t, by omega, by omega, by omega, h5⟩
    simp only [pick, if_neg h3, if_neg h4]
    exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h5⟩
  have hinj : Set.InjOn pick (S : Set ℕ) := by
    intro t ht u hu heq
    have ht' : 5 * N < t ∧ t ≤ 6 * N := mem_Ioc.mp ht
    have hu' : 5 * N < u ∧ u ≤ 6 * N := mem_Ioc.mp hu
    unfold pick at heq
    split_ifs at heq <;> omega
  have hle := card_le_card_of_injOn pick hmaps hinj
  have hs : S.card = N := by rw [show S = Ioc (5 * N) (6 * N) by rfl, Nat.card_Ioc]; omega
  change B.card < N at hfew
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a255679.main := by
  intro hdensity hlevel n hn
  obtain ⟨N, _, hN⟩ := hdensity n hn
  obtain ⟨t, ht, h3, h4, h5⟩ :=
    triple (fun i => Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1)) hN
  obtain ⟨i, hi, hpi⟩ := hlevel n (3 * t) hn (by omega) h3
  obtain ⟨j, hj, hpj⟩ := hlevel n (4 * t) hn (by omega) h4
  obtain ⟨k, hk, hpk⟩ := hlevel n (5 * t) hn (by omega) h5
  have hij : i < j := by
    by_contra! hji
    have h := Nat.monotone_primeCounting (Nat.mul_le_mul_right n hji)
    rw [hpj, hpi] at h
    omega
  have hjk : j < k := by
    by_contra! hkj
    have h := Nat.monotone_primeCounting (Nat.mul_le_mul_right n hkj)
    rw [hpk, hpj] at h
    omega
  exact ⟨i, j, k, hi, hij, hjk, by rw [hpk, hpi, hpj]; ring⟩

end OMA.R_oeis_a255679_R1
