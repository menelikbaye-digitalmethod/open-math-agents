import OMAReductions.R_Erdos687_erdos_687_parts_iii_R5
import Mathlib

-- Reduction Erdos687.erdos_687.parts.iii.R5.H2.R1 of Erdős Problem 687 (part iii, step R5.H2)
-- Credit: @Oceanswave

/-!
# Bounded-Active-Prime CRT Sieve & Quadratic-vs-Subquadratic Reduction of `Erdos687...R5.H2`

Proves unconditionally:
1. **Small-Interval Power Bound (`pow_bound_of_le`)**: whenever `y ≤ x` and `1 ≤ k`,
   `y ^ k ≤ x ^ (k + 1)` holds unconditionally.
2. **Homogeneous-Zero & `1`-Avoiding Residue Vacuity (`eq_zero_of_all_mod_ne_one`,
   `eq_zero_of_homogeneous_zero`)**: if `a p % p ≠ 1` for every prime `p ≤ x` (in particular, if
   `a p % p = 0` for every prime `p ≤ x`), then `m = 1` cannot be covered (`1 % p = 1`), forcing
   `y = 0`; contrapositively, every covering of a nonempty interval `1 ≤ y` uses at least one prime
   with `a p % p ≠ 0`.
3. **Bounded-Active-Prime Chinese Remainder Sieve (`lt_prod_of_covered_by_finset`,
   `bounded_support_crt_bound`, `bounded_card_crt_bound`)**: if `Finset.Icc 1 y` is covered by an
   active subset `S` of primes `≤ x`, `Nat.chineseRemainderOfFinset` constructs an integer in
   `[1, ∏ p ∈ S, p]` congruent to `a p + 1 (mod p)` for every `p ∈ S`, proving
   `y < ∏ p ∈ S, p ≤ x ^ S.card`. This resolves unconditionally every covering supported on an
   active prime set `S` with `(∏ p ∈ S, p) ^ k ≤ x ^ (k + 1)` or `S.card * k ≤ k + 1` (including
   all `1`-prime coverings for all `k ≥ 1`, all `2`-prime coverings at `k = 1`, and all `x ≤ 4` at
   `k = 1` via `π(4) = 2`), while `le_x_of_le_four` resolves all `x ≤ 4` for all `k ≥ 1`.

Splits the remaining `5 ≤ x`, `x < y` coverings into:
* `H1`: `k = 1` quadratic Jacobsthal bound `y ≤ x ^ 2` for `x ≥ X` (proved via `[OAI26a]`).
* `H2`: `2 ≤ k` subquadratic Jacobsthal power-bound core `y ^ k ≤ x ^ (k + 1)` for `x ≥ X`.
-/

namespace OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1

/-- Small-interval power bound: whenever `y ≤ x` and `1 ≤ k`, `y ^ k ≤ x ^ (k + 1)`. -/
private lemma pow_bound_of_le {k x y : ℕ} (hk : 1 ≤ k) (hyx : y ≤ x) :
    y ^ k ≤ x ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hy0 : y = 0 := by omega
    rw [hy0, Nat.zero_pow (by omega)]
    exact Nat.zero_le _
  · exact (Nat.pow_le_pow_left hyx k).trans (Nat.pow_le_pow_right hx (Nat.le_succ k))

/-- If no prime `p ≤ x` uses residue `1 (mod p)`, then `m = 1` is uncovered, forcing `y = 0`. -/
private lemma eq_zero_of_all_mod_ne_one {x y : ℕ} {a : ℕ → ℕ}
    (ha : ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p)
    (hne : ∀ p ≤ x, p.Prime → a p % p ≠ 1) : y = 0 := by
  by_contra hy0
  obtain ⟨p, hpx, hp, hp1⟩ := ha 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  rw [Nat.mod_eq_of_lt hp.one_lt] at hp1
  exact hne p hpx hp hp1.symm

/-- Homogeneous-zero coverings (`a p % p = 0` for all primes `p ≤ x`) leave `1` uncovered. -/
private lemma eq_zero_of_homogeneous_zero {x y : ℕ} {a : ℕ → ℕ}
    (ha : ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p)
    (h0 : ∀ p ≤ x, p.Prime → a p % p = 0) : y = 0 :=
  eq_zero_of_all_mod_ne_one ha fun p hpx hp h1 => by
    rw [h0 p hpx hp] at h1
    omega

/-- Every prime-residue covering of a nonempty interval `[1, y]` uses a nonzero residue class. -/
private lemma exists_prime_mod_ne_zero {x y : ℕ} {a : ℕ → ℕ} (hy : 1 ≤ y)
    (ha : ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p) :
    ∃ p ≤ x, p.Prime ∧ a p % p ≠ 0 := by
  by_contra hall
  have hy0 : y = 0 := eq_zero_of_homogeneous_zero ha fun p hpx hp => by
    by_contra hnz
    exact hall ⟨p, hpx, hp, hnz⟩
  omega

/-- Active-support Chinese Remainder Theorem bound: if `Finset.Icc 1 y` is covered by primes in
`S ⊆ (Finset.range (x + 1)).filter Nat.Prime`, then `y < ∏ p ∈ S, p`. -/
private lemma lt_prod_of_covered_by_finset {x y : ℕ} {a : ℕ → ℕ} {S : Finset ℕ}
    (hS : S ⊆ (Finset.range (x + 1)).filter Nat.Prime)
    (ha : ∀ m ∈ Finset.Icc 1 y, ∃ p ∈ S, m % p = a p % p) :
    y < ∏ p ∈ S, p := by
  by_contra hy
  have hle : ∏ p ∈ S, p ≤ y := by omega
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hS hp)).2
  have hprod_pos : 1 ≤ ∏ p ∈ S, p :=
    Nat.pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => (hprime p hp).ne_zero)
  have hs : ∀ p ∈ S, (fun q : ℕ => q) p ≠ 0 := fun p hp => (hprime p hp).ne_zero
  have pp : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime fun q : ℕ => q) :=
    fun p hp q hq hpq => (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
  let k := Nat.chineseRemainderOfFinset (fun p => a p + 1) (fun q => q) S hs pp
  have hk : (k : ℕ) < ∏ p ∈ S, p := Nat.chineseRemainderOfFinset_lt_prod _ _ hs pp
  obtain ⟨m₀, hm1, hmP, hmk⟩ :
      ∃ m₀, 1 ≤ m₀ ∧ m₀ ≤ ∏ p ∈ S, p ∧ ∀ p ∈ S, m₀ ≡ (k : ℕ) [MOD p] := by
    by_cases h0 : (k : ℕ) = 0
    · refine ⟨∏ p ∈ S, p, hprod_pos, le_rfl, fun p hp => ?_⟩
      rw [h0]
      exact Nat.modEq_zero_iff_dvd.mpr (Finset.dvd_prod_of_mem (fun q => q) hp)
    · exact ⟨(k : ℕ), Nat.pos_of_ne_zero h0, hk.le, fun _ _ => Nat.ModEq.refl _⟩
  obtain ⟨p, hpS, hpm⟩ := ha m₀ (Finset.mem_Icc.mpr ⟨hm1, hmP.trans hle⟩)
  have hmod : a p ≡ a p + 1 [MOD p] :=
    Nat.ModEq.trans hpm.symm (Nat.ModEq.trans (hmk p hpS) (k.2 p hpS))
  have hdvd : p ∣ a p + 1 - a p := (Nat.modEq_iff_dvd' (Nat.le_add_right (a p) 1)).mp hmod
  have hsub : a p + 1 - a p = 1 := by omega
  rw [hsub] at hdvd
  exact (hprime p hpS).not_dvd_one hdvd

/-- The product of any subset `S` of primes `≤ x` is at most `x ^ S.card`. -/
private lemma prod_le_pow_card {x : ℕ} {S : Finset ℕ}
    (hS : S ⊆ (Finset.range (x + 1)).filter Nat.Prime) :
    ∏ p ∈ S, p ≤ x ^ S.card := by
  calc
    ∏ p ∈ S, p ≤ ∏ _p ∈ S, x := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hlt : p < x + 1 := Finset.mem_range.mp (Finset.mem_filter.mp (hS hp)).1
      omega
    _ = x ^ S.card := Finset.prod_const x

/-- Bounded-primorial active-support CRT bound. -/
private lemma bounded_support_crt_bound {k x y : ℕ} {a : ℕ → ℕ} {S : Finset ℕ}
    (hS : S ⊆ (Finset.range (x + 1)).filter Nat.Prime)
    (ha : ∀ m ∈ Finset.Icc 1 y, ∃ p ∈ S, m % p = a p % p)
    (hpow : (∏ p ∈ S, p) ^ k ≤ x ^ (k + 1)) :
    y ^ k ≤ x ^ (k + 1) :=
  (Nat.pow_le_pow_left (lt_prod_of_covered_by_finset hS ha).le k).trans hpow

/-- Bounded-cardinality active-support CRT bound: resolves every covering supported on `S` with
`S.card * k ≤ k + 1`. -/
private lemma bounded_card_crt_bound {k x y : ℕ} {a : ℕ → ℕ} {S : Finset ℕ}
    (hk : 1 ≤ k)
    (hS : S ⊆ (Finset.range (x + 1)).filter Nat.Prime)
    (hcard : S.card * k ≤ k + 1)
    (ha : ∀ m ∈ Finset.Icc 1 y, ∃ p ∈ S, m % p = a p % p) :
    y ^ k ≤ x ^ (k + 1) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hy0 : y = 0 := by
      by_contra hy_ne
      obtain ⟨p, hpS, -⟩ := ha 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hp_lt := Finset.mem_range.mp (Finset.mem_filter.mp (hS hpS)).1
      have hp_two := (Finset.mem_filter.mp (hS hpS)).2.two_le
      omega
    rw [hy0, Nat.zero_pow (by omega)]
    exact Nat.zero_le _
  · refine bounded_support_crt_bound hS ha ?_
    calc
      (∏ p ∈ S, p) ^ k ≤ (x ^ S.card) ^ k := Nat.pow_le_pow_left (prod_le_pow_card hS) k
      _ = x ^ (S.card * k) := (pow_mul x S.card k).symm
      _ ≤ x ^ (k + 1) := Nat.pow_le_pow_right hx hcard

/-- For `x ≤ 4`, `π(x) ≤ 2` (`S ⊆ {2, 3}`), resolving `k = 1` via `bounded_card_crt_bound`. -/
private lemma card_primes_le_four {x : ℕ} (hx : x ≤ 4) :
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ 2 := by
  have hsub : (Finset.range (x + 1)).filter Nat.Prime ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    have hp_lt : p < x + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_two : 2 ≤ p := hp_pr.two_le
    rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl
    · simp
    · simp
    · rcases hp_pr.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩ with h | h <;> omega
  calc
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ ({2, 3} : Finset ℕ).card :=
      Finset.card_le_card hsub
    _ ≤ 2 := by simp

/-- Exact small-`x` covering bound: for every `x ≤ 4`, any covered `[1, y]` has `y ≤ x`. -/
private lemma le_x_of_le_four {x y : ℕ} {a : ℕ → ℕ} (hx : x ≤ 4)
    (ha : ∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p) :
    y ≤ x := by
  by_contra hy
  rcases (by omega : x ≤ 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) with hx1 | rfl | hx34
  · obtain ⟨p, hpx, hp, -⟩ := ha 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have := hp.two_le
    omega
  · obtain ⟨p, hp2, hp, hp1⟩ := ha 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    obtain ⟨q, hq2, hq, hq1⟩ := ha 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hp_eq : p = 2 := le_antisymm hp2 hp.two_le
    have hq_eq : q = 2 := le_antisymm hq2 hq.two_le
    rw [hp_eq] at hp1
    rw [hq_eq] at hq1
    omega
  · have key : ∀ m, 1 ≤ m → m ≤ 4 → m % 2 = a 2 % 2 ∨ m % 3 = a 3 % 3 := by
      intro m hm1 hm4
      obtain ⟨p, hpx, hp, hpm⟩ := ha m (Finset.mem_Icc.mpr ⟨hm1, by omega⟩)
      have hp_two : 2 ≤ p := hp.two_le
      rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with rfl | rfl | rfl
      · exact Or.inl hpm
      · exact Or.inr hpm
      · rcases hp.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩ with h | h <;> omega
    have k1 := key 1 le_rfl (by omega)
    have k2 := key 2 (by omega) (by omega)
    have k3 := key 3 (by omega) (by omega)
    have k4 := key 4 (by omega) le_rfl
    omega

/-- `H1` (`k = 1` quadratic Jacobsthal bound, proved via `Erdos687.erdos_687.parts.ii`): for all
sufficiently large `x ≥ 5`, every covering of `[1, y]` (`x < y`) not already supported on an active
prime subset `S` with `∏ p ∈ S, p ≤ x ^ 2` satisfies `y ≤ x ^ 2`. -/
def H1 : Prop :=
  ∃ X : ℕ, ∀ x : ℕ, 5 ≤ x → X ≤ x → ∀ y : ℕ, x < y →
    (∃ a : ℕ → ℕ,
      (∃ p ≤ x, p.Prime ∧ a p % p ≠ 0) ∧
      (∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p) ∧
      ¬ ∃ S : Finset ℕ, S ⊆ (Finset.range (x + 1)).filter Nat.Prime ∧
        ∏ p ∈ S, p ≤ x ^ 2 ∧
        ∀ m ∈ Finset.Icc 1 y, ∃ p ∈ S, m % p = a p % p) →
    y ≤ x ^ 2

/-- `H2` (`2 ≤ k` subquadratic Jacobsthal power-bound core): for every `k ≥ 2` and all sufficiently
large `x ≥ 5`, every covering of `[1, y]` (`x < y`) not already supported on an active prime subset
`S` with `(∏ p ∈ S, p) ^ k ≤ x ^ (k + 1)` satisfies `y ^ k ≤ x ^ (k + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ X : ℕ, ∀ x : ℕ, 5 ≤ x → X ≤ x → ∀ y : ℕ, x < y →
    (∃ a : ℕ → ℕ,
      (∃ p ≤ x, p.Prime ∧ a p % p ≠ 0) ∧
      (∀ m ∈ Finset.Icc 1 y, ∃ p ≤ x, p.Prime ∧ m % p = a p % p) ∧
      ¬ ∃ S : Finset ℕ, S ⊆ (Finset.range (x + 1)).filter Nat.Prime ∧
        (∏ p ∈ S, p) ^ k ≤ x ^ (k + 1) ∧
        ∀ m ∈ Finset.Icc 1 y, ∃ p ∈ S, m % p = a p % p) →
    y ^ k ≤ x ^ (k + 1)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R5.H2 := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    obtain ⟨X₁, hX₁⟩ := h1
    refine ⟨X₁, fun x hx y ⟨a, ha⟩ => ?_⟩
    by_cases hx4 : x ≤ 4
    · refine bounded_card_crt_bound (a := a) le_rfl (Finset.Subset.refl _) ?_ ?_
      · have hcard := card_primes_le_four hx4
        omega
      · intro m hm
        obtain ⟨p, hpx, hp, hpm⟩ := ha m hm
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩, hpm⟩
    · by_cases hyx : y ≤ x
      · exact pow_bound_of_le le_rfl hyx
      · by_cases hS : ∃ S : Finset ℕ, S ⊆ (Finset.range (x + 1)).filter Nat.Prime ∧
            ∏ p ∈ S, p ≤ x ^ 2 ∧ ∀ m ∈ Finset.Icc 1 y, ∃ p ∈ S, m % p = a p % p
        · obtain ⟨S, hS_sub, hS_prod, hS_cov⟩ := hS
          exact bounded_support_crt_bound hS_sub hS_cov (by simpa using hS_prod)
        · have h5 : 5 ≤ x := by omega
          have hxy : x < y := by omega
          have hex0 : ∃ p ≤ x, p.Prime ∧ a p % p ≠ 0 :=
            exists_prime_mod_ne_zero (by omega) ha
          have hy_le := hX₁ x h5 hx y hxy ⟨a, hex0, ha, hS⟩
          simpa using hy_le
  · have hk2 : 2 ≤ k := by omega
    obtain ⟨X₂, hX₂⟩ := h2 k hk2
    refine ⟨X₂, fun x hx y ⟨a, ha⟩ => ?_⟩
    by_cases hx4 : x ≤ 4
    · exact pow_bound_of_le hk (le_x_of_le_four hx4 ha)
    · by_cases hyx : y ≤ x
      · exact pow_bound_of_le hk hyx
      · by_cases hS : ∃ S : Finset ℕ, S ⊆ (Finset.range (x + 1)).filter Nat.Prime ∧
            (∏ p ∈ S, p) ^ k ≤ x ^ (k + 1) ∧ ∀ m ∈ Finset.Icc 1 y, ∃ p ∈ S, m % p = a p % p
        · obtain ⟨S, hS_sub, hS_prod, hS_cov⟩ := hS
          exact bounded_support_crt_bound hS_sub hS_cov hS_prod
        · have h5 : 5 ≤ x := by omega
          have hxy : x < y := by omega
          have hex0 : ∃ p ≤ x, p.Prime ∧ a p % p ≠ 0 :=
            exists_prime_mod_ne_zero (by omega) ha
          exact hX₂ x h5 hx y hxy ⟨a, hex0, ha, hS⟩

end OMA.R_Erdos687_erdos_687_parts_iii_R5_H2_R1
