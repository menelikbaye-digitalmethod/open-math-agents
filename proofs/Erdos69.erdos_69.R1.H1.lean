import OMAReductions.R_Erdos69_erdos_69_R1
import Mathlib

/-!
# Erdős Problem 69 elementary part reduction step H1

Proof of `OMA.R_Erdos69_erdos_69_R1.H1` combining the prime cube existence,
frozen/medium primes, large primes mean square, and far shifts / square-divisibility bounds.
-/


-- Reduction Erdos69.erdos_69.R1.H1.R1 of step H1 of Erdos69.erdos_69.R1 (Erdős Problem 69)
-- Credit: @chris01-dev

/-
# Erdős Problem 69, the elementary part: four concrete steps

Step `H1` of `Erdos69.erdos_69.R1` is the elementary part of the Tao–Teräväinen proof
(arXiv:2512.01739, Section 9). This file makes its data explicit and splits it.

**The data at scale `x`** (Sections 9.5 and 9.6 of the paper). Put `l = log log log x`,
`K = ⌊2 log l / log 2⌋`, `H = ⌊l ^ 2⌋`. A cube of primes is a family `p E`, indexed by the
subsets `E` of `range K`, of distinct primes in `[exp (l ^ 3) / 8, exp (l ^ 3)]`, with integers
`s E`; the shifts are `r E h = p E * h - s E`. In the paper `p E = p_0 + ∑ k ∈ E, v_k` and
`s E = ∑ k ∈ E, (k + 1) * v_k`; all that is used is the symmetry
`r (E ∆ {k}) (k + 1) = r E (k + 1)` and the bound `|s E| ≤ 8 * K ^ 2 * p E`. (The paper takes
the primes in the upper half of the range; the wider window changes nothing in its estimates and
lets the cube be found with Chebyshev bounds alone.) The near shifts are the
`r E h` with `K + 1 ≤ h ≤ K + H`, assumed pairwise distinct (`W ≠ 0`, where `W` is the product
of their differences). The integers `n` run over `[x / 2, x]` in the progression `n ≡ b mod Q`,
where `Q` is the product of the `p E` and of the full powers in `W` of the other primes dividing
`W`, with `b ≡ s E mod p E` and `b ≡ 0` modulo the second factor.

* `H1`: such data exist at every large scale, with `2 ^ K` large, and `Q`, the `s E` and the
  near shifts at most `exp (sqrt (log log x))` (the Hilbert cube lemma for primes, the Chinese
  remainder theorem and the hierarchy of scales).
* `H2`: for any such data the contribution of the primes up to `R = x ^ (1 / (log log x) ^ 2)`
  at the near shifts, times `q`, is at distance at least `1 / 10` from the integers for at
  least a tenth of the `n` (Sections 9.4, 9.9, 9.10 and 9.11: the small primes are frozen by the
  congruences, the medium primes are nearly independent and their total variance tends to
  infinity, so the characteristic function tends to zero).
* `H3`: the contribution of the primes in `(R, y]` at the near shifts has small mean square
  (Section 9.12, large primes), for every `y ≤ x ^ (1 / 50)`.
* `H4`: the far shifts and the square-divisibility terms are small on average (Sections 9.7 and
  9.8).

`main` proves the differencing identity over the cube (Section 9.2): for `n` in the progression,
the alternating sum over `E` of the tails at `(n - s E) / p E` equals the alternating sum of
`ω (n + r E h) / 2 ^ h` over `h > K` plus square-divisibility terms, the shifts `h ≤ K`
cancelling in pairs. Splitting `ω` by the size of the prime and applying Chebyshev's inequality
to `H3` and `H4` then gives the target, with the weights `(-1) ^ |E| / 2 ^ h` on the near shifts.
-/

namespace OMA.R_Erdos69_erdos_69_R1_H1_R1

/-- Existence of the data: a cube of primes with distinct near shifts and its progression,
with everything of size at most `exp (sqrt (log log x))`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ (K H Q b : ℕ) (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ),
    let l := Real.log (Real.log (Real.log x))
    let B := Real.exp (Real.sqrt (Real.log (Real.log x)))
    let C := (Finset.range K).powerset
    let r := fun (E : Finset ℕ) (h : ℕ) => (p E : ℤ) * h - s E
    let S := C ×ˢ Finset.Ico (K + 1) (K + H + 1)
    let W := ∏ a ∈ S.offDiag, (r a.1.1 a.1.2 - r a.2.1 a.2.2).natAbs
    K = ⌊2 * Real.log l / Real.log 2⌋₊ ∧ H = ⌊l ^ 2⌋₊ ∧
    (∀ E ∈ C, (p E).Prime ∧ Real.exp (l ^ 3) ≤ 8 * p E ∧ (p E : ℝ) ≤ Real.exp (l ^ 3) ∧
      |s E| ≤ 8 * K ^ 2 * p E ∧ (b : ℤ) ≡ s E [ZMOD p E] ∧
      ∀ k < K, r (symmDiff E {k}) (k + 1) = r E (k + 1)) ∧
    Set.InjOn p C ∧ W ≠ 0 ∧
    Q = (∏ E ∈ C, p E) * ∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ ∧
    (∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ) ∣ b ∧
    1 / 2 ^ K ≤ η ∧ (Q : ℝ) ≤ B ∧ (∀ E ∈ C, |(s E : ℝ)| ≤ B) ∧
    ∀ a ∈ S, |(r a.1 a.2 : ℝ)| ≤ B

def H2 : Prop :=
  ∀ q : ℕ, 0 < q → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∀ (K H Q b : ℕ) (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ),
    let l := Real.log (Real.log (Real.log x))
    let C := (Finset.range K).powerset
    let r := fun (E : Finset ℕ) (h : ℕ) => (p E : ℤ) * h - s E
    let S := C ×ˢ Finset.Ico (K + 1) (K + H + 1)
    let W := ∏ a ∈ S.offDiag, (r a.1.1 a.1.2 - r a.2.1 a.2.2).natAbs
    let N := (Finset.Icc (x / 2) x).filter (fun n => n % Q = b % Q)
    K = ⌊2 * Real.log l / Real.log 2⌋₊ → H = ⌊l ^ 2⌋₊ →
    (∀ E ∈ C, (p E).Prime ∧ Real.exp (l ^ 3) ≤ 8 * p E ∧ (p E : ℝ) ≤ Real.exp (l ^ 3) ∧
      |s E| ≤ 8 * K ^ 2 * p E ∧ (b : ℤ) ≡ s E [ZMOD p E] ∧
      ∀ k < K, r (symmDiff E {k}) (k + 1) = r E (k + 1)) →
    Set.InjOn p C → W ≠ 0 →
    Q = (∏ E ∈ C, p E) * ∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ →
    (∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ) ∣ b →
    ∃ A : Finset ℕ, A.Nonempty ∧ A ⊆ N ∧ (N.card : ℝ) ≤ 10 * A.card ∧
      ∀ n ∈ A, ∀ z : ℤ, 1 / 10 ≤ |(q : ℝ) * (∑ a ∈ S, (-1) ^ a.1.card / 2 ^ a.2 *
        ((((n : ℤ) + r a.1 a.2).natAbs.primeFactors.filter
          (fun ℓ : ℕ => (ℓ : ℝ) ≤ (x : ℝ) ^ (1 / Real.log (Real.log x) ^ 2))).card : ℝ)) - z|

def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ X : ℕ, ∀ x : ℕ, X ≤ x → ∀ y : ℝ, y ≤ (x : ℝ) ^ (1 / 50 : ℝ) →
    ∀ (K H Q b : ℕ) (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ),
    let l := Real.log (Real.log (Real.log x))
    let C := (Finset.range K).powerset
    let r := fun (E : Finset ℕ) (h : ℕ) => (p E : ℤ) * h - s E
    let S := C ×ˢ Finset.Ico (K + 1) (K + H + 1)
    let W := ∏ a ∈ S.offDiag, (r a.1.1 a.1.2 - r a.2.1 a.2.2).natAbs
    let N := (Finset.Icc (x / 2) x).filter (fun n => n % Q = b % Q)
    K = ⌊2 * Real.log l / Real.log 2⌋₊ → H = ⌊l ^ 2⌋₊ →
    (∀ E ∈ C, (p E).Prime ∧ Real.exp (l ^ 3) ≤ 8 * p E ∧ (p E : ℝ) ≤ Real.exp (l ^ 3) ∧
      |s E| ≤ 8 * K ^ 2 * p E ∧ (b : ℤ) ≡ s E [ZMOD p E] ∧
      ∀ k < K, r (symmDiff E {k}) (k + 1) = r E (k + 1)) →
    Set.InjOn p C → W ≠ 0 →
    Q = (∏ E ∈ C, p E) * ∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ →
    (∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ) ∣ b →
    ∑ n ∈ N, (∑ a ∈ S, (-1) ^ a.1.card / 2 ^ a.2 *
        ((((n : ℤ) + r a.1 a.2).natAbs.primeFactors.filter
          (fun ℓ : ℕ => (x : ℝ) ^ (1 / Real.log (Real.log x) ^ 2) < ℓ ∧ (ℓ : ℝ) ≤ y)).card : ℝ)) ^ 2
      ≤ η * N.card

def H4 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∀ (K H Q b : ℕ) (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ),
    let l := Real.log (Real.log (Real.log x))
    let C := (Finset.range K).powerset
    let r := fun (E : Finset ℕ) (h : ℕ) => (p E : ℤ) * h - s E
    let S := C ×ˢ Finset.Ico (K + 1) (K + H + 1)
    let W := ∏ a ∈ S.offDiag, (r a.1.1 a.1.2 - r a.2.1 a.2.2).natAbs
    let N := (Finset.Icc (x / 2) x).filter (fun n => n % Q = b % Q)
    K = ⌊2 * Real.log l / Real.log 2⌋₊ → H = ⌊l ^ 2⌋₊ →
    (∀ E ∈ C, (p E).Prime ∧ Real.exp (l ^ 3) ≤ 8 * p E ∧ (p E : ℝ) ≤ Real.exp (l ^ 3) ∧
      |s E| ≤ 8 * K ^ 2 * p E ∧ (b : ℤ) ≡ s E [ZMOD p E] ∧
      ∀ k < K, r (symmDiff E {k}) (k + 1) = r E (k + 1)) →
    Set.InjOn p C → W ≠ 0 →
    Q = (∏ E ∈ C, p E) * ∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ →
    (∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ) ∣ b →
    ∑ n ∈ N, ∑ E ∈ C, ∑' h : ℕ,
        ((ArithmeticFunction.cardDistinctFactors ((n : ℤ) + r E (h + K + H + 1)).natAbs : ℝ)
            / 2 ^ (h + K + H + 1)
          + (if (p E : ℤ) ^ 2 ∣ (n : ℤ) + r E (h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1))
      ≤ η * N.card

open scoped ArithmeticFunction.omega


lemma omega_prime_mul {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (ω (p * k) : ℝ) = ω k + 1 - (if p ^ 2 ∣ p * k then 1 else 0) := by
  have hdvd : p ^ 2 ∣ p * k ↔ p ∣ k := by
    rw [sq]; exact Nat.mul_dvd_mul_iff_left hp.pos
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    Nat.primeFactors_mul hp.ne_zero hk.ne', hp.primeFactors]
  by_cases h : p ∣ k
  · have hmem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, hk.ne'⟩
    rw [if_pos (hdvd.mpr h), Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hmem)]
    ring
  · have hmem : p ∉ k.primeFactors := fun hm => h (Nat.dvd_of_mem_primeFactors hm)
    rw [if_neg (fun h' => h (hdvd.mp h')), Finset.singleton_union, Finset.card_insert_of_notMem hmem]
    push_cast
    ring

lemma summable_T (m : ℕ) : Summable (fun h : ℕ => (ω (m + h + 1) : ℝ) / 2 ^ (h + 1)) := by
  have hs := ArithmeticFunction.summable_cardDistinctFactors_div_two_pow
  have h1 := ((summable_nat_add_iff (m + 1)).mpr hs).mul_left ((2 : ℝ) ^ m)
  refine h1.congr fun h => ?_
  rw [show m + h + 1 = h + (m + 1) by ring, show h + (m + 1) = (h + 1) + m by ring,
    pow_add (2 : ℝ) (h + 1) m]
  field_simp

lemma tsum_half_pow : ∑' h : ℕ, (1 : ℝ) / 2 ^ (h + 1) = 1 := by
  have h1 := tsum_geometric_two' (1 : ℝ)
  have h2 : ∀ h : ℕ, (1 : ℝ) / 2 ^ (h + 1) = 1 / 2 / 2 ^ h := by
    intro h
    rw [pow_succ]
    field_simp
  rw [tsum_congr h2, h1]

lemma summable_half_pow : Summable (fun h : ℕ => (1 : ℝ) / 2 ^ (h + 1)) := by
  have := summable_geometric_two' (1 : ℝ)
  refine this.congr fun h => ?_
  rw [pow_succ]
  field_simp

/-- One vertex of the cube: the tail at `m` in terms of the progression `p * (m + h + 1)`. -/
lemma tail_dilate {p m : ℕ} (hp : p.Prime) :
    Summable (fun h : ℕ => (ω (p * (m + h + 1)) : ℝ) / 2 ^ (h + 1)) ∧
    Summable (fun h : ℕ => (if p ^ 2 ∣ p * (m + h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1)) ∧
    ∑' h : ℕ, (ω (m + h + 1) : ℝ) / 2 ^ (h + 1)
      = ∑' h : ℕ, (ω (p * (m + h + 1)) : ℝ) / 2 ^ (h + 1) - 1
        + ∑' h : ℕ, (if p ^ 2 ∣ p * (m + h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1) := by
  have hT := summable_T m
  have hI : Summable (fun h : ℕ =>
      (if p ^ 2 ∣ p * (m + h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1)) := by
    refine Summable.of_nonneg_of_le (fun h => by positivity) (fun h => ?_) summable_half_pow
    gcongr
    split_ifs <;> norm_num
  have hterm : ∀ h : ℕ, (ω (p * (m + h + 1)) : ℝ) / 2 ^ (h + 1)
      = (ω (m + h + 1) : ℝ) / 2 ^ (h + 1) + 1 / 2 ^ (h + 1)
        - (if p ^ 2 ∣ p * (m + h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1) := by
    intro h
    rw [omega_prime_mul hp (by omega : 0 < m + h + 1)]
    ring
  have hW : Summable (fun h : ℕ => (ω (p * (m + h + 1)) : ℝ) / 2 ^ (h + 1)) :=
    ((hT.add summable_half_pow).sub hI).congr fun h => (hterm h).symm
  refine ⟨hW, hI, ?_⟩
  have : ∑' h : ℕ, (ω (p * (m + h + 1)) : ℝ) / 2 ^ (h + 1)
      = ∑' h : ℕ, (ω (m + h + 1) : ℝ) / 2 ^ (h + 1) + 1
        - ∑' h : ℕ, (if p ^ 2 ∣ p * (m + h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1) := by
    rw [tsum_congr hterm, (hT.add summable_half_pow).tsum_sub hI, hT.tsum_add summable_half_pow,
      tsum_half_pow]
  linarith

lemma sign_symmDiff (E : Finset ℕ) (h : ℕ) :
    ((-1 : ℝ)) ^ (symmDiff E {h}).card = - (-1 : ℝ) ^ E.card := by
  by_cases hh : h ∈ E
  · have : symmDiff E {h} = E.erase h := by
      ext a
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨ha, hne⟩ | ⟨rfl, hna⟩)
        · exact ⟨hne, ha⟩
        · exact absurd hh hna
      · rintro ⟨hne, ha⟩
        exact Or.inl ⟨ha, hne⟩
    rw [this]
    have hc : E.card = (E.erase h).card + 1 := (Finset.card_erase_add_one hh).symm
    rw [hc, pow_succ]
    ring
  · have : symmDiff E {h} = insert h E := by
      ext a
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro (⟨ha, _⟩ | ⟨rfl, _⟩)
        · exact Or.inr ha
        · exact Or.inl rfl
      · rintro (rfl | ha)
        · exact Or.inr ⟨rfl, hh⟩
        · exact Or.inl ⟨ha, fun hah => hh (hah ▸ ha)⟩
    rw [this, Finset.card_insert_of_notMem hh, pow_succ]
    ring

/-- The alternating sum over the cube kills every shift that does not depend on one coordinate. -/
lemma cube_cancel (K : ℕ) (f : Finset ℕ → ℝ) (h : ℕ) (hh : h < K)
    (hsym : ∀ E ∈ (Finset.range K).powerset, f (symmDiff E {h}) = f E) :
    ∑ E ∈ (Finset.range K).powerset, (-1 : ℝ) ^ E.card * f E = 0 := by
  refine Finset.sum_involution (fun E _ => symmDiff E {h}) ?_ ?_ ?_ ?_
  · intro E hE
    rw [sign_symmDiff, hsym E hE]
    ring
  · intro E _ _ heq
    have h1 : h ∈ symmDiff E {h} ↔ h ∈ E := by rw [heq]
    simp [Finset.mem_symmDiff] at h1
  · intro E hE
    rw [Finset.mem_powerset] at hE ⊢
    intro a ha
    rcases Finset.mem_symmDiff.mp ha with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact hE ha
    · rw [Finset.mem_singleton] at ha
      exact ha ▸ Finset.mem_range.mpr hh
  · intro E _
    exact symmDiff_symmDiff_cancel_right _ _


/-- The alternating sum of tails over a cube of primes: near shifts and remainder. -/
lemma pointwise (K H : ℕ) (hK : 0 < K) (p m : Finset ℕ → ℕ)
    (hp : ∀ E ∈ (Finset.range K).powerset, (p E).Prime)
    (hsym : ∀ E ∈ (Finset.range K).powerset, ∀ h < K,
      p (symmDiff E {h}) * (m (symmDiff E {h}) + h + 1) = p E * (m E + h + 1)) :
    ∑ E ∈ (Finset.range K).powerset, (-1 : ℝ) ^ E.card *
        ∑' h : ℕ, (ω (m E + h + 1) : ℝ) / 2 ^ (h + 1)
      = ∑ a ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
          (-1 : ℝ) ^ a.1.card / 2 ^ a.2 * (ω (p a.1 * (m a.1 + a.2)) : ℝ)
        + ∑ E ∈ (Finset.range K).powerset, (-1 : ℝ) ^ E.card *
          (∑' h : ℕ, (ω (p E * (m E + (h + (K + H)) + 1)) : ℝ) / 2 ^ (h + (K + H) + 1)
            + ∑' h : ℕ, (if p E ^ 2 ∣ p E * (m E + h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1)) := by
  have hsign : ∑ E ∈ (Finset.range K).powerset, (-1 : ℝ) ^ E.card = 0 := by
    have := Finset.sum_powerset_neg_one_pow_card (α := ℕ) (x := Finset.range K)
    have hne : Finset.range K ≠ ∅ := by
      rw [← Finset.nonempty_iff_ne_empty]; exact Finset.nonempty_range_iff.mpr hK.ne'
    rw [if_neg hne] at this
    have h2 : ((∑ E ∈ (Finset.range K).powerset, (-1 : ℤ) ^ E.card : ℤ) : ℝ) = 0 := by
      rw [this]; simp
    push_cast at h2
    exact h2
  have hE : ∀ E ∈ (Finset.range K).powerset, (-1 : ℝ) ^ E.card *
        ∑' h : ℕ, (ω (m E + h + 1) : ℝ) / 2 ^ (h + 1)
      = (∑ h ∈ Finset.range (K + H), (-1 : ℝ) ^ E.card *
          ((ω (p E * (m E + h + 1)) : ℝ) / 2 ^ (h + 1))
        + (-1 : ℝ) ^ E.card *
          (∑' h : ℕ, (ω (p E * (m E + (h + (K + H)) + 1)) : ℝ) / 2 ^ (h + (K + H) + 1)
            + ∑' h : ℕ, (if p E ^ 2 ∣ p E * (m E + h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1)))
        - (-1 : ℝ) ^ E.card := by
    intro E hE
    obtain ⟨hW, _, hT⟩ := tail_dilate (m := m E) (hp E hE)
    rw [hT, ← hW.sum_add_tsum_nat_add (K + H), ← Finset.mul_sum]
    ring
  rw [Finset.sum_congr rfl hE, Finset.sum_sub_distrib, hsign, sub_zero, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm, Finset.sum_range_add]
  have hzero : ∑ h ∈ Finset.range K, ∑ E ∈ (Finset.range K).powerset, (-1 : ℝ) ^ E.card *
      ((ω (p E * (m E + h + 1)) : ℝ) / 2 ^ (h + 1)) = 0 := by
    refine Finset.sum_eq_zero fun h hh => ?_
    exact cube_cancel K (fun E => (ω (p E * (m E + h + 1)) : ℝ) / 2 ^ (h + 1)) h
      (Finset.mem_range.mp hh) (fun E hE => by
        rw [hsym E hE h (Finset.mem_range.mp hh)])
  rw [hzero, zero_add, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [Finset.sum_Ico_eq_sum_range]
  have hH : K + H + 1 - (K + 1) = H := by omega
  rw [hH]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show m E + (K + i) + 1 = m E + (K + 1 + i) by ring, show K + i + 1 = K + 1 + i by ring]
  ring

lemma vertex_arith (P n : ℕ) (s : ℤ) (hP : 0 < P) (hs : s < n) (hc : (n : ℤ) ≡ s [ZMOD P])
    (h : ℕ) : ((P * ((((n : ℤ) - s) / P).toNat + h + 1) : ℕ) : ℤ)
      = n + ((P : ℤ) * ((h + 1 : ℕ) : ℤ) - s) := by
  have hdvd : (P : ℤ) ∣ (n : ℤ) - s := Int.modEq_iff_dvd.mp hc.symm
  obtain ⟨t, ht⟩ := hdvd
  have hPz : (0 : ℤ) < P := by exact_mod_cast hP
  have htpos : 0 < t := by
    by_contra hneg
    have h1 : t ≤ 0 := not_lt.mp hneg
    have h2 : (P : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hPz.le h1
    linarith
  have hdiv : ((n : ℤ) - s) / P = t := by
    rw [ht]; exact Int.mul_ediv_cancel_left t hPz.ne'
  rw [hdiv]
  push_cast
  rw [Int.toNat_of_nonneg htpos.le]
  linear_combination (-1 : ℤ) * ht

lemma geom_one (K H : ℕ) :
    ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), (2 : ℝ) ^ K / 2 ^ h = 1 - 1 / 2 ^ H := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [show K + (H + 1) + 1 = (K + H + 1) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih,
      show K + H + 1 = K + (H + 1) by ring, pow_add (2 : ℝ) K (H + 1), pow_succ (2 : ℝ) H]
    field_simp
    ring

lemma geom_two (K H : ℕ) :
    ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), (2 : ℝ) ^ K / (2 ^ h) ^ 2
      = (1 - 1 / (2 ^ H) ^ 2) / (3 * 2 ^ K) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [show K + (H + 1) + 1 = (K + H + 1) + 1 by ring, Finset.sum_Ico_succ_top (by omega), ih,
      show K + H + 1 = K + (H + 1) by ring, pow_add (2 : ℝ) K (H + 1), pow_succ (2 : ℝ) H]
    field_simp
    ring

lemma omega_split (k : ℕ) (R y : ℝ) (hRy : R ≤ y) :
    (ω k : ℝ) = ((k.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ R)).card : ℝ)
      + ((k.primeFactors.filter (fun ℓ : ℕ => R < ℓ ∧ (ℓ : ℝ) ≤ y)).card : ℝ)
      + ((k.primeFactors.filter (fun ℓ : ℕ => y < ℓ)).card : ℝ) := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  have h1 := Finset.card_filter_add_card_filter_not (s := k.primeFactors)
    (fun ℓ : ℕ => (ℓ : ℝ) ≤ R)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := k.primeFactors.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ R)) (fun ℓ : ℕ => (ℓ : ℝ) ≤ y)
  have e1 : (k.primeFactors.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ R)).filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ y)
      = k.primeFactors.filter (fun ℓ : ℕ => R < ℓ ∧ (ℓ : ℝ) ≤ y) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun ℓ _ => ?_
    rw [not_le]
  have e2 : (k.primeFactors.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ R)).filter
      (fun ℓ : ℕ => ¬ (ℓ : ℝ) ≤ y) = k.primeFactors.filter (fun ℓ : ℕ => y < ℓ) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun ℓ _ => ?_
    rw [not_le, not_le]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_le_of_lt hRy h, h⟩⟩
  rw [e1, e2] at h2
  rw [← h1, ← h2]
  push_cast
  ring


lemma sign_sum (K : ℕ) (hK : 0 < K) :
    ∑ E ∈ (Finset.range K).powerset, (-1 : ℝ) ^ E.card = 0 := by
  have := Finset.sum_powerset_neg_one_pow_card (α := ℕ) (x := Finset.range K)
  have hne : Finset.range K ≠ ∅ := by
    rw [← Finset.nonempty_iff_ne_empty]; exact Finset.nonempty_range_iff.mpr hK.ne'
  rw [if_neg hne] at this
  have h2 : ((∑ E ∈ (Finset.range K).powerset, (-1 : ℤ) ^ E.card : ℤ) : ℝ) = 0 := by
    rw [this]; simp
  push_cast at h2
  exact h2

lemma ind_div_nonneg (P : Prop) [Decidable P] (h : ℕ) :
    (0 : ℝ) ≤ (if P then (1 : ℝ) else 0) / 2 ^ (h + 1) := by
  split_ifs <;> positivity

/-- The combinatorial core: for a fixed cube of primes and a fixed finite set of integers,
the three analytic inputs give weights, an integer combination of tails and a large good set. -/
lemma core (q K H : ℕ) (N : Finset ℕ) (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ)
    (r : Finset ℕ → ℕ → ℤ) (y R η : ℝ) (S : Finset (Finset ℕ × ℕ))
    (hS : S = (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1))
    (hr : ∀ E h, r E h = (p E : ℤ) * (h : ℤ) - s E)
    (hq : 0 < q) (hK : 0 < K) (hRy : R ≤ y) (hKη : 1 / 2 ^ K ≤ η)
    (hp : ∀ E ∈ (Finset.range K).powerset, (p E).Prime)
    (hsym : ∀ E ∈ (Finset.range K).powerset, ∀ k < K,
      r (symmDiff E {k}) (k + 1) = r E (k + 1))
    (hinj : Set.InjOn (fun a : Finset ℕ × ℕ => r a.1 a.2) (S : Set (Finset ℕ × ℕ)))
    (hcong : ∀ n ∈ N, ∀ E ∈ (Finset.range K).powerset, (n : ℤ) ≡ s E [ZMOD p E] ∧ s E < n)
    (h1 : ∃ A : Finset ℕ, A.Nonempty ∧ A ⊆ N ∧ (N.card : ℝ) ≤ 10 * A.card ∧
      ∀ n ∈ A, ∀ z : ℤ, 1 / 10 ≤ |(q : ℝ) * (∑ a ∈ S, (-1) ^ a.1.card / 2 ^ a.2 *
          ((((n : ℤ) + r a.1 a.2).natAbs.primeFactors.filter
            (fun ℓ : ℕ => (ℓ : ℝ) ≤ R)).card : ℝ)) - z|)
    (h2 : ∑ n ∈ N, (∑ a ∈ S, (-1) ^ a.1.card / 2 ^ a.2 *
          ((((n : ℤ) + r a.1 a.2).natAbs.primeFactors.filter
            (fun ℓ : ℕ => R < ℓ ∧ (ℓ : ℝ) ≤ y)).card : ℝ)) ^ 2
      ≤ 1 / (64000 * (q : ℝ) ^ 2) * N.card)
    (h3 : ∑ n ∈ N, ∑ E ∈ (Finset.range K).powerset, ∑' h : ℕ,
        ((ω ((n : ℤ) + r E (h + K + H + 1)).natAbs : ℝ) / 2 ^ (h + K + H + 1)
          + (if (p E : ℤ) ^ 2 ∣ (n : ℤ) + r E (h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1))
      ≤ 1 / (1600 * (q : ℝ)) * N.card) :
    ∃ (w : ℤ → ℝ) (Z : ℕ → ℝ),
      ∑ ρ ∈ S.image (fun a : Finset ℕ × ℕ => r a.1 a.2), w ρ = 0 ∧
      ∑ ρ ∈ S.image (fun a : Finset ℕ × ℕ => r a.1 a.2), |w ρ| ≤ 1 ∧
      ∑ ρ ∈ S.image (fun a : Finset ℕ × ℕ => r a.1 a.2), w ρ ^ 2 ≤ η ∧
      (∀ n : ℕ, ∃ (M : Finset ℕ) (a : ℕ → ℤ), Z n = ∑ m ∈ M, (a m : ℝ) *
        ∑' h : ℕ, (ω (m + h + 1) : ℝ) / 2 ^ (h + 1)) ∧
      ∃ A : Finset ℕ, A.Nonempty ∧ A ⊆ N ∧ 1 / 20 * (N.card : ℝ) ≤ A.card ∧
        ∀ n ∈ A, ∀ z : ℤ, 1 / 20 ≤ |(q : ℝ) * (Z n -
          ∑ ρ ∈ S.image (fun a : Finset ℕ × ℕ => r a.1 a.2), w ρ *
          ((((n : ℤ) + ρ).natAbs.primeFactors.filter (fun ℓ : ℕ => y < ℓ)).card : ℝ)) - z| := by
  classical
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hfinj : ∀ a ∈ S, ∀ b ∈ S, r a.1 a.2 = r b.1 b.2 → a = b := fun a ha b hb h =>
    hinj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h
  obtain ⟨wt, hwt⟩ : ∃ wt : Finset ℕ × ℕ → ℝ, ∀ a, wt a = (-1) ^ a.1.card / 2 ^ a.2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w : ℤ → ℝ, ∀ ρ, w ρ = ∑ a ∈ S.filter (fun a => r a.1 a.2 = ρ), wt a :=
    ⟨_, fun _ => rfl⟩
  have hw : ∀ a ∈ S, w (r a.1 a.2) = wt a := by
    intro a ha
    have hfil : S.filter (fun a' => r a'.1 a'.2 = r a.1 a.2) = {a} := by
      ext a'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hfinj a' h.1 a ha h.2, fun h => by rw [h]; exact ⟨ha, rfl⟩⟩
    rw [hwdef, hfil, Finset.sum_singleton]
  have himg : ∀ G : ℤ → ℝ, ∑ ρ ∈ S.image (fun a : Finset ℕ × ℕ => r a.1 a.2), G ρ
      = ∑ a ∈ S, G (r a.1 a.2) := fun G => Finset.sum_image hinj
  have hsign := sign_sum K hK
  have hcardC : (((Finset.range K).powerset.card : ℕ) : ℝ) = 2 ^ K := by
    rw [Finset.card_powerset, Finset.card_range]
    push_cast
    rfl
  have habs : ∀ a, |wt a| = 1 / 2 ^ a.2 := by
    intro a
    rw [hwt, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  have hsum0 : ∑ a ∈ S, wt a = 0 := by
    rw [hS, Finset.sum_product]
    have : ∀ E ∈ (Finset.range K).powerset, ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), wt (E, h)
        = (-1 : ℝ) ^ E.card * ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), 1 / (2 : ℝ) ^ h := by
      intro E _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hwt]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hsign, zero_mul]
  have hsum1 : ∑ a ∈ S, |wt a| ≤ 1 := by
    rw [hS, Finset.sum_product]
    have : ∀ E ∈ (Finset.range K).powerset, ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), |wt (E, h)|
        = ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), 1 / (2 : ℝ) ^ h := by
      intro E _
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [habs]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcardC, Finset.mul_sum]
    have e : ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), (2 : ℝ) ^ K * (1 / 2 ^ h)
        = ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), (2 : ℝ) ^ K / 2 ^ h :=
      Finset.sum_congr rfl fun h _ => by ring
    rw [e, geom_one]
    have : (0 : ℝ) < 1 / 2 ^ H := by positivity
    linarith
  have hsum2 : ∑ a ∈ S, wt a ^ 2 ≤ η := by
    rw [hS, Finset.sum_product]
    have : ∀ E ∈ (Finset.range K).powerset, ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), wt (E, h) ^ 2
        = ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), 1 / ((2 : ℝ) ^ h) ^ 2 := by
      intro E _
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← sq_abs, habs, div_pow, one_pow]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcardC, Finset.mul_sum]
    have e : ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), (2 : ℝ) ^ K * (1 / (2 ^ h) ^ 2)
        = ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), (2 : ℝ) ^ K / (2 ^ h) ^ 2 :=
      Finset.sum_congr rfl fun h _ => by ring
    rw [e, geom_two]
    refine le_trans ?_ hKη
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1' : (0 : ℝ) < 1 / (2 ^ H) ^ 2 := by positivity
    have h2' : (0 : ℝ) < 2 ^ K := by positivity
    nlinarith
  -- the integer combination of tails
  obtain ⟨mE, hmE⟩ : ∃ mE : ℕ → Finset ℕ → ℕ,
      ∀ n E, mE n E = (((n : ℤ) - s E) / (p E : ℤ)).toNat := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℝ, ∀ n, Z n = ∑ E ∈ (Finset.range K).powerset, (-1 : ℝ) ^ E.card *
      ∑' h : ℕ, (ω (mE n E + h + 1) : ℝ) / 2 ^ (h + 1) := ⟨_, fun _ => rfl⟩
  have hZint : ∀ n : ℕ, ∃ (M : Finset ℕ) (a : ℕ → ℤ), Z n = ∑ m ∈ M, (a m : ℝ) *
      ∑' h : ℕ, (ω (m + h + 1) : ℝ) / 2 ^ (h + 1) := by
    intro n
    refine ⟨(Finset.range K).powerset.image (mE n), fun k =>
      ∑ E ∈ (Finset.range K).powerset.filter (fun E => mE n E = k), (-1 : ℤ) ^ E.card, ?_⟩
    rw [hZ, ← Finset.sum_fiberwise_of_maps_to (g := mE n)
      (t := (Finset.range K).powerset.image (mE n)) (fun E hE => Finset.mem_image_of_mem _ hE)]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [(Finset.mem_filter.mp hE).2]
  have hN : ∀ n ∈ N, ∀ E ∈ (Finset.range K).powerset, ∀ h : ℕ,
      ((p E * (mE n E + h + 1) : ℕ) : ℤ) = (n : ℤ) + r E (h + 1) := by
    intro n hn E hE h
    obtain ⟨hc, hlt⟩ := hcong n hn E hE
    rw [hmE, hr]
    exact vertex_arith (p E) n (s E) (hp E hE).pos hlt hc h
  have hsymN : ∀ n ∈ N, ∀ E ∈ (Finset.range K).powerset, ∀ h < K,
      p (symmDiff E {h}) * (mE n (symmDiff E {h}) + h + 1) = p E * (mE n E + h + 1) := by
    intro n hn E hE h hh
    have hE' : symmDiff E {h} ∈ (Finset.range K).powerset := by
      rw [Finset.mem_powerset] at hE ⊢
      intro a ha
      rcases Finset.mem_symmDiff.mp ha with ⟨ha, _⟩ | ⟨ha, _⟩
      · exact hE ha
      · rw [Finset.mem_singleton] at ha
        exact ha ▸ Finset.mem_range.mpr hh
    have e1 := hN n hn _ hE' h
    have e2 := hN n hn E hE h
    rw [hsym E hE h hh, ← e2] at e1
    exact_mod_cast e1
  -- the three pieces
  obtain ⟨A1, hA1⟩ : ∃ A1 : ℕ → ℝ, ∀ n, A1 n = ∑ a ∈ S, (-1) ^ a.1.card / 2 ^ a.2 *
      ((((n : ℤ) + r a.1 a.2).natAbs.primeFactors.filter
        (fun ℓ : ℕ => (ℓ : ℝ) ≤ R)).card : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : ℕ → ℝ, ∀ n, A2 n = ∑ a ∈ S, (-1) ^ a.1.card / 2 ^ a.2 *
      ((((n : ℤ) + r a.1 a.2).natAbs.primeFactors.filter
        (fun ℓ : ℕ => R < ℓ ∧ (ℓ : ℝ) ≤ y)).card : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A3 : ℕ → ℝ, ∀ n, A3 n = ∑ E ∈ (Finset.range K).powerset,
      (-1 : ℝ) ^ E.card *
      (∑' h : ℕ, (ω (p E * (mE n E + (h + (K + H)) + 1)) : ℝ) / 2 ^ (h + (K + H) + 1)
        + ∑' h : ℕ, (if p E ^ 2 ∣ p E * (mE n E + h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T3 : ℕ → ℝ, ∀ n, T3 n = ∑ E ∈ (Finset.range K).powerset, ∑' h : ℕ,
      ((ω ((n : ℤ) + r E (h + K + H + 1)).natAbs : ℝ) / 2 ^ (h + K + H + 1)
        + (if (p E : ℤ) ^ 2 ∣ (n : ℤ) + r E (h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1)) :=
    ⟨_, fun _ => rfl⟩
  have hid : ∀ n ∈ N, Z n - ∑ ρ ∈ S.image (fun a : Finset ℕ × ℕ => r a.1 a.2), w ρ *
      ((((n : ℤ) + ρ).natAbs.primeFactors.filter (fun ℓ : ℕ => y < ℓ)).card : ℝ)
      = A1 n + A2 n + A3 n := by
    intro n hn
    rw [hZ, pointwise K H hK p (mE n) hp (hsymN n hn), ← hS,
      himg (fun ρ => w ρ * ((((n : ℤ) + ρ).natAbs.primeFactors.filter
        (fun ℓ : ℕ => y < ℓ)).card : ℝ))]
    have hnear : ∑ a ∈ S, (-1 : ℝ) ^ a.1.card / 2 ^ a.2 * (ω (p a.1 * (mE n a.1 + a.2)) : ℝ)
        = A1 n + A2 n + ∑ a ∈ S, w (r a.1 a.2) *
          ((((n : ℤ) + r a.1 a.2).natAbs.primeFactors.filter (fun ℓ : ℕ => y < ℓ)).card : ℝ) := by
      rw [hA1, hA2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := ha
      rw [hS] at ha'
      obtain ⟨haE, hah⟩ := Finset.mem_product.mp ha'
      have hpos : 1 ≤ a.2 := by
        have := (Finset.mem_Ico.mp hah).1
        omega
      have hnat : p a.1 * (mE n a.1 + a.2) = ((n : ℤ) + r a.1 a.2).natAbs := by
        have e := hN n hn a.1 haE (a.2 - 1)
        rw [show a.2 - 1 + 1 = a.2 by omega,
          show mE n a.1 + (a.2 - 1) + 1 = mE n a.1 + a.2 by omega] at e
        rw [← e, Int.natAbs_natCast]
      rw [hnat, omega_split _ R y hRy, hw a ha, hwt]
      ring
    rw [hnear, hA3]
    ring
  have hA3le : ∀ n ∈ N, |A3 n| ≤ T3 n := by
    intro n hn
    rw [hA3, hT3]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun E hE => ?_)
    obtain ⟨hW, hI, _⟩ := tail_dilate (m := mE n E) (hp E hE)
    have hWs := (summable_nat_add_iff (K + H)).mpr hW
    have hterm : ∀ h : ℕ, ((ω ((n : ℤ) + r E (h + K + H + 1)).natAbs : ℝ) / 2 ^ (h + K + H + 1)
          + (if (p E : ℤ) ^ 2 ∣ (n : ℤ) + r E (h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1))
        = (ω (p E * (mE n E + (h + (K + H)) + 1)) : ℝ) / 2 ^ (h + (K + H) + 1)
          + (if p E ^ 2 ∣ p E * (mE n E + h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1) := by
      intro h
      have e1 := hN n hn E hE (h + (K + H))
      have e2 := hN n hn E hE h
      have hd : ((p E : ℤ) ^ 2 ∣ ((p E * (mE n E + h + 1) : ℕ) : ℤ))
          ↔ p E ^ 2 ∣ p E * (mE n E + h + 1) := by
        rw [← Int.natCast_dvd_natCast]
        push_cast
        rfl
      rw [show h + K + H + 1 = h + (K + H) + 1 by ring, ← e1, ← e2, Int.natAbs_natCast]
      simp only [hd]
    rw [tsum_congr hterm, hWs.tsum_add hI, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact le_of_eq (abs_of_nonneg (add_nonneg (tsum_nonneg fun _ => by positivity)
      (tsum_nonneg fun h => ind_div_nonneg _ h)))
  -- Markov bounds for the two small pieces
  obtain ⟨A, hAne, hAN, hAcard, hAfar⟩ := h1
  have hNpos : (0 : ℝ) < N.card := by
    exact_mod_cast Finset.card_pos.mpr (hAne.mono hAN)
  obtain ⟨B2, hB2⟩ : ∃ B2 : Finset ℕ, B2 = N.filter (fun n => 1 / (40 * (q : ℝ)) ≤ |A2 n|) :=
    ⟨_, rfl⟩
  obtain ⟨B3, hB3⟩ : ∃ B3 : Finset ℕ, B3 = N.filter (fun n => 1 / (40 * (q : ℝ)) ≤ |A3 n|) :=
    ⟨_, rfl⟩
  have hB2sub : B2 ⊆ N := hB2 ▸ Finset.filter_subset _ _
  have hB3sub : B3 ⊆ N := hB3 ▸ Finset.filter_subset _ _
  have hu : (0 : ℝ) < 1 / (q : ℝ) := by positivity
  have hB2card : (B2.card : ℝ) ≤ N.card / 40 := by
    have h2' : ∑ n ∈ N, A2 n ^ 2 ≤ 1 / (64000 * (q : ℝ) ^ 2) * N.card := by
      simp only [hA2]
      exact h2
    have hlow : (B2.card : ℝ) * (1 / (40 * (q : ℝ))) ^ 2 ≤ ∑ n ∈ N, A2 n ^ 2 := by
      calc (B2.card : ℝ) * (1 / (40 * (q : ℝ))) ^ 2
          = ∑ _n ∈ B2, (1 / (40 * (q : ℝ))) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ B2, A2 n ^ 2 := Finset.sum_le_sum fun n hn => by
            rw [hB2] at hn
            have := (Finset.mem_filter.mp hn).2
            rw [← sq_abs (A2 n)]
            exact pow_le_pow_left₀ (by positivity) this 2
        _ ≤ ∑ n ∈ N, A2 n ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hB2sub (fun _ _ _ => sq_nonneg _)
    have h := hlow.trans h2'
    have e1 : (1 / (40 * (q : ℝ))) ^ 2 = (1 / (q : ℝ)) ^ 2 * (1 / 1600) := by
      field_simp
      ring
    have e2 : 1 / (64000 * (q : ℝ) ^ 2) = (1 / (q : ℝ)) ^ 2 * (1 / 64000) := by
      field_simp
    rw [e1, e2] at h
    have hu2 : (0 : ℝ) < (1 / (q : ℝ)) ^ 2 := by positivity
    have h' : (1 / (q : ℝ)) ^ 2 * ((B2.card : ℝ) / 1600)
        ≤ (1 / (q : ℝ)) ^ 2 * ((N.card : ℝ) / 64000) := by
      calc (1 / (q : ℝ)) ^ 2 * ((B2.card : ℝ) / 1600)
          = (B2.card : ℝ) * ((1 / (q : ℝ)) ^ 2 * (1 / 1600)) := by ring
        _ ≤ (1 / (q : ℝ)) ^ 2 * (1 / 64000) * N.card := h
        _ = (1 / (q : ℝ)) ^ 2 * ((N.card : ℝ) / 64000) := by ring
    have := le_of_mul_le_mul_left h' hu2
    linarith
  have hB3card : (B3.card : ℝ) ≤ N.card / 40 := by
    have h3' : ∑ n ∈ N, T3 n ≤ 1 / (1600 * (q : ℝ)) * N.card := by
      simp only [hT3]
      exact h3
    have hlow : (B3.card : ℝ) * (1 / (40 * (q : ℝ))) ≤ ∑ n ∈ N, T3 n := by
      calc (B3.card : ℝ) * (1 / (40 * (q : ℝ)))
          = ∑ _n ∈ B3, (1 / (40 * (q : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ B3, T3 n := Finset.sum_le_sum fun n hn => by
            have hnN := hB3sub hn
            rw [hB3] at hn
            exact ((Finset.mem_filter.mp hn).2).trans (hA3le n hnN)
        _ ≤ ∑ n ∈ N, T3 n := Finset.sum_le_sum_of_subset_of_nonneg hB3sub
            (fun n hn _ => (abs_nonneg _).trans (hA3le n hn))
    have h := hlow.trans h3'
    have e1 : 1 / (40 * (q : ℝ)) = 1 / (q : ℝ) * (1 / 40) := by
      field_simp
    have e2 : 1 / (1600 * (q : ℝ)) = 1 / (q : ℝ) * (1 / 1600) := by
      field_simp
    rw [e1, e2] at h
    have h' : 1 / (q : ℝ) * ((B3.card : ℝ) / 40) ≤ 1 / (q : ℝ) * ((N.card : ℝ) / 1600) := by
      calc 1 / (q : ℝ) * ((B3.card : ℝ) / 40)
          = (B3.card : ℝ) * (1 / (q : ℝ) * (1 / 40)) := by ring
        _ ≤ 1 / (q : ℝ) * (1 / 1600) * N.card := h
        _ = 1 / (q : ℝ) * ((N.card : ℝ) / 1600) := by ring
    have := le_of_mul_le_mul_left h' hu
    linarith
  have hcard : 1 / 20 * (N.card : ℝ) ≤ ((A \ (B2 ∪ B3)).card : ℝ) := by
    have c1 : (A.card : ℝ) ≤ ((A \ (B2 ∪ B3)).card : ℝ) + ((B2 ∪ B3).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_sdiff_add_card
    have c2 : (((B2 ∪ B3).card : ℕ) : ℝ) ≤ (B2.card : ℝ) + B3.card := by
      exact_mod_cast Finset.card_union_le B2 B3
    linarith
  refine ⟨w, Z, ?_, ?_, ?_, hZint, A \ (B2 ∪ B3), ?_, ?_, hcard, ?_⟩
  · rw [himg, Finset.sum_congr rfl hw]
    exact hsum0
  · rw [himg (fun ρ => |w ρ|), Finset.sum_congr rfl (fun a ha => by rw [hw a ha])]
    exact hsum1
  · rw [himg (fun ρ => w ρ ^ 2), Finset.sum_congr rfl (fun a ha => by rw [hw a ha])]
    exact hsum2
  · refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < ((A \ (B2 ∪ B3)).card : ℝ) := lt_of_lt_of_le (by positivity) hcard
    exact_mod_cast this
  · exact Finset.sdiff_subset.trans hAN
  · intro n hn z
    obtain ⟨hnA, hnB⟩ := Finset.mem_sdiff.mp hn
    have hnN := hAN hnA
    have hn2 : |A2 n| < 1 / (40 * (q : ℝ)) := by
      by_contra hcon
      exact hnB (Finset.mem_union_left _ (hB2 ▸ Finset.mem_filter.mpr ⟨hnN, not_lt.mp hcon⟩))
    have hn3 : |A3 n| < 1 / (40 * (q : ℝ)) := by
      by_contra hcon
      exact hnB (Finset.mem_union_right _ (hB3 ▸ Finset.mem_filter.mpr ⟨hnN, not_lt.mp hcon⟩))
    have hfar := hAfar n hnA z
    rw [← hA1] at hfar
    rw [hid n hnN]
    have hq2 : (q : ℝ) * |A2 n| < 1 / 40 := by
      have := mul_lt_mul_of_pos_left hn2 hqR
      have e : (q : ℝ) * (1 / (40 * (q : ℝ))) = 1 / 40 := by
        field_simp
      linarith
    have hq3 : (q : ℝ) * |A3 n| < 1 / 40 := by
      have := mul_lt_mul_of_pos_left hn3 hqR
      have e : (q : ℝ) * (1 / (40 * (q : ℝ))) = 1 / 40 := by
        field_simp
      linarith
    have htri : |(q : ℝ) * A1 n - z| ≤ |(q : ℝ) * (A1 n + A2 n + A3 n) - z|
        + (q : ℝ) * |A2 n| + (q : ℝ) * |A3 n| := by
      calc |(q : ℝ) * A1 n - z|
          = |((q : ℝ) * (A1 n + A2 n + A3 n) - z) + (-((q : ℝ) * A2 n)) + (-((q : ℝ) * A3 n))| := by
            congr 1
            ring
        _ ≤ |(q : ℝ) * (A1 n + A2 n + A3 n) - z| + |(-((q : ℝ) * A2 n))|
            + |(-((q : ℝ) * A3 n))| := abs_add_three _ _ _
        _ = _ := by rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos hqR]
    linarith


lemma four_exp_sqrt_le (x : ℕ) (hx : 16 ≤ x) :
    4 * Real.exp (Real.sqrt (Real.log (Real.log x))) ≤ x := by
  have hx16 : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hu2 : 2 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [e]
    nlinarith
  have hlog : Real.log (Real.log x) ≤ Real.log x - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hsqrt : Real.sqrt (Real.log (Real.log x)) ≤ Real.log x / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (Real.log x - 2)]
  have ht : Real.exp (Real.log x / 2) * Real.exp (Real.log x / 2) = x := by
    rw [← Real.exp_add, show Real.log x / 2 + Real.log x / 2 = Real.log x by ring]
    exact Real.exp_log hx0
  have hle : Real.exp (Real.sqrt (Real.log (Real.log x))) ≤ Real.exp (Real.log x / 2) :=
    Real.exp_le_exp.mpr hsqrt
  have htpos := Real.exp_pos (Real.log x / 2)
  have ht4 : 4 ≤ Real.exp (Real.log x / 2) := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith
  nlinarith

lemma small_rpow_le (x : ℕ) (hx : ⌈Real.exp (Real.exp 15)⌉₊ ≤ x) :
    (x : ℝ) ^ (1 / Real.log (Real.log x) ^ 2) ≤ (x : ℝ) ^ (1 / 200 : ℝ) := by
  have hxr : Real.exp (Real.exp 15) ≤ x :=
    (Nat.le_ceil _).trans (by exact_mod_cast hx)
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxr
  have h1 : Real.exp 15 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxr
  have h2 : 15 ≤ Real.log (Real.log x) :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).mpr h1
  have hx1 : (1 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ Real.exp (Real.exp 15) := Real.one_le_exp (Real.exp_pos _).le
    linarith
  refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos69_erdos_69_R1.H1 := by
  intro k1 k2 k3 k4 q hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨1 / 20, by norm_num, fun η hη => ?_⟩
  obtain ⟨X1, hX1⟩ := k1 (min η (1 / 2)) (lt_min hη (by norm_num))
  obtain ⟨X2, hX2⟩ := k2 q hq
  obtain ⟨X3, hX3⟩ := k3 (1 / (64000 * (q : ℝ) ^ 2)) (by positivity)
  obtain ⟨X4, hX4⟩ := k4 (1 / (1600 * (q : ℝ))) (by positivity)
  refine ⟨max (max X1 X2) (max (max X3 X4) (max 16 ⌈Real.exp (Real.exp 15)⌉₊)),
    fun x hx y hy1 hy2 => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : X3 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx4 : X4 ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx16 : 16 ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  have hxE : ⌈Real.exp (Real.exp 15)⌉₊ ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hx
  obtain ⟨K, H, Q, b, p, s, hdata⟩ := hX1 x hx1
  dsimp only at hdata
  obtain ⟨hKe, hHe, hE, hpinj, hW, hQ, hWb, hKη, hQB, hsB, hrB⟩ := hdata
  have h2 := hX2 x hx2 K H Q b p s
  have h3 := hX3 x hx3 y hy2 K H Q b p s
  have h4 := hX4 x hx4 K H Q b p s
  dsimp only at h2 h3 h4
  have h2' := h2 hKe hHe hE hpinj hW hQ hWb
  have h3' := h3 hKe hHe hE hpinj hW hQ hWb
  have h4' := h4 hKe hHe hE hpinj hW hQ hWb
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h] at hKη
      have := hKη.trans (min_le_right _ _)
      norm_num at this
    · exact h
  have hB4 := four_exp_sqrt_le x hx16
  have hx16R : (16 : ℝ) ≤ x := by exact_mod_cast hx16
  have hRy : (x : ℝ) ^ (1 / Real.log (Real.log x) ^ 2) ≤ y := (small_rpow_le x hxE).trans hy1
  have hpQ : ∀ E ∈ (Finset.range K).powerset, p E ∣ Q := by
    intro E hE'
    rw [hQ]
    exact (Finset.dvd_prod_of_mem p hE').mul_right _
  have hQpos : 0 < Q := by
    rw [hQ]
    exact Nat.mul_pos (Finset.prod_pos fun E hE' => (hE E hE').1.pos)
      (Finset.prod_pos fun ℓ hℓ =>
        pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hℓ).1) _)
  have hcong : ∀ n ∈ (Finset.Icc (x / 2) x).filter (fun n => n % Q = b % Q),
      ∀ E ∈ (Finset.range K).powerset, (n : ℤ) ≡ s E [ZMOD p E] ∧ s E < n := by
    intro n hn E hE'
    obtain ⟨hnI, hnQ⟩ := Finset.mem_filter.mp hn
    constructor
    · have hnb : (n : ℤ) ≡ b [ZMOD Q] := Int.natCast_modEq_iff.mpr hnQ
      exact (hnb.of_dvd (Int.natCast_dvd_natCast.mpr (hpQ E hE'))).trans (hE E hE').2.2.2.2.1
    · have hsE := hsB E hE'
      have hn2 : x ≤ 2 * n + 1 := by
        have := (Finset.mem_Icc.mp hnI).1
        omega
      have hn2R : (x : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hn2
      have hlt : (s E : ℝ) < n := by
        have := le_abs_self (s E : ℝ)
        have hpos := Real.exp_pos (Real.sqrt (Real.log (Real.log x)))
        linarith
      exact_mod_cast hlt
  have hinj : Set.InjOn (fun a : Finset ℕ × ℕ => (p a.1 : ℤ) * (a.2 : ℤ) - s a.1)
      (((Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1) :
        Finset (Finset ℕ × ℕ)) : Set (Finset ℕ × ℕ)) := by
    intro a ha c hc hac
    by_contra hne
    have hmem : (a, c) ∈ ((Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1)).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_coe.mp ha, Finset.mem_coe.mp hc, hne⟩
    have := Finset.prod_ne_zero_iff.mp hW (a, c) hmem
    apply this
    rw [Int.natAbs_eq_zero]
    exact sub_eq_zero.mpr hac
  obtain ⟨w, Z, hw0, hw1, hw2, hZ, A, hAne, hAN, hAc, hAfar⟩ :=
    core q K H ((Finset.Icc (x / 2) x).filter (fun n => n % Q = b % Q)) p s
      (fun E h => (p E : ℤ) * (h : ℤ) - s E) y ((x : ℝ) ^ (1 / Real.log (Real.log x) ^ 2)) η
      ((Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1)) rfl (fun _ _ => rfl)
      hq hK hRy (hKη.trans (min_le_left _ _)) (fun E hE' => (hE E hE').1)
      (fun E hE' => (hE E hE').2.2.2.2.2) hinj hcong h2' h3' h4'
  refine ⟨Q, b, ((Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1)).image
    (fun a : Finset ℕ × ℕ => (p a.1 : ℤ) * (a.2 : ℤ) - s a.1), w, Z, hQpos, hQB, ?_,
    hw0, hw1, hw2, hZ, A, hAne, hAN, hAc, hAfar⟩
  intro ρ hρ
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hρ
  exact hrB a ha


end OMA.R_Erdos69_erdos_69_R1_H1_R1

namespace Child1

/- Credit: @marcusbuffett. Separate the Hilbert cube construction in the primes
from the numerical size estimates. The simultaneous congruences are solved here. -/

namespace OMA.R_Erdos69_erdos_69_R1_H1_R1_H1_R1
open Finset Filter

/-- The prime Hilbert cube at its own scale, with no collisions at the near shifts. -/
def H1 : Prop :=
  ∀ᶠ l : ℝ in atTop,
    let K := ⌊2 * Real.log l / Real.log 2⌋₊
    let H := ⌊l^2⌋₊
    ∃ (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ),
    (∀ E ∈ (range K).powerset, (p E).Prime ∧ Real.exp (l^3) ≤ 8*p E ∧
      (p E:ℝ) ≤ Real.exp (l^3) ∧ |s E| ≤ 8*(K:ℤ)^2*p E ∧
      ∀ k < K, (p (symmDiff E {k}):ℤ) * ((k+1:ℕ):ℤ) - s (symmDiff E {k}) = (p E:ℤ) * ((k+1:ℕ):ℤ) - s E) ∧
    Set.InjOn p ((range K).powerset) ∧ (∏ a ∈ ((range K).powerset ×ˢ Ico (K+1) (K+H+1)).offDiag, (((p a.1.1:ℤ)*(a.1.2:ℤ)-s a.1.1)-((p a.2.1:ℤ)*(a.2.2:ℤ)-s a.2.1)).natAbs) ≠ 0

/-- The products of prime powers and pairwise differences fit below the outer
scale, using only individual upper bounds. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    let l := Real.log (Real.log (Real.log x))
    let B := Real.exp (Real.sqrt (Real.log (Real.log x)))
    let K := ⌊2 * Real.log l / Real.log 2⌋₊
    let H := ⌊l^2⌋₊
    let C := (range K).powerset
    ∀ (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ),
      (∀ E ∈ C, (p E:ℝ) ≤ Real.exp (l^3) ∧ |s E| ≤ 8*(K:ℤ)^2*p E) →
      let W := (∏ a ∈ ((range K).powerset ×ˢ Ico (K+1) (K+H+1)).offDiag, (((p a.1.1:ℤ)*(a.1.2:ℤ)-s a.1.1)-((p a.2.1:ℤ)*(a.2.2:ℤ)-s a.2.1)).natAbs)
      W ≠ 0 → 1/2^K ≤ η ∧
      (((∏ E ∈ C, p E) * (∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ) : ℕ):ℝ) ≤ B ∧
      (∀ E ∈ C, |(s E:ℝ)| ≤ B) ∧
      ∀ a ∈ ((range K).powerset ×ˢ Ico (K+1) (K+H+1)), |(((p a.1:ℤ)*(a.2:ℤ)-s a.1:ℤ):ℝ)| ≤ B

lemma progression (C : Finset (Finset ℕ)) (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ)
    (hprime : ∀ E ∈ C, (p E).Prime) (hinj : Set.InjOn p C) (W : ℕ) :
    ∃ b : ℕ, (∀ E ∈ C, (b:ℤ) ≡ s E [ZMOD p E]) ∧ (∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ) ∣ b := by
  classical
  let v (E : Finset ℕ) := ((s E : ℤ) : ZMod (p E)).val
  let cr := Nat.chineseRemainderOfFinset v p C (fun E hE => (hprime E hE).ne_zero)
    (fun E hE F hF hne => (Nat.coprime_primes (hprime E hE) (hprime F hF)).mpr
      (fun he => hne (hinj hE hF he)))
  let P := ∏ E ∈ C, p E
  let D := (∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ)
  have hc : P.Coprime D := by
    apply Nat.coprime_prod_left_iff.mpr
    intro E hE
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hW,hn⟩ := mem_sdiff.mp hq
    apply Nat.Coprime.pow_right
    apply (Nat.coprime_primes (hprime E hE) (Nat.prime_of_mem_primeFactors hW)).mpr
    intro he
    exact hn (mem_image.mpr ⟨E,hE,he⟩)
  let out := Nat.chineseRemainder hc cr.val 0
  refine ⟨out.val,?_,Nat.modEq_zero_iff_dvd.mp out.prop.2⟩
  intro E hE
  have he := (out.prop.1.of_dvd (dvd_prod_of_mem p hE)).trans (cr.prop E hE)
  letI : NeZero (p E) := ⟨(hprime E hE).ne_zero⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  rw [Int.cast_natCast]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr he).trans (ZMod.natCast_zmod_val _)

theorem main : H1 → H2 → OMA.R_Erdos69_erdos_69_R1_H1_R1.H1 := by
  intro cubes small η hη
  have hscale : Tendsto (fun x : ℕ => Real.log (Real.log (Real.log x))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))))
  apply eventually_atTop.mp
  filter_upwards [hscale.eventually cubes,small η hη] with x hcube hsmall
  let l := Real.log (Real.log (Real.log x))
  let K := ⌊2 * Real.log l / Real.log 2⌋₊
  let H := ⌊l^2⌋₊
  obtain ⟨p,s,hs,hi,hW⟩ := hcube
  obtain ⟨b,hb,hd⟩ := progression ((range K).powerset) p s (fun E he => (hs E he).1) hi
    ((∏ a ∈ ((range K).powerset ×ˢ Ico (K+1) (K+H+1)).offDiag, (((p a.1.1:ℤ)*(a.1.2:ℤ)-s a.1.1)-((p a.2.1:ℤ)*(a.2.2:ℤ)-s a.2.1)).natAbs))
  obtain ⟨hl,hQ,hS,hR⟩ := hsmall p s (fun E he => ⟨(hs E he).2.2.1,(hs E he).2.2.2.1⟩) hW
  refine ⟨K,H,_,b,p,s,rfl,rfl,?_,hi,hW,rfl,hd,hl,hQ,hS,hR⟩
  intro E he
  obtain ⟨hp,hlo,hup,habs,hflip⟩ := hs E he
  exact ⟨hp,hlo,hup,habs,hb E he,hflip⟩

end OMA.R_Erdos69_erdos_69_R1_H1_R1_H1_R1

section

/- Credit: @marcusbuffett. A positive-density intersection argument constructs a prime Hilbert cube with bounded-coefficient independent directions and basepoint. Chebyshev estimates supply enough primes. -/

namespace PrimeCube69
open Finset Filter
open scoped Classical Topology

private def intersectShift (A : Finset ℕ) (d : ℕ) := A.filter fun b => b+d ∈ A

private lemma pair_count {A : Finset ℕ} {N : ℕ} (bound : ∀ a ∈ A, a ≤ N) :
    A.card^2 ≤ 2*∑ d ∈ range (N+1), (intersectShift A d).card := by
  let code (a : ℕ × ℕ) : Bool × (Σ _ : ℕ, ℕ) :=
    if a.1 ≤ a.2 then (false,⟨a.2-a.1,a.1⟩) else (true,⟨a.1-a.2,a.2⟩)
  let decode (v : Bool × (Σ _ : ℕ, ℕ)) : ℕ × ℕ :=
    if v.1 then (v.2.2+v.2.1,v.2.2) else (v.2.2,v.2.2+v.2.1)
  have hinj : Function.Injective code := by
    apply Function.LeftInverse.injective (g:=decode)
    rintro ⟨a,b⟩
    by_cases h : a ≤ b
    · simp [code,decode,h,Nat.add_sub_of_le h]
    · simp [code,decode,h,Nat.add_sub_of_le (by omega : b ≤ a)]
  let T := (univ : Finset Bool) ×ˢ ((range (N+1)).sigma (intersectShift A))
  have h : (A ×ˢ A).card ≤ T.card := by
    apply card_le_card_of_injOn code _ hinj.injOn
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have ha' := bound a ha
    have hb' := bound b hb
    by_cases hab' : a ≤ b
    · have z : b-a < N+1 := by omega
      simp [T,code,hab',z,intersectShift,ha,hb,Nat.add_sub_of_le hab']
    · have z : a-b < N+1 := by omega
      simp [T,code,hab',z,intersectShift,hb,ha,Nat.add_sub_of_le (by omega : b ≤ a)]
  simpa [T,pow_two] using h

private lemma good_shift {A D : Finset ℕ} {N : ℕ} (bound : ∀ a ∈ A, a ≤ N)
    (large : 4*D.card < A.card) :
    ∃ d ∈ range (N+1), d ∉ D ∧
      (A.card:ℝ)^2/(8*((N:ℝ)+1)) ≤ (intersectShift A d).card := by
  classical
  let I := range (N+1)
  let good := I \ D
  let bad := I ∩ D
  have hcov : good ∪ bad = I := by ext x; simp [good,bad]; tauto
  let f (d : ℕ) : ℝ := (intersectShift A d).card
  have hcnt : (A.card:ℝ)^2 ≤ 2*∑ d ∈ I, f d := by
    dsimp only [I,f]; exact_mod_cast pair_count bound
  have badsum : ∑ d ∈ bad, f d ≤ D.card*(A.card:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ bad, (A.card:ℝ) := sum_le_sum fun d _ => by
        dsimp only [f]; exact_mod_cast card_filter_le A _
      _ = (bad.card:ℝ)*A.card := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_right) (Nat.cast_nonneg _)
  have split : (∑ d ∈ I, f d) = (∑ d ∈ good, f d)+(∑ d ∈ bad, f d) := by
    conv_lhs => rw [←hcov]
    exact sum_union (by
      apply disjoint_left.mpr
      intro a ha hb
      exact (mem_sdiff.mp ha).2 (mem_inter.mp hb).2)
  rw [split] at hcnt
  by_contra! h
  let B := (A.card:ℝ)^2/(8*((N:ℝ)+1))
  have goodsum : ∑ d ∈ good, f d ≤ ((N:ℝ)+1)*B := by
    calc
      _ ≤ ∑ _ ∈ good, B := sum_le_sum fun d hd =>
        (h d (mem_sdiff.mp hd).1 (mem_sdiff.mp hd).2).le
      _ = (good.card:ℝ)*B := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by dsimp [B]; positivity)
        exact_mod_cast (show good.card ≤ N+1 from (card_le_card sdiff_subset).trans (by simp [I]))
  have den : 0 < (N:ℝ)+1 := by positivity
  have e : ((N:ℝ)+1)*B = (A.card:ℝ)^2/8 := by dsimp [B]; field_simp
  rw [e] at goodsum
  have hlarge : 4*(D.card:ℝ) < A.card := by exact_mod_cast large
  have ha : (0:ℝ)<A.card := by exact_mod_cast (show 0 < A.card by omega)
  nlinarith only [hcnt,badsum,goodsum,mul_lt_mul_of_pos_right hlarge ha,sq_pos_of_pos ha]

/-- No nonzero bounded coefficients give a vanishing combination of the chosen directions. -/
private def Free (v : ℕ → ℕ) (j M : ℕ) : Prop :=
  ∀ c : ℕ → ℤ, (∀ i<j, |c i| ≤ M) → (∑ i ∈ range j, c i*(v i:ℤ)) = 0 →
    ∀ i<j, c i = 0

private noncomputable def banned (v : ℕ → ℕ) (j M : ℕ) : Finset ℕ :=
  univ.image fun c : Fin (j+1) → Fin (2*M+1) =>
    let a (i : Fin (j+1)) : ℤ := (c i:ℕ)-(M:ℤ)
    ((-(∑ i : Fin j, a i.castSucc * (v i:ℤ)))/a (Fin.last j)).toNat

private lemma banned_card (v : ℕ → ℕ) (j M : ℕ) : (banned v j M).card ≤ (2*M+1)^(j+1) := by
  exact card_image_le.trans (by simp)

private lemma extend_free {v : ℕ → ℕ} {j M d : ℕ} (hf : Free v j M) (hd : d ∉ banned v j M) :
    Free (Function.update v j d) (j+1) M := by
  intro c hc heq
  let code (i : Fin (j+1)) : Fin (2*M+1) :=
    ⟨((c i+(M:ℤ)).toNat), by
      have b := abs_le.mp (hc i i.isLt)
      omega⟩
  have decode (i : Fin (j+1)) : ((code i:ℕ):ℤ)-(M:ℤ)=c i := by
    have b := abs_le.mp (hc i i.isLt)
    dsimp [code]
    omega
  have old : (∑ i ∈ range j, c i*(Function.update v j d i:ℤ)) =
      ∑ i ∈ range j, c i*(v i:ℤ) := by
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (Nat.ne_of_lt (mem_range.mp hi))]
  rw [sum_range_succ,old,Function.update_self] at heq
  have cj : c j=0 := by
    by_contra hn
    apply hd
    apply mem_image.mpr
    refine ⟨code, mem_univ _,?_⟩
    dsimp only
    simp_rw [decode]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => c i*(v i:ℤ)) j]
    have he : -(∑ i ∈ range j, c i*(v i:ℤ)) = (d:ℤ)*c j := by linarith
    rw [he,Int.mul_ediv_cancel _ hn]
    simp
  have zero := hf c (fun i hi => hc i (by omega)) (by simpa [cj] using heq)
  intro i hi
  by_cases eq : i=j
  · simpa [eq] using cj
  · exact zero i (by omega)


private lemma dense_directions (N K M : ℕ) (A : Finset ℕ) (hA : A ⊆ range (N+1)) :
    let X : ℝ := (N:ℝ)+1
    let δ := (A.card:ℝ)/(8*X)
    8*((2*M+1:ℕ):ℝ)^(K+1) < X*δ^(2^K) →
    ∃ (z : ℕ) (v : ℕ → ℕ), Free (Function.update v K z) (K+1) M ∧
      ∀ E ⊆ range K, z + ∑ i ∈ E, v i ∈ A := by
  classical
  intro X δ hL
  have hX : 0 < X := by dsimp [X]; positivity
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hcard : A.card ≤ N+1 := (card_le_card hA).trans (by simp)
  have hδ1 : δ ≤ 1 := by
    apply (div_le_one (show 0<8*X by positivity)).2
    have hz : (A.card:ℝ) ≤ X := by dsimp [X]; exact_mod_cast hcard
    linarith
  have levels (j : ℕ) (hj : j≤K) : 8*((2*M+1:ℕ):ℝ)^(j+1) < X*δ^(2^j) := by
    calc
      _ ≤ 8*((2*M+1:ℕ):ℝ)^(K+1) := by
        gcongr
        · exact_mod_cast (show 1≤2*M+1 by omega)
      _ < _ := hL
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ0 hδ1
        (Nat.pow_le_pow_right (by decide : 0<2) hj)) hX.le
  have induction_step (j : ℕ) (hj : j≤K) :
      ∃ v : ℕ → ℕ, ∃ T : Finset ℕ, T ⊆ A ∧ Free v j M ∧
        8*X*δ^(2^j) ≤ T.card ∧ ∀ b ∈ T, ∀ E ⊆ range j, b+∑ i ∈ E, v i ∈ A := by
    induction j with
    | zero =>
      refine ⟨fun _ => 0,A,Subset.rfl,fun _ _ _ i hi => by omega,?_,?_⟩
      · simp only [pow_zero,pow_one,δ]
        field_simp [hX.ne'] <;> rfl
      · intro b hb E he
        simpa using hb
    | succ j ih =>
      have hj' : j≤K := by omega
      obtain ⟨v,T,ht,hfree,hsize,hbase⟩ := ih hj'
      have hl := levels j hj'
      have hbc : ((banned v j M).card:ℝ) ≤ ((2*M+1:ℕ):ℝ)^(j+1) := by exact_mod_cast banned_card v j M
      have hs : 4*(banned v j M).card < T.card := by
        have non : 0 ≤ X*δ^(2^j) := mul_nonneg hX.le (pow_nonneg hδ0 _)
        exact_mod_cast (show 4*((banned v j M).card:ℝ) < T.card by nlinarith)
      obtain ⟨d,_,hd,hnew⟩ := good_shift (fun b hb => Nat.le_of_lt_succ (mem_range.mp (hA (ht hb)))) hs
      refine ⟨Function.update v j d,intersectShift T d,
        fun b hb => ht (mem_filter.mp hb).1, extend_free hfree hd,?_,?_⟩
      · apply le_trans _ hnew
        apply (le_div_iff₀ (show 0<8*((N:ℝ)+1) by positivity)).2
        have sqle := pow_le_pow_left₀ (show 0≤8*X*δ^(2^j) by positivity) hsize 2
        change 8*X*δ^(2^(j+1))*(8*X) ≤ _
        rw [pow_succ, pow_mul]
        nlinarith only [sqle]
      · intro b hb E hE
        obtain ⟨hb,hbd⟩ := mem_filter.mp hb
        have old (F : Finset ℕ) (hf : F ⊆ range j) :
            ∑ i ∈ F, Function.update v j d i = ∑ i ∈ F, v i := by
          apply sum_congr rfl
          intro i hi
          exact Function.update_of_ne (Nat.ne_of_lt (mem_range.mp (hf hi))) _ _
        by_cases hjE : j ∈ E
        · have hF : E.erase j ⊆ range j := by
            intro i hi
            have mem := mem_erase.mp hi
            have bound := mem_range.mp (hE mem.2)
            exact mem_range.mpr (by omega)
          obtain he := hbase (b+d) hbd (E.erase j) hF
          rw [← insert_erase hjE, sum_insert (notMem_erase _ _),Function.update_self,old _ hF]
          simpa [Nat.add_assoc] using he
        · have hF : E ⊆ range j := by
            intro i hi
            have bound := mem_range.mp (hE hi)
            have ne : i≠j := fun e => hjE (e ▸ hi)
            exact mem_range.mpr (by omega)
          rw [old E hF]
          exact hbase b hb E hF
  obtain ⟨v,T,_,hf,hsize,hbase⟩ := induction_step K le_rfl
  have hb : ((banned v K M).card:ℝ) ≤ ((2*M+1:ℕ):ℝ)^(K+1) := by exact_mod_cast banned_card v K M
  have non : 0 ≤ X*δ^(2^K) := mul_nonneg hX.le (pow_nonneg hδ0 _)
  have hlt : (banned v K M).card < T.card := by
    exact_mod_cast (show ((banned v K M).card:ℝ) < T.card by nlinarith)
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨z,v,extend_free hf hz',hbase z hz⟩



private lemma unique_digits {v : ℕ → ℕ} {j M : ℕ} (hf : Free v j M)
    (a b : ℕ → ℤ) (ha : ∀ i<j, 0 ≤ a i ∧ a i ≤ M) (hb : ∀ i<j, 0 ≤ b i ∧ b i ≤ M)
    (he : (∑ i ∈ range j, a i*(v i:ℤ)) = ∑ i ∈ range j, b i*(v i:ℤ)) :
    ∀ i<j, a i = b i := by
  have h := hf (fun i => a i-b i) (fun i hi => abs_le.mpr
    ⟨by linarith [(ha i hi).1,(hb i hi).2],by linarith [(ha i hi).2,(hb i hi).1]⟩)
    (by simp only [sub_mul,sum_sub_distrib,he,sub_self])
  intro i hi
  exact sub_eq_zero.mp (h i hi)

private def digit (K : ℕ) (E : Finset ℕ) (g : ℕ → ℤ) (h : ℤ) (i : ℕ) : ℤ :=
  if i=K then h else if i ∈ E then g i else 0

private lemma representation (K z : ℕ) (v : ℕ → ℕ) (E : Finset ℕ) (hE : E ⊆ range K)
    (g : ℕ → ℤ) (h : ℤ) :
    (∑ i ∈ range (K+1), digit K E g h i * (Function.update v K z i:ℤ)) =
      (∑ i ∈ E, g i*(v i:ℤ))+h*z := by
  rw [sum_range_succ]
  simp only [digit,if_pos rfl,Function.update_self]
  congr 1
  have fe : (range K).filter (· ∈ E) = E := filter_mem_eq_inter.trans (inter_eq_right.mpr hE)
  rw [←fe,sum_filter]
  apply sum_congr rfl
  intro i hi
  have hn := (mem_range.mp hi).ne
  simp [hn,mem_range.mp hi,Function.update_of_ne hn,ite_mul]

private lemma finite_cube (N K H : ℕ) (hK : 0<K) (A : Finset ℕ) (hA : A ⊆ range (N+1))
    (large : 8*((2*(K+H+1)+1:ℕ):ℝ)^(K+1) < ((N:ℝ)+1)*
      ((A.card:ℝ)/(8*((N:ℝ)+1)))^(2^K)) :
    ∃ (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ),
      (∀ E ∈ (range K).powerset, p E ∈ A ∧ |s E| ≤ 8*(K:ℤ)^2*p E ∧
        ∀ k<K, (p (symmDiff E {k}):ℤ)*(k+1:ℕ)-s (symmDiff E {k}) =
          (p E:ℤ)*(k+1:ℕ)-s E) ∧ Set.InjOn p ((range K).powerset) ∧
      (∏ a ∈ ((range K).powerset ×ˢ Ico (K+1) (K+H+1)).offDiag,
        (((p a.1.1:ℤ)*a.1.2-s a.1.1)-((p a.2.1:ℤ)*a.2.2-s a.2.1)).natAbs) ≠ 0 := by
  classical
  let M := K+H+1
  obtain ⟨z,v,hf,hA'⟩ := dense_directions N K M A hA large
  let p (E : Finset ℕ) := z+∑ i ∈ E, v i
  let s (E : Finset ℕ) : ℤ := ∑ i ∈ E, ((i:ℤ)+1)*v i
  have hr (E : Finset ℕ) (h : ℕ) : (p E:ℤ)*h-s E =
      (∑ i ∈ E, ((h:ℤ)-(i+1))*v i) + (h:ℤ)*z := by
    dsimp only [p,s]
    push_cast
    simp only [sub_mul,sum_sub_distrib,sum_mul,add_mul]
    ring_nf
  refine ⟨p,s,?_,?_,?_⟩
  · intro E hE
    have he := mem_powerset.mp hE
    refine ⟨hA' E he,?_,?_⟩
    · have hspos : 0 ≤ s E := sum_nonneg fun i _ => by positivity
      rw [abs_of_nonneg hspos]
      calc
        _ ≤ ∑ i ∈ E, (K:ℤ)*v i := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp (he hi))) (by positivity)
        _ = (K:ℤ)*↑(∑ i ∈ E, v i) := by push_cast; rw [mul_sum]
        _ ≤ (K:ℤ)*(p E:ℤ) := by
          gcongr
          exact_mod_cast (Nat.le_add_left (∑ i ∈ E, v i) z)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hk : (1:ℤ) ≤ K := by exact_mod_cast hK
          nlinarith [sq_nonneg ((K:ℤ)-1)]
    · intro k _
      rw [hr,hr]
      congr 1
      let t (i : ℕ) : ℤ := (((k+1:ℕ):ℤ)-(i+1))*v i
      change (∑ i ∈ symmDiff E {k}, t i) = ∑ i ∈ E, t i
      have tk : t k = 0 := by simp [t]
      by_cases hk : k∈E
      · have hsd : symmDiff E {k} = E.erase k := by
          ext i; simp only [mem_symmDiff,mem_erase,mem_singleton]; aesop
        have hsum := sum_erase_add E t hk
        simpa [hsd,tk] using hsum
      · have hsd : symmDiff E {k} = insert k E := by
          ext i; simp only [mem_symmDiff,mem_insert,mem_singleton]; aesop
        simp [hsd,sum_insert hk,tk]
  · intro E he F hF heq
    have bound (F : Finset ℕ) (i : ℕ) (_ : i<K+1) :
        0 ≤ digit K F (fun _ => 1) 1 i ∧ digit K F (fun _ => 1) 1 i ≤ M := by
      dsimp [digit,M]; split <;> (try split) <;> omega
    have eq := unique_digits hf _ _ (bound E) (bound F) (by
      rw [representation _ _ _ _ (mem_powerset.mp he),representation _ _ _ _ (mem_powerset.mp hF)]
      have h : (p E:ℤ) = (p F:ℤ) := by exact_mod_cast heq
      simpa [p,add_comm] using h)
    ext i
    by_cases hi : i<K
    · have hh := eq i (by omega)
      by_cases he : i∈E <;> by_cases hf : i∈F <;> simp_all [digit,hi.ne]
    · have h1 : i ∉ E := fun h => hi (mem_range.mp (mem_powerset.mp he h))
      have h2 : i ∉ F := fun h => hi (mem_range.mp (mem_powerset.mp hF h))
      simp [h1,h2]
  · apply prod_ne_zero_iff.mpr
    rintro ⟨⟨E,h⟩,⟨F,g⟩⟩ hpair hbad
    obtain ⟨he,hf',hne⟩ := mem_offDiag.mp hpair
    obtain ⟨e0,eh⟩ := mem_product.mp he
    obtain ⟨f0,fg⟩ := mem_product.mp hf'
    have eS := mem_powerset.mp e0
    have fS := mem_powerset.mp f0
    have h1 := mem_Ico.mp eh
    have h2 := mem_Ico.mp fg
    change K+1 ≤ h ∧ h<K+H+1 at h1
    change K+1 ≤ g ∧ g<K+H+1 at h2
    have bad := sub_eq_zero.mp (Int.natAbs_eq_zero.mp hbad)
    change (p E:ℤ)*h-s E = (p F:ℤ)*g-s F at bad
    rw [hr,hr] at bad
    let f (h i : ℕ) := (h:ℤ)-(i+1)
    have bound (E' : Finset ℕ) (u : ℕ) (hu : K+1≤u ∧ u<K+H+1) (i : ℕ) (hi : i<K+1) :
        0 ≤ digit K E' (f u) u i ∧ digit K E' (f u) u i ≤ M := by
      dsimp [digit,f,M]; split <;> (try split) <;> omega
    have eq := unique_digits hf _ _ (bound E h h1) (bound F g h2) (by
      rw [representation _ _ _ _ eS,representation _ _ _ _ fS]; exact bad)
    have hg : h=g := by exact_mod_cast (show (h:ℤ)=g by simpa [digit] using eq K (by omega))
    subst g
    apply hne
    refine Prod.ext ?_ rfl
    ext i
    by_cases hi : i<K
    · have hh := eq i (by omega)
      have hp : f h i ≠ 0 := by dsimp [f]; omega
      by_cases e : i∈E <;> by_cases f' : i∈F <;> simp_all [digit,hi.ne]
    · have h1' : i ∉ E := fun h => hi (mem_range.mp (eS h))
      have h2' : i ∉ F := fun h => hi (mem_range.mp (fS h))
      simp [h1',h2']



private noncomputable def primePool (P : ℝ) := Nat.primesLE ⌊P⌋₊ \ Nat.primesLE ⌊P/8⌋₊

private lemma pool_mem {P : ℝ} (hp : 0≤P) {p : ℕ} :
    p ∈ primePool P ↔ p.Prime ∧ P/8 < p ∧ (p:ℝ) ≤ P := by
  classical
  constructor
  · intro he
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hu,hpr⟩ := Nat.mem_primesLE.mp h1
    refine ⟨hpr,lt_of_not_ge (fun hlo => h2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor hlo,hpr⟩)),
      (Nat.le_floor_iff hp).mp hu⟩
  · rintro ⟨hpr,hlo,hup⟩
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hup,hpr⟩,
      fun he => hlo.not_ge ((Nat.le_floor_iff (show 0≤P/8 by positivity)).mp (Nat.mem_primesLE.mp he).1)⟩

private lemma prime_density (t : ℝ) (tbig : 300 ≤ t) :
    Real.exp t ≤ 8*((primePool (Real.exp t)).card:ℝ)*t := by
  let P := Real.exp t
  let u := Real.exp (t/2)
  have ht : 0≤t := by linarith
  have hu := Real.exp_pos (t/2)
  have hp := Real.exp_pos t
  have ppos : 0<P := hp
  have eu : P=u^2 := by dsimp [P,u]; rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
  have hl := Real.pow_div_factorial_le_exp (t/2) (by positivity) 2
  norm_num at hl
  have htu : 32*t ≤ u := by
    dsimp [u]
    nlinarith [mul_le_mul_of_nonneg_right tbig ht]
  have u0 : 0≤u := hu.le
  have hP : 2 ≤ P := by nlinarith [sq_nonneg (u-1)]
  have logp : Real.log P=t := Real.log_exp _
  have elog : Real.log (P+2) ≤ t+1 := by
    calc
      _ ≤ Real.log (P*2) := Real.log_le_log (by positivity) (by linarith)
      _ = t+Real.log 2 := by rw [Real.log_mul ppos.ne' (by norm_num),logp]
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have lo := Chebyshev.theta_ge' (x:=P) (by linarith)
  rw [logp,show Real.sqrt P=u by rw [eu,Real.sqrt_sq u0]] at lo
  have up := Chebyshev.theta_le_log4_mul_x (x:=P/8) (by positivity)
  have e4 : Real.log 4=2*Real.log 2 := by rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]; ring
  rw [e4] at up
  have d : P/8 ≤ Chebyshev.theta P-Chebyshev.theta (P/8) := by
    have h0 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have sm : t+2 ≤ P/16 := by nlinarith [sq_nonneg (u-1)]
    have xu := mul_le_mul_of_nonneg_right htu u0
    nlinarith only [lo,up,elog,eu,sm,xu,h1,mul_le_mul_of_nonneg_right h0 ppos.le,
      mul_le_mul_of_nonneg_right h1 ppos.le]
  have sub : Nat.primesLE ⌊P/8⌋₊ ⊆ Nat.primesLE ⌊P⌋₊ := by
    intro p h
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by linarith)),hpr⟩
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE,←sum_sdiff_eq_sub sub] at d
  have ht' : (∑ p ∈ primePool P, Real.log p) ≤ (primePool P).card*t := by
    calc
      _ ≤ ∑ _ ∈ primePool P, t := sum_le_sum fun p hm =>
        (Real.log_le_log (by exact_mod_cast ((pool_mem ppos.le).mp hm).1.pos) ((pool_mem ppos.le).mp hm).2.2).trans_eq logp
      _ = _ := by simp
  change P ≤ _
  change P/8 ≤ ∑ p ∈ primePool P, Real.log p at d
  linarith

private lemma scales (l : ℝ) (hl : 1000000 ≤ l) :
    let t := l^3
    let P := Real.exp t
    let N := ⌊P⌋₊
    let K := ⌊2*Real.log l/Real.log 2⌋₊
    let H := ⌊l^2⌋₊
    0<K ∧ 8*((2*(K+H+1)+1:ℕ):ℝ)^(K+1) < ((N:ℝ)+1)*
       (((primePool P).card:ℝ)/(8*((N:ℝ)+1)))^(2^K) := by
  intro t P N K H
  let X := (N:ℝ)+1
  let δ := ((primePool P).card:ℝ)/(8*X)
  have lp : 0<l := by linarith
  have one : 1≤l := by linarith
  have tp : 0<t := pow_pos lp _
  have tlarge : 300≤t := (show (300:ℝ) ≤ l by linarith).trans (by
    simpa [t] using pow_le_pow_right₀ one (by decide : 1≤3))
  have log2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hlog : Real.log 2 ≤ Real.log l := Real.log_le_log (by norm_num) (by linarith)
  have hK : 1 ≤ K := by
    apply Nat.le_floor
    apply (le_div_iff₀ log2).2
    push_cast; linarith
  have floorK : (K:ℝ) ≤ 2*Real.log l/Real.log 2 := Nat.floor_le (by positivity [Real.log_nonneg one])
  have hC : (2:ℝ)^K ≤ l^2 := by
    have e := Real.exp_le_exp.mpr ((le_div_iff₀ log2).mp floorK)
    rwa [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2),
      show 2*Real.log l=Real.log l+Real.log l by ring,Real.exp_add,Real.exp_log lp,←sq] at e
  have hk : (K:ℝ) ≤ l^2 := le_trans (by exact_mod_cast K.lt_two_pow_self.le) hC
  have hh : (H:ℝ) ≤ l^2 := Nat.floor_le (sq_nonneg l)
  have hP : 1 ≤ P := Real.one_le_exp tp.le
  have hXP : P ≤ X := (Nat.lt_floor_add_one P).le
  have hx : X ≤ 2*P := by
    have hn : (N:ℝ) ≤ P := Nat.floor_le (by positivity : 0 ≤ Real.exp t)
    dsimp [X]; linarith
  have xpos : 0<X := by dsimp [X]; positivity
  have density := prime_density t tlarge
  change P ≤ 8*((primePool P).card:ℝ)*t at density
  have low : 1/(128*t) ≤ δ := by
    apply (div_le_div_iff₀ (by positivity) (by dsimp [X]; positivity)).2
    nlinarith
  have grow : 128*t ≤ Real.exp (l/4) := by
    have e := Real.pow_div_factorial_le_exp (l/4) (by positivity) 4
    norm_num at e
    have ht4 := mul_le_mul_of_nonneg_right hl (pow_nonneg lp.le 3)
    rw [div_pow] at e
    dsimp [t]; nlinarith only [e,ht4,pow_nonneg lp.le 3]
  have dlow : Real.exp (-(l/4)) ≤ δ := by
    rw [Real.exp_neg,←one_div]
    exact (one_div_le_one_div_of_le (by positivity) grow).trans low
  have powerlow : Real.exp (-(t/4)) ≤ δ^(2^K) := by
    calc
      _ ≤ Real.exp (((2^K:ℕ):ℝ)*(-(l/4))) := Real.exp_le_exp.mpr (by
        push_cast; dsimp [t]; nlinarith only [mul_le_mul_of_nonneg_right hC lp.le])
      _ = (Real.exp (-(l/4)))^(2^K) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le dlow _
  have rhs : Real.exp (3*t/4) ≤ X*δ^(2^K) := by
    rw [show 3*t/4=t+(-(t/4)) by ring,Real.exp_add]
    exact mul_le_mul hXP powerlow (Real.exp_pos _).le xpos.le
  have base : ((2*(K+H+1)+1:ℕ):ℝ) ≤ Real.exp (l/4) := by
    apply le_trans _ grow
    push_cast
    dsimp [t]
    have h3 := pow_le_pow_right₀ one (by decide : 2≤3)
    nlinarith
  have lhs : ((2*(K+H+1)+1:ℕ):ℝ)^(K+1) ≤ Real.exp (t/2) := by
    calc
      _ ≤ (Real.exp (l/4))^(K+1) := pow_le_pow_left₀ (Nat.cast_nonneg _) base _
      _ = Real.exp (((K+1:ℕ):ℝ)*(l/4)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by
        push_cast; dsimp [t]
        nlinarith [mul_le_mul_of_nonneg_right hk lp.le,
          show l ≤ l^3 by simpa using pow_le_pow_right₀ one (by decide : 1≤3)])
  have h8 : 8 < Real.exp (t/4) := by linarith [Real.add_one_le_exp (t/4)]
  refine ⟨hK,?_⟩
  calc
    _ ≤ 8*Real.exp (t/2) := mul_le_mul_of_nonneg_left lhs (by norm_num)
    _ < Real.exp (t/4)*Real.exp (t/2) := mul_lt_mul_of_pos_right h8 (Real.exp_pos _)
    _ = Real.exp (3*t/4) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := rhs



theorem prime_cube : ∀ᶠ l : ℝ in atTop,
    let K := ⌊2 * Real.log l / Real.log 2⌋₊
    let H := ⌊l^2⌋₊
    ∃ (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ),
    (∀ E ∈ (range K).powerset, (p E).Prime ∧ Real.exp (l^3) ≤ 8*p E ∧
      (p E:ℝ) ≤ Real.exp (l^3) ∧ |s E| ≤ 8*(K:ℤ)^2*p E ∧
      ∀ k < K, (p (symmDiff E {k}):ℤ) * ((k+1:ℕ):ℤ) - s (symmDiff E {k}) = (p E:ℤ) * ((k+1:ℕ):ℤ) - s E) ∧
    Set.InjOn p ((range K).powerset) ∧ (∏ a ∈ ((range K).powerset ×ˢ Ico (K+1) (K+H+1)).offDiag, (((p a.1.1:ℤ)*(a.1.2:ℤ)-s a.1.1)-((p a.2.1:ℤ)*(a.2.2:ℤ)-s a.2.1)).natAbs) ≠ 0 := by
  classical
  filter_upwards [eventually_ge_atTop (1000000:ℝ)] with l hl
  let P := Real.exp (l^3)
  let A := primePool P
  let N := ⌊P⌋₊
  let K := ⌊2*Real.log l/Real.log 2⌋₊
  let H := ⌊l^2⌋₊
  obtain ⟨hk,hsize⟩ := scales l hl
  have hA : A ⊆ range (N+1) := by
    intro a ha
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((pool_mem (Real.exp_pos _).le).mp ha).2.2))
  obtain ⟨p,s,hp,hi,hd⟩ := finite_cube N K H hk A hA hsize
  refine ⟨p,s,?_,hi,hd⟩
  intro E hE
  obtain ⟨he,hs,hf⟩ := hp E hE
  obtain ⟨hpr,hlo,hup⟩ := (pool_mem (Real.exp_pos _).le).mp he
  exact ⟨hpr,by linarith,hup,hs,hf⟩

end PrimeCube69

end

section

/- Credit: @marcusbuffett. Bounding each discriminant factor and then the number of factors gives a polynomial in the triple logarithm for the logarithm of the modulus. -/

namespace CubeScope69
open Finset Filter
open scoped Topology

private lemma finite_bounds (l : ℝ) (hl : 100 ≤ l) (K H : ℕ)
    (hC : (2:ℝ)^K ≤ l^2) (hK : (K:ℝ) ≤ l^2) (hH : (H:ℝ) ≤ l^2)
    (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ)
    (hp : ∀ E ∈ (range K).powerset, (p E:ℝ) ≤ Real.exp (l^3) ∧
      |s E| ≤ 8*(K:ℤ)^2*p E) :
    let C := (range K).powerset
    let S := C ×ˢ Ico (K+1) (K+H+1)
    let r (a : Finset ℕ × ℕ) : ℤ := (p a.1:ℤ)*a.2-s a.1
    let W := ∏ a ∈ S.offDiag, (r a.1-r a.2).natAbs
    W ≠ 0 →
      (((∏ E ∈ C, p E) * (∏ q ∈ W.primeFactors \ C.image p, q^W.factorization q) : ℕ):ℝ) ≤
        Real.exp (4*l^11) ∧
      (∀ E ∈ C, |(s E:ℝ)| ≤ Real.exp (4*l^11)) ∧
      ∀ a ∈ S, |(r a:ℝ)| ≤ Real.exp (4*l^11) := by
  classical
  intro C S r W hW
  have hl0 : 0 ≤ l := by linarith
  have grow {i j : ℕ} (hij : i ≤ j) : l^i ≤ l^j := pow_le_pow_right₀ (by linarith) hij
  have hP := Real.pow_div_factorial_le_exp (l^3) (pow_nonneg hl0 3) 2
  norm_num at hP
  have hl4 : 100*l^4 ≤ l^6 := by
    have hl2 : 100 ≤ l^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hl2 (pow_nonneg hl0 4)]
  have hlocal : 2*l^2+8*l^4 ≤ Real.exp (l^3) := by
    nlinarith only [hP,hl4,grow (i:=2) (j:=4) (by decide),pow_nonneg hl0 4]
  have h2P : 2 ≤ Real.exp (l^3) := by
    nlinarith [Real.add_one_le_exp (l^3),grow (i:=1) (j:=3) (by decide)]
  have hK2 : (K:ℝ)^2 ≤ l^4 := by
    calc
      _ ≤ (l^2)^2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK 2
      _ = _ := by ring
  have hss (E) (he : E ∈ C) : |(s E:ℝ)| ≤ (8*l^4)*Real.exp (l^3) := by
    have orig : |(s E:ℝ)| ≤ 8*(K:ℝ)^2*(p E:ℝ) := by exact_mod_cast (hp E he).2
    exact orig.trans (mul_le_mul (by linarith : 8*(K:ℝ)^2 ≤ 8*l^4) (hp E he).1
      (Nat.cast_nonneg _) (by positivity))
  have hr (a) (ha : a ∈ S) : |(r a:ℝ)| ≤ Real.exp (2*l^3) := by
    obtain ⟨he,hh⟩ := mem_product.mp ha
    have hval : (a.2:ℝ) ≤ 2*l^2 := by
      have ha' : a.2 ≤ K+H := by have := (mem_Ico.mp hh).2; omega
      have h' : (a.2:ℝ) ≤ K+(H:ℝ) := by exact_mod_cast ha'
      linarith
    have hv := mul_le_mul hval (hp a.1 he).1 (Nat.cast_nonneg _) (by positivity)
    change |(((p a.1:ℤ)*(a.2:ℤ)-s a.1:ℤ):ℝ)| ≤ _
    push_cast
    calc
      _ ≤ |(p a.1:ℝ)*a.2| + |(s a.1:ℝ)| := abs_sub _ _
      _ ≤ (2*l^2+8*l^4)*Real.exp (l^3) := by
        rw [abs_of_nonneg (by positivity : 0 ≤ (p a.1:ℝ)*a.2)]
        nlinarith only [hv,hss a.1 he]
      _ ≤ Real.exp (l^3)*Real.exp (l^3) :=
        mul_le_mul_of_nonneg_right hlocal (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hc : (C.card:ℝ) ≤ l^2 := by simpa [C] using hC
  have hS : (S.card:ℝ) ≤ l^4 := by
    have z : S.card = C.card * H := by simp [S]
    rw [z,Nat.cast_mul]
    calc
      _ ≤ l^2*l^2 := mul_le_mul hc hH (Nat.cast_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hoff : (S.offDiag.card:ℝ) ≤ l^8 := by
    have hsub : S.offDiag ⊆ S ×ˢ S := fun a ha =>
      mem_product.mpr ⟨(mem_offDiag.mp ha).1,(mem_offDiag.mp ha).2.1⟩
    have h' : S.offDiag.card ≤ S.card*S.card := by simpa using card_le_card hsub
    have hh : (S.offDiag.card:ℝ) ≤ (S.card:ℝ)*S.card := by exact_mod_cast h'
    calc
      _ ≤ _ := hh
      _ ≤ l^4*l^4 := mul_le_mul hS hS (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hWle : (W:ℝ) ≤ Real.exp (3*l^11) := by
    dsimp only [W]
    push_cast
    calc
      _ ≤ ∏ _ ∈ S.offDiag, Real.exp (3*l^3) := by
        apply Finset.prod_le_prod
        · intros; positivity
        · intro a ha
          obtain ⟨h1,h2,_⟩ := mem_offDiag.mp ha
          have h' : |(r a.1:ℝ)-(r a.2:ℝ)| ≤ Real.exp (2*l^3)+Real.exp (2*l^3) :=
            (abs_sub _ _).trans (add_le_add (hr _ h1) (hr _ h2))
          have he : Real.exp (3*l^3) = Real.exp (l^3)*Real.exp (2*l^3) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [he]
          have := mul_le_mul_of_nonneg_right h2P (Real.exp_pos (2*l^3)).le
          simp only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] 
          linarith
      _ = Real.exp ((S.offDiag.card:ℝ)*(3*l^3)) := by simp [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hoff (show 0 ≤ 3*l^3 by positivity)])
  have hPle : ((∏ E ∈ C, p E : ℕ):ℝ) ≤ Real.exp (l^11) := by
    push_cast
    calc
      _ ≤ ∏ _ ∈ C, Real.exp (l^3) := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
        (fun E he => (hp E he).1)
      _ = Real.exp ((C.card:ℝ)*l^3) := by simp [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hl0 3),grow (i:=5) (j:=11) (by decide)])
  have hD : (∏ q ∈ W.primeFactors \ C.image p, q ^ W.factorization q) ≤ W := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero hW)
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hW]
    exact prod_dvd_prod_of_subset _ _ _ sdiff_subset
  have hex : Real.exp (2*l^3) ≤ Real.exp (4*l^11) := Real.exp_le_exp.mpr (by
    nlinarith [grow (i:=3) (j:=11) (by decide),pow_nonneg hl0 11])
  refine ⟨?_,?_,fun a ha => (hr a ha).trans hex⟩
  · rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp (l^11) * Real.exp (3*l^11) := mul_le_mul hPle
        (le_trans (by exact_mod_cast hD) hWle) (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · intro E he
    apply (hss E he).trans
    apply le_trans _ hex
    rw [show 2*l^3 = l^3+l^3 by ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith [sq_nonneg l]


theorem envelope : ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    let l := Real.log (Real.log (Real.log x))
    let B := Real.exp (Real.sqrt (Real.log (Real.log x)))
    let K := ⌊2 * Real.log l / Real.log 2⌋₊
    let H := ⌊l^2⌋₊
    let C := (range K).powerset
    ∀ (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ),
      (∀ E ∈ C, (p E:ℝ) ≤ Real.exp (l^3) ∧ |s E| ≤ 8*(K:ℤ)^2*p E) →
      let W := (∏ a ∈ ((range K).powerset ×ˢ Ico (K+1) (K+H+1)).offDiag, (((p a.1.1:ℤ)*(a.1.2:ℤ)-s a.1.1)-((p a.2.1:ℤ)*(a.2.2:ℤ)-s a.2.1)).natAbs)
      W ≠ 0 → 1/2^K ≤ η ∧
      (((∏ E ∈ C, p E) * (∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ) : ℕ):ℝ) ≤ B ∧
      (∀ E ∈ C, |(s E:ℝ)| ≤ B) ∧
      ∀ a ∈ ((range K).powerset ×ˢ Ico (K+1) (K+H+1)), |(((p a.1:ℤ)*(a.2:ℤ)-s a.1:ℤ):ℝ)| ≤ B := by
  classical
  intro η hη
  let L (x : ℕ) := Real.log (Real.log (Real.log x))
  have hll : Tendsto (fun x : ℕ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have ht : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hll
  filter_upwards [ht.eventually_ge_atTop 100,ht.eventually_ge_atTop (4/η),
    ht.eventually_ge_atTop (4*2^12*(Nat.factorial 12:ℝ)),hll.eventually_gt_atTop 0]
    with x hl hηl hbig hloglog
  let l := L x
  let K := ⌊2*Real.log l / Real.log 2⌋₊
  let H := ⌊l^2⌋₊
  change 100 ≤ l at hl
  change 4/η ≤ l at hηl
  change 4*2^12*(Nat.factorial 12:ℝ) ≤ l at hbig
  have lpos : 0<l := by linarith
  have log2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have logl := Real.log_nonneg (by linarith : 1≤l)
  have floorK : (K:ℝ) ≤ 2*Real.log l / Real.log 2 := Nat.floor_le (by positivity)
  have floorK' : 2*Real.log l / Real.log 2 < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have eq : Real.exp (2*Real.log l) = l^2 := by
    rw [show 2*Real.log l=Real.log l+Real.log l by ring,Real.exp_add,Real.exp_log lpos]; ring
  have eqK : Real.exp ((K:ℝ)*Real.log 2) = (2:ℝ)^K := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have hC : (2:ℝ)^K ≤ l^2 := by
    rw [←eqK,←eq,Real.exp_le_exp]
    exact (le_div_iff₀ log2).mp floorK
  have hC' : l^2 < (2:ℝ)^K*2 := by
    have h := Real.exp_lt_exp.mpr ((div_lt_iff₀ log2).mp floorK')
    rwa [add_mul,one_mul,Real.exp_add,eq,eqK,Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  have hK : (K:ℝ) ≤ l^2 :=
    le_trans (by exact_mod_cast K.lt_two_pow_self.le) hC
  have hH : (H:ℝ) ≤ l^2 := Nat.floor_le (sq_nonneg _)
  have hηK : 1/(2:ℝ)^K ≤ η := by
    apply (div_le_iff₀ (by positivity)).2
    have ηl := (div_le_iff₀ hη).mp hηl
    have lsq : l ≤ l^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (lsq.trans hC'.le) hη.le]
  have hge : 4*l^11 ≤ Real.sqrt (Real.log (Real.log x)) := by
    have hb := mul_le_mul_of_nonneg_right hbig (pow_nonneg lpos.le 11)
    have he := Real.pow_div_factorial_le_exp (l/2) (show 0≤l/2 by linarith) 12
    have e : Real.exp (l/2) = Real.sqrt (Real.log (Real.log x)) := by
      rw [Real.exp_half,show l = Real.log (Real.log (Real.log x)) by rfl,Real.exp_log hloglog]
    rw [←e]
    apply le_trans _ he
    apply (le_div_iff₀ (by positivity)).2
    rw [div_pow]
    apply (le_div_iff₀ (by norm_num : 0 < (2:ℝ)^12)).2
    nlinarith only [hb]
  dsimp only
  intro p s hp hW
  obtain ⟨bound,sb,rb⟩ := finite_bounds l hl K H hC hK hH p s hp hW
  exact ⟨hηK,bound.trans (Real.exp_le_exp.mpr hge),
    fun E he => (sb E he).trans (Real.exp_le_exp.mpr hge),
    fun a ha => (rb a ha).trans (Real.exp_le_exp.mpr hge)⟩

end CubeScope69

end

lemma step_H1 : OMA.R_Erdos69_erdos_69_R1_H1_R1.H1 :=
  OMA.R_Erdos69_erdos_69_R1_H1_R1_H1_R1.main PrimeCube69.prime_cube CubeScope69.envelope
end Child1


namespace Child2

-- Step Erdos69.erdos_69.R1.H1.R1.H2 (Erdős Problem 69): small and medium primes
-- Credit: @chris01-dev

/-
The weighted count of prime factors up to `R = x ^ (1 / (log log x) ^ 2)` at the near shifts,
times `q`, is at distance at least `1 / 10` from the integers for a tenth of the progression
(Tao–Teräväinen, arXiv:2512.01739, Sections 9.4 and 9.9 to 9.11).

The primes dividing the modulus contribute a constant. For the others the phase of the count
is a product over primes of local factors `1 + g ℓ n`, of modulus one, and

* `prod_trunc`: the expansion of such a product can be truncated at subsets of bounded size,
  with an error given by the next elementary symmetric sum of the norms;
* `moment_ind`, `moment1`: over the progression the local factors at distinct primes are
  independent up to a bounded error (Chinese remainder theorem), so each truncated term is
  the product of the local means `Γ / ℓ`;
* `fourier_bound`: hence the exponential sum is the model product over `1 + Γ / ℓ`, up to
  errors controlled by `esymm_le` and a count of subsets;
* `re_bound`, `prod_model_bound`, `prime_recip_lower`: the real part of `Γ` is negative of
  size `q ^ 2 / 2 ^ K`, and the reciprocals of the primes between `exp (exp (l / 2))` and `R`
  sum to at least a multiple of `log log x` (Chebyshev, by blocks), so the model product is
  tiny;
* `prop_of_fourier`: a small exponential sum forces the proportion statement.

This replaces the moment method of the paper by a direct expansion of the product; the
truncation uses only that every partial product has modulus at most one.
-/

namespace E69S3

lemma count_range (B m v : ℕ) (hm : 0 < m) :
    (((Finset.range B).filter (fun n => n % m = v % m)).card : ℝ) ≤ (B : ℝ) / m + 1 ∧
    (B : ℝ) / m - 1 ≤ (((Finset.range B).filter (fun n => n % m = v % m)).card : ℝ) := by
  have h := Nat.count_modEq_card (b := B) hm v
  have e : ((Finset.range B).filter (fun n => n % m = v % m)).card
      = B.count (· ≡ v [MOD m]) := by
    rw [Nat.count_eq_card_filter_range]
    rfl
  rw [e, h]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hdiv : ((B / m : ℕ) : ℝ) * m ≤ B := by exact_mod_cast Nat.div_mul_le_self B m
  have hlt : (B : ℝ) < ((B / m : ℕ) + 1) * m := by
    have : B < (B / m + 1) * m := by
      have := Nat.div_add_mod B m
      have := Nat.mod_lt B hm
      nlinarith
    exact_mod_cast this
  have h1 : ((B / m : ℕ) : ℝ) ≤ (B : ℝ) / m := by
    rw [le_div_iff₀ hmR]
    exact hdiv
  have h2 : (B : ℝ) / m < (B / m : ℕ) + 1 := by
    rw [div_lt_iff₀ hmR]
    exact hlt
  push_cast
  constructor
  · split_ifs <;> simp <;> linarith
  · split_ifs <;> simp <;> linarith

/-- The number of integers of an interval in a residue class, up to an error at most 2. -/
lemma ap_count (L U m v : ℕ) (hm : 0 < m) (hLU : L ≤ U + 1) :
    |(((Finset.Icc L U).filter (fun n => n % m = v % m)).card : ℝ)
      - ((U : ℝ) + 1 - L) / m| ≤ 2 := by
  have hun : Finset.range (U + 1) = Finset.range L ∪ Finset.Icc L U := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdis : Disjoint ((Finset.range L).filter (fun n => n % m = v % m))
      ((Finset.Icc L U).filter (fun n => n % m = v % m)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    have a1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
    have a2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hcard : ((Finset.range (U + 1)).filter (fun n => n % m = v % m)).card
      = ((Finset.range L).filter (fun n => n % m = v % m)).card
        + ((Finset.Icc L U).filter (fun n => n % m = v % m)).card := by
    rw [hun, Finset.filter_union, Finset.card_union_of_disjoint hdis]
  obtain ⟨u1, u2⟩ := count_range (U + 1) m v hm
  obtain ⟨l1, l2⟩ := count_range L m v hm
  have hc : (((Finset.range (U + 1)).filter (fun n => n % m = v % m)).card : ℝ)
      = (((Finset.range L).filter (fun n => n % m = v % m)).card : ℝ)
        + (((Finset.Icc L U).filter (fun n => n % m = v % m)).card : ℝ) := by
    exact_mod_cast hcard
  have e : ((U : ℝ) + 1 - L) / m = ((U + 1 : ℕ) : ℝ) / m - (L : ℝ) / m := by
    push_cast
    ring
  rw [e, abs_le]
  constructor <;> linarith

lemma dvd_iff_mod (ℓ n : ℕ) (r : ℤ) (hℓ : 0 < ℓ) :
    ((ℓ : ℤ) ∣ (n : ℤ) + r) ↔ n % ℓ = ((-r) % (ℓ : ℤ)).toNat % ℓ := by
  have hpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have h1 : ((ℓ : ℤ) ∣ (n : ℤ) + r) ↔ (-r) ≡ (n : ℤ) [ZMOD ℓ] := by
    rw [Int.modEq_iff_dvd, sub_neg_eq_add]
  have h2 : (-r) ≡ ((((-r) % (ℓ : ℤ)).toNat : ℕ) : ℤ) [ZMOD ℓ] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')]
    exact (Int.mod_modEq _ _).symm
  rw [h1]
  constructor
  · intro h
    exact Int.natCast_modEq_iff.mp (h.symm.trans h2)
  · intro h
    exact h2.trans (Int.natCast_modEq_iff.mpr h).symm

lemma crt2 (m1 m2 v1 v2 : ℕ) (hco : Nat.Coprime m1 m2) :
    ∃ c : ℕ, ∀ n : ℕ, (n % m1 = v1 % m1 ∧ n % m2 = v2 % m2)
      ↔ n % (m1 * m2) = c % (m1 * m2) := by
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hco v1 v2
  refine ⟨c, fun n => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    exact (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨(show n ≡ v1 [MOD m1] from h1).trans hc1.symm,
        (show n ≡ v2 [MOD m2] from h2).trans hc2.symm⟩
  · intro h
    obtain ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hco).mpr
      (show n ≡ c [MOD m1 * m2] from h)
    exact ⟨h1.trans hc1, h2.trans hc2⟩

/-- In a progression modulo `Q`, the integers `n` with `ℓ ∣ n + r` have relative density
`1 / ℓ` up to a bounded error, for a prime `ℓ` not dividing `Q`. -/
lemma count_one (L U Q b ℓ : ℕ) (r : ℤ) (hQ : 0 < Q) (hℓ : ℓ.Prime) (hco : Nat.Coprime Q ℓ)
    (hLU : L ≤ U + 1) :
    |((((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
        (fun n : ℕ => (ℓ : ℤ) ∣ (n : ℤ) + r)).card : ℝ)
      - (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ) / ℓ| ≤ 3 := by
  obtain ⟨c, hc⟩ := crt2 Q ℓ b ((-r) % (ℓ : ℤ)).toNat hco
  have hfil : ((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
      (fun n : ℕ => (ℓ : ℤ) ∣ (n : ℤ) + r)
      = (Finset.Icc L U).filter (fun n => n % (Q * ℓ) = c % (Q * ℓ)) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun n _ => ?_
    rw [dvd_iff_mod ℓ n r hℓ.pos]
    exact hc n
  rw [hfil]
  have h1 := ap_count L U (Q * ℓ) c (Nat.mul_pos hQ hℓ.pos) hLU
  have h2 := ap_count L U Q b hQ hLU
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hℓR : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have e : ((U : ℝ) + 1 - L) / ((Q * ℓ : ℕ) : ℝ) = ((U : ℝ) + 1 - L) / Q / ℓ := by
    push_cast
    rw [div_div]
  rw [e] at h1
  rw [abs_le] at h1 h2 ⊢
  have hd : ∀ t : ℝ, t / ℓ ≤ |t| / 2 := by
    intro t
    calc t / ℓ ≤ |t| / ℓ := div_le_div_of_nonneg_right (le_abs_self t) (by linarith)
      _ ≤ |t| / 2 := div_le_div_of_nonneg_left (abs_nonneg t) (by norm_num) hℓR
  have key : |(((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ) / ℓ
      - ((U : ℝ) + 1 - L) / Q / ℓ| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < ℓ)]
    have habs : |(((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ)
        - ((U : ℝ) + 1 - L) / Q| ≤ 2 := abs_le.mpr h2
    calc |(((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ)
          - ((U : ℝ) + 1 - L) / Q| / ℓ ≤ 2 / ℓ :=
          div_le_div_of_nonneg_right habs (by linarith)
      _ ≤ 2 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hℓR
      _ = 1 := by norm_num
  rw [abs_le] at key
  constructor <;> linarith

/-- The same for two distinct primes and two shifts. -/
lemma count_two (L U Q b ℓ ℓ' : ℕ) (r r' : ℤ) (hQ : 0 < Q) (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime)
    (hne : ℓ ≠ ℓ') (hco : Nat.Coprime Q ℓ) (hco' : Nat.Coprime Q ℓ') (hLU : L ≤ U + 1) :
    |((((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
        (fun n : ℕ => (ℓ : ℤ) ∣ (n : ℤ) + r ∧ (ℓ' : ℤ) ∣ (n : ℤ) + r')).card : ℝ)
      - (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ) / (ℓ * ℓ')| ≤ 3 := by
  have hll : Nat.Coprime ℓ ℓ' := (Nat.coprime_primes hℓ hℓ').mpr hne
  obtain ⟨c1, hc1⟩ := crt2 ℓ ℓ' ((-r) % (ℓ : ℤ)).toNat ((-r') % (ℓ' : ℤ)).toNat hll
  obtain ⟨c, hc⟩ := crt2 Q (ℓ * ℓ') b c1 (Nat.Coprime.mul_right hco hco')
  have hfil : ((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
      (fun n : ℕ => (ℓ : ℤ) ∣ (n : ℤ) + r ∧ (ℓ' : ℤ) ∣ (n : ℤ) + r')
      = (Finset.Icc L U).filter (fun n => n % (Q * (ℓ * ℓ')) = c % (Q * (ℓ * ℓ'))) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun n _ => ?_
    rw [dvd_iff_mod ℓ n r hℓ.pos, dvd_iff_mod ℓ' n r' hℓ'.pos, hc1 n]
    exact hc n
  rw [hfil]
  have hm : 0 < ℓ * ℓ' := Nat.mul_pos hℓ.pos hℓ'.pos
  have h1 := ap_count L U (Q * (ℓ * ℓ')) c (Nat.mul_pos hQ hm) hLU
  have h2 := ap_count L U Q b hQ hLU
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hmR : (2 : ℝ) ≤ (ℓ : ℝ) * ℓ' := by
    have a1 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
    have a2 : (2 : ℝ) ≤ ℓ' := by exact_mod_cast hℓ'.two_le
    nlinarith
  have e : ((U : ℝ) + 1 - L) / ((Q * (ℓ * ℓ') : ℕ) : ℝ)
      = ((U : ℝ) + 1 - L) / Q / ((ℓ : ℝ) * ℓ') := by
    push_cast
    rw [div_div]
  rw [e] at h1
  have key : |(((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ) / ((ℓ : ℝ) * ℓ')
      - ((U : ℝ) + 1 - L) / Q / ((ℓ : ℝ) * ℓ')| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (ℓ : ℝ) * ℓ')]
    calc |(((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ)
          - ((U : ℝ) + 1 - L) / Q| / ((ℓ : ℝ) * ℓ') ≤ 2 / ((ℓ : ℝ) * ℓ') :=
          div_le_div_of_nonneg_right h2 (by linarith)
      _ ≤ 2 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmR
      _ = 1 := by norm_num
  rw [abs_le] at h1 key ⊢
  constructor <;> linarith



/-- Chebyshev on a dyadic block: the primes in `[2 ^ j, 2 ^ (j + 1))` have reciprocal sum at
most `4 / j`. -/
lemma block_sum (j : ℕ) (hj : 1 ≤ j) :
    ∑ ℓ ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / ℓ ≤ 4 / j := by
  classical
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  -- each term is at most 1 / 2 ^ j
  have h1 : ∑ ℓ ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / ℓ
      ≤ (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * (1 / 2 ^ j) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun ℓ hℓ => ?_
    have hle : 2 ^ j ≤ ℓ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hℓ).1).1
    have hleR : (2 : ℝ) ^ j ≤ ℓ := by exact_mod_cast hle
    exact one_div_le_one_div_of_le h2j hleR
  -- the number of primes in the block
  have h2 : (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * (j * Real.log 2)
      ≤ Real.log 4 * (2 : ℝ) ^ (j + 1) := by
    have hth := Chebyshev.theta_le_log4_mul_x (x := (((2 ^ (j + 1) : ℕ)) : ℝ)) (by positivity)
    rw [Chebyshev.theta, Nat.floor_natCast] at hth
    have hsub : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
        ⊆ (Finset.Ioc 0 (2 ^ (j + 1))).filter (fun p => p.Prime) := by
      intro ℓ hℓ
      obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨b1, b2⟩ := Finset.mem_Ico.mp a1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨a2.pos, b2.le⟩, a2⟩
    have hsum : ∑ ℓ ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (ℓ : ℝ)
        ≤ ∑ p ∈ (Finset.Ioc (0 : ℕ) (2 ^ (j + 1))).filter (fun p : ℕ => p.Prime),
          Real.log ((p : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => Real.log_natCast_nonneg p)
    have hlow : (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ)
        * (j * Real.log 2)
        ≤ ∑ ℓ ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (ℓ : ℝ) := by
      rw [← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun ℓ hℓ => ?_
      have hle : 2 ^ j ≤ ℓ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hℓ).1).1
      have hleR : (2 : ℝ) ^ j ≤ ℓ := by exact_mod_cast hle
      have e : (j : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ j) := by rw [Real.log_pow]
      rw [e]
      exact Real.log_le_log h2j hleR
    push_cast at hth
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  -- card ≤ 4 * 2 ^ j / j
  have h3 : (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * j
      ≤ 4 * (2 : ℝ) ^ j := by
    have e2 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [hlog4, e2] at h2
    have : (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * j * Real.log 2
        ≤ 4 * (2 : ℝ) ^ j * Real.log 2 := by linarith
    exact le_of_mul_le_mul_right this hlog2
  refine h1.trans ?_
  rw [le_div_iff₀ hjR]
  calc (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * (1 / 2 ^ j) * j
      = (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℝ) * j * (1 / 2 ^ j) := by
        ring
    _ ≤ 4 * (2 : ℝ) ^ j * (1 / 2 ^ j) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 4 := by field_simp

lemma harm_sum (j0 : ℕ) (hj0 : 1 ≤ j0) (d : ℕ) :
    ∑ j ∈ Finset.Icc j0 (j0 + d), (1 : ℝ) / j
      ≤ 1 / j0 + Real.log ((j0 + d : ℕ) : ℝ) - Real.log (j0 : ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show j0 + (d + 1) = (j0 + d) + 1 by ring, Finset.sum_Icc_succ_top (by omega)]
    have hpos : (0 : ℝ) < ((j0 + d : ℕ) : ℝ) := by
      have : 0 < j0 + d := by omega
      exact_mod_cast this
    have hpos' : (0 : ℝ) < ((j0 + d + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((j0 + d + 1 : ℕ) : ℝ)
        ≤ Real.log ((j0 + d + 1 : ℕ) : ℝ) - Real.log ((j0 + d : ℕ) : ℝ) := by
      rw [← Real.log_div hpos'.ne' hpos.ne']
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hpos' hpos)
      have e : 1 - (((j0 + d + 1 : ℕ) : ℝ) / ((j0 + d : ℕ) : ℝ))⁻¹
          = 1 / ((j0 + d + 1 : ℕ) : ℝ) := by
        rw [inv_div]
        field_simp
        push_cast
        ring
      linarith
    linarith

/-- A Mertens-type upper bound: primes in `[2 ^ j0, 2 ^ (j1 + 1))`. -/
lemma prime_recip_sum (T : Finset ℕ) (j0 j1 : ℕ) (hj0 : 1 ≤ j0) (hj : j0 ≤ j1)
    (hT : ∀ ℓ ∈ T, ℓ.Prime ∧ 2 ^ j0 ≤ ℓ ∧ ℓ < 2 ^ (j1 + 1)) :
    ∑ ℓ ∈ T, (1 : ℝ) / ℓ ≤ 4 * (1 + Real.log (j1 : ℝ) - Real.log (j0 : ℝ)) := by
  classical
  have hmaps : ∀ ℓ ∈ T, Nat.log 2 ℓ ∈ Finset.Icc j0 j1 := by
    intro ℓ hℓ
    obtain ⟨h1, h2, h3⟩ := hT ℓ hℓ
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact Nat.le_log_of_pow_le (by norm_num) h2
    · have := Nat.log_lt_of_lt_pow h1.ne_zero h3
      omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ j ∈ Finset.Icc j0 j1, ∑ ℓ ∈ T.filter (fun ℓ => Nat.log 2 ℓ = j), (1 : ℝ) / ℓ
      ≤ 4 * (1 / (j : ℝ)) := by
    intro j hjm
    have hj1 : 1 ≤ j := le_trans hj0 (Finset.mem_Icc.mp hjm).1
    have hsub : T.filter (fun ℓ => Nat.log 2 ℓ = j)
        ⊆ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime := by
      intro ℓ hℓ
      obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨b1, _, _⟩ := hT ℓ a1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, b1⟩
      · rw [← a2]
        exact Nat.pow_log_le_self 2 b1.ne_zero
      · rw [← a2]
        exact Nat.lt_pow_succ_log_self (by norm_num) ℓ
    calc ∑ ℓ ∈ T.filter (fun ℓ => Nat.log 2 ℓ = j), (1 : ℝ) / ℓ
        ≤ ∑ ℓ ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 4 / j := block_sum j hj1
      _ = 4 * (1 / (j : ℝ)) := by ring
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h := harm_sum j0 hj0 d
  have hj0R : (1 : ℝ) ≤ j0 := by exact_mod_cast hj0
  have hinv : (1 : ℝ) / j0 ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hj0R
  linarith


/-- Consequences of the structural conditions on the cube: sizes of the near shifts, their
distinctness, the size of the modulus, and the primes that cannot divide it. -/
lemma adm_bounds (K H Q M W : ℕ) (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ) (hK : 0 < K)
    (hp : ∀ E ∈ (Finset.range K).powerset,
      (p E).Prime ∧ p E ≤ M ∧ |s E| ≤ 8 * (K : ℤ) ^ 2 * (p E : ℤ))
    (hWdef : W = ∏ y ∈ ((Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1)).offDiag,
      ((p y.1.1 : ℤ) * (y.1.2 : ℤ) - s y.1.1 - ((p y.2.1 : ℤ) * (y.2.2 : ℤ) - s y.2.1)).natAbs)
    (hW0 : W ≠ 0)
    (hQ : Q = (∏ E ∈ (Finset.range K).powerset, p E)
      * ∏ ℓ ∈ W.primeFactors \ (Finset.range K).powerset.image p, ℓ ^ W.factorization ℓ) :
    (∀ y ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      |(p y.1 : ℤ) * (y.2 : ℤ) - s y.1| ≤ (((K + H + 8 * K ^ 2) * M : ℕ) : ℤ)) ∧
    (∀ y ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      ∀ z ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1), y ≠ z →
      (p y.1 : ℤ) * (y.2 : ℤ) - s y.1 ≠ (p z.1 : ℤ) * (z.2 : ℤ) - s z.1) ∧
    0 < Q ∧
    Q ≤ M ^ (2 ^ K) * (2 * ((K + H + 8 * K ^ 2) * M)) ^ ((2 ^ K * H) * (2 ^ K * H)) ∧
    ∀ ℓ : ℕ, ℓ.Prime → M < ℓ → 2 * ((K + H + 8 * K ^ 2) * M) < ℓ →
      Nat.Coprime Q ℓ ∧
      ∀ y ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
        ∀ z ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1), y ≠ z →
        ¬ (ℓ : ℤ) ∣ ((p y.1 : ℤ) * (y.2 : ℤ) - s y.1) - ((p z.1 : ℤ) * (z.2 : ℤ) - s z.1) := by
  classical
  have hrabs : ∀ y ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      |(p y.1 : ℤ) * (y.2 : ℤ) - s y.1| ≤ (((K + H + 8 * K ^ 2) * M : ℕ) : ℤ) := by
    intro y hy
    obtain ⟨hyE, hyh⟩ := Finset.mem_product.mp hy
    obtain ⟨_, hpM, hsE⟩ := hp y.1 hyE
    have hh : (y.2 : ℤ) ≤ K + H := by
      have := (Finset.mem_Ico.mp hyh).2
      exact_mod_cast (by omega : y.2 ≤ K + H)
    have hpM' : (p y.1 : ℤ) ≤ M := by exact_mod_cast hpM
    have e1 : |(p y.1 : ℤ) * (y.2 : ℤ)| ≤ (M : ℤ) * (K + H) := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul hpM' hh (by positivity) (by positivity)
    have e2 : |s y.1| ≤ 8 * (K : ℤ) ^ 2 * M :=
      hsE.trans (mul_le_mul_of_nonneg_left hpM' (by positivity))
    calc |(p y.1 : ℤ) * (y.2 : ℤ) - s y.1| ≤ |(p y.1 : ℤ) * (y.2 : ℤ)| + |s y.1| := abs_sub _ _
      _ ≤ (M : ℤ) * (K + H) + 8 * (K : ℤ) ^ 2 * M := add_le_add e1 e2
      _ = (((K + H + 8 * K ^ 2) * M : ℕ) : ℤ) := by
          push_cast
          ring
  have hfac : ∀ y ∈ ((Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1)).offDiag,
      ((p y.1.1 : ℤ) * (y.1.2 : ℤ) - s y.1.1
        - ((p y.2.1 : ℤ) * (y.2.2 : ℤ) - s y.2.1)).natAbs ≠ 0 := by
    rw [hWdef] at hW0
    exact Finset.prod_ne_zero_iff.mp hW0
  have hdist : ∀ y ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      ∀ z ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1), y ≠ z →
      (p y.1 : ℤ) * (y.2 : ℤ) - s y.1 ≠ (p z.1 : ℤ) * (z.2 : ℤ) - s z.1 := by
    intro y hy z hz hne heq
    have := hfac (y, z) (Finset.mem_offDiag.mpr ⟨hy, hz, hne⟩)
    rw [Int.natAbs_ne_zero] at this
    exact this (sub_eq_zero.mpr heq)
  have hnat : ∀ y ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      ((p y.1 : ℤ) * (y.2 : ℤ) - s y.1).natAbs ≤ (K + H + 8 * K ^ 2) * M := by
    intro y hy
    have : ((((p y.1 : ℤ) * (y.2 : ℤ) - s y.1).natAbs : ℕ) : ℤ)
        ≤ (((K + H + 8 * K ^ 2) * M : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact hrabs y hy
    exact_mod_cast this
  have hdiff : ∀ y ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      ∀ z ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      ((p y.1 : ℤ) * (y.2 : ℤ) - s y.1 - ((p z.1 : ℤ) * (z.2 : ℤ) - s z.1)).natAbs
        ≤ 2 * ((K + H + 8 * K ^ 2) * M) := by
    intro y hy z hz
    have := Int.natAbs_sub_le ((p y.1 : ℤ) * (y.2 : ℤ) - s y.1) ((p z.1 : ℤ) * (z.2 : ℤ) - s z.1)
    have := hnat y hy
    have := hnat z hz
    omega
  have hM1 : 1 ≤ M := by
    obtain ⟨e1, e2, _⟩ := hp ∅ (Finset.empty_mem_powerset _)
    have := e1.pos
    omega
  have hDpos : 1 ≤ 2 * ((K + H + 8 * K ^ 2) * M) := by
    have : 1 ≤ (K + H + 8 * K ^ 2) * M := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega))
    omega
  have hWle : W ≤ (2 * ((K + H + 8 * K ^ 2) * M)) ^ ((2 ^ K * H) * (2 ^ K * H)) := by
    rw [hWdef]
    refine (Finset.prod_le_pow_card _ _ (2 * ((K + H + 8 * K ^ 2) * M)) ?_).trans ?_
    · intro y hy
      obtain ⟨hy1, hy2, _⟩ := Finset.mem_offDiag.mp hy
      exact hdiff y.1 hy1 y.2 hy2
    · refine Nat.pow_le_pow_right hDpos ?_
      rw [Finset.offDiag_card, Finset.card_product, Finset.card_powerset, Finset.card_range,
        Nat.card_Ico]
      have : K + H + 1 - (K + 1) = H := by omega
      rw [this]
      exact Nat.sub_le _ _
  have hWfdvd : (∏ ℓ ∈ W.primeFactors \ (Finset.range K).powerset.image p,
      ℓ ^ W.factorization ℓ) ∣ W := by
    have hWeq : W = ∏ ℓ ∈ W.primeFactors, ℓ ^ W.factorization ℓ :=
      (Nat.prod_factorization_pow_eq_self hW0).symm.trans
        (Nat.prod_factorization_eq_prod_primeFactors _)
    have h := Finset.prod_dvd_prod_of_subset
      (W.primeFactors \ (Finset.range K).powerset.image p)
      W.primeFactors (fun ℓ => ℓ ^ W.factorization ℓ) Finset.sdiff_subset
    rw [← hWeq] at h
    exact h
  have hWfle := Nat.le_of_dvd (Nat.pos_of_ne_zero hW0) hWfdvd
  have hprodle : ∏ E ∈ (Finset.range K).powerset, p E ≤ M ^ (2 ^ K) := by
    have := Finset.prod_le_pow_card (Finset.range K).powerset p M (fun E hE => (hp E hE).2.1)
    rwa [Finset.card_powerset, Finset.card_range] at this
  refine ⟨hrabs, hdist, ?_, ?_, ?_⟩
  · rw [hQ]
    exact Nat.mul_pos (Finset.prod_pos fun E hE => (hp E hE).1.pos)
      (Finset.prod_pos fun ℓ hℓ =>
        pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_sdiff.mp hℓ).1) _)
  · rw [hQ]
    exact Nat.mul_le_mul hprodle (hWfle.trans hWle)
  · intro ℓ hℓ hMℓ hDℓ
    constructor
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ]
      intro hdvd
      rw [hQ] at hdvd
      rcases (Nat.Prime.dvd_mul hℓ).mp hdvd with h | h
      · obtain ⟨E, hE, hE'⟩ := (Prime.dvd_finsetProd_iff hℓ.prime _).mp h
        have := (Nat.prime_dvd_prime_iff_eq hℓ (hp E hE).1).mp hE'
        have := (hp E hE).2.1
        omega
      · have hW' := h.trans hWfdvd
        rw [hWdef] at hW'
        obtain ⟨y, hy, hdy⟩ := (Prime.dvd_finsetProd_iff hℓ.prime _).mp hW'
        obtain ⟨hy1, hy2, _⟩ := Finset.mem_offDiag.mp hy
        have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero (hfac y hy)) hdy
        have h2 := hdiff y.1 hy1 y.2 hy2
        omega
    · intro y hy z hz hne hdvd
      have h0 : ((p y.1 : ℤ) * (y.2 : ℤ) - s y.1 - ((p z.1 : ℤ) * (z.2 : ℤ) - s z.1)).natAbs
          ≠ 0 := hfac (y, z) (Finset.mem_offDiag.mpr ⟨hy, hz, hne⟩)
      have h1 : ℓ ∣ ((p y.1 : ℤ) * (y.2 : ℤ) - s y.1
          - ((p z.1 : ℤ) * (z.2 : ℤ) - s z.1)).natAbs := Int.natCast_dvd.mp hdvd
      have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h1
      have h3 := hdiff y hy z hz
      omega


lemma exp_half_big (l : ℝ) (hl : 6 * 10 ^ 12 ≤ l) : 3 * l ^ 11 ≤ Real.exp (l / 2) := by
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have h := Real.pow_div_factorial_le_exp (x := l / 2) (by positivity) 12
  have hf : ((Nat.factorial 12 : ℕ) : ℝ) = 479001600 := by norm_num [Nat.factorial]
  rw [hf] at h
  have h2 : 3 * l ^ 11 ≤ (l / 2) ^ 12 / 479001600 := by
    rw [le_div_iff₀ (by norm_num)]
    have e : (l / 2) ^ 12 = l ^ 11 * l / 4096 := by ring
    rw [e]
    have h11 : 0 < l ^ 11 := by positivity
    have hl' : 3 * 479001600 * 4096 ≤ l := by linarith
    have := mul_le_mul_of_nonneg_left hl' h11.le
    linarith
  linarith

/-- The size comparisons at scale `l = log log log x`, for arbitrary admissible data. -/
lemma numeric3 (l : ℝ) (hl : 6 * 10 ^ 12 ≤ l) (K H M : ℕ)
    (hK : K = ⌊2 * Real.log l / Real.log 2⌋₊) (hH : H = ⌊l ^ 2⌋₊)
    (hM : M = ⌊Real.exp (l ^ 3)⌋₊) :
    0 < K ∧ (2 : ℝ) ^ K ≤ l ^ 2 ∧ l ^ 2 < 2 ^ (K + 1) ∧
    (M : ℝ) ≤ Real.exp (l ^ 3) ∧
    ((2 * ((K + H + 8 * K ^ 2) * M) : ℕ) : ℝ) ≤ Real.exp (Real.exp (l / 2)) ∧
    ((M ^ (2 ^ K) * (2 * ((K + H + 8 * K ^ 2) * M)) ^ ((2 ^ K * H) * (2 ^ K * H)) : ℕ) : ℝ)
      ≤ Real.exp (Real.exp (l / 2)) := by
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl
  have hl1 : 1 ≤ l := le_trans (by norm_num) hl
  have hE3 := exp_half_big l hl
  have hlogl : 0 < Real.log l := Real.log_pos (lt_of_lt_of_le (by norm_num) hl)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKle : (K : ℝ) ≤ 2 * Real.log l / Real.log 2 := by
    rw [hK]
    exact Nat.floor_le (by positivity)
  have hKlt : 2 * Real.log l / Real.log 2 < K + 1 := by
    rw [hK]
    exact Nat.lt_floor_add_one _
  have hF1 : (2 : ℝ) ^ K ≤ l ^ 2 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have := (le_div_iff₀ hlog2).mp hKle
    push_cast
    linarith
  have hF2 : l ^ 2 < (2 : ℝ) ^ (K + 1) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have := (div_lt_iff₀ hlog2).mp hKlt
    push_cast
    linarith
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h] at hF2
      norm_num at hF2
      nlinarith
    · exact h
  have hMP : (M : ℝ) ≤ Real.exp (l ^ 3) := by
    rw [hM]
    exact Nat.floor_le (Real.exp_pos _).le
  have hHle : (H : ℝ) ≤ l ^ 2 := by
    rw [hH]
    exact Nat.floor_le (by positivity)
  have hKl2 : (K : ℝ) ≤ l ^ 2 := by
    have h1 : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hl4 : l ^ 2 ≤ l ^ 4 := pow_le_pow_right₀ hl1 (by norm_num)
  have hK2 : (K : ℝ) ^ 2 ≤ l ^ 4 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg K) hKl2 2
    calc (K : ℝ) ^ 2 ≤ (l ^ 2) ^ 2 := this
      _ = l ^ 4 := by ring
  have hP0 : 0 < Real.exp (l ^ 3) := Real.exp_pos _
  have hl3 : l ≤ l ^ 3 := by
    calc l = l ^ 1 := (pow_one l).symm
      _ ≤ l ^ 3 := pow_le_pow_right₀ hl1 (by norm_num)
  have hexp1 : Real.exp (l / 2) ≤ Real.exp (l ^ 3) := Real.exp_le_exp.mpr (by linarith)
  have hpow11 : ∀ j : ℕ, j ≤ 11 → l ^ j ≤ l ^ 11 := fun j hj => pow_le_pow_right₀ hl1 hj
  have hl11 : 0 < l ^ 11 := by positivity
  have hpow10 : ∀ j : ℕ, j ≤ 10 → 8 * l ^ j ≤ l ^ 11 := by
    intro j hj
    have h1 : l ^ (j + 1) ≤ l ^ 11 := pow_le_pow_right₀ hl1 (by omega)
    have h2 : 0 < l ^ j := by positivity
    have h3 : (8 : ℝ) ≤ l := le_trans (by norm_num) hl
    have h4 : 8 * l ^ j ≤ l ^ j * l := by nlinarith
    rw [pow_succ] at h1
    linarith
  have hRM : (((K + H + 8 * K ^ 2) * M : ℕ) : ℝ) ≤ 10 * l ^ 4 * Real.exp (l ^ 3) := by
    push_cast
    have h1 : (K : ℝ) + H + 8 * (K : ℝ) ^ 2 ≤ 10 * l ^ 4 := by linarith
    exact mul_le_mul h1 hMP (Nat.cast_nonneg _) (by positivity)
  have h20 : 20 * l ^ 4 ≤ Real.exp (l / 2) := by
    have := hpow10 4 (by norm_num)
    have h0 : 0 < l ^ 4 := by positivity
    linarith
  have h2RM : (2 : ℝ) * (((K + H + 8 * K ^ 2) * M : ℕ) : ℝ) ≤ Real.exp (2 * l ^ 3) := by
    have e : Real.exp (2 * l ^ 3) = Real.exp (l ^ 3) * Real.exp (l ^ 3) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    calc (2 : ℝ) * (((K + H + 8 * K ^ 2) * M : ℕ) : ℝ) ≤ 20 * l ^ 4 * Real.exp (l ^ 3) := by
          linarith
      _ ≤ Real.exp (l ^ 3) * Real.exp (l ^ 3) :=
        mul_le_mul_of_nonneg_right (h20.trans hexp1) hP0.le
  have h2l3 : 2 * l ^ 3 ≤ Real.exp (l / 2) := by
    have := hpow10 3 (by norm_num)
    have h0 : 0 < l ^ 3 := by positivity
    linarith
  have h3l11 : Real.exp (3 * l ^ 11) ≤ Real.exp (Real.exp (l / 2)) := Real.exp_le_exp.mpr hE3
  refine ⟨hK0, hF1, hF2, hMP, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_ofNat]
    exact h2RM.trans (Real.exp_le_exp.mpr h2l3)
  · have hn : (((2 ^ K * H) * (2 ^ K * H) : ℕ) : ℝ) ≤ l ^ 8 := by
      push_cast
      have h1 : (2 : ℝ) ^ K * H ≤ l ^ 2 * l ^ 2 :=
        mul_le_mul hF1 hHle (Nat.cast_nonneg _) (by positivity)
      have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ K * H := by positivity
      calc (2 : ℝ) ^ K * H * ((2 : ℝ) ^ K * H) ≤ (l ^ 2 * l ^ 2) * (l ^ 2 * l ^ 2) :=
            mul_le_mul h1 h1 h0 (by positivity)
        _ = l ^ 8 := by ring
    have hA : ((M ^ (2 ^ K) : ℕ) : ℝ) ≤ Real.exp (l ^ 5) := by
      push_cast
      calc (M : ℝ) ^ (2 ^ K) ≤ (Real.exp (l ^ 3)) ^ (2 ^ K) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hMP _
        _ = Real.exp (((2 ^ K : ℕ) : ℝ) * l ^ 3) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (l ^ 5) := by
            refine Real.exp_le_exp.mpr ?_
            push_cast
            calc (2 : ℝ) ^ K * l ^ 3 ≤ l ^ 2 * l ^ 3 :=
                  mul_le_mul_of_nonneg_right hF1 (by positivity)
              _ = l ^ 5 := by ring
    have hB : (((2 * ((K + H + 8 * K ^ 2) * M)) ^ ((2 ^ K * H) * (2 ^ K * H)) : ℕ) : ℝ)
        ≤ Real.exp (2 * l ^ 11) := by
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
      calc ((2 : ℝ) * (((K + H + 8 * K ^ 2) * M : ℕ) : ℝ)) ^ ((2 ^ K * H) * (2 ^ K * H))
          ≤ (Real.exp (2 * l ^ 3)) ^ ((2 ^ K * H) * (2 ^ K * H)) :=
            pow_le_pow_left₀ (by positivity) h2RM _
        _ = Real.exp ((((2 ^ K * H) * (2 ^ K * H) : ℕ) : ℝ) * (2 * l ^ 3)) :=
            (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (2 * l ^ 11) := by
            refine Real.exp_le_exp.mpr ?_
            calc (((2 ^ K * H) * (2 ^ K * H) : ℕ) : ℝ) * (2 * l ^ 3) ≤ l ^ 8 * (2 * l ^ 3) :=
                  mul_le_mul_of_nonneg_right hn (by positivity)
              _ = 2 * l ^ 11 := by ring
    rw [Nat.cast_mul]
    calc ((M ^ (2 ^ K) : ℕ) : ℝ)
          * (((2 * ((K + H + 8 * K ^ 2) * M)) ^ ((2 ^ K * H) * (2 ^ K * H)) : ℕ) : ℝ)
        ≤ Real.exp (l ^ 5) * Real.exp (2 * l ^ 11) :=
          mul_le_mul hA hB (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (l ^ 5 + 2 * l ^ 11) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (3 * l ^ 11) := by
          refine Real.exp_le_exp.mpr ?_
          have := hpow11 5 (by norm_num)
          linarith
      _ ≤ Real.exp (Real.exp (l / 2)) := h3l11

/-- The weights on the near shifts: zero sum, absolute sum at most one, small square sum. -/
lemma weights (K H : ℕ) (hK : 0 < K) :
    ∑ a ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      ((-1 : ℝ) ^ a.1.card / 2 ^ a.2) = 0 ∧
    ∑ a ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      |((-1 : ℝ) ^ a.1.card / 2 ^ a.2)| ≤ 1 ∧
    ∑ a ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      ((-1 : ℝ) ^ a.1.card / 2 ^ a.2) ^ 2 ≤ 1 / 2 ^ K := by
  have hsign := OMA.R_Erdos69_erdos_69_R1_H1_R1.sign_sum K hK
  have hcardC : (((Finset.range K).powerset.card : ℕ) : ℝ) = 2 ^ K := by
    rw [Finset.card_powerset, Finset.card_range]
    push_cast
    rfl
  have habs : ∀ a : Finset ℕ × ℕ, |((-1 : ℝ) ^ a.1.card / 2 ^ a.2)| = 1 / 2 ^ a.2 := by
    intro a
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_product]
    have : ∀ E ∈ (Finset.range K).powerset, ∑ h ∈ Finset.Ico (K + 1) (K + H + 1),
        ((-1 : ℝ) ^ (E, h).1.card / 2 ^ (E, h).2)
        = (-1 : ℝ) ^ E.card * ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), 1 / (2 : ℝ) ^ h := by
      intro E _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hsign, zero_mul]
  · rw [Finset.sum_product]
    have : ∀ E ∈ (Finset.range K).powerset, ∑ h ∈ Finset.Ico (K + 1) (K + H + 1),
        |((-1 : ℝ) ^ (E, h).1.card / 2 ^ (E, h).2)|
        = ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), 1 / (2 : ℝ) ^ h := by
      intro E _
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [habs]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcardC, Finset.mul_sum]
    have e : ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), (2 : ℝ) ^ K * (1 / 2 ^ h)
        = ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), (2 : ℝ) ^ K / 2 ^ h :=
      Finset.sum_congr rfl fun h _ => by ring
    rw [e, OMA.R_Erdos69_erdos_69_R1_H1_R1.geom_one]
    have : (0 : ℝ) < 1 / 2 ^ H := by positivity
    linarith
  · rw [Finset.sum_product]
    have : ∀ E ∈ (Finset.range K).powerset, ∑ h ∈ Finset.Ico (K + 1) (K + H + 1),
        ((-1 : ℝ) ^ (E, h).1.card / 2 ^ (E, h).2) ^ 2
        = ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), 1 / ((2 : ℝ) ^ h) ^ 2 := by
      intro E _
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← sq_abs, habs, div_pow, one_pow]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcardC, Finset.mul_sum]
    have e : ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), (2 : ℝ) ^ K * (1 / (2 ^ h) ^ 2)
        = ∑ h ∈ Finset.Ico (K + 1) (K + H + 1), (2 : ℝ) ^ K / (2 ^ h) ^ 2 :=
      Finset.sum_congr rfl fun h _ => by ring
    rw [e, OMA.R_Erdos69_erdos_69_R1_H1_R1.geom_two]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1' : (0 : ℝ) < 1 / (2 ^ H) ^ 2 := by positivity
    have h2' : (0 : ℝ) < 2 ^ K := by positivity
    nlinarith

/-- The number of prime factors in a window as a sum of indicators over a fixed set of primes. -/
lemma card_window (z : ℤ) (hz : z ≠ 0) (R y : ℝ) :
    ((z.natAbs.primeFactors.filter (fun ℓ : ℕ => R < ℓ ∧ (ℓ : ℝ) ≤ y)).card : ℝ)
      = ∑ ℓ ∈ (Finset.range (⌊y⌋₊ + 1)).filter
          (fun ℓ : ℕ => ℓ.Prime ∧ R < ℓ ∧ (ℓ : ℝ) ≤ y),
        (if (ℓ : ℤ) ∣ z then (1 : ℝ) else 0) := by
  classical
  rw [Finset.sum_boole]
  congr 2
  ext ℓ
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2, _⟩, h3, h4⟩
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor h4), h1, h3, h4⟩, Int.natCast_dvd.mpr h2⟩
  · rintro ⟨⟨_, h1, h3, h4⟩, h2⟩
    exact ⟨⟨h1, Int.natCast_dvd.mp h2, Int.natAbs_ne_zero.mpr hz⟩, h3, h4⟩



/-- Recurrence for sums of products over subsets of a given size. -/
lemma pc_insert {R : Type*} [CommSemiring R] (f : ℕ → R) (s : Finset ℕ) (a : ℕ) (ha : a ∉ s)
    (j : ℕ) :
    ∑ D ∈ (insert a s).powersetCard (j + 1), ∏ i ∈ D, f i
      = ∑ D ∈ s.powersetCard (j + 1), ∏ i ∈ D, f i
        + f a * ∑ D ∈ s.powersetCard j, ∏ i ∈ D, f i := by
  classical
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union, Finset.sum_image, Finset.mul_sum]
  · congr 1
    refine Finset.sum_congr rfl fun D hD => ?_
    have haD : a ∉ D := fun h => ha ((Finset.mem_powersetCard.mp hD).1 h)
    rw [Finset.prod_insert haD]
  · intro D hD D' hD' h
    have haD : a ∉ D := fun h => ha ((Finset.mem_powersetCard.mp hD).1 h)
    have haD' : a ∉ D' := fun h => ha ((Finset.mem_powersetCard.mp hD').1 h)
    have := congrArg (fun t => t.erase a) h
    simpa [Finset.erase_insert haD, Finset.erase_insert haD'] using this
  · rw [Finset.disjoint_left]
    intro D hD hD'
    obtain ⟨D0, _, rfl⟩ := Finset.mem_image.mp hD'
    exact ha ((Finset.mem_powersetCard.mp hD).1 (Finset.mem_insert_self a D0))

lemma pc_zero {R : Type*} [CommSemiring R] (f : ℕ → R) (s : Finset ℕ) :
    ∑ D ∈ s.powersetCard 0, ∏ i ∈ D, f i = 1 := by
  simp

/-- Truncating the expansion of a product of unimodular-bounded factors `1 + g i` at subsets of
size `M`: the error is at most the sum over subsets of size `M + 1` of the products of norms. -/
lemma prod_trunc (g : ℕ → ℂ) (s : Finset ℕ) (hg : ∀ i ∈ s, ‖1 + g i‖ ≤ 1) :
    ∀ M : ℕ, ‖∏ i ∈ s, (1 + g i)
        - ∑ j ∈ Finset.range (M + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i‖
      ≤ ∑ D ∈ s.powersetCard (M + 1), ∏ i ∈ D, ‖g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro M
    have h1 : ∑ j ∈ Finset.range (M + 1), ∑ D ∈ (∅ : Finset ℕ).powersetCard j, ∏ i ∈ D, g i
        = 1 := by
      rw [Finset.sum_range_succ', Finset.sum_eq_zero]
      · simp
      · intro j _
        rw [Finset.powersetCard_eq_empty.mpr (by simp)]
        simp
    rw [h1, Finset.prod_empty, sub_self, norm_zero]
    exact Finset.sum_nonneg fun D _ => Finset.prod_nonneg fun i _ => norm_nonneg _
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hprod1 : ‖∏ i ∈ s, (1 + g i)‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
        (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    intro M
    rw [Finset.prod_insert ha, pc_insert (fun i => ‖g i‖) s a ha M]
    -- the truncated sum for the larger set
    have hT : ∑ j ∈ Finset.range (M + 1), ∑ D ∈ (insert a s).powersetCard j, ∏ i ∈ D, g i
        = ∑ j ∈ Finset.range (M + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i
          + g a * ∑ j ∈ Finset.range M, ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ' _ M, pc_zero, pc_zero, Finset.mul_sum,
        Finset.sum_congr rfl (fun j _ => pc_insert g s a ha j), Finset.sum_add_distrib]
      ring
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM
      have hT0 : ∑ j ∈ Finset.range (0 + 1), ∑ D ∈ (insert a s).powersetCard j, ∏ i ∈ D, g i
          = 1 := by simp
      have hT0' : ∑ j ∈ Finset.range (0 + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i = 1 := by
        simp
      rw [hT0]
      have e : (1 + g a) * ∏ i ∈ s, (1 + g i) - 1
          = (∏ i ∈ s, (1 + g i) - 1) + g a * ∏ i ∈ s, (1 + g i) := by ring
      rw [e]
      have h0 := ih' 0
      rw [hT0'] at h0
      have h1 : ‖g a * ∏ i ∈ s, (1 + g i)‖ ≤ ‖g a‖ * 1 := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hprod1 (norm_nonneg _)
      rw [pc_zero]
      calc ‖(∏ i ∈ s, (1 + g i) - 1) + g a * ∏ i ∈ s, (1 + g i)‖
          ≤ ‖∏ i ∈ s, (1 + g i) - 1‖ + ‖g a * ∏ i ∈ s, (1 + g i)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add h0 h1
    · obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      rw [hT]
      have e : (1 + g a) * ∏ i ∈ s, (1 + g i)
          - (∑ j ∈ Finset.range (M' + 1 + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i
            + g a * ∑ j ∈ Finset.range (M' + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i)
          = (∏ i ∈ s, (1 + g i)
              - ∑ j ∈ Finset.range (M' + 1 + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i)
            + g a * (∏ i ∈ s, (1 + g i)
              - ∑ j ∈ Finset.range (M' + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i) := by ring
      rw [e]
      have h1 := ih' (M' + 1)
      have h2 := ih' M'
      calc ‖(∏ i ∈ s, (1 + g i)
              - ∑ j ∈ Finset.range (M' + 1 + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i)
            + g a * (∏ i ∈ s, (1 + g i)
              - ∑ j ∈ Finset.range (M' + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i)‖
          ≤ ‖∏ i ∈ s, (1 + g i)
              - ∑ j ∈ Finset.range (M' + 1 + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i‖
            + ‖g a * (∏ i ∈ s, (1 + g i)
              - ∑ j ∈ Finset.range (M' + 1), ∑ D ∈ s.powersetCard j, ∏ i ∈ D, g i)‖ :=
            norm_add_le _ _
        _ ≤ _ := by
            rw [norm_mul]
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

lemma pow_succ_add_le (p x : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ x) (n : ℕ) :
    p ^ (n + 1) + (n + 1) * (x * p ^ n) ≤ (p + x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (p + x) ^ (n + 1 + 1) = (p + x) ^ (n + 1) * (p + x) := pow_succ _ _
    have h2 : (p ^ (n + 1) + (n + 1) * (x * p ^ n)) * (p + x)
        ≤ (p + x) ^ (n + 1) * (p + x) := mul_le_mul_of_nonneg_right ih (by linarith)
    have h3 : p ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1 : ℝ) * (x * p ^ (n + 1))
        ≤ (p ^ (n + 1) + (n + 1) * (x * p ^ n)) * (p + x) := by
      have e : (p ^ (n + 1) + (n + 1) * (x * p ^ n)) * (p + x)
          - (p ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1 : ℝ) * (x * p ^ (n + 1)))
          = (n + 1) * (x ^ 2 * p ^ n) := by
        push_cast
        ring
      have h0 : (0 : ℝ) ≤ (n + 1) * (x ^ 2 * p ^ n) := by positivity
      linarith
    rw [h1]
    exact h3.trans h2

/-- Elementary symmetric sums are at most the power of the sum divided by the factorial. -/
lemma esymm_le (x : ℕ → ℝ) (s : Finset ℕ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∀ j : ℕ, (j.factorial : ℝ) * ∑ D ∈ s.powersetCard j, ∏ i ∈ D, x i ≤ (∑ i ∈ s, x i) ^ j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [Finset.powersetCard_eq_empty.mpr (by simpa using hj)]
      simp
  | insert a s ha ih =>
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hp : 0 ≤ ∑ i ∈ s, x i :=
      Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [pc_insert x s a ha j', Finset.sum_insert ha]
      have h1 := ih' (j' + 1)
      have h2 := ih' j'
      have hfac : ((j' + 1).factorial : ℝ) = (j' + 1) * (j'.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have h3 : ((j' + 1).factorial : ℝ) * (x a * ∑ D ∈ s.powersetCard j', ∏ i ∈ D, x i)
          ≤ (j' + 1) * (x a * (∑ i ∈ s, x i) ^ j') := by
        rw [hfac]
        have : (j' + 1 : ℝ) * (j'.factorial : ℝ) * (x a * ∑ D ∈ s.powersetCard j', ∏ i ∈ D, x i)
            = (j' + 1) * (x a * ((j'.factorial : ℝ) * ∑ D ∈ s.powersetCard j', ∏ i ∈ D, x i)) := by
          ring
        rw [this]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hxa) (by positivity)
      have h4 := pow_succ_add_le (∑ i ∈ s, x i) (x a) hp hxa j'
      rw [mul_add, add_comm (x a) (∑ i ∈ s, x i)]
      linarith



/-- Integers of the progression in a further residue class modulo `m` coprime to `Q`. -/
lemma count_mod (L U Q b m c : ℕ) (hQ : 0 < Q) (hm : 0 < m) (hco : Nat.Coprime Q m)
    (hLU : L ≤ U + 1) :
    |((((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
        (fun n : ℕ => n % m = c % m)).card : ℝ)
      - (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ) / m| ≤ 4 := by
  obtain ⟨c', hc'⟩ := crt2 Q m b c hco
  have hfil : ((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
      (fun n : ℕ => n % m = c % m)
      = (Finset.Icc L U).filter (fun n => n % (Q * m) = c' % (Q * m)) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun n _ => hc' n
  rw [hfil]
  have h1 := ap_count L U (Q * m) c' (Nat.mul_pos hQ hm) hLU
  have h2 := ap_count L U Q b hQ hLU
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have e : ((U : ℝ) + 1 - L) / ((Q * m : ℕ) : ℝ) = ((U : ℝ) + 1 - L) / Q / m := by
    push_cast
    rw [div_div]
  rw [e] at h1
  have key : |(((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ) / m
      - ((U : ℝ) + 1 - L) / Q / m| ≤ 2 := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < m)]
    calc |(((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ)
          - ((U : ℝ) + 1 - L) / Q| / m ≤ 2 / m :=
          div_le_div_of_nonneg_right h2 (by linarith)
      _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hmR
      _ = 2 := by norm_num
  rw [abs_le] at h1 key ⊢
  constructor <;> linarith

/-- Joint moments of the local factors over the progression: exact independence modulo
distinct primes, up to a bounded error. -/
lemma moment_ind {𝕜 : Type*} [RCLike 𝕜] (L U Q b : ℕ) (hQ : 0 < Q) (hLU : L ≤ U + 1)
    (S : Finset (Finset ℕ × ℕ)) (r : Finset ℕ × ℕ → ℤ) (γ : Finset ℕ × ℕ → 𝕜) (D : Finset ℕ) :
    ∀ (m c : ℕ), 0 < m → Nat.Coprime Q m →
      (∀ ℓ ∈ D, ℓ.Prime ∧ Nat.Coprime Q ℓ ∧ Nat.Coprime m ℓ) →
      ‖∑ n ∈ ((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
            (fun n : ℕ => n % m = c % m),
          ∏ ℓ ∈ D, ∑ a ∈ S, γ a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : 𝕜) else 0)
        - ((((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ) / m : ℝ)
          * ∏ ℓ ∈ D, ((∑ a ∈ S, γ a) / (ℓ : 𝕜))‖
      ≤ 4 * (∑ a ∈ S, ‖γ a‖) ^ D.card := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    intro m c hm hco _
    simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_empty,
      pow_zero]
    have h := count_mod L U Q b m c hQ hm hco hLU
    have e : ((((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
        (fun n : ℕ => n % m = c % m)).card : 𝕜)
        - (((((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ) / m : ℝ) : 𝕜)
        = (((((((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
          (fun n : ℕ => n % m = c % m)).card : ℝ)
          - (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ) / m) : ℝ) : 𝕜) := by
      push_cast
      ring
    rw [e, RCLike.norm_ofReal]
    exact h
  | insert a D ha ih =>
    intro m c hm hco hD
    obtain ⟨hap, haQ, ham⟩ := hD a (Finset.mem_insert_self a D)
    have hD' : ∀ ℓ ∈ D, ℓ.Prime ∧ Nat.Coprime Q ℓ ∧ Nat.Coprime m ℓ :=
      fun ℓ hℓ => hD ℓ (Finset.mem_insert_of_mem hℓ)
    have hma : 0 < m * a := Nat.mul_pos hm hap.pos
    have hcoma : Nat.Coprime Q (m * a) := Nat.Coprime.mul_right hco haQ
    have hDma : ∀ ℓ ∈ D, ℓ.Prime ∧ Nat.Coprime Q ℓ ∧ Nat.Coprime (m * a) ℓ := by
      intro ℓ hℓ
      obtain ⟨h1, h2, h3⟩ := hD' ℓ hℓ
      refine ⟨h1, h2, Nat.Coprime.mul_left h3 ?_⟩
      refine (Nat.coprime_primes hap h1).mpr ?_
      intro h
      exact ha (h ▸ hℓ)
    -- split according to the active shift at the prime a
    have hsplit : ∑ n ∈ ((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
          (fun n : ℕ => n % m = c % m),
        ∏ ℓ ∈ insert a D, ∑ α ∈ S, γ α * (if (ℓ : ℤ) ∣ (n : ℤ) + r α then (1 : 𝕜) else 0)
        = ∑ α ∈ S, γ α * ∑ n ∈ (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
            (fun n : ℕ => n % m = c % m)).filter (fun n : ℕ => (a : ℤ) ∣ (n : ℤ) + r α),
          ∏ ℓ ∈ D, ∑ β ∈ S, γ β * (if (ℓ : ℤ) ∣ (n : ℤ) + r β then (1 : 𝕜) else 0) := by
      have h1 : ∀ n : ℕ,
          ∏ ℓ ∈ insert a D, ∑ α ∈ S, γ α * (if (ℓ : ℤ) ∣ (n : ℤ) + r α then (1 : 𝕜) else 0)
          = ∑ α ∈ S, γ α * ((if (a : ℤ) ∣ (n : ℤ) + r α then (1 : 𝕜) else 0)
            * ∏ ℓ ∈ D, ∑ β ∈ S, γ β * (if (ℓ : ℤ) ∣ (n : ℤ) + r β then (1 : 𝕜) else 0)) := by
        intro n
        rw [Finset.prod_insert ha, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        ring
      rw [Finset.sum_congr rfl (fun n _ => h1 n), Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      conv_lhs => rw [← Finset.mul_sum]
      conv_rhs => rw [Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [hsplit]
    -- each inner sum is over a single class modulo m * a
    have hinner : ∀ α ∈ S, ∃ c' : ℕ,
        (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
          (fun n : ℕ => n % m = c % m)).filter (fun n : ℕ => (a : ℤ) ∣ (n : ℤ) + r α)
        = ((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
          (fun n : ℕ => n % (m * a) = c' % (m * a)) := by
      intro α _
      obtain ⟨c', hc'⟩ := crt2 m a c ((-(r α)) % (a : ℤ)).toNat ham
      refine ⟨c', ?_⟩
      rw [Finset.filter_filter]
      refine Finset.filter_congr fun n _ => ?_
      rw [dvd_iff_mod a n (r α) hap.pos]
      exact hc' n
    have hbound : ∀ α ∈ S,
        ‖∑ n ∈ (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
            (fun n : ℕ => n % m = c % m)).filter (fun n : ℕ => (a : ℤ) ∣ (n : ℤ) + r α),
          ∏ ℓ ∈ D, ∑ β ∈ S, γ β * (if (ℓ : ℤ) ∣ (n : ℤ) + r β then (1 : 𝕜) else 0)
          - ((((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ) / (m * a : ℕ) : ℝ)
            * ∏ ℓ ∈ D, ((∑ β ∈ S, γ β) / (ℓ : 𝕜))‖
        ≤ 4 * (∑ β ∈ S, ‖γ β‖) ^ D.card := by
      intro α hα
      obtain ⟨c', hc'⟩ := hinner α hα
      rw [hc']
      exact ih (m * a) c' hma hcoma hDma
    have hmain : (((((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ) / m : ℝ) : 𝕜)
        * ∏ ℓ ∈ insert a D, ((∑ β ∈ S, γ β) / (ℓ : 𝕜))
        = ∑ α ∈ S, γ α * ((((((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ)
            / (m * a : ℕ) : ℝ) : 𝕜) * ∏ ℓ ∈ D, ((∑ β ∈ S, γ β) / (ℓ : 𝕜))) := by
      rw [Finset.prod_insert ha, ← Finset.sum_mul]
      have ham0 : (a : 𝕜) ≠ 0 := by exact_mod_cast hap.ne_zero
      have hm0 : (m : 𝕜) ≠ 0 := by exact_mod_cast hm.ne'
      push_cast
      field_simp
    rw [hmain, ← Finset.sum_sub_distrib]
    calc ‖∑ α ∈ S, (γ α * ∑ n ∈ (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
              (fun n : ℕ => n % m = c % m)).filter (fun n : ℕ => (a : ℤ) ∣ (n : ℤ) + r α),
            ∏ ℓ ∈ D, ∑ β ∈ S, γ β * (if (ℓ : ℤ) ∣ (n : ℤ) + r β then (1 : 𝕜) else 0)
          - γ α * ((((((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ)
            / (m * a : ℕ) : ℝ) : 𝕜) * ∏ ℓ ∈ D, ((∑ β ∈ S, γ β) / (ℓ : 𝕜))))‖
        ≤ ∑ α ∈ S, ‖γ α‖ * (4 * (∑ β ∈ S, ‖γ β‖) ^ D.card) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α hα => ?_)
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_left (hbound α hα) (norm_nonneg _)
      _ = 4 * (∑ a ∈ S, ‖γ a‖) ^ (insert a D).card := by
          rw [← Finset.sum_mul, Finset.card_insert_of_notMem ha, pow_succ]
          ring


/-- Joint moments over the whole progression. -/
lemma moment1 {𝕜 : Type*} [RCLike 𝕜] (L U Q b : ℕ) (hQ : 0 < Q) (hLU : L ≤ U + 1)
    (S : Finset (Finset ℕ × ℕ)) (r : Finset ℕ × ℕ → ℤ) (γ : Finset ℕ × ℕ → 𝕜) (D : Finset ℕ)
    (hD : ∀ ℓ ∈ D, ℓ.Prime ∧ Nat.Coprime Q ℓ) :
    ‖∑ n ∈ (Finset.Icc L U).filter (fun n => n % Q = b % Q),
        ∏ ℓ ∈ D, ∑ a ∈ S, γ a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : 𝕜) else 0)
      - (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : 𝕜)
        * ∏ ℓ ∈ D, ((∑ a ∈ S, γ a) / (ℓ : 𝕜))‖
    ≤ 4 * (∑ a ∈ S, ‖γ a‖) ^ D.card := by
  have h := moment_ind (𝕜 := 𝕜) L U Q b hQ hLU S r γ D 1 0 Nat.one_pos (Nat.coprime_one_right Q)
    (fun ℓ hℓ => ⟨(hD ℓ hℓ).1, (hD ℓ hℓ).2, Nat.coprime_one_left ℓ⟩)
  have hfil : ((Finset.Icc L U).filter (fun n => n % Q = b % Q)).filter
      (fun n : ℕ => n % 1 = 0 % 1) = (Finset.Icc L U).filter (fun n => n % Q = b % Q) :=
    Finset.filter_true_of_mem fun n _ => by simp [Nat.mod_one]
  rw [hfil] at h
  simpa using h

/-- The phase of a sum of weights over the shifts divisible by `ℓ`, when at most one shift is
divisible. -/
lemma local_factor (S : Finset (Finset ℕ × ℕ)) (r : Finset ℕ × ℕ → ℤ) (wt : Finset ℕ × ℕ → ℝ)
    (q : ℝ) (ℓ n : ℕ)
    (hsep : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → ¬ (ℓ : ℤ) ∣ r a - r c) :
    Complex.exp (2 * Real.pi * Complex.I *
        ((q * ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) : ℝ) : ℂ))
      = 1 + ∑ a ∈ S, (Complex.exp (2 * Real.pi * Complex.I * ((q * wt a : ℝ) : ℂ)) - 1)
          * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0) := by
  classical
  by_cases h : ∃ a ∈ S, (ℓ : ℤ) ∣ (n : ℤ) + r a
  · obtain ⟨a0, ha0, hact⟩ := h
    have hother : ∀ c ∈ S, c ≠ a0 → ¬ (ℓ : ℤ) ∣ (n : ℤ) + r c := by
      intro c hc hne hc'
      apply hsep a0 ha0 c hc (Ne.symm hne)
      have := dvd_sub hact hc'
      simpa using this
    have e1 : ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) = wt a0 := by
      rw [Finset.sum_eq_single a0]
      · rw [if_pos hact, mul_one]
      · intro c hc hne
        rw [if_neg (hother c hc hne), mul_zero]
      · intro h
        exact absurd ha0 h
    have e2 : ∑ a ∈ S, (Complex.exp (2 * Real.pi * Complex.I * ((q * wt a : ℝ) : ℂ)) - 1)
          * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0)
        = Complex.exp (2 * Real.pi * Complex.I * ((q * wt a0 : ℝ) : ℂ)) - 1 := by
      rw [Finset.sum_eq_single a0]
      · rw [if_pos hact, mul_one]
      · intro c hc hne
        rw [if_neg (hother c hc hne), mul_zero]
      · intro h
        exact absurd ha0 h
    rw [e1, e2]
    ring
  · push Not at h
    have e1 : ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [if_neg (h a ha), mul_zero]
    have e2 : ∑ a ∈ S, (Complex.exp (2 * Real.pi * Complex.I * ((q * wt a : ℝ) : ℂ)) - 1)
          * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [if_neg (h a ha), mul_zero]
    rw [e1, e2]
    simp

/-- The Fourier coefficient of a product of local factors over a progression: comparison with
the independent model, truncating the expansion of the product at subsets of size `M`. -/
lemma fourier_bound (L U Q b : ℕ) (hQ : 0 < Q) (hLU : L ≤ U + 1)
    (S : Finset (Finset ℕ × ℕ)) (r : Finset ℕ × ℕ → ℤ) (γ : Finset ℕ × ℕ → ℂ) (P : Finset ℕ)
    (M : ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime ∧ Nat.Coprime Q ℓ)
    (hunit : ∀ n ∈ (Finset.Icc L U).filter (fun n => n % Q = b % Q), ∀ ℓ ∈ P,
      ‖1 + ∑ a ∈ S, γ a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0)‖ ≤ 1)
    (hmodel : ∀ ℓ ∈ P, ‖1 + (∑ a ∈ S, γ a) / (ℓ : ℂ)‖ ≤ 1) :
    ‖∑ n ∈ (Finset.Icc L U).filter (fun n => n % Q = b % Q),
        ∏ ℓ ∈ P, (1 + ∑ a ∈ S, γ a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0))‖
      ≤ (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ)
          * ‖∏ ℓ ∈ P, (1 + (∑ a ∈ S, γ a) / (ℓ : ℂ))‖
        + 2 * (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ)
          * ((∑ a ∈ S, ‖γ a‖) ^ (M + 1) * ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, (1 : ℝ) / ℓ)
        + 4 * ∑ j ∈ Finset.range (M + 2), (P.card.choose j : ℝ) * (∑ a ∈ S, ‖γ a‖) ^ j := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : Finset ℕ, N = (Finset.Icc L U).filter (fun n => n % Q = b % Q) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∑ a ∈ S, ‖γ a‖ := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℂ, Γ = ∑ a ∈ S, γ a := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℂ, ∀ ℓ n,
      g ℓ n = ∑ a ∈ S, γ a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0) :=
    ⟨_, fun _ _ => rfl⟩
  rw [← hN] at hunit ⊢
  rw [← hG, ← hΓ]
  rw [← hΓ] at hmodel
  simp only [← hg] at hunit ⊢
  have hG0 : 0 ≤ G := by rw [hG]; exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hΓG : ‖Γ‖ ≤ G := by rw [hΓ, hG]; exact norm_sum_le _ _
  have hNn : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  -- moments
  have hmom : ∀ D ⊆ P, ‖∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n - (N.card : ℂ) * ∏ ℓ ∈ D, (Γ / (ℓ : ℂ))‖
      ≤ 4 * G ^ D.card := by
    intro D hD
    have := moment1 (𝕜 := ℂ) L U Q b hQ hLU S r γ D (fun ℓ hℓ => hP ℓ (hD hℓ))
    rw [← hN, ← hG, ← hΓ] at this
    simp only [← hg] at this
    exact this
  -- the real majorant
  have hmaj : ∀ D ⊆ P, ∑ n ∈ N, ∏ ℓ ∈ D, ‖g ℓ n‖
      ≤ (N.card : ℝ) * (G ^ D.card * ∏ ℓ ∈ D, (1 : ℝ) / ℓ) + 4 * G ^ D.card := by
    intro D hD
    have h := moment1 (𝕜 := ℝ) L U Q b hQ hLU S r (fun a => ‖γ a‖) D (fun ℓ hℓ => hP ℓ (hD hℓ))
    rw [← hN] at h
    simp only [norm_norm] at h
    rw [← hG] at h
    have hle : ∑ n ∈ N, ∏ ℓ ∈ D, ‖g ℓ n‖
        ≤ ∑ n ∈ N, ∏ ℓ ∈ D, ∑ a ∈ S, ‖γ a‖ * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun n _ => Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
      intro ℓ _
      rw [hg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul]
      split_ifs <;> simp
    have hprod : ∏ ℓ ∈ D, (G / (ℓ : ℝ)) = G ^ D.card * ∏ ℓ ∈ D, (1 : ℝ) / ℓ := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      ring
    rw [hprod, Real.norm_eq_abs, abs_le] at h
    linarith [h.2]
  -- truncation for each n
  have htrunc : ∀ n ∈ N, ‖∏ ℓ ∈ P, (1 + g ℓ n)
      - ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, g ℓ n‖
      ≤ ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, ‖g ℓ n‖ := fun n hn =>
    prod_trunc (fun ℓ => g ℓ n) P (hunit n hn) M
  have htrunc' : ‖∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
      - ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, (Γ / (ℓ : ℂ))‖
      ≤ ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, ‖Γ / (ℓ : ℂ)‖ :=
    prod_trunc (fun ℓ => Γ / (ℓ : ℂ)) P hmodel M
  have hsub : ∀ j, ∀ D ∈ P.powersetCard j, D ⊆ P ∧ D.card = j :=
    fun j D hD => Finset.mem_powersetCard.mp hD
  -- bound on the model remainder
  have hmodrem : ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, ‖Γ / (ℓ : ℂ)‖
      ≤ G ^ (M + 1) * ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, (1 : ℝ) / ℓ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun D hD => ?_
    obtain ⟨_, hcard⟩ := hsub _ D hD
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun ℓ _ => ?_
    rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hΓG (by positivity)
  -- bound on the summed remainders
  have hrem : ∑ n ∈ N, ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, ‖g ℓ n‖
      ≤ (N.card : ℝ) * (G ^ (M + 1) * ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, (1 : ℝ) / ℓ)
        + 4 * ((P.card.choose (M + 1) : ℝ) * G ^ (M + 1)) := by
    rw [Finset.sum_comm]
    calc ∑ D ∈ P.powersetCard (M + 1), ∑ n ∈ N, ∏ ℓ ∈ D, ‖g ℓ n‖
        ≤ ∑ D ∈ P.powersetCard (M + 1),
            ((N.card : ℝ) * (G ^ (M + 1) * ∏ ℓ ∈ D, (1 : ℝ) / ℓ) + 4 * G ^ (M + 1)) := by
          refine Finset.sum_le_sum fun D hD => ?_
          obtain ⟨hDP, hcard⟩ := hsub _ D hD
          have := hmaj D hDP
          rw [hcard] at this
          exact this
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
            ← Finset.mul_sum, ← Finset.mul_sum]
          ring
  -- the error in the main terms
  have hθ : ‖∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j,
        (∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n - (N.card : ℂ) * ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)))‖
      ≤ 4 * ∑ j ∈ Finset.range (M + 1), (P.card.choose j : ℝ) * G ^ j := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ D ∈ P.powersetCard j,
          ‖∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n - (N.card : ℂ) * ∏ ℓ ∈ D, (Γ / (ℓ : ℂ))‖
        ≤ ∑ _D ∈ P.powersetCard j, 4 * G ^ j := by
          refine Finset.sum_le_sum fun D hD => ?_
          obtain ⟨hDP, hcard⟩ := hsub _ D hD
          have := hmom D hDP
          rw [hcard] at this
          exact this
      _ = 4 * ((P.card.choose j : ℝ) * G ^ j) := by
          rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
          ring
  -- algebraic decomposition
  have hdecomp : ∑ n ∈ N, ∏ ℓ ∈ P, (1 + g ℓ n)
      = (N.card : ℂ) * ∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
        - (N.card : ℂ) * (∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
            - ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)))
        + ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j,
            (∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n - (N.card : ℂ) * ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)))
        + ∑ n ∈ N, (∏ ℓ ∈ P, (1 + g ℓ n)
            - ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, g ℓ n) := by
    have e1 : ∑ n ∈ N, ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, g ℓ n
        = ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    have e2 : ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j,
          (∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n - (N.card : ℂ) * ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)))
        = ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n
          - (N.card : ℂ) * ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j,
              ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [e2, Finset.sum_sub_distrib, e1]
    ring
  rw [hdecomp]
  have hn1 : ‖(N.card : ℂ) * ∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))‖
      = (N.card : ℝ) * ‖∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))‖ := by
    rw [norm_mul, Complex.norm_natCast]
  have hn2 : ‖(N.card : ℂ) * (∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
        - ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)))‖
      ≤ (N.card : ℝ) * (G ^ (M + 1) * ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, (1 : ℝ) / ℓ) := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (htrunc'.trans hmodrem) hNn
  have hn4 : ‖∑ n ∈ N, (∏ ℓ ∈ P, (1 + g ℓ n)
        - ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, g ℓ n)‖
      ≤ (N.card : ℝ) * (G ^ (M + 1) * ∑ D ∈ P.powersetCard (M + 1), ∏ ℓ ∈ D, (1 : ℝ) / ℓ)
        + 4 * ((P.card.choose (M + 1) : ℝ) * G ^ (M + 1)) :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum htrunc)).trans hrem
  have hchoose : ∑ j ∈ Finset.range (M + 2), (P.card.choose j : ℝ) * G ^ j
      = ∑ j ∈ Finset.range (M + 1), (P.card.choose j : ℝ) * G ^ j
        + (P.card.choose (M + 1) : ℝ) * G ^ (M + 1) := Finset.sum_range_succ _ _
  rw [hchoose]
  have t1 := norm_add_le
    ((N.card : ℂ) * ∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
        - (N.card : ℂ) * (∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
            - ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, (Γ / (ℓ : ℂ)))
        + ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j,
            (∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n - (N.card : ℂ) * ∏ ℓ ∈ D, (Γ / (ℓ : ℂ))))
    (∑ n ∈ N, (∏ ℓ ∈ P, (1 + g ℓ n)
            - ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, g ℓ n))
  have t2 := norm_add_le
    ((N.card : ℂ) * ∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
        - (N.card : ℂ) * (∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
            - ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, (Γ / (ℓ : ℂ))))
    (∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j,
            (∑ n ∈ N, ∏ ℓ ∈ D, g ℓ n - (N.card : ℂ) * ∏ ℓ ∈ D, (Γ / (ℓ : ℂ))))
  have t3 := norm_sub_le
    ((N.card : ℂ) * ∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ)))
    ((N.card : ℂ) * (∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))
            - ∑ j ∈ Finset.range (M + 1), ∑ D ∈ P.powersetCard j, ∏ ℓ ∈ D, (Γ / (ℓ : ℂ))))
  rw [hn1] at t3
  linarith


/-- If the exponential sum of `Y` over `N` is small, then `Y` is far from the integers on a
positive proportion of `N`. -/
lemma prop_of_fourier (N : Finset ℕ) (Y : ℕ → ℝ) (hN : N.Nonempty)
    (hF : ‖∑ n ∈ N, Complex.exp (2 * Real.pi * Complex.I * ((Y n : ℝ) : ℂ))‖ ≤ N.card / 10) :
    ∃ A : Finset ℕ, A.Nonempty ∧ A ⊆ N ∧ (N.card : ℝ) ≤ 10 * A.card ∧
      ∀ n ∈ A, ∀ z : ℤ, 1 / 10 ≤ |Y n - z| := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = N.filter (fun n => ∀ z : ℤ, 1 / 10 ≤ |Y n - z|) :=
    ⟨_, rfl⟩
  have hAN : A ⊆ N := by rw [hA]; exact Finset.filter_subset _ _
  have hNpos : (0 : ℝ) < N.card := by exact_mod_cast Finset.card_pos.mpr hN
  have hre : ∀ n, (Complex.exp (2 * Real.pi * Complex.I * ((Y n : ℝ) : ℂ))).re
      = Real.cos (2 * Real.pi * Y n) := by
    intro n
    have e : (2 * Real.pi * Complex.I * ((Y n : ℝ) : ℂ) : ℂ)
        = ((2 * Real.pi * Y n : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_ofReal_mul_I_re]
  have hpi := Real.pi_gt_three
  have hpi' : Real.pi < 3.15 := Real.pi_lt_d2
  have hgood : ∀ n ∈ N, n ∉ A → (4 / 5 : ℝ) ≤ Real.cos (2 * Real.pi * Y n) := by
    intro n hn hnA
    have : ¬ ∀ z : ℤ, 1 / 10 ≤ |Y n - z| := fun h => hnA (by
      rw [hA]
      exact Finset.mem_filter.mpr ⟨hn, h⟩)
    push Not at this
    obtain ⟨z, hz⟩ := this
    have hcos : Real.cos (2 * Real.pi * Y n) = Real.cos (2 * Real.pi * (Y n - z)) := by
      have e : 2 * Real.pi * (Y n - z) = 2 * Real.pi * Y n - z * (2 * Real.pi) := by ring
      rw [e, Real.cos_sub_int_mul_two_pi]
    rw [hcos]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (Y n - z))
    have h2 : (2 * Real.pi * (Y n - z)) ^ 2 ≤ (2 * Real.pi * (1 / 10)) ^ 2 := by
      rw [← sq_abs (2 * Real.pi * (Y n - z))]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      exact mul_le_mul_of_nonneg_left hz.le (by positivity)
    have h3 : (2 * Real.pi * (1 / 10)) ^ 2 ≤ 2 / 5 := by nlinarith
    linarith
  have hall : ∀ n, (-1 : ℝ) ≤ Real.cos (2 * Real.pi * Y n) := fun n => Real.neg_one_le_cos _
  by_cases hbig : (N.card : ℝ) ≤ 10 * A.card
  · refine ⟨A, ?_, hAN, hbig, ?_⟩
    · refine Finset.card_pos.mp ?_
      have : (0 : ℝ) < A.card := by linarith
      exact_mod_cast this
    · intro n hn
      rw [hA] at hn
      exact (Finset.mem_filter.mp hn).2
  · exfalso
    rw [not_le] at hbig
    have hsum : (∑ n ∈ N, Complex.exp (2 * Real.pi * Complex.I * ((Y n : ℝ) : ℂ))).re
        = ∑ n ∈ N, Real.cos (2 * Real.pi * Y n) := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun n _ => hre n
    have hlow : (4 / 5 : ℝ) * (N.card - A.card) - A.card
        ≤ ∑ n ∈ N, Real.cos (2 * Real.pi * Y n) := by
      rw [← Finset.sum_sdiff hAN]
      have h1 : (4 / 5 : ℝ) * (N.card - A.card) ≤ ∑ n ∈ N \ A, Real.cos (2 * Real.pi * Y n) := by
        have hc : ((N \ A).card : ℝ) = N.card - A.card := by
          rw [Finset.card_sdiff_of_subset hAN, Nat.cast_sub (Finset.card_le_card hAN)]
        rw [← hc, mul_comm, ← nsmul_eq_mul]
        refine Finset.card_nsmul_le_sum _ _ _ fun n hn => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hn
        exact hgood n h1 h2
      have h2 : -(A.card : ℝ) ≤ ∑ n ∈ A, Real.cos (2 * Real.pi * Y n) := by
        have : ∑ _n ∈ A, (-1 : ℝ) ≤ ∑ n ∈ A, Real.cos (2 * Real.pi * Y n) :=
          Finset.sum_le_sum fun n _ => hall n
        rw [Finset.sum_const, nsmul_eq_mul] at this
        linarith
      linarith
    have hle := Complex.re_le_norm (∑ n ∈ N, Complex.exp (2 * Real.pi * Complex.I * ((Y n : ℝ) : ℂ)))
    rw [hsum] at hle
    have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    linarith

/-- Decay of the model product: each factor with a large enough prime loses a definite amount. -/
lemma prod_model_bound (P P' : Finset ℕ) (Γ : ℂ) (ρ : ℝ) (_hρ : 0 < ρ) (hre : Γ.re ≤ -ρ)
    (hsub : P' ⊆ P) (hsmall : ∀ ℓ ∈ P, ‖1 + Γ / (ℓ : ℂ)‖ ≤ 1)
    (hbig : ∀ ℓ ∈ P', 0 < ℓ ∧ ‖Γ‖ ^ 2 ≤ ρ * ℓ) :
    ‖∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))‖ ^ 2 ≤ Real.exp (-(ρ * ∑ ℓ ∈ P', (1 : ℝ) / ℓ)) := by
  classical
  have h1 : ‖∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))‖ ≤ ∏ ℓ ∈ P', ‖1 + Γ / (ℓ : ℂ)‖ := by
    rw [norm_prod, ← Finset.prod_sdiff hsub]
    have : ∏ ℓ ∈ P \ P', ‖1 + Γ / (ℓ : ℂ)‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _)
        (fun ℓ hℓ => hsmall ℓ (Finset.mem_sdiff.mp hℓ).1)
    have h0 : 0 ≤ ∏ ℓ ∈ P', ‖1 + Γ / (ℓ : ℂ)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    calc (∏ ℓ ∈ P \ P', ‖1 + Γ / (ℓ : ℂ)‖) * ∏ ℓ ∈ P', ‖1 + Γ / (ℓ : ℂ)‖
        ≤ 1 * ∏ ℓ ∈ P', ‖1 + Γ / (ℓ : ℂ)‖ := mul_le_mul_of_nonneg_right this h0
      _ = _ := one_mul _
  have h2 : ∀ ℓ ∈ P', ‖1 + Γ / (ℓ : ℂ)‖ ^ 2 ≤ Real.exp (-(ρ * ((1 : ℝ) / ℓ))) := by
    intro ℓ hℓ
    obtain ⟨hpos, hb⟩ := hbig ℓ hℓ
    have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hpos
    have hrepart : (1 + Γ / (ℓ : ℂ)).re = 1 + Γ.re / ℓ := by
      simp [Complex.div_natCast_re]
    have himpart : (1 + Γ / (ℓ : ℂ)).im = Γ.im / ℓ := by
      simp [Complex.div_natCast_im]
    have hsq : ‖1 + Γ / (ℓ : ℂ)‖ ^ 2 = (1 + Γ.re / ℓ) ^ 2 + (Γ.im / ℓ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hrepart, himpart]
      ring
    have hΓsq : ‖Γ‖ ^ 2 = Γ.re ^ 2 + Γ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hexpand : (1 + Γ.re / ℓ) ^ 2 + (Γ.im / ℓ) ^ 2
        = 1 + 2 * Γ.re / ℓ + ‖Γ‖ ^ 2 / (ℓ : ℝ) ^ 2 := by
      rw [hΓsq]
      field_simp
      ring
    have hb' : ‖Γ‖ ^ 2 / (ℓ : ℝ) ^ 2 ≤ ρ / ℓ := by
      rw [div_le_div_iff₀ (by positivity) hℓR]
      nlinarith
    have hre' : 2 * Γ.re / ℓ ≤ -(2 * ρ) / ℓ :=
      div_le_div_of_nonneg_right (by linarith) hℓR.le
    have hfinal : ‖1 + Γ / (ℓ : ℂ)‖ ^ 2 ≤ 1 - ρ / ℓ := by
      rw [hsq, hexpand]
      have e : -(2 * ρ) / (ℓ : ℝ) = -2 * (ρ / ℓ) := by ring
      linarith
    have hexp := Real.add_one_le_exp (-(ρ * ((1 : ℝ) / ℓ)))
    have e2 : ρ * ((1 : ℝ) / ℓ) = ρ / ℓ := by ring
    linarith
  calc ‖∏ ℓ ∈ P, (1 + Γ / (ℓ : ℂ))‖ ^ 2
      ≤ (∏ ℓ ∈ P', ‖1 + Γ / (ℓ : ℂ)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ∏ ℓ ∈ P', ‖1 + Γ / (ℓ : ℂ)‖ ^ 2 := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ ℓ ∈ P', Real.exp (-(ρ * ((1 : ℝ) / ℓ))) :=
        Finset.prod_le_prod (fun _ _ => by positivity) h2
    _ = Real.exp (-(ρ * ∑ ℓ ∈ P', (1 : ℝ) / ℓ)) := by
        rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]


lemma pow_lin (j : ℕ) (hj : 20 ≤ j) : (16 * (j + 2)) ^ 2 ≤ 2 ^ (j + 2) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h1 : (16 * (j + 1 + 2)) ^ 2 ≤ 2 * (16 * (j + 2)) ^ 2 := by nlinarith
    calc (16 * (j + 1 + 2)) ^ 2 ≤ 2 * (16 * (j + 2)) ^ 2 := h1
      _ ≤ 2 * 2 ^ (j + 2) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (j + 1 + 2) := by ring

/-- Chebyshev lower bound on a block: the primes in `(2 ^ j, 2 ^ (j + 2)]` have reciprocal sum
at least `1 / (4 (j + 2))`. -/
lemma block_lower (j : ℕ) (hj : 20 ≤ j) :
    (1 : ℝ) / (4 * (j + 2))
      ≤ ∑ ℓ ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 2))).filter Nat.Prime, (1 : ℝ) / ℓ := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpl := pow_lin j hj
  have hth := Chebyshev.theta_ge (2 ^ (j + 2))
  have hth2 := Chebyshev.theta_le_log4_mul_x (x := (((2 ^ j : ℕ)) : ℝ)) (by positivity)
  rw [Chebyshev.theta, Nat.floor_natCast] at hth hth2
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hnR : (((2 ^ (j + 2) : ℕ)) : ℝ) = 4 * 2 ^ j := by
    push_cast
    ring
  have hjR : (((2 ^ j : ℕ)) : ℝ) = 2 ^ j := by push_cast; ring
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  -- split the sum defining theta
  have hunion : (Finset.Ioc 0 (2 ^ (j + 2))).filter (fun p => p.Prime)
      = (Finset.Ioc 0 (2 ^ j)).filter (fun p => p.Prime)
        ∪ (Finset.Ioc (2 ^ j) (2 ^ (j + 2))).filter Nat.Prime := by
    rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))]
  have hdisj : Disjoint ((Finset.Ioc 0 (2 ^ j)).filter (fun p => p.Prime))
      ((Finset.Ioc (2 ^ j) (2 ^ (j + 2))).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have a1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [hunion, Finset.sum_union hdisj] at hth
  have hblock : ∑ ℓ ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 2))).filter Nat.Prime, Real.log (ℓ : ℝ)
      ≤ (((Finset.Ioc (2 ^ j) (2 ^ (j + 2))).filter Nat.Prime).card : ℝ)
        * ((j + 2) * Real.log 2) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun ℓ hℓ => ?_
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hℓ
    have a3 := (Finset.mem_Ioc.mp a1).2
    have a4 : (ℓ : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by exact_mod_cast a3
    have a5 := Real.log_le_log (by exact_mod_cast a2.pos) a4
    rw [Real.log_pow] at a5
    push_cast at a5
    exact a5
  -- the error terms
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (((2 ^ (j + 2) : ℕ)) : ℝ) := ⟨_, rfl⟩
  rw [← hn] at hth
  have hn4 : n = 4 * 2 ^ j := by rw [hn, hnR]
  have hn0 : 0 ≤ n := by rw [hn4]; positivity
  have hn1 : 1 ≤ n := by
    rw [hn4]
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    linarith
  have hsqrt : 16 * ((j : ℝ) + 2) ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    have : (((16 * (j + 2)) ^ 2 : ℕ) : ℝ) ≤ (((2 ^ (j + 2) : ℕ)) : ℝ) := by exact_mod_cast hpl
    rw [hn]
    push_cast at this ⊢
    exact this
  have hsq := Real.mul_self_sqrt hn0
  have hsqrt0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hlogn : Real.log n = (j + 2) * Real.log 2 := by
    rw [hn]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have h16 : Real.sqrt n * (16 * ((j : ℝ) + 2)) ≤ n := by
    calc Real.sqrt n * (16 * ((j : ℝ) + 2)) ≤ Real.sqrt n * Real.sqrt n :=
          mul_le_mul_of_nonneg_left hsqrt hsqrt0
      _ = n := hsq
  have hterm2 : 2 * Real.sqrt n * Real.log n ≤ 2 ^ j * Real.log 2 / 2 := by
    rw [hlogn]
    have e : 2 * Real.sqrt n * (((j : ℝ) + 2) * Real.log 2)
        = Real.sqrt n * (16 * ((j : ℝ) + 2)) * (Real.log 2 / 8) := by ring
    rw [e]
    calc Real.sqrt n * (16 * ((j : ℝ) + 2)) * (Real.log 2 / 8) ≤ n * (Real.log 2 / 8) :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = 2 ^ j * Real.log 2 / 2 := by rw [hn4]; ring
  have hterm1 : Real.log (n + 1) ≤ 2 ^ j * Real.log 2 / 2 := by
    have a1 : n + 1 ≤ 2 * n := by linarith
    have a2 := Real.log_le_log (by linarith) a1
    rw [Real.log_mul (by norm_num) (by linarith), hlogn] at a2
    have a3 : 2 * ((j : ℝ) + 3) ≤ 2 ^ j := by
      have : 2 * (j + 3) ≤ 2 ^ j := by
        have e : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
        nlinarith
      exact_mod_cast this
    have a4 := mul_le_mul_of_nonneg_right a3 hlog2.le
    linarith
  rw [hjR, hlog4] at hth2
  have hnlog : n * Real.log 2 = 4 * (2 ^ j * Real.log 2) := by rw [hn4]; ring
  have hcount : (2 : ℝ) ^ j * Real.log 2
      ≤ (((Finset.Ioc (2 ^ j) (2 ^ (j + 2))).filter Nat.Prime).card : ℝ)
        * ((j + 2) * Real.log 2) := by
    linarith
  have hcount' : (2 : ℝ) ^ j
      ≤ (((Finset.Ioc (2 ^ j) (2 ^ (j + 2))).filter Nat.Prime).card : ℝ) * (j + 2) := by
    have : (2 : ℝ) ^ j * Real.log 2
        ≤ (((Finset.Ioc (2 ^ j) (2 ^ (j + 2))).filter Nat.Prime).card : ℝ) * (j + 2)
          * Real.log 2 := by linarith
    exact le_of_mul_le_mul_right this hlog2
  have hlow : (((Finset.Ioc (2 ^ j) (2 ^ (j + 2))).filter Nat.Prime).card : ℝ)
      * (1 / (4 * 2 ^ j))
      ≤ ∑ ℓ ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 2))).filter Nat.Prime, (1 : ℝ) / ℓ := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun ℓ hℓ => ?_
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hℓ
    have a3 := (Finset.mem_Ioc.mp a1).2
    have a4 : (ℓ : ℝ) ≤ 4 * 2 ^ j := by
      have : (ℓ : ℝ) ≤ (((2 ^ (j + 2) : ℕ)) : ℝ) := by exact_mod_cast a3
      rw [hnR] at this
      exact this
    exact one_div_le_one_div_of_le (by exact_mod_cast a2.pos) a4
  refine le_trans ?_ hlow
  rw [div_le_iff₀ (by positivity)]
  have e : (((Finset.Ioc (2 ^ j) (2 ^ (j + 2))).filter Nat.Prime).card : ℝ) * (1 / (4 * 2 ^ j))
      * (4 * ((j : ℝ) + 2))
      = (((Finset.Ioc (2 ^ j) (2 ^ (j + 2))).filter Nat.Prime).card : ℝ) * (j + 2) / 2 ^ j := by
    field_simp
  rw [e, le_div_iff₀ h2j]
  linarith

/-- A Mertens-type lower bound: primes in `(2 ^ ja, 2 ^ (ja + 2 I)]`. -/
lemma prime_recip_lower (ja : ℕ) (hja : 20 ≤ ja) (I : ℕ) :
    1 / 8 * Real.log (((ja + 2 * I + 2 : ℕ) : ℝ) / ((ja + 2 : ℕ) : ℝ))
      ≤ ∑ ℓ ∈ (Finset.Ioc (2 ^ ja) (2 ^ (ja + 2 * I))).filter Nat.Prime, (1 : ℝ) / ℓ := by
  classical
  induction I with
  | zero => simp
  | succ I ih =>
    have hunion : (Finset.Ioc (2 ^ ja) (2 ^ (ja + 2 * (I + 1)))).filter Nat.Prime
        = (Finset.Ioc (2 ^ ja) (2 ^ (ja + 2 * I))).filter Nat.Prime
          ∪ (Finset.Ioc (2 ^ (ja + 2 * I)) (2 ^ (ja + 2 * I + 2))).filter Nat.Prime := by
      rw [← Finset.filter_union, Finset.Ioc_union_Ioc_eq_Ioc
        (Nat.pow_le_pow_right (by norm_num) (by omega))
        (Nat.pow_le_pow_right (by norm_num) (by omega))]
      rfl
    have hdisj : Disjoint ((Finset.Ioc (2 ^ ja) (2 ^ (ja + 2 * I))).filter Nat.Prime)
        ((Finset.Ioc (2 ^ (ja + 2 * I)) (2 ^ (ja + 2 * I + 2))).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have a1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
      have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
      omega
    rw [hunion, Finset.sum_union hdisj]
    have hb := block_lower (ja + 2 * I) (by omega)
    have hm : (0 : ℝ) < ((ja + 2 * I + 2 : ℕ) : ℝ) := by positivity
    have hm0 : (0 : ℝ) < ((ja + 2 : ℕ) : ℝ) := by positivity
    have hsplit : Real.log (((ja + 2 * (I + 1) + 2 : ℕ) : ℝ) / ((ja + 2 : ℕ) : ℝ))
        = Real.log (((ja + 2 * I + 2 : ℕ) : ℝ) / ((ja + 2 : ℕ) : ℝ))
          + Real.log (((ja + 2 * (I + 1) + 2 : ℕ) : ℝ) / ((ja + 2 * I + 2 : ℕ) : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have hstep : Real.log (((ja + 2 * (I + 1) + 2 : ℕ) : ℝ) / ((ja + 2 * I + 2 : ℕ) : ℝ))
        ≤ 2 / ((ja + 2 * I + 2 : ℕ) : ℝ) := by
      have h := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ((ja + 2 * (I + 1) + 2 : ℕ) : ℝ) / ((ja + 2 * I + 2 : ℕ) : ℝ) by
          positivity)
      have e : ((ja + 2 * (I + 1) + 2 : ℕ) : ℝ) / ((ja + 2 * I + 2 : ℕ) : ℝ) - 1
          = 2 / ((ja + 2 * I + 2 : ℕ) : ℝ) := by
        field_simp
        push_cast
        ring
      linarith
    have hb' : 1 / 8 * (2 / ((ja + 2 * I + 2 : ℕ) : ℝ))
        ≤ ∑ ℓ ∈ (Finset.Ioc (2 ^ (ja + 2 * I)) (2 ^ (ja + 2 * I + 2))).filter Nat.Prime,
          (1 : ℝ) / ℓ := by
      refine le_trans (le_of_eq ?_) hb
      push_cast
      field_simp
      ring
    rw [hsplit]
    linarith


/-- A prime coprime to the modulus does not divide any difference of two near shifts. -/
lemma sep_of_coprime (K H Q W : ℕ) (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ)
    (hWdef : W = ∏ y ∈ ((Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1)).offDiag,
      ((p y.1.1 : ℤ) * (y.1.2 : ℤ) - s y.1.1 - ((p y.2.1 : ℤ) * (y.2.2 : ℤ) - s y.2.1)).natAbs)
    (hW0 : W ≠ 0)
    (hQ : Q = (∏ E ∈ (Finset.range K).powerset, p E)
      * ∏ ℓ ∈ W.primeFactors \ (Finset.range K).powerset.image p, ℓ ^ W.factorization ℓ)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hco : Nat.Coprime Q ℓ) :
    ∀ y ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      ∀ z ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1), y ≠ z →
      ¬ (ℓ : ℤ) ∣ ((p y.1 : ℤ) * (y.2 : ℤ) - s y.1) - ((p z.1 : ℤ) * (z.2 : ℤ) - s z.1) := by
  classical
  intro y hy z hz hne hdvd
  have hnotdvd : ¬ ℓ ∣ Q := by
    intro h
    have := (Nat.Coprime.symm hco).eq_one_of_dvd h
    exact hℓ.one_lt.ne' this
  have h1 : ℓ ∣ ((p y.1 : ℤ) * (y.2 : ℤ) - s y.1 - ((p z.1 : ℤ) * (z.2 : ℤ) - s z.1)).natAbs :=
    Int.natCast_dvd.mp hdvd
  have h2 : ((p y.1 : ℤ) * (y.2 : ℤ) - s y.1 - ((p z.1 : ℤ) * (z.2 : ℤ) - s z.1)).natAbs ∣ W := by
    rw [hWdef]
    exact Finset.dvd_prod_of_mem
      (fun y : (Finset ℕ × ℕ) × (Finset ℕ × ℕ) =>
        ((p y.1.1 : ℤ) * (y.1.2 : ℤ) - s y.1.1 - ((p y.2.1 : ℤ) * (y.2.2 : ℤ) - s y.2.1)).natAbs)
      (a := (y, z)) (Finset.mem_offDiag.mpr ⟨hy, hz, hne⟩)
  have hℓW : ℓ ∣ W := h1.trans h2
  apply hnotdvd
  rw [hQ]
  by_cases himg : ℓ ∈ (Finset.range K).powerset.image p
  · obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp himg
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem p hE) _
  · have hmem : ℓ ∈ W.primeFactors \ (Finset.range K).powerset.image p :=
      Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓ, hℓW, hW0⟩, himg⟩
    have hpos : 0 < W.factorization ℓ := Nat.Prime.factorization_pos_of_dvd hℓ hW0 hℓW
    have h3 : ℓ ∣ ℓ ^ W.factorization ℓ := dvd_pow_self ℓ hpos.ne'
    have h4 : ℓ ^ W.factorization ℓ
        ∣ ∏ ℓ ∈ W.primeFactors \ (Finset.range K).powerset.image p, ℓ ^ W.factorization ℓ :=
      Finset.dvd_prod_of_mem (fun ℓ => ℓ ^ W.factorization ℓ) hmem
    exact Dvd.dvd.mul_left (h3.trans h4) _

/-- If the shifts are distinct modulo `ℓ`, there are at most `ℓ` of them. -/
lemma card_le_of_sep (S : Finset (Finset ℕ × ℕ)) (r : Finset ℕ × ℕ → ℤ) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hsep : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → ¬ (ℓ : ℤ) ∣ r a - r c) : S.card ≤ ℓ := by
  classical
  have hpos : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have h := Finset.card_le_card_of_injOn (s := S) (t := Finset.range ℓ)
    (fun a => ((r a) % (ℓ : ℤ)).toNat) ?_ ?_
  · rwa [Finset.card_range] at h
  · intro a _
    rw [Finset.mem_coe, Finset.mem_range]
    have h1 := Int.emod_lt_of_pos (r a) hpos
    have h2 := Int.emod_nonneg (r a) hpos.ne'
    exact (Int.toNat_lt h2).mpr h1
  · intro a ha c hc heq
    by_contra hne
    apply hsep a (Finset.mem_coe.mp ha) c (Finset.mem_coe.mp hc) hne
    have h2a := Int.emod_nonneg (r a) hpos.ne'
    have h2c := Int.emod_nonneg (r c) hpos.ne'
    have heq' : (r a) % (ℓ : ℤ) = (r c) % (ℓ : ℤ) := by
      have : (((r a) % (ℓ : ℤ)).toNat : ℤ) = (((r c) % (ℓ : ℤ)).toNat : ℤ) := by
        exact_mod_cast heq
      rwa [Int.toNat_of_nonneg h2a, Int.toNat_of_nonneg h2c] at this
    exact Int.modEq_iff_dvd.mp (show (r c) ≡ (r a) [ZMOD ℓ] from heq'.symm)

/-- The number of prime factors up to `R` as a sum of indicators over the primes up to `R`. -/
lemma card_small (z : ℤ) (hz : z ≠ 0) (R : ℝ) (hR : 0 ≤ R) :
    ((z.natAbs.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ R)).card : ℝ)
      = ∑ ℓ ∈ (Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime,
        (if (ℓ : ℤ) ∣ z then (1 : ℝ) else 0) := by
  classical
  rw [Finset.sum_boole]
  congr 2
  ext ℓ
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2, _⟩, h3⟩
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor h3), h1⟩, Int.natCast_dvd.mpr h2⟩
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨⟨h1, Int.natCast_dvd.mp h2, Int.natAbs_ne_zero.mpr hz⟩, ?_⟩
    have : ℓ ≤ ⌊R⌋₊ := Nat.lt_succ_iff.mp h0
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le hR)

/-- The model factor is a convex combination of points of the unit disc. -/
lemma model_le_one (S : Finset (Finset ℕ × ℕ)) (e : Finset ℕ × ℕ → ℂ) (he : ∀ a ∈ S, ‖e a‖ ≤ 1)
    (ℓ : ℕ) (hℓ : S.card ≤ ℓ) (hℓ0 : 0 < ℓ) :
    ‖1 + (∑ a ∈ S, (e a - 1)) / (ℓ : ℂ)‖ ≤ 1 := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
  have hℓC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ0.ne'
  have e1 : 1 + (∑ a ∈ S, (e a - 1)) / (ℓ : ℂ)
      = ((((ℓ : ℝ) - S.card : ℝ) : ℂ) + ∑ a ∈ S, e a) / (ℓ : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  rw [e1, norm_div, Complex.norm_natCast, div_le_one hℓR]
  have hcard : (S.card : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  calc ‖(((ℓ : ℝ) - S.card : ℝ) : ℂ) + ∑ a ∈ S, e a‖
      ≤ ‖(((ℓ : ℝ) - S.card : ℝ) : ℂ)‖ + ‖∑ a ∈ S, e a‖ := norm_add_le _ _
    _ ≤ ((ℓ : ℝ) - S.card) + S.card := by
        refine add_le_add ?_ ?_
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        · calc ‖∑ a ∈ S, e a‖ ≤ ∑ a ∈ S, ‖e a‖ := norm_sum_le _ _
            _ ≤ ∑ _a ∈ S, (1 : ℝ) := Finset.sum_le_sum he
            _ = S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ℓ := by ring

lemma fact_bound (A : ℝ) (hA : 0 ≤ A) (Mp : ℕ) (hMp : 1 ≤ Mp) (h6 : 6 * A ≤ Mp) :
    A ^ Mp / (Mp.factorial : ℝ) ≤ (1 / 2) ^ Mp := by
  have hMpR : (0 : ℝ) < Mp := by exact_mod_cast hMp
  have hexp := Real.pow_div_factorial_le_exp (x := (Mp : ℝ)) hMpR.le Mp
  have hfac : (0 : ℝ) < Mp.factorial := by exact_mod_cast Nat.factorial_pos Mp
  have h1 : A ≤ Mp / 6 := by linarith
  have h2 : A ^ Mp ≤ ((Mp : ℝ) / 6) ^ Mp := pow_le_pow_left₀ hA h1 Mp
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hexpMp : Real.exp (Mp : ℝ) = (Real.exp 1) ^ Mp := by
    rw [← Real.exp_nat_mul, mul_one]
  have h3 : (Real.exp 1) ^ Mp ≤ (3 : ℝ) ^ Mp := pow_le_pow_left₀ (Real.exp_pos 1).le he Mp
  rw [div_le_iff₀ hfac]
  have h4 : (Mp : ℝ) ^ Mp ≤ (3 : ℝ) ^ Mp * Mp.factorial := by
    rw [div_le_iff₀ hfac, hexpMp] at hexp
    exact hexp.trans (mul_le_mul_of_nonneg_right h3 hfac.le)
  calc A ^ Mp ≤ ((Mp : ℝ) / 6) ^ Mp := h2
    _ = (Mp : ℝ) ^ Mp * (1 / 6) ^ Mp := by rw [div_eq_mul_one_div, mul_pow]
    _ ≤ (3 : ℝ) ^ Mp * Mp.factorial * (1 / 6) ^ Mp :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (1 / 2) ^ Mp * Mp.factorial := by
        have : (3 : ℝ) ^ Mp * (1 / 6) ^ Mp = (1 / 2) ^ Mp := by
          rw [← mul_pow]
          norm_num
        calc (3 : ℝ) ^ Mp * Mp.factorial * (1 / 6) ^ Mp
            = (3 : ℝ) ^ Mp * (1 / 6) ^ Mp * Mp.factorial := by ring
          _ = (1 / 2) ^ Mp * Mp.factorial := by rw [this]

lemma choose_sum_le (n Mp : ℕ) (hn : 1 ≤ n) (G G1 : ℝ) (hG : 0 ≤ G) (hG1 : G ≤ G1) (h1 : 1 ≤ G1) :
    ∑ j ∈ Finset.range (Mp + 1), (n.choose j : ℝ) * G ^ j
      ≤ ((Mp : ℝ) + 1) * ((n : ℝ) * G1) ^ Mp := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hterm : ∀ j ∈ Finset.range (Mp + 1), (n.choose j : ℝ) * G ^ j ≤ ((n : ℝ) * G1) ^ Mp := by
    intro j hj
    have hjM : j ≤ Mp := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have a1 : (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
    have a2 : (n : ℝ) ^ j ≤ (n : ℝ) ^ Mp := pow_le_pow_right₀ hnR hjM
    have a3 : G ^ j ≤ G1 ^ j := pow_le_pow_left₀ hG hG1 j
    have a4 : G1 ^ j ≤ G1 ^ Mp := pow_le_pow_right₀ h1 hjM
    rw [mul_pow]
    exact mul_le_mul (a1.trans a2) (a3.trans a4) (by positivity) (by positivity)
  calc ∑ j ∈ Finset.range (Mp + 1), (n.choose j : ℝ) * G ^ j
      ≤ ∑ _j ∈ Finset.range (Mp + 1), ((n : ℝ) * G1) ^ Mp := Finset.sum_le_sum hterm
    _ = ((Mp : ℝ) + 1) * ((n : ℝ) * G1) ^ Mp := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring


lemma phase_eq (θ : ℝ) : Complex.exp (2 * Real.pi * Complex.I * ((θ : ℝ) : ℂ))
    = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
  congr 1
  push_cast
  ring

lemma phase_norm (θ : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * ((θ : ℝ) : ℂ))‖ = 1 := by
  rw [phase_eq, Complex.norm_exp_ofReal_mul_I]

lemma phase_sub_one (θ : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((θ : ℝ) : ℂ)) - 1‖ ≤ 2 * Real.pi * |θ| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * θ)
  have e : Complex.exp (2 * Real.pi * Complex.I * ((θ : ℝ) : ℂ))
      = Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [e]
  refine h.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]

lemma phase_re (θ : ℝ) : (Complex.exp (2 * Real.pi * Complex.I * ((θ : ℝ) : ℂ)) - 1).re
    = Real.cos (2 * Real.pi * θ) - 1 := by
  rw [Complex.sub_re, phase_eq, Complex.exp_ofReal_mul_I_re, Complex.one_re]

/-- Non-concentration modulo one of the weighted count of prime factors up to `R`, from the
analytic inputs. -/
lemma h2_main (L U Q b : ℕ) (hQ : 0 < Q) (hLU : L ≤ U + 1)
    (S : Finset (Finset ℕ × ℕ)) (r : Finset ℕ × ℕ → ℤ) (wt : Finset ℕ × ℕ → ℝ) (q R ρ : ℝ)
    (hq : 0 ≤ q) (hR : 0 ≤ R) (hρ : 0 < ρ) (Mp : ℕ) (hMp : 7 ≤ Mp) (P' : Finset ℕ)
    (hNne : ((Finset.Icc L U).filter (fun n => n % Q = b % Q)).Nonempty)
    (hpos : ∀ n ∈ (Finset.Icc L U).filter (fun n => n % Q = b % Q), ∀ a ∈ S,
      (n : ℤ) + r a ≠ 0)
    (hsep : ∀ ℓ : ℕ, ℓ.Prime → Nat.Coprime Q ℓ →
      ∀ a ∈ S, ∀ c ∈ S, a ≠ c → ¬ (ℓ : ℤ) ∣ r a - r c)
    (hwt1 : ∑ a ∈ S, |wt a| ≤ 1)
    (hre : ∑ a ∈ S, (Real.cos (2 * Real.pi * (q * wt a)) - 1) ≤ -ρ)
    (hP' : P' ⊆ ((Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => Nat.Coprime Q ℓ))
    (hbig : ∀ ℓ ∈ P', (2 * Real.pi * q) ^ 2 ≤ ρ * ℓ)
    (hprod : 8 ≤ ρ * ∑ ℓ ∈ P', (1 : ℝ) / ℓ)
    (hfact : 6 * (2 * Real.pi * q * ∑ ℓ ∈ ((Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime).filter
      (fun ℓ => Nat.Coprime Q ℓ), (1 : ℝ) / ℓ) ≤ Mp)
    (hcount : 160 * (((Mp : ℝ) + 1) * (((((Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime).filter
        (fun ℓ => Nat.Coprime Q ℓ)).card + 1 : ℝ) * (2 * Real.pi * q + 1)) ^ Mp)
      ≤ (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ)) :
    ∃ A : Finset ℕ, A.Nonempty ∧ A ⊆ (Finset.Icc L U).filter (fun n => n % Q = b % Q) ∧
      (((Finset.Icc L U).filter (fun n => n % Q = b % Q)).card : ℝ) ≤ 10 * A.card ∧
      ∀ n ∈ A, ∀ z : ℤ, 1 / 10 ≤ |q * (∑ a ∈ S, wt a *
        ((((n : ℤ) + r a).natAbs.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ R)).card : ℝ)) - z| := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, T = (Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : Finset ℕ, P = T.filter (fun ℓ => Nat.Coprime Q ℓ) := ⟨_, rfl⟩
  rw [← hT, ← hPdef] at hP' hfact hcount
  obtain ⟨N, hN⟩ : ∃ N : Finset ℕ, N = (Finset.Icc L U).filter (fun n => n % Q = b % Q) :=
    ⟨_, rfl⟩
  have hTprime : ∀ ℓ ∈ T, ℓ.Prime := by
    intro ℓ hℓ
    rw [hT] at hℓ
    exact (Finset.mem_filter.mp hℓ).2
  have hPmem : ∀ ℓ ∈ P, ℓ.Prime ∧ Nat.Coprime Q ℓ := by
    intro ℓ hℓ
    rw [hPdef] at hℓ
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hℓ
    exact ⟨hTprime ℓ a1, a2⟩
  obtain ⟨e, he⟩ : ∃ e : Finset ℕ × ℕ → ℂ,
      ∀ a, e a = Complex.exp (2 * Real.pi * Complex.I * ((q * wt a : ℝ) : ℂ)) :=
    ⟨_, fun _ => rfl⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hγnorm : ∀ a, ‖e a - 1‖ ≤ 2 * Real.pi * q * |wt a| := by
    intro a
    rw [he]
    have := phase_sub_one (q * wt a)
    rw [abs_mul, abs_of_nonneg hq] at this
    linarith
  have hG : ∑ a ∈ S, ‖e a - 1‖ ≤ 2 * Real.pi * q := by
    calc ∑ a ∈ S, ‖e a - 1‖ ≤ ∑ a ∈ S, 2 * Real.pi * q * |wt a| :=
          Finset.sum_le_sum fun a _ => hγnorm a
      _ = 2 * Real.pi * q * ∑ a ∈ S, |wt a| := by rw [Finset.mul_sum]
      _ ≤ 2 * Real.pi * q * 1 := mul_le_mul_of_nonneg_left hwt1 (by positivity)
      _ = 2 * Real.pi * q := mul_one _
  have hG0 : 0 ≤ ∑ a ∈ S, ‖e a - 1‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hΓre : (∑ a ∈ S, (e a - 1)).re ≤ -ρ := by
    rw [Complex.re_sum]
    simp only [he, phase_re]
    exact hre
  have hΓnorm : ‖∑ a ∈ S, (e a - 1)‖ ≤ 2 * Real.pi * q := (norm_sum_le _ _).trans hG
  have hsmall : ∀ ℓ ∈ P, ‖1 + (∑ a ∈ S, (e a - 1)) / (ℓ : ℂ)‖ ≤ 1 := by
    intro ℓ hℓ
    obtain ⟨a1, a2⟩ := hPmem ℓ hℓ
    exact model_le_one S e (fun a _ => by rw [he, phase_norm]) ℓ
      (card_le_of_sep S r ℓ a1.pos (hsep ℓ a1 a2)) a1.pos
  -- the local factors
  have hloc : ∀ ℓ ∈ P, ∀ n : ℕ,
      Complex.exp (2 * Real.pi * Complex.I *
        ((q * ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) : ℝ) : ℂ))
      = 1 + ∑ a ∈ S, (e a - 1) * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0) := by
    intro ℓ hℓ n
    obtain ⟨a1, a2⟩ := hPmem ℓ hℓ
    have := local_factor S r wt q ℓ n (hsep ℓ a1 a2)
    simp only [← he] at this
    exact this
  have hunit : ∀ n ∈ (Finset.Icc L U).filter (fun n => n % Q = b % Q), ∀ ℓ ∈ P,
      ‖1 + ∑ a ∈ S, (e a - 1) * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0)‖ ≤ 1 := by
    intro n _ ℓ hℓ
    rw [← hloc ℓ hℓ n, phase_norm]
  -- the constant from the primes dividing the modulus
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = ∑ ℓ ∈ T.filter (fun ℓ => ¬ Nat.Coprime Q ℓ),
      ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (b : ℤ) + r a then (1 : ℝ) else 0) := ⟨_, rfl⟩
  have hY : ∀ n ∈ N, q * (∑ a ∈ S, wt a *
        ((((n : ℤ) + r a).natAbs.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ R)).card : ℝ))
      = q * c0 + ∑ ℓ ∈ P,
          q * ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) := by
    intro n hn
    rw [hN] at hn
    have hnQ : (n : ℤ) ≡ (b : ℤ) [ZMOD Q] := Int.natCast_modEq_iff.mpr (Finset.mem_filter.mp hn).2
    have h1 : ∑ a ∈ S, wt a *
        ((((n : ℤ) + r a).natAbs.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ R)).card : ℝ)
        = ∑ ℓ ∈ T, ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [card_small _ (hpos n hn a ha) R hR, ← hT, Finset.mul_sum]
    have h2 := Finset.sum_filter_add_sum_filter_not T (fun ℓ => Nat.Coprime Q ℓ)
      (fun ℓ => ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0))
    have h3 : ∑ ℓ ∈ T.filter (fun ℓ => ¬ Nat.Coprime Q ℓ),
        ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) = c0 := by
      rw [hc0]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hℓ
      have hℓp := hTprime ℓ a1
      have hdvd : ℓ ∣ Q := by
        by_contra hnd
        exact a2 ((Nat.Prime.coprime_iff_not_dvd hℓp).mpr hnd).symm
      have hdvdZ : (ℓ : ℤ) ∣ (Q : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
      refine Finset.sum_congr rfl fun a _ => ?_
      have hmodℓ : (n : ℤ) + r a ≡ (b : ℤ) + r a [ZMOD (ℓ : ℤ)] :=
        (hnQ.add_right (r a)).of_dvd hdvdZ
      have hiff : ((ℓ : ℤ) ∣ (n : ℤ) + r a) ↔ ((ℓ : ℤ) ∣ (b : ℤ) + r a) := hmodℓ.dvd_iff
      simp only [hiff]
    rw [h1, ← h2, h3, ← hPdef, mul_add, Finset.mul_sum]
    ring
  -- the exponential sum
  have hexp : ∀ n ∈ N, Complex.exp (2 * Real.pi * Complex.I * (((q * (∑ a ∈ S, wt a *
        ((((n : ℤ) + r a).natAbs.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ R)).card : ℝ)) : ℝ)) : ℂ))
      = Complex.exp (2 * Real.pi * Complex.I * ((q * c0 : ℝ) : ℂ))
        * ∏ ℓ ∈ P, (1 + ∑ a ∈ S, (e a - 1) * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0)) := by
    intro n hn
    rw [hY n hn]
    have : (2 * Real.pi * Complex.I * (((q * c0 + ∑ ℓ ∈ P,
          q * ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) : ℝ)) : ℂ))
        = 2 * Real.pi * Complex.I * ((q * c0 : ℝ) : ℂ)
          + ∑ ℓ ∈ P, 2 * Real.pi * Complex.I *
            ((q * ∑ a ∈ S, wt a * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_sum, mul_add, Finset.mul_sum]
    rw [this, Complex.exp_add, Complex.exp_sum]
    congr 1
    exact Finset.prod_congr rfl fun ℓ hℓ => hloc ℓ hℓ n
  have hnormeq : ‖∑ n ∈ N, Complex.exp (2 * Real.pi * Complex.I * (((q * (∑ a ∈ S, wt a *
        ((((n : ℤ) + r a).natAbs.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ R)).card : ℝ)) : ℝ)) : ℂ))‖
      = ‖∑ n ∈ N, ∏ ℓ ∈ P,
          (1 + ∑ a ∈ S, (e a - 1) * (if (ℓ : ℤ) ∣ (n : ℤ) + r a then (1 : ℂ) else 0))‖ := by
    rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum, norm_mul, phase_norm, one_mul]
  -- the Fourier bound
  have hMp1 : Mp - 1 + 1 = Mp := by omega
  have hMp2 : Mp - 1 + 2 = Mp + 1 := by omega
  have hfb := fourier_bound L U Q b hQ hLU S r (fun a => e a - 1) P (Mp - 1) hPmem hunit hsmall
  rw [← hN, hMp1, hMp2] at hfb
  -- the three pieces
  have hNn : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hb1 : ‖∏ ℓ ∈ P, (1 + (∑ a ∈ S, (e a - 1)) / (ℓ : ℂ))‖ ≤ 1 / 40 := by
    have hbig' : ∀ ℓ ∈ P', 0 < ℓ ∧ ‖∑ a ∈ S, (e a - 1)‖ ^ 2 ≤ ρ * ℓ := by
      intro ℓ hℓ
      refine ⟨(hPmem ℓ (hP' hℓ)).1.pos, ?_⟩
      calc ‖∑ a ∈ S, (e a - 1)‖ ^ 2 ≤ (2 * Real.pi * q) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hΓnorm 2
        _ ≤ ρ * ℓ := hbig ℓ hℓ
    have h := prod_model_bound P P' (∑ a ∈ S, (e a - 1)) ρ hρ hΓre hP' hsmall hbig'
    have hexp8 : Real.exp (-(ρ * ∑ ℓ ∈ P', (1 : ℝ) / ℓ)) ≤ (1 / 40) ^ 2 := by
      have a1 : Real.exp (-(ρ * ∑ ℓ ∈ P', (1 : ℝ) / ℓ)) ≤ Real.exp (-8) :=
        Real.exp_le_exp.mpr (by linarith)
      have a2 : Real.exp (-8) = 1 / Real.exp 1 ^ 8 := by
        rw [Real.exp_neg, ← Real.exp_nat_mul]
        norm_num
      have a3 : (2.7 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 := by
        have := Real.exp_one_gt_d9
        exact pow_le_pow_left₀ (by norm_num) (by linarith) 8
      have a4 : 1 / Real.exp 1 ^ 8 ≤ 1 / (2.7 : ℝ) ^ 8 :=
        one_div_le_one_div_of_le (by positivity) a3
      have a5 : (1 : ℝ) / 2.7 ^ 8 ≤ (1 / 40) ^ 2 := by norm_num
      linarith
    have h2 : ‖∏ ℓ ∈ P, (1 + (∑ a ∈ S, (e a - 1)) / (ℓ : ℂ))‖ ^ 2 ≤ (1 / 40) ^ 2 := h.trans hexp8
    exact (abs_le_of_sq_le_sq' h2 (by norm_num)).2
  have hb2 : (∑ a ∈ S, ‖e a - 1‖) ^ Mp * ∑ D ∈ P.powersetCard Mp, ∏ ℓ ∈ D, (1 : ℝ) / ℓ
      ≤ 1 / 128 := by
    have hes := esymm_le (fun ℓ : ℕ => (1 : ℝ) / ℓ) P (fun _ _ => by positivity) Mp
    have hfac : (0 : ℝ) < Mp.factorial := by exact_mod_cast Nat.factorial_pos Mp
    have hL0 : 0 ≤ ∑ ℓ ∈ P, (1 : ℝ) / ℓ := Finset.sum_nonneg fun _ _ => by positivity
    have hA0 : 0 ≤ 2 * Real.pi * q * ∑ ℓ ∈ P, (1 : ℝ) / ℓ := by positivity
    have hfb2 := fact_bound (2 * Real.pi * q * ∑ ℓ ∈ P, (1 : ℝ) / ℓ) hA0 Mp (by omega) hfact
    have he0 : 0 ≤ ∑ D ∈ P.powersetCard Mp, ∏ ℓ ∈ D, (1 : ℝ) / ℓ :=
      Finset.sum_nonneg fun D _ => Finset.prod_nonneg fun _ _ => by positivity
    have h1 : ∑ D ∈ P.powersetCard Mp, ∏ ℓ ∈ D, (1 : ℝ) / ℓ
        ≤ (∑ ℓ ∈ P, (1 : ℝ) / ℓ) ^ Mp / Mp.factorial := by
      rw [le_div_iff₀ hfac]
      linarith
    have h2 : (∑ a ∈ S, ‖e a - 1‖) ^ Mp ≤ (2 * Real.pi * q) ^ Mp := pow_le_pow_left₀ hG0 hG Mp
    calc (∑ a ∈ S, ‖e a - 1‖) ^ Mp * ∑ D ∈ P.powersetCard Mp, ∏ ℓ ∈ D, (1 : ℝ) / ℓ
        ≤ (2 * Real.pi * q) ^ Mp * ((∑ ℓ ∈ P, (1 : ℝ) / ℓ) ^ Mp / Mp.factorial) :=
          mul_le_mul h2 h1 he0 (by positivity)
      _ = (2 * Real.pi * q * ∑ ℓ ∈ P, (1 : ℝ) / ℓ) ^ Mp / Mp.factorial := by
          rw [mul_pow]
          ring
      _ ≤ (1 / 2) ^ Mp := hfb2
      _ ≤ (1 / 2) ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hMp
      _ = 1 / 128 := by norm_num
  have hb3 : ∑ j ∈ Finset.range (Mp + 1), (P.card.choose j : ℝ) * (∑ a ∈ S, ‖e a - 1‖) ^ j
      ≤ ((Mp : ℝ) + 1) * (((P.card : ℝ) + 1) * (2 * Real.pi * q + 1)) ^ Mp := by
    have h1 : ∑ j ∈ Finset.range (Mp + 1), (P.card.choose j : ℝ) * (∑ a ∈ S, ‖e a - 1‖) ^ j
        ≤ ∑ j ∈ Finset.range (Mp + 1),
          ((P.card + 1).choose j : ℝ) * (∑ a ∈ S, ‖e a - 1‖) ^ j := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast Nat.choose_le_choose j (Nat.le_succ P.card)
    have h2 := choose_sum_le (P.card + 1) Mp (by omega) (∑ a ∈ S, ‖e a - 1‖)
      (2 * Real.pi * q + 1) hG0 (by linarith) (by nlinarith)
    push_cast at h2
    exact h1.trans h2
  -- conclusion
  have hF : ‖∑ n ∈ N, Complex.exp (2 * Real.pi * Complex.I * (((q * (∑ a ∈ S, wt a *
        ((((n : ℤ) + r a).natAbs.primeFactors.filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ R)).card : ℝ)) : ℝ)) : ℂ))‖
      ≤ N.card / 10 := by
    rw [hnormeq]
    refine hfb.trans ?_
    rw [← hN] at hcount
    have t1 : (N.card : ℝ) * ‖∏ ℓ ∈ P, (1 + (∑ a ∈ S, (e a - 1)) / (ℓ : ℂ))‖
        ≤ N.card * (1 / 40) := mul_le_mul_of_nonneg_left hb1 hNn
    have t2 : 2 * (N.card : ℝ) * ((∑ a ∈ S, ‖e a - 1‖) ^ Mp
        * ∑ D ∈ P.powersetCard Mp, ∏ ℓ ∈ D, (1 : ℝ) / ℓ) ≤ 2 * N.card * (1 / 128) :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    linarith
  rw [← hN] at hNne ⊢
  exact prop_of_fourier N _ hNne hF


/-- The real part of the sum of the local phases is negative of size `q ^ 2 / 2 ^ K`. -/
lemma re_bound (K H : ℕ) (hH : 0 < H) (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ 2 ^ K) :
    ∑ a ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
        (Real.cos (2 * Real.pi * (q * ((-1 : ℝ) ^ a.1.card / 2 ^ a.2))) - 1)
      ≤ -(2 * q ^ 2 / 2 ^ K) := by
  classical
  have hpi := Real.pi_pos
  have h2K : (0 : ℝ) < 2 ^ K := by positivity
  -- one term at the first near shift
  have hone : ∀ c : ℕ, Real.cos (2 * Real.pi * (q * ((-1 : ℝ) ^ c / 2 ^ (K + 1)))) - 1
      ≤ -(2 * (q / 2 ^ K) ^ 2) := by
    intro c
    have hcos : Real.cos (2 * Real.pi * (q * ((-1 : ℝ) ^ c / 2 ^ (K + 1))))
        = Real.cos (2 * (Real.pi * q / 2 ^ (K + 1))) := by
      rcases neg_one_pow_eq_or ℝ c with h | h
      · rw [h]
        congr 1
        ring
      · rw [h, ← Real.cos_neg]
        congr 1
        ring
    rw [hcos, Real.cos_two_mul]
    have hx0 : 0 ≤ Real.pi * q / 2 ^ (K + 1) := by positivity
    have hx1 : Real.pi * q / 2 ^ (K + 1) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_succ]
      nlinarith
    have hsin := Real.mul_le_sin hx0 hx1
    have hsin0 : 0 ≤ Real.sin (Real.pi * q / 2 ^ (K + 1)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith)
    have e : 2 / Real.pi * (Real.pi * q / 2 ^ (K + 1)) = q / 2 ^ K := by
      rw [pow_succ]
      field_simp
    rw [e] at hsin
    have hq2 : 0 ≤ q / 2 ^ K := by positivity
    have hsq : (q / 2 ^ K) ^ 2 ≤ Real.sin (Real.pi * q / 2 ^ (K + 1)) ^ 2 :=
      pow_le_pow_left₀ hq2 hsin 2
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi * q / 2 ^ (K + 1))
    nlinarith
  have hnonpos : ∀ a : Finset ℕ × ℕ,
      Real.cos (2 * Real.pi * (q * ((-1 : ℝ) ^ a.1.card / 2 ^ a.2))) - 1 ≤ 0 := by
    intro a
    have := Real.cos_le_one (2 * Real.pi * (q * ((-1 : ℝ) ^ a.1.card / 2 ^ a.2)))
    linarith
  rw [Finset.sum_product]
  have hmem : K + 1 ∈ Finset.Ico (K + 1) (K + H + 1) := Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩
  have hrow : ∀ E ∈ (Finset.range K).powerset, ∑ h ∈ Finset.Ico (K + 1) (K + H + 1),
      (Real.cos (2 * Real.pi * (q * ((-1 : ℝ) ^ (E, h).1.card / 2 ^ (E, h).2))) - 1)
      ≤ -(2 * (q / 2 ^ K) ^ 2) := by
    intro E _
    rw [← Finset.add_sum_erase _ _ hmem]
    have h1 := hone E.card
    have h2 : ∑ h ∈ (Finset.Ico (K + 1) (K + H + 1)).erase (K + 1),
        (Real.cos (2 * Real.pi * (q * ((-1 : ℝ) ^ (E, h).1.card / 2 ^ (E, h).2))) - 1) ≤ 0 :=
      Finset.sum_nonpos fun h _ => hnonpos (E, h)
    linarith
  calc ∑ E ∈ (Finset.range K).powerset, ∑ h ∈ Finset.Ico (K + 1) (K + H + 1),
        (Real.cos (2 * Real.pi * (q * ((-1 : ℝ) ^ (E, h).1.card / 2 ^ (E, h).2))) - 1)
      ≤ ∑ _E ∈ (Finset.range K).powerset, -(2 * (q / 2 ^ K) ^ 2) := Finset.sum_le_sum hrow
    _ = -(2 * q ^ 2 / 2 ^ K) := by
        rw [Finset.sum_const, Finset.card_powerset, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp

/-- Comparisons between `l`, `u = exp l`, `t = exp u` and `q`. -/
lemma scale2 (l u t : ℝ) (q : ℕ) (hl6 : 6 * 10 ^ 12 ≤ l) (hlq : 5000 * (q : ℝ) ≤ l)
    (hexpl : Real.exp l = u) (hexpu : Real.exp u = t) :
    l + 1 ≤ u ∧ u ^ 4 / 24 ≤ t ∧ 152 * (q : ℝ) * (1 + u) ≤ u ^ 2 / 16 - 1 ∧ u ^ 2 * l ≤ t ∧
    32 * l ^ 2 + 3 * l + 2 ≤ u ∧ 16 * (q : ℝ) ≤ u ∧ 20 * u ^ 2 ≤ t / 16 := by
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl6
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : l + 1 ≤ u := by rw [← hexpl]; exact Real.add_one_le_exp l
  have hu0 : 0 < u := by linarith
  have hf4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have h2 : l ^ 4 / 24 ≤ u := by
    have := Real.pow_div_factorial_le_exp (x := l) hl0.le 4
    rw [hf4, hexpl] at this
    exact this
  have h3 : u ^ 4 / 24 ≤ t := by
    have := Real.pow_div_factorial_le_exp (x := u) hu0.le 4
    rw [hf4, hexpu] at this
    exact this
  have hl2 : (840 : ℝ) ≤ l ^ 2 := by nlinarith
  have h5 : 32 * l ^ 2 + 3 * l + 2 ≤ u := by
    have a1 : 35 * l ^ 2 ≤ l ^ 4 / 24 := by
      have : l ^ 4 = l ^ 2 * l ^ 2 := by ring
      nlinarith
    have a2 : 3 * l + 2 ≤ 3 * l ^ 2 := by nlinarith
    linarith
  have hu24 : (7680 : ℝ) ≤ u := by linarith
  have hqu : (q : ℝ) ≤ u / 5000 := by linarith
  refine ⟨h1, h3, ?_, ?_, h5, by linarith, ?_⟩
  · have a1 : 152 * (q : ℝ) * (1 + u) ≤ 152 * (u / 5000) * (1 + u) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  · have a1 : u ^ 2 * l ≤ u ^ 2 * u := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have a2 : u ^ 2 * u ≤ u ^ 4 / 24 := by
      have : u ^ 4 = u ^ 2 * u * u := by ring
      nlinarith [pow_pos hu0 3]
    linarith
  · have hu2 : (7680 : ℝ) ≤ u ^ 2 := by nlinarith
    have a0 : 7680 * u ^ 2 ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg u)
    have a1 : 320 * u ^ 2 ≤ u ^ 4 / 24 := by
      have : u ^ 4 = u ^ 2 * u ^ 2 := by ring
      linarith
    linarith

lemma count_arith (y0 a c d Nc : ℝ) (_ha0 : 0 ≤ a) (hc0 : 0 ≤ c) (hd0 : 0 ≤ d) (ha : a ≤ y0)
    (hc : c ≤ y0) (hd : d ≤ y0) (hy : 1 ≤ y0) (hN : y0 ^ 12 ≤ Nc) : a * (c * d) ≤ Nc := by
  have h1 : c * d ≤ y0 * y0 := mul_le_mul hc hd hd0 (by linarith)
  have h2 : a * (c * d) ≤ y0 * (y0 * y0) := mul_le_mul ha h1 (by positivity) (by linarith)
  have h3 : y0 * (y0 * y0) = y0 ^ 3 := by ring
  have h4 : y0 ^ 3 ≤ y0 ^ 12 := pow_le_pow_right₀ hy (by norm_num)
  linarith

/-- The dyadic range of primes used for the decay of the model product. -/
lemma ja_jb (l u t : ℝ) (ja jb : ℕ) (hl6 : 6 * 10 ^ 12 ≤ l) (hexpl : Real.exp l = u)
    (hexpu : Real.exp u = t) (hu1 : l + 1 ≤ u) (ht4 : u ^ 4 / 24 ≤ t)
    (h5 : 32 * l ^ 2 + 3 * l + 2 ≤ u)
    (hja : ja = ⌈Real.exp (l / 2) / Real.log 2⌉₊ + 20)
    (hjb : jb = ⌊t / (u ^ 2 * Real.log 2)⌋₊) :
    Real.exp (Real.exp (l / 2)) ≤ (2 : ℝ) ^ ja ∧ (2 : ℝ) ^ jb ≤ Real.exp (t / u ^ 2) ∧
    ja ≤ jb ∧ 20 ≤ ja ∧
    32 * l ^ 2 ≤ Real.log (((ja + 2 * ((jb - ja) / 2) + 2 : ℕ) : ℝ) / ((ja + 2 : ℕ) : ℝ)) := by
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl6
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2a := Real.log_two_gt_d9
  have hlog2b := Real.log_two_lt_d9
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht4
  have hw : Real.exp (l / 2) ≤ u := by
    rw [← hexpl]
    exact Real.exp_le_exp.mpr (by linarith)
  have hw0 : 0 < Real.exp (l / 2) := Real.exp_pos _
  have hpow : ∀ j : ℕ, (2 : ℝ) ^ j = Real.exp (j * Real.log 2) := by
    intro j
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  -- ja
  have hja1 : Real.exp (l / 2) / Real.log 2 ≤ ja := by
    rw [hja]
    push_cast
    have := Nat.le_ceil (Real.exp (l / 2) / Real.log 2)
    linarith
  have hja2 : (ja : ℝ) ≤ Real.exp (l / 2) / Real.log 2 + 21 := by
    rw [hja]
    push_cast
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ Real.exp (l / 2) / Real.log 2 by positivity)
    linarith
  have hja3 : (ja : ℝ) ≤ 2 * u + 21 := by
    have : Real.exp (l / 2) / Real.log 2 ≤ 2 * u := by
      rw [div_le_iff₀ hlog2]
      nlinarith
    linarith
  -- jb
  have hu2 : 0 < u ^ 2 := by positivity
  have hjb1 : (jb : ℝ) ≤ t / (u ^ 2 * Real.log 2) := by
    rw [hjb]
    exact Nat.floor_le (by positivity)
  have hjb2 : t / (u ^ 2 * Real.log 2) < jb + 1 := by
    rw [hjb]
    exact Nat.lt_floor_add_one _
  have htu : u ^ 2 / 24 ≤ t / u ^ 2 := by
    rw [le_div_iff₀ hu2]
    have : u ^ 2 / 24 * u ^ 2 = u ^ 4 / 24 := by ring
    linarith
  have htu2 : t / u ^ 2 ≤ t / (u ^ 2 * Real.log 2) := by
    rw [div_le_div_iff₀ hu2 (by positivity)]
    have : t * (u ^ 2 * Real.log 2) ≤ t * (u ^ 2 * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hu2.le) ht0.le
    linarith
  have hubig : (6 * 10 ^ 12 : ℝ) ≤ u := by linarith
  have hjab : (ja : ℝ) + 2 ≤ jb := by
    have : 2 * u + 24 ≤ u ^ 2 / 24 := by nlinarith
    linarith
  refine ⟨?_, ?_, by exact_mod_cast (by linarith : (ja : ℝ) ≤ jb), by omega, ?_⟩
  · rw [hpow]
    refine Real.exp_le_exp.mpr ?_
    have := (div_le_iff₀ hlog2).mp hja1
    exact this
  · rw [hpow]
    refine Real.exp_le_exp.mpr ?_
    have h := mul_le_mul_of_nonneg_right hjb1 hlog2.le
    have e : t / (u ^ 2 * Real.log 2) * Real.log 2 = t / u ^ 2 := by
      field_simp
    linarith
  · have hjanat : ja ≤ jb := by exact_mod_cast (by linarith : (ja : ℝ) ≤ jb)
    have hI : jb ≤ ja + 2 * ((jb - ja) / 2) + 1 := by omega
    have hnum : t / u ^ 2 ≤ ((ja + 2 * ((jb - ja) / 2) + 2 : ℕ) : ℝ) := by
      have a1 : ((jb + 1 : ℕ) : ℝ) ≤ ((ja + 2 * ((jb - ja) / 2) + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : jb + 1 ≤ ja + 2 * ((jb - ja) / 2) + 2)
      push_cast at a1 ⊢
      linarith
    have hden : ((ja + 2 : ℕ) : ℝ) ≤ 3 * u := by
      push_cast
      linarith
    have hden0 : (0 : ℝ) < ((ja + 2 : ℕ) : ℝ) := by positivity
    have hratio : t / (3 * u ^ 3) ≤ ((ja + 2 * ((jb - ja) / 2) + 2 : ℕ) : ℝ) / ((ja + 2 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hden0]
      have a1 : t * ((ja + 2 : ℕ) : ℝ) ≤ t * (3 * u) := mul_le_mul_of_nonneg_left hden ht0.le
      have a2 : t / u ^ 2 * (3 * u ^ 3) ≤ ((ja + 2 * ((jb - ja) / 2) + 2 : ℕ) : ℝ) * (3 * u ^ 3) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      have e : t / u ^ 2 * (3 * u ^ 3) = t * (3 * u) := by
        field_simp
      linarith
    have hlog := Real.log_le_log (by positivity) hratio
    have hlogt : Real.log t = u := by rw [← hexpu, Real.log_exp]
    have hlogu : Real.log u = l := by rw [← hexpl, Real.log_exp]
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    rw [Real.log_div ht0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hlogt, hlogu] at hlog
    simp only [Nat.cast_ofNat] at hlog
    linarith


lemma arith_N (z Nc D Qr : ℝ) (hz4 : 4 ≤ z) (hQ : 0 < Qr) (hQz : Qr ≤ z)
    (hlow : D / Qr - 2 ≤ Nc) (hD : z ^ 8 / 2 ≤ D) : z ^ 6 ≤ Nc := by
  have hz0 : 0 < z := by linarith
  have h1 : z ^ 7 / 2 ≤ D / Qr := by
    rw [le_div_iff₀ hQ]
    have a1 : z ^ 7 / 2 * Qr ≤ z ^ 7 / 2 * z := mul_le_mul_of_nonneg_left hQz (by positivity)
    have e : z ^ 7 / 2 * z = z ^ 8 / 2 := by ring
    linarith
  have hz6 : (4 : ℝ) ^ 6 ≤ z ^ 6 := pow_le_pow_left₀ (by norm_num) hz4 6
  have h2 : 4 * z ^ 6 ≤ z ^ 7 := by
    have e : z ^ 7 = z ^ 6 * z := by ring
    rw [e]
    nlinarith [pow_pos hz0 6]
  norm_num at hz6
  linarith

lemma big_prime_arith (l q ℓ : ℝ) (hl1 : 1 ≤ l) (hq0 : 0 ≤ q) (hql : q ≤ l)
    (hℓ : 20 * l ^ 4 ≤ ℓ) : (2 * Real.pi * q) ^ 2 ≤ 2 / l ^ 2 * ℓ := by
  have hpi := Real.pi_gt_three
  have hpi' : Real.pi < 3.15 := Real.pi_lt_d2
  have hl2 : 0 < l ^ 2 := by positivity
  have h1 : (2 * Real.pi * q) ^ 2 ≤ 40 * q ^ 2 := by
    have : Real.pi ^ 2 ≤ 10 := by nlinarith
    have hq2 : 0 ≤ q ^ 2 := sq_nonneg q
    nlinarith
  have h2 : q ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hq0 hql 2
  have h3 : 40 * l ^ 2 ≤ 2 / l ^ 2 * ℓ := by
    have : 2 / l ^ 2 * (20 * l ^ 4) = 40 * l ^ 2 := by
      field_simp
      ring
    have h4 : 2 / l ^ 2 * (20 * l ^ 4) ≤ 2 / l ^ 2 * ℓ :=
      mul_le_mul_of_nonneg_left hℓ (by positivity)
    linarith
  linarith

lemma count_pieces (u t l R y0 : ℝ) (q Mp Pc : ℕ) (hq : 1 ≤ q) (hu0 : 0 < u) (ht0 : 0 < t)
    (hexpl : Real.exp l = u) (hR : R = Real.exp (t / u ^ 2)) (hy0 : y0 = Real.exp (t / 16))
    (hR2 : 2 ≤ R) (hMp : (Mp : ℝ) ≤ u ^ 2 / 16) (hPc : (Pc : ℝ) ≤ R + 1)
    (h16 : 16 * (q : ℝ) ≤ u) (hul : u ^ 2 * l ≤ t) (h20 : 20 * u ^ 2 ≤ t / 16) (hl0 : 0 ≤ l)
    (hu160 : 160 ≤ 10 * u ^ 2) :
    160 * (((Mp : ℝ) + 1) * ((((Pc : ℝ) + 1) * (2 * Real.pi * q + 1)) ^ Mp)) ≤ y0 ^ 3 := by
  have hpi' : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi := Real.pi_pos
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hy1 : 1 ≤ y0 := by
    rw [hy0]
    exact Real.one_le_exp (by positivity)
  have hu2 : 0 < u ^ 2 := by positivity
  have hMp0 : (0 : ℝ) ≤ Mp := Nat.cast_nonneg _
  -- the three factors
  have ha : 160 * ((Mp : ℝ) + 1) ≤ y0 := by
    have a1 : 160 * ((Mp : ℝ) + 1) ≤ t / 16 := by linarith
    have a2 := Real.add_one_le_exp (t / 16)
    rw [hy0]
    linarith
  have hc : (16 * (q : ℝ)) ^ Mp ≤ y0 := by
    calc (16 * (q : ℝ)) ^ Mp ≤ u ^ Mp := pow_le_pow_left₀ (by positivity) h16 Mp
      _ = Real.exp ((Mp : ℝ) * l) := by rw [← hexpl, Real.exp_nat_mul]
      _ ≤ Real.exp (t / 16) := by
          refine Real.exp_le_exp.mpr ?_
          have : (Mp : ℝ) * l ≤ u ^ 2 / 16 * l := mul_le_mul_of_nonneg_right hMp hl0
          linarith
      _ = y0 := hy0.symm
  have hd : R ^ Mp ≤ y0 := by
    calc R ^ Mp = Real.exp ((Mp : ℝ) * (t / u ^ 2)) := by rw [hR, Real.exp_nat_mul]
      _ ≤ Real.exp (t / 16) := by
          refine Real.exp_le_exp.mpr ?_
          have a1 : (Mp : ℝ) * (t / u ^ 2) ≤ u ^ 2 / 16 * (t / u ^ 2) :=
            mul_le_mul_of_nonneg_right hMp (by positivity)
          have e : u ^ 2 / 16 * (t / u ^ 2) = t / 16 := by field_simp
          linarith
      _ = y0 := hy0.symm
  have hbase : ((Pc : ℝ) + 1) * (2 * Real.pi * q + 1) ≤ (16 * (q : ℝ)) * R := by
    have b1 : (Pc : ℝ) + 1 ≤ 2 * R := by linarith
    have b2 : 2 * Real.pi * q + 1 ≤ 8 * q := by nlinarith
    have b3 : (0 : ℝ) ≤ (Pc : ℝ) + 1 := by positivity
    calc ((Pc : ℝ) + 1) * (2 * Real.pi * q + 1) ≤ (2 * R) * (8 * q) :=
          mul_le_mul b1 b2 (by positivity) (by linarith)
      _ = (16 * (q : ℝ)) * R := by ring
  have hpowbase : (((Pc : ℝ) + 1) * (2 * Real.pi * q + 1)) ^ Mp ≤ (16 * (q : ℝ)) ^ Mp * R ^ Mp := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase Mp
  have hcd : (16 * (q : ℝ)) ^ Mp * R ^ Mp ≤ y0 * y0 :=
    mul_le_mul hc hd (by positivity) (by linarith)
  have h1 : 160 * (((Mp : ℝ) + 1) * ((((Pc : ℝ) + 1) * (2 * Real.pi * q + 1)) ^ Mp))
      = (160 * ((Mp : ℝ) + 1)) * ((((Pc : ℝ) + 1) * (2 * Real.pi * q + 1)) ^ Mp) := by ring
  rw [h1]
  calc (160 * ((Mp : ℝ) + 1)) * ((((Pc : ℝ) + 1) * (2 * Real.pi * q + 1)) ^ Mp)
      ≤ y0 * (y0 * y0) := mul_le_mul ha (hpowbase.trans hcd) (by positivity) (by linarith)
    _ = y0 ^ 3 := by ring

end E69S3

open E69S3

set_option maxHeartbeats 2000000 in
lemma step_H2 : OMA.R_Erdos69_erdos_69_R1_H1_R1.H2 := by
  classical
  intro q hq
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ, L0 = max (6 * 10 ^ 12) (5000 * (q : ℝ)) := ⟨_, rfl⟩
  refine ⟨⌈Real.exp (Real.exp (Real.exp L0))⌉₊, fun x hx => ?_⟩
  intro K H Q b p s
  dsimp only
  intro hK hH hE hpinj hW hQ hWb
  have hxr : Real.exp (Real.exp (Real.exp L0)) ≤ x :=
    (Nat.le_ceil _).trans (by exact_mod_cast hx)
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hxr
  have h1 : Real.exp (Real.exp L0) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxr
  have h1pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos _) h1
  have h2 : Real.exp L0 ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le h1pos).mpr h1
  have h2pos : 0 < Real.log (Real.log x) := lt_of_lt_of_le (Real.exp_pos _) h2
  have h3 : L0 ≤ Real.log (Real.log (Real.log x)) := (Real.le_log_iff_exp_le h2pos).mpr h2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.log x := ⟨_, rfl⟩
  rw [← ht] at h1 h1pos h2 h2pos h3
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.log t := ⟨_, rfl⟩
  rw [← hu] at h2 h2pos h3
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log u := ⟨_, rfl⟩
  rw [← ht, ← hu, ← hl] at hK hH hE
  rw [← ht, ← hu]
  have hlL : L0 ≤ l := by rw [hl]; exact h3
  have hl6 : 6 * 10 ^ 12 ≤ l := by rw [hL0] at hlL; exact (le_max_left _ _).trans hlL
  have hlq : 5000 * (q : ℝ) ≤ l := by rw [hL0] at hlL; exact (le_max_right _ _).trans hlL
  have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hl6
  have hl1 : 1 ≤ l := le_trans (by norm_num) hl6
  have hexpl : Real.exp l = u := by rw [hl, Real.exp_log h2pos]
  have hexpu : Real.exp u = t := by rw [hu, Real.exp_log h1pos]
  have hexpt : Real.exp t = x := by rw [ht, Real.exp_log hx0]
  obtain ⟨hu1, ht4, hf3, hf4, hf5, hf6, hf7⟩ := scale2 l u t q hl6 hlq hexpl hexpu
  have hu0 : 0 < u := by linarith
  have hubig : (6 * 10 ^ 12 : ℝ) ≤ u := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht4
  have hqR1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hql : (q : ℝ) ≤ l := by linarith
  have hhalf : Real.exp (l / 2) ≤ u := by
    rw [← hexpl]
    exact Real.exp_le_exp.mpr (by linarith)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌊Real.exp (l ^ 3)⌋₊ := ⟨_, rfl⟩
  obtain ⟨hK0, hF1, hF2, hMP, h2D, hQb⟩ := numeric3 l hl6 K H M hK hH hM
  have hp' : ∀ E ∈ (Finset.range K).powerset,
      (p E).Prime ∧ p E ≤ M ∧ |s E| ≤ 8 * (K : ℤ) ^ 2 * (p E : ℤ) := by
    intro E hE'
    obtain ⟨e1, _, e3, e4, _⟩ := hE E hE'
    refine ⟨e1, ?_, e4⟩
    rw [hM]
    exact Nat.le_floor e3
  obtain ⟨hrabs, hdist, hQ0, hQle, hprime⟩ := adm_bounds K H Q M _ p s hK0 hp' rfl hW hQ
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = Real.exp (t / 8) := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; exact Real.exp_pos _
  have hz8 : z ^ 8 = x := by
    rw [hz, ← Real.exp_nat_mul, ← hexpt]
    congr 1
    push_cast
    ring
  have hBz : Real.exp (Real.exp (l / 2)) ≤ z := by
    rw [hz]
    refine Real.exp_le_exp.mpr ?_
    have : u ≤ t / 8 := by
      have := Real.quadratic_le_exp_of_nonneg (x := u) (by linarith)
      rw [hexpu] at this
      nlinarith
    linarith
  have hzl : l / 2 + 2 ≤ z := by
    have a1 := Real.add_one_le_exp (Real.exp (l / 2))
    have a2 := Real.add_one_le_exp (l / 2)
    linarith
  have hz4 : 4 ≤ z := by linarith
  have hQz : (Q : ℝ) ≤ z := (Nat.cast_le.mpr hQle).trans (hQb.trans hBz)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hDz : ((2 * ((K + H + 8 * K ^ 2) * M) : ℕ) : ℝ) ≤ z := h2D.trans hBz
  have hxz : (x : ℝ) = z ^ 8 := hz8.symm
  have hMD : M ≤ 2 * ((K + H + 8 * K ^ 2) * M) := by
    have : M ≤ (K + H + 8 * K ^ 2) * M := Nat.le_mul_of_pos_left M (by omega)
    omega
  have hNcard : z ^ 6 ≤ (((Finset.Icc (x / 2) x).filter (fun n => n % Q = b % Q)).card : ℝ) := by
    have hap := ap_count (x / 2) x Q b hQ0 (by omega)
    rw [abs_le] at hap
    have hhalf' : ((x / 2 : ℕ) : ℝ) ≤ (x : ℝ) / 2 := by
      have : 2 * (x / 2) ≤ x := Nat.mul_div_le x 2
      have : (2 : ℝ) * ((x / 2 : ℕ) : ℝ) ≤ x := by exact_mod_cast this
      linarith
    have hnum : (x : ℝ) / 2 ≤ (x : ℝ) + 1 - ((x / 2 : ℕ) : ℝ) := by linarith
    have hnum' : z ^ 8 / 2 ≤ (x : ℝ) + 1 - ((x / 2 : ℕ) : ℝ) := by
      rw [← hxz]
      exact hnum
    exact arith_N z _ ((x : ℝ) + 1 - ((x / 2 : ℕ) : ℝ)) Q hz4 hQR hQz (by linarith [hap.1]) hnum'
  have hNne : ((Finset.Icc (x / 2) x).filter (fun n => n % Q = b % Q)).Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < (((Finset.Icc (x / 2) x).filter (fun n => n % Q = b % Q)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hNcard
    exact_mod_cast this
  -- the threshold R
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (x : ℝ) ^ (1 / u ^ 2) := ⟨_, rfl⟩
  rw [← hRdef]
  have hRexp : R = Real.exp (t / u ^ 2) := by
    rw [hRdef, Real.rpow_def_of_pos hx0, ← ht]
    congr 1
    ring
  have hu3 : u ^ 3 < t := by
    have : u ^ 3 * 24 < u ^ 4 := by nlinarith [pow_pos hu0 3]
    linarith
  have hBR : Real.exp (Real.exp (l / 2)) < R := by
    rw [hRexp]
    refine Real.exp_lt_exp.mpr ?_
    have : u < t / u ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      calc u * u ^ 2 = u ^ 3 := by ring
        _ < t := hu3
    linarith
  have hR2 : 2 ≤ R := by
    have a1 := Real.add_one_le_exp (Real.exp (l / 2))
    have a2 := Real.add_one_le_exp (l / 2)
    linarith
  have hR0 : 0 ≤ R := by linarith
  have hlogR : Real.log R = t / u ^ 2 := by rw [hRexp, Real.log_exp]
  obtain ⟨w0, w1, w2⟩ := weights K H hK0
  -- positivity of n + r
  have hpos : ∀ n ∈ (Finset.Icc (x / 2) x).filter (fun n => n % Q = b % Q),
      ∀ a ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      (n : ℤ) + ((p a.1 : ℤ) * (a.2 : ℤ) - s a.1) ≠ 0 := by
    intro n hn a ha
    have hnI := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn2 : x ≤ 2 * n + 1 := by omega
    have hn2R : (x : ℝ) ≤ 2 * n + 1 := by exact_mod_cast hn2
    have hra := hrabs a ha
    have hD : (((K + H + 8 * K ^ 2) * M : ℕ) : ℝ) < n := by
      have e : ((2 * ((K + H + 8 * K ^ 2) * M) : ℕ) : ℝ)
          = 2 * (((K + H + 8 * K ^ 2) * M : ℕ) : ℝ) := by push_cast; ring
      rw [e] at hDz
      have hz7 : (4 : ℝ) ^ 7 ≤ z ^ 7 := pow_le_pow_left₀ (by norm_num) hz4 7
      have hz8' : (4 : ℝ) ^ 7 * z ≤ z ^ 8 := by
        have e8 : z ^ 8 = z ^ 7 * z := by ring
        rw [e8]
        exact mul_le_mul_of_nonneg_right hz7 hz0.le
      have hDn0 : (0 : ℝ) ≤ (((K + H + 8 * K ^ 2) * M : ℕ) : ℝ) := Nat.cast_nonneg _
      norm_num at hz8'
      linarith
    have hD' : (((K + H + 8 * K ^ 2) * M : ℕ) : ℤ) < n := by exact_mod_cast hD
    have := abs_le.mp hra
    intro h0
    linarith [this.1]
  -- parameters
  obtain ⟨Mp, hMp⟩ : ∃ Mp : ℕ, Mp = ⌊u ^ 2 / 16⌋₊ := ⟨_, rfl⟩
  have hMple : (Mp : ℝ) ≤ u ^ 2 / 16 := by
    rw [hMp]
    exact Nat.floor_le (by positivity)
  have hMplt : u ^ 2 / 16 < Mp + 1 := by
    rw [hMp]
    exact Nat.lt_floor_add_one _
  have hMp7 : 7 ≤ Mp := by
    rw [hMp]
    refine Nat.le_floor ?_
    have : u ≤ u ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    push_cast
    linarith
  obtain ⟨ja, hja⟩ : ∃ ja : ℕ, ja = ⌈Real.exp (l / 2) / Real.log 2⌉₊ + 20 := ⟨_, rfl⟩
  obtain ⟨jb, hjb⟩ : ∃ jb : ℕ, jb = ⌊t / (u ^ 2 * Real.log 2)⌋₊ := ⟨_, rfl⟩
  obtain ⟨hja1, hjb1, hjab, hja20, hlogratio⟩ :=
    ja_jb l u t ja jb hl6 hexpl hexpu hu1 ht4 hf5 hja hjb
  have hH0 : 0 < H := by
    rw [hH]
    exact Nat.floor_pos.mpr (one_le_pow₀ hl1)
  have hq2K : (q : ℝ) ≤ 2 ^ K := by
    have e : (2 : ℝ) ^ (K + 1) = 2 * 2 ^ K := by ring
    rw [e] at hF2
    have h2l : 2 * l ≤ l * l := mul_le_mul_of_nonneg_right (by linarith) hl0.le
    have hsq : l ^ 2 = l * l := sq l
    linarith
  have hre := re_bound K H hH0 (q : ℝ) (Nat.cast_nonneg q) hq2K
  have hre' : ∑ a ∈ (Finset.range K).powerset ×ˢ Finset.Ico (K + 1) (K + H + 1),
      (Real.cos (2 * Real.pi * ((q : ℝ) * ((-1 : ℝ) ^ a.1.card / 2 ^ a.2))) - 1)
      ≤ -(2 / l ^ 2) := by
    refine hre.trans ?_
    have h2K : (0 : ℝ) < 2 ^ K := by positivity
    have a1 : 2 / l ^ 2 ≤ 2 / (2 : ℝ) ^ K := div_le_div_of_nonneg_left (by norm_num) h2K hF1
    have a2 : 2 / (2 : ℝ) ^ K ≤ 2 * (q : ℝ) ^ 2 / 2 ^ K := by
      refine div_le_div_of_nonneg_right ?_ h2K.le
      have : (1 : ℝ) ≤ (q : ℝ) ^ 2 := one_le_pow₀ hqR1
      linarith
    linarith
  -- the set of primes for the decay
  have h2jaR : ((2 * ((K + H + 8 * K ^ 2) * M) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ja := h2D.trans hja1
  have h2jaN : 2 * ((K + H + 8 * K ^ 2) * M) ≤ 2 ^ ja := by exact_mod_cast h2jaR
  have hjaI : ja + 2 * ((jb - ja) / 2) ≤ jb := by omega
  have h2jbR : (2 : ℝ) ^ jb ≤ R := by rw [hRexp]; exact hjb1
  have hP' : (Finset.Ioc (2 ^ ja) (2 ^ (ja + 2 * ((jb - ja) / 2)))).filter Nat.Prime
      ⊆ ((Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime).filter (fun ℓ => Nat.Coprime Q ℓ) := by
    intro ℓ hℓ
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨b1, b2⟩ := Finset.mem_Ioc.mp a1
    have c1 : ℓ ≤ 2 ^ jb := b2.trans (Nat.pow_le_pow_right (by norm_num) hjaI)
    have c2 : (ℓ : ℝ) ≤ R := by
      have : (ℓ : ℝ) ≤ ((2 ^ jb : ℕ) : ℝ) := by exact_mod_cast c1
      push_cast at this
      linarith
    have c3 : ℓ ≤ ⌊R⌋₊ := Nat.le_floor c2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), a2⟩, ?_⟩
    exact (hprime ℓ a2 (by omega) (by omega)).1
  have hbig : ∀ ℓ ∈ (Finset.Ioc (2 ^ ja) (2 ^ (ja + 2 * ((jb - ja) / 2)))).filter Nat.Prime,
      (2 * Real.pi * (q : ℝ)) ^ 2 ≤ 2 / l ^ 2 * ℓ := by
    intro ℓ hℓ
    obtain ⟨a1, _⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨b1, _⟩ := Finset.mem_Ioc.mp a1
    have c1 : (2 : ℝ) ^ ja ≤ ℓ := by
      have : ((2 ^ ja : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast b1.le
      push_cast at this
      exact this
    have c2 := exp_half_big l hl6
    have c3 := Real.add_one_le_exp (Real.exp (l / 2))
    have c4 : l ^ 4 ≤ l ^ 11 := pow_le_pow_right₀ hl1 (by norm_num)
    have c5 : 20 * l ^ 4 ≤ 3 * l ^ 11 := by
      have : l ^ 11 = l ^ 4 * l ^ 7 := by ring
      have h7 : (7 : ℝ) ≤ l ^ 7 := le_trans (by linarith) (le_self_pow₀ hl1 (by norm_num))
      have h4 : 0 ≤ l ^ 4 := by positivity
      have h47 := mul_le_mul_of_nonneg_left h7 h4
      linarith
    exact big_prime_arith l q ℓ hl1 (Nat.cast_nonneg q) hql (by linarith)
  have hprod : 8 ≤ 2 / l ^ 2 * ∑ ℓ ∈ (Finset.Ioc (2 ^ ja)
      (2 ^ (ja + 2 * ((jb - ja) / 2)))).filter Nat.Prime, (1 : ℝ) / ℓ := by
    have hlow := prime_recip_lower ja hja20 ((jb - ja) / 2)
    have hl2 : 0 < l ^ 2 := by positivity
    have h4 : 4 * l ^ 2 ≤ ∑ ℓ ∈ (Finset.Ioc (2 ^ ja)
        (2 ^ (ja + 2 * ((jb - ja) / 2)))).filter Nat.Prime, (1 : ℝ) / ℓ := by linarith
    have h5 : 2 / l ^ 2 * (4 * l ^ 2) = 8 := by
      field_simp
      norm_num
    have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2 / l ^ 2 by positivity)
    linarith
  -- the reciprocal sum over all primes up to R
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' := Real.log_two_gt_d9
  have hL : ∑ ℓ ∈ ((Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime).filter
      (fun ℓ => Nat.Coprime Q ℓ), (1 : ℝ) / ℓ ≤ 4 * (1 + u) := by
    have hsubT : ∑ ℓ ∈ ((Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime).filter
        (fun ℓ => Nat.Coprime Q ℓ), (1 : ℝ) / ℓ
        ≤ ∑ ℓ ∈ (Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / ℓ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)
    obtain ⟨j1, hj1⟩ : ∃ j1 : ℕ, j1 = Nat.log 2 ⌊R⌋₊ := ⟨_, rfl⟩
    have hfR : 2 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR2)
    have hj11 : 1 ≤ j1 := by
      rw [hj1]
      exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hprop : ∀ ℓ ∈ (Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime,
        ℓ.Prime ∧ 2 ^ 1 ≤ ℓ ∧ ℓ < 2 ^ (j1 + 1) := by
      intro ℓ hℓ
      obtain ⟨a1, a2⟩ := Finset.mem_filter.mp hℓ
      have a3 := Finset.mem_range.mp a1
      have a4 : ⌊R⌋₊ < 2 ^ (j1 + 1) := by
        rw [hj1]
        exact Nat.lt_pow_succ_log_self (by norm_num) _
      exact ⟨a2, a2.two_le, by omega⟩
    have hsum := prime_recip_sum _ 1 j1 (le_refl 1) hj11 hprop
    have hj1t : (j1 : ℝ) ≤ t := by
      have c1 : 2 ^ j1 ≤ ⌊R⌋₊ := by
        rw [hj1]
        exact Nat.pow_log_le_self 2 (by omega)
      have c2 : (2 : ℝ) ^ j1 ≤ R := by
        have c3 : ((2 ^ j1 : ℕ) : ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast c1
        have c4 := Nat.floor_le hR0
        push_cast at c3
        linarith
      have c5 := Real.log_le_log (by positivity) c2
      rw [Real.log_pow, hlogR] at c5
      have hu2 : (2 : ℝ) ≤ u ^ 2 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
      have c6 : t / u ^ 2 ≤ t / 2 := div_le_div_of_nonneg_left ht0.le (by norm_num) hu2
      have hj0 : (0 : ℝ) ≤ j1 := Nat.cast_nonneg _
      have c7 : (j1 : ℝ) * (1 / 2) ≤ (j1 : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hj0
      linarith
    have hj1pos : (0 : ℝ) < j1 := by exact_mod_cast hj11
    have hlogj : Real.log (j1 : ℝ) ≤ u := by
      rw [hu]
      exact Real.log_le_log hj1pos hj1t
    simp only [Nat.cast_one, Real.log_one, sub_zero] at hsum
    linarith
  have hpi' : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi := Real.pi_pos
  have hfact : 6 * (2 * Real.pi * (q : ℝ) * ∑ ℓ ∈ ((Finset.range (⌊R⌋₊ + 1)).filter
      Nat.Prime).filter (fun ℓ => Nat.Coprime Q ℓ), (1 : ℝ) / ℓ) ≤ Mp := by
    have hS0 : 0 ≤ ∑ ℓ ∈ ((Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime).filter
        (fun ℓ => Nat.Coprime Q ℓ), (1 : ℝ) / ℓ := Finset.sum_nonneg fun _ _ => by positivity
    have a1 : 2 * Real.pi * (q : ℝ) * ∑ ℓ ∈ ((Finset.range (⌊R⌋₊ + 1)).filter
        Nat.Prime).filter (fun ℓ => Nat.Coprime Q ℓ), (1 : ℝ) / ℓ
        ≤ 2 * 3.15 * (q : ℝ) * (4 * (1 + u)) := by
      have b1 : 2 * Real.pi * (q : ℝ) ≤ 2 * 3.15 * (q : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg q)
      exact mul_le_mul b1 hL hS0 (by positivity)
    have a2 : 6 * (2 * 3.15 * (q : ℝ) * (4 * (1 + u))) ≤ 152 * (q : ℝ) * (1 + u) := by
      have h0 : (0 : ℝ) ≤ (q : ℝ) * (1 + u) := by positivity
      have e1 : 6 * (2 * 3.15 * (q : ℝ) * (4 * (1 + u))) = 151.2 * ((q : ℝ) * (1 + u)) := by ring
      have e2 : 152 * (q : ℝ) * (1 + u) = 152 * ((q : ℝ) * (1 + u)) := by ring
      rw [e1, e2]
      linarith
    linarith
  -- the counting error
  obtain ⟨y0, hy0⟩ : ∃ y0 : ℝ, y0 = Real.exp (t / 16) := ⟨_, rfl⟩
  have hy12 : y0 ^ 12 = z ^ 6 := by
    rw [hy0, hz, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hy1 : 1 ≤ y0 := by
    rw [hy0]
    exact Real.one_le_exp (by positivity)
  have hPc : ((((Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime).filter
      (fun ℓ => Nat.Coprime Q ℓ)).card : ℝ) ≤ R + 1 := by
    have c1 : (((Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime).filter
        (fun ℓ => Nat.Coprime Q ℓ)).card ≤ ⌊R⌋₊ + 1 := by
      refine (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans ?_)
      rw [Finset.card_range]
    have c2 : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR0
    have c3 : ((((Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime).filter
        (fun ℓ => Nat.Coprime Q ℓ)).card : ℝ) ≤ (⌊R⌋₊ : ℝ) + 1 := by exact_mod_cast c1
    linarith
  have hcount : 160 * (((Mp : ℝ) + 1) * (((((Finset.range (⌊R⌋₊ + 1)).filter Nat.Prime).filter
        (fun ℓ => Nat.Coprime Q ℓ)).card + 1 : ℝ) * (2 * Real.pi * (q : ℝ) + 1)) ^ Mp)
      ≤ (((Finset.Icc (x / 2) x).filter (fun n => n % Q = b % Q)).card : ℝ) := by
    have h := count_pieces u t l R y0 q Mp _ hq hu0 ht0 hexpl hRexp hy0 hR2 hMple hPc hf6 hf4 hf7
      hl0.le (by
        have : u ≤ u ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
        linarith)
    have h3 : y0 ^ 3 ≤ y0 ^ 12 := pow_le_pow_right₀ hy1 (by norm_num)
    linarith
  exact h2_main (x / 2) x Q b hQ0 (by omega) _
    (fun a => (p a.1 : ℤ) * (a.2 : ℤ) - s a.1) (fun a => (-1 : ℝ) ^ a.1.card / 2 ^ a.2)
    (q : ℝ) R (2 / l ^ 2) (Nat.cast_nonneg q) hR0 (by positivity) Mp hMp7 _ hNne hpos
    (fun ℓ hℓ hco => sep_of_coprime K H Q _ p s rfl hW hQ ℓ hℓ hco) w1 hre' hP' hbig hprod hfact
    hcount
end Child2


namespace Child3

/- The full second-moment bound combines the finite covariance estimate with the Mertens-window estimate.

Credit: @marcusbuffett. The second moment splits into a finite variance bound
for distinct residue classes and a numerical estimate for the reciprocal prime sum.
The cube weights, separations and progression modulus are handled explicitly below. -/

namespace OMA.R_Erdos69_erdos_69_R1_H1_R1_H3_R1
open Finset Filter
open scoped Classical
open OMA.R_Erdos69_erdos_69_R1_H1_R1 (geom_one geom_two sign_sum)

/-- Finite variance estimate. Different primes impose independent congruences up to
a bounded rounding error. At a single prime the distinct shifts are disjoint. -/
def H1 : Prop :=
  ∀ (L U Q b : ℕ) (S : Finset (Finset ℕ × ℕ)) (P : Finset ℕ)
    (r : Finset ℕ × ℕ → ℤ) (w : Finset ℕ × ℕ → ℝ),
    0 < Q → (∀ p ∈ P, p.Prime ∧ ¬p ∣ Q) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ p ∈ P, ¬(p:ℤ) ∣ r i-r j) →
    (∑ i ∈ S, w i) = 0 →
    let N := (Icc L U).filter (fun n => n%Q=b%Q)
    ∑ n ∈ N, (∑ i ∈ S, w i * ((P.filter fun (p : ℕ) => (p:ℤ) ∣ (n:ℤ)+r i).card:ℝ))^2 ≤
      (N.card:ℝ)*(∑ i ∈ S, (w i)^2)*(∑ p ∈ P, (1:ℝ)/p) +
      4*((P.card:ℝ)*(∑ i ∈ S, |w i|))^2

/-- The reciprocal prime sum and the two-prime rounding error fit the specified
error budget, uniformly in the residue class and in the upper endpoint. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    let l := Real.log (Real.log (Real.log x))
    let K := ⌊2*Real.log l / Real.log 2⌋₊
    let D := Real.exp (4*l^11)
    let R := (x:ℝ)^(1/Real.log (Real.log x)^2)
    100 ≤ l ∧ 0 < K ∧ (2:ℝ)^K ≤ l^2 ∧ 2*D < R ∧ D < (x/2:ℕ) ∧
    ∀ y : ℝ, y ≤ (x:ℝ)^(1/50:ℝ) → ∀ Q b : ℕ, 0 < Q → (Q:ℝ) ≤ D →
      let N := (Icc (x/2) x).filter fun n => n%Q=b%Q
      let P : Finset ℕ := (range (⌊y⌋₊+1)).filter fun (p : ℕ) => p.Prime ∧ R < p ∧ (p:ℝ) ≤ y
      (N.card:ℝ)*(1/(3*2^K))*(∑ p ∈ P, (1:ℝ)/p) + 4*(P.card:ℝ)^2 ≤ η*N.card


lemma finite_bounds (l : ℝ) (hl : 100 ≤ l) (K H : ℕ)
    (hC : (2:ℝ)^K ≤ l^2) (hK : (K:ℝ) ≤ l^2) (hH : (H:ℝ) ≤ l^2)
    (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ)
    (hp : ∀ E ∈ (range K).powerset, (p E:ℝ) ≤ Real.exp (l^3) ∧
      |s E| ≤ 8*(K:ℤ)^2*p E) :
    let C := (range K).powerset
    let S := C ×ˢ Ico (K+1) (K+H+1)
    let r (a : Finset ℕ × ℕ) : ℤ := (p a.1:ℤ)*a.2-s a.1
    let W := ∏ a ∈ S.offDiag, (r a.1-r a.2).natAbs
    W ≠ 0 →
      (((∏ E ∈ C, p E) * (∏ q ∈ W.primeFactors \ C.image p, q^W.factorization q) : ℕ):ℝ) ≤
        Real.exp (4*l^11) ∧
      (∀ E ∈ C, |(s E:ℝ)| ≤ Real.exp (4*l^11)) ∧
      ∀ a ∈ S, |(r a:ℝ)| ≤ Real.exp (4*l^11) := by
  classical
  intro C S r W hW
  have hl0 : 0 ≤ l := by linarith
  have grow {i j : ℕ} (hij : i ≤ j) : l^i ≤ l^j := pow_le_pow_right₀ (by linarith) hij
  have hP := Real.pow_div_factorial_le_exp (l^3) (pow_nonneg hl0 3) 2
  norm_num at hP
  have hl4 : 100*l^4 ≤ l^6 := by
    have hl2 : 100 ≤ l^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hl2 (pow_nonneg hl0 4)]
  have hlocal : 2*l^2+8*l^4 ≤ Real.exp (l^3) := by
    nlinarith only [hP,hl4,grow (i:=2) (j:=4) (by decide),pow_nonneg hl0 4]
  have h2P : 2 ≤ Real.exp (l^3) := by
    nlinarith [Real.add_one_le_exp (l^3),grow (i:=1) (j:=3) (by decide)]
  have hK2 : (K:ℝ)^2 ≤ l^4 := by
    calc
      _ ≤ (l^2)^2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK 2
      _ = _ := by ring
  have hss (E) (he : E ∈ C) : |(s E:ℝ)| ≤ (8*l^4)*Real.exp (l^3) := by
    have orig : |(s E:ℝ)| ≤ 8*(K:ℝ)^2*(p E:ℝ) := by exact_mod_cast (hp E he).2
    exact orig.trans (mul_le_mul (by linarith : 8*(K:ℝ)^2 ≤ 8*l^4) (hp E he).1
      (Nat.cast_nonneg _) (by positivity))
  have hr (a) (ha : a ∈ S) : |(r a:ℝ)| ≤ Real.exp (2*l^3) := by
    obtain ⟨he,hh⟩ := mem_product.mp ha
    have hval : (a.2:ℝ) ≤ 2*l^2 := by
      have ha' : a.2 ≤ K+H := by have := (mem_Ico.mp hh).2; omega
      have h' : (a.2:ℝ) ≤ K+(H:ℝ) := by exact_mod_cast ha'
      linarith
    have hv := mul_le_mul hval (hp a.1 he).1 (Nat.cast_nonneg _) (by positivity)
    change |(((p a.1:ℤ)*(a.2:ℤ)-s a.1:ℤ):ℝ)| ≤ _
    push_cast
    calc
      _ ≤ |(p a.1:ℝ)*a.2| + |(s a.1:ℝ)| := abs_sub _ _
      _ ≤ (2*l^2+8*l^4)*Real.exp (l^3) := by
        rw [abs_of_nonneg (by positivity : 0 ≤ (p a.1:ℝ)*a.2)]
        nlinarith only [hv,hss a.1 he]
      _ ≤ Real.exp (l^3)*Real.exp (l^3) :=
        mul_le_mul_of_nonneg_right hlocal (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hc : (C.card:ℝ) ≤ l^2 := by simpa [C] using hC
  have hS : (S.card:ℝ) ≤ l^4 := by
    have z : S.card = C.card * H := by simp [S]
    rw [z,Nat.cast_mul]
    calc
      _ ≤ l^2*l^2 := mul_le_mul hc hH (Nat.cast_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hoff : (S.offDiag.card:ℝ) ≤ l^8 := by
    have hsub : S.offDiag ⊆ S ×ˢ S := fun a ha =>
      mem_product.mpr ⟨(mem_offDiag.mp ha).1,(mem_offDiag.mp ha).2.1⟩
    have h' : S.offDiag.card ≤ S.card*S.card := by simpa using card_le_card hsub
    have hh : (S.offDiag.card:ℝ) ≤ (S.card:ℝ)*S.card := by exact_mod_cast h'
    calc
      _ ≤ _ := hh
      _ ≤ l^4*l^4 := mul_le_mul hS hS (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hWle : (W:ℝ) ≤ Real.exp (3*l^11) := by
    dsimp only [W]
    push_cast
    calc
      _ ≤ ∏ _ ∈ S.offDiag, Real.exp (3*l^3) := by
        apply Finset.prod_le_prod
        · intros; positivity
        · intro a ha
          obtain ⟨h1,h2,_⟩ := mem_offDiag.mp ha
          have h' : |(r a.1:ℝ)-(r a.2:ℝ)| ≤ Real.exp (2*l^3)+Real.exp (2*l^3) :=
            (abs_sub _ _).trans (add_le_add (hr _ h1) (hr _ h2))
          have he : Real.exp (3*l^3) = Real.exp (l^3)*Real.exp (2*l^3) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [he]
          have := mul_le_mul_of_nonneg_right h2P (Real.exp_pos (2*l^3)).le
          simp only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] 
          linarith
      _ = Real.exp ((S.offDiag.card:ℝ)*(3*l^3)) := by simp [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hoff (show 0 ≤ 3*l^3 by positivity)])
  have hPle : ((∏ E ∈ C, p E : ℕ):ℝ) ≤ Real.exp (l^11) := by
    push_cast
    calc
      _ ≤ ∏ _ ∈ C, Real.exp (l^3) := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
        (fun E he => (hp E he).1)
      _ = Real.exp ((C.card:ℝ)*l^3) := by simp [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hl0 3),grow (i:=5) (j:=11) (by decide)])
  have hD : (∏ q ∈ W.primeFactors \ C.image p, q ^ W.factorization q) ≤ W := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero hW)
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hW]
    exact prod_dvd_prod_of_subset _ _ _ sdiff_subset
  have hex : Real.exp (2*l^3) ≤ Real.exp (4*l^11) := Real.exp_le_exp.mpr (by
    nlinarith [grow (i:=3) (j:=11) (by decide),pow_nonneg hl0 11])
  refine ⟨?_,?_,fun a ha => (hr a ha).trans hex⟩
  · rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp (l^11) * Real.exp (3*l^11) := mul_le_mul hPle
        (le_trans (by exact_mod_cast hD) hWle) (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · intro E he
    apply (hss E he).trans
    apply le_trans _ hex
    rw [show 2*l^3 = l^3+l^3 by ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith [sq_nonneg l]



lemma weights (K H : ℕ) (hk : 0<K) :
    let S := (range K).powerset ×ˢ Ico (K+1) (K+H+1)
    let w (a : Finset ℕ × ℕ) := (-1:ℝ)^a.1.card/2^a.2
    (∑ i ∈ S, w i) = 0 ∧ (∑ i ∈ S, |w i|) ≤ 1 ∧
      (∑ i ∈ S, (w i)^2) ≤ 1/(3*2^K) := by
  classical
  dsimp only
  simp only [sum_product]
  constructor
  · rw [sum_comm]
    apply sum_eq_zero
    intro h _
    rw [← sum_div,sign_sum K hk,zero_div]
  constructor
  · rw [sum_comm]
    simp only [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
    simp only [sum_const,card_powerset,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one_div]
    rw [geom_one]
    linarith [show (0:ℝ) ≤ 1/2^H by positivity]
  · rw [sum_comm]
    simp only [div_pow,← pow_mul,show ∀ c : ℕ, (-1:ℝ)^(c*2)=1 by
      intro c; rw [mul_comm,pow_mul]; norm_num]
    simp only [sum_const,card_powerset,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one_div]
    simp_rw [pow_mul (2:ℝ) _ 2]
    rw [geom_two]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [show (0:ℝ) ≤ 1/(2^H:ℝ)^2 by positivity]

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos69_erdos_69_R1_H1_R1.H3 := by
  classical
  intro variance numeric η hη
  apply eventually_atTop.mp
  filter_upwards [numeric η hη] with x hx
  let l := Real.log (Real.log (Real.log x))
  let D := Real.exp (4*l^11)
  let R := (x:ℝ) ^ (1/Real.log (Real.log x)^2)
  intro y hy K H Q b p s
  dsimp only
  intro hK hH hs hi hW hQ _
  obtain ⟨hl,hKpos,hC,hDR,hDx,small⟩ := hx
  rw [← hK] at hKpos hC small
  let C := (range K).powerset
  let S := C ×ˢ Ico (K+1) (K+H+1)
  let N := (Icc (x/2) x).filter fun n => n%Q=b%Q
  let P : Finset ℕ := (range (⌊y⌋₊+1)).filter fun (q : ℕ) => q.Prime ∧ R < q ∧ (q:ℝ) ≤ y
  let r (a : Finset ℕ × ℕ) : ℤ := (p a.1:ℤ)*a.2 - s a.1
  let w (a : Finset ℕ × ℕ) := (-1:ℝ)^a.1.card/2^a.2
  have hQp : 0 < Q := by
    rw [hQ]
    exact Nat.mul_pos (prod_pos fun E he => (hs E he).1.pos)
      (prod_pos fun q hq => pow_pos (Nat.pos_of_mem_primeFactors (mem_sdiff.mp hq).1) _)
  have hKsmall : (K:ℝ) ≤ l^2 := le_trans (by exact_mod_cast K.lt_two_pow_self.le) hC
  obtain ⟨hQD,_,hshift⟩ := finite_bounds l hl K H hC hKsmall
    (show (H:ℝ) ≤ l^2 from hH ▸ Nat.floor_le (sq_nonneg l))
    p s (fun E he => ⟨(hs E he).2.2.1,(hs E he).2.2.2.1⟩) hW
  rw [← hQ] at hQD
  have locQ (q : ℕ) (hq : q ∈ P) : q.Prime ∧ ¬q ∣ Q := by
    obtain ⟨hp,hr,_⟩ := (mem_filter.mp hq).2
    refine ⟨hp,fun hd => ?_⟩
    have hle : (q:ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQp hd
    have := Real.exp_pos (4*l^11)
    change 2*D < R at hDR
    change (Q:ℝ) ≤ D at hQD
    dsimp only [D] at *
    linarith
  have locDiff (i) (hiS : i ∈ S) (j) (hjS : j ∈ S) (hne : i≠j) (q : ℕ) (hq : q ∈ P) :
      ¬(q:ℤ) ∣ r i-r j := by
    have hne' : (r i-r j).natAbs ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hW) (i,j) (mem_offDiag.mpr ⟨hiS,hjS,hne⟩)
    intro hd
    have hle : (q:ℝ) ≤ (r i-r j).natAbs := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hne') (Int.natCast_dvd.mp hd)
    rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] at hle
    have hu := (abs_sub (r i:ℝ) (r j:ℝ)).trans (add_le_add (hshift i hiS) (hshift j hjS))
    change |(r i:ℝ)-(r j:ℝ)| ≤ D+D at hu
    change 2*D < R at hDR
    have hR := (mem_filter.mp hq).2.2.1
    linarith
  have count (n) (hn : n ∈ N) (i) (hiS : i ∈ S) :
      ((n:ℤ)+r i).natAbs.primeFactors.filter (fun q : ℕ => R < q ∧ (q:ℝ) ≤ y) =
      P.filter fun (q : ℕ) => (q:ℤ) ∣ (n:ℤ)+r i := by
    have hn' : ((x/2:ℕ):ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).1
    have hr : |(r i:ℝ)| ≤ D := hshift i hiS
    have hpos : 0 < (n:ℝ)+(r i:ℝ) := by
      change D < ((x/2:ℕ):ℝ) at hDx
      linarith [neg_abs_le (r i:ℝ)]
    have hne : ((n:ℤ)+r i).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr
      (show (n:ℤ)+r i ≠ 0 by exact_mod_cast hpos.ne')
    ext q
    simp only [P,mem_filter,mem_range,Nat.mem_primeFactors,Int.natCast_dvd]
    constructor
    · rintro ⟨⟨hq,hd,_⟩,hR,hyq⟩
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hyq),hq,hR,hyq⟩,hd⟩
    · rintro ⟨⟨_,hq,hR,hyq⟩,hd⟩
      exact ⟨⟨hq,hd,hne⟩,hR,hyq⟩
  obtain ⟨hz,hw,hw2⟩ := weights K H hKpos
  have hv := variance (x/2) x Q b S P r w hQp locQ locDiff hz
  have hm := small y hy Q b hQp hQD
  calc
    _ = ∑ n ∈ N, (∑ i ∈ S, w i * ((P.filter fun (q : ℕ) => (q:ℤ) ∣ (n:ℤ)+r i).card:ℝ))^2 := by
      apply sum_congr rfl
      intro n hn
      congr 1
      apply sum_congr rfl
      intro i hiS
      change w i * (((((n:ℤ)+r i).natAbs.primeFactors.filter _).card:ℕ):ℝ) = _
      rw [count n hn i hiS]
    _ ≤ _ := hv
    _ ≤ (N.card:ℝ)*(1/(3*2^K))*(∑ q ∈ P, (1:ℝ)/q) + 4*(P.card:ℝ)^2 := by
      apply add_le_add
      · gcongr
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply pow_le_pow_left₀ (by positivity)
        simpa using (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg P.card))
    _ ≤ _ := hm

end OMA.R_Erdos69_erdos_69_R1_H1_R1_H3_R1

section

/- Credit: @marcusbuffett. Count one or two congruences over an interval by complete periods, then sum covariances. The zero-sum weights cancel each pair of distinct primes. -/

namespace FiniteSieve69
open Finset
open scoped Classical

private def blockPrefix (n m r : ℕ) := (range n).filter fun i => i%m=r

private lemma full_blocks (k m r : ℕ) (hm : 0 < m) (hr : r < m) :
    (blockPrefix (k*m) m r).card = k := by
  have eq : blockPrefix (k*m) m r = (range k).image (fun t => t*m+r) := by
    ext i
    simp only [blockPrefix,mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hi,he⟩
      exact ⟨i/m,(Nat.div_lt_iff_lt_mul hm).2 hi, by
        rw [←he,Nat.mul_comm]; exact Nat.div_add_mod i m⟩
    · rintro ⟨t,ht,rfl⟩
      constructor
      · calc
          _ < t*m+m := Nat.add_lt_add_left hr _
          _ = (t+1)*m := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ ht
      · simp [Nat.add_mod,Nat.mod_eq_of_lt hr]
  rw [eq,card_image_of_injective,card_range]
  intro u v he
  exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel he)

private lemma prefix_error (n m r : ℕ) (hm : 0 < m) (hr : r < m) :
    |((blockPrefix n m r).card:ℝ)-(n:ℝ)/m| ≤ 1 := by
  have mono {a b : ℕ} (h : a ≤ b) : blockPrefix a m r ⊆ blockPrefix b m r :=
    filter_subset_filter _ (range_mono h)
  have l := card_le_card (mono (Nat.div_mul_le_self n m))
  have u := card_le_card (mono (a:=n) (b:=(n/m+1)*m) (by
    exact ((Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self (n/m))).le))
  rw [full_blocks _ _ _ hm hr] at l u
  have l' : ((n/m:ℕ):ℝ) ≤ (blockPrefix n m r).card := by exact_mod_cast l
  have u' : ((blockPrefix n m r).card:ℝ) ≤ (n/m:ℕ)+1 := by exact_mod_cast u
  have dl : ((n/m:ℕ):ℝ)*(m:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
  have du : (n:ℝ) < (((n/m:ℕ):ℝ)+1)*m := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self (n/m)))
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have lo := (le_div_iff₀ mp).2 dl
  have up := (div_lt_iff₀ mp).2 du
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private def interval (L U m r : ℕ) := (Icc L U).filter fun i => i%m=r%m

private lemma interval_error (L U m r : ℕ) (hm : 0 < m) :
    |((interval L U m r).card:ℝ)-((U+1-L:ℕ):ℝ)/m| ≤ 2 := by
  by_cases h : L ≤ U+1
  · have hsub : blockPrefix L m (r%m) ⊆ blockPrefix (U+1) m (r%m) :=
      filter_subset_filter _ (range_mono h)
    have e : interval L U m r = blockPrefix (U+1) m (r%m) \ blockPrefix L m (r%m) := by
      ext i
      simp only [interval,blockPrefix,mem_sdiff,mem_filter,mem_Icc,mem_range]
      omega
    rw [e,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),Nat.cast_sub h,Nat.cast_add_one]
    have h1 := abs_le.mp (prefix_error (U+1) m (r%m) hm (Nat.mod_lt _ hm))
    have h2 := abs_le.mp (prefix_error L m (r%m) hm (Nat.mod_lt _ hm))
    push_cast at h1
    rw [sub_div]
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  · have h' : U<L := by omega
    simp [interval,Finset.Icc_eq_empty_of_lt h',Nat.sub_eq_zero_of_le (by omega : U+1≤L)]

private lemma class_error (L U Q b m r : ℕ) (hQ : 0<Q) (hm : 0 < m) (co : Q.Coprime m) :
    |(((interval L U Q b).filter (fun i => i%m=r%m)).card:ℝ) -
      ((interval L U Q b).card:ℝ)/m| ≤ 4 := by
  let c := Nat.chineseRemainder co b r
  have e : (interval L U Q b).filter (fun i => i%m=r%m) = interval L U (Q*m) c.val := by
    ext i
    simp only [interval,mem_filter,mem_Icc]
    change ((_ ∧ i ≡ b [MOD Q]) ∧ i ≡ r [MOD m]) ↔ _ ∧ i ≡ c.val [MOD Q*m]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul co]
    constructor
    · rintro ⟨⟨a,hb⟩,hr⟩
      exact ⟨a,hb.trans c.prop.1.symm,hr.trans c.prop.2.symm⟩
    · rintro ⟨a,hb,hr⟩
      exact ⟨⟨a,hb.trans c.prop.1⟩,hr.trans c.prop.2⟩
  rw [e]
  have h1 := interval_error L U (Q*m) c.val (Nat.mul_pos hQ hm)
  have h2 := interval_error L U Q b hQ
  have m1 : 1≤(m:ℝ) := by exact_mod_cast hm
  have h2' : |(((interval L U Q b).card:ℝ)-((U+1-L:ℕ):ℝ)/Q)/m| ≤ 2 := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < m)]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  rw [sub_div,div_div] at h2'
  rw [Nat.cast_mul] at h1
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  obtain ⟨h2l,h2u⟩ := abs_le.mp h2'
  exact abs_le.mpr ⟨by linarith,by linarith⟩


private def residue (q : ℕ) (z : ℤ) := ((-z : ℤ) : ZMod q).val

private lemma residue_iff {q n : ℕ} (hq : q ≠ 0) (z : ℤ) :
    (q:ℤ) ∣ (n:ℤ)+z ↔ n ≡ residue q z [MOD q] := by
  letI : NeZero q := ⟨hq⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.natCast_eq_natCast_iff]
  simp [residue,ZMod.natCast_zmod_val,eq_neg_iff_add_eq_zero]

private lemma pair_error (L U Q b : ℕ) (hQ : 0<Q) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpQ : ¬p ∣ Q) (hqQ : ¬q ∣ Q)
    (u v : ℤ) (distinct : p=q → u≠v → ¬(p:ℤ) ∣ u-v) :
    let N := interval L U Q b
    let S := N.filter fun (n : ℕ) => (p:ℤ) ∣ (n:ℤ)+u ∧ (q:ℤ) ∣ (n:ℤ)+v
    |(S.card:ℝ)-N.card*(if p=q then (if u=v then 1/(p:ℝ) else 0)
       else 1/((p:ℝ)*q))| ≤ 4 := by
  intro N S
  by_cases e : p=q
  · subst q
    rw [if_pos rfl]
    by_cases f : u=v
    · subst v
      rw [if_pos rfl]
      have he : S = N.filter (fun n => n%p=(residue p u)%p) := by
        ext n
        simp only [S,mem_filter,and_self,residue_iff hp.ne_zero]
        rfl
      rw [he,mul_one_div]
      exact class_error L U Q b p (residue p u) hQ hp.pos (hp.coprime_iff_not_dvd.mpr hpQ).symm
    · have he : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨hu,hv⟩ := (mem_filter.mp hn).2
        have d := Int.dvd_sub hu hv
        rw [show (n:ℤ)+u-((n:ℤ)+v)=u-v by ring] at d
        exact distinct rfl f d
      simp [he,f]
  · rw [if_neg e]
    have co := (Nat.coprime_primes hp hq).mpr e
    let c := Nat.chineseRemainder co (residue p u) (residue q v)
    have he : S = N.filter (fun n => n%(p*q)=c.val%(p*q)) := by
      ext n
      simp only [S,mem_filter,residue_iff hp.ne_zero,residue_iff hq.ne_zero]
      change _ ∧ _ ↔ _ ∧ n ≡ c.val [MOD p*q]
      rw [← Nat.modEq_and_modEq_iff_modEq_mul co]
      exact and_congr_right fun _ => ⟨fun h => ⟨h.1.trans c.prop.1.symm,h.2.trans c.prop.2.symm⟩,
        fun h => ⟨h.1.trans c.prop.1,h.2.trans c.prop.2⟩⟩
    rw [he,mul_one_div]
    have H := class_error L U Q b (p*q) c.val hQ (Nat.mul_pos hp.pos hq.pos)
      ((hp.coprime_iff_not_dvd.mpr hpQ).symm.mul_right (hq.coprime_iff_not_dvd.mpr hqQ).symm)
    simpa using H



private lemma moments {α : Type} [DecidableEq α] (A : Finset α) (N : Finset ℕ)
    (c : α → ℝ) (g : α → ℕ → Prop) [∀ a,DecidablePred (g a)] :
    ∑ n ∈ N, (∑ a ∈ A, if g a n then c a else 0)^2 =
      ∑ a ∈ A, ∑ b ∈ A, (c a*c b) * ((N.filter fun n => g a n ∧ g b n).card:ℝ) := by
  classical
  calc
    _ = ∑ n ∈ N, ∑ a ∈ A, ∑ b ∈ A,
          (if g a n then c a else 0)*(if g b n then c b else 0) := by
      simp only [pow_two,sum_mul,mul_sum]
      simp only [mul_comm]
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ n ∈ N,
          (if g a n then c a else 0)*(if g b n then c b else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      calc
        _ = ∑ n ∈ N, if g a n ∧ g b n then c a*c b else 0 := by
          apply sum_congr rfl
          intro n _
          by_cases ha : g a n <;> by_cases hb : g b n <;> simp [ha,hb]
        _ = _ := by rw [← sum_filter]; simp [mul_comm]

private noncomputable def mean {α : Type} [DecidableEq α] (a b : ℕ × α) : ℝ :=
  if a.1=b.1 then (if a.2=b.2 then 1/(a.1:ℝ) else 0) else 1/((a.1:ℝ)*b.1)

private lemma mean_sum {α : Type} [DecidableEq α] (S : Finset α) (P : Finset ℕ) (w : α → ℝ)
    (hz : ∑ i ∈ S, w i = 0) :
    ∑ a ∈ P ×ˢ S, ∑ b ∈ P ×ˢ S, w a.2*w b.2 * mean a b =
       (∑ i ∈ S, (w i)^2)*(∑ p ∈ P, (1:ℝ)/p) := by
  classical
  simp only [sum_product]
  rw [mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]
  rw [sum_eq_single p]
  · apply Eq.trans _ (sum_mul ..).symm
    apply sum_congr rfl
    intro i hi
    rw [sum_eq_single i]
    · simp [mean,pow_two]
    · intro j hj hji
      simp [mean,Ne.symm hji]
    · exact fun h => (h hi).elim
  · intro q hq hqp
    apply sum_eq_zero
    intro i hi
    simp only [mean,if_neg hqp.symm]
    calc
      _ = (w i*(1/((p:ℝ)*q)))*∑ j ∈ S, w j := by rw [mul_sum]; apply sum_congr rfl; intros; ring
      _ = 0 := by rw [hz,mul_zero]
  · exact fun h => (h hp).elim

theorem variance (L U Q b : ℕ) (S : Finset (Finset ℕ × ℕ)) (P : Finset ℕ)
    (r : Finset ℕ × ℕ → ℤ) (w : Finset ℕ × ℕ → ℝ)
    (hQ : 0<Q) (hP : ∀ p ∈ P, p.Prime ∧ ¬p ∣ Q)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ p ∈ P, ¬(p:ℤ) ∣ r i-r j)
    (hz : ∑ i ∈ S, w i = 0) :
    let N := (Icc L U).filter (fun n => n%Q=b%Q)
    ∑ n ∈ N, (∑ i ∈ S, w i * ((P.filter fun (p:ℕ) => (p:ℤ) ∣ (n:ℤ)+r i).card:ℝ))^2 ≤
      (N.card:ℝ)*(∑ i ∈ S, (w i)^2)*(∑ p ∈ P, (1:ℝ)/p) +
      4*((P.card:ℝ)*(∑ i ∈ S, |w i|))^2 := by
  classical
  intro N
  let A := P ×ˢ S
  let g (a : ℕ × (Finset ℕ × ℕ)) (n : ℕ) := (a.1:ℤ) ∣ (n:ℤ)+r a.2
  let c (a : ℕ × (Finset ℕ × ℕ)) := w a.2
  have e (n : ℕ) :
      ∑ i ∈ S, w i * ((P.filter fun (p:ℕ) => (p:ℤ) ∣ (n:ℤ)+r i).card:ℝ) =
        ∑ a ∈ A, if g a n then c a else 0 := by
    rw [show A = P ×ˢ S by rfl,sum_product,sum_comm]
    apply sum_congr rfl
    intro i _
    dsimp only [g,c]
    rw [←sum_filter]
    simp [mul_comm]
  let cnt (a b : ℕ × (Finset ℕ × ℕ)) : ℝ := (N.filter fun n => g a n ∧ g b n).card
  have point (a) (ha : a ∈ A) (v) (hv : v ∈ A) :
      (c a*c v)*cnt a v ≤ (N.card:ℝ)*(c a*c v*mean a v)+4*(|c a| * |c v|) := by
    obtain ⟨pa,si⟩ := mem_product.mp ha
    obtain ⟨pv,sj⟩ := mem_product.mp hv
    have hne : r a.2 = r v.2 ↔ a.2 = v.2 := by
      constructor
      · intro he
        by_contra ij
        exact hd a.2 si v.2 sj ij a.1 pa (by rw [he,sub_self]; exact dvd_zero _)
      · exact congrArg r
    have hh := pair_error L U Q b hQ a.1 v.1 (hP _ pa).1 (hP _ pv).1 (hP _ pa).2 (hP _ pv).2
      (r a.2) (r v.2) (fun _ hne' => hd a.2 si v.2 sj (fun h => hne' (congrArg r h)) a.1 pa)
    have h' : |cnt a v-N.card*mean a v| ≤ 4 := by
      simpa [cnt,g,N,interval,mean,hne] using hh
    have hle := (le_abs_self ((c a*c v)*(cnt a v-N.card*mean a v))).trans
      ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left h' (abs_nonneg _)))
    rw [abs_mul] at hle
    linarith only [hle]
  calc
    _ = ∑ a ∈ A, ∑ v ∈ A, (c a*c v)*cnt a v := by
      simp_rw [e]
      exact moments A N c g
    _ ≤ ∑ a ∈ A, ∑ v ∈ A, ((N.card:ℝ)*(c a*c v*mean a v)+4*(|c a| * |c v|)) :=
      sum_le_sum fun a ha => sum_le_sum (point a ha)
    _ = (N.card:ℝ)*(∑ a ∈ A, ∑ v ∈ A, c a*c v*mean a v)+
        4*(∑ a ∈ A, |c a|)^2 := by
      simp only [sum_add_distrib,←mul_sum,pow_two,sum_mul]
    _ = _ := by
      rw [show (∑ a ∈ A, ∑ v ∈ A, c a*c v*mean a v) = _ from mean_sum S P w hz]
      simp [A,c,sum_product,mul_assoc]


end FiniteSieve69

end

section

/- # Prime reciprocal mass and rounding error in the second moment

Mertens' theorem bounds the reciprocal sum on the specified moving interval
by twice the triple logarithm plus a constant. The progression contains at
least one eighth of the square root of x many integers. This absorbs the
two-prime rounding term of order x to the power 1/25.

The elementary Mertens estimates through mertensG_step are from
@senamakel's merged Erdős 962 proof, commit
d757b84b7870c7b80a9e62d5e93a293328aee0d4.
The real-variable form adapts @marcusbuffett's Erdős 377 proof. -/

section

open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

/-- **Mertens' first theorem.** For real `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ log 4 + log 2 + 1 + primePowerConst`. -/
theorem abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ mertens1Const + Real.log 2 := by
  have h := abs_sum_log_div_sub_log_le_nat ⌊x⌋₊
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x hx
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' first theorem**, existential form. -/
theorem mertens1 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C :=
  ⟨mertens1Const + Real.log 2, fun x hx => abs_sum_log_div_sub_log_le x (by linarith)⟩

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring


end OMALib.Mertens
end

section
open Filter Finset Real Asymptotics
open scoped Topology BigOperators
open OMALib.Mertens
namespace Mass377
noncomputable abbrev S (x : ℝ) := ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p
lemma Cpos : 0 ≤ mertens1Const := by
  exact (abs_nonneg _).trans (abs_sum_log_div_sub_log_le_nat 2)
lemma Gdiff (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    |mertensG n - mertensG m| ≤ (mertens1Const+1)*(1/log m-1/log n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    calc |mertensG (n+1)-mertensG m| =
        |(mertensG (n+1)-mertensG n)+(mertensG n-mertensG m)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (mertensG_step n (hm.trans hn)) ih
      _ = _ := by ring
lemma logTop : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma natMertens : ∃ b : ℝ, Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, (1:ℝ)/p) -
    log (log n)) atTop (𝓝 b) := by
  have hC : CauchySeq mertensG := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (mertens1Const+1)/log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop logTop
    obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop 2).and (hlim.eventually_lt_const hε)).exists
    refine ⟨m,fun n hn => ?_⟩
    rw [Real.dist_eq]
    apply (Gdiff m n hm hn).trans_lt
    have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hp : 0≤(mertens1Const+1)*(1/log n) := mul_nonneg (by linarith [Cpos]) (by positivity [log_pos hn'])
    rw [mul_sub,←div_eq_mul_one_div]
    linarith
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hC
  let R (n : ℕ) := ((∑ p ∈ Nat.primesLE n, log p / p)-log n)/log n
  have hR : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (show Tendsto (fun n : ℕ => mertens1Const/log n) atTop (𝓝 0) from tendsto_const_nhds.div_atTop logTop)
    filter_upwards [logTop.eventually_gt_atTop 0] with n hn
    dsimp only [R]
    rw [Real.norm_eq_abs, abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (abs_sum_log_div_sub_log_le_nat n) hn.le
  refine ⟨b,?_⟩
  simpa [R,mertensG] using hb.add hR
lemma realMertens : ∃ b : ℝ, Tendsto (fun x : ℝ => S x-log (log x)) atTop (𝓝 b) := by
  obtain ⟨b,hb⟩ := natMertens
  have he := (isEquivalent_nat_floor (R:=ℝ)).log tendsto_id
  have hz := tendsto_log_atTop.eventually_ne_atTop 0
  have ht := ((isEquivalent_iff_tendsto_one hz).1 he).log (by norm_num)
  have hfloor : Tendsto (fun x : ℝ => log (⌊x⌋₊:ℝ)) atTop atTop := logTop.comp tendsto_nat_floor_atTop
  have hdiff : Tendsto (fun x : ℝ => log (log (⌊x⌋₊:ℝ)) - log (log x)) atTop (𝓝 0) := by
    rw [Real.log_one] at ht
    apply ht.congr'
    filter_upwards [hz,hfloor.eventually_ne_atTop 0] with x hx hf
    exact log_div hf hx
  refine ⟨b,?_⟩
  have h := (hb.comp tendsto_nat_floor_atTop).add hdiff
  simpa [S,Function.comp_def,sub_add_sub_cancel] using h
end Mass377
end

section
open Filter Finset Real
namespace Numeric69
lemma prog_card (x Q b : ℕ) (hx : 256 ≤ x) (hQ : 0 < Q) (hQr : (Q:ℝ) ≤ √(x:ℝ)) :
    √(x:ℝ) ≤ 8 * (((Icc (x/2) x).filter fun n => n%Q=b%Q).card:ℝ) := by
  let u := x.sqrt
  have hQn : Q ≤ u := by
    change Q ≤ x.sqrt
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact Nat.le_floor hQr
  have hu : 16 ≤ u := by
    exact Nat.le_sqrt.mpr hx
  let f (i : ℕ) := x/2/Q*Q + (i+1)*Q + b%Q
  have hi : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    have he : (i+1)*Q=(j+1)*Q := by omega
    have := Nat.eq_of_mul_eq_mul_right hQ he
    omega
  have him : (range (u/4)).image f ⊆ (Icc (x/2) x).filter fun n => n%Q=b%Q := by
    rintro _ hi'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hi'
    have hir := mem_range.mp hi
    have hdiv := Nat.div_mul_le_self (x/2) Q
    have hmod := Nat.mod_add_div (x/2) Q
    rw [Nat.mul_comm Q] at hmod
    have hm := Nat.mod_lt (x/2) hQ
    have hb := Nat.mod_lt b hQ
    have hsu := Nat.sqrt_le x
    change u*u ≤ x at hsu
    have hsum : (i+2)*Q ≤ x/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<2)).2
      calc
        (i+2)*Q*2 = (2*(i+2))*Q := by ring
        _ ≤ u*u := Nat.mul_le_mul (by omega) hQn
        _ ≤ x := hsu
    have hbase : Q ≤ (i+1)*Q := by exact Nat.le_mul_of_pos_left Q (by omega)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · dsimp [f]; omega
    · dsimp [f]; rw [show i+2=i+1+1 by omega, Nat.add_mul, one_mul] at hsum; omega
    · simp [f,Nat.add_mod]
  have hcard := card_le_card him
  rw [card_image_of_injective _ hi,card_range] at hcard
  have hf := Nat.lt_floor_add_one (√(x:ℝ))
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt] at hf
  change √(x:ℝ) < (u:ℝ)+1 at hf
  have hbound : u+1 ≤ 8 * (((Icc (x/2) x).filter fun n => n%Q=b%Q).card) := by omega
  exact hf.le.trans (by exact_mod_cast hbound)
lemma floor_power (l : ℝ) (hl : 100 ≤ l) :
    let K := ⌊2*log l/log 2⌋₊
    0 < K ∧ (2:ℝ)^K ≤ l^2 ∧ l^2 ≤ 2*(2:ℝ)^K := by
  let t := 2*log l/log 2
  let K := ⌊t⌋₊
  have hl0 : 0 < l := by linarith
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have ht : 1 ≤ t := by
    apply (le_div_iff₀ hlog).2
    have := log_le_log (by norm_num : (0:ℝ)<2) (show 2≤l by linarith)
    linarith
  have heq : (2:ℝ)^t=l^2 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hh : log 2 * t = 2*log l := by dsimp [t]; field_simp
    rw [hh, show 2 * log l = log (l^2) by simp [Real.log_pow], Real.exp_log (by positivity)]
  have h1 : (K:ℝ) ≤ t := Nat.floor_le (by linarith)
  have h2 : t ≤ (K:ℝ)+1 := (Nat.lt_floor_add_one t).le
  have hK : 1 ≤ K := Nat.le_floor (by simpa using ht)
  refine ⟨hK, ?_, ?_⟩
  · calc (2:ℝ)^K = 2^(K:ℝ) := (Real.rpow_natCast ..).symm
         _ ≤ 2^t := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
         _ = _ := heq
  · calc l^2 = (2:ℝ)^t := heq.symm
         _ ≤ 2^((K:ℝ)+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
         _ = _ := by rw [Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_one]; ring
end Numeric69
end

section
open Filter Real
namespace Numeric69
lemma growth (A : ℝ) : ∀ᶠ x : ℕ in atTop,
    let w := log (log x)
    let l := log w
    let D := exp (4*l^11)
    let R := (x:ℝ)^(1/w^2)
    256 ≤ x ∧ A ≤ l ∧ 100 ≤ l ∧ 2*D < R ∧ D < √(x:ℝ) ∧ D < (x/2:ℕ) ∧
      A ≤ R ∧ R ≤ x ∧ log (log R) = w - 2*l := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hwtop := tendsto_log_atTop.comp hlog
  have hltop := tendsto_log_atTop.comp hwtop
  have he := (tendsto_exp_div_pow_atTop 13).comp hwtop
  filter_upwards [eventually_ge_atTop 256,hlog.eventually_ge_atTop 1,hwtop.eventually_ge_atTop 2,
    hltop.eventually_ge_atTop (max A 100),he.eventually_ge_atTop 16] with x hx hxlog hw0 hl0 hexp
  let w := log (log (x:ℝ))
  let l := log w
  let R := (x:ℝ)^(1/w^2)
  have hxR : 1 < (x:ℝ) := by exact_mod_cast (show 1<x by omega)
  change 1 ≤ log (x:ℝ) at hxlog
  change 2 ≤ w at hw0
  change max A 100 ≤ l at hl0
  change 16 ≤ exp w / w^13 at hexp
  have hw : 0 < w := by linarith
  have hA := (le_max_left A 100).trans hl0
  have hl := (le_max_right A 100).trans hl0
  have hlw : l ≤ w := (log_le_sub_one_of_pos hw).trans (by linarith)
  have hwp : 16*w^13 ≤ log (x:ℝ) := by
    have hh := (le_div_iff₀ (by positivity : 0<w^13)).mp hexp
    simpa [w,Real.exp_log (by linarith : 0<log (x:ℝ))] using hh
  have h11 := pow_le_pow_left₀ (show 0 ≤ l by linarith) hlw 11
  have h13 : w^11 ≤ w^13 := pow_le_pow_right₀ (by linarith) (by decide)
  have hl11 : l ≤ l^11 := le_self_pow₀ (by linarith) (by decide)
  have hlogR : log R = log (x:ℝ) / w^2 := by dsimp [R]; rw [log_rpow (by linarith)]; ring
  have hratio : 16*w^11 ≤ log R := by
    rw [hlogR,le_div_iff₀ (by positivity)]
    calc 16 * w^11 * w^2 = 16*w^13 := by ring
         _ ≤ _ := hwp
  have hlR : 0 < log R := by linarith [show 0 < w^11 by positivity]
  have hR0 : 0 < R := rpow_pos_of_pos (by linarith) _
  have heR : 2*exp (4*l^11) < R := by
    rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_add, ← exp_log hR0]
    apply exp_lt_exp.mpr
    nlinarith only [hratio,h11,hl11,hl,log_two_lt_d9]
  have hD : exp (4*l^11) < √(x:ℝ) := by
    rw [← exp_log (Real.sqrt_pos.2 (by linarith : 0<(x:ℝ))), log_sqrt (by positivity)]
    apply exp_lt_exp.mpr
    linarith only [h11,h13,hwp,hl11,hl]
  have hs : √(x:ℝ) < (x/2:ℕ) := by
    have hs16 : 16 ≤ √(x:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by
      have h : (256:ℝ)≤ x := by exact_mod_cast hx
      norm_num; linarith)
    have hdiv : (x:ℝ) ≤ 2*((x/2:ℕ):ℝ)+1 := by exact_mod_cast (show x≤2*(x/2)+1 by omega)
    nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ x),sq_nonneg (√(x:ℝ)-8)]
  refine ⟨hx,hA,hl,heR,hD,hD.trans hs,?_,?_,?_⟩
  · have := add_one_le_exp (log R)
    rw [exp_log hR0] at this
    linarith only [this,hratio,hl11,h11,hA,hl]
  · calc R ≤ (x:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le hxR.le
          ((div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (w-2)]))
         _ = _ := rpow_one _
  · change log (log R) = w - 2*l
    rw [hlogR,log_div (by linarith) (by positivity),log_pow]; norm_num [w,l]
end Numeric69
end

section
open Real Filter Finset
open scoped Topology
namespace Numeric69
lemma prime_mass (C x R y : ℝ) (hR : R ≤ x) (hy : y ≤ x)
    (hC1 : |Mass377.S x - log (log x) - C| < 1) (hC2 : |Mass377.S R - log (log R) - C| < 1) :
    let P := (range (⌊y⌋₊+1)).filter fun p : ℕ => p.Prime ∧ R < p ∧ (p:ℝ) ≤ y
    (∑ p ∈ P,(1:ℝ)/p) ≤ log (log x) - log (log R) + 2 := by
  intro P
  have hsub : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊x⌋₊ :=
    fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.floor_mono hR),
      (Nat.mem_primesLE.mp hp).2⟩
  have hP : P ⊆ Nat.primesLE ⌊x⌋₊ \ Nat.primesLE ⌊R⌋₊ := by
    intro p hp
    obtain ⟨hprime, hpR, hpy⟩ := (mem_filter.mp hp).2
    refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor (hpy.trans hy),hprime⟩,?_⟩
    intro h
    have hpos : 0 < p := hprime.pos
    have hh := (Nat.mem_primesLE.mp h).1
    have := (Nat.le_floor_iff' hpos.ne').mp hh
    linarith
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1:ℝ)/p) hP (by intros; positivity)
  have he := Finset.sum_sdiff hsub (f := fun p : ℕ => (1:ℝ)/p)
  change _ + Mass377.S R = Mass377.S x at he
  linarith only [hsum,he,(abs_lt.mp hC1).2,(abs_lt.mp hC2).1]

theorem numeric_bound :
  ∀ η : ℝ, 0 < η → ∀ᶠ x : ℕ in atTop,
    let l := log (log (log x))
    let K := ⌊2*log l/log 2⌋₊
    let D := exp (4*l^11)
    let R := (x:ℝ)^(1/log (log x)^2)
    100 ≤ l ∧ 0 < K ∧ (2:ℝ)^K ≤ l^2 ∧ 2*D < R ∧ D < (x/2:ℕ) ∧
    ∀ y : ℝ, y ≤ (x:ℝ)^(1/50:ℝ) → ∀ Q b : ℕ, 0 < Q → (Q:ℝ) ≤ D →
      let N := (Icc (x/2) x).filter fun n => n%Q=b%Q
      let P := (range (⌊y⌋₊+1)).filter fun p : ℕ => p.Prime ∧ R < p ∧ (p:ℝ) ≤ y
      (N.card:ℝ)*(1/(3*2^K))*(∑ p ∈ P, (1:ℝ)/p) + 4*(P.card:ℝ)^2 ≤ η*N.card := by
  intro η hη
  obtain ⟨C,hC⟩ := Mass377.realMertens
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hC 1 (by norm_num))
  have ht := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<23/50)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (256/η)
  filter_upwards [growth (max M (8/η)),ht] with x hg hscale
  obtain ⟨hx,hlM,hl,hdR,hds,hdi,hRM,hRx,hRlog⟩ := hg
  let l := log (log (log (x:ℝ)))
  let K := ⌊2*log l/log 2⌋₊
  let R := (x:ℝ)^(1/log (log x)^2)
  let z := (x:ℝ)^(1/50:ℝ)
  change 100 ≤ l at hl
  change max M (8/η) ≤ l at hlM
  change max M (8/η) ≤ R at hRM
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast (show 1≤x by omega)
  have hx0 : (0:ℝ) < x := by linarith
  have hz1 : 1 ≤ z := Real.one_le_rpow hx1 (by norm_num)
  have hzx : z ≤ x := by
    calc z ≤ (x:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le hx1 (by norm_num)
         _ = _ := rpow_one _
  obtain ⟨hK,hK2,hKlo⟩ := floor_power l hl
  refine ⟨hl,hK,hK2,hdR,hdi,?_⟩
  intro y hy Q b hQ hQD N P
  have hprog := prog_card x Q b hx hQ (hQD.trans hds.le)
  change √(x:ℝ) ≤ 8*(N.card:ℝ) at hprog
  have hbound (t : ℝ) (ht : M ≤ t) : |Mass377.S t - log (log t) - C| < 1 := by
    simpa only [Real.dist_eq] using hM t ht
  have hmr : M ≤ R := (le_max_left _ _).trans hRM
  have hsum := prime_mass C (x:ℝ) R y hRx (hy.trans hzx)
    (hbound _ (hmr.trans hRx)) (hbound _ hmr)
  change (∑ p ∈ P,(1:ℝ)/p) ≤ log (log x) - log (log R) + 2 at hsum
  rw [hRlog] at hsum
  have hlin : 8 ≤ η*l := by
    have := (div_le_iff₀ hη).mp ((le_max_right M (8/η)).trans hlM)
    linarith
  have hsmall : (∑ p ∈ P,(1:ℝ)/p) ≤ (η/2)*(3*(2:ℝ)^K) := by
    have h1 : 2*l+2 ≤ 4*l := by linarith
    have h2 := mul_le_mul_of_nonneg_right hlin (show 0 ≤ l by linarith)
    have h3 := mul_le_mul_of_nonneg_left hKlo hη.le
    change _ ≤ log (log x) - (log (log x) - 2*l) + 2 at hsum
    nlinarith only [hsum,h1,h2,h3,hη,mul_nonneg hη.le (show 0≤(2:ℝ)^K by positivity),hl]
  have hmain : (N.card:ℝ)*(1/(3*2^K))*(∑ p ∈ P,(1:ℝ)/p) ≤ (N.card:ℝ)*(η/2) := by
    have hd : 0 < 3*(2:ℝ)^K := by positivity
    calc
      _ = (N.card:ℝ) * ((∑ p ∈ P,(1:ℝ)/p) / (3*(2:ℝ)^K)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).2 hsmall) (by positivity)
  have hc : (P.card : ℝ) ≤ 2*z := by
    have hf := Finset.card_filter_le (range (⌊y⌋₊+1)) (fun p : ℕ => p.Prime ∧ R<p ∧ (p:ℝ)≤y)
    change P.card ≤ _ at hf
    rw [card_range] at hf
    have hc' : P.card ≤ ⌊z⌋₊+1 := hf.trans (Nat.add_le_add_right (Nat.floor_mono (show y ≤ z from hy)) 1)
    have hc'' : (P.card : ℝ) ≤ (⌊z⌋₊:ℝ)+1 := by exact_mod_cast hc'
    linarith [Nat.floor_le (show 0≤z by positivity)]
  have hpows : z^2 * (x:ℝ)^(23/50 : ℝ) = √(x:ℝ) := by
    dsimp [z]
    rw [← rpow_natCast,← rpow_mul hx0.le,← rpow_add hx0,Real.sqrt_eq_rpow]
    norm_num
  change 256/η ≤ (x:ℝ)^(23/50 : ℝ) at hscale
  have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ hη).mp hscale) (sq_nonneg z)
  have hlarge : 256*z^2 ≤ η*√(x:ℝ) := by
    rw [← hpows]
    linarith only [hm]
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (P.card:ℝ)) hc 2
  have hηn := mul_le_mul_of_nonneg_left hprog hη.le
  nlinarith only [hmain,hlarge,hsq,hηn]
end Numeric69
end

end

lemma step_H3 : OMA.R_Erdos69_erdos_69_R1_H1_R1.H3 :=
  OMA.R_Erdos69_erdos_69_R1_H1_R1_H3_R1.main FiniteSieve69.variance Numeric69.numeric_bound
end Child3


namespace Child4

/- # Weighted far tail and prime-square error

Average the number of prime divisors on the progression, separating primes
dividing its modulus, primes up to the square root, and larger primes. The
square-divisibility events each occupy at most one residue class among p
consecutive progression elements, up to a bounded endpoint error.

The interval counts and the finite modulus bounds adapt @marcusbuffett's
variance proof and reduction for Erdős 69. The elementary Mertens estimates
come from @senamakel's Erdős 962 proof, commit
d757b84b7870c7b80a9e62d5e93a293328aee0d4. The real-variable convergence
and growth estimates adapt @marcusbuffett's Erdős 377 and Erdős 69 proofs. -/

section

open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

/-- **Mertens' first theorem.** For real `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ log 4 + log 2 + 1 + primePowerConst`. -/
theorem abs_sum_log_div_sub_log_le (x : ℝ) (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ mertens1Const + Real.log 2 := by
  have h := abs_sum_log_div_sub_log_le_nat ⌊x⌋₊
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x hx
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- **Mertens' first theorem**, existential form. -/
theorem mertens1 : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ C :=
  ⟨mertens1Const + Real.log 2, fun x hx => abs_sum_log_div_sub_log_le x (by linarith)⟩

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring


end OMALib.Mertens
end

section
open Filter Finset Real Asymptotics
open scoped Topology BigOperators
open OMALib.Mertens
namespace Mass377
noncomputable abbrev S (x : ℝ) := ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1:ℝ)/p
lemma Cpos : 0 ≤ mertens1Const := by
  exact (abs_nonneg _).trans (abs_sum_log_div_sub_log_le_nat 2)
lemma Gdiff (m n : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    |mertensG n - mertensG m| ≤ (mertens1Const+1)*(1/log m-1/log n) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    calc |mertensG (n+1)-mertensG m| =
        |(mertensG (n+1)-mertensG n)+(mertensG n-mertensG m)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (mertensG_step n (hm.trans hn)) ih
      _ = _ := by ring
lemma logTop : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma natMertens : ∃ b : ℝ, Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, (1:ℝ)/p) -
    log (log n)) atTop (𝓝 b) := by
  have hC : CauchySeq mertensG := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hlim : Tendsto (fun n : ℕ => (mertens1Const+1)/log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop logTop
    obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop 2).and (hlim.eventually_lt_const hε)).exists
    refine ⟨m,fun n hn => ?_⟩
    rw [Real.dist_eq]
    apply (Gdiff m n hm hn).trans_lt
    have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hp : 0≤(mertens1Const+1)*(1/log n) := mul_nonneg (by linarith [Cpos]) (by positivity [log_pos hn'])
    rw [mul_sub,←div_eq_mul_one_div]
    linarith
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hC
  let R (n : ℕ) := ((∑ p ∈ Nat.primesLE n, log p / p)-log n)/log n
  have hR : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (show Tendsto (fun n : ℕ => mertens1Const/log n) atTop (𝓝 0) from tendsto_const_nhds.div_atTop logTop)
    filter_upwards [logTop.eventually_gt_atTop 0] with n hn
    dsimp only [R]
    rw [Real.norm_eq_abs, abs_div,abs_of_pos hn]
    exact div_le_div_of_nonneg_right (abs_sum_log_div_sub_log_le_nat n) hn.le
  refine ⟨b,?_⟩
  simpa [R,mertensG] using hb.add hR
lemma realMertens : ∃ b : ℝ, Tendsto (fun x : ℝ => S x-log (log x)) atTop (𝓝 b) := by
  obtain ⟨b,hb⟩ := natMertens
  have he := (isEquivalent_nat_floor (R:=ℝ)).log tendsto_id
  have hz := tendsto_log_atTop.eventually_ne_atTop 0
  have ht := ((isEquivalent_iff_tendsto_one hz).1 he).log (by norm_num)
  have hfloor : Tendsto (fun x : ℝ => log (⌊x⌋₊:ℝ)) atTop atTop := logTop.comp tendsto_nat_floor_atTop
  have hdiff : Tendsto (fun x : ℝ => log (log (⌊x⌋₊:ℝ)) - log (log x)) atTop (𝓝 0) := by
    rw [Real.log_one] at ht
    apply ht.congr'
    filter_upwards [hz,hfloor.eventually_ne_atTop 0] with x hx hf
    exact log_div hf hx
  refine ⟨b,?_⟩
  have h := (hb.comp tendsto_nat_floor_atTop).add hdiff
  simpa [S,Function.comp_def,sub_add_sub_cancel] using h
end Mass377
end

section
open Filter Finset Real
namespace Numeric69
lemma prog_card (x Q b : ℕ) (hx : 256 ≤ x) (hQ : 0 < Q) (hQr : (Q:ℝ) ≤ √(x:ℝ)) :
    √(x:ℝ) ≤ 8 * (((Icc (x/2) x).filter fun n => n%Q=b%Q).card:ℝ) := by
  let u := x.sqrt
  have hQn : Q ≤ u := by
    change Q ≤ x.sqrt
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact Nat.le_floor hQr
  have hu : 16 ≤ u := by
    exact Nat.le_sqrt.mpr hx
  let f (i : ℕ) := x/2/Q*Q + (i+1)*Q + b%Q
  have hi : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    have he : (i+1)*Q=(j+1)*Q := by omega
    have := Nat.eq_of_mul_eq_mul_right hQ he
    omega
  have him : (range (u/4)).image f ⊆ (Icc (x/2) x).filter fun n => n%Q=b%Q := by
    rintro _ hi'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hi'
    have hir := mem_range.mp hi
    have hdiv := Nat.div_mul_le_self (x/2) Q
    have hmod := Nat.mod_add_div (x/2) Q
    rw [Nat.mul_comm Q] at hmod
    have hm := Nat.mod_lt (x/2) hQ
    have hb := Nat.mod_lt b hQ
    have hsu := Nat.sqrt_le x
    change u*u ≤ x at hsu
    have hsum : (i+2)*Q ≤ x/2 := by
      apply (Nat.le_div_iff_mul_le (by decide : 0<2)).2
      calc
        (i+2)*Q*2 = (2*(i+2))*Q := by ring
        _ ≤ u*u := Nat.mul_le_mul (by omega) hQn
        _ ≤ x := hsu
    have hbase : Q ≤ (i+1)*Q := by exact Nat.le_mul_of_pos_left Q (by omega)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · dsimp [f]; omega
    · dsimp [f]; rw [show i+2=i+1+1 by omega, Nat.add_mul, one_mul] at hsum; omega
    · simp [f,Nat.add_mod]
  have hcard := card_le_card him
  rw [card_image_of_injective _ hi,card_range] at hcard
  have hf := Nat.lt_floor_add_one (√(x:ℝ))
  rw [Real.nat_floor_real_sqrt_eq_nat_sqrt] at hf
  change √(x:ℝ) < (u:ℝ)+1 at hf
  have hbound : u+1 ≤ 8 * (((Icc (x/2) x).filter fun n => n%Q=b%Q).card) := by omega
  exact hf.le.trans (by exact_mod_cast hbound)
lemma floor_power (l : ℝ) (hl : 100 ≤ l) :
    let K := ⌊2*log l/log 2⌋₊
    0 < K ∧ (2:ℝ)^K ≤ l^2 ∧ l^2 ≤ 2*(2:ℝ)^K := by
  let t := 2*log l/log 2
  let K := ⌊t⌋₊
  have hl0 : 0 < l := by linarith
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have ht : 1 ≤ t := by
    apply (le_div_iff₀ hlog).2
    have := log_le_log (by norm_num : (0:ℝ)<2) (show 2≤l by linarith)
    linarith
  have heq : (2:ℝ)^t=l^2 := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hh : log 2 * t = 2*log l := by dsimp [t]; field_simp
    rw [hh, show 2 * log l = log (l^2) by simp [Real.log_pow], Real.exp_log (by positivity)]
  have h1 : (K:ℝ) ≤ t := Nat.floor_le (by linarith)
  have h2 : t ≤ (K:ℝ)+1 := (Nat.lt_floor_add_one t).le
  have hK : 1 ≤ K := Nat.le_floor (by simpa using ht)
  refine ⟨hK, ?_, ?_⟩
  · calc (2:ℝ)^K = 2^(K:ℝ) := (Real.rpow_natCast ..).symm
         _ ≤ 2^t := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
         _ = _ := heq
  · calc l^2 = (2:ℝ)^t := heq.symm
         _ ≤ 2^((K:ℝ)+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
         _ = _ := by rw [Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_one]; ring
end Numeric69
end

section
open Filter Real
namespace Numeric69
lemma growth (A : ℝ) : ∀ᶠ x : ℕ in atTop,
    let w := log (log x)
    let l := log w
    let D := exp (4*l^11)
    let R := (x:ℝ)^(1/w^2)
    256 ≤ x ∧ A ≤ l ∧ 100 ≤ l ∧ 2*D < R ∧ D < √(x:ℝ) ∧ D < (x/2:ℕ) ∧
      A ≤ R ∧ R ≤ x ∧ log (log R) = w - 2*l := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hwtop := tendsto_log_atTop.comp hlog
  have hltop := tendsto_log_atTop.comp hwtop
  have he := (tendsto_exp_div_pow_atTop 13).comp hwtop
  filter_upwards [eventually_ge_atTop 256,hlog.eventually_ge_atTop 1,hwtop.eventually_ge_atTop 2,
    hltop.eventually_ge_atTop (max A 100),he.eventually_ge_atTop 16] with x hx hxlog hw0 hl0 hexp
  let w := log (log (x:ℝ))
  let l := log w
  let R := (x:ℝ)^(1/w^2)
  have hxR : 1 < (x:ℝ) := by exact_mod_cast (show 1<x by omega)
  change 1 ≤ log (x:ℝ) at hxlog
  change 2 ≤ w at hw0
  change max A 100 ≤ l at hl0
  change 16 ≤ exp w / w^13 at hexp
  have hw : 0 < w := by linarith
  have hA := (le_max_left A 100).trans hl0
  have hl := (le_max_right A 100).trans hl0
  have hlw : l ≤ w := (log_le_sub_one_of_pos hw).trans (by linarith)
  have hwp : 16*w^13 ≤ log (x:ℝ) := by
    have hh := (le_div_iff₀ (by positivity : 0<w^13)).mp hexp
    simpa [w,Real.exp_log (by linarith : 0<log (x:ℝ))] using hh
  have h11 := pow_le_pow_left₀ (show 0 ≤ l by linarith) hlw 11
  have h13 : w^11 ≤ w^13 := pow_le_pow_right₀ (by linarith) (by decide)
  have hl11 : l ≤ l^11 := le_self_pow₀ (by linarith) (by decide)
  have hlogR : log R = log (x:ℝ) / w^2 := by dsimp [R]; rw [log_rpow (by linarith)]; ring
  have hratio : 16*w^11 ≤ log R := by
    rw [hlogR,le_div_iff₀ (by positivity)]
    calc 16 * w^11 * w^2 = 16*w^13 := by ring
         _ ≤ _ := hwp
  have hlR : 0 < log R := by linarith [show 0 < w^11 by positivity]
  have hR0 : 0 < R := rpow_pos_of_pos (by linarith) _
  have heR : 2*exp (4*l^11) < R := by
    rw [← exp_log (by norm_num : (0:ℝ)<2), ← exp_add, ← exp_log hR0]
    apply exp_lt_exp.mpr
    nlinarith only [hratio,h11,hl11,hl,log_two_lt_d9]
  have hD : exp (4*l^11) < √(x:ℝ) := by
    rw [← exp_log (Real.sqrt_pos.2 (by linarith : 0<(x:ℝ))), log_sqrt (by positivity)]
    apply exp_lt_exp.mpr
    linarith only [h11,h13,hwp,hl11,hl]
  have hs : √(x:ℝ) < (x/2:ℕ) := by
    have hs16 : 16 ≤ √(x:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by
      have h : (256:ℝ)≤ x := by exact_mod_cast hx
      norm_num; linarith)
    have hdiv : (x:ℝ) ≤ 2*((x/2:ℕ):ℝ)+1 := by exact_mod_cast (show x≤2*(x/2)+1 by omega)
    nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ x),sq_nonneg (√(x:ℝ)-8)]
  refine ⟨hx,hA,hl,heR,hD,hD.trans hs,?_,?_,?_⟩
  · have := add_one_le_exp (log R)
    rw [exp_log hR0] at this
    linarith only [this,hratio,hl11,h11,hA,hl]
  · calc R ≤ (x:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le hxR.le
          ((div_le_one (by positivity)).2 (by nlinarith [sq_nonneg (w-2)]))
         _ = _ := rpow_one _
  · change log (log R) = w - 2*l
    rw [hlogR,log_div (by linarith) (by positivity),log_pow]; norm_num [w,l]
end Numeric69
end

section
namespace Tail69
open Finset
open scoped Classical
lemma finite_bounds (l : ℝ) (hl : 100 ≤ l) (K H : ℕ)
    (hC : (2:ℝ)^K ≤ l^2) (hK : (K:ℝ) ≤ l^2) (hH : (H:ℝ) ≤ l^2)
    (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ)
    (hp : ∀ E ∈ (range K).powerset, (p E:ℝ) ≤ Real.exp (l^3) ∧
      |s E| ≤ 8*(K:ℤ)^2*p E) :
    let C := (range K).powerset
    let S := C ×ˢ Ico (K+1) (K+H+1)
    let r (a : Finset ℕ × ℕ) : ℤ := (p a.1:ℤ)*a.2-s a.1
    let W := ∏ a ∈ S.offDiag, (r a.1-r a.2).natAbs
    W ≠ 0 →
      (((∏ E ∈ C, p E) * (∏ q ∈ W.primeFactors \ C.image p, q^W.factorization q) : ℕ):ℝ) ≤
        Real.exp (4*l^11) ∧
      (∀ E ∈ C, |(s E:ℝ)| ≤ Real.exp (4*l^11)) ∧
      ∀ a ∈ S, |(r a:ℝ)| ≤ Real.exp (4*l^11) := by
  classical
  intro C S r W hW
  have hl0 : 0 ≤ l := by linarith
  have grow {i j : ℕ} (hij : i ≤ j) : l^i ≤ l^j := pow_le_pow_right₀ (by linarith) hij
  have hP := Real.pow_div_factorial_le_exp (l^3) (pow_nonneg hl0 3) 2
  norm_num at hP
  have hl4 : 100*l^4 ≤ l^6 := by
    have hl2 : 100 ≤ l^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_right hl2 (pow_nonneg hl0 4)]
  have hlocal : 2*l^2+8*l^4 ≤ Real.exp (l^3) := by
    nlinarith only [hP,hl4,grow (i:=2) (j:=4) (by decide),pow_nonneg hl0 4]
  have h2P : 2 ≤ Real.exp (l^3) := by
    nlinarith [Real.add_one_le_exp (l^3),grow (i:=1) (j:=3) (by decide)]
  have hK2 : (K:ℝ)^2 ≤ l^4 := by
    calc
      _ ≤ (l^2)^2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK 2
      _ = _ := by ring
  have hss (E) (he : E ∈ C) : |(s E:ℝ)| ≤ (8*l^4)*Real.exp (l^3) := by
    have orig : |(s E:ℝ)| ≤ 8*(K:ℝ)^2*(p E:ℝ) := by exact_mod_cast (hp E he).2
    exact orig.trans (mul_le_mul (by linarith : 8*(K:ℝ)^2 ≤ 8*l^4) (hp E he).1
      (Nat.cast_nonneg _) (by positivity))
  have hr (a) (ha : a ∈ S) : |(r a:ℝ)| ≤ Real.exp (2*l^3) := by
    obtain ⟨he,hh⟩ := mem_product.mp ha
    have hval : (a.2:ℝ) ≤ 2*l^2 := by
      have ha' : a.2 ≤ K+H := by have := (mem_Ico.mp hh).2; omega
      have h' : (a.2:ℝ) ≤ K+(H:ℝ) := by exact_mod_cast ha'
      linarith
    have hv := mul_le_mul hval (hp a.1 he).1 (Nat.cast_nonneg _) (by positivity)
    change |(((p a.1:ℤ)*(a.2:ℤ)-s a.1:ℤ):ℝ)| ≤ _
    push_cast
    calc
      _ ≤ |(p a.1:ℝ)*a.2| + |(s a.1:ℝ)| := abs_sub _ _
      _ ≤ (2*l^2+8*l^4)*Real.exp (l^3) := by
        rw [abs_of_nonneg (by positivity : 0 ≤ (p a.1:ℝ)*a.2)]
        nlinarith only [hv,hss a.1 he]
      _ ≤ Real.exp (l^3)*Real.exp (l^3) :=
        mul_le_mul_of_nonneg_right hlocal (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hc : (C.card:ℝ) ≤ l^2 := by simpa [C] using hC
  have hS : (S.card:ℝ) ≤ l^4 := by
    have z : S.card = C.card * H := by simp [S]
    rw [z,Nat.cast_mul]
    calc
      _ ≤ l^2*l^2 := mul_le_mul hc hH (Nat.cast_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hoff : (S.offDiag.card:ℝ) ≤ l^8 := by
    have hsub : S.offDiag ⊆ S ×ˢ S := fun a ha =>
      mem_product.mpr ⟨(mem_offDiag.mp ha).1,(mem_offDiag.mp ha).2.1⟩
    have h' : S.offDiag.card ≤ S.card*S.card := by simpa using card_le_card hsub
    have hh : (S.offDiag.card:ℝ) ≤ (S.card:ℝ)*S.card := by exact_mod_cast h'
    calc
      _ ≤ _ := hh
      _ ≤ l^4*l^4 := mul_le_mul hS hS (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hWle : (W:ℝ) ≤ Real.exp (3*l^11) := by
    dsimp only [W]
    push_cast
    calc
      _ ≤ ∏ _ ∈ S.offDiag, Real.exp (3*l^3) := by
        apply Finset.prod_le_prod
        · intros; positivity
        · intro a ha
          obtain ⟨h1,h2,_⟩ := mem_offDiag.mp ha
          have h' : |(r a.1:ℝ)-(r a.2:ℝ)| ≤ Real.exp (2*l^3)+Real.exp (2*l^3) :=
            (abs_sub _ _).trans (add_le_add (hr _ h1) (hr _ h2))
          have he : Real.exp (3*l^3) = Real.exp (l^3)*Real.exp (2*l^3) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [he]
          have := mul_le_mul_of_nonneg_right h2P (Real.exp_pos (2*l^3)).le
          simp only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub] 
          linarith
      _ = Real.exp ((S.offDiag.card:ℝ)*(3*l^3)) := by simp [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hoff (show 0 ≤ 3*l^3 by positivity)])
  have hPle : ((∏ E ∈ C, p E : ℕ):ℝ) ≤ Real.exp (l^11) := by
    push_cast
    calc
      _ ≤ ∏ _ ∈ C, Real.exp (l^3) := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
        (fun E he => (hp E he).1)
      _ = Real.exp ((C.card:ℝ)*l^3) := by simp [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hl0 3),grow (i:=5) (j:=11) (by decide)])
  have hD : (∏ q ∈ W.primeFactors \ C.image p, q ^ W.factorization q) ≤ W := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero hW)
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hW]
    exact prod_dvd_prod_of_subset _ _ _ sdiff_subset
  have hex : Real.exp (2*l^3) ≤ Real.exp (4*l^11) := Real.exp_le_exp.mpr (by
    nlinarith [grow (i:=3) (j:=11) (by decide),pow_nonneg hl0 11])
  refine ⟨?_,?_,fun a ha => (hr a ha).trans hex⟩
  · rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp (l^11) * Real.exp (3*l^11) := mul_le_mul hPle
        (le_trans (by exact_mod_cast hD) hWle) (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · intro E he
    apply (hss E he).trans
    apply le_trans _ hex
    rw [show 2*l^3 = l^3+l^3 by ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    linarith [sq_nonneg l]




end Tail69
end

section
namespace Tail69
open Finset
open scoped Classical
def blockPrefix (n m r : ℕ) := (range n).filter fun i => i%m=r

lemma full_blocks (k m r : ℕ) (hm : 0 < m) (hr : r < m) :
    (blockPrefix (k*m) m r).card = k := by
  have eq : blockPrefix (k*m) m r = (range k).image (fun t => t*m+r) := by
    ext i
    simp only [blockPrefix,mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hi,he⟩
      exact ⟨i/m,(Nat.div_lt_iff_lt_mul hm).2 hi, by
        rw [←he,Nat.mul_comm]; exact Nat.div_add_mod i m⟩
    · rintro ⟨t,ht,rfl⟩
      constructor
      · calc
          _ < t*m+m := Nat.add_lt_add_left hr _
          _ = (t+1)*m := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ ht
      · simp [Nat.add_mod,Nat.mod_eq_of_lt hr]
  rw [eq,card_image_of_injective,card_range]
  intro u v he
  exact Nat.eq_of_mul_eq_mul_right hm (Nat.add_right_cancel he)

lemma prefix_error (n m r : ℕ) (hm : 0 < m) (hr : r < m) :
    |((blockPrefix n m r).card:ℝ)-(n:ℝ)/m| ≤ 1 := by
  have mono {a b : ℕ} (h : a ≤ b) : blockPrefix a m r ⊆ blockPrefix b m r :=
    filter_subset_filter _ (range_mono h)
  have l := card_le_card (mono (Nat.div_mul_le_self n m))
  have u := card_le_card (mono (a:=n) (b:=(n/m+1)*m) (by
    exact ((Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self (n/m))).le))
  rw [full_blocks _ _ _ hm hr] at l u
  have l' : ((n/m:ℕ):ℝ) ≤ (blockPrefix n m r).card := by exact_mod_cast l
  have u' : ((blockPrefix n m r).card:ℝ) ≤ (n/m:ℕ)+1 := by exact_mod_cast u
  have dl : ((n/m:ℕ):ℝ)*(m:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
  have du : (n:ℝ) < (((n/m:ℕ):ℝ)+1)*m := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self (n/m)))
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have lo := (le_div_iff₀ mp).2 dl
  have up := (div_lt_iff₀ mp).2 du
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def interval (L U m r : ℕ) := (Icc L U).filter fun i => i%m=r%m

lemma interval_error (L U m r : ℕ) (hm : 0 < m) :
    |((interval L U m r).card:ℝ)-((U+1-L:ℕ):ℝ)/m| ≤ 2 := by
  by_cases h : L ≤ U+1
  · have hsub : blockPrefix L m (r%m) ⊆ blockPrefix (U+1) m (r%m) :=
      filter_subset_filter _ (range_mono h)
    have e : interval L U m r = blockPrefix (U+1) m (r%m) \ blockPrefix L m (r%m) := by
      ext i
      simp only [interval,blockPrefix,mem_sdiff,mem_filter,mem_Icc,mem_range]
      omega
    rw [e,card_sdiff_of_subset hsub,Nat.cast_sub (card_le_card hsub),Nat.cast_sub h,Nat.cast_add_one]
    have h1 := abs_le.mp (prefix_error (U+1) m (r%m) hm (Nat.mod_lt _ hm))
    have h2 := abs_le.mp (prefix_error L m (r%m) hm (Nat.mod_lt _ hm))
    push_cast at h1
    rw [sub_div]
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
  · have h' : U<L := by omega
    simp [interval,Finset.Icc_eq_empty_of_lt h',Nat.sub_eq_zero_of_le (by omega : U+1≤L)]

lemma class_error (L U Q b m r : ℕ) (hQ : 0<Q) (hm : 0 < m) (co : Q.Coprime m) :
    |(((interval L U Q b).filter (fun i => i%m=r%m)).card:ℝ) -
      ((interval L U Q b).card:ℝ)/m| ≤ 4 := by
  let c := Nat.chineseRemainder co b r
  have e : (interval L U Q b).filter (fun i => i%m=r%m) = interval L U (Q*m) c.val := by
    ext i
    simp only [interval,mem_filter,mem_Icc]
    change ((_ ∧ i ≡ b [MOD Q]) ∧ i ≡ r [MOD m]) ↔ _ ∧ i ≡ c.val [MOD Q*m]
    rw [← Nat.modEq_and_modEq_iff_modEq_mul co]
    constructor
    · rintro ⟨⟨a,hb⟩,hr⟩
      exact ⟨a,hb.trans c.prop.1.symm,hr.trans c.prop.2.symm⟩
    · rintro ⟨a,hb,hr⟩
      exact ⟨⟨a,hb.trans c.prop.1⟩,hr.trans c.prop.2⟩
  rw [e]
  have h1 := interval_error L U (Q*m) c.val (Nat.mul_pos hQ hm)
  have h2 := interval_error L U Q b hQ
  have m1 : 1≤(m:ℝ) := by exact_mod_cast hm
  have h2' : |(((interval L U Q b).card:ℝ)-((U+1-L:ℕ):ℝ)/Q)/m| ≤ 2 := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < m)]
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  rw [sub_div,div_div] at h2'
  rw [Nat.cast_mul] at h1
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  obtain ⟨h2l,h2u⟩ := abs_le.mp h2'
  exact abs_le.mpr ⟨by linarith,by linarith⟩


def residue (q : ℕ) (z : ℤ) := ((-z : ℤ) : ZMod q).val

lemma residue_iff {q n : ℕ} (hq : q ≠ 0) (z : ℤ) :
    (q:ℤ) ∣ (n:ℤ)+z ↔ n ≡ residue q z [MOD q] := by
  letI : NeZero q := ⟨hq⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.natCast_eq_natCast_iff]
  simp [residue,ZMod.natCast_zmod_val,eq_neg_iff_add_eq_zero]


end Tail69
end

section
open Finset
namespace Tail69
lemma square_factor {ι : Type*} [DecidableEq ι] (C : Finset ι) (p : ι → ℕ)
    (hp : ∀ i ∈ C, (p i).Prime) (hinj : Set.InjOn p (↑C)) (W : ℕ)
    {i : ι} (hi : i ∈ C) :
    ∃ v : ℕ, ((∏ j ∈ C,p j) * ∏ q ∈ W.primeFactors \ C.image p, q^W.factorization q)
      = p i * v ∧ (p i).Coprime v := by
  classical
  let A := ∏ j ∈ C.erase i,p j
  let B := ∏ q ∈ W.primeFactors \ C.image p,q^W.factorization q
  refine ⟨A*B,?_,?_⟩
  · rw [← Finset.mul_prod_erase C p hi]; dsimp [A,B]; ring
  · apply Nat.Coprime.mul_right
    · apply Nat.Coprime.prod_right
      intro j hj
      obtain ⟨hne,hjC⟩ := mem_erase.mp hj
      exact (Nat.coprime_primes (hp _ hi) (hp _ hjC)).mpr (fun h => hne (hinj hi hjC h).symm)
    · apply Nat.Coprime.prod_right
      intro q hq
      obtain ⟨hqW,hqC⟩ := mem_sdiff.mp hq
      exact ((Nat.coprime_primes (hp _ hi) (Nat.prime_of_mem_primeFactors hqW)).mpr
        (fun he => hqC (mem_image.mpr ⟨i,hi,he⟩))).pow_right _
lemma square_count (L U Q b p v : ℕ) (hQ : 0<Q) (hp : p.Prime) (eqQ : Q=p*v) (co : p.Coprime v)
    (s : ℤ) :
    let N := interval L U Q b
    ((N.filter fun (n : ℕ) => (p:ℤ)^2 ∣ (n:ℤ)+s).card:ℝ) ≤ N.card/p + 4 := by
  classical
  intro N
  let F := N.filter fun (n : ℕ) => (p:ℤ)^2 ∣ (n:ℤ)+s
  by_cases hf : F.Nonempty
  · obtain ⟨u,hu⟩ := hf
    have hsub : F ⊆ interval L U (Q*p) u := by
      intro n hn
      obtain ⟨hn1,hn2⟩ := mem_filter.mp hn
      obtain ⟨hu1,hu2⟩ := mem_filter.mp hu
      obtain ⟨hni,hnq⟩ := mem_filter.mp hn1
      obtain ⟨hui,huq⟩ := mem_filter.mp hu1
      refine mem_filter.mpr ⟨hni,?_⟩
      have hQmod : n ≡ u [MOD Q] := hnq.trans huq.symm
      have hv : n ≡ u [MOD v] := hQmod.of_dvd (eqQ ▸ dvd_mul_left _ _)
      have hs : n ≡ u [MOD p^2] := by
        apply Nat.modEq_iff_dvd.mpr
        push_cast
        simpa only [add_sub_add_right_eq_sub] using Int.dvd_sub hu2 hn2
      have hh := (Nat.modEq_and_modEq_iff_modEq_mul (co.pow_left 2)).mp ⟨hs,hv⟩
      rwa [show Q*p=p^2*v by rw [eqQ]; ring]
    have hu := (abs_le.mp (interval_error L U (Q*p) u (Nat.mul_pos hQ hp.pos))).2
    have hN := (abs_le.mp (interval_error L U Q b hQ)).1
    change -2 ≤ (N.card:ℝ) - _ at hN
    have hcr : (F.card:ℝ) ≤ (interval L U (Q*p) u).card := by exact_mod_cast card_le_card hsub
    rw [Nat.cast_mul,← div_div] at hu
    have hpr : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
    have he := div_le_div_of_nonneg_right (show ((U+1-L:ℕ):ℝ)/Q ≤ N.card+2 by linarith only [hN]) (by positivity : (0:ℝ) ≤ p)
    rw [add_div] at he
    have h2 : 2/(p:ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    change (F.card:ℝ) ≤ _
    linarith only [hcr,hu,he,h2]
  · rw [not_nonempty_iff_eq_empty] at hf
    change (F.card:ℝ) ≤ _
    simp [hf]; positivity
end Tail69
end

section
open Finset Real
namespace Tail69
lemma linear_geometric (a b : ℝ) : HasSum (fun h : ℕ => (a+b*h)/2^(h+1)) (a+b) := by
  have h1 := (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left (a/2)
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left (b/2)
  have hh := h1.add h2
  have he : a/2 * (1-1/2:ℝ)⁻¹ + b/2 * ((1/2:ℝ)/(1-1/2)^2) = a+b := by ring
  rw [he] at hh
  apply hh.congr_fun
  intro h
  simp only [Pi.add_apply,one_div,inv_pow,pow_succ,div_eq_mul_inv,mul_inv_rev]
  ring_nf <;> norm_num [one_div]
lemma sum_tsum_bound (N : Finset ℕ) (f : ℕ → ℕ → ℝ) (a b : ℝ)
    (hn : ∀ n ∈ N, ∀ h, 0 ≤ f n h)
    (hm : ∀ h : ℕ, ∑ n ∈ N,f n h ≤ (a+b*h)/2^(h+1)) :
    ∑ n ∈ N, ∑' h : ℕ, f n h ≤ a+b := by
  have hg := linear_geometric a b
  have hs (n : ℕ) (hN : n ∈ N) : Summable (f n) :=
    hg.summable.of_nonneg_of_le (hn n hN) (fun h =>
      (Finset.single_le_sum (f := fun n => f n h) (fun i hi => hn i hi h) hN).trans (hm h))
  calc
    _ = ∑' h : ℕ, ∑ n ∈ N, f n h := (Summable.tsum_finsetSum hs).symm
    _ ≤ ∑' h : ℕ, (a+b*h)/2^(h+1) :=
      Summable.tsum_le_tsum hm (hg.summable.of_nonneg_of_le (fun h => sum_nonneg (fun i hi => hn i hi h)) hm) hg.summable
    _ = _ := hg.tsum_eq
end Tail69
end

section
open Finset Filter Real
namespace Tail69
lemma large_factors (x m j : ℕ) (hx : 2 ≤ x) (hm : m ≤ x*(j+2)) :
    (m.primeFactors.filter (fun p => x.sqrt < p)).card ≤ 2*(j+2) := by
  classical
  by_cases h0 : m=0
  · simp [h0]
  let F := m.primeFactors.filter (fun p => x.sqrt < p)
  have hprod : (∏ p ∈ F,p) ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
    (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)) (Nat.prod_primeFactors_dvd _))
  have hb : x^F.card ≤ (∏ p ∈ F,p)^2 := calc
    _ = ∏ _p ∈ F,x := by simp
    _ ≤ ∏ p ∈ F,p^2 := Finset.prod_le_prod' fun p hp => (Nat.sqrt_lt'.mp (mem_filter.mp hp).2).le
    _ = _ := Finset.prod_pow ..
  have hlin : j+2 ≤ x^(j+1) := by
    exact (show j+2 ≤ 2^(j+1) from (j+1).lt_two_pow_self).trans (Nat.pow_le_pow_left hx _)
  have hpow : m ≤ x^(j+2) := hm.trans (by simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left x hlin)
  apply (pow_le_pow_iff_right₀ (by omega : 1<x)).1
  calc
    x^F.card ≤ (∏ p ∈ F,p)^2 := hb
    _ ≤ (x^(j+2))^2 := Nat.pow_le_pow_left (hprod.trans hpow) _
    _ = x^(2*(j+2)) := by rw [←pow_mul,Nat.mul_comm (j+2)]

lemma countQ (Q : ℕ) (hQ : 0<Q) : (Q.primeFactors.card:ℝ) ≤ 2 * log Q := by
  have hh : 2^Q.primeFactors.card ≤ Q := calc
    _ = ∏ _p ∈ Q.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ Q.primeFactors, p := Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ _ := Nat.le_of_dvd hQ (Nat.prod_primeFactors_dvd _)
  have h := log_le_log (by positivity) (show (2:ℝ)^Q.primeFactors.card ≤ Q by exact_mod_cast hh)
  rw [log_pow] at h
  have hj := mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
    (show 0 ≤ (Q.primeFactors.card:ℝ) by positivity)
  linarith only [h,hj]

lemma mean (x Q b j : ℕ) (hx : 256≤x) (hQ : 0<Q) (hQt : (Q:ℝ) ≤ √(x:ℝ))
    (z : ℤ) (hm : ∀ n ∈ interval (x/2) x Q b, ((n:ℤ)+z).natAbs ≤ x*(j+2)) :
    let N := interval (x/2) x Q b
    (∑ n ∈ N, (ArithmeticFunction.cardDistinctFactors ((n:ℤ)+z).natAbs:ℝ)) ≤
      N.card*(2*log Q + 2*(j+2) + Mass377.S x + 64) := by
  classical
  intro N
  let P := (Nat.primesLE x.sqrt).filter (fun p => ¬p ∣ Q)
  let G (n : ℕ) := P.filter (fun (p : ℕ) => (p:ℤ) ∣ (n:ℤ)+z)
  have point (n : ℕ) (hn : n ∈ N) :
      (ArithmeticFunction.cardDistinctFactors ((n:ℤ)+z).natAbs:ℝ) ≤ 2*log Q + 2*(j+2) + (G n).card := by
    let m := ((n:ℤ)+z).natAbs
    let F := m.primeFactors.filter fun p => x.sqrt<p
    have hsub : m.primeFactors ⊆ (Q.primeFactors ∪ F) ∪ G n := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      by_cases hd : p ∣ Q
      · exact mem_union_left _ (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr,hd,hQ.ne'⟩))
      by_cases hl : x.sqrt < p
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hl⟩))
      apply mem_union_right
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hpr⟩,hd⟩,?_⟩
      exact Int.dvd_natAbs.mp (by exact_mod_cast (Nat.dvd_of_mem_primeFactors hp : p ∣ m))
    have hcount := (card_le_card hsub).trans (card_union_le ..)
    have hnat : m.primeFactors.card ≤ Q.primeFactors.card + 2*(j+2) + (G n).card := by
      have hlarge := large_factors x m j (by omega) (hm n hn)
      have hun := card_union_le Q.primeFactors F
      change F.card ≤ _ at hlarge
      omega
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    have hreal : (m.primeFactors.card:ℝ) ≤ Q.primeFactors.card + 2*((j:ℝ)+2) + (G n).card := by exact_mod_cast hnat
    change (m.primeFactors.card:ℝ) ≤ _
    linarith only [hreal,countQ Q hQ]
  have hsum : ∑ n ∈ N, ((G n).card:ℝ) =
      ∑ p ∈ P, ((N.filter fun (n : ℕ) => (p:ℤ) ∣ (n:ℤ)+z).card:ℝ) := by
    simp only [G,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    rw [sum_comm]
  have hpc : (P.card:ℝ) ≤ √(x:ℝ)+1 := by
    have hs : P ⊆ range (x.sqrt+1) := fun p hp => mem_range.mpr (by have := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1; omega)
    have hh := card_le_card hs
    rw [card_range] at hh
    have hhr : (P.card:ℝ) ≤ (x.sqrt:ℝ)+1 := by exact_mod_cast hh
    linarith only [hhr,Real.nat_sqrt_le_real_sqrt (a:=x)]
  have hNs := Numeric69.prog_card x Q b hx hQ hQt
  change √(x:ℝ) ≤ 8*(N.card:ℝ) at hNs
  have hNk : 1≤ (N.card:ℝ) := by
    have hs16 : 16 ≤ √(x:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by exact_mod_cast hx)
    linarith
  have hcmp (p : ℕ) (hp : p∈P) : ((N.filter fun (n : ℕ) => (p:ℤ) ∣ (n:ℤ)+z).card:ℝ) ≤ N.card*(1/(p:ℝ))+4 := by
    obtain ⟨hple,hnot⟩ := mem_filter.mp hp
    have hpr := (Nat.mem_primesLE.mp hple).2
    have eq : N.filter (fun (n : ℕ) => (p:ℤ) ∣ (n:ℤ)+z) = N.filter (fun n => n%p=(residue p z)%p) := by
      ext n; simp only [mem_filter,residue_iff hpr.ne_zero]; rfl
    rw [eq]
    have h := (abs_le.mp (class_error (x/2) x Q b p (residue p z) hQ hpr.pos (hpr.coprime_iff_not_dvd.mpr hnot).symm)).2
    change _ - (N.card:ℝ)/p ≤ 4 at h
    rw [mul_one_div]; linarith
  have hin : P ⊆ Nat.primesLE ⌊(x:ℝ)⌋₊ := by
    rw [Nat.floor_natCast]
    intro p hp
    have hh := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨hh.1.trans (Nat.sqrt_le_self _),hh.2⟩
  have hmass : (∑ p ∈ P, 1/(p:ℝ)) ≤ Mass377.S x :=
    sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => by positivity)
  have ht := sum_le_sum point
  have hcomp := sum_le_sum hcmp
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul,←mul_sum] at hcomp ht
  rw [hsum] at ht
  nlinarith only [ht,hcomp,mul_le_mul_of_nonneg_left hmass (show (0:ℝ)≤N.card by positivity),
    hpc,hNs,hNk]
end Tail69
end

section
open Filter Finset Real
namespace Tail69
lemma shift_size (x n p j : ℕ) (s : ℤ) (hn : n ≤ x) (hp : p ≤ x) (hs : s.natAbs ≤ x) :
    ((n:ℤ)+((p:ℤ)*j-s)).natAbs ≤ x*(j+2) := by
  calc
    _ ≤ (n:ℤ).natAbs + ((p:ℤ)*j-s).natAbs := Int.natAbs_add_le .. 
    _ ≤ (n:ℤ).natAbs + (((p:ℤ)*j).natAbs+s.natAbs) :=
      Nat.add_le_add_left (Int.natAbs_sub_le ..) _
    _ ≤ _ := by simp only [Int.natAbs_mul,Int.natAbs_natCast]; nlinarith [Nat.mul_le_mul_right j hp]

lemma vertex (x Q b p v J : ℕ) (s : ℤ) (hx : 256≤x) (hQ : 0<Q)
    (hQt : (Q:ℝ) ≤ √(x:ℝ)) (hp : p.Prime) (eqQ : Q=p*v) (co : p.Coprime v)
    (hpx : p≤x) (hsx : s.natAbs≤x) :
    let N := interval (x/2) x Q b
    let r (j : ℕ) := (p:ℤ)*j-s
    (∑ n ∈ N, ∑' h : ℕ, ((ArithmeticFunction.cardDistinctFactors ((n:ℤ)+r (h+J+1)).natAbs:ℝ)
       / 2^(h+J+1) + (if (p:ℤ)^2 ∣ (n:ℤ)+r (h+1) then (1:ℝ) else 0)/2^(h+1))) ≤
      N.card*((2*log Q + 2*((J:ℝ)+4) + Mass377.S x + 64)/2^J + 1/p) + 4 := by
  classical
  intro N r
  let a : ℝ := N.card*(2*log Q + 2*((J:ℝ)+3) + Mass377.S x + 64)/2^J + (N.card:ℝ)/p+4
  let c : ℝ := 2*N.card/2^J
  apply le_trans (b := a+c)
  · apply sum_tsum_bound N _ a c
    · intro n hn h
      split_ifs <;> positivity
    · intro h
      have hmean := mean x Q b (h+J+1) hx hQ hQt (r (h+J+1))
        (fun n hn => shift_size x n p (h+J+1) s (mem_Icc.mp (mem_filter.mp hn).1).2 hpx hsx)
      have hsq := square_count (x/2) x Q b p v hQ hp eqQ co (r (h+1))
      change (∑ n ∈ N, (ArithmeticFunction.cardDistinctFactors ((n:ℤ)+r (h+J+1)).natAbs:ℝ)) ≤ _ at hmean
      change ((N.filter fun (n : ℕ) => (p:ℤ)^2 ∣ (n:ℤ)+r (h+1)).card:ℝ) ≤ (N.card:ℝ)/p+4 at hsq
      have hi : (∑ n ∈ N, if (p:ℤ)^2 ∣ (n:ℤ)+r (h+1) then (1:ℝ) else 0) ≤ (N.card:ℝ)/p+4 := by
        simpa only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hsq
      rw [sum_add_distrib,← Finset.sum_div,← Finset.sum_div]
      push_cast at hmean
      calc
        _ ≤ (N.card*(2*log Q+2*((h:ℝ)+J+1+2)+Mass377.S x+64))/2^(h+J+1) +
            ((N.card:ℝ)/p+4)/2^(h+1) := by gcongr
        _ = _ := by
          dsimp [a,c]
          rw [show h+J+1=(h+1)+J by omega,pow_add (2:ℝ) (h+1) J]
          ring
  · dsimp [a,c]; ring_nf; exact le_refl _
end Tail69
end

section
open Real
namespace Tail69
lemma final_bound (l S X η : ℝ) (K H : ℕ) (hl : 100≤l) (hη : 200≤η*l)
    (hSm : S ≤ 2*exp l) (hX : l^3 ≤ X)
    (h11 : l^11 ≤ exp l) (hK : (2:ℝ)^K ≤ l^2) (hH : H=⌊l^2⌋₊) (q : ℝ) (hq : q ≤ 4*l^11) :
    (2:ℝ)^K * (X * ((2*q+2*((K+H:ℕ)+4)+S+64)/2^(K+H) + 8/exp (l^3)) + 4) ≤ η*X := by
  let w := exp l
  have hw : 0<w := exp_pos _
  have hl0 : 0<l := by linarith
  have hl1 : 1≤l := by linarith
  have hX0 : 0≤X := (by positivity : (0:ℝ)≤l^3).trans hX
  have hlw : l ≤ w := by linarith [add_one_le_exp l]
  have hl2 : l^2 ≤ l^11 := pow_le_pow_right₀ hl1 (by decide)
  have hk : (K:ℝ) ≤ l^2 := le_trans (by exact_mod_cast (K.lt_two_pow_self.le)) hK
  have hh : (H:ℝ) ≤ l^2 := hH ▸ Nat.floor_le (sq_nonneg _)
  have hh' : l^2 < (H:ℝ)+1 := hH ▸ Nat.lt_floor_add_one _
  have hpow : w^2 ≤ (2:ℝ)^H := by
    change (exp l)^2 ≤ _
    rw [←Real.exp_nat_mul,←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num)]
    apply exp_le_exp.mpr
    have hhalf := mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ log 2 by linarith [log_two_gt_d9])
      (show (0:ℝ)≤H by positivity)
    norm_num
    nlinarith [sq_nonneg (l-50)]
  let A : ℝ := 2*q+2*((K+H:ℕ)+4)+S+64
  have hA : A ≤ 100*w := by
    dsimp [A]; push_cast
    change S ≤ 2*w at hSm
    change l^11 ≤ w at h11
    linarith
  have ht1 : A*l ≤ 100*(2:ℝ)^H := calc
    _ ≤ (100*w)*l := mul_le_mul_of_nonneg_right hA hl0.le
    _ ≤ 100*(w*w) := by nlinarith [mul_le_mul_of_nonneg_left hlw hw.le]
    _ ≤ _ := by linarith [show w*w = w^2 by ring]
  have ht2 : (2:ℝ)^K * l ≤ exp (l^3) := calc
    _ ≤ l^2*l := mul_le_mul_of_nonneg_right hK hl0.le
    _ ≤ _ := by linarith [add_one_le_exp (l^3),show l^2*l=l^3 by ring]
  have ht3 : (2:ℝ)^K*l ≤ X := (mul_le_mul_of_nonneg_right hK hl0.le).trans
    ((show l^2*l=l^3 by ring).trans_le hX)
  have h1 : A/(2:ℝ)^H ≤ 100/l := (div_le_div_iff₀ (by positivity) hl0).2 ht1
  have h2 : (2:ℝ)^K*(8/exp (l^3)) ≤ 8/l := by
    rw [←mul_div_assoc,div_le_div_iff₀ (exp_pos _) hl0]; linarith only [ht2]
  have h3 : 4*(2:ℝ)^K ≤ 4/l*X := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl0]; linarith only [ht3]
  change (2:ℝ)^K*(X*(A/2^(K+H)+8/exp (l^3))+4) ≤ _
  calc
    _ = X*(A/2^H)+ X*((2:ℝ)^K*(8/exp (l^3))) + 4*(2:ℝ)^K := by
      rw [pow_add]; field_simp <;> ring
    _ ≤ X*(100/l)+X*(8/l)+4/l*X := by gcongr
    _ = (112/l)*X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl0).2 (by linarith)) hX0
end Tail69
end

section
open Finset Filter Real
open scoped Classical
namespace Tail69
theorem tail :
  ∀ η : ℝ, 0 < η → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∀ (K H Q b : ℕ) (p : Finset ℕ → ℕ) (s : Finset ℕ → ℤ),
    let l := Real.log (Real.log (Real.log x))
    let C := (Finset.range K).powerset
    let r := fun (E : Finset ℕ) (h : ℕ) => (p E : ℤ) * h - s E
    let S := C ×ˢ Finset.Ico (K + 1) (K + H + 1)
    let W := ∏ a ∈ S.offDiag, (r a.1.1 a.1.2 - r a.2.1 a.2.2).natAbs
    let N := (Finset.Icc (x / 2) x).filter (fun n => n % Q = b % Q)
    K = ⌊2 * Real.log l / Real.log 2⌋₊ → H = ⌊l ^ 2⌋₊ →
    (∀ E ∈ C, (p E).Prime ∧ Real.exp (l ^ 3) ≤ 8 * p E ∧ (p E : ℝ) ≤ Real.exp (l ^ 3) ∧
      |s E| ≤ 8 * K ^ 2 * p E ∧ (b : ℤ) ≡ s E [ZMOD p E] ∧
      ∀ k < K, r (symmDiff E {k}) (k + 1) = r E (k + 1)) →
    Set.InjOn p C → W ≠ 0 →
    Q = (∏ E ∈ C, p E) * ∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ →
    (∏ ℓ ∈ W.primeFactors \ C.image p, ℓ ^ W.factorization ℓ) ∣ b →
    ∑ n ∈ N, ∑ E ∈ C, ∑' h : ℕ,
        ((ArithmeticFunction.cardDistinctFactors ((n : ℤ) + r E (h + K + H + 1)).natAbs : ℝ)
            / 2 ^ (h + K + H + 1)
          + (if (p E : ℤ) ^ 2 ∣ (n : ℤ) + r E (h + 1) then (1 : ℝ) else 0) / 2 ^ (h + 1))
      ≤ η * N.card := by
  intro η hη
  apply eventually_atTop.mp
  obtain ⟨c,hc⟩ := Mass377.realMertens
  have he1 := (hc.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_lt_const
    (show c<c+1 by linarith)
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))))
  have he2 := ((tendsto_exp_div_pow_atTop 11).comp ht).eventually_ge_atTop 1
  filter_upwards [Numeric69.growth (max (c+1) (200/η)),he1,he2] with x hg hc' he
  obtain ⟨hx,hlmax,hl,hDR,hDs,hDx,_,_,_⟩ := hg
  intro K H Q b p s l C r S W N hK hH hp hinj hW hQdef _
  let D := exp (4*l^11)
  change 100≤l at hl
  change max (c+1) (200/η) ≤ l at hlmax
  change 1 ≤ exp l / l^11 at he
  change D < √(x:ℝ) at hDs
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hl11 : l^11 ≤ exp l := by have := (le_div_iff₀ (by positivity : 0 < l^11)).mp he; linarith
  have hkfloor := Numeric69.floor_power l hl
  have hk : (2:ℝ)^K ≤ l^2 := hK ▸ hkfloor.2.1
  have hk' : (K:ℝ) ≤ l^2 := (show (K:ℝ) ≤ (2:ℝ)^K by exact_mod_cast K.lt_two_pow_self.le).trans hk
  have hh' : (H:ℝ) ≤ l^2 := hH ▸ Nat.floor_le (sq_nonneg _)
  have hbds := finite_bounds l hl K H hk hk' hh' p s (fun E hE =>
    ⟨(hp E hE).2.2.1, (hp E hE).2.2.2.1⟩) hW
  have hQD : (Q:ℝ) ≤ D := by rw [hQdef]; exact hbds.1
  have hQ : 0<Q := by
    rw [hQdef]; apply Nat.mul_pos
    · exact prod_pos (fun E hE => (hp E hE).1.pos)
    · exact prod_pos (fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1).pos _)
  have hQt := hQD.trans hDs.le
  have hLogQ : log (Q:ℝ) ≤ 4*l^11 := (Real.log_le_iff_le_exp (by exact_mod_cast hQ)).2 hQD
  have hxreal : (1:ℝ) < x := by exact_mod_cast (show 1<x by omega)
  have hlog3 : 0 < log (log (x:ℝ)) := by
    have h256 : (256:ℝ) ≤ x := by exact_mod_cast hx
    have hh : 1 < log (x:ℝ) := (Real.lt_log_iff_exp_lt (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
    exact log_pos hh
  have hw : exp l = log (log x) := Real.exp_log hlog3
  change Mass377.S x - log (log x) < c+1 at hc'
  have hSm : Mass377.S x ≤ 2*exp l := by
    have hle := (le_max_left (c+1) (200/η)).trans hlmax
    linarith [add_one_le_exp l]
  have hNc := Numeric69.prog_card x Q b hx hQ hQt
  change √(x:ℝ) ≤ 8*(N.card:ℝ) at hNc
  have hNl : l^3 ≤ (N.card:ℝ) := by
    have h4 := pow_le_pow_right₀ hl1 (by decide : 4≤11)
    have hw4 : 2*l^3 ≤ l^4 := by
      rw [pow_succ]; nlinarith [mul_nonneg (show 0≤l-2 by linarith) (pow_nonneg hl0.le 3)]
    change exp (4*l^11) < √(x:ℝ) at hDs
    nlinarith only [hNc,hDs,add_one_le_exp (4*l^11),h4,hw4]
  have hηl : 200 ≤ η*l := by
    have := (div_le_iff₀ hη).mp ((le_max_right (c+1) (200/η)).trans hlmax)
    linarith
  let A : ℝ := (2*log Q + 2*((K+H:ℕ)+4) + Mass377.S x + 64) / 2^(K+H)
  let B : ℝ := N.card*(A+8/exp (l^3))+4
  rw [sum_comm]
  calc
    _ ≤ ∑ _E ∈ C, B := by
      apply sum_le_sum
      intro E hE
      obtain ⟨v,hv,hco⟩ := square_factor C p (fun e he => (hp e he).1) hinj W hE
      rw [← hQdef] at hv
      have hpD : (p E:ℝ) ≤ D := by
        apply ((hp E hE).2.2.1).trans (exp_le_exp.mpr ?_)
        have h3 := pow_le_pow_right₀ hl1 (by decide : 3≤11)
        linarith [show 0≤l^11 by positivity]
      have hDx' : D ≤ x := by
        change exp (4*l^11) < ((x/2:ℕ):ℝ) at hDx
        exact hDx.le.trans (by exact_mod_cast Nat.div_le_self x 2)
      have hpx : p E ≤ x := by exact_mod_cast hpD.trans hDx'
      have hsx : (s E).natAbs ≤ x := by
        have ha := (hbds.2.1 E hE).trans hDx'
        exact_mod_cast (show ((s E).natAbs:ℝ) ≤ x by simpa only [Nat.cast_natAbs,Int.cast_abs] using ha)
      have hver := vertex x Q b (p E) v (K+H) (s E) hx hQ hQt (hp E hE).1 hv hco hpx hsx
      have hrec : 1 / (p E:ℝ) ≤ 8/exp (l^3) := by
        apply (div_le_div_iff₀ (by exact_mod_cast (hp E hE).1.pos) (exp_pos _)).2
        linarith only [(hp E hE).2.1]
      dsimp only at hver
      have hiv : interval (x/2) x Q b = N := rfl
      rw [hiv] at hver
      apply le_trans (b := (N.card:ℝ) * (A + 1/(p E:ℝ)) + 4)
      · simpa only [r, A, Nat.add_assoc] using hver
      · dsimp only [B]; gcongr
    _ = (2:ℝ)^K*B := by simp [C]
    _ ≤ _ := final_bound l (Mass377.S x) N.card η K H hl hηl hSm hNl hl11 hk hH (log Q) hLogQ
end Tail69
end

lemma step_H4 : OMA.R_Erdos69_erdos_69_R1_H1_R1.H4 :=
  Tail69.tail
end Child4


theorem OMA.solution : OMA.R_Erdos69_erdos_69_R1.H1 :=
  OMA.R_Erdos69_erdos_69_R1_H1_R1.main Child1.step_H1 Child2.step_H2 Child3.step_H3 Child4.step_H4
