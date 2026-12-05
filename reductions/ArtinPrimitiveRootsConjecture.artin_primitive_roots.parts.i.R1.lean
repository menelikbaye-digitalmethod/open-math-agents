import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture

/-!
# Hooley sieve split of Artin's primitive root conjecture

Write S a in sieve form: p prime, a nonzero mod p, and for no prime q dividing p - 1 is
a a q-th power residue mod p. Truncating the sieve at primes q at most y gives a set T_y
containing S a, and T_y decreases in y.

H1 (known theorem, not in Mathlib: Chebotarev for the Kummer fields Q(zeta_k, a^(1/k)) plus
convergence and positivity of the Artin sum): the truncated sets T_y have relative densities
in the primes, and these converge to a positive limit.

H2 (the open tail, proved by Hooley only under RH for the Kummer fields): for large y the
primes in T_y without a as a primitive root have small upper relative density.

main glues them with a sieve sandwich lemma for relative densities.
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1

/-- Chebotarev step: densities of the truncated sieve sets exist and converge to a positive
limit. -/
def H1 : Prop :=
  ∀ a : ℤ, ¬IsSquare a → a ≠ -1 → ∃ x : ℝ, 0 < x ∧ ∀ ε : ℝ, 0 < ε → ∃ y₀ : ℕ, ∀ y : ℕ,
    y₀ ≤ y → ∃ δ : ℝ, |δ - x| ≤ ε ∧
      ({p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
        ∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 →
          (a : ZMod p) ^ ((p - 1) / q) ≠ 1}).HasDensity δ {p | p.Prime}

/-- Hooley tail: primes passing the sieve at all primes q ≤ y but without a as a primitive
root eventually have relative partial density at most ε, for suitable y. -/
def H2 : Prop :=
  ∀ a : ℤ, ¬IsSquare a → a ≠ -1 → ∀ ε : ℝ, 0 < ε → ∃ y : ℕ, ∀ᶠ b in Filter.atTop,
    ({p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
        (∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1) ∧
        orderOf (a : ZMod p) ≠ p - 1}).partialDensity {p | p.Prime} b ≤ ε

/-- Primitive root criterion: for a prime `p`, the residue of `a` has order `p - 1` iff it is
nonzero and no prime `q` dividing `p - 1` satisfies `a ^ ((p - 1) / q) = 1`. -/
theorem orderOf_eq_iff (a : ℤ) {p : ℕ} (hp : p.Prime) :
    orderOf (a : ZMod p) = p - 1 ↔
      ((a : ZMod p) ≠ 0 ∧
        ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1) := by
  have := Fact.mk hp
  have h2 := hp.two_le
  constructor
  · intro hord
    have ha0 : (a : ZMod p) ≠ 0 := by
      intro h0
      have h1 : (a : ZMod p) ^ (p - 1) = 1 := by
        rw [← hord]
        exact pow_orderOf_eq_one _
      rw [h0, zero_pow (by omega)] at h1
      exact zero_ne_one h1
    refine ⟨ha0, fun q hq hqd => ?_⟩
    refine pow_ne_one_of_lt_orderOf ?_ ?_
    · have hle : q ≤ p - 1 := Nat.le_of_dvd (by omega) hqd
      exact (Nat.div_pos hle hq.pos).ne'
    · rw [hord]
      exact Nat.div_lt_self (by omega) hq.one_lt
  · rintro ⟨ha0, hq⟩
    exact orderOf_eq_of_pow_and_pow_div_prime (by omega)
      (ZMod.pow_card_sub_one_eq_one ha0) hq

/-- `S a` in Hooley sieve form. -/
theorem S_eq (a : ℤ) : ArtinPrimitiveRootsConjecture.S a =
    {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q : ℕ, q.Prime → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1} := by
  ext p
  constructor
  · rintro ⟨hp, hord⟩
    exact ⟨hp, (orderOf_eq_iff a hp).1 hord⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, (orderOf_eq_iff a hp).2 h⟩

/-- Truncation: `S a` is contained in the set of primes passing the sieve conditions
for the primes `q ≤ y` only. (These truncated sets are Chebotarev sets.) -/
theorem S_subset_trunc (a : ℤ) (y : ℕ) : ArtinPrimitiveRootsConjecture.S a ⊆
    {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1} := by
  intro p hp
  rw [S_eq a] at hp
  obtain ⟨hpp, ha0, hq⟩ := hp
  exact ⟨hpp, ha0, fun q hqp _ hqd => hq q hqp hqd⟩

/-- Sieve sandwich for relative densities: if `S ⊆ T y` for all `y` and for every `ε > 0`
some level `y` has `T y` of relative density within `ε` of `x` while `T y \ S` eventually
has partial density at most `ε`, then `S` has relative density `x`. -/
theorem hasDensity_of_sandwich (S P : Set ℕ) (T : ℕ → Set ℕ) (x : ℝ)
    (hST : ∀ y, S ⊆ T y)
    (h : ∀ ε > 0, ∃ y : ℕ, ∃ δ : ℝ, |δ - x| ≤ ε ∧ (T y).HasDensity δ P ∧
      ∀ᶠ b in Filter.atTop, (T y \ S).partialDensity P b ≤ ε) :
    S.HasDensity x P := by
  show Filter.Tendsto (fun b => S.partialDensity P b) Filter.atTop (nhds x)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, δ, hδ, hT, htail⟩ := h (ε / 4) (by positivity)
  have hT' : Filter.Tendsto (fun b => (T y).partialDensity P b) Filter.atTop (nhds δ) := hT
  rw [Metric.tendsto_atTop] at hT'
  obtain ⟨N1, hN1⟩ := hT' (ε / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1 htail
  refine ⟨max N1 N2, fun b hb => ?_⟩
  have h1 : dist ((T y).partialDensity P b) δ < ε / 4 :=
    hN1 b (le_trans (le_max_left _ _) hb)
  have h2 : (T y \ S).partialDensity P b ≤ ε / 4 := hN2 b (le_trans (le_max_right _ _) hb)
  have hfin : ∀ X : Set ℕ, ((X ∩ P) ∩ Set.Iio b).Finite := fun X =>
    (Set.finite_Iio b).subset Set.inter_subset_right
  have hU : (T y ∩ P) ∩ Set.Iio b =
      ((S ∩ P) ∩ Set.Iio b) ∪ (((T y \ S) ∩ P) ∩ Set.Iio b) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_Iio]
    constructor
    · rintro ⟨⟨hTn, hP⟩, hb⟩
      by_cases hS : n ∈ S
      · exact Or.inl ⟨⟨hS, hP⟩, hb⟩
      · exact Or.inr ⟨⟨⟨hTn, hS⟩, hP⟩, hb⟩
    · rintro (⟨⟨hS, hP⟩, hb⟩ | ⟨⟨⟨hTn, _⟩, hP⟩, hb⟩)
      · exact ⟨⟨hST y hS, hP⟩, hb⟩
      · exact ⟨⟨hTn, hP⟩, hb⟩
  have hD : Disjoint ((S ∩ P) ∩ Set.Iio b) (((T y \ S) ∩ P) ∩ Set.Iio b) := by
    rw [Set.disjoint_left]
    rintro n ⟨⟨hS, _⟩, _⟩ ⟨⟨⟨_, hnS⟩, _⟩, _⟩
    exact hnS hS
  have hcard : ((T y ∩ P) ∩ Set.Iio b).ncard =
      ((S ∩ P) ∩ Set.Iio b).ncard + (((T y \ S) ∩ P) ∩ Set.Iio b).ncard := by
    rw [hU, Set.ncard_union_eq hD (hfin S) (hfin (T y \ S))]
  have hsplit : (T y).partialDensity P b =
      S.partialDensity P b + (T y \ S).partialDensity P b := by
    show (((T y ∩ P) ∩ Set.Iio b).ncard : ℝ) / ((P ∩ Set.Iio b).ncard : ℝ) =
      (((S ∩ P) ∩ Set.Iio b).ncard : ℝ) / ((P ∩ Set.Iio b).ncard : ℝ) +
        ((((T y \ S) ∩ P) ∩ Set.Iio b).ncard : ℝ) / ((P ∩ Set.Iio b).ncard : ℝ)
    rw [hcard, Nat.cast_add, add_div]
  have hnn : 0 ≤ (T y \ S).partialDensity P b := by
    show (0 : ℝ) ≤ ((((T y \ S) ∩ P) ∩ Set.Iio b).ncard : ℝ) / ((P ∩ Set.Iio b).ncard : ℝ)
    positivity
  show dist (S.partialDensity P b) x < ε
  rw [Real.dist_eq] at h1 ⊢
  have h1' := abs_lt.1 h1
  have hδ' := abs_le.1 hδ
  rw [abs_lt]
  constructor <;> linarith [h1'.1, h1'.2, hδ'.1, hδ'.2]

theorem partialDensity_mono (A B P : Set ℕ) (hAB : A ⊆ B) (b : ℕ) :
    A.partialDensity P b ≤ B.partialDensity P b := by
  show (((A ∩ P) ∩ Set.Iio b).ncard : ℝ) / ((P ∩ Set.Iio b).ncard : ℝ) ≤
    (((B ∩ P) ∩ Set.Iio b).ncard : ℝ) / ((P ∩ Set.Iio b).ncard : ℝ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_le_ncard
    (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left _ hAB))
    ((Set.finite_Iio b).subset Set.inter_subset_right)

theorem main : H1 → H2 →
    type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i := by
  intro h1 h2 a ha ha'
  obtain ⟨x, hx, hc⟩ := h1 a ha ha'
  refine ⟨x, hx, hasDensity_of_sandwich (ArtinPrimitiveRootsConjecture.S a)
    {p : ℕ | p.Prime}
    (fun y => {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1}) x
    (fun y => S_subset_trunc a y) ?_⟩
  intro ε hε
  obtain ⟨y₀, hy₀⟩ := hc ε hε
  obtain ⟨y₁, hy₁⟩ := h2 a ha ha' ε hε
  obtain ⟨δ, hδ, hT⟩ := hy₀ (max y₀ y₁) (le_max_left _ _)
  refine ⟨max y₀ y₁, δ, hδ, hT, ?_⟩
  filter_upwards [hy₁] with b hb
  refine le_trans (partialDensity_mono _ _ _ ?_ b) hb
  rintro p ⟨⟨hp, ha0, hq⟩, hnS⟩
  exact ⟨hp, ha0, fun q hq' hle => hq q hq' (le_trans hle (le_max_right _ _)),
    fun h => hnS ⟨hp, h⟩⟩

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1
