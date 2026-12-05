import OMAStatements.S_arxiv_2609_16392
import Mathlib

/-!
# Reduction of arxiv-2609.16392 (Bacik, exponential local-global principle for twisted rational zeros)

Notation of the statement file. For a ring `R`, coefficients `coeff : Fin d → R` and unit bases
`base : Fin d → Rˣ`, `recurrence coeff base n = ∑ i, coeff i * base i ^ n` for `n : ℤ`.
`HasZeroAtEveryPrime seq` says that `seq` has a term in every nonzero prime ideal, and
`HasZeroAtEveryPrimePower seq` the same for every power of every nonzero prime ideal.
`HasTwistedRationalZero` is a twisted rational zero (TRZ). The target says, for the ring of
`S`-integers of a number field with `S` finite, nonzero coefficients and distinct bases, that each
of the two local conditions gives a TRZ.

Proved here, with no hypothesis:

* `hasZero_of_hasZeroPower`: the prime power condition implies the prime condition, so the second
  half of the target follows from the first.
* `hasTRZ_of_zero`: an integer zero `recurrence coeff base n = 0` is a TRZ.
* `recurrence_mul_unit`, `hasZero_mul_unit`, `hasTRZ_of_div`: both the local condition and the
  existence of a TRZ are unchanged when every base is divided by a fixed unit. So the first base can
  be taken to be `1`.
* `exists_place_notMem_finite`: a number field has a height one prime outside any finite set.
* `exists_prime_notMem`: for `S` finite, every nonzero `S`-integer lies outside some nonzero prime
  ideal of the ring of `S`-integers.
* `not_hasZero_of_single`: the case `d = 1` of the target holds, because its local condition fails.
* `exists_nat_clearing`: for `S` finite there is a nonzero `N : ℕ` such that every `S`-integer `x`
  has `N ^ k * x` integral over `ℤ` for some `k`.
* `exists_small_model`: the ring of `S`-integers is isomorphic to a subring `R` of a number field
  `K₀ : Type` that contains every algebraic integer and lies inside the algebraic integers with
  some `N` inverted. `hasZero_map`, `recurrence_map` and `hasTRZ_map` carry the local condition, the
  sequence and a TRZ across such an isomorphism.

The target quantifies over number fields in every universe. `H1` and `H2` are stated over `Type`.
They describe the rings of `S`-integers with `S` finite without naming `S`: the subrings `R` of a
number field `K` with `𝓞 K ⊆ R ⊆ (𝓞 K)[1/N]` for some nonzero `N`.

* `H1` (the case `d = 2`, with an integer zero as conclusion): a two-term sequence
  `coeff 0 * base 0 ^ n + coeff 1 * base 1 ^ n` over such a ring that has a term in every nonzero
  prime ideal has an integer zero. This is the statement of Schinzel's theorem on exponential
  congruences (`α ^ x ≡ β` solvable modulo almost all primes implies `α ^ x = β` solvable).
* `H2` (the open part): the first half of the target for `d ≥ 3` terms and first base equal to `1`.
-/

namespace OMA.R_arxiv_2609_16392_R1

open OMA.S_arxiv_2609_16392 IsDedekindDomain
open scoped NumberField

universe u

/-- Two terms: a zero modulo every nonzero prime ideal gives an integer zero. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : Subring K),
    (∀ x : K, IsIntegral ℤ x → x ∈ R) →
    (∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x)) →
    ∀ (coeff : Fin 2 → R) (base : Fin 2 → Rˣ),
      (∀ i, coeff i ≠ 0) → Function.Injective base →
      HasZeroAtEveryPrime (recurrence coeff base) →
      ∃ n : ℤ, recurrence coeff base n = 0

/-- At least three terms, first base `1`: a zero modulo every nonzero prime ideal gives a twisted
rational zero. Open. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : Subring K),
    (∀ x : K, IsIntegral ℤ x → x ∈ R) →
    (∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x)) →
    ∀ (d : ℕ) (coeff : Fin (d + 3) → R) (base : Fin (d + 3) → Rˣ),
      (∀ i, coeff i ≠ 0) → Function.Injective base → base 0 = 1 →
      HasZeroAtEveryPrime (recurrence coeff base) →
      HasTwistedRationalZero (fun i => (coeff i : K)) (fun i => ((base i).val : K))

/-- The prime power condition implies the prime condition. -/
theorem hasZero_of_hasZeroPower {R : Type u} [CommRing R] {seq : ℤ → R}
    (h : HasZeroAtEveryPrimePower seq) : HasZeroAtEveryPrime seq := by
  intro p hp hne
  obtain ⟨n, hn⟩ := h p hp hne 1 Nat.one_pos
  exact ⟨n, by rwa [pow_one] at hn⟩

/-- Multiplying every base by a unit `w` multiplies the `n`-th term by `w ^ n`. -/
theorem recurrence_mul_unit {R : Type u} [CommRing R] {d : ℕ} (coeff : Fin d → R)
    (base : Fin d → Rˣ) (w : Rˣ) (n : ℤ) :
    recurrence coeff (fun i => base i * w) n = recurrence coeff base n * ((w ^ n : Rˣ) : R) := by
  unfold recurrence
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_zpow, Units.val_mul, mul_assoc]

/-- The local condition is unchanged when every base is multiplied by a unit. -/
theorem hasZero_mul_unit {R : Type u} [CommRing R] {d : ℕ} (coeff : Fin d → R)
    (base : Fin d → Rˣ) (w : Rˣ) (h : HasZeroAtEveryPrime (recurrence coeff base)) :
    HasZeroAtEveryPrime (recurrence coeff (fun i => base i * w)) := by
  intro p hp hne
  obtain ⟨n, hn⟩ := h p hp hne
  refine ⟨n, ?_⟩
  rw [recurrence_mul_unit]
  exact p.mul_mem_right _ hn

/-- A ring homomorphism commutes with the sequence. -/
theorem recurrence_map {A : Type u} {B : Type} [CommRing A] [CommRing B] (f : A →+* B) {d : ℕ}
    (coeff : Fin d → A) (base : Fin d → Aˣ) (n : ℤ) :
    recurrence (fun i => f (coeff i)) (fun i => Units.map (f : A →* B) (base i)) n =
      f (recurrence coeff base n) := by
  unfold recurrence
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz : ((Units.map (f : A →* B) (base i) ^ n : Bˣ) : B) = f ((base i ^ n : Aˣ) : A) := by
    rw [← map_zpow]
    exact Units.coe_map (f : A →* B) (base i ^ n)
  rw [hz, map_mul]

/-- The local condition passes along a surjective ring homomorphism. -/
theorem hasZero_map {A : Type u} {B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) {d : ℕ} (coeff : Fin d → A) (base : Fin d → Aˣ)
    (h : HasZeroAtEveryPrime (recurrence coeff base)) :
    HasZeroAtEveryPrime
      (recurrence (fun i => f (coeff i)) (fun i => Units.map (f : A →* B) (base i))) := by
  intro p hp hne
  have hcne : p.comap f ≠ ⊥ := by
    intro hbot
    apply hne
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := hf y
    have hx : x ∈ p.comap f := hy
    rw [hbot, Ideal.mem_bot] at hx
    rw [hx, map_zero]
    exact Ideal.zero_mem _
  obtain ⟨n, hn⟩ := h (p.comap f) (Ideal.comap_isPrime f p) hcne
  refine ⟨n, ?_⟩
  rw [recurrence_map]
  exact hn

/-- A twisted rational zero survives dividing every base by a nonzero constant. -/
theorem hasTRZ_of_div {F : Type u} [Field F] {d : ℕ} (c b : Fin d → F) (b0 : F) (hb0 : b0 ≠ 0)
    (h : HasTwistedRationalZero c (fun i => b i / b0)) : HasTwistedRationalZero c b := by
  obtain ⟨a, m, hm, root, twist, hroot, htw, hsum⟩ := h
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) (b0 ^ a)) hm
  refine ⟨a, m, hm, fun i => root i * ρ, twist, fun i => ?_, htw, ?_⟩
  · have e : (b i / b0) ^ a * b0 ^ a = b i ^ a := by
      rw [← mul_zpow, div_mul_cancel₀ _ hb0]
    have hroot' : root i ^ m = algebraMap F (AlgebraicClosure F) ((b i / b0) ^ a) := hroot i
    show (root i * ρ) ^ m = algebraMap F (AlgebraicClosure F) (b i ^ a)
    rw [mul_pow, hroot', hρ, ← map_mul, e]
  · have hsum' : (∑ i, twist i * algebraMap F (AlgebraicClosure F) (c i) * root i) = 0 := hsum
    have h3 : ∀ i, twist i * algebraMap F (AlgebraicClosure F) (c i) * (root i * ρ)
        = twist i * algebraMap F (AlgebraicClosure F) (c i) * root i * ρ := fun i => by ring
    show (∑ i, twist i * algebraMap F (AlgebraicClosure F) (c i) * (root i * ρ)) = 0
    rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.sum_mul, hsum', zero_mul]

/-- A twisted rational zero passes along a homomorphism of fields. -/
theorem hasTRZ_map {F : Type} {E : Type u} [Field F] [Field E] (σ : F →+* E) {d : ℕ}
    (c b : Fin d → F) (c' b' : Fin d → E) (hc : ∀ i, σ (c i) = c' i) (hb : ∀ i, σ (b i) = b' i)
    (h : HasTwistedRationalZero c b) : HasTwistedRationalZero c' b' := by
  obtain ⟨a, m, hm, root, twist, hroot, htw, hsum⟩ := h
  let _ : Algebra F (AlgebraicClosure E) := ((algebraMap E (AlgebraicClosure E)).comp σ).toAlgebra
  let ψ : AlgebraicClosure F →ₐ[F] AlgebraicClosure E := IsAlgClosed.lift
  have hψ : ∀ x : F,
      ψ (algebraMap F (AlgebraicClosure F) x) = algebraMap E (AlgebraicClosure E) (σ x) :=
    fun x => ψ.commutes x
  refine ⟨a, m, hm, fun i => ψ (root i), fun i => ψ (twist i), fun i => ?_, fun i => ?_, ?_⟩
  · have hroot' : root i ^ m = algebraMap F (AlgebraicClosure F) (b i ^ a) := hroot i
    show ψ (root i) ^ m = algebraMap E (AlgebraicClosure E) (b' i ^ a)
    rw [← hb i, ← map_pow, hroot', hψ, map_zpow₀]
  · obtain ⟨j, hj, hj1⟩ := htw i
    exact ⟨j, hj, by rw [← map_pow, hj1, map_one]⟩
  · have hsum' : (∑ i, twist i * algebraMap F (AlgebraicClosure F) (c i) * root i) = 0 := hsum
    have h3 := congrArg ψ hsum'
    rw [map_sum, map_zero] at h3
    have h4 : (∑ i, ψ (twist i) * algebraMap E (AlgebraicClosure E) (c' i) * ψ (root i))
        = ∑ i, ψ (twist i * algebraMap F (AlgebraicClosure F) (c i) * root i) :=
      Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul, hψ, hc i]
    exact h4.trans h3

section SIntegers

variable {K : Type u} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}

/-- Integer powers of units of the ring of `S`-integers, read in the field. -/
theorem coe_unit_zpow (w : (S.integer K)ˣ) (n : ℤ) :
    (((w ^ n : (S.integer K)ˣ) : S.integer K) : K) = ((w : S.integer K) : K) ^ n := by
  have h := Units.val_zpow_eq_zpow_val
    (Units.map ((S.integer K).val.toRingHom : S.integer K →* K) w) n
  rw [← map_zpow] at h
  exact h

theorem coe_unit_ne_zero (w : (S.integer K)ˣ) : ((w : S.integer K) : K) ≠ 0 :=
  (w.isUnit.map (S.integer K).val).ne_zero

/-- The sequence, read in the field. -/
theorem coe_recurrence {d : ℕ} (coeff : Fin d → S.integer K) (base : Fin d → (S.integer K)ˣ)
    (n : ℤ) :
    ((recurrence coeff base n : S.integer K) : K) =
      ∑ i, (coeff i : K) * ((base i : S.integer K) : K) ^ n := by
  have h : ((recurrence coeff base n : S.integer K) : K) =
      (S.integer K).val (∑ i, coeff i * ((base i ^ n : (S.integer K)ˣ) : S.integer K)) := rfl
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  exact congrArg (fun t => (coeff i : K) * t) (coe_unit_zpow (base i) n)

/-- An integer zero is a twisted rational zero. -/
theorem hasTRZ_of_zero {d : ℕ} (coeff : Fin d → S.integer K) (base : Fin d → (S.integer K)ˣ)
    (n : ℤ) (h : recurrence coeff base n = 0) :
    HasTwistedRationalZero (fun i => (coeff i : K)) (fun i => ((base i).val : K)) := by
  have h2 : (∑ i, (coeff i : K) * ((base i : S.integer K) : K) ^ n) = 0 :=
    (coe_recurrence coeff base n).symm.trans (congrArg (fun x : S.integer K => (x : K)) h)
  refine ⟨n, 1, Nat.one_pos, fun i => algebraMap K (AlgebraicClosure K) (((base i).val : K) ^ n),
    fun _ => 1, fun i => pow_one _, fun _ => ⟨1, Nat.one_pos, pow_one _⟩, ?_⟩
  have h3 : ∀ i, (1 : AlgebraicClosure K) * algebraMap K (AlgebraicClosure K) (coeff i : K)
      * algebraMap K (AlgebraicClosure K) (((base i).val : K) ^ n)
      = algebraMap K (AlgebraicClosure K) ((coeff i : K) * ((base i : S.integer K) : K) ^ n) := by
    intro i
    rw [one_mul, map_mul]
  show (∑ i, (1 : AlgebraicClosure K) * algebraMap K (AlgebraicClosure K) (coeff i : K)
      * algebraMap K (AlgebraicClosure K) (((base i).val : K) ^ n)) = 0
  rw [Finset.sum_congr rfl fun i _ => h3 i, ← map_sum, h2, map_zero]

/-- Every rational prime lies in some height one prime of the ring of integers. -/
theorem exists_place_over_prime (p : ℕ) (hp : p.Prime) :
    ∃ v : HeightOneSpectrum (𝓞 K), ((p : ℕ) : 𝓞 K) ∈ v.asIdeal := by
  have hprime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)}) ⊥ (by
      intro x hx
      have hx0 : ((x : ℤ) : 𝓞 K) = 0 := by simpa using hx
      rw [Int.cast_eq_zero.mp hx0]
      exact Ideal.zero_mem _)
  have hmem : ((p : ℕ) : 𝓞 K) ∈ Q := by
    have h1 : (p : ℤ) ∈ Q.comap (algebraMap ℤ (𝓞 K)) := by
      rw [hQc]
      exact Ideal.subset_span rfl
    simpa using h1
  refine ⟨⟨Q, hQ, ?_⟩, hmem⟩
  rintro rfl
  have h0 : ((p : ℕ) : 𝓞 K) = 0 := by simpa using hmem
  exact hp.ne_zero (by exact_mod_cast h0)

/-- A number field has a height one prime outside any finite set of them. -/
theorem exists_place_notMem_finite (T : Set (HeightOneSpectrum (𝓞 K))) (hT : T.Finite) :
    ∃ v : HeightOneSpectrum (𝓞 K), v ∉ T := by
  by_contra hcon
  choose f hf using fun p : Nat.Primes => exists_place_over_prime (K := K) p.1 p.2
  have hinj : Function.Injective f := by
    intro p q hpq
    by_contra hne
    have hcop : IsCoprime ((p.1 : ℕ) : ℤ) ((q.1 : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr
        ((Nat.coprime_primes p.2 q.2).mpr fun h => hne (Subtype.ext h))
    obtain ⟨a, b, hab⟩ := hcop
    have h2 : (a : 𝓞 K) * ((p.1 : ℕ) : 𝓞 K) + (b : 𝓞 K) * ((q.1 : ℕ) : 𝓞 K) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) hab
    have hq : ((q.1 : ℕ) : 𝓞 K) ∈ (f p).asIdeal := by
      rw [hpq]
      exact hf q
    have h1 := Ideal.add_mem _ (Ideal.mul_mem_left _ (a : 𝓞 K) (hf p))
      (Ideal.mul_mem_left _ (b : 𝓞 K) hq)
    rw [h2] at h1
    exact (f p).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  exact Set.infinite_of_injective_forall_mem hinj
    (fun p => not_not.mp (not_exists.mp hcon (f p))) hT

/-- A height one prime outside `S` gives a nonzero prime ideal of the ring of `S`-integers,
whose elements have valuation less than `1`. -/
theorem exists_prime_of_place (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ S) :
    ∃ p : Ideal (S.integer K), p.IsPrime ∧ p ≠ ⊥ ∧
      ∀ x : S.integer K, x ∈ p → v.valuation K (x : K) < 1 := by
  let p : Ideal (S.integer K) :=
    { carrier := {x | v.valuation K (x : K) < 1}
      add_mem' := by
        intro a b ha hb
        show v.valuation K ((a + b : S.integer K) : K) < 1
        rw [Subalgebra.coe_add]
        exact (v.valuation K).map_add_lt ha hb
      zero_mem' := by
        show v.valuation K ((0 : S.integer K) : K) < 1
        rw [Subalgebra.coe_zero, map_zero]
        exact zero_lt_one
      smul_mem' := by
        intro c x hx
        show v.valuation K ((c * x : S.integer K) : K) < 1
        rw [Subalgebra.coe_mul, map_mul]
        exact lt_of_le_of_lt
          ((mul_le_mul' (S.integer_valuation_le_one K c hv) le_rfl).trans_eq (one_mul _)) hx }
  have hmem : ∀ x : S.integer K, x ∈ p ↔ v.valuation K (x : K) < 1 := fun x => Iff.rfl
  refine ⟨p, ?_, ?_, fun x hx => (hmem x).mp hx⟩
  · rw [Ideal.isPrime_iff]
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one]
      intro h1
      rw [hmem, Subalgebra.coe_one, map_one] at h1
      exact lt_irrefl _ h1
    · intro x y hxy
      have h := (hmem _).mp hxy
      rw [Subalgebra.coe_mul, map_mul] at h
      by_contra hcon
      rw [not_or] at hcon
      have hx1 : v.valuation K (x : K) = 1 :=
        le_antisymm (S.integer_valuation_le_one K x hv) (not_lt.mp fun hlt => hcon.1 ((hmem x).mpr hlt))
      have hy1 : v.valuation K (y : K) = 1 :=
        le_antisymm (S.integer_valuation_le_one K y hv) (not_lt.mp fun hlt => hcon.2 ((hmem y).mpr hlt))
      rw [hx1, hy1, one_mul] at h
      exact lt_irrefl _ h
  · obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    intro hbot
    have hrp : algebraMap (𝓞 K) (S.integer K) r ∈ p := by
      rw [hmem]
      exact (v.valuation_lt_one_iff_mem r).mpr hr
    rw [hbot, Ideal.mem_bot] at hrp
    have h0 : algebraMap (𝓞 K) K r = 0 := congrArg (fun x : S.integer K => (x : K)) hrp
    exact hr0 ((map_eq_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mp h0)

/-- For `S` finite, a nonzero `S`-integer lies outside some nonzero prime ideal. -/
theorem exists_prime_notMem (hS : S.Finite) (c : S.integer K) (hc : c ≠ 0) :
    ∃ p : Ideal (S.integer K), p.IsPrime ∧ p ≠ ⊥ ∧ c ∉ p := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (c : K)
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hab
    exact hc (ZeroMemClass.coe_eq_zero.mp hab.symm)
  have hspan : Ideal.span {a} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact ha
  have hfin : (S ∪ {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {a}}).Finite :=
    hS.union (Ideal.finite_factors hspan)
  obtain ⟨v, hv⟩ := exists_place_notMem_finite _ hfin
  rw [Set.mem_union, not_or] at hv
  obtain ⟨hvS, hva⟩ := hv
  obtain ⟨p, hp, hpbot, hpv⟩ := exists_prime_of_place (S := S) v hvS
  refine ⟨p, hp, hpbot, fun hcp => ?_⟩
  have hc1 : v.valuation K (c : K) < 1 := hpv c hcp
  have hva1 : v.valuation K (algebraMap (𝓞 K) K a) = 1 :=
    le_antisymm (v.valuation_le_one a)
      (not_lt.mp fun h => hva ((v.valuation_lt_one_iff_dvd a).mp h))
  have hvb : v.valuation K (algebraMap (𝓞 K) K b) ≤ 1 := v.valuation_le_one b
  have hbK : algebraMap (𝓞 K) K b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (nonZeroDivisors.ne_zero hb)
  have heq : (c : K) * algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K a := by
    rw [← hab, div_mul_cancel₀ _ hbK]
  have h1 := congrArg (v.valuation K) heq
  rw [map_mul, hva1] at h1
  have hlt : v.valuation K (c : K) * v.valuation K (algebraMap (𝓞 K) K b) < 1 :=
    lt_of_le_of_lt ((mul_le_mul' le_rfl hvb).trans_eq (mul_one _)) hc1
  rw [h1] at hlt
  exact lt_irrefl _ hlt

/-- The case of one term: the local condition fails. -/
theorem not_hasZero_of_single (hS : S.Finite) (coeff : Fin 1 → S.integer K)
    (base : Fin 1 → (S.integer K)ˣ) (hc : coeff 0 ≠ 0) :
    ¬ HasZeroAtEveryPrime (recurrence coeff base) := by
  intro h
  obtain ⟨p, hp, hpbot, hcp⟩ := exists_prime_notMem hS (coeff 0) hc
  obtain ⟨n, hn⟩ := h p hp hpbot
  have h1 : recurrence coeff base n =
      coeff 0 * ((base 0 ^ n : (S.integer K)ˣ) : S.integer K) := Fin.sum_univ_one _
  rw [h1] at hn
  exact hcp ((Ideal.mul_unit_mem_iff_mem (I := p) (Units.isUnit _)).mp hn)

/-- For `S` finite, some fixed nonzero natural number clears the denominators of every
`S`-integer after raising it to a suitable power. -/
theorem exists_nat_clearing (hS : S.Finite) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ x : S.integer K, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * (x : K)) := by
  classical
  obtain ⟨N, hN0, hNmem⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ v ∈ S, ((N : ℕ) : 𝓞 K) ∈ v.asIdeal := by
    refine ⟨∏ v ∈ hS.toFinset, Ideal.absNorm v.asIdeal, ?_, ?_⟩
    · exact Finset.prod_ne_zero_iff.mpr fun v _ => by
        rw [Ne, Ideal.absNorm_eq_zero_iff]
        exact v.ne_bot
    · intro v hv
      obtain ⟨t, ht⟩ := Nat.cast_dvd_cast (α := 𝓞 K)
        (Finset.dvd_prod_of_mem (fun w : HeightOneSpectrum (𝓞 K) => Ideal.absNorm w.asIdeal)
          (hS.mem_toFinset.mpr hv))
      rw [ht]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have hNv : ∀ v ∈ S, v.valuation K (N : K) < 1 := by
    intro v hv
    have h1 : v.valuation K (algebraMap (𝓞 K) K ((N : ℕ) : 𝓞 K)) < 1 :=
      (v.valuation_lt_one_iff_mem _).mpr (hNmem v hv)
    rwa [map_natCast] at h1
  have hNle : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (N : K) ≤ 1 := by
    intro v
    have h1 : v.valuation K (algebraMap (𝓞 K) K ((N : ℕ) : 𝓞 K)) ≤ 1 := v.valuation_le_one _
    rwa [map_natCast] at h1
  refine ⟨N, hN0, fun x => ?_⟩
  have hk : ∀ v : HeightOneSpectrum (𝓞 K), v ∈ S →
      ∃ k : ℕ, v.valuation K (N : K) ^ k * v.valuation K (x : K) ≤ 1 := by
    intro v hv
    rcases eq_or_ne (v.valuation K (N : K)) 0 with h0 | h0
    · exact ⟨1, by rw [h0, pow_one, zero_mul]; exact zero_le⟩
    · obtain ⟨k, hk⟩ := MulArchimedean.arch (v.valuation K (x : K))
        ((one_lt_inv₀ (zero_lt_iff.mpr h0)).mpr (hNv v hv))
      refine ⟨k, ?_⟩
      calc v.valuation K (N : K) ^ k * v.valuation K (x : K)
          ≤ v.valuation K (N : K) ^ k * (v.valuation K (N : K))⁻¹ ^ k := mul_le_mul' le_rfl hk
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  choose! kf hkf using hk
  refine ⟨∑ v ∈ hS.toFinset, kf v, ?_⟩
  have hval : ∀ v : HeightOneSpectrum (𝓞 K),
      v.valuation K ((N : K) ^ (∑ w ∈ hS.toFinset, kf w) * (x : K)) ≤ 1 := by
    intro v
    rw [map_mul, map_pow]
    by_cases hv : v ∈ S
    · have hle : kf v ≤ ∑ w ∈ hS.toFinset, kf w :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hS.mem_toFinset.mpr hv)
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
      rw [hj, pow_add, mul_right_comm]
      exact mul_le_one₀ (hkf v hv) zero_le (pow_le_one₀ zero_le (hNle v))
    · exact mul_le_one₀ (pow_le_one₀ zero_le (hNle v)) zero_le
        (S.integer_valuation_le_one K x hv)
  obtain ⟨r, hr⟩ := RingHom.mem_range.mp
    (HeightOneSpectrum.mem_integers_of_valuation_le_one K _ hval)
  rw [← hr]
  exact NumberField.RingOfIntegers.isIntegral_coe r

/-- A copy of the ring of `S`-integers inside a number field in `Type`. -/
theorem exists_small_model (hS : S.Finite) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : NumberField K₀) (R : Subring K₀) (e : K ≃+* K₀)
      (f : S.integer K →+* R),
      Function.Bijective f ∧ (∀ x : S.integer K, ((f x : R) : K₀) = e (x : K)) ∧
      (∀ x : K₀, IsIntegral ℤ x → x ∈ R) ∧
      (∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K₀) ^ k * x)) := by
  have : Countable K := by
    have h : Set.Countable {x : K | IsAlgebraic ℚ x} := Algebraic.countable (R := ℚ) (A := K)
    have huniv : {x : K | IsAlgebraic ℚ x} = Set.univ :=
      Set.eq_univ_of_forall fun x => Algebra.IsAlgebraic.isAlgebraic x
    rw [huniv] at h
    exact Set.countable_univ_iff.mp h
  have : Small.{0} K := Countable.toSmall K
  let e : K ≃+* Shrink.{0} K := (Shrink.ringEquiv K).symm
  let g : S.integer K →+* Shrink.{0} K :=
    (e : K →+* Shrink.{0} K).comp (S.integer K).val.toRingHom
  refine ⟨Shrink.{0} K, inferInstance, NumberField.of_ringEquiv (e := e), g.range, e, g.rangeRestrict,
    ⟨?_, g.rangeRestrict_surjective⟩, fun x => rfl, ?_, ?_⟩
  · intro x y hxy
    have h1 : e (x : K) = e (y : K) := congrArg Subtype.val hxy
    exact Subtype.ext (e.injective h1)
  · intro x₀ hx₀
    have hx : IsIntegral ℤ (e.symm x₀) := map_isIntegral_int e.symm hx₀
    have hmem : e.symm x₀ ∈ S.integer K := by
      have h := (S.integer K).algebraMap_mem (IsIntegralClosure.mk' (𝓞 K) (e.symm x₀) hx)
      rwa [IsIntegralClosure.algebraMap_mk'] at h
    exact RingHom.mem_range.mpr ⟨⟨e.symm x₀, hmem⟩, e.apply_symm_apply x₀⟩
  · obtain ⟨N, hN0, hN⟩ := exists_nat_clearing (K := K) hS
    refine ⟨N, hN0, fun x₀ hx₀ => ?_⟩
    obtain ⟨x, rfl⟩ := RingHom.mem_range.mp hx₀
    obtain ⟨k, hk⟩ := hN x
    refine ⟨k, ?_⟩
    have h1 := map_isIntegral_int e hk
    rwa [map_mul, map_pow, map_natCast] at h1

/-- The case of two terms, from `H1`. -/
theorem hasTRZ_of_two (h1 : H1) (hS : S.Finite) (coeff : Fin 2 → S.integer K)
    (base : Fin 2 → (S.integer K)ˣ) (hc : ∀ i, coeff i ≠ 0) (hb : Function.Injective base)
    (hz : HasZeroAtEveryPrime (recurrence coeff base)) :
    HasTwistedRationalZero (fun i => (coeff i : K)) (fun i => ((base i).val : K)) := by
  obtain ⟨K₀, i1, i2, R, e, f, hf, hfe, hint, hN⟩ := exists_small_model (K := K) hS
  have hinj : Function.Injective fun i => Units.map (f : S.integer K →* R) (base i) := by
    intro i j hij
    have h' : f ((base i : (S.integer K)ˣ) : S.integer K) = f ((base j : (S.integer K)ˣ) : S.integer K) :=
      congrArg Units.val hij
    exact hb (Units.ext (hf.1 h'))
  obtain ⟨n, hn⟩ := @h1 K₀ i1 i2 R hint hN (fun i => f (coeff i))
    (fun i => Units.map (f : S.integer K →* R) (base i))
    (fun i h => hc i (hf.1 (h.trans (map_zero f).symm))) hinj
    (hasZero_map f hf.2 coeff base hz)
  have h2 := recurrence_map f coeff base n
  rw [h2] at hn
  exact hasTRZ_of_zero coeff base n (hf.1 (hn.trans (map_zero f).symm))

/-- The case of at least three terms, from `H2`, after dividing every base by the first one. -/
theorem hasTRZ_of_three (h2 : H2) (hS : S.Finite) {k : ℕ} (coeff : Fin (k + 3) → S.integer K)
    (base : Fin (k + 3) → (S.integer K)ˣ) (hc : ∀ i, coeff i ≠ 0) (hb : Function.Injective base)
    (hz : HasZeroAtEveryPrime (recurrence coeff base)) :
    HasTwistedRationalZero (fun i => (coeff i : K)) (fun i => ((base i).val : K)) := by
  obtain ⟨K₀, i1, i2, R, e, f, hf, hfe, hint, hN⟩ := exists_small_model (K := K) hS
  have hinj : Function.Injective fun i =>
      Units.map (f : S.integer K →* R) (base i * (base 0)⁻¹) := by
    intro i j hij
    have h' : f ((base i * (base 0)⁻¹ : (S.integer K)ˣ) : S.integer K) =
        f ((base j * (base 0)⁻¹ : (S.integer K)ˣ) : S.integer K) := congrArg Units.val hij
    exact hb (mul_right_cancel (Units.ext (hf.1 h')))
  have hT := @h2 K₀ i1 i2 R hint hN k (fun i => f (coeff i))
    (fun i => Units.map (f : S.integer K →* R) (base i * (base 0)⁻¹))
    (fun i h => hc i (hf.1 (h.trans (map_zero f).symm))) hinj (by simp)
    (hasZero_map f hf.2 coeff (fun i => base i * (base 0)⁻¹)
      (hasZero_mul_unit coeff base (base 0)⁻¹ hz))
  have hinv : ((((base 0)⁻¹ : (S.integer K)ˣ) : S.integer K) : K) =
      (((base 0 : (S.integer K)ˣ) : S.integer K) : K)⁻¹ := by
    have h3 := coe_unit_zpow (base 0) (-1)
    rwa [zpow_neg_one, zpow_neg_one] at h3
  have hT' : HasTwistedRationalZero (fun i => (coeff i : K))
      (fun i => ((base i).val : K) / ((base 0).val : K)) := by
    refine hasTRZ_map (e.symm : K₀ →+* K) _ _ _ _ (fun i => ?_) (fun i => ?_) hT
    · show e.symm ((f (coeff i) : R) : K₀) = (coeff i : K)
      rw [hfe, e.symm_apply_apply]
    · have h4 : ((((Units.map (f : S.integer K →* R) (base i * (base 0)⁻¹) : Rˣ) : R) : K₀)) =
          e (((base i * (base 0)⁻¹ : (S.integer K)ˣ) : S.integer K) : K) := hfe _
      show e.symm ((((Units.map (f : S.integer K →* R) (base i * (base 0)⁻¹) : Rˣ) : R) : K₀)) =
        ((base i).val : K) / ((base 0).val : K)
      rw [h4, e.symm_apply_apply, Units.val_mul, Subalgebra.coe_mul, hinv, div_eq_mul_inv]
  exact hasTRZ_of_div (fun i => (coeff i : K)) (fun i => ((base i).val : K)) ((base 0).val : K)
    (coe_unit_ne_zero (base 0)) hT'

end SIntegers

/-- The target follows from the two-term case `H1` and the normalized case `H2` of at least three
terms. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_16392.main := by
  intro h1 h2 K _ _ S hS d hd coeff base hc hb
  have key : HasZeroAtEveryPrime (recurrence coeff base) →
      HasTwistedRationalZero (fun i => (coeff i : K)) (fun i => ((base i).val : K)) := by
    intro hz
    rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | h3
    · exact absurd hz (not_hasZero_of_single hS coeff base (hc 0))
    · exact hasTRZ_of_two h1 hS coeff base hc hb hz
    · obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
      exact hasTRZ_of_three h2 hS coeff base hc hb hz
  exact ⟨key, fun hpp => key (hasZero_of_hasZeroPower hpp)⟩

end OMA.R_arxiv_2609_16392_R1
