import OMAStatements.S_mo_320564
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_320564

namespace OMA_Proof_320564

/-! ### Part 1: Krull domains cannot have a nonzero non-unit dividing a nonzero element infinitely often -/

private lemma not_krull_of_infinite_dvd {B : Type*} [CommRing B]
    (hK : IsKrullDomain B) {a c : B} (ha0 : a ≠ 0) (ha_nu : ¬ IsUnit a)
    (hc0 : c ≠ 0) (hdvd : ∀ n : ℕ, a ^ (n + 1) ∣ c) : False := by
  rcases hK with ⟨hDom, S, hDVR, hInter, _⟩
  letI : IsDomain B := hDom
  let F := FractionRing B
  have halg_inj : Function.Injective (algebraMap B F) := IsFractionRing.injective B F
  have haF0 : algebraMap B F a ≠ 0 := by
    intro h; exact ha0 (halg_inj (h.trans (map_zero _).symm))
  have hcF0 : algebraMap B F c ≠ 0 := by
    intro h; exact hc0 (halg_inj (h.trans (map_zero _).symm))
  have hinv_not : ¬ ∀ V ∈ S, (algebraMap B F a)⁻¹ ∈ V := by
    intro hall
    obtain ⟨b, hb⟩ := (hInter (algebraMap B F a)⁻¹).mpr hall
    have hab : a * b = 1 := by
      apply halg_inj
      rw [map_mul, map_one, hb, mul_inv_cancel₀ haF0]
    exact ha_nu (isUnit_iff_exists_inv.mpr ⟨b, hab⟩)
  push Not at hinv_not
  obtain ⟨V, hVS, hinvV⟩ := hinv_not
  haveI : IsDiscreteValuationRing V := hDVR V hVS
  have haV_mem : algebraMap B F a ∈ V := (hInter _).mp ⟨a, rfl⟩ V hVS
  have hcV_mem : algebraMap B F c ∈ V := (hInter _).mp ⟨c, rfl⟩ V hVS
  let aV : V := ⟨algebraMap B F a, haV_mem⟩
  let cV : V := ⟨algebraMap B F c, hcV_mem⟩
  have haV_nu : ¬ IsUnit aV := by
    intro hu
    obtain ⟨u, hu_eq⟩ := hu
    have hmul : (aV : F) * (((u⁻¹ : Vˣ) : V) : F) = 1 := by
      have : aV * ((u⁻¹ : Vˣ) : V) = 1 := by rw [← hu_eq]; exact u.mul_inv
      exact congrArg Subtype.val this
    have heq : (((u⁻¹ : Vˣ) : V) : F) = (algebraMap B F a)⁻¹ := by
      apply mul_left_cancel₀ haF0
      rw [hmul, mul_inv_cancel₀ haF0]
    exact hinvV (heq ▸ ((u⁻¹ : Vˣ) : V).2)
  have hcV0 : cV ≠ 0 := fun h => hcF0 (congrArg Subtype.val h)
  have hval_a_ne0 : IsDiscreteValuationRing.addVal V aV ≠ 0 := by
    rw [ne_eq, IsDiscreteValuationRing.addVal_eq_zero_iff]
    exact haV_nu
  have hval_a_ge1 : (1 : ENat) ≤ IsDiscreteValuationRing.addVal V aV :=
    Order.one_le_iff_ne_zero.mpr hval_a_ne0
  have hval_c_ne_top : IsDiscreteValuationRing.addVal V cV ≠ ⊤ := by
    rw [ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]
    exact hcV0
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hval_c_ne_top
  obtain ⟨d, hd⟩ := hdvd m
  have hdV_mem : algebraMap B F d ∈ V := (hInter _).mp ⟨d, rfl⟩ V hVS
  let dV : V := ⟨algebraMap B F d, hdV_mem⟩
  have hdvdV : aV ^ (m + 1) ∣ cV := by
    refine ⟨dV, ?_⟩
    apply Subtype.ext
    change algebraMap B F c = (algebraMap B F a) ^ (m + 1) * algebraMap B F d
    rw [hd, map_mul, map_pow]
  have hle := (IsDiscreteValuationRing.addVal_le_iff_dvd).mpr hdvdV
  rw [IsDiscreteValuationRing.addVal_pow, ← hm] at hle
  have hle1 : ((m + 1 : ℕ) : ENat) ≤ (m + 1) • IsDiscreteValuationRing.addVal V aV := by
    simpa only [nsmul_eq_mul, mul_one] using nsmul_le_nsmul_right hval_a_ge1 (m + 1)
  have hle2 : ((m + 1 : ℕ) : ENat) ≤ (m : ENat) := le_trans hle1 hle
  have hnat : m + 1 ≤ m := by exact_mod_cast hle2
  omega

/-! ### Part 2: Localization subrings at primes in a UFD -/

section UFDLoc

variable {P : Type*} [CommRing P] [IsDomain P] [UniqueFactorizationMonoid P]

private def locSubring (p : P) (hp : Prime p) : Subring (FractionRing P) where
  carrier := { x | ∃ n d : P, ¬ p ∣ d ∧ algebraMap P (FractionRing P) n / algebraMap P (FractionRing P) d = x }
  mul_mem' := by
    rintro _ _ ⟨n₁, d₁, hd₁, rfl⟩ ⟨n₂, d₂, hd₂, rfl⟩
    refine ⟨n₁ * n₂, d₁ * d₂, fun h => (hp.dvd_or_dvd h).elim hd₁ hd₂, ?_⟩
    rw [map_mul, map_mul, div_mul_div_comm]
  one_mem' := ⟨1, 1, fun h => hp.not_unit (isUnit_of_dvd_one h), by simp⟩
  add_mem' := by
    rintro _ _ ⟨n₁, d₁, hd₁, rfl⟩ ⟨n₂, d₂, hd₂, rfl⟩
    have hd₁0 : algebraMap P (FractionRing P) d₁ ≠ 0 := by
      intro h; apply hd₁
      have : d₁ = 0 := IsFractionRing.injective P (FractionRing P) (h.trans (map_zero _).symm)
      rw [this]; exact dvd_zero p
    have hd₂0 : algebraMap P (FractionRing P) d₂ ≠ 0 := by
      intro h; apply hd₂
      have : d₂ = 0 := IsFractionRing.injective P (FractionRing P) (h.trans (map_zero _).symm)
      rw [this]; exact dvd_zero p
    refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, fun h => (hp.dvd_or_dvd h).elim hd₁ hd₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hd₁0 hd₂0]; ring
  zero_mem' := ⟨0, 1, fun h => hp.not_unit (isUnit_of_dvd_one h), by simp⟩
  neg_mem' := by
    rintro _ ⟨n, d, hd, rfl⟩
    exact ⟨-n, d, hd, by rw [map_neg, neg_div]⟩

private lemma locSubring_eq_of_associated {p q : P} (hp : Prime p) (hq : Prime q)
    (h : Associated p q) : locSubring p hp = locSubring q hq := by
  ext x
  simp only [locSubring, Subring.mem_mk, Set.mem_setOf_eq]
  constructor <;> rintro ⟨n, d, hd, rfl⟩
  · exact ⟨n, d, fun hq' => hd (h.dvd_iff_dvd_left.mpr hq'), rfl⟩
  · exact ⟨n, d, fun hp' => hd (h.dvd_iff_dvd_left.mp hp'), rfl⟩

private lemma exists_pow_mul_not_dvd {p : P} (hp : Prime p) :
    ∀ m : P, m ≠ 0 → ∃ k : ℕ, ∃ m' : P, ¬ p ∣ m' ∧ m = p ^ k * m' := by
  intro m
  induction m using WfDvdMonoid.induction_on_irreducible with
  | zero => intro h; exact absurd rfl h
  | unit u hu =>
    intro _
    exact ⟨0, u, fun h => hp.not_unit (isUnit_of_dvd_unit h hu), by simp⟩
  | mul a b ha hbirr ih =>
    intro hab
    obtain ⟨k, b', hnb', hb'⟩ := ih ha
    by_cases hpa : p ∣ b
    · obtain ⟨u, hu⟩ := hpa
      have hu_unit : IsUnit u := by
        rcases hbirr.isUnit_or_isUnit hu with hpu | huu
        · exact absurd hpu hp.not_unit
        · exact huu
      refine ⟨k + 1, u * b', fun h => (hp.dvd_or_dvd h).elim
        (fun h1 => hp.not_unit (isUnit_of_dvd_unit h1 hu_unit)) hnb', ?_⟩
      rw [hu, hb', pow_succ]
      ring
    · refine ⟨k, b * b', fun h => (hp.dvd_or_dvd h).elim hpa hnb', ?_⟩
      rw [hb']
      ring

private lemma locSubring_dvr (p : P) (hp : Prime p) :
    IsDiscreteValuationRing (locSubring p hp) := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  let K := FractionRing P
  have halg_inj : Function.Injective (algebraMap P K) := IsFractionRing.injective P K
  have hp_mem : algebraMap P K p ∈ locSubring p hp :=
    ⟨p, 1, fun h => hp.not_unit (isUnit_of_dvd_one h), by rw [map_one, div_one]⟩
  let ϖ : locSubring p hp := ⟨algebraMap P K p, hp_mem⟩
  have hϖ_nu : ¬ IsUnit ϖ := by
    intro hu
    obtain ⟨u, hu_eq⟩ := hu
    obtain ⟨n, d, hd, hnd⟩ := ((u⁻¹ : (locSubring p hp)ˣ) : locSubring p hp).2
    have hmul : algebraMap P K p * (((u⁻¹ : (locSubring p hp)ˣ) : locSubring p hp) : K) = 1 := by
      have : ϖ * ((u⁻¹ : (locSubring p hp)ˣ) : locSubring p hp) = 1 := by
        rw [← hu_eq]; exact u.mul_inv
      exact congrArg Subtype.val this
    rw [← hnd] at hmul
    have hd0 : algebraMap P K d ≠ 0 := by
      intro h; apply hd
      rw [halg_inj (h.trans (map_zero _).symm)]; exact dvd_zero p
    have hpd : p * n = d := by
      apply halg_inj
      rw [map_mul]
      have := congrArg (· * algebraMap P K d) hmul
      simp only [one_mul] at this
      rw [mul_div_assoc', div_mul_cancel₀ _ hd0] at this
      exact this
    exact hd ⟨n, hpd.symm⟩
  have hϖ_irr : Irreducible ϖ := by
    refine ⟨hϖ_nu, ?_⟩
    intro x y hxy
    obtain ⟨n₁, d₁, hd₁, h₁⟩ := x.2
    obtain ⟨n₂, d₂, hd₂, h₂⟩ := y.2
    have hd₁0 : algebraMap P K d₁ ≠ 0 := by
      intro h; apply hd₁
      rw [halg_inj (h.trans (map_zero _).symm)]; exact dvd_zero p
    have hd₂0 : algebraMap P K d₂ ≠ 0 := by
      intro h; apply hd₂
      rw [halg_inj (h.trans (map_zero _).symm)]; exact dvd_zero p
    have heqK : algebraMap P K p = (algebraMap P K n₁ / algebraMap P K d₁) *
        (algebraMap P K n₂ / algebraMap P K d₂) := by
      have := congrArg Subtype.val hxy
      simpa only [ϖ, Subring.coe_mul, ← h₁, ← h₂] using this
    have heqP : p * (d₁ * d₂) = n₁ * n₂ := by
      apply halg_inj
      rw [map_mul, map_mul, map_mul]
      rw [div_mul_div_comm] at heqK
      have := congrArg (· * (algebraMap P K d₁ * algebraMap P K d₂)) heqK
      rwa [div_mul_cancel₀ _ (mul_ne_zero hd₁0 hd₂0)] at this
    have hdvd : p ∣ n₁ * n₂ := ⟨d₁ * d₂, heqP.symm⟩
    rcases hp.dvd_or_dvd hdvd with ⟨m₁, hm₁⟩ | ⟨m₂, hm₂⟩
    · right
      have hnot : ¬ p ∣ n₂ := by
        intro ⟨m₂, hm₂⟩
        have : p * (d₁ * d₂) = p * (m₁ * (p * m₂)) := by rw [heqP, hm₁, hm₂]; ring
        have h2 : d₁ * d₂ = m₁ * (p * m₂) := mul_left_cancel₀ hp.ne_zero this
        exact (hp.dvd_or_dvd ⟨m₁ * m₂, by rw [h2]; ring⟩).elim hd₁ hd₂
      have hyinv : (algebraMap P K d₂ / algebraMap P K n₂) ∈ locSubring p hp := ⟨d₂, n₂, hnot, rfl⟩
      have hn₂0 : algebraMap P K n₂ ≠ 0 := by
        intro h; apply hnot
        rw [halg_inj (h.trans (map_zero _).symm)]; exact dvd_zero p
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hyinv⟩, ?_⟩
      apply Subtype.ext
      change (y : K) * (algebraMap P K d₂ / algebraMap P K n₂) = 1
      rw [← h₂, div_mul_div_comm, mul_comm (algebraMap P K n₂), div_self (mul_ne_zero hd₂0 hn₂0)]
    · left
      have hnot : ¬ p ∣ n₁ := by
        intro ⟨m₁, hm₁⟩
        have : p * (d₁ * d₂) = p * ((p * m₁) * m₂) := by rw [heqP, hm₁, hm₂]; ring
        have h2 : d₁ * d₂ = (p * m₁) * m₂ := mul_left_cancel₀ hp.ne_zero this
        exact (hp.dvd_or_dvd ⟨m₁ * m₂, by rw [h2]; ring⟩).elim hd₁ hd₂
      have hxinv : (algebraMap P K d₁ / algebraMap P K n₁) ∈ locSubring p hp := ⟨d₁, n₁, hnot, rfl⟩
      have hn₁0 : algebraMap P K n₁ ≠ 0 := by
        intro h; apply hnot
        rw [halg_inj (h.trans (map_zero _).symm)]; exact dvd_zero p
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hxinv⟩, ?_⟩
      apply Subtype.ext
      change (x : K) * (algebraMap P K d₁ / algebraMap P K n₁) = 1
      rw [← h₁, div_mul_div_comm, mul_comm (algebraMap P K n₁), div_self (mul_ne_zero hd₁0 hn₁0)]
  refine ⟨ϖ, hϖ_irr, ?_⟩
  intro x hx0
  obtain ⟨n, d, hd, hnd⟩ := x.2
  have hn0 : n ≠ 0 := by
    intro h0
    apply hx0
    apply Subtype.ext
    rw [← hnd, h0, map_zero, zero_div]; rfl
  obtain ⟨k, m, hnm, hnm_eq⟩ := exists_pow_mul_not_dvd hp n hn0
  have hd0 : algebraMap P K d ≠ 0 := by
    intro h; apply hd
    rw [halg_inj (h.trans (map_zero _).symm)]; exact dvd_zero p
  have hm0 : algebraMap P K m ≠ 0 := by
    intro h; apply hnm
    rw [halg_inj (h.trans (map_zero _).symm)]; exact dvd_zero p
  let uVal : locSubring p hp := ⟨algebraMap P K m / algebraMap P K d, ⟨m, d, hd, rfl⟩⟩
  let uInv : locSubring p hp := ⟨algebraMap P K d / algebraMap P K m, ⟨d, m, hnm, rfl⟩⟩
  have hu_mul : uVal * uInv = 1 := by
    apply Subtype.ext
    change (algebraMap P K m / algebraMap P K d) * (algebraMap P K d / algebraMap P K m) = 1
    rw [div_mul_div_comm, mul_comm (algebraMap P K m), div_self (mul_ne_zero hd0 hm0)]
  have hu_inv : uInv * uVal = 1 := mul_comm uVal uInv ▸ hu_mul
  let u : (locSubring p hp)ˣ := ⟨uVal, uInv, hu_mul, hu_inv⟩
  refine ⟨k, u, ?_⟩
  apply Subtype.ext
  change (algebraMap P K p) ^ k * (algebraMap P K m / algebraMap P K d) = (x : K)
  rw [← hnd, hnm_eq, map_mul, map_pow, mul_div_assoc]

private def locAwaySubring (a : P) (ha : a ≠ 0) : Subring (FractionRing P) where
  carrier := { x | ∃ n : P, ∃ k : ℕ, algebraMap P (FractionRing P) n / (algebraMap P (FractionRing P) a) ^ k = x }
  mul_mem' := by
    rintro _ _ ⟨n₁, k₁, rfl⟩ ⟨n₂, k₂, rfl⟩
    refine ⟨n₁ * n₂, k₁ + k₂, ?_⟩
    rw [map_mul, pow_add, div_mul_div_comm]
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n₁, k₁, rfl⟩ ⟨n₂, k₂, rfl⟩
    have ha0 : algebraMap P (FractionRing P) a ≠ 0 := by
      intro h; exact ha (IsFractionRing.injective P (FractionRing P) (h.trans (map_zero _).symm))
    refine ⟨n₁ * a ^ k₂ + n₂ * a ^ k₁, k₁ + k₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, pow_add,
      div_add_div _ _ (pow_ne_zero k₁ ha0) (pow_ne_zero k₂ ha0)]; ring
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨n, k, rfl⟩
    exact ⟨-n, k, by rw [map_neg, neg_div]⟩

private lemma mem_locAwaySubring_iff (a : P) (ha : Prime a) (x : FractionRing P) :
    x ∈ locAwaySubring a ha.ne_zero ↔
      ∀ p : P, (hp : Prime p) → ¬ p ∣ a → x ∈ locSubring p hp := by
  let K := FractionRing P
  have halg_inj : Function.Injective (algebraMap P K) := IsFractionRing.injective P K
  constructor
  · rintro ⟨n, k, rfl⟩ p hp hpa
    refine ⟨n, a ^ k, fun h => hpa (hp.dvd_of_dvd_pow h), ?_⟩
    rw [map_pow]
  · intro hall
    obtain ⟨n, d, hd0, rfl⟩ := IsFractionRing.div_surjective (A := P) x
    have hd_ne0 : (d : P) ≠ 0 := nonZeroDivisors.ne_zero hd0
    suffices ∀ (d : P), d ≠ 0 → ∀ (n : P),
        (∀ p : P, (hp : Prime p) → ¬ p ∣ a →
          algebraMap P K n / algebraMap P K d ∈ locSubring p hp) →
        algebraMap P K n / algebraMap P K d ∈ locAwaySubring a ha.ne_zero by
      exact this d hd_ne0 n hall
    intro d
    induction d using WfDvdMonoid.induction_on_irreducible with
    | zero => intro h; exact absurd rfl h
    | unit u hu =>
      intro _ n _
      obtain ⟨u', rfl⟩ := hu
      refine ⟨n * ((u'⁻¹ : Pˣ) : P), 0, ?_⟩
      simp only [pow_zero, div_one, map_mul]
      have hu1 : algebraMap P K (u' : P) * algebraMap P K ((u'⁻¹ : Pˣ) : P) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hu0 : algebraMap P K (u' : P) ≠ 0 := by
        intro h; exact u'.ne_zero (halg_inj (h.trans (map_zero _).symm))
      apply mul_right_cancel₀ hu0
      rw [div_mul_cancel₀ _ hu0, mul_assoc, mul_comm (algebraMap P K ((u'⁻¹ : Pˣ) : P)), hu1, mul_one]
    | mul d' q hd' hqirr ih =>
      intro hqd' n h_all
      have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqirr
      by_cases hqa : q ∣ a
      · obtain ⟨u, hu⟩ := hqa
        have hu_unit : IsUnit u := by
          rcases ha.irreducible.isUnit_or_isUnit hu with hqu | huu
          · exact absurd hqu hqp.not_unit
          · exact huu
        obtain ⟨u', hu'⟩ := hu_unit
        have hq_eq : q * (u' : P) = a := by rw [hu', hu]
        have h_all' : ∀ p : P, (hp : Prime p) → ¬ p ∣ a →
            algebraMap P K (n * (u' : P)) / algebraMap P K d' ∈ locSubring p hp := by
          intro p hp hpa
          have h1 := h_all p hp hpa
          have ha_mem : algebraMap P K a ∈ locSubring p hp :=
            ⟨a, 1, fun h => hp.not_unit (isUnit_of_dvd_one h), by rw [map_one, div_one]⟩
          have hmul := (locSubring p hp).mul_mem h1 ha_mem
          have hq0 : algebraMap P K q ≠ 0 := by
            intro h; exact hqp.ne_zero (halg_inj (h.trans (map_zero _).symm))
          have hd'0 : algebraMap P K d' ≠ 0 := by
            intro h; exact hd' (halg_inj (h.trans (map_zero _).symm))
          have heq : algebraMap P K n / algebraMap P K (q * d') * algebraMap P K a =
              algebraMap P K (n * (u' : P)) / algebraMap P K d' := by
            rw [← hq_eq, map_mul, map_mul, map_mul, div_mul_eq_mul_div]
            rw [show algebraMap P K n * (algebraMap P K q * algebraMap P K (u' : P)) =
                algebraMap P K q * (algebraMap P K n * algebraMap P K (u' : P)) by ring]
            exact mul_div_mul_left _ _ hq0
          rwa [heq] at hmul
        obtain ⟨m, k, hmk⟩ := ih hd' (n * (u' : P)) h_all'
        refine ⟨m, k + 1, ?_⟩
        have hq0 : algebraMap P K q ≠ 0 := by
          intro h; exact hqp.ne_zero (halg_inj (h.trans (map_zero _).symm))
        have hd'0 : algebraMap P K d' ≠ 0 := by
          intro h; exact hd' (halg_inj (h.trans (map_zero _).symm))
        have hu'0 : algebraMap P K (u' : P) ≠ 0 := by
          intro h; exact u'.ne_zero (halg_inj (h.trans (map_zero _).symm))
        rw [pow_succ, ← div_div, hmk, map_mul, map_mul]
        have hq_eq' : algebraMap P K q * algebraMap P K (u' : P) = algebraMap P K a := by
          rw [← map_mul, hq_eq]
        rw [← hq_eq']
        field_simp [hq0, hd'0, hu'0]
      · obtain ⟨n₁, d₁, hqd₁, hnd₁⟩ := h_all q hqp hqa
        have hd₁0 : algebraMap P K d₁ ≠ 0 := by
          intro h; apply hqd₁
          rw [halg_inj (h.trans (map_zero _).symm)]; exact dvd_zero q
        have hqd'0 : algebraMap P K (q * d') ≠ 0 := by
          intro h; exact hqd' (halg_inj (h.trans (map_zero _).symm))
        have hcross : n * d₁ = q * d' * n₁ := by
          apply halg_inj
          rw [map_mul, map_mul, map_mul]
          have h1 := (div_eq_div_iff hd₁0 hqd'0).mp hnd₁
          rw [map_mul] at h1
          linear_combination -h1
        have hqn : q ∣ n := (hqp.dvd_or_dvd ⟨d' * n₁, by rw [hcross]; ring⟩).resolve_right hqd₁
        obtain ⟨n', rfl⟩ := hqn
        have hq0 : algebraMap P K q ≠ 0 := by
          intro h; exact hqp.ne_zero (halg_inj (h.trans (map_zero _).symm))
        have hsimp : algebraMap P K (q * n') / algebraMap P K (q * d') =
            algebraMap P K n' / algebraMap P K d' := by
          rw [map_mul, map_mul, mul_div_mul_left _ _ hq0]
        rw [hsimp]
        exact ih hd' n' (fun p hp hpa => hsimp ▸ h_all p hp hpa)

end UFDLoc

/-! ### Part 3: Concrete counterexample `A = R₁ ⊓ R₂ ⊆ K` -/

private abbrev Var := Fin 3 ⊕ ℕ
private abbrev P := MvPolynomial Var ℚ
private abbrev K := FractionRing P

private noncomputable def pa : P := MvPolynomial.X (Sum.inl 0)
private noncomputable def pb : P := MvPolynomial.X (Sum.inl 1)
private noncomputable def pc : P := MvPolynomial.X (Sum.inl 2)
private noncomputable def pz (n : ℕ) : P := MvPolynomial.X (Sum.inr n)

private noncomputable def ka : K := algebraMap P K pa
private noncomputable def kb : K := algebraMap P K pb
private noncomputable def kc : K := algebraMap P K pc
private noncomputable def kz (n : ℕ) : K := algebraMap P K (pz n)

private lemma prime_X (i : Var) : Prime (MvPolynomial.X i : P) := by
  let ev0 : P →+* P := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun v => if v = i then 0 else MvPolynomial.X v)
  have hev0_X : ∀ v : Var, ev0 (MvPolynomial.X v) = if v = i then 0 else MvPolynomial.X v :=
    fun v => MvPolynomial.eval₂Hom_X' _ _ v
  have hdvd_iff : ∀ f : P, MvPolynomial.X i ∣ f ↔ ev0 f = 0 := by
    intro f
    constructor
    · rintro ⟨g, rfl⟩
      rw [map_mul, hev0_X, if_pos rfl, zero_mul]
    · intro h0
      have hsupp : ∀ m ∈ f.support, 1 ≤ m i := by
        intro m hm
        by_contra hlt
        have hmi : m i = 0 := by omega
        have hcoeff : MvPolynomial.coeff m (ev0 f) = MvPolynomial.coeff m f := by
          classical
          conv_lhs => rw [MvPolynomial.as_sum f, map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single m]
          · simp only [ev0, MvPolynomial.eval₂Hom_monomial, MvPolynomial.coeff_C_mul]
            have hprod : (m.prod fun v e => (if v = i then (0 : P) else MvPolynomial.X v) ^ e) =
                MvPolynomial.monomial m 1 := by
              rw [MvPolynomial.monomial_eq, map_one, one_mul]
              refine Finsupp.prod_congr (fun v hv => ?_)
              have hvi : v ≠ i := by
                intro heq; subst heq
                exact (Finsupp.mem_support_iff.mp hv) hmi
              rw [if_neg hvi]
            rw [hprod, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
          · intro b hb hbm
            simp only [ev0, MvPolynomial.eval₂Hom_monomial]
            by_cases hbi : b i = 0
            · have hprod : (b.prod fun v e => (if v = i then (0 : P) else MvPolynomial.X v) ^ e) =
                  MvPolynomial.monomial b 1 := by
                rw [MvPolynomial.monomial_eq, map_one, one_mul]
                refine Finsupp.prod_congr (fun v hv => ?_)
                have hvi : v ≠ i := by
                  intro heq; subst heq
                  exact (Finsupp.mem_support_iff.mp hv) hbi
                rw [if_neg hvi]
              rw [hprod, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, if_neg hbm, mul_zero]
            · have hprod0 : (b.prod fun v e => (if v = i then (0 : P) else MvPolynomial.X v) ^ e) = 0 := by
                rw [Finsupp.prod]; apply Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.mpr hbi); rw [if_pos rfl, zero_pow hbi]
              rw [hprod0, mul_zero, MvPolynomial.coeff_zero]
          · intro hm'; exact absurd hm hm'
        rw [h0, MvPolynomial.coeff_zero] at hcoeff
        exact (MvPolynomial.mem_support_iff.mp hm) hcoeff.symm
      refine ⟨∑ m ∈ f.support, MvPolynomial.monomial (m - Finsupp.single i 1) (MvPolynomial.coeff m f), ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [MvPolynomial.as_sum f]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      refine congrArg (fun s => MvPolynomial.monomial s (MvPolynomial.coeff m f)) ?_
      ext v
      simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply]
      by_cases hvi : i = v
      · subst hvi; simp only [↓reduceIte]; have := hsupp m hm; omega
      · rw [if_neg hvi]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h0
    simp at this
  · intro hu
    obtain ⟨u, hu_eq⟩ := hu
    have hmul : (MvPolynomial.X i : P) * ((u⁻¹ : Pˣ) : P) = 1 := by rw [← hu_eq]; exact u.mul_inv
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) hmul
    simp at this
  · intro f g hfg
    rw [hdvd_iff, map_mul, mul_eq_zero] at hfg
    exact hfg.imp (hdvd_iff f).mpr (hdvd_iff g).mpr

private lemma pa_prime : Prime pa := prime_X (Sum.inl 0)
private lemma pb_prime : Prime pb := prime_X (Sum.inl 1)

private lemma ka_ne_zero : ka ≠ 0 := by
  intro h; exact pa_prime.ne_zero (IsFractionRing.injective P K (h.trans (map_zero _).symm))

private lemma kb_ne_zero : kb ≠ 0 := by
  intro h; exact pb_prime.ne_zero (IsFractionRing.injective P K (h.trans (map_zero _).symm))

private lemma kc_ne_zero : kc ≠ 0 := by
  intro h; exact (prime_X (Sum.inl 2)).ne_zero
    (IsFractionRing.injective P K (h.trans (map_zero _).symm))

/-! ### Part 4: Field automorphism `Φ : K ≃+* K` -/

private noncomputable abbrev L_ab := Localization.Away (pa * pb)

private noncomputable def iL : P →+* L_ab := algebraMap P L_ab

private lemma isUnit_iL_pa : IsUnit (iL pa) := by
  have h : IsUnit (iL (pa * pb)) := IsLocalization.Away.algebraMap_isUnit (pa * pb)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private lemma isUnit_iL_pb : IsUnit (iL pb) := by
  have h : IsUnit (iL (pa * pb)) := IsLocalization.Away.algebraMap_isUnit (pa * pb)
  rw [map_mul] at h
  exact isUnit_of_mul_isUnit_right h

private noncomputable def u_pa : L_abˣ := isUnit_iL_pa.unit
private noncomputable def u_pb : L_abˣ := isUnit_iL_pb.unit

private noncomputable def phiP : P →+* L_ab :=
  MvPolynomial.eval₂Hom (iL.comp MvPolynomial.C) (fun v =>
    match v with
    | Sum.inl ⟨0, _⟩ => iL pa
    | Sum.inl ⟨1, _⟩ => iL pb
    | Sum.inl ⟨2, _⟩ => iL pc
    | Sum.inr n => iL pc * ((u_pb⁻¹ : L_abˣ) : L_ab) ^ (n + 1) - (iL pa) ^ (n + 1) * iL (pz n))

private noncomputable def psiP : P →+* L_ab :=
  MvPolynomial.eval₂Hom (iL.comp MvPolynomial.C) (fun v =>
    match v with
    | Sum.inl ⟨0, _⟩ => iL pa
    | Sum.inl ⟨1, _⟩ => iL pb
    | Sum.inl ⟨2, _⟩ => iL pc
    | Sum.inr n => (iL pc * ((u_pb⁻¹ : L_abˣ) : L_ab) ^ (n + 1) - iL (pz n)) * ((u_pa⁻¹ : L_abˣ) : L_ab) ^ (n + 1))

private noncomputable def phiL : L_ab →+* L_ab :=
  IsLocalization.Away.lift (pa * pb) (g := phiP) (by
    rw [map_mul]
    have h1 : phiP pa = iL pa := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 0)
    have h2 : phiP pb = iL pb := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 1)
    rw [h1, h2, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (pa * pb))

private noncomputable def psiL : L_ab →+* L_ab :=
  IsLocalization.Away.lift (pa * pb) (g := psiP) (by
    rw [map_mul]
    have h1 : psiP pa = iL pa := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 0)
    have h2 : psiP pb = iL pb := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 1)
    rw [h1, h2, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (pa * pb))

private lemma phiL_comp_iL : phiL.comp iL = phiP :=
  IsLocalization.Away.lift_comp (pa * pb) _

private lemma psiL_comp_iL : psiL.comp iL = psiP :=
  IsLocalization.Away.lift_comp (pa * pb) _

private lemma phiL_u_pa_inv : phiL ((u_pa⁻¹ : L_abˣ) : L_ab) = ((u_pa⁻¹ : L_abˣ) : L_ab) := by
  have hpa : phiL (iL pa) = iL pa := by
    change (phiL.comp iL) pa = iL pa
    rw [phiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 0)
  have hmul : iL pa * phiL ((u_pa⁻¹ : L_abˣ) : L_ab) = 1 := by
    rw [← hpa, ← map_mul]
    have : iL pa * ((u_pa⁻¹ : L_abˣ) : L_ab) = 1 := by
      change (u_pa : L_ab) * ((u_pa⁻¹ : L_abˣ) : L_ab) = 1; exact Units.mul_inv u_pa
    rw [this, map_one]
  have hmul2 : iL pa * ((u_pa⁻¹ : L_abˣ) : L_ab) = 1 := by
    change (u_pa : L_ab) * ((u_pa⁻¹ : L_abˣ) : L_ab) = 1; exact Units.mul_inv u_pa
  calc phiL ((u_pa⁻¹ : L_abˣ) : L_ab) = 1 * phiL ((u_pa⁻¹ : L_abˣ) : L_ab) := (one_mul _).symm
    _ = (((u_pa⁻¹ : L_abˣ) : L_ab) * iL pa) * phiL ((u_pa⁻¹ : L_abˣ) : L_ab) := by
        rw [mul_comm ((u_pa⁻¹ : L_abˣ) : L_ab), hmul2]
    _ = ((u_pa⁻¹ : L_abˣ) : L_ab) * (iL pa * phiL ((u_pa⁻¹ : L_abˣ) : L_ab)) := mul_assoc _ _ _
    _ = ((u_pa⁻¹ : L_abˣ) : L_ab) := by rw [hmul, mul_one]

private lemma phiL_u_pb_inv : phiL ((u_pb⁻¹ : L_abˣ) : L_ab) = ((u_pb⁻¹ : L_abˣ) : L_ab) := by
  have hpb : phiL (iL pb) = iL pb := by
    change (phiL.comp iL) pb = iL pb
    rw [phiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 1)
  have hmul : iL pb * phiL ((u_pb⁻¹ : L_abˣ) : L_ab) = 1 := by
    rw [← hpb, ← map_mul]
    have : iL pb * ((u_pb⁻¹ : L_abˣ) : L_ab) = 1 := by
      change (u_pb : L_ab) * ((u_pb⁻¹ : L_abˣ) : L_ab) = 1; exact Units.mul_inv u_pb
    rw [this, map_one]
  have hmul2 : iL pb * ((u_pb⁻¹ : L_abˣ) : L_ab) = 1 := by
    change (u_pb : L_ab) * ((u_pb⁻¹ : L_abˣ) : L_ab) = 1; exact Units.mul_inv u_pb
  calc phiL ((u_pb⁻¹ : L_abˣ) : L_ab) = 1 * phiL ((u_pb⁻¹ : L_abˣ) : L_ab) := (one_mul _).symm
    _ = (((u_pb⁻¹ : L_abˣ) : L_ab) * iL pb) * phiL ((u_pb⁻¹ : L_abˣ) : L_ab) := by
        rw [mul_comm ((u_pb⁻¹ : L_abˣ) : L_ab), hmul2]
    _ = ((u_pb⁻¹ : L_abˣ) : L_ab) * (iL pb * phiL ((u_pb⁻¹ : L_abˣ) : L_ab)) := mul_assoc _ _ _
    _ = ((u_pb⁻¹ : L_abˣ) : L_ab) := by rw [hmul, mul_one]

private lemma psiL_u_pb_inv : psiL ((u_pb⁻¹ : L_abˣ) : L_ab) = ((u_pb⁻¹ : L_abˣ) : L_ab) := by
  have hpb : psiL (iL pb) = iL pb := by
    change (psiL.comp iL) pb = iL pb
    rw [psiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 1)
  have hmul : iL pb * psiL ((u_pb⁻¹ : L_abˣ) : L_ab) = 1 := by
    rw [← hpb, ← map_mul]
    have : iL pb * ((u_pb⁻¹ : L_abˣ) : L_ab) = 1 := by
      change (u_pb : L_ab) * ((u_pb⁻¹ : L_abˣ) : L_ab) = 1; exact Units.mul_inv u_pb
    rw [this, map_one]
  have hmul2 : iL pb * ((u_pb⁻¹ : L_abˣ) : L_ab) = 1 := by
    change (u_pb : L_ab) * ((u_pb⁻¹ : L_abˣ) : L_ab) = 1; exact Units.mul_inv u_pb
  calc psiL ((u_pb⁻¹ : L_abˣ) : L_ab) = 1 * psiL ((u_pb⁻¹ : L_abˣ) : L_ab) := (one_mul _).symm
    _ = (((u_pb⁻¹ : L_abˣ) : L_ab) * iL pb) * psiL ((u_pb⁻¹ : L_abˣ) : L_ab) := by
        rw [mul_comm ((u_pb⁻¹ : L_abˣ) : L_ab), hmul2]
    _ = ((u_pb⁻¹ : L_abˣ) : L_ab) * (iL pb * psiL ((u_pb⁻¹ : L_abˣ) : L_ab)) := mul_assoc _ _ _
    _ = ((u_pb⁻¹ : L_abˣ) : L_ab) := by rw [hmul, mul_one]

private lemma phiL_comp_psiL : phiL.comp psiL = RingHom.id L_ab := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (pa * pb))
  change (phiL.comp (psiL.comp iL)) = (RingHom.id L_ab).comp iL
  rw [psiL_comp_iL, RingHom.id_comp]
  apply MvPolynomial.ringHom_ext
  · intro q
    simp only [RingHom.comp_apply, psiP, MvPolynomial.eval₂Hom_C]
    change (phiL.comp iL) (MvPolynomial.C q) = iL (MvPolynomial.C q)
    rw [phiL_comp_iL]; exact MvPolynomial.eval₂Hom_C _ _ q
  · intro v
    simp only [RingHom.comp_apply, psiP, MvPolynomial.eval₂Hom_X']
    rcases v with i | n
    · fin_cases i
      · change phiL (iL pa) = iL pa
        rw [← RingHom.comp_apply, phiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 0)
      · change phiL (iL pb) = iL pb
        rw [← RingHom.comp_apply, phiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 1)
      · change phiL (iL pc) = iL pc
        rw [← RingHom.comp_apply, phiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 2)
    · have hpc : phiL (iL pc) = iL pc := by
        rw [← RingHom.comp_apply, phiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 2)
      have hpz : phiL (iL (pz n)) = iL pc * ((u_pb⁻¹ : L_abˣ) : L_ab) ^ (n + 1) - (iL pa) ^ (n + 1) * iL (pz n) := by
        rw [← RingHom.comp_apply, phiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inr n)
      simp only [map_mul, map_sub, map_pow, hpc, hpz, phiL_u_pb_inv, phiL_u_pa_inv]
      have hcancel : (iL pa) ^ (n + 1) * ((u_pa⁻¹ : L_abˣ) : L_ab) ^ (n + 1) = 1 := by
        rw [← mul_pow]
        have : iL pa * ((u_pa⁻¹ : L_abˣ) : L_ab) = 1 := Units.mul_inv u_pa
        rw [this, one_pow]
      calc (iL pc * ((u_pb⁻¹ : L_abˣ) : L_ab) ^ (n + 1) -
            (iL pc * ((u_pb⁻¹ : L_abˣ) : L_ab) ^ (n + 1) - iL pa ^ (n + 1) * iL (pz n))) *
            ((u_pa⁻¹ : L_abˣ) : L_ab) ^ (n + 1)
          = (iL pa ^ (n + 1) * ((u_pa⁻¹ : L_abˣ) : L_ab) ^ (n + 1)) * iL (pz n) := by ring
        _ = iL (pz n) := by rw [hcancel, one_mul]

private lemma psiL_comp_phiL : psiL.comp phiL = RingHom.id L_ab := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (pa * pb))
  change (psiL.comp (phiL.comp iL)) = (RingHom.id L_ab).comp iL
  rw [phiL_comp_iL, RingHom.id_comp]
  apply MvPolynomial.ringHom_ext
  · intro q
    simp only [RingHom.comp_apply, phiP, MvPolynomial.eval₂Hom_C]
    change (psiL.comp iL) (MvPolynomial.C q) = iL (MvPolynomial.C q)
    rw [psiL_comp_iL]; exact MvPolynomial.eval₂Hom_C _ _ q
  · intro v
    simp only [RingHom.comp_apply, phiP, MvPolynomial.eval₂Hom_X']
    rcases v with i | n
    · fin_cases i
      · change psiL (iL pa) = iL pa
        rw [← RingHom.comp_apply, psiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 0)
      · change psiL (iL pb) = iL pb
        rw [← RingHom.comp_apply, psiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 1)
      · change psiL (iL pc) = iL pc
        rw [← RingHom.comp_apply, psiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 2)
    · have hpa : psiL (iL pa) = iL pa := by
        rw [← RingHom.comp_apply, psiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 0)
      have hpc : psiL (iL pc) = iL pc := by
        rw [← RingHom.comp_apply, psiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 2)
      have hpz : psiL (iL (pz n)) = (iL pc * ((u_pb⁻¹ : L_abˣ) : L_ab) ^ (n + 1) - iL (pz n)) * ((u_pa⁻¹ : L_abˣ) : L_ab) ^ (n + 1) := by
        rw [← RingHom.comp_apply, psiL_comp_iL]; exact MvPolynomial.eval₂Hom_X' _ _ (Sum.inr n)
      simp only [map_mul, map_sub, map_pow, hpa, hpc, hpz, psiL_u_pb_inv]
      have hcancel : (iL pa) ^ (n + 1) * ((u_pa⁻¹ : L_abˣ) : L_ab) ^ (n + 1) = 1 := by
        rw [← mul_pow]
        have : iL pa * ((u_pa⁻¹ : L_abˣ) : L_ab) = 1 := Units.mul_inv u_pa
        rw [this, one_pow]
      calc iL pc * ((u_pb⁻¹ : L_abˣ) : L_ab) ^ (n + 1) -
            iL pa ^ (n + 1) * ((iL pc * ((u_pb⁻¹ : L_abˣ) : L_ab) ^ (n + 1) - iL (pz n)) * ((u_pa⁻¹ : L_abˣ) : L_ab) ^ (n + 1))
          = iL pc * ((u_pb⁻¹ : L_abˣ) : L_ab) ^ (n + 1) -
            (iL pa ^ (n + 1) * ((u_pa⁻¹ : L_abˣ) : L_ab) ^ (n + 1)) * (iL pc * ((u_pb⁻¹ : L_abˣ) : L_ab) ^ (n + 1) - iL (pz n)) := by ring
        _ = iL (pz n) := by rw [hcancel, one_mul]; ring

private noncomputable def phiEquivL : L_ab ≃+* L_ab where
  toFun := phiL
  invFun := psiL
  left_inv x := by change (psiL.comp phiL) x = x; rw [psiL_comp_phiL]; rfl
  right_inv x := by change (phiL.comp psiL) x = x; rw [phiL_comp_psiL]; rfl
  map_mul' := phiL.map_mul
  map_add' := phiL.map_add

private noncomputable def L_to_K : L_ab →+* K :=
  IsLocalization.Away.lift (pa * pb) (g := algebraMap P K) (by
    rw [map_mul]
    exact IsUnit.mul (Ne.isUnit ka_ne_zero) (Ne.isUnit kb_ne_zero))

private lemma L_to_K_comp_iL : L_to_K.comp iL = algebraMap P K :=
  IsLocalization.Away.lift_comp (pa * pb) _

private lemma L_to_K_inj : Function.Injective L_to_K := by
  intro x y hxy
  obtain ⟨⟨nx, ⟨_, kx, rfl⟩⟩, hx⟩ := IsLocalization.mk'_surjective (Submonoid.powers (pa * pb)) x
  obtain ⟨⟨ny, ⟨_, ky, rfl⟩⟩, hy⟩ := IsLocalization.mk'_surjective (Submonoid.powers (pa * pb)) y
  dsimp only at hx hy
  rw [← hx, ← hy] at hxy ⊢
  let sx : Submonoid.powers (pa * pb) := ⟨(pa * pb) ^ kx, ⟨kx, rfl⟩⟩
  let sy : Submonoid.powers (pa * pb) := ⟨(pa * pb) ^ ky, ⟨ky, rfl⟩⟩
  have h1 : L_to_K (IsLocalization.mk' L_ab nx sx) =
      algebraMap P K nx / (algebraMap P K (pa * pb)) ^ kx := by
    have hmul := IsLocalization.mk'_spec' L_ab nx sx
    have hmulK := congrArg L_to_K hmul
    rw [map_mul] at hmulK
    change (L_to_K.comp iL) ((pa * pb) ^ kx) * L_to_K (IsLocalization.mk' L_ab nx sx) =
      (L_to_K.comp iL) nx at hmulK
    rw [L_to_K_comp_iL, map_pow] at hmulK
    have hne : (algebraMap P K (pa * pb)) ^ kx ≠ 0 :=
      pow_ne_zero kx (by rw [map_mul]; exact mul_ne_zero ka_ne_zero kb_ne_zero)
    exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hmulK)
  have h2 : L_to_K (IsLocalization.mk' L_ab ny sy) =
      algebraMap P K ny / (algebraMap P K (pa * pb)) ^ ky := by
    have hmul := IsLocalization.mk'_spec' L_ab ny sy
    have hmulK := congrArg L_to_K hmul
    rw [map_mul] at hmulK
    change (L_to_K.comp iL) ((pa * pb) ^ ky) * L_to_K (IsLocalization.mk' L_ab ny sy) =
      (L_to_K.comp iL) ny at hmulK
    rw [L_to_K_comp_iL, map_pow] at hmulK
    have hne : (algebraMap P K (pa * pb)) ^ ky ≠ 0 :=
      pow_ne_zero ky (by rw [map_mul]; exact mul_ne_zero ka_ne_zero kb_ne_zero)
    exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hmulK)
  rw [h1, h2] at hxy
  have hne1 : (algebraMap P K (pa * pb)) ^ kx ≠ 0 :=
    pow_ne_zero kx (by rw [map_mul]; exact mul_ne_zero ka_ne_zero kb_ne_zero)
  have hne2 : (algebraMap P K (pa * pb)) ^ ky ≠ 0 :=
    pow_ne_zero ky (by rw [map_mul]; exact mul_ne_zero ka_ne_zero kb_ne_zero)
  have hcross : (pa * pb) ^ ky * nx = (pa * pb) ^ kx * ny := by
    apply IsFractionRing.injective P K
    rw [map_mul, map_mul, map_pow, map_pow]
    have hd := (div_eq_div_iff hne1 hne2).mp hxy
    linear_combination hd
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg iL hcross

private noncomputable def Φ_hom : K →+* K :=
  IsFractionRing.lift (g := (L_to_K.comp phiL).comp iL) (by
    have hinj1 : Function.Injective iL :=
      Function.Injective.of_comp (f := L_to_K) (by rw [← RingHom.coe_comp, L_to_K_comp_iL]; exact IsFractionRing.injective P K)
    exact L_to_K_inj.comp (phiEquivL.injective.comp hinj1))

private noncomputable def Ψ_hom : K →+* K :=
  IsFractionRing.lift (g := (L_to_K.comp psiL).comp iL) (by
    have hinj1 : Function.Injective iL :=
      Function.Injective.of_comp (f := L_to_K) (by rw [← RingHom.coe_comp, L_to_K_comp_iL]; exact IsFractionRing.injective P K)
    exact L_to_K_inj.comp (phiEquivL.symm.injective.comp hinj1))

private lemma Φ_comp_L_to_K : Φ_hom.comp L_to_K = L_to_K.comp phiL := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (pa * pb))
  apply RingHom.ext; intro x
  change Φ_hom (L_to_K (iL x)) = L_to_K (phiL (iL x))
  have h1 : L_to_K (iL x) = algebraMap P K x := by
    rw [← RingHom.comp_apply, L_to_K_comp_iL]
  rw [h1]
  unfold Φ_hom
  exact IsFractionRing.lift_algebraMap _ x

private lemma Ψ_comp_L_to_K : Ψ_hom.comp L_to_K = L_to_K.comp psiL := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (pa * pb))
  apply RingHom.ext; intro x
  change Ψ_hom (L_to_K (iL x)) = L_to_K (psiL (iL x))
  have h1 : L_to_K (iL x) = algebraMap P K x := by
    rw [← RingHom.comp_apply, L_to_K_comp_iL]
  rw [h1]
  unfold Ψ_hom
  exact IsFractionRing.lift_algebraMap _ x

private lemma Φ_comp_Ψ : Φ_hom.comp Ψ_hom = RingHom.id K := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors P)
  apply RingHom.ext; intro x
  simp only [RingHom.comp_apply, RingHom.id_apply]
  have h1 : algebraMap P K x = L_to_K (iL x) := by rw [← RingHom.comp_apply, L_to_K_comp_iL]
  rw [h1]
  have h2 : Ψ_hom (L_to_K (iL x)) = L_to_K (psiL (iL x)) := by
    rw [← RingHom.comp_apply, Ψ_comp_L_to_K]; rfl
  rw [h2]
  have h3 : Φ_hom (L_to_K (psiL (iL x))) = L_to_K (phiL (psiL (iL x))) := by
    rw [← RingHom.comp_apply, Φ_comp_L_to_K]; rfl
  rw [h3]
  have h4 : phiL (psiL (iL x)) = iL x := by rw [← RingHom.comp_apply, phiL_comp_psiL]; rfl
  rw [h4]

private lemma Ψ_comp_Φ : Ψ_hom.comp Φ_hom = RingHom.id K := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors P)
  apply RingHom.ext; intro x
  simp only [RingHom.comp_apply, RingHom.id_apply]
  have h1 : algebraMap P K x = L_to_K (iL x) := by rw [← RingHom.comp_apply, L_to_K_comp_iL]
  rw [h1]
  have h2 : Φ_hom (L_to_K (iL x)) = L_to_K (phiL (iL x)) := by
    rw [← RingHom.comp_apply, Φ_comp_L_to_K]; rfl
  rw [h2]
  have h3 : Ψ_hom (L_to_K (phiL (iL x))) = L_to_K (psiL (phiL (iL x))) := by
    rw [← RingHom.comp_apply, Ψ_comp_L_to_K]; rfl
  rw [h3]
  have h4 : psiL (phiL (iL x)) = iL x := by rw [← RingHom.comp_apply, psiL_comp_phiL]; rfl
  rw [h4]

private noncomputable def Φ : K ≃+* K where
  toFun := Φ_hom
  invFun := Ψ_hom
  left_inv x := by change (Ψ_hom.comp Φ_hom) x = x; rw [Ψ_comp_Φ]; rfl
  right_inv x := by change (Φ_hom.comp Ψ_hom) x = x; rw [Φ_comp_Ψ]; rfl
  map_mul' := Φ_hom.map_mul
  map_add' := Φ_hom.map_add

private lemma algebraMap_C_eq (q : ℚ) : algebraMap P K (MvPolynomial.C q) = algebraMap ℚ K q := by
  rw [IsScalarTower.algebraMap_apply ℚ P K]; rfl

private lemma Φ_rat (q : ℚ) : Φ (algebraMap ℚ K q) = algebraMap ℚ K q := by
  simp only [eq_ratCast, map_ratCast]

private lemma Φ_ka : Φ ka = ka := by
  change Φ_hom (algebraMap P K pa) = ka
  unfold Φ_hom
  rw [IsFractionRing.lift_algebraMap]
  change L_to_K ((phiL.comp iL) pa) = ka
  rw [phiL_comp_iL]
  have : phiP pa = iL pa := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 0)
  rw [this, ← RingHom.comp_apply, L_to_K_comp_iL]; rfl

private lemma Φ_kb : Φ kb = kb := by
  change Φ_hom (algebraMap P K pb) = kb
  unfold Φ_hom
  rw [IsFractionRing.lift_algebraMap]
  change L_to_K ((phiL.comp iL) pb) = kb
  rw [phiL_comp_iL]
  have : phiP pb = iL pb := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 1)
  rw [this, ← RingHom.comp_apply, L_to_K_comp_iL]; rfl

private lemma Φ_kc : Φ kc = kc := by
  change Φ_hom (algebraMap P K pc) = kc
  unfold Φ_hom
  rw [IsFractionRing.lift_algebraMap]
  change L_to_K ((phiL.comp iL) pc) = kc
  rw [phiL_comp_iL]
  have : phiP pc = iL pc := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 2)
  rw [this, ← RingHom.comp_apply, L_to_K_comp_iL]; rfl

private lemma L_to_K_u_pb_inv : L_to_K ((u_pb⁻¹ : L_abˣ) : L_ab) = kb⁻¹ := by
  have hmul : kb * L_to_K ((u_pb⁻¹ : L_abˣ) : L_ab) = 1 := by
    have h1 : kb = L_to_K (iL pb) := by rw [← RingHom.comp_apply, L_to_K_comp_iL]; rfl
    rw [h1, ← map_mul]
    have : iL pb * ((u_pb⁻¹ : L_abˣ) : L_ab) = 1 := Units.mul_inv u_pb
    rw [this, map_one]
  apply mul_left_cancel₀ kb_ne_zero
  rw [hmul, mul_inv_cancel₀ kb_ne_zero]

private lemma Φ_kz (n : ℕ) : Φ (kz n) = kc / kb ^ (n + 1) - ka ^ (n + 1) * kz n := by
  change Φ_hom (algebraMap P K (pz n)) = _
  unfold Φ_hom
  rw [IsFractionRing.lift_algebraMap]
  change L_to_K ((phiL.comp iL) (pz n)) = _
  rw [phiL_comp_iL]
  have hpz : phiP (pz n) = iL pc * ((u_pb⁻¹ : L_abˣ) : L_ab) ^ (n + 1) - (iL pa) ^ (n + 1) * iL (pz n) :=
    MvPolynomial.eval₂Hom_X' _ _ (Sum.inr n)
  rw [hpz, map_sub, map_mul, map_mul, map_pow, map_pow, L_to_K_u_pb_inv]
  have hc1 : L_to_K (iL pc) = kc := by rw [← RingHom.comp_apply, L_to_K_comp_iL]; rfl
  have ha1 : L_to_K (iL pa) = ka := by rw [← RingHom.comp_apply, L_to_K_comp_iL]; rfl
  have hz1 : L_to_K (iL (pz n)) = kz n := by rw [← RingHom.comp_apply, L_to_K_comp_iL]; rfl
  rw [hc1, ha1, hz1, inv_pow, div_eq_mul_inv]

/-! ### Part 5: The counterexample ring `A = R₁ ⊓ R₂` -/

private noncomputable def R₁ : Subring K := (locAwaySubring pa pa_prime.ne_zero).map Φ.toRingHom
private noncomputable def R₂ : Subring K := locSubring pa pa_prime
private noncomputable def A : Subring K := R₁ ⊓ R₂

private lemma ka_mem_A : ka ∈ A := by
  refine ⟨⟨ka, ⟨pa, 0, by simp [ka]⟩, Φ_ka⟩, ⟨pa, 1, fun h => pa_prime.not_unit (isUnit_of_dvd_one h), by simp [ka]⟩⟩

private lemma kb_mem_A : kb ∈ A := by
  refine ⟨⟨kb, ⟨pb, 0, by simp [kb]⟩, Φ_kb⟩, ⟨pb, 1, fun h => pa_prime.not_unit (isUnit_of_dvd_one h), by simp [kb]⟩⟩

private lemma kc_mem_A : kc ∈ A := by
  refine ⟨⟨kc, ⟨pc, 0, by simp [kc]⟩, Φ_kc⟩, ⟨pc, 1, fun h => pa_prime.not_unit (isUnit_of_dvd_one h), by simp [kc]⟩⟩

private noncomputable def kv (n : ℕ) : K := kc / kb ^ (n + 1) - ka ^ (n + 1) * kz n
private noncomputable def ku (n : ℕ) : K := kb ^ (n + 1) * kz n
private noncomputable def kw (n : ℕ) : K := kz n - ka * kb * kz (n + 1)

private lemma kv_mem_A (n : ℕ) : kv n ∈ A := by
  refine ⟨⟨kz n, ⟨pz n, 0, by simp [kz]⟩, Φ_kz n⟩, ?_⟩
  refine ⟨pc - pa ^ (n + 1) * pz n * pb ^ (n + 1), pb ^ (n + 1), ?_, ?_⟩
  · intro hdvd
    have hpb : pa ∣ pb := pa_prime.dvd_of_dvd_pow hdvd
    obtain ⟨q, hq⟩ := hpb
    have := congrArg (MvPolynomial.eval (fun v => if v = Sum.inl 1 then (1 : ℚ) else 0)) hq
    simp [pa, pb] at this
  · simp only [kv, map_sub, map_mul, map_pow]
    change (kc - ka ^ (n + 1) * kz n * kb ^ (n + 1)) / kb ^ (n + 1) = _
    have hne : kb ^ (n + 1) ≠ 0 := pow_ne_zero _ kb_ne_zero
    field_simp [hne]

private lemma ku_mem_A (n : ℕ) : ku n ∈ A := by
  constructor
  · have h1 : kc - kb ^ (n + 1) * kv n = ka ^ (n + 1) * ku n := by
      simp only [kv, ku]
      have hne : kb ^ (n + 1) ≠ 0 := pow_ne_zero _ kb_ne_zero
      field_simp [hne]; ring
    have hka_inv : ka⁻¹ ∈ R₁ := by
      refine ⟨ka⁻¹, ⟨1, 1, by simp [ka]⟩, ?_⟩
      change Φ ka⁻¹ = ka⁻¹; rw [map_inv₀, Φ_ka]
    have hnum : kc - kb ^ (n + 1) * kv n ∈ R₁ :=
      R₁.sub_mem kc_mem_A.1 (R₁.mul_mem (R₁.pow_mem kb_mem_A.1 _) (kv_mem_A n).1)
    have hprod := R₁.mul_mem hnum (R₁.pow_mem hka_inv (n + 1))
    have hne : ka ^ (n + 1) ≠ 0 := pow_ne_zero _ ka_ne_zero
    have heq : (kc - kb ^ (n + 1) * kv n) * ka⁻¹ ^ (n + 1) = ku n := by
      rw [h1, inv_pow]; field_simp [hne]
    rwa [heq] at hprod
  · exact ⟨pb ^ (n + 1) * pz n, 1, fun h => pa_prime.not_unit (isUnit_of_dvd_one h),
      by simp [ku, kb, kz]⟩

private lemma kw_mem_A (n : ℕ) : kw n ∈ A := by
  constructor
  · have h1 : kb * kv (n + 1) - kv n = ka ^ (n + 1) * kw n := by
      simp only [kv, kw]
      have hne : kb ≠ 0 := kb_ne_zero
      field_simp [hne]; ring
    have hka_inv : ka⁻¹ ∈ R₁ := by
      refine ⟨ka⁻¹, ⟨1, 1, by simp [ka]⟩, ?_⟩
      change Φ ka⁻¹ = ka⁻¹; rw [map_inv₀, Φ_ka]
    have hnum : kb * kv (n + 1) - kv n ∈ R₁ :=
      R₁.sub_mem (R₁.mul_mem kb_mem_A.1 (kv_mem_A (n + 1)).1) (kv_mem_A n).1
    have hprod := R₁.mul_mem hnum (R₁.pow_mem hka_inv (n + 1))
    have hne : ka ^ (n + 1) ≠ 0 := pow_ne_zero _ ka_ne_zero
    have heq : (kb * kv (n + 1) - kv n) * ka⁻¹ ^ (n + 1) = kw n := by
      rw [h1, inv_pow]; field_simp [hne]
    rwa [heq] at hprod
  · exact ⟨pz n - pa * pb * pz (n + 1), 1, fun h => pa_prime.not_unit (isUnit_of_dvd_one h),
      by simp [kw, ka, kb, kz]⟩

private noncomputable def aA : A := ⟨ka, ka_mem_A⟩
private noncomputable def bA : A := ⟨kb, kb_mem_A⟩
private noncomputable def cA : A := ⟨kc, kc_mem_A⟩

private lemma isFractionRing_A_K : IsFractionRing A K := by
  have hP_to_frac : ∀ p : P, ∃ x : A, ∃ y : A, y ≠ 0 ∧ (x : K) / (y : K) = algebraMap P K p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C q =>
      refine ⟨⟨algebraMap ℚ K q, ?_⟩, 1, one_ne_zero, by
        simp only [OneMemClass.coe_one, div_one, algebraMap_C_eq]⟩
      constructor
      · refine ⟨algebraMap ℚ K q, ⟨MvPolynomial.C q, 0, by simp [algebraMap_C_eq]⟩, Φ_rat q⟩
      · exact ⟨MvPolynomial.C q, 1, fun h => pa_prime.not_isUnit (isUnit_of_dvd_one h),
          by simp [algebraMap_C_eq]⟩
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨x₁, y₁, hy₁, h₁⟩ := ih₁
      obtain ⟨x₂, y₂, hy₂, h₂⟩ := ih₂
      have hy₁K : (y₁ : K) ≠ 0 := fun h => hy₁ (Subtype.ext h)
      have hy₂K : (y₂ : K) ≠ 0 := fun h => hy₂ (Subtype.ext h)
      refine ⟨x₁ * y₂ + x₂ * y₁, y₁ * y₂, mul_ne_zero hy₁ hy₂, ?_⟩
      simp only [Subring.coe_add, Subring.coe_mul, map_add, ← h₁, ← h₂]
      rw [div_add_div _ _ hy₁K hy₂K]; ring
    | mul_X p v ih =>
      obtain ⟨x, y, hy, hxy⟩ := ih
      have hyK : (y : K) ≠ 0 := fun h => hy (Subtype.ext h)
      rcases v with i | n
      · fin_cases i
        · refine ⟨x * aA, y, hy, ?_⟩
          rw [map_mul, ← hxy, Subring.coe_mul, mul_div_right_comm]; rfl
        · refine ⟨x * bA, y, hy, ?_⟩
          rw [map_mul, ← hxy, Subring.coe_mul, mul_div_right_comm]; rfl
        · refine ⟨x * cA, y, hy, ?_⟩
          rw [map_mul, ← hxy, Subring.coe_mul, mul_div_right_comm]; rfl
      · have hbn0 : bA ^ (n + 1) ≠ 0 :=
          pow_ne_zero _ (fun h => kb_ne_zero (congrArg Subtype.val h))
        refine ⟨x * ⟨ku n, ku_mem_A n⟩, y * bA ^ (n + 1), mul_ne_zero hy hbn0, ?_⟩
        rw [map_mul, ← hxy]
        simp only [Subring.coe_mul, Subring.coe_pow, bA, ku]
        have hne : kb ^ (n + 1) ≠ 0 := pow_ne_zero _ kb_ne_zero
        field_simp [hyK, hne]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact Ne.isUnit (fun h => nonZeroDivisors.ne_zero hx (Subtype.ext h))
  · intro z
    obtain ⟨n, d, hd0, rfl⟩ := IsFractionRing.div_surjective (A := P) z
    obtain ⟨xn, yn, hyn, hn⟩ := hP_to_frac n
    obtain ⟨xd, yd, hyd, hd⟩ := hP_to_frac d
    have hxd0 : xd ≠ 0 := by
      intro h0
      have hdK : algebraMap P K d = 0 := by rw [← hd, h0]; simp
      exact nonZeroDivisors.ne_zero hd0 (IsFractionRing.injective P K (hdK.trans (map_zero _).symm))
    refine ⟨(xn * yd, ⟨yn * xd, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hyn hxd0)⟩), ?_⟩
    have hynK : (yn : K) ≠ 0 := fun h => hyn (Subtype.ext h)
    have hydK : (yd : K) ≠ 0 := fun h => hyd (Subtype.ext h)
    have hxdK : (xd : K) ≠ 0 := fun h => hxd0 (Subtype.ext h)
    change (algebraMap P K n / algebraMap P K d) * ((yn : K) * (xd : K)) = (xn : K) * (yd : K)
    rw [← hn, ← hd]
    field_simp [hynK, hydK, hxdK]
  · intro x y hxy
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    exact Subtype.ext hxy

private def ringEquivSubringMap {R S : Type*} [CommRing R] [CommRing S] (f : R ≃+* S) (T : Subring R) :
    T ≃+* T.map f.toRingHom where
  toFun x := ⟨f x.1, x.1, x.2, rfl⟩
  invFun y := ⟨f.symm y.1, by obtain ⟨a, ha, hfa⟩ := y.2; rw [← hfa]; change f.symm (f a) ∈ T; rwa [f.symm_apply_apply]⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul f x.1 y.1)
  map_add' x y := Subtype.ext (map_add f x.1 y.1)

private lemma A_isKrull : IsKrullDomain A := by
  have : IsFractionRing A K := isFractionRing_A_K
  let e : K ≃+* FractionRing A := (IsLocalization.algEquiv (nonZeroDivisors A) K (FractionRing A)).toRingEquiv
  have he_alg : ∀ x : A, e (x : K) = algebraMap A (FractionRing A) x := fun x =>
    (IsLocalization.algEquiv (nonZeroDivisors A) K (FractionRing A)).commutes x
  let S_K : Set (Subring K) :=
    insert R₂ { V : Subring K | ∃ (p : P) (hp : Prime p), ¬ p ∣ pa ∧ V = (locSubring p hp).map Φ.toRingHom }
  let S_F : Set (Subring (FractionRing A)) := (fun V : Subring K => V.map e.toRingHom) '' S_K
  refine ⟨inferInstance, S_F, ?_, ?_, ?_⟩
  · rintro _ ⟨V, hV, rfl⟩
    have hV_dvr : IsDiscreteValuationRing V := by
      rcases hV with rfl | ⟨p, hp, _, rfl⟩
      · exact locSubring_dvr pa pa_prime
      · have : IsDiscreteValuationRing (locSubring p hp) := locSubring_dvr p hp
        exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
          (ringEquivSubringMap Φ (locSubring p hp))
    have := hV_dvr
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (ringEquivSubringMap e V)
  · intro y
    let x : K := e.symm y
    have hy : y = e x := (e.apply_symm_apply y).symm
    rw [hy]
    constructor
    · rintro ⟨a, ha⟩ _ ⟨V, hV, rfl⟩
      have hax : (a : K) = x := e.injective (by rw [he_alg, ha])
      rw [← hax]
      refine ⟨(a : K), ?_, rfl⟩
      rcases hV with rfl | ⟨p, hp, hpa, rfl⟩
      · exact a.2.2
      · obtain ⟨z, hz, hzx⟩ := a.2.1
        refine ⟨z, (mem_locAwaySubring_iff pa pa_prime z).mp hz p hp hpa, hzx⟩
    · intro hall
      have hxR₂ : x ∈ R₂ := by
        have hmem := hall (R₂.map e.toRingHom) ⟨R₂, Set.mem_insert _ _, rfl⟩
        obtain ⟨x', hx', hxx'⟩ := hmem
        rwa [← e.injective hxx']
      have hxR₁ : x ∈ R₁ := by
        refine ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
        change Φ.symm x ∈ locAwaySubring pa pa_prime.ne_zero
        rw [mem_locAwaySubring_iff pa pa_prime]
        intro p hp hpa
        let V := (locSubring p hp).map Φ.toRingHom
        have hmem := hall (V.map e.toRingHom) ⟨V, Set.mem_insert_of_mem _ ⟨p, hp, hpa, rfl⟩, rfl⟩
        obtain ⟨x', ⟨z, hz, rfl⟩, hxx'⟩ := hmem
        have hzx : Φ z = x := e.injective hxx'
        have hz_eq : z = Φ.symm x := by rw [← hzx, Φ.symm_apply_apply]
        rwa [← hz_eq]
      exact ⟨⟨x, hxR₁, hxR₂⟩, (he_alg ⟨x, hxR₁, hxR₂⟩).symm⟩
  · intro a ha0
    have haK0 : (a : K) ≠ 0 := fun h => ha0 (Subtype.ext h)
    obtain ⟨z, ⟨n, k, hnk⟩, hza⟩ := a.2.1
    have hn0 : n ≠ 0 := by
      intro h0
      apply haK0
      rw [← hza, ← hnk, h0, map_zero, zero_div, map_zero]
    have hfin_primes : ∀ m : P, m ≠ 0 →
        ({ V : Subring K | ∃ (p : P) (hp : Prime p), p ∣ m ∧ V = (locSubring p hp).map Φ.toRingHom }).Finite := by
      intro m hm0
      induction m using WfDvdMonoid.induction_on_irreducible with
      | zero => exact absurd rfl hm0
      | unit u hu =>
        refine Set.finite_empty.subset ?_
        rintro _ ⟨p, hp, hpu, rfl⟩
        exact absurd (isUnit_of_dvd_unit hpu hu) hp.not_isUnit
      | mul d q hd0 hq_irr ih =>
        have hqp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
        refine ((ih hd0).insert ((locSubring q hqp).map Φ.toRingHom)).subset ?_
        rintro _ ⟨p, hp, hpqd, rfl⟩
        rcases hp.dvd_or_dvd hpqd with ⟨c, hc⟩ | hpd
        · left
          rcases hq_irr.isUnit_or_isUnit hc with hpu | hcu
          · exact absurd hpu hp.not_isUnit
          · have hassoc : Associated p q := ⟨hcu.unit, by rw [hcu.unit_spec]; exact hc.symm⟩
            rw [locSubring_eq_of_associated hp hqp hassoc]
        · right
          exact ⟨p, hp, hpd, rfl⟩
    let finSet : Set (Subring (FractionRing A)) :=
      insert (R₂.map e.toRingHom)
        ((fun V : Subring K => V.map e.toRingHom) ''
          { V : Subring K | ∃ (p : P) (hp : Prime p), p ∣ n ∧ V = (locSubring p hp).map Φ.toRingHom })
    have hfin : finSet.Finite := ((hfin_primes n hn0).image _).insert _
    refine hfin.subset ?_
    rintro _ ⟨⟨V, hV, rfl⟩, hnot⟩
    rcases hV with rfl | ⟨p, hp, hpa, rfl⟩
    · exact Set.mem_insert _ _
    · right
      have hzn : z⁻¹ ∉ locSubring p hp := by
        intro hzinv
        apply hnot
        refine ⟨(a : K)⁻¹, ⟨z⁻¹, hzinv, ?_⟩, ?_⟩
        · rw [map_inv₀, hza]
        · rw [map_inv₀]; change (e (a : K))⁻¹ = _; rw [he_alg]
      have hpn : p ∣ n := by
        by_contra hndvd
        apply hzn
        refine ⟨pa ^ k, n, hndvd, ?_⟩
        rw [← hnk, inv_div, map_pow]
      exact ⟨(locSubring p hp).map Φ.toRingHom, ⟨p, hp, hpn, rfl⟩, rfl⟩

/-! ### Part 6: `Aa` is prime and `b ∉ Aa` -/

private lemma mem_span_aA_iff (x : A) :
    x ∈ Ideal.span ({aA} : Set A) ↔ (x : K) / ka ∈ R₂ := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    have : ((aA * y : A) : K) / ka = (y : K) := by
      change ka * (y : K) / ka = (y : K)
      exact mul_div_cancel_left₀ _ ka_ne_zero
    rw [this]
    exact y.2.2
  · intro hR₂
    have hka_inv : ka⁻¹ ∈ R₁ := ⟨ka⁻¹, ⟨1, 1, by simp [ka]⟩, by change Φ ka⁻¹ = ka⁻¹; rw [map_inv₀, Φ_ka]⟩
    have hR₁ : (x : K) / ka ∈ R₁ := by
      rw [div_eq_mul_inv]; exact R₁.mul_mem x.2.1 hka_inv
    refine ⟨⟨(x : K) / ka, hR₁, hR₂⟩, ?_⟩
    apply Subtype.ext
    change (x : K) = ka * ((x : K) / ka)
    exact (mul_div_cancel₀ _ ka_ne_zero).symm

private lemma span_aA_isPrime : (Ideal.span ({aA} : Set A)).IsPrime := by
  rw [Ideal.isPrime_iff]
  constructor
  · intro htop
    have h1 : (1 : A) ∈ Ideal.span ({aA} : Set A) := htop.symm ▸ Submodule.mem_top
    rw [mem_span_aA_iff] at h1
    obtain ⟨n, d, hd, hnd⟩ := h1
    have hd0 : algebraMap P K d ≠ 0 := by
      intro h; apply hd
      rw [IsFractionRing.injective P K (h.trans (map_zero _).symm)]; exact dvd_zero pa
    have hcross : d = pa * n := by
      apply IsFractionRing.injective P K
      rw [map_mul]
      change algebraMap P K n / algebraMap P K d = (1 : K) / ka at hnd
      have := (div_eq_div_iff hd0 ka_ne_zero).mp hnd
      rw [one_mul] at this
      rw [mul_comm]; exact this.symm
    exact hd ⟨n, hcross⟩
  · intro x y hxy
    simp only [mem_span_aA_iff] at hxy ⊢
    obtain ⟨nx, dx, hdx, hnx⟩ := x.2.2
    obtain ⟨ny, dy, hdy, hny⟩ := y.2.2
    obtain ⟨nz, dz, hdz, hnz⟩ := hxy
    have hdx0 : algebraMap P K dx ≠ 0 := by
      intro h; apply hdx; rw [IsFractionRing.injective P K (h.trans (map_zero _).symm)]; exact dvd_zero pa
    have hdy0 : algebraMap P K dy ≠ 0 := by
      intro h; apply hdy; rw [IsFractionRing.injective P K (h.trans (map_zero _).symm)]; exact dvd_zero pa
    have hdz0 : algebraMap P K dz ≠ 0 := by
      intro h; apply hdz; rw [IsFractionRing.injective P K (h.trans (map_zero _).symm)]; exact dvd_zero pa
    have hcross : nx * ny * dz = pa * (dx * dy * nz) := by
      apply IsFractionRing.injective P K
      simp only [map_mul]
      have h1 : (algebraMap P K nx / algebraMap P K dx) * (algebraMap P K ny / algebraMap P K dy) / ka =
          algebraMap P K nz / algebraMap P K dz := by
        rw [hnx, hny, hnz]; rfl
      field_simp [hdx0, hdy0, hdz0, ka_ne_zero] at h1
      change algebraMap P K nx * algebraMap P K ny * algebraMap P K dz =
        ka * (algebraMap P K dx * algebraMap P K dy * algebraMap P K nz)
      linear_combination h1
    have hdvd : pa ∣ nx * ny :=
      (pa_prime.dvd_or_dvd ⟨dx * dy * nz, hcross⟩).resolve_right hdz
    rcases pa_prime.dvd_or_dvd hdvd with ⟨mx, hmx⟩ | ⟨my, hmy⟩
    · left
      refine ⟨mx, dx, hdx, ?_⟩
      rw [← hnx, hmx, map_mul]
      change algebraMap P K mx / algebraMap P K dx = ka * algebraMap P K mx / algebraMap P K dx / ka
      field_simp [hdx0, ka_ne_zero]
    · right
      refine ⟨my, dy, hdy, ?_⟩
      rw [← hny, hmy, map_mul]
      change algebraMap P K my / algebraMap P K dy = ka * algebraMap P K my / algebraMap P K dy / ka
      field_simp [hdy0, ka_ne_zero]

private lemma bA_not_mem_span_aA : bA ∉ Ideal.span ({aA} : Set A) := by
  rw [mem_span_aA_iff]
  rintro ⟨n, d, hd, hnd⟩
  have hd0 : algebraMap P K d ≠ 0 := by
    intro h; apply hd; rw [IsFractionRing.injective P K (h.trans (map_zero _).symm)]; exact dvd_zero pa
  have hcross : pb * d = pa * n := by
    apply IsFractionRing.injective P K
    rw [map_mul, map_mul]
    change algebraMap P K n / algebraMap P K d = kb / ka at hnd
    have h1 := (div_eq_div_iff hd0 ka_ne_zero).mp hnd
    change kb * algebraMap P K d = ka * algebraMap P K n
    linear_combination -h1
  have hdvd : pa ∣ pb := (pa_prime.dvd_or_dvd ⟨n, hcross⟩).resolve_right hd
  obtain ⟨q, hq⟩ := hdvd
  have := congrArg (MvPolynomial.eval (fun v => if v = Sum.inl 1 then (1 : ℚ) else 0)) hq
  simp [pa, pb] at this

/-! ### Part 7: `Aa + Ab` is prime via `S[a]` and `ψ : Sa_sub →+* ℚ[z₀, z₁, ...]` -/

private noncomputable def S_sub : Subring K :=
  Subring.closure
    (Set.range (algebraMap ℚ K) ∪ {kb, kc} ∪
      Set.range (fun n : ℕ => kc / kb ^ (n + 1)) ∪ Set.range kz)

private noncomputable def Sa_sub : Subring K :=
  Subring.closure (insert ka (S_sub : Set K))

private lemma S_sub_le_Sa : S_sub ≤ Sa_sub := fun _ hx => Subring.subset_closure (Or.inr hx)
private lemma ka_mem_Sa : ka ∈ Sa_sub := Subring.subset_closure (Or.inl rfl)
private lemma kb_mem_S : kb ∈ S_sub := Subring.subset_closure (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
private lemma kc_mem_S : kc ∈ S_sub := Subring.subset_closure (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
private lemma kcb_mem_S (n : ℕ) : kc / kb ^ (n + 1) ∈ S_sub :=
  Subring.subset_closure (Or.inl (Or.inr ⟨n, rfl⟩))
private lemma kz_mem_S (n : ℕ) : kz n ∈ S_sub := Subring.subset_closure (Or.inr ⟨n, rfl⟩)
private lemma rat_mem_S (q : ℚ) : algebraMap ℚ K q ∈ S_sub :=
  Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨q, rfl⟩)))

private lemma Sa_sub_le_R₂ : Sa_sub ≤ R₂ := by
  have hS : S_sub ≤ R₂ := by
    rw [S_sub, Subring.closure_le]
    rintro x (((⟨q, rfl⟩ | (rfl | rfl)) | ⟨n, rfl⟩) | ⟨n, rfl⟩)
    · exact ⟨MvPolynomial.C q, 1, fun h => pa_prime.not_unit (isUnit_of_dvd_one h),
        by simp [IsScalarTower.algebraMap_apply ℚ P K]⟩
    · exact kb_mem_A.2
    · exact kc_mem_A.2
    · refine ⟨pc, pb ^ (n + 1), ?_, by simp [kc, kb]⟩
      intro hdvd
      have hpb : pa ∣ pb := pa_prime.dvd_of_dvd_pow hdvd
      obtain ⟨q, hq⟩ := hpb
      have := congrArg (MvPolynomial.eval (fun v => if v = Sum.inl 1 then (1 : ℚ) else 0)) hq
      simp [pa, pb] at this
    · exact ⟨pz n, 1, fun h => pa_prime.not_unit (isUnit_of_dvd_one h), by simp [kz]⟩
  rw [Sa_sub, Subring.closure_le]
  rintro x (rfl | hx)
  · exact ka_mem_A.2
  · exact hS hx

private lemma exists_S_add_ka_mul {y : K} (hy : y ∈ Sa_sub) :
    ∃ y₀ ∈ S_sub, ∃ y₁ ∈ Sa_sub, y = y₀ + ka * y₁ := by
  let T : Subring K := {
    carrier := { y | ∃ y₀ ∈ S_sub, ∃ y₁ ∈ Sa_sub, y = y₀ + ka * y₁ }
    zero_mem' := ⟨0, S_sub.zero_mem, 0, Sa_sub.zero_mem, by ring⟩
    one_mem' := ⟨1, S_sub.one_mem, 0, Sa_sub.zero_mem, by ring⟩
    add_mem' := by
      rintro _ _ ⟨a₀, ha₀, a₁, ha₁, rfl⟩ ⟨b₀, hb₀, b₁, hb₁, rfl⟩
      exact ⟨a₀ + b₀, S_sub.add_mem ha₀ hb₀, a₁ + b₁, Sa_sub.add_mem ha₁ hb₁, by ring⟩
    neg_mem' := by
      rintro _ ⟨a₀, ha₀, a₁, ha₁, rfl⟩
      exact ⟨-a₀, S_sub.neg_mem ha₀, -a₁, Sa_sub.neg_mem ha₁, by ring⟩
    mul_mem' := by
      rintro _ _ ⟨a₀, ha₀, a₁, ha₁, rfl⟩ ⟨b₀, hb₀, b₁, hb₁, rfl⟩
      refine ⟨a₀ * b₀, S_sub.mul_mem ha₀ hb₀,
        a₀ * b₁ + a₁ * b₀ + ka * a₁ * b₁,
        Sa_sub.add_mem (Sa_sub.add_mem (Sa_sub.mul_mem (S_sub_le_Sa ha₀) hb₁)
          (Sa_sub.mul_mem ha₁ (S_sub_le_Sa hb₀)))
          (Sa_sub.mul_mem (Sa_sub.mul_mem ka_mem_Sa ha₁) hb₁), by ring⟩
  }
  have hle : Sa_sub ≤ T := by
    rw [Sa_sub, Subring.closure_le]
    rintro x (rfl | hx)
    · exact ⟨0, S_sub.zero_mem, 1, Sa_sub.one_mem, by ring⟩
    · exact ⟨x, hx, 0, Sa_sub.zero_mem, by ring⟩
  exact hle hy

private noncomputable def ev_a0 : P →+* P :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun v => if v = Sum.inl 0 then 0 else MvPolynomial.X v)

private lemma S_sub_eq_div_pb_pow {y : K} (hy : y ∈ S_sub) :
    ∃ p : P, ∃ m : ℕ, ev_a0 p = p ∧ y = algebraMap P K p / kb ^ m := by
  let T : Subring K := {
    carrier := { y | ∃ p : P, ∃ m : ℕ, ev_a0 p = p ∧ y = algebraMap P K p / kb ^ m }
    zero_mem' := ⟨0, 0, map_zero _, by simp⟩
    one_mem' := ⟨1, 0, map_one _, by simp⟩
    add_mem' := by
      rintro _ _ ⟨p₁, m₁, hp₁, rfl⟩ ⟨p₂, m₂, hp₂, rfl⟩
      have hpb_ev : ev_a0 pb = pb := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 1)
      refine ⟨p₁ * pb ^ m₂ + p₂ * pb ^ m₁, m₁ + m₂, ?_, ?_⟩
      · simp only [map_add, map_mul, map_pow, hp₁, hp₂, hpb_ev]
      · simp only [map_add, map_mul, map_pow, pow_add]
        have h1 : kb ^ m₁ ≠ 0 := pow_ne_zero _ kb_ne_zero
        have h2 : kb ^ m₂ ≠ 0 := pow_ne_zero _ kb_ne_zero
        rw [div_add_div _ _ h1 h2]
        change ((algebraMap P K p₁ * kb ^ m₂ + kb ^ m₁ * algebraMap P K p₂) / (kb ^ m₁ * kb ^ m₂)) =
          ((algebraMap P K p₁ * kb ^ m₂ + algebraMap P K p₂ * kb ^ m₁) / (kb ^ m₁ * kb ^ m₂))
        ring
    neg_mem' := by
      rintro _ ⟨p, m, hp, rfl⟩
      exact ⟨-p, m, by rw [map_neg, hp], by rw [map_neg, neg_div]⟩
    mul_mem' := by
      rintro _ _ ⟨p₁, m₁, hp₁, rfl⟩ ⟨p₂, m₂, hp₂, rfl⟩
      refine ⟨p₁ * p₂, m₁ + m₂, by rw [map_mul, hp₁, hp₂], ?_⟩
      rw [map_mul, pow_add, div_mul_div_comm]
  }
  have hle : S_sub ≤ T := by
    rw [S_sub, Subring.closure_le]
    rintro x (((⟨q, rfl⟩ | (rfl | rfl)) | ⟨n, rfl⟩) | ⟨n, rfl⟩)
    · exact ⟨MvPolynomial.C q, 0, MvPolynomial.eval₂Hom_C _ _ q,
        by simp [IsScalarTower.algebraMap_apply ℚ P K]⟩
    · exact ⟨pb, 0, MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 1), by simp [kb]⟩
    · exact ⟨pc, 0, MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 2), by simp [kc]⟩
    · exact ⟨pc, n + 1, MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 2), rfl⟩
    · exact ⟨pz n, 0, MvPolynomial.eval₂Hom_X' _ _ (Sum.inr n), by simp [kz]⟩
  exact hle hy

private lemma div_ka_mem_Sa {y : K} (hy : y ∈ Sa_sub) (hR₂ : y / ka ∈ R₂) : y / ka ∈ Sa_sub := by
  obtain ⟨y₀, hy₀S, y₁, hy₁Sa, rfl⟩ := exists_S_add_ka_mul hy
  have hy₀_div : y₀ / ka ∈ R₂ := by
    have h1 : y₀ / ka = (y₀ + ka * y₁) / ka - y₁ := by field_simp [ka_ne_zero]; ring
    rw [h1]
    exact R₂.sub_mem hR₂ (Sa_sub_le_R₂ hy₁Sa)
  obtain ⟨p, m, hp_ev, hy₀_eq⟩ := S_sub_eq_div_pb_pow hy₀S
  obtain ⟨n, d, hd, hnd⟩ := hy₀_div
  have hd0 : algebraMap P K d ≠ 0 := by
    intro h; apply hd; rw [IsFractionRing.injective P K (h.trans (map_zero _).symm)]; exact dvd_zero pa
  have hbm0 : kb ^ m ≠ 0 := pow_ne_zero _ kb_ne_zero
  have hcross : p * d = pa * pb ^ m * n := by
    apply IsFractionRing.injective P K
    simp only [map_mul, map_pow]
    rw [hy₀_eq, div_div] at hnd
    have h1 := (div_eq_div_iff hd0 (mul_ne_zero hbm0 ka_ne_zero)).mp hnd
    change algebraMap P K p * algebraMap P K d = ka * kb ^ m * algebraMap P K n
    linear_combination -h1
  have hpa_p : pa ∣ p := (pa_prime.dvd_or_dvd ⟨pb ^ m * n, by rw [hcross]; ring⟩).resolve_right hd
  obtain ⟨q, hq⟩ := hpa_p
  have hp0 : p = 0 := by
    rw [← hp_ev, hq, map_mul]
    have : ev_a0 pa = 0 := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 0)
    rw [this, zero_mul]
  have hy₀0 : y₀ = 0 := by rw [hy₀_eq, hp0, map_zero, zero_div]
  rw [hy₀0, zero_add, mul_div_cancel_left₀ _ ka_ne_zero]
  exact hy₁Sa

private lemma A_le_Sa : A ≤ Sa_sub := by
  have hΦp : ∀ p : P, Φ (algebraMap P K p) ∈ Sa_sub := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C q =>
      rw [algebraMap_C_eq, Φ_rat]
      exact S_sub_le_Sa (rat_mem_S q)
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add]; exact Sa_sub.add_mem ih₁ ih₂
    | mul_X p v ih =>
      rw [map_mul, map_mul]
      refine Sa_sub.mul_mem ih ?_
      rcases v with i | n
      · fin_cases i
        · exact Φ_ka.symm ▸ ka_mem_Sa
        · exact Φ_kb.symm ▸ S_sub_le_Sa kb_mem_S
        · exact Φ_kc.symm ▸ S_sub_le_Sa kc_mem_S
      · change Φ (kz n) ∈ Sa_sub
        rw [Φ_kz n]
        exact Sa_sub.sub_mem (S_sub_le_Sa (kcb_mem_S n))
          (Sa_sub.mul_mem (Sa_sub.pow_mem ka_mem_Sa _) (S_sub_le_Sa (kz_mem_S n)))
  intro x hx
  obtain ⟨z, ⟨p, k, hpk⟩, hzx⟩ := hx.1
  have hx_eq : x = Φ (algebraMap P K p) / ka ^ k := by
    rw [← hzx]
    change Φ z = _
    rw [← hpk, map_div₀, map_pow]
    exact congrArg (fun t => Φ (algebraMap P K p) / t ^ k) Φ_ka
  have hstep : ∀ m : ℕ, ∀ w : K, w ∈ Sa_sub → w / ka ^ m ∈ R₂ → w / ka ^ m ∈ Sa_sub := by
    intro m
    induction m with
    | zero => intro w hw _; simpa using hw
    | succ m ih =>
      intro w hw hR₂
      rw [pow_succ, ← div_div] at hR₂ ⊢
      have hmid : w / ka ^ m ∈ R₂ := by
        have h1 : w / ka ^ m = (w / ka ^ m / ka) * ka := (div_mul_cancel₀ _ ka_ne_zero).symm
        rw [h1]
        exact R₂.mul_mem hR₂ ka_mem_A.2
      exact div_ka_mem_Sa (ih w hw hmid) hR₂
  rw [hx_eq]
  exact hstep k _ (hΦp p) (hx_eq ▸ hx.2)

/-! ### Part 8: Ring homomorphisms `ψ : Sa_sub →+* ℚ[z_n]` and `π₀ : Sa_sub →+* ℚ[a, b]` -/

private noncomputable abbrev L_b := Localization.Away pb
private noncomputable def iLb : P →+* L_b := algebraMap P L_b

private noncomputable def Lb_to_K : L_b →+* K :=
  IsLocalization.Away.lift pb (g := algebraMap P K) (Ne.isUnit kb_ne_zero)

private lemma Lb_to_K_comp_iLb : Lb_to_K.comp iLb = algebraMap P K :=
  IsLocalization.Away.lift_comp pb _

private lemma Lb_to_K_inj : Function.Injective Lb_to_K := by
  intro x y hxy
  obtain ⟨⟨nx, ⟨_, kx, rfl⟩⟩, hx⟩ := IsLocalization.mk'_surjective (Submonoid.powers pb) x
  obtain ⟨⟨ny, ⟨_, ky, rfl⟩⟩, hy⟩ := IsLocalization.mk'_surjective (Submonoid.powers pb) y
  dsimp only at hx hy
  rw [← hx, ← hy] at hxy ⊢
  let sx : Submonoid.powers pb := ⟨pb ^ kx, ⟨kx, rfl⟩⟩
  let sy : Submonoid.powers pb := ⟨pb ^ ky, ⟨ky, rfl⟩⟩
  have h1 : Lb_to_K (IsLocalization.mk' L_b nx sx) =
      algebraMap P K nx / kb ^ kx := by
    have hmul := IsLocalization.mk'_spec' L_b nx sx
    have hmulK := congrArg Lb_to_K hmul
    rw [map_mul] at hmulK
    change (Lb_to_K.comp iLb) (pb ^ kx) * Lb_to_K (IsLocalization.mk' L_b nx sx) =
      (Lb_to_K.comp iLb) nx at hmulK
    rw [Lb_to_K_comp_iLb, map_pow] at hmulK
    exact eq_div_of_mul_eq (pow_ne_zero kx kb_ne_zero) (by rw [mul_comm]; exact hmulK)
  have h2 : Lb_to_K (IsLocalization.mk' L_b ny sy) =
      algebraMap P K ny / kb ^ ky := by
    have hmul := IsLocalization.mk'_spec' L_b ny sy
    have hmulK := congrArg Lb_to_K hmul
    rw [map_mul] at hmulK
    change (Lb_to_K.comp iLb) (pb ^ ky) * Lb_to_K (IsLocalization.mk' L_b ny sy) =
      (Lb_to_K.comp iLb) ny at hmulK
    rw [Lb_to_K_comp_iLb, map_pow] at hmulK
    exact eq_div_of_mul_eq (pow_ne_zero ky kb_ne_zero) (by rw [mul_comm]; exact hmulK)
  rw [h1, h2] at hxy
  have hcross : pb ^ ky * nx = pb ^ kx * ny := by
    apply IsFractionRing.injective P K
    rw [map_mul, map_mul, map_pow, map_pow]
    have hd := (div_eq_div_iff (pow_ne_zero kx kb_ne_zero) (pow_ne_zero ky kb_ne_zero)).mp hxy
    change kb ^ ky * algebraMap P K nx = kb ^ kx * algebraMap P K ny
    linear_combination hd
  rw [IsLocalization.mk'_eq_iff_eq]
  exact congrArg iLb hcross

private lemma Sa_sub_le_Lb_range : Sa_sub ≤ Lb_to_K.range := by
  have hkb_inv : kb⁻¹ ∈ Lb_to_K.range := by
    let ub : L_bˣ := (IsLocalization.Away.algebraMap_isUnit pb).unit
    refine ⟨((ub⁻¹ : L_bˣ) : L_b), ?_⟩
    apply mul_left_cancel₀ kb_ne_zero
    have h1 : kb = Lb_to_K (iLb pb) := by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl
    rw [h1, ← map_mul]
    have : iLb pb * ((ub⁻¹ : L_bˣ) : L_b) = 1 := Units.mul_inv ub
    rw [this, map_one, ← h1, mul_inv_cancel₀ kb_ne_zero]
  have hS : S_sub ≤ Lb_to_K.range := by
    rw [S_sub, Subring.closure_le]
    rintro x (((⟨q, rfl⟩ | (rfl | rfl)) | ⟨n, rfl⟩) | ⟨n, rfl⟩)
    · exact ⟨iLb (MvPolynomial.C q), by
        rw [← RingHom.comp_apply, Lb_to_K_comp_iLb, algebraMap_C_eq]⟩
    · exact ⟨iLb pb, by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl⟩
    · exact ⟨iLb pc, by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl⟩
    · dsimp only; rw [div_eq_mul_inv, ← inv_pow]
      exact Lb_to_K.range.mul_mem ⟨iLb pc, by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl⟩
        (Lb_to_K.range.pow_mem hkb_inv (n + 1))
    · exact ⟨iLb (pz n), by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl⟩
  rw [Sa_sub, Subring.closure_le]
  rintro x (rfl | hx)
  · exact ⟨iLb pa, by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl⟩
  · exact hS hx

private noncomputable def ι_z : MvPolynomial ℕ ℚ →+* K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K) kz

private lemma ι_z_mem_S (q : MvPolynomial ℕ ℚ) : ι_z q ∈ S_sub := by
  induction q using MvPolynomial.induction_on with
  | C r => rw [ι_z, MvPolynomial.eval₂Hom_C]; exact rat_mem_S r
  | add q₁ q₂ ih₁ ih₂ => rw [map_add]; exact S_sub.add_mem ih₁ ih₂
  | mul_X q n ih =>
    rw [map_mul, ι_z, MvPolynomial.eval₂Hom_X']
    exact S_sub.mul_mem ih (kz_mem_S n)

private lemma exists_kb_mul_add_ιz {f : K} (hf : f ∈ S_sub) :
    ∃ p ∈ S_sub, ∃ q : MvPolynomial ℕ ℚ, f = kb * p + ι_z q := by
  let T : Subring K := {
    carrier := { f | ∃ p ∈ S_sub, ∃ q : MvPolynomial ℕ ℚ, f = kb * p + ι_z q }
    zero_mem' := ⟨0, S_sub.zero_mem, 0, by simp⟩
    one_mem' := ⟨0, S_sub.zero_mem, 1, by simp⟩
    add_mem' := by
      rintro _ _ ⟨p₁, hp₁, q₁, rfl⟩ ⟨p₂, hp₂, q₂, rfl⟩
      exact ⟨p₁ + p₂, S_sub.add_mem hp₁ hp₂, q₁ + q₂, by rw [map_add]; ring⟩
    neg_mem' := by
      rintro _ ⟨p, hp, q, rfl⟩
      exact ⟨-p, S_sub.neg_mem hp, -q, by rw [map_neg]; ring⟩
    mul_mem' := by
      rintro _ _ ⟨p₁, hp₁, q₁, rfl⟩ ⟨p₂, hp₂, q₂, rfl⟩
      refine ⟨kb * p₁ * p₂ + p₁ * ι_z q₂ + p₂ * ι_z q₁,
        S_sub.add_mem (S_sub.add_mem (S_sub.mul_mem (S_sub.mul_mem kb_mem_S hp₁) hp₂)
          (S_sub.mul_mem hp₁ (ι_z_mem_S q₂)))
          (S_sub.mul_mem hp₂ (ι_z_mem_S q₁)),
        q₁ * q₂, by rw [map_mul]; ring⟩
  }
  have hle : S_sub ≤ T := by
    rw [S_sub, Subring.closure_le]
    rintro x (((⟨r, rfl⟩ | (rfl | rfl)) | ⟨n, rfl⟩) | ⟨n, rfl⟩)
    · exact ⟨0, S_sub.zero_mem, MvPolynomial.C r, by simp [ι_z]⟩
    · exact ⟨1, S_sub.one_mem, 0, by simp⟩
    · refine ⟨kc / kb ^ 1, kcb_mem_S 0, 0, ?_⟩
      simp only [pow_one, map_zero, add_zero]
      exact (mul_div_cancel₀ _ kb_ne_zero).symm
    · refine ⟨kc / kb ^ (n + 2), kcb_mem_S (n + 1), 0, ?_⟩
      simp only [map_zero, add_zero]
      have hne : kb ≠ 0 := kb_ne_zero
      field_simp [hne]; ring
    · exact ⟨0, S_sub.zero_mem, MvPolynomial.X n, by simp [ι_z]⟩
  exact hle hf

private lemma S_sub_lift_to_A {p : K} (hp : p ∈ S_sub) :
    ∃ g ∈ A, ∃ h ∈ Sa_sub, p = g + ka * h := by
  let T : Subring K := {
    carrier := { p | ∃ g ∈ A, ∃ h ∈ Sa_sub, p = g + ka * h }
    zero_mem' := ⟨0, A.zero_mem, 0, Sa_sub.zero_mem, by ring⟩
    one_mem' := ⟨1, A.one_mem, 0, Sa_sub.zero_mem, by ring⟩
    add_mem' := by
      rintro _ _ ⟨g₁, hg₁, h₁, hh₁, rfl⟩ ⟨g₂, hg₂, h₂, hh₂, rfl⟩
      exact ⟨g₁ + g₂, A.add_mem hg₁ hg₂, h₁ + h₂, Sa_sub.add_mem hh₁ hh₂, by ring⟩
    neg_mem' := by
      rintro _ ⟨g, hg, h, hh, rfl⟩
      exact ⟨-g, A.neg_mem hg, -h, Sa_sub.neg_mem hh, by ring⟩
    mul_mem' := by
      rintro _ _ ⟨g₁, hg₁, h₁, hh₁, rfl⟩ ⟨g₂, hg₂, h₂, hh₂, rfl⟩
      refine ⟨g₁ * g₂, A.mul_mem hg₁ hg₂,
        g₁ * h₂ + h₁ * g₂ + ka * h₁ * h₂,
        Sa_sub.add_mem (Sa_sub.add_mem (Sa_sub.mul_mem (A_le_Sa hg₁) hh₂)
          (Sa_sub.mul_mem hh₁ (A_le_Sa hg₂)))
          (Sa_sub.mul_mem (Sa_sub.mul_mem ka_mem_Sa hh₁) hh₂), by ring⟩
  }
  have hle : S_sub ≤ T := by
    rw [S_sub, Subring.closure_le]
    rintro x (((⟨q, rfl⟩ | (rfl | rfl)) | ⟨n, rfl⟩) | ⟨n, rfl⟩)
    · refine ⟨algebraMap ℚ K q, ?_, 0, Sa_sub.zero_mem, by ring⟩
      constructor
      · exact ⟨algebraMap ℚ K q, ⟨MvPolynomial.C q, 0, by simp [algebraMap_C_eq]⟩, Φ_rat q⟩
      · exact ⟨MvPolynomial.C q, 1, fun h => pa_prime.not_isUnit (isUnit_of_dvd_one h),
          by simp [algebraMap_C_eq]⟩
    · exact ⟨kb, kb_mem_A, 0, Sa_sub.zero_mem, by ring⟩
    · exact ⟨kc, kc_mem_A, 0, Sa_sub.zero_mem, by ring⟩
    · refine ⟨kv n, kv_mem_A n, ka ^ n * kz n,
        Sa_sub.mul_mem (Sa_sub.pow_mem ka_mem_Sa n) (S_sub_le_Sa (kz_mem_S n)), ?_⟩
      simp only [kv, pow_succ']; ring
    · refine ⟨kw n, kw_mem_A n, kb * kz (n + 1),
        Sa_sub.mul_mem (S_sub_le_Sa kb_mem_S) (S_sub_le_Sa (kz_mem_S (n + 1))), ?_⟩
      simp only [kw]; ring
  exact hle hp

-- Ring hom `ev_ac0 : L_b →+* MvPolynomial (Option ℕ) ℚ[b⁻¹]` via `L_b →+* L_b` setting `pa, pc ↦ 0`
private noncomputable def ev_ac0_P : P →+* L_b :=
  MvPolynomial.eval₂Hom (iLb.comp MvPolynomial.C) (fun v =>
    match v with
    | Sum.inl ⟨0, _⟩ => 0
    | Sum.inl ⟨1, _⟩ => iLb pb
    | Sum.inl ⟨2, _⟩ => 0
    | Sum.inr n => iLb (pz n))

private noncomputable def ev_ac0_Lb : L_b →+* L_b :=
  IsLocalization.Away.lift pb (g := ev_ac0_P) (by
    have : ev_ac0_P pb = iLb pb := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 1)
    rw [this]
    exact IsLocalization.Away.algebraMap_isUnit pb)

private lemma ev_ac0_Lb_iLb (p : P) : ev_ac0_Lb (iLb p) = ev_ac0_P p :=
  IsLocalization.Away.lift_eq pb _ p

private noncomputable def ι_bz : MvPolynomial (Option ℕ) ℚ →+* L_b :=
  MvPolynomial.eval₂Hom (iLb.comp MvPolynomial.C) (fun o =>
    match o with
    | none => iLb pb
    | some n => iLb (pz n))

private lemma ι_bz_inj : Function.Injective ι_bz := by
  let g : MvPolynomial (Option ℕ) ℚ →+* P :=
    (MvPolynomial.rename (fun o : Option ℕ =>
      match o with
      | none => (Sum.inl 1 : Var)
      | some n => Sum.inr n)).toRingHom
  have hg_inj : Function.Injective g :=
    MvPolynomial.rename_injective _ (fun x y h => by cases x <;> cases y <;> simp_all)
  have hcomp : ι_bz = iLb.comp g := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp [ι_bz, g]
    · intro o; cases o <;> simp [ι_bz, g, pb, pz]
  have hiLb_inj : Function.Injective iLb :=
    Function.Injective.of_comp (f := Lb_to_K) (by rw [← RingHom.coe_comp, Lb_to_K_comp_iLb]; exact IsFractionRing.injective P K)
  rw [hcomp]
  exact hiLb_inj.comp hg_inj

private noncomputable def ev_b0 : MvPolynomial (Option ℕ) ℚ →+* MvPolynomial ℕ ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun o => match o with | none => 0 | some n => MvPolynomial.X n)

private lemma ev_ac0_mem_ι_bz_range (x : Sa_sub) :
    ∃ q : MvPolynomial (Option ℕ) ℚ, ∀ u : L_b, Lb_to_K u = x.1 → ev_ac0_Lb u = ι_bz q := by
  suffices ∀ y ∈ Sa_sub, ∀ u : L_b, Lb_to_K u = y → ev_ac0_Lb u ∈ ι_bz.range by
    obtain ⟨u₀, hu₀⟩ := Sa_sub_le_Lb_range x.2
    obtain ⟨q, hq⟩ := this x.1 x.2 u₀ hu₀
    refine ⟨q, fun u hu => ?_⟩
    have : u = u₀ := Lb_to_K_inj (hu.trans hu₀.symm)
    rw [this, hq]
  let T : Subring K := {
    carrier := { y | ∃ u : L_b, Lb_to_K u = y ∧ ev_ac0_Lb u ∈ ι_bz.range }
    zero_mem' := ⟨0, map_zero _, by rw [map_zero]; exact ι_bz.range.zero_mem⟩
    one_mem' := ⟨1, map_one _, by rw [map_one]; exact ι_bz.range.one_mem⟩
    add_mem' := by
      rintro _ _ ⟨u₁, rfl, h₁⟩ ⟨u₂, rfl, h₂⟩
      exact ⟨u₁ + u₂, map_add _ _ _, by rw [map_add]; exact ι_bz.range.add_mem h₁ h₂⟩
    neg_mem' := by
      rintro _ ⟨u, rfl, h⟩
      exact ⟨-u, map_neg _ _, by rw [map_neg]; exact ι_bz.range.neg_mem h⟩
    mul_mem' := by
      rintro _ _ ⟨u₁, rfl, h₁⟩ ⟨u₂, rfl, h₂⟩
      exact ⟨u₁ * u₂, map_mul _ _ _, by rw [map_mul]; exact ι_bz.range.mul_mem h₁ h₂⟩
  }
  have hS : S_sub ≤ T := by
    rw [S_sub, Subring.closure_le]
    rintro y (((⟨q, rfl⟩ | (rfl | rfl)) | ⟨n, rfl⟩) | ⟨n, rfl⟩)
    · refine ⟨iLb (MvPolynomial.C q),
        by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb, algebraMap_C_eq],
        ⟨MvPolynomial.C q, ?_⟩⟩
      rw [ev_ac0_Lb_iLb]
      simp only [ι_bz, ev_ac0_P, MvPolynomial.eval₂Hom_C]
    · refine ⟨iLb pb, by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl, ⟨MvPolynomial.X none, ?_⟩⟩
      rw [ev_ac0_Lb_iLb]
      simp only [ι_bz, ev_ac0_P, pb, MvPolynomial.eval₂Hom_X']
    · refine ⟨iLb pc, by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl, ⟨0, ?_⟩⟩
      rw [ev_ac0_Lb_iLb]
      simp only [map_zero, ev_ac0_P, pc, MvPolynomial.eval₂Hom_X']
    · let ub : L_bˣ := (IsLocalization.Away.algebraMap_isUnit pb).unit
      refine ⟨iLb pc * ((ub⁻¹ : L_bˣ) : L_b) ^ (n + 1), ?_, ⟨0, ?_⟩⟩
      · dsimp only
        rw [map_mul, map_pow]
        have hc1 : Lb_to_K (iLb pc) = kc := by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl
        have hbi : Lb_to_K ((ub⁻¹ : L_bˣ) : L_b) = kb⁻¹ := by
          apply mul_left_cancel₀ kb_ne_zero
          have h1 : kb = Lb_to_K (iLb pb) := by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl
          rw [h1, ← map_mul]
          have : iLb pb * ((ub⁻¹ : L_bˣ) : L_b) = 1 := Units.mul_inv ub
          rw [this, map_one, ← h1, mul_inv_cancel₀ kb_ne_zero]
        rw [hc1, hbi, inv_pow, div_eq_mul_inv]
      · rw [map_zero, map_mul, ev_ac0_Lb_iLb]
        have : ev_ac0_P pc = 0 := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 2)
        rw [this, zero_mul]
    · refine ⟨iLb (pz n), by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl, ⟨MvPolynomial.X (some n), ?_⟩⟩
      rw [ev_ac0_Lb_iLb]
      simp only [ι_bz, ev_ac0_P, pz, MvPolynomial.eval₂Hom_X']
  have hSa : Sa_sub ≤ T := by
    rw [Sa_sub, Subring.closure_le]
    rintro y (rfl | hy)
    · refine ⟨iLb pa, by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl, ⟨0, ?_⟩⟩
      rw [ev_ac0_Lb_iLb]
      simp only [map_zero, ev_ac0_P, pa, MvPolynomial.eval₂Hom_X']
    · exact hS hy
  intro y hy u hu
  obtain ⟨u', hu', hmem⟩ := hSa hy
  have : u = u' := Lb_to_K_inj (hu.trans hu'.symm)
  rwa [this]

private noncomputable def ψ_Sa : Sa_sub →+* MvPolynomial ℕ ℚ where
  toFun x := ev_b0 (ev_ac0_mem_ι_bz_range x).choose
  map_one' := by
    have h1 := (ev_ac0_mem_ι_bz_range 1).choose_spec 1 (map_one _)
    rw [map_one] at h1
    have hq : (ev_ac0_mem_ι_bz_range 1).choose = 1 := ι_bz_inj (h1.symm.trans (map_one _).symm)
    rw [hq, map_one]
  map_zero' := by
    have h1 := (ev_ac0_mem_ι_bz_range 0).choose_spec 0 (map_zero _)
    rw [map_zero] at h1
    have hq : (ev_ac0_mem_ι_bz_range 0).choose = 0 := ι_bz_inj (h1.symm.trans (map_zero _).symm)
    rw [hq, map_zero]
  map_mul' x y := by
    obtain ⟨ux, hux⟩ := Sa_sub_le_Lb_range x.2
    obtain ⟨uy, huy⟩ := Sa_sub_le_Lb_range y.2
    have hxy := (ev_ac0_mem_ι_bz_range (x * y)).choose_spec (ux * uy) (by rw [map_mul, hux, huy]; rfl)
    rw [map_mul, (ev_ac0_mem_ι_bz_range x).choose_spec ux hux,
      (ev_ac0_mem_ι_bz_range y).choose_spec uy huy, ← map_mul] at hxy
    rw [ι_bz_inj hxy.symm, map_mul]
  map_add' x y := by
    obtain ⟨ux, hux⟩ := Sa_sub_le_Lb_range x.2
    obtain ⟨uy, huy⟩ := Sa_sub_le_Lb_range y.2
    have hxy := (ev_ac0_mem_ι_bz_range (x + y)).choose_spec (ux + uy) (by rw [map_add, hux, huy]; rfl)
    rw [map_add, (ev_ac0_mem_ι_bz_range x).choose_spec ux hux,
      (ev_ac0_mem_ι_bz_range y).choose_spec uy huy, ← map_add] at hxy
    rw [ι_bz_inj hxy.symm, map_add]

private lemma ψ_Sa_ka : ψ_Sa ⟨ka, ka_mem_Sa⟩ = 0 := by
  have h1 := (ev_ac0_mem_ι_bz_range ⟨ka, ka_mem_Sa⟩).choose_spec (iLb pa)
    (by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl)
  rw [ev_ac0_Lb_iLb] at h1
  have h0 : ev_ac0_P pa = 0 := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 0)
  rw [h0] at h1
  have hq : (ev_ac0_mem_ι_bz_range ⟨ka, ka_mem_Sa⟩).choose = 0 :=
    ι_bz_inj (h1.symm.trans (map_zero _).symm)
  change ev_b0 _ = 0
  rw [hq, map_zero]

private lemma ψ_Sa_kb : ψ_Sa ⟨kb, S_sub_le_Sa kb_mem_S⟩ = 0 := by
  have h1 := (ev_ac0_mem_ι_bz_range ⟨kb, S_sub_le_Sa kb_mem_S⟩).choose_spec (iLb pb)
    (by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl)
  rw [ev_ac0_Lb_iLb] at h1
  have hb : ev_ac0_P pb = ι_bz (MvPolynomial.X none) := by
    simp only [ev_ac0_P, ι_bz, pb, MvPolynomial.eval₂Hom_X']
  rw [hb] at h1
  have hq : (ev_ac0_mem_ι_bz_range ⟨kb, S_sub_le_Sa kb_mem_S⟩).choose = MvPolynomial.X none :=
    ι_bz_inj h1.symm
  change ev_b0 _ = 0
  rw [hq]; exact MvPolynomial.eval₂Hom_X' _ _ none

private lemma ψ_Sa_ιz (q : MvPolynomial ℕ ℚ) : ψ_Sa ⟨ι_z q, S_sub_le_Sa (ι_z_mem_S q)⟩ = q := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    have h1 := (ev_ac0_mem_ι_bz_range ⟨ι_z (MvPolynomial.C r), S_sub_le_Sa (ι_z_mem_S (MvPolynomial.C r))⟩).choose_spec
      (iLb (MvPolynomial.C r)) (by
        rw [← RingHom.comp_apply, Lb_to_K_comp_iLb, algebraMap_C_eq]
        exact (MvPolynomial.eval₂Hom_C _ _ r).symm)
    rw [ev_ac0_Lb_iLb] at h1
    have hr : ev_ac0_P (MvPolynomial.C r) = ι_bz (MvPolynomial.C r) := by
      simp only [ev_ac0_P, ι_bz, MvPolynomial.eval₂Hom_C]
    rw [hr] at h1
    have hq := ι_bz_inj h1.symm
    change ev_b0 _ = MvPolynomial.C r
    rw [hq]; exact MvPolynomial.eval₂Hom_C _ _ r
  | add q₁ q₂ ih₁ ih₂ =>
    have h1 : (⟨ι_z (q₁ + q₂), S_sub_le_Sa (ι_z_mem_S (q₁ + q₂))⟩ : Sa_sub) =
        ⟨ι_z q₁, S_sub_le_Sa (ι_z_mem_S q₁)⟩ + ⟨ι_z q₂, S_sub_le_Sa (ι_z_mem_S q₂)⟩ := by
      apply Subtype.ext; exact map_add ι_z q₁ q₂
    rw [h1, map_add, ih₁, ih₂]
  | mul_X q n ih =>
    have h1 : (⟨ι_z (q * MvPolynomial.X n), S_sub_le_Sa (ι_z_mem_S (q * MvPolynomial.X n))⟩ : Sa_sub) =
        ⟨ι_z q, S_sub_le_Sa (ι_z_mem_S q)⟩ * ⟨kz n, S_sub_le_Sa (kz_mem_S n)⟩ := by
      apply Subtype.ext; simp [ι_z]
    rw [h1, map_mul, ih]
    congr 1
    have h2 := (ev_ac0_mem_ι_bz_range ⟨kz n, S_sub_le_Sa (kz_mem_S n)⟩).choose_spec (iLb (pz n))
      (by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl)
    rw [ev_ac0_Lb_iLb] at h2
    have hz : ev_ac0_P (pz n) = ι_bz (MvPolynomial.X (some n)) := by
      simp only [ev_ac0_P, ι_bz, pz, MvPolynomial.eval₂Hom_X']
    rw [hz] at h2
    have hq := ι_bz_inj h2.symm
    change ev_b0 _ = MvPolynomial.X n
    rw [hq]; exact MvPolynomial.eval₂Hom_X' _ _ (some n)

private noncomputable def ψ_A : A →+* MvPolynomial ℕ ℚ :=
  ψ_Sa.comp (Subring.inclusion A_le_Sa)

private lemma span_aA_bA_eq_ker : Ideal.span ({aA, bA} : Set A) = RingHom.ker ψ_A := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · exact ψ_Sa_ka
    · exact ψ_Sa_kb
  · intro f hf
    rw [RingHom.mem_ker] at hf
    obtain ⟨f₀, hf₀S, h₁, hh₁Sa, hf_eq⟩ := exists_S_add_ka_mul (A_le_Sa f.2)
    have hψf₀ : ψ_Sa ⟨f₀, S_sub_le_Sa hf₀S⟩ = 0 := by
      have heq : (Subring.inclusion A_le_Sa f : Sa_sub) =
          ⟨f₀, S_sub_le_Sa hf₀S⟩ + ⟨ka, ka_mem_Sa⟩ * ⟨h₁, hh₁Sa⟩ :=
        Subtype.ext hf_eq
      have := congrArg ψ_Sa heq
      rw [map_add, map_mul, ψ_Sa_ka, zero_mul, add_zero] at this
      exact this.symm.trans hf
    obtain ⟨p, hpS, q, hf₀_eq⟩ := exists_kb_mul_add_ιz hf₀S
    have hq0 : q = 0 := by
      have heq : (⟨f₀, S_sub_le_Sa hf₀S⟩ : Sa_sub) =
          ⟨kb, S_sub_le_Sa kb_mem_S⟩ * ⟨p, S_sub_le_Sa hpS⟩ + ⟨ι_z q, S_sub_le_Sa (ι_z_mem_S q)⟩ :=
        Subtype.ext hf₀_eq
      have := congrArg ψ_Sa heq
      rw [map_add, map_mul, ψ_Sa_kb, zero_mul, zero_add, ψ_Sa_ιz, hψf₀] at this
      exact this.symm
    obtain ⟨g, hgA, h₂, hh₂Sa, hp_eq⟩ := S_sub_lift_to_A hpS
    have hdiff_mem : f - bA * ⟨g, hgA⟩ ∈ Ideal.span ({aA} : Set A) := by
      rw [mem_span_aA_iff]
      have hdiff_eq : ((f - bA * ⟨g, hgA⟩ : A) : K) = ka * (kb * h₂ + h₁) := by
        change (f : K) - kb * g = ka * (kb * h₂ + h₁)
        rw [hf_eq, hf₀_eq, hq0, map_zero, add_zero, hp_eq]; ring
      rw [hdiff_eq, mul_div_cancel_left₀ _ ka_ne_zero]
      exact Sa_sub_le_R₂ (Sa_sub.add_mem (Sa_sub.mul_mem (S_sub_le_Sa kb_mem_S) hh₂Sa) hh₁Sa)
    have hsub : Ideal.span ({aA} : Set A) ≤ Ideal.span ({aA, bA} : Set A) :=
      Ideal.span_mono (by simp)
    have hb_mem : bA * ⟨g, hgA⟩ ∈ Ideal.span ({aA, bA} : Set A) :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    have hsum := Ideal.add_mem _ (hsub hdiff_mem) hb_mem
    simpa only [sub_add_cancel] using hsum

private lemma span_aA_bA_isPrime : (Ideal.span ({aA, bA} : Set A)).IsPrime := by
  rw [span_aA_bA_eq_ker]
  exact RingHom.ker_isPrime ψ_A

/-! ### Part 9: `B = A[X] / (aA * X + bA)` fails `IsKrullDomain` -/

private noncomputable def ev_cz0_P : P →+* L_b :=
  MvPolynomial.eval₂Hom (iLb.comp MvPolynomial.C) (fun v =>
    match v with
    | Sum.inl ⟨0, _⟩ => iLb pa
    | Sum.inl ⟨1, _⟩ => iLb pb
    | Sum.inl ⟨2, _⟩ => 0
    | Sum.inr _ => 0)

private noncomputable def ev_cz0_Lb : L_b →+* L_b :=
  IsLocalization.Away.lift pb (g := ev_cz0_P) (by
    have : ev_cz0_P pb = iLb pb := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 1)
    rw [this]; exact IsLocalization.Away.algebraMap_isUnit pb)

private lemma ev_cz0_Lb_iLb (p : P) : ev_cz0_Lb (iLb p) = ev_cz0_P p :=
  IsLocalization.Away.lift_eq pb _ p

private noncomputable def ι_ab : MvPolynomial (Fin 2) ℚ →+* L_b :=
  MvPolynomial.eval₂Hom (iLb.comp MvPolynomial.C) (fun i =>
    match i with
    | ⟨0, _⟩ => iLb pa
    | ⟨1, _⟩ => iLb pb)

private lemma ι_ab_inj : Function.Injective ι_ab := by
  let g : MvPolynomial (Fin 2) ℚ →+* P :=
    (MvPolynomial.rename (fun i : Fin 2 =>
      match i with
      | ⟨0, _⟩ => (Sum.inl 0 : Var)
      | ⟨1, _⟩ => Sum.inl 1)).toRingHom
  have hg_inj : Function.Injective g :=
    MvPolynomial.rename_injective _ (fun x y h => by fin_cases x <;> fin_cases y <;> simp_all)
  have hcomp : ι_ab = iLb.comp g := by
    apply MvPolynomial.ringHom_ext
    · intro q; simp [ι_ab, g]
    · intro i; fin_cases i <;> simp [ι_ab, g, pa, pb]
  have hiLb_inj : Function.Injective iLb :=
    Function.Injective.of_comp (f := Lb_to_K) (by rw [← RingHom.coe_comp, Lb_to_K_comp_iLb]; exact IsFractionRing.injective P K)
  rw [hcomp]
  exact hiLb_inj.comp hg_inj

private lemma ev_cz0_mem_ι_ab_range (x : Sa_sub) :
    ∃ q : MvPolynomial (Fin 2) ℚ, ∀ u : L_b, Lb_to_K u = x.1 → ev_cz0_Lb u = ι_ab q := by
  suffices ∀ y ∈ Sa_sub, ∀ u : L_b, Lb_to_K u = y → ev_cz0_Lb u ∈ ι_ab.range by
    obtain ⟨u₀, hu₀⟩ := Sa_sub_le_Lb_range x.2
    obtain ⟨q, hq⟩ := this x.1 x.2 u₀ hu₀
    refine ⟨q, fun u hu => ?_⟩
    have : u = u₀ := Lb_to_K_inj (hu.trans hu₀.symm)
    rw [this, hq]
  let T : Subring K := {
    carrier := { y | ∃ u : L_b, Lb_to_K u = y ∧ ev_cz0_Lb u ∈ ι_ab.range }
    zero_mem' := ⟨0, map_zero _, by rw [map_zero]; exact ι_ab.range.zero_mem⟩
    one_mem' := ⟨1, map_one _, by rw [map_one]; exact ι_ab.range.one_mem⟩
    add_mem' := by
      rintro _ _ ⟨u₁, rfl, h₁⟩ ⟨u₂, rfl, h₂⟩
      exact ⟨u₁ + u₂, map_add _ _ _, by rw [map_add]; exact ι_ab.range.add_mem h₁ h₂⟩
    neg_mem' := by
      rintro _ ⟨u, rfl, h⟩
      exact ⟨-u, map_neg _ _, by rw [map_neg]; exact ι_ab.range.neg_mem h⟩
    mul_mem' := by
      rintro _ _ ⟨u₁, rfl, h₁⟩ ⟨u₂, rfl, h₂⟩
      exact ⟨u₁ * u₂, map_mul _ _ _, by rw [map_mul]; exact ι_ab.range.mul_mem h₁ h₂⟩
  }
  have hS : S_sub ≤ T := by
    rw [S_sub, Subring.closure_le]
    rintro y (((⟨q, rfl⟩ | (rfl | rfl)) | ⟨n, rfl⟩) | ⟨n, rfl⟩)
    · refine ⟨iLb (MvPolynomial.C q),
        by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb, algebraMap_C_eq],
        ⟨MvPolynomial.C q, ?_⟩⟩
      rw [ev_cz0_Lb_iLb]
      simp only [ι_ab, ev_cz0_P, MvPolynomial.eval₂Hom_C]
    · refine ⟨iLb pb, by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl, ⟨MvPolynomial.X 1, ?_⟩⟩
      rw [ev_cz0_Lb_iLb]
      simp only [ι_ab, ev_cz0_P, pb, MvPolynomial.eval₂Hom_X']
    · refine ⟨iLb pc, by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl, ⟨0, ?_⟩⟩
      rw [ev_cz0_Lb_iLb]
      simp only [map_zero, ev_cz0_P, pc, MvPolynomial.eval₂Hom_X']
    · let ub : L_bˣ := (IsLocalization.Away.algebraMap_isUnit pb).unit
      refine ⟨iLb pc * ((ub⁻¹ : L_bˣ) : L_b) ^ (n + 1), ?_, ⟨0, ?_⟩⟩
      · dsimp only
        rw [map_mul, map_pow]
        have hc1 : Lb_to_K (iLb pc) = kc := by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl
        have hbi : Lb_to_K ((ub⁻¹ : L_bˣ) : L_b) = kb⁻¹ := by
          apply mul_left_cancel₀ kb_ne_zero
          have h1 : kb = Lb_to_K (iLb pb) := by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl
          rw [h1, ← map_mul]
          have : iLb pb * ((ub⁻¹ : L_bˣ) : L_b) = 1 := Units.mul_inv ub
          rw [this, map_one, ← h1, mul_inv_cancel₀ kb_ne_zero]
        rw [hc1, hbi, inv_pow, div_eq_mul_inv]
      · rw [map_zero, map_mul, ev_cz0_Lb_iLb]
        have : ev_cz0_P pc = 0 := MvPolynomial.eval₂Hom_X' _ _ (Sum.inl 2)
        rw [this, zero_mul]
    · refine ⟨iLb (pz n), by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl, ⟨0, ?_⟩⟩
      rw [ev_cz0_Lb_iLb]
      simp only [map_zero, ev_cz0_P, pz, MvPolynomial.eval₂Hom_X']
  have hSa : Sa_sub ≤ T := by
    rw [Sa_sub, Subring.closure_le]
    rintro y (rfl | hy)
    · refine ⟨iLb pa, by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl, ⟨MvPolynomial.X 0, ?_⟩⟩
      rw [ev_cz0_Lb_iLb]
      simp only [ι_ab, ev_cz0_P, pa, MvPolynomial.eval₂Hom_X']
    · exact hS hy
  intro y hy u hu
  obtain ⟨u', hu', hmem⟩ := hSa hy
  have : u = u' := Lb_to_K_inj (hu.trans hu'.symm)
  rwa [this]

private noncomputable def π0_Sa : Sa_sub →+* MvPolynomial (Fin 2) ℚ where
  toFun x := (ev_cz0_mem_ι_ab_range x).choose
  map_one' := by
    have h1 := (ev_cz0_mem_ι_ab_range 1).choose_spec 1 (map_one _)
    rw [map_one] at h1
    exact ι_ab_inj (h1.symm.trans (map_one _).symm)
  map_zero' := by
    have h1 := (ev_cz0_mem_ι_ab_range 0).choose_spec 0 (map_zero _)
    rw [map_zero] at h1
    exact ι_ab_inj (h1.symm.trans (map_zero _).symm)
  map_mul' x y := by
    obtain ⟨ux, hux⟩ := Sa_sub_le_Lb_range x.2
    obtain ⟨uy, huy⟩ := Sa_sub_le_Lb_range y.2
    have hxy := (ev_cz0_mem_ι_ab_range (x * y)).choose_spec (ux * uy) (by rw [map_mul, hux, huy]; rfl)
    rw [map_mul, (ev_cz0_mem_ι_ab_range x).choose_spec ux hux,
      (ev_cz0_mem_ι_ab_range y).choose_spec uy huy, ← map_mul] at hxy
    exact ι_ab_inj hxy.symm
  map_add' x y := by
    obtain ⟨ux, hux⟩ := Sa_sub_le_Lb_range x.2
    obtain ⟨uy, huy⟩ := Sa_sub_le_Lb_range y.2
    have hxy := (ev_cz0_mem_ι_ab_range (x + y)).choose_spec (ux + uy) (by rw [map_add, hux, huy]; rfl)
    rw [map_add, (ev_cz0_mem_ι_ab_range x).choose_spec ux hux,
      (ev_cz0_mem_ι_ab_range y).choose_spec uy huy, ← map_add] at hxy
    exact ι_ab_inj hxy.symm

private lemma π0_Sa_ka : π0_Sa ⟨ka, ka_mem_Sa⟩ = MvPolynomial.X 0 := by
  have h1 := (ev_cz0_mem_ι_ab_range ⟨ka, ka_mem_Sa⟩).choose_spec (iLb pa)
    (by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl)
  rw [ev_cz0_Lb_iLb] at h1
  have ha : ev_cz0_P pa = ι_ab (MvPolynomial.X 0) := by
    simp only [ev_cz0_P, ι_ab, pa, MvPolynomial.eval₂Hom_X']
  rw [ha] at h1
  exact ι_ab_inj h1.symm

private lemma π0_Sa_kb : π0_Sa ⟨kb, S_sub_le_Sa kb_mem_S⟩ = MvPolynomial.X 1 := by
  have h1 := (ev_cz0_mem_ι_ab_range ⟨kb, S_sub_le_Sa kb_mem_S⟩).choose_spec (iLb pb)
    (by rw [← RingHom.comp_apply, Lb_to_K_comp_iLb]; rfl)
  rw [ev_cz0_Lb_iLb] at h1
  have hb : ev_cz0_P pb = ι_ab (MvPolynomial.X 1) := by
    simp only [ev_cz0_P, ι_ab, pb, MvPolynomial.eval₂Hom_X']
  rw [hb] at h1
  exact ι_ab_inj h1.symm

end OMA_Proof_320564

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320564.main) := by
  open OMA_Proof_320564 in
  intro h
  have ha0 : aA ≠ 0 := fun h0 => ka_ne_zero (congrArg Subtype.val h0)
  have hKrullB := h A aA bA A_isKrull ha0 bA_not_mem_span_aA span_aA_isPrime span_aA_bA_isPrime
  let I : Ideal (Polynomial A) := Ideal.span {Polynomial.C aA * Polynomial.X + Polynomial.C bA}
  let B := Polynomial A ⧸ I
  let mkB : Polynomial A →+* B := Ideal.Quotient.mk I
  let aB : B := mkB (Polynomial.C aA)
  let bB : B := mkB (Polynomial.C bA)
  let cB : B := mkB (Polynomial.C cA)
  let xB : B := mkB Polynomial.X
  -- Map B →+* K sending X ↦ -kb / ka
  have hToK_ker : I ≤ RingHom.ker (Polynomial.eval₂RingHom A.subtype (-kb / ka)) := by
    rw [Ideal.span_le]
    rintro _ rfl
    change _ ∈ RingHom.ker _
    rw [RingHom.mem_ker, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
    change ka * (-kb / ka) + kb = 0
    rw [mul_div_cancel₀ _ ka_ne_zero]; ring
  let toK : B →+* K := Ideal.Quotient.lift I (Polynomial.eval₂RingHom A.subtype (-kb / ka)) hToK_ker
  have haB0 : aB ≠ 0 := by
    intro h0
    have h1 : toK aB = 0 := by rw [h0, map_zero]
    change Polynomial.eval₂RingHom A.subtype (-kb / ka) (Polynomial.C aA) = 0 at h1
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at h1
    exact ka_ne_zero h1
  have hcB0 : cB ≠ 0 := by
    intro h0
    have h1 : toK cB = 0 := by rw [h0, map_zero]
    change Polynomial.eval₂RingHom A.subtype (-kb / ka) (Polynomial.C cA) = 0 at h1
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at h1
    exact kc_ne_zero h1
  -- Map B →+* ℚ[T₀, T₁] sending aB ↦ T₀, bB ↦ -T₀ * T₁, xB ↦ T₁
  let blow : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i =>
      match i with
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => -(MvPolynomial.X 0 * MvPolynomial.X 1))
  let baseHom : A →+* MvPolynomial (Fin 2) ℚ :=
    blow.comp (π0_Sa.comp (Subring.inclusion A_le_Sa))
  have hbase_a : baseHom aA = MvPolynomial.X 0 := by
    change blow (π0_Sa ⟨ka, ka_mem_Sa⟩) = MvPolynomial.X 0
    rw [π0_Sa_ka]; exact MvPolynomial.eval₂Hom_X' _ _ 0
  have hbase_b : baseHom bA = -(MvPolynomial.X 0 * MvPolynomial.X 1) := by
    change blow (π0_Sa ⟨kb, S_sub_le_Sa kb_mem_S⟩) = _
    rw [π0_Sa_kb]; exact MvPolynomial.eval₂Hom_X' _ _ 1
  have hToQ_ker : I ≤ RingHom.ker (Polynomial.eval₂RingHom baseHom (MvPolynomial.X 1)) := by
    rw [Ideal.span_le]
    rintro _ rfl
    change _ ∈ RingHom.ker _
    rw [RingHom.mem_ker, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X, hbase_a, hbase_b]
    ring
  let toQ : B →+* MvPolynomial (Fin 2) ℚ :=
    Ideal.Quotient.lift I (Polynomial.eval₂RingHom baseHom (MvPolynomial.X 1)) hToQ_ker
  have haB_nu : ¬ IsUnit aB := by
    intro hu
    have huQ : IsUnit (toQ aB) := hu.map toQ
    have hval : toQ aB = MvPolynomial.X 0 := by
      change Polynomial.eval₂RingHom baseHom (MvPolynomial.X 1) (Polynomial.C aA) = MvPolynomial.X 0
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact hbase_a
    rw [hval] at huQ
    obtain ⟨u, hu_eq⟩ := huQ
    have hmul : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) * ((u⁻¹ : (MvPolynomial (Fin 2) ℚ)ˣ) : MvPolynomial (Fin 2) ℚ) = 1 := by
      rw [← hu_eq]; exact u.mul_inv
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) hmul
    simp at this
  -- Show aB ^ (n + 1) ∣ cB in B for all n : ℕ
  have hrel : bB = -aB * xB := by
    have h0 : mkB (Polynomial.C aA * Polynomial.X + Polynomial.C bA) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [map_add, map_mul] at h0
    change aB * xB + bB = 0 at h0
    have : bB = -(aB * xB) := eq_neg_of_add_eq_zero_right h0
    rw [this]; ring
  have hdvd : ∀ n : ℕ, aB ^ (n + 1) ∣ cB := by
    intro n
    let uA : A := ⟨ku n, ku_mem_A n⟩
    let vA : A := ⟨kv n, kv_mem_A n⟩
    have hc_eq : cA = aA ^ (n + 1) * uA + bA ^ (n + 1) * vA := by
      apply Subtype.ext
      change kc = ka ^ (n + 1) * ku n + kb ^ (n + 1) * kv n
      simp only [ku, kv]
      have hne : kb ^ (n + 1) ≠ 0 := pow_ne_zero _ kb_ne_zero
      field_simp [hne]; ring
    refine ⟨mkB (Polynomial.C uA) + (-xB) ^ (n + 1) * mkB (Polynomial.C vA), ?_⟩
    have h1 : cB = aB ^ (n + 1) * mkB (Polynomial.C uA) + bB ^ (n + 1) * mkB (Polynomial.C vA) := by
      change mkB (Polynomial.C cA) = _
      rw [hc_eq, map_add, map_mul, map_mul, map_pow, map_pow, map_add, map_mul, map_mul, map_pow, map_pow]
    rw [h1, hrel]
    have h2 : (-aB * xB) ^ (n + 1) = aB ^ (n + 1) * (-xB) ^ (n + 1) := by
      rw [show -aB * xB = aB * (-xB) by ring]
      exact mul_pow aB (-xB) (n + 1)
    rw [h2]; ring
  exact not_krull_of_infinite_dvd hKrullB haB0 haB_nu hcB0 hdvd
