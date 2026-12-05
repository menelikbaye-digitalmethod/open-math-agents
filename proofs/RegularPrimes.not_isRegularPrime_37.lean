import FormalConjectures.Wikipedia.RegularPrimes

-- Problem: Infinite Regular Primes — not isRegularPrime 37 (shorter proof)
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/RegularPrimes.lean:45 (declaration RegularPrimes.not_isRegularPrime_37)
-- Credit: @mariabitsch, proof written by Claude Opus 5.5 (first solve: @chris01-dev; previous record: @futurum-dev)

/-!
# 37 is irregular: a direct certificate, without Kummer's criterion

Write `K = ℚ(ζ)` with `ζ` a primitive 37-th root of unity and `R = 𝓞 K = ℤ[ζ]`.
We show that `37` divides the class number of `K`.

* `al` is an explicit element `α ∈ R`. The identities `α * κ = 149 ^ 37` and `κ * x + α * y = 1`
  (checked by the kernel as polynomial identities modulo the 37-th cyclotomic polynomial) make
  `(α)` and `(κ)` coprime ideals whose product is a 37-th power, so `(α) = J ^ 37` for an ideal `J`.
* If the class number were prime to `37`, then `J = (β)` would be principal and `α = u * β ^ 37`
  for a unit `u`.
* `K` is a CM field, so `u / conj u` is a root of unity and `u = ± ζ ^ m * conj u`.  Hence, with
  `s : ζ ↦ ζ ^ 2` and `c : ζ ↦ ζ⁻¹`, the unit cancels from
  `s α * (c α) ^ 2` versus `s (c α) * α ^ 2`: their quotient is `± 1` times a `37`-th power.
* Mapping to `ZMod 223` by `ζ ↦ 2` (note `223 ∣ 2 ^ 37 - 1`) and raising to the power
  `(223 - 1) / 37 = 6` gives an equality in `ZMod 223` which is false by direct computation.

What changed from the previous record (20,932 characters):
* The large certificate numbers are no longer written out. `κ` is computed as the product of the
  other 35 conjugates of `α` in `ℤ[x] / (x ^ 37 - 1)`, `y` as `(1 - κ x) κ / 149 ^ 37`, and the
  quotients by the cyclotomic polynomial as `drop 37` of `(x - 1) * P`. The kernel evaluates
  these and checks the identities exactly as before.
* The ideal step uses Mathlib's `exists_eq_pow_of_mul_eq_pow_of_coprime` and
  `Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime`.
* Complex conjugation and the unit lemma come from Mathlib's CM-field API
  (`IsCMField.unitsMulComplexConjInv`) instead of Kronecker's theorem by hand.
* The values in `ZMod 223` are computed directly by the kernel, with no detour through `ℤ`.
-/

namespace OMA.Irr37

open NumberField

/-- Horner evaluation of an integer coefficient list at `z`. -/
def ev {A : Type*} [CommRing A] (z : A) : List ℤ → A
  | [] => 0
  | a :: L => (a : A) + z * ev z L

def padd : List ℤ → List ℤ → List ℤ
  | [], M => M
  | a :: L, [] => a :: L
  | a :: L, b :: M => (a + b) :: padd L M

def psmul (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: L => (c * a) :: psmul c L

def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: L, M => padd (psmul a M) (0 :: pmul L M)

lemma ev_padd {A : Type*} [CommRing A] (z : A) :
    ∀ L M : List ℤ, ev z (padd L M) = ev z L + ev z M
  | [], M => by simp [padd, ev]
  | a :: L, [] => by simp [padd, ev]
  | a :: L, b :: M => by
    simp only [padd, ev, ev_padd z L M, Int.cast_add]
    ring

lemma ev_psmul {A : Type*} [CommRing A] (z : A) (c : ℤ) :
    ∀ L : List ℤ, ev z (psmul c L) = (c : A) * ev z L
  | [] => by simp [psmul, ev]
  | a :: L => by
    simp only [psmul, ev, ev_psmul z c L, Int.cast_mul]
    ring

lemma ev_pmul {A : Type*} [CommRing A] (z : A) :
    ∀ L M : List ℤ, ev z (pmul L M) = ev z L * ev z M
  | [], M => by simp [pmul, ev]
  | a :: L, M => by
    simp only [pmul, ev, ev_padd, ev_psmul, ev_pmul z L M, Int.cast_zero]
    ring

lemma map_ev {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (z : A) :
    ∀ L : List ℤ, f (ev z L) = ev (f z) L
  | [] => by simp [ev]
  | a :: L => by simp [ev, map_ev f z L]

def phi : List ℤ :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1]

lemma ev_phi {A : Type*} [CommRing A] (z : A) : ev z phi = ∑ i ∈ Finset.range 37, z ^ i := by
  simp only [phi, ev, Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_one]
  ring

/- ### The certificate -/

def al : List ℤ :=
  [128, -23, 87, 40, 60, 38, 12, 24, 48, 35, 115, 8, 39, 54, 107, 37, 146, -68, 180, 73, 18, 108,
   -43, 59, 155, 49, 96, 46, -38, 145, 20, 55, 65, 44, 21, 102]

/-- Multiplication in `ℤ[x] / (x ^ 37 - 1)`, for computing the certificate. -/
def cm (p s : List ℤ) : List ℤ := padd ((pmul p s).take 37) ((pmul p s).drop 37)

/-- `κ = 149 ^ 37 / α`, the product of the conjugates of `α` other than `α` itself. -/
def k1 : List ℤ :=
  (List.range 35).foldl (fun p j => cm p ((List.range 37).map fun k => al.getD (k * (j + 2) % 37) 0)) [1]

def xl : List ℤ :=
  [-131, -29, -40, 110, -174, 162, -278, 78, -56, -67, -101, 115, -83, 97, -134, -70, -94, 48,
   -107, 180, -180, 49, -104, 7, -67, 24, 21, -48, 39, -185, 59, -81, 1, -52, 119, -151]

/-- `y = (1 - κ x) / α = (1 - κ x) κ / 149 ^ 37`. -/
def yl : List ℤ :=
  let t := cm (padd [1] (psmul (-1) (cm k1 xl))) k1
  t.map fun c => (c - t.getD 36 0) / 149 ^ 37

/-- The quotient of `P` by `Φ₃₇` when `P ≡ r` with `r` constant, times `Φ₃₇`. -/
def q (P : List ℤ) : List ℤ := pmul phi ((pmul [-1, 1] P).drop 37)

lemma cert1 : pmul al k1 = padd [149 ^ 37] (q (pmul al k1)) := by decide +kernel

lemma cert2 : padd (pmul k1 xl) (pmul al yl) = padd [1] (q (padd (pmul k1 xl) (pmul al yl))) := by
  decide +kernel

/- ### Ideals -/

/-- If the class number is prime to `n` and `(a) (k) = (l) ^ n` with `(a), (k)` coprime, then `a` is a
unit times an `n`-th power. -/
lemma key_ideal {R : Type*} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)] {n : ℕ}
    (h : Nat.Coprime n (Fintype.card (ClassGroup R))) {l a k x y : R}
    (h1 : a * k = l ^ n) (h2 : k * x + a * y = 1) :
    ∃ (b : R) (u : Rˣ), a = u * b ^ n := by
  obtain ⟨I, hI⟩ := exists_eq_pow_of_mul_eq_pow_of_coprime
    ((Ideal.isCoprime_span_singleton_iff _ _).2 ⟨y, x, by linear_combination h2⟩)
    (by rw [Ideal.span_singleton_mul_span_singleton, h1, Ideal.span_singleton_pow] :
      Ideal.span {a} * Ideal.span {k} = Ideal.span {l} ^ n)
  obtain ⟨b, rfl⟩ := (Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime h ⟨⟨a, hI.symm⟩⟩).principal
  rw [Ideal.submodule_span_eq, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton] at hI
  obtain ⟨u, hu⟩ := hI.symm
  exact ⟨b, u, by rw [← hu, mul_comm]⟩

/- ### The cyclotomic ring -/

section Cyc

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {37} ℚ K] {ζ : K}

/-- Ring homomorphisms out of `ℤ[ζ]` are given by roots of the 37-th cyclotomic polynomial. -/
lemma exists_hom (hζ : IsPrimitiveRoot ζ 37) {S : Type*} [CommRing S] (y : S)
    (hy : ∑ i ∈ Finset.range 37, y ^ i = 0) : ∃ f : 𝓞 K →+* S, f hζ.toInteger = y := by
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have hmin : minpoly ℤ hζ.integralPowerBasis.gen = Polynomial.cyclotomic 37 ℤ := by
    rw [hζ.integralPowerBasis_gen, Polynomial.cyclotomic_eq_minpoly hζ (by norm_num)]
    exact (minpoly.algebraMap_eq RingOfIntegers.coe_injective hζ.toInteger).symm
  have h0 : Polynomial.aeval y (minpoly ℤ hζ.integralPowerBasis.gen) = 0 := by
    rw [hmin, Polynomial.cyclotomic_prime]
    simpa using hy
  refine ⟨(hζ.integralPowerBasis.lift y h0 : 𝓞 K →ₐ[ℤ] S), ?_⟩
  have h := hζ.integralPowerBasis.lift_gen y h0
  rw [hζ.integralPowerBasis_gen] at h
  exact h

/-- Complex conjugation on `ℤ[ζ]`, and Kummer's lemma on units in the weak form needed here. -/
lemma conj_exists (hζ : IsPrimitiveRoot ζ 37) : ∃ c : 𝓞 K →+* 𝓞 K, c hζ.toInteger = hζ.toInteger ^ 36 ∧
    ∀ u : (𝓞 K)ˣ, ∃ (e : 𝓞 K) (m : ℕ), (e = 1 ∨ e = -1) ∧ (u : 𝓞 K) = e * hζ.toInteger ^ m * c u := by
  have := IsCyclotomicExtension.Rat.isCMField (S := {37}) K ⟨37, rfl, by norm_num⟩
  have hz : algebraMap (𝓞 K) K hζ.toInteger = ζ := rfl
  refine ⟨IsCMField.ringOfIntegersComplexConj K, ?_, fun u => ?_⟩
  · let τ : K →+* ℂ := Classical.choice inferInstance
    have h := (hζ.map_of_injective τ.injective).pow_eq_one
    apply RingOfIntegers.coe_injective
    apply τ.injective
    simp only [RingHom.coe_coe, IsCMField.coe_ringOfIntegersComplexConj,
      IsCMField.complexEmbedding_complexConj, map_pow, hz]
    rw [← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one h (by norm_num))]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', h])
  · set w := IsCMField.unitsMulComplexConjInv K u
    have hw : (u : 𝓞 K) = ((w : (𝓞 K)ˣ) : 𝓞 K) * IsCMField.ringOfIntegersComplexConj K u := by
      rw [IsCMField.unitsMulComplexConjInv_apply]
      exact congrArg Units.val (inv_mul_cancel_right u _).symm
    obtain ⟨r, -, hr | hr⟩ := hζ.exists_pow_or_neg_mul_pow_of_isOfFinOrder (by decide)
      (((algebraMap (𝓞 K) K : 𝓞 K →* K).comp (Units.coeHom _)).isOfFinOrder w.2)
    · exact ⟨1, r, .inl rfl, hw.trans (congrArg (· * _) (RingOfIntegers.coe_injective (by simpa [hz] using hr)))⟩
    · exact ⟨-1, r, .inr rfl, hw.trans (congrArg (· * _) (RingOfIntegers.coe_injective (by simpa [hz] using hr)))⟩

end Cyc

/- ### The final computation in `ZMod 223` -/

/-- With `E = ± 1`, the `37`-th powers die after raising to the power `6 = 222 / 37`. -/
lemma final_step (E W X Y P Q : ZMod 223) (hE : E ^ 2 = 1) (hP : P = E * W * X ^ 37)
    (hQ : Q = E ^ 2 * W * Y ^ 37) (h : P ≠ 0 ∧ Q ≠ 0 ∧ P ^ 6 ≠ Q ^ 6) : False := by
  have : Fact (Nat.Prime 223) := ⟨by norm_num⟩
  obtain ⟨h1, h2, h3⟩ := h
  have hX := ZMod.pow_card_sub_one_eq_one (a := X) (by rintro rfl; simp [hP] at h1)
  have hY := ZMod.pow_card_sub_one_eq_one (a := Y) (by rintro rfl; simp [hQ] at h2)
  norm_num at hX hY
  exact h3 (by
    rw [hP, hQ]
    linear_combination E ^ 6 * W ^ 6 * hX - E ^ 12 * W ^ 6 * hY - W ^ 6 * E ^ 6 * (E ^ 4 + E ^ 2 + 1) * hE)

theorem main {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {37} ℚ K]
    [Fintype (ClassGroup (𝓞 K))] : ¬ Nat.Coprime 37 (Fintype.card (ClassGroup (𝓞 K))) := by
  intro hcop
  have hζK := IsCyclotomicExtension.zeta_spec 37 ℚ K
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : 𝓞 K, ζ = hζK.toInteger := ⟨_, rfl⟩
  have hζR : IsPrimitiveRoot ζ 37 := hζdef ▸ hζK.toInteger_isPrimitiveRoot
  have hphi : ev ζ phi = 0 := by
    rw [ev_phi]
    exact hζR.geom_sum_eq_zero (by norm_num)
  -- the ring homomorphisms
  obtain ⟨s, hs⟩ := exists_hom hζK (ζ ^ 2) ((hζR.pow_of_coprime 2 (by decide)).geom_sum_eq_zero (by norm_num))
  obtain ⟨c, hc, hU⟩ := conj_exists hζK
  obtain ⟨φ, hφ⟩ := exists_hom hζK (2 : ZMod 223) (by rw [← ev_phi]; decide +kernel)
  rw [← hζdef] at hs hc hU hφ
  -- the ideal certificate
  have h1 := congrArg (ev ζ) cert1
  have h2 := congrArg (ev ζ) cert2
  simp only [ev_pmul, ev_padd, q, hphi, ev, zero_mul, mul_zero, add_zero, Int.cast_pow,
    Int.cast_ofNat, Int.cast_one] at h1 h2
  obtain ⟨b, u, hab⟩ := key_ideal hcop h1 h2
  obtain ⟨e, m, he, hu⟩ := hU u
  -- the unit relation in `ZMod 223`
  have hE : φ e ^ 2 = 1 := by rcases he with rfl | rfl <;> simp
  have hsE : φ (s e) = φ e := by rcases he with rfl | rfl <;> simp
  have hu1 : φ u = φ e * φ ζ ^ m * φ (c u) := by simpa using congrArg φ hu
  have hu2 : φ (s u) = φ e * (φ ζ ^ 2) ^ m * φ (s (c u)) := by
    simpa [hs, hsE] using congrArg (fun z => φ (s z)) hu
  have hP : φ (s (ev ζ al)) * φ (c (ev ζ al)) ^ 2 =
      φ e * ((φ ζ ^ 2) ^ m * φ (s (c u)) * φ (c u) ^ 2) * (φ (s b) * φ (c b) ^ 2) ^ 37 := by
    rw [hab]
    simp only [map_mul, map_pow, hu2]
    ring
  have hQ : φ (s (c (ev ζ al))) * φ (ev ζ al) ^ 2 =
      φ e ^ 2 * ((φ ζ ^ 2) ^ m * φ (s (c u)) * φ (c u) ^ 2) * (φ (s (c b)) * φ b ^ 2) ^ 37 := by
    rw [hab]
    simp only [map_mul, map_pow, hu1]
    ring
  -- the four conjugates of `α` in `ZMod 223`, computed
  simp only [map_ev, hs, hc, hφ, map_pow] at hP hQ
  exact final_step _ _ _ _ _ _ hE hP hQ (by decide +kernel)

end OMA.Irr37

theorem OMA.solution : type_of% @RegularPrimes.not_isRegularPrime_37 :=
  @OMA.Irr37.main _ _ _ (CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero 37 ℚ) _
