import OMAStatements.S_oeis_a327297

-- Proof sketch: if the ring of integers is a PID, every odd prime r with (D/r) = 1 gives
-- A^2 - D V^2 = 16 r or -16 r. If D is not of Brown's form, Dirichlet's theorem and the
-- Chinese remainder theorem give such an r for which both signs fail modulo an odd prime
-- factor of D.

namespace OMA.A327297

open OMA.S_oeis_a327297


open QuadraticAlgebra NumberField

lemma rat_int_of_sqfree (m : ℕ) (hm : Squarefree m) (w : ℚ) (k : ℤ)
    (h : (m : ℚ) * w ^ 2 = k) : ∃ Y : ℤ, (Y : ℚ) = w := by
  have hden : w.den = 1 := by
    have hnd : (w.num : ℚ) / w.den = w := Rat.num_div_den w
    have hd0 : (w.den : ℚ) ≠ 0 := by positivity
    have h2 : (m : ℤ) * w.num ^ 2 = k * (w.den : ℤ) ^ 2 := by
      have : (m : ℚ) * (w.num : ℚ) ^ 2 = k * (w.den : ℚ) ^ 2 := by
        rw [← hnd] at h
        field_simp at h
        linear_combination h
      exact_mod_cast this
    have hcop : IsCoprime ((w.den : ℤ) ^ 2) (w.num ^ 2) := by
      apply IsCoprime.pow
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact w.reduced
    have hdvd : (w.den : ℤ) ^ 2 ∣ (m : ℤ) := by
      apply hcop.dvd_of_dvd_mul_right
      exact ⟨k, by rw [h2]; ring⟩
    have hdvd' : w.den * w.den ∣ m := by
      have : ((w.den * w.den : ℕ) : ℤ) ∣ (m : ℤ) := by push_cast; rw [← sq]; exact hdvd
      exact_mod_cast this
    exact Nat.isUnit_iff.mp (hm _ hdvd')
  exact ⟨w.num, (Rat.den_eq_one_iff w).mp hden⟩

section alg
variable (D : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ (D : ℚ) + 0 * r)]

lemma star_integral {z : QuadraticAlgebra ℚ (D : ℚ) 0} (hz : IsIntegral ℤ z) :
    IsIntegral ℤ (star z) := by
  have := hz.map (starRingEnd (QuadraticAlgebra ℚ (D : ℚ) 0)).toIntAlgHom
  simpa [starRingEnd_apply] using this

lemma int_of_rat_integral {q : ℚ}
    (hq : IsIntegral ℤ (algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) q)) :
    ∃ n : ℤ, (n : ℚ) = q := by
  rw [isIntegral_algebraMap_iff QuadraticAlgebra.algebraMap_injective] at hq
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  exact ⟨n, by simpa using hn⟩

lemma coords (m : ℕ) (hm : Squarefree m) (hDm : D = m ∨ D = 4 * m)
    {z : QuadraticAlgebra ℚ (D : ℚ) 0} (hz : IsIntegral ℤ z) :
    ∃ X V N : ℤ, (X : ℚ) = 2 * z.re ∧ (V : ℚ) = 4 * z.im ∧ (N : ℚ) = QuadraticAlgebra.norm z ∧
      (2 * X) ^ 2 - D * V ^ 2 = 16 * N := by
  have hs := star_integral D hz
  obtain ⟨X, hX⟩ : ∃ X : ℤ, (X : ℚ) = 2 * z.re := by
    have h1 : IsIntegral ℤ (z + star z) := hz.add hs
    have h2 : z + star z = algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) (2 * z.re) := by
      ext <;> simp <;> ring
    rw [h2] at h1
    exact int_of_rat_integral D h1
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (N : ℚ) = QuadraticAlgebra.norm z := by
    have h1 : IsIntegral ℤ (z * star z) := hz.mul hs
    rw [← algebraMap_norm_eq_mul_star] at h1
    exact int_of_rat_integral D h1
  have hnorm : QuadraticAlgebra.norm z = z.re * z.re - D * z.im * z.im := by
    rw [norm_def]; ring
  obtain ⟨V, hV⟩ : ∃ V : ℤ, (V : ℚ) = 4 * z.im := by
    rcases hDm with h | h
    · have hDq : (D : ℚ) = m := by exact_mod_cast h
      obtain ⟨Y, hY⟩ := rat_int_of_sqfree m hm (2 * z.im) (X ^ 2 - 4 * N) (by
        push_cast; rw [hX, hN, hnorm]; linear_combination (-4 * z.im ^ 2) * hDq)
      exact ⟨2 * Y, by push_cast; rw [hY]; ring⟩
    · have hDq : (D : ℚ) = 4 * m := by exact_mod_cast h
      obtain ⟨Y, hY⟩ := rat_int_of_sqfree m hm (4 * z.im) (X ^ 2 - 4 * N) (by
        push_cast; rw [hX, hN, hnorm]; linear_combination (-4 * z.im ^ 2) * hDq)
      exact ⟨Y, hY⟩
  refine ⟨X, V, N, hX, hV, hN, ?_⟩
  have : ((2 * X) ^ 2 - D * V ^ 2 : ℚ) = 16 * N := by
    push_cast; rw [hX, hV, hN, hnorm]; ring
  exact_mod_cast this

lemma int_fact (a b : ℤ) (r : ℕ) (hr : r.Prime) (hab : a * b = (r : ℤ) ^ 2)
    (ha : a ≠ 1 ∧ a ≠ -1) (hb : b ≠ 1 ∧ b ≠ -1) : a = r ∨ a = -r := by
  have h1 : a.natAbs * b.natAbs = r ^ 2 := by
    rw [← Int.natAbs_mul, hab]; simp
  have hdvd : a.natAbs ∣ r ^ 2 := ⟨b.natAbs, h1.symm⟩
  obtain ⟨k, hk, hak⟩ := (Nat.dvd_prime_pow hr).1 hdvd
  have hr0 : 0 < r := hr.pos
  interval_cases k
  · exfalso
    simp at hak
    rcases Int.natAbs_eq_iff.mp hak with h | h
    · exact ha.1 (by simpa using h)
    · exact ha.2 (by simpa using h)
  · simp at hak
    rcases Int.natAbs_eq_iff.mp hak with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exfalso
    rw [hak] at h1
    have : b.natAbs = 1 := by
      have hpos : 0 < r ^ 2 := by positivity
      nlinarith [h1]
    rcases Int.natAbs_eq_iff.mp this with h | h
    · exact hb.1 (by simpa using h)
    · exact hb.2 (by simpa using h)

lemma alg (m : ℕ) (hm : Squarefree m) (hDm : D = m ∨ D = 4 * m)
    [IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))]
    (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (x : ℤ) (hx : (r : ℤ) ∣ x ^ 2 - D) :
    ∃ A V : ℤ, A ^ 2 - D * V ^ 2 = 16 * r ∨ A ^ 2 - D * V ^ 2 = -(16 * r) := by
  set K := QuadraticAlgebra ℚ (D : ℚ) 0
  set φ := algebraMap (𝓞 K) K with hφ
  have hφinj : Function.Injective φ := FaithfulSMul.algebraMap_injective (𝓞 K) K
  have hr_two : ∀ n : ℤ, (r : ℤ) * n = 2 ∨ (r : ℤ) * n = -2 ∨ (r : ℤ) * n = 4 ∨
      (r : ℤ) * n = -4 → False := by
    intro n hn
    have h4 : (r : ℤ) ∣ 4 := by
      rcases hn with h | h | h | h
      · exact ⟨2 * n, by linear_combination -2 * h⟩
      · exact ⟨-2 * n, by linear_combination 2 * h⟩
      · exact ⟨n, by linear_combination -h⟩
      · exact ⟨-n, by linear_combination h⟩
    have h4' : r ∣ 2 ^ 2 := by exact_mod_cast h4
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h4')
    exact hr2 this
  have hωω : (ω : K) * ω = (D : K) := by
    rw [omega_mul_omega_eq_mk]; rfl
  have hω : IsIntegral ℤ (ω : K) := by
    apply IsIntegral.of_pow (n := 2) (by norm_num)
    have hD : (D : K) = algebraMap ℤ K D := by simp
    rw [sq, hωω, hD]; exact isIntegral_algebraMap
  let w : 𝓞 K := ⟨ω, hω⟩
  have hwK : φ w = ω := rfl
  set ρ : 𝓞 K := (r : 𝓞 K) with hρ
  have hρK : φ ρ = (r : K) := by simp [hρ]
  have hreK : ∀ γ : K, ((r : K) * γ).re = r * γ.re := by
    intro γ; rw [re_mul, re_natCast, im_natCast]; ring
  have himK : ∀ γ : K, ((r : K) * γ).im = r * γ.im := by
    intro γ; rw [im_mul, re_natCast, im_natCast]; ring
  -- ρ is not a unit
  have hnu : ¬IsUnit ρ := by
    intro hu
    obtain ⟨γ, hγ⟩ := hu.exists_right_inv
    have hK : (r : K) * φ γ = 1 := by
      have := congrArg φ hγ
      rwa [map_mul, hρK, map_one] at this
    obtain ⟨X, V, N, hX, -, -, -⟩ := coords D m hm hDm (RingOfIntegers.isIntegral_coe γ)
    have hre := congrArg QuadraticAlgebra.re hK
    rw [hreK] at hre
    simp only [re_one] at hre
    apply hr_two X
    left
    have : ((r : ℤ) * X : ℚ) = 2 := by push_cast; rw [hX]; linear_combination 2 * hre
    exact_mod_cast this
  -- ρ is not prime
  have hnp : ¬Prime ρ := by
    intro hp
    obtain ⟨t, ht⟩ := hx
    have hprod : ((x : 𝓞 K) - w) * ((x : 𝓞 K) + w) = ρ * (t : 𝓞 K) := by
      apply hφinj
      simp only [map_mul, map_sub, map_add, map_intCast, hwK, hρK]
      have ht' : ((x : K) ^ 2 - (D : K)) = (r : K) * (t : K) := by
        have := congrArg (Int.cast : ℤ → K) ht
        rw [Int.cast_mul, Int.cast_natCast] at this
        push_cast at this
        exact this
      linear_combination -hωω + ht'
    have hdvd : ρ ∣ ((x : 𝓞 K) - w) * ((x : 𝓞 K) + w) := ⟨t, hprod⟩
    rcases hp.dvd_or_dvd hdvd with ⟨γ, hγ⟩ | ⟨γ, hγ⟩
    · have hK : (x : K) - ω = (r : K) * φ γ := by
        have := congrArg φ hγ
        rwa [map_mul, map_sub, map_intCast, hwK, hρK] at this
      obtain ⟨X, V, N, -, hV, -, -⟩ := coords D m hm hDm (RingOfIntegers.isIntegral_coe γ)
      have him := congrArg QuadraticAlgebra.im hK
      rw [himK] at him
      rw [im_sub, im_intCast, omega_im] at him
      apply hr_two V
      right; right; right
      have : ((r : ℤ) * V : ℚ) = -4 := by push_cast; rw [hV]; linear_combination -4 * him
      exact_mod_cast this
    · have hK : (x : K) + ω = (r : K) * φ γ := by
        have := congrArg φ hγ
        rwa [map_mul, map_add, map_intCast, hwK, hρK] at this
      obtain ⟨X, V, N, -, hV, -, -⟩ := coords D m hm hDm (RingOfIntegers.isIntegral_coe γ)
      have him := congrArg QuadraticAlgebra.im hK
      rw [himK] at him
      rw [im_add, im_intCast, omega_im] at him
      apply hr_two V
      right; right; left
      have : ((r : ℤ) * V : ℚ) = 4 := by push_cast; rw [hV]; linear_combination -4 * him
      exact_mod_cast this
  have hni : ¬Irreducible ρ := fun hirr =>
    hnp (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr)
  rw [irreducible_iff] at hni
  push_neg at hni
  obtain ⟨a, b, hab, ha, hb⟩ := hni hnu
  -- units from norms
  have hunit : ∀ c : 𝓞 K, (QuadraticAlgebra.norm (φ c) = 1 ∨ QuadraticAlgebra.norm (φ c) = -1) →
      IsUnit c := by
    intro c hc
    let s : 𝓞 K := ⟨star (φ c), star_integral D (RingOfIntegers.isIntegral_coe c)⟩
    have hs : φ s = star (φ c) := rfl
    have hcs : φ c * star (φ c) = algebraMap ℚ K (QuadraticAlgebra.norm (φ c)) :=
      (algebraMap_norm_eq_mul_star _).symm
    rcases hc with h | h
    · refine isUnit_iff_exists_inv.mpr ⟨s, hφinj ?_⟩
      rw [map_mul, hs, hcs, h, map_one, map_one]
    · refine isUnit_iff_exists_inv.mpr ⟨-s, hφinj ?_⟩
      rw [map_mul, map_neg, hs, mul_neg, hcs, h, map_one, map_neg, map_one, neg_neg]
  obtain ⟨Xa, Va, Na, -, -, hNa, hrel⟩ := coords D m hm hDm (RingOfIntegers.isIntegral_coe a)
  obtain ⟨Xb, Vb, Nb, -, -, hNb, -⟩ := coords D m hm hDm (RingOfIntegers.isIntegral_coe b)
  have habK : (r : K) = φ a * φ b := by
    rw [← hρK, hab, map_mul]
  have hNab : Na * Nb = (r : ℤ) ^ 2 := by
    have : (Na : ℚ) * Nb = (r : ℚ) ^ 2 := by
      rw [hNa, hNb, ← map_mul, ← habK, QuadraticAlgebra.norm_natCast]
    exact_mod_cast this
  have hNa1 : Na ≠ 1 ∧ Na ≠ -1 := by
    constructor <;> intro h <;> apply ha <;> apply hunit
    · left; rw [← hNa, h]; simp
    · right; rw [← hNa, h]; simp
  have hNb1 : Nb ≠ 1 ∧ Nb ≠ -1 := by
    constructor <;> intro h <;> apply hb <;> apply hunit
    · left; rw [← hNb, h]; simp
    · right; rw [← hNb, h]; simp
  refine ⟨2 * Xa, Va, ?_⟩
  rcases int_fact Na Nb r hr hNab hNa1 hNb1 with h | h
  · left; rw [hrel, h]
  · right; rw [hrel, h]; ring

end alg




lemma exists_nonsq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ a : ℕ, a.Coprime p ∧ ¬IsSquare ((a : ℤ) : ZMod p) := by
  have := Fact.mk hp
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  refine ⟨b.val, ?_, ?_⟩
  · have hb0 : b ≠ 0 := by rintro rfl; exact hb ⟨0, by simp⟩
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    apply hb0
    rw [← ZMod.natCast_zmod_val b]
    exact (ZMod.natCast_eq_zero_iff _ _).2 h
  · simpa using hb

lemma crt_step (p n k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p.Coprime n)
    (hk : k.Coprime n) :
    ∃ k' : ℕ, k'.Coprime (p * n) ∧ k' ≡ k [MOD n] ∧ ¬IsSquare ((k' : ℤ) : ZMod p) := by
  obtain ⟨a, ha, hsq⟩ := exists_nonsq p hp hp2
  obtain ⟨k', hk1, hk2⟩ := Nat.chineseRemainder hpn a k
  refine ⟨k', ?_, hk2, ?_⟩
  · apply Nat.Coprime.mul_right
    · rw [Nat.Coprime, hk1.gcd_eq]; exact ha
    · rw [Nat.Coprime, hk2.gcd_eq]; exact hk
  · have : ((k' : ℤ) : ZMod p) = ((a : ℤ) : ZMod p) := by
      push_cast; exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hk1
    rwa [this]

lemma exists_prime_modEq (n k N : ℕ) (hn : 0 < n) (hk : k.Coprime n) :
    ∃ r, N < r ∧ r.Prime ∧ r ≡ k [MOD n] := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r, hrN, hr, hrk⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime k n).2 hk) N
  exact ⟨r, hrN, hr, (ZMod.natCast_eq_natCast_iff _ _ _).1 hrk⟩

lemma nonsq_transfer (p a b : ℕ) (h : a ≡ b [MOD p]) (hb : ¬IsSquare ((b : ℤ) : ZMod p)) :
    ¬IsSquare ((a : ℤ) : ZMod p) := by
  have : ((a : ℤ) : ZMod p) = ((b : ℤ) : ZMod p) := by
    push_cast; exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  rwa [this]

lemma jac_eq_neg_one (p r : ℕ) (hp : p.Prime) (h : ¬IsSquare ((r : ℤ) : ZMod p)) :
    jacobiSym r p = -1 := by
  have := Fact.mk hp
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_neg_one_iff p).2 h

lemma jac_eq_one_of_modEq (B r : ℕ) (h : r ≡ 1 [MOD B]) : jacobiSym r B = 1 := by
  rw [jacobiSym.mod_left' (a₂ := 1)]
  · exact jacobiSym.one_left B
  · have := h
    unfold Nat.ModEq at this
    have h2 : ((r % B : ℕ) : ℤ) = ((1 % B : ℕ) : ℤ) := by rw [this]
    push_cast at h2
    exact h2

lemma sq_of_jac (D r : ℕ) (hr : r.Prime) (hD : 0 < D) (hDr : D < r) (h : jacobiSym D r = 1) :
    IsSquare ((D : ℤ) : ZMod r) := by
  have := Fact.mk hr
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  refine (legendreSym.eq_one_iff r ?_).1 h
  intro h0
  have : (r : ℤ) ∣ (D : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0
  have : r ∣ D := by exact_mod_cast this
  exact absurd (Nat.le_of_dvd hD this) (by omega)

lemma neg_nonsq_one (p r : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : ¬IsSquare ((r : ℤ) : ZMod p)) : ¬IsSquare ((-(r : ℤ) : ℤ) : ZMod p) := by
  have := Fact.mk hp
  obtain ⟨i, hi⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (by omega : p % 4 ≠ 3)
  rintro ⟨y, hy⟩
  apply h
  refine ⟨i * y, ?_⟩
  push_cast at hy ⊢
  linear_combination (-1 : ZMod p) * hy + y * y * hi

lemma neg_nonsq_three (q r : ℕ) (hq : q.Prime) (hq4 : q % 4 = 3) (h : r ≡ 1 [MOD q]) :
    ¬IsSquare ((-(r : ℤ) : ℤ) : ZMod q) := by
  have := Fact.mk hq
  have : ((r : ℤ) : ZMod q) = 1 := by
    push_cast; exact_mod_cast (ZMod.natCast_eq_natCast_iff r 1 q).2 h
  push_cast at this ⊢
  rw [this]
  intro hs
  exact (ZMod.exists_sq_eq_neg_one_iff.1 hs) hq4

lemma odd_of_dvd_odd {p m : ℕ} (hp : p.Prime) (hpm : p ∣ m) (hm : Odd m) : p ≠ 2 := by
  rintro rfl
  exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 hpm)

lemma coprime_of_sqfree {p n : ℕ} (hp : p.Prime) (h : Squarefree (p * n)) : p.Coprime n := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  rintro ⟨c, rfl⟩
  have := h p ⟨c, by ring⟩
  exact hp.not_isUnit this

-- Case D = m or D = 4 m with m = p * s * B.
lemma build_two (D p s B : ℕ) (hp : p.Prime) (hs : s.Prime)
    (hsq : Squarefree (p * s * B)) (hodd : Odd (p * s * B))
    (hD : D = p * s * B ∨ D = 4 * (p * s * B)) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ IsSquare ((D : ℤ) : ZMod r) ∧ ¬IsSquare ((r : ℤ) : ZMod p) ∧
      ¬IsSquare ((r : ℤ) : ZMod s) ∧ r ≡ 1 [MOD B] := by
  have hp2 : p ≠ 2 := odd_of_dvd_odd hp ⟨s * B, by ring⟩ hodd
  have hs2 : s ≠ 2 := odd_of_dvd_odd hs ⟨p * B, by ring⟩ hodd
  have hBodd : Odd B := Nat.Odd.of_mul_right hodd
  have hB0 : 0 < B := hBodd.pos
  have hpsB : p.Coprime (s * B) := coprime_of_sqfree hp (by rw [← mul_assoc]; exact hsq)
  have hspB : s.Coprime (p * B) :=
    coprime_of_sqfree hs (by convert hsq using 1; ring)
  have hp8 : p.Coprime 8 := by
    rw [show (8:ℕ) = 2 ^ 3 by norm_num]
    exact Nat.Coprime.pow_right 3 ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
  have hs8 : s.Coprime 8 := by
    rw [show (8:ℕ) = 2 ^ 3 by norm_num]
    exact Nat.Coprime.pow_right 3 ((Nat.coprime_primes hs Nat.prime_two).2 hs2)
  have hsp : s.Coprime p := Nat.Coprime.coprime_dvd_right ⟨B, rfl⟩ hspB
  have hpB : p.Coprime B := Nat.Coprime.coprime_dvd_right ⟨s, by ring⟩ hpsB
  have hsB : s.Coprime B := Nat.Coprime.coprime_dvd_right ⟨p, by ring⟩ hspB
  -- step 1: nonresidue at p, 1 mod 8B
  obtain ⟨k1, hk1c, hk1m, hk1p⟩ := crt_step p (8 * B) 1 hp hp2
    (Nat.Coprime.mul_right hp8 hpB) (Nat.coprime_one_left _)
  -- step 2: nonresidue at s
  obtain ⟨k2, hk2c, hk2m, hk2s⟩ := crt_step s (p * (8 * B)) k1 hs hs2
    (Nat.Coprime.mul_right hsp (Nat.Coprime.mul_right hs8 hsB)) hk1c
  obtain ⟨r, hrN, hr, hrk⟩ := exists_prime_modEq (s * (p * (8 * B))) k2 D
    (by have := hp.pos; have := hs.pos; positivity) hk2c
  have hr_s : r ≡ k2 [MOD s] := hrk.of_mul_right _
  have hr_p8B : r ≡ k1 [MOD p * (8 * B)] := (hrk.of_mul_left _).trans hk2m
  have hr_p : r ≡ k1 [MOD p] := hr_p8B.of_mul_right _
  have hr_8B : r ≡ 1 [MOD 8 * B] := (hr_p8B.of_mul_left _).trans hk1m
  have hr8 : r ≡ 1 [MOD 8] := hr_8B.of_mul_right _
  have hrB : r ≡ 1 [MOD B] := hr_8B.of_mul_left _
  have hr8' : r % 8 = 1 := hr8
  have hrnp : ¬IsSquare ((r : ℤ) : ZMod p) := nonsq_transfer p r k1 hr_p hk1p
  have hrns : ¬IsSquare ((r : ℤ) : ZMod s) := nonsq_transfer s r k2 hr_s hk2s
  refine ⟨r, hr, by omega, ?_, hrnp, hrns, hrB⟩
  have hD0 : 0 < D := by
    have := hodd.pos
    rcases hD with h | h <;> omega
  apply sq_of_jac D r hr hD0 hrN
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero s := ⟨hs.ne_zero⟩
  have : NeZero B := ⟨hB0.ne'⟩
  have hrodd : Odd r := by rw [Nat.odd_iff]; omega
  have hm : jacobiSym ((p * s * B : ℕ) : ℤ) r = 1 := by
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hodd]
    rw [jacobiSym.mul_right, jacobiSym.mul_right, jac_eq_neg_one p r hp hrnp,
      jac_eq_neg_one s r hs hrns, jac_eq_one_of_modEq B r hrB]
    norm_num
  rcases hD with h | h
  · rw [h]; exact hm
  · rw [h]; push_cast
    rw [jacobiSym.mul_left]
    have h4 : jacobiSym 4 r = 1 := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
      apply jacobiSym.sq_one'
      have : Int.gcd 2 r = Nat.gcd 2 r := rfl
      rw [this, Nat.Coprime.gcd_eq_one]
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hr]
      intro h2
      have := Nat.le_of_dvd (by norm_num) h2
      have := hr.two_le
      interval_cases r <;> simp_all
    rw [h4, one_mul]
    push_cast at hm
    exact hm

-- Case D = 8 m with m = p * B.
lemma build_one (D p B : ℕ) (hp : p.Prime) (hsq : Squarefree (p * B)) (hodd : Odd (p * B))
    (hD : D = 8 * (p * B)) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ IsSquare ((D : ℤ) : ZMod r) ∧ ¬IsSquare ((r : ℤ) : ZMod p) ∧
      r ≡ 1 [MOD B] := by
  have hp2 : p ≠ 2 := odd_of_dvd_odd hp ⟨B, rfl⟩ hodd
  have hBodd : Odd B := Nat.Odd.of_mul_right hodd
  have hB0 : 0 < B := hBodd.pos
  have hpB : p.Coprime B := coprime_of_sqfree hp hsq
  have hp8 : p.Coprime 8 := by
    rw [show (8:ℕ) = 2 ^ 3 by norm_num]
    exact Nat.Coprime.pow_right 3 ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
  have h8B : Nat.Coprime 8 B := by
    rw [show (8:ℕ) = 2 ^ 3 by norm_num]
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left]; exact hBodd
  obtain ⟨k0, hk08, hk0B⟩ := Nat.chineseRemainder h8B 5 1
  have hk0c : k0.Coprime (8 * B) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.Coprime, hk08.gcd_eq]; norm_num
    · rw [Nat.Coprime, hk0B.gcd_eq]; exact Nat.gcd_one_left _
  obtain ⟨k1, hk1c, hk1m, hk1p⟩ := crt_step p (8 * B) k0 hp hp2
    (Nat.Coprime.mul_right hp8 hpB) hk0c
  obtain ⟨r, hrN, hr, hrk⟩ := exists_prime_modEq (p * (8 * B)) k1 D
    (by have := hp.pos; positivity) hk1c
  have hr_p : r ≡ k1 [MOD p] := hrk.of_mul_right _
  have hr_8B : r ≡ k0 [MOD 8 * B] := (hrk.of_mul_left _).trans hk1m
  have hr8 : r ≡ 5 [MOD 8] := (hr_8B.of_mul_right _).trans hk08
  have hrB : r ≡ 1 [MOD B] := (hr_8B.of_mul_left _).trans hk0B
  have hr8' : r % 8 = 5 := hr8
  have hrnp : ¬IsSquare ((r : ℤ) : ZMod p) := nonsq_transfer p r k1 hr_p hk1p
  refine ⟨r, hr, by omega, ?_, hrnp, hrB⟩
  have hD0 : 0 < D := by
    rw [hD]; have := hp.pos; positivity
  apply sq_of_jac D r hr hD0 hrN
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero B := ⟨hB0.ne'⟩
  have hrodd : Odd r := by rw [Nat.odd_iff]; omega
  have hm : jacobiSym ((p * B : ℕ) : ℤ) r = -1 := by
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four (by omega) hodd]
    rw [jacobiSym.mul_right, jac_eq_neg_one p r hp hrnp, jac_eq_one_of_modEq B r hrB]
    norm_num
  have h2 : jacobiSym 2 r = -1 := by
    rw [jacobiSym.at_two hrodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have : r % 2 = 1 := by omega
    simp [this, hr8']
  have h4 : jacobiSym 4 r = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    apply jacobiSym.sq_one'
    have : Int.gcd 2 r = Nat.gcd 2 r := rfl
    rw [this]
    exact (Nat.coprime_two_left.2 hrodd)
  rw [hD]; push_cast
  rw [show (8 : ℤ) * (p * B) = 2 * 4 * ((p * B : ℕ) : ℤ) by push_cast; ring]
  rw [jacobiSym.mul_left, jacobiSym.mul_left, h2, h4, hm]
  norm_num


lemma prime_factor_mod4 {p m : ℕ} (hp : p.Prime) (hpm : p ∣ m) (hm : Odd m) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have h2 := odd_of_dvd_odd hp hpm hm
  rcases Nat.Prime.eq_two_or_odd hp with h | h
  · exact absurd h h2
  · omega

lemma classify (m : ℕ) (hodd : Odd m) :
    m = 1 ∨ (m.Prime ∧ m % 4 = 3) ∨ (m.Prime ∧ m % 4 = 1) ∨
    (∃ p q, p.Prime ∧ q.Prime ∧ m = p * q ∧ p % 4 = 3 ∧ q % 4 = 3) ∨
    (∃ p s B, p.Prime ∧ s.Prime ∧ m = p * s * B ∧ p % 4 = 1) ∨
    (∃ p s B q, p.Prime ∧ s.Prime ∧ m = p * s * B ∧ q.Prime ∧ q ∣ B ∧ q % 4 = 3) := by
  by_cases h1 : m = 1
  · exact Or.inl h1
  by_cases hex : ∃ p, p.Prime ∧ p ∣ m ∧ p % 4 = 1
  · obtain ⟨p, hp, ⟨m1, hm1⟩, hp4⟩ := hex
    by_cases hm1' : m1 = 1
    · subst hm1'
      rw [hm1, mul_one]
      exact Or.inr (Or.inr (Or.inl ⟨hp, hp4⟩))
    · obtain ⟨s, hs, ⟨B, hB⟩⟩ := Nat.exists_prime_and_dvd hm1'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨p, s, B, hp, hs, by rw [hm1, hB]; ring, hp4⟩))))
  · push_neg at hex
    have h3 : ∀ q, q.Prime → q ∣ m → q % 4 = 3 := by
      intro q hq hqm
      rcases prime_factor_mod4 hq hqm hodd with h | h
      · exact absurd h (hex q hq hqm)
      · exact h
    obtain ⟨p, hp, ⟨m1, hm1⟩⟩ := Nat.exists_prime_and_dvd h1
    by_cases hm1' : m1 = 1
    · subst hm1'
      have hpm : p ∣ m := ⟨1, hm1⟩
      rw [hm1, mul_one]
      exact Or.inr (Or.inl ⟨hp, h3 p hp hpm⟩)
    · obtain ⟨s, hs, ⟨B, hB⟩⟩ := Nat.exists_prime_and_dvd hm1'
      by_cases hB1 : B = 1
      · subst hB1
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨p, s, hp, hs, by rw [hm1, hB, mul_one],
          h3 p hp ⟨m1, hm1⟩, h3 s hs ⟨p, by rw [hm1, hB]; ring⟩⟩)))
      · obtain ⟨q, hq, hqB⟩ := Nat.exists_prime_and_dvd hB1
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨p, s, B, q, hp, hs, by rw [hm1, hB]; ring, hq, hqB, h3 q hq ?_⟩))))
        rw [hm1, hB]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hqB _) _

lemma fd_form (D : ℕ) (h : IsFundamentalDiscriminant D) :
    ∃ m, Squarefree m ∧ (D = m ∨ D = 4 * m) := by
  obtain ⟨-, ⟨-, hsq⟩ | ⟨h4, -, hsq⟩⟩ := h
  · exact ⟨D, hsq, Or.inl rfl⟩
  · exact ⟨D / 4, hsq, Or.inr (Nat.mul_div_cancel' h4).symm⟩

-- the two-prime construction, shared by the cases D = m and D = 4 m
lemma case_two (D m : ℕ) (hsq : Squarefree m) (hodd : Odd m) (hDm : D = m ∨ D = 4 * m)
    (hc : (∃ p s B, p.Prime ∧ s.Prime ∧ m = p * s * B ∧ p % 4 = 1) ∨
      (∃ p s B q, p.Prime ∧ s.Prime ∧ m = p * s * B ∧ q.Prime ∧ q ∣ B ∧ q % 4 = 3)) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ IsSquare ((D : ℤ) : ZMod r) ∧
      (∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ D ∧ ¬IsSquare ((r : ℤ) : ZMod p)) ∧
      (∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ D ∧ ¬IsSquare ((-(r : ℤ) : ℤ) : ZMod q)) := by
  have hmD : m ∣ D := by
    rcases hDm with h | h
    · exact ⟨1, by rw [h, mul_one]⟩
    · exact ⟨4, by rw [h, mul_comm]⟩
  rcases hc with ⟨p, s, B, hp, hs, h, hp4⟩ | ⟨p, s, B, q, hp, hs, h, hq, hqB, hq4⟩
  · obtain ⟨r, hr, hr2, hsqD, hrp, -, -⟩ := build_two D p s B hp hs (by rw [← h]; exact hsq)
      (by rw [← h]; exact hodd) (by rw [← h]; exact hDm)
    have hpm : p ∣ m := ⟨s * B, by rw [h]; ring⟩
    have hp2 := odd_of_dvd_odd hp hpm hodd
    exact ⟨r, hr, hr2, hsqD, ⟨p, hp, hp2, hpm.trans hmD, hrp⟩,
      ⟨p, hp, hp2, hpm.trans hmD, neg_nonsq_one p r hp hp4 hrp⟩⟩
  · obtain ⟨r, hr, hr2, hsqD, hrp, -, hrB⟩ := build_two D p s B hp hs (by rw [← h]; exact hsq)
      (by rw [← h]; exact hodd) (by rw [← h]; exact hDm)
    have hpm : p ∣ m := ⟨s * B, by rw [h]; ring⟩
    have hqm : q ∣ m := by rw [h]; exact Dvd.dvd.mul_left hqB _
    exact ⟨r, hr, hr2, hsqD, ⟨p, hp, odd_of_dvd_odd hp hpm hodd, hpm.trans hmD, hrp⟩,
      ⟨q, hq, odd_of_dvd_odd hq hqm hodd, hqm.trans hmD,
        neg_nonsq_three q r hq hq4 (hrB.of_dvd hqB)⟩⟩

lemma choose_r (D : ℕ) (hfd : IsFundamentalDiscriminant D) (hnpp : ¬IsPrimePow D)
    (hB : ¬∃ u v, D = u * v ∧ IsBrownFactor u ∧ IsBrownFactor v) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ IsSquare ((D : ℤ) : ZMod r) ∧
      (∃ p, p.Prime ∧ p ≠ 2 ∧ p ∣ D ∧ ¬IsSquare ((r : ℤ) : ZMod p)) ∧
      (∃ q, q.Prime ∧ q ≠ 2 ∧ q ∣ D ∧ ¬IsSquare ((-(r : ℤ) : ℤ) : ZMod q)) := by
  obtain ⟨hD1, ⟨hD4, hsq⟩ | ⟨h4, hmod, hsq⟩⟩ := hfd
  · have hodd : Odd D := Nat.odd_iff.2 (by omega)
    rcases classify D hodd with h | ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨p, q, hp, hq, h, hp4, hq4⟩ | hc | hc
    · omega
    · exact absurd hp.isPrimePow hnpp
    · exact absurd hp.isPrimePow hnpp
    · exact absurd ⟨p, q, h, Or.inr (Or.inr ⟨hp, hp4⟩), Or.inr (Or.inr ⟨hq, hq4⟩)⟩ hB
    · exact case_two D D hsq hodd (Or.inl rfl) (Or.inl hc)
    · exact case_two D D hsq hodd (Or.inl rfl) (Or.inr hc)
  rcases hmod with hm2 | hm3
  · -- D = 8 m with m odd
    obtain ⟨k, hk⟩ : ∃ k, k = D / 4 / 2 := ⟨_, rfl⟩
    have hDm : D = 8 * k := by omega
    have hodd : Odd k := Nat.odd_iff.2 (by omega)
    have hsqm : Squarefree k := Squarefree.squarefree_of_dvd ⟨2, by omega⟩ hsq
    have hmD : k ∣ D := ⟨8, by rw [hDm, mul_comm]⟩
    rcases classify k hodd with h | ⟨hp, hp4⟩ | ⟨hp, hp4⟩ |
        ⟨p, q, hp, hq, h, hp4, hq4⟩ | ⟨p, s, B, hp, hs, h, hp4⟩ |
        ⟨p, s, B, q, hp, hs, h, hq, hqB, hq4⟩
    · exfalso
      apply hnpp
      rw [hDm, h]
      exact ⟨2, 3, Nat.prime_two.prime, by norm_num, by norm_num⟩
    · exact absurd ⟨8, k, hDm, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨hp, hp4⟩)⟩ hB
    · obtain ⟨r, hr, hr2, hsqD, hrp, -⟩ := build_one D k 1 hp (by rw [mul_one]; exact hsqm)
        (by rw [mul_one]; exact hodd) (by rw [mul_one]; exact hDm)
      have hp2 := odd_of_dvd_odd hp dvd_rfl hodd
      exact ⟨r, hr, hr2, hsqD, ⟨k, hp, hp2, hmD, hrp⟩,
        ⟨k, hp, hp2, hmD, neg_nonsq_one _ r hp hp4 hrp⟩⟩
    · obtain ⟨r, hr, hr2, hsqD, hrp, hrB⟩ := build_one D p q hp (by rw [← h]; exact hsqm)
        (by rw [← h]; exact hodd) (by rw [← h]; exact hDm)
      have hpm : p ∣ k := ⟨q, h⟩
      have hqm : q ∣ k := ⟨p, by rw [h, mul_comm]⟩
      exact ⟨r, hr, hr2, hsqD, ⟨p, hp, odd_of_dvd_odd hp hpm hodd, hpm.trans hmD, hrp⟩,
        ⟨q, hq, odd_of_dvd_odd hq hqm hodd, hqm.trans hmD,
          neg_nonsq_three q r hq hq4 (hrB.of_dvd dvd_rfl)⟩⟩
    · obtain ⟨r, hr, hr2, hsqD, hrp, -⟩ := build_one D p (s * B) hp
        (by rw [← mul_assoc, ← h]; exact hsqm) (by rw [← mul_assoc, ← h]; exact hodd)
        (by rw [hDm, h]; ring)
      have hpm : p ∣ k := ⟨s * B, by rw [h]; ring⟩
      have hp2 := odd_of_dvd_odd hp hpm hodd
      exact ⟨r, hr, hr2, hsqD, ⟨p, hp, hp2, hpm.trans hmD, hrp⟩,
        ⟨p, hp, hp2, hpm.trans hmD, neg_nonsq_one p r hp hp4 hrp⟩⟩
    · obtain ⟨r, hr, hr2, hsqD, hrp, hrB⟩ := build_one D p (s * B) hp
        (by rw [← mul_assoc, ← h]; exact hsqm) (by rw [← mul_assoc, ← h]; exact hodd)
        (by rw [hDm, h]; ring)
      have hpm : p ∣ k := ⟨s * B, by rw [h]; ring⟩
      have hqsB : q ∣ s * B := Dvd.dvd.mul_left hqB _
      have hqm : q ∣ k := by rw [h, mul_assoc]; exact Dvd.dvd.mul_left hqsB _
      exact ⟨r, hr, hr2, hsqD, ⟨p, hp, odd_of_dvd_odd hp hpm hodd, hpm.trans hmD, hrp⟩,
        ⟨q, hq, odd_of_dvd_odd hq hqm hodd, hqm.trans hmD,
          neg_nonsq_three q r hq hq4 (hrB.of_dvd hqsB)⟩⟩
  · -- D = 4 m with m = 3 mod 4
    have hDm : D = 4 * (D / 4) := (Nat.mul_div_cancel' h4).symm
    have hodd : Odd (D / 4) := Nat.odd_iff.2 (by omega)
    rcases classify (D / 4) hodd with h | ⟨hp, hp4⟩ | ⟨hp, hp4⟩ |
        ⟨p, q, hp, hq, h, hp4, hq4⟩ | hc | hc
    · omega
    · exact absurd ⟨4, D / 4, hDm, Or.inl rfl, Or.inr (Or.inr ⟨hp, hp4⟩)⟩ hB
    · omega
    · exfalso
      rw [h, Nat.mul_mod, hp4, hq4] at hm3
      norm_num at hm3
    · exact case_two D (D / 4) hsq hodd (Or.inr hDm) (Or.inl hc)
    · exact case_two D (D / 4) hsq hodd (Or.inr hDm) (Or.inr hc)

lemma sq_of_eq (D r p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpD : p ∣ D) (A V ε : ℤ)
    (h : A ^ 2 - D * V ^ 2 = 16 * (ε * r)) : IsSquare (((ε * r : ℤ)) : ZMod p) := by
  have := Fact.mk hp
  have hD : ((D : ℤ) : ZMod p) = 0 := by
    push_cast; exact (ZMod.natCast_eq_zero_iff _ _).2 hpD
  have h' := congrArg (Int.cast : ℤ → ZMod p) h
  push_cast at h' hD
  rw [hD] at h'
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h0
    have : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have h2 : p ∣ 2 ^ 2 := by simpa using this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h2))
  refine ⟨A / 4, ?_⟩
  push_cast
  field_simp
  linear_combination -h'

end OMA.A327297

theorem OMA.solution : type_of% @OMA.S_oeis_a327297.main := by
  intro D hfd hnpp _ hpid
  by_contra hB
  obtain ⟨m, hm, hDm⟩ := OMA.A327297.fd_form D hfd
  obtain ⟨r, hr, hr2, ⟨y, hy⟩, ⟨p, hp, hp2, hpD, hpr⟩, ⟨q, hq, hq2, hqD, hqr⟩⟩ :=
    OMA.A327297.choose_r D hfd hnpp hB
  have := Fact.mk hr
  have hx : (r : ℤ) ∣ (y.val : ℤ) ^ 2 - D := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hy ⊢
    rw [ZMod.natCast_zmod_val, hy]
    ring
  obtain ⟨A, V, h | h⟩ := OMA.A327297.alg D m hm hDm r hr hr2 _ hx
  · apply hpr
    have := OMA.A327297.sq_of_eq D r p hp hp2 hpD A V 1 (by rw [h]; ring)
    simpa using this
  · apply hqr
    have := OMA.A327297.sq_of_eq D r q hq hq2 hqD A V (-1) (by rw [h]; ring)
    simpa using this
