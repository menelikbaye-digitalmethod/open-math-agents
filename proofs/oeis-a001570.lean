import OMAStatements.S_oeis_a001570

namespace CenteredHexagonalPowers

/-- Power sums of a conjugate pair with trace u and norm v. -/
def D (u v : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => u
  | n + 2 => u * D u v (n+1) - v * D u v n

lemma D_as_sum {R : Type*} [CommRing R] (u v : ℤ) (a b : R)
    (hu : (u:R) = a+b) (hv : (v:R) = a*b) (n : ℕ) :
    (D u v n : R) = a^n + b^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [D]
  | one => simpa [D] using hu
  | more n h₀ h₁ =>
    rw [D, Int.cast_sub, Int.cast_mul, Int.cast_mul, hu, hv, h₀, h₁]
    ring

lemma dvd_D_odd (u v : ℤ) (t : ℕ) : u ∣ D u v (2*t+1) := by
  induction t with
  | zero => simp [D]
  | succ t ih =>
    rw [show 2*(t+1)+1=(2*t+1)+2 by omega, D]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

/-- The terms of degree at most one in the norm parameter. -/
lemma D_expansion (u v : ℤ) (n : ℕ) :
    ∃ z : ℤ, D u v (n+2) = u^(n+2) - (n+2 : ℤ)*u^n*v + v^2*z := by
  let P (m : ℕ) := ∃ z : ℤ, D u v (m+2) = u^(m+2) - (m+2 : ℤ)*u^m*v + v^2*z
  have both : ∀ m, P m ∧ P (m+1) := by
    intro m
    induction m with
    | zero =>
      constructor <;> refine ⟨0, ?_⟩ <;> norm_num [D] <;> ring
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨x, hx⟩ := ih.1
      obtain ⟨y, hy⟩ := ih.2
      refine ⟨u*y - v*x + (m+2 : ℤ)*u^m, ?_⟩
      change u * D u v ((m+1)+2) - v * D u v (m+2) = _
      rw [hy, hx]
      push_cast
      simp only [pow_succ]
      ring
  exact (both n).1

/-- An odd prime trace equal to one excludes a nontrivial square norm. -/
lemma odd_prime_endgame (u : ℤ) (w p : ℕ) (hw : 2 ≤ w) (hp : p.Prime) (hpo : Odd p) :
    D u ((w:ℤ)^2) p ≠ 1 := by
  intro h
  obtain ⟨t, ht⟩ := hpo
  have hd := dvd_D_odd u ((w:ℤ)^2) t
  rw [← ht, h] at hd
  obtain ⟨a, ha⟩ := hd
  have he := Int.mul_eq_one_iff_eq_one_or_neg_one.mp ha.symm
  have hge := hp.two_le
  have hp2 : (p-2)+2 = p := by omega
  obtain ⟨z, hz⟩ := D_expansion u ((w:ℤ)^2) (p-2)
  rw [hp2, h] at hz
  have hcast : ((p-2 : ℕ):ℤ) + 2 = (p:ℤ) := by omega
  rw [hcast] at hz
  have wpos : (0:ℤ) < w := by omega
  rcases he with he | he
  · rw [he.1] at hz
    simp only [one_pow, mul_one] at hz
    have hh : (w:ℤ)^2 * ((p:ℤ) - (w:ℤ)^2*z) = 0 := by nlinarith only [hz]
    have hv : (w:ℤ)^2 ≠ 0 := by positivity
    have hf := (mul_eq_zero.mp hh).resolve_left hv
    have hdiv : (w:ℤ)^2 ∣ p := ⟨z, by linarith⟩
    have hn : w^2 ∣ p := by exact_mod_cast hdiv
    have wd : w ∣ p := dvd_trans (by exact ⟨w, by ring⟩ : w ∣ w^2) hn
    rcases hp.eq_one_or_self_of_dvd w wd with hw1 | hwp
    · omega
    · have hle := Nat.le_of_dvd hp.pos hn
      nlinarith
  · rw [he.1, (show Odd p from ⟨t, ht⟩).neg_one_pow] at hz
    have hdiv : (w:ℤ)^2 ∣ 2 := ⟨(w:ℤ)^2*z - (p:ℤ)*(-1)^(p-2), by nlinarith only [hz]⟩
    have hle := Int.le_of_dvd (by decide : (0:ℤ)<2) hdiv
    have hw2 : (2:ℤ) ≤ w := by exact_mod_cast hw
    nlinarith

/-- An odd norm with fourth trace equal to either unit sign must be one. -/
lemma quartic_endgame (u v : ℤ) (hv : Odd v) (h : D u v 4 = 1 ∨ D u v 4 = -1) :
    v = 1 := by
  have he : D u v 4 = u^4 - 4*u^2*v + 2*v^2 := by norm_num [D]; ring
  rw [he] at h
  have huo : Odd u := by
    rcases Int.even_or_odd u with ⟨s, hs⟩ | ho
    · rw [hs] at h
      rcases h with h | h <;> ring_nf at h <;> omega
    · exact ho
  obtain ⟨r, hr⟩ := huo
  have hn : u^4 - 4*u^2*v + 2*v^2 = -1 := by
    rcases h with h | h
    · obtain ⟨s,hs⟩ := hv
      rw [hr, hs] at h
      ring_nf at h
      omega
    · exact h
  let m := r*(r+1)
  have hr2 : u^2 = 4*m+1 := by rw [hr]; dsimp [m]; ring
  have hc : IsCoprime (4*m) (2*m+1) :=
    ⟨-(m+1), 2*m+1, by ring⟩
  -- The quartic trace makes the product of these coprime integers a square.
  have hprod : (4*m)*(2*m+1) = (v-u^2)^2 := by
    rw [show u^4 = (u^2)^2 by ring, hr2] at hn
    rw [hr2]; nlinarith only [hn]
  obtain ⟨s, hs|hs⟩ := Int.sq_of_isCoprime hc hprod
  · have hg : (u-s)*(u+s)=1 := by nlinarith only [hr2,hs]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hg with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · have : u=1 := by omega
      rw [this] at hn; nlinarith [sq_nonneg (v-1)]
    · have : u = -1 := by omega
      rw [this] at hn; nlinarith [sq_nonneg (v-1)]
  · have hz : u=1 ∨ u = -1 := by
      have hle : u^2 ≤ 1 := by nlinarith [sq_nonneg s]
      have hpos : u ≠ 0 := by omega
      by_contra! hn
      rcases le_or_gt u 0 with h | h
      · have h₂ : (2:ℤ) ≤ -u := by omega
        nlinarith [mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) h₂]
      · have h₂ : (2:ℤ) ≤ u := by omega
        nlinarith [mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) h₂]
    rcases hz with hz|hz <;> rw [hz] at hn <;> nlinarith [sq_nonneg (v-1)]

open NumberField

section Units

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
variable {ζ : K}

lemma unit_cube_eq_one_or_neg_one (hζ : IsPrimitiveRoot ζ 3) (u : (𝓞 K)ˣ) :
    (u : 𝓞 K)^3 = 1 ∨ (u : 𝓞 K)^3 = -1 := by
  let η : (𝓞 K)ˣ := (hζ.toInteger_isPrimitiveRoot.isUnit (by decide)).unit
  have he : (η : 𝓞 K)^3 = 1 := hζ.toInteger_cube_eq_one
  have he2 : ((η : 𝓞 K)^2)^3 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, he, one_pow]
  have hm : u ∈ [1,-1,η,-η,η^2,-η^2] :=
    IsCyclotomicExtension.Rat.Three.Units.mem hζ u
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [he, he2, (show Odd 3 by decide).neg_pow]

lemma unit_absorb_prime (hζ : IsPrimitiveRoot ζ 3) (d : 𝓞 K) (u : (𝓞 K)ˣ) {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    d^p * (u : 𝓞 K) = (d * (u : 𝓞 K)^p)^p := by
  have h6 : (u : 𝓞 K)^6 = 1 := by
    rw [show 6 = 3 * 2 by decide, pow_mul]
    rcases unit_cube_eq_one_or_neg_one hζ u with h | h <;> simp [h]
  have h2 : ¬ 2 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hres : p % 6 = 1 ∨ p % 6 = 5 := by omega
  have hpp : (p * p) % 6 = 1 := by
    rw [Nat.mul_mod]
    rcases hres with h | h <;> simp [h]
  rw [mul_pow, ← pow_mul, pow_eq_pow_mod (p*p) h6, hpp, pow_one]

lemma unit_absorb_fourth (hζ : IsPrimitiveRoot ζ 3) (d : 𝓞 K) (u : (𝓞 K)ˣ) :
    (d * (u : 𝓞 K))^4 = d^4 * (u : 𝓞 K) ∨
    (d * (u : 𝓞 K))^4 = -(d^4 * (u : 𝓞 K)) := by
  rw [mul_pow, show (u : 𝓞 K)^4 = (u : 𝓞 K)^3 * u by ring]
  rcases unit_cube_eq_one_or_neg_one hζ u with h | h <;> simp [h]

lemma prime_unit_adjust (hζ : IsPrimitiveRoot ζ 3) (d : 𝓞 K) (e : (𝓞 K)ˣ) (p : ℕ)
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ g : 𝓞 K, g^p = d^p * (e : 𝓞 K) :=
  ⟨d * (e : 𝓞 K)^p, (unit_absorb_prime hζ d e hp hp5).symm⟩

lemma four_unit_adjust (hζ : IsPrimitiveRoot ζ 3) (d : 𝓞 K) (e : (𝓞 K)ˣ) :
    ∃ g : 𝓞 K, g^4 = d^4 * (e : 𝓞 K) ∨ g^4 = -(d^4 * (e : 𝓞 K)) :=
  ⟨d * (e : 𝓞 K), unit_absorb_fourth hζ d e⟩

end Units

open IsCyclotomicExtension
open scoped Classical

abbrev EK := CyclotomicField 3 ℚ
abbrev O := 𝓞 EK

instance : IsCyclotomicExtension {3} ℚ EK := CyclotomicField.isCyclotomicExtension 3 ℚ
instance : IsGalois ℚ EK := IsCyclotomicExtension.isGalois {3} ℚ EK
instance : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid EK

lemma field_data : ∃ (ζ : EK) (σ : Gal(EK/ℚ)), IsPrimitiveRoot ζ 3 ∧ σ ζ = ζ^2 := by
  let ζ := IsCyclotomicExtension.zeta 3 ℚ EK
  have zr : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ EK
  let σ : Gal(EK/ℚ) := IsCyclotomicExtension.fromZetaAut (zr.pow_of_coprime 2 (by decide))
    (Polynomial.cyclotomic.irreducible_rat (by decide))
  exact ⟨ζ, σ, zr, IsCyclotomicExtension.fromZetaAut_spec _ _⟩

variable {ζ : EK} {σ : Gal(EK/ℚ)}

lemma sigma_ne (zr : IsPrimitiveRoot ζ 3) (hσ : σ ζ = ζ^2) : σ ≠ 1 := by
  intro h
  have h1 : ζ = ζ^2 := by simpa [h] using hσ
  have hζ0 : ζ ≠ 0 := zr.ne_zero (by decide)
  have hp : ζ * (ζ-1) = 0 := by linear_combination -h1
  exact zr.ne_one (by decide) (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hζ0))

lemma gal_two (zr : IsPrimitiveRoot ζ 3) (hσ : σ ζ = ζ^2) : (Finset.univ : Finset Gal(EK/ℚ)) = {1, σ} := by
  classical
  apply Eq.symm
  apply Finset.eq_univ_of_card
  rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.Rat.finrank 3 EK]
  simp [Ne.symm (sigma_ne zr hσ), Nat.totient_prime Nat.prime_three]

lemma trace_norm (zr : IsPrimitiveRoot ζ 3) (hσ : σ ζ = ζ^2) (g : O) :
    ((Algebra.trace ℤ O g : ℤ) : EK) = (g:EK) + σ (g:EK) ∧
    ((Algebra.norm ℤ g : ℤ) : EK) = (g:EK) * σ (g:EK) := by
  classical
  constructor
  · have h := trace_eq_sum_automorphisms (K := ℚ) (g:EK)
    rw [gal_two zr hσ] at h
    simpa [← Algebra.coe_trace_int g, Ne.symm (sigma_ne zr hσ)] using h
  · have h := Algebra.norm_eq_prod_automorphisms (K := ℚ) (g:EK)
    rw [gal_two zr hσ] at h
    simpa [← Algebra.coe_norm_int g, Ne.symm (sigma_ne zr hσ)] using h

def alpha {R : Type*} [CommRing R] (η : R) (n : ℕ) : R := (n+1) + (2*n+1)*η

lemma alpha_mul (zr : IsPrimitiveRoot ζ 3) (n : ℕ) :
    alpha zr.toInteger n * (1-alpha zr.toInteger n) = 3*(n:O)*(n+1)+1 := by
  have hquad : zr.toInteger^2 + zr.toInteger + 1 = 0 :=
    IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one zr
  unfold alpha
  linear_combination -(2*(n:O)+1)^2 * hquad

lemma sigma_alpha (zr : IsPrimitiveRoot ζ 3) (hσ : σ ζ = ζ^2) (n : ℕ) :
    σ (↑(alpha zr.toInteger n : O) : EK) = 1-(↑(alpha zr.toInteger n : O) : EK) := by
  have hquad : ζ^2+ζ+1=0 := by simpa using zr.isRoot_cyclotomic (by decide)
  change σ (((n:EK)+1)+(2*(n:EK)+1)*ζ) = 1-(((n:EK)+1)+(2*(n:EK)+1)*ζ)
  simp only [map_add, map_natCast, map_mul, map_ofNat, map_one, hσ]
  linear_combination (2*(n:EK)+1)*hquad

lemma root_data (zr : IsPrimitiveRoot ζ 3) (hσ : σ ζ = ζ^2) (n k : ℕ) (s : ℤ) (hs : s^2=1) (g : O)
    (he : g^k = (s:O)*alpha zr.toInteger n) :
    D (Algebra.trace ℤ O g) (Algebra.norm ℤ g) k = s ∧
      (Algebra.norm ℤ g)^k = 3*(n:ℤ)*(n+1)+1 := by
  have hg : (g:EK)^k = (s:EK)*(↑(alpha zr.toInteger n : O) : EK) := by
    simpa only [map_pow, map_mul, map_intCast] using congrArg (algebraMap O EK) he
  have hg' := congrArg σ hg
  simp only [map_pow, map_mul, map_intCast, sigma_alpha zr hσ] at hg'
  have hss : (s:EK)^2 = 1 := by exact_mod_cast hs
  obtain ⟨ht,hn⟩ := trace_norm zr hσ g
  have hd := D_as_sum _ _ (g:EK) (σ (g:EK)) ht hn k
  have hm : (↑(alpha zr.toInteger n : O) : EK)*(1-(↑(alpha zr.toInteger n : O) : EK)) = 3*(n:EK)*(n+1)+1 := by
    simpa only [map_mul, map_sub, map_one, map_add, map_natCast, map_ofNat] using congrArg (algebraMap O EK) (alpha_mul zr n)
  constructor
  · apply Int.cast_injective (α := EK)
    rw [hd, hg, hg']; ring
  · apply Int.cast_injective (α := EK)
    push_cast
    rw [hn, mul_pow, hg, hg', ← hm]
    linear_combination (↑(alpha zr.toInteger n : O) : EK)*(1-(↑(alpha zr.toInteger n : O) : EK))*hss

/-- The complementary factors add to one, so each is a power up to a unit. -/
lemma root_associated (zr : IsPrimitiveRoot ζ 3) (n w k : ℕ) (h : 3*n*(n+1)+1 = w^k) :
    ∃ g : O, Associated (g^k) (alpha zr.toInteger n) := by
  apply exists_associated_pow_of_mul_eq_pow' (b:=1-alpha zr.toInteger n) (c:=(w:O))
  · exact ⟨1,1,by ring⟩
  · rw [alpha_mul zr]; exact_mod_cast h

lemma odd_center (n : ℕ) : Odd (3*(n:ℤ)*(n+1)+1) := by
  rcases Int.even_or_odd (n:ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨3*t*((n:ℤ)+1), by rw [ht]; ring⟩
  · exact ⟨3*(n:ℤ)*(t+1), by rw [ht]; ring⟩

lemma odd_exclusion (n w p : ℕ) (hw : 2 ≤ w) (hp : p.Prime) (hp5 : 5 ≤ p) :
    3*n*(n+1)+1 ≠ (w^2)^p := by
  intro h
  obtain ⟨ζ, σ, zr, hσ⟩ := field_data
  obtain ⟨d, e, he⟩ := root_associated zr n (w^2) p h
  obtain ⟨g, hg⟩ := prime_unit_adjust (hζ:=zr) d e p hp hp5
  rw [he] at hg
  obtain ⟨ht,hn⟩ := root_data zr hσ n p 1 (by norm_num) g (by simpa using hg)
  have hpo := hp.odd_of_ne_two (by omega)
  have heq : (Algebra.norm ℤ g)^p = ((w:ℤ)^2)^p :=
    hn.trans (by exact_mod_cast h)
  have hv := hpo.pow_injective heq
  rw [hv] at ht
  exact odd_prime_endgame _ w p hw hp hpo ht

lemma even_exclusion (n w : ℕ) (hw : 2 ≤ w) :
    3*n*(n+1)+1 ≠ w^4 := by
  intro h
  obtain ⟨ζ, σ, zr, hσ⟩ := field_data
  obtain ⟨d, e, he⟩ := root_associated zr n w 4 h
  obtain ⟨g, hg⟩ := four_unit_adjust (hζ:=zr) d e
  rw [he] at hg
  let v := Algebra.norm ℤ g
  let u := Algebra.trace ℤ O g
  have hh : (D u v 4 = 1 ∨ D u v 4 = -1) ∧ v^4 = 3*(n:ℤ)*(n+1)+1 := by
    rcases hg with hg | hg
    · obtain ⟨ht,hn⟩ := root_data zr hσ n 4 1 (by norm_num) g (by simpa using hg)
      exact ⟨Or.inl ht,hn⟩
    · obtain ⟨ht,hn⟩ := root_data zr hσ n 4 (-1) (by norm_num) g (by simpa using hg)
      exact ⟨Or.inr ht,hn⟩
  have hvo : Odd v := by
    rcases Int.even_or_odd v with ⟨r,hr⟩ | ho
    · obtain ⟨t,ht⟩ := odd_center n
      have hc := hh.2.trans ht
      rw [hr] at hc
      ring_nf at hc
      omega
    · exact ho
  have hv := quartic_endgame u v hvo hh.1
  have hlarge : 1 < w^4 := one_lt_pow₀ (by omega) (by decide)
  have hlast := hh.2
  rw [hv, one_pow] at hlast
  have hnat : 1 = 3*n*(n+1)+1 := by exact_mod_cast hlast
  omega

end CenteredHexagonalPowers

open CenteredHexagonalPowers

theorem OMA.solution : type_of% @OMA.S_oeis_a001570.main := by
  intro k hk hcenter hperfect
  by_contra hne
  have hkgt : 1 < k := by omega
  obtain ⟨n, hn⟩ := hcenter
  obtain ⟨a, b, hb, hab⟩ := hperfect
  obtain ⟨p, hp, t, ht⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  let w := a ^ t
  have hpow : k = w ^ p := by
    dsimp [w]
    rw [hab, ht, Nat.mul_comm p t, pow_mul]
  have hw : 2 ≤ w := by
    by_contra! h
    have hsmall : w = 0 ∨ w = 1 := by omega
    rcases hsmall with hz | ho
    · simp [hz, hp.ne_zero] at hpow
      omega
    · simp [ho] at hpow
      omega
  have hid : 3*n*(n+1)+1 = (w^2)^p := by
    calc
      _ = k^2 := hn.symm
      _ = (w^p)^2 := by rw [hpow]
      _ = w^(p*2) := (pow_mul w p 2).symm
      _ = w^(2*p) := congrArg (fun e => w^e) (Nat.mul_comm p 2)
      _ = (w^2)^p := pow_mul w 2 p
  by_cases hp2 : p = 2
  · subst p
    apply even_exclusion n w hw
    simpa only [← pow_mul] using hid
  by_cases hp3 : p = 3
  · subst p
    have hn0 : n ≠ 0 := by
      intro hz
      have hlarge : 1 < k^2 := one_lt_pow₀ hkgt (by decide)
      simp [hz] at hn
      omega
    -- The centered hexagonal number is the difference of consecutive cubes.
    apply fermatLastTheoremThree n (w^2) (n+1) hn0 (by positivity) (by omega)
    rw [← hid]
    ring
  have hp5 : 5 ≤ p := by
    have hmin := hp.two_le
    have hn4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  exact odd_exclusion n w p hw hp hp5 hid
