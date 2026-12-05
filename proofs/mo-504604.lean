import OMAStatements.S_mo_504604
import Mathlib

-- mo-504604: Conjecture A of MathOverflow question 504604 (posed there; statement credit jarrettbranch).
-- For a_0 = 0, a_1 = 1, a_n = f a_(n-1) + g a_(n-2) with f, g coprime in Z[x] and f g nonconstant,
-- a_n has at least tau(n) - 2 distinct irreducible factors.
-- Proof (agent F3, ptc-prover-bot). For a complex point z put P = f(z), Q = g(z). If Q is nonzero and
-- zeta P^2 + (1 + zeta)^2 Q = 0 for a primitive d-th root of unity zeta (d >= 2), the roots of
-- t^2 - P t - Q are zeta b and b, so a_m(z) = 0 exactly when d divides m (Binet form).
-- The polynomial H_d = zeta f^2 + (1 + zeta)^2 g is nonconstant for every d >= 2 except at most one
-- (two constant ones force g, then f, to be constant), so by the fundamental theorem of algebra each
-- such d | n has a witness point z_d (Q(z_d) = 0 would be a common root of f and g). Some irreducible
-- factor q_d of a_n vanishes at z_d; q_d divides a_d (otherwise q_d and a_d are coprime over Q[x] and
-- a Bezout identity evaluated at z_d gives 1 = 0), so q_d = q_e forces d | e and e | d.
-- Hence the number of distinct irreducible factors is at least tau(n) - 2.

namespace MO504604

open Polynomial OMA.S_mo_504604

/-- Binet form of the sequence evaluated at a complex point. -/
theorem binet (f g : ℤ[X]) (z α β : ℂ) (h1 : α + β = aeval z f) (h2 : α * β = -aeval z g) :
    ∀ n : ℕ, (α - β) * aeval z (a f g n) = α ^ n - β ^ n
  | 0 => by simp [a]
  | 1 => by simp [a]
  | n + 2 => by
    have e1 := binet f g z α β h1 h2 (n + 1)
    have e0 := binet f g z α β h1 h2 n
    have hf : aeval z f = α + β := h1.symm
    have hg : aeval z g = -(α * β) := by linear_combination h2
    rw [show a f g (n + 2) = f * a f g (n + 1) + g * a f g n from rfl, map_add, map_mul, map_mul,
      hf, hg]
    linear_combination (α + β) * e1 - α * β * e0

/-- A nonzero polynomial vanishing at `z` has a normalized irreducible factor vanishing at `z`. -/
theorem exists_factor_root {p : ℤ[X]} (hp : p ≠ 0) {z : ℂ} (hz : aeval z p = 0) :
    ∃ q ∈ UniqueFactorizationMonoid.normalizedFactors p, aeval z q = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hp
  have h1 : aeval z (UniqueFactorizationMonoid.normalizedFactors p).prod * aeval z (u : ℤ[X]) = 0 := by
    rw [← map_mul, hu, hz]
  have hu0 : aeval z (u : ℤ[X]) ≠ 0 := (u.isUnit.map (aeval z)).ne_zero
  have h2 : aeval z (UniqueFactorizationMonoid.normalizedFactors p).prod = 0 :=
    (mul_eq_zero.mp h1).resolve_right hu0
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h2
  obtain ⟨q, hq, hq0⟩ := h2
  exact ⟨q, hq, hq0⟩

/-- An irreducible `q` not dividing `h` has no complex root in common with `h`. -/
theorem eval_ne_of_not_dvd {q h : ℤ[X]} (hq : Irreducible q) (hnd : ¬ q ∣ h) {z : ℂ}
    (hz : aeval z q = 0) : aeval z h ≠ 0 := by
  intro hh
  have hdeg : q.natDegree ≠ 0 := by
    intro h0
    have hc := eq_C_of_natDegree_eq_zero h0
    rw [hc] at hz hq
    have hz' : q.coeff 0 = 0 := by simpa using hz
    rw [hz', map_zero] at hq
    exact not_irreducible_zero hq
  have hprim := hq.isPrimitive hdeg
  have hirr : Irreducible (q.map (algebraMap ℤ ℚ)) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hq
  have hnd' : ¬ q.map (algebraMap ℤ ℚ) ∣ h.map (algebraMap ℤ ℚ) := by
    rwa [← hprim.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ)]
  obtain ⟨u, v, huv⟩ := (hirr.coprime_iff_not_dvd).2 hnd'
  have := congrArg (aeval z) huv
  simp only [map_add, map_mul, map_one, aeval_map_algebraMap, hz, hh, mul_zero, add_zero] at this
  exact zero_ne_one this

/-- Coprime polynomials have no common complex root. -/
theorem no_common_root {f g : ℤ[X]} (hfg : IsRelPrime f g) (hf0 : f ≠ 0) {z : ℂ}
    (hf : aeval z f = 0) (hg : aeval z g = 0) : False := by
  obtain ⟨q, hq, hqz⟩ := exists_factor_root hf0 hf
  have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
  have hdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
  have hnd : ¬ q ∣ g := fun h => hirr.not_isUnit (hfg hdvd h)
  exact eval_ne_of_not_dvd hirr hnd hqz hg

/-- The polynomial `zeta f^2 + (1 + zeta)^2 g` over the complex numbers. -/
noncomputable def H (f g : ℤ[X]) (ζ : ℂ) : ℂ[X] :=
  C ζ * (f.map (algebraMap ℤ ℂ)) ^ 2 + C ((1 + ζ) ^ 2) * g.map (algebraMap ℤ ℂ)

theorem eval_H (f g : ℤ[X]) (ζ z : ℂ) :
    (H f g ζ).eval z = ζ * aeval z f ^ 2 + (1 + ζ) ^ 2 * aeval z g := by
  simp only [H, eval_add, eval_mul, eval_C, eval_pow, eval_map_algebraMap]

/-- At a witness point the zeros of the sequence are exactly the multiples of `d`. -/
theorem zero_iff {f g : ℤ[X]} {d : ℕ} {ζ z : ℂ} (hζ : IsPrimitiveRoot ζ d) (hd : 2 ≤ d)
    (hQ : aeval z g ≠ 0) (hz : ζ * aeval z f ^ 2 + (1 + ζ) ^ 2 * aeval z g = 0) (m : ℕ) :
    aeval z (a f g m) = 0 ↔ d ∣ m := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have hinv : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-aeval z g * ζ⁻¹) (by norm_num : 0 < 2)
  have hsq : ((1 + ζ) * b) ^ 2 = (aeval z f) ^ 2 := by
    rw [mul_pow, hb]
    linear_combination (-ζ⁻¹) * hz + (aeval z f) ^ 2 * hinv
  obtain ⟨β, hβ1, hβ2⟩ : ∃ β : ℂ, (1 + ζ) * β = aeval z f ∧ β ^ 2 = -aeval z g * ζ⁻¹ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact ⟨b, h, hb⟩
    · exact ⟨-b, by linear_combination -h, by rw [neg_sq]; exact hb⟩
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact hQ (by linear_combination ζ * hβ2 - aeval z g * hinv)
  have hsum : ζ * β + β = aeval z f := by linear_combination hβ1
  have hprod : ζ * β * β = -aeval z g := by linear_combination ζ * hβ2 - aeval z g * hinv
  have key := binet f g z (ζ * β) β hsum hprod m
  have hne : ζ * β - β ≠ 0 := by
    have e : ζ * β - β = (ζ - 1) * β := by ring
    rw [e]
    exact mul_ne_zero (sub_ne_zero.2 hζ1) hβ0
  rw [← hζ.pow_eq_one_iff_dvd]
  constructor
  · intro h0
    rw [h0, mul_zero, mul_pow] at key
    have hb' : β ^ m ≠ 0 := pow_ne_zero _ hβ0
    have h3 : (ζ ^ m - 1) * β ^ m = 0 := by linear_combination -key
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hb')
  · intro h1
    rw [mul_pow, h1, one_mul, sub_self] at key
    exact (mul_eq_zero.1 key).resolve_left hne

/-- A nonconstant `H` gives a witness point. -/
theorem exists_witness {f g : ℤ[X]} (hfg : IsRelPrime f g) (hf0 : f ≠ 0) {d : ℕ} {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ d) (hd : 2 ≤ d) (hH : 0 < (H f g ζ).natDegree) :
    ∃ z : ℂ, ∀ m, aeval z (a f g m) = 0 ↔ d ∣ m := by
  obtain ⟨z, hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.1 hH)
  have hz' : (H f g ζ).eval z = 0 := hz
  rw [eval_H] at hz'
  have hQ : aeval z g ≠ 0 := by
    intro hQ
    rw [hQ, mul_zero, add_zero] at hz'
    have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
    have hf : aeval z f = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 ((mul_eq_zero.1 hz').resolve_left hζ0)
    exact no_common_root hfg hf0 hf hQ
  exact ⟨z, zero_iff hζ hd hQ hz'⟩

/-- `H` is constant for at most one order of primitive roots. -/
theorem one_good {f g : ℤ[X]} (hfg : (f * g).natDegree ≠ 0) {d e : ℕ} {ζ ξ : ℂ}
    (hζ : IsPrimitiveRoot ζ d) (hξ : IsPrimitiveRoot ξ e) (hde : d ≠ e) (hd0 : d ≠ 0)
    (h1 : (H f g ζ).natDegree = 0) (h2 : (H f g ξ).natDegree = 0) : False := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  have hζξ : ζ ≠ ξ := fun h => hde (hζ.unique (by rw [h]; exact hξ))
  have hζξ' : ζ * ξ ≠ 1 := by
    intro h
    have hx : ξ = ζ⁻¹ := eq_inv_of_mul_eq_one_right h
    exact hde (hζ.inv.unique (by rw [← hx]; exact hξ))
  have hk : (ξ - ζ) * (1 - ζ * ξ) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.2 (Ne.symm hζξ)) (sub_ne_zero.2 (Ne.symm hζξ'))
  obtain ⟨c1, hc1⟩ : ∃ c, H f g ζ = C c := ⟨_, eq_C_of_natDegree_eq_zero h1⟩
  obtain ⟨c2, hc2⟩ : ∃ c, H f g ξ = C c := ⟨_, eq_C_of_natDegree_eq_zero h2⟩
  have hG : C ((ξ - ζ) * (1 - ζ * ξ)) * g.map (algebraMap ℤ ℂ) = C (ξ * c1 - ζ * c2) := by
    have e : C (ξ * c1 - ζ * c2) = C ξ * C c1 - C ζ * C c2 := by simp only [map_sub, map_mul]
    rw [e, ← hc1, ← hc2]
    simp only [H, map_sub, map_mul, map_pow, map_add, map_one]
    ring
  have hGd : (g.map (algebraMap ℤ ℂ)).natDegree = 0 := by
    have := congrArg natDegree hG
    rwa [natDegree_C_mul hk, natDegree_C] at this
  obtain ⟨c3, hc3⟩ : ∃ c, g.map (algebraMap ℤ ℂ) = C c := ⟨_, eq_C_of_natDegree_eq_zero hGd⟩
  have hF : C ζ * (f.map (algebraMap ℤ ℂ)) ^ 2 = C (c1 - (1 + ζ) ^ 2 * c3) := by
    have e : C (c1 - (1 + ζ) ^ 2 * c3) = C c1 - C ((1 + ζ) ^ 2) * C c3 := by
      simp only [map_sub, map_mul]
    rw [e, ← hc1, ← hc3]
    simp only [H]
    ring
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hd0
  have hFd : (f.map (algebraMap ℤ ℂ)).natDegree = 0 := by
    have := congrArg natDegree hF
    rw [natDegree_C_mul hζ0, natDegree_C, natDegree_pow] at this
    omega
  rw [natDegree_map_eq_of_injective hinj] at hFd hGd
  have := natDegree_mul_le (p := f) (q := g)
  omega

theorem main_proof : type_of% @OMA.S_mo_504604.main := by
  intro f g hfg hdeg n hn
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  let ζ : ℕ → ℂ := fun d => Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : ∀ d : ℕ, d ≠ 0 → IsPrimitiveRoot (ζ d) d := fun d hd => Complex.isPrimitiveRoot_exp d hd
  have good : ∀ d : ℕ, 2 ≤ d → 0 < (H f g (ζ d)).natDegree →
      ∃ z : ℂ, ∀ m, aeval z (a f g m) = 0 ↔ d ∣ m :=
    fun d hd hH => exists_witness hfg hf0 (hζ d (by omega)) hd hH
  have atmost : ∀ d e : ℕ, 2 ≤ d → 2 ≤ e → d ≠ e → (H f g (ζ d)).natDegree = 0 →
      (H f g (ζ e)).natDegree = 0 → False :=
    fun d e hd he hde h1 h2 => one_good hdeg (hζ d (by omega)) (hζ e (by omega)) hde (by omega) h1 h2
  have han : a f g n ≠ 0 := by
    intro h0
    have key : ∃ d : ℕ, 2 ≤ d ∧ ¬ d ∣ n ∧ 0 < (H f g (ζ d)).natDegree := by
      by_cases h1 : 0 < (H f g (ζ (n + 1))).natDegree
      · exact ⟨n + 1, by omega, fun h => by have := Nat.le_of_dvd hn h; omega, h1⟩
      · refine ⟨n + 2, by omega, fun h => by have := Nat.le_of_dvd hn h; omega, ?_⟩
        by_contra h2
        exact atmost (n + 1) (n + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨d, hd, hdn, hH⟩ := key
    obtain ⟨z, hz⟩ := good d hd hH
    exact hdn ((hz n).1 (by rw [h0, map_zero]))
  set S := n.divisors.filter (fun d => 2 ≤ d ∧ 0 < (H f g (ζ d)).natDegree) with hS
  set B := n.divisors.filter (fun d => 2 ≤ d ∧ (H f g (ζ d)).natDegree = 0) with hB
  have hBc : B.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [hB, Finset.mem_filter] at hx hy
    by_contra hxy
    exact atmost x y hx.2.1 hy.2.1 hxy hx.2.2 hy.2.2
  have hD : n.divisors ⊆ {1} ∪ S ∪ B := by
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, hS, hB, Finset.mem_filter,
      Finset.mem_filter]
    by_cases h1 : d = 1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : 0 < (H f g (ζ d)).natDegree
      · exact Or.inl (Or.inr ⟨hd, by omega, h2⟩)
      · exact Or.inr ⟨hd, by omega, by omega⟩
  have hcard1 : n.divisors.card ≤ 1 + S.card + B.card := by
    have c1 := Finset.card_le_card hD
    have c2 := Finset.card_union_le ({1} ∪ S) B
    have c3 := Finset.card_union_le ({1} : Finset ℕ) S
    rw [Finset.card_singleton] at c3
    omega
  have hwit : ∀ d ∈ S, ∃ z : ℂ, ∀ m, aeval z (a f g m) = 0 ↔ d ∣ m := by
    intro d hd
    rw [hS, Finset.mem_filter] at hd
    exact good d hd.2.1 hd.2.2
  choose! zf hzf using hwit
  have hfac : ∀ d ∈ S, ∃ q ∈ UniqueFactorizationMonoid.normalizedFactors (a f g n),
      aeval (zf d) q = 0 := by
    intro d hd
    have hdn : d ∣ n := by
      have hd' := hd
      rw [hS, Finset.mem_filter] at hd'
      exact Nat.dvd_of_mem_divisors hd'.1
    exact exists_factor_root han ((hzf d hd n).2 hdn)
  choose! qf hqf1 hqf2 using hfac
  have key : ∀ d ∈ S, ∀ e ∈ S, qf d = qf e → e ∣ d := by
    intro d hd e he hde
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor _ (hqf1 d hd)
    have hdiv : qf d ∣ a f g d := by
      by_contra hnd
      exact eval_ne_of_not_dvd hirr hnd (hqf2 d hd) ((hzf d hd d).2 dvd_rfl)
    obtain ⟨r, hr⟩ := hdiv
    have h3 : aeval (zf e) (a f g d) = 0 := by rw [hr, map_mul, hde, hqf2 e he, zero_mul]
    exact (hzf e he d).1 h3
  have hinj : Set.InjOn qf S := by
    intro d hd e he hde
    have hd' : d ∈ S := hd
    have he' : e ∈ S := he
    exact Nat.dvd_antisymm (key e he' d hd' hde.symm) (key d hd' e he' hde)
  have hcard2 : S.card ≤ (UniqueFactorizationMonoid.normalizedFactors (a f g n)).toFinset.card := by
    apply Finset.card_le_card_of_injOn qf
    · intro d hd
      exact Multiset.mem_toFinset.2 (hqf1 d hd)
    · exact hinj
  omega

end MO504604

theorem OMA.solution : type_of% @OMA.S_mo_504604.main := MO504604.main_proof

