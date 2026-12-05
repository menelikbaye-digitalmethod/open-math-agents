import OMAStatements.S_arxiv_2608_11372
import Mathlib

/-!
Write `N = g M`, `k = g a` with `g = gcd N k`, let `ω = exp(π i a / M)` be a primitive `2M`-th root of
unity, `w = (ω+1)/(ω-1)`, `u = w (1 - w²)` and `δ = √(-2N)`. Then the coefficient is `c = δ u / (4N)`.
* `ℚ(u) = ℚ(ω)`, because conjugates of `w` are purely imaginary and `t ↦ t + t³` is injective on `ℝ`.
* Hence `ℚ(c, δ) = ℚ(ω, δ)`; as `c` is real and `δ` is not, `[ℚ(c) : ℚ] = [ℚ(ω, δ) : ℚ] / 2`.
* `[ℚ(ω) : ℚ] = φ(2M)`. For even `M` this is `2 φ(M)`, so both cases `δ ∈ ℚ(ω)`, `δ ∉ ℚ(ω)` are fine.
* For odd `M` it is `φ(M)`, and `N` is odd too; then `δ ∉ ℚ(ω)` since squaring enough times is the
  identity on `ℤ[-ω]` mod 2, so `√(-2N)` would be divisible by 2.
-/

open IntermediateField

namespace Spec

/-- Adjoining a square root doubles the degree or leaves the field alone. -/
lemma sup_sqrt (A : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] (δ : ℂ) (d : ℚ)
    (hd : δ ^ 2 = (d : ℂ)) (h : δ ∉ A) :
    Module.finrank ℚ ↥(A ⊔ ℚ⟮δ⟯) = 2 * Module.finrank ℚ A := by
  have hint : IsIntegral A δ := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (algebraMap ℚ A d),
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [← Polynomial.aeval_def]
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hd, sub_eq_zero]
    rw [← IsScalarTower.algebraMap_apply]
    simp
  have hdeg : (minpoly A δ).natDegree = 2 := by
    apply le_antisymm
    · have hdvd : minpoly A δ ∣ Polynomial.X ^ 2 - Polynomial.C (algebraMap ℚ A d) := by
        apply minpoly.dvd
        simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hd, sub_eq_zero]
        rw [← IsScalarTower.algebraMap_apply]
        simp
      have := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.X_pow_sub_C_ne_zero two_pos _)
      rwa [Polynomial.natDegree_X_pow_sub_C] at this
    · rw [minpoly.two_le_natDegree_iff hint]
      rintro ⟨x, hx⟩
      exact h (hx ▸ x.2)
  have h2 : Module.finrank A (adjoin A ({δ} : Set ℂ)) = 2 := by rw [adjoin.finrank hint, hdeg]
  have h3 := Module.finrank_mul_finrank ℚ A (adjoin A ({δ} : Set ℂ))
  rw [h2] at h3
  rw [← restrictScalars_adjoin_eq_sup ℚ A ({δ} : Set ℂ)]
  change Module.finrank ℚ (adjoin A ({δ} : Set ℂ)) = _
  omega


/-- On `ℤ[η]` with `η ^ 2 ^ j = η` the `2 ^ j`-th power is the identity mod 2. -/
lemma frob (η : ℂ) (j : ℕ) (hj : η ^ 2 ^ j = η) (x : ℂ) (hx : x ∈ Algebra.adjoin ℤ {η}) :
    ∃ r ∈ Algebra.adjoin ℤ {η}, x ^ 2 ^ j = x + 2 * r := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact ⟨0, zero_mem _, by rw [Set.mem_singleton_iff.mp hy, hj]; ring⟩
  | algebraMap z =>
    obtain ⟨w, hw⟩ : (2 : ℤ) ∣ z ^ 2 ^ j - z := by
      rw [← even_iff_two_dvd]
      have : 2 ^ j ≠ 0 := by positivity
      rcases Int.even_or_odd z with h | h
      · exact (h.pow_of_ne_zero this).sub h
      · exact (h.pow).sub_odd h
    refine ⟨w, Subalgebra.intCast_mem _ w, ?_⟩
    have : (z : ℂ) ^ 2 ^ j - z = 2 * w := by exact_mod_cast hw
    simp only [algebraMap_int_eq, eq_intCast]
    linear_combination this
  | add a b ha hb iha ihb =>
    obtain ⟨r, hr, h1⟩ := iha
    obtain ⟨s, hs, h2⟩ := ihb
    obtain ⟨t, ht⟩ := exists_add_pow_prime_pow_eq Nat.prime_two
      (⟨a, ha⟩ : Algebra.adjoin ℤ {η}) ⟨b, hb⟩ j
    have ht' : (a + b) ^ 2 ^ j = a ^ 2 ^ j + b ^ 2 ^ j + 2 * a * b * t := by
      have := congrArg (Algebra.adjoin ℤ {η}).val ht
      simp only [map_add, map_pow, map_mul, map_natCast] at this
      push_cast at this
      exact this
    refine ⟨r + s + a * b * t, add_mem (add_mem hr hs) (mul_mem (mul_mem ha hb) t.2), ?_⟩
    rw [ht', h1, h2]; ring
  | mul a b ha hb iha ihb =>
    obtain ⟨r, hr, h1⟩ := iha
    obtain ⟨s, hs, h2⟩ := ihb
    refine ⟨a * s + r * b + 2 * r * s, ?_, by rw [mul_pow, h1, h2]; ring⟩
    exact add_mem (add_mem (mul_mem ha hs) (mul_mem hr hb))
      (mul_mem (mul_mem (Subalgebra.natCast_mem (Algebra.adjoin ℤ {η}) 2) hr) hs)

/-- Every element of `ℚ(η)` has a nonzero integer multiple in `ℤ[η]`. -/
lemma denom (η : ℂ) (hη : IsIntegral ℚ η) (x : ℂ) (hx : x ∈ ℚ⟮η⟯) :
    ∃ d : ℕ, 0 < d ∧ (d : ℂ) * x ∈ Algebra.adjoin ℤ {η} := by
  have hx' : x ∈ Algebra.adjoin ℚ {η} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hη.isAlgebraic]; exact hx
  induction hx' using Algebra.adjoin_induction with
  | mem y hy => exact ⟨1, one_pos, by
      rw [Nat.cast_one, one_mul]; exact Algebra.subset_adjoin hy⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, ?_⟩
    have : (q.den : ℂ) * algebraMap ℚ ℂ q = (q.num : ℂ) := by
      rw [eq_ratCast, mul_comm]; exact_mod_cast q.mul_den_eq_num
    rw [this]; exact Subalgebra.intCast_mem _ _
  | add a b ha hb iha ihb =>
    have hA : ∀ z ∈ Algebra.adjoin ℚ {η}, z ∈ ℚ⟮η⟯ := fun z hz => by
      rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hη.isAlgebraic] at hz; exact hz
    obtain ⟨d, hd, h1⟩ := iha (hA _ ha)
    obtain ⟨e, he, h2⟩ := ihb (hA _ hb)
    refine ⟨d * e, Nat.mul_pos hd he, ?_⟩
    have : ((d * e : ℕ) : ℂ) * (a + b) = e * (d * a) + d * (e * b) := by push_cast; ring
    rw [this]
    exact add_mem (mul_mem (Subalgebra.natCast_mem _ _) h1) (mul_mem (Subalgebra.natCast_mem _ _) h2)
  | mul a b ha hb iha ihb =>
    have hA : ∀ z ∈ Algebra.adjoin ℚ {η}, z ∈ ℚ⟮η⟯ := fun z hz => by
      rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hη.isAlgebraic] at hz; exact hz
    obtain ⟨d, hd, h1⟩ := iha (hA _ ha)
    obtain ⟨e, he, h2⟩ := ihb (hA _ hb)
    refine ⟨d * e, Nat.mul_pos hd he, ?_⟩
    have : ((d * e : ℕ) : ℂ) * (a * b) = (d * a) * (e * b) := by push_cast; ring
    rw [this]
    exact mul_mem h1 h2

/-- `√(-2N)` with `N` odd is not in `ℚ(η)` for `η` an odd-order root of unity. -/
lemma not_mem (η : ℂ) (n N : ℕ) (hn : Odd n) (hη : η ^ n = 1) (hN : Odd N) (α : ℂ)
    (hα : α ^ 2 = -(2 * N : ℂ)) : α ∉ ℚ⟮η⟯ := by
  intro hmem
  have hn0 : 0 < n := hn.pos
  have hintZ : IsIntegral ℤ η := ⟨Polynomial.X ^ n - Polynomial.C 1,
    Polynomial.monic_X_pow_sub_C _ hn0.ne', by simp [hη]⟩
  set j := Nat.totient n with hjdef
  have hj0 : 0 < j := Nat.totient_pos.mpr hn0
  have hj : η ^ 2 ^ j = η := by
    have h1 : 2 ^ j ≡ 1 [MOD n] := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hn)
    have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' h2).mp h1.symm
    have : 2 ^ j = n * m + 1 := by omega
    rw [this, pow_succ, pow_mul, hη, one_pow, one_mul]
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ (d : ℂ) * α ∈ Algebra.adjoin ℤ {η} :=
    denom η (hintZ.tower_top) α hmem
  obtain ⟨hd, hβ⟩ := Nat.find_spec hex
  set d := Nat.find hex with hddef
  obtain ⟨r, hr, hfr⟩ := frob η j hj _ hβ
  -- the square of `d * α` is twice an element
  have hsq : ((d : ℂ) * α) ^ 2 = 2 * (-(N * d ^ 2 : ℂ)) := by rw [mul_pow, hα]; ring
  have h2j : 2 ^ j = 2 + (2 ^ j - 2) := by
    have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right two_pos hj0
    omega
  set R := Algebra.adjoin ℤ {η} with hR
  set γ : ℂ := -(N * d ^ 2 : ℂ) * ((d : ℂ) * α) ^ (2 ^ j - 2) - r with hγ
  have hNd : -(N * d ^ 2 : ℂ) ∈ R :=
    neg_mem (mul_mem (Subalgebra.natCast_mem _ _) (pow_mem (Subalgebra.natCast_mem _ _) _))
  have hγR : γ ∈ R := sub_mem (mul_mem hNd (pow_mem hβ _)) hr
  have hβγ : (d : ℂ) * α = 2 * γ := by
    have : ((d : ℂ) * α) ^ 2 ^ j = 2 * (-(N * d ^ 2 : ℂ)) * ((d : ℂ) * α) ^ (2 ^ j - 2) := by
      rw [h2j, pow_add, hsq]; simp
    rw [hγ]; linear_combination -hfr + this
  rcases Nat.even_or_odd d with ⟨e, he⟩ | hdo
  · have hlt : e < d := by omega
    refine Nat.find_min hex (m := e) hlt ⟨by omega, ?_⟩
    have : (e : ℂ) * α = γ := by
      have h3 : (d : ℂ) = e + e := by exact_mod_cast he
      rw [h3] at hβγ
      linear_combination hβγ / 2
    rw [this]; exact hγR
  · have hγi : IsIntegral ℤ (γ ^ 2) := by
      have : ∀ z ∈ R, IsIntegral ℤ z := fun z hz =>
        adjoin_le_integralClosure hintZ hz
      exact (this γ hγR).pow 2
    have hγq : γ ^ 2 = algebraMap ℚ ℂ (-(N * d ^ 2 : ℚ) / 2) := by
      rw [hβγ] at hsq
      simp only [eq_ratCast]
      push_cast
      linear_combination hsq / 4
    rw [hγq] at hγi
    have hi : IsIntegral ℤ (-(N * d ^ 2 : ℚ) / 2) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hγi
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    have hz' : (N * d ^ 2 : ℤ) = 2 * (-z) := by
      have : (N * d ^ 2 : ℚ) = 2 * (-z) := by
        rw [algebraMap_int_eq, eq_intCast] at hz
        linear_combination 2 * hz
      exact_mod_cast this
    have hodd : Odd (N * d ^ 2 : ℤ) := by
      have : Odd (N * d ^ 2) := hN.mul hdo.pow
      exact_mod_cast this
    rw [hz'] at hodd
    exact (Int.not_odd_iff_even.mpr (even_two_mul _)) hodd


/-- For `z ≠ 1` on the unit circle `(z+1)/(z-1)` is purely imaginary. -/
lemma mob (z : ℂ) (hz : ‖z‖ = 1) (h1 : z ≠ 1) : ∃ t : ℝ, (z + 1) / (z - 1) = t * Complex.I := by
  have h0 : z ≠ 0 := by rintro rfl; simp at hz
  have hc : (starRingEnd ℂ) z = z⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  have hs : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hre : ((z + 1) / (z - 1)).re = 0 := by
    have hconj : (starRingEnd ℂ) ((z + 1) / (z - 1)) = -((z + 1) / (z - 1)) := by
      rw [map_div₀, map_add, map_sub, hc, map_one]
      have h2 : z⁻¹ - 1 ≠ 0 := by
        intro h; apply h1; rw [sub_eq_zero, inv_eq_one] at h; exact h
      field_simp
      ring
    have := congrArg Complex.re hconj
    simp only [Complex.conj_re, Complex.neg_re] at this
    linarith
  refine ⟨((z + 1) / (z - 1)).im, ?_⟩
  apply Complex.ext <;> simp [hre]

/-- `ω` lies in `ℚ(g)` for `g = w (1 - w²)`, `w = (ω+1)/(ω-1)`. -/
lemma gen (ω : ℂ) (m : ℕ) (hm : 0 < m) (hω : ω ^ m = 1) (hne : ω ≠ 1) (g : ℂ)
    (hg : g = (ω + 1) / (ω - 1) * (1 - ((ω + 1) / (ω - 1)) ^ 2)) : ω ∈ ℚ⟮g⟯ := by
  have hint : IsIntegral ℚ ω := ⟨Polynomial.X ^ m - Polynomial.C 1,
    Polynomial.monic_X_pow_sub_C _ hm.ne', by simp [hω]⟩
  have : FiniteDimensional ℚ ℚ⟮ω⟯ := adjoin.finiteDimensional hint
  set o : ℚ⟮ω⟯ := AdjoinSimple.gen ℚ ω with ho
  set G : ℚ⟮ω⟯ := (o + 1) / (o - 1) * (1 - ((o + 1) / (o - 1)) ^ 2) with hG
  have hoc : (o : ℂ) = ω := AdjoinSimple.coe_gen ℚ ω
  have hGc : (G : ℂ) = g := by rw [hG, hg]; push_cast; rw [hoc]
  have o1 : o ≠ 1 := fun h => hne (by rw [← hoc, h]; simp)
  have key : ℚ⟮G⟯ = ⊤ := by
    refine (Field.primitive_element_iff_algHom_eq_of_eval ℚ ℂ
      (fun x => IsAlgClosed.splits _) G (ℚ⟮ω⟯).val).mpr ?_
    intro ψ hψ
    apply (adjoin.powerBasis hint).algHom_ext
    rw [adjoin.powerBasis_gen]
    change (o : ℂ) = ψ o
    rw [hoc]
    set z := ψ o with hz
    have hom : o ^ m = 1 := by apply Subtype.ext; push_cast; rw [hoc, hω]
    have hzm : z ^ m = 1 := by rw [hz, ← map_pow, hom, map_one]
    have hz1 : z ≠ 1 := fun h => o1 (ψ.injective (by change ψ o = ψ 1; rw [← hz, h, map_one]))
    obtain ⟨t, ht⟩ := mob ω (Complex.norm_eq_one_of_pow_eq_one hω hm.ne') hne
    obtain ⟨s, hs⟩ := mob z (Complex.norm_eq_one_of_pow_eq_one hzm hm.ne') hz1
    have e1 : (z + 1) / (z - 1) * (1 - ((z + 1) / (z - 1)) ^ 2) = ψ G := by
      rw [hG]; simp only [map_mul, map_div₀, map_add, map_sub, map_one, map_pow, ← hz]
    have e2 : (ω + 1) / (ω - 1) * (1 - ((ω + 1) / (ω - 1)) ^ 2) = ψ G := by
      rw [← hψ, ← hg, ← hGc]; rfl
    rw [← e2, ht, hs] at e1
    have e3 : ((s + s ^ 3 : ℝ) : ℂ) * Complex.I = ((t + t ^ 3 : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination e1 + ((s : ℂ) ^ 3 - t ^ 3) * Complex.I * Complex.I_sq
    have e4 : s + s ^ 3 = t + t ^ 3 := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero e3
    have e5 : s = t := by
      have : (s - t) * (1 + s ^ 2 + s * t + t ^ 2) = 0 := by linear_combination e4
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · nlinarith [sq_nonneg (s + t), sq_nonneg s, sq_nonneg t]
    have e6 : (ω + 1) / (ω - 1) = (z + 1) / (z - 1) := by rw [ht, hs, e5]
    rw [div_eq_div_iff (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hz1)] at e6
    linear_combination -e6 / 2
  have h1 : o ∈ ℚ⟮G⟯ := by rw [key]; trivial
  have h2 : (ℚ⟮ω⟯).val o ∈ (ℚ⟮G⟯).map (ℚ⟮ω⟯).val := ⟨o, h1, rfl⟩
  have h3 := (SetLike.ext_iff.mp (adjoin_map ℚ ({G} : Set ℚ⟮ω⟯) (ℚ⟮ω⟯).val) _).mp h2
  rw [Set.image_singleton] at h3
  have h4 : (ℚ⟮ω⟯).val G = g := hGc
  have h5 : (ℚ⟮ω⟯).val o = ω := hoc
  rw [h4, h5] at h3
  exact h3

theorem core (N M a : ℕ) (hN : 0 < N) (hM : 2 ≤ M) (ha : Odd a) (hcop : Nat.Coprime a M)
    (hodd : Odd M → Odd N) (θ : ℝ) (hθ : θ = a * Real.pi / (2 * M)) (c : ℝ)
    (hc : c = (1 / 4 : ℝ) * Real.sqrt (2 / N) * Real.cos θ / Real.sin θ ^ 3) (hs : Real.sin θ ≠ 0) :
    IsAlgebraic ℚ c ∧ ((minpoly ℚ c).natDegree = M.totient ∨ (minpoly ℚ c).natDegree = 2 * M.totient) := by
  set m := 2 * M with hmdef
  have hm : 0 < m := by omega
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (a / m)) with hωdef
  have hprim : IsPrimitiveRoot ω m := by
    have hcm : Nat.Coprime a m := Nat.Coprime.mul_right (Nat.coprime_two_right.mpr ha) hcop
    exact Complex.isPrimitiveRoot_exp_of_coprime a m hm.ne' hcm
  have hωm : ω ^ m = 1 := hprim.pow_eq_one
  have hne : ω ≠ 1 := hprim.ne_one (by omega)
  set e : ℂ := Complex.exp (θ * Complex.I) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hωe : ω = e ^ 2 := by
    rw [he, ← Complex.exp_nat_mul, hωdef]
    congr 1
    rw [hθ, hmdef]
    have : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    push_cast
    field_simp
  set C : ℂ := Complex.cos θ with hC
  set Z : ℂ := Complex.sin θ with hZ
  have hsC : Z ≠ 0 := by
    rw [hZ, ← Complex.ofReal_sin]; exact_mod_cast hs
  have hCZ : C ^ 2 + Z ^ 2 = 1 := by rw [hC, hZ, add_comm]; exact Complex.sin_sq_add_cos_sq _
  have hee : e = C + Z * Complex.I := by rw [he, Complex.exp_mul_I]
  have hω1 : ω - 1 = 2 * Complex.I * Z * e := by
    rw [hωe, hee]; linear_combination hCZ - Z ^ 2 * Complex.I_sq
  have hω2 : ω + 1 = 2 * C * e := by
    rw [hωe, hee]; linear_combination -hCZ + Z ^ 2 * Complex.I_sq
  have hw : (ω + 1) / (ω - 1) = C / (Complex.I * Z) := by
    rw [hω1, hω2]; field_simp
  set g : ℂ := (ω + 1) / (ω - 1) * (1 - ((ω + 1) / (ω - 1)) ^ 2) with hg
  have hgv : g * Complex.I = C / Z ^ 3 := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hw' : (ω + 1) / (ω - 1) = -Complex.I * (C / Z) := by
      rw [hw, div_eq_iff (mul_ne_zero hI hsC)]
      field_simp
      linear_combination C * Complex.I_sq
    have hq : (C / Z) * (1 + (C / Z) ^ 2) = C / Z ^ 3 := by
      field_simp
      linear_combination C * hCZ
    rw [hg, hw', ← hq]
    generalize C / Z = q
    linear_combination (-q - q ^ 3 + q ^ 3 * Complex.I ^ 2) * Complex.I_sq
  set δ : ℂ := Complex.I * (Real.sqrt (2 * N) : ℂ) with hδ
  have hsq : ((Real.sqrt (2 * N) : ℝ) : ℂ) ^ 2 = 2 * N := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hδ2 : δ ^ 2 = -(2 * N : ℂ) := by
    rw [hδ, mul_pow, Complex.I_sq, hsq]; ring
  have hδ0 : δ ≠ 0 := by
    intro h; rw [h] at hδ2
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    apply this; linear_combination hδ2 / 2
  have hcδ : (c : ℂ) = ((1 / (4 * N) : ℚ) : ℂ) * δ * g := by
    have h1 : Real.sqrt (2 / N) = Real.sqrt (2 * N) / N := by
      rw [show (2 / N : ℝ) = 2 * N / N ^ 2 by field_simp, Real.sqrt_div (by positivity),
        Real.sqrt_sq (by positivity)]
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [hc, h1]
    push_cast
    rw [← hC, ← hZ, hδ]
    have : g * Complex.I = C / Z ^ 3 := hgv
    rw [show (1 / (4 * N) : ℂ) * (Complex.I * (Real.sqrt (2 * N) : ℂ)) * g
      = (1 / (4 * N) : ℂ) * (Real.sqrt (2 * N) : ℂ) * (g * Complex.I) by ring, this]
    field_simp
  have hint : IsIntegral ℚ ω := ⟨Polynomial.X ^ m - Polynomial.C 1,
    Polynomial.monic_X_pow_sub_C _ hm.ne', by simp [hωm]⟩
  have hδint : IsIntegral ℚ δ := ⟨Polynomial.X ^ 2 - Polynomial.C (-(2 * N : ℚ)),
    Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [hδ2]⟩
  have hδq : δ ^ 2 = ((-(2 * N) : ℚ) : ℂ) := by rw [hδ2]; push_cast; ring
  have : FiniteDimensional ℚ ℚ⟮ω⟯ := adjoin.finiteDimensional hint
  have : FiniteDimensional ℚ ℚ⟮δ⟯ := adjoin.finiteDimensional hδint
  have hgE : g ∈ ℚ⟮ω⟯ := by
    have h0 : ω ∈ ℚ⟮ω⟯ := mem_adjoin_simple_self ℚ ω
    have h2 : (ω + 1) / (ω - 1) ∈ ℚ⟮ω⟯ := div_mem (add_mem h0 (one_mem _)) (sub_mem h0 (one_mem _))
    exact mul_mem h2 (sub_mem (one_mem _) (pow_mem h2 2))
  have hωg : ω ∈ ℚ⟮g⟯ := gen ω m hm hωm hne g hg
  have hfin : Module.finrank ℚ ℚ⟮ω⟯ = m.totient := by
    rw [adjoin.finrank hint, ← Polynomial.cyclotomic_eq_minpoly_rat hprim hm,
      Polynomial.natDegree_cyclotomic]
  have hcL : (c : ℂ) ∈ ℚ⟮ω⟯ ⊔ ℚ⟮δ⟯ := by
    rw [hcδ]
    refine mul_mem (mul_mem ?_ ?_) ?_
    · exact (ℚ⟮ω⟯ ⊔ ℚ⟮δ⟯).algebraMap_mem _
    · exact (le_sup_right : ℚ⟮δ⟯ ≤ _) (mem_adjoin_simple_self ℚ δ)
    · exact (le_sup_left : ℚ⟮ω⟯ ≤ _) hgE
  have hcint : IsIntegral ℚ (c : ℂ) := by
    have := IsIntegral.of_finite ℚ (⟨c, hcL⟩ : ↥(ℚ⟮ω⟯ ⊔ ℚ⟮δ⟯))
    exact this.map (ℚ⟮ω⟯ ⊔ ℚ⟮δ⟯).val
  have : FiniteDimensional ℚ ℚ⟮(c : ℂ)⟯ := adjoin.finiteDimensional hcint
  have hsup : ℚ⟮(c : ℂ)⟯ ⊔ ℚ⟮δ⟯ = ℚ⟮ω⟯ ⊔ ℚ⟮δ⟯ := by
    apply le_antisymm
    · exact sup_le (adjoin_simple_le_iff.mpr hcL) le_sup_right
    · refine sup_le (adjoin_simple_le_iff.mpr ?_) le_sup_right
      have h1 : g ∈ ℚ⟮(c : ℂ)⟯ ⊔ ℚ⟮δ⟯ := by
        have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        have : g = (c : ℂ) * ((4 * N : ℚ) : ℂ) / δ := by
          rw [hcδ]; push_cast; field_simp
        rw [this]
        refine div_mem (mul_mem ?_ ?_) ?_
        · exact (le_sup_left : ℚ⟮(c : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ _)
        · exact (ℚ⟮(c : ℂ)⟯ ⊔ ℚ⟮δ⟯).algebraMap_mem _
        · exact (le_sup_right : ℚ⟮δ⟯ ≤ _) (mem_adjoin_simple_self ℚ δ)
      exact (adjoin_simple_le_iff.mpr h1) hωg
  have hδF : δ ∉ ℚ⟮(c : ℂ)⟯ := by
    intro h
    have hle : ℚ⟮(c : ℂ)⟯ ≤ (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange :=
      adjoin_simple_le_iff.mpr ⟨c, rfl⟩
    obtain ⟨y, hy⟩ := hle h
    have hy' : (y : ℂ) = δ := hy
    have h2 : ((y ^ 2 : ℝ) : ℂ) = ((-(2 * N) : ℝ) : ℂ) := by
      push_cast; rw [hy', hδ2]
    have h3 : y ^ 2 = -(2 * N : ℝ) := by exact_mod_cast h2
    have : (0 : ℝ) < N := by exact_mod_cast hN
    nlinarith [sq_nonneg y]
  have hF := sup_sqrt _ δ _ hδq hδF
  rw [hsup] at hF
  have hmin : (minpoly ℚ c).natDegree = Module.finrank ℚ ℚ⟮(c : ℂ)⟯ := by
    rw [adjoin.finrank hcint, ← minpoly.algebraMap_eq (algebraMap ℝ ℂ).injective c]; rfl
  refine ⟨?_, ?_⟩
  · have : IsIntegral ℚ c := (isIntegral_algebraMap_iff (algebraMap ℝ ℂ).injective).mp hcint
    exact this.isAlgebraic
  rw [hmin]
  rcases Nat.even_or_odd M with hev | hod
  · have htot : m.totient = 2 * M.totient := Nat.totient_two_mul_of_even hev
    by_cases hδE : δ ∈ ℚ⟮ω⟯
    · rw [sup_eq_left.mpr (adjoin_simple_le_iff.mpr hδE), hfin, htot] at hF
      left; omega
    · rw [sup_sqrt _ δ _ hδq hδE, hfin, htot] at hF
      right; omega
  · have htot : m.totient = M.totient := Nat.totient_two_mul_of_odd hod
    have hδE : δ ∉ ℚ⟮ω⟯ := by
      have hη : (-ω) ^ M = 1 := by
        have h1 : ω ^ M = -1 := by
          have h2 : (ω ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hmdef, hωm]
          have h3 : (ω ^ M - 1) * (ω ^ M + 1) = 0 := by linear_combination h2
          rcases mul_eq_zero.mp h3 with h | h
          · exact absurd (sub_eq_zero.mp h) (hprim.pow_ne_one_of_pos_of_lt (by omega) (by omega))
          · exact eq_neg_of_add_eq_zero_left h
        rw [hod.neg_pow, h1, neg_neg]
      intro h
      refine not_mem (-ω) M N hod hη (hodd hod) δ hδ2 ?_
      have : ℚ⟮ω⟯ ≤ ℚ⟮-ω⟯ := adjoin_simple_le_iff.mpr (by
        have := neg_mem (mem_adjoin_simple_self ℚ (-ω)); rwa [neg_neg] at this)
      exact this h
    rw [sup_sqrt _ δ _ hδq hδE, hfin, htot] at hF
    left; omega

end Spec

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_11372.main := by
  intro N k hN hk hkN hkodd hg
  set g := Nat.gcd N k with hgdef
  have hg0 : 0 < g := by omega
  obtain ⟨M, hM⟩ : g ∣ N := Nat.gcd_dvd_left N k
  obtain ⟨a, ha⟩ : g ∣ k := Nat.gcd_dvd_right N k
  have hMeq : N / g = M := by rw [hM]; exact Nat.mul_div_cancel_left M hg0
  have hgo : Odd g := Nat.Odd.of_mul_left (ha ▸ hkodd)
  have hao : Odd a := Nat.Odd.of_mul_right (ha ▸ hkodd)
  have ha0 : 0 < a := hao.pos
  have haM : a < M := by
    rw [hM, ha] at hkN; exact lt_of_mul_lt_mul_left hkN (Nat.zero_le g)
  have hcop : Nat.Coprime a M := by
    have h : Nat.gcd N k = g * Nat.gcd M a := by
      conv_lhs => rw [hM, ha]
      exact Nat.gcd_mul_left g M a
    have h2 : g * Nat.gcd M a = g * 1 := by rw [← h, mul_one]
    exact (Nat.eq_of_mul_eq_mul_left hg0 h2 : Nat.gcd M a = 1) |> Nat.Coprime.symm
  have hθ : (k : ℝ) * Real.pi / (2 * (N : ℝ)) = a * Real.pi / (2 * M) := by
    have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    have h1 : (N : ℝ) = g * M := by exact_mod_cast hM
    have h2 : (k : ℝ) = g * a := by exact_mod_cast ha
    rw [h1, h2]; field_simp
  have hsin : Real.sin ((k : ℝ) * Real.pi / (2 * (N : ℝ))) ≠ 0 := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hkN' : (k : ℝ) < N := by exact_mod_cast hkN
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have := Spec.core N M a (by omega) (by omega) hao hcop (fun h => hM ▸ hgo.mul h)
    _ hθ _ rfl hsin
  rw [← hMeq] at this
  exact this
