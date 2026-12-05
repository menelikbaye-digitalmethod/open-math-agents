import OMAStatements.S_mo_172341

namespace M172341
open Ideal Submodule Nat

lemma fac_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) (p : ℕ) :
    a.factorization p ≤ b.factorization p := (factorization_le_iff_dvd ha hb).mpr h p

def sub (B : ℕ → ℕ) : Submodule ℤ ℚ where
  carrier := {x | ∀ p, x.den.factorization p ≤ B p}
  zero_mem' p := by simp
  add_mem' {a b} ha hb p := by
    have h := fac_dvd (a + b).den_nz (lcm_ne_zero a.den_nz b.den_nz) (Rat.add_den_dvd_lcm a b) p
    rw [factorization_lcm a.den_nz b.den_nz, Finsupp.sup_apply] at h
    exact h.trans (sup_le (ha p) (hb p))
  smul_mem' z x hx p :=
    (fac_dvd (z • x).den_nz x.den_nz (by simpa [zsmul_eq_mul] using Rat.mul_den_dvd (z : ℚ) x) p).trans (hx p)

abbrev M : Submodule ℤ ℚ := sub (fun _ => 1)

lemma inv_den {p : ℕ} (hp : p.Prime) : ((p : ℚ)⁻¹).den = p := by
  simp [Rat.den_inv_of_ne_zero (cast_ne_zero.mpr hp.ne_zero)]

lemma inv_mem {p : ℕ} (hp : p.Prime) : (p : ℚ)⁻¹ ∈ M := fun q => by
  change ((p : ℚ)⁻¹).den.factorization q ≤ 1
  rw [inv_den hp, hp.factorization, Finsupp.single_apply]; split_ifs <;> omega

lemma nonfinite : ¬ Module.Finite ℤ M := by
  intro hf
  obtain ⟨s, hs⟩ := Module.finite_def.mp hf
  obtain ⟨p, hgt, hp⟩ := exists_infinite_primes (s.sup (fun x => x.1.den) + 1)
  have hle : Submodule.span ℤ (M.subtype '' (s : Set M)) ≤ sub (fun q => if q = p then 0 else 1) := by
    rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩ q
    change x.1.den.factorization q ≤ if q = p then 0 else 1; split_ifs with e
    · subst e
      exact (factorization_eq_zero_of_not_dvd (not_dvd_of_pos_of_lt x.1.den_pos
        (lt_of_le_of_lt (Finset.le_sup (f := fun y : M => y.1.den) hx) hgt))).le
    · exact x.2 q
  have hmem : (p : ℚ)⁻¹ ∈ Submodule.span ℤ (M.subtype '' (s : Set M)) := by
    rw [← Submodule.map_span, hs]; exact ⟨⟨(p : ℚ)⁻¹, inv_mem hp⟩, trivial, rfl⟩
  have h0 := hle hmem p
  simp [inv_den hp, hp.factorization_self] at h0

lemma separated {p : ℕ} (hp : p.Prime) : IsHausdorff (Ideal.span {(p : ℤ)}) M := by
  constructor; intro x hx; apply Subtype.ext; change x.1 = 0; by_contra hn
  set n := x.1.num.natAbs.factorization p + 2
  have hmem := SModEq.zero.mp (hx n)
  rw [span_singleton_pow, ideal_span_singleton_smul, mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  have heq : (p : ℚ) ^ n * y.1 = x.1 := by simpa [zsmul_eq_mul] using congrArg Subtype.val hy
  have hint : x.1.num * y.1.den = (p : ℤ) ^ n * y.1.num * x.1.den := by
    exact_mod_cast (show (x.1.num : ℚ) * y.1.den = (p : ℚ) ^ n * y.1.num * x.1.den by
      linear_combination -y.1.den * x.1.mul_den_eq_num +
        (p : ℚ) ^ n * x.1.den * y.1.mul_den_eq_num - y.1.den * x.1.den * heq)
  have hdvd : p ^ n ∣ x.1.num.natAbs * y.1.den := ⟨y.1.num.natAbs * x.1.den, by
    have h := congrArg Int.natAbs hint
    simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h; linarith⟩
  have hnum : x.1.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hn)
  have hle := fac_dvd (pow_ne_zero n hp.ne_zero) (mul_ne_zero hnum y.1.den_nz) hdvd p
  rw [factorization_pow_self hp, Nat.factorization_mul hnum y.1.den_nz, Finsupp.add_apply] at hle
  have : y.1.den.factorization p ≤ 1 := y.2 p; omega

lemma finite_residue {p : ℕ} (hp : p.Prime) :
    Module.Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) (M ⧸ Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ M)) := by
  classical
  let N := Ideal.span {(p : ℤ)} • (⊤ : Submodule ℤ M)
  let g : M := ⟨(p : ℚ)⁻¹, inv_mem hp⟩
  have : Module.Finite ℤ (M ⧸ N) := by
    refine Module.finite_def.mpr ⟨{N.mkQ g}, ?_⟩
    rw [Finset.coe_singleton, eq_top_iff']; intro t
    obtain ⟨x, rfl⟩ := N.mkQ_surjective t
    suffices ∃ k : ℤ, ∃ y : M, x = k • g + (p : ℤ) • y by
      obtain ⟨k, y, ex⟩ := this
      have hn : (p : ℤ) • y ∈ N := by
        rw [show N = Ideal.span {(p : ℤ)} • ⊤ from rfl, ideal_span_singleton_smul]
        exact smul_mem_pointwise_smul _ _ _ mem_top
      have hz : N.mkQ ((p : ℤ) • y) = 0 := (Quotient.mk_eq_zero N).mpr hn
      exact mem_span_singleton.mpr ⟨k, by rw [ex, map_add, hz, add_zero, map_smul]⟩
    have hpq : (p : ℚ) ≠ 0 := cast_ne_zero.mpr hp.ne_zero
    by_cases hd : p ∣ x.1.den
    · obtain ⟨d, hden⟩ := hd
      have hnd : ¬ p ∣ d := by
        rintro ⟨c, rfl⟩
        have hf := fac_dvd (pow_ne_zero 2 hp.ne_zero) x.1.den_nz ⟨c, by rw [hden]; ring⟩ p
        rw [factorization_pow_self hp] at hf; have : x.1.den.factorization p ≤ 1 := x.2 p; omega
      obtain ⟨a, b, hab⟩ := (Int.isCoprime_iff_nat_coprime (a := (p : ℤ)) (b := (d : ℤ))).mpr
        (by simpa using hp.coprime_iff_not_dvd.mpr hnd)
      refine ⟨x.1.num * b, a • x, Subtype.ext ?_⟩
      change x.1 = (x.1.num * b : ℤ) • (p : ℚ)⁻¹ + (p : ℤ) • ((a : ℤ) • x.1)
      have hdenq : (x.1.den : ℚ) = p * d := by exact_mod_cast hden
      have habq : (a : ℚ) * p + b * d = 1 := by exact_mod_cast hab
      have hmul : x.1 * (p * d) = x.1.num := by rw [← hdenq]; exact x.1.mul_den_eq_num
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; field_simp
      linear_combination -x.1 * p * habq + b * hmul
    · have hy : x.1 * (p : ℚ)⁻¹ ∈ M := fun q => by
        change (x.1 * (p : ℚ)⁻¹).den.factorization q ≤ 1
        have h2 := fac_dvd (x.1 * (p : ℚ)⁻¹).den_nz (mul_ne_zero x.1.den_nz hp.ne_zero)
          (by simpa [inv_den hp] using Rat.mul_den_dvd x.1 (p : ℚ)⁻¹) q
        rw [Nat.factorization_mul x.1.den_nz hp.ne_zero, Finsupp.add_apply,
          hp.factorization, Finsupp.single_apply] at h2
        split_ifs at h2 with e
        · subst e; rw [factorization_eq_zero_of_not_dvd hd] at h2; omega
        · have : x.1.den.factorization q ≤ 1 := x.2 q; omega
      refine ⟨0, ⟨x.1 * (p : ℚ)⁻¹, hy⟩, Subtype.ext ?_⟩
      change x.1 = (0 : ℤ) • (p : ℚ)⁻¹ + (p : ℤ) • (x.1 * (p : ℚ)⁻¹)
      simp only [zero_smul, zero_add, zsmul_eq_mul, Int.cast_natCast]; field_simp
  exact Module.Finite.of_restrictScalars_finite ℤ _ _

end M172341

theorem OMA.solution : type_of% @OMA.S_mo_172341.main := by
  intro H
  let : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.mpr fun I hi => by
    by_cases e : I = ⊥
    · subst e; refine le_antisymm (fun x hx => ?_) bot_le
      have hu := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx (2 * x))
      change x = 0; rcases hu with h | h <;> nlinarith [sq_nonneg x]
    · have := hi.isMaximal_of_ne_bot e; exact Ideal.jacobson_eq_self_of_isMaximal
  have prime_id : ∀ m : Ideal ℤ, m.IsMaximal → ∃ p : ℕ, p.Prime ∧ m = Ideal.span {(p : ℤ)} := by
    intro I h; have := h
    exact ⟨I.absNorm, (Int.prime_absNorm _).mpr
      ((Ideal.prime_iff_isPrime (Ideal.IsMaximal.ne_bot_of_isIntegral_int I)).mpr h.isPrime),
      (Int.ideal_span_absNorm_eq_self _).symm⟩
  refine M172341.nonfinite (H ℤ M172341.M ?_ ?_)
  · intro m hm; obtain ⟨p, hp, rfl⟩ := prime_id m hm; exact M172341.separated hp
  · intro m hm; obtain ⟨p, hp, rfl⟩ := prime_id m hm; exact M172341.finite_residue hp
