import OMAStatements.S_mo_303645

/- Credit: the negative answer follows Fred Rohrer's comment of 2018-06-26 on the question
(https://mathoverflow.net/questions/303645), which says that the claim is not true. The specific
counterexample and this Lean formalization are this submission's own. -/


namespace IntegralFirstCoefficients

open PowerSeries

noncomputable section

def R : Subring (PowerSeries ℚ) where
  carrier := {f | constantCoeff f ∈ (Int.castRingHom ℚ).range ∧ coeff 1 f ∈ (Int.castRingHom ℚ).range}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro f g ⟨f₀, f₁⟩ ⟨g₀, g₁⟩
    exact ⟨by simpa only [map_add] using add_mem f₀ g₀,
           by simpa only [map_add] using add_mem f₁ g₁⟩
  neg_mem' := by
    intro f ⟨f₀, f₁⟩
    exact ⟨by simpa only [map_neg] using neg_mem f₀,
           by simpa only [map_neg] using neg_mem f₁⟩
  mul_mem' := by
    intro f g ⟨f₀, f₁⟩ ⟨g₀, g₁⟩
    exact ⟨by simpa only [map_mul] using mul_mem f₀ g₀,
           by simpa only [coeff_one_mul] using add_mem (mul_mem f₁ g₀) (mul_mem g₁ f₀)⟩

def x : R := ⟨X, by constructor <;> simp⟩

def tailTerm (g : PowerSeries ℚ) : R := ⟨X ^ 2 * g, by
  constructor
  · simp
  · simp [coeff_X_pow_mul']⟩

theorem cast_num {q : ℚ} (h : q ∈ (Int.castRingHom ℚ).range) : (q.num : ℚ) = q := by
  obtain ⟨z, rfl⟩ := h
  simp

def c₀ (f : R) : ℤ := (constantCoeff f.val).num

def c₁ (f : R) : ℤ := (coeff 1 f.val).num

theorem cast_c₀ (f : R) : (c₀ f : ℚ) = constantCoeff f.val := cast_num f.property.1

theorem cast_c₁ (f : R) : (c₁ f : ℚ) = coeff 1 f.val := cast_num f.property.2

def constant : R →+* ℤ where
  toFun := c₀
  map_zero' := by apply Int.cast_injective (α := ℚ); simp [cast_c₀]
  map_one' := by apply Int.cast_injective (α := ℚ); simp [cast_c₀]
  map_add' := by intro a b; apply Int.cast_injective (α := ℚ); simp [cast_c₀]
  map_mul' := by intro a b; apply Int.cast_injective (α := ℚ); simp [cast_c₀]

theorem linear_add (a b : R) : c₁ (a + b) = c₁ a + c₁ b := by
  apply Int.cast_injective (α := ℚ)
  simp [cast_c₁]

theorem linear_mul (a b : R) : c₁ (a * b) = c₁ a * constant b + c₁ b * constant a := by
  apply Int.cast_injective (α := ℚ)
  change (c₁ (a * b) : ℚ) = ((c₁ a * c₀ b + c₁ b * c₀ a : ℤ) : ℚ)
  simp [cast_c₁, cast_c₀, coeff_one_mul]

theorem const_surj : Function.Surjective constant := fun z => ⟨z, map_intCast _ _⟩

theorem kernel_le {Q : Ideal R} (hp : Q.IsPrime) (hn : Q ≠ ⊥) : RingHom.ker constant ≤ Q := by
  obtain ⟨f, hf, hne⟩ := (Submodule.ne_bot_iff _).mp hn
  have hf' : f.val ≠ 0 := fun hz => hne (Subtype.ext hz)
  let g := Inv_divided_by_X_pow_order hf'
  have he : x ^ (f.val.order.toNat + 2) = f * tailTerm g := by
    apply Subtype.ext
    change X ^ (f.val.order.toNat + 2) = f.val * (X ^ 2 * g)
    calc
      _ = X ^ f.val.order.toNat * X ^ 2 := pow_add _ _ _
      _ = (X ^ f.val.order.toNat * f.val.divXPowOrder) * (X ^ 2 * g) := by
        have hg : f.val.divXPowOrder * g = 1 := Inv_divided_by_X_pow_order_rightInv hf'
        calc
          _ = X ^ f.val.order.toNat * X ^ 2 * (f.val.divXPowOrder * g) := by rw [hg, mul_one]
          _ = _ := by ring
      _ = _ := by rw [X_pow_order_mul_divXPowOrder]
  have hx : x ∈ Q := hp.mem_of_pow_mem _ (he ▸ Q.mul_mem_right _ hf)
  intro a ha
  have hzero : constantCoeff a.val = 0 := by
    rw [← cast_c₀]
    change constant a = 0 at ha
    change (constant a : ℚ) = 0
    rw [ha, Int.cast_zero]
  obtain ⟨b, hb⟩ := X_dvd_iff.mpr hzero
  have heq : a ^ 3 = x * tailTerm (b ^ 3) := by
    apply Subtype.ext
    change a.val ^ 3 = X * (X ^ 2 * b ^ 3)
    rw [hb]
    ring
  exact hp.mem_of_pow_mem 3 (heq ▸ Q.mul_mem_right _ hx)

theorem small_height (Q : Ideal R) (hq : Q.IsPrime) : Q.height < ⊤ := by
  have hbound : Q.height ≤ (2 : ℕ) := by
    apply Ideal.height_le_iff.mpr
    intro J hj hjQ
    by_cases hJ : J = ⊥
    · simp [hJ, Ideal.height_bot]
    have hk := kernel_le hj hJ
    have he : (J.map constant).comap constant = J := by
      rw [Ideal.comap_map_of_surjective _ const_surj, ← RingHom.ker_eq_comap_bot, sup_of_le_left hk]
    have : (J.map constant).IsPrime := Ideal.map_isPrime_of_surjective const_surj hk
    by_cases hm : J.map constant = ⊥
    · have eq : J = RingHom.ker constant := by rw [← he, hm, RingHom.ker_eq_comap_bot]
      apply ENat.lt_two_iff.mpr
      apply (Ideal.height_le_iff (n := 1)).mpr
      intro I hi hIJ
      have hi0 : I = ⊥ := by
        by_contra hn
        exact hIJ.not_ge (eq ▸ kernel_le hi hn)
      simp [hi0, Ideal.height_bot]
    · have : (J.map constant).IsMaximal := IsPrime.to_maximal_ideal hm
      have hmax : J.IsMaximal := he ▸ Ideal.comap_isMaximal_of_surjective constant const_surj
      exact (hjQ.ne (hmax.eq_of_le hq.ne_top hjQ.le)).elim
  exact hbound.trans_lt (ENat.natCast_lt_top _)

def P : Ideal R := RingHom.ker ((Int.castRingHom (ZMod 2)).comp constant)

theorem mem_P (a : R) : a ∈ P ↔ (constant a : ZMod 2) = 0 := Iff.rfl

theorem square_coeff {a : R} (ha : a ∈ P ^ 2) : (c₁ a : ZMod 2) = 0 := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro b hb c hc
    simp [linear_mul, (mem_P b).mp hb, (mem_P c).mp hc]
  · intro b c hb hc
    simp [linear_add, hb, hc]

theorem square_in_all (n : ℕ) : x ^ 2 ∈ P ^ n := by
  have htwo : (2 : R) ∈ P := (mem_P _).2 (by rw [map_ofNat]; decide)
  have he : x ^ 2 = tailTerm (C (((2 : ℚ) ^ n)⁻¹)) * (2 : R) ^ n := by
    apply Subtype.ext
    change X ^ 2 = (X ^ 2 * C (((2 : ℚ) ^ n)⁻¹)) * (2 : PowerSeries ℚ) ^ n
    calc
      _ = X ^ 2 * C (((2 : ℚ) ^ n)⁻¹ * 2 ^ n) := by simp
      _ = _ := by simp only [map_mul, map_pow, map_ofNat, mul_assoc]
  exact he ▸ (P ^ n).mul_mem_left _ (Ideal.pow_mem_pow htwo _)

theorem intersection_not_prime : ¬ (⨅ (n : ℕ) (_ : 1 < n), P ^ n).IsPrime := by
  intro h
  have hx : x ^ 2 ∈ ⨅ (n : ℕ) (_ : 1 < n), P ^ n := by
    simp only [Ideal.mem_iInf]
    exact fun n _ => square_in_all n
  have hmem := h.mem_of_pow_mem 2 hx
  simp only [Ideal.mem_iInf] at hmem
  have hlin := square_coeff (hmem 2 (by decide))
  have hx1 : c₁ x = 1 := by simp [c₁, x]
  rw [hx1, Int.cast_one] at hlin
  exact one_ne_zero hlin

end

end IntegralFirstCoefficients

open IntegralFirstCoefficients

theorem OMA.solution : type_of% @OMA.S_mo_303645.main := by
  exact ⟨R, inferInstance, inferInstance, small_height, P, RingHom.ker_isPrime _, intersection_not_prime⟩
