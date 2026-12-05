import OMAStatements.S_mo_488530
import Mathlib

namespace OMA

open OMA.S_mo_488530

theorem mo_root : ∃ u : ℤ_[3], u * u = 3 * u + 1 := by
  have h := @hensels_lemma 3 _ ℤ _ _ (Polynomial.X ^ 2 - 3 * Polynomial.X - 1) 1 ?_
  · obtain ⟨z, hz, -⟩ := h
    refine ⟨z, ?_⟩
    simp [map_ofNat] at hz
    linear_combination hz
  · simp [map_ofNat]
    norm_num
    have h3 := @PadicInt.norm_p 3 _
    simp only [Nat.cast_ofNat] at h3
    rw [h3]
    norm_num

theorem mo_memL (q : ℚ) : q ∈ localizedIntegers 3 ↔ ∃ (a : ℤ) (k : ℕ), q = a / 3 ^ k := by
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨1, k, by push_cast; ring⟩
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, k, rfl⟩ := hx
      obtain ⟨b, m, rfl⟩ := hy
      refine ⟨a * 3 ^ m + b * 3 ^ k, k + m, ?_⟩
      push_cast
      field_simp
      ring
    | neg x _ hx =>
      obtain ⟨a, k, rfl⟩ := hx
      exact ⟨-a, k, by push_cast; ring⟩
  · rintro ⟨a, k, rfl⟩
    have h1 : (((3 : ℕ) : ℚ) ^ k)⁻¹ ∈ localizedIntegers 3 := AddSubgroup.subset_closure ⟨k, rfl⟩
    have h2 := zsmul_mem h1 a
    convert h2 using 1
    simp [zsmul_eq_mul, div_eq_mul_inv]

theorem mo_Zint (q : ℚ) (hq : q ∈ localizedIntegers 3) (h : ‖(q : ℚ_[3])‖ ≤ 1) :
    ∃ m : ℤ, q = m := by
  obtain ⟨a, k, rfl⟩ := (mo_memL q).1 hq
  have h1 : ((a / 3 ^ k : ℚ) : ℚ_[3]) = (a : ℚ_[3]) / ((3 : ℕ) : ℚ_[3]) ^ k := by push_cast; ring
  rw [h1, norm_div, Padic.norm_p_pow] at h
  have hpos : (0:ℝ) < ((3:ℕ):ℝ) ^ (-(k:ℤ)) := by positivity
  rw [div_le_one hpos] at h
  obtain ⟨m, hm⟩ := (Padic.norm_int_le_pow_iff_dvd a k).1 h
  refine ⟨m, ?_⟩
  rw [hm]; push_cast; field_simp

theorem mo_approx (u : ℤ_[3]) (k : ℕ) : ∃ c : ℤ, ‖(u : ℚ_[3]) - c‖ ≤ ((3:ℕ):ℝ) ^ (-(k:ℤ)) := by
  refine ⟨(PadicInt.appr u k : ℤ), ?_⟩
  have h := PadicInt.appr_spec k u
  rw [← PadicInt.norm_le_pow_iff_mem_span_pow] at h
  simpa [PadicInt.norm_def] using h

theorem mo_irr (u : ℤ_[3]) (hu : (u : ℚ_[3]) * u = 3 * u + 1) (a b : ℚ)
    (h : (a : ℚ_[3]) + (b : ℚ_[3]) * u = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp at h
    exact ⟨h, rfl⟩
  · exfalso
    have hb' : (b : ℚ_[3]) ≠ 0 := by exact_mod_cast hb
    have hu' : (u : ℚ_[3]) = ((-a / b : ℚ) : ℚ_[3]) := by
      push_cast
      field_simp
      linear_combination h
    have h3 : (((-a / b) * (-a / b) - 3 * (-a / b) - 1 : ℚ) : ℚ_[3]) = 0 := by
      have e : ((-a / b : ℚ) : ℚ_[3]) = (u : ℚ_[3]) := hu'.symm
      have e2 : (((-a / b) * (-a / b) - 3 * (-a / b) - 1 : ℚ) : ℚ_[3])
          = ((-a / b : ℚ) : ℚ_[3]) * ((-a / b : ℚ) : ℚ_[3]) - 3 * ((-a / b : ℚ) : ℚ_[3]) - 1 := by
        push_cast; ring
      rw [e2, e]
      linear_combination hu
    have hr : (-a / b) * (-a / b) - 3 * (-a / b) - 1 = 0 := by exact_mod_cast h3
    have hs : (2 * (-a / b) - 3) * (2 * (-a / b) - 3) = 13 := by linear_combination 4 * hr
    have h4 := Rat.mul_self_num (2 * (-a / b) - 3)
    rw [hs] at h4
    norm_num at h4
    set n := (2 * (-a / b) - 3).num
    have h5 : n ≤ 4 := by nlinarith
    have h6 : -4 ≤ n := by nlinarith
    interval_cases n <;> omega

end OMA

namespace OMA

open OMA.S_mo_488530

def mo_H (u : ℤ_[3]) : AddSubgroup (localizedIntegers 3 × localizedIntegers 3) where
  carrier := {z | ‖((z.1 : ℚ) : ℚ_[3]) + ((z.2 : ℚ) : ℚ_[3]) * (u : ℚ_[3])‖ ≤ 1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, Rat.cast_add] at *
    calc _ = ‖(((a.1:ℚ):ℚ_[3]) + ((a.2:ℚ):ℚ_[3]) * u) + (((b.1:ℚ):ℚ_[3]) + ((b.2:ℚ):ℚ_[3]) * u)‖ := by
            congr 1; ring
      _ ≤ max _ _ := Padic.nonarchimedean _ _
      _ ≤ 1 := max_le ha hb
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, AddSubgroup.coe_neg, Rat.cast_neg] at *
    calc _ = ‖-(((a.1:ℚ):ℚ_[3]) + ((a.2:ℚ):ℚ_[3]) * u)‖ := by congr 1; ring
      _ = _ := norm_neg _
      _ ≤ 1 := ha

def mo_c1 (u : ℤ_[3]) : mo_H u →+ ℚ :=
  (localizedIntegers 3).subtype.comp ((AddMonoidHom.fst _ _).comp (mo_H u).subtype)
def mo_c2 (u : ℤ_[3]) : mo_H u →+ ℚ :=
  (localizedIntegers 3).subtype.comp ((AddMonoidHom.snd _ _).comp (mo_H u).subtype)

theorem mo_mem (u : ℤ_[3]) (y : mo_H u) :
    ‖((mo_c1 u y : ℚ) : ℚ_[3]) + ((mo_c2 u y : ℚ) : ℚ_[3]) * (u : ℚ_[3])‖ ≤ 1 := y.2

theorem mo_c1_mem (u : ℤ_[3]) (y : mo_H u) : mo_c1 u y ∈ localizedIntegers 3 :=
  (y : localizedIntegers 3 × localizedIntegers 3).1.2
theorem mo_c2_mem (u : ℤ_[3]) (y : mo_H u) : mo_c2 u y ∈ localizedIntegers 3 :=
  (y : localizedIntegers 3 × localizedIntegers 3).2.2

theorem mo_ext (u : ℤ_[3]) {y y' : mo_H u} (h1 : mo_c1 u y = mo_c1 u y')
    (h2 : mo_c2 u y = mo_c2 u y') : y = y' :=
  Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

theorem mo_n1 {x y : ℚ_[3]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (Padic.nonarchimedean x y).trans (max_le hx hy)
theorem mo_n2 {x y : ℚ_[3]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
theorem mo_nu (u : ℤ_[3]) : ‖(u : ℚ_[3])‖ ≤ 1 := PadicInt.norm_le_one u
theorem mo_nint (m : ℤ) : ‖(m : ℚ_[3])‖ ≤ 1 := Padic.norm_int_le_one m

theorem mo_intMem (m : ℤ) : (m : ℚ) ∈ localizedIntegers 3 := (mo_memL _).2 ⟨m, 0, by simp⟩

def mo_iota (u : ℤ_[3]) : ℤ × ℤ →+ mo_H u where
  toFun z := ⟨(⟨(z.1 : ℚ), mo_intMem z.1⟩, ⟨(z.2 : ℚ), mo_intMem z.2⟩), by
      show ‖(((z.1 : ℚ)) : ℚ_[3]) + (((z.2 : ℚ)) : ℚ_[3]) * (u : ℚ_[3])‖ ≤ 1
      push_cast
      exact mo_n1 (mo_nint _) (mo_n2 (mo_nint _) (mo_nu u))⟩
  map_zero' := mo_ext u (by simp [mo_c1]) (by simp [mo_c2])
  map_add' := by
    intro a b
    exact mo_ext u (by simp [mo_c1]) (by simp [mo_c2])

theorem mo_c1_iota (u : ℤ_[3]) (z : ℤ × ℤ) : mo_c1 u (mo_iota u z) = z.1 := rfl
theorem mo_c2_iota (u : ℤ_[3]) (z : ℤ × ℤ) : mo_c2 u (mo_iota u z) = z.2 := rfl

theorem mo_iota_inj (u : ℤ_[3]) : Function.Injective (mo_iota u) := by
  intro a b hab
  have h1 := congrArg (mo_c1 u) hab
  have h2 := congrArg (mo_c2 u) hab
  rw [mo_c1_iota, mo_c1_iota] at h1
  rw [mo_c2_iota, mo_c2_iota] at h2
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

def mo_phi (u : ℤ_[3]) : mo_H u →+ RationalModIntegers :=
  (QuotientAddGroup.mk' _).comp (mo_c2 u)

theorem mo_phi_mem (u : ℤ_[3]) (y : mo_H u) : mo_phi u y ∈ pruferGroup 3 := by
  apply AddSubgroup.subset_closure
  obtain ⟨a, k, hak⟩ := (mo_memL _).1 (mo_c2_mem u y)
  refine ⟨k, ?_⟩
  show ((3:ℕ) ^ k) • ((QuotientAddGroup.mk (mo_c2 u y)) : RationalModIntegers) = 0
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, hak]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨a, ?_⟩
  simp [nsmul_eq_mul]
  field_simp

end OMA

namespace OMA

open OMA.S_mo_488530

theorem mo_sur (u : ℤ_[3]) (m : ℤ) (k : ℕ) : ∃ y : mo_H u, mo_c2 u y = m / 3 ^ k := by
  obtain ⟨c, hc⟩ := mo_approx u k
  refine ⟨⟨(⟨-(m : ℚ) * c / 3 ^ k, (mo_memL _).2 ⟨-(m * c), k, by push_cast; ring⟩⟩,
            ⟨m / 3 ^ k, (mo_memL _).2 ⟨m, k, rfl⟩⟩), ?_⟩, rfl⟩
  show ‖(((-(m : ℚ) * c / 3 ^ k : ℚ)) : ℚ_[3]) + (((m / 3 ^ k : ℚ)) : ℚ_[3]) * (u : ℚ_[3])‖ ≤ 1
  have e : (((-(m : ℚ) * c / 3 ^ k : ℚ)) : ℚ_[3]) + (((m / 3 ^ k : ℚ)) : ℚ_[3]) * (u : ℚ_[3])
      = (m : ℚ_[3]) * ((u : ℚ_[3]) - c) / ((3:ℕ) : ℚ_[3]) ^ k := by push_cast; ring
  rw [e, norm_div, norm_mul, Padic.norm_p_pow]
  have hpos : (0:ℝ) < ((3:ℕ):ℝ) ^ (-(k:ℤ)) := by positivity
  rw [div_le_one hpos]
  calc ‖(m : ℚ_[3])‖ * ‖(u : ℚ_[3]) - c‖ ≤ 1 * ((3:ℕ):ℝ) ^ (-(k:ℤ)) :=
        mul_le_mul (mo_nint m) hc (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem mo_phi_surj (u : ℤ_[3]) :
    Function.Surjective ((mo_phi u).codRestrict (pruferGroup 3) (mo_phi_mem u)) := by
  rintro ⟨x, hx⟩
  have hle : pruferGroup 3 ≤ (mo_phi u).range := by
    apply (AddSubgroup.closure_le _).2
    rintro z ⟨k, hk⟩
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hk
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hk
    obtain ⟨y, hy⟩ := mo_sur u m k
    refine ⟨y, ?_⟩
    show (QuotientAddGroup.mk (mo_c2 u y) : RationalModIntegers) = QuotientAddGroup.mk q
    congr 1
    rw [hy]
    simp [nsmul_eq_mul] at hm
    rw [hm]
    field_simp
  obtain ⟨y, hy⟩ := hle hx
  exact ⟨y, Subtype.ext hy⟩

theorem mo_ker (u : ℤ_[3]) :
    ((mo_phi u).codRestrict (pruferGroup 3) (mo_phi_mem u)).ker = (mo_iota u).range := by
  rw [AddMonoidHom.ker_codRestrict]
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro h
    have h' : (QuotientAddGroup.mk (mo_c2 u y) : RationalModIntegers) = 0 := h
    rw [QuotientAddGroup.eq_zero_iff] at h'
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h'
    have hn' : mo_c2 u y = n := by rw [← hn]; simp
    have h1 : ‖((mo_c1 u y : ℚ) : ℚ_[3])‖ ≤ 1 := by
      have e : ((mo_c1 u y : ℚ) : ℚ_[3]) = (((mo_c1 u y : ℚ) : ℚ_[3])
          + ((mo_c2 u y : ℚ) : ℚ_[3]) * u) + (-(n : ℚ_[3]) * u) := by
        rw [hn']; push_cast; ring
      rw [e]
      exact mo_n1 (mo_mem u y) (mo_n2 (by rw [norm_neg]; exact mo_nint n) (mo_nu u))
    obtain ⟨m, hm⟩ := mo_Zint _ (mo_c1_mem u y) h1
    exact ⟨(m, n), mo_ext u (by rw [hm]; rfl) (by rw [hn']; rfl)⟩
  · rintro ⟨⟨m, n⟩, rfl⟩
    show (QuotientAddGroup.mk ((n : ℤ) : ℚ) : RationalModIntegers) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp⟩

end OMA

namespace OMA

open OMA.S_mo_488530

theorem mo_Lcomb (u : ℤ_[3]) (a b : ℤ) (y : mo_H u) :
    (a : ℚ) * mo_c1 u y + b * mo_c2 u y ∈ localizedIntegers 3 := by
  have h1 := zsmul_mem (mo_c1_mem u y) a
  have h2 := zsmul_mem (mo_c2_mem u y) b
  have h3 := add_mem h1 h2
  simpa [zsmul_eq_mul] using h3

def mo_lin (u : ℤ_[3]) (a b c d : ℤ) (lam : ℚ_[3]) (hlam : ‖lam‖ ≤ 1)
    (hrel : ∀ x y : ℚ_[3], ((a:ℚ_[3]) * x + b * y) + ((c:ℚ_[3]) * x + d * y) * u
      = lam * (x + y * u)) : mo_H u →+ mo_H u where
  toFun y := ⟨(⟨(a:ℚ) * mo_c1 u y + b * mo_c2 u y, mo_Lcomb u a b y⟩,
      ⟨(c:ℚ) * mo_c1 u y + d * mo_c2 u y, mo_Lcomb u c d y⟩), by
      show ‖((((a:ℚ) * mo_c1 u y + b * mo_c2 u y : ℚ)) : ℚ_[3])
        + ((((c:ℚ) * mo_c1 u y + d * mo_c2 u y : ℚ)) : ℚ_[3]) * u‖ ≤ 1
      push_cast
      rw [hrel, norm_mul]
      exact mul_le_one₀ hlam (norm_nonneg _) (mo_mem u y)⟩
  map_zero' := mo_ext u (by simp [mo_c1]) (by simp [mo_c2])
  map_add' := by
    intro y z
    refine mo_ext u ?_ ?_
    · show (a:ℚ) * mo_c1 u (y + z) + b * mo_c2 u (y + z)
        = ((a:ℚ) * mo_c1 u y + b * mo_c2 u y) + ((a:ℚ) * mo_c1 u z + b * mo_c2 u z)
      rw [map_add, map_add]; ring
    · show (c:ℚ) * mo_c1 u (y + z) + d * mo_c2 u (y + z)
        = ((c:ℚ) * mo_c1 u y + d * mo_c2 u y) + ((c:ℚ) * mo_c1 u z + d * mo_c2 u z)
      rw [map_add, map_add]; ring

theorem mo_lin_c1 (u : ℤ_[3]) (a b c d : ℤ) (lam : ℚ_[3]) (hlam) (hrel) (y : mo_H u) :
    mo_c1 u (mo_lin u a b c d lam hlam hrel y) = (a:ℚ) * mo_c1 u y + b * mo_c2 u y := rfl
theorem mo_lin_c2 (u : ℤ_[3]) (a b c d : ℤ) (lam : ℚ_[3]) (hlam) (hrel) (y : mo_H u) :
    mo_c2 u (mo_lin u a b c d lam hlam hrel y) = (c:ℚ) * mo_c1 u y + d * mo_c2 u y := rfl

end OMA

namespace OMA

open OMA.S_mo_488530

theorem mo_hrel1 (u : ℤ_[3]) (hu : (u : ℚ_[3]) * u = 3 * u + 1) : ∀ x y : ℚ_[3],
    (((1:ℤ):ℚ_[3]) * x + ((3:ℤ):ℚ_[3]) * y) + (((3:ℤ):ℚ_[3]) * x + ((10:ℤ):ℚ_[3]) * y) * u
      = (1 + 3 * (u:ℚ_[3])) * (x + y * u) := by
  intro x y; push_cast; linear_combination (-3 * y) * hu

theorem mo_hrel2 (u : ℤ_[3]) (hu : (u : ℚ_[3]) * u = 3 * u + 1) : ∀ x y : ℚ_[3],
    (((10:ℤ):ℚ_[3]) * x + ((-3:ℤ):ℚ_[3]) * y) + (((-3:ℤ):ℚ_[3]) * x + ((1:ℤ):ℚ_[3]) * y) * u
      = (10 - 3 * (u:ℚ_[3])) * (x + y * u) := by
  intro x y; push_cast; linear_combination (3 * y) * hu

theorem mo_lam1 (u : ℤ_[3]) : ‖(1 + 3 * (u:ℚ_[3]))‖ ≤ 1 := by
  have h := PadicInt.norm_le_one (1 + 3 * u)
  rw [PadicInt.norm_def] at h
  push_cast at h
  exact h

theorem mo_lam2 (u : ℤ_[3]) : ‖(10 - 3 * (u:ℚ_[3]))‖ ≤ 1 := by
  have h := PadicInt.norm_le_one (10 - 3 * u)
  rw [PadicInt.norm_def] at h
  push_cast at h
  exact h

noncomputable def mo_alpha (u : ℤ_[3]) (hu : (u : ℚ_[3]) * u = 3 * u + 1) : mo_H u ≃+ mo_H u :=
  { toFun := mo_lin u 1 3 3 10 _ (mo_lam1 u) (mo_hrel1 u hu)
    invFun := mo_lin u 10 (-3) (-3) 1 _ (mo_lam2 u) (mo_hrel2 u hu)
    left_inv := fun y => mo_ext u (by simp only [mo_lin_c1, mo_lin_c2]; push_cast; ring)
      (by simp only [mo_lin_c1, mo_lin_c2]; push_cast; ring)
    right_inv := fun y => mo_ext u (by simp only [mo_lin_c1, mo_lin_c2]; push_cast; ring)
      (by simp only [mo_lin_c1, mo_lin_c2]; push_cast; ring)
    map_add' := map_add _ }

theorem mo_alpha_c1 (u : ℤ_[3]) (hu : (u : ℚ_[3]) * u = 3 * u + 1) (y : mo_H u) :
    mo_c1 u (mo_alpha u hu y) = mo_c1 u y + 3 * mo_c2 u y := by
  show ((1:ℤ):ℚ) * mo_c1 u y + ((3:ℤ):ℚ) * mo_c2 u y = _
  push_cast; ring

theorem mo_alpha_c2 (u : ℤ_[3]) (hu : (u : ℚ_[3]) * u = 3 * u + 1) (y : mo_H u) :
    mo_c2 u (mo_alpha u hu y) = 3 * mo_c1 u y + 10 * mo_c2 u y := by
  show ((3:ℤ):ℚ) * mo_c1 u y + ((10:ℤ):ℚ) * mo_c2 u y = _
  push_cast; ring

theorem mo_cond1 (u : ℤ_[3]) (hu : (u : ℚ_[3]) * u = 3 * u + 1) :
    (mo_iota u).range.map (mo_alpha u hu).toAddMonoidHom = (mo_iota u).range := by
  ext z
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, AddEquiv.coe_toAddMonoidHom]
  constructor
  · rintro ⟨w, ⟨⟨m, n⟩, rfl⟩, rfl⟩
    refine ⟨(m + 3 * n, 3 * m + 10 * n), mo_ext u ?_ ?_⟩
    · rw [mo_c1_iota, mo_alpha_c1, mo_c1_iota, mo_c2_iota]; push_cast; ring
    · rw [mo_c2_iota, mo_alpha_c2, mo_c1_iota, mo_c2_iota]; push_cast; ring
  · rintro ⟨⟨m, n⟩, rfl⟩
    refine ⟨mo_iota u (10 * m - 3 * n, -3 * m + n), ⟨_, rfl⟩, mo_ext u ?_ ?_⟩
    · rw [mo_c1_iota, mo_alpha_c1, mo_c1_iota, mo_c2_iota]; push_cast; ring
    · rw [mo_c2_iota, mo_alpha_c2, mo_c1_iota, mo_c2_iota]; push_cast; ring

theorem mo_cond2 (u : ℤ_[3]) (hu : (u : ℚ_[3]) * u = 3 * u + 1) :
    ∀ x : mo_H u, (3:ℕ) • x ∈ (mo_iota u).range →
      (mo_alpha u hu) x - x ∈ (mo_iota u).range := by
  rintro x ⟨⟨m, n⟩, hmn⟩
  have e1 : (m : ℚ) = 3 * mo_c1 u x := by
    have := congrArg (mo_c1 u) hmn
    rw [mo_c1_iota, map_nsmul] at this
    simpa [nsmul_eq_mul] using this
  have e2 : (n : ℚ) = 3 * mo_c2 u x := by
    have := congrArg (mo_c2 u) hmn
    rw [mo_c2_iota, map_nsmul] at this
    simpa [nsmul_eq_mul] using this
  refine ⟨(n, m + 3 * n), mo_ext u ?_ ?_⟩
  · rw [mo_c1_iota, map_sub, mo_alpha_c1]; push_cast; linarith
  · rw [mo_c2_iota, map_sub, mo_alpha_c2]; push_cast; linarith

theorem mo_cond3 (u : ℤ_[3]) (hu : (u : ℚ_[3]) * u = 3 * u + 1) :
    ∃ x : mo_H u, (mo_alpha u hu) x - x ∉ (mo_iota u).range := by
  obtain ⟨x, hx⟩ := mo_sur u 1 2
  refine ⟨x, ?_⟩
  rintro ⟨⟨m, n⟩, hmn⟩
  have := congrArg (mo_c1 u) hmn
  rw [mo_c1_iota, map_sub, mo_alpha_c1, hx] at this
  have h3 : (m : ℚ) * 3 = 1 := by rw [this]; push_cast; ring
  have h4 : m * 3 = 1 := by exact_mod_cast h3
  omega

end OMA

namespace OMA

open OMA.S_mo_488530

theorem mo_cyc {G : Type*} [AddCommGroup G] (ψ : G →+ ℚ) (hψ : Function.Injective ψ) (q : ℚ)
    (h : ∀ g, ψ g ∈ AddSubgroup.zmultiples q) : IsAddCyclic G := by
  let ψ' : G →+ AddSubgroup.zmultiples q := ψ.codRestrict _ h
  have hinj : Function.Injective ψ' := fun a b hab => hψ (congrArg Subtype.val hab)
  exact isAddCyclic_of_injective ψ' hinj

theorem mo_Zint' (q : ℚ) (hq : q ∈ localizedIntegers 3) (N : ℕ)
    (h : ‖(q : ℚ_[3])‖ ≤ (3:ℝ) ^ N) :
    q ∈ AddSubgroup.zmultiples (((3:ℚ) ^ N)⁻¹) := by
  have hq' : (3 ^ N : ℕ) • q ∈ localizedIntegers 3 := nsmul_mem hq _
  have hn : ‖(((3 ^ N : ℕ) • q : ℚ) : ℚ_[3])‖ ≤ 1 := by
    rw [nsmul_eq_mul]
    push_cast
    rw [norm_mul, norm_pow]
    have h3 : ‖(3 : ℚ_[3])‖ = (3:ℝ)⁻¹ := by simpa using @Padic.norm_p 3 _
    rw [h3, inv_pow, inv_mul_le_iff₀ (by positivity)]
    simpa using h
  obtain ⟨m, hm⟩ := mo_Zint _ hq' hn
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩
  rw [nsmul_eq_mul] at hm
  push_cast at hm
  rw [zsmul_eq_mul, ← hm]
  field_simp

end OMA

namespace OMA

open OMA.S_mo_488530

theorem mo_rank (u : ℤ_[3]) (hu : (u : ℚ_[3]) * u = 3 * u + 1) (J : AddSubgroup (mo_H u))
    (hJ : Module.rank ℤ J = 1) : IsAddCyclic J := by
  have hne : Module.rank ℤ J ≠ 0 := by rw [hJ]; exact one_ne_zero
  rw [Ne, rank_eq_zero_iff] at hne
  push_neg at hne
  obtain ⟨j0, hj0⟩ := hne
  have dep : ∀ y : J, ∃ s t : ℤ, s ≠ 0 ∧ s • y + t • j0 = 0 := by
    intro y
    by_contra hcon
    push_neg at hcon
    have hli : LinearIndependent ℤ ![y, j0] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      by_cases hs : s = 0
      · subst hs
        rw [zero_smul, zero_add] at hst
        refine ⟨rfl, ?_⟩
        by_contra ht
        exact hj0 t ht hst
      · exact absurd hst (hcon s t hs)
    have h2 := hli.cardinal_le_rank
    rw [hJ] at h2
    simp at h2
  let f1 : J →+ ℚ := (mo_c1 u).comp J.subtype
  let f2 : J →+ ℚ := (mo_c2 u).comp J.subtype
  have hext : ∀ y : J, f1 y = 0 → f2 y = 0 → y = 0 := by
    intro y h1 h2
    have : (y : mo_H u) = 0 := mo_ext u (by rw [map_zero]; exact h1) (by rw [map_zero]; exact h2)
    simpa using this
  have rel : ∀ y : J, ∀ s t : ℤ, s • y + t • j0 = 0 →
      (s : ℚ) * f1 y + t * f1 j0 = 0 ∧ (s : ℚ) * f2 y + t * f2 j0 = 0 := by
    intro y s t hst
    constructor
    · have := congrArg f1 hst
      rw [map_add, map_zsmul, map_zsmul, map_zero] at this
      simpa [zsmul_eq_mul] using this
    · have := congrArg f2 hst
      rw [map_add, map_zsmul, map_zsmul, map_zero] at this
      simpa [zsmul_eq_mul] using this
  have hab : ¬ (f1 j0 = 0 ∧ f2 j0 = 0) := by
    rintro ⟨h1, h2⟩
    exact hj0 1 one_ne_zero (by rw [one_smul]; exact hext j0 h1 h2)
  have hDpos : 0 < ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖ := by
    apply norm_pos_iff.2
    intro h0
    exact hab (mo_irr u hu _ _ h0)
  have key : ∀ y : J, ∀ s t : ℤ, s ≠ 0 → s • y + t • j0 = 0 →
      ‖((f1 y : ℚ) : ℚ_[3])‖ * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖
          ≤ ‖((f1 j0 : ℚ) : ℚ_[3])‖ ∧
      ‖((f2 y : ℚ) : ℚ_[3])‖ * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖
          ≤ ‖((f2 j0 : ℚ) : ℚ_[3])‖ := by
    intro y s t hs hst
    obtain ⟨e1, e2⟩ := rel y s t hst
    have hmem : ‖((f1 y : ℚ) : ℚ_[3]) + ((f2 y : ℚ) : ℚ_[3]) * u‖ ≤ 1 := mo_mem u (y : mo_H u)
    have E1 : (s : ℚ_[3]) * ((f1 y : ℚ) : ℚ_[3]) = -(t : ℚ_[3]) * ((f1 j0 : ℚ) : ℚ_[3]) := by
      have := congrArg (fun r : ℚ => (r : ℚ_[3])) e1
      push_cast at this
      linear_combination this
    have E2 : (s : ℚ_[3]) * ((f2 y : ℚ) : ℚ_[3]) = -(t : ℚ_[3]) * ((f2 j0 : ℚ) : ℚ_[3]) := by
      have := congrArg (fun r : ℚ => (r : ℚ_[3])) e2
      push_cast at this
      linear_combination this
    have EL : (s : ℚ_[3]) * (((f1 y : ℚ) : ℚ_[3]) + ((f2 y : ℚ) : ℚ_[3]) * u)
        = -(t : ℚ_[3]) * (((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u) := by
      linear_combination E1 + (u : ℚ_[3]) * E2
    have hs' : 0 < ‖(s : ℚ_[3])‖ := norm_pos_iff.2 (by exact_mod_cast hs)
    have N1 := congrArg norm E1
    have N2 := congrArg norm E2
    have NL := congrArg norm EL
    simp only [norm_mul, norm_neg] at N1 N2 NL
    constructor
    · have hh : ‖(s:ℚ_[3])‖ * (‖((f1 y : ℚ) : ℚ_[3])‖
          * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖)
          ≤ ‖(s:ℚ_[3])‖ * ‖((f1 j0 : ℚ) : ℚ_[3])‖ := by
        calc _ = (‖(s:ℚ_[3])‖ * ‖((f1 y : ℚ) : ℚ_[3])‖)
              * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖ := by ring
          _ = ‖(t:ℚ_[3])‖ * ‖((f1 j0 : ℚ) : ℚ_[3])‖
              * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖ := by rw [N1]
          _ = ‖((f1 j0 : ℚ) : ℚ_[3])‖ * (‖(t:ℚ_[3])‖
              * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖) := by ring
          _ = ‖((f1 j0 : ℚ) : ℚ_[3])‖ * (‖(s:ℚ_[3])‖
              * ‖((f1 y : ℚ) : ℚ_[3]) + ((f2 y : ℚ) : ℚ_[3]) * u‖) := by rw [NL]
          _ ≤ ‖((f1 j0 : ℚ) : ℚ_[3])‖ * (‖(s:ℚ_[3])‖ * 1) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left hh hs'
    · have hh : ‖(s:ℚ_[3])‖ * (‖((f2 y : ℚ) : ℚ_[3])‖
          * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖)
          ≤ ‖(s:ℚ_[3])‖ * ‖((f2 j0 : ℚ) : ℚ_[3])‖ := by
        calc _ = (‖(s:ℚ_[3])‖ * ‖((f2 y : ℚ) : ℚ_[3])‖)
              * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖ := by ring
          _ = ‖(t:ℚ_[3])‖ * ‖((f2 j0 : ℚ) : ℚ_[3])‖
              * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖ := by rw [N2]
          _ = ‖((f2 j0 : ℚ) : ℚ_[3])‖ * (‖(t:ℚ_[3])‖
              * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖) := by ring
          _ = ‖((f2 j0 : ℚ) : ℚ_[3])‖ * (‖(s:ℚ_[3])‖
              * ‖((f1 y : ℚ) : ℚ_[3]) + ((f2 y : ℚ) : ℚ_[3]) * u‖) := by rw [NL]
          _ ≤ ‖((f2 j0 : ℚ) : ℚ_[3])‖ * (‖(s:ℚ_[3])‖ * 1) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left hh hs'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt
    ((max ‖((f1 j0 : ℚ) : ℚ_[3])‖ ‖((f2 j0 : ℚ) : ℚ_[3])‖)
      / ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖) (by norm_num : (1:ℝ) < 3)
  rw [div_lt_iff₀ hDpos] at hN
  have bound : ∀ y : J, ‖((f1 y : ℚ) : ℚ_[3])‖ ≤ 3 ^ N ∧ ‖((f2 y : ℚ) : ℚ_[3])‖ ≤ 3 ^ N := by
    intro y
    obtain ⟨s, t, hs, hst⟩ := dep y
    obtain ⟨k1, k2⟩ := key y s t hs hst
    constructor
    · have : ‖((f1 y : ℚ) : ℚ_[3])‖ * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖
          ≤ 3 ^ N * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖ :=
        k1.trans ((le_max_left _ _).trans hN.le)
      exact le_of_mul_le_mul_right this hDpos
    · have : ‖((f2 y : ℚ) : ℚ_[3])‖ * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖
          ≤ 3 ^ N * ‖((f1 j0 : ℚ) : ℚ_[3]) + ((f2 j0 : ℚ) : ℚ_[3]) * u‖ :=
        k2.trans ((le_max_right _ _).trans hN.le)
      exact le_of_mul_le_mul_right this hDpos
  have zm1 : ∀ y : J, f1 y ∈ AddSubgroup.zmultiples (((3:ℚ) ^ N)⁻¹) := fun y =>
    mo_Zint' (f1 y) (mo_c1_mem u y.1) N (bound y).1
  have zm2 : ∀ y : J, f2 y ∈ AddSubgroup.zmultiples (((3:ℚ) ^ N)⁻¹) := fun y =>
    mo_Zint' (f2 y) (mo_c2_mem u y.1) N (bound y).2
  by_cases hb0 : f2 j0 = 0
  · have ha0 : f1 j0 ≠ 0 := fun h => hab ⟨h, hb0⟩
    refine mo_cyc f1 ?_ _ zm1
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨s, t, hs, hst⟩ := dep y
    obtain ⟨e1, e2⟩ := rel y s t hst
    rw [hy, mul_zero, zero_add] at e1
    have ht : (t : ℚ) = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact h
      · exact absurd h ha0
    rw [ht, zero_mul, add_zero] at e2
    have hf2 : f2 y = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact absurd (by exact_mod_cast h) hs
      · exact h
    exact hext y hy hf2
  · refine mo_cyc f2 ?_ _ zm2
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨s, t, hs, hst⟩ := dep y
    obtain ⟨e1, e2⟩ := rel y s t hst
    rw [hy, mul_zero, zero_add] at e2
    have ht : (t : ℚ) = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact h
      · exact absurd h hb0
    rw [ht, zero_mul, add_zero] at e1
    have hf1 : f1 y = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd (by exact_mod_cast h) hs
      · exact h
    exact hext y hf1 hy

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488530.main) := by
  intro h
  obtain ⟨u, hu0⟩ := OMA.mo_root
  have hu : (u : ℚ_[3]) * u = 3 * u + 1 := by
    have := congrArg (fun x : ℤ_[3] => (x : ℚ_[3])) hu0
    push_cast at this
    exact this
  exact h 3 Nat.prime_three ⟨1, rfl⟩ (OMA.mo_H u) (OMA.mo_iota u).range
    ⟨(AddMonoidHom.ofInjective (OMA.mo_iota_inj u)).symm⟩
    ⟨(QuotientAddGroup.quotientAddEquivOfEq (OMA.mo_ker u).symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (OMA.mo_phi_surj u))⟩
    (fun J hJ => OMA.mo_rank u hu J hJ)
    ⟨OMA.mo_alpha u hu, OMA.mo_cond1 u hu, OMA.mo_cond2 u hu, OMA.mo_cond3 u hu⟩
