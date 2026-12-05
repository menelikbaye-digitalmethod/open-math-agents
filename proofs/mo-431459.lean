import OMAStatements.S_mo_431459

namespace OMA.P431459

open MonoidAlgebra

section Abstract

variable {A : Type*} [Ring A]

/-- Vanishing of the two Tate cohomology groups of the image of `f`. -/
def Good {ι B : Type*} [AddCommGroup B] (τ ν : A) (f : (ι → A) →+ B) : Prop :=
  ∀ x : ι → A, (f (fun j => τ * x j) = 0 → ∃ w : ι → A, f x = f (fun j => ν * w j)) ∧
    (f (fun j => ν * x j) = 0 → ∃ w : ι → A, f x = f (fun j => τ * w j))

theorem good_step {ι κ B : Type*} [AddCommGroup B] (τ ν : A)
    (hτν : τ * ν = 0) (hντ : ν * τ = 0)
    (h1 : ∀ r : A, τ * r = 0 → ∃ w, r = ν * w) (h2 : ∀ r : A, ν * r = 0 → ∃ w, r = τ * w)
    (g : (κ → A) →+ (ι → A)) (hg : ∀ (r : A) x, g (fun j => r * x j) = fun j => r * g x j)
    (f : (ι → A) →+ B) (hfg : ∀ x, f x = 0 ↔ ∃ y, g y = x) (hgood : Good τ ν g) :
    Good τ ν f := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (hfg _).1 hx
    have hgy : g (fun j => ν * y j) = 0 := by
      rw [hg, hy]; funext j; simp [← mul_assoc, hντ]
    obtain ⟨z, hz⟩ := (hgood y).2 hgy
    have key : ∀ j, τ * (x j - g z j) = 0 := by
      intro j
      have h3 : τ * x j = τ * g z j := congrFun (hy.symm.trans (hz.trans (hg τ z))) j
      rw [mul_sub, h3, sub_self]
    choose w hw using fun j => h1 _ (key j)
    refine ⟨w, ?_⟩
    have hx' : x = (fun j => ν * w j) + g z := by
      funext j; simp only [Pi.add_apply, ← hw j, sub_add_cancel]
    rw [hx', map_add, (hfg _).2 ⟨z, rfl⟩, add_zero]
  · intro hx
    obtain ⟨y, hy⟩ := (hfg _).1 hx
    have hgy : g (fun j => τ * y j) = 0 := by
      rw [hg, hy]; funext j; simp [← mul_assoc, hτν]
    obtain ⟨z, hz⟩ := (hgood y).1 hgy
    have key : ∀ j, ν * (x j - g z j) = 0 := by
      intro j
      have h3 : ν * x j = ν * g z j := congrFun (hy.symm.trans (hz.trans (hg ν z))) j
      rw [mul_sub, h3, sub_self]
    choose w hw using fun j => h2 _ (key j)
    refine ⟨w, ?_⟩
    have hx' : x = (fun j => τ * w j) + g z := by
      funext j; simp only [Pi.add_apply, ← hw j, sub_add_cancel]
    rw [hx', map_add, (hfg _).2 ⟨z, rfl⟩, add_zero]

theorem good_of_isEmpty {ι B : Type*} [IsEmpty ι] [AddCommGroup B] (τ ν : A)
    (f : (ι → A) →+ B) : Good τ ν f := by
  intro x
  have hx : ∀ y : ι → A, y = 0 := fun y => funext fun j => isEmptyElim j
  exact ⟨fun _ => ⟨0, congrArg f ((hx _).trans (hx _).symm)⟩,
    fun _ => ⟨0, congrArg f ((hx _).trans (hx _).symm)⟩⟩

end Abstract

section Group

variable {G : Type*} [Group G]

theorem coeff_tau_mul (t : G) (w : MonoidAlgebra ℤ G) (z : G) :
    ((single t⁻¹ (1 : ℤ) - 1) * w).coeff z = w.coeff (t * z) - w.coeff z := by
  rw [sub_mul, one_mul, coeff_sub, Finsupp.sub_apply, coeff_single_mul_apply, inv_inv, one_mul]

theorem coeff_nu_mul (t : G) (m : ℕ) (x : MonoidAlgebra ℤ G) (z : G) :
    ((∑ i ∈ Finset.range m, single (t ^ i)⁻¹ (1 : ℤ)) * x).coeff z =
      ∑ i ∈ Finset.range m, x.coeff (t ^ i * z) := by
  rw [Finset.sum_mul, coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_single_mul_apply, inv_inv, one_mul]

theorem tau_nu_zero (t : G) (x : MonoidAlgebra ℤ G) :
    (single t⁻¹ (1 : ℤ) - 1) *
      ((∑ i ∈ Finset.range (orderOf t), single (t ^ i)⁻¹ (1 : ℤ)) * x) = 0 := by
  ext z
  rw [coeff_tau_mul, coeff_nu_mul, coeff_nu_mul, coeff_zero, Finsupp.zero_apply,
    ← Finset.sum_sub_distrib]
  have := Finset.sum_range_sub (fun i => x.coeff (t ^ i * z)) (orderOf t)
  simp only [pow_orderOf_eq_one, one_mul, pow_zero, sub_self] at this
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [pow_succ, mul_assoc]

theorem nu_tau_zero (t : G) (x : MonoidAlgebra ℤ G) :
    (∑ i ∈ Finset.range (orderOf t), single (t ^ i)⁻¹ (1 : ℤ)) *
      ((single t⁻¹ (1 : ℤ) - 1) * x) = 0 := by
  ext z
  rw [coeff_nu_mul, coeff_zero, Finsupp.zero_apply]
  simp only [coeff_tau_mul]
  have := Finset.sum_range_sub (fun i => x.coeff (t ^ i * z)) (orderOf t)
  simp only [pow_orderOf_eq_one, one_mul, pow_zero, sub_self] at this
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [pow_succ', mul_assoc]

/-- A choice of representative of the coset `⟨t⟩ y`. -/
noncomputable def rho (t y : G) : G :=
  Classical.epsilon (fun r : G => r * y⁻¹ ∈ Subgroup.zpowers t)

theorem rho_spec (t y : G) : rho t y * y⁻¹ ∈ Subgroup.zpowers t :=
  Classical.epsilon_spec (p := fun r : G => r * y⁻¹ ∈ Subgroup.zpowers t)
    ⟨y, by simp [Subgroup.one_mem]⟩

theorem rho_mul (t y h : G) (hh : h ∈ Subgroup.zpowers t) : rho t (h * y) = rho t y := by
  unfold rho
  congr 1
  funext r
  apply propext
  rw [mul_inv_rev, ← mul_assoc]
  exact (Subgroup.zpowers t).mul_mem_cancel_right (Subgroup.inv_mem _ hh)

theorem rho_rho (t y : G) : rho t (rho t y) = rho t y := by
  have := rho_mul t y _ (rho_spec t y)
  rwa [inv_mul_cancel_right] at this

theorem exists_pow_eq (t g : G) (ht : 0 < orderOf t) (hg : g ∈ Subgroup.zpowers t) :
    ∃ i < orderOf t, t ^ i = g := by
  classical
  have := (orderOf_pos_iff.1 ht).mem_zpowers_iff_mem_range_orderOf.1 hg
  simpa using this

theorem pow_inj_lt {t : G} {i j : ℕ} (hi : i < orderOf t) (hj : j < orderOf t)
    (h : t ^ i = t ^ j) : i = j :=
  pow_injOn_Iio_orderOf hi hj h

theorem pow_mem_zp (t : G) (i : ℕ) : t ^ i ∈ Subgroup.zpowers t :=
  Subgroup.pow_mem _ (Subgroup.mem_zpowers t) i

theorem acyc1 (t : G) (ht : 0 < orderOf t) (r : MonoidAlgebra ℤ G)
    (hr : (single t⁻¹ (1 : ℤ) - 1) * r = 0) :
    ∃ w, r = (∑ i ∈ Finset.range (orderOf t), single (t ^ i)⁻¹ (1 : ℤ)) * w := by
  classical
  have h1 : ∀ z, r.coeff (t * z) = r.coeff z := by
    intro z
    have := congrArg (fun q : MonoidAlgebra ℤ G => q.coeff z) hr
    simp only [coeff_tau_mul, coeff_zero, Finsupp.zero_apply] at this
    exact sub_eq_zero.1 this
  have hi : ∀ i z, r.coeff (t ^ i * z) = r.coeff z := by
    intro i
    induction i with
    | zero => intro z; rw [pow_zero, one_mul]
    | succ i ih => intro z; rw [pow_succ, mul_assoc, ih, h1]
  refine ⟨ofCoeff (r.coeff.filter fun y => rho t y = y), ?_⟩
  ext z
  rw [coeff_nu_mul]
  simp only [coeff_ofCoeff, Finsupp.filter_apply]
  obtain ⟨i0, hi0, hti0⟩ := exists_pow_eq t _ ht (rho_spec t z)
  have hrho : ∀ i, rho t (t ^ i * z) = rho t z := fun i => rho_mul t z _ (pow_mem_zp t i)
  simp only [hrho, hi]
  rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_range.2 hi0)]
  · have hc : rho t z = t ^ i0 * z := by rw [hti0, inv_mul_cancel_right]
    rw [if_pos hc]
  · intro i hi' hne
    rw [if_neg]
    intro h
    apply hne
    apply pow_inj_lt (Finset.mem_range.1 hi') hi0
    rw [hti0, h, mul_inv_cancel_right]

theorem acyc2 (t : G) (ht : 0 < orderOf t) (r : MonoidAlgebra ℤ G)
    (hr : (∑ i ∈ Finset.range (orderOf t), single (t ^ i)⁻¹ (1 : ℤ)) * r = 0) :
    ∃ w, r = (single t⁻¹ (1 : ℤ) - 1) * w := by
  classical
  have hN : ∀ z, ∑ i ∈ Finset.range (orderOf t), r.coeff (t ^ i * z) = 0 := by
    intro z
    have := congrArg (fun q : MonoidAlgebra ℤ G => q.coeff z) hr
    simpa only [coeff_nu_mul, coeff_zero, Finsupp.zero_apply] using this
  have hpos : ∀ y : G, ∃ i < orderOf t, t ^ i * rho t y = y := by
    intro y
    obtain ⟨i, hi, h⟩ := exists_pow_eq t (y * (rho t y)⁻¹) ht (by
      have := Subgroup.inv_mem _ (rho_spec t y); simpa using this)
    exact ⟨i, hi, by rw [h, inv_mul_cancel_right]⟩
  choose k hk hk' using hpos
  have hkuniq : ∀ y i, i < orderOf t → t ^ i * rho t y = y → k y = i := by
    intro y i hi h
    apply pow_inj_lt (hk y) hi
    exact mul_right_cancel ((hk' y).trans h.symm)
  let f : G → ℤ := fun z => ∑ j ∈ Finset.range (k z), r.coeff (t ^ j * rho t z)
  let S : Finset G :=
    r.coeff.support.biUnion fun y => (Finset.range (orderOf t)).image fun j => t ^ j * rho t y
  have hf : ∀ z, f z ≠ 0 → z ∈ S := by
    intro z hz
    have hz' : ∑ j ∈ Finset.range (k z), r.coeff (t ^ j * rho t z) ≠ 0 := hz
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz'
    refine Finset.mem_biUnion.2 ⟨t ^ j * rho t z, Finsupp.mem_support_iff.2 hne,
      Finset.mem_image.2 ⟨k z, Finset.mem_range.2 (hk z), ?_⟩⟩
    rw [rho_mul t _ _ (pow_mem_zp t j), rho_rho, hk' z]
  refine ⟨ofCoeff (Finsupp.onFinset S f hf), ?_⟩
  ext z
  rw [coeff_tau_mul]
  simp only [coeff_ofCoeff, Finsupp.onFinset_apply]
  have hrt : rho t (t * z) = rho t z := rho_mul t z t (Subgroup.mem_zpowers t)
  by_cases hlt : k z + 1 < orderOf t
  · have h5 : k (t * z) = k z + 1 :=
      hkuniq _ _ hlt (by rw [hrt, pow_succ', mul_assoc, hk' z])
    simp only [f, h5, hrt, Finset.sum_range_succ, hk' z]
    ring
  · have hkm : k z + 1 = orderOf t := by have := hk z; omega
    have h5 : k (t * z) = 0 := hkuniq _ _ ht (by
      rw [hrt, pow_zero, one_mul]
      calc rho t z = t ^ (k z + 1) * rho t z := by rw [hkm, pow_orderOf_eq_one, one_mul]
        _ = t * z := by rw [pow_succ', mul_assoc, hk' z])
    have hsum := hN (rho t z)
    rw [← hkm, Finset.sum_range_succ, hk' z] at hsum
    simp only [f, h5, Finset.range_zero, Finset.sum_empty, hrt]
    linarith

theorem tate_contra (t : G) (ht : 2 ≤ orderOf t) (n : ℕ → ℕ) (k : ℕ)
    (hn : ∀ i, k < i → n i = 0)
    (d : ∀ i, (Fin (n (i + 1)) → MonoidAlgebra ℤ G) →+ (Fin (n i) → MonoidAlgebra ℤ G))
    (ε : (Fin (n 0) → MonoidAlgebra ℤ G) →+ ℤ)
    (hdl : ∀ i (r : MonoidAlgebra ℤ G) x, d i (fun j => r * x j) = fun j => r * d i x j)
    (hεl : ∀ (g : G) x, ε (fun j => MonoidAlgebra.of ℤ G g * x j) = ε x)
    (hsurj : Function.Surjective ε)
    (hex0 : ∀ x, ε x = 0 ↔ ∃ y, d 0 y = x)
    (hex : ∀ i x, d i x = 0 ↔ ∃ y, d (i + 1) y = x) : False := by
  have hpos : 0 < orderOf t := by omega
  obtain ⟨τ, hτ⟩ : ∃ τ : MonoidAlgebra ℤ G, τ = single t⁻¹ 1 - 1 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : MonoidAlgebra ℤ G,
      ν = ∑ i ∈ Finset.range (orderOf t), single (t ^ i)⁻¹ 1 := ⟨_, rfl⟩
  have hτν : τ * ν = 0 := by
    have := tau_nu_zero t 1; rwa [mul_one, ← hτ, ← hν] at this
  have hντ : ν * τ = 0 := by
    have := nu_tau_zero t 1; rwa [mul_one, ← hτ, ← hν] at this
  have h1 : ∀ r, τ * r = 0 → ∃ w, r = ν * w := by
    rw [hτ, hν]; exact acyc1 t hpos
  have h2 : ∀ r, ν * r = 0 → ∃ w, r = τ * w := by
    rw [hτ, hν]; exact acyc2 t hpos
  have hgood : ∀ j i, i + j = k → Good τ ν (d i) := by
    intro j
    induction j with
    | zero =>
      intro i hi
      have h0 : n (i + 1) = 0 := hn _ (by omega)
      haveI : IsEmpty (Fin (n (i + 1))) := by rw [h0]; infer_instance
      exact good_of_isEmpty τ ν (d i)
    | succ j ih =>
      intro i hi
      exact good_step τ ν hτν hντ h1 h2 (d (i + 1)) (hdl (i + 1)) (d i) (hex i)
        (ih (i + 1) (by omega))
  have hgε : Good τ ν ε :=
    good_step τ ν hτν hντ h1 h2 (d 0) (hdl 0) ε hex0 (hgood k 0 (by omega))
  obtain ⟨x, hx⟩ := hsurj 1
  have hετ : ε (fun j => τ * x j) = 0 := by
    have h3 : (fun j => τ * x j) = (fun j => MonoidAlgebra.of ℤ G t⁻¹ * x j) - x := by
      funext j
      rw [Pi.sub_apply, hτ, sub_mul, one_mul, MonoidAlgebra.of_apply]
    rw [h3, map_sub, hεl, sub_self]
  obtain ⟨w, hw⟩ := (hgε x).1 hετ
  have hεν : ε (fun j => ν * w j) = (orderOf t : ℤ) * ε w := by
    have h3 : (fun j => ν * w j) =
        ∑ i ∈ Finset.range (orderOf t), (fun j => MonoidAlgebra.of ℤ G (t ^ i)⁻¹ * w j) := by
      funext j
      simp only [Finset.sum_apply, hν, Finset.sum_mul, MonoidAlgebra.of_apply]
    rw [h3, map_sum]
    simp only [hεl, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hx, hεν] at hw
  have hd : (orderOf t : ℤ) ∣ 1 := ⟨ε w, hw⟩
  have h1' := Int.eq_one_of_dvd_one (by positivity) hd
  omega

theorem eps_zero_of_basis {n0 : ℕ} (ε : (Fin n0 → MonoidAlgebra ℤ G) →+ ℤ)
    (hεl : ∀ (g : G) x, ε (fun j => MonoidAlgebra.of ℤ G g * x j) = ε x)
    (h : ∀ i, ε (Pi.single i 1) = 0) (x : Fin n0 → MonoidAlgebra ℤ G) : ε x = 0 := by
  classical
  have hsmul : ∀ (v : Fin n0 → MonoidAlgebra ℤ G), ε v = 0 →
      ∀ r : MonoidAlgebra ℤ G, ε (fun l => r * v l) = 0 := by
    intro v hv r
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      rw [show (fun l => (0 : MonoidAlgebra ℤ G) * v l) = 0 from funext fun l => by simp]
      exact map_zero ε
    | add a b ha hb =>
      have h3 : (fun l => (a + b) * v l) = (fun l => a * v l) + (fun l => b * v l) := by
        funext l; simp [add_mul]
      rw [h3, map_add, ha, hb, add_zero]
    | single g a =>
      let φ : ℤ →+ ℤ :=
        { toFun := fun a => ε (fun l => single g a * v l)
          map_zero' := by
            show ε (fun l => single g (0 : ℤ) * v l) = 0
            rw [show (fun l => single g (0 : ℤ) * v l) = 0 from funext fun l => by simp]
            exact map_zero ε
          map_add' := by
            intro a b
            show ε (fun l => single g (a + b) * v l) =
              ε (fun l => single g a * v l) + ε (fun l => single g b * v l)
            rw [← map_add]
            congr 1
            funext l
            simp [single_add, add_mul] }
      have hφ : φ = 0 := AddMonoidHom.ext_int (by
        show ε (fun l => single g 1 * v l) = 0
        rw [← hv, ← hεl g v, MonoidAlgebra.of_apply])
      exact congrArg (fun ψ : ℤ →+ ℤ => ψ a) hφ
  have hx : x = ∑ j, (fun l => x j * (Pi.single j 1 : Fin n0 → MonoidAlgebra ℤ G) l) := by
    funext l; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]
  exact Finset.sum_eq_zero fun j _ => hsmul _ (h j) (x j)

theorem closure_eq_top {n0 n1 : ℕ}
    (d0 : (Fin n1 → MonoidAlgebra ℤ G) →+ (Fin n0 → MonoidAlgebra ℤ G))
    (ε : (Fin n0 → MonoidAlgebra ℤ G) →+ ℤ)
    (hdl : ∀ (r : MonoidAlgebra ℤ G) x, d0 (fun j => r * x j) = fun j => r * d0 x j)
    (hεl : ∀ (g : G) x, ε (fun j => MonoidAlgebra.of ℤ G g * x j) = ε x)
    (hsurj : Function.Surjective ε) (hex0 : ∀ x, ε x = 0 ↔ ∃ y, d0 y = x)
    (Δ : Subgroup G)
    (hΔ : ∀ j l, ∀ s ∈ (d0 (Pi.single j 1) l).coeff.support, s ∈ Δ) : Δ = ⊤ := by
  classical
  by_contra hne
  obtain ⟨g, hg⟩ : ∃ g, g ∉ Δ := by
    by_contra h
    push_neg at h
    exact hne (eq_top_iff.2 fun x _ => h x)
  let π : MonoidAlgebra ℤ G →+ MonoidAlgebra ℤ G :=
    { toFun := fun x => ofCoeff (x.coeff.filter (· ∈ Δ))
      map_zero' := by ext; simp [Finsupp.filter_apply]
      map_add' := by
        intro a b
        ext y
        simp only [coeff_ofCoeff, coeff_add, Finsupp.filter_apply, Finsupp.add_apply]
        split_ifs <;> simp }
  have hπ : ∀ x y, (π x).coeff y = if y ∈ Δ then x.coeff y else 0 := by
    intro x y; rfl
  have hps : ∀ (h : G) (a : ℤ), π (single h a) = if h ∈ Δ then single h a else 0 := by
    intro h a
    ext z
    rw [hπ]
    by_cases hz : z = h
    · subst hz; split_ifs <;> simp
    · split_ifs <;> simp [Finsupp.single_apply, Ne.symm hz]
  have hπmul : ∀ v : MonoidAlgebra ℤ G, (∀ s ∈ v.coeff.support, s ∈ Δ) →
      ∀ x, π (x * v) = π x * v := by
    intro v hv x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
    | single h a =>
      ext y
      rw [hπ, hps]
      by_cases hh : h ∈ Δ
      · rw [if_pos hh, coeff_single_mul_apply]
        split_ifs with hy
        · rfl
        · by_contra hc
          have h6 : h⁻¹ * y ∈ Δ := by
            by_contra h7
            apply hc
            rw [Finsupp.notMem_support_iff.1 (fun hm => h7 (hv _ hm)), mul_zero]
          apply hy
          have := Δ.mul_mem hh h6
          simpa using this
      · rw [if_neg hh, zero_mul, coeff_zero, Finsupp.zero_apply, coeff_single_mul_apply]
        split_ifs with hy
        · have h6 : h⁻¹ * y ∉ Δ := by
            intro h7
            apply hh
            have := Δ.mul_mem hy (Δ.inv_mem h7)
            simpa using this
          rw [Finsupp.notMem_support_iff.1 (fun hm => h6 (hv _ hm)), mul_zero]
        · rfl
  have hdec : ∀ (y : Fin n1 → MonoidAlgebra ℤ G) l,
      d0 y l = ∑ j, y j * d0 (Pi.single j 1) l := by
    intro y l
    have h3 : y = ∑ j, (fun l' => y j * (Pi.single j 1 : Fin n1 → MonoidAlgebra ℤ G) l') := by
      funext l'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h3]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdl]
  have hεe : ∀ i, ε (Pi.single i 1) = 0 := by
    intro i
    have hx0 : ε (Pi.single i (MonoidAlgebra.of ℤ G g - 1)) = 0 := by
      have h3 : Pi.single i (MonoidAlgebra.of ℤ G g - 1) =
          (fun l => MonoidAlgebra.of ℤ G g * (Pi.single i 1 : Fin n0 → MonoidAlgebra ℤ G) l) -
            Pi.single i 1 := by
        funext l
        by_cases hl : l = i
        · subst hl; simp
        · simp [hl]
      rw [h3, map_sub, hεl, sub_self]
    obtain ⟨y, hy⟩ := (hex0 _).1 hx0
    have key : (fun l => π ((Pi.single i (MonoidAlgebra.of ℤ G g - 1) : Fin n0 → MonoidAlgebra ℤ G) l)) =
        d0 (fun j => π (y j)) := by
      funext l
      rw [← hy, hdec y l, hdec (fun j => π (y j)) l, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hπmul _ (hΔ j l) (y j)
    have hval : (fun l => π ((Pi.single i (MonoidAlgebra.of ℤ G g - 1) : Fin n0 → MonoidAlgebra ℤ G) l)) =
        -Pi.single i 1 := by
      funext l
      by_cases hl : l = i
      · subst hl
        simp only [Pi.single_eq_same, Pi.neg_apply]
        rw [map_sub, MonoidAlgebra.of_apply, MonoidAlgebra.one_def, hps, hps, if_neg hg,
          if_pos Δ.one_mem, zero_sub]
      · simp [hl]
    have h4 : ε (-Pi.single i 1) = 0 := by
      rw [← hval, key]; exact (hex0 _).2 ⟨_, rfl⟩
    rwa [map_neg, neg_eq_zero] at h4
  obtain ⟨x, hx⟩ := hsurj 1
  rw [eps_zero_of_basis ε hεl hεe x] at hx
  exact zero_ne_one hx

theorem central_conj (c : MonoidAlgebra ℤ G) (hc : ∀ r, c * r = r * c) (g s : G) :
    c.coeff (g * s * g⁻¹) = c.coeff s := by
  have h : c = MonoidAlgebra.of ℤ G g * c * MonoidAlgebra.of ℤ G g⁻¹ := by
    rw [← hc, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  conv_lhs => rw [h]
  simp only [MonoidAlgebra.of_apply, mul_assoc, coeff_single_mul_apply, coeff_mul_single_apply]
  simp [mul_assoc]

theorem finiteIndex_centralizer (s : G) (T : Set G) (hT : T.Finite)
    (hs : ∀ g : G, g * s * g⁻¹ ∈ T) :
    (Subgroup.centralizer ({s} : Set G)).FiniteIndex := by
  have : Finite T := hT.to_subtype
  let f : G ⧸ Subgroup.centralizer ({s} : Set G) → T :=
    Quotient.lift (fun g => (⟨g * s * g⁻¹, hs g⟩ : T)) (by
      intro a b hab
      have hu := Subgroup.mem_centralizer_singleton_iff.1 (QuotientGroup.leftRel_apply.1 hab)
      apply Subtype.ext
      show a * s * a⁻¹ = b * s * b⁻¹
      calc a * s * a⁻¹ = a * (s * (a⁻¹ * b)) * b⁻¹ := by simp [mul_assoc]
        _ = a * (a⁻¹ * b * s) * b⁻¹ := by rw [hu]
        _ = b * s * b⁻¹ := by simp [mul_assoc])
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    have h2 : a * s * a⁻¹ = b * s * b⁻¹ := congrArg Subtype.val hab
    apply QuotientGroup.eq.2
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc a⁻¹ * b * s = a⁻¹ * (b * s * b⁻¹) * b := by simp [mul_assoc]
      _ = a⁻¹ * (a * s * a⁻¹) * b := by rw [h2]
      _ = s * (a⁻¹ * b) := by simp [mul_assoc]
  have : Finite (G ⧸ Subgroup.centralizer ({s} : Set G)) := Finite.of_injective f hf
  exact Subgroup.finiteIndex_of_finite_quotient

theorem center_finiteIndex (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hfin : ∀ s ∈ S, (Subgroup.centralizer ({s} : Set G)).FiniteIndex) :
    (Subgroup.center G).FiniteIndex := by
  haveI := Subgroup.finiteIndex_iInf' (fun s => Subgroup.centralizer ({s} : Set G)) hfin
  refine Subgroup.finiteIndex_of_le (H := ⨅ s ∈ S, Subgroup.centralizer ({s} : Set G)) ?_
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro g
  have hS' : Subgroup.closure (S : Set G) ≤ Subgroup.centralizer ({x} : Set G) := by
    rw [Subgroup.closure_le]
    intro s hs
    have h3 := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hx s) hs
    rw [Subgroup.mem_centralizer_singleton_iff] at h3
    show s ∈ Subgroup.centralizer ({x} : Set G)
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact h3.symm
  have hg : g ∈ Subgroup.centralizer ({x} : Set G) := hS' (by rw [hS]; exact Subgroup.mem_top g)
  rw [Subgroup.mem_centralizer_singleton_iff] at hg
  exact hg

theorem commutator_pow_index [(Subgroup.center G).FiniteIndex] (a b : G) :
    (a * b * a⁻¹ * b⁻¹) ^ (Subgroup.center G).index = 1 := by
  rw [← MonoidHom.transferCenterPow_apply, map_mul, map_mul, map_mul,
    map_inv, map_inv]
  have hc : ∀ u v : Subgroup.center G, u * v = v * u :=
    fun u v => Subtype.ext (Subgroup.mem_center_iff.1 v.2 u)
  rw [hc (MonoidHom.transferCenterPow G a) (MonoidHom.transferCenterPow G b),
    mul_inv_cancel_right, mul_inv_cancel]
  rfl

end Group

end OMA.P431459

open OMA.P431459 in
theorem OMA.solution : type_of% @OMA.S_mo_431459.main := by
  rintro G _ ⟨n, k, hn, d, ε, hdl, hdr, hεl, -, hsurj, hex0, hex⟩ a b
  classical
  by_contra hab
  let c : Fin (n 1) → Fin (n 0) → MonoidAlgebra ℤ G := fun j l => d 0 (Pi.single j 1) l
  let S : Finset G :=
    Finset.univ.biUnion fun j => Finset.univ.biUnion fun l => (c j l).coeff.support
  have hcS : ∀ j l, ∀ s ∈ (c j l).coeff.support, s ∈ S := by
    intro j l s hs
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, hs⟩⟩
  have hclos : Subgroup.closure (S : Set G) = ⊤ :=
    closure_eq_top (d 0) ε (hdl 0) hεl hsurj hex0 _
      (fun j l s hs => Subgroup.subset_closure (hcS j l s hs))
  have hcentral : ∀ j l (r : MonoidAlgebra ℤ G), c j l * r = r * c j l := by
    intro j l r
    have h1 := congrFun (hdr 0 r (Pi.single j 1)) l
    have h2 := congrFun (hdl 0 r (Pi.single j 1)) l
    have h3 : (fun l' => (Pi.single j 1 : Fin (n 1) → MonoidAlgebra ℤ G) l' * r) =
        (fun l' => r * (Pi.single j 1 : Fin (n 1) → MonoidAlgebra ℤ G) l') := by
      funext l'
      by_cases h : l' = j
      · subst h; simp
      · simp [h]
    rw [h3, h2] at h1
    exact h1.symm
  have hfin : ∀ s ∈ S, (Subgroup.centralizer ({s} : Set G)).FiniteIndex := by
    intro s hs
    obtain ⟨j, -, hs⟩ := Finset.mem_biUnion.1 hs
    obtain ⟨l, -, hs⟩ := Finset.mem_biUnion.1 hs
    refine finiteIndex_centralizer s _ (c j l).coeff.support.finite_toSet (fun g => ?_)
    have h4 := central_conj (c j l) (hcentral j l) g s
    simp only [Finset.mem_coe, Finsupp.mem_support_iff] at hs ⊢
    rw [h4]
    exact hs
  haveI := center_finiteIndex S hclos hfin
  have hpow := commutator_pow_index a b
  have hne : a * b * a⁻¹ * b⁻¹ ≠ 1 := by
    intro h
    apply hab
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    exact h
  have hfo : IsOfFinOrder (a * b * a⁻¹ * b⁻¹) := isOfFinOrder_iff_pow_eq_one.2
    ⟨_, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, hpow⟩
  have h2 : 2 ≤ orderOf (a * b * a⁻¹ * b⁻¹) := by
    have h0 := hfo.orderOf_pos
    have h1 : orderOf (a * b * a⁻¹ * b⁻¹) ≠ 1 := fun h => hne (orderOf_eq_one_iff.1 h)
    omega
  exact tate_contra _ h2 n k hn d ε hdl hεl hsurj hex0 hex
