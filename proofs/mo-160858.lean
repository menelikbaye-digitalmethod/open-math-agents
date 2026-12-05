import OMAStatements.S_mo_160858

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Polynomial

namespace MO160858Proof

private def red (p r : ℕ) (hr : 1 ≤ r) : ZMod (p ^ r) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)

private noncomputable def pi (p r : ℕ) (hr : 1 ≤ r) : (ZMod (p ^ r))[X] →+* (ZMod p)[X] :=
  Polynomial.mapRingHom (red p r hr)

private lemma red_surjective {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    Function.Surjective (red p r hr) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro y
  refine ⟨(y.val : ZMod (p ^ r)), ?_⟩
  simp [red]

private lemma pi_surjective {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    Function.Surjective (pi p r hr) :=
  Polynomial.map_surjective _ (red_surjective hp hr)

private lemma pi_eq_zero_iff {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (q : (ZMod (p ^ r))[X]) :
    pi p r hr q = 0 ↔ ∃ q' : (ZMod (p ^ r))[X], q = C (p : ZMod (p ^ r)) * q' := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  constructor
  · intro hq
    let q' : (ZMod (p ^ r))[X] :=
      ∑ i ∈ q.support, monomial i (((q.coeff i).val / p : ℕ) : ZMod (p ^ r))
    refine ⟨q', ?_⟩
    ext i
    rw [coeff_C_mul]
    simp only [q', finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    by_cases hi : q.coeff i = 0
    · rw [if_neg (not_not.mpr hi), mul_zero, hi]
    · rw [if_pos hi]
      have hcoeff : red p r hr (q.coeff i) = 0 := by
        have := congr_arg (fun f => f.coeff i) hq
        simpa [pi, coeff_map] using this
      have hdvd : p ∣ (q.coeff i).val := by
        have hx' : ((q.coeff i).val : ZMod p) = 0 := by
          simpa [red, ZMod.natCast_zmod_val] using hcoeff
        exact (ZMod.natCast_eq_zero_iff _ p).mp hx'
      calc q.coeff i = ((q.coeff i).val : ZMod (p ^ r)) := (ZMod.natCast_zmod_val _).symm
        _ = ((p * ((q.coeff i).val / p) : ℕ) : ZMod (p ^ r)) := by rw [Nat.mul_div_cancel' hdvd]
        _ = (p : ZMod (p ^ r)) * (((q.coeff i).val / p : ℕ) : ZMod (p ^ r)) := by push_cast; rfl
  · rintro ⟨q', rfl⟩
    simp [pi, red]

private lemma C_p_pow_r (p r : ℕ) : (C (p : ZMod (p ^ r))) ^ r = 0 := by
  rw [← map_pow, ← Nat.cast_pow, ZMod.natCast_self, map_zero]

private lemma isUnit_iff_pi_isUnit {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (g : (ZMod (p ^ r))[X]) :
    IsUnit g ↔ IsUnit (pi p r hr g) := by
  constructor
  · exact IsUnit.map (pi p r hr)
  · intro hg
    rcases isUnit_iff_exists_inv.mp hg with ⟨h, hh⟩
    rcases pi_surjective hp hr h with ⟨h₀, rfl⟩
    have hker : pi p r hr (1 - g * h₀) = 0 := by
      rw [map_sub, map_one, map_mul, hh, sub_self]
    rcases (pi_eq_zero_iff hp hr _).mp hker with ⟨w, hw⟩
    set z : (ZMod (p ^ r))[X] := C (p : ZMod (p ^ r)) * w
    have hzr : z ^ r = 0 := by
      rw [mul_pow, C_p_pow_r, zero_mul]
    have hgh : g * h₀ = 1 - z := by
      have : 1 - g * h₀ = z := hw
      linear_combination -this
    have hinv : (1 - z) * (∑ k ∈ Finset.range r, z ^ k) = 1 := by
      have hgeom := geom_sum_mul_neg z r
      have h1 : (1 - z) * ∑ k ∈ Finset.range r, z ^ k = 1 - z ^ r := by
        linear_combination hgeom
      rw [h1, hzr, sub_zero]
    exact isUnit_iff_exists_inv.mpr ⟨h₀ * ∑ k ∈ Finset.range r, z ^ k, by
      rw [← mul_assoc, hgh, hinv]⟩

private lemma weierstrass_step {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (g : (ZMod (p ^ r))[X]) {d : ℕ}
    (hmon : (pi p r hr g).Monic) (hdeg : (pi p r hr g).natDegree = d) :
    ∀ k : ℕ, ∃ u gm : (ZMod (p ^ r))[X],
      pi p r hr u = 1 ∧ gm.Monic ∧ gm.natDegree = d ∧
      ∃ q : (ZMod (p ^ r))[X], g - u * gm = C (p : ZMod (p ^ r)) ^ (k + 1) * q := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : Nontrivial (ZMod (p ^ r)) := ZMod.nontrivial_iff.mpr (by
    have h1 : 1 < p := hp.one_lt
    have h2 : p ≤ p ^ r := Nat.le_self_pow (by omega) p
    omega)
  intro k
  induction k with
  | zero =>
    let g₁ : (ZMod (p ^ r))[X] := X ^ d + ∑ i ∈ Finset.range d, monomial i (g.coeff i)
    have hg₁_coeff : ∀ j, g₁.coeff j = if j = d then 1 else if j < d then g.coeff j else 0 := by
      intro j
      simp only [g₁, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_monomial,
        Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with h1 h2
      · omega
      · simp
      · simp
      · simp
    have hg₁_deg : g₁.natDegree = d := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [hg₁_coeff]
        split_ifs <;> first | omega | rfl
      · rw [hg₁_coeff]
        simp
    have hg₁_mon : g₁.Monic := by
      rw [Monic, leadingCoeff, hg₁_deg, hg₁_coeff]
      simp
    have hpi_eq : pi p r hr g₁ = pi p r hr g := by
      ext j
      simp only [pi, Polynomial.coe_mapRingHom, coeff_map, hg₁_coeff]
      split_ifs with h1 h2
      · subst h1
        rw [map_one]
        have : (pi p r hr g).coeff (pi p r hr g).natDegree = 1 := hmon.leadingCoeff
        rw [hdeg] at this
        simpa [pi] using this.symm
      · rfl
      · rw [map_zero]
        have hj : (pi p r hr g).natDegree < j := by omega
        simpa [pi, coeff_map] using (coeff_eq_zero_of_natDegree_lt hj).symm
    have hker : pi p r hr (g - 1 * g₁) = 0 := by
      rw [map_sub, map_mul, map_one, one_mul, hpi_eq, sub_self]
    rcases (pi_eq_zero_iff hp hr _).mp hker with ⟨q, hq⟩
    exact ⟨1, g₁, map_one _, hg₁_mon, hg₁_deg, q, by simpa using hq⟩
  | succ k ih =>
    rcases ih with ⟨u, gm, hu, hgm_mon, hgm_deg, q, hq⟩
    let s : (ZMod (p ^ r))[X] := q /ₘ gm
    let t : (ZMod (p ^ r))[X] := q %ₘ gm
    have hdiv : s * gm + t = q := by
      have h := modByMonic_add_div q gm
      linear_combination h
    have ht_lt : t.degree < gm.degree := degree_modByMonic_lt q hgm_mon
    have ht_coeff : ∀ j ≥ d, t.coeff j = 0 := by
      intro j hj
      apply coeff_eq_zero_of_degree_lt
      calc t.degree < gm.degree := ht_lt
        _ = (d : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hgm_mon.ne_zero, hgm_deg]
        _ ≤ (j : WithBot ℕ) := by exact_mod_cast hj
    let u' : (ZMod (p ^ r))[X] := u + C (p : ZMod (p ^ r)) ^ (k + 1) * s
    let g' : (ZMod (p ^ r))[X] := gm + C (p : ZMod (p ^ r)) ^ (k + 1) * t
    have hu' : pi p r hr u' = 1 := by
      simp only [u', map_add, hu, map_mul, map_pow]
      simp [pi, red]
    have hg'_coeff : ∀ j ≥ d, g'.coeff j = gm.coeff j := by
      intro j hj
      simp only [g', coeff_add, ← map_pow, coeff_C_mul, ht_coeff j hj, mul_zero, add_zero]
    have hg'_deg : g'.natDegree = d := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro j hj
        rw [hg'_coeff j (by omega)]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [hg'_coeff d le_rfl, ← hgm_deg, ← leadingCoeff, hgm_mon.leadingCoeff]
        exact one_ne_zero
    have hg'_mon : g'.Monic := by
      rw [Monic, leadingCoeff, hg'_deg, hg'_coeff d le_rfl, ← hgm_deg, ← leadingCoeff]
      exact hgm_mon.leadingCoeff
    have hu_sub : pi p r hr (u - 1) = 0 := by
      rw [map_sub, hu, map_one, sub_self]
    rcases (pi_eq_zero_iff hp hr _).mp hu_sub with ⟨w, hw⟩
    refine ⟨u', g', hu', hg'_mon, hg'_deg, -(w * t + C (p : ZMod (p ^ r)) ^ k * s * t), ?_⟩
    have hu_eq : u = 1 + C (p : ZMod (p ^ r)) * w := by linear_combination hw
    have hg_eq : g = u * gm + C (p : ZMod (p ^ r)) ^ (k + 1) * q := by linear_combination hq
    simp only [u', g']
    rw [hg_eq, ← hdiv, hu_eq]
    ring

private lemma weierstrass_prep {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (g : (ZMod (p ^ r))[X]) {d : ℕ}
    (hmon : (pi p r hr g).Monic) (hdeg : (pi p r hr g).natDegree = d) :
    ∃ u g' : (ZMod (p ^ r))[X], g'.Monic ∧ g'.natDegree = d ∧ g = u * g' := by
  rcases weierstrass_step hp hr g hmon hdeg (r - 1) with ⟨u, g', _, hg'_mon, hg'_deg, q, hq⟩
  have hr' : r - 1 + 1 = r := by omega
  rw [hr', C_p_pow_r, zero_mul, sub_eq_zero] at hq
  exact ⟨u, g', hg'_mon, hg'_deg, hq⟩

private lemma factor_monic_of_mul {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {f g h : (ZMod (p ^ r))[X]} (hf_mon : f.Monic) (hf_deg : f.natDegree = 4)
    (hfg : f = g * h) (hg0 : pi p r hr g ≠ 0) :
    ∃ g' h' : (ZMod (p ^ r))[X], g'.Monic ∧ h'.Monic ∧
      g'.natDegree = (pi p r hr g).natDegree ∧
      h'.natDegree = 4 - (pi p r hr g).natDegree ∧ f = g' * h' := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (ZMod (p ^ r)) := ZMod.nontrivial_iff.mpr (by
    have h1 : 1 < p := hp.one_lt
    have h2 : p ≤ p ^ r := Nat.le_self_pow (by omega) p
    omega)
  set c : ZMod p := (pi p r hr g).leadingCoeff
  have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hg0
  rcases red_surjective hp hr c⁻¹ with ⟨a, ha⟩
  have hpi_ag : pi p r hr (C a * g) = C c⁻¹ * pi p r hr g := by
    rw [map_mul]
    simp [pi, ha]
  have hdeg_ag : (pi p r hr (C a * g)).natDegree = (pi p r hr g).natDegree := by
    rw [hpi_ag, natDegree_C_mul (inv_ne_zero hc0)]
  have hmon_ag : (pi p r hr (C a * g)).Monic := by
    rw [Monic, hpi_ag, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hc0]
  rcases weierstrass_prep hp hr (C a * g) hmon_ag hdeg_ag with ⟨u, g', hg'_mon, hg'_deg, hag⟩
  have ha_unit : IsUnit (C a : (ZMod (p ^ r))[X]) := by
    rw [isUnit_iff_pi_isUnit hp hr]
    simp only [pi, Polynomial.coe_mapRingHom, map_C, ha]
    exact isUnit_C.mpr (inv_ne_zero hc0).isUnit
  rcases isUnit_iff_exists_inv'.mp ha_unit with ⟨b, hb⟩
  let h' : (ZMod (p ^ r))[X] := b * u * h
  have hf_eq : f = g' * h' := by
    calc f = g * h := hfg
      _ = (b * C a) * g * h := by rw [hb, one_mul]
      _ = b * (C a * g) * h := by ring
      _ = b * (u * g') * h := by rw [hag]
      _ = g' * (b * u * h) := by ring
  have hh'_ne : h' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hf_eq
    exact hf_mon.ne_zero hf_eq
  have hh'_mon : h'.Monic := by
    have hlc_ne : g'.leadingCoeff * h'.leadingCoeff ≠ 0 := by
      rw [hg'_mon.leadingCoeff, one_mul]
      exact leadingCoeff_ne_zero.mpr hh'_ne
    have hlc : f.leadingCoeff = h'.leadingCoeff := by
      rw [hf_eq, leadingCoeff_mul' hlc_ne, hg'_mon.leadingCoeff, one_mul]
    rw [Monic, ← hlc, hf_mon.leadingCoeff]
  have hh'_deg : h'.natDegree = 4 - (pi p r hr g).natDegree := by
    have hnd : f.natDegree = g'.natDegree + h'.natDegree := by
      rw [hf_eq, hg'_mon.natDegree_mul' hh'_ne]
    omega
  exact ⟨g', h', hg'_mon, hh'_mon, hg'_deg, hh'_deg, hf_eq⟩

private lemma biquad_of_linear_factor {R : Type*} [CommRing R] [Nontrivial R]
    {u v : R} {g h : R[X]}
    (hg_mon : g.Monic) (hg_deg : g.natDegree = 1)
    (hfg : X ^ 4 + C u * X ^ 2 + C v = g * h) :
    ∃ G H : R[X], G.Monic ∧ H.Monic ∧ G.natDegree = 2 ∧ H.natDegree = 2 ∧
      X ^ 4 + C u * X ^ 2 + C v = G * H := by
  let a : R := -(g.coeff 0)
  have hg_eq : g = X - C a := by
    ext k
    simp only [coeff_sub, coeff_X, coeff_C, a]
    match k with
    | 0 => simp
    | 1 =>
      have : g.coeff 1 = 1 := by
        rw [← hg_deg]; exact hg_mon.leadingCoeff
      simp [this]
    | k + 2 =>
      have : g.coeff (k + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [this]
  have heval : a ^ 4 + u * a ^ 2 + v = 0 := by
    have h0 := congr_arg (Polynomial.eval a) hfg
    simp [hg_eq, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h0
    exact h0
  let G : R[X] := X ^ 2 - C (a ^ 2)
  let H : R[X] := X ^ 2 + C (a ^ 2 + u)
  have hG_deg : G.natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [G, coeff_sub, coeff_X_pow, coeff_C]
      split_ifs <;> first | omega | simp
    · simp only [G, coeff_sub, coeff_X_pow, coeff_C]; simp
  have hG_mon : G.Monic := by
    rw [Monic, leadingCoeff, hG_deg]
    simp only [G, coeff_sub, coeff_X_pow, coeff_C]; simp
  have hH_deg : H.natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [H, coeff_add, coeff_X_pow, coeff_C]
      split_ifs <;> first | omega | simp
    · simp only [H, coeff_add, coeff_X_pow, coeff_C]; simp
  have hH_mon : H.Monic := by
    rw [Monic, leadingCoeff, hH_deg]
    simp only [H, coeff_add, coeff_X_pow, coeff_C]; simp
  refine ⟨G, H, hG_mon, hH_mon, hG_deg, hH_deg, ?_⟩
  have hv : C v = -C (a ^ 4 + u * a ^ 2) := by
    rw [← map_neg]
    congr 1
    linear_combination heval
  simp only [G, H, hv, map_add, map_mul, map_pow]
  ring

end MO160858Proof

theorem OMA.solution : type_of% @OMA.S_mo_160858.main := by
  intro p r hp hr u v hred
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (ZMod (p ^ r)) := ZMod.nontrivial_iff.mpr (by
    have h1 : 1 < p := hp.one_lt
    have h2 : p ≤ p ^ r := Nat.le_self_pow (by omega) p
    omega)
  set f : (ZMod (p ^ r))[X] := X ^ 4 + C (u : ZMod (p ^ r)) * X ^ 2 + C (v : ZMod (p ^ r))
  have hf_deg : f.natDegree = 4 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C]
      split_ifs <;> first | omega | simp
    · simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C]; simp
  have hf_mon : f.Monic := by
    rw [Monic, leadingCoeff, hf_deg]
    simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_C]; simp
  have hpi_mon : (MO160858Proof.pi p r hr f).Monic := hf_mon.map _
  have hpi_deg : (MO160858Proof.pi p r hr f).natDegree = 4 := by
    rw [MO160858Proof.pi, Polynomial.coe_mapRingHom, hf_mon.natDegree_map, hf_deg]
  have hf_not_unit : ¬ IsUnit f := by
    intro hu_f
    have hpi_u : IsUnit (MO160858Proof.pi p r hr f) :=
      (MO160858Proof.isUnit_iff_pi_isUnit hp hr f).mp hu_f
    rcases isUnit_iff.mp hpi_u with ⟨r0, _, hr0⟩
    have hdeg0 : (MO160858Proof.pi p r hr f).natDegree = 0 := by
      rw [← hr0, natDegree_C]
    omega
  rw [irreducible_iff] at hred
  push_neg at hred
  rcases hred hf_not_unit with ⟨g, h, hfg, hgu, hhu⟩
  have hpi_fg : MO160858Proof.pi p r hr f =
      MO160858Proof.pi p r hr g * MO160858Proof.pi p r hr h := by
    rw [hfg, map_mul]
  have hpi_f_ne : MO160858Proof.pi p r hr f ≠ 0 := hpi_mon.ne_zero
  have hpi_g_ne : MO160858Proof.pi p r hr g ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hpi_fg; exact hpi_f_ne hpi_fg
  have hpi_h_ne : MO160858Proof.pi p r hr h ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpi_fg; exact hpi_f_ne hpi_fg
  have hdeg_g_pos : 1 ≤ (MO160858Proof.pi p r hr g).natDegree := by
    by_contra h0
    have hd0 : (MO160858Proof.pi p r hr g).natDegree = 0 := by omega
    have hC := eq_C_of_natDegree_eq_zero hd0
    have hc0 : (MO160858Proof.pi p r hr g).coeff 0 ≠ 0 := by
      intro hcz
      rw [hcz, map_zero] at hC
      exact hpi_g_ne hC
    apply hgu
    rw [MO160858Proof.isUnit_iff_pi_isUnit hp hr, hC]
    exact isUnit_C.mpr hc0.isUnit
  have hdeg_h_pos : 1 ≤ (MO160858Proof.pi p r hr h).natDegree := by
    by_contra h0
    have hd0 : (MO160858Proof.pi p r hr h).natDegree = 0 := by omega
    have hC := eq_C_of_natDegree_eq_zero hd0
    have hc0 : (MO160858Proof.pi p r hr h).coeff 0 ≠ 0 := by
      intro hcz
      rw [hcz, map_zero] at hC
      exact hpi_h_ne hC
    apply hhu
    rw [MO160858Proof.isUnit_iff_pi_isUnit hp hr, hC]
    exact isUnit_C.mpr hc0.isUnit
  have hdeg_sum : (MO160858Proof.pi p r hr g).natDegree +
      (MO160858Proof.pi p r hr h).natDegree = 4 := by
    rw [← natDegree_mul hpi_g_ne hpi_h_ne, ← hpi_fg, hpi_deg]
  have hcases : (MO160858Proof.pi p r hr g).natDegree = 2 ∨
      (MO160858Proof.pi p r hr g).natDegree = 1 ∨
      (MO160858Proof.pi p r hr h).natDegree = 1 := by omega
  rcases hcases with hd2 | hd1 | hd1'
  · rcases MO160858Proof.factor_monic_of_mul hp hr hf_mon hf_deg hfg hpi_g_ne with
      ⟨g', h', hg'_mon, hh'_mon, hg'_deg, hh'_deg, hf_eq⟩
    exact ⟨g', h', hg'_mon, hh'_mon, by omega, by omega, hf_eq⟩
  · rcases MO160858Proof.factor_monic_of_mul hp hr hf_mon hf_deg hfg hpi_g_ne with
      ⟨g', h', hg'_mon, _, hg'_deg, _, hf_eq⟩
    exact MO160858Proof.biquad_of_linear_factor hg'_mon (by omega) hf_eq
  · rcases MO160858Proof.factor_monic_of_mul hp hr hf_mon hf_deg (hfg.trans (mul_comm g h)) hpi_h_ne with
      ⟨g', h', hg'_mon, _, hg'_deg, _, hf_eq⟩
    exact MO160858Proof.biquad_of_linear_factor hg'_mon (by omega) hf_eq
