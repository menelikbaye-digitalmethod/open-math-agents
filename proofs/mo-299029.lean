import OMAStatements.S_mo_299029

open Filter Asymptotics Topology

namespace OMA.P_mo_299029

open OMA.S_mo_299029

private lemma taylor (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 4 f) (h0 : f 0 = 0)
    (h1 : fderiv ℝ f 0 = 0) (θ : ℝ) :
    IsLittleO (𝓝 0) (fun t => normalSection f θ t - (D 2 f (dir θ) / 2 * t ^ 2
      + D 3 f (dir θ) / 6 * t ^ 3 + D 4 f (dir θ) / 24 * t ^ 4)) (fun t => t ^ 4) := by
  let L : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (dir θ)
  have hg : ∀ t, normalSection f θ t = (f ∘ L) t := by
    intro t
    simp [normalSection, L]
  have hgc : ContDiff ℝ 4 (f ∘ L) := hf.comp L.contDiff
  have hder : ∀ i : ℕ, i ≤ 4 →
      iteratedDeriv i (f ∘ L) 0 = iteratedFDeriv ℝ i f 0 (fun _ => dir θ) := by
    intro i hi
    rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hf 0 (by exact_mod_cast hi)]
    simp [L]
  have T := taylor_isLittleO_univ (x₀ := 0) (n := 4) (f := f ∘ L) (by exact_mod_cast hgc)
  refine T.congr (fun t => ?_) (fun t => by simp)
  simp only [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    iteratedDerivWithin_univ, sub_zero]
  rw [hder 0 (by norm_num), hder 1 (by norm_num), hder 2 (by norm_num), hder 3 (by norm_num),
    hder 4 (by norm_num), hg]
  simp only [iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, h0, h1, D,
    zero_apply, Function.comp_apply]
  norm_num [Nat.factorial]
  ring

private lemma peel {c : ℝ} {h : ℝ → ℝ} {n : ℕ} (hc : Continuous h)
    (H : IsLittleO (𝓝[≠] (0 : ℝ)) (fun t => c + t * h t) (fun t => t ^ (n + 1))) :
    c = 0 ∧ IsLittleO (𝓝[≠] (0 : ℝ)) h (fun t => t ^ n) := by
  have t1 : Tendsto (fun t : ℝ => c + t * h t) (𝓝[≠] 0) (𝓝 0) := by
    apply H.isBigO.trans_tendsto
    have : Tendsto (fun t : ℝ => t ^ (n + 1)) (𝓝 0) (𝓝 0) := by
      have := (continuous_pow (n + 1)).tendsto (0 : ℝ)
      simpa using this
    exact this.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto (fun t : ℝ => c + t * h t) (𝓝[≠] 0) (𝓝 c) := by
    have : Tendsto (fun t : ℝ => c + t * h t) (𝓝 0) (𝓝 (c + 0 * h 0)) :=
      (continuous_const.add (continuous_id.mul hc)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hc0 : c = 0 := tendsto_nhds_unique t2 t1
  refine ⟨hc0, ?_⟩
  subst hc0
  have H' : IsLittleO (𝓝[≠] (0 : ℝ)) (fun t => t * h t) (fun t => t ^ (n + 1)) := by
    simpa using H
  have H2 : IsLittleO (𝓝[≠] (0 : ℝ)) (fun t => t⁻¹ * (t * h t)) (fun t => t⁻¹ * t ^ (n + 1)) :=
    (isBigO_refl (fun t : ℝ => t⁻¹) _).mul_isLittleO H'
  refine H2.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [← mul_assoc, inv_mul_cancel₀ ht', one_mul]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ ht', one_mul]

private lemma quartic {c0 c1 c2 c3 c4 : ℝ}
    (H : IsLittleO (𝓝 (0 : ℝ)) (fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4)
      (fun t => t ^ 4)) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
  have H' := H.mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have H0 : IsLittleO (𝓝[≠] (0 : ℝ)) (fun t => c0 + t * (c1 + t * (c2 + t * (c3 + t * c4))))
      (fun t => t ^ (3 + 1)) := H'.congr (fun t => by ring) (fun t => rfl)
  obtain ⟨e0, H1⟩ := peel (by fun_prop) H0
  obtain ⟨e1, H2⟩ := peel (n := 2) (by fun_prop) H1
  obtain ⟨e2, H3⟩ := peel (n := 1) (by fun_prop) H2
  obtain ⟨e3, H4⟩ := peel (n := 0) (h := fun _ => c4) (by fun_prop) H3
  have H5 : IsLittleO (𝓝[≠] (0 : ℝ)) (fun _ => c4) (fun _ => (1 : ℝ)) :=
    H4.congr (fun _ => rfl) (fun t => by simp)
  rw [isLittleO_one_iff] at H5
  exact ⟨e0, e1, e2, e3, tendsto_nhds_unique tendsto_const_nhds H5⟩

private lemma expand (P : Conic) (g : ℝ → ℝ) (hg : Continuous g) (K M N : ℝ)
    (hT : IsLittleO (𝓝 0) (fun t => g t - (K * t ^ 2 + M * t ^ 3 + N * t ^ 4)) (fun t => t ^ 4)) :
    IsLittleO (𝓝 0) (fun t => P.eval t (g t) - (P.g + P.d * t + (P.a + P.e * K) * t ^ 2
      + (P.b * K + P.e * M) * t ^ 3 + (P.c * K ^ 2 + P.b * M + P.e * N) * t ^ 4))
      (fun t => t ^ 4) := by
  have hw : IsLittleO (𝓝 (0 : ℝ)) (fun t : ℝ => t ^ 5 * (P.b * N + P.c * (2 * K * M
      + (M ^ 2 + 2 * K * N) * t + 2 * M * N * t ^ 2 + N ^ 2 * t ^ 3))) (fun t => t ^ 4) := by
    have h1 : IsLittleO (𝓝 (0 : ℝ)) (fun t : ℝ => t * (P.b * N + P.c * (2 * K * M
        + (M ^ 2 + 2 * K * N) * t + 2 * M * N * t ^ 2 + N ^ 2 * t ^ 3))) (fun _ => (1 : ℝ)) := by
      rw [isLittleO_one_iff]
      have : Tendsto (fun t : ℝ => t * (P.b * N + P.c * (2 * K * M
          + (M ^ 2 + 2 * K * N) * t + 2 * M * N * t ^ 2 + N ^ 2 * t ^ 3))) (𝓝 0)
          (𝓝 (0 * (P.b * N + P.c * (2 * K * M + (M ^ 2 + 2 * K * N) * 0 + 2 * M * N * 0 ^ 2
            + N ^ 2 * 0 ^ 3)))) :=
        (Continuous.tendsto (by fun_prop) 0)
      simpa using this
    exact (h1.mul_isBigO (isBigO_refl (fun t : ℝ => t ^ 4) _)).congr (fun t => by ring)
      (fun t => by ring)
  have hv : IsLittleO (𝓝 (0 : ℝ)) (fun t => (P.b * t + 2 * P.c * (K * t ^ 2 + M * t ^ 3
      + N * t ^ 4) + P.c * (g t - (K * t ^ 2 + M * t ^ 3 + N * t ^ 4)) + P.e)
      * (g t - (K * t ^ 2 + M * t ^ 3 + N * t ^ 4))) (fun t => t ^ 4) := by
    have hF : Tendsto (fun t => P.b * t + 2 * P.c * (K * t ^ 2 + M * t ^ 3 + N * t ^ 4)
        + P.c * (g t - (K * t ^ 2 + M * t ^ 3 + N * t ^ 4)) + P.e) (𝓝 0)
        (𝓝 (P.b * 0 + 2 * P.c * (K * 0 ^ 2 + M * 0 ^ 3 + N * 0 ^ 4)
        + P.c * (g 0 - (K * 0 ^ 2 + M * 0 ^ 3 + N * 0 ^ 4)) + P.e)) :=
      Continuous.tendsto (by fun_prop) 0
    exact ((hF.isBigO_one ℝ).mul_isLittleO hT).congr (fun t => rfl) (fun t => by ring)
  refine (hw.add hv).congr (fun t => ?_) (fun _ => rfl)
  simp only [Conic.eval]
  ring

private lemma rel {g : ℝ → ℝ} (hg : Continuous g) {k d3 d4 : ℝ}
    (hT : IsLittleO (𝓝 0) (fun t => g t - (k / 2 * t ^ 2 + d3 / 6 * t ^ 3 + d4 / 24 * t ^ 4))
      (fun t => t ^ 4))
    (P : Conic) (hP : IsLittleO (𝓝 0) (fun t => P.eval t (g t)) (fun t => t ^ 4)) :
    P.g = 0 ∧ P.d = 0 ∧ P.a + P.e * (k / 2) = 0 ∧ P.b * (k / 2) + P.e * (d3 / 6) = 0 ∧
      P.c * (k / 2) ^ 2 + P.b * (d3 / 6) + P.e * (d4 / 24) = 0 := by
  have hE := expand P g hg (k / 2) (d3 / 6) (d4 / 24) hT
  have hq : IsLittleO (𝓝 (0 : ℝ)) (fun t => P.g + P.d * t + (P.a + P.e * (k / 2)) * t ^ 2
      + (P.b * (k / 2) + P.e * (d3 / 6)) * t ^ 3
      + (P.c * (k / 2) ^ 2 + P.b * (d3 / 6) + P.e * (d4 / 24)) * t ^ 4) (fun t => t ^ 4) :=
    (hP.sub hE).congr (fun t => by ring) (fun _ => rfl)
  exact quartic hq

private lemma solve {k d3 d4 : ℝ} (hk : k ≠ 0) (P : Conic)
    (r2 : P.a + P.e * (k / 2) = 0) (r3 : P.b * (k / 2) + P.e * (d3 / 6) = 0)
    (r4 : P.c * (k / 2) ^ 2 + P.b * (d3 / 6) + P.e * (d4 / 24) = 0) :
    P.a = -P.e * k / 2 ∧ P.b = -P.e * d3 / (3 * k) ∧
      P.c = -P.e * (3 * k * d4 - 4 * d3 ^ 2) / (18 * k ^ 3) := by
  refine ⟨by linear_combination r2, ?_, ?_⟩
  · rw [eq_div_iff (mul_ne_zero (by norm_num) hk)]
    linear_combination 6 * r3
  · rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ hk))]
    linear_combination 72 * k * r4 - 24 * d3 * r3

private lemma part1 {g : ℝ → ℝ} (hg : Continuous g) {k d3 d4 : ℝ} (hk : k ≠ 0)
    (hT : IsLittleO (𝓝 0) (fun t => g t - (k / 2 * t ^ 2 + d3 / 6 * t ^ 3 + d4 / 24 * t ^ 4))
      (fun t => t ^ 4))
    (P : Conic) :
    IsLittleO (𝓝 0) (fun t => P.eval t (g t)) (fun t => t ^ 4) ↔
      ∃ μ : ℝ, ∀ t z : ℝ, P.eval t z = μ * (k / 2 * t ^ 2 + d3 / (3 * k) * t * z
        + (3 * k * d4 - 4 * d3 ^ 2) / (18 * k ^ 3) * z ^ 2 - z) := by
  constructor
  · intro hP
    obtain ⟨r0, r1, r2, r3, r4⟩ := rel hg hT P hP
    obtain ⟨ha, hb, hc⟩ := solve hk P r2 r3 r4
    refine ⟨-P.e, fun t z => ?_⟩
    simp only [Conic.eval, ha, hb, hc, r0, r1]
    ring
  · rintro ⟨μ, hμ⟩
    let Q : Conic := ⟨k / 2, d3 / (3 * k), (3 * k * d4 - 4 * d3 ^ 2) / (18 * k ^ 3), 0, -1, 0⟩
    have hE := expand Q g hg (k / 2) (d3 / 6) (d4 / 24) hT
    have hq : ∀ t : ℝ, Q.g + Q.d * t + (Q.a + Q.e * (k / 2)) * t ^ 2
        + (Q.b * (k / 2) + Q.e * (d3 / 6)) * t ^ 3
        + (Q.c * (k / 2) ^ 2 + Q.b * (d3 / 6) + Q.e * (d4 / 24)) * t ^ 4 = 0 := by
      intro t
      simp only [Q]
      field_simp
      ring
    have hQ : IsLittleO (𝓝 (0 : ℝ)) (fun t => Q.eval t (g t)) (fun t => t ^ 4) :=
      hE.congr (fun t => by rw [hq t, sub_zero]) (fun _ => rfl)
    refine (hQ.const_mul_left μ).congr (fun t => ?_) (fun _ => rfl)
    rw [hμ t (g t)]
    simp only [Q, Conic.eval]
    ring

private lemma e_ne {k d3 d4 : ℝ} (P : Conic) (hnt : P.Nontrivial)
    (r0 : P.g = 0) (r1 : P.d = 0) (ha : P.a = -P.e * k / 2) (hb : P.b = -P.e * d3 / (3 * k))
    (hc : P.c = -P.e * (3 * k * d4 - 4 * d3 ^ 2) / (18 * k ^ 3)) : P.e ≠ 0 := by
  intro he
  obtain ⟨t, z, htz⟩ := hnt
  apply htz
  simp only [Conic.eval, ha, hb, hc, he, r0, r1]
  ring

private lemma scale (f : ℝ × ℝ → ℝ) (n : ℕ) (t : ℝ) (v : ℝ × ℝ) :
    D n f (t • v) = t ^ n * D n f v := by
  unfold D
  have : (fun _ : Fin n => t • v) = fun i => (fun _ : Fin n => t) i • (fun _ : Fin n => v) i :=
    rfl
  rw [this, ContinuousMultilinearMap.map_smul_univ]
  simp [Finset.prod_const]

end OMA.P_mo_299029

open OMA.S_mo_299029 OMA.P_mo_299029 in
theorem OMA.solution : type_of% @OMA.S_mo_299029.main := by
  intro f hf h0 h1
  have hgc : ∀ θ, Continuous (normalSection f θ) := fun θ =>
    hf.continuous.comp (continuous_id.smul continuous_const)
  have hT := fun θ => taylor f hf h0 h1 θ
  refine ⟨fun θ hk P => part1 (hgc θ) hk (hT θ) P, ?_, ?_⟩
  · intro θ hk P hP hnt
    obtain ⟨r0, r1, r2, r3, r4⟩ := rel (hgc θ) (hT θ) P hP
    obtain ⟨ha, hb, hc⟩ := solve hk P r2 r3 r4
    have he := e_ne P hnt r0 r1 ha hb hc
    have key : P.b ^ 2 - 4 * P.a * P.c = P.e ^ 2 * (5 * D 3 f (dir θ) ^ 2
        - 3 * D 2 f (dir θ) * D 4 f (dir θ)) / (9 * D 2 f (dir θ) ^ 2) := by
      rw [ha, hb, hc]
      field_simp
      ring
    rw [key, div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) he
      · exact h
      · exact absurd h (mul_ne_zero (by norm_num) (pow_ne_zero _ hk))
    · intro h
      exact Or.inl (Or.inr h)
  · intro x y z hk
    constructor
    · rintro ⟨θ, t, P, hP, hnt, hxy, hev⟩
      change (x, y) = t • dir θ at hxy
      change P.eval t z = 0 at hev
      rw [hxy] at hk ⊢
      simp only [scale] at hk ⊢
      have ht : t ≠ 0 := by
        intro ht
        apply hk
        simp [ht]
      have hk' : D 2 f (dir θ) ≠ 0 := by
        intro h
        apply hk
        simp [h]
      obtain ⟨r0, r1, r2, r3, r4⟩ := rel (hgc θ) (hT θ) P hP
      obtain ⟨ha, hb, hc⟩ := solve hk' P r2 r3 r4
      have he := e_ne P hnt r0 r1 ha hb hc
      have hQ : D 2 f (dir θ) / 2 * t ^ 2 + D 3 f (dir θ) / (3 * D 2 f (dir θ)) * t * z
          + (3 * D 2 f (dir θ) * D 4 f (dir θ) - 4 * D 3 f (dir θ) ^ 2)
            / (18 * D 2 f (dir θ) ^ 3) * z ^ 2 - z = 0 := by
        have h2 : P.eval t z = -P.e * (D 2 f (dir θ) / 2 * t ^ 2
            + D 3 f (dir θ) / (3 * D 2 f (dir θ)) * t * z
            + (3 * D 2 f (dir θ) * D 4 f (dir θ) - 4 * D 3 f (dir θ) ^ 2)
              / (18 * D 2 f (dir θ) ^ 3) * z ^ 2 - z) := by
          simp only [Conic.eval, ha, hb, hc, r0, r1]
          ring
        rw [hev] at h2
        rcases mul_eq_zero.mp h2.symm with h | h
        · exact absurd (neg_eq_zero.mp h) he
        · exact h
      have hid : 9 * (t ^ 2 * D 2 f (dir θ)) ^ 4
          + 6 * z * (t ^ 2 * D 2 f (dir θ)) ^ 2 * (t ^ 3 * D 3 f (dir θ))
          + z ^ 2 * (3 * (t ^ 2 * D 2 f (dir θ)) * (t ^ 4 * D 4 f (dir θ))
            - 4 * (t ^ 3 * D 3 f (dir θ)) ^ 2)
          - 18 * z * (t ^ 2 * D 2 f (dir θ)) ^ 3
          = 18 * D 2 f (dir θ) ^ 3 * t ^ 6 * (D 2 f (dir θ) / 2 * t ^ 2
            + D 3 f (dir θ) / (3 * D 2 f (dir θ)) * t * z
            + (3 * D 2 f (dir θ) * D 4 f (dir θ) - 4 * D 3 f (dir θ) ^ 2)
              / (18 * D 2 f (dir θ) ^ 3) * z ^ 2 - z) := by
        field_simp
        ring
      rw [hid, hQ, mul_zero]
    · intro hE3
      obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ⟨x, y⟩ := ⟨_, rfl⟩
      have hxy : (x, y) = ‖w‖ • dir (Complex.arg w) := by
        ext
        · simp only [dir, Prod.smul_mk, smul_eq_mul]
          rw [Complex.norm_mul_cos_arg, hw]
        · simp only [dir, Prod.smul_mk, smul_eq_mul]
          rw [Complex.norm_mul_sin_arg, hw]
      rw [hxy] at hk hE3
      simp only [scale] at hk hE3
      generalize ‖w‖ = t at hxy hk hE3
      generalize Complex.arg w = θ at hxy hk hE3
      have ht : t ≠ 0 := by
        intro ht
        apply hk
        simp [ht]
      have hk' : D 2 f (dir θ) ≠ 0 := by
        intro h
        apply hk
        simp [h]
      let Q : Conic := ⟨D 2 f (dir θ) / 2, D 3 f (dir θ) / (3 * D 2 f (dir θ)),
        (3 * D 2 f (dir θ) * D 4 f (dir θ) - 4 * D 3 f (dir θ) ^ 2) / (18 * D 2 f (dir θ) ^ 3),
        0, -1, 0⟩
      refine ⟨θ, t, Q, ?_, ?_, hxy, ?_⟩
      · refine (part1 (hgc θ) hk' (hT θ) Q).mpr ⟨1, fun s z => ?_⟩
        simp only [Q, Conic.eval]
        ring
      · refine ⟨1, 0, ?_⟩
        have h10 : Q.eval 1 0 = D 2 f (dir θ) / 2 := by
          simp only [Q, Conic.eval]
          ring
        rw [h10]
        exact div_ne_zero hk' two_ne_zero
      · change Q.eval t z = 0
        have hid : 9 * (t ^ 2 * D 2 f (dir θ)) ^ 4
            + 6 * z * (t ^ 2 * D 2 f (dir θ)) ^ 2 * (t ^ 3 * D 3 f (dir θ))
            + z ^ 2 * (3 * (t ^ 2 * D 2 f (dir θ)) * (t ^ 4 * D 4 f (dir θ))
              - 4 * (t ^ 3 * D 3 f (dir θ)) ^ 2)
            - 18 * z * (t ^ 2 * D 2 f (dir θ)) ^ 3
            = 18 * D 2 f (dir θ) ^ 3 * t ^ 6 * Q.eval t z := by
          simp only [Q, Conic.eval]
          field_simp
          ring
        rw [hid] at hE3
        rcases mul_eq_zero.mp hE3 with h | h
        · exfalso
          have : 18 * D 2 f (dir θ) ^ 3 * t ^ 6 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hk')) (pow_ne_zero _ ht)
          exact this h
        · exact h
