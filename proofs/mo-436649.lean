import OMAStatements.S_mo_436649

namespace OMA.A_mo_436649

open Finset SimpleGraph

private lemma natCast_eq_of_lt_zmod {M a b : ℕ} (ha : a < M) (hb : b < M)
    (h : (a : ZMod M) = (b : ZMod M)) : a = b := by
  have : NeZero M := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hval

private def apTriples (N : ℕ) (A : Finset ℕ) :
    Finset (ZMod (2 * N + 1) × ZMod (2 * N + 1) × ZMod (2 * N + 1)) :=
  (Finset.univ ×ˢ A).image fun p =>
    (p.1, p.1 + (p.2 : ZMod (2 * N + 1)), p.1 + 2 * (p.2 : ZMod (2 * N + 1)))

private lemma apTriples_explicitDisjoint {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range N) :
    TripartiteFromTriangles.ExplicitDisjoint (apTriples N A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z x' h1 h2
    simp only [apTriples, mem_image, mem_product, mem_univ, true_and, Prod.exists,
      Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨u, a, ha, rfl, rfl, rfl⟩
    rcases h2 with ⟨u', a', ha', hux, huy, huz⟩
    have ha_lt : a < 2 * N + 1 := by have := Finset.mem_range.mp (hA ha); omega
    have ha'_lt : a' < 2 * N + 1 := by have := Finset.mem_range.mp (hA ha'); omega
    have hdiff : (a : ZMod (2 * N + 1)) = (a' : ZMod (2 * N + 1)) := by
      have h1 : (u + 2 * (a : ZMod (2 * N + 1))) - (u + a) =
          (u' + 2 * (a' : ZMod (2 * N + 1))) - (u' + a') := by rw [huz, huy]
      simpa [two_mul] using h1
    have ha_eq : a = a' := natCast_eq_of_lt_zmod ha_lt ha'_lt hdiff
    subst ha_eq
    have hu_eq : u = u' := by
      have h1 : (u + (a : ZMod (2 * N + 1))) - a = (u' + a) - a := by rw [huy]
      simpa using h1
    exact hu_eq.trans hux
  · intro x y z y' h1 h2
    simp only [apTriples, mem_image, mem_product, mem_univ, true_and, Prod.exists,
      Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨u, a, ha, rfl, rfl, rfl⟩
    rcases h2 with ⟨u', a', ha', hux, huy, huz⟩
    have h2a_lt : 2 * a < 2 * N + 1 := by have := Finset.mem_range.mp (hA ha); omega
    have h2a'_lt : 2 * a' < 2 * N + 1 := by have := Finset.mem_range.mp (hA ha'); omega
    have hdiff : ((2 * a : ℕ) : ZMod (2 * N + 1)) = ((2 * a' : ℕ) : ZMod (2 * N + 1)) := by
      push_cast
      have h1 : (u + 2 * (a : ZMod (2 * N + 1))) - u =
          (u' + 2 * (a' : ZMod (2 * N + 1))) - u' := by rw [huz, hux]
      simpa using h1
    have h2eq : 2 * a = 2 * a' := natCast_eq_of_lt_zmod h2a_lt h2a'_lt hdiff
    have ha_eq : a = a' := by omega
    rw [← huy, hux, ha_eq]
  · intro x y z z' h1 h2
    simp only [apTriples, mem_image, mem_product, mem_univ, true_and, Prod.exists,
      Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨u, a, ha, rfl, rfl, rfl⟩
    rcases h2 with ⟨u', a', ha', hux, huy, huz⟩
    have ha_lt : a < 2 * N + 1 := by have := Finset.mem_range.mp (hA ha); omega
    have ha'_lt : a' < 2 * N + 1 := by have := Finset.mem_range.mp (hA ha'); omega
    have hdiff : (a : ZMod (2 * N + 1)) = (a' : ZMod (2 * N + 1)) := by
      have h1 : (u + (a : ZMod (2 * N + 1))) - u = (u' + a') - u' := by rw [huy, hux]
      simpa using h1
    have ha_eq : a = a' := natCast_eq_of_lt_zmod ha_lt ha'_lt hdiff
    rw [← huz, hux, ha_eq]

private lemma apTriples_noAccidental {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range N) (h3ap : ThreeAPFree (A : Set ℕ)) :
    TripartiteFromTriangles.NoAccidental (apTriples N A) := by
  refine ⟨fun x x' y y' z z' h1 h2 h3 => ?_⟩
  simp only [apTriples, mem_image, mem_product, mem_univ, true_and, Prod.exists,
    Prod.mk.injEq] at h1 h2 h3
  rcases h1 with ⟨u₁, a, ha, hu1, hy1, hz1⟩
  rcases h2 with ⟨u₂, b, hb, hu2, hy2, hz2⟩
  rcases h3 with ⟨u₃, c, hc, hu3, hy3, hz3⟩
  have ha_z : (a : ZMod (2 * N + 1)) = z - y := by
    rw [← hz1, ← hy1]; ring
  have hb_z : 2 * (b : ZMod (2 * N + 1)) = z - x := by
    rw [← hz2, ← hu2]; ring
  have hc_z : (c : ZMod (2 * N + 1)) = y - x := by
    rw [← hy3, ← hu3]; ring
  have hmod : ((c + a : ℕ) : ZMod (2 * N + 1)) = ((2 * b : ℕ) : ZMod (2 * N + 1)) := by
    push_cast
    rw [hc_z, ha_z, hb_z]
    ring
  have hca_lt : c + a < 2 * N + 1 := by
    have := Finset.mem_range.mp (hA ha)
    have := Finset.mem_range.mp (hA hc)
    omega
  have h2b_lt : 2 * b < 2 * N + 1 := by
    have := Finset.mem_range.mp (hA hb)
    omega
  have hnat : c + a = 2 * b := natCast_eq_of_lt_zmod hca_lt h2b_lt hmod
  have hcb : c = b := h3ap hc hb ha (by omega)
  right; left
  rw [← hy3, hu3, ← hu2, ← hy2, hcb]

private lemma apTriples_card {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range N) :
    (apTriples N A).card = (2 * N + 1) * A.card := by
  rw [apTriples, Finset.card_image_of_injOn]
  · simp [Finset.card_product]
  · rintro ⟨u₁, a₁⟩ h1 ⟨u₂, a₂⟩ h2 heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, true_and] at h1 h2
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hy, _⟩
    have ha1_lt : a₁ < 2 * N + 1 := by have := Finset.mem_range.mp (hA h1); omega
    have ha2_lt : a₂ < 2 * N + 1 := by have := Finset.mem_range.mp (hA h2); omega
    have hdiff : (a₁ : ZMod (2 * N + 1)) = (a₂ : ZMod (2 * N + 1)) := by
      have hsub := congrArg (· - u₁) hy
      simpa using hsub
    exact Prod.ext rfl (natCast_eq_of_lt_zmod ha1_lt ha2_lt hdiff)

private lemma exists_of_N (c : ℝ) (hc0 : 0 < c) (hc_lt : c < 1 / 64) (N : ℕ) (hN2 : 2 ≤ N)
    (hsqrt_gt : 1 / (108 * Real.exp (-(Real.log 27) ^ 2 / 32)) < Real.sqrt N) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (ε : ℝ),
      0 < ε ∧ ε < 1 ∧
      ((G.cliqueFinset 3).card : ℝ) <
        Real.exp (-c * (Real.log (1 / ε)) ^ 2) * (Fintype.card V : ℝ) ^ 3 ∧
      G.FarFromTriangleFree ε := by
  let K₀ : ℝ := Real.exp (-(Real.log 27) ^ 2 / 32)
  have hK₀_pos : 0 < K₀ := Real.exp_pos _
  have hN_pos : (0 : ℝ) < N := by positivity
  let M : ℕ := 2 * N + 1
  have hM_real : (0 : ℝ) < M := by positivity
  obtain ⟨A, hA_sub, hA_card, h3ap⟩ := rothNumberNat_spec N
  have hBehrend : (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) ≤ A.card := by
    rw [hA_card]
    exact Behrend.roth_lower_bound
  have hA_pos : 0 < A.card := by
    have h1 : (0 : ℝ) < (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log N)) := by positivity
    exact_mod_cast h1.trans_le hBehrend
  have hA_le_N : A.card ≤ N := by
    calc
      A.card ≤ (Finset.range N).card := Finset.card_le_card hA_sub
      _ = N := Finset.card_range N
  have : TripartiteFromTriangles.ExplicitDisjoint (apTriples N A) :=
    apTriples_explicitDisjoint hA_sub
  have : TripartiteFromTriangles.NoAccidental (apTriples N A) :=
    apTriples_noAccidental hA_sub h3ap
  let V := ZMod (2 * N + 1) ⊕ ZMod (2 * N + 1) ⊕ ZMod (2 * N + 1)
  let G : SimpleGraph V := SimpleGraph.TripartiteFromTriangles.graph (apTriples N A)
  let ε : ℝ := (A.card : ℝ) / (9 * M)
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    rw [div_lt_one (by positivity)]
    have hAN : (A.card : ℝ) ≤ N := by exact_mod_cast hA_le_N
    have hMN : (M : ℝ) = 2 * N + 1 := by push_cast [M]; rfl
    linarith
  have hfar : G.FarFromTriangleFree ε := by
    refine SimpleGraph.TripartiteFromTriangles.farFromTriangleFree (apTriples N A) ?_
    rw [ZMod.card, apTriples_card hA_sub]
    dsimp [ε]
    push_cast [M]
    field_simp
    norm_num
  have htri_bound :
      ((G.cliqueFinset 3).card : ℝ) <
        Real.exp (-c * (Real.log (1 / ε)) ^ 2) * (Fintype.card V : ℝ) ^ 3 := by
    have hcard_tri : (G.cliqueFinset 3).card = M * A.card := by
      rw [SimpleGraph.TripartiteFromTriangles.card_triangles (apTriples N A),
        apTriples_card hA_sub]
    have hcard_V : Fintype.card V = 3 * M := by
      simp [V, M, ZMod.card]
      ring
    have hM_le_3N : (9 * M : ℝ) ≤ 27 * N := by
      have hMN : (M : ℝ) = 2 * N + 1 := by push_cast [M]; rfl
      linarith [show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N)]
    have hε_ge : Real.exp (-4 * Real.sqrt (Real.log N)) / 27 ≤ ε := by
      calc
        Real.exp (-4 * Real.sqrt (Real.log N)) / 27
            = (N * Real.exp (-4 * Real.sqrt (Real.log N))) / (27 * N) := by field_simp
        _ ≤ (A.card : ℝ) / (27 * N) := by gcongr
        _ ≤ (A.card : ℝ) / (9 * M) := by gcongr
    have hinv_le : 1 / ε ≤ 27 * Real.exp (4 * Real.sqrt (Real.log N)) := by
      calc
        1 / ε ≤ 1 / (Real.exp (-4 * Real.sqrt (Real.log N)) / 27) :=
          one_div_le_one_div_of_le (by positivity) hε_ge
        _ = 27 * Real.exp (4 * Real.sqrt (Real.log N)) := by
          rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg]
          ring_nf
    have hlog_pos : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε_pos hε_lt1)
    have hlog_le : Real.log (1 / ε) ≤ Real.log 27 + 4 * Real.sqrt (Real.log N) := by
      calc
        Real.log (1 / ε) ≤ Real.log (27 * Real.exp (4 * Real.sqrt (Real.log N))) :=
          Real.log_le_log (one_div_pos.mpr hε_pos) hinv_le
        _ = Real.log 27 + Real.log (Real.exp (4 * Real.sqrt (Real.log N))) :=
          Real.log_mul (by norm_num) (Real.exp_pos _).ne'
        _ = Real.log 27 + 4 * Real.sqrt (Real.log N) := by rw [Real.log_exp]
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    have hsq_le : (Real.log (1 / ε)) ^ 2 ≤ 2 * (Real.log 27) ^ 2 + 32 * Real.log N := by
      have h1 : (Real.log (1 / ε)) ^ 2 ≤ (Real.log 27 + 4 * Real.sqrt (Real.log N)) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlog_le 2
      have h2 : (Real.log 27 + 4 * Real.sqrt (Real.log N)) ^ 2 ≤
          2 * (Real.log 27) ^ 2 + 2 * (4 * Real.sqrt (Real.log N)) ^ 2 := by
        nlinarith [sq_nonneg (Real.log 27 - 4 * Real.sqrt (Real.log N))]
      have h3 : (4 * Real.sqrt (Real.log N)) ^ 2 = 16 * Real.log N := by
        rw [mul_pow, Real.sq_sqrt hlogN_nn]
        norm_num
      linarith
    have hc_mul : c * (Real.log (1 / ε)) ^ 2 ≤ (Real.log 27) ^ 2 / 32 + (1 / 2) * Real.log N := by
      have h1 := mul_le_mul_of_nonneg_left hsq_le hc0.le
      have h2 : c * (2 * (Real.log 27) ^ 2 + 32 * Real.log N) ≤
          (1 / 64) * (2 * (Real.log 27) ^ 2 + 32 * Real.log N) :=
        mul_le_mul_of_nonneg_right hc_lt.le (by positivity)
      linarith
    have hexp_sqrt : Real.exp ((1 / 2 : ℝ) * Real.log N) = Real.sqrt N := by
      rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
      rw [show ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.log N) = Real.log N by ring, Real.exp_log hN_pos]
    have hexp_ge : K₀ / Real.sqrt N ≤ Real.exp (-c * (Real.log (1 / ε)) ^ 2) := by
      calc
        K₀ / Real.sqrt N
            = Real.exp (-(Real.log 27) ^ 2 / 32) * (Real.exp ((1 / 2 : ℝ) * Real.log N))⁻¹ := by
              rw [div_eq_mul_inv, hexp_sqrt]
        _ = Real.exp (-((Real.log 27) ^ 2 / 32 + (1 / 2 : ℝ) * Real.log N)) := by
              rw [← Real.exp_neg, ← Real.exp_add]
              ring_nf
        _ ≤ Real.exp (-c * (Real.log (1 / ε)) ^ 2) := by
              apply Real.exp_le_exp.mpr
              linarith
    have hV3_ge : 108 * (N : ℝ) ^ 2 * M ≤ (Fintype.card V : ℝ) ^ 3 := by
      rw [hcard_V]
      have hM_ge_2N : (2 * N : ℝ) ≤ M := by push_cast [M]; linarith
      have h1 : (4 * N ^ 2 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
      calc
        (108 * (N : ℝ) ^ 2 * M : ℝ) = 27 * (4 * (N : ℝ) ^ 2) * M := by ring
        _ ≤ 27 * (M : ℝ) ^ 2 * M := by gcongr
        _ = (3 * (M : ℝ)) ^ 3 := by ring
        _ = ((3 * M : ℕ) : ℝ) ^ 3 := by push_cast; rfl
    have hrhs_ge : 108 * K₀ * Real.sqrt N * ((M : ℝ) * N) ≤
        Real.exp (-c * (Real.log (1 / ε)) ^ 2) * (Fintype.card V : ℝ) ^ 3 := by
      calc
        108 * K₀ * Real.sqrt N * ((M : ℝ) * N)
            = (K₀ / Real.sqrt N) * (108 * (N : ℝ) ^ 2 * M) := by
              field_simp
              rw [Real.sq_sqrt hN_pos.le]
        _ ≤ Real.exp (-c * (Real.log (1 / ε)) ^ 2) * (Fintype.card V : ℝ) ^ 3 := by
              gcongr
    have hlhs_le : ((G.cliqueFinset 3).card : ℝ) ≤ M * N := by
      rw [hcard_tri]
      push_cast
      gcongr
    have hMN_pos : (0 : ℝ) < (M : ℝ) * N := mul_pos hM_real hN_pos
    have hstrict : (M : ℝ) * N < 108 * K₀ * Real.sqrt N * ((M : ℝ) * N) := by
      have h1 : 1 < 108 * K₀ * Real.sqrt N := by
        calc
          1 = (108 * K₀) * (1 / (108 * K₀)) := by field_simp
          _ < (108 * K₀) * Real.sqrt N := mul_lt_mul_of_pos_left hsqrt_gt (by positivity)
          _ = 108 * K₀ * Real.sqrt N := by ring
      nlinarith
    linarith
  exact ⟨V, inferInstance, inferInstance, ⟨Sum.inl 0⟩, G, inferInstance, ε, hε_pos, hε_lt1,
    htri_bound, hfar⟩

end OMA.A_mo_436649

theorem OMA.solution : type_of% @OMA.S_mo_436649.main := by
  refine ⟨1 / 64, by norm_num, fun c hc0 hc_lt => ?_⟩
  let K₀ : ℝ := Real.exp (-(Real.log 27) ^ 2 / 32)
  have hK₀_pos : 0 < K₀ := Real.exp_pos _
  let N : ℕ := max 2 (Nat.ceil ((1 / (108 * K₀)) ^ 2) + 1)
  have hN2 : 2 ≤ N := le_max_left _ _
  have hsqrt_gt : 1 / (108 * K₀) < Real.sqrt N := by
    have hlt : (1 / (108 * K₀)) ^ 2 < N := by
      have hceil : (1 / (108 * K₀)) ^ 2 ≤ Nat.ceil ((1 / (108 * K₀)) ^ 2) := Nat.le_ceil _
      have hmax : Nat.ceil ((1 / (108 * K₀)) ^ 2) + 1 ≤ N := le_max_right _ _
      have hcast : (Nat.ceil ((1 / (108 * K₀)) ^ 2) : ℝ) + 1 ≤ N := by exact_mod_cast hmax
      linarith
    rw [Real.lt_sqrt (by positivity)]
    exact hlt
  exact OMA.A_mo_436649.exists_of_N c hc0 hc_lt N hN2 hsqrt_gt
