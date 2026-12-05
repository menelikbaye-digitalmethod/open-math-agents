import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0),
   WavePackets/{NormalizedCritical,AngularPartition,Preprojection,RestrictedSector,
   SectorFromPDE,LogarithmicFactors,SectorScale}. The four hypotheses are the source
   theorems `uniform_angular_partition`, `uniform_preprojection`,
   `periodic_bound_of_restricted_sectors` and the sector bound
   `periodic_sector_bound_of_packet_solvability` composed with `positive_packet_solvability`,
   with source definitions inlined. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture
open scoped ContDiff ENNReal FourierTransform
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Uniform angular partition (source `uniform_angular_partition`, `d = n + 1`). -/
def H1 : Prop := ∀ (n : ℕ) (φ : Space (n + 2) → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
  let gK := fun η : EuclideanSpace ℝ (Option (Fin (n + 1))) => (η none + ‖η‖) / Real.sqrt 2
  let gV := fun η : EuclideanSpace ℝ (Option (Fin (n + 1))) => (gK η)⁻¹ • (WithLp.toLp 2 (fun i => ((η (some i) : ℝ) : ℂ)) : EuclideanSpace ℂ (Fin (n + 1)))
  let iso := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n + 1)).symm
  ∃ Cc Ck γ₀ : ℝ, ∃ K : Set (EuclideanSpace ℝ (Option (Fin (n + 1)))),
    0 < Cc ∧ 0 ≤ Ck ∧ 0 < γ₀ ∧ IsCompact K ∧ (∀ η ∈ K, 0 < gK η) ∧ (∀ η ∈ K, ‖gV η‖ ≤ 1 / 40) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ (I : Type) (_ : Fintype I) (ψ : I → Space (n + 2) → ℂ) (R : I → Space (n + 2) ≃ₗᵢ[ℝ] Space (n + 2)),
        (Fintype.card I : ℝ) ≤ Cc * (γ⁻¹) ^ (n + 1) ∧ (fun ξ => ∑ i : I, ψ i ξ) = φ ∧
        ∀ i, ContDiff ℝ ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧ tsupport (ψ i) ⊆ tsupport φ ∧
          eLpNorm (𝓕⁻ (ψ i)) 1 volume ≤ ENNReal.ofReal Ck ∧
          ∀ ξ ∈ tsupport (ψ i), iso.symm (R i ξ) ∈ K ∧ ‖gV (iso.symm (R i ξ))‖ ≤ 4 * ((n + 1 : ℕ) : ℝ) * γ

/-- Uniform preprojection with logarithmic amplitude count (source `uniform_preprojection`). -/
def H2 : Prop := ∀ (n : ℕ) (φ : Space n → ℂ), HasCompactSupport φ → 0 ∉ tsupport φ →
  let freq := fun (k : Fin n → ℤ) => (2 * Real.pi / 100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)
  let W := fun (χ : Space n → ℂ) (h t : ℝ) (g : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) => ∑' k : Fin n → ℤ, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * χ (h • freq k) * UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  ∃ (ψ : Space n → ℂ) (B D : ℝ), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 ∉ tsupport ψ ∧
    (∀ ξ ∈ tsupport φ, ψ ξ = 1) ∧ 1 ≤ B ∧ 0 < D ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ N : ℕ, (N + 1 : ℝ) ≤ D * (1 + Real.log h⁻¹) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ → ∀ f : UnitAddTorus (Fin n) → ℂ, Measurable f → Integrable f → eLpNorm f p volume ≤ 1 →
        eLpNorm (W ψ h 0 f) p volume ≤ ENNReal.ofReal B ∧ (∀ x, ‖W ψ h 0 f x‖ < (2 : ℝ) ^ N) ∧
        ∀ t, W φ h t (W ψ h 0 f) = W φ h t f

/-- Assembly of restricted sector estimates (source `periodic_bound_of_restricted_sectors`). -/
def H3 : Prop := ∀ (n : ℕ) {ι : Type} (s : Finset ι) (φ : ι → Space n → ℂ),
  let freq := fun (k : Fin n → ℤ) => (2 * Real.pi / 100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space n)
  let W := fun (χ : Space n → ℂ) (h t : ℝ) (g : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) => ∑' k : Fin n → ℤ, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * χ (h • freq k) * UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  (∀ i ∈ s, HasCompactSupport (φ i)) → (∀ i ∈ s, ContDiff ℝ ∞ (φ i)) → (∀ i ∈ s, (0 : Space n) ∉ tsupport (φ i)) →
  ∀ {h : ℝ}, 0 < h → ∀ {f : UnitAddTorus (Fin n) → ℂ}, Measurable f → ∀ (N : ℕ), (∀ x, ‖f x‖ < (2 : ℝ) ^ N) →
  ∀ {p : ℝ}, 2 ≤ p → ∀ {R K : ℝ≥0∞} {μ : Measure (ℝ × UnitAddTorus (Fin n))},
  (∀ i ∈ s, eLpNorm (𝓕⁻ (φ i)) 1 volume ≤ K) →
  (∀ i ∈ s, ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g →
    (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => W (φ i) h q.1 g q.2) (.ofReal p) μ) ^ p ≤
      R * ((eLpNorm (W (φ i) h 0 g) ⊤ volume) ^ (p - 2) * (eLpNorm (W (φ i) h 0 g) 2 volume) ^ (2 : ℝ))) →
  eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => W (∑ i ∈ s, φ i) h q.1 f q.2) (.ofReal p) μ ≤
    (s.card : ℝ≥0∞) * (N + 1 : ℝ≥0∞) * ((R * K ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) * max 1 (eLpNorm f (.ofReal p) volume))

/-- Logarithmic restricted sector estimate (source `periodic_sector_bound_of_packet_solvability`
with `positive_packet_solvability`). -/
def H4 : Prop := ∀ (n : ℕ) {K : Set (EuclideanSpace ℝ (Option (Fin (n + 1))))},
  let freq := fun (k : Fin (n + 2) → ℤ) => (2 * Real.pi / 100) • (WithLp.toLp 2 (fun i => (k i : ℝ)) : Space (n + 2))
  let W := fun (χ : Space (n + 2) → ℂ) (h t : ℝ) (g : UnitAddTorus (Fin (n + 2)) → ℂ) (x : UnitAddTorus (Fin (n + 2))) => ∑' k : Fin (n + 2) → ℤ, Complex.exp (-Complex.I * ((t * ‖freq k‖ : ℝ) : ℂ)) * χ (h • freq k) * UnitAddTorus.mFourierCoeff g k * UnitAddTorus.mFourier k x
  let gK := fun η : EuclideanSpace ℝ (Option (Fin (n + 1))) => (η none + ‖η‖) / Real.sqrt 2
  let gV := fun η : EuclideanSpace ℝ (Option (Fin (n + 1))) => (gK η)⁻¹ • (WithLp.toLp 2 (fun i => ((η (some i) : ℝ) : ℂ)) : EuclideanSpace ℂ (Fin (n + 1)))
  let iso := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n + 1)).symm
  IsCompact K → (∀ η ∈ K, 0 < gK η) → (∀ η ∈ K, ‖gV η‖ ≤ 1 / 40) → ∀ {A : ℝ}, 0 ≤ A →
  ∃ C D h₀ : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
    ∀ (R : Space (n + 2) ≃ₗᵢ[ℝ] Space (n + 2)) (φ : Space (n + 2) → ℂ), HasCompactSupport φ →
      (∀ ξ ∈ tsupport φ, iso.symm (R ξ) ∈ K) → (∀ ξ ∈ tsupport φ, Real.sqrt (D * (1 + Real.log h⁻¹)) * ‖gV (iso.symm (R ξ))‖ ≤ A) →
      ∀ g : UnitAddTorus (Fin (n + 2)) → ℂ, let p : ℝ := 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => W φ h q.1 g q.2) (.ofReal p) ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ^ p ≤
          ENNReal.ofReal (C * (1 + Real.log h⁻¹) ^ (p * (3 * ((n : ℝ) + 5) / 2))) *
            (eLpNorm (W φ h 0 g) ⊤ volume ^ (p - 2) * eLpNorm (W φ h 0 g) 2 volume ^ (2 : ℝ))

theorem root_log_factor {c k p α x : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (hp : 2 ≤ p) (hx : 0 < x) :
    (ENNReal.ofReal (c * x ^ (p * α)) * ENNReal.ofReal k ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) =
    ENNReal.ofReal ((c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * x ^ α) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 ≤ p - 2 := by linarith
  have hreal : ((c * x ^ (p * α)) * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) =
      (c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * x ^ α := by
    rw [show c * x ^ (p * α) * k ^ p * (2 : ℝ) ^ (p - 2) = (c * k ^ p * (2 : ℝ) ^ (p - 2)) * x ^ (p * α) by ring]
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le]
    congr 1; congr 1; field_simp
  rw [ENNReal.ofReal_rpow_of_nonneg hk hp0.le, show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hp0).le, hreal]

theorem width_count (d : ℕ) {γ₀ L : ℝ} (hL : 0 < L) :
    ((γ₀ / Real.sqrt L)⁻¹) ^ d = (γ₀⁻¹) ^ d * L ^ ((d : ℝ) / 2) := by
  rw [inv_div, div_eq_mul_inv, mul_pow, mul_comm]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  congr 1; ring

theorem assembled_log_factor (d : ℕ) {a b c k B D γ₀ p x : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 0 ≤ k) (_ : 0 ≤ B)
    (hD : 0 < D) (hγ₀ : 0 < γ₀) (hp : 2 ≤ p) (hx : 0 < x) :
    ENNReal.ofReal (a * (γ₀ / Real.sqrt (D * x))⁻¹ ^ d) * ENNReal.ofReal (b * x) *
      ((ENNReal.ofReal (c * x ^ (p * (3 * ((d : ℝ) + 4) / 2))) *
        ENNReal.ofReal k ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) * ENNReal.ofReal B) =
      ENNReal.ofReal ((a * (γ₀⁻¹) ^ d * D ^ ((d : ℝ) / 2) * b *
          (c * k ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * B) * x ^ (2 * d + 7)) := by
  rw [root_log_factor hc hk hp hx, width_count d (mul_pos hD hx), Real.mul_rpow hD.le hx.le]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hexp : (d : ℝ) / 2 + 1 + 3 * ((d : ℝ) + 4) / 2 = (2 * d + 7 : ℕ) := by push_cast; ring
  rw [← Real.rpow_natCast x (2 * d + 7), ← hexp, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
  ring

theorem main : H1 → H2 → H3 → H4 → OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro HA HP HR HS N hN φ hφ hc hz
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  intro p0 freq W
  let p : ℝ := 2 * (((n : ℝ) + 2) / ((n : ℝ) + 1))
  have hpp : p0 = ENNReal.ofReal p := by
    simp only [p0, p]; congr 1; push_cast
    rw [show ((n : ℝ) + 2 - 1) = (n : ℝ) + 1 by ring]; ring
  have hp : 2 ≤ p := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hh : 1 ≤ ((n : ℝ) + 2) / ((n : ℝ) + 1) := (le_div_iff₀ hn).mpr (by linarith)
    dsimp [p]; linarith
  have hpe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨Cc, Ck, γ₀, K, hCc, hCk, hγ₀, hK, hKpos, hKvel, hpartition⟩ := HA n φ hφ hc hz
  let A : ℝ := 4 * (n + 1 : ℕ) * γ₀
  have hA : 0 ≤ A := by dsimp [A]; positivity
  obtain ⟨Cs, D, hs, hCs, hD, hhs, hhs1, hsector⟩ := HS n hK hKpos hKvel hA
  obtain ⟨ψ, B, Da, hψ, hcψ, hzψ, heψ, hB, hDa, hpre⟩ := HP (n + 2) φ hc hz
  let Craw : ℝ := Cc * (γ₀⁻¹) ^ (n + 1) * D ^ (((n + 1 : ℕ) : ℝ) / 2) * Da *
    (Cs * Ck ^ p * (2 : ℝ) ^ (p - 2)) ^ (1 / p) * B
  have hCraw : 0 ≤ Craw := by dsimp [Craw]; positivity
  refine ⟨Craw + 1, hs, by linarith, hhs, hhs1, ?_⟩
  intro h hh hsmall f hf hfi hfn
  rw [hpp] at hfn ⊢
  have hh1 : h ≤ 1 := hsmall.trans hhs1
  let L := D * (1 + Real.log h⁻¹)
  let γ := γ₀ / Real.sqrt L
  have hlog0 : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh1)
  have hL1 : 1 ≤ L := hD.trans (le_mul_of_one_le_right (zero_le_one.trans hD) (by linarith))
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hsq : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL1
  have hγ : 0 < γ ∧ γ ≤ γ₀ := ⟨div_pos hγ₀ (lt_of_lt_of_le zero_lt_one hsq), div_le_self hγ₀.le hsq⟩
  obtain ⟨I, hI, χ, R, hcard, hsum, hχ⟩ := hpartition γ hγ.1 hγ.2
  let : Fintype I := hI
  obtain ⟨Nn, hNn, hNF⟩ := hpre h hh hh1
  obtain ⟨hFp, hFamp, hFpre⟩ := hNF (.ofReal p) hpe ENNReal.ofReal_ne_top f hf hfi hfn
  let F : UnitAddTorus (Fin (n + 2)) → ℂ := fun x => ∑' k : Fin (n + 2) → ℤ, Complex.exp (-Complex.I * (((0:ℝ) * ‖freq k‖ : ℝ) : ℂ)) * ψ (h • freq k) * UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x
  have hF : Measurable F := by
    apply Measurable.tsum
    intro k
    exact (continuous_const.mul (UnitAddTorus.mFourier k).continuous).measurable
  have hχzero (i : I) : (0 : Space (n + 2)) ∉ tsupport (χ i) := fun h0 => hz ((hχ i).2.2.1 h0)
  have hmix (i : I) (g : UnitAddTorus (Fin (n + 2)) → ℂ) := hsector h hh hsmall (R i) (χ i) (hχ i).2.1
      (fun ξ hξ => ((hχ i).2.2.2.2 ξ hξ).1) (by
        intro ξ hξ
        have hv := ((hχ i).2.2.2.2 ξ hξ).2
        apply (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg L)).trans
        have hcancel : Real.sqrt L * γ = γ₀ := mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hL))
        calc Real.sqrt L * (4 * ↑(n + 1) * γ) = (4 * ↑(n + 1)) * (Real.sqrt L * γ) := by ring
          _ = A := by rw [hcancel]
          _ ≤ A := le_rfl) g
  have hout := HR (n + 2) Finset.univ χ
    (fun i _ => (hχ i).2.1) (fun i _ => (hχ i).1) (fun i _ => hχzero i)
    hh hF Nn hFamp hp (fun i _ => (hχ i).2.2.2.1) (fun i _ g _ _ => hmix i g)
  have hsum' : (∑ i ∈ Finset.univ, χ i) = φ := by
    funext ξ
    simpa only [Finset.sum_apply] using congrFun hsum ξ
  rw [hsum'] at hout
  have houtput : (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => W h q.1 F q.2) =
      (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => W h q.1 f q.2) := by
    funext q
    exact congrFun (hFpre q.1) q.2
  change eLpNorm (fun q : ℝ × UnitAddTorus (Fin (n + 2)) => W h q.1 F q.2) _ _ ≤ _ at hout
  rw [houtput] at hout
  have hcardE : ((Finset.univ : Finset I).card : ℝ≥0∞) ≤ ENNReal.ofReal (Cc * (γ⁻¹) ^ (n + 1)) := by
    simpa only [Finset.card_univ, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
  have hNE : (Nn + 1 : ℝ≥0∞) ≤ ENNReal.ofReal (Da * (1 + Real.log h⁻¹)) := by
    simpa only [ENNReal.ofReal_add (Nat.cast_nonneg Nn) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hNn
  have hFE : max 1 (eLpNorm F (.ofReal p) volume) ≤ ENNReal.ofReal B := by
    apply max_le _ hFp
    simpa using ENNReal.ofReal_le_ofReal hB
  apply hout.trans
  apply le_trans (mul_le_mul' (mul_le_mul' hcardE hNE) (mul_le_mul' le_rfl hFE))
  have hlog : 0 < 1 + Real.log h⁻¹ := by linarith
  have hfactors := assembled_log_factor (n + 1) hCc.le hDa.le hCs.le hCk
    (zero_le_one.trans hB) (zero_lt_one.trans_le hD) hγ₀ hp hlog
  have hexp : 2 * (n + 1) + 7 = 2 * (n + 2) + 5 := by omega
  have halpha : 3 * (((n + 1 : ℕ) : ℝ) + 4) / 2 = 3 * ((n : ℝ) + 5) / 2 := by push_cast; ring
  simp only [halpha, hexp] at hfactors
  change ENNReal.ofReal (Cc * (γ₀ / Real.sqrt (D * (1 + Real.log h⁻¹)))⁻¹ ^ (n + 1)) *
    ENNReal.ofReal (Da * (1 + Real.log h⁻¹)) * _ ≤ _
  rw [hfactors, show Real.log (1 / h) = Real.log h⁻¹ by rw [one_div]]
  apply ENNReal.ofReal_le_ofReal
  change Craw * (1 + Real.log h⁻¹) ^ (2 * (n + 2) + 5) ≤ _
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hlog.le _)
end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
