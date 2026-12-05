import OMAStatements.S_mo_290801

namespace OMA.X_mo_290801

open OMA.S_mo_290801 Filter Set
open scoped Topology

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
  [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z]

theorem shift_weight {a : ℝ} (ha : a ≠ 0) (f : ℤ → X) (n h : ℤ) :
    a ^ n • f (n+h) = a ^ (-h) • (a ^ (n+h) • f (n+h)) := by
  rw [smul_smul, ← zpow_add₀ ha, show -h + (n+h) = n by omega]

theorem bounded_mono {a M N : ℝ} {f : ℤ → X} (h : boundedWeight a f M) (hMN : M ≤ N) :
    boundedWeight a f N := ⟨fun n => (h.1 n).trans hMN, h.2⟩

theorem cofinite_shift (d : ℤ) : Tendsto (fun n : ℤ => n + d) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (f := fun n : ℤ => n + d) (fun _ _ h => add_right_cancel h)

noncomputable def tailSum (f : ℤ → X) (d e n : ℤ) : X :=
  ∑' k : ℕ, f (n + (d * (k : ℤ) + e))

theorem tail_estimate [CompleteSpace X] {a M : ℝ} {f : ℤ → X}
    (ha : 0 < a) (_hM : 0 ≤ M) (hf : boundedWeight a f M) (d e : ℤ) (hq : a ^ (-d) < 1) :
    (∀ n, HasSum (fun k : ℕ => f (n + (d * (k : ℤ) + e))) (tailSum f d e n)) ∧
    boundedWeight a (tailSum f d e) ((a ^ (-e) / (1 - a ^ (-d))) * M) := by
  let A := a ^ (-e)
  let q := a ^ (-d)
  have hA : 0 < A := zpow_pos ha _
  have hq0 : 0 < q := zpow_pos ha _
  let F := fun (n : ℤ) (k : ℕ) => a ^ n • f (n + (d * (k : ℤ) + e))
  have eqF (n : ℤ) (k : ℕ) :
      F n k = (A * q ^ k) • (a ^ (n + (d * (k : ℤ) + e)) • f (n + (d * (k : ℤ) + e))) := by
    dsimp only [F]
    rw [shift_weight ha.ne']
    congr 1
    dsimp only [A, q]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ha.ne']
    congr 1
    ring
  have hbound (n : ℤ) (k : ℕ) : ‖F n k‖ ≤ A * M * q ^ k := by
    rw [eqF, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (A * q ^ k) * M := mul_le_mul_of_nonneg_left (hf.1 _) (by positivity)
         _ = _ := by ring
  have hs := (summable_geometric_of_lt_one hq0.le hq).mul_left (A * M)
  have hsF (n : ℤ) := hs.of_norm_bounded (hbound n)
  have hun (n : ℤ) : Summable (fun k : ℕ => f (n + (d * (k : ℤ) + e))) := by
    simpa [F, smul_smul, zpow_ne_zero n ha.ne'] using (hsF n).const_smul (a ^ (-n))
  have htot (n : ℤ) : a ^ n • tailSum f d e n = ∑' k, F n k :=
    ((hun n).hasSum.const_smul (a ^ n)).tsum_eq.symm
  refine ⟨fun n => (hun n).hasSum, ?_, ?_⟩
  · intro n
    rw [htot]
    have hsNorm := hs.of_nonneg_of_le (fun k => norm_nonneg (F n k)) (hbound n)
    calc ‖∑' k, F n k‖ ≤ ∑' k, ‖F n k‖ := norm_tsum_le_tsum_norm hsNorm
         _ ≤ ∑' k : ℕ, A * M * q ^ k := hsNorm.tsum_le_tsum (hbound n) hs
         _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq]; dsimp [A, q]; ring
  · simp_rw [htot]
    have hlim (k : ℕ) : Tendsto (fun n => F n k) cofinite (𝓝 (0 : X)) := by
      simp_rw [eqF]
      simpa using (hf.2.comp (cofinite_shift (d * (k : ℤ) + e))).const_smul (A * q ^ k)
    simpa using tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : X)) hs hlim
      (Eventually.of_forall hbound)


variable (i : X →L[ℝ] Z) (j : Y →L[ℝ] Z)

theorem split_series [CompleteSpace X] [CompleteSpace Y] {a b M : ℝ} (ha : 1 < a) (hb : 0 < b) (hb' : b < 1)
    (hM : 0 ≤ M) {p : ℤ → X × Y} (hp : intersectionBound a b i j p M) :
    ∃ f : ℤ → X × Y,
      (∀ n, HasSum (fun k => i (p k).1) (i (f n).1 + j (f n).2)) ∧
      boundedWeight a (fun n => (f n).1) ((1 / (1 - a⁻¹)) * M) ∧
      boundedWeight b (fun n => (f n).2) ((b / (1 - b)) * M) := by
  obtain ⟨hij, hx, hy⟩ := hp
  have hx' := tail_estimate (zero_lt_one.trans ha) hM hx 1 0
    (by simpa using inv_lt_one_of_one_lt₀ ha)
  have hy' := tail_estimate hb hM hy (-1) (-1) (by simpa using hb')
  let x := tailSum (fun k => (p k).1) 1 0
  let y := tailSum (fun k => (p k).2) (-1) (-1)
  refine ⟨fun n => (x n, y n), ?_, ?_, ?_⟩
  · intro n
    apply (Equiv.addLeft n).hasSum_iff.mp
    apply HasSum.of_nat_of_neg_add_one
    · simpa [x, Function.comp_def] using (i.hasSum (hx'.1 n))
    · simpa [y, Function.comp_def, hij, neg_add, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (j.hasSum (hy'.1 n))
  · simpa [x] using hx'.2
  · simpa [y] using hy'.2

theorem bounded_difference {a M : ℝ} {f : ℤ → X} (ha : 0 < a)
    (hf : boundedWeight a f M) :
    boundedWeight a (fun n => f n - f (n+1)) ((1 + a⁻¹) * M) := by
  have he (n : ℤ) : a ^ n • (f n - f (n+1)) =
      a ^ n • f n - a⁻¹ • (a ^ (n+1) • f (n+1)) := by
    rw [smul_sub, shift_weight ha.ne' f n 1]
    simp
  constructor
  · intro n
    rw [he]
    calc _ ≤ ‖a ^ n • f n‖ + ‖a⁻¹ • (a ^ (n+1) • f (n+1))‖ := norm_sub_le _ _
         _ ≤ M + a⁻¹ * M := by
           rw [norm_smul (a⁻¹), Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
           gcongr
           · exact hf.1 n
           · exact hf.1 (n+1)
         _ = _ := by ring
  · simp_rw [he]
    simpa using hf.2.sub ((hf.2.comp (cofinite_shift 1)).const_smul a⁻¹)

theorem decay {a : ℝ} {f : ℤ → X} {M : ℝ} (ha : 0 < a) (d : ℤ) (hd : d ≠ 0)
    (hq : a ^ (-d) < 1) (hf : boundedWeight a f M) :
    Tendsto (fun k : ℕ => f (d * (k : ℤ))) atTop (𝓝 0) := by
  have hi : Function.Injective (fun k : ℕ => d * (k : ℤ)) := by
    intro k l h
    exact_mod_cast (mul_left_cancel₀ hd h)
  have ht := hf.2.comp (hi.tendsto_cofinite.mono_left atTop_le_cofinite)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (zpow_pos ha (-d)).le hq
  have h := hpow.smul ht
  have he (k : ℕ) : (a ^ (-d)) ^ k * a ^ (d * (k : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ ha.ne']
    ring_nf
    simp
  simpa only [Function.comp_def, smul_smul, he, one_smul, zero_smul] using h

theorem recover_series [CompleteSpace X] [CompleteSpace Y] {a b M : ℝ} (ha : 1 < a) (hb : 0 < b) (hb' : b < 1)
    (hM : 0 ≤ M) {z : Z} (hz : decompositionBound a b i j z M) :
    seriesBound a b i j z (max (1 + a⁻¹) (1 + b⁻¹) * M) := by
  obtain ⟨p, hp, hx, hy⟩ := hz
  let x := fun n => (p n).1
  let y := fun n => (p n).2
  let w := fun n : ℤ => (x n - x (n+1), y (n+1) - y n)
  have hw (n : ℤ) : i (w n).1 = j (w n).2 := by
    dsimp [w, x, y]
    simp only [map_sub]
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm (j _)] using (hp n).trans (hp (n+1)).symm
  have hx' := bounded_difference (zero_lt_one.trans ha) hx
  have hy' := bounded_difference hb hy
  have hwy : boundedWeight b (fun n => (w n).2) ((1+b⁻¹)*M) := by
    have eqw (n : ℤ) : b ^ n • (w n).2 = -(b ^ n • ((p n).2 - (p (n+1)).2)) := by
      simp [w, y, ← smul_neg]
    exact ⟨fun n => by simpa only [eqw, norm_neg] using hy'.1 n,
      by simpa only [eqw, neg_zero] using hy'.2.neg⟩
  let C := max (1+a⁻¹) (1+b⁻¹)
  have hwb : intersectionBound a b i j w (C * M) :=
    ⟨hw, bounded_mono hx' (mul_le_mul_of_nonneg_right (le_max_left _ _) hM),
      bounded_mono hwy (mul_le_mul_of_nonneg_right (le_max_right _ _) hM)⟩
  refine ⟨w, hwb, ?_⟩
  have hCM : 0 ≤ C * M := by dsimp [C]; positivity
  have hpos := (tail_estimate (zero_lt_one.trans ha) hCM hwb.2.1 1 0
    (by simpa using inv_lt_one_of_one_lt₀ ha)).1 0
  have hneg := (tail_estimate hb hCM hwb.2.2 (-1) (-1) (by simpa using hb')).1 0
  have hsPos : Summable (fun k : ℕ => i (w (k : ℤ)).1) := by
    simpa using (i.hasSum hpos).summable
  have hsNeg : Summable (fun k : ℕ => i (w (-((k : ℤ)+1))).1) := by
    simp_rw [hw]
    simpa [neg_add, add_comm] using (j.hasSum hneg).summable
  have hx0 : Tendsto (fun k : ℕ => x (k : ℤ)) atTop (𝓝 0) := by
    simpa [x] using decay (zero_lt_one.trans ha) 1 one_ne_zero
      (by simpa using inv_lt_one_of_one_lt₀ ha) hx
  have hy0 : Tendsto (fun k : ℕ => y (-(k : ℤ))) atTop (𝓝 0) := by
    simpa [y] using decay hb (-1) (by decide) (by simpa using hb') hy
  rw [← hp 0]
  apply HasSum.of_nat_of_neg_add_one
  · apply hsPos.hasSum_iff.mpr
    apply tendsto_nhds_unique hsPos.hasSum.tendsto_sum_nat
    have eqs (N : ℕ) : ∑ k ∈ Finset.range N, i (w (k : ℤ)).1 = i (x 0) - i (x (N : ℤ)) := by
      simpa [w, Nat.cast_add] using Finset.sum_range_sub' (fun k : ℕ => i (x (k : ℤ))) N
    simpa only [eqs, Function.comp_apply, map_zero, sub_zero, x, y] using
      (tendsto_const_nhds (x := i (x 0))).sub (i.continuous.continuousAt.tendsto.comp hx0)
  · apply hsNeg.hasSum_iff.mpr
    apply tendsto_nhds_unique hsNeg.hasSum.tendsto_sum_nat
    have eqs (N : ℕ) : ∑ k ∈ Finset.range N, i (w (-((k : ℤ)+1))).1 =
        j (y 0) - j (y (-(N : ℤ))) := by
      simp_rw [hw]
      simpa [w, Nat.cast_add, neg_add, add_comm] using
        Finset.sum_range_sub' (fun k : ℕ => j (y (-(k : ℤ)))) N
    simpa only [eqs, Function.comp_apply, map_zero, sub_zero, x, y] using
      (tendsto_const_nhds (x := j (y 0))).sub (j.continuous.continuousAt.tendsto.comp hy0)


theorem coord_nonneg (a b : ℝ) (n : ℤ) (z : Z) : 0 ≤ coordinateNorm a b i j n z := by
  apply Real.sInf_nonneg
  rintro _ ⟨x,y,-,rfl⟩
  positivity

theorem coord_le (a b : ℝ) (n : ℤ) (x : X) (y : Y) :
    coordinateNorm a b i j n (i x + j y) ≤ ‖a ^ n • x‖ + ‖b ^ n • y‖ := by
  unfold coordinateNorm
  refine csInf_le ⟨0, ?_⟩ ⟨x, y, rfl, rfl⟩
  rintro _ ⟨u, v, -, rfl⟩
  positivity

theorem direct_of_decomp {a b M : ℝ} {z : Z} (h : decompositionBound a b i j z M) :
    directSumBound a b i j (J z) (2*M) := by
  obtain ⟨p,hp,hx,hy⟩ := h
  have hk (n : ℤ) := coord_le i j a b n (p n).1 (p n).2
  simp_rw [hp] at hk
  refine ⟨fun n => ⟨_, _, hp n⟩, fun n => (hk n).trans ?_, ?_⟩
  · linarith [hx.1 n, hy.1 n]
  · apply squeeze_zero (fun n => coord_nonneg i j a b n z) hk
    simpa using hx.2.norm.add hy.2.norm

theorem decomp_of_direct {a b M : ℝ} {z : Z} (hM : 0 < M)
    (h : directSumBound a b i j (J z) M) : decompositionBound a b i j z (2*M) := by
  let t := fun n : ℤ => (1/2 : ℝ) ^ n.natAbs
  have ht : Summable t := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [t] using summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have hp (n : ℤ) : ∃ x y, i x + j y = z ∧
      ‖a ^ n • x‖ + ‖b ^ n • y‖ < coordinateNorm a b i j n z + M * t n := by
    let S : Set ℝ := {s | ∃ x y, i x + j y = z ∧ s = ‖a ^ n • x‖ + ‖b ^ n • y‖}
    obtain ⟨x, y, hxy⟩ := h.1 n
    have hn : S.Nonempty := ⟨_, x, y, hxy, rfl⟩
    have hlt : sInf S < sInf S + M * t n := by apply lt_add_of_pos_right; dsimp [t]; positivity
    obtain ⟨_, ⟨x', y', he, rfl⟩, hh⟩ := exists_lt_of_csInf_lt hn hlt
    exact ⟨x', y', he, hh⟩
  choose x y hxy hs using hp
  have hle (n : ℤ) : M * t n ≤ M := mul_le_of_le_one_right hM.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hlim : Tendsto (fun n => coordinateNorm a b i j n z + M * t n) cofinite (𝓝 0) := by
    simpa [J] using h.2.2.add (ht.tendsto_cofinite_zero.const_mul M)
  refine ⟨fun n => (x n, y n), hxy, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n
    have hn := h.2.1 n
    change coordinateNorm a b i j n z ≤ M at hn
    linarith [hs n, hle n, norm_nonneg (b ^ n • y n)]
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by linarith [hs n, norm_nonneg (b ^ n • y n)]) hlim
  · intro n
    have hn := h.2.1 n
    change coordinateNorm a b i j n z ≤ M at hn
    linarith [hs n, hle n, norm_nonneg (a ^ n • x n)]
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by linarith [hs n, norm_nonneg (a ^ n • x n)]) hlim

theorem compare_gauge {T T' : Type*} {B : T → ℝ → Prop} {D : T' → ℝ → Prop}
    {x : T} {y : T'} {c : ℝ} (hc : 0 < c) (hx : x ∈ space B)
    (h : ∀ m > 0, B x m → D y (c*m)) : gauge D y ≤ c * gauge B x := by
  rw [mul_comm c, ← div_le_iff₀ hc]
  apply le_csInf (show {m | 0 < m ∧ B x m}.Nonempty from hx)
  rintro m ⟨hm, hB⟩
  rw [div_le_iff₀ hc, mul_comm m]
  exact csInf_le ⟨0, fun _ hm => hm.1.le⟩ ⟨mul_pos hc hm, h m hm hB⟩

end OMA.X_mo_290801

open OMA.S_mo_290801 OMA.X_mo_290801 Set in
theorem OMA.solution : type_of% @OMA.S_mo_290801.main := by
  intro X Y Z _ _ _ _ _ _ _ _ i j _ _ a b ha hb hb'
  let E := intersectionBound a b i j
  let U := seriesBound a b i j
  let V := decompositionBound a b i j
  let F := directSumBound a b i j
  let C := max (max (1/(1-a⁻¹)) (b/(1-b))) (max (1+a⁻¹) (1+b⁻¹))
  have ha0 := zero_lt_one.trans ha
  have hc : 0 < C := lt_of_lt_of_le (by positivity : 0 < 1 + b⁻¹)
    ((le_max_right _ _).trans (le_max_right _ _))
  have uv (z : Z) (M : ℝ) (hM : 0 < M) (h : U z M) : V z (C*M) := by
    obtain ⟨p, hp, hz⟩ := h
    obtain ⟨f, hf, hx, hy⟩ := split_series i j ha hb hb' hM.le hp
    refine ⟨f, fun n => (hf n).unique hz, bounded_mono hx ?_, bounded_mono hy ?_⟩
    · exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hM.le
    · exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hM.le
  have vu (z : Z) (M : ℝ) (hM : 0 < M) (h : V z M) : U z (C*M) := by
    obtain ⟨p, ⟨hp, hx, hy⟩, hz⟩ := recover_series i j ha hb hb' hM.le h
    have hle : max (1+a⁻¹) (1+b⁻¹) * M ≤ C * M := mul_le_mul_of_nonneg_right (le_max_right _ _) hM.le
    exact ⟨p, ⟨hp, bounded_mono hx hle, bounded_mono hy hle⟩, hz⟩
  have eqUV : space U = space V := by
    ext z
    constructor
    · rintro ⟨m, hm, h⟩
      exact ⟨C*m, mul_pos hc hm, uv z m hm h⟩
    · rintro ⟨m, hm, h⟩
      exact ⟨C*m, mul_pos hc hm, vu z m hm h⟩
  have qsum (p) (hp : p ∈ space E) : HasSum (fun n => i (p n).1) (Q i p) := by
    obtain ⟨m, hm, hp⟩ := hp
    obtain ⟨f, hf, -, -⟩ := split_series i j ha hb hb' hm.le hp
    exact (hf 0).summable.hasSum
  have jmap : MapsTo J (space V) (space F) := by
    rintro z ⟨m, hm, hv⟩
    exact ⟨2*m, by positivity, direct_of_decomp i j hv⟩
  refine ⟨eqUV, ⟨C, hc, ?_⟩, ?_, qsum, ?_, ?_, jmap, fun z w h => congrFun h 0, ⟨2, by norm_num, ?_⟩⟩
  · intro z hz
    exact ⟨compare_gauge hc (eqUV ▸ hz : z ∈ space V) (vu z),
      compare_gauge hc hz (uv z)⟩
  · ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨m, hm, he⟩ := hp
      exact ⟨m, hm, p, he, qsum p ⟨m, hm, he⟩⟩
    · rintro ⟨m, hm, p, he, hz⟩
      exact ⟨p, ⟨m, hm, he⟩, hz.tsum_eq⟩
  · intro z hz
    let S : Set ℝ := {r | ∃ p ∈ space E, Q i p = z ∧ r = gauge E p}
    have hS : S.Nonempty := by
      obtain ⟨m, hm, p, he, hs⟩ := hz
      exact ⟨_, p, ⟨m,hm,he⟩, hs.tsum_eq, rfl⟩
    have hS0 : BddBelow S := by
      refine ⟨0, ?_⟩
      rintro _ ⟨p, -, -, rfl⟩
      exact Real.sInf_nonneg fun _ h => h.1.le
    apply le_antisymm
    · apply le_csInf hS
      rintro _ ⟨p,hp,hz',rfl⟩
      have hh : gauge U z ≤ 1 * gauge E p := compare_gauge zero_lt_one hp (by
        intro m hm he
        rw [one_mul]
        exact ⟨p, he, hz' ▸ qsum p hp⟩)
      simpa using hh
    · apply le_csInf (show {m | 0 < m ∧ U z m}.Nonempty from hz)
      rintro m ⟨hm, p, he, hs⟩
      calc sInf S ≤ gauge E p := csInf_le hS0 ⟨p, ⟨m,hm,he⟩, hs.tsum_eq, rfl⟩
           _ ≤ m := csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨hm, he⟩
  · intro p hp q hq c
    simpa [Q, Pi.add_apply, Pi.smul_apply] using (((qsum p hp).const_smul c).add (qsum q hq)).tsum_eq
  · intro z hz
    exact ⟨compare_gauge (by norm_num) (jmap hz) (fun _ hm h => decomp_of_direct i j hm h),
      compare_gauge (by norm_num) hz (fun _ _ h => direct_of_decomp i j h)⟩

