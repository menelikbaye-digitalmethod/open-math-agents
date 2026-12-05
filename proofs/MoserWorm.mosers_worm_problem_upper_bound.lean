import FormalConjectures.Wikipedia.MoserWorm
import Mathlib

section
open EuclideanGeometry MeasureTheory Set
open scoped ENNReal

namespace OMA.R_MoserWorm_mosers_worm_problem_upper_bound_R1

private theorem covered_of_finite {T : Set ℝ²} (hT : IsCompact T)
    (hFinite : ∀ (s : Finset (Set.Icc (0 : ℝ) 1)) (g : ↥s → ℝ²),
      LipschitzWith 1 g →
      ∃ (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) (v : ℝ²), e.toLinearEquiv.det = 1 ∧
        ∀ t, e (g t) + v ∈ T) :
    T ∈ MoserWorm.WormCovers := by
  classical
  refine ⟨hT.isClosed.measurableSet, ?_⟩
  rintro w ⟨f, hf, rfl⟩
  let Z := Set.Icc (0 : ℝ) 1
  let t₀ : Z := ⟨0, by change (0 : ℝ) ∈ Set.Icc 0 1; norm_num⟩
  let U := (ℝ² →L[ℝ] ℝ²) × ℝ²
  let K : Set U := Metric.closedBall 0 1 ×ˢ T
  have hK : IsCompact K := (isCompact_closedBall _ _).prod hT
  let R (s : Finset Z) : Set U := {p ∈ K |
    (∀ x, ‖p.1 x‖ = ‖x‖) ∧ p.1.det = 1 ∧
    ∀ t ∈ s, p.1 (f t - f t₀) + p.2 ∈ T}
  have hClosed (s : Finset Z) : IsClosed (R s) := by
    have hEval (x : ℝ²) : Continuous fun p : U => p.1 x :=
      (ContinuousLinearMap.apply ℝ ℝ² x).continuous.comp continuous_fst
    have hN : IsClosed {p : U | ∀ x, ‖p.1 x‖ = ‖x‖} := by
      rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro x
      exact isClosed_eq (hEval x).norm continuous_const
    have hD : IsClosed {p : U | p.1.det = 1} :=
      isClosed_eq (ContinuousLinearMap.continuous_det.comp continuous_fst) continuous_const
    have hM : IsClosed {p : U | ∀ t ∈ s, p.1 (f t - f t₀) + p.2 ∈ T} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        hT.isClosed.preimage ((hEval (f t - f t₀)).add continuous_snd)
    exact hK.isClosed.inter (hN.inter (hD.inter hM))
  have hCompact (s : Finset Z) : IsCompact (R s) :=
    hK.of_isClosed_subset (hClosed s) (fun _ h => h.1)
  have hDirected : Directed (· ⊇ ·) R := by
    intro s₁ s₂
    refine ⟨s₁ ∪ s₂, ?_, ?_⟩
    · intro p h
      exact ⟨h.1, h.2.1, h.2.2.1, fun t ht => h.2.2.2 t (Finset.mem_union_left _ ht)⟩
    · intro p h
      exact ⟨h.1, h.2.1, h.2.2.1, fun t ht => h.2.2.2 t (Finset.mem_union_right _ ht)⟩
  have hNonempty (s : Finset Z) : (R s).Nonempty := by
    let s' := insert t₀ s
    let g : ↥s' → ℝ² := fun t => f t
    have hg : LipschitzWith 1 g := by
      intro a b
      exact hf a.1 b.1
    obtain ⟨e, v, hd, hmem⟩ := hFinite s' g hg
    let L := e.toLinearIsometry.toContinuousLinearMap
    have hNorm : ∀ x, ‖L x‖ = ‖x‖ := e.norm_map
    have hL : L ∈ Metric.closedBall (0 : ℝ² →L[ℝ] ℝ²) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact L.opNorm_le_bound zero_le_one (fun x => by rw [hNorm, one_mul])
    have hv : e (f t₀) + v ∈ T := hmem ⟨t₀, Finset.mem_insert_self ..⟩
    have hdet : L.det = 1 := by
      change LinearMap.det (e.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) = 1
      simpa only [LinearEquiv.coe_det, Units.val_one] using
        (congrArg (fun d : ℝˣ => (d : ℝ)) hd)
    refine ⟨(L, e (f t₀) + v), ⟨⟨hL, hv⟩, hNorm, hdet, ?_⟩⟩
    intro t ht
    change e (f t - f t₀) + (e (f t₀) + v) ∈ T
    rw [map_sub, ← add_assoc, sub_add_cancel]
    exact hmem ⟨t, Finset.mem_insert_of_mem ht⟩
  obtain ⟨⟨L, v⟩, hp⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      R hDirected hNonempty hCompact hClosed
  have hAll (s : Finset Z) : (L, v) ∈ R s := Set.mem_iInter.mp hp s
  let li : ℝ² →ₗᵢ[ℝ] ℝ² := ⟨L.toLinearMap, (hAll ∅).2.1⟩
  let e := li.toLinearIsometryEquiv rfl
  have hd : e.toLinearEquiv.det = 1 := by
    apply Units.ext
    rw [LinearEquiv.coe_det]
    exact (hAll ∅).2.2.1
  have hInv : e.symm.toLinearEquiv.det = 1 := by
    change e.toLinearEquiv.symm.det = 1
    rw [LinearEquiv.det_symm, map_inv, hd, inv_one]
  refine ⟨e.symm, f t₀ - e.symm v, hInv, ?_⟩
  rintro _ ⟨t, rfl⟩
  refine ⟨e (f t - f t₀) + v, ?_, ?_⟩
  · exact (hAll {t}).2.2.2 t (by simp)
  · simp only [map_add, LinearIsometryEquiv.symm_apply_apply]
    abel

theorem triangle_subset_ball :
    {x : ℝ² | 0 ≤ x 1 ∧ |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) ≤ 1} ⊆
      Metric.closedBall 0 2 := by
  intro x hx
  obtain ⟨hy, hxy⟩ := hx
  have hxabs := abs_nonneg (x 0)
  have hxle : |x 0| ≤ 129 / 500 := by linarith
  have hyle : x 1 ≤ 501 / 500 := by linarith
  have hx2 : x 0 ^ 2 ≤ (129 / 500 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ hxabs hxle _
  have hy2 : x 1 ^ 2 ≤ (501 / 500 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hy hyle _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_two] at hsq
  nlinarith [norm_nonneg x]

theorem triangle_compact :
    IsCompact {x : ℝ² | 0 ≤ x 1 ∧ |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) ≤ 1} := by
  have h0 : Continuous fun x : ℝ² => x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun x : ℝ² => x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hsum : Continuous fun x : ℝ² =>
      |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) :=
    (h0.abs.div_const _).add (h1.div_const _)
  exact (isCompact_closedBall (0 : ℝ²) 2).of_isClosed_subset
    ((isClosed_le continuous_const h1).inter (isClosed_le hsum continuous_const))
    triangle_subset_ball

def H1 : Prop :=
  ∀ (s : Finset (Set.Icc (0 : ℝ) 1)) (g : ↥s → ℝ²), LipschitzWith 1 g →
    ∃ (e : ℝ² ≃ₗᵢ[ℝ] ℝ²) (v : ℝ²), e.toLinearEquiv.det = 1 ∧
      ∀ t, let x := e (g t) + v
        0 ≤ x 1 ∧ |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) ≤ 1

private theorem ofScientific_eq_ofReal (m e : ℕ) :
    (OfScientific.ofScientific m true e : ENNReal) =
      ENNReal.ofReal (OfScientific.ofScientific m true e : ℝ) := by
  change ((OfScientific.ofScientific m true e : NNReal) : ENNReal) = _
  rw [ENNReal.coe_nnreal_eq, NNReal.coe_ofScientific]

def H2 : Prop :=
  volume {x : ℝ² | 0 ≤ x 1 ∧ |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) ≤ 1} =
    ENNReal.ofReal (64629 / 250000 : ℝ)

theorem main : H1 → H2 → type_of% @MoserWorm.mosers_worm_problem_upper_bound := by
  intro hFinite hArea
  let T : Set ℝ² := {x | 0 ≤ x 1 ∧ |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) ≤ 1}
  let R : Set ℝ² := WithLp.ofLp ⁻¹' Icc (![3, 0] : Fin 2 → ℝ) ![4, 1921 / 1000000]
  have hR : MeasurableSet R :=
    measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 2)).measurable
  have hVR : volume R = ENNReal.ofReal (1921 / 1000000 : ℝ) := by
    dsimp only [R]
    rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi, Fin.prod_univ_two]
    norm_num
  have hd : Disjoint T R := by
    refine Set.disjoint_left.mpr fun x hx hxr => ?_
    have hi := hxr.1 (0 : Fin 2)
    change (3 : ℝ) ≤ x 0 at hi
    change 0 ≤ x 1 ∧ |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) ≤ 1 at hx
    linarith [le_abs_self (x 0), hx.1, hx.2]
  obtain ⟨hTM, hC⟩ := covered_of_finite (T := T) triangle_compact hFinite
  refine ⟨T ∪ R, ⟨hTM.union hR, ?_⟩, ?_⟩
  · intro w hw
    obtain ⟨e, v, hdet, hsub⟩ := hC w hw
    exact ⟨e, v, hdet, hsub.trans (image_mono subset_union_left)⟩
  · change volume T = ENNReal.ofReal (64629 / 250000 : ℝ) at hArea
    rw [measure_union hd hR, hArea, hVR, ofScientific_eq_ofReal, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1
    norm_num

end OMA.R_MoserWorm_mosers_worm_problem_upper_bound_R1
end

section
namespace MoserWormH1
def D12 : ℤ := 125000 * 625565 * 625565
def S0Z : ℤ := 625565
def MuN : ℤ := 10973
def MuD : ℤ := 125000
abbrev ZRad := ℤ × ℤ
abbrev zf6 := ZRad × ZRad
def zgn (x y : ZRad) : ZRad := (x.1 + y.1, x.2 + y.2)
def zf9 (u v : zf6) : zf6 := (zgn u.1 v.1, zgn u.2 v.2)
def zdq (x y : ZRad) : ZRad := (x.1 * y.1 + S0Z * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def zc2 (u : zf6) : ZRad := zgn (zdq u.1 u.1) (zdq u.2 u.2)
def zc4 (x : ZRad) : ℤ :=
 1000 * x.1 + (if 0 ≤ x.2 then 790927 * x.2 else 790926 * x.2)
def zag : Fin 12 → zf6
 | 0  => ((0, 0), (-D12, 0))
 | 1  => ((0, MuN * S0Z * 197), (0, -MuN * S0Z * 766))
 | 2  => ((MuD * S0Z * 301804, 0), (MuD * S0Z * 77618, 0))
 | 3  => ((0, 2 * MuN * 197 * 547947), (0, 2 * MuN * 197 * 301804))
 | 4  => ((0, MuN * (3 * 197 * S0Z - 4 * 197 ^ 3)), (0, MuN * (4 * 766 ^ 3 - 3 * 766 * S0Z)))
 | 5  => ((MuD * S0Z * 301804, 0), (MuD * S0Z * 547947, 0))
 | 6  => ((-MuD * S0Z * 301804, 0), (MuD * S0Z * 547947, 0))
 | 7  => ((0, -MuN * (3 * 197 * S0Z - 4 * 197 ^ 3)), (0, MuN * (4 * 766 ^ 3 - 3 * 766 * S0Z)))
 | 8  => ((0, -2 * MuN * 197 * 547947), (0, 2 * MuN * 197 * 301804))
 | 9  => ((-MuD * S0Z * 301804, 0), (MuD * S0Z * 77618, 0))
 | 10 => ((0, -MuN * S0Z * 197), (0, -MuN * S0Z * 766))
 | 11 => ((0, 0), (-D12, 0))
def zcn (L : List (Fin 12)) : zf6 :=
 L.foldl (fun acc j => zf9 acc (zag j)) ((0, 0), (0, 0))
def zhz : Bool :=
 zcn (List.finRange 12) == ((0, 0), (0, 0))
lemma zhf : zhz = true := by decide
def zdo (l r : ℕ) : Bool :=
 let L := (List.finRange 12).filter (fun k => l ≤ k.1 && k.1 ≤ r)
 zc4 (zc2 (zcn L)) * (25000 * 25000) < 1000 * 27131 * 27131 * D12 * D12
def zh0 : Bool :=
 ((List.range 4).all fun i => (List.range (4 - i)).all fun d => zdo (1 + i) (1 + i + d)) &&
 ((List.range 4).all fun i => (List.range (4 - i)).all fun d => zdo (7 + i) (7 + i + d)) &&
 ((List.range 11).all fun r => zdo 0 r)
lemma zg9 : zh0 = true := by decide
def P0Z : ℤ := 766
def C0Z : ℤ := 197
def zbp : ℤ := 301804
def zdy : ℤ := 547947
def zci : ℤ := 77618
def DW : ℤ := 125000 * 301804
def zdj : ℤ := 120819 * 625565
def STEP : ℤ := 754510
def QT : ℤ := 1024 * 778463
def TMAX : ℤ := 98500 * 1024
def zby : ℤ := 100000000
def zbk : ℤ := 10000000
def zfy : ℤ := zbk * zbk
def zgb : ℤ := 100000000000
def zin : ℤ := 126433971
def zio : ℤ := 126433972
def zff : ℤ := DW * zby * zgb
def zfg : ℤ := DW * S0Z
abbrev Iv := ℤ × ℤ
abbrev Box := Iv × Iv
def zcy (a b : ℤ) : ℤ := a / b
def zdr (a b : ℤ) : ℤ := -((-a) / b)
def zh8 (a b : Iv) : Iv := (a.1 + b.1, a.2 + b.2)
def zeo (a b : Box) : Box := (zh8 a.1 b.1, zh8 a.2 b.2)
def zfe (c : ℤ) (a : Iv) : Iv := if 0 ≤ c then (c * a.1, c * a.2) else (c * a.2, c * a.1)
def ivMul (a b : Iv) : Iv :=
 let p1 := a.1 * b.1; let p2 := a.1 * b.2; let p3 := a.2 * b.1; let p4 := a.2 * b.2
 (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))
def zim (a : Iv) : ℤ := max (a.1 * a.1) (a.2 * a.2)
def zb1 (b : Box) : ℤ := zim b.1 + zim b.2
def zhb (A B : ℤ) : Iv × Iv :=
 let qt2 := QT * QT
 let da := qt2 + A * A
 let db := qt2 + B * B
 let caLo := zcy ((qt2 - A * A) * zby) da
 let caHi := zdr ((qt2 - A * A) * zby) da
 let cbLo := zcy ((qt2 - B * B) * zby) db
 let cbHi := zdr ((qt2 - B * B) * zby) db
 let cLo := min caLo cbLo
 let cHi := if A ≤ 0 && 0 ≤ B then zby else max caHi cbHi
 let sLo := zcy (2 * A * QT * zby) da
 let sHi := zdr (2 * B * QT * zby) db
 ((cLo, cHi), (sLo, sHi))
def zdl (w cc sc : ℤ) (cIv sIv : Iv) : Iv :=
 let lin := zh8 (zfe cc cIv) (zfe sc sIv)
 let num := ivMul (zfe w lin) (zin, zio)
 (zcy (num.1 * zbk) zff, zdr (num.2 * zbk) zff)
def zcp (w fn : ℤ) : Iv :=
 let val := w * fn * zbk
 (zcy val zfg, zdr val zfg)
def upIv (w : ℤ) : Iv :=
 let val := w * zbk
 (zcy val DW, zdr val DW)
def zhs (w : ℤ) : Iv :=
 let val := -w * zbk
 (zcy val DW, zdr val DW)
structure Cal1 where
 idx : Nat
 k0 : Nat
 k1 : Nat
 k2 : Nat
 k3 : Nat
 k4 : Nat
 df : Nat
 nu : Nat
structure Cal2 where
 idx : Nat
 k0 : Nat
 k1 : Nat
 k2 : Nat
 k3 : Nat
 k4 : Nat
 k5 : Nat
 df : Nat
 ru : Nat
 lw : Nat
def zar (c : Cal1) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
 let s0 : ℤ := (c.k0 : ℤ) * STEP; let s1 : ℤ := (c.k1 : ℤ) * STEP
 let s2 : ℤ := (c.k2 : ℤ) * STEP; let s3 : ℤ := (c.k3 : ℤ) * STEP
 let s4 : ℤ := (c.k4 : ℤ) * STEP
 let rem : ℤ := zdj - (s0 + s1 + s2 + s3 + s4)
 let w0 := if c.idx == 0 then rem else s0
 let w1 := if c.idx == 1 then rem else s1
 let w2 := if c.idx == 2 then rem else s2
 let w3 := if c.idx == 3 then rem else s3
 let w4 := if c.idx == 4 then rem else s4
 (w0, w1, w2, w3, w4, (c.df : ℤ) * STEP, (c.nu : ℤ) * STEP)
def za2 (c : Cal2) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
 let s0 : ℤ := (c.k0 : ℤ) * STEP; let s1 : ℤ := (c.k1 : ℤ) * STEP
 let s2 : ℤ := (c.k2 : ℤ) * STEP; let s3 : ℤ := (c.k3 : ℤ) * STEP
 let s4 : ℤ := (c.k4 : ℤ) * STEP; let s5 : ℤ := (c.k5 : ℤ) * STEP
 let rem : ℤ := zdj - (s0 + s1 + s2 + s3 + s4 + s5)
 let w0 := if c.idx == 0 then rem else s0
 let w1 := if c.idx == 1 then rem else s1
 let w2 := if c.idx == 2 then rem else s2
 let w3 := if c.idx == 3 then rem else s3
 let w4 := if c.idx == 4 then rem else s4
 let w5 := if c.idx == 5 then rem else s5
 (w0, w1, w2, w3, w4, w5, (c.df : ℤ) * STEP, (c.ru : ℤ) * STEP, (c.lw : ℤ) * STEP)
def zf8 (c : Cal1) : Bool :=
 let (w0, w1, w2, w3, w4, df, nu) := zar c
 c.idx < 5 && 0 ≤ w0 && 0 ≤ w1 && 0 ≤ w2 && 0 ≤ w3 && 0 ≤ w4 &&
 w0 + w1 + w2 + w3 + w4 == zdj &&
 0 ≤ df && df ≤ w0 + w1 && 0 ≤ nu && nu ≤ w4
def zf7 (c : Cal2) : Bool :=
 let (w0, w1, w2, w3, w4, w5, df, ru, lw) := za2 c
 c.idx < 6 && 0 ≤ w0 && 0 ≤ w1 && 0 ≤ w2 && 0 ≤ w3 && 0 ≤ w4 && 0 ≤ w5 &&
 w0 + w1 + w2 + w3 + w4 + w5 == zdj &&
 0 ≤ df && df ≤ w0 + w1 && 0 ≤ ru && ru ≤ w4 && 0 ≤ lw && lw ≤ w5
def zhu (A B : ℤ) (c : Cal1) : List Box :=
 let (w0, w1, w2, w3, w4, df, nu) := zar c
 let (cIv, sIv) := zhb A B
 [
  ((0, 0), zhs df),
  (zcp w2 (-zbp), zcp w2 (-zdy)),
  (zcp w3 (-zbp), zcp w3 (-zci)),
  (zdl w4 (-2 * C0Z) 0 cIv sIv, zdl w4 0 (-2 * C0Z) cIv sIv),
  (zcp w1 (-zbp), zcp w1 zci),
  (zcp w0 (-zbp), zcp w0 zdy),
  ((0, 0), zh8 (upIv w2) (upIv w3)),
  (zdl nu C0Z (-P0Z) cIv sIv, zdl nu P0Z C0Z cIv sIv),
  (zdl (w4 - nu) C0Z (-P0Z) cIv sIv, zdl (w4 - nu) P0Z C0Z cIv sIv),
  (zcp w1 zbp, zcp w1 zdy),
  (zcp w0 zbp, zcp w0 zci),
  (zcp w2 zbp, zcp w2 (-zci)),
  (zcp w3 zbp, zcp w3 (-zdy)),
  (zdl w4 C0Z P0Z cIv sIv, zdl w4 (-P0Z) C0Z cIv sIv),
  ((0, 0), zhs (w0 + w1 - df))
 ]
def zht (AR BR AL BL : ℤ) (c : Cal2) : List Box :=
 let (w0, w1, w2, w3, w4, w5, df, ru, lw) := za2 c
 let (cr, sr) := zhb AR BR
 let (cl, sl) := zhb AL BL
 [
  ((0, 0), zhs df),
  (zdl w5 (-C0Z) (-P0Z) cl sl, zdl w5 (-P0Z) C0Z cl sl),
  (zcp w2 (-zbp), zcp w2 (-zdy)),
  (zcp w3 (-zbp), zcp w3 (-zci)),
  (zdl w4 (-2 * C0Z) 0 cr sr, zdl w4 0 (-2 * C0Z) cr sr),
  (zcp w1 (-zbp), zcp w1 zci),
  (zcp w0 (-zbp), zcp w0 zdy),
  (zdl lw (-C0Z) P0Z cl sl, zdl lw P0Z C0Z cl sl),
  (zdl (w5 - lw) (-C0Z) P0Z cl sl, zdl (w5 - lw) P0Z C0Z cl sl),
  ((0, 0), zh8 (upIv w2) (upIv w3)),
  (zdl ru C0Z (-P0Z) cr sr, zdl ru P0Z C0Z cr sr),
  (zdl (w4 - ru) C0Z (-P0Z) cr sr, zdl (w4 - ru) P0Z C0Z cr sr),
  (zcp w1 zbp, zcp w1 zdy),
  (zcp w0 zbp, zcp w0 zci),
  (zdl w5 (2 * C0Z) 0 cl sl, zdl w5 0 (-2 * C0Z) cl sl),
  (zcp w2 zbp, zcp w2 (-zci)),
  (zcp w3 zbp, zcp w3 (-zdy)),
  (zdl w4 C0Z P0Z cr sr, zdl w4 (-P0Z) C0Z cr sr),
  ((0, 0), zhs (w0 + w1 - df))
 ]
def zav (at_ : List Box) (lo hi : Nat) (skip : Nat → Nat → Bool) : Bool :=
 let rec loopL (l : Nat) (fuelL : Nat) : Bool :=
  match fuelL with
  | 0 => true
  | fuelL' + 1 =>
   let rec loopR (r : Nat) (acc : Box) (fuelR : Nat) : Bool :=
    match fuelR with
    | 0 => true
    | fuelR' + 1 =>
     let acc' := zeo acc (at_.getD r ((0, 0), (0, 0)))
     if !skip l r && !(zb1 acc' < zfy) then false
     else loopR (r + 1) acc' fuelR'
   if loopR l ((0, 0), (0, 0)) (hi + 1 - l) then loopL (l + 1) fuelL' else false
 loopL lo (hi + 1 - lo)
def zfr (at_ : List Box) (lo hi : Nat) : Box :=
 let rec go (i : Nat) (acc : Box) (fuel : Nat) : Box :=
  match fuel with
  | 0 => acc
  | fuel' + 1 => go (i + 1) (zeo acc (at_.getD i ((0, 0), (0, 0)))) fuel'
 go lo ((0, 0), (0, 0)) (hi + 1 - lo)
def zcb (at_ : List Box) (lo hi last : Nat) (skip : Nat → Bool) : Bool :=
 let base := zfr at_ (hi + 1) last
 let rec go (l : Nat) (acc : Box) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
   let acc' := zeo acc (at_.getD l ((0, 0), (0, 0)))
   if !skip l && !(zb1 acc' < zfy) then false
   else go (l - 1) acc' fuel'
 go hi base (hi + 1 - lo)
def zhy (A B : ℤ) (c : Cal1) (constr : List (Nat × Nat)) : Bool :=
 if !zf8 c then false
 else
  let at_ := zhu A B c
  let skip1 (l r : Nat) : Bool := constr.any fun (p, q) => !(l ≤ p && p ≤ r) && (l ≤ q && q ≤ r)
  let skip2 (l : Nat) : Bool := constr.any fun (p, q) => l ≤ p && q < l
  let skip3 (l r : Nat) : Bool := constr.any fun (p, q) => (l ≤ p && p ≤ r) && !(l ≤ q && q ≤ r)
  zav at_ 1 4 skip1 &&
  zcb at_ 1 8 14 skip2 &&
  zav at_ 8 13 skip3
def zgr (AR BR AL BL : ℤ) (c : Cal2) : Bool :=
 if !zf7 c then false
 else
  let at_ := zht AR BR AL BL c
  zav at_ 1 7 (fun _ _ => false) &&
  zcb at_ 8 11 18 (fun _ => false) &&
  zav at_ 11 17 (fun _ _ => false)
inductive CalTree1
 | L (c : Cal1)
 | S (p q : Nat) (l r : CalTree1)
inductive BinTree1
 | L (t : CalTree1)
 | B (l r : BinTree1)
inductive QuadTree2
 | K
 | L (c : Cal2)
 | Q (q00 q01 q10 q11 : QuadTree2)
def zfs (A B : ℤ) (constr : List (Nat × Nat)) : CalTree1 → Bool
 | .L c => zhy A B c constr
 | .S p q l r => p < 15 && q < 15 && zfs A B ((p, q) :: constr) l && zfs A B ((q, p) :: constr) r
def zay (A B : ℤ) : BinTree1 → Bool
 | .L t => zfs A B [] t
 | .B l r =>
  let M := (A + B) / 2
  2 * M == A + B && zay A M l && zay M B r
def zw (AR BR AL BL : ℤ) : QuadTree2 → Bool
 | .K => BL ≤ AR
 | .L c => zgr AR BR AL BL c
 | .Q q00 q01 q10 q11 =>
  let MR := (AR + BR) / 2
  let ML := (AL + BL) / 2
  2 * MR == AR + BR && 2 * ML == AL + BL &&
  zw AR MR AL ML q00 &&
  zw AR MR ML BL q01 &&
  zw MR BR AL ML q10 &&
  zw MR BR ML BL q11
private abbrev l1 (a b c d e f g h : Nat) : BinTree1 := .L (.L ⟨a,b,c,d,e,f,g,h⟩)
private abbrev s8 (a b c d e f g : Nat) : BinTree1 := .L (.S 8 13 (.L ⟨4,a,b,0,0,0,c,d⟩) (.L ⟨4,e,0,0,0,0,f,g⟩))
private abbrev u1 (a b c d e : Nat) : QuadTree2 := .L ⟨1,a,0,b,0,c,d,e,c,0⟩
private abbrev u4 (a b c d e f : Nat) : QuadTree2 := .L ⟨4,a,b,0,0,0,c,d,e,f⟩
private abbrev u2 (a b c d e f g h i j : Nat) : QuadTree2 := .L ⟨a,b,c,d,e,f,g,h,i,j⟩
private lemma qB {A B M : ℤ} {l r : BinTree1} (hl : zay A M l = true) (hr : zay M B r = true)
  (hM : (A + B) / 2 = M := by decide) (h2 : 2 * M = A + B := by decide) :
  zay A B (.B l r) = true := by simp [zay, hM, h2, hl, hr]
private lemma qK {AR BR AL BL : ℤ} (h : BL ≤ AR := by decide) :
  zw AR BR AL BL .K = true := by simp [zw, h]
private lemma qQ {AR BR AL BL MR ML : ℤ} {a b c d : QuadTree2}
  (ha : zw AR MR AL ML a = true) (hb : zw AR MR ML BL b = true)
  (hc : zw MR BR AL ML c = true) (hd : zw MR BR ML BL d = true)
  (hMR : (AR + BR) / 2 = MR := by decide) (hML : (AL + BL) / 2 = ML := by decide)
  (h2R : 2 * MR = AR + BR := by decide) (h2L : 2 * ML = AL + BL := by decide) :
  zw AR BR AL BL (.Q a b c d) = true := by
 simp [zw, hMR, hML, h2R, h2L, ha, hb, hc, hd]
def bt1_0 : BinTree1 := (.B (.B (l1 0 0 29795 0 854 23466 46548 23466) (.B (l1 0 0 29836 0 861 23364 46233 23364) (l1 0 0 30095 0 1400 22999 45707 22999))) (.B (.B (l1 0 0 30051 0 1224 23038 45444 23038) (l1 0 0 30120 0 1355 22921 45061 22921)) (.B (l1 0 0 30143 0 1391 22873 44703 22873) (l1 0 0 30062 0 1178 22983 44420 22983))))
lemma bt1_0_ok : zay (-100864000) 0 bt1_0 = true := by decide
def bt1_1 : BinTree1 := (.B (.B (l1 0 0 31447 0 0 25549 43508 25549) (l1 0 0 28392 0 0 32037 41517 26523)) (.B (.B (l1 4 40018 19136 0 0 0 39908 24875) (l1 4 38077 18468 0 0 0 38793 25572)) (.B (.B (l1 4 36922 19409 0 0 0 38368 26105) (l1 4 35640 20428 0 0 0 37909 26784)) (.B (l1 4 34634 21230 0 0 0 37539 27279) (l1 4 35378 20707 0 0 0 37753 26622)))))
lemma bt1_1_ok : zay 0 50432000 bt1_1 = true := by decide
def bt1_2 : BinTree1 := (.B (.B (l1 4 35856 20392 0 0 0 37873 26141) (l1 4 36571 19909 0 0 0 38065 25504)) (.B (l1 4 37407 19348 0 0 0 38289 24787) (.B (l1 4 37832 19073 0 0 0 38393 24389) (l1 4 38257 18795 0 0 0 38502 24026))))
lemma bt1_2_ok : zay 50432000 63040000 bt1_2 = true := by decide
def bt1_3 : BinTree1 := (.B (.B (.B (l1 4 38700 18508 0 0 0 38613 23651) (.B (l1 4 39076 18259 0 0 0 38711 23343) (l1 4 39218 18174 0 0 0 38742 23208))) (.B (.L (.S 8 13 (.L ⟨0,0,17224,0,0,40505,38501,13221⟩) (.L ⟨4,39730,0,0,0,0,34789,20937⟩))) (.L (.S 8 13 (.L ⟨0,0,17805,0,0,40682,38242,13686⟩) (.L ⟨4,40006,0,0,0,0,34842,20669⟩))))) (.B (.B (.L (.S 8 13 (.L ⟨0,0,18383,0,0,40862,37981,14149⟩) (.L ⟨4,40378,0,0,0,0,34937,20340⟩))) (s8 40171 18957 37720 14610 40725 35019 20029)) (.B (s8 39417 19529 37458 15069 41280 35192 19584) (.B (s8 38985 19853 37307 15327 41346 35179 19470) (s8 38608 20137 37175 15556 41862 35368 19096)))))
lemma bt1_3_ok : zay 63040000 75648000 bt1_3 = true := by decide
def bt1_4 : BinTree1 := (.B (.B (.B (s8 38236 20417 37044 15782 41895 35346 19031) (s8 37863 20698 36912 16010 42196 35440 18794)) (.B (s8 37489 20978 36780 16237 42519 35543 18544) (s8 37116 21257 36648 16463 42765 35613 18343))) (.B (.B (s8 36743 21536 36515 16690 42843 35609 18250) (s8 36371 21814 36382 16916 43214 35731 17970)) (.B (s8 35998 22091 36249 17142 43213 35694 17927) (s8 35625 22368 36115 17368 43629 35833 17620))))
lemma bt1_4_ok : zay 75648000 81952000 bt1_4 = true := by decide
def bt1_5 : BinTree1 := (.B (.B (s8 35253 22644 35981 17593 43842 35886 17442) (s8 34880 22920 35847 17819 43963 35900 17322)) (.B (s8 34510 23194 35713 18043 44387 36041 17011) (.B (s8 34307 23343 35639 18164 44377 36015 16980) (s8 34122 23480 35572 18276 44819 36181 16680))))
lemma bt1_5_ok : zay 81952000 85104000 bt1_5 = true := by decide
def bt1_6 : BinTree1 := (.B (.B (.B (s8 33936 23616 35505 18388 44806 36157 16667) (s8 33751 23752 35437 18500 44954 36200 16552)) (.B (s8 33566 23888 35370 18612 44948 36178 16535) (s8 33381 24024 35302 18724 44934 36153 16522))) (.B (.B (s8 33195 24160 35235 18836 45409 36332 16202) (s8 33010 24295 35167 18948 45403 36310 16184)) (.B (s8 32823 24433 35098 19061 45389 36285 16172) (s8 32640 24567 35031 19172 45873 36466 15846))))
lemma bt1_6_ok : zay 85104000 88256000 bt1_6 = true := by decide
def bt1_7 : BinTree1 := (.B (.B (.B (s8 32456 24701 34964 19283 45860 36442 15834) (s8 32270 24836 34895 19395 45849 36418 15820)) (.B (s8 32085 24971 34827 19506 45862 36404 15790) (s8 31900 25106 34759 19618 46346 36583 15466))) (.B (.B (s8 32047 24999 34816 19567 46335 36560 15452) (s8 32089 24969 34833 19567 46322 36535 15439)) (.B (s8 32448 24708 34970 19411 46811 36715 15112) (s8 32524 24653 34999 19394 46945 36750 15008))))
lemma bt1_7_ok : zay 88256000 91408000 bt1_7 = true := by decide
def bt1_8 : BinTree1 := (.B (.B (s8 32941 24353 35155 19209 46931 36725 14996) (s8 33216 24156 35257 19094 46952 36714 14962)) (.B (.B (s8 33172 24187 35242 19126 46946 36700 14948) (s8 33254 24129 35273 19095 46939 36688 14942)) (.B (s8 33562 23908 35385 18953 47395 36862 14648) (s8 33524 23936 35372 18982 47388 36850 14642))))
lemma bt1_8_ok : zay 91408000 92984000 bt1_8 = true := by decide
def bt1_9 : BinTree1 := (.B (.B (.B (s8 33474 23972 35355 19017 47381 36837 14635) (s8 33865 23693 35496 18833 47409 36839 14607)) (.B (s8 33788 23749 35468 18882 47402 36826 14601) (s8 33818 23728 35480 18877 47395 36814 14595))) (.B (.B (s8 33692 23818 35435 18950 47406 36808 14578) (s8 33566 23908 35391 19023 47888 36992 14269)) (.B (s8 33440 23999 35346 19096 47881 36980 14263) (s8 33312 24090 35300 19170 47874 36967 14257))))
lemma bt1_9_ok : zay 92984000 94560000 bt1_9 = true := by decide
def bt1_10 : BinTree1 := (.B (.B (.B (s8 33186 24181 35256 19243 47869 36956 14250) (s8 33060 24271 35211 19316 47862 36943 14243)) (.B (s8 32934 24361 35165 19390 47855 36930 14237) (s8 32807 24452 35120 19463 47875 36928 14215))) (.B (.B (s8 32681 24542 35075 19536 48373 37118 13897) (s8 32554 24633 35030 19609 48366 37105 13891)) (.B (s8 32428 24724 34984 19682 48360 37093 13885) (s8 32301 24814 34939 19755 48355 37081 13877))))
lemma bt1_10_ok : zay 94560000 96136000 bt1_10 = true := by decide
def bt1_11 : BinTree1 := (.B (.B (.B (s8 32175 24905 34893 19828 48348 37068 13871) (s8 32048 24995 34847 19902 48341 37056 13865)) (.B (s8 31921 25086 34802 19975 48339 37045 13856) (s8 31794 25177 34756 20048 48837 37233 13539))) (.B (.B (s8 31668 25267 34710 20121 48830 37220 13533) (s8 31541 25358 34664 20194 48823 37208 13527)) (.B (s8 31413 25449 34617 20268 48825 37198 13516) (s8 31286 25539 34571 20341 48819 37186 13509))))
lemma bt1_11_ok : zay 96136000 97712000 bt1_11 = true := by decide
def bt1_12 : BinTree1 := (.B (.B (.B (s8 31159 25630 34525 20414 48940 37224 13424) (s8 31032 25721 34478 20488 48934 37212 13418)) (.B (s8 30904 25812 34432 20561 48927 37199 13412) (s8 30777 25902 34385 20634 49424 37385 13097))) (.B (.B (s8 30650 25993 34339 20707 49417 37373 13091) (s8 30522 26084 34292 20781 49411 37360 13085)) (.B (s8 30394 26175 34245 20854 49413 37351 13073) (s8 30267 26266 34198 20928 49406 37338 13067))))
lemma bt1_12_ok : zay 97712000 99288000 bt1_12 = true := by decide
def bt1_13 : BinTree1 := (.B (.B (.B (s8 30139 26357 34151 21001 49400 37326 13061) (s8 30012 26448 34104 21074 49877 37503 12759)) (.B (s8 29884 26539 34056 21148 49871 37490 12753) (s8 29756 26630 34009 21221 49864 37478 12747))) (.B (.B (s8 29810 26617 34041 21217 49860 37466 12739) (s8 30110 26464 34180 21108 49853 37454 12733)) (.B (s8 30025 26531 34151 21164 49847 37441 12727) (.L (.S 8 12 (.L ⟨0,0,26325,0,16462,26968,34329,4551⟩) (.L ⟨0,0,0,0,12,49970,37565,12496⟩))))))
lemma bt1_13_ok : zay 99288000 100864000 bt1_13 = true := by decide
def qt2_0 : QuadTree2 := (.Q (u1 27704 889 22238 21186 27540) (.Q (u1 5105 739 44755 4672 14507) (u1 5073 740 44761 4643 14524) (u1 15228 1112 34994 9937 20553) (u1 7432 1041 42490 5379 15683)) .K (.Q (u2 0 0 27983 0 1481 20412 21867 28782 20412 0) (u1 18774 1630 31390 11722 22463) .K (u2 0 0 28118 0 1484 20246 21739 28945 20246 0)))
lemma qt2_0_ok : zw (-100864000) (-75648000) (-100864000) (-75648000) qt2_0 = true := by decide
def qt2_1 : QuadTree2 := (.Q (.Q (u1 5184 1035 44505 4500 14528) (u1 5155 1040 44507 4473 14545) (u1 6770 1329 42963 4857 15185) (u1 6739 1333 42965 4827 15203)) (.Q (u1 5124 1040 44511 4449 14561) (u1 5238 1331 44256 4315 14562) (u1 6707 1335 42968 4800 15221) (u1 6830 1634 42704 4661 15231)) (.Q (u1 13858 1636 36193 8308 19462) (u1 9446 1638 40376 5767 16627) (u1 21319 1931 28750 13241 23836) (u1 18027 2005 32056 10511 21880)) (.Q (u1 8336 1638 41389 5193 15926) (u1 8460 1928 41130 5055 15947) (u1 14379 2013 35583 8065 19583) (u1 11817 2224 37937 6392 17855)))
lemma qt2_1_ok : zw (-100864000) (-75648000) (-75648000) (-50432000) qt2_1 = true := by decide
def qt2_2 : QuadTree2 := (.Q (.Q (u2 0 0 28260 0 2079 19507 21511 29355 19507 0) (u1 23116 2087 26885 14391 24830) .K (u1 28420 2088 21356 19384 27852)) (.Q (u1 19360 2087 30756 11144 22602) (u1 18155 2462 31823 9917 21784) (u1 24411 2088 25555 15310 25589) (u1 21122 2509 28901 11912 23506)) .K (.Q (u1 28369 2089 21429 19051 27859) (u1 25337 2647 24520 15371 25971) .K (u2 0 0 28578 0 2566 18536 21154 30043 18536 0)))
lemma qt2_2_ok : zw (-75648000) (-50432000) (-75648000) (-50432000) qt2_2 = true := by decide
def qt2_3 : QuadTree2 := (.Q (.Q (u1 5222 1353 44237 4287 14576) (u1 5181 1337 44257 4272 14591) (u1 6799 1634 42708 4638 15248) (u1 6768 1635 42710 4616 15264)) (.Q (u1 5152 1337 44260 4253 14605) (u1 5121 1335 44264 4237 14620) (u1 6737 1635 42712 4596 15280) (u1 6705 1635 42715 4577 15296)) (.Q (u1 8427 1929 41133 5030 15965) (u1 8393 1928 41137 5006 15983) (u1 10091 2221 39533 5469 16725) (u1 10053 2217 39540 5445 16745)) (.Q (u1 8359 1927 41141 4984 16001) (u1 8326 1927 41143 4963 16018) (u1 10020 2220 39540 5419 16765) (u1 9984 2220 39542 5396 16785)))
lemma qt2_3_ok : zw (-100864000) (-75648000) (-50432000) (-25216000) qt2_3 = true := by decide
def qt2_4 : QuadTree2 := (.Q (.Q (u1 5091 1333 44267 4221 14634) (u1 5061 1330 44270 4207 14647) (u1 6673 1632 42719 4560 15311) (u1 6641 1629 42723 4544 15326)) (.Q (u1 5029 1324 44276 4195 14661) (u1 5053 1398 44197 4161 14672) (u1 6606 1621 42730 4532 15341) (u1 6588 1610 42723 4529 15360)) (.Q (u1 8291 1924 41147 4944 16035) (u1 8257 1921 41151 4927 16052) (u1 9949 2220 39544 5374 16804) (u1 9914 2219 39545 5354 16823)) (.Q (u1 8300 2057 41029 4860 16067) (u1 8200 1897 41153 4913 16089) (u1 9879 2219 39545 5336 16841) (u1 9835 2158 39576 5353 16863)))
lemma qt2_4_ok : zw (-100864000) (-75648000) (-25216000) 0 qt2_4 = true := by decide
def qt2_5 : QuadTree2 := (.Q (.Q (u1 15645 2438 34240 8263 20190) (u1 14050 2496 35725 7234 19146) (u1 20018 2623 29987 10858 22851) (u1 18958 2772 30956 9949 22176)) (.Q (u1 12639 2624 36998 6326 18179) (u1 11659 2486 37941 5887 17592) (u1 17451 2755 32396 8929 21230) (u1 16192 2762 33581 8104 20424)) (.Q (u1 22773 2624 27191 12974 24461) (u1 20706 2982 29269 10809 23088) (u1 26243 2561 23597 16085 26552) (u1 24069 3080 25789 13447 25102)) (.Q (u1 20652 3140 29248 10596 23090) (u1 20586 3102 29265 10573 23144) (u1 22475 2938 27453 12122 24194) (u1 21297 3195 28617 10833 23404)))
lemma qt2_5_ok : zw (-75648000) (-50432000) (-50432000) (-25216000) qt2_5 = true := by decide
def qt2_6 : QuadTree2 := (.Q (.Q (u1 11677 2583 37857 5825 17617) (u1 11619 2552 37887 5813 17636) (u1 15488 2744 34227 7677 20001) (u1 15040 2775 34612 7377 19733)) (.Q (u1 11566 2520 37914 5806 17656) (u1 11533 2486 37921 5812 17679) (u1 14583 2585 35066 7250 19535) (u1 14588 2855 34944 7046 19474)) (.Q (u1 19507 2965 30310 9921 22525) (u1 19169 3113 30564 9550 22313) (u1 20897 3042 29006 10640 23270) (u1 20893 3041 28951 10635 23355)) (.Q (u1 18745 3064 30941 9301 22097) (u1 18585 3022 31056 9229 22056) (u1 20876 3019 28912 10641 23427) (u1 20846 2977 28887 10659 23488)))
lemma qt2_6_ok : zw (-75648000) (-50432000) (-25216000) 0 qt2_6 = true := by decide
def qt2_7 : QuadTree2 := (.Q (.Q (u1 28806 2832 20892 18259 27957) (u1 26672 3034 23100 15792 26664) .K (u1 28832 2965 20868 17907 27954)) (.Q (u1 25110 3000 24725 14262 25770) (u1 23929 3396 25881 12737 24952) (u1 27347 2973 22409 16299 27119) (u1 26058 3227 23708 14721 26292)) .K (.Q (u2 0 0 29062 0 3113 17769 20621 30596 17769 0) (u1 27810 3273 21896 16246 27319) .K (u2 0 0 28964 0 3056 17482 20763 30835 17482 0)))
lemma qt2_7_ok : zw (-50432000) (-25216000) (-50432000) (-25216000) qt2_7 = true := by decide
def qt2_8 : QuadTree2 := (.Q (.Q (u1 23156 3347 26658 12070 24541) (u1 22413 3294 27405 11453 24138) (u1 25333 3198 24429 14028 25926) (u1 24656 3155 25102 13416 25583)) (.Q (u1 22161 3237 27620 11288 24061) (u1 21883 3360 27845 10924 23889) (u1 24310 3016 25425 13225 25484) (u1 24152 3358 25486 12740 25329)) (.Q (u1 26869 3237 22856 15294 26818) (u1 26353 3074 23366 14928 26637) (u1 28193 3192 21515 16502 27600) (u1 27711 3279 21957 15900 27367)) (.Q (u1 26039 3395 23598 14294 26405) (u1 25866 3213 23730 14307 26442) (u1 27353 3381 22260 15424 27187) (u1 27214 3351 22335 15314 27198)))
lemma qt2_8_ok : zw (-50432000) (-25216000) (-25216000) 0 qt2_8 = true := by decide
def qt2_9 : QuadTree2 := (.Q (.Q (u2 0 0 29099 0 3174 17285 20627 30991 17285 0) (u1 28619 3243 21068 16688 27875) .K (u1 29329 3431 20367 17068 28172)) (.Q (u1 28313 3217 21326 16382 27784) (u1 28137 3285 21427 16132 27738) (u1 29024 3214 20646 16945 28149) (u1 28828 3291 20768 16659 28091)) .K (.Q (u2 0 0 29450 0 3075 17338 20302 31066 17338 0) (u1 29300 3091 20377 17161 28389) .K (u1 29587 3083 20174 17273 28495)))
lemma qt2_9_ok : zw (-25216000) 0 (-25216000) 0 qt2_9 = true := by decide
def qt2_10 : QuadTree2 := (.Q (.Q (u1 4926 1331 44222 4275 14610) (u1 4784 1344 44197 4376 14511) (u1 6493 1471 42818 4599 15367) (u1 6348 1489 42785 4704 15264)) (u1 6075 1472 42732 4983 15075) (.Q (u1 8206 1916 41109 4905 16110) (u1 8156 2022 40989 4949 16043) (u1 9841 2182 39528 5341 16886) (u1 9812 2179 39507 5352 16895)) (.Q (u1 7971 2029 40983 5061 15927) (u1 7764 2021 40990 5188 15803) (u1 9601 2155 39529 5479 16776) (u1 9386 2147 39535 5610 16648)))
lemma qt2_10_ok : zw (-100864000) (-75648000) 0 25216000 qt2_10 = true := by decide
def qt2_11 : QuadTree2 := (.Q (u1 5753 1678 42543 5188 14791) (u1 5139 1455 42733 5594 14487) (.Q (u1 7503 1942 41063 5348 15672) (u1 7212 1834 41159 5532 15531) (u1 9933 2137 38839 6076 17086) (u1 11201 2099 37465 6915 18077)) (u1 11046 2096 37100 7487 17982))
lemma qt2_11_ok : zw (-100864000) (-75648000) 25216000 50432000 qt2_11 = true := by decide
def qt2_12 : QuadTree2 := (.Q (.Q (u1 11546 2520 37860 5796 17707) (u1 11497 2465 37888 5810 17728) (u1 14791 2917 34685 7120 19640) (u1 15101 2795 34367 7401 19957)) (.Q (u1 12377 2510 36981 6256 18393) (u1 13841 2396 35525 7175 19568) (u1 15414 2775 34014 7612 20249) (u1 16252 2757 33131 8152 20934)) (.Q (u1 18639 2990 30952 9296 22165) (u1 18971 2958 30566 9556 22476) (u1 20836 2968 28836 10664 23550) (u1 20846 2991 28758 10655 23615)) (.Q (u1 19522 3128 29920 9795 22880) (u1 20308 3136 29054 10354 23535) (u1 20836 2983 28705 10663 23687) (u1 21103 3139 28330 10744 23909)))
lemma qt2_12_ok : zw (-75648000) (-50432000) 0 25216000 qt2_12 = true := by decide
def qt2_13 : QuadTree2 := (.Q (.Q (u1 15453 2353 33867 8195 20827) (u1 17319 2461 31887 9325 22215) (u1 17276 2839 32027 8751 21722) (u1 18630 2719 30602 9780 22846)) (u1 18118 2025 30715 10712 22808) (.Q (u1 20608 3127 28681 10592 23844) (u1 20410 2801 28855 10767 23916) (u1 22322 2927 26928 12028 24986) (u1 22984 2882 26113 12685 25595)) (u1 18736 1975 30288 10787 22837))
lemma qt2_13_ok : zw (-75648000) (-50432000) 25216000 50432000 qt2_13 = true := by decide
def qt2_14 : QuadTree2 := (.Q (u1 4605 1582 42612 5952 14091) (u1 3784 0 43122 7514 13789) (u1 9650 1755 37829 7869 17172) (.Q (u1 5152 958 41928 6872 14557) (u2 1 4510 0 0 0 41568 8768 13873 41568 1080) (u1 6764 608 40522 7699 15414) (u2 1 5617 0 6 0 39932 9912 14231 39932 1879)))
lemma qt2_14_ok : zw (-100864000) (-75648000) 50432000 75648000 qt2_14 = true := by decide
def qt2_15 : QuadTree2 := (.Q (u2 1 0 0 5 0 41501 12338 10086 41501 5767) (u2 1 0 0 6024 0 38204 10054 8452 38204 8452) (.Q (u2 1 969 0 0 0 41482 11548 11162 41482 5169) (u2 1 0 0 4 0 40102 13926 9751 40102 7495) (u2 1 1825 0 0 0 39970 12728 11405 39970 6125) (u2 1 0 0 0 0 36191 18898 9667 36191 12684)) (u2 1 3357 0 7149 0 33977 11620 9697 33977 9697))
lemma qt2_15_ok : zw (-100864000) (-75648000) 75648000 100864000 qt2_15 = true := by decide
def qt2_16 : QuadTree2 := (.Q (.Q (u1 13562 1649 34530 9281 19915) (u1 9768 1383 37847 8015 17208) (u1 13942 1578 34265 9358 19979) (u1 11676 903 36219 9127 18322)) (.Q (u1 8788 422 38661 8650 16379) (u2 1 6205 0 7 0 38521 11210 14345 38521 3086) (u1 10654 0 37017 9733 17368) (u2 1 7107 0 0 0 36923 12545 14635 36923 4146)) (u1 15102 331 33298 10990 20109) (.Q (u2 1 11619 0 0 0 35334 11170 17685 35334 1107) (u2 1 7958 0 0 0 34448 15131 14925 34448 6462) (u2 1 12370 0 0 0 33727 12715 17907 33727 2422) (u2 1 8520 0 2 0 26140 26331 15233 26140 17483)))
lemma qt2_16_ok : zw (-75648000) (-50432000) 50432000 75648000 qt2_16 = true := by decide
def qt2_17 : QuadTree2 := (.Q (u2 1 1583 0 0 0 34478 19966 10404 34478 13425) (u2 1 6085 0 7832 0 30533 13268 10986 30533 10986) (u2 1 3623 0 0 0 32140 21440 11109 32140 14132) (.Q (u2 1 5451 0 0 0 30593 21744 11011 30593 12522) (u2 1 7262 0 8022 0 28959 14116 11599 28959 11599) (u2 1 7242 0 0 0 28356 23383 11821 28356 13332) (u2 1 8235 0 8108 0 27716 14920 12214 27716 12214)))
lemma qt2_17_ok : zw (-75648000) (-50432000) 75648000 100864000 qt2_17 = true := by decide
def qt2_18 : QuadTree2 := (.Q (.Q (u1 22107 3335 27538 11149 24131) (u1 22489 3203 27065 11625 24528) (u1 24203 3314 25361 12838 25465) (u1 24621 3160 24836 13397 25909)) (.Q (u1 23026 3165 26403 12156 25018) (u1 23916 3220 25333 12932 25750) (u1 25288 3078 24017 14135 26525) (u1 25948 3303 23169 14581 27040)) (.Q (u1 26026 3416 23450 14273 26574) (u1 26325 3306 23042 14695 26928) (u1 27297 3282 22163 15478 27385) (u1 27714 3090 21620 16123 27863)) (.Q (u1 26894 3114 22331 15482 27523) (u1 26950 3162 22170 15513 27673) (u1 28161 3288 21001 16423 28234) (u1 27171 2996 22058 15682 27742)))
lemma qt2_18_ok : zw (-50432000) (-25216000) 0 25216000 qt2_18 = true := by decide
def qt2_19 : QuadTree2 := (.Q (.Q (u1 24913 3171 24135 13947 26618) (u1 23253 2977 25933 12600 25565) (u1 25162 3254 23972 13874 26592) (u1 23517 2836 25776 12749 25630)) (.Q (u1 21498 2936 27824 11100 24348) (u1 20525 1112 28956 12090 24145) (u1 21776 2958 27647 11082 24344) (u1 20955 1234 28606 12092 24157)) (.Q (u1 25403 3097 23840 14036 26660) (u1 23772 3019 25608 12570 25558) (u1 25640 3089 23702 14048 26666) (u1 24029 2911 25460 12686 25606)) (.Q (u1 22053 2847 27480 11200 24396) (u1 21290 1270 28368 12104 24166) (u1 22319 2710 27332 11336 24453) (u1 21562 1250 28206 12124 24174)))
lemma qt2_19_ok : zw (-50432000) (-25216000) 25216000 50432000 qt2_19 = true := by decide
def qt2_20 : QuadTree2 := (.Q (.Q (u1 28224 3248 21243 16273 27921) (u1 28599 3213 20727 16733 28318) (u1 28981 3082 20523 17048 28390) (u2 1 29407 0 1710 1447 18822 18557 29875 18822 0)) (.Q (u1 28833 3229 20361 16995 28604) (u1 27387 3187 21921 15495 27668) (u1 29023 3313 20257 16905 28571) (u1 27604 3324 21789 15366 27615)) (.Q (u2 1 29821 0 69 2986 17397 20071 31138 17397 0) (u2 1 29550 0 1402 1460 18790 18815 29984 18790 0) (u2 0 0 29645 344 2756 17367 19967 31056 17367 0) (u2 1 29638 0 1606 1497 18755 18499 29889 18755 0)) (.Q (u1 29179 3314 20203 16858 28562) (u1 27776 2808 21766 15836 27808) (u1 29315 3089 20193 17014 28637) (u1 27912 2587 21763 15973 27878)))
lemma qt2_20_ok : zw (-25216000) 0 0 25216000 qt2_20 = true := by decide
def qt2_21 : QuadTree2 := (.Q (.Q (u1 25875 3134 23563 14010 26649) (u1 24274 3075 25309 12522 25538) (u1 26098 3301 23428 13841 26581) (u1 24532 2008 25236 13592 25983)) (.Q (u1 22800 1574 27011 12653 25020) (u1 22945 56 26861 14281 25058) (u1 24096 379 25764 14782 25888) (u2 1 21717 0 0 0 25520 17350 23945 25520 3070)) (.Q (u1 26316 2363 23392 14762 26956) (u1 25460 675 24418 15565 26768) (u1 26545 831 23397 16263 27584) (u2 1 24852 0 0 0 23273 18610 26197 23273 2064)) (.Q (u2 1 23543 0 0 0 24207 18046 25181 24207 2443) (u2 1 19931 0 0 0 24233 20764 22436 24233 6643) (u2 1 21198 0 0 0 23113 21670 23306 23113 6414) (u2 1 17212 0 0 0 23488 24116 20461 23488 10692)))
lemma qt2_21_ok : zw (-25216000) 0 25216000 50432000 qt2_21 = true := by decide
def qt2_22 : QuadTree2 := (.Q (u2 1 18147 0 0 0 30224 13177 21529 30224 618) (.Q (u2 1 13476 0 0 0 31900 14323 18327 31900 3594) (u2 1 9226 0 3 0 25843 26176 15449 25843 17073) (u2 1 13486 0 0 0 27667 20315 18274 27667 9702) (u2 1 9591 0 0 0 25636 26166 15502 25636 16989)) (.Q (u1 20645 8 28856 13144 23604) (u2 1 18157 0 0 0 28850 15015 21390 28850 2638) (u2 1 21336 0 0 0 27846 14058 23832 27846 676) (u2 1 18266 0 0 0 27473 16918 21331 27473 4612)) (.Q (u2 1 13922 0 0 0 26254 22016 18391 26254 11289) (u2 1 9521 0 3 0 25532 26348 15337 25532 17333) (u2 1 14094 0 0 0 26101 22086 18345 26101 11393) (u2 1 10321 0 0 0 25238 26135 15607 25238 16807)))
lemma qt2_22_ok : zw (-50432000) (-25216000) 50432000 75648000 qt2_22 = true := by decide
def qt2_23 : QuadTree2 := (.Q (u2 1 6465 0 0 0 28722 23896 12259 28722 15267) (.Q (u2 1 9126 0 0 0 26011 25172 12697 26011 14205) (u2 1 8896 0 8011 0 26850 15642 12761 26850 12761) (u2 1 11106 0 0 0 23564 27117 13646 23564 15151) (u2 1 9551 0 7918 0 25986 16375 13312 25986 13312)) (u2 1 10668 0 0 0 23562 28030 14215 23562 17200) (.Q (u2 1 13092 0 0 0 21139 29124 14646 21139 16148) (u2 1 10228 0 7839 0 25095 17129 13874 25095 13874) (u2 1 13674 0 0 0 20383 29748 15206 20383 16707) (u2 1 10581 0 7551 0 24601 17787 14362 24601 14362)))
lemma qt2_23_ok : zw (-50432000) (-25216000) 75648000 100864000 qt2_23 = true := by decide
def qt2_24 : QuadTree2 := (.Q (.Q (u2 1 19805 0 0 0 26846 16753 22659 26846 3816) (u2 1 16807 0 0 0 26794 19071 20397 26794 7540) (u2 1 18366 0 0 0 25549 19842 21427 25549 7050) (u2 1 15291 0 0 0 25519 22164 19142 25519 10794)) (.Q (u2 1 14790 0 0 0 25835 21911 18566 25835 10969) (u2 1 10395 0 0 0 25115 26246 15517 25115 16997) (u2 1 12388 0 0 0 25504 24297 17036 25504 14349) (u2 1 10030 0 0 0 25096 26553 15209 25096 17621)) (.Q (u2 1 16640 0 0 0 24170 23319 19950 24170 10589) (u2 1 13475 0 0 0 24177 25631 17638 24177 14353) (u2 1 13973 0 0 0 23376 26680 18021 23376 14588) (u2 1 10909 0 0 0 23277 29049 15767 23277 18288)) (.Q (u2 1 10525 0 0 0 24163 27773 15524 24163 17909) (u2 1 8529 0 0 0 24540 28516 14310 24540 20054) (u2 1 8817 0 0 0 23329 30354 14337 23329 20768) (u2 1 8575 0 0 0 24353 28652 14696 24353 20354)))
lemma qt2_24_ok : zw (-25216000) 0 50432000 75648000 qt2_24 = true := by decide
def qt2_25 : QuadTree2 := (.Q (.Q (u2 1 9141 0 1 0 24580 27777 14035 24580 18523) (u2 1 12357 0 0 0 21353 29730 15103 21353 18096) (u2 1 9995 0 0 0 23533 28621 14628 23533 19111) (u2 1 12081 0 0 0 21599 29488 15399 21599 18391)) (.Q (u2 1 14113 0 0 0 19795 30236 15720 19795 17220) (u2 1 11110 0 7378 0 23890 18513 14897 23890 14897) (u2 1 14248 0 0 0 19561 30421 16137 19561 17636) (u2 1 11701 0 7248 0 23101 19269 15450 23101 15450)) (.Q (u2 1 9705 0 0 0 23795 28361 14947 23795 19428) (u2 1 11790 0 0 0 21862 29234 15704 21862 18696) (u2 1 9399 0 0 0 24076 28088 15277 24076 19757) (u2 1 11484 0 0 0 22143 28967 16021 22143 19011)) (.Q (u2 1 13962 0 0 0 19820 30176 16427 19820 17925) (u2 1 11938 0 6882 0 22745 19916 15921 22745 15921) (u2 1 13659 0 0 0 20098 29918 16728 20098 18225) (u2 1 12471 0 6719 0 22025 20669 16464 22025 16464)))
lemma qt2_25_ok : zw (-25216000) 0 75648000 100864000 qt2_25 = true := by decide
def qt2_26 : QuadTree2 := (.Q (.Q (u2 1 29728 0 2939 50 20014 17360 28678 20014 0) (u2 1 29761 0 1606 1493 18735 18435 29877 18735 0) .K (u2 0 0 29898 1469 1236 18757 18756 29948 18757 0)) (.Q (u1 29441 2689 20213 17331 28776) (u1 28002 1016 21936 17377 28476) (u1 29566 1114 20348 18786 29382) (u2 1 27808 0 0 0 20893 20404 28248 20893 1449)) .K (.Q (u2 1 29231 0 0 0 20627 20686 29334 20029 865) (u2 1 23846 0 0 0 20241 24803 25213 20241 6626) .K (u2 1 25611 0 0 0 24443 24386 25651 18544 5946)))
lemma qt2_26_ok : zw 0 25216000 0 25216000 qt2_26 = true := by decide
def qt2_27 : QuadTree2 := (.Q (.Q (u2 1 26413 0 0 0 22082 19415 27290 22082 1659) (u2 1 22165 0 0 0 22207 22522 24039 22207 6340) (u2 1 23309 0 0 0 20975 23802 24750 20975 6371) (u2 1 18976 0 0 0 21250 26693 21541 21250 10981)) (.Q (u2 1 18275 0 0 0 22266 25395 21100 22266 10720) (u2 1 14668 0 0 0 22291 28051 18417 22291 14844) (u2 1 15254 0 0 0 21113 29714 18675 21113 15302) (u2 1 11660 0 0 0 21112 32366 16026 21112 19387)) (.Q (u2 1 19576 0 0 0 20095 28357 21823 20095 11471) (u2 1 15389 0 0 0 20288 31221 18729 20288 15962) (u2 5 19665 28278 0 0 22976 0 21265 18736 12438) (u2 5 13973 30897 0 0 21659 0 17220 19045 18562)) (.Q (u2 5 11662 34127 0 0 20123 0 15883 20123 20267) (u2 5 9774 33357 0 0 22571 0 14471 20376 22163) (u2 5 11064 31007 0 0 22411 0 14946 18901 21895) (u2 5 11215 28116 0 0 26330 0 14653 18642 21894)))
lemma qt2_27_ok : zw 0 25216000 25216000 50432000 qt2_27 = true := by decide
def qt2_28 : QuadTree2 := (.Q (u4 22492 22053 27672 22395 16997 10554) (u2 5 16573 24862 0 0 26256 0 18162 17217 17010) .K (u2 5 19213 19160 0 0 30893 0 19197 15609 15256))
lemma qt2_28_ok : zw 25216000 37824000 25216000 37824000 qt2_28 = true := by decide
def qt2_29 : QuadTree2 := (.Q (u2 5 12233 26428 0 0 26028 0 15086 17458 21675) (u2 5 12466 23491 0 0 29843 0 14799 17133 21665) (u2 5 13641 21898 0 0 29253 0 15300 15804 21343) (u2 5 13777 19123 0 0 33047 0 14971 15593 21392))
lemma qt2_29_ok : zw 25216000 37824000 37824000 50432000 qt2_29 = true := by decide
def qt2_30 : QuadTree2 := (.Q (.Q (u2 5 17576 18171 0 0 32179 0 17742 14941 17653) (u2 5 15023 19304 0 0 31297 0 15887 14839 20588) .K (u4 16515 16422 33587 16494 14019 19543)) (.Q (u2 5 14230 18762 0 0 32566 0 15227 14905 21455) (u4 14464 17139 34121 15095 14637 21429) (u2 5 15126 16455 0 0 33946 0 15387 13892 21205) (u4 14848 16176 34073 15218 14166 21384)) .K (.Q (u2 5 15532 15479 0 0 34564 0 15513 13398 21144) (u4 15431 15747 34349 15494 13495 21239) .K (u2 5 15721 15621 0 0 34385 0 15684 13129 21213)))
lemma qt2_30_ok : zw 37824000 50432000 37824000 50432000 qt2_30 = true := by decide
def qt2_31 : QuadTree2 := (.Q (u2 1 11333 0 0 0 22248 30556 15966 22248 18741) (u2 1 9155 0 0 0 23698 31822 14261 22166 21347) (u2 1 9348 0 0 0 22846 33340 14298 21240 21918) (u2 5 10204 30110 0 0 28007 0 14276 20743 21357))
lemma qt2_31_ok : zw 0 12608000 50432000 63040000 qt2_31 = true := by decide
def qt2_32 : QuadTree2 := (.Q (u2 1 8698 0 0 0 23346 30305 14678 23346 21085) (u2 1 8454 0 0 0 24381 28600 15058 24381 20677) (u2 5 10370 29903 0 0 29387 0 14575 21184 20951) (u2 1 9001 0 0 0 26749 28615 15233 23608 20827))
lemma qt2_32_ok : zw 0 12608000 63040000 75648000 qt2_32 = true := by decide
def qt2_33 : QuadTree2 := (.Q (u2 5 10409 29552 0 0 26798 0 14317 19758 21921) (u2 5 11479 24990 0 0 31543 0 14335 19010 21339) (u2 5 11387 24960 0 0 30518 0 14339 18431 21901) (u4 12581 20429 32265 14364 17502 21339))
lemma qt2_33_ok : zw 12608000 25216000 50432000 63040000 qt2_33 = true := by decide
def qt2_34 : QuadTree2 := (.Q (u4 12003 22534 30638 14465 19080 20824) (u4 10976 27398 28951 15075 21101 20625) (u4 12995 18969 30849 14566 17713 20866) (.Q (u4 12794 20018 29997 14679 18330 20758) (u4 12321 22289 29143 14980 19330 20634) (u4 13069 19418 30127 14801 17900 20836) (u4 13017 19960 29357 15012 18389 20619)))
lemma qt2_34_ok : zw 12608000 25216000 63040000 75648000 qt2_34 = true := by decide
def qt2_35 : QuadTree2 := (.Q (.Q (u2 1 9076 0 0 0 24377 27802 15618 24377 20097) (u2 1 11161 0 0 0 22445 28686 16350 22445 19339) (u2 1 8735 0 0 0 24700 27500 15973 24700 20450) (u2 1 10819 0 0 0 22768 28390 16692 22768 19679)) (.Q (u2 1 13340 0 0 0 20395 29646 17040 20395 18537) (u2 1 12709 0 6352 0 21663 21333 16941 21663 16941) (u2 1 13002 0 0 0 20713 29360 17366 20713 18862) (u2 1 13075 0 6075 0 21144 22046 17450 21144 17450)) (.Q (u2 1 9953 0 0 0 29152 27572 15946 23134 20415) (u2 1 10457 0 0 0 23114 28078 17049 23114 20034) (u4 12054 24836 27851 15708 20502 20163) (u2 1 11954 0 0 0 27912 28239 16928 21155 19907)) (.Q (u2 1 12645 0 0 0 21054 29057 17706 21054 19201) (u2 1 13315 0 5709 0 20775 22728 17933 20775 17933) (u2 1 12264 0 0 0 21420 28736 18061 21420 19556) (u2 1 13664 0 5423 0 20272 23449 18440 20272 18440)))
lemma qt2_35_ok : zw 0 25216000 75648000 100864000 qt2_35 = true := by decide
def qt2_36 : QuadTree2 := (.Q (u4 12702 20330 33227 14487 16871 21672) (.Q (u4 12689 20552 33022 14423 16836 21800) (u4 13073 18432 32144 14397 16719 21532) (u4 12961 18647 32712 14381 16460 21841) (u4 13605 17657 32613 14561 15905 21568)) (.Q (u2 5 13314 19819 0 0 33272 0 14778 15997 21703) (u4 13433 18187 33185 14609 15869 21724) (u4 13895 17724 33630 14836 15303 21602) (u4 14031 17056 33323 14803 15166 21608)) (.Q (u4 13488 17664 32840 14569 15829 21759) (u4 13804 17535 32784 14702 15546 21657) (u4 13612 17690 32839 14730 15639 21816) (u4 13856 17609 32794 14826 15393 21769)))
lemma qt2_36_ok : zw 25216000 37824000 50432000 63040000 qt2_36 = true := by decide
def qt2_37 : QuadTree2 := (.Q (.Q (u4 13443 18157 31839 14591 16550 21298) (u4 13316 18768 31034 14760 17093 21130) (u4 13559 18143 31916 14727 16312 21403) (u4 13506 18651 31193 14907 16751 21226)) (.Q (u4 13266 19289 30291 14955 17553 20934) (u4 13069 20025 29366 15157 18249 20742) (u4 13447 19182 30440 15104 17225 21034) (u4 13345 19785 29617 15316 17787 20830)) (.Q (u4 13695 18103 32017 14864 16044 21504) (u4 13724 18498 31384 15055 16367 21315) (u4 13918 17948 32216 15008 15650 21589) (u4 13880 18430 31509 15194 16070 21414)) (.Q (u4 13617 19090 30580 15250 16910 21133) (u4 13482 19733 29723 15465 17520 20938) (u4 13694 19124 30620 15389 16727 21247) (u4 13751 19506 29972 15616 17061 21023)))
lemma qt2_37_ok : zw 25216000 37824000 63040000 75648000 qt2_37 = true := by decide
def qt2_38 : QuadTree2 := (.Q (.Q (u4 14438 16610 33703 15008 14662 21500) (u4 14229 17007 33369 14978 14895 21633) (u4 14720 16480 33799 15203 14302 21487) (u4 14580 16801 33512 15190 14460 21593)) (.Q (u4 13959 17477 32986 14943 15205 21786) (u4 13765 17871 32646 14938 15443 21906) (u4 14226 17353 33080 15135 14858 21783) (u4 14003 17775 32723 15123 15127 21916)) (.Q (u4 15193 16157 34014 15444 13742 21391) (u4 14914 16616 33644 15394 14043 21556) (u4 15574 15934 34169 15658 13278 21327) (u4 15279 16404 33794 15602 13593 21502)) (.Q (u4 14468 17259 33156 15318 14539 21787) (u4 14278 17641 32825 15313 14770 21908) (u4 14979 16885 33407 15558 13926 21676) (u4 14687 17369 33014 15528 14264 21842)))
lemma qt2_38_ok : zw 37824000 50432000 50432000 63040000 qt2_38 = true := by decide
def qt2_39 : QuadTree2 := (.Q (.Q (u4 14149 17783 32426 15148 15241 21671) (u4 14177 18175 31792 15340 15567 21485) (u4 14345 17665 32600 15282 14880 21755) (u4 14394 18028 31989 15476 15176 21568)) (.Q (u4 14078 18749 30996 15541 16100 21307) (u4 13817 19551 30005 15758 16892 21141) (u4 14122 18827 31005 15675 15959 21424) (u4 14067 19352 30238 15902 16455 21225)) (.Q (u4 14563 17523 32798 15414 14487 21833) (u4 14682 17790 32266 15611 14681 21634) (u4 14490 17758 32676 15530 14509 21966) (u4 14954 17578 32526 15740 14207 21699)) (.Q (u4 14460 18518 31335 15814 15392 21485) (u4 14450 18980 30617 16042 15822 21281) (u4 14883 18102 31762 15947 14699 21525) (u4 14601 18915 30747 16176 15523 21377)))
lemma qt2_39_ok : zw 37824000 50432000 63040000 75648000 qt2_39 = true := by decide
def qt2_40 : QuadTree2 := (.Q (.Q (u4 12832 20834 28375 15383 19034 20533) (u4 13558 20342 28373 15671 18472 20162) (u4 13173 20500 28695 15548 18480 20615) (u4 13473 20589 28245 15817 18526 20307)) (.Q (u4 13647 23412 28605 16227 18608 19972) (u4 13869 25999 28871 16753 18609 19751) (u4 14682 19454 28737 16107 17276 19849) (u4 14815 22373 28993 16644 17366 19639)) (.Q (u4 13212 20577 28698 15698 18355 20743) (u4 13381 20843 28112 15967 18589 20455) (u4 13556 20243 29027 15855 17789 20821) (u4 13282 21104 27974 16121 18662 20608)) (.Q (u4 14598 19703 28609 16249 17329 19990) (u4 15849 18528 29133 16514 16017 19507) (u4 14506 19960 28477 16395 17391 20135) (u4 15768 18779 29007 16651 16066 19643)))
lemma qt2_40_ok : zw 25216000 37824000 75648000 88256000 qt2_40 = true := by decide
def qt2_41 : QuadTree2 := (.Q (.Q (u2 1 13740 0 0 0 27518 29054 17371 19083 19621) (u2 1 13779 0 0 0 24028 29279 17953 19380 19454) (u4 15048 24942 29278 17158 17360 19406) (u2 5 14900 28856 0 0 26946 0 17774 17875 19275)) (u2 1 13911 0 5061 0 19889 24148 18929 19889 18929) (.Q (u4 15940 21622 29395 17051 16170 19299) (u2 5 15932 25048 0 0 29557 0 17619 16485 19119) (u4 17069 17559 29566 16887 14684 19132) (u4 16996 21241 29804 17456 15059 18955)) (.Q (u2 5 15892 28554 0 0 25861 0 18204 16882 18955) (u2 1 15157 0 5575 0 22757 23858 18705 18159 18705) (u2 5 17030 24525 0 0 28547 0 18007 15338 18757) (u2 1 16745 0 6432 0 25366 23566 18499 16037 18499)))
lemma qt2_41_ok : zw 25216000 37824000 88256000 100864000 qt2_41 = true := by decide
def qt2_42 : QuadTree2 := (.Q (.Q (u4 13588 20328 29027 16003 17668 20949) (u4 13413 21053 28082 16276 18400 20724) (u4 13858 20097 29282 16151 17202 21035) (u4 13618 20902 28270 16428 18028 20827)) (.Q (u4 14406 20224 28340 16545 17463 20284) (u4 15679 19036 28877 16792 16125 19783) (u4 14298 20496 28199 16699 17545 20437) (u4 15581 19300 28743 16936 16193 19927)) (.Q (u4 14221 19745 29639 16292 16599 21100) (u4 14001 20516 28649 16571 17393 20895) (u4 14475 19540 29882 16429 16149 21181) (u4 14260 20298 28898 16711 16936 20982)) (.Q (u4 14181 20775 28052 16859 17638 20595) (u4 15474 19573 28603 17086 16273 20075) (u4 14054 21064 27899 17023 17743 20758) (u4 15358 19854 28458 17240 16363 20228)))
lemma qt2_42_ok : zw 37824000 50432000 75648000 88256000 qt2_42 = true := by decide
def qt2_43 : QuadTree2 := (.Q (.Q (u4 16992 17808 29444 17017 14727 19262) (u4 18083 17454 29977 17287 13607 18785) (u4 16907 18063 29318 17151 14779 19395) (u4 18281 16781 29927 17341 13298 18838)) (.Q (u4 18151 20664 30266 17813 13822 18563) (u2 4 18087 23859 7107 0 0 23272 18291 14219 18291) (u4 19380 16548 30490 17590 12170 18339) (u2 4 19407 19529 7750 0 0 22902 18029 12428 18029)) (.Q (u4 16814 18326 29187 17289 14842 19532) (u4 18204 17032 29807 17466 13340 18962) (u4 16712 18597 29051 17432 14915 19673) (u4 18119 17289 29682 17595 13392 19090)) (.Q (u4 19650 15687 30466 17615 11763 18364) (u2 4 20671 15559 8360 0 0 22572 17794 10714 17794) (u4 19585 15929 30354 17728 11790 18476) (u2 4 21132 14495 8476 0 0 22606 17816 10049 17816)))
lemma qt2_43_ok : zw 37824000 50432000 88256000 100864000 qt2_43 = true := by decide
def qt2_44 : QuadTree2 := (.Q (.Q (u2 5 15914 15759 0 0 34202 0 15855 12859 21275) (u4 15631 16209 33934 15802 13158 21448) .K (u4 15964 16040 34061 15993 12744 21397)) (.Q (u4 15376 16639 33581 15766 13438 21605) (u4 15088 17110 33197 15736 13768 21773) (u4 15661 16513 33681 15947 13073 21578) (u4 15452 16897 33352 15931 13313 21714)) .K (.Q (u4 16133 16202 33897 16160 12508 21463) (u4 15768 16738 33475 16113 12912 21671) .K (u4 16255 16410 33704 16319 12326 21545)))
lemma qt2_44_ok : zw 50432000 63040000 50432000 63040000 qt2_44 = true := by decide
def qt2_45 : QuadTree2 := (.Q (.Q (u4 14699 17698 32735 15702 14224 21979) (u4 15180 17427 32737 15862 13798 21769) (u4 15151 17384 32955 15911 13667 21887) (u4 15343 17359 32879 15980 13478 21849)) (.Q (u4 15148 17897 32016 16071 14233 21590) (u4 14927 18625 31068 16303 14968 21436) (u4 15318 17817 32167 16192 13903 21671) (u4 15286 18297 31427 16421 14362 21482)) (.Q (u4 15456 17229 33075 16091 13274 21851) (u4 15243 17627 32731 16099 13540 21986) (u4 15937 16899 33308 16293 12688 21733) (u4 15652 17363 32924 16287 13027 21902)) (.Q (u4 15873 17248 32745 16295 13010 21663) (u4 15730 17865 31880 16527 13630 21502) (u4 16191 16989 33060 16395 12463 21699) (u4 16003 17657 32146 16632 13147 21553)))
lemma qt2_45_ok : zw 50432000 63040000 63040000 75648000 qt2_45 = true := by decide
def qt2_46 : QuadTree2 := (.Q (.Q (u4 16493 16503 33584 16497 12023 21572) (u4 16127 17040 33155 16476 12445 21782) .K (u4 16560 16767 33356 16652 11911 21673)) (.Q (u4 16135 17202 32963 16511 12461 21821) (u4 16616 17027 32787 16702 12166 21515) (u4 16189 17310 32919 16646 12348 21885) (u4 17017 16673 33194 16775 11495 21518)) .K (.Q (u2 5 16858 16798 0 0 33238 0 16831 11547 21663) (u2 5 17079 16742 0 0 33124 0 16874 11321 21603) .K (u4 16975 17011 33081 16992 11387 21734)))
lemma qt2_46_ok : zw 63040000 75648000 63040000 75648000 qt2_46 = true := by decide
def qt2_47 : QuadTree2 := (.Q (.Q (u4 14803 19242 30206 16557 15590 21244) (u4 14479 20135 29108 16848 16534 21074) (u4 15091 19000 30488 16680 15087 21310) (u4 14874 19747 29505 16968 15873 21125)) (.Q (u4 14139 21069 27973 17175 17535 20883) (u4 15232 20143 28307 17400 16466 20387) (u4 14480 20742 28314 17303 16951 20954) (u4 15096 20442 28150 17565 16581 20551)) (.Q (u4 15428 18698 30824 16793 14509 21360) (u4 15132 19539 29758 17091 15409 21199) (u4 15947 18171 31358 16883 13665 21361) (u4 15731 18902 30375 17172 14445 21190)) (.Q (u4 14877 20346 28715 17417 16281 21008) (u4 14948 20751 27986 17737 16710 20722) (u4 15331 19884 29178 17515 15526 21041) (u4 14856 20982 27885 17907 16753 20885)))
lemma qt2_47_ok : zw 50432000 63040000 75648000 88256000 qt2_47 = true := by decide
def qt2_48 : QuadTree2 := (.Q (.Q (u4 16601 18875 28909 17579 14999 19820) (u4 18025 17554 29552 17728 13455 19223) (u4 16479 19162 28762 17732 15095 19972) (u4 17923 17827 29417 17866 13528 19360)) (.Q (u4 19512 16177 30238 17844 11826 18592) (u2 4 21086 14722 8238 0 0 22744 17913 10054 17913) (u4 19432 16431 30117 17965 11872 18712) (u2 4 21032 14955 7993 0 0 22886 18013 10068 18013)) (.Q (u4 16347 19459 28609 17891 15204 20130) (u4 17810 18108 29276 18009 13613 19503) (u4 16203 19766 28448 18056 15328 20294) (u4 17686 18398 29128 18158 13712 19651)) (.Q (u4 19342 16693 29991 18089 11929 18837) (u2 4 20972 15193 7739 0 0 23033 18115 10090 18115) (u4 19244 16963 29860 18219 11996 18966) (u2 4 20904 15438 7475 0 0 23186 18222 10121 18222)))
lemma qt2_48_ok : zw 50432000 63040000 88256000 100864000 qt2_48 = true := by decide
def qt2_49 : QuadTree2 := (.Q (.Q (u4 16410 17723 31832 16963 12900 21365) (u4 16112 18550 30760 17263 13798 21221) (u4 16835 17332 32265 17034 12192 21368) (u4 16629 18035 31292 17325 12951 21208)) (.Q (u4 15806 19404 29663 17597 14739 21060) (u4 15367 20444 28408 17988 15909 20908) (u4 16416 18763 30291 17646 13752 21033) (u4 15771 20049 28821 18073 15220 20946)) (.Q (u4 17461 16703 32916 17067 11190 21305) (u4 17300 17342 31988 17348 11880 21141) (u4 17479 16826 32902 17169 11081 21400) (u4 17828 16839 32529 17374 11021 21097)) (.Q (u4 16856 18346 30738 17705 13016 21037) (u4 16354 19440 29417 18113 14269 20927) (u4 17523 17661 31425 17709 11948 20965) (u4 17117 18623 30200 18100 13054 20842)))
lemma qt2_49_ok : zw 63040000 75648000 75648000 88256000 qt2_49 = true := by decide
def qt2_50 : QuadTree2 := (.Q (.Q (u4 16046 20084 28280 18229 15467 20466) (u4 17551 18699 28974 18314 13824 19806) (u4 15875 20414 28104 18410 15622 20646) (u4 17403 19010 28812 18477 13952 19968)) (.Q (u4 19135 17242 29723 18354 12076 19101) (u2 4 20828 15689 7200 0 0 23345 18332 10162 18332) (u4 19015 17530 29580 18496 12170 19242) (u2 4 20743 15948 6913 0 0 23511 18448 10215 18448)) (.Q (u4 15961 20419 28194 18545 15397 20764) (u4 17240 19334 28642 18648 14097 20139) (u4 16478 19891 28721 18584 14538 20762) (u4 17063 19672 28463 18829 14260 20318)) (.Q (u4 18883 17828 29429 18644 12279 19390) (u2 4 20648 16214 6613 0 0 23685 18569 10280 18569) (u4 18737 18138 29269 18801 12404 19546) (u2 4 20541 16490 6296 0 0 23868 18695 10358 18695)))
lemma qt2_50_ok : zw 63040000 75648000 88256000 100864000 qt2_50 = true := by decide
def qt2_51 : QuadTree2 := (.Q (.Q (u4 17235 17394 32677 17326 11336 21576) (u4 17100 17860 31724 17611 11998 21414) .K (u2 5 17649 17643 0 0 32436 0 17646 11076 21358)) (.Q (u4 17601 17702 31486 17809 11745 21050) (u4 17965 17722 31070 18043 11719 20710) (u4 17254 18376 31170 18009 12145 21268) (u4 17173 18806 30237 18344 12784 21064)) .K (.Q (u4 17954 18017 32065 17992 10997 21160) (u4 17482 18835 30689 18415 12202 21090) .K (u2 5 18404 18260 0 0 31673 0 18313 10726 20897)))
lemma qt2_51_ok : zw 75648000 88256000 75648000 88256000 qt2_51 = true := by decide
def qt2_52 : QuadTree2 := (.Q (.Q (u4 17371 18918 29630 18518 13130 20635) (u4 16867 20025 28272 19019 14444 20508) (u4 17703 18641 29964 18564 12547 20655) (u4 17663 19175 29075 18948 13176 20402)) (.Q (u4 18575 18462 29101 18966 12547 19711) (u2 4 20422 16778 5967 0 0 24055 18830 10452 18830) (u4 18393 18803 28921 19141 12714 19888) (u2 4 20179 17334 5547 0 0 24285 19012 10704 19012)) (.Q (u4 16840 19828 29114 18923 13697 21053) (u4 17212 19830 28635 19208 13727 20674) (u4 17724 19294 30214 18835 12257 20897) (u4 16898 20477 28434 19450 14044 20918)) (.Q (u4 18131 19302 28707 19349 12980 20100) (u2 4 19894 17949 5042 0 0 24579 19216 11007 19216) (u4 17764 20001 28450 19604 13376 20358) (u2 4 19569 18611 4482 0 0 24907 19443 11360 19443)))
lemma qt2_52_ok : zw 75648000 88256000 88256000 100864000 qt2_52 = true := by decide
def qt2_53 : QuadTree2 := (.Q (.Q (u2 5 18763 18611 0 0 31316 0 18664 10610 20652) (u4 17879 19856 29636 19304 12457 20723) .K (u4 19014 19087 30996 19063 10670 20431)) (.Q (u4 17351 20755 28166 19888 13829 20642) (u2 4 19195 19328 3857 0 0 25275 19697 11770 19697) (u4 18046 20427 29058 19801 12661 20535) (u2 4 18765 20111 3152 0 0 25691 19983 12248 19983)) .K (.Q (u4 19293 19561 30520 19478 10720 20183) (u2 4 18611 20635 2869 0 0 25996 20175 12314 20175) .K (u2 5 19816 19832 4643 4669 25601 0 19828 5781 19828)))
lemma qt2_53_ok : zw 88256000 100864000 88256000 100864000 qt2_53 = true := by decide
def rootBT1 : BinTree1 := (.B bt1_0 (.B bt1_1 (.B (.B bt1_2 bt1_3) (.B (.B bt1_4 (.B bt1_5 bt1_6)) (.B (.B bt1_7 (.B bt1_8 bt1_9)) (.B (.B bt1_10 bt1_11) (.B bt1_12 bt1_13)))))))
def rootQT2 : QuadTree2 := (.Q (.Q (.Q qt2_0 qt2_1 .K qt2_2) (.Q qt2_3 qt2_4 qt2_5 qt2_6) .K (.Q qt2_7 qt2_8 .K qt2_9)) (.Q (.Q qt2_10 qt2_11 qt2_12 qt2_13) (.Q qt2_14 qt2_15 qt2_16 qt2_17) (.Q qt2_18 qt2_19 qt2_20 qt2_21) (.Q qt2_22 qt2_23 qt2_24 qt2_25)) .K (.Q (.Q qt2_26 qt2_27 .K (.Q qt2_28 qt2_29 .K qt2_30)) (.Q (.Q qt2_31 qt2_32 qt2_33 qt2_34) qt2_35 (.Q qt2_36 qt2_37 qt2_38 qt2_39) (.Q qt2_40 qt2_41 qt2_42 qt2_43)) .K (.Q (.Q qt2_44 qt2_45 .K qt2_46) (.Q qt2_47 qt2_48 qt2_49 qt2_50) .K (.Q qt2_51 qt2_52 .K qt2_53))))
lemma rootBT1_ok : zay (-TMAX) TMAX rootBT1 = true := (qB bt1_0_ok (qB bt1_1_ok (qB (qB bt1_2_ok bt1_3_ok) (qB (qB bt1_4_ok (qB bt1_5_ok bt1_6_ok)) (qB (qB bt1_7_ok (qB bt1_8_ok bt1_9_ok)) (qB (qB bt1_10_ok bt1_11_ok) (qB bt1_12_ok bt1_13_ok)))))))
lemma rootQT2_ok : zw (-TMAX) TMAX (-TMAX) TMAX rootQT2 = true := (qQ (qQ (qQ qt2_0_ok qt2_1_ok qK qt2_2_ok) (qQ qt2_3_ok qt2_4_ok qt2_5_ok qt2_6_ok) qK (qQ qt2_7_ok qt2_8_ok qK qt2_9_ok)) (qQ (qQ qt2_10_ok qt2_11_ok qt2_12_ok qt2_13_ok) (qQ qt2_14_ok qt2_15_ok qt2_16_ok qt2_17_ok) (qQ qt2_18_ok qt2_19_ok qt2_20_ok qt2_21_ok) (qQ qt2_22_ok qt2_23_ok qt2_24_ok qt2_25_ok)) qK (qQ (qQ qt2_26_ok qt2_27_ok qK (qQ qt2_28_ok qt2_29_ok qK qt2_30_ok)) (qQ (qQ qt2_31_ok qt2_32_ok qt2_33_ok qt2_34_ok) qt2_35_ok (qQ qt2_36_ok qt2_37_ok qt2_38_ok qt2_39_ok) (qQ qt2_40_ok qt2_41_ok qt2_42_ok qt2_43_ok)) qK (qQ (qQ qt2_44_ok qt2_45_ok qK qt2_46_ok) (qQ qt2_47_ok qt2_48_ok qt2_49_ok qt2_50_ok) qK (qQ qt2_51_ok qt2_52_ok qK qt2_53_ok))))
abbrev H1_target : Prop :=
 ∀ (s : Finset (Set.Icc (0 : ℝ) 1)) (g : ↥s → EuclideanSpace ℝ (Fin 2)), LipschitzWith 1 g →
  ∃ (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)),
   e.toLinearEquiv.det = 1 ∧
   ∀ t, let x := e (g t) + v
    0 ≤ x 1 ∧ |x 0| / (129 / 500 : ℝ) + x 1 / (501 / 500 : ℝ) ≤ 1
noncomputable section
abbrev V2 := ℝ × ℝ
def dot2 (u v : V2) : ℝ := u.1 * v.1 + u.2 * v.2
def zh (u v : V2) : ℝ := u.1 * v.2 - u.2 * v.1
def ze (u : V2) : ℝ := u.1 ^ 2 + u.2 ^ 2
def zn (u : V2) : ℝ := Real.sqrt (ze u)
def zt (u v : V2) : ℝ := zn (u.1 - v.1, u.2 - v.2)
def add2 (u v : V2) : V2 := (u.1 + v.1, u.2 + v.2)
def sub2 (u v : V2) : V2 := (u.1 - v.1, u.2 - v.2)
def zas (r : ℝ) (u : V2) : V2 := (r * u.1, r * u.2)
def rot2 (c s : ℝ) (u : V2) : V2 := (c * u.1 - s * u.2, s * u.1 + c * u.2)
def zaa (u : V2) : V2 := (-u.1, u.2)
def zp {n : ℕ} (P : Fin (n + 1) → V2) : ℝ :=
 ∑ i : Fin n, zt (P i.castSucc) (P i.succ)
def supp {n : ℕ} (P : Fin (n + 1) → V2) (v : V2) : ℝ :=
 Finset.univ.sup' Finset.univ_nonempty (fun i => dot2 (P i) v)
def S0 : ℝ := 625565
def sqS : ℝ := Real.sqrt S0
def s0 : ℝ := 766 / sqS
def c0 : ℝ := 197 / sqS
def rho0 : ℝ := 301804 / 625565
def zm : ℝ := 547947 / 625565
def b0 : ℝ := 197 / 766
def A0 : ℝ := 547947 / 301804
def Rour : ℝ := 966552 / 1000000
def zbd : ℝ := 9665515 / 10000000
lemma zbq : 0 < sqS := Real.sqrt_pos.mpr (by norm_num [S0])
lemma zfd : sqS ^ 2 = 625565 := Real.sq_sqrt (by norm_num [S0])
lemma zb8 : 0 < s0 := div_pos (by norm_num) zbq
lemma zdw : 0 < c0 := div_pos (by norm_num) zbq
lemma zad : c0 ^ 2 + s0 ^ 2 = 1 := by
 have hsq : sqS ^ 2 = 625565 := zfd
 have hne : sqS ≠ 0 := ne_of_gt zbq
 unfold c0 s0
 field_simp
 nlinarith
lemma zep : 2 * s0 * c0 = rho0 := by
 have hsq : sqS ^ 2 = 625565 := zfd
 have hne : sqS ≠ 0 := ne_of_gt zbq
 unfold s0 c0 rho0
 field_simp
 nlinarith
lemma zc7 : s0 ^ 2 - c0 ^ 2 = zm := by
 have hsq : sqS ^ 2 = 625565 := zfd
 have hne : sqS ≠ 0 := ne_of_gt zbq
 unfold s0 c0 zm
 field_simp
 nlinarith
lemma zhr : zbd < Rour := by norm_num [zbd, Rour]
lemma zd0 : 0 < zbd := by norm_num [zbd]
lemma zew : (79092667 : ℝ) / 100000 < sqS :=
 Real.lt_sqrt_of_sq_lt (by norm_num [S0])
lemma zh3 : sqS < (790927 : ℝ) / 1000 :=
 (Real.sqrt_lt' (by norm_num)).2 (by norm_num [S0])
lemma zg8 : c0 / zbd ≤ 129 / 500 := by
 have h1 := zew
 have h2 := zbq
 unfold c0 zbd
 rw [div_div, div_le_iff₀ (by positivity)]
 nlinarith
lemma zg5 : s0 / zbd ≤ 501 / 500 := by
 have h1 := zew
 have h2 := zbq
 unfold s0 zbd
 rw [div_div, div_le_iff₀ (by positivity)]
 nlinarith
def n1 (u : V2) : V2 := (-c0 * u.1 + s0 * u.2, -c0 * u.2 - s0 * u.1)
def n2 (u : V2) : V2 := (-c0 * u.1 - s0 * u.2, -c0 * u.2 + s0 * u.1)
def z5 {n : ℕ} (P : Fin (n + 1) → V2) : Prop :=
 ∀ u : V2, ze u = 1 →
  rho0 ≤ 2 * c0 * supp P u + supp P (n1 u) + supp P (n2 u)
lemma zih {n : ℕ} (P : Fin (n + 1) → V2) (v : V2) (M : ℝ) :
  supp P v ≤ M ↔ ∀ i, dot2 (P i) v ≤ M := by
 unfold supp
 simp [Finset.sup'_le_iff]
lemma zo {n : ℕ} (P : Fin (n + 1) → V2) (v : V2) (i : Fin (n + 1)) :
  dot2 (P i) v ≤ supp P v :=
 Finset.le_sup' (f := fun j => dot2 (P j) v) (Finset.mem_univ i)
lemma zb4 {n : ℕ} (P : Fin (n + 1) → V2) (v : V2) :
  ∃ i : Fin (n + 1), dot2 (P i) v = supp P v := by
 obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => dot2 (P j) v)
 exact ⟨i, hi.symm⟩
lemma zgd {n m : ℕ} {P : Fin (n + 1) → V2} {Q : Fin (m + 1) → V2}
  (h : ∀ v, supp P v ≤ supp Q v) (hP : z5 P) : z5 Q := by
 intro u hu
 have h1 := h u
 have h2 := h (n1 u)
 have h3 := h (n2 u)
 have hc := zdw
 have hPu := hP u hu
 nlinarith
lemma zel {n : ℕ} (P : Fin (n + 1) → V2) (w v : V2) :
  supp (fun i => add2 (P i) w) v = supp P v + dot2 w v := by
 apply le_antisymm
 ·
  rw [zih]
  intro i
  have hi := zo P v i
  dsimp [dot2, add2] at *
  linarith
 ·
  obtain ⟨i, hi⟩ := zb4 P v
  have h2 := zo (fun j => add2 (P j) w) v i
  dsimp [dot2, add2] at *
  linarith
lemma zgj {n : ℕ} (P : Fin (n + 1) → V2) (w : V2) (hP : z5 P) :
  z5 (fun i => add2 (P i) w) := by
 intro u hu
 rw [zel, zel, zel]
 have hbal : 2 * c0 * dot2 w u + dot2 w (n1 u) + dot2 w (n2 u) = 0 := by
  dsimp [dot2, n1, n2]; ring
 linarith [hP u hu]
lemma dot2_rot2 (c s : ℝ) (x u : V2) :
  dot2 (rot2 c s x) u = dot2 x (rot2 c (-s) u) := by
 dsimp [dot2, rot2]; ring
lemma zeq {n : ℕ} (P : Fin (n + 1) → V2) (c s : ℝ) (v : V2) :
  supp (fun i => rot2 c s (P i)) v = supp P (rot2 c (-s) v) := by
 unfold supp
 congr 1; ext i; exact dot2_rot2 c s (P i) v
lemma zhh (x y w : V2) : zt (add2 x w) (add2 y w) = zt x y := by
 unfold zt zn ze add2
 congr 1; ring
lemma zer {n : ℕ} (P : Fin (n + 1) → V2) (w : V2) :
  zp (fun i => add2 (P i) w) = zp P := by
 unfold zp; congr 1; ext i; exact zhh _ _ _
def ze3 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
  EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := by
 let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  {
   toFun := fun x => WithLp.toLp 2 ![c * x 0 - s * x 1, s * x 0 + c * x 1]
   map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
   map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
 let li : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  {
   toLinearMap := f
   norm_map' := fun x => by
    have h1 := EuclideanSpace.real_norm_sq_eq (f x)
    have h2 := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_two] at h1 h2
    have hfx0 : (f x) 0 = c * x 0 - s * x 1 := rfl
    have hfx1 : (f x) 1 = s * x 0 + c * x 1 := rfl
    rw [hfx0, hfx1] at h1
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (f x), norm_nonneg x] }
 exact li.toLinearIsometryEquiv rfl
lemma zg1 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 2)) :
  (ze3 c s hcs x) 0 = c * x 0 - s * x 1 ∧
  (ze3 c s hcs x) 1 = s * x 0 + c * x 1 := ⟨rfl, rfl⟩
lemma rotIso_det (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
  (ze3 c s hcs).toLinearEquiv.det = 1 := by
 apply Units.ext
 rw [LinearEquiv.coe_det, Units.val_one]
 let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
 rw [← LinearMap.det_toMatrix b]
 rw [Matrix.det_fin_two]
 have h00 : LinearMap.toMatrix b b (ze3 c s hcs).toLinearEquiv.toLinearMap 0 0 = c := by
  simp [LinearMap.toMatrix_apply, b, ze3]
 have h01 : LinearMap.toMatrix b b (ze3 c s hcs).toLinearEquiv.toLinearMap 0 1 = -s := by
  simp [LinearMap.toMatrix_apply, b, ze3]
 have h10 : LinearMap.toMatrix b b (ze3 c s hcs).toLinearEquiv.toLinearMap 1 0 = s := by
  simp [LinearMap.toMatrix_apply, b, ze3]
 have h11 : LinearMap.toMatrix b b (ze3 c s hcs).toLinearEquiv.toLinearMap 1 1 = c := by
  simp [LinearMap.toMatrix_apply, b, ze3]
 rw [h00, h01, h10, h11]
 linarith
theorem H1_of_escape_lower_bound
  (hBound : ∀ (n : ℕ) (P : Fin (n + 1) → V2), z5 P → Rour ≤ zp P) :
  H1_target := by
 intro s g hg
 by_cases hs : s.Nonempty
 ·
  have hcard : 0 < s.card := Finset.card_pos.mpr hs
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard)
  let eFin : Fin (m + 1) ≃o ↥s := s.orderIsoOfFin hm
  let P : Fin (m + 1) → V2 := fun i =>
   (zbd * (g (eFin i)) 0, zbd * (g (eFin i)) 1)
  have hlen : zp P ≤ zbd := by
   have hstep : ∀ i : Fin m,
     zt (P i.castSucc) (P i.succ) ≤
      zbd * (((eFin i.succ : ↥s) : Set.Icc (0 : ℝ) 1).1 -
           ((eFin i.castSucc : ↥s) : Set.Icc (0 : ℝ) 1).1) := by
    intro i
    have hlt : (eFin i.castSucc : ↥s) ≤ eFin i.succ :=
     eFin.monotone (Fin.castSucc_le_succ i)
    have hval_le : ((eFin i.castSucc : ↥s) : Set.Icc (0 : ℝ) 1).1 ≤
            ((eFin i.succ : ↥s) : Set.Icc (0 : ℝ) 1).1 := hlt
    have hlip := hg.dist_le_mul (eFin i.castSucc) (eFin i.succ)
    simp only [NNReal.coe_one, one_mul] at hlip
    have hdist_sub : dist (eFin i.castSucc) (eFin i.succ) =
      ((eFin i.succ : ↥s) : Set.Icc (0 : ℝ) 1).1 -
      ((eFin i.castSucc : ↥s) : Set.Icc (0 : ℝ) 1).1 := by
     change dist ((eFin i.castSucc : ↥s) : Set.Icc (0 : ℝ) 1).1
           ((eFin i.succ : ↥s) : Set.Icc (0 : ℝ) 1).1 = _
     rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hval_le)]
     ring
    have hdistP : zt (P i.castSucc) (P i.succ) =
      zbd * dist (g (eFin i.castSucc)) (g (eFin i.succ)) := by
     unfold zt zn ze P
     have hgx := EuclideanSpace.real_norm_sq_eq (g (eFin i.castSucc) - g (eFin i.succ))
     rw [Fin.sum_univ_two] at hgx
     have hd_eq : dist (g (eFin i.castSucc)) (g (eFin i.succ)) =
       Real.sqrt (((g (eFin i.castSucc)) 0 - (g (eFin i.succ)) 0) ^ 2 +
             ((g (eFin i.castSucc)) 1 - (g (eFin i.succ)) 1) ^ 2) := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hgx]
      rfl
     rw [hd_eq]
     conv_rhs => rw [← Real.sqrt_sq (le_of_lt zd0), ← Real.sqrt_mul (sq_nonneg _)]
     congr 1; ring
    rw [hdistP]
    have hmul := mul_le_mul_of_nonneg_left hlip (le_of_lt zd0)
    rw [hdist_sub] at hmul
    exact hmul
   have htele : ∀ {k : ℕ} (f : Fin (k + 1) → ℝ),
     ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
     intro f
     rw [Fin.sum_univ_castSucc]
     have heq : (∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc)) =
       ∑ i : Fin k, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ => by rw [Fin.succ_castSucc]
     rw [heq, ih (fun j => f j.castSucc)]
     simp [Fin.last]
   calc zp P = ∑ i : Fin m, zt (P i.castSucc) (P i.succ) := rfl
    _ ≤ ∑ i : Fin m, zbd * (((eFin i.succ : ↥s) : Set.Icc (0 : ℝ) 1).1 -
       ((eFin i.castSucc : ↥s) : Set.Icc (0 : ℝ) 1).1) :=
      Finset.sum_le_sum (fun i _ => hstep i)
    _ = zbd * ∑ i : Fin m, (((eFin i.succ : ↥s) : Set.Icc (0 : ℝ) 1).1 -
       ((eFin i.castSucc : ↥s) : Set.Icc (0 : ℝ) 1).1) := by
      rw [← Finset.mul_sum]
    _ = zbd * (((eFin (Fin.last m) : ↥s) : Set.Icc (0 : ℝ) 1).1 -
       ((eFin 0 : ↥s) : Set.Icc (0 : ℝ) 1).1) := by
      congr 1
      exact htele (fun j : Fin (m + 1) => ((eFin j : ↥s) : Set.Icc (0 : ℝ) 1).1)
    _ ≤ zbd * 1 := by
      have h0 : (0 : ℝ) ≤ ((eFin 0 : ↥s) : Set.Icc (0 : ℝ) 1).1 := (eFin 0).1.2.1
      have h1 : ((eFin (Fin.last m) : ↥s) : Set.Icc (0 : ℝ) 1).1 ≤ 1 := (eFin (Fin.last m)).1.2.2
      nlinarith [zd0]
    _ = zbd := mul_one _
  have hnot : ¬ z5 P := by
   intro hEsc
   have := hBound m P hEsc
   linarith [zhr]
  unfold z5 at hnot
  push Not at hnot
  obtain ⟨u, hu, hlt⟩ := hnot
  let cr : ℝ := -u.2
  let sr : ℝ := -u.1
  have hcs : cr ^ 2 + sr ^ 2 = 1 := by dsimp [cr, sr, ze] at *; nlinarith
  let Q : Fin (m + 1) → V2 := fun i => rot2 cr sr (P i)
  have hru : rot2 cr (-sr) (0, -1) = u := by
   apply Prod.ext <;> dsimp [rot2, cr, sr] <;> ring
  have hrn1 : rot2 cr (-sr) (-s0, c0) = n1 u := by
   apply Prod.ext <;> dsimp [rot2, cr, sr, n1] <;> ring
  have hrn2 : rot2 cr (-sr) (s0, c0) = n2 u := by
   apply Prod.ext <;> dsimp [rot2, cr, sr, n2] <;> ring
  have hQd : supp Q (0, -1) = supp P u := by rw [zeq, hru]
  have hQ1 : supp Q (s0, c0) = supp P (n2 u) := by rw [zeq, hrn2]
  have hQ2 : supp Q (-s0, c0) = supp P (n1 u) := by rw [zeq, hrn1]
  let Md : ℝ := supp Q (0, -1)
  let M1 : ℝ := supp Q (s0, c0)
  let M2 : ℝ := supp Q (-s0, c0)
  have hMsum : 2 * c0 * Md + M1 + M2 < 2 * s0 * c0 := by
   rw [zep]
   change 2 * c0 * supp Q (0, -1) + supp Q (s0, c0) + supp Q (-s0, c0) < rho0
   rw [hQd, hQ1, hQ2]; linarith
  let vx : ℝ := -(M1 - M2) / (2 * s0)
  let vy : ℝ := Md
  let e := ze3 cr sr hcs
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![vx / zbd, vy / zbd]
  refine ⟨e, v, rotIso_det cr sr hcs, ?_⟩
  intro t
  let i : Fin (m + 1) := eFin.symm t
  have hti : eFin i = t := eFin.apply_symm_apply t
  have hx0 : (e (g t) + v) 0 = ((Q i).1 + vx) / zbd := by
   have h0 := (zg1 cr sr hcs (g t)).1
   change (e (g t)) 0 + v 0 = _
   rw [h0]
   change cr * (g t) 0 - sr * (g t) 1 + vx / zbd = _
   have hQi : (Q i).1 = cr * (zbd * (g t) 0) - sr * (zbd * (g t) 1) := by
    dsimp [Q, P, rot2]; rw [hti]
   rw [hQi]
   have hRne : zbd ≠ 0 := ne_of_gt zd0
   field_simp
  have hx1 : (e (g t) + v) 1 = ((Q i).2 + vy) / zbd := by
   have h1 := (zg1 cr sr hcs (g t)).2
   change (e (g t)) 1 + v 1 = _
   rw [h1]
   change sr * (g t) 0 + cr * (g t) 1 + vy / zbd = _
   have hQi : (Q i).2 = sr * (zbd * (g t) 0) + cr * (zbd * (g t) 1) := by
    dsimp [Q, P, rot2]; rw [hti]
   rw [hQi]
   have hRne : zbd ≠ 0 := ne_of_gt zd0
   field_simp
  dsimp only
  rw [hx0, hx1]
  have hle_d : -(Q i).2 ≤ Md := by
   have h := zo Q (0, -1) i
   dsimp [dot2] at h; linarith
  have hle_1 : s0 * (Q i).1 + c0 * (Q i).2 ≤ M1 := by
   have h := zo Q (s0, c0) i
   dsimp [dot2] at h; linarith
  have hle_2 : -s0 * (Q i).1 + c0 * (Q i).2 ≤ M2 := by
   have h := zo Q (-s0, c0) i
   dsimp [dot2] at h; linarith
  have hy_nn : 0 ≤ (Q i).2 + vy := by dsimp [vy]; linarith
  have hs_pos := zb8
  have hc_pos := zdw
  have hR_pos := zd0
  constructor
  · exact div_nonneg hy_nn (le_of_lt hR_pos)
  ·
   have hpos_side : s0 * ((Q i).1 + vx) + c0 * ((Q i).2 + vy) ≤ s0 * c0 := by
    have hvx : s0 * vx = -(M1 - M2) / 2 := by
     dsimp [vx]; field_simp
    dsimp [vy]; linarith
   have hneg_side : -s0 * ((Q i).1 + vx) + c0 * ((Q i).2 + vy) ≤ s0 * c0 := by
    have hvx : s0 * vx = -(M1 - M2) / 2 := by
     dsimp [vx]; field_simp
    dsimp [vy]; linarith
   have habs_side : s0 * |(Q i).1 + vx| + c0 * ((Q i).2 + vy) ≤ s0 * c0 := by
    rcases le_or_gt 0 ((Q i).1 + vx) with h | h
    · rw [abs_of_nonneg h]; exact hpos_side
    · rw [abs_of_neg h]; linarith
   have htri : |((Q i).1 + vx) / zbd| / (c0 / zbd) +
         ((Q i).2 + vy) / zbd / (s0 / zbd) ≤ 1 := by
    rw [abs_div, abs_of_pos hR_pos, div_div_div_cancel_right₀ (ne_of_gt hR_pos),
      div_div_div_cancel_right₀ (ne_of_gt hR_pos)]
    have hsc : 0 < s0 * c0 := mul_pos hs_pos hc_pos
    rw [div_add_div _ _ (ne_of_gt hc_pos) (ne_of_gt hs_pos), div_le_one (mul_pos hc_pos hs_pos)]
    nlinarith
   have hleft := div_le_div_of_nonneg_left (abs_nonneg (((Q i).1 + vx) / zbd))
    (div_pos hc_pos hR_pos) zg8
   have hright := div_le_div_of_nonneg_left (div_nonneg hy_nn (le_of_lt hR_pos))
    (div_pos hs_pos hR_pos) zg5
   linarith
 ·
  refine ⟨LinearIsometryEquiv.refl ℝ _, 0, by simp, ?_⟩
  intro t
  exact absurd ⟨t.1, t.2⟩ hs
def zdp (u : V2) : V2 := (u.1, -u.2)
def det3 (a b c : V2) : ℝ := zh (sub2 b a) (sub2 c a)
def zao (cr sr : ℝ) (fl : Bool) (sh : V2) (u : V2) : V2 :=
 add2 (if fl then zdp (rot2 cr sr u) else rot2 cr sr u) sh
def zac {n : ℕ} (P : Fin (n + 1) → V2) (i j : Fin (n + 1)) : ℝ :=
 ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.1 ≤ k.1 ∧ k.1 < j.1),
  zt (P k.castSucc) (P k.succ)
def za1 (a b c d : V2) : Prop :=
 ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
  add2 (zas (1 - s) a) (zas s b) = add2 (zas (1 - t) c) (zas t d)
def zg {m : ℕ} (i : Fin m) : Fin m :=
 ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))⟩
def zaf {m : ℕ} (i : Fin m) : Fin m :=
 ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i))⟩
def zc {m : ℕ} (a b : Fin m) : ℕ := (b.1 + m - a.1) % m
def z0 {m : ℕ} (a : Fin m) (d : ℕ) : Fin m :=
 ⟨(a.1 + d) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a))⟩
def z6 {m : ℕ} (a : Fin m) (d : ℕ) : Fin m :=
 ⟨(a.1 + m - d % m) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a))⟩
structure zae (m : ℕ) (V : Fin m → V2) : Prop where
 hm : 3 ≤ m
 strict_left : ∀ r s : Fin m, s ≠ r → s ≠ zg r →
  0 < zh (sub2 (V (zg r)) (V r)) (sub2 (V s) (V r))
def zu {m n : ℕ} (ι : Fin m → Fin (n + 1)) : Prop :=
 ∃ a b : Fin m, a ≤ b ∧
  (∀ i j : Fin m, i ≤ j → j ≤ a → ι j ≤ ι i) ∧
  (∀ i j : Fin m, a ≤ i → i ≤ j → j ≤ b → ι i ≤ ι j) ∧
  (∀ i j : Fin m, b ≤ i → i ≤ j → ι j ≤ ι i)
def z7 (v : V2) : ℝ := v.2 / (zn v + v.1)
def DR : ℝ := 82074390584 / 84861020075
def Bmass : ℝ := 10259298823 / 9774453125
def Rhat : ℝ := 27131 / 25000
def mu0 : ℝ := 10973 / 125000
lemma zbm : 0 < rho0 := by norm_num [rho0]
lemma zgs : Rour < DR := by norm_num [Rour, DR]
lemma zia : 2 * c0 * s0 = rho0 := by linarith [zep]
lemma zbh : rho0 ^ 2 + zm ^ 2 = 1 := by norm_num [rho0, zm]
lemma zga : c0 < 1 := by
 unfold c0; rw [div_lt_one zbq]
 have : (197 : ℝ) ^ 2 < sqS ^ 2 := by rw [zfd]; norm_num
 nlinarith [zbq]
lemma zgp (a b : V2) : zt a b = zt b a := by
 unfold zt zn ze; congr 1; ring
lemma zhw (a : V2) : zt a a = 0 := by
 unfold zt zn ze; simp
lemma zcd (a b : V2) : 0 ≤ zt a b := Real.sqrt_nonneg _
lemma zbc (a b c : V2) : zt a c ≤ zt a b + zt b c := by
 unfold zt zn ze
 have hab : 0 ≤ (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by positivity
 have hbc : 0 ≤ (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2 := by positivity
 rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) +
   Real.sqrt ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2))]
 apply Real.sqrt_le_sqrt
 have hcs : ((a.1 - b.1) * (b.1 - c.1) + (a.2 - b.2) * (b.2 - c.2)) ^ 2 ≤
   ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2) := by
  nlinarith [sq_nonneg ((a.1 - b.1) * (b.2 - c.2) - (a.2 - b.2) * (b.1 - c.1))]
 have hsq1 := Real.sq_sqrt hab
 have hsq2 := Real.sq_sqrt hbc
 have hprod : ((a.1 - b.1) * (b.1 - c.1) + (a.2 - b.2) * (b.2 - c.2)) ≤
   Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) *
   Real.sqrt ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2) := by
  have hnn : 0 ≤ Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) *
    Real.sqrt ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2) := by positivity
  have hsqp : (Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) *
    Real.sqrt ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2)) ^ 2 =
    ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2) := by
   rw [mul_pow, hsq1, hsq2]
  nlinarith
 nlinarith
lemma zfo {a b c : V2} (hnc : zh (sub2 a b) (sub2 c b) ≠ 0) :
  zt a c < zt a b + zt b c := by
 unfold zt zn ze
 have hab : 0 ≤ (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := by positivity
 have hbc : 0 ≤ (b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2 := by positivity
 have hpos : 0 < ((a.1 - b.1) * (b.2 - c.2) - (a.2 - b.2) * (b.1 - c.1)) ^ 2 := by
  have : (a.1 - b.1) * (b.2 - c.2) - (a.2 - b.2) * (b.1 - c.1) =
    -zh (sub2 a b) (sub2 c b) := by dsimp [zh, sub2]; ring
  rw [this]; exact sq_pos_of_ne_zero (neg_ne_zero.mpr hnc)
 have hcs : ((a.1 - b.1) * (b.1 - c.1) + (a.2 - b.2) * (b.2 - c.2)) ^ 2 <
   ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2) := by
  nlinarith
 have hsq1 := Real.sq_sqrt hab
 have hsq2 := Real.sq_sqrt hbc
 have hprod : ((a.1 - b.1) * (b.1 - c.1) + (a.2 - b.2) * (b.2 - c.2)) <
   Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) *
   Real.sqrt ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2) := by
  have hnn : 0 ≤ Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) *
    Real.sqrt ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2) := by positivity
  have hsqp : (Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) *
    Real.sqrt ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2)) ^ 2 =
    ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) * ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2) := by
   rw [mul_pow, hsq1, hsq2]
  nlinarith
 rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) +
   Real.sqrt ((b.1 - c.1) ^ 2 + (b.2 - c.2) ^ 2))]
 apply Real.sqrt_lt_sqrt (by positivity)
 nlinarith
def zcl {m n : ℕ} (hmn : m ≤ n) (Q : Fin (m + 1) → V2) : Fin (n + 1) → V2 :=
 fun i => Q ⟨min i.1 m, by omega⟩
lemma zic {m n : ℕ} (hmn : m ≤ n) (Q : Fin (m + 1) → V2) (v : V2) :
  supp (zcl hmn Q) v = supp Q v := by
 apply le_antisymm
 ·
  rw [supp, Finset.sup'_le_iff]
  intro i _; exact zo Q v ⟨min i.1 m, by omega⟩
 ·
  rw [supp, Finset.sup'_le_iff]
  intro j _
  let i : Fin (n + 1) := ⟨j.1, by omega⟩
  have hi : zcl hmn Q i = Q j := by
   dsimp [zcl, i]; congr 1; ext; exact Nat.min_eq_left (Nat.le_of_lt_succ j.2)
  rw [← hi]; exact zo (zcl hmn Q) v i
lemma zhg {m n : ℕ} (hmn : m ≤ n) (Q : Fin (m + 1) → V2) :
  zp (zcl hmn Q) = zp Q := by
 unfold zp
 let emb : Fin m ↪ Fin n :=
  ⟨fun j => ⟨j.1, by omega⟩, fun a b h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
 rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
 ·
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  change zt (Q ⟨min j.1 m, by omega⟩) (Q ⟨min (j.1 + 1) m, by omega⟩) =
   zt (Q j.castSucc) (Q j.succ)
  have h1 : (⟨min j.1 m, by omega⟩ : Fin (m + 1)) = j.castSucc :=
   Fin.ext (Nat.min_eq_left (le_of_lt j.2))
  have h2 : (⟨min (j.1 + 1) m, by omega⟩ : Fin (m + 1)) = j.succ :=
   Fin.ext (Nat.min_eq_left (Nat.succ_le_of_lt j.2))
  rw [h1, h2]
 ·
  intro k _ hk
  simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hk
  have hkm : m ≤ k.1 := by
   by_contra hlt
   exact hk ⟨k.1, by omega⟩ (Fin.ext rfl)
  dsimp [zcl]
  have h1 : (⟨min k.1 m, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
   Fin.ext (Nat.min_eq_right hkm)
  have h2 : (⟨min (k.1 + 1) m, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
   Fin.ext (Nat.min_eq_right (by omega))
  rw [h1, h2, zhw]
lemma zfp : Continuous (fun p : V2 × V2 => zt p.1 p.2) := by
 unfold zt zn ze
 fun_prop
lemma zej (n : ℕ) : Continuous (fun P : Fin (n + 1) → V2 => zp P) := by
 unfold zp
 refine continuous_finset_sum _ fun i _ => ?_
 have hc : Continuous (fun P : Fin (n + 1) → V2 => (P i.castSucc, P i.succ)) :=
  (continuous_apply i.castSucc).prodMk (continuous_apply i.succ)
 exact zfp.comp hc
lemma zd6 (n : ℕ) (v : V2) : Continuous (fun P : Fin (n + 1) → V2 => supp P v) := by
 unfold supp
 have hgen : ∀ (s : Finset (Fin (n + 1))) (hs : s.Nonempty),
   Continuous (fun P : Fin (n + 1) → V2 => s.sup' hs (fun i => dot2 (P i) v)) := by
  intro s
  refine Finset.induction_on s (fun hs => absurd hs Finset.not_nonempty_empty) ?_
  intro a t ha ih _
  by_cases ht : t.Nonempty
  ·
   have heq : (fun P : Fin (n + 1) → V2 => (insert a t).sup' (Finset.insert_nonempty a t) (fun i => dot2 (P i) v)) =
     (fun P => max (dot2 (P a) v) (t.sup' ht (fun i => dot2 (P i) v))) := by
    ext P; rw [Finset.sup'_insert]
   rw [heq]
   have hdot : Continuous (fun P : Fin (n + 1) → V2 => dot2 (P a) v) := by
    unfold dot2
    exact ((continuous_fst.comp (continuous_apply a)).mul continuous_const).add
       ((continuous_snd.comp (continuous_apply a)).mul continuous_const)
   exact hdot.max (ih ht)
  ·
   rw [Finset.not_nonempty_iff_eq_empty] at ht
   subst ht
   have heq : (fun P : Fin (n + 1) → V2 =>
      Finset.sup' (insert a (∅ : Finset (Fin (n + 1)))) (Finset.insert_nonempty a ∅)
       (fun i => dot2 (P i) v)) =
     (fun P => dot2 (P a) v) := by ext P; simp
   rw [heq]
   unfold dot2
   exact ((continuous_fst.comp (continuous_apply a)).mul continuous_const).add
      ((continuous_snd.comp (continuous_apply a)).mul continuous_const)
 exact hgen Finset.univ Finset.univ_nonempty
lemma zfn {n : ℕ} (P : Fin (n + 1) → V2) (i : Fin (n + 1)) :
  zt (P 0) (P i) ≤ zp P := by
 obtain ⟨m, hm⟩ := i
 have hstep : ∀ k (hk : k < n + 1),
   zt (P 0) (P ⟨k, hk⟩) ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k),
    zt (P j.castSucc) (P j.succ) := by
  intro k
  induction k with
  | zero => intro _; change zt (P 0) (P 0) ≤ _; rw [zhw]; exact Finset.sum_nonneg fun _ _ => zcd _ _
  | succ k ih =>
   intro hk
   let j0 : Fin n := ⟨k, by omega⟩
   have hfilt : Finset.univ.filter (fun j : Fin n => j.1 < k + 1) =
     insert j0 (Finset.univ.filter (fun j : Fin n => j.1 < k)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    dsimp [j0]; omega
   have hnot : j0 ∉ Finset.univ.filter (fun j : Fin n => j.1 < k) := by simp [j0]
   rw [hfilt, Finset.sum_insert hnot]
   have h1 : j0.castSucc = ⟨k, by omega⟩ := Fin.ext rfl
   have h2 : j0.succ = ⟨k + 1, hk⟩ := Fin.ext rfl
   rw [h1, h2]
   linarith [zbc (P 0) (P ⟨k, by omega⟩) (P ⟨k + 1, hk⟩), ih (by omega)]
 exact (hstep m hm).trans (Finset.sum_le_univ_sum_of_nonneg fun j => zcd _ _)
theorem zfm {n0 : ℕ} (P0 : Fin (n0 + 1) → V2) (hEsc0 : z5 P0) :
  ∃ (N : ℕ) (P : Fin (N + 1) → V2),
   z5 P ∧ zp P ≤ zp P0 ∧
   (∀ (M : ℕ), M ≤ N → ∀ (Q : Fin (M + 1) → V2), z5 Q → zp P ≤ zp Q) ∧
   (∀ (M : ℕ), M < N → ∀ (Q : Fin (M + 1) → V2), z5 Q → zp P < zp Q) := by
 classical
 let L0 : ℝ := zp P0
 let B : Set V2 := Set.Icc (-L0) L0 ×ˢ Set.Icc (-L0) L0
 have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
 let K : Set (Fin (n0 + 1) → V2) := Set.pi Set.univ (fun _ => B)
 have hK : IsCompact K := isCompact_univ_pi fun _ => hB
 let S : Set (Fin (n0 + 1) → V2) :=
  {Q | Q 0 = (0, 0) ∧ zp Q ≤ L0 ∧ z5 Q}
 have hSK : S ⊆ K := by
  intro Q ⟨hQ0, hQL, _⟩ i _
  have hd : zt (0, 0) (Q i) ≤ L0 := by
   rw [← hQ0]; exact (zfn Q i).trans hQL
  have hsq : (Q i).1 ^ 2 + (Q i).2 ^ 2 ≤ L0 ^ 2 := by
   unfold zt zn ze at hd
   have hL0 : 0 ≤ L0 := Finset.sum_nonneg fun _ _ => zcd _ _
   have hle := Real.sqrt_le_iff.mp hd
   nlinarith
  have hx : |(Q i).1| ≤ L0 := by
   have hL0 : 0 ≤ L0 := Finset.sum_nonneg fun _ _ => zcd _ _
   rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Q i).2]
  have hy : |(Q i).2| ≤ L0 := by
   have hL0 : 0 ≤ L0 := Finset.sum_nonneg fun _ _ => zcd _ _
   rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Q i).1]
  exact ⟨abs_le.mp hx, abs_le.mp hy⟩
 have hClosed : IsClosed S := by
  have h1 : IsClosed {Q : Fin (n0 + 1) → V2 | Q 0 = (0, 0)} :=
   isClosed_eq (continuous_apply 0) continuous_const
  have h2 : IsClosed {Q : Fin (n0 + 1) → V2 | zp Q ≤ L0} :=
   isClosed_le (zej n0) continuous_const
  have h3 : IsClosed {Q : Fin (n0 + 1) → V2 | z5 Q} := by
   have heq : {Q : Fin (n0 + 1) → V2 | z5 Q} =
     ⋂ u : V2, ⋂ _ : ze u = 1,
      {Q | rho0 ≤ 2 * c0 * supp Q u + supp Q (n1 u) + supp Q (n2 u)} := by
    ext Q; simp [z5]
   rw [heq]
   refine isClosed_iInter fun u => isClosed_iInter fun _ => ?_
   exact isClosed_le continuous_const
    (((continuous_const.mul (zd6 n0 u)).add (zd6 n0 (n1 u))).add
     (zd6 n0 (n2 u)))
  exact h1.inter (h2.inter h3)
 have hCompS : IsCompact S := hK.of_isClosed_subset hClosed hSK
 have hSne : S.Nonempty := by
  let P0' : Fin (n0 + 1) → V2 := fun i => sub2 (P0 i) (P0 0)
  refine ⟨P0', ?_, ?_, ?_⟩
  · apply Prod.ext <;> dsimp [P0', sub2] <;> ring
  ·
   have hlen : zp P0' = zp P0 := by
    unfold zp zt zn ze P0' sub2
    congr 1; ext i; congr 1; ring
   linarith
  ·
   intro u hu
   have hst : ∀ v, supp P0' v = supp P0 v - dot2 (P0 0) v := by
    intro v
    apply le_antisymm
    ·
     rw [supp, Finset.sup'_le_iff]; intro i _
     have := zo P0 v i
     dsimp [P0', sub2, dot2] at *; linarith
    ·
     obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => dot2 (P0 j) v)
     change supp P0 v = dot2 (P0 i) v at hi
     have h2 := zo P0' v i
     dsimp [P0', sub2, dot2] at hi h2 ⊢; linarith
   rw [hst u, hst (n1 u), hst (n2 u)]
   have hbal : 2 * c0 * dot2 (P0 0) u + dot2 (P0 0) (n1 u) + dot2 (P0 0) (n2 u) = 0 := by
    dsimp [dot2, n1, n2]; ring
   linarith [hEsc0 u hu]
 obtain ⟨Qmin, hQminS, hQmin⟩ := hCompS.exists_isMinOn hSne (zej n0).continuousOn
 let Lmin : ℝ := zp Qmin
 have hAllGe : ∀ (M : ℕ) (hM : M ≤ n0) (Q : Fin (M + 1) → V2), z5 Q → Lmin ≤ zp Q := by
  intro M hM Q hEQ
  by_cases hQL : zp Q ≤ L0
  ·
   let Q' : Fin (n0 + 1) → V2 := fun i => sub2 (zcl hM Q i) (zcl hM Q 0)
   have hQ'len : zp Q' = zp Q := by
    have h1 : zp Q' = zp (zcl hM Q) := by
     unfold zp zt zn ze Q' sub2; congr 1; ext i; congr 1; ring
    rw [h1, zhg]
   have hQ'S : Q' ∈ S := by
    refine ⟨by apply Prod.ext <;> dsimp [Q', sub2] <;> ring, by linarith, ?_⟩
    intro u hu
    have hst : ∀ v, supp Q' v = supp Q v - dot2 (zcl hM Q 0) v := by
     intro v
     rw [← zic hM Q v]
     apply le_antisymm
     ·
      rw [supp, Finset.sup'_le_iff]; intro i _
      have := zo (zcl hM Q) v i
      dsimp [Q', sub2, dot2] at *; linarith
     ·
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
       (fun j => dot2 (zcl hM Q j) v)
      change supp (zcl hM Q) v = dot2 (zcl hM Q i) v at hi
      have h2 := zo Q' v i
      dsimp [Q', sub2, dot2] at hi h2 ⊢; linarith
    rw [hst u, hst (n1 u), hst (n2 u)]
    have hbal : 2 * c0 * dot2 (zcl hM Q 0) u + dot2 (zcl hM Q 0) (n1 u) +
      dot2 (zcl hM Q 0) (n2 u) = 0 := by dsimp [dot2, n1, n2]; ring
    linarith [hEQ u hu]
   have hle : Lmin ≤ zp Q' := hQmin hQ'S
   linarith
  · linarith [hQminS.2.1]
 have hexN : ∃ N : ℕ, ∃ P : Fin (N + 1) → V2, z5 P ∧ zp P = Lmin :=
  ⟨n0, Qmin, hQminS.2.2, rfl⟩
 let N := Nat.find hexN
 have hN_le : N ≤ n0 := Nat.find_min' hexN ⟨Qmin, hQminS.2.2, rfl⟩
 obtain ⟨P, hPEsc, hPLen⟩ := Nat.find_spec hexN
 refine ⟨N, P, hPEsc, by linarith [hQminS.2.1], ?_, ?_⟩
 ·
  intro M hMN Q hQE
  rw [hPLen]; exact hAllGe M (hMN.trans hN_le) Q hQE
 ·
  intro M hMN Q hQE
  have hge : zp P ≤ zp Q := by rw [hPLen]; exact hAllGe M (hMN.le.trans hN_le) Q hQE
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact hlt
  ·
   exfalso
   exact Nat.find_min hexN hMN ⟨Q, hQE, by linarith⟩
lemma zgv {N : ℕ} (P : Fin (N + 2) → V2) (k : Fin (N + 2)) :
  zp (fun i : Fin (N + 1) => P (k.succAbove i)) ≤ zp P := by
 unfold zp
 by_cases hk0 : k = 0
 ·
  subst hk0
  have hsum : ∑ i : Fin N, zt (P ((0 : Fin (N + 2)).succAbove i.castSucc))
    (P ((0 : Fin (N + 2)).succAbove i.succ)) =
    ∑ i : Fin N, zt (P i.succ.castSucc) (P i.succ.succ) := by
   refine Finset.sum_congr rfl fun i _ => ?_
   simp [Fin.succAbove_zero]
  rw [hsum, Fin.sum_univ_succ]
  have h0 := zcd (P (Fin.castSucc 0)) (P (Fin.succ 0))
  linarith
 ·
  by_cases hkl : k = Fin.last (N + 1)
  ·
   subst hkl
   have hsum : ∑ i : Fin N, zt (P ((Fin.last (N + 1)).succAbove i.castSucc))
     (P ((Fin.last (N + 1)).succAbove i.succ)) =
     ∑ i : Fin N, zt (P i.castSucc.castSucc) (P i.castSucc.succ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.succAbove_last]
   rw [hsum, Fin.sum_univ_castSucc]
   have hl := zcd (P (Fin.last N).castSucc) (P (Fin.last N).succ)
   linarith
  ·
   have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
   have hklt : k.1 < N + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.2) (fun h => hkl (Fin.ext h))
   let i0 : Fin N := ⟨k.1 - 1, by omega⟩
   let j1 : Fin (N + 1) := ⟨k.1 - 1, by omega⟩
   let j2 : Fin (N + 1) := ⟨k.1, by omega⟩
   have hj12 : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
   rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
   have hrhs : ∑ j : Fin (N + 1), zt (P j.castSucc) (P j.succ) =
     (zt (P j1.castSucc) (P j1.succ) + zt (P j2.castSucc) (P j2.succ)) +
     ∑ j ∈ (Finset.univ.erase j1).erase j2, zt (P j.castSucc) (P j.succ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j1)]
    have hj2_mem : j2 ∈ Finset.univ.erase j1 := Finset.mem_erase.mpr ⟨hj12.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hj2_mem]
    ring
   rw [hrhs]
   have htri : zt (P (k.succAbove i0.castSucc)) (P (k.succAbove i0.succ)) ≤
     zt (P j1.castSucc) (P j1.succ) + zt (P j2.castSucc) (P j2.succ) := by
    have h1 : k.succAbove i0.castSucc = j1.castSucc := by
     rw [Fin.succAbove_of_castSucc_lt]
     · ext; simp [i0, j1]
     · show i0.castSucc.1 < k.1; dsimp [i0]; omega
    have h2 : k.succAbove i0.succ = j2.succ := by
     rw [Fin.succAbove_of_le_castSucc]
     · ext; simp [i0, j2]; omega
     · show k.1 ≤ i0.succ.1; dsimp [i0]; omega
    have h3 : j1.succ = j2.castSucc := Fin.ext (by simp [j1, j2]; omega)
    rw [h1, h2, h3]
    exact zbc _ _ _
   have hj1v : j1.1 = k.1 - 1 := rfl
   have hj2v : j2.1 = k.1 := rfl
   have hi0v : i0.1 = k.1 - 1 := rfl
   have hrest_eq : ∑ i ∈ Finset.univ.erase i0,
      zt (P (k.succAbove i.castSucc)) (P (k.succAbove i.succ)) =
     ∑ j ∈ (Finset.univ.erase j1).erase j2, zt (P j.castSucc) (P j.succ) := by
    refine Finset.sum_bij (fun i _ => if i.1 < k.1 - 1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)
     ?_ ?_ ?_ ?_
    ·
     intro i hi
     have hne : i.1 ≠ k.1 - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext (by rw [hi0v]; exact h))
     simp only [Finset.mem_erase, Finset.mem_univ, and_true]
     constructor <;> intro h <;> have hv := congrArg Fin.val h
     · rw [hj2v] at hv; split_ifs at hv <;> simp at hv <;> omega
     · rw [hj1v] at hv; split_ifs at hv <;> simp at hv <;> omega
    ·
     intro a ha b hb h
     have hna : a.1 ≠ k.1 - 1 := fun h0 => (Finset.mem_erase.mp ha).1 (Fin.ext (by rw [hi0v]; exact h0))
     have hnb : b.1 ≠ k.1 - 1 := fun h0 => (Finset.mem_erase.mp hb).1 (Fin.ext (by rw [hi0v]; exact h0))
     have hv := congrArg Fin.val h
     ext; split_ifs at hv <;> simp at hv <;> omega
    ·
     intro j hj
     simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
     have hn2 : j.1 ≠ k.1 := fun h => hj.1 (Fin.ext (by rw [hj2v]; exact h))
     have hn1 : j.1 ≠ k.1 - 1 := fun h => hj.2 (Fin.ext (by rw [hj1v]; exact h))
     by_cases hlt : j.1 < k.1 - 1
     ·
      refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
      ·
       simp only [Finset.mem_erase, Finset.mem_univ, and_true]
       intro h; have hv := congrArg Fin.val h; rw [hi0v] at hv; simp at hv; omega
      · ext; simp [hlt]
     ·
      refine ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
      ·
       simp only [Finset.mem_erase, Finset.mem_univ, and_true]
       intro h; have hv := congrArg Fin.val h; rw [hi0v] at hv; simp at hv; omega
      · ext; split_ifs with h' <;> simp at h' ⊢ <;> omega
    ·
     intro i hi
     have hne : i.1 ≠ k.1 - 1 := fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext (by rw [hi0v]; exact h0))
     split_ifs with hlt
     ·
      have h1 : k.succAbove i.castSucc = (⟨i.1, by omega⟩ : Fin (N + 1)).castSucc := by
       rw [Fin.succAbove_of_castSucc_lt]; · rfl
       · show i.castSucc.1 < k.1; simp; omega
      have h2 : k.succAbove i.succ = (⟨i.1, by omega⟩ : Fin (N + 1)).succ := by
       rw [Fin.succAbove_of_castSucc_lt]; · rfl
       · show i.succ.1 < k.1; simp; omega
      rw [h1, h2]
     ·
      have h1 : k.succAbove i.castSucc = (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).castSucc := by
       rw [Fin.succAbove_of_le_castSucc]; · ext; simp
       · show k.1 ≤ i.castSucc.1; simp; omega
      have h2 : k.succAbove i.succ = (⟨i.1 + 1, by omega⟩ : Fin (N + 1)).succ := by
       rw [Fin.succAbove_of_le_castSucc]; · ext; simp
       · show k.1 ≤ i.succ.1; simp; omega
      rw [h1, h2]
   linarith
lemma ze1 {N : ℕ} (P : Fin (N + 1) → V2) (hEsc : z5 P) (hN : N ≤ 1) :
  1 ≤ zp P := by
 interval_cases N
 ·
  have h1 := hEsc (1, 0) (by norm_num [ze])
  have hsup : ∀ v, supp P v = dot2 (P 0) v := by
   intro v; unfold supp; simp [Fin.eq_zero]
  rw [hsup, hsup, hsup] at h1
  have hbal : 2 * c0 * dot2 (P 0) (1, 0) + dot2 (P 0) (n1 (1, 0)) + dot2 (P 0) (n2 (1, 0)) = 0 := by
   dsimp [dot2, n1, n2]; ring
  linarith [zbm]
 ·
  let d : V2 := sub2 (P 1) (P 0)
  let L : ℝ := zt (P 0) (P 1)
  have hlen : zp P = L := by
   unfold zp; simp [Fin.sum_univ_one, L]
  rw [hlen]
  by_cases hL : L = 0
  ·
   have h0 : P 1 = P 0 := by
    unfold L zt zn ze at hL
    have hsq : ((P 0).1 - (P 1).1) ^ 2 + ((P 0).2 - (P 1).2) ^ 2 = 0 := by
     have := (Real.sqrt_eq_zero (by positivity)).mp hL; exact this
    apply Prod.ext <;> nlinarith [sq_nonneg ((P 0).1 - (P 1).1), sq_nonneg ((P 0).2 - (P 1).2)]
   have h1 := hEsc (1, 0) (by norm_num [ze])
   have hsup : ∀ v, supp P v = dot2 (P 0) v := by
    intro v; apply le_antisymm
    ·
     rw [supp, Finset.sup'_le_iff]; intro i _; fin_cases i
     · exact le_rfl
     · change dot2 (P 1) v ≤ dot2 (P 0) v; rw [h0]
    · exact zo P v 0
   rw [hsup, hsup, hsup] at h1
   have hbal : 2 * c0 * dot2 (P 0) (1, 0) + dot2 (P 0) (n1 (1, 0)) + dot2 (P 0) (n2 (1, 0)) = 0 := by
    dsimp [dot2, n1, n2]; ring
   linarith [zbm]
  ·
   have hLpos : 0 < L := lt_of_le_of_ne (zcd _ _) (Ne.symm hL)
   let e : V2 := (d.1 / L, d.2 / L)
   have he : ze e = 1 := by
    unfold ze e d L zt zn ze sub2
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ ((P 0).1 - (P 1).1) ^ 2 + ((P 0).2 - (P 1).2) ^ 2)
    have hne : Real.sqrt (((P 0).1 - (P 1).1) ^ 2 + ((P 0).2 - (P 1).2) ^ 2) ≠ 0 := hL
    field_simp; nlinarith
   let u : V2 := rot2 e.1 e.2 (s0, c0)
   have hu : ze u = 1 := by
    unfold ze u rot2 at *
    have hcs := zad
    nlinarith [he]
   have hdu : dot2 d u = L * s0 := by
    have h1 : d.1 = L * e.1 ∧ d.2 = L * e.2 := by
     dsimp [e]; constructor <;> field_simp [hL]
    dsimp [dot2, u, rot2]; rw [h1.1, h1.2]
    unfold ze at he; linear_combination L * s0 * he
   have hdn1 : dot2 d (n1 u) = 0 := by
    have h1 : d.1 = L * e.1 ∧ d.2 = L * e.2 := by
     dsimp [e]; constructor <;> field_simp [hL]
    dsimp [dot2, n1, u, rot2]; rw [h1.1, h1.2]
    have hcs := zad
    nlinarith
   have hdn2 : dot2 d (n2 u) = -L * rho0 := by
    have h1 : d.1 = L * e.1 ∧ d.2 = L * e.2 := by
     dsimp [e]; constructor <;> field_simp [hL]
    dsimp [dot2, n2, u, rot2]; rw [h1.1, h1.2]
    have h2sc := zep
    unfold ze at he; linear_combination -L * (2 * s0 * c0) * he - L * h2sc
   have hsup_eq : ∀ v, supp P v = max (dot2 (P 0) v) (dot2 (P 0) v + dot2 d v) := by
    intro v
    have hP1 : dot2 (P 1) v = dot2 (P 0) v + dot2 d v := by dsimp [dot2, d, sub2]; ring
    unfold supp
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    simp [huniv, hP1]
   have hEscU := hEsc u hu
   rw [hsup_eq u, hsup_eq (n1 u), hsup_eq (n2 u), hdu, hdn1, hdn2] at hEscU
   rw [max_eq_right (by nlinarith [hLpos, zb8]),
     max_eq_left (by linarith),
     max_eq_left (by nlinarith [hLpos, zbm])] at hEscU
   have hbal : 2 * c0 * dot2 (P 0) u + dot2 (P 0) (n1 u) + dot2 (P 0) (n2 u) = 0 := by
    dsimp [dot2, n1, n2]; ring
   have h2sc := zep
   nlinarith [zbm]
theorem zeu {N : ℕ} (P : Fin (N + 2) → V2)
  (hEsc : z5 P)
  (hMinN : ∀ (M : ℕ), M < N + 1 → ∀ (Q : Fin (M + 1) → V2), z5 Q → zp P < zp Q) :
  ∀ k : Fin (N + 2), ∃ u : V2, ∀ j ≠ k, dot2 (P j) u < dot2 (P k) u := by
 intro k
 by_contra hno
 push_neg at hno
 let Q : Fin (N + 1) → V2 := fun i => P (k.succAbove i)
 have hsup : ∀ v, supp P v ≤ supp Q v := by
  intro v
  rw [supp, Finset.sup'_le_iff]
  intro i _
  by_cases hik : i = k
  ·
   subst hik
   obtain ⟨j, hjk, hle⟩ := hno v
   obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hjk
   have := zo Q v i'
   dsimp [Q] at this; rw [hi'] at this; linarith
  ·
   obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hik
   have := zo Q v i'
   dsimp [Q] at this; rw [hi'] at this; exact this
 have hQEsc : z5 Q := zgd hsup hEsc
 have hQLen : zp Q ≤ zp P := zgv P k
 have hlt := hMinN N (Nat.lt_succ_self N) Q hQEsc
 linarith
lemma zgy {N : ℕ} (P : Fin (N + 2) → V2)
  (hExt : ∀ k, ∃ u : V2, ∀ j ≠ k, dot2 (P j) u < dot2 (P k) u) :
  Function.Injective P := by
 intro i j hij
 by_contra hne
 obtain ⟨u, hu⟩ := hExt i
 have := hu j (Ne.symm hne)
 rw [hij] at this; linarith
lemma zbv {N : ℕ} (P : Fin (N + 2) → V2)
  (hExt : ∀ k, ∃ u : V2, ∀ j ≠ k, dot2 (P j) u < dot2 (P k) u)
  {a b c : Fin (N + 2)} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
  zh (sub2 (P b) (P a)) (sub2 (P c) (P a)) ≠ 0 := by
 intro hzero
 have hba : sub2 (P b) (P a) ≠ (0, 0) := by
  intro h
  have heq : P b = P a := Prod.ext (by dsimp [sub2] at h; linarith [congrArg Prod.fst h])
                   (by dsimp [sub2] at h; linarith [congrArg Prod.snd h])
  exact hab (zgy P hExt heq).symm
 have hnorm : 0 < ze (sub2 (P b) (P a)) := by
  unfold ze
  by_contra hle; push Not at hle
  exact hba (Prod.ext (by nlinarith [sq_nonneg (sub2 (P b) (P a)).2])
            (by nlinarith [sq_nonneg (sub2 (P b) (P a)).1]))
 let t : ℝ := dot2 (sub2 (P c) (P a)) (sub2 (P b) (P a)) / ze (sub2 (P b) (P a))
 have hca : sub2 (P c) (P a) = zas t (sub2 (P b) (P a)) := by
  have hne := ne_of_gt hnorm
  apply Prod.ext
  ·
   dsimp [t, zas, dot2, ze, zh, sub2] at *
   field_simp [hne]; linear_combination -((P b).2 - (P a).2) * hzero
  ·
   dsimp [t, zas, dot2, ze, zh, sub2] at *
   field_simp [hne]; linear_combination ((P b).1 - (P a).1) * hzero
 have hrel_gen : ∀ u : V2, dot2 (P c) u - dot2 (P a) u = t * (dot2 (P b) u - dot2 (P a) u) := by
  intro u
  have h1 : (P c).1 - (P a).1 = t * ((P b).1 - (P a).1) := congrArg Prod.fst hca
  have h2 : (P c).2 - (P a).2 = t * ((P b).2 - (P a).2) := congrArg Prod.snd hca
  dsimp [dot2]
  linear_combination u.1 * h1 + u.2 * h2
 rcases le_or_gt t 0 with ht0 | ht0
 ·
  obtain ⟨u, hu⟩ := hExt a
  have hb := hu b hab.symm
  have hc := hu c hac.symm
  have hrel := hrel_gen u
  nlinarith
 ·
  rcases le_or_gt t 1 with ht1 | ht1
  ·
   obtain ⟨u, hu⟩ := hExt c
   have ha := hu a hac
   have hb := hu b hbc
   have hrel := hrel_gen u
   nlinarith
  ·
   obtain ⟨u, hu⟩ := hExt b
   have ha := hu a hab
   have hc := hu c hbc.symm
   have hrel := hrel_gen u
   nlinarith
def zaz {n : ℕ} (i j : Fin n) (hij : i.1 < j.1) (k : Fin (n + 1)) : Fin (n + 1) :=
 if h : i.1 + 1 ≤ k.1 ∧ k.1 ≤ j.1 then
  ⟨i.1 + 1 + j.1 - k.1, by omega⟩
 else k
lemma zhk {n : ℕ} (i j : Fin n) (hij : i.1 < j.1) (k : Fin (n + 1)) :
  zaz i j hij (zaz i j hij k) = k := by
 unfold zaz
 by_cases h : i.1 + 1 ≤ k.1 ∧ k.1 ≤ j.1
 · rw [dif_pos h, dif_pos (by simp; omega)]; ext; simp; omega
 · rw [dif_neg h, dif_neg h]
lemma zh2 {n : ℕ} (P : Fin (n + 1) → V2) (i j : Fin n) (hij : i.1 < j.1) (v : V2) :
  supp (fun k => P (zaz i j hij k)) v = supp P v := by
 apply le_antisymm
 · rw [supp, Finset.sup'_le_iff]; intro k _; exact zo P v _
 ·
  rw [supp, Finset.sup'_le_iff]; intro k _
  have h := zo (fun m => P (zaz i j hij m)) v (zaz i j hij k)
  rwa [zhk] at h
lemma zg6 {n : ℕ} (P : Fin (n + 1) → V2) (i j : Fin n) (hij : i.1 < j.1) :
  zp (fun k => P (zaz i j hij k)) +
   (zt (P i.castSucc) (P i.succ) + zt (P j.castSucc) (P j.succ)) =
  zp P +
   (zt (P i.castSucc) (P j.castSucc) + zt (P i.succ) (P j.succ)) := by
 unfold zp
 have hij_ne : i ≠ j := fun h => by rw [h] at hij; exact lt_irrefl _ hij
 rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
 have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ _⟩
 rw [← Finset.add_sum_erase _ _ hj_mem]
 conv_rhs =>
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase _ _ hj_mem]
 have hi_c : zaz i j hij i.castSucc = i.castSucc := by
  unfold zaz; rw [dif_neg]; simp
 have hi_s : zaz i j hij i.succ = j.castSucc := by
  unfold zaz; rw [dif_pos (by simp; omega)]; ext; simp
 have hj_c : zaz i j hij j.castSucc = i.succ := by
  unfold zaz; rw [dif_pos (by simp; omega)]; ext; simp
 have hj_s : zaz i j hij j.succ = j.succ := by
  unfold zaz; rw [dif_neg]; simp
 dsimp only
 rw [hi_c, hi_s, hj_c, hj_s]
 have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
   zt (P (zaz i j hij k.castSucc)) (P (zaz i j hij k.succ)) =
   ∑ k ∈ (Finset.univ.erase i).erase j, zt (P k.castSucc) (P k.succ) := by
  refine Finset.sum_bij
   (fun k _ => if h : i.1 < k.1 ∧ k.1 < j.1 then ⟨i.1 + j.1 - k.1, by omega⟩ else k)
   ?_ ?_ ?_ ?_
  ·
   intro k hk
   simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
   have hkj : k.1 ≠ j.1 := fun h => hk.1 (Fin.ext h)
   have hki : k.1 ≠ i.1 := fun h => hk.2 (Fin.ext h)
   split_ifs with h
   ·
    exact ⟨fun h0 => by have := congrArg Fin.val h0; simp at this; omega,
        fun h0 => by have := congrArg Fin.val h0; simp at this; omega⟩
   · exact hk
  ·
   intro a ha b hb h
   have hv := congrArg Fin.val h
   ext; split_ifs at hv <;> (try simp at hv) <;> omega
  ·
   intro k hk
   simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
   have hkj : k.1 ≠ j.1 := fun h => hk.1 (Fin.ext h)
   have hki : k.1 ≠ i.1 := fun h => hk.2 (Fin.ext h)
   by_cases h : i.1 < k.1 ∧ k.1 < j.1
   ·
    refine ⟨⟨i.1 + j.1 - k.1, by omega⟩, ?_, ?_⟩
    ·
     simp only [Finset.mem_erase, Finset.mem_univ, and_true]
     exact ⟨fun h0 => by have := congrArg Fin.val h0; simp at this; omega,
         fun h0 => by have := congrArg Fin.val h0; simp at this; omega⟩
    · ext; rw [dif_pos (by simp; omega)]; simp; omega
   ·
    refine ⟨k, by simp [Finset.mem_erase, hk.1, hk.2], ?_⟩
    rw [dif_neg h]
  ·
   intro k hk
   simp only [Finset.mem_erase, Finset.mem_univ, and_true, Fin.ext_iff] at hk
   by_cases h : i.1 < k.1 ∧ k.1 < j.1
   ·
    rw [dif_pos h]
    have h1 : zaz i j hij k.castSucc = (⟨i.1 + j.1 - k.1, by omega⟩ : Fin n).succ := by
     unfold zaz; rw [dif_pos (by simp; omega)]; ext; simp; omega
    have h2 : zaz i j hij k.succ = (⟨i.1 + j.1 - k.1, by omega⟩ : Fin n).castSucc := by
     unfold zaz; rw [dif_pos (by simp; omega)]; ext; simp; omega
    rw [h1, h2, zgp]
   ·
    rw [dif_neg h]
    have h1 : zaz i j hij k.castSucc = k.castSucc := by
     unfold zaz; rw [dif_neg]; simp; omega
    have h2 : zaz i j hij k.succ = k.succ := by
     unfold zaz; rw [dif_neg]; simp; omega
    rw [h1, h2]
 linarith
theorem zf5 {N : ℕ} (P : Fin (N + 2) → V2)
  (hEsc : z5 P)
  (hMinLen : ∀ Q : Fin (N + 2) → V2, z5 Q → zp P ≤ zp Q)
  (hExt : ∀ k, ∃ u : V2, ∀ j ≠ k, dot2 (P j) u < dot2 (P k) u)
  (i j : Fin (N + 1)) (hij : i.1 + 1 < j.1)
  (s t : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
  (hX : add2 (zas (1 - s) (P i.castSucc)) (zas s (P i.succ)) =
     add2 (zas (1 - t) (P j.castSucc)) (zas t (P j.succ))) :
  False := by
 let X : V2 := add2 (zas (1 - s) (P i.castSucc)) (zas s (P i.succ))
 have hdist1 : zt (P i.castSucc) X + zt X (P i.succ) = zt (P i.castSucc) (P i.succ) := by
  unfold X zt zn ze add2 zas
  set dx := (P i.castSucc).1 - (P i.succ).1
  set dy := (P i.castSucc).2 - (P i.succ).2
  have e1 : ((P i.castSucc).1 - ((1 - s) * (P i.castSucc).1 + s * (P i.succ).1)) ^ 2 +
       ((P i.castSucc).2 - ((1 - s) * (P i.castSucc).2 + s * (P i.succ).2)) ^ 2 =
       s ^ 2 * (dx ^ 2 + dy ^ 2) := by dsimp [dx, dy]; ring
  have e2 : (((1 - s) * (P i.castSucc).1 + s * (P i.succ).1) - (P i.succ).1) ^ 2 +
       (((1 - s) * (P i.castSucc).2 + s * (P i.succ).2) - (P i.succ).2) ^ 2 =
       (1 - s) ^ 2 * (dx ^ 2 + dy ^ 2) := by dsimp [dx, dy]; ring
  rw [e1, e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (le_of_lt hs0), Real.sqrt_sq (by linarith)]
  ring
 have hdist2 : zt (P j.castSucc) X + zt X (P j.succ) = zt (P j.castSucc) (P j.succ) := by
  change zt (P j.castSucc) (add2 (zas (1 - s) (P i.castSucc)) (zas s (P i.succ))) +
      zt (add2 (zas (1 - s) (P i.castSucc)) (zas s (P i.succ))) (P j.succ) = _
  rw [hX]
  unfold zt zn ze add2 zas
  set dx := (P j.castSucc).1 - (P j.succ).1
  set dy := (P j.castSucc).2 - (P j.succ).2
  have e1 : ((P j.castSucc).1 - ((1 - t) * (P j.castSucc).1 + t * (P j.succ).1)) ^ 2 +
       ((P j.castSucc).2 - ((1 - t) * (P j.castSucc).2 + t * (P j.succ).2)) ^ 2 =
       t ^ 2 * (dx ^ 2 + dy ^ 2) := by dsimp [dx, dy]; ring
  have e2 : (((1 - t) * (P j.castSucc).1 + t * (P j.succ).1) - (P j.succ).1) ^ 2 +
       (((1 - t) * (P j.castSucc).2 + t * (P j.succ).2) - (P j.succ).2) ^ 2 =
       (1 - t) ^ 2 * (dx ^ 2 + dy ^ 2) := by dsimp [dx, dy]; ring
  rw [e1, e2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (le_of_lt ht0), Real.sqrt_sq (by linarith)]
  ring
 have hnc : zh (sub2 (P i.castSucc) X) (sub2 (P j.castSucc) X) ≠ 0 := by
  intro h0
  have hcol : zh (sub2 (P i.succ) (P i.castSucc)) (sub2 (P j.castSucc) (P i.castSucc)) = 0 := by
   have hcalc : zh (sub2 (P i.castSucc) X) (sub2 (P j.castSucc) X) =
     (-s) * zh (sub2 (P i.succ) (P i.castSucc)) (sub2 (P j.castSucc) (P i.castSucc)) := by
    dsimp [X, zh, sub2, add2, zas]; ring
   rw [hcalc] at h0
   exact (mul_eq_zero.mp h0).resolve_left (by linarith)
  exact zbv P hExt
   (by intro h; have := congrArg Fin.val h; simp at this)
   (by intro h; have := congrArg Fin.val h; simp at this; omega)
   (by intro h; have := congrArg Fin.val h; simp at this; omega)
   hcol
 have hlt1 : zt (P i.castSucc) (P j.castSucc) < zt (P i.castSucc) X + zt X (P j.castSucc) :=
  zfo hnc
 have hle2 : zt (P i.succ) (P j.succ) ≤ zt (P i.succ) X + zt X (P j.succ) :=
  zbc _ _ _
 have hQ_len := zg6 P i j (by omega)
 have hQ_esc : z5 (fun k => P (zaz i j (by omega) k)) :=
  zgd (fun v => le_of_eq (zh2 P i j (by omega) v).symm) hEsc
 have hmin := hMinLen _ hQ_esc
 rw [zgp X (P j.castSucc)] at hlt1
 rw [zgp (P i.succ) X] at hle2
 linarith
private def z1 (v : V2) : ℝ := Complex.arg ⟨v.1, v.2⟩
private lemma zb9 {v : V2} (hv : v ≠ (0, 0)) : (⟨v.1, v.2⟩ : ℂ) ≠ 0 := by
 intro h; apply hv; exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
theorem ze0 {m : ℕ} [NeZero m] (hm : 3 ≤ m) (P : Fin m → V2)
  (hExt : ∀ k, ∃ u : V2, ∀ j ≠ k, dot2 (P j) u < dot2 (P k) u) :
  ∃ (e : Fin m ≃ Fin m), zae m (P ∘ e) := by
 classical
 let O : V2 := ((∑ k : Fin m, (P k).1) / (m : ℝ), (∑ k : Fin m, (P k).2) / (m : ℝ))
 have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
 have hOdot : ∀ u : V2, dot2 O u = (∑ j : Fin m, dot2 (P j) u) / (m : ℝ) := by
  intro u
  dsimp [O, dot2]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  ring
 have hO_lt : ∀ k : Fin m, ∃ u : V2, dot2 O u < dot2 (P k) u := by
  intro k
  obtain ⟨u, hu⟩ := hExt k
  refine ⟨u, ?_⟩
  have hsum : ∑ j : Fin m, dot2 (P j) u < (m : ℝ) * dot2 (P k) u := by
   have hle : ∀ j ∈ (Finset.univ : Finset (Fin m)), dot2 (P j) u ≤ dot2 (P k) u := by
    intro j _; by_cases h : j = k
    · rw [h]
    · exact le_of_lt (hu j h)
   have hex : ∃ j ∈ (Finset.univ : Finset (Fin m)), dot2 (P j) u < dot2 (P k) u := by
    let j0 : Fin m := ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hne : j0 ≠ k := by
     intro h; have hv := congrArg Fin.val h; dsimp [j0] at hv
     have hk := k.2
     by_cases h1 : k.1 + 1 < m
     · rw [Nat.mod_eq_of_lt h1] at hv; omega
     ·
      have hk1 : k.1 + 1 = m := by omega
      rw [hk1, Nat.mod_self] at hv; omega
    exact ⟨j0, Finset.mem_univ _, hu j0 hne⟩
   calc ∑ j : Fin m, dot2 (P j) u < ∑ _j : Fin m, dot2 (P k) u :=
      Finset.sum_lt_sum hle hex
    _ = (m : ℝ) * dot2 (P k) u := by simp
  rw [hOdot u, div_lt_iff₀ hm_pos]
  linarith
 have hneO : ∀ k : Fin m, sub2 (P k) O ≠ (0, 0) := by
  intro k h
  obtain ⟨u, hu⟩ := hO_lt k
  have heq : P k = O := Prod.ext (by dsimp [sub2] at h; linarith [congrArg Prod.fst h])
                  (by dsimp [sub2] at h; linarith [congrArg Prod.snd h])
  rw [heq] at hu; linarith
 have harg_inj : Function.Injective (fun k : Fin m => z1 (sub2 (P k) O)) := by
  intro j k harg
  by_contra hne
  let zj : ℂ := ⟨(sub2 (P j) O).1, (sub2 (P j) O).2⟩
  let zk : ℂ := ⟨(sub2 (P k) O).1, (sub2 (P k) O).2⟩
  have hzj : zj ≠ 0 := zb9 (hneO j)
  have hzk : zk ≠ 0 := zb9 (hneO k)
  have hray : ∃ r : ℝ, 0 < r ∧ sub2 (P j) O = zas r (sub2 (P k) O) := by
   refine ⟨‖zj‖ / ‖zk‖, div_pos (norm_pos_iff.mpr hzj) (norm_pos_iff.mpr hzk), ?_⟩
   have harg_eq : zj.arg = zk.arg := harg
   have hpolar : zj = (‖zj‖ / ‖zk‖ : ℝ) • zk := by
    have h1 := Complex.norm_mul_exp_arg_mul_I zj
    have h2 := Complex.norm_mul_exp_arg_mul_I zk
    have hzk_ne : (‖zk‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzk)
    calc zj = (‖zj‖ : ℂ) * Complex.exp (↑zk.arg * Complex.I) := by rw [← harg_eq, h1]
     _ = (((‖zj‖ / ‖zk‖ : ℝ) : ℂ)) * ((‖zk‖ : ℂ) * Complex.exp (↑zk.arg * Complex.I)) := by
       push_cast; field_simp [hzk_ne]
     _ = (‖zj‖ / ‖zk‖ : ℝ) • zk := by rw [h2, Complex.real_smul]
   apply Prod.ext
   · simpa [zj, zk, zas] using congrArg Complex.re hpolar
   · simpa [zj, zk, zas] using congrArg Complex.im hpolar
  obtain ⟨r, hr, hrel⟩ := hray
  rcases le_or_gt r 1 with hr1 | hr1
  ·
   obtain ⟨u, hu⟩ := hExt j
   have hk := hu k (Ne.symm hne)
   have hO_le : dot2 O u < dot2 (P j) u := by
    have hsum : ∑ i : Fin m, dot2 (P i) u < (m : ℝ) * dot2 (P j) u := by
     have h1 : ∑ i : Fin m, dot2 (P i) u < ∑ _i : Fin m, dot2 (P j) u :=
      Finset.sum_lt_sum (fun i _ => if h : i = j then le_of_eq (by rw [h]) else le_of_lt (hu i h)) ⟨k, Finset.mem_univ _, hk⟩
     simpa using h1
    rw [hOdot u, div_lt_iff₀ hm_pos]; linarith
   have hdot : dot2 (P j) u - dot2 O u = r * (dot2 (P k) u - dot2 O u) := by
    have h1 : (P j).1 - O.1 = r * ((P k).1 - O.1) := congrArg Prod.fst hrel
    have h2 : (P j).2 - O.2 = r * ((P k).2 - O.2) := congrArg Prod.snd hrel
    dsimp [dot2]; linear_combination u.1 * h1 + u.2 * h2
   nlinarith
  ·
   obtain ⟨u, hu⟩ := hExt k
   have hj := hu j hne
   have hO_le : dot2 O u < dot2 (P k) u := by
    have hsum : ∑ i : Fin m, dot2 (P i) u < (m : ℝ) * dot2 (P k) u := by
     have h1 : ∑ i : Fin m, dot2 (P i) u < ∑ _i : Fin m, dot2 (P k) u :=
      Finset.sum_lt_sum (fun i _ => if h : i = k then le_of_eq (by rw [h]) else le_of_lt (hu i h)) ⟨j, Finset.mem_univ _, hj⟩
     simpa using h1
    rw [hOdot u, div_lt_iff₀ hm_pos]; linarith
   have hdot : dot2 (P j) u - dot2 O u = r * (dot2 (P k) u - dot2 O u) := by
    have h1 : (P j).1 - O.1 = r * ((P k).1 - O.1) := congrArg Prod.fst hrel
    have h2 : (P j).2 - O.2 = r * ((P k).2 - O.2) := congrArg Prod.snd hrel
    dsimp [dot2]; linear_combination u.1 * h1 + u.2 * h2
   nlinarith
 let imgs : Finset ℝ := Finset.univ.image (fun k : Fin m => z1 (sub2 (P k) O))
 have hcard : imgs.card = m := by
  rw [Finset.card_image_of_injective _ harg_inj, Finset.card_univ, Fintype.card_fin]
 let ordIso : Fin m ≃o ↥imgs := imgs.orderIsoOfFin hcard
 let eFun : Fin m → Fin m := fun r => Classical.choose (Finset.mem_image.mp (ordIso r).2)
 have heFun_spec : ∀ r, z1 (sub2 (P (eFun r)) O) = (ordIso r).1 := fun r =>
  (Classical.choose_spec (Finset.mem_image.mp (ordIso r).2)).2
 have heFun_inj : Function.Injective eFun := by
  intro r1 r2 h
  have h1 : (ordIso r1).1 = (ordIso r2).1 := by rw [← heFun_spec, ← heFun_spec, h]
  exact ordIso.injective (Subtype.ext h1)
 let e : Fin m ≃ Fin m := Equiv.ofBijective eFun (Finite.injective_iff_bijective.mp heFun_inj)
 let V : Fin m → V2 := P ∘ e
 have hV_mono : StrictMono (fun r : Fin m => z1 (sub2 (V r) O)) := by
  intro a b hab
  change z1 (sub2 (P (eFun a)) O) < z1 (sub2 (P (eFun b)) O)
  rw [heFun_spec, heFun_spec]
  exact ordIso.strictMono hab
 have hCrossPos : ∀ r : Fin m, 0 < zh (sub2 (V r) O) (sub2 (V (zg r)) O) := by
  intro r
  let a := sub2 (V r) O
  let b := sub2 (V (zg r)) O
  let θa := z1 a
  let θb := z1 b
  have hdiff_to_cross : ∀ (x y : V2) (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)),
    (0 < z1 y - z1 x ∧ z1 y - z1 x < Real.pi) ∨
    (Real.pi < z1 x - z1 y) → 0 < zh x y := by
   intro x y hx hy hcond
   let zx : ℂ := ⟨x.1, x.2⟩
   let zy : ℂ := ⟨y.1, y.2⟩
   have hzx : zx ≠ 0 := zb9 hx
   have hzy : zy ≠ 0 := zb9 hy
   have hnx : 0 < ‖zx‖ := norm_pos_iff.mpr hzx
   have hny : 0 < ‖zy‖ := norm_pos_iff.mpr hzy
   have hx_eq : x.1 = ‖zx‖ * Real.cos (z1 x) ∧ x.2 = ‖zx‖ * Real.sin (z1 x) := by
    have := Complex.norm_mul_exp_arg_mul_I zx
    have hr := congrArg Complex.re this; have hi := congrArg Complex.im this
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
     Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at hr hi
    exact ⟨hr.symm, hi.symm⟩
   have hy_eq : y.1 = ‖zy‖ * Real.cos (z1 y) ∧ y.2 = ‖zy‖ * Real.sin (z1 y) := by
    have := Complex.norm_mul_exp_arg_mul_I zy
    have hr := congrArg Complex.re this; have hi := congrArg Complex.im this
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
     Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at hr hi
    exact ⟨hr.symm, hi.symm⟩
   have hcross_sin : zh x y = ‖zx‖ * ‖zy‖ * Real.sin (z1 y - z1 x) := by
    unfold zh
    rw [hx_eq.1, hx_eq.2, hy_eq.1, hy_eq.2, Real.sin_sub]; ring
   rw [hcross_sin]
   refine mul_pos (mul_pos hnx hny) ?_
   rcases hcond with ⟨h1, h2⟩ | h1
   · exact Real.sin_pos_of_pos_of_lt_pi h1 h2
   ·
    have h_lt : z1 x - z1 y < 2 * Real.pi := by
     have ha1 := Complex.neg_pi_lt_arg zx; have ha2 := Complex.arg_le_pi zx
     have hb1 := Complex.neg_pi_lt_arg zy; have hb2 := Complex.arg_le_pi zy
     dsimp [z1] at *; linarith
    have hsin : Real.sin (z1 y - z1 x) = Real.sin (z1 y - z1 x + 2 * Real.pi) :=
     (Real.sin_add_two_pi _).symm
    rw [hsin]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  by_cases hlast : r.1 + 1 < m
  ·
   have hsucc_eq : (zg r).1 = r.1 + 1 := Nat.mod_eq_of_lt hlast
   have hlt : θa < θb := hV_mono (by show r.1 < (zg r).1; omega)
   by_cases hgap : θb - θa < Real.pi
   · exact hdiff_to_cross a b (hneO _) (hneO _) (Or.inl ⟨by linarith, hgap⟩)
   ·
    exfalso
    have hθb_le : θb ≤ Real.pi := Complex.arg_le_pi _
    have hθa_le0 : θa ≤ 0 := by linarith
    have hall_nonpos : ∀ s : Fin m, zh a (sub2 (V s) O) ≤ 0 := by
     intro s
     let zs : ℂ := ⟨(sub2 (V s) O).1, (sub2 (V s) O).2⟩
     let za : ℂ := ⟨a.1, a.2⟩
     have ha_eq : a.1 = ‖za‖ * Real.cos θa ∧ a.2 = ‖za‖ * Real.sin θa := by
      have := Complex.norm_mul_exp_arg_mul_I za
      have hr := congrArg Complex.re this; have hi := congrArg Complex.im this
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
       Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at hr hi
      exact ⟨hr.symm, hi.symm⟩
     have hs_eq : (sub2 (V s) O).1 = ‖zs‖ * Real.cos (z1 (sub2 (V s) O)) ∧
            (sub2 (V s) O).2 = ‖zs‖ * Real.sin (z1 (sub2 (V s) O)) := by
      have := Complex.norm_mul_exp_arg_mul_I zs
      have hr := congrArg Complex.re this; have hi := congrArg Complex.im this
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
       Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at hr hi
      exact ⟨hr.symm, hi.symm⟩
     have hcr : zh a (sub2 (V s) O) = ‖za‖ * ‖zs‖ * Real.sin (z1 (sub2 (V s) O) - θa) := by
      unfold zh; rw [ha_eq.1, ha_eq.2, hs_eq.1, hs_eq.2, Real.sin_sub]; ring
     rw [hcr]
     refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
     by_cases hsr : s.1 ≤ r.1
     ·
      have hle : z1 (sub2 (V s) O) ≤ θa := hV_mono.monotone hsr
      have hgt : -Real.pi < z1 (sub2 (V s) O) - θa := by
       have := Complex.neg_pi_lt_arg zs; dsimp [z1] at *; linarith
      rw [← neg_nonneg, ← Real.sin_neg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
     ·
      have hge : (zg r).1 ≤ s.1 := by omega
      have hle : θb ≤ z1 (sub2 (V s) O) := hV_mono.monotone hge
      have hle_pi : z1 (sub2 (V s) O) ≤ Real.pi := Complex.arg_le_pi _
      have h1 : Real.pi ≤ z1 (sub2 (V s) O) - θa := by linarith
      have h2 : z1 (sub2 (V s) O) - θa ≤ 2 * Real.pi := by
       have hza : -Real.pi < za.arg := Complex.neg_pi_lt_arg za
       change -Real.pi < θa at hza
       linarith
      have hsin : Real.sin (z1 (sub2 (V s) O) - θa) =
        -Real.sin (z1 (sub2 (V s) O) - θa - Real.pi) := by
       rw [Real.sin_sub_pi]; ring
      rw [hsin, neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsum0 : ∑ s : Fin m, zh a (sub2 (V s) O) = 0 := by
     have hsumV1 : ∑ s : Fin m, (V s).1 = (m : ℝ) * O.1 := by
      have h1 : ∑ s : Fin m, (V s).1 = ∑ k : Fin m, (P k).1 :=
       Equiv.sum_comp e (fun k => (P k).1)
      rw [h1]; dsimp [O]; field_simp [ne_of_gt hm_pos]
     have hsumV2 : ∑ s : Fin m, (V s).2 = (m : ℝ) * O.2 := by
      have h1 : ∑ s : Fin m, (V s).2 = ∑ k : Fin m, (P k).2 :=
       Equiv.sum_comp e (fun k => (P k).2)
      rw [h1]; dsimp [O]; field_simp [ne_of_gt hm_pos]
     have hcalc : ∑ s : Fin m, zh a (sub2 (V s) O) =
       a.1 * (∑ s : Fin m, (V s).2 - (m : ℝ) * O.2) -
       a.2 * (∑ s : Fin m, (V s).1 - (m : ℝ) * O.1) := by
      simp only [zh, sub2, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
       Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
     rw [hcalc, hsumV1, hsumV2]; ring
    have hall0 : ∀ s : Fin m, zh a (sub2 (V s) O) = 0 := by
     intro s
     have hsum_le : ∑ t ∈ Finset.univ.erase s, zh a (sub2 (V t) O) ≤ 0 :=
      Finset.sum_nonpos fun t _ => hall_nonpos t
     have hsplit := Finset.add_sum_erase Finset.univ (fun t => zh a (sub2 (V t) O)) (Finset.mem_univ s)
     linarith [hall_nonpos s]
    obtain ⟨k0, k1, k2, h01, h12, h02⟩ : ∃ k0 k1 k2 : Fin m, k0 ≠ k1 ∧ k1 ≠ k2 ∧ k0 ≠ k2 :=
     ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by simp)⟩
    have hcol3 : zh (sub2 (P k1) (P k0)) (sub2 (P k2) (P k0)) = 0 := by
     have ha0 : a ≠ (0, 0) := hneO _
     have ha_nsq : a.1 ^ 2 + a.2 ^ 2 ≠ 0 := by
      intro h; exact ha0 (Prod.ext (by nlinarith [sq_nonneg a.2]) (by nlinarith [sq_nonneg a.1]))
     have h0 := hall0 (e.symm k0); simp only [V, Function.comp, Equiv.apply_symm_apply] at h0
     have h1 := hall0 (e.symm k1); simp only [V, Function.comp, Equiv.apply_symm_apply] at h1
     have h2 := hall0 (e.symm k2); simp only [V, Function.comp, Equiv.apply_symm_apply] at h2
     have hprod : (a.1 ^ 2 + a.2 ^ 2) * zh (sub2 (P k1) (P k0)) (sub2 (P k2) (P k0)) = 0 := by
      dsimp [zh, sub2] at h0 h1 h2 ⊢
      linear_combination
       (((P k1).1 - (P k0).1) * a.1 + ((P k1).2 - (P k0).2) * a.2) * (h2 - h0) -
       (((P k2).1 - (P k0).1) * a.1 + ((P k2).2 - (P k0).2) * a.2) * (h1 - h0)
     exact (mul_eq_zero.mp hprod).resolve_left ha_nsq
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    exact zbv P hExt h01 h12 h02 hcol3
  ·
   have hr_last : r.1 = m - 1 := by omega
   have hsucc0 : zg r = ⟨0, by omega⟩ := by
    ext; dsimp [zg]; rw [show r.1 + 1 = m by omega, Nat.mod_self]
   by_cases hgap : Real.pi < θa - θb
   · exact hdiff_to_cross a b (hneO _) (hneO _) (Or.inr hgap)
   ·
    exfalso
    have hall_nonneg : ∀ s : Fin m, 0 ≤ zh b (sub2 (V s) O) := by
     intro s
     let zs : ℂ := ⟨(sub2 (V s) O).1, (sub2 (V s) O).2⟩
     let zb : ℂ := ⟨b.1, b.2⟩
     have hb_eq : b.1 = ‖zb‖ * Real.cos θb ∧ b.2 = ‖zb‖ * Real.sin θb := by
      have := Complex.norm_mul_exp_arg_mul_I zb
      have hr := congrArg Complex.re this; have hi := congrArg Complex.im this
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
       Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at hr hi
      exact ⟨hr.symm, hi.symm⟩
     have hs_eq : (sub2 (V s) O).1 = ‖zs‖ * Real.cos (z1 (sub2 (V s) O)) ∧
            (sub2 (V s) O).2 = ‖zs‖ * Real.sin (z1 (sub2 (V s) O)) := by
      have := Complex.norm_mul_exp_arg_mul_I zs
      have hr := congrArg Complex.re this; have hi := congrArg Complex.im this
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
       Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at hr hi
      exact ⟨hr.symm, hi.symm⟩
     have hcr : zh b (sub2 (V s) O) = ‖zb‖ * ‖zs‖ * Real.sin (z1 (sub2 (V s) O) - θb) := by
      unfold zh; rw [hb_eq.1, hb_eq.2, hs_eq.1, hs_eq.2, Real.sin_sub]; ring
     rw [hcr]
     refine mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
     have h1 : θb ≤ z1 (sub2 (V s) O) := by
      have : zg r ≤ s := by rw [hsucc0]; exact Nat.zero_le _
      exact hV_mono.monotone this
     have h2 : z1 (sub2 (V s) O) ≤ θa :=
      hV_mono.monotone (by show s.1 ≤ r.1; omega)
     exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsum0 : ∑ s : Fin m, zh b (sub2 (V s) O) = 0 := by
     have hsumV1 : ∑ s : Fin m, (V s).1 = (m : ℝ) * O.1 := by
      have h1 : ∑ s : Fin m, (V s).1 = ∑ k : Fin m, (P k).1 :=
       Equiv.sum_comp e (fun k => (P k).1)
      rw [h1]; dsimp [O]; field_simp [ne_of_gt hm_pos]
     have hsumV2 : ∑ s : Fin m, (V s).2 = (m : ℝ) * O.2 := by
      have h1 : ∑ s : Fin m, (V s).2 = ∑ k : Fin m, (P k).2 :=
       Equiv.sum_comp e (fun k => (P k).2)
      rw [h1]; dsimp [O]; field_simp [ne_of_gt hm_pos]
     have hcalc : ∑ s : Fin m, zh b (sub2 (V s) O) =
       b.1 * (∑ s : Fin m, (V s).2 - (m : ℝ) * O.2) -
       b.2 * (∑ s : Fin m, (V s).1 - (m : ℝ) * O.1) := by
      simp only [zh, sub2, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
       Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
     rw [hcalc, hsumV1, hsumV2]; ring
    have hall0 : ∀ s : Fin m, zh b (sub2 (V s) O) = 0 := by
     intro s
     have hsum_ge : 0 ≤ ∑ t ∈ Finset.univ.erase s, zh b (sub2 (V t) O) :=
      Finset.sum_nonneg fun t _ => hall_nonneg t
     have hsplit := Finset.add_sum_erase Finset.univ (fun t => zh b (sub2 (V t) O)) (Finset.mem_univ s)
     linarith [hall_nonneg s]
    obtain ⟨k0, k1, k2, h01, h12, h02⟩ : ∃ k0 k1 k2 : Fin m, k0 ≠ k1 ∧ k1 ≠ k2 ∧ k0 ≠ k2 :=
     ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
      Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by simp), Fin.ne_of_val_ne (by simp)⟩
    have hcol3 : zh (sub2 (P k1) (P k0)) (sub2 (P k2) (P k0)) = 0 := by
     have hb0 : b ≠ (0, 0) := hneO _
     have hb_nsq : b.1 ^ 2 + b.2 ^ 2 ≠ 0 := by
      intro h; exact hb0 (Prod.ext (by nlinarith [sq_nonneg b.2]) (by nlinarith [sq_nonneg b.1]))
     have h0 := hall0 (e.symm k0); simp only [V, Function.comp, Equiv.apply_symm_apply] at h0
     have h1 := hall0 (e.symm k1); simp only [V, Function.comp, Equiv.apply_symm_apply] at h1
     have h2 := hall0 (e.symm k2); simp only [V, Function.comp, Equiv.apply_symm_apply] at h2
     have hprod : (b.1 ^ 2 + b.2 ^ 2) * zh (sub2 (P k1) (P k0)) (sub2 (P k2) (P k0)) = 0 := by
      dsimp [zh, sub2] at h0 h1 h2 ⊢
      linear_combination
       (((P k1).1 - (P k0).1) * b.1 + ((P k1).2 - (P k0).2) * b.2) * (h2 - h0) -
       (((P k2).1 - (P k0).1) * b.1 + ((P k2).2 - (P k0).2) * b.2) * (h1 - h0)
     exact (mul_eq_zero.mp hprod).resolve_left hb_nsq
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    exact zbv P hExt h01 h12 h02 hcol3
 refine ⟨e, hm, ?_⟩
 intro r s hsr hsr1
 let a := sub2 (V r) O
 let b := sub2 (V (zg r)) O
 let c := sub2 (V s) O
 have hD : 0 < zh a b := hCrossPos r
 let D := zh a b
 let α : ℝ := zh c b / D
 let β : ℝ := zh a c / D
 have hlin : c = add2 (zas α a) (zas β b) := by
  have hDne' : a.1 * b.2 - a.2 * b.1 ≠ 0 := ne_of_gt hD
  apply Prod.ext <;> dsimp [α, β, D, add2, zas, zh] <;>
  (rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hDne']; ring)
 have hcr_eq : zh (sub2 (V (zg r)) (V r)) (sub2 (V s) (V r)) = D * (1 - α - β) := by
  have h1 : sub2 (V (zg r)) (V r) = sub2 b a := by apply Prod.ext <;> dsimp [a, b, sub2] <;> ring
  have h2 : sub2 (V s) (V r) = sub2 c a := by apply Prod.ext <;> dsimp [a, c, sub2] <;> ring
  rw [h1, h2, hlin]
  dsimp [D, zh, sub2, add2, zas]; ring
 rw [hcr_eq]
 by_contra hle
 push Not at hle
 have hab1 : 1 ≤ α + β := by nlinarith
 by_cases hα : 0 < α
 ·
  by_cases hβ : 0 < β
  ·
   have hac_pos : 0 < zh a c := by
    have : zh a c = β * D := by dsimp [β]; exact (div_mul_cancel₀ _ (ne_of_gt hD)).symm
    nlinarith
   have hcb_pos : 0 < zh c b := by
    have : zh c b = α * D := by dsimp [α]; exact (div_mul_cancel₀ _ (ne_of_gt hD)).symm
    nlinarith
   have hcross_angle : ∀ (x y : V2) (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)),
     0 < zh x y →
     (z1 x < z1 y ∧ z1 y - z1 x < Real.pi) ∨
     (Real.pi < z1 x - z1 y) := by
    intro x y hx hy hpos
    let zx : ℂ := ⟨x.1, x.2⟩; let zy : ℂ := ⟨y.1, y.2⟩
    have hnx : 0 < ‖zx‖ := norm_pos_iff.mpr (zb9 hx)
    have hny : 0 < ‖zy‖ := norm_pos_iff.mpr (zb9 hy)
    have hx_eq : x.1 = ‖zx‖ * Real.cos (z1 x) ∧ x.2 = ‖zx‖ * Real.sin (z1 x) := by
     have := Complex.norm_mul_exp_arg_mul_I zx
     have hr := congrArg Complex.re this; have hi := congrArg Complex.im this
     simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at hr hi
     exact ⟨hr.symm, hi.symm⟩
    have hy_eq : y.1 = ‖zy‖ * Real.cos (z1 y) ∧ y.2 = ‖zy‖ * Real.sin (z1 y) := by
     have := Complex.norm_mul_exp_arg_mul_I zy
     have hr := congrArg Complex.re this; have hi := congrArg Complex.im this
     simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at hr hi
     exact ⟨hr.symm, hi.symm⟩
    have hsin : 0 < Real.sin (z1 y - z1 x) := by
     have hcr : zh x y = ‖zx‖ * ‖zy‖ * Real.sin (z1 y - z1 x) := by
      unfold zh; rw [hx_eq.1, hx_eq.2, hy_eq.1, hy_eq.2, Real.sin_sub]; ring
     rw [hcr] at hpos; nlinarith [mul_pos hnx hny]
    have hx1 := Complex.neg_pi_lt_arg zx; have hx2 := Complex.arg_le_pi zx
    have hy1 := Complex.neg_pi_lt_arg zy; have hy2 := Complex.arg_le_pi zy
    dsimp [z1] at *
    by_cases hlt : zx.arg < zy.arg
    ·
     left; refine ⟨hlt, ?_⟩
     by_contra hge; push Not at hge
     have h1 : Real.sin (zy.arg - zx.arg) = -Real.sin (zy.arg - zx.arg - Real.pi) := by
      rw [Real.sin_sub_pi]; ring
     have h2 : 0 ≤ Real.sin (zy.arg - zx.arg - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
     linarith
    ·
     right
     by_contra hle'; push Not at hle'
     have h1 : Real.sin (zy.arg - zx.arg) = -Real.sin (zx.arg - zy.arg) := by
      rw [← Real.sin_neg]; congr 1; ring
     have h2 : 0 ≤ Real.sin (zx.arg - zy.arg) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
     linarith
   have h1 := hcross_angle a b (hneO _) (hneO _) hD
   have h2 := hcross_angle a c (hneO _) (hneO _) hac_pos
   have h3 := hcross_angle c b (hneO _) (hneO _) hcb_pos
   by_cases hwrap : r.1 + 1 < m
   ·
    have hsr_ord : z1 a < z1 b := hV_mono (by show r.1 < (zg r).1; dsimp [zg]; rw [Nat.mod_eq_of_lt hwrap]; omega)
    have hba_lt : z1 b - z1 a < Real.pi := by
     rcases h1 with ⟨_, h⟩ | h <;> linarith [Real.pi_pos]
    have hlt_ac : z1 a < z1 c := by
     rcases h2 with ⟨h, _⟩ | h
     · exact h
     · rcases h3 with ⟨_, h3b⟩ | h3b <;> linarith [Real.pi_pos]
    have hlt_cb : z1 c < z1 b := by
     rcases h3 with ⟨h, _⟩ | h
     · exact h
     · rcases h2 with ⟨_, h2b⟩ | h2b <;> linarith [Real.pi_pos]
    have hr_lt_s : r < s := hV_mono.lt_iff_lt.mp hlt_ac
    have hs_lt_r1 : s < zg r := hV_mono.lt_iff_lt.mp hlt_cb
    have h1' : r.1 < s.1 := hr_lt_s
    have h2' : s.1 < (zg r).1 := hs_lt_r1
    dsimp [zg] at h2'; rw [Nat.mod_eq_of_lt hwrap] at h2'; omega
   ·
    have hsucc0 : zg r = ⟨0, by omega⟩ := by
     ext; dsimp [zg]; rw [show r.1 + 1 = m by omega, Nat.mod_self]
    have hbc_le : z1 b ≤ z1 c := hV_mono.monotone (by rw [hsucc0]; exact Nat.zero_le _)
    have hca_le : z1 c ≤ z1 a := hV_mono.monotone (by show s.1 ≤ r.1; omega)
    have h_ab : Real.pi < z1 a - z1 b := by
     rcases h1 with ⟨h, _⟩ | h <;> linarith [Real.pi_pos]
    have h2' : Real.pi < z1 a - z1 c := by rcases h2 with ⟨h, _⟩ | h <;> linarith [Real.pi_pos]
    have h3' : Real.pi < z1 c - z1 b := by rcases h3 with ⟨h, _⟩ | h <;> linarith [Real.pi_pos]
    have ha2 : z1 a ≤ Real.pi := Complex.arg_le_pi _
    have hb1 : -Real.pi < z1 b := Complex.neg_pi_lt_arg _
    linarith
  ·
   push Not at hβ
   have hα1 : 1 ≤ α := by linarith
   obtain ⟨u, hu⟩ := hExt (e r)
   have hs_lt : dot2 (V s) u < dot2 (V r) u := hu (e s) (fun h => hsr (e.injective h))
   have hr1_lt : dot2 (V (zg r)) u < dot2 (V r) u := by
    have hne : zg r ≠ r := by
     intro h; have hv := congrArg Fin.val h; dsimp [zg] at hv
     by_cases h1 : r.1 + 1 < m
     · rw [Nat.mod_eq_of_lt h1] at hv; omega
     · rw [show r.1 + 1 = m by omega, Nat.mod_self] at hv; omega
    exact hu (e (zg r)) (fun h => hne (e.injective h))
   have hO_lt_r : dot2 O u < dot2 (V r) u := by
    have hsum : ∑ i : Fin m, dot2 (P i) u < (m : ℝ) * dot2 (V r) u := by
     have hlt : ∑ i : Fin m, dot2 (P i) u < ∑ _i : Fin m, dot2 (V r) u :=
      Finset.sum_lt_sum (fun i _ => if h : i = e r then le_of_eq (by rw [h]; rfl) else le_of_lt (hu i h))
       ⟨e s, Finset.mem_univ _, hs_lt⟩
     simpa using hlt
    rw [hOdot u, div_lt_iff₀ hm_pos]; linarith
   have hdot : dot2 c u = α * dot2 a u + β * dot2 b u := by
    have h1 : c.1 = α * a.1 + β * b.1 := congrArg Prod.fst hlin
    have h2 : c.2 = α * a.2 + β * b.2 := congrArg Prod.snd hlin
    dsimp [dot2]; linear_combination u.1 * h1 + u.2 * h2
   have hda : dot2 a u = dot2 (V r) u - dot2 O u := by dsimp [a, dot2, sub2]; ring
   have hdb : dot2 b u = dot2 (V (zg r)) u - dot2 O u := by dsimp [b, dot2, sub2]; ring
   have hdc : dot2 c u = dot2 (V s) u - dot2 O u := by dsimp [c, dot2, sub2]; ring
   nlinarith
 ·
  push Not at hα
  have hβ1 : 1 ≤ β := by linarith
  obtain ⟨u, hu⟩ := hExt (e (zg r))
  have hs_lt : dot2 (V s) u < dot2 (V (zg r)) u := hu (e s) (fun h => hsr1 (e.injective h))
  have hr_lt : dot2 (V r) u < dot2 (V (zg r)) u := by
   have hne : r ≠ zg r := by
    intro h; have hv := congrArg Fin.val h; dsimp [zg] at hv
    by_cases h1 : r.1 + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · rw [show r.1 + 1 = m by omega, Nat.mod_self] at hv; omega
   exact hu (e r) (fun h => hne (e.injective h))
  have hO_lt_r1 : dot2 O u < dot2 (V (zg r)) u := by
   have hsum : ∑ i : Fin m, dot2 (P i) u < (m : ℝ) * dot2 (V (zg r)) u := by
    have hlt : ∑ i : Fin m, dot2 (P i) u < ∑ _i : Fin m, dot2 (V (zg r)) u :=
     Finset.sum_lt_sum (fun i _ => if h : i = e (zg r) then le_of_eq (by rw [h]; rfl) else le_of_lt (hu i h))
      ⟨e s, Finset.mem_univ _, hs_lt⟩
    simpa using hlt
   rw [hOdot u, div_lt_iff₀ hm_pos]; linarith
  have hdot : dot2 c u = α * dot2 a u + β * dot2 b u := by
   have h1 : c.1 = α * a.1 + β * b.1 := congrArg Prod.fst hlin
   have h2 : c.2 = α * a.2 + β * b.2 := congrArg Prod.snd hlin
   dsimp [dot2]; linear_combination u.1 * h1 + u.2 * h2
  have hda : dot2 a u = dot2 (V r) u - dot2 O u := by dsimp [a, dot2, sub2]; ring
  have hdb : dot2 b u = dot2 (V (zg r)) u - dot2 O u := by dsimp [b, dot2, sub2]; ring
  have hdc : dot2 c u = dot2 (V s) u - dot2 O u := by dsimp [c, dot2, sub2]; ring
  nlinarith
lemma zh1 (a b c : V2) : det3 a b c = det3 b c a := by
 unfold det3 zh sub2; ring
lemma zib (a b c d : V2) : det3 a b c + det3 a c d = det3 a b d + det3 b c d := by
 unfold det3 zh sub2; ring
lemma zc8 {m : ℕ} (i : Fin m) : zg (zaf i) = i := by
 have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i)
 ext; dsimp [zg, zaf]
 by_cases h : i.1 = 0
 · rw [h]; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel hm]
 ·
  have h1 : (i.1 + m - 1) % m = i.1 - 1 := by
   have : i.1 + m - 1 = (i.1 - 1) + m := by omega
   rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2]
lemma zhi {m : ℕ} (i : Fin m) : zaf (zg i) = i := by
 have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 i)
 ext; dsimp [zg, zaf]
 by_cases h : i.1 + 1 < m
 ·
  rw [Nat.mod_eq_of_lt h]
  have : i.1 + 1 + m - 1 = i.1 + m := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
 ·
  have h1 : i.1 + 1 = m := by omega
  rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
  omega
lemma zab {m : ℕ} (a b : Fin m) : zc a b < m :=
 Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a))
lemma za3 {m : ℕ} (a : Fin m) : zc a a = 0 := by
 unfold zc
 have : a.1 + m - a.1 = m := by omega
 rw [this, Nat.mod_self]
lemma zbs {m : ℕ} (a b : Fin m) : zc a b = 0 ↔ a = b := by
 unfold zc
 constructor
 ·
  intro h
  ext
  by_cases hle : a.1 ≤ b.1
  ·
   have : b.1 + m - a.1 = (b.1 - a.1) + m := by omega
   rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
   omega
  ·
   rw [Nat.mod_eq_of_lt (by omega)] at h
   omega
 · rintro rfl; exact za3 a
lemma zam {m : ℕ} {a b : Fin m} (h : a.1 ≤ b.1) : zc a b = b.1 - a.1 := by
 unfold zc
 have : b.1 + m - a.1 = (b.1 - a.1) + m := by omega
 rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
lemma zal {m : ℕ} {a b : Fin m} (h : b.1 < a.1) : zc a b = b.1 + m - a.1 := by
 unfold zc; exact Nat.mod_eq_of_lt (by omega)
private lemma zba {a b m : ℕ} (ha : a < m) (hb : b < m) (hge : m ≤ a + b) :
  (a + b) % m = a + b - m := by
 have : a + b = (a + b - m) + m := by omega
 conv_lhs => rw [this]
 rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
lemma zbi {m : ℕ} (a b : Fin m) :
  zc a (zg b) = (zc a b + 1) % m := by
 have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a)
 dsimp only [zc, zg]
 by_cases hb : b.1 + 1 < m
 ·
  rw [Nat.mod_eq_of_lt hb]
  have : b.1 + 1 + m - a.1 = (b.1 + m - a.1) + 1 := by omega
  rw [this, Nat.add_mod (b.1 + m - a.1) 1 m, Nat.add_mod ((b.1 + m - a.1) % m) 1 m,
   Nat.mod_mod (b.1 + m - a.1) m]
 ·
  have hb1 : b.1 + 1 = m := by omega
  rw [hb1, Nat.mod_self]
  have : 0 + m - a.1 = m - a.1 := by omega
  have h2 : (b.1 + m - a.1) + 1 = (m - a.1) + m := by omega
  rw [this, ← Nat.add_mod_right (m - a.1) m, ← h2,
   Nat.add_mod (b.1 + m - a.1) 1 m, Nat.add_mod ((b.1 + m - a.1) % m) 1 m,
   Nat.mod_mod (b.1 + m - a.1) m]
lemma zfw {m : ℕ} (a b : Fin m) :
  zc (zaf a) b = (zc a b + 1) % m := by
 have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 a)
 dsimp only [zc, zaf]
 by_cases ha : a.1 = 0
 ·
  rw [ha]
  have h1 : (0 + m - 1) % m = m - 1 := by simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
  rw [h1]
  have h2 : b.1 + m - (m - 1) = b.1 + 1 := by omega
  have h3 : b.1 + m - 0 = b.1 + m := by omega
  rw [h2, h3, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
 ·
  have h1 : (a.1 + m - 1) % m = a.1 - 1 := by
   have : a.1 + m - 1 = (a.1 - 1) + m := by omega
   rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  have h2 : b.1 + m - (a.1 - 1) = (b.1 + m - a.1) + 1 := by omega
  rw [h2, Nat.add_mod (b.1 + m - a.1) 1 m, Nat.add_mod ((b.1 + m - a.1) % m) 1 m,
   Nat.mod_mod (b.1 + m - a.1) m]
lemma zcr {m : ℕ} (a b c : Fin m) (h : zc a b = zc a c) : b = c := by
 ext
 by_cases hab : a.1 ≤ b.1 <;> by_cases hac : a.1 ≤ c.1
 · rw [zam hab, zam hac] at h; omega
 · rw [zam hab, zal (by omega)] at h; omega
 · rw [zal (by omega), zam hac] at h; omega
 · rw [zal (by omega), zal (by omega)] at h; omega
lemma za0 {m : ℕ} (a b c : Fin m) :
  (zc a b + zc b c) % m = zc a c := by
 by_cases hab : a.1 ≤ b.1 <;> by_cases hbc : b.1 ≤ c.1 <;> by_cases hac : a.1 ≤ c.1
 ·
  rw [zam hab, zam hbc, zam hac]
  rw [show b.1 - a.1 + (c.1 - b.1) = c.1 - a.1 by omega, Nat.mod_eq_of_lt (by omega)]
 · omega
 ·
  rw [zam hab, zal (by omega), zam hac]
  rw [show b.1 - a.1 + (c.1 + m - b.1) = (c.1 - a.1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
 ·
  rw [zam hab, zal (by omega), zal (by omega)]
  rw [show b.1 - a.1 + (c.1 + m - b.1) = c.1 + m - a.1 by omega, Nat.mod_eq_of_lt (by omega)]
 ·
  rw [zal (by omega), zam hbc, zam hac]
  rw [show b.1 + m - a.1 + (c.1 - b.1) = (c.1 - a.1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
 ·
  rw [zal (by omega), zam hbc, zal (by omega)]
  rw [show b.1 + m - a.1 + (c.1 - b.1) = c.1 + m - a.1 by omega, Nat.mod_eq_of_lt (by omega)]
 · omega
 ·
  rw [zal (by omega), zal (by omega), zal (by omega)]
  rw [show b.1 + m - a.1 + (c.1 + m - b.1) = (c.1 + m - a.1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
lemma zd5 : ∀ (m : ℕ) (V : Fin m → V2),
  zae m V →
  (∀ i : Fin m, ∃ u : V2, ∀ j : Fin m, j ≠ i → dot2 (V j) u < dot2 (V i) u) →
  ∀ a b c : Fin m, a < b → b < c → 0 < det3 (V a) (V b) (V c) := by
 intro m
 induction m with
 | zero => intro V hC; exact absurd hC.hm (by omega)
 | succ m' ih =>
  intro V hC hExt a b c hab hbc
  by_cases hm3 : m' + 1 = 3
  ·
   have hab' : a.1 < b.1 := hab
   have hbc' : b.1 < c.1 := hbc
   have hc' : c.1 < m' + 1 := c.2
   have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
   have hb1 : b = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
   have hc2 : c = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
   have hsucc : zg a = b := by
    ext; rw [ha0, hb1]; dsimp [zg]; rw [Nat.mod_eq_of_lt (by omega)]
   have hne1 : c ≠ a := by intro h; rw [ha0, hc2] at h; simp at h
   have hne2 : c ≠ zg a := by rw [hsucc]; intro h; rw [hb1, hc2] at h; simp at h
   have h := hC.strict_left a c hne1 hne2
   rw [hsucc] at h
   exact h
  ·
   have hm4 : 4 ≤ m' + 1 := by have := hC.hm; omega
   have hex_d : ∃ d : Fin (m' + 1), d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin (m' + 1))) ⊆ {a, b, c} := by
     intro x _
     by_cases h1 : x = a
     · simp [h1]
     ·
      by_cases h2 : x = b
      · simp [h2]
      · simp [hall x h1 h2]
    have hcard := Finset.card_le_card hsub
    have h3 : ({a, b, c} : Finset (Fin (m' + 1))).card ≤ 3 :=
     (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    simp at hcard; omega
   obtain ⟨d, hda, hdb, hdc⟩ := hex_d
   let V' : Fin m' → V2 := fun i => V (d.succAbove i)
   have hExt' : ∀ i : Fin m', ∃ u : V2, ∀ j : Fin m', j ≠ i → dot2 (V' j) u < dot2 (V' i) u := by
    intro i
    obtain ⟨u, hu⟩ := hExt (d.succAbove i)
    exact ⟨u, fun j hji => hu (d.succAbove j) (fun h => hji (Fin.succAbove_right_injective h))⟩
   have hC' : zae m' V' := by
    refine ⟨by omega, ?_⟩
    intro r s hsr hsr1
    set ra := d.succAbove r
    set r1a := d.succAbove (zg r)
    set sa := d.succAbove s
    have hne_sr : sa ≠ ra := fun h => hsr (Fin.succAbove_right_injective h)
    have hne_sr1 : sa ≠ r1a := fun h => hsr1 (Fin.succAbove_right_injective h)
    by_cases hsame : r1a = zg ra
    ·
     rw [show V' (zg r) = V r1a from rfl, show V' r = V ra from rfl, show V' s = V sa from rfl, hsame]
     exact hC.strict_left ra sa hne_sr (by rwa [← hsame])
    ·
     have hra : ra = zaf d := by
      ext
      have h1 : r.1 < m' := r.2
      have hd1 : d.1 < m' + 1 := d.2
      change (d.succAbove r).1 = (d.1 + (m' + 1) - 1) % (m' + 1)
      by_cases hr_lt : r.1 < d.1
      ·
       have hr_val : (d.succAbove r).1 = r.1 := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by show r.1 < d.1; exact hr_lt)]; rfl
       by_cases hlt2 : r.1 + 1 < d.1
       ·
        exfalso; apply hsame; ext
        have hcs : (zg r).1 = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
        have hv1 : (d.succAbove (zg r)).1 = r.1 + 1 := by
         rw [Fin.succAbove_of_castSucc_lt _ _ (by show (zg r).1 < d.1; omega)]; exact hcs
        change (d.succAbove (zg r)).1 = ((d.succAbove r).1 + 1) % (m' + 1)
        rw [hv1, hr_val, Nat.mod_eq_of_lt (by omega)]
       ·
        have hd_eq : r.1 + 1 = d.1 := by omega
        rw [hr_val]
        have : d.1 + (m' + 1) - 1 = r.1 + (m' + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      ·
       have hr_val : (d.succAbove r).1 = r.1 + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by show d.1 ≤ r.1; omega)]; rfl
       by_cases hr1_lt : r.1 + 1 < m'
       ·
        exfalso; apply hsame; ext
        have hcs : (zg r).1 = r.1 + 1 := Nat.mod_eq_of_lt hr1_lt
        have hv1 : (d.succAbove (zg r)).1 = r.1 + 2 := by
         rw [Fin.succAbove_of_le_castSucc _ _ (by show d.1 ≤ (zg r).1; omega)]; dsimp [Fin.succ]; omega
        change (d.succAbove (zg r)).1 = ((d.succAbove r).1 + 1) % (m' + 1)
        rw [hv1, hr_val, Nat.mod_eq_of_lt (by omega)]
       ·
        have hcs : (zg r).1 = 0 := by dsimp [zg]; rw [show r.1 + 1 = m' by omega, Nat.mod_self]
        by_cases hd0 : d.1 = 0
        · rw [hr_val, hd0]; simp [Nat.mod_eq_of_lt (by omega : m' < m' + 1)]; omega
        ·
         exfalso; apply hsame; ext
         have hv1 : (d.succAbove (zg r)).1 = 0 := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by show (zg r).1 < d.1; omega)]; exact hcs
         change (d.succAbove (zg r)).1 = ((d.succAbove r).1 + 1) % (m' + 1)
         rw [hv1, hr_val, show r.1 + 1 + 1 = m' + 1 by omega, Nat.mod_self]
     have hr1a : r1a = zg d := by
      ext
      have h1 : r.1 < m' := r.2
      have hd1 : d.1 < m' + 1 := d.2
      have hr_eq : (d.succAbove r).1 = (d.1 + (m' + 1) - 1) % (m' + 1) := congrArg Fin.val hra
      change (d.succAbove (zg r)).1 = (d.1 + 1) % (m' + 1)
      by_cases hd0 : d.1 = 0
      ·
       have hpred : (0 + (m' + 1) - 1) % (m' + 1) = m' := by
        simp [Nat.mod_eq_of_lt (by omega : m' < m' + 1)]
       rw [hd0] at hr_eq ⊢; rw [hpred] at hr_eq
       have hr_m : r.1 = m' - 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by show d.1 ≤ r.1; omega)] at hr_eq
        dsimp [Fin.succ] at hr_eq; omega
       have hcs : (zg r).1 = 0 := by dsimp [zg]; rw [show r.1 + 1 = m' by omega, Nat.mod_self]
       rw [Fin.succAbove_of_le_castSucc _ _ (by show d.1 ≤ (zg r).1; omega)]
       dsimp [Fin.succ]; rw [hcs, Nat.mod_eq_of_lt (by omega)]
      ·
       have hpred : (d.1 + (m' + 1) - 1) % (m' + 1) = d.1 - 1 := by
        have : d.1 + (m' + 1) - 1 = (d.1 - 1) + (m' + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
       rw [hpred] at hr_eq
       have hr_d : r.1 = d.1 - 1 := by
        by_cases hlt : r.1 < d.1
        ·
         rw [Fin.succAbove_of_castSucc_lt _ _ (by show r.1 < d.1; exact hlt)] at hr_eq
         dsimp [Fin.castSucc] at hr_eq; exact hr_eq
        ·
         rw [Fin.succAbove_of_le_castSucc _ _ (by show d.1 ≤ r.1; omega)] at hr_eq
         dsimp [Fin.succ] at hr_eq; omega
       by_cases hdm : d.1 < m'
       ·
        have hcs : (zg r).1 = d.1 := by dsimp [zg]; rw [show r.1 + 1 = d.1 by omega, Nat.mod_eq_of_lt hdm]
        rw [Fin.succAbove_of_le_castSucc _ _ (by show d.1 ≤ (zg r).1; omega)]
        dsimp [Fin.succ]; rw [hcs, Nat.mod_eq_of_lt (by omega)]
       ·
        have hdeq : d.1 = m' := by omega
        have hcs : (zg r).1 = 0 := by dsimp [zg]; rw [show r.1 + 1 = m' by omega, Nat.mod_self]
        rw [Fin.succAbove_of_castSucc_lt _ _ (by show (zg r).1 < d.1; omega)]
        dsimp [Fin.castSucc]; rw [hcs, hdeq, Nat.mod_self]
     set A := V ra; set B := V d; set C := V r1a; set S := V sa
     have hsa_d : sa ≠ d := Fin.succAbove_ne d s
     have hsucc_ra : zg ra = d := by rw [hra, zc8]
     have hrc_ne : r1a ≠ ra := by
      intro h
      have h1 : zg (zg ra) = ra := by rw [hsucc_ra, ← hr1a, h]
      have hd2 := zbi ra (zg ra)
      rw [h1, za3] at hd2
      have hd1 : zc ra (zg ra) = 1 := by
       rw [zbi, za3, zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [hd1, Nat.mod_eq_of_lt (by omega)] at hd2; omega
     have hcd_ne : r1a ≠ d := by
      rw [hr1a]; intro h
      have := zbi d d
      rw [h, za3, zero_add, Nat.mod_eq_of_lt (by omega)] at this; omega
     have hD : 0 < det3 A B C := by
      have h1 := hC.strict_left ra r1a hrc_ne (by rw [hsucc_ra]; exact hcd_ne)
      rw [hsucc_ra] at h1; exact h1
     have hABS : 0 < det3 A B S := by
      have h1 := hC.strict_left ra sa hne_sr (by rw [hsucc_ra]; exact hsa_d)
      rw [hsucc_ra] at h1; exact h1
     have hBCS : 0 < det3 B C S := by
      have h1 := hC.strict_left d sa hsa_d (by rwa [← hr1a])
      rwa [← hr1a] at h1
     change 0 < det3 A C S
     by_contra hle; push Not at hle
     set D := det3 A B C
     let α : ℝ := det3 B C S / D
     let β : ℝ := det3 A B S / D
     have hα : 0 < α := div_pos hBCS hD
     have hβ : 0 < β := div_pos hABS hD
     have h1ab : 0 ≤ 1 - α - β := by
      have hq := zib A B C S
      have hDne : D ≠ 0 := ne_of_gt hD
      have heq : 1 - α - β = -det3 A C S / D := by
       dsimp [α, β]; field_simp [hDne]; linarith
      rw [heq]; exact div_nonneg (by linarith) hD.le
     have hcomb1 : S.1 = (1 - α - β) * B.1 + α * A.1 + β * C.1 := by
      have hDne : D ≠ 0 := ne_of_gt hD
      dsimp [α, β, D, det3, zh, sub2] at hDne ⊢
      field_simp [hDne]; ring
     have hcomb2 : S.2 = (1 - α - β) * B.2 + α * A.2 + β * C.2 := by
      have hDne : D ≠ 0 := ne_of_gt hD
      dsimp [α, β, D, det3, zh, sub2] at hDne ⊢
      field_simp [hDne]; ring
     obtain ⟨u, hu⟩ := hExt sa
     have huA : dot2 A u < dot2 S u := hu ra hne_sr.symm
     have huB : dot2 B u < dot2 S u := hu d hsa_d.symm
     have huC : dot2 C u < dot2 S u := hu r1a hne_sr1.symm
     have hdot : dot2 S u = (1 - α - β) * dot2 B u + α * dot2 A u + β * dot2 C u := by
      dsimp [dot2]; rw [hcomb1, hcomb2]; ring
     nlinarith
   obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hda.symm
   obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq hdb.symm
   obtain ⟨c', hc'⟩ := Fin.exists_succAbove_eq hdc.symm
   have hab' : a' < b' := (Fin.succAbove_lt_succAbove_iff (p := d)).mp (by rwa [ha', hb'])
   have hbc' : b' < c' := (Fin.succAbove_lt_succAbove_iff (p := d)).mp (by rwa [hb', hc'])
   have hres := ih V' hC' hExt' a' b' c' hab' hbc'
   simpa [V', ha', hb', hc'] using hres
lemma zbb {m : ℕ} (V : Fin m → V2) (hC : zae m V)
  (hExt : ∀ i : Fin m, ∃ u : V2, ∀ j : Fin m, j ≠ i → dot2 (V j) u < dot2 (V i) u)
  {a b c : Fin m} (h1 : 0 < zc a b) (h2 : zc a b < zc a c) :
  0 < det3 (V a) (V b) (V c) := by
 have hab : a ≠ b := fun h => by subst h; simp [za3] at h1
 have hac : a ≠ c := fun h => by subst h; simp [za3] at h2
 have hbc : b ≠ c := fun h => by subst h; omega
 have hord : (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
  by_cases h1' : a.1 ≤ b.1 <;> by_cases h2' : a.1 ≤ c.1
  ·
   rw [zam h1'] at h1 h2; rw [zam h2'] at h2
   left; exact ⟨by show a.1 < b.1; omega, by show b.1 < c.1; omega⟩
  ·
   rw [zam h1'] at h1 h2; rw [zal (by omega)] at h2
   right; right; exact ⟨by show c.1 < a.1; omega, by show a.1 < b.1; omega⟩
  ·
   rw [zal (by omega)] at h1 h2; rw [zam h2'] at h2
   omega
  ·
   rw [zal (by omega)] at h1 h2; rw [zal (by omega)] at h2
   right; left; exact ⟨by show b.1 < c.1; omega, by show c.1 < a.1; omega⟩
 rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
 · exact zd5 m V hC hExt a b c h1 h2
 · rw [zh1]; exact zd5 m V hC hExt b c a h1 h2
 · rw [zh1, zh1]; exact zd5 m V hC hExt c a b h1 h2
lemma zfb {m : ℕ} (V : Fin m → V2) (hC : zae m V)
  (hExt : ∀ i : Fin m, ∃ u : V2, ∀ j : Fin m, j ≠ i → dot2 (V j) u < dot2 (V i) u)
  {a b c d : Fin m}
  (h1 : 0 < zc a b) (h2 : zc a b < zc a c) (h3 : zc a c < zc a d) :
  za1 (V a) (V c) (V b) (V d) := by
 have habc : 0 < det3 (V a) (V b) (V c) := zbb V hC hExt h1 h2
 have hacd : 0 < det3 (V a) (V c) (V d) := zbb V hC hExt (lt_trans h1 h2) h3
 have habd : 0 < det3 (V a) (V b) (V d) := zbb V hC hExt h1 (lt_trans h2 h3)
 have hbcd : 0 < det3 (V b) (V c) (V d) := by
  have hbc_d : zc b c = zc a c - zc a b := by
   have h := za0 a b c
   rcases lt_or_ge (zc a b + zc b c) m with hl | hg
   · rw [Nat.mod_eq_of_lt hl] at h; omega
   ·
    rw [zba (zab a b) (zab b c) hg] at h
    have := zab b c; omega
  have hbd_d : zc b d = zc a d - zc a b := by
   have h := za0 a b d
   rcases lt_or_ge (zc a b + zc b d) m with hl | hg
   · rw [Nat.mod_eq_of_lt hl] at h; omega
   ·
    rw [zba (zab a b) (zab b d) hg] at h
    have := zab b d; omega
  exact zbb V hC hExt (by omega) (by omega)
 set D := det3 (V a) (V b) (V c) + det3 (V a) (V c) (V d)
 have hD : 0 < D := by linarith
 have hq := zib (V a) (V b) (V c) (V d)
 let t : ℝ := det3 (V a) (V b) (V d) / D
 let s : ℝ := det3 (V a) (V b) (V c) / D
 refine ⟨t, s, div_pos habd hD, (div_lt_one hD).mpr (by linarith),
  div_pos habc hD, (div_lt_one hD).mpr (by linarith), ?_⟩
 have hDne : D ≠ 0 := ne_of_gt hD
 apply Prod.ext <;>
 (dsimp [t, s, add2, zas]; field_simp [hDne]; dsimp [D, det3, zh, sub2]; ring)
lemma zda {a b c d : V2} (h : za1 a b c d) :
  za1 a b d c := by
 obtain ⟨t, s, ht0, ht1, hs0, hs1, heq⟩ := h
 refine ⟨t, 1 - s, ht0, ht1, by linarith, by linarith, ?_⟩
 rw [heq]; apply Prod.ext <;> dsimp [add2, zas] <;> ring
theorem zdf {m : ℕ} (P : Fin (m + 1) → V2)
  (e : Fin (m + 1) ≃ Fin (m + 1))
  (hC : zae (m + 1) (P ∘ e))
  (hExt : ∀ i : Fin (m + 1), ∃ u : V2, ∀ j : Fin (m + 1), j ≠ i → dot2 (P (e j)) u < dot2 (P (e i)) u)
  (hNoCross : ∀ i j : Fin m, i.1 + 1 < j.1 →
   ¬ za1 (P i.castSucc) (P i.succ) (P j.castSucc) (P j.succ)) :
  ∀ k (hk : k ≤ m),
   ∃ L : Fin (m + 1),
    (∀ j : Fin (m + 1), j.1 ≤ k ↔ zc L (e.symm j) ≤ k) ∧
    (e.symm ⟨k, by omega⟩ = L ∨ zc L (e.symm ⟨k, by omega⟩) = k) := by
 let V : Fin (m + 1) → V2 := P ∘ e
 let p := e.symm
 have hVp : ∀ j : Fin (m + 1), V (p j) = P j := fun j => by simp [V, p]
 intro k
 induction k with
 | zero =>
  intro _
  refine ⟨e.symm 0, ?_, Or.inl rfl⟩
  intro j
  constructor
  · intro hj; have h0 : j = 0 := Fin.ext (by change j.1 = 0; omega); rw [h0, za3]
  ·
   intro hj
   have h0 : e.symm j = e.symm 0 := ((zbs (e.symm 0) (e.symm j)).mp (Nat.eq_zero_of_le_zero hj)).symm
   have hj0 : j = 0 := e.symm.injective h0; rw [hj0]; simp
 | succ k ih =>
  intro hk
  obtain ⟨L, hInt, hEnd⟩ := ih (by omega)
  set u := e.symm ⟨k + 1, by omega⟩
  set cur := e.symm ⟨k, by omega⟩
  have hu_out : k < zc L u := by
   by_contra hle; push Not at hle
   have h := (hInt ⟨k + 1, by omega⟩).mpr hle
   simp at h
  have hu_lt : zc L u < m + 1 := zab L u
  by_cases hR : zc L u = k + 1
  ·
   refine ⟨L, ?_, Or.inr hR⟩
   intro j
   constructor
   ·
    intro hj
    by_cases hjk : j.1 ≤ k
    · exact ((hInt j).mp hjk).trans (by omega)
    ·
     have heq : j = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
     rw [heq]; exact le_of_eq hR
   ·
    intro hj
    by_cases hjk : zc L (e.symm j) ≤ k
    · exact ((hInt j).mpr hjk).trans (by omega)
    ·
     have heq : zc L (e.symm j) = zc L u := by omega
     have hpj : e.symm j = u := zcr L (e.symm j) u heq
     have hj_eq : j = ⟨k + 1, by omega⟩ := e.symm.injective hpj
     rw [hj_eq]
  ·
   by_cases hL : zc L u = m
   ·
    refine ⟨u, ?_, Or.inl rfl⟩
    have hu_pred : u = zaf L := by
     apply zcr L
     have h1 : zc L (zaf L) = m := by
      have h3 := zbi L (zaf L)
      rw [zc8, za3] at h3
      have hlt := zab L (zaf L)
      by_cases h0 : zc L (zaf L) + 1 < m + 1
      · rw [Nat.mod_eq_of_lt h0] at h3; omega
      · omega
     omega
    intro j
    have hstep : zc u (e.symm j) = (zc L (e.symm j) + 1) % (m + 1) := by
     rw [hu_pred]; exact zfw L (e.symm j)
    constructor
    ·
     intro hj
     by_cases hjk : j.1 ≤ k
     ·
      have hle := (hInt j).mp hjk
      have hlt : zc L (e.symm j) + 1 < m + 1 := by omega
      rw [hstep, Nat.mod_eq_of_lt hlt]; omega
     ·
      have heq : j = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, za3]; exact Nat.zero_le _
    ·
     intro hj
     by_cases hj0 : zc u (e.symm j) = 0
     ·
      have hpj : e.symm j = u := ((zbs u (e.symm j)).mp hj0).symm
      have hjeq : j = ⟨k + 1, by omega⟩ := e.symm.injective hpj
      rw [hjeq]
     ·
      have hlt := zab L (e.symm j)
      by_cases hLm : zc L (e.symm j) = m
      · rw [hLm, Nat.mod_self] at hstep; omega
      ·
       have hlt1 : zc L (e.symm j) + 1 < m + 1 := by omega
       rw [Nat.mod_eq_of_lt hlt1] at hstep
       have hle : zc L (e.symm j) ≤ k := by omega
       exact ((hInt j).mpr hle).trans (by omega)
   ·
    exfalso
    have hu_mid1 : k + 1 < zc L u := by omega
    have hu_mid2 : zc L u < m := by omega
    let w1 : Fin (m + 1) := ⟨(L.1 + k + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩
    let w2 : Fin (m + 1) := zaf L
    have hw1_d : zc L w1 = k + 1 := by
     dsimp only [zc, w1]
     have hLlt : L.1 < m + 1 := L.2
     by_cases h1 : L.1 + k + 1 < m + 1
     ·
      rw [Nat.mod_eq_of_lt h1]
      have : L.1 + k + 1 + (m + 1) - L.1 = (k + 1) + (m + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     ·
      have hmod : (L.1 + k + 1) % (m + 1) = L.1 + k + 1 - (m + 1) := by
       have hsplit : L.1 + k + 1 = (L.1 + k + 1 - (m + 1)) + (m + 1) := by omega
       conv_lhs => rw [hsplit]
       rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have : L.1 + k + 1 - (m + 1) + (m + 1) - L.1 = k + 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    have hw2_d : zc L w2 = m := by
     have h3 := zbi L (zaf L)
     rw [zc8, za3] at h3
     have hlt := zab L (zaf L)
     by_cases h0 : zc L (zaf L) + 1 < m + 1
     · rw [Nat.mod_eq_of_lt h0] at h3; omega
     · show zc L (zaf L) = m; omega
    let t1 := e w1
    let t2 := e w2
    have ht1_ge : k + 2 ≤ t1.1 := by
     have hnotk : ¬ t1.1 ≤ k := by
      intro hle
      have := (hInt t1).mp hle
      simp [t1, p, hw1_d] at this
     have hne : t1.1 ≠ k + 1 := by
      intro heq
      have : w1 = u := by
       have h1 : p t1 = w1 := by simp [t1, p]
       rw [← h1]; congr 1; exact Fin.ext heq
      rw [this] at hw1_d; omega
     omega
    have ht2_ge : k + 2 ≤ t2.1 := by
     have hnotk : ¬ t2.1 ≤ k := by
      intro hle
      have := (hInt t2).mp hle
      have hm_le : m ≤ k := by simpa [t2, p, hw2_d] using this
      omega
     have hne : t2.1 ≠ k + 1 := by
      intro heq
      have : w2 = u := by
       have h1 : p t2 = w2 := by simp [t2, p]
       rw [← h1]; congr 1; exact Fin.ext heq
      rw [this] at hw2_d; omega
     omega
    let side (j : Fin (m + 1)) : Bool := decide (zc L (p j) < zc L u)
    have hs1 : side t1 = true := by simp [side, t1, p, hw1_d, hu_mid1]
    have hs2 : side t2 = false := by simp [side, t2, p, hw2_d]; omega
    have hex_step : ∃ r : Fin m, k + 2 ≤ r.1 ∧ side r.castSucc ≠ side r.succ := by
     have hchange : ∀ (a b : Fin (m + 1)), a.1 ≤ b.1 → k + 2 ≤ a.1 → side a ≠ side b →
       ∃ r : Fin m, a.1 ≤ r.1 ∧ r.1 < b.1 ∧ side r.castSucc ≠ side r.succ := by
      intro a b hab ha hne
      obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + d := ⟨b.1 - a.1, by omega⟩
      induction d generalizing b with
      | zero =>
       have : a = b := Fin.ext (by omega)
       exact absurd rfl (by rwa [this] at hne)
      | succ d ihd =>
       have hb_lt : b.1 < m + 1 := b.2
       let prev : Fin (m + 1) := ⟨a.1 + d, by omega⟩
       by_cases hsp : side prev = side b
       ·
        obtain ⟨r, hr1, hr2, hrs⟩ := ihd prev (by dsimp [prev]; omega) (by rw [hsp]; exact hne) (by rfl)
        exact ⟨r, hr1, by dsimp [prev] at hr2; omega, hrs⟩
       ·
        refine ⟨⟨a.1 + d, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
        have hc1 : (⟨a.1 + d, by omega⟩ : Fin m).castSucc = prev := Fin.ext rfl
        have hc2 : (⟨a.1 + d, by omega⟩ : Fin m).succ = b := Fin.ext (by simp; omega)
        rw [hc1, hc2]; exact hsp
     rcases le_or_gt t1.1 t2.1 with h12 | h21
     ·
      obtain ⟨r, hr1, _, hrs⟩ := hchange t1 t2 h12 ht1_ge (by rw [hs1, hs2]; decide)
      exact ⟨r, by omega, hrs⟩
     ·
      obtain ⟨r, hr1, _, hrs⟩ := hchange t2 t1 (by omega) ht2_ge (by rw [hs1, hs2]; decide)
      exact ⟨r, by omega, hrs⟩
    obtain ⟨r, hr_ge, hrs⟩ := hex_step
    have hr_c_gt : k < zc L (p r.castSucc) := by
     by_contra hle; push Not at hle
     have := (hInt r.castSucc).mpr hle; simp at this; omega
    have hr_s_gt : k < zc L (p r.succ) := by
     by_contra hle; push Not at hle
     have := (hInt r.succ).mpr hle; simp at this; omega
    have hr_c_ne : zc L (p r.castSucc) ≠ zc L u := by
     intro heq
     have hp := zcr L _ _ heq
     have := congrArg Fin.val (p.injective hp); simp at this; omega
    have hr_s_ne : zc L (p r.succ) ≠ zc L u := by
     intro heq
     have hp := zcr L _ _ heq
     have := congrArg Fin.val (p.injective hp); simp at this; omega
    have hcur_le : zc L cur ≤ k := by
     rcases hEnd with h | h
     · change cur = L at h; rw [h, za3]; omega
     · exact le_of_eq h
    have hcross : za1 (V cur) (V u) (V (p r.castSucc)) (V (p r.succ)) := by
     have hord_cross : ∀ x y : Fin (m + 1),
       k < zc L x → zc L x < zc L u →
       zc L u < zc L y →
       za1 (V cur) (V u) (V x) (V y) := by
      intro x y hx1 hx2 hy1
      have hcur_d : ∀ z : Fin (m + 1), zc L cur ≤ zc L z →
        zc cur z = zc L z - zc L cur := by
       intro z hz
       have h := za0 L cur z
       rcases lt_or_ge (zc L cur + zc cur z) (m + 1) with hl | hg
       · rw [Nat.mod_eq_of_lt hl] at h; omega
       ·
        rw [zba (zab L cur) (zab cur z) hg] at h
        have := zab cur z; omega
      have dx := hcur_d x (by omega)
      have du := hcur_d u (by omega)
      have dy := hcur_d y (by omega)
      exact zfb V hC hExt (by omega) (by omega) (by omega)
     rcases hsc : side r.castSucc with _ | _
     ·
      have hss : side r.succ = true := by
       cases h : side r.succ <;> simp_all
      simp only [side, decide_eq_false_iff_not, not_lt] at hsc
      simp only [side, decide_eq_true_eq] at hss
      exact zda (hord_cross (p r.succ) (p r.castSucc) hr_s_gt hss (by omega))
     ·
      have hss : side r.succ = false := by
       cases h : side r.succ <;> simp_all
      simp only [side, decide_eq_true_eq] at hsc
      simp only [side, decide_eq_false_iff_not, not_lt] at hss
      exact hord_cross (p r.castSucc) (p r.succ) hr_c_gt hsc (by omega)
    have hk_fin : (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
    have hk_succ : (⟨k, by omega⟩ : Fin m).succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
    have hnc := hNoCross ⟨k, by omega⟩ r (by simp; omega)
    rw [hk_fin, hk_succ] at hnc
    rw [hVp, hVp, hVp, hVp] at hcross
    exact hnc hcross
theorem zh5 {m : ℕ} (P : Fin (m + 1) → V2)
  (e : Fin (m + 1) ≃ Fin (m + 1))
  (hC : zae (m + 1) (P ∘ e))
  (hExt : ∀ i : Fin (m + 1), ∃ u : V2, ∀ j : Fin (m + 1), j ≠ i → dot2 (P (e j)) u < dot2 (P (e i)) u)
  (hNoCross : ∀ i j : Fin m, i.1 + 1 < j.1 →
   ¬ za1 (P i.castSucc) (P i.succ) (P j.castSucc) (P j.succ)) :
  let v0 := e.symm 0
  let vm := e.symm (Fin.last m)
  let dM := zc v0 vm
  (∀ x y : Fin (m + 1), zc v0 x < zc v0 y → zc v0 y ≤ dM → e x < e y) ∧
  (∀ x y : Fin (m + 1), dM ≤ zc v0 x → zc v0 x < zc v0 y → e y < e x) := by
 intro v0 vm dM
 have hDeq := zdf P e hC hExt hNoCross
 have hstep : ∀ (x y : Fin (m + 1)), x ≠ y →
   ((zc v0 x < zc v0 y ∧ zc v0 y ≤ dM) → e x < e y) ∧
   ((dM ≤ zc v0 x ∧ zc v0 x < zc v0 y) → e y < e x) := by
  intro x y hxy
  constructor
  ·
   intro ⟨h1, h2⟩
   by_cases hym : y = vm
   ·
    subst hym
    have hlt : (e x).1 < m := by
     have hne : e x ≠ Fin.last m := fun h => hxy (e.injective (by simp [vm, h]))
     have hle := Nat.le_of_lt_succ (e x).2
     have : (e x).1 ≠ m := fun h => hne (Fin.ext h)
     omega
    show (e x).1 < (e vm).1; simp [vm]; exact hlt
   ·
    have hk : (e y).1 < m := by
     have hne : e y ≠ Fin.last m := fun h => hym (e.injective (by simp [vm, h]))
     have : (e y).1 ≠ m := fun h => hne (Fin.ext h)
     have := (e y).2; omega
    obtain ⟨L, hInt, hEnd⟩ := hDeq (e y).1 (by omega)
    have hy_eq : e.symm ⟨(e y).1, by omega⟩ = y := by
     have : (⟨(e y).1, by omega⟩ : Fin (m + 1)) = e y := Fin.ext rfl
     rw [this]; simp
    rw [hy_eq] at hEnd
    have hv0_in : zc L v0 ≤ (e y).1 := by
     have h0 := (hInt 0).mp (Nat.zero_le _)
     simpa [v0] using h0
    have hvm_out : (e y).1 < zc L vm := by
     by_contra hle; push Not at hle
     have h := (hInt (Fin.last m)).mpr hle
     simp [vm] at h; omega
    have hLvm_eq : zc L v0 + dM = zc L vm := by
     have h := za0 L v0 vm
     rcases lt_or_ge (zc L v0 + dM) (m + 1) with hl | hg
     · rw [Nat.mod_eq_of_lt hl] at h; exact h
     ·
      rw [zba (zab L v0) (zab v0 vm) hg] at h
      have hdM_lt : dM < m + 1 := zab v0 vm
      omega
    have hLx : zc L x = zc L v0 + zc v0 x := by
     have h := za0 L v0 x
     have hlt : zc L v0 + zc v0 x < m + 1 := by
      have := zab L vm; omega
     rw [Nat.mod_eq_of_lt hlt] at h; exact h.symm
    have hLy : zc L y = zc L v0 + zc v0 y := by
     have h := za0 L v0 y
     have hlt : zc L v0 + zc v0 y < m + 1 := by
      have := zab L vm; omega
     rw [Nat.mod_eq_of_lt hlt] at h; exact h.symm
    have hLy_le : zc L y ≤ (e y).1 := by
     rcases hEnd with h | h
     · rw [h, za3]; omega
     · omega
    have hLx_le : zc L x ≤ (e y).1 := by omega
    have hex_le : (e x).1 ≤ (e y).1 := by
     have := (hInt (e x)).mpr (by simpa using hLx_le)
     exact this
    have hne_val : (e x).1 ≠ (e y).1 := fun h => hxy (e.injective (Fin.ext h))
    show (e x).1 < (e y).1; omega
  ·
   intro ⟨h1, h2⟩
   by_cases hxm : x = vm
   ·
    subst hxm
    have hlt : (e y).1 < m := by
     have hne : e y ≠ Fin.last m := fun h => hxy (e.injective (by simp [vm, h])).symm
     have : (e y).1 ≠ m := fun h => hne (Fin.ext h)
     have := (e y).2; omega
    show (e y).1 < (e vm).1; simp [vm]; exact hlt
   ·
    have hk : (e x).1 < m := by
     have hne : e x ≠ Fin.last m := fun h => hxm (e.injective (by simp [vm, h]))
     have : (e x).1 ≠ m := fun h => hne (Fin.ext h)
     have := (e x).2; omega
    obtain ⟨L, hInt, hEnd⟩ := hDeq (e x).1 (by omega)
    have hx_eq : e.symm ⟨(e x).1, by omega⟩ = x := by
     have : (⟨(e x).1, by omega⟩ : Fin (m + 1)) = e x := Fin.ext rfl
     rw [this]; simp
    rw [hx_eq] at hEnd
    have hv0_in : zc L v0 ≤ (e x).1 := by
     simpa [v0] using (hInt 0).mp (Nat.zero_le _)
    have hvm_out : (e x).1 < zc L vm := by
     by_contra hle; push Not at hle
     have h := (hInt (Fin.last m)).mpr hle
     simp [vm] at h; omega
    have hLvm_eq : zc L v0 + dM = zc L vm := by
     have h := za0 L v0 vm
     rcases lt_or_ge (zc L v0 + dM) (m + 1) with hl | hg
     · rw [Nat.mod_eq_of_lt hl] at h; exact h
     ·
      rw [zba (zab L v0) (zab v0 vm) hg] at h
      have hdM_lt : dM < m + 1 := zab v0 vm
      omega
    have hLx_le : zc L x ≤ (e x).1 := by
     rcases hEnd with h | h
     · rw [h, za3]; omega
     · omega
    have hwrap_x : m + 1 ≤ zc L v0 + zc v0 x := by
     by_contra hlt; push Not at hlt
     have h := za0 L v0 x
     rw [Nat.mod_eq_of_lt hlt] at h; omega
    have hLx : zc L x = zc L v0 + zc v0 x - (m + 1) := by
     have h := za0 L v0 x
     rw [zba (zab L v0) (zab v0 x) hwrap_x] at h; exact h.symm
    have hLy : zc L y = zc L v0 + zc v0 y - (m + 1) := by
     have h := za0 L v0 y
     rw [zba (zab L v0) (zab v0 y) (by omega)] at h; exact h.symm
    have hLy_lt : zc L y < zc L v0 := by
     have := zab v0 y; omega
    have hey_le : (e y).1 ≤ (e x).1 := by
     exact (hInt (e y)).mpr (by simpa using (by omega : zc L y ≤ (e x).1))
    have hne_val : (e y).1 ≠ (e x).1 := fun h => hxy (e.injective (Fin.ext h)).symm
    show (e y).1 < (e x).1; omega
 exact ⟨fun x y h1 h2 => (hstep x y (fun h => by subst h; omega)).1 ⟨h1, h2⟩,
     fun x y h1 h2 => (hstep x y (fun h => by subst h; omega)).2 ⟨h1, h2⟩⟩
def zd (v : V2) : ℝ := v.1 / (zn v + v.2)
lemma zbz {r : ℝ} (hr : 0 < r) (v : V2) :
  zd (zas r v) = zd v := by
 unfold zd zas zn ze
 have hsq : (r * v.1) ^ 2 + (r * v.2) ^ 2 = r ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by ring
 rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
 have hmul : r * Real.sqrt (v.1 ^ 2 + v.2 ^ 2) + r * v.2 =
   r * (Real.sqrt (v.1 ^ 2 + v.2 ^ 2) + v.2) := by ring
 rw [hmul, mul_div_mul_left _ _ (ne_of_gt hr)]
lemma zc6 {u : V2} (hu : ze u = 1) (hpos : 0 < 1 + u.2) :
  u.1 = 2 * zd u / (1 + zd u ^ 2) ∧
  u.2 = (1 - zd u ^ 2) / (1 + zd u ^ 2) := by
 have hn : zn u = 1 := by unfold zn; rw [hu, Real.sqrt_one]
 have hcw : zd u = u.1 / (1 + u.2) := by unfold zd; rw [hn]
 have hne : 1 + u.2 ≠ 0 := ne_of_gt hpos
 have h1c : 1 + zd u ^ 2 = 2 / (1 + u.2) := by
  rw [hcw]; field_simp [hne]; unfold ze at hu; nlinarith
 have h1c_ne : 1 + zd u ^ 2 ≠ 0 := by positivity
 constructor
 · rw [h1c, hcw]; field_simp [hne]
 · rw [h1c, hcw]; field_simp [hne]; unfold ze at hu; nlinarith
lemma zdi {u v : V2} (hu : ze u = 1) (hv : ze v = 1)
  (hup : 0 < 1 + u.2) (hvp : 0 < 1 + v.2) :
  zh v u =
   2 * (zd v - zd u) * (1 + zd u * zd v) /
   ((1 + zd u ^ 2) * (1 + zd v ^ 2)) := by
 have ⟨hu1, hu2⟩ := zc6 hu hup
 have ⟨hv1, hv2⟩ := zc6 hv hvp
 have h1 : 1 + zd u ^ 2 ≠ 0 := by positivity
 have h2 : 1 + zd v ^ 2 ≠ 0 := by positivity
 unfold zh
 rw [hu1, hu2, hv1, hv2]
 field_simp [h1, h2]; ring
private lemma zan {u : V2} (hup : 0 < zn u + u.2) : 0 < zn u := by
 have h2 : |u.2| ≤ zn u := by
  unfold zn ze
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u.1])
 linarith [le_abs_self u.2]
private lemma zbf {u : V2} (hup : 0 < zn u + u.2) :
  let u' := zas (1 / zn u) u
  ze u' = 1 ∧ 0 < 1 + u'.2 := by
 have hun : 0 < zn u := zan hup
 have hne : zn u ≠ 0 := ne_of_gt hun
 constructor
 ·
  unfold ze zas
  have hsq : zn u ^ 2 = ze u := Real.sq_sqrt (by unfold ze; positivity)
  unfold ze at hsq; field_simp [hne]; linarith
 ·
  dsimp [zas]
  have : 1 + 1 / zn u * u.2 = (zn u + u.2) / zn u := by field_simp [hne]
  rw [this]; exact div_pos hup hun
lemma zev {u v : V2}
  (hup : 0 < zn u + u.2) (hvp : 0 < zn v + v.2)
  (hcr : 0 < zh v u)
  (hno : ¬ (0 < u.1 ∧ v.1 < 0)) :
  zd u < zd v := by
 have hun : 0 < zn u := zan hup
 have hvn : 0 < zn v := zan hvp
 let u' := zas (1 / zn u) u
 let v' := zas (1 / zn v) v
 have ⟨hu'1, hu'p⟩ := zbf hup
 have ⟨hv'1, hv'p⟩ := zbf hvp
 have hcw_u : zd u' = zd u := zbz (div_pos one_pos hun) u
 have hcw_v : zd v' = zd v := zbz (div_pos one_pos hvn) v
 have hcr' : 0 < zh v' u' := by
  have heq : zh v' u' = zh v u / (zn v * zn u) := by
   unfold zh u' v' zas; field_simp [ne_of_gt hun, ne_of_gt hvn]
  rw [heq]; exact div_pos hcr (mul_pos hvn hun)
 rw [zdi hu'1 hv'1 hu'p hv'p, hcw_u, hcw_v] at hcr'
 have hden : 0 < (1 + zd u ^ 2) * (1 + zd v ^ 2) := by positivity
 have hnum : 0 < 2 * (zd v - zd u) * (1 + zd u * zd v) := by
  rwa [div_pos_iff_of_pos_right hden] at hcr'
 by_contra hge; push Not at hge
 have hneg : 1 + zd u * zd v < 0 := by nlinarith
 have hmul : zd u * zd v < 0 := by linarith
 have hupos : 0 < zd u := by nlinarith
 have hvneg : zd v < 0 := by nlinarith
 have hu1 : 0 < u.1 := by
  unfold zd at hupos; exact (div_pos_iff_of_pos_right hup).mp hupos
 have hv1 : v.1 < 0 := by
  unfold zd at hvneg; exact (div_neg_iff.mp hvneg).elim (fun h => by linarith) (fun h => h.1)
 exact hno ⟨hu1, hv1⟩
lemma zbt {u v : V2}
  (hup : 0 < zn u + u.2) (hvp : 0 < zn v + v.2)
  (hlt : zd u < zd v)
  (hcr : zh v u ≤ 0) :
  u.1 < 0 ∧ 0 < v.1 := by
 have hun : 0 < zn u := zan hup
 have hvn : 0 < zn v := zan hvp
 let u' := zas (1 / zn u) u
 let v' := zas (1 / zn v) v
 have ⟨hu'1, hu'p⟩ := zbf hup
 have ⟨hv'1, hv'p⟩ := zbf hvp
 have hcw_u : zd u' = zd u := zbz (div_pos one_pos hun) u
 have hcw_v : zd v' = zd v := zbz (div_pos one_pos hvn) v
 have hcr' : zh v' u' ≤ 0 := by
  have heq : zh v' u' = zh v u / (zn v * zn u) := by
   unfold zh u' v' zas; field_simp [ne_of_gt hun, ne_of_gt hvn]
  rw [heq]; exact div_nonpos_of_nonpos_of_nonneg hcr (mul_pos hvn hun).le
 rw [zdi hu'1 hv'1 hu'p hv'p, hcw_u, hcw_v] at hcr'
 have hden : 0 < (1 + zd u ^ 2) * (1 + zd v ^ 2) := by positivity
 have hnum' : 2 * (zd v - zd u) * (1 + zd u * zd v) ≤ 0 := by
  have := (div_le_iff₀ hden).mp hcr'; linarith
 have hprod : 1 + zd u * zd v ≤ 0 := by nlinarith
 have hcu_neg : zd u < 0 := by nlinarith
 have hcv_pos : 0 < zd v := by nlinarith
 constructor
 · unfold zd at hcu_neg; exact (div_neg_iff.mp hcu_neg).elim (fun h => by linarith) (fun h => h.1)
 · unfold zd at hcv_pos; exact (div_pos_iff_of_pos_right hvp).mp hcv_pos
structure zbe (m : ℕ) (W : Fin (m + 1) → V2) : Prop where
 hm : 2 ≤ m
 hy0 : (W 0).2 = 0
 hym : (W (Fin.last m)).2 = 0
 hx : (W 0).1 < (W (Fin.last m)).1
 hy_nn : ∀ k : Fin (m + 1), 0 ≤ (W k).2
 strict_right : ∀ j : Fin m, ∀ k : Fin (m + 1),
  k ≠ j.castSucc → k ≠ j.succ →
  zh (sub2 (W j.succ) (W j.castSucc)) (sub2 (W k) (W j.castSucc)) < 0
def outN {m : ℕ} (W : Fin (m + 1) → V2) (j : Fin m) : V2 :=
 (-(sub2 (W j.succ) (W j.castSucc)).2, (sub2 (W j.succ) (W j.castSucc)).1)
lemma zea {m : ℕ} (W : Fin (m + 1) → V2) (j : Fin m) (x : V2) :
  dot2 (sub2 x (W j.castSucc)) (outN W j) =
   zh (sub2 (W j.succ) (W j.castSucc)) (sub2 x (W j.castSucc)) := by
 unfold outN dot2 zh sub2; dsimp; ring
lemma zcv {m : ℕ} (W : Fin (m + 1) → V2) (j : Fin m) :
  dot2 (W j.succ) (outN W j) = dot2 (W j.castSucc) (outN W j) := by
 have h : dot2 (sub2 (W j.succ) (W j.castSucc)) (outN W j) = 0 := by
  rw [zea]; unfold zh sub2; ring
 unfold dot2 sub2 at h; unfold dot2; linarith
lemma zdm {m : ℕ} {W : Fin (m + 1) → V2} (hW : zbe m W)
  (j : Fin m) (k : Fin (m + 1)) (hk1 : k ≠ j.castSucc) (hk2 : k ≠ j.succ) :
  dot2 (W k) (outN W j) < dot2 (W j.castSucc) (outN W j) := by
 have h := hW.strict_right j k hk1 hk2
 rw [← zea] at h
 unfold dot2 sub2 at h; unfold dot2; linarith
lemma zdn {m : ℕ} {W : Fin (m + 1) → V2} (hW : zbe m W)
  (j : Fin m) (k : Fin (m + 1)) :
  dot2 (W k) (outN W j) ≤ dot2 (W j.castSucc) (outN W j) := by
 by_cases h1 : k = j.castSucc
 · subst h1; exact le_rfl
 ·
  by_cases h2 : k = j.succ
  · subst h2; exact le_of_eq (zcv W j)
  · exact le_of_lt (zdm hW j k h1 h2)
lemma za8 {m : ℕ} {W : Fin (m + 1) → V2} (hW : zbe m W) (j : Fin m) :
  0 < zn (outN W j) + (outN W j).2 := by
 have hex : ∃ r : Fin (m + 1), (W r).2 = 0 ∧ r ≠ j.castSucc ∧ r ≠ j.succ := by
  by_cases h0 : (0 : Fin (m + 1)) ≠ j.castSucc
  ·
   refine ⟨0, hW.hy0, h0, ?_⟩
   intro h; have := congrArg Fin.val h; simp at this
  ·
   push Not at h0
   have hj0 : j.1 = 0 := by have := congrArg Fin.val h0; simp at this; omega
   refine ⟨Fin.last m, hW.hym, ?_, ?_⟩
   · intro h; have := congrArg Fin.val h; simp at this; have := hW.hm; omega
   · intro h; have := congrArg Fin.val h; simp at this; have := hW.hm; omega
 obtain ⟨r, hry, hr1, hr2⟩ := hex
 have hlt := zdm hW j r hr1 hr2
 have hnz : outN W j ≠ (0, 0) := by
  intro h0; rw [h0] at hlt; simp [dot2] at hlt
 have hnp : 0 < zn (outN W j) := by
  unfold zn ze; apply Real.sqrt_pos.mpr
  by_contra hle; push Not at hle
  have h1 : (outN W j).1 = 0 := by nlinarith [sq_nonneg (outN W j).1, sq_nonneg (outN W j).2]
  have h2 : (outN W j).2 = 0 := by nlinarith [sq_nonneg (outN W j).1, sq_nonneg (outN W j).2]
  exact hnz (Prod.ext h1 h2)
 by_contra hle; push Not at hle
 have hsq : zn (outN W j) ^ 2 = (outN W j).1 ^ 2 + (outN W j).2 ^ 2 := by
  unfold zn ze; exact Real.sq_sqrt (by positivity)
 have hx0 : (outN W j).1 = 0 := by nlinarith [sq_nonneg (outN W j).1]
 have hyneg : (outN W j).2 < 0 := by linarith
 unfold dot2 at hlt
 rw [hx0, hry] at hlt
 nlinarith [hW.hy_nn j.castSucc]
lemma zcg {m : ℕ} {W : Fin (m + 1) → V2} (hW : zbe m W)
  {j1 j2 : Fin m} (h12 : j1 < j2) :
  zd (outN W j1) < zd (outN W j2) := by
 have hadj : ∀ j : Fin m, (hj : j.1 + 1 < m) →
   zd (outN W j) < zd (outN W ⟨j.1 + 1, hj⟩) := by
  intro j hj
  let j' : Fin m := ⟨j.1 + 1, hj⟩
  have hcr : 0 < zh (outN W j') (outN W j) := by
   have h1 : j'.succ ≠ j.castSucc := by intro h; have := congrArg Fin.val h; simp [j'] at this; omega
   have h2 : j'.succ ≠ j.succ := by intro h; have := congrArg Fin.val h; simp [j'] at this
   have hlt := hW.strict_right j j'.succ h1 h2
   have heq : zh (outN W j') (outN W j) =
     -zh (sub2 (W j.succ) (W j.castSucc)) (sub2 (W j'.succ) (W j.castSucc)) := by
    have hmid : j'.castSucc = j.succ := Fin.ext rfl
    unfold outN zh sub2; rw [hmid]; dsimp; ring
   linarith
  apply zev (za8 hW j) (za8 hW j') hcr
  rintro ⟨hu1, hv1⟩
  let D := zh (outN W j') (outN W j)
  let lam := -(outN W j').1 / D
  let mu := (outN W j).1 / D
  have hlam : 0 < lam := div_pos (by linarith) hcr
  have hmu : 0 < mu := div_pos hu1 hcr
  have hDne : (outN W j').1 * (outN W j).2 - (outN W j').2 * (outN W j).1 ≠ 0 := ne_of_gt hcr
  have hcomb1 : lam * (outN W j).1 + mu * (outN W j').1 = 0 := by
   dsimp [lam, mu, D, zh]; field_simp [hDne]; ring
  have hcomb2 : lam * (outN W j).2 + mu * (outN W j').2 = -1 := by
   dsimp [lam, mu, D, zh]; field_simp [hDne]; ring
  have hle1 : dot2 (W 0) (outN W j) ≤ dot2 (W j.succ) (outN W j) := by
   rw [zcv]; exact zdn hW j 0
  have hmid : j'.castSucc = j.succ := Fin.ext rfl
  have hlt2 : dot2 (W 0) (outN W j') < dot2 (W j.succ) (outN W j') := by
   rw [← hmid]
   exact zdm hW j' 0 (by intro h; have := congrArg Fin.val h; simp [j'] at this)
    (by intro h; have := congrArg Fin.val h; simp [j'] at this)
  have hdot : dot2 (sub2 (W 0) (W j.succ)) (0, -1) =
    lam * (dot2 (W 0) (outN W j) - dot2 (W j.succ) (outN W j)) +
    mu * (dot2 (W 0) (outN W j') - dot2 (W j.succ) (outN W j')) := by
   unfold dot2 sub2
   linear_combination ((W 0).1 - (W j.succ).1) * hcomb1.symm +
    ((W 0).2 - (W j.succ).2) * hcomb2.symm
  have hneg : dot2 (sub2 (W 0) (W j.succ)) (0, -1) < 0 := by nlinarith
  unfold dot2 sub2 at hneg; rw [hW.hy0] at hneg
  linarith [hW.hy_nn j.succ]
 obtain ⟨d, hd⟩ : ∃ d, j2.1 = j1.1 + d + 1 := ⟨j2.1 - j1.1 - 1, by show j2.1 = _; have : j1.1 < j2.1 := h12; omega⟩
 induction d generalizing j2 with
 | zero =>
  have h2eq : j2 = ⟨j1.1 + 1, by omega⟩ := Fin.ext (by omega)
  rw [h2eq]; exact hadj j1 (by omega)
 | succ d ihd =>
  have hj2_lt : j2.1 < m := j2.2
  let mid : Fin m := ⟨j1.1 + d + 1, by omega⟩
  have hmid_val : mid.1 = j1.1 + d + 1 := rfl
  have h1 := ihd (j2 := mid) (by show j1.1 < mid.1; omega) hmid_val
  have h2 : j2 = ⟨mid.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [h2]
  exact lt_trans h1 (hadj mid (by omega))
lemma zhe {m : ℕ} {W : Fin (m + 1) → V2} (hW : zbe m W)
  {u : V2} (hup : 0 < zn u + u.2)
  {k : Fin (m + 1)} (hk : k.1 < m)
  (hatt : dot2 (W k) u = supp W u) :
  zd u ≤ zd (outN W ⟨k.1, hk⟩) := by
 let j : Fin m := ⟨k.1, hk⟩
 have hjk : j.castSucc = k := Fin.ext rfl
 have hcr : zh u (outN W j) ≤ 0 := by
  have hle : dot2 (W j.succ) u ≤ dot2 (W j.castSucc) u := by
   rw [hjk, hatt]; exact zo W u j.succ
  have heq : zh u (outN W j) = dot2 (W j.succ) u - dot2 (W j.castSucc) u := by
   unfold zh outN dot2 sub2; dsimp; ring
  linarith
 by_contra hlt; push Not at hlt
 have ⟨ho1, hu1⟩ := zbt (za8 hW j) hup hlt hcr
 have hex : ∃ r : Fin (m + 1), (W r).2 = 0 ∧ r ≠ j.castSucc ∧ r ≠ j.succ := by
  by_cases h0 : (0 : Fin (m + 1)) ≠ j.castSucc
  · exact ⟨0, hW.hy0, h0, by intro h; have := congrArg Fin.val h; simp at this⟩
  ·
   push Not at h0
   have hj0 : j.1 = 0 := by have := congrArg Fin.val h0; simp at this; omega
   exact ⟨Fin.last m, hW.hym,
    by intro h; have := congrArg Fin.val h; simp at this; have := hW.hm; omega,
    by intro h; have := congrArg Fin.val h; simp at this; have := hW.hm; omega⟩
 obtain ⟨r, hry, hr1, hr2⟩ := hex
 have hlt_o : dot2 (W r) (outN W j) < dot2 (W k) (outN W j) := by
  rw [← hjk]; exact zdm hW j r hr1 hr2
 have hle_u : dot2 (W r) u ≤ dot2 (W k) u := by rw [hatt]; exact zo W u r
 by_cases hcr0 : zh u (outN W j) = 0
 ·
  have hlam : 0 < u.1 / (-(outN W j).1) := div_pos hu1 (by linarith)
  set lam := u.1 / (-(outN W j).1)
  have hu_eq1 : u.1 = -lam * (outN W j).1 := by
   dsimp [lam]; field_simp [ne_of_lt ho1]
  have hu_eq2 : u.2 = -lam * (outN W j).2 := by
   unfold zh at hcr0
   have hne : (outN W j).1 ≠ 0 := ne_of_lt ho1
   dsimp [lam]; field_simp [hne]; linarith
  have hdot_u : dot2 (W r) u - dot2 (W k) u =
    -lam * (dot2 (W r) (outN W j) - dot2 (W k) (outN W j)) := by
   unfold dot2; rw [hu_eq1, hu_eq2]; ring
  nlinarith
 ·
  have hcr_neg : zh u (outN W j) < 0 := lt_of_le_of_ne hcr hcr0
  set D := -zh u (outN W j)
  have hD : 0 < D := by linarith
  let lam := u.1 / D
  let mu := -(outN W j).1 / D
  have hlam : 0 < lam := div_pos hu1 hD
  have hmu : 0 < mu := div_pos (by linarith) hD
  have hDne : D ≠ 0 := ne_of_gt hD
  have hcomb1 : lam * (outN W j).1 + mu * u.1 = 0 := by
   dsimp [lam, mu]; field_simp [hDne]; dsimp [D, zh]; ring
  have hcomb2 : lam * (outN W j).2 + mu * u.2 = -1 := by
   dsimp [lam, mu]; field_simp [hDne]; dsimp [D, zh]; ring
  have hdot : dot2 (sub2 (W r) (W k)) (0, -1) =
    lam * (dot2 (W r) (outN W j) - dot2 (W k) (outN W j)) +
    mu * (dot2 (W r) u - dot2 (W k) u) := by
   unfold dot2 sub2
   linear_combination ((W r).1 - (W k).1) * hcomb1.symm + ((W r).2 - (W k).2) * hcomb2.symm
  have hneg : dot2 (sub2 (W r) (W k)) (0, -1) < 0 := by nlinarith
  unfold dot2 sub2 at hneg; rw [hry] at hneg
  linarith [hW.hy_nn k]
lemma zhd {m : ℕ} {W : Fin (m + 1) → V2} (hW : zbe m W)
  {u : V2} (hup : 0 < zn u + u.2)
  {k : Fin (m + 1)} (hk : 0 < k.1)
  (hatt : dot2 (W k) u = supp W u) :
  zd (outN W ⟨k.1 - 1, by omega⟩) ≤ zd u := by
 let j : Fin m := ⟨k.1 - 1, by omega⟩
 have hjk : j.succ = k := Fin.ext (by dsimp [j]; omega)
 have hcr : zh (outN W j) u ≤ 0 := by
  have hle : dot2 (W j.castSucc) u ≤ dot2 (W j.succ) u := by
   rw [hjk, hatt]; exact zo W u j.castSucc
  have heq : zh (outN W j) u = dot2 (W j.castSucc) u - dot2 (W j.succ) u := by
   unfold zh outN dot2 sub2; dsimp; ring
  linarith
 by_contra hlt; push Not at hlt
 have ⟨hu1, ho1⟩ := zbt hup (za8 hW j) hlt hcr
 have hex : ∃ r : Fin (m + 1), (W r).2 = 0 ∧ r ≠ j.castSucc ∧ r ≠ j.succ := by
  by_cases h0 : (0 : Fin (m + 1)) ≠ j.castSucc
  · exact ⟨0, hW.hy0, h0, by intro h; have := congrArg Fin.val h; simp at this⟩
  ·
   push Not at h0
   have hj0 : j.1 = 0 := by have := congrArg Fin.val h0; simp at this; omega
   exact ⟨Fin.last m, hW.hym,
    by intro h; have := congrArg Fin.val h; simp at this; have := hW.hm; omega,
    by intro h; have := congrArg Fin.val h; simp at this; have := hW.hm; omega⟩
 obtain ⟨r, hry, hr1, hr2⟩ := hex
 have hlt_o : dot2 (W r) (outN W j) < dot2 (W k) (outN W j) := by
  rw [← hjk, zcv]; exact zdm hW j r hr1 hr2
 have hle_u : dot2 (W r) u ≤ dot2 (W k) u := by rw [hatt]; exact zo W u r
 by_cases hcr0 : zh (outN W j) u = 0
 ·
  set lam := (-u.1) / (outN W j).1
  have hlam : 0 < lam := div_pos (by linarith) ho1
  have hu_eq1 : u.1 = -lam * (outN W j).1 := by
   dsimp [lam]; field_simp [ne_of_gt ho1]
  have hu_eq2 : u.2 = -lam * (outN W j).2 := by
   unfold zh at hcr0
   dsimp [lam]; field_simp [ne_of_gt ho1]; linarith
  have hdot_u : dot2 (W r) u - dot2 (W k) u =
    -lam * (dot2 (W r) (outN W j) - dot2 (W k) (outN W j)) := by
   unfold dot2; rw [hu_eq1, hu_eq2]; ring
  nlinarith
 ·
  have hcr_neg : zh (outN W j) u < 0 := lt_of_le_of_ne hcr hcr0
  set D := -zh (outN W j) u
  have hD : 0 < D := by linarith
  let lam := (-u.1) / D
  let mu := (outN W j).1 / D
  have hlam : 0 < lam := div_pos (by linarith) hD
  have hmu : 0 < mu := div_pos ho1 hD
  have hDne : D ≠ 0 := ne_of_gt hD
  have hcomb1 : lam * (outN W j).1 + mu * u.1 = 0 := by
   dsimp [lam, mu]; field_simp [hDne]; dsimp [D, zh]; ring
  have hcomb2 : lam * (outN W j).2 + mu * u.2 = -1 := by
   dsimp [lam, mu]; field_simp [hDne]; dsimp [D, zh]; ring
  have hdot : dot2 (sub2 (W r) (W k)) (0, -1) =
    lam * (dot2 (W r) (outN W j) - dot2 (W k) (outN W j)) +
    mu * (dot2 (W r) u - dot2 (W k) u) := by
   unfold dot2 sub2
   linear_combination ((W r).1 - (W k).1) * hcomb1.symm + ((W r).2 - (W k).2) * hcomb2.symm
  have hneg : dot2 (sub2 (W r) (W k)) (0, -1) < 0 := by nlinarith
  unfold dot2 sub2 at hneg; rw [hry] at hneg
  linarith [hW.hy_nn k]
lemma zaw {m : ℕ} {W : Fin (m + 1) → V2} (hW : zbe m W)
  {u v : V2} (hup : 0 < zn u + u.2) (hvp : 0 < zn v + v.2)
  (hlt : zd u < zd v)
  {a b : Fin (m + 1)} (ha : dot2 (W a) u = supp W u) (hb : dot2 (W b) v = supp W v) :
  a ≤ b := by
 by_contra hba; push Not at hba
 have hb_lt : b.1 < m := by have := a.2; have : b.1 < a.1 := hba; omega
 have ha_pos : 0 < a.1 := by have : b.1 < a.1 := hba; omega
 have h1 := zhe hW hvp hb_lt hb
 have h2 := zhd hW hup ha_pos ha
 have h3 : zd (outN W ⟨b.1, hb_lt⟩) ≤ zd (outN W ⟨a.1 - 1, by omega⟩) := by
  have : b.1 ≤ a.1 - 1 := by have : b.1 < a.1 := hba; omega
  rcases eq_or_lt_of_le this with heq | hlt'
  ·
   have : (⟨b.1, hb_lt⟩ : Fin m) = ⟨a.1 - 1, by omega⟩ := Fin.ext heq
   rw [this]
  · exact le_of_lt (zcg hW (by show b.1 < a.1 - 1; exact hlt'))
 linarith
def zap {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) : Fin (m + 1) :=
 (Finset.univ.filter (fun k => dot2 (W k) u = supp W u)).min' (by
  obtain ⟨k, hk⟩ := zb4 W u
  exact ⟨k, by simp [hk]⟩)
def zaq {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) : Fin (m + 1) :=
 (Finset.univ.filter (fun k => dot2 (W k) u = supp W u)).max' (by
  obtain ⟨k, hk⟩ := zb4 W u
  exact ⟨k, by simp [hk]⟩)
lemma zai {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) :
  dot2 (W (zap W u)) u = supp W u := by
 unfold zap
 exact (Finset.mem_filter.mp
  (Finset.min'_mem (Finset.univ.filter (fun k => dot2 (W k) u = supp W u)) _)).2
lemma zak {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) :
  dot2 (W (zaq W u)) u = supp W u := by
 unfold zaq
 exact (Finset.mem_filter.mp
  (Finset.max'_mem (Finset.univ.filter (fun k => dot2 (W k) u = supp W u)) _)).2
lemma zcz {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) {k : Fin (m + 1)}
  (hk : dot2 (W k) u = supp W u) : zap W u ≤ k :=
 Finset.min'_le _ k (by simp [hk])
lemma zcj {m : ℕ} (W : Fin (m + 1) → V2) (u : V2) {k : Fin (m + 1)}
  (hk : dot2 (W k) u = supp W u) : k ≤ zaq W u :=
 Finset.le_max' _ k (by simp [hk])
private lemma zbu {u v : V2}
  (hup : 0 < zn u + u.2) (hvp : 0 < zn v + v.2)
  (heq : zd u = zd v) :
  ∃ r : ℝ, 0 < r ∧ v = zas r u := by
 have hun : 0 < zn u := zan hup
 have hvn : 0 < zn v := zan hvp
 let u' := zas (1 / zn u) u
 let v' := zas (1 / zn v) v
 have ⟨hu'1, hu'p⟩ := zbf hup
 have ⟨hv'1, hv'p⟩ := zbf hvp
 have ⟨hu1, hu2⟩ := zc6 hu'1 hu'p
 have ⟨hv1, hv2⟩ := zc6 hv'1 hv'p
 rw [zbz (div_pos one_pos hun)] at hu1 hu2
 rw [zbz (div_pos one_pos hvn)] at hv1 hv2
 rw [heq] at hu1 hu2
 refine ⟨zn v / zn u, div_pos hvn hun, ?_⟩
 apply Prod.ext
 ·
  have : v'.1 = u'.1 := by linarith
  dsimp [u', v', zas] at this ⊢; field_simp [ne_of_gt hun, ne_of_gt hvn] at this ⊢; linarith
 ·
  have : v'.2 = u'.2 := by linarith
  dsimp [u', v', zas] at this ⊢; field_simp [ne_of_gt hun, ne_of_gt hvn] at this ⊢; linarith
lemma zbg {m : ℕ} (W : Fin (m + 1) → V2) {u : V2} {r : ℝ} (hr : 0 < r)
  (k : Fin (m + 1)) :
  dot2 (W k) (zas r u) = supp W (zas r u) ↔ dot2 (W k) u = supp W u := by
 have hsupp : supp W (zas r u) = r * supp W u := by
  apply le_antisymm
  ·
   rw [supp, Finset.sup'_le_iff]; intro i _
   have := zo W u i; dsimp [dot2, zas] at *; nlinarith
  ·
   obtain ⟨i, hi⟩ := zb4 W u
   have := zo W (zas r u) i; dsimp [dot2, zas] at *; nlinarith
 have hdot : dot2 (W k) (zas r u) = r * dot2 (W k) u := by dsimp [dot2, zas]; ring
 rw [hdot, hsupp]
 constructor
 · intro h; exact mul_left_cancel₀ (ne_of_gt hr) h
 · intro h; rw [h]
lemma za6 {m : ℕ} {W : Fin (m + 1) → V2} (hW : zbe m W)
  {u v : V2} (hup : 0 < zn u + u.2) (hvp : 0 < zn v + v.2)
  (hle : zd u ≤ zd v) :
  zap W u ≤ zap W v := by
 rcases eq_or_lt_of_le hle with heq | hlt
 ·
  obtain ⟨r, hr, rfl⟩ := zbu hup hvp heq
  apply zcz
  exact (zbg W hr (zap W (zas r u))).mp (zai W (zas r u))
 · exact zaw hW hup hvp hlt (zai W u) (zai W v)
lemma za9 {m : ℕ} {W : Fin (m + 1) → V2} (hW : zbe m W)
  {u v : V2} (hup : 0 < zn u + u.2) (hvp : 0 < zn v + v.2)
  (hle : zd u ≤ zd v) :
  zaq W u ≤ zaq W v := by
 rcases eq_or_lt_of_le hle with heq | hlt
 ·
  obtain ⟨r, hr, rfl⟩ := zbu hup hvp heq
  apply zcj
  exact (zbg W hr (zaq W u)).mpr (zak W u)
 · exact zaw hW hup hvp hlt (zak W u) (zak W v)
def zat (n : ℕ) (P : Fin (n + 1) → V2) : Prop :=
 z5 P ∧
 (∀ M ≤ n, ∀ Q : Fin (M + 1) → V2, z5 Q → zp P ≤ zp Q) ∧
 (∀ M < n, ∀ Q : Fin (M + 1) → V2, z5 Q → zp P < zp Q)
lemma zie {cr sr : ℝ} (hcs : cr ^ 2 + sr ^ 2 = 1) (fl : Bool) (sh u v : V2) :
  zt (zao cr sr fl sh u) (zao cr sr fl sh v) = zt u v := by
 unfold zt zn ze zao add2
 cases fl
 ·
  dsimp [zdp, rot2]; congr 1
  linear_combination ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) * hcs
 ·
  dsimp [zdp, rot2]; congr 1
  linear_combination ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) * hcs
lemma zck {n : ℕ} {cr sr : ℝ} (hcs : cr ^ 2 + sr ^ 2 = 1) (fl : Bool) (sh : V2)
  (P : Fin (n + 1) → V2) :
  zp (fun i => zao cr sr fl sh (P i)) = zp P := by
 unfold zp
 refine Finset.sum_congr rfl fun i _ => zie hcs fl sh _ _
lemma zd4 {n : ℕ} {cr sr : ℝ} (hcs : cr ^ 2 + sr ^ 2 = 1) (fl : Bool) (sh : V2)
  {P : Fin (n + 1) → V2} (hEsc : z5 P) :
  z5 (fun i => zao cr sr fl sh (P i)) := by
 intro u hu
 let w : V2 := rot2 cr (-sr) (if fl then zdp u else u)
 have hw : ze w = 1 := by
  cases fl <;> (dsimp [w, ze, rot2, zdp] at hu ⊢; linear_combination (u.1 ^ 2 + u.2 ^ 2) * hcs + hu)
 have hsupp : ∀ v : V2,
   supp (fun i => zao cr sr fl sh (P i)) v =
   supp P (rot2 cr (-sr) (if fl then zdp v else v)) + dot2 sh v := by
  intro v
  have hdot : ∀ x : V2, dot2 (zao cr sr fl sh x) v =
    dot2 x (rot2 cr (-sr) (if fl then zdp v else v)) + dot2 sh v := by
   intro x; cases fl <;> (dsimp [zao, add2, zdp, rot2, dot2]; ring)
  apply le_antisymm
  ·
   rw [supp, Finset.sup'_le_iff]; intro i _
   rw [hdot]; linarith [zo P (rot2 cr (-sr) (if fl then zdp v else v)) i]
  ·
   obtain ⟨i, hi⟩ := zb4 P (rot2 cr (-sr) (if fl then zdp v else v))
   have h2 := zo (fun j => zao cr sr fl sh (P j)) v i
   rw [hdot, hi] at h2; exact h2
 have hbal : 2 * c0 * dot2 sh u + dot2 sh (n1 u) + dot2 sh (n2 u) = 0 := by
  dsimp [dot2, n1, n2]; ring
 rw [hsupp u, hsupp (n1 u), hsupp (n2 u)]
 have h1 : rot2 cr (-sr) (if fl then zdp (n1 u) else n1 u) =
   if fl then n2 w else n1 w := by
  cases fl <;> (apply Prod.ext <;> dsimp [w, rot2, zdp, n1, n2] <;> ring)
 have h2 : rot2 cr (-sr) (if fl then zdp (n2 u) else n2 u) =
   if fl then n1 w else n2 w := by
  cases fl <;> (apply Prod.ext <;> dsimp [w, rot2, zdp, n1, n2] <;> ring)
 rw [h1, h2]
 have he := hEsc w hw
 cases fl <;> (dsimp [w] at he ⊢; linarith)
lemma zde {n : ℕ} {cr sr : ℝ} (hcs : cr ^ 2 + sr ^ 2 = 1) (fl : Bool) (sh : V2)
  {P : Fin (n + 1) → V2} (hMin : zat n P) :
  zat n (fun i => zao cr sr fl sh (P i)) := by
 refine ⟨zd4 hcs fl sh hMin.1, ?_, ?_⟩
 · intro M hM Q hQ; rw [zck hcs fl sh P]; exact hMin.2.1 M hM Q hQ
 · intro M hM Q hQ; rw [zck hcs fl sh P]; exact hMin.2.2 M hM Q hQ
lemma zd9 {m1 m2 : ℕ} {P : Fin (m1 + 1) → V2} {Q : Fin (m2 + 1) → V2}
  (hEsc : z5 P) (hsupp : ∀ u : V2, supp P u ≤ supp Q u) :
  z5 Q := by
 intro u hu
 have h1 := hEsc u hu
 have hc0 : 0 ≤ 2 * c0 := by
  have : 0 < sqS := Real.sqrt_pos.mpr (by norm_num [S0])
  unfold c0; positivity
 have hu1 := hsupp u
 have hu2 := hsupp (n1 u)
 have hu3 := hsupp (n2 u)
 nlinarith
private lemma zcq {u v : V2} : dot2 u v ≤ zn u * zn v := by
 unfold dot2 zn ze
 have h1 : 0 ≤ u.1 ^ 2 + u.2 ^ 2 := by positivity
 have h2 : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
 have hcs : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
  nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
 have hsq : (Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * Real.sqrt (v.1 ^ 2 + v.2 ^ 2)) ^ 2 =
   (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by
  rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
 have hnn : 0 ≤ Real.sqrt (u.1 ^ 2 + u.2 ^ 2) * Real.sqrt (v.1 ^ 2 + v.2 ^ 2) := by positivity
 nlinarith
private lemma zb0 {a b q : V2} (hq : ze q = 1) :
  dot2 (sub2 b a) q ≤ zt a b := by
 have h1 : dot2 (sub2 b a) q ≤ zn (sub2 b a) * zn q := zcq
 have hq1 : zn q = 1 := by unfold zn; rw [hq, Real.sqrt_one]
 have hn : zn (sub2 b a) = zt a b := by
  unfold zt zn ze sub2; congr 1; ring
 rw [hq1, hn, mul_one] at h1; exact h1
private lemma zes {m : ℕ} (P : Fin (m + 1) → V2) (k : Fin (m + 1)) (E : V2) :
  let Q : Fin (k.1 + 1 + 1) → V2 := fun j => if h : j.1 ≤ k.1 then P ⟨j.1, by omega⟩ else E
  zp Q = zac P 0 k + zt (P k) E := by
 intro Q
 unfold zp zac
 rw [Fin.sum_univ_castSucc]
 have hlast : zt (Q (Fin.last k.1).castSucc) (Q (Fin.last k.1).succ) = zt (P k) E := by
  have h1 : (Fin.last k.1).castSucc.1 ≤ k.1 := by simp [Fin.last]
  have h2 : ¬ (Fin.last k.1).succ.1 ≤ k.1 := by simp [Fin.last]
  have hq1 : Q (Fin.last k.1).castSucc = P k := by
   dsimp only [Q]; rw [dif_pos h1]; rfl
  have hq2 : Q (Fin.last k.1).succ = E := by
   dsimp only [Q]; rw [dif_neg h2]
  rw [hq1, hq2]
 rw [hlast]
 congr 1
 refine Finset.sum_bij (fun (i : Fin k.1) _ => (⟨i.1, by have := i.2; have := k.2; omega⟩ : Fin m)) ?_ ?_ ?_ ?_
 · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨Nat.zero_le _, i.2⟩
 · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
 ·
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨⟨j.1, hj.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
 ·
  intro i _
  have h1 : i.castSucc.castSucc.1 ≤ k.1 := by have := i.2; dsimp; omega
  have h2 : i.castSucc.succ.1 ≤ k.1 := by have := i.2; dsimp; omega
  have hq1 : Q i.castSucc.castSucc = P (⟨i.1, by have := i.2; have := k.2; omega⟩ : Fin m).castSucc := by
   dsimp only [Q]; rw [dif_pos h1]; rfl
  have hq2 : Q i.castSucc.succ = P (⟨i.1, by have := i.2; have := k.2; omega⟩ : Fin m).succ := by
   dsimp only [Q]; rw [dif_pos h2]; rfl
  rw [hq1, hq2]
theorem zdu {m : ℕ} (P : Fin (m + 1) → V2)
  (hMin : zat m P)
  (W : Fin (m + 1) ≃ Fin (m + 1))
  (hW : zbe m (P ∘ W))
  (kM : Fin (m + 1)) (h : ℝ) (hh_pos : 0 < h)
  (hMy : (P (W kM)).2 = h)
  (hy_le : ∀ i : Fin (m + 1), (P i).2 ≤ h)
  (hFM : W 0 < W kM) (hMT : W kM < W (Fin.last m))
  (hT_lt : (W (Fin.last m)).1 < m)
  (k1 : Fin m)
  (hk1_eq : (W k1.castSucc).1 + 1 = (W (Fin.last m)).1)
  (hk1_lt : k1.succ ≠ Fin.last m)
  (hVisited : ∀ k : Fin (m + 1), k ≤ k1.castSucc ↔ (W k).1 ≤ (W k1.castSucc).1)
  (hDet_F_L1_S : ∀ k : Fin (m + 1), k1.castSucc < k →
   0 < det3 (P (W k1.castSucc)) (P (W 0)) (P (W k)))
  (hL2_le_L1 : (P (W k1.succ)).2 ≤ (P (W k1.castSucc)).2)
  (hSubAdd : ∀ {i j k : Fin (m + 1)}, i ≤ j → j ≤ k → zac P i j + zac P j k = zac P i k)
  (hSubLe : ∀ i j : Fin (m + 1), zac P i j ≤ zp P)
  (hSub0 : zac P 0 (Fin.last m) = zp P)
  (hDistSub : ∀ {i j : Fin (m + 1)}, i ≤ j → zt (P i) (P j) ≤ zac P i j) :
  (1 + Real.sqrt 2) * h ≤ zp P := by
 set iF := W 0
 set iM := W kM
 set iT := W (Fin.last m)
 set iL1 := W k1.castSucc
 set iL2 := W k1.succ
 have hF_y : (P iF).2 = 0 := hW.hy0
 have hT_y : (P iT).2 = 0 := hW.hym
 have hFT_x : (P iF).1 < (P iT).1 := hW.hx
 have hy_nn : ∀ i : Fin (m + 1), 0 ≤ (P i).2 := fun i => by
  have := hW.hy_nn (W.symm i); simpa using this
 have hL1_lt_T : iL1 < iT := by show iL1.1 < iT.1; omega
 have hM_le_L1 : iM ≤ iL1 := by
  have : iM.1 < iT.1 := hMT
  show iM.1 ≤ iL1.1; omega
 have hF_lt_L1 : iF < iL1 := lt_of_lt_of_le hFM hM_le_L1
 have hT_lt_L2 : iT < iL2 := by
  have h1 : iL1.1 < iL2.1 := by
   by_contra hle; push Not at hle
   have hk := (hVisited k1.succ).mpr hle
   have : k1.succ.1 ≤ k1.castSucc.1 := hk
   simp at this
  have hne : iL2 ≠ iT := fun h => hk1_lt (W.injective h)
  have hne_val : iL2.1 ≠ iT.1 := fun h => hne (Fin.ext h)
  show iT.1 < iL2.1; omega
 have hVert : ∀ {i j : Fin (m + 1)}, i ≤ j → |(P j).2 - (P i).2| ≤ zac P i j := by
  intro i j hij
  have h1 : (P j).2 - (P i).2 ≤ zt (P i) (P j) := by
   simpa [dot2, sub2] using zb0 (a := P i) (b := P j) (q := (0, 1)) (by norm_num [ze])
  have h2 : -((P j).2 - (P i).2) ≤ zt (P i) (P j) := by
   simpa [dot2, sub2] using zb0 (a := P i) (b := P j) (q := (0, -1)) (by norm_num [ze])
  have h3 := hDistSub hij
  rw [abs_le]; constructor <;> linarith
 rcases eq_or_lt_of_le hL2_le_L1 with hpar | hy2_lt_y1
 ·
  have hy1_eq_h : (P iL1).2 = h := by
   have hne1 : (0 : Fin (m + 1)) ≠ k1.castSucc := fun h => by
    have := congrArg W h; exact ne_of_lt hF_lt_L1 this
   have hne2 : (0 : Fin (m + 1)) ≠ k1.succ := fun h => by
    have := congrArg W h; exact ne_of_lt (hF_lt_L1.trans (hL1_lt_T.trans hT_lt_L2)) this
   have hlt0 := hW.strict_right k1 0 hne1 hne2
   dsimp [Function.comp, zh, sub2] at hlt0
   rw [hF_y, hpar] at hlt0
   have hdx_pos : 0 < (P iL2).1 - (P iL1).1 := by
    have : 0 ≤ (P iL1).2 := hy_nn iL1
    nlinarith
   have hleM : zh (sub2 (P iL2) (P iL1)) (sub2 (P iM) (P iL1)) ≤ 0 := by
    by_cases hm1 : kM = k1.castSucc
    · dsimp [iM, iL1]; rw [hm1]; unfold zh sub2; linarith
    ·
     by_cases hm2 : kM = k1.succ
     · dsimp [iM, iL2]; rw [hm2]; unfold zh sub2; linarith
     · exact le_of_lt (hW.strict_right k1 kM hm1 hm2)
   dsimp [zh, sub2] at hleM
   rw [hMy, hpar] at hleM
   have hge : h ≤ (P iL1).2 := by nlinarith
   exact le_antisymm (hy_le iL1) hge
  have h1 : h ≤ zac P iF iL1 := by
   have := hVert hF_lt_L1.le; rw [hF_y, hy1_eq_h, sub_zero, abs_of_pos hh_pos] at this; exact this
  have h2 : h ≤ zac P iL1 iT := by
   have := hVert hL1_lt_T.le; rw [hT_y, hy1_eq_h, zero_sub, abs_neg, abs_of_pos hh_pos] at this; exact this
  have h3 : h ≤ zac P iT iL2 := by
   have := hVert hT_lt_L2.le; rw [hT_y, hpar, hy1_eq_h, sub_zero, abs_of_pos hh_pos] at this; exact this
  have hsum : zac P iF iL1 + zac P iL1 iT + zac P iT iL2 = zac P iF iL2 := by
   rw [hSubAdd hF_lt_L1.le hL1_lt_T.le, hSubAdd (hF_lt_L1.le.trans hL1_lt_T.le) hT_lt_L2.le]
  have hsqrt2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hle := hSubLe iF iL2
  nlinarith
 ·
  set y1 := (P iL1).2
  set y2 := (P iL2).2
  have hy1_pos : 0 < y1 := by linarith [hy_nn iL2]
  have hdy_pos : 0 < y1 - y2 := by linarith
  let xE : ℝ := (P iL1).1 + y1 * ((P iL2).1 - (P iL1).1) / (y1 - y2)
  let E : V2 := (xE, 0)
  have hT_lt_xE : (P iT).1 < xE := by
   have hne1 : Fin.last m ≠ k1.castSucc := fun h => by
    have := congrArg W h; exact ne_of_gt hL1_lt_T this
   have hne2 : Fin.last m ≠ k1.succ := fun h => by
    have := congrArg W h; exact ne_of_lt hT_lt_L2 this
   have hltT := hW.strict_right k1 (Fin.last m) hne1 hne2
   dsimp [Function.comp, zh, sub2] at hltT
   rw [hT_y] at hltT
   dsimp [xE]
   have h1 : ((P iT).1 - (P iL1).1) * (y1 - y2) < y1 * ((P iL2).1 - (P iL1).1) := by linarith
   have h2 : (P iT).1 - (P iL1).1 < y1 * ((P iL2).1 - (P iL1).1) / (y1 - y2) :=
    (lt_div_iff₀ hdy_pos).mpr h1
   linarith
  have hF_lt_xE : (P iF).1 < xE := lt_trans hFT_x hT_lt_xE
  let QE : Fin (iL1.1 + 1 + 1) → V2 :=
   fun j => if h : j.1 ≤ iL1.1 then P ⟨j.1, by omega⟩ else E
  have hQE_supp : ∀ u : V2, supp P u ≤ supp QE u := by
   intro u
   rw [supp, Finset.sup'_le_iff]
   intro j _
   by_cases hj : j.1 ≤ iL1.1
   ·
    have hjeq : P j = QE ⟨j.1, by omega⟩ := by
     dsimp only [QE]; rw [dif_pos hj]
    rw [hjeq]; exact zo QE u ⟨j.1, by omega⟩
   ·
    set k := W.symm j
    have hk_gt : k1.castSucc < k := by
     by_contra hle; push Not at hle
     have h1 := (hVisited k).mp hle
     have h2 : W k = j := W.apply_symm_apply j
     rw [h2] at h1; exact hj h1
    set F := P iF; set L1 := P iL1; set S := P j
    have hS_eq : S = P (W k) := by dsimp [S, k]; rw [W.apply_symm_apply]
    have hD : 0 < det3 F E L1 := by
     dsimp [det3, zh, sub2, F, E, L1]
     rw [hF_y]; nlinarith
    have hd_FES : 0 ≤ det3 F E S := by
     dsimp [det3, zh, sub2, F, E, S]
     rw [hF_y]; nlinarith [hy_nn j]
    have hd_L1FS : 0 < det3 L1 F S := by
     rw [hS_eq]; exact hDet_F_L1_S k hk_gt
    have hd_EL1S : 0 ≤ det3 E L1 S := by
     have hle_cr : zh (sub2 (P iL2) L1) (sub2 S L1) ≤ 0 := by
      rw [hS_eq]
      by_cases h2 : k = k1.succ
      · dsimp [iL2]; rw [h2]; unfold zh sub2; linarith
      · exact le_of_lt (hW.strict_right k1 k (ne_of_gt hk_gt) h2)
     have hrel : det3 E L1 S = -(y1 / (y1 - y2)) * zh (sub2 (P iL2) L1) (sub2 S L1) := by
      have hdy_ne : (P iL1).2 - (P iL2).2 ≠ 0 := ne_of_gt hdy_pos
      dsimp [det3, zh, sub2, E, xE, L1, y1, y2]
      field_simp [hdy_ne]; ring
     rw [hrel]
     have hpos_f : 0 < y1 / (y1 - y2) := div_pos hy1_pos hdy_pos
     nlinarith
    set D := det3 F E L1
    let α := det3 E L1 S / D
    let β := det3 L1 F S / D
    let γ := det3 F E S / D
    have hα : 0 ≤ α := div_nonneg hd_EL1S hD.le
    have hβ : 0 ≤ β := div_nonneg hd_L1FS.le hD.le
    have hγ : 0 ≤ γ := div_nonneg hd_FES hD.le
    have hsum1 : α + β + γ = 1 := by
     have hDne : D ≠ 0 := ne_of_gt hD
     dsimp [α, β, γ, D, det3, zh, sub2] at hDne ⊢
     field_simp [hDne]; ring
    have hS1 : S.1 = α * F.1 + β * E.1 + γ * L1.1 := by
     have hDne : D ≠ 0 := ne_of_gt hD
     dsimp [α, β, γ, D, det3, zh, sub2] at hDne ⊢
     field_simp [hDne]; ring
    have hS2 : S.2 = α * F.2 + β * E.2 + γ * L1.2 := by
     have hDne : D ≠ 0 := ne_of_gt hD
     dsimp [α, β, γ, D, det3, zh, sub2] at hDne ⊢
     field_simp [hDne]; ring
    have hFu : dot2 F u ≤ supp QE u := by
     have hF_in : F = QE ⟨iF.1, by have : iF.1 < iL1.1 := hF_lt_L1; omega⟩ := by
      dsimp [QE, F]; split_ifs with h
      · rfl
      · exact absurd (le_of_lt hF_lt_L1) h
     rw [hF_in]; exact zo QE u _
    have hEu : dot2 E u ≤ supp QE u := by
     have hE_in : E = QE (Fin.last (iL1.1 + 1)) := by
      dsimp [QE]; split_ifs with h
      · simp [Fin.last] at h
      · rfl
     rw [hE_in]; exact zo QE u _
    have hL1u : dot2 L1 u ≤ supp QE u := by
     have hL1_in : L1 = QE ⟨iL1.1, by omega⟩ := by
      dsimp [QE, L1]; split_ifs with h
      · rfl
      · exact absurd le_rfl h
     rw [hL1_in]; exact zo QE u _
    have hdot : dot2 S u = α * dot2 F u + β * dot2 E u + γ * dot2 L1 u := by
     dsimp [dot2]; rw [hS1, hS2]; ring
    change dot2 S u ≤ supp QE u
    have h1 : α * dot2 F u ≤ α * supp QE u := mul_le_mul_of_nonneg_left hFu hα
    have h2 : β * dot2 E u ≤ β * supp QE u := mul_le_mul_of_nonneg_left hEu hβ
    have h3 : γ * dot2 L1 u ≤ γ * supp QE u := mul_le_mul_of_nonneg_left hL1u hγ
    have h4 : α * supp QE u + β * supp QE u + γ * supp QE u = supp QE u := by
     linear_combination supp QE u * hsum1
    linarith
  have hQE_esc : z5 QE := zd9 hMin.1 hQE_supp
  have hQE_lt : zp P < zp QE := hMin.2.2 (iL1.1 + 1) (by omega) QE hQE_esc
  have hQE_len : zp QE = zac P 0 iL1 + zt (P iL1) E := zes P iL1 E
  have hSplitP : zac P 0 iL1 + zac P iL1 (Fin.last m) = zp P := by
   rw [hSubAdd (Fin.zero_le iL1) (Fin.le_last iL1), hSub0]
  have hTail_lt_E : zac P iL1 (Fin.last m) < zt (P iL1) E := by linarith
  have hL1_lt_xE : (P iL1).1 < xE := by
   by_contra hge; push Not at hge
   let Pf : V2 := ((P iL1).1, 0)
   let QP : Fin (iL1.1 + 1 + 1) → V2 :=
    fun j => if h : j.1 ≤ iL1.1 then P ⟨j.1, by omega⟩ else Pf
   have hQP_supp : ∀ u : V2, supp QE u ≤ supp QP u := by
    intro u
    rw [supp, Finset.sup'_le_iff]
    intro j _
    by_cases hj : j.1 ≤ iL1.1
    ·
     have heq : QE j = QP j := by dsimp [QE, QP]; rw [dif_pos hj, dif_pos hj]
     rw [heq]; exact zo QP u j
    ·
     have hjeq : QE j = E := by dsimp [QE]; rw [dif_neg hj]
     rw [hjeq]
     have hFL1 : (P iF).1 < (P iL1).1 := lt_of_lt_of_le hF_lt_xE hge
     let t : ℝ := (xE - (P iF).1) / ((P iL1).1 - (P iF).1)
     have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
     have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
     have hE1 : E.1 = (1 - t) * (P iF).1 + t * Pf.1 := by
      dsimp [t, E, Pf]; field_simp [ne_of_gt (sub_pos.mpr hFL1)]; ring
     have hE2 : E.2 = (1 - t) * (P iF).2 + t * Pf.2 := by
      dsimp [E, Pf]; rw [hF_y]; ring
     have hFu : dot2 (P iF) u ≤ supp QP u := by
      have hF_in : P iF = QP ⟨iF.1, by have : iF.1 < iL1.1 := hF_lt_L1; omega⟩ := by
       dsimp [QP]; split_ifs with h
       · rfl
       · exact absurd (le_of_lt hF_lt_L1) h
      rw [hF_in]; exact zo QP u _
     have hPfu : dot2 Pf u ≤ supp QP u := by
      have hPf_in : Pf = QP (Fin.last (iL1.1 + 1)) := by
       dsimp [QP]; split_ifs with h
       · simp [Fin.last] at h
       · rfl
      rw [hPf_in]; exact zo QP u _
     have hdot : dot2 E u = (1 - t) * dot2 (P iF) u + t * dot2 Pf u := by
      dsimp [dot2]; conv_lhs => rw [hE1, hE2]
      ring
     nlinarith only [hdot, ht0, ht1, hFu, hPfu]
   have hQP_esc : z5 QP :=
    zd9 hMin.1 (fun u => (hQE_supp u).trans (hQP_supp u))
   have hQP_lt : zp P < zp QP := hMin.2.2 (iL1.1 + 1) (by omega) QP hQP_esc
   have hQP_len : zp QP = zac P 0 iL1 + zt (P iL1) Pf := zes P iL1 Pf
   have hd_Pf : zt (P iL1) Pf = y1 := by
    unfold zt zn ze Pf
    rw [sub_self, zero_pow two_ne_zero, zero_add, sub_zero]
    exact Real.sqrt_sq hy1_pos.le
   have htail_ge : y1 ≤ zac P iL1 (Fin.last m) := by
    have h1 : y1 ≤ zac P iL1 iT := by
     have := hVert hL1_lt_T.le; rw [hT_y, zero_sub, abs_neg, abs_of_pos hy1_pos] at this; exact this
    have h2 : zac P iL1 iT + zac P iT (Fin.last m) = zac P iL1 (Fin.last m) :=
     hSubAdd hL1_lt_T.le (Fin.le_last iT)
    have hnn : 0 ≤ zac P iT (Fin.last m) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    linarith
   linarith
  set a1 : ℝ := xE - (P iL1).1
  set a2 : ℝ := xE - (P iL2).1
  have ha1_pos : 0 < a1 := by linarith
  let r : ℝ := a1 / y1
  have hr_pos : 0 < r := div_pos ha1_pos hy1_pos
  have ha1_eq : a1 = r * y1 := by dsimp [r]; exact (div_mul_cancel₀ _ (ne_of_gt hy1_pos)).symm
  have ha2_eq : a2 = r * y2 := by
   dsimp [a2, r, a1, xE]
   field_simp [ne_of_gt hy1_pos, ne_of_gt hdy_pos]; ring
  let L2' : V2 := ((P iL2).1, -y2)
  have hd_TL2 : zt (P iT) L2' = zt (P iT) (P iL2) := by
   unfold zt zn ze L2'; rw [hT_y]; congr 1; ring
  have htri : zt (P iL1) L2' ≤ zt (P iL1) (P iT) + zt (P iT) L2' := by
   unfold zt zn ze
   have hab : 0 ≤ ((P iL1).1 - (P iT).1) ^ 2 + ((P iL1).2 - (P iT).2) ^ 2 := by positivity
   have hbc : 0 ≤ ((P iT).1 - L2'.1) ^ 2 + ((P iT).2 - L2'.2) ^ 2 := by positivity
   rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (((P iL1).1 - (P iT).1) ^ 2 + ((P iL1).2 - (P iT).2) ^ 2) +
     Real.sqrt (((P iT).1 - L2'.1) ^ 2 + ((P iT).2 - L2'.2) ^ 2))]
   apply Real.sqrt_le_sqrt
   have hcs : ((P iL1).1 - (P iT).1) * ((P iT).1 - L2'.1) + ((P iL1).2 - (P iT).2) * ((P iT).2 - L2'.2) ≤
     Real.sqrt (((P iL1).1 - (P iT).1) ^ 2 + ((P iL1).2 - (P iT).2) ^ 2) *
     Real.sqrt (((P iT).1 - L2'.1) ^ 2 + ((P iT).2 - L2'.2) ^ 2) := by
    simpa [dot2, zn, ze] using
     (@zcq ((P iL1).1 - (P iT).1, (P iL1).2 - (P iT).2) ((P iT).1 - L2'.1, (P iT).2 - L2'.2))
   have hsq1 := Real.sq_sqrt hab; have hsq2 := Real.sq_sqrt hbc
   nlinarith
  have hL1L2'_lt : zt (P iL1) L2' < zt (P iL1) E := by
   have h1 := hDistSub hL1_lt_T.le
   have h2 := hDistSub hT_lt_L2.le
   have h3 : zac P iL1 iT + zac P iT iL2 + zac P iL2 (Fin.last m) = zac P iL1 (Fin.last m) := by
    rw [hSubAdd hL1_lt_T.le hT_lt_L2.le, hSubAdd (hL1_lt_T.le.trans hT_lt_L2.le) (Fin.le_last iL2)]
   have hnn : 0 ≤ zac P iL2 (Fin.last m) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
   linarith
  have hL1L2'_sq : ((P iL1).1 - L2'.1) ^ 2 + ((P iL1).2 - L2'.2) ^ 2 <
    ((P iL1).1 - E.1) ^ 2 + ((P iL1).2 - E.2) ^ 2 := by
   unfold zt zn ze at hL1L2'_lt
   exact (Real.sqrt_lt_sqrt_iff (by positivity)).mp hL1L2'_lt
  have hy2_pos : 0 < y2 := by
   by_contra hle; push Not at hle
   have hy20 : y2 = 0 := le_antisymm hle (hy_nn iL2)
   have hL2E : L2' = E := by
    apply Prod.ext
    · dsimp [L2', E]; rw [show (P iL2).1 = xE - a2 by dsimp [a2]; ring, ha2_eq, hy20]; ring
    · dsimp [L2', E]; linarith
   rw [hL2E] at hL1L2'_lt; exact lt_irrefl _ hL1L2'_lt
  have hr_gt_one : 1 < r := by
   have heq1 : (P iL1).1 - L2'.1 = r * (y2 - y1) := by dsimp [L2']; linarith only [ha1_eq, ha2_eq]
   have heq2 : (P iL1).2 - L2'.2 = y1 + y2 := by dsimp [L2', y1]; ring
   have heq3 : (P iL1).1 - E.1 = -r * y1 := by dsimp [E]; linarith only [ha1_eq]
   have heq4 : (P iL1).2 - E.2 = y1 := by dsimp [E, y1]; ring
   rw [heq1, heq2, heq3, heq4] at hL1L2'_sq
   have hr2 : 1 < r ^ 2 := by
    nlinarith only [hL1L2'_sq, mul_pos hy1_pos hy2_pos, sq_nonneg (r * y2), sq_nonneg y2]
   nlinarith only [hr2, hr_pos]
  set d0 : ℝ := xE - (P iM).1
  have hd0_ge : r * h ≤ d0 := by
   have hleM : zh (sub2 (P iL2) (P iL1)) (sub2 (P iM) (P iL1)) ≤ 0 := by
    by_cases hm1 : kM = k1.castSucc
    · dsimp [iM, iL1]; rw [hm1]; unfold zh sub2; linarith
    ·
     by_cases hm2 : kM = k1.succ
     · dsimp [iM, iL2]; rw [hm2]; unfold zh sub2; linarith
     · exact le_of_lt (hW.strict_right k1 kM hm1 hm2)
   have hrel : zh (sub2 (P iL2) (P iL1)) (sub2 (P iM) (P iL1)) =
     (y1 - y2) * (r * h - d0) := by
    have hx1 : (P iL1).1 = xE - r * y1 := by linarith [ha1_eq]
    have hx2 : (P iL2).1 = xE - r * y2 := by linarith [ha2_eq]
    have hxM : (P iM).1 = xE - d0 := by dsimp [d0]; ring
    unfold zh sub2
    rw [hx1, hx2, hxM, hMy]
    change (xE - r * y2 - (xE - r * y1)) * (h - y1) - (y2 - y1) * (xE - d0 - (xE - r * y1)) = _
    ring
   rw [hrel] at hleM
   nlinarith only [hleM, hdy_pos]
  have hd0_gt_h : h < d0 := by nlinarith only [hd0_ge, hr_gt_one, hh_pos]
  let den := Real.sqrt (d0 ^ 2 + h ^ 2)
  have hden_pos : 0 < den := Real.sqrt_pos.mpr (by positivity)
  let q : V2 := (h / den, -d0 / den)
  have hq_unit : ze q = 1 := by
   unfold ze q
   have hsq : den ^ 2 = d0 ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
   field_simp [ne_of_gt hden_pos]; linarith only [hsq]
  have hq1 := zb0 (a := P iM) (b := P iT) hq_unit
  have hq2 := zb0 (a := P iT) (b := L2') hq_unit
  have hq_sum : dot2 (sub2 (P iT) (P iM)) q + dot2 (sub2 L2' (P iT)) q =
    (2 * d0 * h + y2 * (d0 - r * h)) / den := by
   have hx2 : L2'.1 = xE - r * y2 := by dsimp [L2']; linarith only [ha2_eq]
   have hxM : (P iM).1 = xE - d0 := by dsimp [d0]; ring
   unfold dot2 sub2 q
   rw [hx2, hxM, hMy]
   dsimp [L2']
   field_simp [ne_of_gt hden_pos]; ring
  have hsqrt2_le : Real.sqrt 2 * h ≤ (2 * d0 * h) / den := by
   rw [le_div_iff₀ hden_pos]
   have hsq : (Real.sqrt 2 * h * den) ^ 2 ≤ (2 * d0 * h) ^ 2 := by
    have hden2 : den ^ 2 = d0 ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
    have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcalc : (Real.sqrt 2 * h * den) ^ 2 = 2 * h ^ 2 * (d0 ^ 2 + h ^ 2) := by
     calc (Real.sqrt 2 * h * den) ^ 2 = Real.sqrt 2 ^ 2 * h ^ 2 * den ^ 2 := by ring
      _ = 2 * h ^ 2 * (d0 ^ 2 + h ^ 2) := by rw [h2sq, hden2]
    rw [hcalc]
    have hd0_sq : h ^ 2 ≤ d0 ^ 2 := by nlinarith only [hd0_gt_h, hh_pos]
    nlinarith only [hd0_sq, sq_pos_of_pos hh_pos]
   have hlhs_nn : 0 ≤ Real.sqrt 2 * h * den :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hh_pos.le) hden_pos.le
   have hrhs_nn : 0 ≤ 2 * d0 * h := by nlinarith only [hd0_gt_h, hh_pos]
   nlinarith only [hsq, hlhs_nn, hrhs_nn]
  have hdiag : Real.sqrt 2 * h ≤ zt (P iM) (P iT) + zt (P iT) (P iL2) := by
   rw [← hd_TL2]
   have hpos_extra : 0 ≤ y2 * (d0 - r * h) / den :=
    div_nonneg (mul_nonneg hy2_pos.le (by linarith only [hd0_ge])) hden_pos.le
   have hadd : (2 * d0 * h) / den ≤ (2 * d0 * h + y2 * (d0 - r * h)) / den := by
    rw [add_div]; linarith only [hpos_extra]
   linarith only [hq1, hq2, hq_sum, hsqrt2_le, hadd]
  have hFM_ge : h ≤ zac P iF iM := by
   have := hVert hFM.le; rw [hF_y, hMy, sub_zero, abs_of_pos hh_pos] at this; exact this
  have hMT_ge : zt (P iM) (P iT) ≤ zac P iM iT := hDistSub hMT.le
  have hTL2_ge : zt (P iT) (P iL2) ≤ zac P iT iL2 := hDistSub hT_lt_L2.le
  have htot : zac P iF iM + zac P iM iT + zac P iT iL2 = zac P iF iL2 := by
   rw [hSubAdd hFM.le hMT.le, hSubAdd (hFM.le.trans hMT.le) hT_lt_L2.le]
  have hle := hSubLe iF iL2
  nlinarith only [hFM_ge, hMT_ge, hTL2_ge, hdiag, htot, hle]
lemma zb5 {K m n : ℕ} {W : Fin (m + 1) → Fin (n + 1)}
  (h3 : zu W) {f : Fin K → Fin (m + 1)} (hf : Monotone f)
  (hK : 0 < K) :
  zu (W ∘ f) := by
 obtain ⟨a, b, hab, hp1, hp2, hp3⟩ := h3
 let k0 : Fin K := ⟨0, hK⟩
 let kl : Fin K := ⟨K - 1, by omega⟩
 by_cases hab_eq : a = b
 ·
  subst hab_eq
  refine ⟨kl, kl, le_rfl, ?_, fun i j h1 h2 h3 => by
   have : i = j := le_antisymm h2 (h3.trans h1); rw [this],
   fun i j h1 h2 => by
   have hi : i = kl := le_antisymm (Fin.le_iff_val_le_val.mpr (by have := i.2; dsimp [kl]; omega)) h1
   have hj : j = kl := le_antisymm (Fin.le_iff_val_le_val.mpr (by have := j.2; dsimp [kl]; omega)) (h1.trans h2)
   rw [hi, hj]⟩
  intro i j hij _
  by_cases hfa : f j ≤ a
  · exact hp1 (f i) (f j) (hf hij) hfa
  ·
   by_cases hfi : a ≤ f i
   · exact hp3 (f i) (f j) hfi (hf hij)
   · exact (hp3 a (f j) le_rfl (le_of_not_ge hfa)).trans (hp1 (f i) a (le_of_not_ge hfi) le_rfl)
 ·
  have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
  let SL := Finset.univ.filter (fun i : Fin K => f i ≤ a)
  let SR := Finset.univ.filter (fun i : Fin K => b ≤ f i)
  have hL_dec : ∀ i j : Fin K, i ≤ j → f j ≤ a → W (f j) ≤ W (f i) :=
   fun i j hij hj => hp1 (f i) (f j) (hf hij) hj
  have hM_inc : ∀ i j : Fin K, i ≤ j → a ≤ f i → f j ≤ b → W (f i) ≤ W (f j) :=
   fun i j hij hi hj => hp2 (f i) (f j) hi (hf hij) hj
  have hR_dec : ∀ i j : Fin K, i ≤ j → b ≤ f i → W (f j) ≤ W (f i) :=
   fun i j hij hi => hp3 (f i) (f j) hi (hf hij)
  by_cases hSL : SL.Nonempty
  ·
   by_cases hSR : SR.Nonempty
   ·
    let iL := SL.max' hSL
    let iR := SR.min' hSR
    have hiL_le : f iL ≤ a := (Finset.mem_filter.mp (Finset.max'_mem SL hSL)).2
    have hiR_ge : b ≤ f iR := (Finset.mem_filter.mp (Finset.min'_mem SR hSR)).2
    have hiL_lt_iR : iL < iR := by
     by_contra hge; push Not at hge
     have h1 := hf hge
     exact not_lt_of_ge (hiR_ge.trans (h1.trans hiL_le)) hab_lt
    have hgt_iL : ∀ i : Fin K, iL < i → a < f i := by
     intro i hi; by_contra hle; push Not at hle
     have hm : i ≤ iL := Finset.le_max' SL i (by simp [SL, hle])
     exact not_le_of_gt hi hm
    have hlt_iR : ∀ i : Fin K, i < iR → f i < b := by
     intro i hi; by_contra hge; push Not at hge
     have hm : iR ≤ i := Finset.min'_le SR i (by simp [SR, hge])
     exact not_le_of_gt hi hm
    by_cases hadj : iL.1 + 1 = iR.1
    ·
     by_cases hcmp : W (f iR) ≤ W (f iL)
     ·
      refine ⟨kl, kl, le_rfl, ?_, fun i j h1 h2 h3 => by
       have : i = j := le_antisymm h2 (h3.trans h1); rw [this],
       fun i j h1 h2 => by
       have hi : i = kl := le_antisymm (Fin.le_iff_val_le_val.mpr (by have := i.2; dsimp [kl]; omega)) h1
       have hj : j = kl := le_antisymm (Fin.le_iff_val_le_val.mpr (by have := j.2; dsimp [kl]; omega)) (h1.trans h2)
       rw [hi, hj]⟩
      intro i j hij _
      by_cases hjL : j ≤ iL
      · exact hL_dec i j hij ((hf hjL).trans hiL_le)
      ·
       have hiR_j : iR ≤ j := Fin.le_iff_val_le_val.mpr (by
        have : ¬ j.1 ≤ iL.1 := hjL; omega)
       by_cases hiL' : i ≤ iL
       · exact (hR_dec iR j hiR_j hiR_ge).trans (hcmp.trans (hL_dec i iL hiL' hiL_le))
       ·
        have hiR_i : iR ≤ i := Fin.le_iff_val_le_val.mpr (by
         have : ¬ i.1 ≤ iL.1 := hiL'; omega)
        exact hR_dec i j hij (hiR_ge.trans (hf hiR_i))
     ·
      push Not at hcmp
      refine ⟨iL, iR, hiL_lt_iR.le, ?_, ?_, ?_⟩
      · intro i j hij hj; exact hL_dec i j hij ((hf hj).trans hiL_le)
      ·
       intro i j hi hij hj
       have hcases : i = j ∨ (i = iL ∧ j = iR) := by
        have h1 : iL.1 ≤ i.1 := hi; have h2 : i.1 ≤ j.1 := hij; have h3 : j.1 ≤ iR.1 := hj
        by_cases he : i.1 = j.1
        · left; exact Fin.ext he
        · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
       rcases hcases with rfl | ⟨rfl, rfl⟩
       · exact le_rfl
       · exact hcmp.le
      · intro i j hi hij; exact hR_dec i j hij (hiR_ge.trans (hf hi))
    ·
     have hmid_gap : iL.1 + 1 < iR.1 := by
      have : iL.1 < iR.1 := hiL_lt_iR; omega
     let m1 : Fin K := ⟨iL.1 + 1, by have := iR.2; omega⟩
     let m2 : Fin K := ⟨iR.1 - 1, by have := iR.2; omega⟩
     have hm12 : m1 ≤ m2 := by show m1.1 ≤ m2.1; dsimp [m1, m2]; omega
     have hm1_gt : iL < m1 := by show iL.1 < m1.1; dsimp [m1]; omega
     have hm2_lt : m2 < iR := by show m2.1 < iR.1; dsimp [m2]; omega
     let a' : Fin K := if W (f iL) ≤ W (f m1) then iL else m1
     let b' : Fin K := if W (f m2) ≤ W (f iR) then iR else m2
     have ha'm1 : a' ≤ m1 := by dsimp [a']; split_ifs <;> [exact hm1_gt.le; exact le_rfl]
     have hm2b' : m2 ≤ b' := by dsimp [b']; split_ifs <;> [exact hm2_lt.le; exact le_rfl]
     refine ⟨a', b', ha'm1.trans (hm12.trans hm2b'), ?_, ?_, ?_⟩
     ·
      intro i j hij hja
      by_cases hcmpL : W (f iL) ≤ W (f m1)
      ·
       have haeq : a' = iL := if_pos hcmpL
       rw [haeq] at hja; exact hL_dec i j hij ((hf hja).trans hiL_le)
      ·
       have haeq : a' = m1 := if_neg hcmpL
       rw [haeq] at hja
       by_cases hjL : j ≤ iL
       · exact hL_dec i j hij ((hf hjL).trans hiL_le)
       ·
        have hjm1 : j = m1 := Fin.ext (by
         have h1 : ¬ j.1 ≤ iL.1 := hjL; have h2 : j.1 ≤ m1.1 := hja; dsimp [m1] at h2 ⊢; omega)
        rw [hjm1]
        by_cases hiL' : i ≤ iL
        · exact (le_of_not_ge hcmpL).trans (hL_dec i iL hiL' hiL_le)
        ·
         have him1 : i = m1 := Fin.ext (by
          have h1 : ¬ i.1 ≤ iL.1 := hiL'; have h2 : i.1 ≤ j.1 := hij
          have h3 : j.1 ≤ m1.1 := hja; dsimp [m1] at h3 ⊢; omega)
         rw [him1]
     ·
      intro i j hai hij hjb
      have hstep1 : ∀ x y : Fin K, a' ≤ x → x ≤ y → y ≤ m2 → W (f x) ≤ W (f y) := by
       intro x y hax hxy hym2
       by_cases hxL : x = iL
       ·
        subst hxL
        have hcmpL : W (f iL) ≤ W (f m1) := by
         by_contra hn; have : a' = m1 := if_neg hn
         rw [this] at hax; exact not_lt_of_ge hax hm1_gt
        by_cases hyL : y = iL
        · rw [hyL]
        ·
         have hm1y : m1 ≤ y := Fin.le_iff_val_le_val.mpr (by
          have : iL.1 ≤ y.1 := hxy; have : y.1 ≠ iL.1 := fun h => hyL (Fin.ext h)
          dsimp [m1]; omega)
         exact hcmpL.trans (hM_inc m1 y hm1y (hgt_iL m1 hm1_gt).le
          (hlt_iR y (lt_of_le_of_lt hym2 hm2_lt)).le)
       ·
        have hm1x : m1 ≤ x := Fin.le_iff_val_le_val.mpr (by
         have h1 : iL.1 ≤ a'.1 := by dsimp [a']; split_ifs; exact le_rfl; exact hm1_gt.le
         have h2 : a'.1 ≤ x.1 := hax
         have h3 : x.1 ≠ iL.1 := fun h => hxL (Fin.ext h)
         dsimp [m1]; omega)
        exact hM_inc x y hxy (hgt_iL x (lt_of_lt_of_le hm1_gt hm1x)).le
         (hlt_iR y (lt_of_le_of_lt hym2 hm2_lt)).le
      by_cases hjm2 : j ≤ m2
      · exact hstep1 i j hai hij hjm2
      ·
       have hcmpR : W (f m2) ≤ W (f iR) := by
        by_contra hn; have : b' = m2 := if_neg hn
        rw [this] at hjb; exact hjm2 hjb
       have hjb' : b' = iR := if_pos hcmpR
       rw [hjb'] at hjb
       have hjR : j = iR := Fin.ext (by
        have h1 : ¬ j.1 ≤ m2.1 := hjm2; have h2 : j.1 ≤ iR.1 := hjb; dsimp [m2] at h1; omega)
       rw [hjR]
       by_cases him2 : i ≤ m2
       · exact (hstep1 i m2 hai him2 le_rfl).trans hcmpR
       ·
        have hiR' : i = iR := Fin.ext (by
         have h1 : ¬ i.1 ≤ m2.1 := him2; have h2 : i.1 ≤ j.1 := hij
         have h3 : j.1 ≤ iR.1 := hjb; dsimp [m2] at h1; omega)
        rw [hiR']
     ·
      intro i j hbi hij
      by_cases hcmpR : W (f m2) ≤ W (f iR)
      ·
       have hbeq : b' = iR := if_pos hcmpR
       rw [hbeq] at hbi; exact hR_dec i j hij (hiR_ge.trans (hf hbi))
      ·
       have hbeq : b' = m2 := if_neg hcmpR
       rw [hbeq] at hbi
       by_cases hiR' : iR ≤ i
       · exact hR_dec i j hij (hiR_ge.trans (hf hiR'))
       ·
        have him2 : i = m2 := Fin.ext (by
         have h1 : m2.1 ≤ i.1 := hbi; have h2 : ¬ iR.1 ≤ i.1 := hiR'; dsimp [m2] at h1 ⊢; omega)
        rw [him2]
        by_cases hjR' : iR ≤ j
        · exact (hR_dec iR j hjR' hiR_ge).trans (le_of_not_ge hcmpR)
        ·
         have hjm2 : j = m2 := Fin.ext (by
          have h1 : m2.1 ≤ i.1 := hbi; have h2 : i.1 ≤ j.1 := hij
          have h3 : ¬ iR.1 ≤ j.1 := hjR'; dsimp [m2] at h1 ⊢; omega)
         rw [hjm2]
   ·
    have hlt_b : ∀ i : Fin K, f i < b := by
     intro i; by_contra hge; push Not at hge
     exact hSR ⟨i, by simp [SR, hge]⟩
    let iL := SL.max' hSL
    have hiL_le : f iL ≤ a := (Finset.mem_filter.mp (Finset.max'_mem SL hSL)).2
    have hgt_iL : ∀ i : Fin K, iL < i → a < f i := by
     intro i hi; by_contra hle; push Not at hle
     exact not_le_of_gt hi (Finset.le_max' SL i (by simp [SL, hle]))
    by_cases hlast : iL = kl
    ·
     refine ⟨kl, kl, le_rfl, ?_, fun i j h1 h2 h3 => by
      have : i = j := le_antisymm h2 (h3.trans h1); rw [this],
      fun i j h1 h2 => by
      have hi : i = kl := le_antisymm (Fin.le_iff_val_le_val.mpr (by have := i.2; dsimp [kl]; omega)) h1
      have hj : j = kl := le_antisymm (Fin.le_iff_val_le_val.mpr (by have := j.2; dsimp [kl]; omega)) (h1.trans h2)
      rw [hi, hj]⟩
     intro i j hij hj; exact hL_dec i j hij ((hf (hlast ▸ hj)).trans hiL_le)
    ·
     have hiL_lt : iL.1 + 1 < K := by
      have : iL.1 ≠ K - 1 := fun h => hlast (Fin.ext h)
      have := iL.2; omega
     let m1 : Fin K := ⟨iL.1 + 1, hiL_lt⟩
     have hm1_gt : iL < m1 := by show iL.1 < m1.1; dsimp [m1]; omega
     let a' : Fin K := if W (f iL) ≤ W (f m1) then iL else m1
     have ha'l : a' ≤ kl := Fin.le_iff_val_le_val.mpr (by have := a'.2; dsimp [kl]; omega)
     refine ⟨a', kl, ha'l, ?_, ?_, fun i j h1 h2 => by
      have hi : i = kl := le_antisymm (Fin.le_iff_val_le_val.mpr (by have := i.2; dsimp [kl]; omega)) h1
      have hj : j = kl := le_antisymm (Fin.le_iff_val_le_val.mpr (by have := j.2; dsimp [kl]; omega)) (h1.trans h2)
      rw [hi, hj]⟩
     ·
      intro i j hij hja
      by_cases hcmpL : W (f iL) ≤ W (f m1)
      ·
       rw [show a' = iL from if_pos hcmpL] at hja
       exact hL_dec i j hij ((hf hja).trans hiL_le)
      ·
       rw [show a' = m1 from if_neg hcmpL] at hja
       by_cases hjL : j ≤ iL
       · exact hL_dec i j hij ((hf hjL).trans hiL_le)
       ·
        have hjm1 : j = m1 := Fin.ext (by
         have h1 : ¬ j.1 ≤ iL.1 := hjL; have h2 : j.1 ≤ m1.1 := hja; dsimp [m1] at h2 ⊢; omega)
        rw [hjm1]
        by_cases hiL' : i ≤ iL
        · exact (le_of_not_ge hcmpL).trans (hL_dec i iL hiL' hiL_le)
        ·
         have him1 : i = m1 := Fin.ext (by
          have h1 : ¬ i.1 ≤ iL.1 := hiL'; have h2 : i.1 ≤ j.1 := hij
          have h3 : j.1 ≤ m1.1 := hja; dsimp [m1] at h3 ⊢; omega)
         rw [him1]
     ·
      intro i j hai hij _
      by_cases hiL' : i = iL
      ·
       subst hiL'
       have hcmpL : W (f iL) ≤ W (f m1) := by
        by_contra hn; rw [show a' = m1 from if_neg hn] at hai
        exact not_lt_of_ge hai hm1_gt
       by_cases hjL : j = iL
       · rw [hjL]
       ·
        have hm1j : m1 ≤ j := Fin.le_iff_val_le_val.mpr (by
         have : iL.1 ≤ j.1 := hij; have : j.1 ≠ iL.1 := fun h => hjL (Fin.ext h)
         dsimp [m1]; omega)
        exact hcmpL.trans (hM_inc m1 j hm1j (hgt_iL m1 hm1_gt).le (hlt_b j).le)
      ·
       have hm1i : m1 ≤ i := Fin.le_iff_val_le_val.mpr (by
        have h1 : iL.1 ≤ a'.1 := by dsimp [a']; split_ifs; exact le_rfl; exact hm1_gt.le
        have h2 : a'.1 ≤ i.1 := hai; have h3 : i.1 ≠ iL.1 := fun h => hiL' (Fin.ext h)
        dsimp [m1]; omega)
       exact hM_inc i j hij (hgt_iL i (lt_of_lt_of_le hm1_gt hm1i)).le (hlt_b j).le
  ·
   have hgt_a : ∀ i : Fin K, a < f i := by
    intro i; by_contra hle; push Not at hle
    exact hSL ⟨i, by simp [SL, hle]⟩
   by_cases hSR : SR.Nonempty
   ·
    let iR := SR.min' hSR
    have hiR_ge : b ≤ f iR := (Finset.mem_filter.mp (Finset.min'_mem SR hSR)).2
    have hlt_iR : ∀ i : Fin K, i < iR → f i < b := by
     intro i hi; by_contra hge; push Not at hge
     exact not_le_of_gt hi (Finset.min'_le SR i (by simp [SR, hge]))
    by_cases hzero : iR = k0
    ·
     refine ⟨k0, k0, le_rfl, fun i j h1 h2 => by
      have hi : i = k0 := Fin.ext (by have : i.1 ≤ j.1 := h1; have : j.1 ≤ 0 := h2; dsimp [k0]; omega)
      have hj : j = k0 := Fin.ext (by have : j.1 ≤ 0 := h2; dsimp [k0]; omega)
      rw [hi, hj], fun i j h1 h2 h3 => by
      have : i = j := le_antisymm h2 (h3.trans h1); rw [this], ?_⟩
     intro i j h1 h2; exact hR_dec i j h2 (hiR_ge.trans (hf (hzero ▸ h1)))
    ·
     have hiR_pos : 0 < iR.1 := by
      have : iR.1 ≠ 0 := fun h => hzero (Fin.ext h); omega
     let m2 : Fin K := ⟨iR.1 - 1, by have := iR.2; omega⟩
     have hm2_lt : m2 < iR := by show m2.1 < iR.1; dsimp [m2]; omega
     let b' : Fin K := if W (f m2) ≤ W (f iR) then iR else m2
     have hk0b' : k0 ≤ b' := Fin.le_iff_val_le_val.mpr (by dsimp [k0]; omega)
     refine ⟨k0, b', hk0b', fun i j h1 h2 => by
      have hi : i = k0 := Fin.ext (by have : i.1 ≤ j.1 := h1; have : j.1 ≤ 0 := h2; dsimp [k0]; omega)
      have hj : j = k0 := Fin.ext (by have : j.1 ≤ 0 := h2; dsimp [k0]; omega)
      rw [hi, hj], ?_, ?_⟩
     ·
      intro i j _ hij hjb
      by_cases hjm2 : j ≤ m2
      · exact hM_inc i j hij (hgt_a i).le (hlt_iR j (lt_of_le_of_lt hjm2 hm2_lt)).le
      ·
       have hcmpR : W (f m2) ≤ W (f iR) := by
        by_contra hn; rw [show b' = m2 from if_neg hn] at hjb; exact hjm2 hjb
       rw [show b' = iR from if_pos hcmpR] at hjb
       have hjR : j = iR := Fin.ext (by
        have h1 : ¬ j.1 ≤ m2.1 := hjm2; have h2 : j.1 ≤ iR.1 := hjb; dsimp [m2] at h1; omega)
       rw [hjR]
       by_cases him2 : i ≤ m2
       · exact (hM_inc i m2 him2 (hgt_a i).le (hlt_iR m2 hm2_lt).le).trans hcmpR
       ·
        have hiR' : i = iR := Fin.ext (by
         have h1 : ¬ i.1 ≤ m2.1 := him2; have h2 : i.1 ≤ j.1 := hij
         have h3 : j.1 ≤ iR.1 := hjb; dsimp [m2] at h1; omega)
        rw [hiR']
     ·
      intro i j hbi hij
      by_cases hcmpR : W (f m2) ≤ W (f iR)
      ·
       rw [show b' = iR from if_pos hcmpR] at hbi
       exact hR_dec i j hij (hiR_ge.trans (hf hbi))
      ·
       rw [show b' = m2 from if_neg hcmpR] at hbi
       by_cases hiR' : iR ≤ i
       · exact hR_dec i j hij (hiR_ge.trans (hf hiR'))
       ·
        have him2 : i = m2 := Fin.ext (by
         have h1 : m2.1 ≤ i.1 := hbi; have h2 : ¬ iR.1 ≤ i.1 := hiR'; dsimp [m2] at h1 ⊢; omega)
        rw [him2]
        by_cases hjR' : iR ≤ j
        · exact (hR_dec iR j hjR' hiR_ge).trans (le_of_not_ge hcmpR)
        ·
         have hjm2 : j = m2 := Fin.ext (by
          have h1 : m2.1 ≤ i.1 := hbi; have h2 : i.1 ≤ j.1 := hij
          have h3 : ¬ iR.1 ≤ j.1 := hjR'; dsimp [m2] at h1 ⊢; omega)
         rw [hjm2]
   ·
    have hlt_b : ∀ i : Fin K, f i < b := by
     intro i; by_contra hge; push Not at hge; exact hSR ⟨i, by simp [SR, hge]⟩
    refine ⟨k0, kl, Fin.le_iff_val_le_val.mpr (by dsimp [k0, kl]; omega),
     fun i j h1 h2 => by
      have hi : i = k0 := Fin.ext (by have : i.1 ≤ j.1 := h1; have : j.1 ≤ 0 := h2; dsimp [k0]; omega)
      have hj : j = k0 := Fin.ext (by have : j.1 ≤ 0 := h2; dsimp [k0]; omega)
      rw [hi, hj],
     fun i j _ hij _ => hM_inc i j hij (hgt_a i).le (hlt_b j).le,
     fun i j h1 h2 => by
      have hi : i = kl := le_antisymm (Fin.le_iff_val_le_val.mpr (by have := i.2; dsimp [kl]; omega)) h1
      have hj : j = kl := le_antisymm (Fin.le_iff_val_le_val.mpr (by have := j.2; dsimp [kl]; omega)) (h1.trans h2)
      rw [hi, hj]⟩
lemma zgf {m : ℕ} {P : Fin (m + 1) → V2} {W : Fin (m + 1) ≃ Fin (m + 1)}
  (hW : zbe m (P ∘ W)) :
  let P' : Fin (m + 1) → V2 := fun i => zaa (P i.rev)
  let W' : Fin (m + 1) ≃ Fin (m + 1) :=
   (Fin.revPerm.trans W).trans Fin.revPerm
  zbe m (P' ∘ W') := by
 intro P' W'
 have hcomp : ∀ k : Fin (m + 1), (P' ∘ W') k = zaa (P (W k.rev)) := fun k => by
  simp [P', W']
 refine ⟨hW.hm, ?_, ?_, ?_, ?_, ?_⟩
 · rw [hcomp, Fin.rev_zero]; simpa [zaa] using hW.hym
 · rw [hcomp, Fin.rev_last]; simpa [zaa] using hW.hy0
 ·
  rw [hcomp, hcomp, Fin.rev_zero, Fin.rev_last]
  have h := hW.hx; dsimp [Function.comp, zaa] at h ⊢; linarith
 · intro k; rw [hcomp]; simpa [zaa] using hW.hy_nn k.rev
 ·
  intro j k hk1 hk2
  rw [hcomp, hcomp, hcomp]
  let j' : Fin m := j.rev
  have h1 : j.castSucc.rev = j'.succ := by ext; simp [j', Fin.rev]; omega
  have h2 : j.succ.rev = j'.castSucc := by ext; simp [j', Fin.rev]
  rw [h1, h2]
  have hne1 : k.rev ≠ j'.castSucc := fun h => hk2 (Fin.rev_injective (by rw [h, h2]))
  have hne2 : k.rev ≠ j'.succ := fun h => hk1 (Fin.rev_injective (by rw [h, h1]))
  have hlt := hW.strict_right j' k.rev hne1 hne2
  dsimp [Function.comp, zh, sub2, zaa] at hlt ⊢
  linarith
lemma zdd {m : ℕ} {W : Fin (m + 1) ≃ Fin (m + 1)}
  (h3 : zu W) :
  let W' : Fin (m + 1) ≃ Fin (m + 1) := (Fin.revPerm.trans W).trans Fin.revPerm
  zu W' := by
 intro W'
 obtain ⟨a, b, hab, hp1, hp2, hp3⟩ := h3
 have hW' : ∀ k, W' k = (W k.rev).rev := fun k => rfl
 refine ⟨b.rev, a.rev, Fin.rev_le_rev.mpr hab, ?_, ?_, ?_⟩
 ·
  intro i j hij hjb
  rw [hW', hW', Fin.rev_le_rev]
  exact hp3 j.rev i.rev (by simpa using Fin.rev_le_rev.mpr hjb) (Fin.rev_le_rev.mpr hij)
 ·
  intro i j hbi hij hja
  rw [hW', hW', Fin.rev_le_rev]
  exact hp2 j.rev i.rev (by simpa using Fin.rev_le_rev.mpr hja) (Fin.rev_le_rev.mpr hij)
   (by simpa using Fin.rev_le_rev.mpr hbi)
 ·
  intro i j hai hij
  rw [hW', hW', Fin.rev_le_rev]
  exact hp1 j.rev i.rev (Fin.rev_le_rev.mpr hij) (by simpa using Fin.rev_le_rev.mpr hai)
lemma ze6 (a b : V2) (hne : a ≠ b) :
  ∃ cr sr : ℝ, cr ^ 2 + sr ^ 2 = 1 ∧
   rot2 cr sr (sub2 b a) = (zt a b, 0) ∧ 0 < zt a b := by
 have hd_pos : 0 < zt a b := by
  unfold zt zn ze; apply Real.sqrt_pos.mpr
  by_contra hle; push Not at hle
  have h1 : a.1 - b.1 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
  have h2 : a.2 - b.2 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
  exact hne (Prod.ext (by linarith) (by linarith))
 let L := zt a b
 let cr := (b.1 - a.1) / L
 let sr := -(b.2 - a.2) / L
 have hLsq : L ^ 2 = (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
  dsimp [L, zt, zn, ze]
  rw [Real.sq_sqrt (by positivity)]; ring
 have hLne : L ≠ 0 := ne_of_gt hd_pos
 refine ⟨cr, sr, ?_, ?_, hd_pos⟩
 · dsimp [cr, sr]; field_simp [hLne]; linarith
 ·
  apply Prod.ext
  · dsimp [rot2, sub2, cr, sr]; field_simp [hLne]; linarith
  · dsimp [rot2, sub2, cr, sr]; field_simp [hLne]; ring
private lemma za7 (x m : ℕ) : (x % m + 1) % m = (x + 1) % m := by
 rw [Nat.add_mod (x % m) 1 m, Nat.mod_mod, ← Nat.add_mod]
lemma zhv (cr sr : ℝ) (fl : Bool) (sh u v : V2) :
  sub2 (zao cr sr fl sh u) (zao cr sr fl sh v) =
  if fl then zdp (rot2 cr sr (sub2 u v)) else rot2 cr sr (sub2 u v) := by
 cases fl <;> (apply Prod.ext <;> dsimp [zao, add2, sub2, zdp, rot2] <;> ring)
lemma zdh {m : ℕ} (P : Fin (m + 1) → V2)
  (e : Fin (m + 1) ≃ Fin (m + 1))
  (hC : zae (m + 1) (P ∘ e))
  (r : Fin (m + 1)) :
  let F := r; let T := zg r
  ∃ cr sr : ℝ, ∃ sh : V2, cr ^ 2 + sr ^ 2 = 1 ∧
   let P' := fun i => zao cr sr false sh (P i)
   let W : Fin (m + 1) ≃ Fin (m + 1) :=
    {
     toFun := fun k => e (z6 F k.1)
     invFun := fun i => ⟨zc (e.symm i) F, zab _ _⟩
     left_inv := by
      intro k; ext
      change zc (e.symm (e (z6 F k.1))) F = k.1
      rw [e.symm_apply_apply]
      dsimp [zc, z6]
      have hk : k.1 < m + 1 := k.2
      have hF : F.1 < m + 1 := F.2
      rw [Nat.mod_eq_of_lt hk]
      by_cases h1 : k.1 ≤ F.1
      ·
       have ha : (F.1 + (m + 1) - k.1) % (m + 1) = F.1 - k.1 := by
        have : F.1 + (m + 1) - k.1 = (F.1 - k.1) + (m + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
       rw [ha]
       have : F.1 + (m + 1) - (F.1 - k.1) = k.1 + (m + 1) := by omega
       rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      ·
       have ha : (F.1 + (m + 1) - k.1) % (m + 1) = F.1 + (m + 1) - k.1 :=
        Nat.mod_eq_of_lt (by omega)
       rw [ha]
       have : F.1 + (m + 1) - (F.1 + (m + 1) - k.1) = k.1 := by omega
       rw [this, Nat.mod_eq_of_lt hk]
     right_inv := by
      intro i
      change e (z6 F (zc (e.symm i) F)) = i
      suffices h : z6 F (zc (e.symm i) F) = e.symm i by rw [h, e.apply_symm_apply]
      ext; dsimp [z6, zc]
      set x := (e.symm i).1
      have hx : x < m + 1 := (e.symm i).2
      have hF : F.1 < m + 1 := F.2
      have hd_lt : (F.1 + (m + 1) - x) % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
      rw [Nat.mod_eq_of_lt hd_lt]
      by_cases h1 : x ≤ F.1
      ·
       have hd : (F.1 + (m + 1) - x) % (m + 1) = F.1 - x := by
        have : F.1 + (m + 1) - x = (F.1 - x) + (m + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
       rw [hd]
       have : F.1 + (m + 1) - (F.1 - x) = x + (m + 1) := by omega
       rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      ·
       have hd : (F.1 + (m + 1) - x) % (m + 1) = F.1 + (m + 1) - x :=
        Nat.mod_eq_of_lt (by omega)
       rw [hd]
       have : F.1 + (m + 1) - (F.1 + (m + 1) - x) = x := by omega
       rw [this, Nat.mod_eq_of_lt hx] }
   W 0 = e F ∧ W (Fin.last m) = e T ∧ zbe m (P' ∘ W) := by
 intro F T
 have hm2 : 2 ≤ m := by have := hC.hm; omega
 have hFT_ne : P (e F) ≠ P (e T) := by
  intro heq
  have hs : ∃ s : Fin (m + 1), s ≠ F ∧ s ≠ T := by
   refine ⟨zg T, ?_, ?_⟩
   ·
    intro h; have := congrArg Fin.val h; dsimp [zg, T] at this
    have hF : F.1 < m + 1 := F.2
    by_cases h1 : F.1 + 1 < m + 1
    ·
     rw [Nat.mod_eq_of_lt h1] at this
     by_cases h2 : F.1 + 2 < m + 1
     · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
     ·
      have heq' : F.1 + 1 + 1 = m + 1 := by omega
      rw [heq', Nat.mod_self] at this; omega
    ·
     have h1' : F.1 + 1 = m + 1 := by omega
     rw [h1', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at this; omega
   ·
    intro h; have := congrArg Fin.val h; dsimp [zg] at this
    have hT : T.1 < m + 1 := T.2
    by_cases h1 : T.1 + 1 < m + 1
    · rw [Nat.mod_eq_of_lt h1] at this; omega
    ·
     have heq' : T.1 + 1 = m + 1 := by omega
     rw [heq', Nat.mod_self] at this; omega
  obtain ⟨s, hs1, hs2⟩ := hs
  have hpos := hC.strict_left F s hs1 hs2
  dsimp [Function.comp] at hpos; rw [← heq] at hpos
  unfold zh sub2 at hpos; linarith
 obtain ⟨cr, sr, hcs, hrot, hLpos⟩ := ze6 (P (e F)) (P (e T)) hFT_ne
 let sh : V2 := (-(rot2 cr sr (P (e F))).1, -(rot2 cr sr (P (e F))).2)
 refine ⟨cr, sr, sh, hcs, ?_, ?_, ?_⟩
 ·
  show e (z6 F 0) = e F
  congr 1; ext; dsimp [z6]; simp [Nat.mod_eq_of_lt F.2]
 ·
  show e (z6 F m) = e T
  congr 1; ext; dsimp [z6, T, zg]
  rw [Nat.mod_eq_of_lt (by omega : m < m + 1)]
  have : F.1 + (m + 1) - m = F.1 + 1 := by omega
  rw [this]
 ·
  let P' := fun i => zao cr sr false sh (P i)
  have hPF : P' (e F) = (0, 0) := by
   apply Prod.ext <;> dsimp [P', zao, add2, sh] <;> ring
  have hPT : P' (e T) = (zt (P (e F)) (P (e T)), 0) := by
   have hsub := zhv cr sr false sh (P (e T)) (P (e F))
   rw [if_neg Bool.false_ne_true, hrot] at hsub
   change sub2 (P' (e T)) (P' (e F)) = _ at hsub
   rw [hPF] at hsub
   apply Prod.ext
   · have := congrArg Prod.fst hsub; dsimp [sub2] at this; linarith
   · have := congrArg Prod.snd hsub; dsimp [sub2] at this; linarith
  have hW0 : z6 F 0 = F := by ext; dsimp [z6]; simp [Nat.mod_eq_of_lt F.2]
  have hWm : z6 F m = T := by
   ext; dsimp [z6, T, F, zg]; rw [Nat.mod_eq_of_lt (by omega : m < m + 1)]
   congr 1; omega
  have hcr_iso : ∀ a b c : V2,
    zh (sub2 (zao cr sr false sh b) (zao cr sr false sh a))
        (sub2 (zao cr sr false sh c) (zao cr sr false sh a)) =
    zh (sub2 b a) (sub2 c a) := by
   intro a b c; dsimp [zao, add2, sub2, rot2, zh]
   linear_combination ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) * hcs
  refine ⟨hm2, ?_, ?_, ?_, ?_, ?_⟩
  · show (P' (e (z6 F 0))).2 = 0; rw [hW0, hPF]
  · show (P' (e (z6 F m))).2 = 0; rw [hWm, hPT]
  · show (P' (e (z6 F 0))).1 < (P' (e (z6 F m))).1; rw [hW0, hWm, hPF, hPT]; exact hLpos
  ·
   intro k
   show 0 ≤ (P' (e (z6 F k.1))).2
   by_cases hk0 : z6 F k.1 = F
   · rw [hk0, hPF]
   ·
    by_cases hkm : z6 F k.1 = T
    · rw [hkm, hPT]
    ·
     have hpos := hC.strict_left F (z6 F k.1) hk0 hkm
     have hcr := hcr_iso (P (e F)) (P (e T)) (P (e (z6 F k.1)))
     change zh (sub2 (P' (e T)) (P' (e F))) (sub2 (P' (e (z6 F k.1))) (P' (e F))) = _ at hcr
     rw [hPF, hPT] at hcr
     dsimp [Function.comp, zh, sub2] at hpos hcr
     have : 0 < zt (P (e F)) (P (e T)) * (P' (e (z6 F k.1))).2 := by linarith
     nlinarith
  ·
   intro j k hk1 hk2
   show zh (sub2 (P' (e (z6 F (j.1 + 1)))) (P' (e (z6 F j.1))))
         (sub2 (P' (e (z6 F k.1))) (P' (e (z6 F j.1)))) < 0
   rw [hcr_iso]
   set a := z6 F (j.1 + 1)
   set b := z6 F j.1
   set c := z6 F k.1
   have hsucc : zg a = b := by
    ext; dsimp [zg, a, b, z6]
    have hj : j.1 < m := j.2
    have hF : F.1 < m + 1 := F.2
    rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < m + 1), Nat.mod_eq_of_lt (by omega : j.1 < m + 1)]
    rw [za7]
    congr 1; omega
   have hca : c ≠ a := by
    intro h; apply hk2; ext
    have h1 : z6 F k.1 = z6 F (j.1 + 1) := h
    have h2 := congrArg Fin.val h1
    dsimp [z6] at h2
    rw [Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt (by have := j.2; omega : j.1 + 1 < m + 1)] at h2
    have hF : F.1 < m + 1 := F.2; have hk' : k.1 < m + 1 := k.2; have hj' : j.1 < m := j.2
    by_cases c1 : k.1 ≤ F.1 <;> by_cases c2 : j.1 + 1 ≤ F.1
    ·
     rw [show F.1 + (m + 1) - k.1 = (F.1 - k.1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
     rw [show F.1 + (m + 1) - (j.1 + 1) = (F.1 - (j.1 + 1)) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
     simp; omega
    ·
     rw [show F.1 + (m + 1) - k.1 = (F.1 - k.1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
     rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
    ·
     rw [Nat.mod_eq_of_lt (by omega)] at h2
     rw [show F.1 + (m + 1) - (j.1 + 1) = (F.1 - (j.1 + 1)) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; simp; omega
   have hcb : c ≠ zg a := by
    rw [hsucc]; intro h; apply hk1; ext
    have h1 : z6 F k.1 = z6 F j.1 := h
    have h2 := congrArg Fin.val h1; dsimp [z6] at h2
    rw [Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt (by have := j.2; omega : j.1 < m + 1)] at h2
    have hF : F.1 < m + 1 := F.2; have hk' : k.1 < m + 1 := k.2; have hj' : j.1 < m := j.2
    by_cases c1 : k.1 ≤ F.1 <;> by_cases c2 : j.1 ≤ F.1
    ·
     rw [show F.1 + (m + 1) - k.1 = (F.1 - k.1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
     rw [show F.1 + (m + 1) - j.1 = (F.1 - j.1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
     simp; omega
    ·
     rw [show F.1 + (m + 1) - k.1 = (F.1 - k.1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2
     rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
    ·
     rw [Nat.mod_eq_of_lt (by omega)] at h2
     rw [show F.1 + (m + 1) - j.1 = (F.1 - j.1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2; simp; omega
   have hpos := hC.strict_left a c hca hcb
   rw [hsucc] at hpos
   dsimp [Function.comp, zh, sub2] at hpos ⊢
   linarith
lemma zdg {m : ℕ} (P : Fin (m + 1) → V2)
  (e : Fin (m + 1) ≃ Fin (m + 1))
  (hC : zae (m + 1) (P ∘ e))
  (r : Fin (m + 1)) :
  let T := r; let F := zg r
  ∃ cr sr : ℝ, ∃ sh : V2, cr ^ 2 + sr ^ 2 = 1 ∧
   let P' := fun i => zao cr sr true sh (P i)
   let W : Fin (m + 1) ≃ Fin (m + 1) :=
    {
     toFun := fun k => e (z0 F k.1)
     invFun := fun i => ⟨zc F (e.symm i), zab _ _⟩
     left_inv := by
      intro k; ext
      change zc F (e.symm (e (z0 F k.1))) = k.1
      rw [e.symm_apply_apply]
      dsimp [zc, z0]
      have hk : k.1 < m + 1 := k.2; have hF : F.1 < m + 1 := F.2
      by_cases h1 : F.1 + k.1 < m + 1
      ·
       rw [Nat.mod_eq_of_lt h1]
       have : F.1 + k.1 + (m + 1) - F.1 = k.1 + (m + 1) := by omega
       rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      ·
       have ha : (F.1 + k.1) % (m + 1) = F.1 + k.1 - (m + 1) := by
        have hsp : F.1 + k.1 = (F.1 + k.1 - (m + 1)) + (m + 1) := by omega
        conv_lhs => rw [hsp]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
       rw [ha]
       have : F.1 + k.1 - (m + 1) + (m + 1) - F.1 = k.1 := by omega
       rw [this, Nat.mod_eq_of_lt hk]
     right_inv := by
      intro i
      change e (z0 F (zc F (e.symm i))) = i
      suffices h : z0 F (zc F (e.symm i)) = e.symm i by rw [h, e.apply_symm_apply]
      ext; dsimp [z0, zc]
      set x := (e.symm i).1
      have hx : x < m + 1 := (e.symm i).2; have hF : F.1 < m + 1 := F.2
      by_cases h1 : F.1 ≤ x
      ·
       have hd : (x + (m + 1) - F.1) % (m + 1) = x - F.1 := by
        have : x + (m + 1) - F.1 = (x - F.1) + (m + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
       rw [hd, show F.1 + (x - F.1) = x by omega, Nat.mod_eq_of_lt hx]
      ·
       have hd : (x + (m + 1) - F.1) % (m + 1) = x + (m + 1) - F.1 := Nat.mod_eq_of_lt (by omega)
       rw [hd]
       have : F.1 + (x + (m + 1) - F.1) = x + (m + 1) := by omega
       rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx] }
   W 0 = e F ∧ W (Fin.last m) = e T ∧ zbe m (P' ∘ W) := by
 intro T F
 have hm2 : 2 ≤ m := by have := hC.hm; omega
 have hFT_ne : P (e F) ≠ P (e T) := by
  intro heq
  have hs : ∃ s : Fin (m + 1), s ≠ T ∧ s ≠ F := by
   refine ⟨zg F, ?_, ?_⟩
   ·
    intro h; have := congrArg Fin.val h; dsimp [zg, F] at this
    have hT : T.1 < m + 1 := T.2
    by_cases h1 : T.1 + 1 < m + 1
    ·
     rw [Nat.mod_eq_of_lt h1] at this
     by_cases h2 : T.1 + 2 < m + 1
     · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
     ·
      have heq' : T.1 + 1 + 1 = m + 1 := by omega
      rw [heq', Nat.mod_self] at this; omega
    ·
     have h1' : T.1 + 1 = m + 1 := by omega
     rw [h1', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at this; omega
   ·
    intro h; have := congrArg Fin.val h; dsimp [zg] at this
    have hF : F.1 < m + 1 := F.2
    by_cases h1 : F.1 + 1 < m + 1
    · rw [Nat.mod_eq_of_lt h1] at this; omega
    ·
     have heq' : F.1 + 1 = m + 1 := by omega
     rw [heq', Nat.mod_self] at this; omega
  obtain ⟨s, hs1, hs2⟩ := hs
  have hpos := hC.strict_left T s hs1 hs2
  dsimp [Function.comp] at hpos; rw [heq] at hpos
  unfold zh sub2 at hpos; linarith
 obtain ⟨cr, sr, hcs, hrot, hLpos⟩ := ze6 (P (e F)) (P (e T)) hFT_ne
 let sh : V2 := (-(zdp (rot2 cr sr (P (e F)))).1, -(zdp (rot2 cr sr (P (e F)))).2)
 refine ⟨cr, sr, sh, hcs, ?_, ?_, ?_⟩
 · show e (z0 F 0) = e F; congr 1; ext; dsimp [z0]; simp [Nat.mod_eq_of_lt F.2]
 ·
  show e (z0 F m) = e T
  congr 1; ext; dsimp [z0, F, zg]
  have hT : T.1 < m + 1 := T.2
  rw [Nat.add_mod ((T.1 + 1) % (m + 1)) m (m + 1), Nat.mod_mod, ← Nat.add_mod]
  have : T.1 + 1 + m = T.1 + (m + 1) := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hT]
 ·
  let P' := fun i => zao cr sr true sh (P i)
  have hPF : P' (e F) = (0, 0) := by
   apply Prod.ext <;> dsimp [P', zao, add2, sh] <;> ring
  have hPT : P' (e T) = (zt (P (e F)) (P (e T)), 0) := by
   have hsub := zhv cr sr true sh (P (e T)) (P (e F))
   rw [if_pos rfl, hrot] at hsub
   change sub2 (P' (e T)) (P' (e F)) = zdp (zt (P (e F)) (P (e T)), 0) at hsub
   rw [hPF] at hsub
   apply Prod.ext
   · have := congrArg Prod.fst hsub; dsimp [sub2, zdp] at this; linarith
   · have := congrArg Prod.snd hsub; dsimp [sub2, zdp] at this; linarith
  have hW0 : z0 F 0 = F := by ext; dsimp [z0]; simp [Nat.mod_eq_of_lt F.2]
  have hWm : z0 F m = T := by
   ext; dsimp [z0, F, zg]
   rw [Nat.add_mod ((T.1 + 1) % (m + 1)) m (m + 1), Nat.mod_mod, ← Nat.add_mod]
   have : T.1 + 1 + m = T.1 + (m + 1) := by omega
   rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt T.2]
  have hcr_iso : ∀ a b c : V2,
    zh (sub2 (zao cr sr true sh b) (zao cr sr true sh a))
        (sub2 (zao cr sr true sh c) (zao cr sr true sh a)) =
    -zh (sub2 b a) (sub2 c a) := by
   intro a b c; dsimp [zao, add2, sub2, zdp, rot2, zh]
   linear_combination (-(b.1 - a.1) * (c.2 - a.2) + (b.2 - a.2) * (c.1 - a.1)) * hcs
  refine ⟨hm2, ?_, ?_, ?_, ?_, ?_⟩
  · show (P' (e (z0 F 0))).2 = 0; rw [hW0, hPF]
  · show (P' (e (z0 F m))).2 = 0; rw [hWm, hPT]
  · show (P' (e (z0 F 0))).1 < (P' (e (z0 F m))).1; rw [hW0, hWm, hPF, hPT]; exact hLpos
  ·
   intro k
   show 0 ≤ (P' (e (z0 F k.1))).2
   by_cases hk0 : z0 F k.1 = F
   · rw [hk0, hPF]
   ·
    by_cases hkm : z0 F k.1 = T
    · rw [hkm, hPT]
    ·
     have hpos := hC.strict_left T (z0 F k.1) hkm hk0
     have hcr := hcr_iso (P (e F)) (P (e T)) (P (e (z0 F k.1)))
     change zh (sub2 (P' (e T)) (P' (e F))) (sub2 (P' (e (z0 F k.1))) (P' (e F))) = _ at hcr
     rw [hPF, hPT] at hcr
     dsimp [Function.comp, zh, sub2] at hpos hcr
     have : 0 < zt (P (e F)) (P (e T)) * (P' (e (z0 F k.1))).2 := by linarith
     nlinarith
  ·
   intro j k hk1 hk2
   show zh (sub2 (P' (e (z0 F (j.1 + 1)))) (P' (e (z0 F j.1))))
         (sub2 (P' (e (z0 F k.1))) (P' (e (z0 F j.1)))) < 0
   rw [hcr_iso]
   set a := z0 F j.1
   set b := z0 F (j.1 + 1)
   set c := z0 F k.1
   have hsucc : zg a = b := by
    ext; dsimp [zg, a, b, z0]
    rw [za7, Nat.add_assoc]
   have hca : c ≠ a := by
    intro h; apply hk1; ext
    have h1 : z0 F k.1 = z0 F j.1 := h
    have h2 := congrArg Fin.val h1; dsimp [z0] at h2
    have hF : F.1 < m + 1 := F.2; have hk' : k.1 < m + 1 := k.2; have hj' : j.1 < m := j.2
    by_cases c1 : F.1 + k.1 < m + 1 <;> by_cases c2 : F.1 + j.1 < m + 1
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h2; simp; omega
    ·
     rw [Nat.mod_eq_of_lt c1] at h2
     have hsp : (F.1 + j.1) % (m + 1) = F.1 + j.1 - (m + 1) := by
      have h' : F.1 + j.1 = (F.1 + j.1 - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [h']; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     rw [hsp] at h2; omega
    ·
     rw [Nat.mod_eq_of_lt c2] at h2
     have hsp : (F.1 + k.1) % (m + 1) = F.1 + k.1 - (m + 1) := by
      have h' : F.1 + k.1 = (F.1 + k.1 - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [h']; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     rw [hsp] at h2; omega
    ·
     have hsp1 : (F.1 + k.1) % (m + 1) = F.1 + k.1 - (m + 1) := by
      have h' : F.1 + k.1 = (F.1 + k.1 - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [h']; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     have hsp2 : (F.1 + j.1) % (m + 1) = F.1 + j.1 - (m + 1) := by
      have h' : F.1 + j.1 = (F.1 + j.1 - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [h']; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     rw [hsp1, hsp2] at h2; simp; omega
   have hcb : c ≠ zg a := by
    rw [hsucc]; intro h; apply hk2; ext
    have h1 : z0 F k.1 = z0 F (j.1 + 1) := h
    have h2 := congrArg Fin.val h1; dsimp [z0] at h2
    have hF : F.1 < m + 1 := F.2; have hk' : k.1 < m + 1 := k.2; have hj' : j.1 < m := j.2
    by_cases c1 : F.1 + k.1 < m + 1 <;> by_cases c2 : F.1 + (j.1 + 1) < m + 1
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h2; simp; omega
    ·
     rw [Nat.mod_eq_of_lt c1] at h2
     have hsp : (F.1 + (j.1 + 1)) % (m + 1) = F.1 + (j.1 + 1) - (m + 1) := by
      have h' : F.1 + (j.1 + 1) = (F.1 + (j.1 + 1) - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [h']; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     rw [hsp] at h2; omega
    ·
     rw [Nat.mod_eq_of_lt c2] at h2
     have hsp : (F.1 + k.1) % (m + 1) = F.1 + k.1 - (m + 1) := by
      have h' : F.1 + k.1 = (F.1 + k.1 - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [h']; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     rw [hsp] at h2; omega
    ·
     have hsp1 : (F.1 + k.1) % (m + 1) = F.1 + k.1 - (m + 1) := by
      have h' : F.1 + k.1 = (F.1 + k.1 - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [h']; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     have hsp2 : (F.1 + (j.1 + 1)) % (m + 1) = F.1 + (j.1 + 1) - (m + 1) := by
      have h' : F.1 + (j.1 + 1) = (F.1 + (j.1 + 1) - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [h']; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     rw [hsp1, hsp2] at h2; simp; omega
   have hpos := hC.strict_left a c hca hcb
   rw [hsucc] at hpos; dsimp [Function.comp] at hpos; linarith
lemma zct {m : ℕ} (V : Fin (m + 1) → V2)
  (hC : zae (m + 1) V)
  (vM : Fin (m + 1)) (u : V2)
  (hPred : dot2 (V (zaf vM)) u ≤ dot2 (V vM) u)
  (hSucc : dot2 (V (zg vM)) u ≤ dot2 (V vM) u) :
  ∀ s : Fin (m + 1), dot2 (V s) u ≤ dot2 (V vM) u := by
 have hm3 : 3 ≤ m + 1 := hC.hm
 have hsp : zg (zaf vM) = vM := by
  ext; dsimp [zg, zaf]
  have hv : vM.1 < m + 1 := vM.2
  by_cases h0 : vM.1 = 0
  · rw [h0]; simp [Nat.mod_eq_of_lt (by omega : m < m + 1)]
  ·
   have h1 : (vM.1 + m) % (m + 1) = vM.1 - 1 := by
    have : vM.1 + m = (vM.1 - 1) + (m + 1) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
   rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hv]
 have hne_pc : zg vM ≠ zaf vM := by
  intro h; have := congrArg Fin.val h; dsimp [zg, zaf] at this
  have hv : vM.1 < m + 1 := vM.2
  by_cases h0 : vM.1 = 0
  · rw [h0] at this; simp [Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.mod_eq_of_lt (by omega : m < m + 1)] at this; omega
  ·
   have h1 : (vM.1 + m) % (m + 1) = vM.1 - 1 := by
    have : vM.1 + m = (vM.1 - 1) + (m + 1) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
   rw [h1] at this
   by_cases h2 : vM.1 + 1 < m + 1
   · rw [Nat.mod_eq_of_lt h2] at this; omega
   ·
    have h2' : vM.1 + 1 = m + 1 := by omega
    rw [h2', Nat.mod_self] at this; omega
 have hne_cm : zg vM ≠ vM := by
  intro h; have := congrArg Fin.val h; dsimp [zg] at this
  have hv : vM.1 < m + 1 := vM.2
  by_cases h2 : vM.1 + 1 < m + 1
  · rw [Nat.mod_eq_of_lt h2] at this; omega
  ·
   have h2' : vM.1 + 1 = m + 1 := by omega
   rw [h2', Nat.mod_self] at this; omega
 intro s
 by_cases hsM : s = vM
 · rw [hsM]
 by_cases hsP : s = zaf vM
 · rw [hsP]; exact hPred
 by_cases hsC : s = zg vM
 · rw [hsC]; exact hSucc
 set A := V (zaf vM); set B := V vM; set C := V (zg vM); set S := V s
 have hD : 0 < det3 A B C := by
  have h := hC.strict_left (zaf vM) (zg vM) hne_pc (by rw [hsp]; exact hne_cm)
  rw [hsp] at h; exact h
 have hABS : 0 < det3 A B S := by
  have h := hC.strict_left (zaf vM) s hsP (by rw [hsp]; exact hsM)
  rw [hsp] at h; exact h
 have hBCS : 0 < det3 B C S := hC.strict_left vM s hsM hsC
 set D := det3 A B C
 let lam := det3 B C S / D
 let mu := det3 A B S / D
 have hlam : 0 < lam := div_pos hBCS hD
 have hmu : 0 < mu := div_pos hABS hD
 have hDne : D ≠ 0 := ne_of_gt hD
 have hx : S.1 - B.1 = lam * (A.1 - B.1) + mu * (C.1 - B.1) := by
  dsimp [lam, mu]; field_simp [hDne]; dsimp [D, det3, zh, sub2]; ring
 have hy : S.2 - B.2 = lam * (A.2 - B.2) + mu * (C.2 - B.2) := by
  dsimp [lam, mu]; field_simp [hDne]; dsimp [D, det3, zh, sub2]; ring
 have hdot : dot2 S u - dot2 B u = lam * (dot2 A u - dot2 B u) + mu * (dot2 C u - dot2 B u) := by
  unfold dot2
  calc S.1 * u.1 + S.2 * u.2 - (B.1 * u.1 + B.2 * u.2)
    = (S.1 - B.1) * u.1 + (S.2 - B.2) * u.2 := by ring
   _ = (lam * (A.1 - B.1) + mu * (C.1 - B.1)) * u.1 + (lam * (A.2 - B.2) + mu * (C.2 - B.2)) * u.2 := by
     rw [hx, hy]
   _ = lam * (A.1 * u.1 + A.2 * u.2 - (B.1 * u.1 + B.2 * u.2)) +
     mu * (C.1 * u.1 + C.2 * u.2 - (B.1 * u.1 + B.2 * u.2)) := by ring
 nlinarith only [hdot, hlam, hmu, hPred, hSucc]
lemma za5 {u v : V2} (hu : 0 < zn u + u.1) (hv : 0 < zn v + v.1) :
  let nu := zn u; let nv := zn v
  zh u v =
   (nu + u.1) * (nv + v.1) * (z7 v - z7 u) * (1 + z7 u * z7 v) / 2 := by
 intro nu nv
 have hnu_sq : nu ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by unfold ze; positivity)
 have hnv_sq : nv ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by unfold ze; positivity)
 have hu_ne : nu + u.1 ≠ 0 := ne_of_gt hu
 have hv_ne : nv + v.1 ≠ 0 := ne_of_gt hv
 have hu1 : 2 * u.1 = (1 - z7 u ^ 2) * (nu + u.1) := by
  dsimp [z7, nu] at hu_ne hnu_sq ⊢; field_simp [hu_ne]; nlinarith only [hnu_sq]
 have hu2 : u.2 = z7 u * (nu + u.1) := by
  dsimp [z7, nu] at hu_ne ⊢; field_simp [hu_ne]
 have hv1 : 2 * v.1 = (1 - z7 v ^ 2) * (nv + v.1) := by
  dsimp [z7, nv] at hv_ne hnv_sq ⊢; field_simp [hv_ne]; nlinarith only [hnv_sq]
 have hv2 : v.2 = z7 v * (nv + v.1) := by
  dsimp [z7, nv] at hv_ne ⊢; field_simp [hv_ne]
 unfold zh
 linear_combination (v.2 / 2) * hu1 - (u.2 / 2) * hv1 +
  ((1 - z7 u ^ 2) * (nu + u.1) / 2) * hv2 -
  ((1 - z7 v ^ 2) * (nv + v.1) / 2) * hu2
lemma zc9 {u v : V2}
  (hu : 0 < zn u + u.1) (hv : 0 < zn v + v.1)
  (hcr : 0 < zh u v) (hno : ¬ (0 < u.2 ∧ v.2 < 0)) :
  z7 u < z7 v := by
 have hid := za5 hu hv
 have hprod : 0 < (z7 v - z7 u) * (1 + z7 u * z7 v) := by
  have hden : 0 < (zn u + u.1) * (zn v + v.1) / 2 := by positivity
  nlinarith only [hid, hcr, hden]
 by_contra hle; push Not at hle
 have hdiff : z7 v - z7 u ≤ 0 := by linarith
 have h1ab : 1 + z7 u * z7 v < 0 := by nlinarith only [hprod, hdiff]
 have hneg : z7 u * z7 v < 0 := by linarith
 have hsu : 0 < z7 u := by nlinarith only [hneg, hle]
 have hsv : z7 v < 0 := by nlinarith only [hneg, hle]
 have hu2 : 0 < u.2 := by
  unfold z7 at hsu; exact (div_pos_iff_of_pos_right hu).mp hsu
 have hv2 : v.2 < 0 := by
  unfold z7 at hsv
  by_contra hge; push Not at hge
  exact not_le_of_gt hsv (div_nonneg hge hv.le)
 exact hno ⟨hu2, hv2⟩
lemma zl {m : ℕ} (a : Fin (m + 1)) (d : ℕ) (hd : d < m + 1) :
  zc a (z0 a d) = d := by
 dsimp [zc, z0]
 have ha : a.1 < m + 1 := a.2
 by_cases h1 : a.1 + d < m + 1
 ·
  rw [Nat.mod_eq_of_lt h1]
  have : a.1 + d + (m + 1) - a.1 = d + (m + 1) := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
 ·
  have hmod : (a.1 + d) % (m + 1) = a.1 + d - (m + 1) := by
   have hsp : a.1 + d = (a.1 + d - (m + 1)) + (m + 1) := by omega
   conv_lhs => rw [hsp]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  have : a.1 + d - (m + 1) + (m + 1) - a.1 = d := by omega
  rw [this, Nat.mod_eq_of_lt hd]
lemma zr {m : ℕ} (a : Fin (m + 1)) (d : ℕ) (hd : d < m + 1) :
  zc a (z6 a d) = (m + 1 - d) % (m + 1) := by
 dsimp [zc, z6]
 have ha : a.1 < m + 1 := a.2
 rw [Nat.mod_eq_of_lt hd]
 by_cases hd0 : d = 0
 · subst hd0; simp [Nat.mod_eq_of_lt ha]
 ·
  by_cases h1 : d ≤ a.1
  ·
   have hmod : (a.1 + (m + 1) - d) % (m + 1) = a.1 - d := by
    have : a.1 + (m + 1) - d = (a.1 - d) + (m + 1) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
   rw [hmod]
   have : a.1 - d + (m + 1) - a.1 = m + 1 - d := by omega
   rw [this]
  ·
   have hmod : (a.1 + (m + 1) - d) % (m + 1) = a.1 + (m + 1) - d := Nat.mod_eq_of_lt (by omega)
   rw [hmod]
   have : a.1 + (m + 1) - d + (m + 1) - a.1 = (m + 1 - d) + (m + 1) := by omega
   rw [this, Nat.add_mod_right]
lemma zeb {m : ℕ} (e : Fin (m + 1) ≃ Fin (m + 1))
  (hBit1 : ∀ x y : Fin (m + 1), zc (e.symm 0) x < zc (e.symm 0) y →
   zc (e.symm 0) y ≤ zc (e.symm 0) (e.symm (Fin.last m)) → e x < e y)
  (hBit2 : ∀ x y : Fin (m + 1), zc (e.symm 0) (e.symm (Fin.last m)) ≤ zc (e.symm 0) x →
   zc (e.symm 0) x < zc (e.symm 0) y → e y < e x)
  (iF : ℕ) (hiF : iF < zc (e.symm 0) (e.symm (Fin.last m))) :
  let v0 := e.symm 0
  let F := z0 v0 iF
  zu (fun k : Fin (m + 1) => e (z6 F k.1)) := by
 intro v0 F
 set vm := e.symm (Fin.last m)
 set dM := zc v0 vm
 have hdM_lt : dM < m + 1 := Nat.mod_lt _ (by omega)
 have hdist : ∀ k : Fin (m + 1), zc v0 (z6 F k.1) =
   if k.1 ≤ iF then iF - k.1 else m + 1 + iF - k.1 := by
  intro k
  have hk : k.1 < m + 1 := k.2
  have hF_eq : z6 F k.1 = z0 v0 ((m + 1 + iF - k.1) % (m + 1)) := by
   ext; dsimp [z6, z0, F]
   rw [Nat.mod_eq_of_lt hk]
   have hv0 : v0.1 < m + 1 := v0.2
   by_cases h1 : k.1 ≤ iF
   ·
    have hmod1 : (m + 1 + iF - k.1) % (m + 1) = iF - k.1 := by
     have : m + 1 + iF - k.1 = (iF - k.1) + (m + 1) := by omega
     rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1]
    by_cases h2 : v0.1 + iF < m + 1
    ·
     rw [Nat.mod_eq_of_lt h2]
     have : v0.1 + iF + (m + 1) - k.1 = (v0.1 + (iF - k.1)) + (m + 1) := by omega
     rw [this, Nat.add_mod_right]
    ·
     have hmod2 : (v0.1 + iF) % (m + 1) = v0.1 + iF - (m + 1) := by
      have hsp : v0.1 + iF = (v0.1 + iF - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [hsp]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     rw [hmod2]
     have : v0.1 + iF - (m + 1) + (m + 1) - k.1 = v0.1 + (iF - k.1) := by omega
     rw [this]
   ·
    have hmod1 : (m + 1 + iF - k.1) % (m + 1) = m + 1 + iF - k.1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod1]
    by_cases h2 : v0.1 + iF < m + 1
    ·
     rw [Nat.mod_eq_of_lt h2]
     have : v0.1 + iF + (m + 1) - k.1 = v0.1 + (m + 1 + iF - k.1) := by omega
     rw [this]
    ·
     have hmod2 : (v0.1 + iF) % (m + 1) = v0.1 + iF - (m + 1) := by
      have hsp : v0.1 + iF = (v0.1 + iF - (m + 1)) + (m + 1) := by omega
      conv_lhs => rw [hsp]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     rw [hmod2]
     have : v0.1 + (m + 1 + iF - k.1) = (v0.1 + iF - (m + 1) + (m + 1) - k.1) + (m + 1) := by omega
     rw [this, Nat.add_mod_right]
  rw [hF_eq, zl v0 _ (Nat.mod_lt _ (by omega))]
  split_ifs with h1
  ·
   have : m + 1 + iF - k.1 = (iF - k.1) + (m + 1) := by omega
   rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)
 let a : Fin (m + 1) := ⟨iF, by omega⟩
 let b : Fin (m + 1) := ⟨m + 1 + iF - dM, by omega⟩
 refine ⟨a, b, by show a.1 ≤ b.1; dsimp [a, b]; omega, ?_, ?_, ?_⟩
 ·
  intro i j hij hja
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  ·
   have hi : i.1 ≤ iF := by have : i.1 < j.1 := hlt; have : j.1 ≤ iF := hja; omega
   have hj : j.1 ≤ iF := hja
   have h1 := hdist i; rw [if_pos hi] at h1
   have h2 := hdist j; rw [if_pos hj] at h2
   exact (hBit1 (z6 F j.1) (z6 F i.1) (by rw [h1, h2]; have : i.1 < j.1 := hlt; omega)
    (by rw [h1]; omega)).le
 ·
  intro i j hai hij hjb
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  ·
   by_cases hi : i.1 = iF
   ·
    have h0 : z6 F i.1 = v0 := by
     have h1 := hdist i; rw [if_pos (by omega), show iF - i.1 = 0 by omega] at h1
     exact Eq.symm <| (zbs _ _).mp h1
    dsimp only; rw [h0]; simp [v0]
   ·
    have hi_gt : iF < i.1 := by have : iF ≤ i.1 := hai; omega
    have hj_gt : iF < j.1 := by have : i.1 < j.1 := hlt; omega
    have h1 := hdist i; rw [if_neg (by omega)] at h1
    have h2 := hdist j; rw [if_neg (by omega)] at h2
    have hjb' : j.1 ≤ m + 1 + iF - dM := hjb
    exact (hBit2 (z6 F j.1) (z6 F i.1) (by rw [h2]; omega)
     (by rw [h1, h2]; have : i.1 < j.1 := hlt; omega)).le
 ·
  intro i j hbi hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  ·
   have hi_gt : iF < i.1 := by have : m + 1 + iF - dM ≤ i.1 := hbi; omega
   have hj_gt : iF < j.1 := by have : i.1 < j.1 := hlt; omega
   have h1 := hdist i; rw [if_neg (by omega)] at h1
   have h2 := hdist j; rw [if_neg (by omega)] at h2
   have hbi' : m + 1 + iF - dM ≤ i.1 := hbi
   exact (hBit1 (z6 F j.1) (z6 F i.1) (by rw [h1, h2]; have : i.1 < j.1 := hlt; omega)
    (by rw [h1]; omega)).le
lemma zdz {m : ℕ} (e : Fin (m + 1) ≃ Fin (m + 1))
  (hBit1 : ∀ x y : Fin (m + 1), zc (e.symm 0) x < zc (e.symm 0) y →
   zc (e.symm 0) y ≤ zc (e.symm 0) (e.symm (Fin.last m)) → e x < e y)
  (hBit2 : ∀ x y : Fin (m + 1), zc (e.symm 0) (e.symm (Fin.last m)) ≤ zc (e.symm 0) x →
   zc (e.symm 0) x < zc (e.symm 0) y → e y < e x)
  (jF : ℕ) (hjF : jF < m + 1 - zc (e.symm 0) (e.symm (Fin.last m))) :
  let v0 := e.symm 0
  let F := z6 v0 jF
  zu (fun k : Fin (m + 1) => e (z0 F k.1)) := by
 intro v0 F
 set vm := e.symm (Fin.last m)
 set dM := zc v0 vm
 have hdM_lt : dM < m + 1 := Nat.mod_lt _ (by omega)
 have hdist : ∀ k : Fin (m + 1), zc v0 (z0 F k.1) =
   if k.1 < jF then m + 1 - jF + k.1 else k.1 - jF := by
  intro k
  have hk : k.1 < m + 1 := k.2
  have hF_eq : z0 F k.1 = z0 v0 ((m + 1 - jF + k.1) % (m + 1)) := by
   ext; dsimp [z0, z6, F]
   have hv0 : v0.1 < m + 1 := v0.2
   rw [Nat.mod_eq_of_lt (by omega : jF < m + 1)]
   by_cases h1 : k.1 < jF
   ·
    rw [Nat.mod_eq_of_lt (by omega : m + 1 - jF + k.1 < m + 1)]
    by_cases h2 : jF ≤ v0.1
    ·
     have hmod : (v0.1 + (m + 1) - jF) % (m + 1) = v0.1 - jF := by
      have : v0.1 + (m + 1) - jF = (v0.1 - jF) + (m + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     rw [hmod]
     have : v0.1 + (m + 1 - jF + k.1) = (v0.1 - jF + k.1) + (m + 1) := by omega
     rw [this, Nat.add_mod_right]
    ·
     rw [Nat.mod_eq_of_lt (by omega : v0.1 + (m + 1) - jF < m + 1)]
     have : v0.1 + (m + 1) - jF + k.1 = v0.1 + (m + 1 - jF + k.1) := by omega
     rw [this]
   ·
    have hmod1 : (m + 1 - jF + k.1) % (m + 1) = k.1 - jF := by
     have : m + 1 - jF + k.1 = (k.1 - jF) + (m + 1) := by omega
     rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod1]
    by_cases h2 : jF ≤ v0.1
    ·
     have hmod : (v0.1 + (m + 1) - jF) % (m + 1) = v0.1 - jF := by
      have : v0.1 + (m + 1) - jF = (v0.1 - jF) + (m + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
     rw [hmod]
     have : v0.1 - jF + k.1 = v0.1 + (k.1 - jF) := by omega
     rw [this]
    ·
     rw [Nat.mod_eq_of_lt (by omega : v0.1 + (m + 1) - jF < m + 1)]
     have : v0.1 + (m + 1) - jF + k.1 = (v0.1 + (k.1 - jF)) + (m + 1) := by omega
     rw [this, Nat.add_mod_right]
  rw [hF_eq, zl v0 _ (Nat.mod_lt _ (by omega))]
  split_ifs with h1
  · exact Nat.mod_eq_of_lt (by omega)
  ·
   have : m + 1 - jF + k.1 = (k.1 - jF) + (m + 1) := by omega
   rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
 let a : Fin (m + 1) := ⟨jF, by omega⟩
 let b : Fin (m + 1) := ⟨jF + dM, by omega⟩
 refine ⟨a, b, by show a.1 ≤ b.1; dsimp [a, b]; omega, ?_, ?_, ?_⟩
 ·
  intro i j hij hja
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  ·
   by_cases hj : j.1 = jF
   ·
    have h0 : z0 F j.1 = v0 := by
     have h1 := hdist j; rw [if_neg (by omega), show j.1 - jF = 0 by omega] at h1
     exact Eq.symm <| (zbs _ _).mp h1
    dsimp only; rw [h0]; simp [v0]
   ·
    have hj_lt : j.1 < jF := by have : j.1 ≤ jF := hja; omega
    have hi_lt : i.1 < jF := by have : i.1 < j.1 := hlt; omega
    have h1 := hdist i; rw [if_pos hi_lt] at h1
    have h2 := hdist j; rw [if_pos hj_lt] at h2
    exact (hBit2 (z0 F i.1) (z0 F j.1) (by rw [h1]; omega)
     (by rw [h1, h2]; have : i.1 < j.1 := hlt; omega)).le
 ·
  intro i j hai hij hjb
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  ·
   have hi : jF ≤ i.1 := hai
   have hj : jF ≤ j.1 := by have : i.1 < j.1 := hlt; omega
   have h1 := hdist i; rw [if_neg (by omega)] at h1
   have h2 := hdist j; rw [if_neg (by omega)] at h2
   have hjb' : j.1 ≤ jF + dM := hjb
   exact (hBit1 (z0 F i.1) (z0 F j.1) (by rw [h1, h2]; have : i.1 < j.1 := hlt; omega)
    (by rw [h2]; omega)).le
 ·
  intro i j hbi hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  ·
   have hi : jF ≤ i.1 := by have : jF + dM ≤ i.1 := hbi; omega
   have hj : jF ≤ j.1 := by have : i.1 < j.1 := hlt; omega
   have h1 := hdist i; rw [if_neg (by omega)] at h1
   have h2 := hdist j; rw [if_neg (by omega)] at h2
   have hbi' : jF + dM ≤ i.1 := hbi
   exact (hBit2 (z0 F i.1) (z0 F j.1) (by rw [h1]; omega)
    (by rw [h1, h2]; have : i.1 < j.1 := hlt; omega)).le
lemma zfv (a b : V2) (hne : a ≠ b) :
  ∃ cr sr : ℝ, cr ^ 2 + sr ^ 2 = 1 ∧
   rot2 cr sr (sub2 b a) = (zt a b, 0) ∧ 0 < zt a b := by
 have hd_pos : 0 < zt a b := by
  unfold zt zn ze; apply Real.sqrt_pos.mpr
  by_contra hle; push Not at hle
  have h1 : a.1 - b.1 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
  have h2 : a.2 - b.2 = 0 := by nlinarith [sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
  exact hne (Prod.ext (by linarith) (by linarith))
 let L := zt a b
 let cr := (b.1 - a.1) / L
 let sr := -(b.2 - a.2) / L
 have hLsq : L ^ 2 = (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
  dsimp [L, zt, zn, ze]
  rw [Real.sq_sqrt (by positivity)]; ring
 have hLne : L ≠ 0 := ne_of_gt hd_pos
 refine ⟨cr, sr, ?_, ?_, hd_pos⟩
 · dsimp [cr, sr]; field_simp [hLne]; linarith
 ·
  apply Prod.ext
  · dsimp [rot2, sub2, cr, sr]; field_simp [hLne]; linarith
  · dsimp [rot2, sub2, cr, sr]; field_simp [hLne]; ring
private lemma zfq {m : ℕ} (V : Fin (m + 1) → V2)
  (hC : zae (m + 1) V)
  (hDetCyc : ∀ {a b c : Fin (m + 1)},
   0 < zc a b → zc a b < zc a c →
   0 < det3 (V a) (V b) (V c))
  (v0 vm : Fin (m + 1)) (L : ℝ) (hLpos : 0 < L)
  (hVv0 : V v0 = (0, 0)) (hVvm : V vm = (L, 0))
  (hp2 : 2 ≤ zc v0 vm) (hq2 : 2 ≤ m + 1 - zc v0 vm) :
  let p := zc v0 vm
  let q := m + 1 - p
  let eL := fun i : ℕ => sub2 (V (z0 v0 (i + 1))) (V (z0 v0 i))
  let eU := fun j : ℕ => sub2 (V (z6 v0 (j + 1))) (V (z6 v0 j))
  z0 v0 p = vm ∧ z6 v0 q = vm ∧
  (∀ i : ℕ, 0 < i → i < p → (V (z0 v0 i)).2 < 0) ∧
  (∀ j : ℕ, 0 < j → j < q → 0 < (V (z6 v0 j)).2) ∧
  (∀ i : ℕ, i < p → 0 < zn (eL i) + (eL i).1) ∧
  (∀ j : ℕ, j < q → 0 < zn (eU j) + (eU j).1) ∧
  (∀ i1 i2 : ℕ, i1 ≤ i2 → i2 < p → z7 (eL i1) ≤ z7 (eL i2)) ∧
  (∀ j1 j2 : ℕ, j1 ≤ j2 → j2 < q → z7 (eU j2) ≤ z7 (eU j1)) := by
 intro p q eL eU
 have hdM_lt : p < m + 1 := Nat.mod_lt _ (by omega)
 have hm3 : 3 ≤ m := by omega
 have hpq : p + q = m + 1 := by omega
 let chL (i : ℕ) : Fin (m + 1) := z0 v0 i
 let chU (j : ℕ) : Fin (m + 1) := z6 v0 j
 have hLp : chL p = vm := by
  ext; dsimp [chL, z0, p, zc]
  have hv0 : v0.1 < m + 1 := v0.2; have hvm : vm.1 < m + 1 := vm.2
  rw [Nat.add_mod v0.1, Nat.mod_mod, ← Nat.add_mod]
  have : v0.1 + (vm.1 + (m + 1) - v0.1) = vm.1 + (m + 1) := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hvm]
 have hUq : chU q = vm := by
  have heq : chU q = chL p := by
   ext; dsimp [chU, chL, z6, z0]
   rw [Nat.mod_eq_of_lt (by omega : q < m + 1)]
   have : v0.1 + (m + 1) - q = v0.1 + p := by omega
   rw [this]
  rw [heq, hLp]
 have hL0 : chL 0 = v0 := by ext; dsimp [chL, z0]; simp [Nat.mod_eq_of_lt v0.2]
 have hU0 : chU 0 = v0 := by ext; dsimp [chU, z6]; simp [Nat.mod_eq_of_lt v0.2]
 have hLy_neg : ∀ i : ℕ, 0 < i → i < p → (V (chL i)).2 < 0 := by
  intro i hi1 hi2
  have hpos := hDetCyc (a := v0) (b := chL i) (c := vm)
   (by rw [zl v0 i (by omega)]; omega)
   (by rw [zl v0 i (by omega)]; omega)
  rw [hVv0, hVvm] at hpos
  dsimp [det3, zh, sub2] at hpos
  nlinarith
 have hLy_le0 : ∀ i : ℕ, i ≤ p → (V (chL i)).2 ≤ 0 := by
  intro i hi
  by_cases h0 : i = 0
  · rw [h0, hL0, hVv0]
  ·
   by_cases hp' : i = p
   · rw [hp', hLp, hVvm]
   · exact le_of_lt (hLy_neg i (by omega) (by omega))
 have hUy_pos : ∀ j : ℕ, 0 < j → j < q → 0 < (V (chU j)).2 := by
  intro j hj1 hj2
  have hpos := hDetCyc (a := v0) (b := vm) (c := chU j)
   (by omega)
   (by rw [zr v0 j (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
  rw [hVv0, hVvm] at hpos
  dsimp [det3, zh, sub2] at hpos
  nlinarith
 have hUy_ge0 : ∀ j : ℕ, j ≤ q → 0 ≤ (V (chU j)).2 := by
  intro j hj
  by_cases h0 : j = 0
  · rw [h0, hU0, hVv0]
  ·
   by_cases hq' : j = q
   · rw [hq', hUq, hVvm]
   · exact le_of_lt (hUy_pos j (by omega) (by omega))
 have hLsucc : ∀ i : ℕ, zg (chL i) = chL (i + 1) := by
  intro i; ext; dsimp [zg, chL, z0]
  rw [za7, Nat.add_assoc]
 have hUsucc : ∀ j : ℕ, j < q → zg (chU (j + 1)) = chU j := by
  intro j hj; ext; dsimp [zg, chU, z6]
  rw [Nat.mod_eq_of_lt (by omega : j + 1 < m + 1), Nat.mod_eq_of_lt (by omega : j < m + 1)]
  have : v0.1 + (m + 1) - (j + 1) + 1 = v0.1 + (m + 1) - j := by omega
  rw [za7, this]
 have heL_den : ∀ i : ℕ, i < p → 0 < zn (eL i) + (eL i).1 := by
  intro i hi
  have hV_sl : ∀ s : Fin (m + 1), s ≠ chL i → s ≠ chL (i + 1) →
    0 < zh (eL i) (sub2 (V s) (V (chL i))) := by
   intro s hs1 hs2
   have h := hC.strict_left (chL i) s hs1 (by rw [hLsucc]; exact hs2)
   rw [hLsucc] at h; exact h
  have hs1 : chU 1 ≠ chL i := by
   intro h; have h1 := congrArg (zc v0) h
   rw [zr v0 1 (by omega), Nat.mod_eq_of_lt (by omega),
     zl v0 i (by omega)] at h1; omega
  have hs2 : chU 1 ≠ chL (i + 1) := by
   intro h; have h1 := congrArg (zc v0) h
   rw [zr v0 1 (by omega), Nat.mod_eq_of_lt (by omega),
     zl v0 (i + 1) (by omega)] at h1; omega
  have hpos := hV_sl (chU 1) hs1 hs2
  have hnz : eL i ≠ (0, 0) := by intro h0; rw [h0] at hpos; simp [zh] at hpos
  have hnp : 0 < zn (eL i) := by
   unfold zn ze; apply Real.sqrt_pos.mpr
   by_contra hle; push Not at hle
   have hx0 : (eL i).1 = 0 := by nlinarith [sq_nonneg (eL i).1, sq_nonneg (eL i).2]
   have hy0 : (eL i).2 = 0 := by nlinarith [sq_nonneg (eL i).1, sq_nonneg (eL i).2]
   exact hnz (Prod.ext hx0 hy0)
  by_contra hle; push Not at hle
  have hsq : zn (eL i) ^ 2 = (eL i).1 ^ 2 + (eL i).2 ^ 2 := Real.sq_sqrt (by unfold ze; positivity)
  have hy0 : (eL i).2 = 0 := by nlinarith [sq_nonneg (eL i).2]
  have hxneg : (eL i).1 < 0 := by linarith
  dsimp [zh, sub2] at hpos; rw [hy0] at hpos
  have h1 := hUy_pos 1 (by omega) (by omega)
  have h2 := hLy_le0 i (by omega)
  nlinarith
 have heU_den : ∀ j : ℕ, j < q → 0 < zn (eU j) + (eU j).1 := by
  intro j hj
  have hV_sr : ∀ s : Fin (m + 1), s ≠ chU (j + 1) → s ≠ chU j →
    zh (eU j) (sub2 (V s) (V (chU j))) < 0 := by
   intro s hs1 hs2
   have h := hC.strict_left (chU (j + 1)) s hs1 (by rw [hUsucc j hj]; exact hs2)
   rw [hUsucc j hj] at h
   dsimp [eU, zh, sub2] at h ⊢
   linarith
  have hs1 : chL 1 ≠ chU (j + 1) := by
   intro h; have h1 := congrArg (zc v0) h
   rw [zl v0 1 (by omega), zr v0 (j + 1) (by omega),
     Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hs2 : chL 1 ≠ chU j := by
   intro h; have h1 := congrArg (zc v0) h
   rw [zl v0 1 (by omega), zr v0 j (by omega)] at h1
   by_cases hj0 : j = 0
   · subst hj0; simp at h1
   · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hneg := hV_sr (chL 1) hs1 hs2
  have hnz : eU j ≠ (0, 0) := by intro h0; rw [h0] at hneg; simp [zh] at hneg
  have hnp : 0 < zn (eU j) := by
   unfold zn ze; apply Real.sqrt_pos.mpr
   by_contra hle; push Not at hle
   have hx0 : (eU j).1 = 0 := by nlinarith [sq_nonneg (eU j).1, sq_nonneg (eU j).2]
   have hy0 : (eU j).2 = 0 := by nlinarith [sq_nonneg (eU j).1, sq_nonneg (eU j).2]
   exact hnz (Prod.ext hx0 hy0)
  by_contra hle; push Not at hle
  have hsq : zn (eU j) ^ 2 = (eU j).1 ^ 2 + (eU j).2 ^ 2 := Real.sq_sqrt (by unfold ze; positivity)
  have hy0 : (eU j).2 = 0 := by nlinarith [sq_nonneg (eU j).2]
  have hxneg : (eU j).1 < 0 := by linarith
  dsimp [zh, sub2] at hneg; rw [hy0] at hneg
  have h1 := hLy_neg 1 (by omega) (by omega)
  have h2 := hUy_ge0 j (by omega)
  nlinarith
 have heL_mono : ∀ i : ℕ, i + 1 < p → z7 (eL i) < z7 (eL (i + 1)) := by
  intro i hi
  have hcr : 0 < zh (eL i) (eL (i + 1)) := by
   have hpos := hC.strict_left (chL i) (chL (i + 2))
    (by intro h; have := congrArg (zc v0) h; rw [zl v0 (i + 2) (by omega), zl v0 i (by omega)] at this; omega)
    (by rw [hLsucc]; intro h; have := congrArg (zc v0) h; rw [zl v0 (i + 2) (by omega), zl v0 (i + 1) (by omega)] at this; omega)
   rw [hLsucc] at hpos
   have hcr_eq : zh (eL i) (eL (i + 1)) = zh (sub2 (V (chL (i + 1))) (V (chL i))) (sub2 (V (chL (i + 2))) (V (chL i))) := by
    dsimp [eL, zh, sub2]; ring
   linarith
  apply zc9 (heL_den i (by omega)) (heL_den (i + 1) hi) hcr
  rintro ⟨h1, h2⟩
  have hS1 : 0 < zh (eL i) (sub2 (V (chU 1)) (V (chL (i + 1)))) := by
   have hs1 : chU 1 ≠ chL i := by
    intro h; have := congrArg (zc v0) h
    rw [zr v0 1 (by omega), Nat.mod_eq_of_lt (by omega), zl v0 i (by omega)] at this; omega
   have hs2 : chU 1 ≠ chL (i + 1) := by
    intro h; have := congrArg (zc v0) h
    rw [zr v0 1 (by omega), Nat.mod_eq_of_lt (by omega), zl v0 (i + 1) (by omega)] at this; omega
   have h := hC.strict_left (chL i) (chU 1) hs1 (by rw [hLsucc]; exact hs2)
   rw [hLsucc] at h
   have hshift : zh (eL i) (sub2 (V (chU 1)) (V (chL (i + 1)))) = zh (sub2 (V (chL (i + 1))) (V (chL i))) (sub2 (V (chU 1)) (V (chL i))) := by
    dsimp [eL, zh, sub2]; ring
   linarith
  have hS2 : 0 < zh (eL (i + 1)) (sub2 (V (chU 1)) (V (chL (i + 1)))) := by
   have hs1 : chU 1 ≠ chL (i + 1) := by
    intro h; have := congrArg (zc v0) h
    rw [zr v0 1 (by omega), Nat.mod_eq_of_lt (by omega), zl v0 (i + 1) (by omega)] at this; omega
   have hs2 : chU 1 ≠ chL (i + 2) := by
    intro h; have := congrArg (zc v0) h
    rw [zr v0 1 (by omega), Nat.mod_eq_of_lt (by omega), zl v0 (i + 2) (by omega)] at this; omega
   have h := hC.strict_left (chL (i + 1)) (chU 1) hs1 (by rw [hLsucc]; exact hs2)
   rw [hLsucc] at h; exact h
  have hid : (-(eL (i + 1)).2) * zh (eL i) (sub2 (V (chU 1)) (V (chL (i + 1)))) +
    (eL i).2 * zh (eL (i + 1)) (sub2 (V (chU 1)) (V (chL (i + 1)))) =
    -zh (eL i) (eL (i + 1)) * ((V (chU 1)).2 - (V (chL (i + 1))).2) := by
   unfold zh sub2; ring
  have hypos : 0 < (V (chU 1)).2 - (V (chL (i + 1))).2 := by
   linarith [hUy_pos 1 (by omega) (by omega), hLy_le0 (i + 1) (by omega)]
  nlinarith only [hid, h1, h2, hS1, hS2, hcr, hypos]
 have heU_anti : ∀ j : ℕ, j + 1 < q → z7 (eU (j + 1)) < z7 (eU j) := by
  intro j hj
  have hcr : 0 < zh (eU (j + 1)) (eU j) := by
   have hpos := hC.strict_left (chU (j + 2)) (chU j)
    (by
     intro h; have := congrArg (zc v0) h
     rw [zr v0 (j + 2) (by omega), Nat.mod_eq_of_lt (by omega), zr v0 j (by omega)] at this
     by_cases hj0 : j = 0
     · subst hj0; simp at this; omega
     · rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
    (by
     rw [hUsucc (j + 1) hj]; intro h; have := congrArg (zc v0) h
     rw [zr v0 (j + 1) (by omega), Nat.mod_eq_of_lt (by omega), zr v0 j (by omega)] at this
     by_cases hj0 : j = 0
     · subst hj0; simp at this; omega
     · rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
   rw [hUsucc (j + 1) hj] at hpos
   have hcr_eq : zh (eU (j + 1)) (eU j) = zh (sub2 (V (chU (j + 1))) (V (chU (j + 2)))) (sub2 (V (chU j)) (V (chU (j + 2)))) := by
    dsimp [eU, zh, sub2]; ring
   linarith
  apply zc9 (heU_den (j + 1) hj) (heU_den j (by omega)) hcr
  rintro ⟨h1, h2⟩
  have hS1 : zh (eU j) (sub2 (V (chL 1)) (V (chU (j + 1)))) < 0 := by
   have hs1 : chL 1 ≠ chU (j + 1) := by
    intro h; have := congrArg (zc v0) h
    rw [zl v0 1 (by omega), zr v0 (j + 1) (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
   have hs2 : chL 1 ≠ chU j := by
    intro h; have := congrArg (zc v0) h
    rw [zl v0 1 (by omega), zr v0 j (by omega)] at this
    by_cases hj0 : j = 0
    · subst hj0; simp at this
    · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
   have h := hC.strict_left (chU (j + 1)) (chL 1) hs1 (by rw [hUsucc j (by omega)]; exact hs2)
   rw [hUsucc j (by omega)] at h
   have hsh : zh (eU j) (sub2 (V (chL 1)) (V (chU (j + 1)))) = -zh (sub2 (V (chU j)) (V (chU (j + 1)))) (sub2 (V (chL 1)) (V (chU (j + 1)))) := by
    dsimp [eU, zh, sub2]; ring
   linarith
  have hS2 : zh (eU (j + 1)) (sub2 (V (chL 1)) (V (chU (j + 1)))) < 0 := by
   have hs1 : chL 1 ≠ chU (j + 2) := by
    intro h; have := congrArg (zc v0) h
    rw [zl v0 1 (by omega), zr v0 (j + 2) (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
   have hs2 : chL 1 ≠ chU (j + 1) := by
    intro h; have := congrArg (zc v0) h
    rw [zl v0 1 (by omega), zr v0 (j + 1) (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
   have h := hC.strict_left (chU (j + 2)) (chL 1) hs1 (by rw [hUsucc (j + 1) hj]; exact hs2)
   rw [hUsucc (j + 1) hj] at h
   have hsh : zh (eU (j + 1)) (sub2 (V (chL 1)) (V (chU (j + 1)))) = -zh (sub2 (V (chU (j + 1))) (V (chU (j + 2)))) (sub2 (V (chL 1)) (V (chU (j + 2)))) := by
    dsimp [eU, zh, sub2]; ring
   linarith
  have hid : (-(eU j).2) * zh (eU (j + 1)) (sub2 (V (chL 1)) (V (chU (j + 1)))) +
    (eU (j + 1)).2 * zh (eU j) (sub2 (V (chL 1)) (V (chU (j + 1)))) =
    -zh (eU (j + 1)) (eU j) * ((V (chL 1)).2 - (V (chU (j + 1))).2) := by
   unfold zh sub2; ring
  have hyneg : (V (chL 1)).2 - (V (chU (j + 1))).2 < 0 := by
   linarith [hLy_neg 1 (by omega) (by omega), hUy_ge0 (j + 1) (by omega)]
  nlinarith only [hid, h1, h2, hS1, hS2, hcr, hyneg]
 refine ⟨hLp, hUq, hLy_neg, hUy_pos, heL_den, heU_den, ?_, ?_⟩
 ·
  intro i1 i2 h12 hp'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (by omega)).trans (le_of_lt (heL_mono (i1 + d) (by omega)))
 ·
  intro j1 j2 h12 hq'
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h12
  clear h12
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (le_of_lt (heU_anti (j1 + d) (by omega))).trans (ih (by omega))
private lemma zfc {m : ℕ} (V : Fin (m + 1) → V2)
  (hC : zae (m + 1) V)
  (hDetCyc : ∀ {a b c : Fin (m + 1)},
   0 < zc a b → zc a b < zc a c →
   0 < det3 (V a) (V b) (V c))
  (v0 vm : Fin (m + 1)) (L : ℝ) (hLpos : 0 < L)
  (hVv0 : V v0 = (0, 0)) (hVvm : V vm = (L, 0))
  (hp2 : 2 ≤ zc v0 vm) (hq2 : 2 ≤ m + 1 - zc v0 vm) :
  let p := zc v0 vm
  let q := m + 1 - p
  let eL := fun i : ℕ => sub2 (V (z0 v0 (i + 1))) (V (z0 v0 i))
  let eU := fun j : ℕ => sub2 (V (z6 v0 (j + 1))) (V (z6 v0 j))
  z7 (eL 0) < 0 ∧ 0 < z7 (eU 0) ∧
  0 < z7 (eL (p - 1)) ∧ z7 (eU (q - 1)) < 0 ∧
  (∀ i j : ℕ, i < p → j < q → z7 (eL i) ≤ z7 (eU j) → 0 ≤ zh (eL i) (eU j)) ∧
  (∀ i j : ℕ, i < p → j < q → z7 (eU j) ≤ z7 (eL i) → zh (eL i) (eU j) ≤ 0) := by
 intro p q eL eU
 have hdM_lt : p < m + 1 := Nat.mod_lt _ (by omega)
 have hm3 : 3 ≤ m := by omega
 have hpq : p + q = m + 1 := by omega
 obtain ⟨hLp, hUq, hLy_neg, hUy_pos, heL_den, heU_den, heL_le, heU_ge⟩ :=
  zfq V hC hDetCyc v0 vm L hLpos hVv0 hVvm hp2 hq2
 change ∀ i < p, 0 < zn (eL i) + (eL i).1 at heL_den
 change ∀ j < q, 0 < zn (eU j) + (eU j).1 at heU_den
 change ∀ i1 i2, i1 ≤ i2 → i2 < p → z7 (eL i1) ≤ z7 (eL i2) at heL_le
 change ∀ j1 j2, j1 ≤ j2 → j2 < q → z7 (eU j2) ≤ z7 (eU j1) at heU_ge
 let chL (i : ℕ) : Fin (m + 1) := z0 v0 i
 let chU (j : ℕ) : Fin (m + 1) := z6 v0 j
 have hL0 : chL 0 = v0 := by ext; dsimp [chL, z0]; simp [Nat.mod_eq_of_lt v0.2]
 have hU0 : chU 0 = v0 := by ext; dsimp [chU, z6]; simp [Nat.mod_eq_of_lt v0.2]
 have hsL0_neg : z7 (eL 0) < 0 := by
  unfold z7
  have hy : (eL 0).2 < 0 := by
   dsimp [eL, sub2]; rw [show z0 v0 0 = v0 from hL0, hVv0]; simpa using hLy_neg 1 (by omega) (by omega)
  exact div_neg_of_neg_of_pos hy (heL_den 0 (by omega))
 have hsU0_pos : 0 < z7 (eU 0) := by
  unfold z7
  have hy : 0 < (eU 0).2 := by
   dsimp [eU, sub2]; rw [show z6 v0 0 = v0 from hU0, hVv0]; simpa using hUy_pos 1 (by omega) (by omega)
  exact div_pos hy (heU_den 0 (by omega))
 have hsLp_pos : 0 < z7 (eL (p - 1)) := by
  unfold z7
  have hy : 0 < (eL (p - 1)).2 := by
   dsimp [eL, sub2]; rw [show p - 1 + 1 = p by omega, show z0 v0 p = vm from hLp, hVvm]
   linarith [hLy_neg (p - 1) (by omega) (by omega)]
  exact div_pos hy (heL_den (p - 1) (by omega))
 have hsUq_neg : z7 (eU (q - 1)) < 0 := by
  unfold z7
  have hy : (eU (q - 1)).2 < 0 := by
   dsimp [eU, sub2]; rw [show q - 1 + 1 = q by omega, show z6 v0 q = vm from hUq, hVvm]
   linarith [hUy_pos (q - 1) (by omega) (by omega)]
  exact div_neg_of_neg_of_pos hy (heU_den (q - 1) (by omega))
 have h1ab_0 : 0 < 1 + z7 (eL 0) * z7 (eU 0) := by
  have hcr : 0 < zh (eL 0) (eU 0) := by
   have hpos := hDetCyc (a := v0) (b := chL 1) (c := chU 1)
    (by rw [zl v0 1 (by omega)]; omega)
    (by rw [zl v0 1 (by omega), zr v0 1 (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
   dsimp [eL, eU]; rw [show z0 v0 0 = v0 from hL0, show z6 v0 0 = v0 from hU0]; exact hpos
  have hid := za5 (heL_den 0 (by omega)) (heU_den 0 (by omega))
  dsimp only at hid
  have hden : 0 < (zn (eL 0) + (eL 0).1) * (zn (eU 0) + (eU 0).1) / 2 :=
   div_pos (mul_pos (heL_den 0 (by omega)) (heU_den 0 (by omega))) two_pos
  have hdiff : 0 < z7 (eU 0) - z7 (eL 0) := by linarith
  have hmul : 0 < ((zn (eL 0) + (eL 0).1) * (zn (eU 0) + (eU 0).1) / 2) * (z7 (eU 0) - z7 (eL 0)) :=
   mul_pos hden hdiff
  nlinarith only [hid, hcr, hmul]
 have h1ab_m : 0 < 1 + z7 (eL (p - 1)) * z7 (eU (q - 1)) := by
  have hcr : 0 < zh (eU (q - 1)) (eL (p - 1)) := by
   have h1 : chU (q - 1) = z0 vm 1 := by
    rw [← hUq]; ext; dsimp [chU, z6, z0]
    rw [Nat.mod_eq_of_lt (by omega : q - 1 < m + 1), Nat.mod_eq_of_lt (by omega : q < m + 1)]
    rw [za7]
    have : v0.1 + (m + 1) - q + 1 = v0.1 + (m + 1) - (q - 1) := by omega
    rw [this]
   have h2 : chL (p - 1) = z0 vm m := by
    rw [← hLp]; ext; dsimp [chL, z0]
    rw [Nat.add_mod ((v0.1 + p) % (m + 1)), Nat.mod_mod, ← Nat.add_mod]
    have : v0.1 + p + m = (v0.1 + (p - 1)) + (m + 1) := by omega
    rw [this, Nat.add_mod_right]
   have hpos := hDetCyc (a := vm) (b := chU (q - 1)) (c := chL (p - 1))
    (by rw [h1, zl vm 1 (by omega)]; omega)
    (by rw [h1, h2, zl vm 1 (by omega), zl vm m (by omega)]; omega)
   have heq : zh (eU (q - 1)) (eL (p - 1)) = det3 (V vm) (V (chU (q - 1))) (V (chL (p - 1))) := by
    dsimp [eU, eL, det3, zh, sub2]
    rw [show q - 1 + 1 = q by omega, show p - 1 + 1 = p by omega, show z6 v0 q = vm from hUq, show z0 v0 p = vm from hLp]; ring
   linarith
  have hid := za5 (heU_den (q - 1) (by omega)) (heL_den (p - 1) (by omega))
  dsimp only at hid
  have hden : 0 < (zn (eU (q - 1)) + (eU (q - 1)).1) * (zn (eL (p - 1)) + (eL (p - 1)).1) / 2 :=
   div_pos (mul_pos (heU_den (q - 1) (by omega)) (heL_den (p - 1) (by omega))) two_pos
  have hdiff : 0 < z7 (eL (p - 1)) - z7 (eU (q - 1)) := by linarith
  have hmul : 0 < ((zn (eU (q - 1)) + (eU (q - 1)).1) * (zn (eL (p - 1)) + (eL (p - 1)).1) / 2) * (z7 (eL (p - 1)) - z7 (eU (q - 1))) :=
   mul_pos hden hdiff
  nlinarith only [hid, hcr, hmul]
 have h1ab_all : ∀ i j : ℕ, i < p → j < q → 0 < 1 + z7 (eL i) * z7 (eU j) := by
  intro i j hi hj
  have hLlo := heL_le 0 i (Nat.zero_le _) hi
  have hLhi := heL_le i (p - 1) (by omega) (by omega)
  have hUlo := heU_ge j (q - 1) (by omega) (by omega)
  have hUhi := heU_ge 0 j (Nat.zero_le _) hj
  rcases le_or_gt 0 (z7 (eL i)) with hLi | hLi <;> rcases le_or_gt 0 (z7 (eU j)) with hUj | hUj
  · nlinarith only [hLi, hUj]
  · nlinarith only [hLi, hUj, hLhi, hUlo, h1ab_m]
  · nlinarith only [hLi, hUj, hLlo, hUhi, h1ab_0]
  · nlinarith only [hLi, hUj]
 refine ⟨hsL0_neg, hsU0_pos, hsLp_pos, hsUq_neg, ?_, ?_⟩
 ·
  intro i j hi hj hle
  rw [za5 (heL_den i hi) (heU_den j hj)]
  have h1 := heL_den i hi; have h2 := heU_den j hj; have h3 := h1ab_all i j hi hj
  have h4 : 0 ≤ z7 (eU j) - z7 (eL i) := by linarith
  positivity
 ·
  intro i j hi hj hle
  rw [za5 (heL_den i hi) (heU_den j hj)]
  have h1 := heL_den i hi; have h2 := heU_den j hj; have h3 := h1ab_all i j hi hj
  have hnum : (zn (eL i) + (eL i).1) * (zn (eU j) + (eU j).1) * (1 + z7 (eL i) * z7 (eU j)) > 0 := by positivity
  nlinarith only [hnum, hle]
theorem zhq {m : ℕ} (P : Fin (m + 1) → V2)
  (e : Fin (m + 1) ≃ Fin (m + 1))
  (hC : zae (m + 1) (P ∘ e))
  (hDetCyc : ∀ {a b c : Fin (m + 1)},
   0 < zc a b → zc a b < zc a c →
   0 < det3 (P (e a)) (P (e b)) (P (e c)))
  (hDeq : ∀ k (hk : k ≤ m),
   ∃ L : Fin (m + 1),
    (∀ j : Fin (m + 1), j.1 ≤ k ↔ zc L (e.symm j) ≤ k) ∧
    (e.symm ⟨k, by omega⟩ = L ∨ zc L (e.symm ⟨k, by omega⟩) = k))
  (hdM_lo : 2 ≤ zc (e.symm 0) (e.symm (Fin.last m)))
  (hdM_hi : zc (e.symm 0) (e.symm (Fin.last m)) ≤ m - 1) :
  let v0 := e.symm 0
  let vm := e.symm (Fin.last m)
  let dM := zc v0 vm
  (∃ iF : ℕ, iF < dM ∧ ∃ vM : Fin (m + 1),
   let F := z0 v0 iF; let T := zg F
   e F < e vM ∧ e vM < e T ∧ (0 < (e F).1 ∨ (e T).1 < m) ∧
   0 < det3 (P (e F)) (P (e T)) (P (e vM)) ∧
   ∀ s : Fin (m + 1), det3 (P (e F)) (P (e T)) (P (e s)) ≤ det3 (P (e F)) (P (e T)) (P (e vM))) ∨
  (∃ jF : ℕ, jF < m + 1 - dM ∧ ∃ vM : Fin (m + 1),
   let T := z6 v0 (jF + 1); let F := zg T
   e F < e vM ∧ e vM < e T ∧ (0 < (e F).1 ∨ (e T).1 < m) ∧
   0 < det3 (P (e T)) (P (e F)) (P (e vM)) ∧
   ∀ s : Fin (m + 1), det3 (P (e T)) (P (e F)) (P (e s)) ≤ det3 (P (e T)) (P (e F)) (P (e vM))) := by
 intro v0 vm dM
 set p := dM
 set q := m + 1 - dM
 have hm3_c : 3 ≤ m + 1 := hC.hm
 have hp2 : 2 ≤ p := hdM_lo
 have hp_hi : p ≤ m - 1 := hdM_hi
 have hq2 : 2 ≤ q := by omega
 have hm3 : 3 ≤ m := by omega
 have hpq : p + q = m + 1 := by omega
 have h0m_ne : P 0 ≠ P (Fin.last m) := by
  intro heq
  have h1 := hDetCyc (a := v0) (b := z0 v0 1) (c := vm)
   (by rw [zl v0 1 (by omega)]; omega)
   (by rw [zl v0 1 (by omega)]; omega)
  have hv0e : e v0 = 0 := by simp [v0]
  have hvme : e vm = Fin.last m := by simp [vm]
  rw [hv0e, hvme, heq] at h1
  unfold det3 zh sub2 at h1; linarith
 obtain ⟨cr, sr, hcs, hrot, hLpos⟩ := zfv (P 0) (P (Fin.last m)) h0m_ne
 let sh : V2 := (-(rot2 cr sr (P 0)).1, -(rot2 cr sr (P 0)).2)
 let V : Fin (m + 1) → V2 := fun v => zao cr sr false sh (P (e v))
 have hdet_eq : ∀ a b c : Fin (m + 1),
   det3 (V a) (V b) (V c) = det3 (P (e a)) (P (e b)) (P (e c)) := by
  intro a b c; dsimp [V, zao, add2, det3, zh, sub2, rot2]
  linear_combination (((P (e b)).1 - (P (e a)).1) * ((P (e c)).2 - (P (e a)).2) -
            ((P (e b)).2 - (P (e a)).2) * ((P (e c)).1 - (P (e a)).1)) * hcs
 have hCV : zae (m + 1) V := by
  refine ⟨hC.hm, fun r s hr1 hr2 => ?_⟩
  have heq := hdet_eq r (zg r) s
  have hpos := hC.strict_left r s hr1 hr2
  dsimp [Function.comp] at hpos
  unfold det3 at heq; linarith
 have hDetCycV : ∀ {a b c : Fin (m + 1)},
   0 < zc a b → zc a b < zc a c → 0 < det3 (V a) (V b) (V c) := by
  intro a b c h1 h2; rw [hdet_eq]; exact hDetCyc h1 h2
 have hVv0 : V v0 = (0, 0) := by
  have hv0e : e v0 = 0 := by simp [v0]
  dsimp [V]; rw [hv0e]
  apply Prod.ext <;> dsimp [zao, add2, sh] <;> ring
 have hVvm : V vm = (zt (P 0) (P (Fin.last m)), 0) := by
  have hvme : e vm = Fin.last m := by simp [vm]
  dsimp [V]; rw [hvme]
  have hsub : sub2 (zao cr sr false sh (P (Fin.last m))) (zao cr sr false sh (P 0)) =
    rot2 cr sr (sub2 (P (Fin.last m)) (P 0)) := by
   apply Prod.ext <;> dsimp [zao, add2, sub2, rot2] <;> ring
  rw [hrot] at hsub
  have hp0 : zao cr sr false sh (P 0) = (0, 0) := by
   apply Prod.ext <;> dsimp [zao, add2, sh] <;> ring
  rw [hp0] at hsub
  apply Prod.ext
  · have := congrArg Prod.fst hsub; dsimp [sub2] at this; linarith
  · have := congrArg Prod.snd hsub; dsimp [sub2] at this; linarith
 let chL (i : ℕ) : Fin (m + 1) := z0 v0 i
 let chU (j : ℕ) : Fin (m + 1) := z6 v0 j
 let eL (i : ℕ) : V2 := sub2 (V (chL (i + 1))) (V (chL i))
 let eU (j : ℕ) : V2 := sub2 (V (chU (j + 1))) (V (chU j))
 have hL0 : chL 0 = v0 := by ext; dsimp [chL, z0]; simp [Nat.mod_eq_of_lt v0.2]
 have hU0 : chU 0 = v0 := by ext; dsimp [chU, z6]; simp [Nat.mod_eq_of_lt v0.2]
 have hLsucc : ∀ i : ℕ, zg (chL i) = chL (i + 1) := by
  intro i; ext; dsimp [zg, chL, z0]
  rw [za7, Nat.add_assoc]
 have hUsucc : ∀ j : ℕ, j < q → zg (chU (j + 1)) = chU j := by
  intro j hj; ext; dsimp [zg, chU, z6]
  rw [Nat.mod_eq_of_lt (by omega : j + 1 < m + 1), Nat.mod_eq_of_lt (by omega : j < m + 1)]
  have : v0.1 + (m + 1) - (j + 1) + 1 = v0.1 + (m + 1) - j := by omega
  rw [za7, this]
 obtain ⟨hsL0_neg, hsU0_pos, hsLp_pos, hsUq_neg, hcr_nonneg, hcr_nonpos⟩ :=
  zfc V hCV hDetCycV v0 vm (zt (P 0) (P (Fin.last m))) hLpos hVv0 hVvm hp2 hq2
 have hstate : ∀ k : ℕ, k < m →
   ∃ ik jk : ℕ, ik < p ∧ jk < q ∧ ik + jk = k ∧
    (∀ x : Fin (m + 1), (e x).1 ≤ k ↔ (zc v0 x ≤ ik ∨ m + 1 - jk ≤ zc v0 x)) := by
  intro k hk
  obtain ⟨L, hInt, _⟩ := hDeq k (by omega)
  have hv0_in : zc L v0 ≤ k := by simpa [v0] using (hInt 0).mp (Nat.zero_le _)
  have hvm_out : k < zc L vm := by
   by_contra hle; push Not at hle
   have := (hInt (Fin.last m)).mpr hle; simp at this; omega
  set jk := zc L v0
  set ik := k - jk
  have hLvm : zc L v0 + dM = zc L vm := by
   have hadd : (zc L v0 + zc v0 vm) % (m + 1) = zc L vm := by
    dsimp [zc]
    have hL' : L.1 < m + 1 := L.2; have hv' : v0.1 < m + 1 := v0.2; have hvm' : vm.1 < m + 1 := vm.2
    have h1 : ((v0.1 + (m + 1) - L.1) % (m + 1) + (vm.1 + (m + 1) - v0.1) % (m + 1)) % (m + 1) =
      ((v0.1 + (m + 1) - L.1) + (vm.1 + (m + 1) - v0.1)) % (m + 1) := (Nat.add_mod _ _ _).symm
    rw [h1]
    have h2 : (v0.1 + (m + 1) - L.1) + (vm.1 + (m + 1) - v0.1) = (vm.1 + (m + 1) - L.1) + (m + 1) := by omega
    rw [h2, Nat.add_mod_right]
   have hltL : zc L v0 < m + 1 := Nat.mod_lt _ (by omega)
   have hltM : dM < m + 1 := Nat.mod_lt _ (by omega)
   rcases lt_or_ge (zc L v0 + dM) (m + 1) with hl | hg
   · rw [Nat.mod_eq_of_lt hl] at hadd; exact hadd
   ·
    have hmod : (zc L v0 + dM) % (m + 1) = zc L v0 + dM - (m + 1) := by
     have hsp : zc L v0 + dM = (zc L v0 + dM - (m + 1)) + (m + 1) := by omega
     conv_lhs => rw [hsp]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hadd; omega
  have hik_lt : ik < p := by omega
  have hjk_lt : jk < q := by have : zc L vm < m + 1 := Nat.mod_lt _ (by omega); omega
  refine ⟨ik, jk, hik_lt, hjk_lt, by omega, ?_⟩
  intro x
  have haddx : (jk + zc v0 x) % (m + 1) = zc L x := by
   dsimp [jk, zc]
   have hL' : L.1 < m + 1 := L.2; have hv' : v0.1 < m + 1 := v0.2; have hx' : x.1 < m + 1 := x.2
   have h1 : ((v0.1 + (m + 1) - L.1) % (m + 1) + (x.1 + (m + 1) - v0.1) % (m + 1)) % (m + 1) =
     ((v0.1 + (m + 1) - L.1) + (x.1 + (m + 1) - v0.1)) % (m + 1) := (Nat.add_mod _ _ _).symm
   rw [h1]
   have h2 : (v0.1 + (m + 1) - L.1) + (x.1 + (m + 1) - v0.1) = (x.1 + (m + 1) - L.1) + (m + 1) := by omega
   rw [h2, Nat.add_mod_right]
  have hx_lt : zc v0 x < m + 1 := Nat.mod_lt _ (by omega)
  have hLx_iff : zc L x ≤ k ↔ (zc v0 x ≤ ik ∨ m + 1 - jk ≤ zc v0 x) := by
   rcases lt_or_ge (jk + zc v0 x) (m + 1) with hl | hg
   · rw [Nat.mod_eq_of_lt hl] at haddx; omega
   ·
    have hmod : (jk + zc v0 x) % (m + 1) = jk + zc v0 x - (m + 1) := by
     have hsp : jk + zc v0 x = (jk + zc v0 x - (m + 1)) + (m + 1) := by omega
     conv_lhs => rw [hsp]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at haddx; omega
  have hIntx := hInt (e x)
  simp only [Equiv.symm_apply_apply] at hIntx
  exact hIntx.trans hLx_iff
 let I : Fin m → ℕ := fun k => (hstate k.1 k.2).choose
 let J : Fin m → ℕ := fun k => (hstate k.1 k.2).choose_spec.choose
 have hIJ : ∀ k : Fin m, I k < p ∧ J k < q ∧ I k + J k = k.1 ∧
   (∀ x : Fin (m + 1), (e x).1 ≤ k.1 ↔ (zc v0 x ≤ I k ∨ m + 1 - J k ≤ zc v0 x)) :=
  fun k => (hstate k.1 k.2).choose_spec.choose_spec
 have hI0 : I ⟨0, by omega⟩ = 0 := by have h := (hIJ ⟨0, by omega⟩).2.2.1; dsimp at h; omega
 have hJ0 : J ⟨0, by omega⟩ = 0 := by have h := (hIJ ⟨0, by omega⟩).2.2.1; dsimp at h; omega
 have hIm : I ⟨m - 1, by omega⟩ = p - 1 := by
  have ⟨h1, h2, h3, _⟩ := hIJ ⟨m - 1, by omega⟩; dsimp at h3; omega
 have hJm : J ⟨m - 1, by omega⟩ = q - 1 := by
  have ⟨h1, h2, h3, _⟩ := hIJ ⟨m - 1, by omega⟩; dsimp at h3; omega
 have hstep_IJ : ∀ k : ℕ, (hk : k + 1 < m) →
   (I ⟨k + 1, hk⟩ = I ⟨k, by omega⟩ + 1 ∧ J ⟨k + 1, hk⟩ = J ⟨k, by omega⟩ ∧
    e (chL (I ⟨k, by omega⟩ + 1)) = ⟨k + 1, by omega⟩) ∨
   (I ⟨k + 1, hk⟩ = I ⟨k, by omega⟩ ∧ J ⟨k + 1, hk⟩ = J ⟨k, by omega⟩ + 1 ∧
    e (chU (J ⟨k, by omega⟩ + 1)) = ⟨k + 1, by omega⟩) := by
  intro k hk
  let k0 : Fin m := ⟨k, by omega⟩
  let k1 : Fin m := ⟨k + 1, hk⟩
  have ⟨hi0, hj0, hsum0, hiff0⟩ := hIJ k0
  have ⟨hi1, hj1, hsum1, hiff1⟩ := hIJ k1
  have hk0v : k0.1 = k := rfl
  have hk1v : k1.1 = k + 1 := rfl
  rw [hk0v] at hsum0 hiff0
  rw [hk1v] at hsum1 hiff1
  have hI_le : I k0 ≤ I k1 := by
   have hmem := (hiff0 (chL (I k0))).mpr (Or.inl (by rw [zl v0 (I k0) (by omega)]))
   have hmem1 := (hiff1 (chL (I k0))).mp (by omega)
   rw [zl v0 (I k0) (by omega)] at hmem1
   omega
  have hJ_le : J k0 ≤ J k1 := by
   by_cases hJ0' : J k0 = 0
   · omega
   ·
    have hmem := (hiff0 (chU (J k0))).mpr (Or.inr (by
     rw [zr v0 (J k0) (by omega), Nat.mod_eq_of_lt (by omega)]))
    have hmem1 := (hiff1 (chU (J k0))).mp (by omega)
    rw [zr v0 (J k0) (by omega), Nat.mod_eq_of_lt (by omega)] at hmem1
    omega
  rcases (show (I k1 = I k0 + 1 ∧ J k1 = J k0) ∨ (I k1 = I k0 ∧ J k1 = J k0 + 1) by omega) with
   ⟨hIeq, hJeq⟩ | ⟨hIeq, hJeq⟩
  ·
   left; refine ⟨hIeq, hJeq, ?_⟩
   have h1 := (hiff1 (chL (I k0 + 1))).mpr (Or.inl (by rw [zl v0 (I k0 + 1) (by omega)]; omega))
   have h2 : ¬ (e (chL (I k0 + 1))).1 ≤ k := by
    intro hle; have h3 := (hiff0 (chL (I k0 + 1))).mp hle
    rw [zl v0 (I k0 + 1) (by omega)] at h3; omega
   exact Fin.ext (by change (e (chL (I k0 + 1))).1 = k + 1; omega)
  ·
   right; refine ⟨hIeq, hJeq, ?_⟩
   have h1 := (hiff1 (chU (J k0 + 1))).mpr (Or.inr (by
    rw [zr v0 (J k0 + 1) (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
   have h2 : ¬ (e (chU (J k0 + 1))).1 ≤ k := by
    intro hle; have h3 := (hiff0 (chU (J k0 + 1))).mp hle
    rw [zr v0 (J k0 + 1) (by omega), Nat.mod_eq_of_lt (by omega)] at h3; omega
   exact Fin.ext (by change (e (chU (J k0 + 1))).1 = k + 1; omega)
 let f : Fin m → ℝ := fun k => z7 (eU (J k)) - z7 (eL (I k))
 have hf0 : 0 < f ⟨0, by omega⟩ := by dsimp [f]; rw [hI0, hJ0]; linarith
 have hfm : f ⟨m - 1, by omega⟩ < 0 := by dsimp [f]; rw [hIm, hJm]; linarith
 let Spos := Finset.univ.filter (fun k : Fin m => 0 ≤ f k)
 have hSpos_ne : Spos.Nonempty := ⟨⟨0, by omega⟩, by simp [Spos, hf0.le]⟩
 let ks := Spos.max' hSpos_ne
 have hks_ge : 0 ≤ f ks := (Finset.mem_filter.mp (Finset.max'_mem Spos hSpos_ne)).2
 have hks_lt : ks.1 + 1 < m := by
  by_contra hge
  have hkeq : ks = ⟨m - 1, by omega⟩ := Fin.ext (by change ks.1 = m - 1; have := ks.2; omega)
  rw [hkeq] at hks_ge; linarith
 let ks1 : Fin m := ⟨ks.1 + 1, hks_lt⟩
 have hks1_neg : f ks1 < 0 := by
  by_contra hge; push Not at hge
  have hle : ks1 ≤ ks := Finset.le_max' Spos ks1 (by simp [Spos, hge])
  have : ks.1 + 1 ≤ ks.1 := hle; omega
 have ⟨hi_ks, hj_ks, _, hiff_ks⟩ := hIJ ks
 have ⟨hi_ks1, hj_ks1, _, _⟩ := hIJ ks1
 rcases hstep_IJ ks.1 hks_lt with ⟨hIeq, hJeq, heM⟩ | ⟨hIeq, hJeq, heM⟩
 ·
  right
  set jF := J ks
  set iM_idx := I ks + 1
  set T := chU (jF + 1)
  set F := zg T
  set vM := chL iM_idx
  have hFeq : F = chU jF := hUsucc jF hj_ks
  have hIks1_eq : I ks1 = iM_idx := hIeq
  have hJks1_eq : J ks1 = jF := hJeq
  have hiM_lt_p : iM_idx < p := by rw [← hIks1_eq]; exact hi_ks1
  have heF_le : (e F).1 ≤ ks.1 := by
   rw [hFeq]; apply (hiff_ks (chU jF)).mpr
   by_cases hj0 : jF = 0
   · left; rw [hj0, hU0]; dsimp [zc]; rw [show v0.1 + (m + 1) - v0.1 = m + 1 by omega, Nat.mod_self]; omega
   · right; rw [zr v0 jF (by omega), Nat.mod_eq_of_lt (by omega)]
  have heT_gt : ks.1 + 1 < (e T).1 := by
   have hne_le : ¬ (e T).1 ≤ ks.1 := by
    intro hle; have h1 := (hiff_ks T).mp hle
    dsimp [T] at h1
    rw [zr v0 (jF + 1) (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
   have hne_eq : (e T).1 ≠ ks.1 + 1 := by
    intro h
    have hTvM : T = vM := e.injective (Fin.ext (by rw [heM]; exact h))
    have hd := congrArg (zc v0) hTvM
    dsimp [T, vM] at hd
    rw [zr v0 (jF + 1) (by omega), Nat.mod_eq_of_lt (by omega),
      zl v0 iM_idx (by omega)] at hd; omega
   omega
  have heFM : e F < e vM := by show (e F).1 < (e vM).1; rw [heM]; dsimp; omega
  have heMT : e vM < e T := by show (e vM).1 < (e T).1; rw [heM]; dsimp; omega
  have hnonterm : 0 < (e F).1 ∨ (e T).1 < m := by
   by_contra hboth; push Not at hboth
   have hF0 : F = v0 := e.injective (Fin.ext (by simp only [v0, Equiv.apply_symm_apply, Fin.val_zero]; omega))
   have hTm : T = vm := e.injective (Fin.ext (by have := (e T).2; simp only [vm, Equiv.apply_symm_apply, Fin.val_last]; omega))
   have hj0 : jF = 0 := by
    rw [hFeq] at hF0
    have := congrArg (zc v0) hF0
    rw [zr v0 jF (by omega)] at this
    by_cases h : jF = 0
    · exact h
    ·
     rw [Nat.mod_eq_of_lt (by omega)] at this
     dsimp [zc] at this; rw [show v0.1 + (m + 1) - v0.1 = m + 1 by omega, Nat.mod_self] at this; omega
   have hq1 : jF + 1 = q := by
    have := congrArg (zc v0) hTm
    dsimp [T] at this
    rw [zr v0 (jF + 1) (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
   omega
  let u : V2 := ((eU jF).2, -(eU jF).1)
  have hdet_u : ∀ s : Fin (m + 1),
    det3 (P (e T)) (P (e F)) (P (e s)) = dot2 (V s) u - dot2 (V T) u := by
   intro s; rw [← hdet_eq]; dsimp [det3, zh, sub2, dot2, u, eU, T]; rw [hFeq]; ring
  have hPred_vM : zaf vM = chL (I ks) := by
   have hsc : zg (chL (I ks)) = vM := hLsucc (I ks)
   rw [← hsc]; ext; dsimp [zaf, zg]
   have hx : (chL (I ks)).1 < m + 1 := (chL (I ks)).2
   by_cases h1 : (chL (I ks)).1 + 1 < m + 1
   ·
    rw [Nat.mod_eq_of_lt h1]
    have : (chL (I ks)).1 + 1 + m = (chL (I ks)).1 + (m + 1) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
   ·
    have h1' : (chL (I ks)).1 + 1 = m + 1 := by omega
    rw [h1', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hSucc_vM : zg vM = chL (iM_idx + 1) := hLsucc iM_idx
  have hdot_pred : dot2 (V (zaf vM)) u ≤ dot2 (V vM) u := by
   rw [hPred_vM]
   have hdiff : dot2 (V vM) u - dot2 (V (chL (I ks))) u = zh (eL (I ks)) (eU jF) := by
    dsimp [dot2, zh, u, eL, sub2, vM, iM_idx]; ring
   have hle : z7 (eL (I ks)) ≤ z7 (eU jF) := by dsimp [f] at hks_ge; linarith
   linarith [hcr_nonneg (I ks) jF hi_ks hj_ks hle]
  have hdot_succ : dot2 (V (zg vM)) u ≤ dot2 (V vM) u := by
   rw [hSucc_vM]
   have hdiff : dot2 (V (chL (iM_idx + 1))) u - dot2 (V vM) u = zh (eL iM_idx) (eU jF) := by
    dsimp [dot2, zh, u, eL, sub2, vM]; ring
   have hle : z7 (eU jF) ≤ z7 (eL iM_idx) := by
    dsimp [f] at hks1_neg; rw [hIks1_eq, hJks1_eq] at hks1_neg; linarith
   linarith [hcr_nonpos iM_idx jF hiM_lt_p hj_ks hle]
  have hmax := zct V hCV vM u hdot_pred hdot_succ
  have hposM : 0 < det3 (P (e T)) (P (e F)) (P (e vM)) := by
   have h1 : vM ≠ T := fun h => ne_of_lt heMT (congrArg e h)
   have h2 : vM ≠ zg T := fun h => ne_of_gt heFM (congrArg e h)
   exact hC.strict_left T vM h1 h2
  refine ⟨jF, hj_ks, vM, heFM, heMT, hnonterm, hposM, fun s => ?_⟩
  rw [hdet_u s, hdet_u vM]; linarith [hmax s]
 ·
  left
  set iF := I ks
  set jM_idx := J ks + 1
  set F := chL iF
  set T := zg F
  set vM := chU jM_idx
  have hTeq : T = chL (iF + 1) := hLsucc iF
  have hIks1_eq : I ks1 = iF := hIeq
  have hJks1_eq : J ks1 = jM_idx := hJeq
  have hjM_lt_q : jM_idx < q := by rw [← hJks1_eq]; exact hj_ks1
  have heF_le : (e F).1 ≤ ks.1 := by
   apply (hiff_ks F).mpr; left; dsimp [F]; rw [zl v0 iF (by omega)]
  have heT_gt : ks.1 + 1 < (e T).1 := by
   have hne_le : ¬ (e T).1 ≤ ks.1 := by
    intro hle; have h1 := (hiff_ks T).mp hle
    rw [hTeq, zl v0 (iF + 1) (by omega)] at h1; omega
   have hne_eq : (e T).1 ≠ ks.1 + 1 := by
    intro h
    have hTvM : T = vM := e.injective (Fin.ext (by rw [heM]; exact h))
    have hd := congrArg (zc v0) hTvM
    rw [hTeq, zl v0 (iF + 1) (by omega)] at hd
    dsimp [vM] at hd
    rw [zr v0 jM_idx (by omega), Nat.mod_eq_of_lt (by omega)] at hd; omega
   omega
  have heFM : e F < e vM := by show (e F).1 < (e vM).1; rw [heM]; dsimp; omega
  have heMT : e vM < e T := by show (e vM).1 < (e T).1; rw [heM]; dsimp; omega
  have hnonterm : 0 < (e F).1 ∨ (e T).1 < m := by
   by_contra hboth; push Not at hboth
   have hF0 : F = v0 := e.injective (Fin.ext (by simp only [v0, Equiv.apply_symm_apply, Fin.val_zero]; omega))
   have hTm : T = vm := e.injective (Fin.ext (by have := (e T).2; simp only [vm, Equiv.apply_symm_apply, Fin.val_last]; omega))
   have hi0 : iF = 0 := by
    have := congrArg (zc v0) hF0
    dsimp [F] at this; rw [zl v0 iF (by omega)] at this
    dsimp [zc] at this; rw [show v0.1 + (m + 1) - v0.1 = m + 1 by omega, Nat.mod_self] at this; exact this
   have hp1 : iF + 1 = p := by
    have := congrArg (zc v0) hTm
    rw [hTeq, zl v0 (iF + 1) (by omega)] at this; exact this
   omega
  let u : V2 := (-(eL iF).2, (eL iF).1)
  have hdet_u : ∀ s : Fin (m + 1),
    det3 (P (e F)) (P (e T)) (P (e s)) = dot2 (V s) u - dot2 (V F) u := by
   intro s; rw [← hdet_eq]; dsimp [det3, zh, sub2, dot2, u, eL, F]; rw [hTeq]; ring
  have hSucc_vM : zg vM = chU (J ks) := hUsucc (J ks) hj_ks
  have hPred_vM : zaf vM = chU (jM_idx + 1) := by
   have hsc : zg (chU (jM_idx + 1)) = vM := hUsucc jM_idx hjM_lt_q
   rw [← hsc]; ext; dsimp [zaf, zg]
   have hx : (chU (jM_idx + 1)).1 < m + 1 := (chU (jM_idx + 1)).2
   by_cases h1 : (chU (jM_idx + 1)).1 + 1 < m + 1
   ·
    rw [Nat.mod_eq_of_lt h1]
    have : (chU (jM_idx + 1)).1 + 1 + m = (chU (jM_idx + 1)).1 + (m + 1) := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
   ·
    have h1' : (chU (jM_idx + 1)).1 + 1 = m + 1 := by omega
    rw [h1', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hdot_succ : dot2 (V (zg vM)) u ≤ dot2 (V vM) u := by
   rw [hSucc_vM]
   have hdiff : dot2 (V vM) u - dot2 (V (chU (J ks))) u = zh (eL iF) (eU (J ks)) := by
    dsimp [dot2, zh, u, eU, sub2, vM, jM_idx]; ring
   have hle : z7 (eL iF) ≤ z7 (eU (J ks)) := by dsimp [f] at hks_ge; linarith
   linarith [hcr_nonneg iF (J ks) hi_ks hj_ks hle]
  have hdot_pred : dot2 (V (zaf vM)) u ≤ dot2 (V vM) u := by
   rw [hPred_vM]
   have hdiff : dot2 (V (chU (jM_idx + 1))) u - dot2 (V vM) u = zh (eL iF) (eU jM_idx) := by
    dsimp [dot2, zh, u, eU, sub2, vM]; ring
   have hle : z7 (eU jM_idx) ≤ z7 (eL iF) := by
    dsimp [f] at hks1_neg; rw [hIks1_eq, hJks1_eq] at hks1_neg; linarith
   linarith [hcr_nonpos iF jM_idx hi_ks hjM_lt_q hle]
  have hmax := zct V hCV vM u hdot_pred hdot_succ
  have hposM : 0 < det3 (P (e F)) (P (e T)) (P (e vM)) := by
   have h1 : vM ≠ F := fun h => ne_of_gt heFM (congrArg e h)
   have h2 : vM ≠ zg F := fun h => ne_of_lt heMT (congrArg e h)
   exact hC.strict_left F vM h1 h2
  refine ⟨iF, hi_ks, vM, heFM, heMT, hnonterm, hposM, fun s => ?_⟩
  rw [hdet_u s, hdet_u vM]; linarith [hmax s]
lemma zq {a b q : V2} (hq : ze q ≤ 1) :
  dot2 (sub2 b a) q ≤ zt a b := by
 have h1 : dot2 (sub2 b a) q ≤ zn (sub2 b a) * zn q := zcq
 have hq1 : zn q ≤ 1 := by
  unfold zn
  rw [Real.sqrt_le_one]; exact hq
 have hn : zn (sub2 b a) = zt a b := by
  unfold zt; unfold zn; unfold ze; unfold sub2; congr 1; ring
 have hnn : 0 ≤ zn (sub2 b a) := Real.sqrt_nonneg _
 nlinarith
lemma zc5 {n : ℕ} (P : Fin (n + 1) → V2) (i j : Fin (n + 1)) :
  0 ≤ zac P i j :=
 Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _
lemma zg4 {n : ℕ} (P : Fin (n + 1) → V2) :
  zac P 0 (Fin.last n) = zp P := by
 unfold zac zp
 congr 1; ext k; simp [Fin.is_lt]
lemma zax {n : ℕ} (P : Fin (n + 1) → V2) {i j k : Fin (n + 1)}
  (hij : i ≤ j) (hjk : j ≤ k) :
  zac P i j + zac P j k = zac P i k := by
 unfold zac
 rw [← Finset.sum_union]
 ·
  congr 1; ext m; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
  ·
   intro ⟨h1, h2⟩
   by_cases hm : m.1 < j.1
   · exact Or.inl ⟨h1, hm⟩
   · exact Or.inr ⟨by omega, h2⟩
 ·
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
  omega
lemma zca {n : ℕ} (P : Fin (n + 1) → V2) (i j : Fin (n + 1)) :
  zac P i j ≤ zp P := by
 unfold zac zp
 exact Finset.sum_le_univ_sum_of_nonneg fun k => Real.sqrt_nonneg _
lemma zaj {n : ℕ} (P : Fin (n + 1) → V2) :
  ∀ {i j : Fin (n + 1)}, i ≤ j → zt (P i) (P j) ≤ zac P i j := by
 intro i j hij
 obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + d := ⟨j.1 - i.1, by omega⟩
 induction d generalizing j with
 | zero =>
  have heq : i = j := Fin.ext (by omega)
  subst heq
  have h0 : zt (P i) (P i) = 0 := by unfold zt zn ze; simp
  rw [h0]; exact zc5 P i i
 | succ d ih =>
  have hj_pos : 0 < j.1 := by omega
  let prev : Fin (n + 1) := ⟨j.1 - 1, by omega⟩
  have hip : i ≤ prev := by show i.1 ≤ prev.1; dsimp [prev]; omega
  have hpj : prev ≤ j := by show prev.1 ≤ j.1; dsimp [prev]; omega
  have hih := ih hip (by show prev.1 = i.1 + d; dsimp [prev]; omega)
  have hstep : zt (P prev) (P j) = zac P prev j := by
   unfold zac
   let k0 : Fin n := ⟨prev.1, by dsimp [prev]; omega⟩
   have hfilt : Finset.univ.filter (fun k : Fin n => prev.1 ≤ k.1 ∧ k.1 < j.1) = {k0} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    dsimp [k0, prev]; omega
   rw [hfilt, Finset.sum_singleton]
   have hc1 : k0.castSucc = prev := Fin.ext rfl
   have hc2 : k0.succ = j := Fin.ext (by dsimp [k0, prev]; omega)
   rw [hc1, hc2]
  calc zt (P i) (P j) ≤ zt (P i) (P prev) + zt (P prev) (P j) :=
     zbc (P i) (P prev) (P j)
   _ ≤ zac P i prev + zac P prev j := by linarith
   _ = zac P i j := zax P hip hpj
lemma zdk {n : ℕ} (P : Fin (n + 1) → V2) (k : Fin n) :
  zac P k.castSucc k.succ = zt (P k.castSucc) (P k.succ) := by
 unfold zac
 have hfilt : Finset.univ.filter (fun m : Fin n => k.castSucc.1 ≤ m.1 ∧ m.1 < k.succ.1) = {k} := by
  ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  simp only [Fin.val_castSucc, Fin.val_succ]; omega
 rw [hfilt, Finset.sum_singleton]
private lemma zge {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
  f k - f 0 = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.succ ≤ k),
   (f i.succ - f i.castSucc) := by
 obtain ⟨m, hm⟩ := k
 induction m with
 | zero =>
  have hfilt : Finset.univ.filter (fun i : Fin n => i.succ ≤ ⟨0, hm⟩) = ∅ := by
   ext i; simp [Fin.le_iff_val_le_val]
  rw [hfilt, Finset.sum_empty]; change f 0 - f 0 = 0; ring
 | succ m ih =>
  have hm' : m < n + 1 := by omega
  have hih := ih hm'
  let i0 : Fin n := ⟨m, by omega⟩
  have hfilt : Finset.univ.filter (fun i : Fin n => i.succ ≤ ⟨m + 1, hm⟩) =
    insert i0 (Finset.univ.filter (fun i : Fin n => i.succ ≤ ⟨m, hm'⟩)) := by
   ext i
   simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.le_iff_val_le_val, Fin.val_succ, Fin.ext_iff]
   dsimp [i0]; omega
  have hnotmem : i0 ∉ Finset.univ.filter (fun i : Fin n => i.succ ≤ ⟨m, hm'⟩) := by
   simp [Fin.le_iff_val_le_val, i0]
  rw [hfilt, Finset.sum_insert hnotmem, ← hih]
  have h1 : i0.succ = ⟨m + 1, hm⟩ := Fin.ext rfl
  have h2 : i0.castSucc = ⟨m, hm'⟩ := Fin.ext rfl
  rw [h1, h2]; ring
theorem zch {n m : ℕ} (P : Fin (n + 1) → V2)
  (v : Fin m → V2) (ι : Fin m → Fin (n + 1)) (Rrad : ℝ) (hR : 0 ≤ Rrad)
  (hbal1 : ∑ j : Fin m, (v j).1 = 0)
  (hbal2 : ∑ j : Fin m, (v j).2 = 0)
  (hbound : ∀ i : Fin n,
   ze (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.succ ≤ ι j), (v j).1,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => i.succ ≤ ι j), (v j).2) ≤ Rrad ^ 2) :
  ∑ j : Fin m, dot2 (P (ι j)) (v j) ≤ Rrad * zp P := by
 have htel : ∑ j : Fin m, dot2 (P (ι j)) (v j) =
   ∑ i : Fin n,
    dot2 (sub2 (P i.succ) (P i.castSucc))
     (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.succ ≤ ι j), (v j).1,
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => i.succ ≤ ι j), (v j).2) := by
  have hsplit : ∀ j : Fin m,
    dot2 (P (ι j)) (v j) = dot2 (P 0) (v j) +
     ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.succ ≤ ι j),
      dot2 (sub2 (P i.succ) (P i.castSucc)) (v j) := by
   intro j
   have hx := zge (fun k => (P k).1) (ι j)
   have hy := zge (fun k => (P k).2) (ι j)
   have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.succ ≤ ι j),
      dot2 (sub2 (P i.succ) (P i.castSucc)) (v j) =
     (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.succ ≤ ι j),
      ((P i.succ).1 - (P i.castSucc).1)) * (v j).1 +
     (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.succ ≤ ι j),
      ((P i.succ).2 - (P i.castSucc).2)) * (v j).2 := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [dot2, sub2]
   rw [hsum, ← hx, ← hy]
   dsimp [dot2]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h0 : ∑ j : Fin m, dot2 (P 0) (v j) = 0 := by
   have heq : ∑ j : Fin m, dot2 (P 0) (v j) =
     (P 0).1 * (∑ j : Fin m, (v j).1) + (P 0).2 * (∑ j : Fin m, (v j).2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; rfl
   rw [heq, hbal1, hbal2]; ring
  rw [h0, zero_add]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [dot2, sub2]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring
 rw [htel]
 have hrhs : Rrad * zp P = ∑ i : Fin n, Rrad * zt (P i.castSucc) (P i.succ) := by
  rw [← Finset.mul_sum]; rfl
 rw [hrhs]
 refine Finset.sum_le_sum fun i _ => ?_
 let Ri : V2 := (∑ j ∈ Finset.univ.filter (fun j : Fin m => i.succ ≤ ι j), (v j).1,
         ∑ j ∈ Finset.univ.filter (fun j : Fin m => i.succ ≤ ι j), (v j).2)
 have hcs : dot2 (sub2 (P i.succ) (P i.castSucc)) Ri ≤
   zn (sub2 (P i.succ) (P i.castSucc)) * zn Ri := zcq
 have hRi : zn Ri ≤ Rrad := by
  unfold zn
  rw [← Real.sqrt_sq hR]
  exact Real.sqrt_le_sqrt (hbound i)
 have hd : zn (sub2 (P i.succ) (P i.castSucc)) = zt (P i.castSucc) (P i.succ) := by
  unfold zt; unfold zn; unfold ze; unfold sub2; congr 1; ring
 rw [hd] at hcs
 have hnn : 0 ≤ zt (P i.castSucc) (P i.succ) := Real.sqrt_nonneg _
 nlinarith
lemma zgk {n : ℕ} (P : Fin (n + 1) → V2) (h : ℝ)
  (hEsc : z5 P)
  (hy : ∀ i, 0 ≤ (P i).2 ∧ (P i).2 ≤ h)
  (hh : h < rho0)
  (hleft : ∀ i, A0 * (P i).2 ≤ (P i).1)
  (iF iB : Fin (n + 1))
  (hFy : (P iF).2 = 0)
  (hBx : (P iB).1 = A0 * (P iB).2) :
  ∃ (k : Fin n) (D0 : V2),
   D0.1 + b0 * D0.2 = 1 ∧ 0 ≤ D0.2 ∧ D0.2 ≤ h ∧
   zt (P k.castSucc) D0 + zt D0 (P k.succ) = zt (P k.castSucc) (P k.succ) := by
 have hu : ze (s0, c0) = 1 := by
  unfold ze; linarith [zad]
 have hn1 : n1 (s0, c0) = (0, -1) := by
  apply Prod.ext <;> dsimp [n1]
  · ring
  · linarith [zad]
 have hn2 : n2 (s0, c0) = (-rho0, zm) := by
  apply Prod.ext <;> dsimp [n2]
  · linarith [zep]
  · linarith [zc7]
 have h1 := hEsc (s0, c0) hu
 rw [hn1, hn2] at h1
 have hsup_d : supp P (0, -1) = 0 := by
  apply le_antisymm
  ·
   rw [supp, Finset.sup'_le_iff]
   intro i _; dsimp [dot2]; linarith [(hy i).1]
  ·
   have := zo P (0, -1) iF
   dsimp [dot2] at this; linarith
 have hsup_z2 : supp P (-rho0, zm) = 0 := by
  have hAk : zm = rho0 * A0 := by norm_num [zm, rho0, A0]
  apply le_antisymm
  ·
   rw [supp, Finset.sup'_le_iff]
   intro i _; dsimp [dot2]; rw [hAk]
   have := hleft i; nlinarith [zbm]
  ·
   have htmp := zo P (-rho0, zm) iB
   have hval : dot2 (P iB) (-rho0, zm) = 0 := by
    dsimp [dot2]; rw [hAk, hBx]; ring
   linarith
 rw [hsup_d, hsup_z2] at h1
 obtain ⟨iD, hiD⟩ := zb4 P (s0, c0)
 have hD_ge : 1 ≤ (P iD).1 + b0 * (P iD).2 := by
  have h2 : (P iD).1 * s0 + (P iD).2 * c0 = supp P (s0, c0) := hiD
  have hbc : b0 * s0 = c0 := by
   have hne := ne_of_gt zbq
   unfold b0 s0 c0; field_simp
  have h2sc := zep
  have hc := zdw; have hs := zb8
  have hprod : 2 * s0 * c0 ≤ 2 * s0 * c0 * ((P iD).1 + b0 * (P iD).2) := by
   have heq : 2 * s0 * c0 * ((P iD).1 + b0 * (P iD).2) =
     2 * c0 * ((P iD).1 * s0 + (P iD).2 * (b0 * s0)) := by ring
   rw [heq, hbc, h2]; linarith
  nlinarith [mul_pos hs hc]
 have hB_lt : (P iB).1 + b0 * (P iB).2 < 1 := by
  rw [hBx]
  have hAb : A0 + b0 = 1 / rho0 := by norm_num [A0, b0, rho0]
  have hBy : (P iB).2 ≤ h := (hy iB).2
  have hpos : 0 < rho0 := zbm
  have : (A0 + b0) * (P iB).2 = (P iB).2 / rho0 := by rw [hAb]; ring
  rw [show A0 * (P iB).2 + b0 * (P iB).2 = (A0 + b0) * (P iB).2 by ring, this, div_lt_one hpos]
  linarith
 let f : Fin (n + 1) → ℝ := fun i => (P i).1 + b0 * (P i).2
 have hex_step : ∃ k : Fin n,
   (f k.castSucc ≤ 1 ∧ 1 ≤ f k.succ) ∨ (f k.succ ≤ 1 ∧ 1 ≤ f k.castSucc) := by
  by_contra hno
  push_neg at hno
  have hstep_lt : ∀ k : Fin n, f k.castSucc < 1 ↔ f k.succ < 1 := by
   intro k
   have hk := hno k
   constructor <;> intro hlt <;> by_contra hge <;> push Not at hge
   · exact (not_le_of_gt (hk.1 (le_of_lt hlt))) hge
   · exact (not_le_of_gt (hk.2 (le_of_lt hlt))) hge
  have hall : ∀ i : Fin (n + 1), f i < 1 ↔ f 0 < 1 := by
   intro ⟨m, hm⟩
   induction m with
   | zero => rfl
   | succ m ih =>
    let k0 : Fin n := ⟨m, by omega⟩
    have h1 : k0.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
    have h2 : k0.succ = ⟨m + 1, hm⟩ := Fin.ext rfl
    rw [← h2, ← hstep_lt k0, h1]
    exact ih (by omega)
  have hB0 := (hall iB).mp hB_lt
  have hD_lt := (hall iD).mpr hB0
  linarith
 obtain ⟨k, hk⟩ := hex_step
 by_cases heq : f k.castSucc = f k.succ
 ·
  refine ⟨k, P k.castSucc, ?_, (hy k.castSucc).1, (hy k.castSucc).2, ?_⟩
  · rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> dsimp [f] at * <;> linarith
  ·
   have h0 : zt (P k.castSucc) (P k.castSucc) = 0 := by unfold zt zn ze; simp
   linarith
 ·
  let t : ℝ := (1 - f k.castSucc) / (f k.succ - f k.castSucc)
  have ht0 : 0 ≤ t := by
   rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
   · exact div_nonneg (by linarith) (by linarith)
   · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  have ht1 : t ≤ 1 := by
   rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
   ·
    rw [div_le_one (by have : f k.castSucc < f k.succ := lt_of_le_of_ne (by linarith) heq; linarith)]
    linarith
   ·
    have hneg : f k.succ - f k.castSucc < 0 := by
     have : f k.succ < f k.castSucc := lt_of_le_of_ne (by linarith) (Ne.symm heq)
     linarith
    rw [div_le_iff_of_neg hneg]; linarith
  let D0 : V2 := ((1 - t) * (P k.castSucc).1 + t * (P k.succ).1,
          (1 - t) * (P k.castSucc).2 + t * (P k.succ).2)
  have hden : f k.succ - f k.castSucc ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
  refine ⟨k, D0, ?_, ?_, ?_, ?_⟩
  ·
   dsimp [D0, t]
   have : ((1 - (1 - f k.castSucc) / (f k.succ - f k.castSucc)) * (P k.castSucc).1 +
       (1 - f k.castSucc) / (f k.succ - f k.castSucc) * (P k.succ).1) +
       b0 * ((1 - (1 - f k.castSucc) / (f k.succ - f k.castSucc)) * (P k.castSucc).2 +
       (1 - f k.castSucc) / (f k.succ - f k.castSucc) * (P k.succ).2) =
       f k.castSucc + ((1 - f k.castSucc) / (f k.succ - f k.castSucc)) * (f k.succ - f k.castSucc) := by
    dsimp [f]; ring
   rw [this, div_mul_cancel₀ _ hden]; ring
  · dsimp [D0]; nlinarith [(hy k.castSucc).1, (hy k.succ).1]
  · dsimp [D0]; nlinarith [(hy k.castSucc).2, (hy k.succ).2]
  ·
   unfold zt zn ze D0
   have hdx1 : (P k.castSucc).1 - ((1 - t) * (P k.castSucc).1 + t * (P k.succ).1) =
     t * ((P k.castSucc).1 - (P k.succ).1) := by ring
   have hdy1 : (P k.castSucc).2 - ((1 - t) * (P k.castSucc).2 + t * (P k.succ).2) =
     t * ((P k.castSucc).2 - (P k.succ).2) := by ring
   have hdx2 : ((1 - t) * (P k.castSucc).1 + t * (P k.succ).1) - (P k.succ).1 =
     (1 - t) * ((P k.castSucc).1 - (P k.succ).1) := by ring
   have hdy2 : ((1 - t) * (P k.castSucc).2 + t * (P k.succ).2) - (P k.succ).2 =
     (1 - t) * ((P k.castSucc).2 - (P k.succ).2) := by ring
   rw [hdx1, hdy1, hdx2, hdy2]
   set dx := (P k.castSucc).1 - (P k.succ).1
   set dy := (P k.castSucc).2 - (P k.succ).2
   have hsq1 : (t * dx) ^ 2 + (t * dy) ^ 2 = t ^ 2 * (dx ^ 2 + dy ^ 2) := by ring
   have hsq2 : ((1 - t) * dx) ^ 2 + ((1 - t) * dy) ^ 2 = (1 - t) ^ 2 * (dx ^ 2 + dy ^ 2) := by ring
   rw [hsq1, hsq2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
     Real.sqrt_sq ht0, Real.sqrt_sq (by linarith : 0 ≤ 1 - t)]
   ring
lemma zeg {n : ℕ} (P : Fin (n + 1) → V2) (k : Fin n) (D0 : V2)
  (hD0 : zt (P k.castSucc) D0 + zt D0 (P k.succ) = zt (P k.castSucc) (P k.succ))
  {i j : Fin (n + 1)} (hik : i ≤ k.castSucc) (hkj : k.succ ≤ j) :
  zt (P i) D0 + zt D0 (P j) ≤ zac P i j := by
 have h1 : zt (P i) (P k.castSucc) ≤ zac P i k.castSucc := zaj P hik
 have h2 : zt (P k.succ) (P j) ≤ zac P k.succ j := zaj P hkj
 have h3 : zt (P i) D0 ≤ zt (P i) (P k.castSucc) + zt (P k.castSucc) D0 :=
  zbc _ _ _
 have h4 : zt D0 (P j) ≤ zt D0 (P k.succ) + zt (P k.succ) (P j) :=
  zbc _ _ _
 have h5 := zax P hik (Fin.castSucc_le_succ k)
 have h6 := zax P (hik.trans (Fin.castSucc_le_succ k)) hkj
 have h7 := zdk P k
 linarith
private def X1 : ℝ := 483585 / 1000000
private def P1 : ℝ := 875291 / 1000000
private def Q1 : ℝ := 38347525561 / 150902000000
private def a1 : ℝ := 9672 / 10000
theorem zf3 {n : ℕ} (P : Fin (n + 1) → V2) (h : ℝ)
  (hEsc : z5 P)
  (hLen : zp P < Rour)
  (hTwoGap : (1 + Real.sqrt 2) * h ≤ zp P)
  (hy : ∀ i, 0 ≤ (P i).2 ∧ (P i).2 ≤ h)
  (hleft : ∀ i, A0 * (P i).2 ≤ (P i).1)
  (iF iM iT iB : Fin (n + 1))
  (hFM : iF < iM) (hMT : iM < iT)
  (hFy : (P iF).2 = 0) (hTy : (P iT).2 = 0) (hFTx : (P iF).1 ≤ (P iT).1)
  (hMy : (P iM).2 = h)
  (hBx : (P iB).1 = A0 * (P iB).2) :
  iB < iT := by
 have hsqrt2 : (7 : ℝ) / 5 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
 have hh_nn : 0 ≤ h := by linarith [(hy iM).1, hMy]
 have hh_lt : h < (5 / 12 : ℝ) * Rour := by nlinarith
 have hh_rho : h < rho0 := by
  have : (5 / 12 : ℝ) * Rour < rho0 := by norm_num [Rour, rho0]
  linarith
 obtain ⟨k, D0, hD_line, hDy0, hDyh, hD_split⟩ :=
  zgk P h hEsc hy hh_rho hleft iF iB hFy hBx
 by_contra hTB
 have hTleB : iT ≤ iB := le_of_not_gt hTB
 have hBy0 : 0 ≤ (P iB).2 := (hy iB).1
 have hByh : (P iB).2 ≤ h := (hy iB).2
 have hD0x : D0.1 = 1 - b0 * D0.2 := by linarith
 have hcases : k.succ ≤ iF ∨
   (iF ≤ k.castSucc ∧ k.succ ≤ iM) ∨
   (iM ≤ k.castSucc ∧ k.succ ≤ iT) ∨
   iT ≤ k.castSucc := by
  simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
  have h1 : iF.1 < iM.1 := hFM
  have h2 : iM.1 < iT.1 := hMT
  omega
 rcases hcases with hc1 | ⟨hc2a, hc2b⟩ | ⟨hc3a, hc3b⟩ | hc4
 ·
  have h1 : zt D0 (P iF) ≤ zt D0 (P k.succ) + zac P k.succ iF := by
   linarith [zbc D0 (P k.succ) (P iF), zaj P hc1]
  have h2 : zt (P iF) (P iM) ≤ zac P iF iM := zaj P hFM.le
  have h3 : zt (P iM) (P iT) ≤ zac P iM iT := zaj P hMT.le
  have h4 : zt (P iT) (P iB) ≤ zac P iT iB := zaj P hTleB
  have htot : zt D0 (P iF) + zt (P iF) (P iM) + zt (P iM) (P iT) + zt (P iT) (P iB) ≤
    zp P := by
   have ha1 := zax P (Fin.castSucc_le_succ k) hc1
   have ha2 := zax P ((Fin.castSucc_le_succ k).trans hc1) hFM.le
   have ha3 := zax P (((Fin.castSucc_le_succ k).trans hc1).trans hFM.le) hMT.le
   have ha4 := zax P ((((Fin.castSucc_le_succ k).trans hc1).trans hFM.le).trans hMT.le) hTleB
   have hle := zca P k.castSucc iB
   have hk_eq := zdk P k
   have hd_nn : 0 ≤ zt (P k.castSucc) D0 := Real.sqrt_nonneg _
   linarith
  have hq0 : dot2 (sub2 (P iF) D0) (-a1, -b0 * a1) ≤ zt D0 (P iF) :=
   zq (by norm_num [ze, a1, b0])
  have hq1 : dot2 (sub2 (P iM) (P iF)) (0, 1) ≤ zt (P iF) (P iM) :=
   zq (by norm_num [ze])
  have hq2 : dot2 (sub2 (P iT) (P iM)) (0, -1) ≤ zt (P iM) (P iT) :=
   zq (by norm_num [ze])
  have hq3 : dot2 (sub2 (P iB) (P iT)) (-a1, b0 * a1) ≤ zt (P iT) (P iB) :=
   zq (by norm_num [ze, a1, b0])
  have hexp : dot2 (sub2 (P iF) D0) (-a1, -b0 * a1) +
    dot2 (sub2 (P iM) (P iF)) (0, 1) +
    dot2 (sub2 (P iT) (P iM)) (0, -1) +
    dot2 (sub2 (P iB) (P iT)) (-a1, b0 * a1) =
    a1 + a1 * ((P iT).1 - (P iF).1) + 2 * h + a1 * (b0 - A0) * (P iB).2 := by
   dsimp [dot2, sub2]; rw [hFy, hTy, hMy, hBx, hD0x]; ring
  have ha_pos : 0 < a1 := by norm_num [a1]
  have hba_neg : b0 - A0 < 0 := by norm_num [b0, A0]
  have hcoeff : 0 < 2 + a1 * (b0 - A0) := by norm_num [a1, b0, A0]
  have ha_gt : Rour < a1 := by norm_num [Rour, a1]
  nlinarith
 ·
  have h12 : zt (P iF) D0 + zt D0 (P iM) ≤ zac P iF iM :=
   zeg P k D0 hD_split hc2a hc2b
  have h3 : zt (P iM) (P iT) ≤ zac P iM iT := zaj P hMT.le
  have h4 : zt (P iT) (P iB) ≤ zac P iT iB := zaj P hTleB
  have htot : zt (P iF) D0 + zt D0 (P iM) + zt (P iM) (P iT) + zt (P iT) (P iB) ≤
    zp P := by
   have ha1 := zax P hFM.le hMT.le
   have ha2 := zax P (hFM.le.trans hMT.le) hTleB
   linarith [zca P iF iB]
  have hq0 : dot2 (sub2 D0 (P iF)) (X1, P1) ≤ zt (P iF) D0 :=
   zq (by norm_num [ze, X1, P1])
  have hq1 : dot2 (sub2 (P iM) D0) (-X1, P1 - 2 * b0 * X1) ≤ zt D0 (P iM) :=
   zq (by norm_num [ze, X1, P1, b0])
  have hq2 : dot2 (sub2 (P iT) (P iM)) (-X1, -P1) ≤ zt (P iM) (P iT) :=
   zq (by norm_num [ze, X1, P1])
  have hq3 : dot2 (sub2 (P iB) (P iT)) (-2 * X1, Q1) ≤ zt (P iT) (P iB) :=
   zq (by norm_num [ze, X1, Q1])
  have hexp : dot2 (sub2 D0 (P iF)) (X1, P1) +
    dot2 (sub2 (P iM) D0) (-X1, P1 - 2 * b0 * X1) +
    dot2 (sub2 (P iT) (P iM)) (-X1, -P1) +
    dot2 (sub2 (P iB) (P iT)) (-2 * X1, Q1) =
    2 * X1 + X1 * ((P iT).1 - (P iF).1) + 2 * (P1 - b0 * X1) * (h - (P iB).2) := by
   have hQid : Q1 - 2 * A0 * X1 = -2 * (P1 - b0 * X1) := by norm_num [Q1, A0, X1, P1, b0]
   dsimp [dot2, sub2]; rw [hFy, hTy, hMy, hBx, hD0x]; linear_combination (P iB).2 * hQid
  have hX_pos : 0 < X1 := by norm_num [X1]
  have hPb_pos : 0 < P1 - b0 * X1 := by norm_num [P1, b0, X1]
  have h2X_gt : Rour < 2 * X1 := by norm_num [Rour, X1]
  nlinarith
 ·
  have h1 : zt (P iF) (P iM) ≤ zac P iF iM := zaj P hFM.le
  have h23 : zt (P iM) D0 + zt D0 (P iT) ≤ zac P iM iT :=
   zeg P k D0 hD_split hc3a hc3b
  have h4 : zt (P iT) (P iB) ≤ zac P iT iB := zaj P hTleB
  have htot : zt (P iF) (P iM) + zt (P iM) D0 + zt D0 (P iT) + zt (P iT) (P iB) ≤
    zp P := by
   have ha1 := zax P hFM.le hMT.le
   have ha2 := zax P (hFM.le.trans hMT.le) hTleB
   linarith [zca P iF iB]
  have hq0 : dot2 (sub2 (P iM) (P iF)) (X1, P1) ≤ zt (P iF) (P iM) :=
   zq (by norm_num [ze, X1, P1])
  have hq1 : dot2 (sub2 D0 (P iM)) (X1, 2 * b0 * X1 - P1) ≤ zt (P iM) D0 :=
   zq (by norm_num [ze, X1, P1, b0])
  have hq2 : dot2 (sub2 (P iT) D0) (-X1, -P1) ≤ zt D0 (P iT) :=
   zq (by norm_num [ze, X1, P1])
  have hq3 : dot2 (sub2 (P iB) (P iT)) (-2 * X1, Q1) ≤ zt (P iT) (P iB) :=
   zq (by norm_num [ze, X1, Q1])
  have hexp : dot2 (sub2 (P iM) (P iF)) (X1, P1) +
    dot2 (sub2 D0 (P iM)) (X1, 2 * b0 * X1 - P1) +
    dot2 (sub2 (P iT) D0) (-X1, -P1) +
    dot2 (sub2 (P iB) (P iT)) (-2 * X1, Q1) =
    2 * X1 + X1 * ((P iT).1 - (P iF).1) + 2 * (P1 - b0 * X1) * (h - (P iB).2) := by
   have hQid : Q1 - 2 * A0 * X1 = -2 * (P1 - b0 * X1) := by norm_num [Q1, A0, X1, P1, b0]
   dsimp [dot2, sub2]; rw [hFy, hTy, hMy, hBx, hD0x]; linear_combination (P iB).2 * hQid
  have hX_pos : 0 < X1 := by norm_num [X1]
  have hPb_pos : 0 < P1 - b0 * X1 := by norm_num [P1, b0, X1]
  have h2X_gt : Rour < 2 * X1 := by norm_num [Rour, X1]
  nlinarith
 ·
  have hFM_len : h ≤ zac P iF iM := by
   have hq : dot2 (sub2 (P iM) (P iF)) (0, 1) ≤ zt (P iF) (P iM) :=
    zq (by norm_num [ze])
   have hle := zaj P hFM.le
   dsimp [dot2, sub2] at hq; rw [hFy, hMy] at hq; linarith
  have hMT_len : h ≤ zac P iM iT := by
   have hq : dot2 (sub2 (P iT) (P iM)) (0, -1) ≤ zt (P iM) (P iT) :=
    zq (by norm_num [ze])
   have hle := zaj P hMT.le
   dsimp [dot2, sub2] at hq; rw [hTy, hMy] at hq; linarith
  have htail : zt (P iB) D0 ≤ zac P iT (Fin.last n) := by
   by_cases hBk : iB ≤ k.castSucc
   ·
    have h1 := zaj P hBk
    have h2 := zbc (P iB) (P k.castSucc) D0
    have ha1 := zax P hTleB hBk
    have ha2 := zax P (hTleB.trans hBk) (Fin.castSucc_le_succ k)
    have ha3 := zax P ((hTleB.trans hBk).trans (Fin.castSucc_le_succ k)) (Fin.le_last _)
    have hk_eq := zdk P k
    have hnn1 := zc5 P iT iB
    have hnn2 := zc5 P k.succ (Fin.last n)
    have hnn3 : 0 ≤ zt D0 (P k.succ) := Real.sqrt_nonneg _
    linarith
   ·
    have hkB : k.succ ≤ iB := by
     simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at *; omega
    have h1 := zaj P hkB
    have h2 : zt (P iB) D0 = zt D0 (P iB) := by
     unfold zt zn ze; congr 1; ring
    have h3 := zbc D0 (P k.succ) (P iB)
    have ha1 := zax P hc4 (Fin.castSucc_le_succ k)
    have ha2 := zax P (hc4.trans (Fin.castSucc_le_succ k)) hkB
    have ha3 := zax P ((hc4.trans (Fin.castSucc_le_succ k)).trans hkB) (Fin.le_last _)
    have hk_eq := zdk P k
    have hnn1 := zc5 P iT k.castSucc
    have hnn2 := zc5 P iB (Fin.last n)
    have hnn3 : 0 ≤ zt (P k.castSucc) D0 := Real.sqrt_nonneg _
    linarith
  have hBD : 1 - h / rho0 ≤ zt (P iB) D0 := by
   have hq : dot2 (sub2 D0 (P iB)) (1, 0) ≤ zt (P iB) D0 :=
    zq (by norm_num [ze])
   dsimp [dot2, sub2] at hq
   rw [hD0x, hBx] at hq
   have hAb : A0 + b0 = 1 / rho0 := by norm_num [A0, b0, rho0]
   have hA_pos : 0 < A0 := by norm_num [A0]
   have hb_pos : 0 < b0 := by norm_num [b0]
   have hstep : 1 - b0 * D0.2 - A0 * (P iB).2 ≥ 1 - (A0 + b0) * h := by nlinarith
   rw [hAb, one_div_mul_eq_div] at hstep
   linarith
  have hsum : zac P iF iM + zac P iM iT + zac P iT (Fin.last n) ≤ zp P := by
   have ha1 := zax P hFM.le hMT.le
   have ha2 := zax P (hFM.le.trans hMT.le) (Fin.le_last _)
   linarith [zca P iF (Fin.last n)]
  have hLge : 1 - (1 / rho0 - 2) * h ≤ zp P := by
   have : 2 * h + (1 - h / rho0) = 1 - (1 / rho0 - 2) * h := by ring
   linarith
  have hpos_c : 0 < 1 / rho0 - 2 := by norm_num [rho0]
  have hfinal : Rour < 1 - (1 / rho0 - 2) * ((5 / 12 : ℝ) * Rour) := by
   norm_num [Rour, rho0]
  nlinarith
def zau (x : ZRad) : ℝ := ((x.1 : ℝ) + (x.2 : ℝ) * sqS) / (D12 : ℝ)
def zd1 (x : ZRad) : ℝ := ((x.1 : ℝ) + (x.2 : ℝ) * sqS) / ((D12 : ℝ) ^ 2)
def z9 (u : zf6) : V2 := (zau u.1, zau u.2)
def zz (j : Fin 12) : V2 := z9 (zag j)
lemma zhc : (0 : ℝ) < (D12 : ℝ) := by norm_num [D12]
lemma zg0 (x y : ZRad) : zau (zgn x y) = zau x + zau y := by
 unfold zau zgn; push_cast; ring
lemma zgz (x y : ZRad) : zd1 (zdq x y) = zau x * zau y := by
 unfold zau zd1 zdq S0Z
 have hsq := zfd
 have hD : (D12 : ℝ) ≠ 0 := ne_of_gt zhc
 push_cast
 field_simp [hD]
 linear_combination -(x.2 : ℝ) * (y.2 : ℝ) * hsq
lemma zhj (u v : zf6) :
  z9 (zf9 u v) = add2 (z9 u) (z9 v) := by
 unfold z9 zf9 add2; rw [zg0, zg0]
lemma zgi (u : zf6) : ze (z9 u) = zd1 (zc2 u) := by
 unfold ze z9 zc2 zd1 zgn
 have hm1 := zgz u.1 u.1
 have hm2 := zgz u.2 u.2
 unfold zd1 at hm1 hm2
 push_cast
 have hadd : (((zdq u.1 u.1).1 : ℝ) + ((zdq u.2 u.2).1 : ℝ) +
   (((zdq u.1 u.1).2 : ℝ) + ((zdq u.2 u.2).2 : ℝ)) * sqS) / (D12 : ℝ) ^ 2 =
   (((zdq u.1 u.1).1 : ℝ) + ((zdq u.1 u.1).2 : ℝ) * sqS) / (D12 : ℝ) ^ 2 +
   (((zdq u.2 u.2).1 : ℝ) + ((zdq u.2 u.2).2 : ℝ) * sqS) / (D12 : ℝ) ^ 2 := by ring
 rw [hadd, hm1, hm2]; ring
lemma zgh (x : ZRad) :
  zd1 x ≤ (zc4 x : ℝ) / (1000 * (D12 : ℝ) ^ 2) := by
 unfold zd1 zc4
 have hD2 : (0 : ℝ) < (D12 : ℝ) ^ 2 := sq_pos_of_pos zhc
 rw [div_le_div_iff₀ hD2 (by positivity : (0 : ℝ) < 1000 * (D12 : ℝ) ^ 2)]
 split_ifs with h
 ·
  have h' : (0 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast h
  have hlt := zh3
  have h1 : ((x.1 : ℝ) + (x.2 : ℝ) * sqS) * 1000 ≤ 1000 * (x.1 : ℝ) + 790927 * (x.2 : ℝ) := by nlinarith
  push_cast; nlinarith
 ·
  have h' : (x.2 : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
  have hgt := zew
  have h1 : ((x.1 : ℝ) + (x.2 : ℝ) * sqS) * 1000 ≤ 1000 * (x.1 : ℝ) + 790926 * (x.2 : ℝ) := by nlinarith
  push_cast; nlinarith
lemma zg3 {n : ℕ} (P : Fin (n + 1) → V2) (hEsc : z5 P) :
  Bmass ≤ ∑ j : Fin 12, supp P (zz j) := by
 have hsq := zfd
 have hne := ne_of_gt zbq
 have hDne : (D12 : ℝ) ≠ 0 := ne_of_gt zhc
 have hcs := zad
 have hs0_eq : s0 = 766 * sqS / 625565 := by unfold s0; field_simp [hne]; linarith
 have hc0_eq : c0 = 197 * sqS / 625565 := by unfold c0; field_simp [hne]; linarith
 have hP2 : zas (2 * c0) (s0, c0) = zz 2 := by
  apply Prod.ext <;>
  (change _ = ((_ : ℤ) + (_ : ℤ) * sqS) / (D12 : ℝ); simp only [zag, D12, MuD, S0Z];
   dsimp [zas]; (try rw [hs0_eq]); (try rw [hc0_eq]); push_cast; ring_nf; (try rw [hsq]); try ring)
 have hd1 : n1 (s0, c0) = zz 0 := by
  apply Prod.ext <;>
  (change _ = ((_ : ℤ) + (_ : ℤ) * sqS) / (D12 : ℝ); simp only [zag, D12];
   dsimp [n1]; (try rw [hs0_eq]); (try rw [hc0_eq]); push_cast; ring_nf; (try rw [hsq]); try ring)
 have hZ2 : n2 (s0, c0) = zz 6 := by
  apply Prod.ext <;>
  (change _ = ((_ : ℤ) + (_ : ℤ) * sqS) / (D12 : ℝ); simp only [zag, D12, MuD, S0Z];
   dsimp [n2]; (try rw [hs0_eq]); (try rw [hc0_eq]); push_cast; ring_nf; (try rw [hsq]); try ring)
 have hQ3 : zas (2 * c0) (-s0, c0) = zz 9 := by
  apply Prod.ext <;>
  (change _ = ((_ : ℤ) + (_ : ℤ) * sqS) / (D12 : ℝ); simp only [zag, D12, MuD, S0Z];
   dsimp [zas]; (try rw [hs0_eq]); (try rw [hc0_eq]); push_cast; ring_nf; (try rw [hsq]); try ring)
 have hZ1 : n1 (-s0, c0) = zz 5 := by
  apply Prod.ext <;>
  (change _ = ((_ : ℤ) + (_ : ℤ) * sqS) / (D12 : ℝ); simp only [zag, D12, MuD, S0Z];
   dsimp [n1]; (try rw [hs0_eq]); (try rw [hc0_eq]); push_cast; ring_nf; (try rw [hsq]); try ring)
 have hd2 : n2 (-s0, c0) = zz 11 := by
  apply Prod.ext <;>
  (change _ = ((_ : ℤ) + (_ : ℤ) * sqS) / (D12 : ℝ); simp only [zag, D12];
   dsimp [n2]; (try rw [hs0_eq]); (try rw [hc0_eq]); push_cast; ring_nf; (try rw [hsq]); try ring)
 have hP3 : zas (mu0 * (2 * c0)) (zm, rho0) = zz 3 := by
  apply Prod.ext <;>
  (change _ = ((_ : ℤ) + (_ : ℤ) * sqS) / (D12 : ℝ); simp only [zag, D12, MuN];
   dsimp [zas, mu0, zm, rho0]; rw [hc0_eq]; push_cast; ring)
 have hP1 : zas mu0 (n1 (zm, rho0)) = zz 1 := by
  apply Prod.ext <;>
  (change _ = ((_ : ℤ) + (_ : ℤ) * sqS) / (D12 : ℝ); simp only [zag, D12, MuN, S0Z];
   dsimp [zas, n1, mu0, zm, rho0]; rw [hs0_eq, hc0_eq]; push_cast; ring)
 have hQ1 : zas mu0 (n2 (zm, rho0)) = zz 7 := by
  apply Prod.ext <;>
  (change _ = ((_ : ℤ) + (_ : ℤ) * sqS) / (D12 : ℝ); simp only [zag, D12, MuN, S0Z];
   dsimp [zas, n2, mu0, zm, rho0]; rw [hs0_eq, hc0_eq]; push_cast; ring)
 have hQ2 : zas (mu0 * (2 * c0)) (-zm, rho0) = zz 8 := by
  apply Prod.ext <;>
  (change _ = ((_ : ℤ) + (_ : ℤ) * sqS) / (D12 : ℝ); simp only [zag, D12, MuN];
   dsimp [zas, mu0, zm, rho0]; rw [hc0_eq]; push_cast; ring)
 have hP4 : zas mu0 (n1 (-zm, rho0)) = zz 4 := by
  apply Prod.ext <;>
  (change _ = ((_ : ℤ) + (_ : ℤ) * sqS) / (D12 : ℝ); simp only [zag, D12, MuN, S0Z];
   dsimp [zas, n1, mu0, zm, rho0]; rw [hs0_eq, hc0_eq]; push_cast; ring)
 have hQ4 : zas mu0 (n2 (-zm, rho0)) = zz 10 := by
  apply Prod.ext <;>
  (change _ = ((_ : ℤ) + (_ : ℤ) * sqS) / (D12 : ℝ); simp only [zag, D12, MuN, S0Z];
   dsimp [zas, n2, mu0, zm, rho0]; rw [hs0_eq, hc0_eq]; push_cast; ring)
 have hu1 : ze (s0, c0) = 1 := by unfold ze; linarith
 have he1 := hEsc (s0, c0) hu1
 have hu2 : ze (-s0, c0) = 1 := by unfold ze; linarith
 have he2 := hEsc (-s0, c0) hu2
 have hu3 : ze (zm, rho0) = 1 := by norm_num [ze, zm, rho0]
 have he3 := hEsc (zm, rho0) hu3
 have hu4 : ze (-zm, rho0) = 1 := by norm_num [ze, zm, rho0]
 have he4 := hEsc (-zm, rho0) hu4
 have hsupp_smul : ∀ (r : ℝ) (hr : 0 ≤ r) (v : V2), supp P (zas r v) = r * supp P v := by
  intro r hr v
  apply le_antisymm
  ·
   rw [supp, Finset.sup'_le_iff]
   intro i _; have hi := zo P v i
   dsimp [dot2, zas] at *; nlinarith
  ·
   obtain ⟨i, hi⟩ := zb4 P v
   have h2 := zo P (zas r v) i
   dsimp [dot2, zas] at *; nlinarith
 have hmu_nn : 0 ≤ mu0 := by norm_num [mu0]
 have h2c_nn : 0 ≤ 2 * c0 := by linarith [zdw]
 have h1s : rho0 ≤ supp P (zz 2) + supp P (zz 0) + supp P (zz 6) := by
  rw [← hP2, ← hd1, ← hZ2, hsupp_smul (2 * c0) h2c_nn]; exact he1
 have h2s : rho0 ≤ supp P (zz 9) + supp P (zz 5) + supp P (zz 11) := by
  rw [← hQ3, ← hZ1, ← hd2, hsupp_smul (2 * c0) h2c_nn]; exact he2
 have h3s : mu0 * rho0 ≤ supp P (zz 3) + supp P (zz 1) + supp P (zz 7) := by
  rw [← hP3, ← hP1, ← hQ1, hsupp_smul _ (mul_nonneg hmu_nn h2c_nn),
    hsupp_smul _ hmu_nn, hsupp_smul _ hmu_nn]
  nlinarith
 have h4s : mu0 * rho0 ≤ supp P (zz 8) + supp P (zz 4) + supp P (zz 10) := by
  rw [← hQ2, ← hP4, ← hQ4, hsupp_smul _ (mul_nonneg hmu_nn h2c_nn),
    hsupp_smul _ hmu_nn, hsupp_smul _ hmu_nn]
  nlinarith
 have hBm : Bmass = rho0 + rho0 + mu0 * rho0 + mu0 * rho0 := by norm_num [Bmass, mu0, rho0]
 have hsum12_gen : ∀ f : Fin 12 → ℝ, ∑ j : Fin 12, f j =
   (f 2 + f 0 + f 6) + (f 9 + f 5 + f 11) + (f 3 + f 1 + f 7) + (f 8 + f 4 + f 10) := by
  intro f; simp [Fin.sum_univ_succ]; ring
 rw [hBm, hsum12_gen (fun j => supp P (zz j))]
 exact add_le_add (add_le_add (add_le_add h1s h2s) h3s) h4s
private lemma zfu (init : zf6) (L : List (Fin 12)) :
  z9 (L.foldl (fun acc j => zf9 acc (zag j)) init) =
   add2 (z9 init) ((L.map (fun j => (zz j).1)).sum, (L.map (fun j => (zz j).2)).sum) := by
 induction L generalizing init with
 | nil => apply Prod.ext <;> simp [add2]
 | cons a t ih =>
  simp only [List.foldl_cons, List.map_cons, List.sum_cons]
  rw [ih, zhj]
  apply Prod.ext <;> dsimp [add2, zz] <;> ring
lemma ze5 (L : List (Fin 12)) :
  z9 (zcn L) =
   ((L.map (fun j => (zz j).1)).sum, (L.map (fun j => (zz j).2)).sum) := by
 unfold zcn
 rw [zfu]
 apply Prod.ext <;> dsimp [add2, z9, zau] <;> simp
lemma zh9 : (∑ j : Fin 12, (zz j).1 = 0) ∧ (∑ j : Fin 12, (zz j).2 = 0) := by
 have hb := zhf
 unfold zhz at hb
 rw [beq_iff_eq] at hb
 have hev := congrArg z9 hb
 rw [ze5] at hev
 have hsum_fin : ∀ f : Fin 12 → ℝ, ((List.finRange 12).map f).sum = ∑ j : Fin 12, f j := by
  intro f
  have hnd : (List.finRange 12).Nodup := List.nodup_finRange 12
  have hto : (List.finRange 12).toFinset = Finset.univ := by ext j; simp
  rw [← hto, List.sum_toFinset f hnd]
 rw [hsum_fin (fun j => (zz j).1), hsum_fin (fun j => (zz j).2)] at hev
 have h0 : z9 ((0, 0), (0, 0)) = (0, 0) := by
  apply Prod.ext <;> dsimp [z9, zau] <;> norm_num
 rw [h0] at hev
 exact ⟨congrArg Prod.fst hev, congrArg Prod.snd hev⟩
private lemma zc0 {l r : ℕ} (hok : zdo l r = true) :
  ze (∑ j ∈ Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r), (zz j).1,
       ∑ j ∈ Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r), (zz j).2) ≤ Rhat ^ 2 := by
 let L := (List.finRange 12).filter (fun k => l ≤ k.1 && k.1 ≤ r)
 have hnd : L.Nodup := (List.nodup_finRange 12).filter _
 have hset : Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r) = L.toFinset := by
  ext k; simp [L]
 have heq : (∑ j ∈ Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r), (zz j).1,
       ∑ j ∈ Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r), (zz j).2) =
   z9 (zcn L) := by
  rw [hset, ze5]
  apply Prod.ext
  · dsimp only; exact List.sum_toFinset (fun j => (zz j).1) hnd
  · dsimp only; exact List.sum_toFinset (fun j => (zz j).2) hnd
 rw [heq, zgi]
 unfold zdo at hok
 simp only [decide_eq_true_eq] at hok
 have hlt_r : (zc4 (zc2 (zcn L)) : ℝ) * (25000 * 25000) <
   1000 * 27131 * 27131 * (D12 : ℝ) * (D12 : ℝ) := by exact_mod_cast hok
 have hup := zgh (zc2 (zcn L))
 have hD2 : (0 : ℝ) < (D12 : ℝ) ^ 2 := sq_pos_of_pos zhc
 have hfrac : (zc4 (zc2 (zcn L)) : ℝ) / (1000 * (D12 : ℝ) ^ 2) < Rhat ^ 2 := by
  rw [div_lt_iff₀ (by positivity)]
  unfold Rhat; nlinarith
 linarith
private lemma zee {n : ℕ} (ι : Fin 12 → Fin (n + 1))
  (h3 : zu ι)
  (h05 : ι 0 ≤ ι 5) (h611 : ι 6 ≤ ι 11) (h011 : ι 0 < ι 11)
  (hStrict : (ι 0 < ι 6 ∧ ι 5 < ι 11) ∨ (∀ i j : Fin 12, i ≤ j → ι i ≤ ι j))
  (t : Fin (n + 1)) :
  let S := Finset.univ.filter (fun k : Fin 12 => t ≤ ι k)
  S = ∅ ∨ S = Finset.univ ∨
  (∃ l r : ℕ, 1 ≤ l ∧ l ≤ r ∧ r ≤ 4 ∧
   Sᶜ = Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r)) ∨
  (∃ l : ℕ, 1 ≤ l ∧ l ≤ 11 ∧
   S = Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ 11)) ∨
  (∃ l r : ℕ, 7 ≤ l ∧ l ≤ r ∧ r ≤ 10 ∧
   S = Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r)) := by
 intro S
 by_cases hE : S = ∅
 · exact Or.inl hE
 by_cases hU : S = Finset.univ
 · exact Or.inr (Or.inl hU)
 right; right
 rcases hStrict with ⟨h06, h511⟩ | hmono
 ·
  obtain ⟨a, b, hab, hp1, hp2, hp3⟩ := h3
  have ha6 : a.1 < 6 := by
   by_contra hge; push Not at hge
   have := hp1 0 6 (by decide) (by show (6 : Fin 12).1 ≤ a.1; exact hge)
   exact not_lt_of_ge this h06
  have h5b : 5 < b.1 := by
   by_contra hle; push Not at hle
   have := hp3 5 11 (by show b.1 ≤ (5 : Fin 12).1; exact hle) (by decide)
   exact not_lt_of_ge this h511
  by_cases h0 : t ≤ ι 0
  ·
   left
   have hge5 : ∀ k : Fin 12, 5 ≤ k.1 → t ≤ ι k := by
    intro k hk
    by_cases hk5 : k.1 = 5
    · have : k = 5 := Fin.ext hk5; rw [this]; exact h0.trans h05
    ·
     by_cases hkb : k ≤ b
     · exact h0.trans (h06.le.trans (hp2 6 k (by show a.1 ≤ 6; omega) (by show 6 ≤ k.1; omega) hkb))
     · exact h0.trans (h011.le.trans (hp3 k 11 (le_of_not_ge hkb) (Fin.le_last k)))
   have hSc_ne : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; exact hU (by rw [← compl_compl S, h]; simp)
   have hSc_sub : ∀ k ∈ Sᶜ, 1 ≤ k.1 ∧ k.1 ≤ 4 := by
    intro k hk
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le, S] at hk
    have hne0 : k.1 ≠ 0 := by intro he; have hk0 : k = 0 := Fin.ext he; rw [hk0] at hk; exact not_le_of_gt hk h0
    have hlt5 : k.1 < 5 := by by_contra hge; push Not at hge; exact not_le_of_gt hk (hge5 k hge)
    omega
   let l := (Sᶜ.min' hSc_ne).1
   let r := (Sᶜ.max' hSc_ne).1
   have hl_mem := Finset.min'_mem Sᶜ hSc_ne
   have hr_mem := Finset.max'_mem Sᶜ hSc_ne
   refine ⟨l, r, (hSc_sub _ hl_mem).1, Finset.min'_le _ _ hr_mem, (hSc_sub _ hr_mem).2, ?_⟩
   ext k
   simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le, S]
   constructor
   ·
    intro hk
    have hkSc : k ∈ Sᶜ := by simp [S, hk]
    exact ⟨Finset.min'_le _ _ hkSc, Finset.le_max' _ _ hkSc⟩
   ·
    intro ⟨hkl, hkr⟩
    have hl_lt : ι (Sᶜ.min' hSc_ne) < t := by simpa [S] using hl_mem
    have hr_lt : ι (Sᶜ.max' hSc_ne) < t := by simpa [S] using hr_mem
    by_cases hka : k ≤ a
    · exact (hp1 (Sᶜ.min' hSc_ne) k hkl hka).trans_lt hl_lt
    ·
     have hak : a ≤ k := le_of_not_ge hka
     have hrb : Sᶜ.max' hSc_ne ≤ b := by show r ≤ b.1; have := (hSc_sub _ hr_mem).2; omega
     exact (hp2 k (Sᶜ.max' hSc_ne) hak hkr hrb).trans_lt hr_lt
  ·
   push Not at h0
   by_cases h11 : t ≤ ι 11
   ·
    right; left
    have hSne : S.Nonempty := ⟨11, by simp [S, h11]⟩
    let l := (S.min' hSne).1
    have hl_mem := Finset.min'_mem S hSne
    have hl_ge : t ≤ ι (S.min' hSne) := (Finset.mem_filter.mp hl_mem).2
    have hl1 : 1 ≤ l := by
     by_contra hlt; have h0eq : S.min' hSne = 0 := Fin.ext (by omega)
     rw [h0eq] at hl_ge; exact not_le_of_gt h0 hl_ge
    refine ⟨l, hl1, Nat.le_of_lt_succ (S.min' hSne).2, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · intro hk; exact ⟨Finset.min'_le S k (by simp [S, hk]), Nat.le_of_lt_succ k.2⟩
    ·
     intro ⟨hkl, _⟩
     by_cases hkb : k ≤ b
     ·
      have hal : a ≤ S.min' hSne := by
       by_contra hlt; push Not at hlt
       exact not_le_of_gt h0 (hl_ge.trans (hp1 0 (S.min' hSne) (Fin.zero_le _) hlt.le))
      exact hl_ge.trans (hp2 (S.min' hSne) k hal hkl hkb)
     · exact h11.trans (hp3 k 11 (le_of_not_ge hkb) (Fin.le_last k))
   ·
    right; right
    push Not at h11
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
    have hS_sub : ∀ k ∈ S, 7 ≤ k.1 ∧ k.1 ≤ 10 := by
     intro k hk
     have htk : t ≤ ι k := (Finset.mem_filter.mp hk).2
     have hne11 : k.1 ≠ 11 := by
      intro he; have hk11 : k = 11 := Fin.ext he; rw [hk11] at htk; exact not_le_of_gt h11 htk
     have hge7 : 7 ≤ k.1 := by
      by_contra hlt; push Not at hlt
      by_cases hk6 : k.1 = 6
      · have : k = 6 := Fin.ext hk6; rw [this] at htk; exact not_le_of_gt h11 (htk.trans h611)
      ·
       by_cases hka : k ≤ a
       · exact not_le_of_gt h0 (htk.trans (hp1 0 k (Fin.zero_le _) hka))
       ·
        have hak : a ≤ k := le_of_not_ge hka
        have hk5 : k ≤ 5 := by show k.1 ≤ 5; omega
        have h5b' : (5 : Fin 12) ≤ b := by show 5 ≤ b.1; omega
        exact not_le_of_gt (lt_of_le_of_lt (hp2 k 5 hak hk5 h5b') (h511.trans h11)) htk
     omega
    let l := (S.min' hSne).1
    let r := (S.max' hSne).1
    have hl_mem := Finset.min'_mem S hSne
    have hr_mem := Finset.max'_mem S hSne
    refine ⟨l, r, (hS_sub _ hl_mem).1, Finset.min'_le _ _ hr_mem, (hS_sub _ hr_mem).2, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · intro hk; exact ⟨Finset.min'_le S k (by simp [S, hk]), Finset.le_max' S k (by simp [S, hk])⟩
    ·
     intro ⟨hkl, hkr⟩
     have hl_ge : t ≤ ι (S.min' hSne) := (Finset.mem_filter.mp hl_mem).2
     have hr_ge : t ≤ ι (S.max' hSne) := (Finset.mem_filter.mp hr_mem).2
     by_cases hkb : k ≤ b
     ·
      have hal : a ≤ S.min' hSne := by show a.1 ≤ l; have := (hS_sub _ hl_mem).1; omega
      exact hl_ge.trans (hp2 (S.min' hSne) k hal hkl hkb)
     · exact hr_ge.trans (hp3 k (S.max' hSne) (le_of_not_ge hkb) hkr)
 ·
  right; left
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
  let l := (S.min' hSne).1
  have hl_mem := Finset.min'_mem S hSne
  have hl_ge : t ≤ ι (S.min' hSne) := (Finset.mem_filter.mp hl_mem).2
  have hl1 : 1 ≤ l := by
   by_contra hlt
   have h0eq : S.min' hSne = 0 := Fin.ext (by omega)
   rw [h0eq] at hl_ge
   apply hU; ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
   exact hl_ge.trans (hmono 0 k (Fin.zero_le k))
  refine ⟨l, hl1, Nat.le_of_lt_succ (S.min' hSne).2, ?_⟩
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
  constructor
  · intro hk; exact ⟨Finset.min'_le S k (by simp [S, hk]), Nat.le_of_lt_succ k.2⟩
  · intro ⟨hkl, _⟩; exact hl_ge.trans (hmono (S.min' hSne) k hkl)
theorem ze9 {n : ℕ} (P : Fin (n + 1) → V2) (hEsc : z5 P)
  (ι : Fin 12 → Fin (n + 1))
  (hatt : ∀ j : Fin 12, dot2 (P (ι j)) (zz j.rev) = supp P (zz j.rev))
  (h3 : zu ι)
  (h05 : ι 0 ≤ ι 5) (h611 : ι 6 ≤ ι 11) (h011 : ι 0 < ι 11)
  (hStrict : (ι 0 < ι 6 ∧ ι 5 < ι 11) ∨ (∀ i j : Fin 12, i ≤ j → ι i ≤ ι j)) :
  DR ≤ zp P := by
 have hall := zg9
 unfold zh0 at hall
 simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hall
 rcases hall with ⟨⟨h14, h710⟩, h0r⟩
 let v : Fin 12 → V2 := fun j => zz j.rev
 have hv_bal : (∑ j : Fin 12, (v j).1 = 0) ∧ (∑ j : Fin 12, (v j).2 = 0) := by
  have h1 := Equiv.sum_comp Fin.revPerm (fun j : Fin 12 => (zz j).1)
  have h2 := Equiv.sum_comp Fin.revPerm (fun j : Fin 12 => (zz j).2)
  exact ⟨h1.trans zh9.1, h2.trans zh9.2⟩
 have hLed := zch P v ι Rhat (by norm_num [Rhat]) hv_bal.1 hv_bal.2 (by
  intro t
  set S := Finset.univ.filter (fun k : Fin 12 => t.succ ≤ ι k)
  have hrev_sum : ∀ (A : Finset (Fin 12)),
    (∑ j ∈ A, (v j).1, ∑ j ∈ A, (v j).2) =
    (∑ j ∈ A.image Fin.rev, (zz j).1, ∑ j ∈ A.image Fin.rev, (zz j).2) := by
   intro A
   apply Prod.ext
   ·
    exact (Finset.sum_image (f := fun j : Fin 12 => (zz j).1)
     (fun x _ y _ hxy => Fin.rev_injective hxy)).symm
   ·
    exact (Finset.sum_image (f := fun j : Fin 12 => (zz j).2)
     (fun x _ y _ hxy => Fin.rev_injective hxy)).symm
  have hcompl_norm : ∀ (A : Finset (Fin 12)),
    ze (∑ j ∈ A, (v j).1, ∑ j ∈ A, (v j).2) =
    ze (∑ j ∈ Aᶜ, (v j).1, ∑ j ∈ Aᶜ, (v j).2) := by
   intro A
   have h1 : ∑ j ∈ A, (v j).1 + ∑ j ∈ Aᶜ, (v j).1 = 0 := by
    rw [Finset.sum_add_sum_compl]; exact hv_bal.1
   have h2 : ∑ j ∈ A, (v j).2 + ∑ j ∈ Aᶜ, (v j).2 = 0 := by
    rw [Finset.sum_add_sum_compl]; exact hv_bal.2
   unfold ze
   have e1 : ∑ j ∈ A, (v j).1 = -(∑ j ∈ Aᶜ, (v j).1) := by linarith
   have e2 : ∑ j ∈ A, (v j).2 = -(∑ j ∈ Aᶜ, (v j).2) := by linarith
   rw [e1, e2]; ring
  have hcases := zee ι h3 h05 h611 h011 hStrict t.succ
  dsimp only at hcases
  change ze (∑ j ∈ S, (v j).1, ∑ j ∈ S, (v j).2) ≤ Rhat ^ 2
  rcases hcases with
   hE | hU | ⟨l, r, hl1, hlr, hr4, hSc⟩ | ⟨l, hl1, hl11, hS⟩ | ⟨l, r, hl7, hlr, hr10, hS⟩
  · rw [show S = ∅ from hE]; simp [ze, Rhat]; norm_num
  · rw [show S = Finset.univ from hU, hv_bal.1, hv_bal.2]; simp [ze, Rhat]; norm_num
  ·
   rw [hcompl_norm S, show Sᶜ = Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r) from hSc, hrev_sum]
   have himg : (Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r)).image Fin.rev =
     Finset.univ.filter (fun k : Fin 12 => 11 - r ≤ k.1 ∧ k.1 ≤ 11 - l) := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; simp [Fin.rev]; omega
    · intro ⟨h1, h2⟩; refine ⟨k.rev, ?_, Fin.rev_rev k⟩; simp [Fin.rev]; omega
   rw [himg]
   have hok := h710 (11 - r - 7) (by omega) ((11 - l) - (11 - r)) (by omega)
   have h1 : 7 + (11 - r - 7) = 11 - r := by omega
   have h2 : (11 - r) + (11 - l - (11 - r)) = 11 - l := by omega
   rw [h1, h2] at hok
   exact zc0 hok
  ·
   rw [show S = Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ 11) from hS, hrev_sum]
   have himg : (Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ 11)).image Fin.rev =
     Finset.univ.filter (fun k : Fin 12 => 0 ≤ k.1 ∧ k.1 ≤ 11 - l) := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; simp [Fin.rev]; omega
    · intro ⟨h1, h2⟩; refine ⟨k.rev, ?_, Fin.rev_rev k⟩; simp [Fin.rev]; omega
   rw [himg]
   exact zc0 (h0r (11 - l) (by omega))
  ·
   rw [show S = Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r) from hS, hrev_sum]
   have himg : (Finset.univ.filter (fun k : Fin 12 => l ≤ k.1 ∧ k.1 ≤ r)).image Fin.rev =
     Finset.univ.filter (fun k : Fin 12 => 11 - r ≤ k.1 ∧ k.1 ≤ 11 - l) := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; simp [Fin.rev]; omega
    · intro ⟨h1, h2⟩; refine ⟨k.rev, ?_, Fin.rev_rev k⟩; simp [Fin.rev]; omega
   rw [himg]
   have hok := h14 (11 - r - 1) (by omega) ((11 - l) - (11 - r)) (by omega)
   have h1 : 1 + (11 - r - 1) = 11 - r := by omega
   have h2 : (11 - r) + (11 - l - (11 - r)) = 11 - l := by omega
   rw [h1, h2] at hok
   exact zc0 hok)
 have hsum_eq : ∑ j : Fin 12, dot2 (P (ι j)) (v j) = ∑ j : Fin 12, supp P (zz j) := by
  calc ∑ j : Fin 12, dot2 (P (ι j)) (v j)
    = ∑ j : Fin 12, supp P (zz j.rev) := Finset.sum_congr rfl fun j _ => hatt j
   _ = ∑ j : Fin 12, supp P (zz j) := Equiv.sum_comp Fin.revPerm (fun j => supp P (zz j))
 rw [hsum_eq] at hLed
 have hBm := zg3 P hEsc
 have hDR : DR * Rhat = Bmass := by norm_num [DR, Rhat, Bmass]
 have hRh : 0 < Rhat := by norm_num [Rhat]
 nlinarith
def InIv (x : ℝ) (iv : Iv) (d : ℝ) : Prop :=
 (iv.1 : ℝ) ≤ x * d ∧ x * d ≤ (iv.2 : ℝ)
def zek (v : V2) (b : Box) (d : ℝ) : Prop :=
 InIv v.1 b.1 d ∧ InIv v.2 b.2 d
lemma zbr (a b : ℤ) (hb : 0 < b) :
  ((zcy a b : ℤ) : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
 unfold zcy
 have h : b * (a / b) ≤ a := by
  have h1 := Int.emod_nonneg a (ne_of_gt hb)
  have h2 := Int.mul_ediv_add_emod a b
  omega
 have hr : (b : ℝ) * ((a / b : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
 linarith
lemma zb3 (a b : ℤ) (hb : 0 < b) :
  (a : ℝ) ≤ ((zdr a b : ℤ) : ℝ) * (b : ℝ) := by
 unfold zdr
 have h : b * ((-a) / b) ≤ -a := by
  have h1 := Int.emod_nonneg (-a) (ne_of_gt hb)
  have h2 := Int.mul_ediv_add_emod (-a) b
  omega
 have hr : (b : ℝ) * (((-a) / b : ℤ) : ℝ) ≤ -(a : ℝ) := by exact_mod_cast h
 push_cast; linarith
lemma zd2 {x y d : ℝ} {a b : Iv} (hx : InIv x a d) (hy : InIv y b d) :
  InIv (x + y) (zh8 a b) d := by
 unfold InIv zh8 at *; push_cast; constructor <;> linarith
lemma zfi {u v : V2} {d : ℝ} {a b : Box} (hu : zek u a d) (hv : zek v b d) :
  zek (u.1 + v.1, u.2 + v.2) (zeo a b) d :=
 ⟨zd2 hu.1 hv.1, zd2 hu.2 hv.2⟩
lemma zgg (d : ℝ) : zek (0, 0) ((0, 0), (0, 0)) d := by
 constructor <;> (unfold InIv; simp)
lemma zex {x d : ℝ} (c : ℤ) {a : Iv} (hx : InIv x a d) :
  InIv ((c : ℝ) * x) (zfe c a) d := by
 unfold InIv zfe at *
 split_ifs with h
 ·
  have hc : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast h
  push_cast; constructor <;> nlinarith
 ·
  have hc : (c : ℝ) ≤ 0 := by
   have : c < 0 := by omega
   exact_mod_cast le_of_lt this
  push_cast; constructor <;> nlinarith
lemma zij {x y d1 d2 : ℝ} {a b : Iv} (hx : InIv x a d1) (hy : InIv y b d2) :
  InIv (x * y) (ivMul a b) (d1 * d2) := by
 unfold InIv ivMul at *
 set X := x * d1
 set Y := y * d2
 have hXY : x * y * (d1 * d2) = X * Y := by ring
 rw [hXY]
 push_cast
 have hlo : ∀ (p q : ℝ), (a.1 : ℝ) ≤ p → p ≤ (a.2 : ℝ) → (b.1 : ℝ) ≤ q → q ≤ (b.2 : ℝ) →
   min (min ((a.1 : ℝ) * (b.1 : ℝ)) ((a.1 : ℝ) * (b.2 : ℝ)))
     (min ((a.2 : ℝ) * (b.1 : ℝ)) ((a.2 : ℝ) * (b.2 : ℝ))) ≤ p * q ∧
   p * q ≤
   max (max ((a.1 : ℝ) * (b.1 : ℝ)) ((a.1 : ℝ) * (b.2 : ℝ)))
     (max ((a.2 : ℝ) * (b.1 : ℝ)) ((a.2 : ℝ) * (b.2 : ℝ))) := by
  intro p q hp1 hp2 hq1 hq2
  have hstep1 : min ((a.1 : ℝ) * q) ((a.2 : ℝ) * q) ≤ p * q ∧
    p * q ≤ max ((a.1 : ℝ) * q) ((a.2 : ℝ) * q) := by
   rcases le_or_gt 0 q with hq | hq
   · exact ⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
   · exact ⟨le_trans (min_le_right _ _) (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
  have hstep2 : ∀ (r : ℝ), min (r * (b.1 : ℝ)) (r * (b.2 : ℝ)) ≤ r * q ∧
    r * q ≤ max (r * (b.1 : ℝ)) (r * (b.2 : ℝ)) := by
   intro r
   rcases le_or_gt 0 r with hr | hr
   · exact ⟨le_trans (min_le_left _ _) (by nlinarith), le_trans (by nlinarith) (le_max_right _ _)⟩
   · exact ⟨le_trans (min_le_right _ _) (by nlinarith), le_trans (by nlinarith) (le_max_left _ _)⟩
  have ha1 := hstep2 (a.1 : ℝ)
  have ha2 := hstep2 (a.2 : ℝ)
  constructor
  · exact le_trans (min_le_min ha1.1 ha2.1) hstep1.1
  · exact le_trans hstep1.2 (max_le_max ha1.2 ha2.2)
 exact hlo X Y hx.1 hx.2 hy.1 hy.2
lemma zg2 {x d : ℝ} {a : Iv} (hx : InIv x a d) :
  (x * d) ^ 2 ≤ (zim a : ℝ) := by
 unfold InIv zim at *
 push_cast
 rcases le_or_gt 0 (x * d) with h | h
 · exact le_trans (by nlinarith) (le_max_right _ _)
 · exact le_trans (by nlinarith) (le_max_left _ _)
lemma zet {v : V2} {b : Box} (hv : zek v b (zbk : ℝ))
  (hlt : zb1 b < zfy) : ze v ≤ 1 := by
 have h1 := zg2 hv.1
 have h2 := zg2 hv.2
 have hsum : (v.1 * (zbk : ℝ)) ^ 2 + (v.2 * (zbk : ℝ)) ^ 2 ≤ (zb1 b : ℝ) := by
  unfold zb1; push_cast; linarith
 have hltR : (zb1 b : ℝ) < (zfy : ℝ) := by exact_mod_cast hlt
 have hK2 : (zfy : ℝ) = (zbk : ℝ) ^ 2 := by unfold zfy; push_cast; ring
 have hKpos : (0 : ℝ) < (zbk : ℝ) ^ 2 := by norm_num [zbk]
 unfold ze
 nlinarith
lemma zh4 : InIv (1 / sqS) (zin, zio) (zgb : ℝ) := by
 unfold InIv zin zio zgb
 have hpos := zbq
 have hsq := zfd
 have hlo : (126433971 : ℝ) * sqS ≤ 100000000000 := by
  have h : (126433971 * sqS) ^ 2 ≤ (100000000000 : ℝ) ^ 2 := by
   rw [mul_pow, hsq]; norm_num
  nlinarith
 have hhi : (100000000000 : ℝ) ≤ 126433972 * sqS := by
  have h : (100000000000 : ℝ) ^ 2 ≤ (126433972 * sqS) ^ 2 := by
   rw [mul_pow, hsq]; norm_num
  nlinarith
 push_cast
 constructor
 · rw [one_div_mul_eq_div, le_div_iff₀ hpos]; linarith
 · rw [one_div_mul_eq_div, div_le_iff₀ hpos]; linarith
lemma zfh {A B : ℤ} {t : ℝ}
  (hAB : -TMAX ≤ A ∧ A ≤ B ∧ B ≤ TMAX)
  (ht : (A : ℝ) / (QT : ℝ) ≤ t ∧ t ≤ (B : ℝ) / (QT : ℝ)) :
  InIv ((1 - t ^ 2) / (1 + t ^ 2)) (zhb A B).1 (zby : ℝ) ∧
  InIv (2 * t / (1 + t ^ 2)) (zhb A B).2 (zby : ℝ) := by
 have hQTpos : (0 : ℝ) < (QT : ℝ) := by norm_num [QT]
 have hMpos : (0 : ℝ) < (zby : ℝ) := by norm_num [zby]
 have hTltQ : (TMAX : ℝ) < (QT : ℝ) := by norm_num [TMAX, QT]
 have hAR : -(TMAX : ℝ) ≤ (A : ℝ) := by exact_mod_cast hAB.1
 have hBR : (B : ℝ) ≤ (TMAX : ℝ) := by exact_mod_cast hAB.2.2
 have hABr : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB.2.1
 set a : ℝ := (A : ℝ) / (QT : ℝ)
 set b : ℝ := (B : ℝ) / (QT : ℝ)
 have ha_abs : |a| < 1 := by
  rw [abs_lt]; constructor
  · dsimp [a]; rw [lt_div_iff₀ hQTpos]; linarith
  · dsimp [a]; rw [div_lt_iff₀ hQTpos]; linarith
 have hb_abs : |b| < 1 := by
  rw [abs_lt]; constructor
  · dsimp [b]; rw [lt_div_iff₀ hQTpos]; linarith
  · dsimp [b]; rw [div_lt_iff₀ hQTpos]; linarith
 have ht_abs : |t| < 1 := by
  rw [abs_lt] at ha_abs hb_abs ⊢; constructor <;> linarith
 have h1t : 0 < 1 + t ^ 2 := by positivity
 have h1a : 0 < 1 + a ^ 2 := by positivity
 have h1b : 0 < 1 + b ^ 2 := by positivity
 have hda : 0 < QT * QT + A * A := by
  have : 0 < QT * QT := by decide
  nlinarith
 have hdb : 0 < QT * QT + B * B := by
  have : 0 < QT * QT := by decide
  nlinarith
 have hdaR : ((QT * QT + A * A : ℤ) : ℝ) = (QT : ℝ) ^ 2 * (1 + a ^ 2) := by
  dsimp [a]; push_cast; field_simp [ne_of_gt hQTpos]
 have hdbR : ((QT * QT + B * B : ℤ) : ℝ) = (QT : ℝ) ^ 2 * (1 + b ^ 2) := by
  dsimp [b]; push_cast; field_simp [ne_of_gt hQTpos]
 have hca_eq : ((1 - a ^ 2) / (1 + a ^ 2)) * (zby : ℝ) =
   (((QT * QT - A * A) * zby : ℤ) : ℝ) / ((QT * QT + A * A : ℤ) : ℝ) := by
  rw [hdaR]; dsimp [a]; push_cast; field_simp [ne_of_gt hQTpos, ne_of_gt h1a]
 have hcb_eq : ((1 - b ^ 2) / (1 + b ^ 2)) * (zby : ℝ) =
   (((QT * QT - B * B) * zby : ℤ) : ℝ) / ((QT * QT + B * B : ℤ) : ℝ) := by
  rw [hdbR]; dsimp [b]; push_cast; field_simp [ne_of_gt hQTpos, ne_of_gt h1b]
 have hsa_eq : (2 * a / (1 + a ^ 2)) * (zby : ℝ) =
   ((2 * A * QT * zby : ℤ) : ℝ) / ((QT * QT + A * A : ℤ) : ℝ) := by
  rw [hdaR]; dsimp [a]; push_cast; field_simp [ne_of_gt hQTpos, ne_of_gt h1a]
 have hsb_eq : (2 * b / (1 + b ^ 2)) * (zby : ℝ) =
   ((2 * B * QT * zby : ℤ) : ℝ) / ((QT * QT + B * B : ℤ) : ℝ) := by
  rw [hdbR]; dsimp [b]; push_cast; field_simp [ne_of_gt hQTpos, ne_of_gt h1b]
 have hda_posR : (0 : ℝ) < ((QT * QT + A * A : ℤ) : ℝ) := by exact_mod_cast hda
 have hdb_posR : (0 : ℝ) < ((QT * QT + B * B : ℤ) : ℝ) := by exact_mod_cast hdb
 have hC_anti : ∀ u v : ℝ, u ^ 2 ≤ v ^ 2 → (1 - v ^ 2) / (1 + v ^ 2) ≤ (1 - u ^ 2) / (1 + u ^ 2) := by
  intro u v huv
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith
 have hS_mono : ∀ u v : ℝ, |u| < 1 → |v| < 1 → u ≤ v →
   2 * u / (1 + u ^ 2) ≤ 2 * v / (1 + v ^ 2) := by
  intro u v hu hv huv
  rw [abs_lt] at hu hv
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1uv : 0 < 1 - u * v := by nlinarith
  nlinarith
 have hca_lo : ((zcy ((QT * QT - A * A) * zby) (QT * QT + A * A) : ℤ) : ℝ) ≤
   ((1 - a ^ 2) / (1 + a ^ 2)) * (zby : ℝ) := by
  rw [hca_eq, le_div_iff₀ hda_posR]
  exact zbr ((QT * QT - A * A) * zby) (QT * QT + A * A) hda
 have hcb_lo : ((zcy ((QT * QT - B * B) * zby) (QT * QT + B * B) : ℤ) : ℝ) ≤
   ((1 - b ^ 2) / (1 + b ^ 2)) * (zby : ℝ) := by
  rw [hcb_eq, le_div_iff₀ hdb_posR]
  exact zbr ((QT * QT - B * B) * zby) (QT * QT + B * B) hdb
 have hca_hi : ((1 - a ^ 2) / (1 + a ^ 2)) * (zby : ℝ) ≤
   ((zdr ((QT * QT - A * A) * zby) (QT * QT + A * A) : ℤ) : ℝ) := by
  rw [hca_eq, div_le_iff₀ hda_posR]
  exact zb3 ((QT * QT - A * A) * zby) (QT * QT + A * A) hda
 have hcb_hi : ((1 - b ^ 2) / (1 + b ^ 2)) * (zby : ℝ) ≤
   ((zdr ((QT * QT - B * B) * zby) (QT * QT + B * B) : ℤ) : ℝ) := by
  rw [hcb_eq, div_le_iff₀ hdb_posR]
  exact zb3 ((QT * QT - B * B) * zby) (QT * QT + B * B) hdb
 have hsa_lo : ((zcy (2 * A * QT * zby) (QT * QT + A * A) : ℤ) : ℝ) ≤
   (2 * a / (1 + a ^ 2)) * (zby : ℝ) := by
  rw [hsa_eq, le_div_iff₀ hda_posR]
  exact zbr (2 * A * QT * zby) (QT * QT + A * A) hda
 have hsb_hi : (2 * b / (1 + b ^ 2)) * (zby : ℝ) ≤
   ((zdr (2 * B * QT * zby) (QT * QT + B * B) : ℤ) : ℝ) := by
  rw [hsb_eq, div_le_iff₀ hdb_posR]
  exact zb3 (2 * B * QT * zby) (QT * QT + B * B) hdb
 constructor
 ·
  unfold InIv zhb; dsimp only
  constructor
  ·
   have ht2 : t ^ 2 ≤ a ^ 2 ∨ t ^ 2 ≤ b ^ 2 := by
    rcases le_or_gt 0 t with h | h
    · right; nlinarith only [h, ht.2]
    · left; nlinarith only [h, ht.1]
   rw [Int.cast_min]
   rcases ht2 with h | h
   · exact le_trans (min_le_left _ _) (le_trans hca_lo (mul_le_mul_of_nonneg_right (hC_anti t a h) hMpos.le))
   · exact le_trans (min_le_right _ _) (le_trans hcb_lo (mul_le_mul_of_nonneg_right (hC_anti t b h) hMpos.le))
  ·
   split_ifs with h0
   ·
    have hle1 : (1 - t ^ 2) / (1 + t ^ 2) ≤ 1 := by rw [div_le_one h1t]; nlinarith only [sq_nonneg t]
    calc ((1 - t ^ 2) / (1 + t ^ 2)) * (zby : ℝ) ≤ 1 * (zby : ℝ) :=
       mul_le_mul_of_nonneg_right hle1 hMpos.le
     _ = (zby : ℝ) := one_mul _
   ·
    have hnot : ¬ (A ≤ 0 ∧ 0 ≤ B) := by
     intro ⟨h1, h2⟩; apply h0; simp [h1, h2]
    have ht2 : a ^ 2 ≤ t ^ 2 ∨ b ^ 2 ≤ t ^ 2 := by
     rcases le_or_gt A 0 with hA | hA
     ·
      have hB : B < 0 := by omega
      have hBR0 : (B : ℝ) < 0 := by exact_mod_cast hB
      have hb0 : b < 0 := div_neg_of_neg_of_pos hBR0 hQTpos
      right; nlinarith only [hb0, ht.2]
     ·
      have hAR0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
      have ha0 : 0 < a := div_pos hAR0 hQTpos
      left; nlinarith only [ha0, ht.1]
    rw [Int.cast_max]
    rcases ht2 with h | h
    · exact le_trans (le_trans (mul_le_mul_of_nonneg_right (hC_anti a t h) hMpos.le) hca_hi) (le_max_left _ _)
    · exact le_trans (le_trans (mul_le_mul_of_nonneg_right (hC_anti b t h) hMpos.le) hcb_hi) (le_max_right _ _)
 ·
  unfold InIv zhb; dsimp only
  constructor
  · exact le_trans hsa_lo (mul_le_mul_of_nonneg_right (hS_mono a t ha_abs ht_abs ht.1) hMpos.le)
  · exact le_trans (mul_le_mul_of_nonneg_right (hS_mono t b ht_abs hb_abs ht.2) hMpos.le) hsb_hi
lemma zah {w cc sc : ℤ} {C S : ℝ} {cIv sIv : Iv}
  (hC : InIv C cIv (zby : ℝ)) (hS : InIv S sIv (zby : ℝ)) :
  InIv (((w : ℝ) / (DW : ℝ)) * (((cc : ℝ) * C + (sc : ℝ) * S) / sqS))
   (zdl w cc sc cIv sIv) (zbk : ℝ) := by
 have hlin := zd2 (zex cc hC) (zex sc hS)
 have hsc := zex w hlin
 have hmul := zij hsc zh4
 set num := ivMul (zfe w (zh8 (zfe cc cIv) (zfe sc sIv))) (zin, zio)
 have hden : 0 < zff := by decide
 have hdenR : (0 : ℝ) < (zff : ℝ) := by exact_mod_cast hden
 have hDWpos : (0 : ℝ) < (DW : ℝ) := by norm_num [DW]
 have hKpos : (0 : ℝ) < (zbk : ℝ) := by norm_num [zbk]
 have hprod : ((w : ℝ) * ((cc : ℝ) * C + (sc : ℝ) * S) * (1 / sqS)) *
   ((zby : ℝ) * (zgb : ℝ)) =
   (((w : ℝ) / (DW : ℝ)) * (((cc : ℝ) * C + (sc : ℝ) * S) / sqS)) * (zff : ℝ) := by
  unfold zff; push_cast; field_simp [ne_of_gt hDWpos, ne_of_gt zbq]
 have hlo := zbr (num.1 * zbk) zff hden
 have hhi := zb3 (num.2 * zbk) zff hden
 unfold InIv at hmul
 rw [hprod] at hmul
 unfold InIv zdl; dsimp only
 push_cast at hlo hhi
 constructor <;> nlinarith [hmul.1, hmul.2]
lemma z8 (w fn : ℤ) :
  InIv (((w : ℝ) / (DW : ℝ)) * ((fn : ℝ) / (S0Z : ℝ))) (zcp w fn) (zbk : ℝ) := by
 have hden : 0 < zfg := by decide
 have hdenR : (0 : ℝ) < (zfg : ℝ) := by exact_mod_cast hden
 have hDWne : (DW : ℝ) ≠ 0 := by norm_num [DW]
 have hS0ne : (S0Z : ℝ) ≠ 0 := by norm_num [S0Z]
 have hlo := zbr (w * fn * zbk) zfg hden
 have hhi := zb3 (w * fn * zbk) zfg hden
 unfold InIv zcp; dsimp only
 have heq : (((w : ℝ) / (DW : ℝ)) * ((fn : ℝ) / (S0Z : ℝ))) * (zbk : ℝ) * (zfg : ℝ) =
   ((w * fn * zbk : ℤ) : ℝ) := by
  unfold zfg; push_cast; field_simp [hDWne, hS0ne]
 constructor <;> nlinarith
lemma zft (w : ℤ) :
  InIv ((w : ℝ) / (DW : ℝ)) (upIv w) (zbk : ℝ) := by
 have hden : 0 < DW := by decide
 have hdenR : (0 : ℝ) < (DW : ℝ) := by exact_mod_cast hden
 have hlo := zbr (w * zbk) DW hden
 have hhi := zb3 (w * zbk) DW hden
 unfold InIv upIv; dsimp only
 have heq : ((w : ℝ) / (DW : ℝ)) * (zbk : ℝ) * (DW : ℝ) = ((w * zbk : ℤ) : ℝ) := by
  push_cast; field_simp [ne_of_gt hdenR]
 constructor <;> nlinarith
lemma zef (w : ℤ) :
  InIv (-((w : ℝ) / (DW : ℝ))) (zhs w) (zbk : ℝ) := by
 have hden : 0 < DW := by decide
 have hdenR : (0 : ℝ) < (DW : ℝ) := by exact_mod_cast hden
 have hlo := zbr (-w * zbk) DW hden
 have hhi := zb3 (-w * zbk) DW hden
 unfold InIv zhs; dsimp only
 have heq : (-((w : ℝ) / (DW : ℝ))) * (zbk : ℝ) * (DW : ℝ) = ((-w * zbk : ℤ) : ℝ) := by
  push_cast; field_simp [ne_of_gt hdenR]
 constructor <;> nlinarith
lemma zc1 : InIv 0 (0, 0) (zbk : ℝ) := by unfold InIv; simp
def z4 (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
def z3 (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)
lemma za4 (t : ℝ) : z4 t ^ 2 + z3 t ^ 2 = 1 := by
 unfold z4 z3
 have h : 1 + t ^ 2 ≠ 0 := by positivity
 field_simp [h]; ring
def dir1 (tR : ℝ) : Fin 15 → V2
 | 0  => (0, -1)
 | 1  => (-rho0, -zm)
 | 2  => (-s0, -c0)
 | 3  => (-z4 tR, -z3 tR)
 | 4  => (-s0, c0)
 | 5  => (-rho0, zm)
 | 6  => (0, 1)
 | 7  => (c0 * z4 tR - s0 * z3 tR, s0 * z4 tR + c0 * z3 tR)
 | 8  => (c0 * z4 tR - s0 * z3 tR, s0 * z4 tR + c0 * z3 tR)
 | 9  => (rho0, zm)
 | 10 => (s0, c0)
 | 11 => (s0, -c0)
 | 12 => (rho0, -zm)
 | 13 => (c0 * z4 tR + s0 * z3 tR, -s0 * z4 tR + c0 * z3 tR)
 | 14 => (0, -1)
def z2 (tR : ℝ) (c : Cal1) : Fin 15 → V2 :=
 let (w0, w1, w2, w3, w4, df, nu) := zar c
 let W0 : ℝ := (w0 : ℝ) / (DW : ℝ); let W1 : ℝ := (w1 : ℝ) / (DW : ℝ)
 let W2 : ℝ := (w2 : ℝ) / (DW : ℝ); let W3 : ℝ := (w3 : ℝ) / (DW : ℝ)
 let W4 : ℝ := (w4 : ℝ) / (DW : ℝ); let DF : ℝ := (df : ℝ) / (DW : ℝ)
 let NU : ℝ := (nu : ℝ) / (DW : ℝ)
 let C := z4 tR; let S := z3 tR
 fun k => match k with
 | 0  => (0, -DF)
 | 1  => (W2 * (-rho0), W2 * (-zm))
 | 2  => (W3 * (-rho0), W3 * (-((zci : ℝ) / (S0Z : ℝ))))
 | 3  => (W4 * (-2 * c0 * C), W4 * (-2 * c0 * S))
 | 4  => (W1 * (-rho0), W1 * ((zci : ℝ) / (S0Z : ℝ)))
 | 5  => (W0 * (-rho0), W0 * zm)
 | 6  => (0, W2 + W3)
 | 7  => (NU * (c0 * C - s0 * S), NU * (s0 * C + c0 * S))
 | 8  => ((W4 - NU) * (c0 * C - s0 * S), (W4 - NU) * (s0 * C + c0 * S))
 | 9  => (W1 * rho0, W1 * zm)
 | 10 => (W0 * rho0, W0 * ((zci : ℝ) / (S0Z : ℝ)))
 | 11 => (W2 * rho0, W2 * (-((zci : ℝ) / (S0Z : ℝ))))
 | 12 => (W3 * rho0, W3 * (-zm))
 | 13 => (W4 * (c0 * C + s0 * S), W4 * (-s0 * C + c0 * S))
 | 14 => (0, -(W0 + W1 - DF))
def dir2 (tR tL : ℝ) : Fin 19 → V2
 | 0  => (0, -1)
 | 1  => (-c0 * z4 tL - s0 * z3 tL, -s0 * z4 tL + c0 * z3 tL)
 | 2  => (-rho0, -zm)
 | 3  => (-s0, -c0)
 | 4  => (-z4 tR, -z3 tR)
 | 5  => (-s0, c0)
 | 6  => (-rho0, zm)
 | 7  => (-c0 * z4 tL + s0 * z3 tL, s0 * z4 tL + c0 * z3 tL)
 | 8  => (-c0 * z4 tL + s0 * z3 tL, s0 * z4 tL + c0 * z3 tL)
 | 9  => (0, 1)
 | 10 => (c0 * z4 tR - s0 * z3 tR, s0 * z4 tR + c0 * z3 tR)
 | 11 => (c0 * z4 tR - s0 * z3 tR, s0 * z4 tR + c0 * z3 tR)
 | 12 => (rho0, zm)
 | 13 => (s0, c0)
 | 14 => (z4 tL, -z3 tL)
 | 15 => (s0, -c0)
 | 16 => (rho0, -zm)
 | 17 => (c0 * z4 tR + s0 * z3 tR, -s0 * z4 tR + c0 * z3 tR)
 | _  => (0, -1)
def zbj (tR tL : ℝ) (c : Cal2) : Fin 19 → V2 :=
 let (w0, w1, w2, w3, w4, w5, df, ru, lw) := za2 c
 let W0 : ℝ := (w0 : ℝ) / (DW : ℝ); let W1 : ℝ := (w1 : ℝ) / (DW : ℝ)
 let W2 : ℝ := (w2 : ℝ) / (DW : ℝ); let W3 : ℝ := (w3 : ℝ) / (DW : ℝ)
 let W4 : ℝ := (w4 : ℝ) / (DW : ℝ); let W5 : ℝ := (w5 : ℝ) / (DW : ℝ)
 let DF : ℝ := (df : ℝ) / (DW : ℝ); let RU : ℝ := (ru : ℝ) / (DW : ℝ)
 let LW : ℝ := (lw : ℝ) / (DW : ℝ)
 let CR := z4 tR; let SR := z3 tR
 let CL := z4 tL; let SL := z3 tL
 fun k => match k with
 | 0  => (0, -DF)
 | 1  => (W5 * (-c0 * CL - s0 * SL), W5 * (-s0 * CL + c0 * SL))
 | 2  => (W2 * (-rho0), W2 * (-zm))
 | 3  => (W3 * (-rho0), W3 * (-((zci : ℝ) / (S0Z : ℝ))))
 | 4  => (W4 * (-2 * c0 * CR), W4 * (-2 * c0 * SR))
 | 5  => (W1 * (-rho0), W1 * ((zci : ℝ) / (S0Z : ℝ)))
 | 6  => (W0 * (-rho0), W0 * zm)
 | 7  => (LW * (-c0 * CL + s0 * SL), LW * (s0 * CL + c0 * SL))
 | 8  => ((W5 - LW) * (-c0 * CL + s0 * SL), (W5 - LW) * (s0 * CL + c0 * SL))
 | 9  => (0, W2 + W3)
 | 10 => (RU * (c0 * CR - s0 * SR), RU * (s0 * CR + c0 * SR))
 | 11 => ((W4 - RU) * (c0 * CR - s0 * SR), (W4 - RU) * (s0 * CR + c0 * SR))
 | 12 => (W1 * rho0, W1 * zm)
 | 13 => (W0 * rho0, W0 * ((zci : ℝ) / (S0Z : ℝ)))
 | 14 => (W5 * (2 * c0 * CL), W5 * (-2 * c0 * SL))
 | 15 => (W2 * rho0, W2 * (-((zci : ℝ) / (S0Z : ℝ))))
 | 16 => (W3 * rho0, W3 * (-zm))
 | 17 => (W4 * (c0 * CR + s0 * SR), W4 * (-s0 * CR + c0 * SR))
 | _  => (0, -(W0 + W1 - DF))
private lemma zv {x y d : ℝ} {iv : Iv} (h : x = y) (hy : InIv y iv d) : InIv x iv d :=
 h ▸ hy
lemma zig {A B : ℤ} {tR : ℝ} (c : Cal1)
  (hAB : -TMAX ≤ A ∧ A ≤ B ∧ B ≤ TMAX)
  (ht : (A : ℝ) / (QT : ℝ) ≤ tR ∧ tR ≤ (B : ℝ) / (QT : ℝ)) :
  ∀ k : Fin 15, zek (z2 tR c k) ((zhu A B c).getD k.1 ((0, 0), (0, 0))) (zbk : ℝ) := by
 have ⟨hC, hS⟩ := zfh hAB ht
 intro k
 fin_cases k <;>
 (dsimp only [z2, zhu, List.getD, List.getElem?_cons, Option.getD, Fin.isValue, Fin.val_zero,
  Fin.val_one, Fin.val_two]; constructor)
 · exact zc1
 · exact zef _
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ (-zbp))
 · exact zv (by unfold zm zdy S0Z; push_cast; ring) (z8 _ (-zdy))
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ (-zbp))
 · exact zv (by unfold zci S0Z; push_cast; ring) (z8 _ (-zci))
 · exact zv (by unfold z4 z3 c0 C0Z; push_cast; ring) (zah hC hS)
 · exact zv (by unfold z4 z3 c0 C0Z; push_cast; ring) (zah hC hS)
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ (-zbp))
 · exact z8 _ zci
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ (-zbp))
 · exact zv (by unfold zm zdy S0Z; push_cast; ring) (z8 _ zdy)
 · exact zc1
 · exact zd2 (zft _) (zft _)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hC hS)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hC hS)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hC hS)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hC hS)
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ zbp)
 · exact zv (by unfold zm zdy S0Z; push_cast; ring) (z8 _ zdy)
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ zbp)
 · exact z8 _ zci
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ zbp)
 · exact zv (by unfold zci S0Z; push_cast; ring) (z8 _ (-zci))
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ zbp)
 · exact zv (by unfold zm zdy S0Z; push_cast; ring) (z8 _ (-zdy))
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hC hS)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hC hS)
 · exact zc1
 · exact zv (by push_cast; ring) (zef _)
lemma zif {AR BR AL BL : ℤ} {tR tL : ℝ} (c : Cal2)
  (hR : -TMAX ≤ AR ∧ AR ≤ BR ∧ BR ≤ TMAX)
  (hL : -TMAX ≤ AL ∧ AL ≤ BL ∧ BL ≤ TMAX)
  (htR : (AR : ℝ) / (QT : ℝ) ≤ tR ∧ tR ≤ (BR : ℝ) / (QT : ℝ))
  (htL : (AL : ℝ) / (QT : ℝ) ≤ tL ∧ tL ≤ (BL : ℝ) / (QT : ℝ)) :
  ∀ k : Fin 19, zek (zbj tR tL c k) ((zht AR BR AL BL c).getD k.1 ((0, 0), (0, 0))) (zbk : ℝ) := by
 have ⟨hCR, hSR⟩ := zfh hR htR
 have ⟨hCL, hSL⟩ := zfh hL htL
 intro k
 fin_cases k <;>
 (dsimp only [zbj, zht, List.getD, List.getElem?_cons, Option.getD, Fin.isValue, Fin.val_zero,
  Fin.val_one, Fin.val_two]; constructor)
 · exact zc1
 · exact zef _
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hCL hSL)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hCL hSL)
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ (-zbp))
 · exact zv (by unfold zm zdy S0Z; push_cast; ring) (z8 _ (-zdy))
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ (-zbp))
 · exact zv (by unfold zci S0Z; push_cast; ring) (z8 _ (-zci))
 · exact zv (by unfold z4 z3 c0 C0Z; push_cast; ring) (zah hCR hSR)
 · exact zv (by unfold z4 z3 c0 C0Z; push_cast; ring) (zah hCR hSR)
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ (-zbp))
 · exact z8 _ zci
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ (-zbp))
 · exact zv (by unfold zm zdy S0Z; push_cast; ring) (z8 _ zdy)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hCL hSL)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hCL hSL)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hCL hSL)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hCL hSL)
 · exact zc1
 · exact zd2 (zft _) (zft _)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hCR hSR)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hCR hSR)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hCR hSR)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hCR hSR)
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ zbp)
 · exact zv (by unfold zm zdy S0Z; push_cast; ring) (z8 _ zdy)
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ zbp)
 · exact z8 _ zci
 · exact zv (by unfold z4 z3 c0 C0Z; push_cast; ring) (zah hCL hSL)
 · exact zv (by unfold z4 z3 c0 C0Z; push_cast; ring) (zah hCL hSL)
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ zbp)
 · exact zv (by unfold zci S0Z; push_cast; ring) (z8 _ (-zci))
 · exact zv (by unfold rho0 zbp S0Z; push_cast; ring) (z8 _ zbp)
 · exact zv (by unfold zm zdy S0Z; push_cast; ring) (z8 _ (-zdy))
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hCR hSR)
 · exact zv (by unfold z4 z3 c0 s0 C0Z P0Z; push_cast; ring) (zah hCR hSR)
 · exact zc1
 · exact zv (by push_cast; ring) (zef _)
lemma zhm (tR : ℝ) (c : Cal1) :
  (∑ k : Fin 15, (z2 tR c k).1 = 0) ∧ (∑ k : Fin 15, (z2 tR c k).2 = 0) := by
 have hkchi : zm + (zci : ℝ) / (S0Z : ℝ) = 1 := by norm_num [zm, zci, S0Z]
 constructor
 · simp [Fin.sum_univ_succ, z2]; ring
 ·
  simp [Fin.sum_univ_succ, z2]; linear_combination
   (((zar c).1 : ℝ) / (DW : ℝ) + ((zar c).2.1 : ℝ) / (DW : ℝ) -
    ((zar c).2.2.1 : ℝ) / (DW : ℝ) - ((zar c).2.2.2.1 : ℝ) / (DW : ℝ)) * hkchi
lemma zhl (tR tL : ℝ) (c : Cal2) :
  (∑ k : Fin 19, (zbj tR tL c k).1 = 0) ∧ (∑ k : Fin 19, (zbj tR tL c k).2 = 0) := by
 have hkchi : zm + (zci : ℝ) / (S0Z : ℝ) = 1 := by norm_num [zm, zci, S0Z]
 constructor
 · simp [Fin.sum_univ_succ, zbj]; ring
 ·
  simp [Fin.sum_univ_succ, zbj]; linear_combination
   (((za2 c).1 : ℝ) / (DW : ℝ) + ((za2 c).2.1 : ℝ) / (DW : ℝ) -
    ((za2 c).2.2.1 : ℝ) / (DW : ℝ) - ((za2 c).2.2.2.1 : ℝ) / (DW : ℝ)) * hkchi
private lemma zbw (u : V2) :
  2 * c0 * s0 = rho0 ∧ 2 * c0 ^ 2 = (zci : ℝ) / (S0Z : ℝ) ∧ s0 ^ 2 - c0 ^ 2 = zm := by
 have hsq := zfd; have hne := ne_of_gt zbq
 refine ⟨?_, ?_, ?_⟩
 · unfold c0 s0 rho0; field_simp; nlinarith
 · unfold c0 zci S0Z; push_cast; field_simp; nlinarith
 · unfold s0 c0 zm; field_simp; nlinarith
lemma zfl {n : ℕ} (P : Fin (n + 1) → V2) (hEsc : z5 P)
  (tR : ℝ) (c : Cal1) (hval : zf8 c = true)
  (ι : Fin 15 → Fin (n + 1))
  (hatt : ∀ k : Fin 15, dot2 (P (ι k)) (dir1 tR k) = supp P (dir1 tR k)) :
  Rour ≤ ∑ k : Fin 15, dot2 (P (ι k)) (z2 tR c k) := by
 have hval' := hval
 unfold zf8 at hval'
 simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval'
 rcases hval' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hw0⟩, hw1⟩, hw2⟩, hw3⟩, hw4⟩, hsumZ⟩, hdf0⟩, hdf1⟩, hnu0⟩, hnu1⟩
 have hDWpos : (0 : ℝ) < (DW : ℝ) := by norm_num [DW]
 set w0 := (zar c).1; set w1 := (zar c).2.1
 set w2 := (zar c).2.2.1; set w3 := (zar c).2.2.2.1
 set w4 := (zar c).2.2.2.2.1; set df := (zar c).2.2.2.2.2.1
 set nu := (zar c).2.2.2.2.2.2
 set W0 : ℝ := (w0 : ℝ) / (DW : ℝ); set W1 : ℝ := (w1 : ℝ) / (DW : ℝ)
 set W2 : ℝ := (w2 : ℝ) / (DW : ℝ); set W3 : ℝ := (w3 : ℝ) / (DW : ℝ)
 set W4 : ℝ := (w4 : ℝ) / (DW : ℝ); set DF : ℝ := (df : ℝ) / (DW : ℝ)
 set NU : ℝ := (nu : ℝ) / (DW : ℝ)
 have hW0 : 0 ≤ W0 := div_nonneg (by exact_mod_cast hw0) hDWpos.le
 have hW1 : 0 ≤ W1 := div_nonneg (by exact_mod_cast hw1) hDWpos.le
 have hW2 : 0 ≤ W2 := div_nonneg (by exact_mod_cast hw2) hDWpos.le
 have hW3 : 0 ≤ W3 := div_nonneg (by exact_mod_cast hw3) hDWpos.le
 have hW4 : 0 ≤ W4 := div_nonneg (by exact_mod_cast hw4) hDWpos.le
 have hWsum : (W0 + W1 + W2 + W3 + W4) * rho0 = Rour := by
  have hsumR : (w0 : ℝ) + (w1 : ℝ) + (w2 : ℝ) + (w3 : ℝ) + (w4 : ℝ) = (zdj : ℝ) := by
   exact_mod_cast hsumZ
  have hR : (zdj : ℝ) / (DW : ℝ) * rho0 = Rour := by
   unfold zdj DW rho0 Rour; push_cast; norm_num
  dsimp [W0, W1, W2, W3, W4]
  rw [← hR, ← hsumR]; ring
 have ⟨h2cs, h2c2, hkap⟩ := zbw (0, 0)
 have hcs := zad
 have hCRSR := za4 tR
 have he0 := hEsc (s0, c0) (by unfold ze; linarith)
 have he1 := hEsc (-s0, c0) (by unfold ze; linarith)
 have he2 := hEsc (s0, -c0) (by unfold ze; linarith)
 have he3 := hEsc (-s0, -c0) (by unfold ze; linarith)
 have he4 := hEsc (-z4 tR, -z3 tR) (by unfold ze; linarith)
 have hn01 : n1 (s0, c0) = dir1 tR 0 := by apply Prod.ext <;> (dsimp [n1, dir1]; linarith)
 have hn02 : n2 (s0, c0) = dir1 tR 5 := by apply Prod.ext <;> (dsimp [n2, dir1]; linarith)
 have hn11 : n1 (-s0, c0) = dir1 tR 9 := by apply Prod.ext <;> (dsimp [n1, dir1]; linarith)
 have hn12 : n2 (-s0, c0) = dir1 tR 14 := by apply Prod.ext <;> (dsimp [n2, dir1]; linarith)
 have hn21 : n1 (s0, -c0) = dir1 tR 1 := by apply Prod.ext <;> (dsimp [n1, dir1]; linarith)
 have hn22 : n2 (s0, -c0) = dir1 tR 6 := by apply Prod.ext <;> (dsimp [n2, dir1]; linarith)
 have hn31 : n1 (-s0, -c0) = dir1 tR 6 := by apply Prod.ext <;> (dsimp [n1, dir1]; linarith)
 have hn32 : n2 (-s0, -c0) = dir1 tR 12 := by apply Prod.ext <;> (dsimp [n2, dir1]; linarith)
 have hn41 : n1 (-z4 tR, -z3 tR) = dir1 tR 7 := by apply Prod.ext <;> (dsimp [n1, dir1]; ring)
 have hn42 : n2 (-z4 tR, -z3 tR) = dir1 tR 13 := by apply Prod.ext <;> (dsimp [n2, dir1]; ring)
 rw [hn01, hn02] at he0; rw [hn11, hn12] at he1; rw [hn21, hn22] at he2
 rw [hn31, hn32] at he3; rw [hn41, hn42] at he4
 have h014 : supp P (dir1 tR 0) = supp P (dir1 tR 14) := rfl
 have h78 : supp P (dir1 tR 7) = supp P (dir1 tR 8) := rfl
 have hd1 : ∀ k : Fin 15, dot2 (P (ι k)) (z2 tR c k) =
   match k.1 with
   | 0  => DF * supp P (dir1 tR 0)
   | 1  => W2 * supp P (dir1 tR 1)
   | 2  => W3 * (2 * c0 * supp P (dir1 tR 2))
   | 3  => W4 * (2 * c0 * supp P (dir1 tR 3))
   | 4  => W1 * (2 * c0 * supp P (dir1 tR 4))
   | 5  => W0 * supp P (dir1 tR 5)
   | 6  => (W2 + W3) * supp P (dir1 tR 6)
   | 7  => NU * supp P (dir1 tR 7)
   | 8  => (W4 - NU) * supp P (dir1 tR 7)
   | 9  => W1 * supp P (dir1 tR 9)
   | 10 => W0 * (2 * c0 * supp P (dir1 tR 10))
   | 11 => W2 * (2 * c0 * supp P (dir1 tR 11))
   | 12 => W3 * supp P (dir1 tR 12)
   | 13 => W4 * supp P (dir1 tR 13)
   | _  => (W0 + W1 - DF) * supp P (dir1 tR 14) := by
  intro k
  rcases k with ⟨k, hk⟩
  interval_cases k
  ·
   change dot2 (P (ι 0)) (z2 tR c 0) = DF * supp P (dir1 tR 0)
   rw [← hatt 0]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]; ring
  ·
   change dot2 (P (ι 1)) (z2 tR c 1) = W2 * supp P (dir1 tR 1)
   rw [← hatt 1]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]; ring
  ·
   change dot2 (P (ι 2)) (z2 tR c 2) = W3 * (2 * c0 * supp P (dir1 tR 2))
   rw [← hatt 2]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]
   linear_combination ((zar c).2.2.2.1 : ℝ) / (DW : ℝ) * (P (ι 2)).1 * h2cs + ((zar c).2.2.2.1 : ℝ) / (DW : ℝ) * (P (ι 2)).2 * h2c2
  ·
   change dot2 (P (ι 3)) (z2 tR c 3) = W4 * (2 * c0 * supp P (dir1 tR 3))
   rw [← hatt 3]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]; ring
  ·
   change dot2 (P (ι 4)) (z2 tR c 4) = W1 * (2 * c0 * supp P (dir1 tR 4))
   rw [← hatt 4]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]
   linear_combination ((zar c).2.1 : ℝ) / (DW : ℝ) * (P (ι 4)).1 * h2cs - ((zar c).2.1 : ℝ) / (DW : ℝ) * (P (ι 4)).2 * h2c2
  ·
   change dot2 (P (ι 5)) (z2 tR c 5) = W0 * supp P (dir1 tR 5)
   rw [← hatt 5]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]; ring
  ·
   change dot2 (P (ι 6)) (z2 tR c 6) = (W2 + W3) * supp P (dir1 tR 6)
   rw [← hatt 6]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]; ring
  ·
   change dot2 (P (ι 7)) (z2 tR c 7) = NU * supp P (dir1 tR 7)
   rw [← hatt 7]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]; ring
  ·
   change dot2 (P (ι 8)) (z2 tR c 8) = (W4 - NU) * supp P (dir1 tR 7)
   rw [h78, ← hatt 8]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]; ring
  ·
   change dot2 (P (ι 9)) (z2 tR c 9) = W1 * supp P (dir1 tR 9)
   rw [← hatt 9]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]; ring
  ·
   change dot2 (P (ι 10)) (z2 tR c 10) = W0 * (2 * c0 * supp P (dir1 tR 10))
   rw [← hatt 10]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]
   linear_combination -((zar c).1 : ℝ) / (DW : ℝ) * (P (ι 10)).1 * h2cs - ((zar c).1 : ℝ) / (DW : ℝ) * (P (ι 10)).2 * h2c2
  ·
   change dot2 (P (ι 11)) (z2 tR c 11) = W2 * (2 * c0 * supp P (dir1 tR 11))
   rw [← hatt 11]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]
   linear_combination -((zar c).2.2.1 : ℝ) / (DW : ℝ) * (P (ι 11)).1 * h2cs + ((zar c).2.2.1 : ℝ) / (DW : ℝ) * (P (ι 11)).2 * h2c2
  ·
   change dot2 (P (ι 12)) (z2 tR c 12) = W3 * supp P (dir1 tR 12)
   rw [← hatt 12]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]; ring
  ·
   change dot2 (P (ι 13)) (z2 tR c 13) = W4 * supp P (dir1 tR 13)
   rw [← hatt 13]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]; ring
  ·
   change dot2 (P (ι 14)) (z2 tR c 14) = (W0 + W1 - DF) * supp P (dir1 tR 14)
   rw [← hatt 14]; dsimp only [dot2, z2, dir1, W0, W1, W2, W3, W4, DF, NU, w0, w1, w2, w3, w4, df, nu]; ring
 have hsum_eq : ∑ k : Fin 15, dot2 (P (ι k)) (z2 tR c k) =
   W0 * (2 * c0 * supp P (dir1 tR 10) + supp P (dir1 tR 0) + supp P (dir1 tR 5)) +
   W1 * (2 * c0 * supp P (dir1 tR 4) + supp P (dir1 tR 9) + supp P (dir1 tR 14)) +
   W2 * (2 * c0 * supp P (dir1 tR 11) + supp P (dir1 tR 1) + supp P (dir1 tR 6)) +
   W3 * (2 * c0 * supp P (dir1 tR 2) + supp P (dir1 tR 6) + supp P (dir1 tR 12)) +
   W4 * (2 * c0 * supp P (dir1 tR 3) + supp P (dir1 tR 7) + supp P (dir1 tR 13)) := by
  simp_rw [hd1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ]
  rw [h014]; ring
 rw [hsum_eq, ← hWsum]
 change (W0 + W1 + W2 + W3 + W4) * rho0 ≤ _
 have h10 : dir1 tR 10 = (s0, c0) := rfl
 have h4' : dir1 tR 4 = (-s0, c0) := rfl
 have h11 : dir1 tR 11 = (s0, -c0) := rfl
 have h2' : dir1 tR 2 = (-s0, -c0) := rfl
 have h3' : dir1 tR 3 = (-z4 tR, -z3 tR) := rfl
 rw [h10, h4', h11, h2', h3']
 nlinarith
private lemma zgu {n : ℕ} (P : Fin (n + 1) → V2) (tR tL : ℝ) (c : Cal2)
  (ι : Fin 19 → Fin (n + 1))
  (hatt : ∀ k : Fin 19, dot2 (P (ι k)) (dir2 tR tL k) = supp P (dir2 tR tL k)) :
  let w := za2 c
  let W0 : ℝ := (w.1 : ℝ) / (DW : ℝ); let W1 : ℝ := (w.2.1 : ℝ) / (DW : ℝ)
  let W2 : ℝ := (w.2.2.1 : ℝ) / (DW : ℝ); let W3 : ℝ := (w.2.2.2.1 : ℝ) / (DW : ℝ)
  let W4 : ℝ := (w.2.2.2.2.1 : ℝ) / (DW : ℝ); let W5 : ℝ := (w.2.2.2.2.2.1 : ℝ) / (DW : ℝ)
  let DF : ℝ := (w.2.2.2.2.2.2.1 : ℝ) / (DW : ℝ); let RU : ℝ := (w.2.2.2.2.2.2.2.1 : ℝ) / (DW : ℝ)
  let LW : ℝ := (w.2.2.2.2.2.2.2.2 : ℝ) / (DW : ℝ)
  ∀ k : Fin 19, dot2 (P (ι k)) (zbj tR tL c k) =
   match k.1 with
   | 0  => DF * supp P (dir2 tR tL 0)
   | 1  => W5 * supp P (dir2 tR tL 1)
   | 2  => W2 * supp P (dir2 tR tL 2)
   | 3  => W3 * (2 * c0 * supp P (dir2 tR tL 3))
   | 4  => W4 * (2 * c0 * supp P (dir2 tR tL 4))
   | 5  => W1 * (2 * c0 * supp P (dir2 tR tL 5))
   | 6  => W0 * supp P (dir2 tR tL 6)
   | 7  => LW * supp P (dir2 tR tL 7)
   | 8  => (W5 - LW) * supp P (dir2 tR tL 7)
   | 9  => (W2 + W3) * supp P (dir2 tR tL 9)
   | 10 => RU * supp P (dir2 tR tL 10)
   | 11 => (W4 - RU) * supp P (dir2 tR tL 10)
   | 12 => W1 * supp P (dir2 tR tL 12)
   | 13 => W0 * (2 * c0 * supp P (dir2 tR tL 13))
   | 14 => W5 * (2 * c0 * supp P (dir2 tR tL 14))
   | 15 => W2 * (2 * c0 * supp P (dir2 tR tL 15))
   | 16 => W3 * supp P (dir2 tR tL 16)
   | 17 => W4 * supp P (dir2 tR tL 17)
   | _  => (W0 + W1 - DF) * supp P (dir2 tR tL 18) := by
 intro w W0 W1 W2 W3 W4 W5 DF RU LW k
 have ⟨h2cs, h2c2, _⟩ := zbw (0, 0)
 have h78 : supp P (dir2 tR tL 7) = supp P (dir2 tR tL 8) := rfl
 have h1011 : supp P (dir2 tR tL 10) = supp P (dir2 tR tL 11) := rfl
 rcases k with ⟨k, hk⟩
 interval_cases k
 ·
  rw [show (⟨0, hk⟩ : Fin 19) = 0 from rfl, ← hatt 0]
  change dot2 (P (ι 0)) (0, -DF) = DF * dot2 (P (ι 0)) (0, -1)
  dsimp only [dot2]; ring
 ·
  rw [show (⟨1, hk⟩ : Fin 19) = 1 from rfl, ← hatt 1]
  change dot2 (P (ι 1)) (W5 * (-c0 * z4 tL - s0 * z3 tL), W5 * (-s0 * z4 tL + c0 * z3 tL)) =
   W5 * dot2 (P (ι 1)) (-c0 * z4 tL - s0 * z3 tL, -s0 * z4 tL + c0 * z3 tL)
  dsimp only [dot2]; ring
 ·
  rw [show (⟨2, hk⟩ : Fin 19) = 2 from rfl, ← hatt 2]
  change dot2 (P (ι 2)) (W2 * (-rho0), W2 * (-zm)) = W2 * dot2 (P (ι 2)) (-rho0, -zm)
  dsimp only [dot2]; ring
 ·
  rw [show (⟨3, hk⟩ : Fin 19) = 3 from rfl, ← hatt 3]
  change dot2 (P (ι 3)) (W3 * (-rho0), W3 * (-((zci : ℝ) / (S0Z : ℝ)))) =
   W3 * (2 * c0 * dot2 (P (ι 3)) (-s0, -c0))
  dsimp only [dot2]
  linear_combination W3 * (P (ι 3)).1 * h2cs + W3 * (P (ι 3)).2 * h2c2
 ·
  rw [show (⟨4, hk⟩ : Fin 19) = 4 from rfl, ← hatt 4]
  change dot2 (P (ι 4)) (W4 * (-2 * c0 * z4 tR), W4 * (-2 * c0 * z3 tR)) =
   W4 * (2 * c0 * dot2 (P (ι 4)) (-z4 tR, -z3 tR))
  dsimp only [dot2]; ring
 ·
  rw [show (⟨5, hk⟩ : Fin 19) = 5 from rfl, ← hatt 5]
  change dot2 (P (ι 5)) (W1 * (-rho0), W1 * ((zci : ℝ) / (S0Z : ℝ))) =
   W1 * (2 * c0 * dot2 (P (ι 5)) (-s0, c0))
  dsimp only [dot2]
  linear_combination W1 * (P (ι 5)).1 * h2cs - W1 * (P (ι 5)).2 * h2c2
 ·
  rw [show (⟨6, hk⟩ : Fin 19) = 6 from rfl, ← hatt 6]
  change dot2 (P (ι 6)) (W0 * (-rho0), W0 * zm) = W0 * dot2 (P (ι 6)) (-rho0, zm)
  dsimp only [dot2]; ring
 ·
  rw [show (⟨7, hk⟩ : Fin 19) = 7 from rfl, ← hatt 7]
  change dot2 (P (ι 7)) (LW * (-c0 * z4 tL + s0 * z3 tL), LW * (s0 * z4 tL + c0 * z3 tL)) =
   LW * dot2 (P (ι 7)) (-c0 * z4 tL + s0 * z3 tL, s0 * z4 tL + c0 * z3 tL)
  dsimp only [dot2]; ring
 ·
  rw [show (⟨8, hk⟩ : Fin 19) = 8 from rfl]
  change dot2 (P (ι 8)) ((W5 - LW) * (-c0 * z4 tL + s0 * z3 tL), (W5 - LW) * (s0 * z4 tL + c0 * z3 tL)) =
   (W5 - LW) * supp P (dir2 tR tL 7)
  rw [h78, ← hatt 8]
  change dot2 (P (ι 8)) ((W5 - LW) * (-c0 * z4 tL + s0 * z3 tL), (W5 - LW) * (s0 * z4 tL + c0 * z3 tL)) =
   (W5 - LW) * dot2 (P (ι 8)) (-c0 * z4 tL + s0 * z3 tL, s0 * z4 tL + c0 * z3 tL)
  dsimp only [dot2]; ring
 ·
  rw [show (⟨9, hk⟩ : Fin 19) = 9 from rfl, ← hatt 9]
  change dot2 (P (ι 9)) (0, W2 + W3) = (W2 + W3) * dot2 (P (ι 9)) (0, 1)
  dsimp only [dot2]; ring
 ·
  rw [show (⟨10, hk⟩ : Fin 19) = 10 from rfl, ← hatt 10]
  change dot2 (P (ι 10)) (RU * (c0 * z4 tR - s0 * z3 tR), RU * (s0 * z4 tR + c0 * z3 tR)) =
   RU * dot2 (P (ι 10)) (c0 * z4 tR - s0 * z3 tR, s0 * z4 tR + c0 * z3 tR)
  dsimp only [dot2]; ring
 ·
  rw [show (⟨11, hk⟩ : Fin 19) = 11 from rfl]
  change dot2 (P (ι 11)) ((W4 - RU) * (c0 * z4 tR - s0 * z3 tR), (W4 - RU) * (s0 * z4 tR + c0 * z3 tR)) =
   (W4 - RU) * supp P (dir2 tR tL 10)
  rw [h1011, ← hatt 11]
  change dot2 (P (ι 11)) ((W4 - RU) * (c0 * z4 tR - s0 * z3 tR), (W4 - RU) * (s0 * z4 tR + c0 * z3 tR)) =
   (W4 - RU) * dot2 (P (ι 11)) (c0 * z4 tR - s0 * z3 tR, s0 * z4 tR + c0 * z3 tR)
  dsimp only [dot2]; ring
 ·
  rw [show (⟨12, hk⟩ : Fin 19) = 12 from rfl, ← hatt 12]
  change dot2 (P (ι 12)) (W1 * rho0, W1 * zm) = W1 * dot2 (P (ι 12)) (rho0, zm)
  dsimp only [dot2]; ring
 ·
  rw [show (⟨13, hk⟩ : Fin 19) = 13 from rfl, ← hatt 13]
  change dot2 (P (ι 13)) (W0 * rho0, W0 * ((zci : ℝ) / (S0Z : ℝ))) =
   W0 * (2 * c0 * dot2 (P (ι 13)) (s0, c0))
  dsimp only [dot2]
  linear_combination -W0 * (P (ι 13)).1 * h2cs - W0 * (P (ι 13)).2 * h2c2
 ·
  rw [show (⟨14, hk⟩ : Fin 19) = 14 from rfl, ← hatt 14]
  change dot2 (P (ι 14)) (W5 * (2 * c0 * z4 tL), W5 * (-2 * c0 * z3 tL)) =
   W5 * (2 * c0 * dot2 (P (ι 14)) (z4 tL, -z3 tL))
  dsimp only [dot2]; ring
 ·
  rw [show (⟨15, hk⟩ : Fin 19) = 15 from rfl, ← hatt 15]
  change dot2 (P (ι 15)) (W2 * rho0, W2 * (-((zci : ℝ) / (S0Z : ℝ)))) =
   W2 * (2 * c0 * dot2 (P (ι 15)) (s0, -c0))
  dsimp only [dot2]
  linear_combination -W2 * (P (ι 15)).1 * h2cs + W2 * (P (ι 15)).2 * h2c2
 ·
  rw [show (⟨16, hk⟩ : Fin 19) = 16 from rfl, ← hatt 16]
  change dot2 (P (ι 16)) (W3 * rho0, W3 * (-zm)) = W3 * dot2 (P (ι 16)) (rho0, -zm)
  dsimp only [dot2]; ring
 ·
  rw [show (⟨17, hk⟩ : Fin 19) = 17 from rfl, ← hatt 17]
  change dot2 (P (ι 17)) (W4 * (c0 * z4 tR + s0 * z3 tR), W4 * (-s0 * z4 tR + c0 * z3 tR)) =
   W4 * dot2 (P (ι 17)) (c0 * z4 tR + s0 * z3 tR, -s0 * z4 tR + c0 * z3 tR)
  dsimp only [dot2]; ring
 ·
  rw [show (⟨18, hk⟩ : Fin 19) = 18 from rfl, ← hatt 18]
  change dot2 (P (ι 18)) (0, -(W0 + W1 - DF)) = (W0 + W1 - DF) * dot2 (P (ι 18)) (0, -1)
  dsimp only [dot2]; ring
lemma zfk {n : ℕ} (P : Fin (n + 1) → V2) (hEsc : z5 P)
  (tR tL : ℝ) (c : Cal2) (hval : zf7 c = true)
  (ι : Fin 19 → Fin (n + 1))
  (hatt : ∀ k : Fin 19, dot2 (P (ι k)) (dir2 tR tL k) = supp P (dir2 tR tL k)) :
  Rour ≤ ∑ k : Fin 19, dot2 (P (ι k)) (zbj tR tL c k) := by
 have hval' := hval
 unfold zf7 at hval'
 simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval'
 rcases hval' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hw0⟩, hw1⟩, hw2⟩, hw3⟩, hw4⟩, hw5⟩, hsumZ⟩, hdf0⟩, hdf1⟩, hru0⟩, hru1⟩, hlw0⟩, hlw1⟩
 have hDWpos : (0 : ℝ) < (DW : ℝ) := by norm_num [DW]
 set w0 := (za2 c).1; set w1 := (za2 c).2.1
 set w2 := (za2 c).2.2.1; set w3 := (za2 c).2.2.2.1
 set w4 := (za2 c).2.2.2.2.1; set w5 := (za2 c).2.2.2.2.2.1
 set df := (za2 c).2.2.2.2.2.2.1; set ru := (za2 c).2.2.2.2.2.2.2.1
 set lw := (za2 c).2.2.2.2.2.2.2.2
 set W0 : ℝ := (w0 : ℝ) / (DW : ℝ); set W1 : ℝ := (w1 : ℝ) / (DW : ℝ)
 set W2 : ℝ := (w2 : ℝ) / (DW : ℝ); set W3 : ℝ := (w3 : ℝ) / (DW : ℝ)
 set W4 : ℝ := (w4 : ℝ) / (DW : ℝ); set W5 : ℝ := (w5 : ℝ) / (DW : ℝ)
 set DF : ℝ := (df : ℝ) / (DW : ℝ); set RU : ℝ := (ru : ℝ) / (DW : ℝ)
 set LW : ℝ := (lw : ℝ) / (DW : ℝ)
 have hW0 : 0 ≤ W0 := div_nonneg (by exact_mod_cast hw0) hDWpos.le
 have hW1 : 0 ≤ W1 := div_nonneg (by exact_mod_cast hw1) hDWpos.le
 have hW2 : 0 ≤ W2 := div_nonneg (by exact_mod_cast hw2) hDWpos.le
 have hW3 : 0 ≤ W3 := div_nonneg (by exact_mod_cast hw3) hDWpos.le
 have hW4 : 0 ≤ W4 := div_nonneg (by exact_mod_cast hw4) hDWpos.le
 have hW5 : 0 ≤ W5 := div_nonneg (by exact_mod_cast hw5) hDWpos.le
 have hWsum : (W0 + W1 + W2 + W3 + W4 + W5) * rho0 = Rour := by
  have hsumR : (w0 : ℝ) + (w1 : ℝ) + (w2 : ℝ) + (w3 : ℝ) + (w4 : ℝ) + (w5 : ℝ) = (zdj : ℝ) := by
   exact_mod_cast hsumZ
  have hR : (zdj : ℝ) / (DW : ℝ) * rho0 = Rour := by
   unfold zdj DW rho0 Rour; push_cast; norm_num
  dsimp [W0, W1, W2, W3, W4, W5]
  rw [← hR, ← hsumR]; ring
 have ⟨h2cs, h2c2, hkap⟩ := zbw (0, 0)
 have hcs := zad
 have hCRSR := za4 tR
 have hCLSL := za4 tL
 have he0 := hEsc (s0, c0) (by unfold ze; linarith)
 have he1 := hEsc (-s0, c0) (by unfold ze; linarith)
 have he2 := hEsc (s0, -c0) (by unfold ze; linarith)
 have he3 := hEsc (-s0, -c0) (by unfold ze; linarith)
 have he4 := hEsc (-z4 tR, -z3 tR) (by unfold ze; linarith)
 have he5 := hEsc (z4 tL, -z3 tL) (by unfold ze; linarith)
 have hn01 : n1 (s0, c0) = dir2 tR tL 0 := by change n1 (s0, c0) = (0, -1); apply Prod.ext <;> (dsimp [n1]; linarith)
 have hn02 : n2 (s0, c0) = dir2 tR tL 6 := by change n2 (s0, c0) = (-rho0, zm); apply Prod.ext <;> (dsimp [n2]; linarith)
 have hn11 : n1 (-s0, c0) = dir2 tR tL 12 := by change n1 (-s0, c0) = (rho0, zm); apply Prod.ext <;> (dsimp [n1]; linarith)
 have hn12 : n2 (-s0, c0) = dir2 tR tL 18 := by change n2 (-s0, c0) = (0, -1); apply Prod.ext <;> (dsimp [n2]; linarith)
 have hn21 : n1 (s0, -c0) = dir2 tR tL 2 := by change n1 (s0, -c0) = (-rho0, -zm); apply Prod.ext <;> (dsimp [n1]; linarith)
 have hn22 : n2 (s0, -c0) = dir2 tR tL 9 := by change n2 (s0, -c0) = (0, 1); apply Prod.ext <;> (dsimp [n2]; linarith)
 have hn31 : n1 (-s0, -c0) = dir2 tR tL 9 := by change n1 (-s0, -c0) = (0, 1); apply Prod.ext <;> (dsimp [n1]; linarith)
 have hn32 : n2 (-s0, -c0) = dir2 tR tL 16 := by change n2 (-s0, -c0) = (rho0, -zm); apply Prod.ext <;> (dsimp [n2]; linarith)
 have hn41 : n1 (-z4 tR, -z3 tR) = dir2 tR tL 10 := by
  change n1 (-z4 tR, -z3 tR) = (c0 * z4 tR - s0 * z3 tR, s0 * z4 tR + c0 * z3 tR)
  apply Prod.ext <;> (dsimp [n1]; ring)
 have hn42 : n2 (-z4 tR, -z3 tR) = dir2 tR tL 17 := by
  change n2 (-z4 tR, -z3 tR) = (c0 * z4 tR + s0 * z3 tR, -s0 * z4 tR + c0 * z3 tR)
  apply Prod.ext <;> (dsimp [n2]; ring)
 have hn51 : n1 (z4 tL, -z3 tL) = dir2 tR tL 1 := by
  change n1 (z4 tL, -z3 tL) = (-c0 * z4 tL - s0 * z3 tL, -s0 * z4 tL + c0 * z3 tL)
  apply Prod.ext <;> (dsimp [n1]; ring)
 have hn52 : n2 (z4 tL, -z3 tL) = dir2 tR tL 7 := by
  change n2 (z4 tL, -z3 tL) = (-c0 * z4 tL + s0 * z3 tL, s0 * z4 tL + c0 * z3 tL)
  apply Prod.ext <;> (dsimp [n2]; ring)
 rw [hn01, hn02] at he0; rw [hn11, hn12] at he1; rw [hn21, hn22] at he2
 rw [hn31, hn32] at he3; rw [hn41, hn42] at he4; rw [hn51, hn52] at he5
 have h018 : supp P (dir2 tR tL 0) = supp P (dir2 tR tL 18) := rfl
 have hd := zgu P tR tL c ι hatt
 have hsum_eq : ∑ k : Fin 19, dot2 (P (ι k)) (zbj tR tL c k) =
   W0 * (2 * c0 * supp P (dir2 tR tL 13) + supp P (dir2 tR tL 0) + supp P (dir2 tR tL 6)) +
   W1 * (2 * c0 * supp P (dir2 tR tL 5) + supp P (dir2 tR tL 12) + supp P (dir2 tR tL 18)) +
   W2 * (2 * c0 * supp P (dir2 tR tL 15) + supp P (dir2 tR tL 2) + supp P (dir2 tR tL 9)) +
   W3 * (2 * c0 * supp P (dir2 tR tL 3) + supp P (dir2 tR tL 9) + supp P (dir2 tR tL 16)) +
   W4 * (2 * c0 * supp P (dir2 tR tL 4) + supp P (dir2 tR tL 10) + supp P (dir2 tR tL 17)) +
   W5 * (2 * c0 * supp P (dir2 tR tL 14) + supp P (dir2 tR tL 1) + supp P (dir2 tR tL 7)) := by
  simp_rw [hd]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ]
  rw [h018]; ring
 rw [hsum_eq, ← hWsum]
 change (W0 + W1 + W2 + W3 + W4 + W5) * rho0 ≤ _
 have h13 : dir2 tR tL 13 = (s0, c0) := rfl
 have h5' : dir2 tR tL 5 = (-s0, c0) := rfl
 have h15 : dir2 tR tL 15 = (s0, -c0) := rfl
 have h3' : dir2 tR tL 3 = (-s0, -c0) := rfl
 have h4' : dir2 tR tL 4 = (-z4 tR, -z3 tR) := rfl
 have h14 : dir2 tR tL 14 = (z4 tL, -z3 tL) := rfl
 rw [h13, h5', h15, h3', h4', h14]
 nlinarith only [hW0, hW1, hW2, hW3, hW4, hW5, he0, he1, he2, he3, he4, he5]
private lemma zgt {m : ℕ} (v : Fin m → V2) (at_ : List Box)
  (hv : ∀ k : Fin m, zek (v k) (at_.getD k.1 ((0, 0), (0, 0))) (zbk : ℝ)) :
  ∀ (fuel i : ℕ) (acc : Box) (u : V2),
   i + fuel ≤ m →
   zek u acc (zbk : ℝ) →
   zek (u.1 + ∑ k ∈ Finset.univ.filter (fun k : Fin m => i ≤ k.1 ∧ k.1 < i + fuel), (v k).1,
       u.2 + ∑ k ∈ Finset.univ.filter (fun k : Fin m => i ≤ k.1 ∧ k.1 < i + fuel), (v k).2)
    (zfr.go at_ i acc fuel) (zbk : ℝ) := by
 intro fuel
 induction fuel with
 | zero =>
  intro i acc u _ hu
  have hfilt : Finset.univ.filter (fun k : Fin m => i ≤ k.1 ∧ k.1 < i + 0) = ∅ := by
   ext k; simp
  rw [hfilt, Finset.sum_empty]
  simpa [zfr.go] using hu
 | succ fuel' ih =>
  intro i acc u hbound hu
  have hi : i < m := by omega
  let k0 : Fin m := ⟨i, hi⟩
  have hacc' : zek (u.1 + (v k0).1, u.2 + (v k0).2)
    (zeo acc (at_.getD i ((0, 0), (0, 0)))) (zbk : ℝ) :=
   zfi hu (hv k0)
  have hih := ih (i + 1) (zeo acc (at_.getD i ((0, 0), (0, 0))))
   (u.1 + (v k0).1, u.2 + (v k0).2) (by omega) hacc'
  have hfilt : Finset.univ.filter (fun k : Fin m => i ≤ k.1 ∧ k.1 < i + (fuel' + 1)) =
    insert k0 (Finset.univ.filter (fun k : Fin m => i + 1 ≤ k.1 ∧ k.1 < i + 1 + fuel')) := by
   ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
   dsimp [k0]; omega
  have hnot : k0 ∉ Finset.univ.filter (fun k : Fin m => i + 1 ≤ k.1 ∧ k.1 < i + 1 + fuel') := by
   simp [k0]
  rw [hfilt, Finset.sum_insert hnot, Finset.sum_insert hnot]
  have hadd1 : u.1 + ((v k0).1 + ∑ k ∈ Finset.univ.filter (fun k : Fin m => i + 1 ≤ k.1 ∧ k.1 < i + 1 + fuel'), (v k).1) =
    u.1 + (v k0).1 + ∑ k ∈ Finset.univ.filter (fun k : Fin m => i + 1 ≤ k.1 ∧ k.1 < i + 1 + fuel'), (v k).1 := by ring
  have hadd2 : u.2 + ((v k0).2 + ∑ k ∈ Finset.univ.filter (fun k : Fin m => i + 1 ≤ k.1 ∧ k.1 < i + 1 + fuel'), (v k).2) =
    u.2 + (v k0).2 + ∑ k ∈ Finset.univ.filter (fun k : Fin m => i + 1 ≤ k.1 ∧ k.1 < i + 1 + fuel'), (v k).2 := by ring
  rw [hadd1, hadd2]
  exact hih
private lemma zdv {m : ℕ} (v : Fin m → V2) (at_ : List Box)
  (skip : Nat → Nat → Bool)
  (hv : ∀ k : Fin m, zek (v k) (at_.getD k.1 ((0, 0), (0, 0))) (zbk : ℝ))
  (l : ℕ) :
  ∀ (fuelR r : ℕ) (acc : Box),
   l ≤ r → r + fuelR ≤ m →
   zek (∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 < r), (v k).1,
       ∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 < r), (v k).2) acc (zbk : ℝ) →
   zav.loopL.loopR at_ skip l r acc fuelR = true →
   ∀ j : ℕ, r ≤ j → j < r + fuelR → skip l j = false →
    ze (∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 ≤ j), (v k).1,
         ∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 ≤ j), (v k).2) ≤ 1 := by
 intro fuelR
 induction fuelR with
 | zero => intro r acc _ _ _ _ j hj1 hj2; omega
 | succ fuelR' ih =>
  intro r acc hlr hrm hacc hok j hj1 hj2 hskip
  have hr : r < m := by omega
  let kr : Fin m := ⟨r, hr⟩
  have hfilt_next : Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 < r + 1) =
    insert kr (Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 < r)) := by
   ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
   dsimp [kr]; omega
  have hnot : kr ∉ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 < r) := by simp [kr]
  have hacc' : zek
    (∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 < r + 1), (v k).1,
     ∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 < r + 1), (v k).2)
    (zeo acc (at_.getD r ((0, 0), (0, 0)))) (zbk : ℝ) := by
   rw [hfilt_next, Finset.sum_insert hnot, Finset.sum_insert hnot]
   have htmp := zfi hacc (hv kr)
   simpa [add_comm] using htmp
  unfold zav.loopL.loopR at hok
  dsimp only at hok
  cases hbad : (!skip l r && !(zb1 (zeo acc (at_.getD r ((0, 0), (0, 0)))) < zfy))
  ·
   rw [hbad] at hok
   rcases eq_or_lt_of_le hj1 with rfl | hlt
   ·
    have hlt_norm : zb1 (zeo acc (at_.getD r ((0, 0), (0, 0)))) < zfy := by
     simp only [hskip, Bool.not_false, Bool.true_and, Bool.not_eq_false', decide_eq_true_eq] at hbad
     exact hbad
    have hfilt_eq : Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 ≤ r) =
      Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 < r + 1) := by
     ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt_eq]
    exact zet hacc' hlt_norm
   · exact ih (r + 1) _ (by omega) (by omega) hacc' (by simpa using hok) j (by omega) (by omega) hskip
  · rw [hbad] at hok; simp at hok
lemma zbo {m : ℕ} (v : Fin m → V2) (at_ : List Box)
  (lo hi : ℕ) (skip : Nat → Nat → Bool)
  (hv : ∀ k : Fin m, zek (v k) (at_.getD k.1 ((0, 0), (0, 0))) (zbk : ℝ))
  (hhi : hi < m)
  (hok : zav at_ lo hi skip = true) :
  ∀ l r : ℕ, lo ≤ l → l ≤ r → r ≤ hi → skip l r = false →
   ze (∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 ≤ r), (v k).1,
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 ≤ r), (v k).2) ≤ 1 := by
 have hL : ∀ (fuelL start : ℕ), start + fuelL = hi + 1 →
   zav.loopL at_ hi skip start fuelL = true →
   ∀ l r : ℕ, start ≤ l → l ≤ r → r ≤ hi → skip l r = false →
    ze (∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 ≤ r), (v k).1,
         ∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 ≤ r), (v k).2) ≤ 1 := by
  intro fuelL
  induction fuelL with
  | zero => intro start hst _ l r h1 h2 h3; omega
  | succ fuelL' ih =>
   intro start hst hokL l r h1 h2 h3 hskip
   unfold zav.loopL at hokL
   cases hr_ok : zav.loopL.loopR at_ skip start start ((0, 0), (0, 0)) (hi + 1 - start)
   · rw [hr_ok] at hokL; simp at hokL
   ·
    rw [hr_ok] at hokL
    rcases eq_or_lt_of_le h1 with rfl | hlt
    ·
     have hemp : Finset.univ.filter (fun k : Fin m => start ≤ k.1 ∧ k.1 < start) = ∅ := by
      ext k; simp
     have hacc0 : zek
       (∑ k ∈ Finset.univ.filter (fun k : Fin m => start ≤ k.1 ∧ k.1 < start), (v k).1,
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => start ≤ k.1 ∧ k.1 < start), (v k).2)
       ((0, 0), (0, 0)) (zbk : ℝ) := by
      rw [hemp, Finset.sum_empty, Finset.sum_empty]; exact zgg _
     exact zdv v at_ skip hv start (hi + 1 - start) start
      ((0, 0), (0, 0)) le_rfl (by omega) hacc0 hr_ok r h2 (by omega) hskip
    · exact ih (start + 1) (by omega) (by simpa using hokL) l r (by omega) h2 h3 hskip
 intro l r h1 h2 h3 hskip
 exact hL (hi + 1 - lo) lo (by omega) hok l r h1 h2 h3 hskip
lemma zdc {m : ℕ} (v : Fin m → V2) (at_ : List Box)
  (lo hi last : ℕ) (skip : Nat → Bool)
  (hv : ∀ k : Fin m, zek (v k) (at_.getD k.1 ((0, 0), (0, 0))) (zbk : ℝ))
  (hlo : lo ≤ hi) (hlast : hi < last) (hlastm : last < m)
  (hok : zcb at_ lo hi last skip = true) :
  ∀ l : ℕ, lo ≤ l → l ≤ hi → skip l = false →
   ze (∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 ≤ last), (v k).1,
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 ≤ last), (v k).2) ≤ 1 := by
 have hbase : zek
   (∑ k ∈ Finset.univ.filter (fun k : Fin m => hi + 1 ≤ k.1 ∧ k.1 ≤ last), (v k).1,
    ∑ k ∈ Finset.univ.filter (fun k : Fin m => hi + 1 ≤ k.1 ∧ k.1 ≤ last), (v k).2)
   (zfr at_ (hi + 1) last) (zbk : ℝ) := by
  have hsr := zgt v at_ hv (last + 1 - (hi + 1)) (hi + 1) ((0, 0), (0, 0)) (0, 0)
   (by omega) (zgg _)
  have hfilt : Finset.univ.filter (fun k : Fin m => hi + 1 ≤ k.1 ∧ k.1 ≤ last) =
    Finset.univ.filter (fun k : Fin m => hi + 1 ≤ k.1 ∧ k.1 < hi + 1 + (last + 1 - (hi + 1))) := by
   ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hfilt]
  simpa [zfr] using hsr
 have hgo : ∀ (fuel cur : ℕ) (acc : Box),
   cur < last → fuel ≤ cur + 1 →
   zek (∑ k ∈ Finset.univ.filter (fun k : Fin m => cur + 1 ≤ k.1 ∧ k.1 ≤ last), (v k).1,
       ∑ k ∈ Finset.univ.filter (fun k : Fin m => cur + 1 ≤ k.1 ∧ k.1 ≤ last), (v k).2)
    acc (zbk : ℝ) →
   zcb.go at_ skip cur acc fuel = true →
   ∀ l : ℕ, cur + 1 - fuel ≤ l → l ≤ cur → skip l = false →
    ze (∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 ≤ last), (v k).1,
         ∑ k ∈ Finset.univ.filter (fun k : Fin m => l ≤ k.1 ∧ k.1 ≤ last), (v k).2) ≤ 1 := by
  intro fuel
  induction fuel with
  | zero => intro cur acc _ _ _ _ l h1 h2; omega
  | succ fuel' ih =>
   intro cur acc hcl hfc hacc hokG l h1 h2 hskip
   have hcm : cur < m := by omega
   let kc : Fin m := ⟨cur, hcm⟩
   have hfilt_next : Finset.univ.filter (fun k : Fin m => cur ≤ k.1 ∧ k.1 ≤ last) =
     insert kc (Finset.univ.filter (fun k : Fin m => cur + 1 ≤ k.1 ∧ k.1 ≤ last)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    dsimp [kc]; omega
   have hnot : kc ∉ Finset.univ.filter (fun k : Fin m => cur + 1 ≤ k.1 ∧ k.1 ≤ last) := by
    simp [kc]
   have hacc' : zek
     (∑ k ∈ Finset.univ.filter (fun k : Fin m => cur ≤ k.1 ∧ k.1 ≤ last), (v k).1,
      ∑ k ∈ Finset.univ.filter (fun k : Fin m => cur ≤ k.1 ∧ k.1 ≤ last), (v k).2)
     (zeo acc (at_.getD cur ((0, 0), (0, 0)))) (zbk : ℝ) := by
    rw [hfilt_next, Finset.sum_insert hnot, Finset.sum_insert hnot]
    simpa [add_comm] using zfi hacc (hv kc)
   unfold zcb.go at hokG
   dsimp only at hokG
   cases hbad : (!skip cur && !(zb1 (zeo acc (at_.getD cur ((0, 0), (0, 0)))) < zfy))
   ·
    rw [hbad] at hokG
    rcases eq_or_lt_of_le h2 with rfl | hlt
    ·
     have hlt_norm : zb1 (zeo acc (at_.getD l ((0, 0), (0, 0)))) < zfy := by
      simp only [hskip, Bool.not_false, Bool.true_and, Bool.not_eq_false', decide_eq_true_eq] at hbad
      exact hbad
     exact zet hacc' hlt_norm
    ·
     have hcur_pos : 1 ≤ cur := by omega
     have hacc'' : zek
       (∑ k ∈ Finset.univ.filter (fun k : Fin m => cur - 1 + 1 ≤ k.1 ∧ k.1 ≤ last), (v k).1,
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => cur - 1 + 1 ≤ k.1 ∧ k.1 ≤ last), (v k).2)
       (zeo acc (at_.getD cur ((0, 0), (0, 0)))) (zbk : ℝ) := by
      simpa [Nat.sub_add_cancel hcur_pos] using hacc'
     exact ih (cur - 1) _ (by omega) (by omega) hacc'' (by simpa using hokG) l (by omega) (by omega) hskip
   · rw [hbad] at hokG; simp at hokG
 intro l h1 h2 hskip
 exact hgo (hi + 1 - lo) hi (zfr at_ (hi + 1) last) hlast (by omega) hbase hok l (by omega) h2 hskip
lemma zez {n : ℕ} (ι : Fin 15 → Fin (n + 1))
  (h3 : zu ι)
  (hFZ2 : ι 0 ≤ ι 5) (hFM : ι 0 < ι 6) (hMT : ι 6 < ι 14)
  (hFU : ι 0 < ι 7) (hUT : ι 7 < ι 14) (hTV : ι 14 < ι 8)
  (t : Fin (n + 1)) :
  let S := Finset.univ.filter (fun k : Fin 15 => t ≤ ι k)
  S = ∅ ∨ S = Finset.univ ∨
  (∃ l r : ℕ, 1 ≤ l ∧ l ≤ r ∧ r ≤ 4 ∧
   Sᶜ = Finset.univ.filter (fun k : Fin 15 => l ≤ k.1 ∧ k.1 ≤ r)) ∨
  (∃ l : ℕ, 1 ≤ l ∧ l ≤ 8 ∧
   S = Finset.univ.filter (fun k : Fin 15 => l ≤ k.1 ∧ k.1 ≤ 14)) ∨
  (∃ l r : ℕ, 8 ≤ l ∧ l ≤ r ∧ r ≤ 13 ∧
   S = Finset.univ.filter (fun k : Fin 15 => l ≤ k.1 ∧ k.1 ≤ r)) := by
 intro S
 by_cases hE : S = ∅
 · exact Or.inl hE
 by_cases hU : S = Finset.univ
 · exact Or.inr (Or.inl hU)
 right; right
 obtain ⟨a, b, hab, hp1, hp2, hp3⟩ := h3
 have ha6 : a.1 < 6 := by
  by_contra hge; push Not at hge
  have := hp1 0 6 (by decide) (by show (6 : Fin 15).1 ≤ a.1; exact hge)
  exact absurd hFM (not_lt_of_ge this)
 have h7b : 7 < b.1 := by
  by_contra hle; push Not at hle
  have := hp3 7 14 (by show b.1 ≤ (7 : Fin 15).1; exact hle) (by decide)
  exact absurd hUT (not_lt_of_ge this)
 by_cases h0 : t ≤ ι 0
 ·
  left
  have hge5 : ∀ k : Fin 15, 5 ≤ k.1 → t ≤ ι k := by
   intro k hk
   by_cases hkb : k ≤ b
   ·
    have hak : a ≤ k := by show a.1 ≤ k.1; omega
    by_cases ha5 : a.1 ≤ 5
    ·
     have h5k := hp2 5 k (by show a.1 ≤ 5; exact ha5) (by show 5 ≤ k.1; exact hk) hkb
     exact h0.trans (hFZ2.trans h5k)
    · omega
   ·
    have hbk : b ≤ k := le_of_not_ge hkb
    have hk14 := hp3 k 14 hbk (Fin.le_last k)
    exact h0.trans (hFM.le.trans (hMT.le.trans hk14))
  have hSc_ne : Sᶜ.Nonempty := by
   rw [Finset.nonempty_iff_ne_empty]
   intro h; exact hU (by rw [← compl_compl S, h]; simp)
  have hSc_sub : ∀ k ∈ Sᶜ, 1 ≤ k.1 ∧ k.1 ≤ 4 := by
   intro k hk
   simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le, S] at hk
   have hne0 : k.1 ≠ 0 := by
    intro he; have hk0 : k = 0 := Fin.ext he; rw [hk0] at hk; exact absurd h0 (not_le_of_gt hk)
   have hlt5 : k.1 < 5 := by
    by_contra hge; push Not at hge
    exact absurd (hge5 k hge) (not_le_of_gt hk)
   omega
  let l := (Sᶜ.min' hSc_ne).1
  let r := (Sᶜ.max' hSc_ne).1
  have hl_mem := Finset.min'_mem Sᶜ hSc_ne
  have hr_mem := Finset.max'_mem Sᶜ hSc_ne
  refine ⟨l, r, (hSc_sub _ hl_mem).1, Finset.min'_le _ _ hr_mem, (hSc_sub _ hr_mem).2, ?_⟩
  ext k
  simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le, S]
  constructor
  ·
   intro hk
   have hkSc : k ∈ Sᶜ := by simp [S, hk]
   exact ⟨Finset.min'_le _ _ hkSc, Finset.le_max' _ _ hkSc⟩
  ·
   intro ⟨hkl, hkr⟩
   have hl_lt : ι (Sᶜ.min' hSc_ne) < t := by simpa [S] using hl_mem
   have hr_lt : ι (Sᶜ.max' hSc_ne) < t := by simpa [S] using hr_mem
   by_cases hka : k ≤ a
   · exact (hp1 (Sᶜ.min' hSc_ne) k hkl hka).trans_lt hl_lt
   ·
    have hak : a ≤ k := le_of_not_ge hka
    have hrb : Sᶜ.max' hSc_ne ≤ b := by show r ≤ b.1; have := (hSc_sub _ hr_mem).2; omega
    exact (hp2 k (Sᶜ.max' hSc_ne) hak hkr hrb).trans_lt hr_lt
 ·
  push Not at h0
  by_cases h14 : t ≤ ι 14
  ·
   right; left
   have h8in : t ≤ ι 8 := h14.trans hTV.le
   have hSne : S.Nonempty := ⟨14, by simp [S, h14]⟩
   let l := (S.min' hSne).1
   have hl_mem := Finset.min'_mem S hSne
   have hl_ge : t ≤ ι (S.min' hSne) := (Finset.mem_filter.mp hl_mem).2
   have hl1 : 1 ≤ l := by
    by_contra hlt; have h0eq : S.min' hSne = 0 := Fin.ext (by omega)
    rw [h0eq] at hl_ge; exact absurd hl_ge (not_le_of_gt h0)
   have hl8 : l ≤ 8 := Finset.min'_le S 8 (by simp [S, h8in])
   refine ⟨l, hl1, hl8, ?_⟩
   ext k
   simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
   constructor
   ·
    intro hk
    exact ⟨Finset.min'_le S k (by simp [S, hk]), Nat.le_of_lt_succ k.2⟩
   ·
    intro ⟨hkl, _⟩
    by_cases hkb : k ≤ b
    ·
     have hal : a ≤ S.min' hSne := by
      by_contra hlt; push Not at hlt
      have := hp1 0 (S.min' hSne) (Fin.zero_le _) hlt.le
      exact absurd (hl_ge.trans this) (not_le_of_gt h0)
     exact hl_ge.trans (hp2 (S.min' hSne) k hal hkl hkb)
    · exact h14.trans (hp3 k 14 (le_of_not_ge hkb) (Fin.le_last k))
  ·
   right; right
   push Not at h14
   have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
   have hS_sub : ∀ k ∈ S, 8 ≤ k.1 ∧ k.1 ≤ 13 := by
    intro k hk
    have htk : t ≤ ι k := (Finset.mem_filter.mp hk).2
    have hne14 : k.1 ≠ 14 := by
     intro he; have hk14 : k = 14 := Fin.ext he; rw [hk14] at htk; exact absurd htk (not_le_of_gt h14)
    have hge8 : 8 ≤ k.1 := by
     by_contra hlt; push Not at hlt
     by_cases hka : k ≤ a
     ·
      have := hp1 0 k (Fin.zero_le _) hka
      exact absurd (htk.trans this) (not_le_of_gt h0)
     ·
      have hak : a ≤ k := le_of_not_ge hka
      have hk7 : k ≤ 7 := by show k.1 ≤ 7; omega
      have h7b' : (7 : Fin 15) ≤ b := by show 7 ≤ b.1; omega
      have := hp2 k 7 hak hk7 h7b'
      exact absurd htk (not_le_of_gt (lt_of_le_of_lt this (hUT.trans h14)))
    omega
   let l := (S.min' hSne).1
   let r := (S.max' hSne).1
   have hl_mem := Finset.min'_mem S hSne
   have hr_mem := Finset.max'_mem S hSne
   refine ⟨l, r, (hS_sub _ hl_mem).1, Finset.min'_le _ _ hr_mem, (hS_sub _ hr_mem).2, ?_⟩
   ext k
   simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
   constructor
   ·
    intro hk
    exact ⟨Finset.min'_le S k (by simp [S, hk]), Finset.le_max' S k (by simp [S, hk])⟩
   ·
    intro ⟨hkl, hkr⟩
    have hl_ge : t ≤ ι (S.min' hSne) := (Finset.mem_filter.mp hl_mem).2
    have hr_ge : t ≤ ι (S.max' hSne) := (Finset.mem_filter.mp hr_mem).2
    by_cases hkb : k ≤ b
    ·
     have hal : a ≤ S.min' hSne := by show a.1 ≤ l; have := (hS_sub _ hl_mem).1; omega
     exact hl_ge.trans (hp2 (S.min' hSne) k hal hkl hkb)
    · exact hr_ge.trans (hp3 k (S.max' hSne) (le_of_not_ge hkb) hkr)
lemma zey {n : ℕ} (ι : Fin 19 → Fin (n + 1))
  (h3 : zu ι)
  (hWF : ι 7 < ι 0) (hFX : ι 0 < ι 8)
  (hFU : ι 0 < ι 10) (hUT : ι 10 < ι 18) (hTV : ι 18 < ι 11)
  (t : Fin (n + 1)) :
  let S := Finset.univ.filter (fun k : Fin 19 => t ≤ ι k)
  S = ∅ ∨ S = Finset.univ ∨
  (∃ l r : ℕ, 1 ≤ l ∧ l ≤ r ∧ r ≤ 7 ∧
   Sᶜ = Finset.univ.filter (fun k : Fin 19 => l ≤ k.1 ∧ k.1 ≤ r)) ∨
  (∃ l : ℕ, 8 ≤ l ∧ l ≤ 11 ∧
   S = Finset.univ.filter (fun k : Fin 19 => l ≤ k.1 ∧ k.1 ≤ 18)) ∨
  (∃ l r : ℕ, 11 ≤ l ∧ l ≤ r ∧ r ≤ 17 ∧
   S = Finset.univ.filter (fun k : Fin 19 => l ≤ k.1 ∧ k.1 ≤ r)) := by
 intro S
 by_cases hE : S = ∅
 · exact Or.inl hE
 by_cases hU : S = Finset.univ
 · exact Or.inr (Or.inl hU)
 right; right
 obtain ⟨a, b, hab, hp1, hp2, hp3⟩ := h3
 have ha8 : a.1 < 8 := by
  by_contra hge; push Not at hge
  have := hp1 0 8 (by decide) (by show (8 : Fin 19).1 ≤ a.1; exact hge)
  exact absurd hFX (not_lt_of_ge this)
 have h10b : 10 < b.1 := by
  by_contra hle; push Not at hle
  have := hp3 10 18 (by show b.1 ≤ (10 : Fin 19).1; exact hle) (by decide)
  exact absurd hUT (not_lt_of_ge this)
 by_cases h0 : t ≤ ι 0
 ·
  left
  have hge8 : ∀ k : Fin 19, 8 ≤ k.1 → t ≤ ι k := by
   intro k hk
   by_cases hkb : k ≤ b
   ·
    have h8k := hp2 8 k (by show a.1 ≤ 8; omega) (by show 8 ≤ k.1; exact hk) hkb
    exact h0.trans (hFX.le.trans h8k)
   ·
    have hk18 := hp3 k 18 (le_of_not_ge hkb) (Fin.le_last k)
    exact h0.trans (hFU.le.trans (hUT.le.trans hk18))
  have hSc_ne : Sᶜ.Nonempty := by
   rw [Finset.nonempty_iff_ne_empty]
   intro h; exact hU (by rw [← compl_compl S, h]; simp)
  have hSc_sub : ∀ k ∈ Sᶜ, 1 ≤ k.1 ∧ k.1 ≤ 7 := by
   intro k hk
   simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le, S] at hk
   have hne0 : k.1 ≠ 0 := by
    intro he; have hk0 : k = 0 := Fin.ext he; rw [hk0] at hk; exact absurd h0 (not_le_of_gt hk)
   have hlt8 : k.1 < 8 := by
    by_contra hge; push Not at hge
    exact absurd (hge8 k hge) (not_le_of_gt hk)
   omega
  let l := (Sᶜ.min' hSc_ne).1
  let r := (Sᶜ.max' hSc_ne).1
  have hl_mem := Finset.min'_mem Sᶜ hSc_ne
  have hr_mem := Finset.max'_mem Sᶜ hSc_ne
  refine ⟨l, r, (hSc_sub _ hl_mem).1, Finset.min'_le _ _ hr_mem, (hSc_sub _ hr_mem).2, ?_⟩
  ext k
  simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le, S]
  constructor
  ·
   intro hk
   have hkSc : k ∈ Sᶜ := by simp [S, hk]
   exact ⟨Finset.min'_le _ _ hkSc, Finset.le_max' _ _ hkSc⟩
  ·
   intro ⟨hkl, hkr⟩
   have hl_lt : ι (Sᶜ.min' hSc_ne) < t := by simpa [S] using hl_mem
   have hr_lt : ι (Sᶜ.max' hSc_ne) < t := by simpa [S] using hr_mem
   by_cases hka : k ≤ a
   · exact (hp1 (Sᶜ.min' hSc_ne) k hkl hka).trans_lt hl_lt
   ·
    have hak : a ≤ k := le_of_not_ge hka
    have hrb : Sᶜ.max' hSc_ne ≤ b := by show r ≤ b.1; have := (hSc_sub _ hr_mem).2; omega
    exact (hp2 k (Sᶜ.max' hSc_ne) hak hkr hrb).trans_lt hr_lt
 ·
  push Not at h0
  by_cases h18 : t ≤ ι 18
  ·
   right; left
   have h11in : t ≤ ι 11 := h18.trans hTV.le
   have hSne : S.Nonempty := ⟨18, by simp [S, h18]⟩
   let l := (S.min' hSne).1
   have hl_mem := Finset.min'_mem S hSne
   have hl_ge : t ≤ ι (S.min' hSne) := (Finset.mem_filter.mp hl_mem).2
   have hl8 : 8 ≤ l := by
    by_contra hlt; push Not at hlt
    by_cases hla : S.min' hSne ≤ a
    ·
     have := hp1 0 (S.min' hSne) (Fin.zero_le _) hla
     exact absurd (hl_ge.trans this) (not_le_of_gt h0)
    ·
     have hal : a ≤ S.min' hSne := le_of_not_ge hla
     have hl7 : S.min' hSne ≤ 7 := by show l ≤ 7; omega
     have h7b : (7 : Fin 19) ≤ b := by show 7 ≤ b.1; omega
     have := hp2 (S.min' hSne) 7 hal hl7 h7b
     exact absurd hl_ge (not_le_of_gt (lt_of_le_of_lt this (hWF.trans h0)))
   have hl11 : l ≤ 11 := Finset.min'_le S 11 (by simp [S, h11in])
   refine ⟨l, hl8, hl11, ?_⟩
   ext k
   simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
   constructor
   ·
    intro hk
    exact ⟨Finset.min'_le S k (by simp [S, hk]), Nat.le_of_lt_succ k.2⟩
   ·
    intro ⟨hkl, _⟩
    by_cases hkb : k ≤ b
    ·
     have hal : a ≤ S.min' hSne := by show a.1 ≤ l; omega
     exact hl_ge.trans (hp2 (S.min' hSne) k hal hkl hkb)
    · exact h18.trans (hp3 k 18 (le_of_not_ge hkb) (Fin.le_last k))
  ·
   right; right
   push Not at h18
   have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
   have hS_sub : ∀ k ∈ S, 11 ≤ k.1 ∧ k.1 ≤ 17 := by
    intro k hk
    have htk : t ≤ ι k := (Finset.mem_filter.mp hk).2
    have hne18 : k.1 ≠ 18 := by
     intro he; have hk18 : k = 18 := Fin.ext he; rw [hk18] at htk; exact absurd htk (not_le_of_gt h18)
    have hge11 : 11 ≤ k.1 := by
     by_contra hlt; push Not at hlt
     by_cases hka : k ≤ a
     ·
      have := hp1 0 k (Fin.zero_le _) hka
      exact absurd (htk.trans this) (not_le_of_gt h0)
     ·
      have hak : a ≤ k := le_of_not_ge hka
      have hk10 : k ≤ 10 := by show k.1 ≤ 10; omega
      have h10b' : (10 : Fin 19) ≤ b := by show 10 ≤ b.1; omega
      have := hp2 k 10 hak hk10 h10b'
      exact absurd htk (not_le_of_gt (lt_of_le_of_lt this (hUT.trans h18)))
    omega
   let l := (S.min' hSne).1
   let r := (S.max' hSne).1
   have hl_mem := Finset.min'_mem S hSne
   have hr_mem := Finset.max'_mem S hSne
   refine ⟨l, r, (hS_sub _ hl_mem).1, Finset.min'_le _ _ hr_mem, (hS_sub _ hr_mem).2, ?_⟩
   ext k
   simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
   constructor
   ·
    intro hk
    exact ⟨Finset.min'_le S k (by simp [S, hk]), Finset.le_max' S k (by simp [S, hk])⟩
   ·
    intro ⟨hkl, hkr⟩
    have hl_ge : t ≤ ι (S.min' hSne) := (Finset.mem_filter.mp hl_mem).2
    have hr_ge : t ≤ ι (S.max' hSne) := (Finset.mem_filter.mp hr_mem).2
    by_cases hkb : k ≤ b
    ·
     have hal : a ≤ S.min' hSne := by show a.1 ≤ l; have := (hS_sub _ hl_mem).1; omega
     exact hl_ge.trans (hp2 (S.min' hSne) k hal hkl hkb)
    · exact hr_ge.trans (hp3 k (S.max' hSne) (le_of_not_ge hkb) hkr)
private lemma zgc {m : ℕ} (v : Fin m → V2) (S : Finset (Fin m))
  (hb1 : ∑ k : Fin m, (v k).1 = 0) (hb2 : ∑ k : Fin m, (v k).2 = 0) :
  ze (∑ k ∈ S, (v k).1, ∑ k ∈ S, (v k).2) =
  ze (∑ k ∈ Sᶜ, (v k).1, ∑ k ∈ Sᶜ, (v k).2) := by
 have h1 : ∑ k ∈ S, (v k).1 + ∑ k ∈ Sᶜ, (v k).1 = 0 := by
  rw [Finset.sum_add_sum_compl, hb1]
 have h2 : ∑ k ∈ S, (v k).2 + ∑ k ∈ Sᶜ, (v k).2 = 0 := by
  rw [Finset.sum_add_sum_compl, hb2]
 have hs1 : ∑ k ∈ S, (v k).1 = -(∑ k ∈ Sᶜ, (v k).1) := by linarith
 have hs2 : ∑ k ∈ S, (v k).2 = -(∑ k ∈ Sᶜ, (v k).2) := by linarith
 unfold ze; rw [hs1, hs2]; ring
lemma zho {n : ℕ} (P : Fin (n + 1) → V2) (hEsc : z5 P)
  (tR : ℝ) (ι : Fin 15 → Fin (n + 1))
  (hatt : ∀ k : Fin 15, dot2 (P (ι k)) (dir1 tR k) = supp P (dir1 tR k))
  (h3 : zu ι)
  (hFZ2 : ι 0 ≤ ι 5) (hFM : ι 0 < ι 6) (hMT : ι 6 < ι 14)
  (hFU : ι 0 < ι 7) (hUT : ι 7 < ι 14) (hTV : ι 14 < ι 8)
  (A B : ℤ) (hAB : -TMAX ≤ A ∧ A ≤ B ∧ B ≤ TMAX)
  (ht : (A : ℝ) / (QT : ℝ) ≤ tR ∧ tR ≤ (B : ℝ) / (QT : ℝ)) :
  ∀ (ct : CalTree1) (constr : List (Nat × Nat)),
   (∀ pq ∈ constr, ∃ (hp : pq.1 < 15) (hq : pq.2 < 15), ι ⟨pq.1, hp⟩ ≤ ι ⟨pq.2, hq⟩) →
   zfs A B constr ct = true →
   Rour ≤ zp P := by
 intro ct
 induction ct with
 | L c =>
  intro constr hcon hok
  unfold zfs zhy at hok
  cases hval' : zf8 c
  · simp [hval'] at hok
  ·
   simp only [hval', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
   rcases hok with ⟨⟨hc1, hc2⟩, hc3⟩
   have hv_sound := zig c hAB ht
   have hbal := zhm tR c
   have hesc := zfl P hEsc tR c hval' ι hatt
   have hled := zch P (z2 tR c) ι 1 (by norm_num) hbal.1 hbal.2 (by
    intro i
    have hcases := zez ι h3 hFZ2 hFM hMT hFU hUT hTV i.succ
    set S := Finset.univ.filter (fun k : Fin 15 => i.succ ≤ ι k)
    rcases hcases with hE | hU | ⟨l, r, hl1, hlr, hr4, hSc⟩ | ⟨l, hl1, hl8, hS⟩ | ⟨l, r, hl8, hlr, hr13, hS⟩
    · rw [hE]; simp [ze]
    · rw [hU, hbal.1, hbal.2]; simp [ze]
    ·
     rw [zgc (z2 tR c) S hbal.1 hbal.2, hSc]
     have hnskip : (constr.any fun (p, q) => !(l ≤ p && p ≤ r) && (l ≤ q && q ≤ r)) = false := by
      rw [List.any_eq_false]
      intro ⟨p, q⟩ hmem
      obtain ⟨hp15, hq15, hle⟩ := hcon (p, q) hmem
      intro hbad
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
       Bool.and_eq_false_iff, decide_eq_false_iff_not] at hbad
      have hq_Sc : (⟨q, hq15⟩ : Fin 15) ∈ Sᶜ := by rw [hSc]; simp [hbad.2]
      have hq_lt : ι ⟨q, hq15⟩ < i.succ := by simpa [S] using hq_Sc
      have hp_notSc : (⟨p, hp15⟩ : Fin 15) ∉ Sᶜ := by
       rw [hSc]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
       intro ⟨h1a, h1b⟩
       rcases hbad.1 with h1 | h1 <;> exact h1 (by assumption)
      have hp_ge : i.succ ≤ ι ⟨p, hp15⟩ := by
       have : (⟨p, hp15⟩ : Fin 15) ∈ S := by simpa using hp_notSc
       exact (Finset.mem_filter.mp this).2
      exact absurd (hp_ge.trans hle) (not_le_of_gt hq_lt)
     have h1 := zbo (z2 tR c) (zhu A B c) 1 4 _ hv_sound (by omega) hc1 l r hl1 hlr hr4 hnskip
     simpa using h1
    ·
     rw [hS]
     have hnskip : (constr.any fun (p, q) => l ≤ p && q < l) = false := by
      rw [List.any_eq_false]
      intro ⟨p, q⟩ hmem
      obtain ⟨hp15, hq15, hle⟩ := hcon (p, q) hmem
      intro hbad
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad
      have hq_lt : ι ⟨q, hq15⟩ < i.succ := by
       have hnot : (⟨q, hq15⟩ : Fin 15) ∉ S := by rw [hS]; simp; omega
       simpa [S] using hnot
      have hp_ge : i.succ ≤ ι ⟨p, hp15⟩ := by
       have hmemS : (⟨p, hp15⟩ : Fin 15) ∈ S := by rw [hS]; simp; omega
       exact (Finset.mem_filter.mp hmemS).2
      exact absurd (hp_ge.trans hle) (not_le_of_gt hq_lt)
     have h1 := zdc (z2 tR c) (zhu A B c) 1 8 14 _ hv_sound (by omega) (by omega) (by omega) hc2 l hl1 hl8 hnskip
     simpa using h1
    ·
     rw [hS]
     have hnskip : (constr.any fun (p, q) => (l ≤ p && p ≤ r) && !(l ≤ q && q ≤ r)) = false := by
      rw [List.any_eq_false]
      intro ⟨p, q⟩ hmem
      obtain ⟨hp15, hq15, hle⟩ := hcon (p, q) hmem
      intro hbad
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
       Bool.and_eq_false_iff, decide_eq_false_iff_not] at hbad
      have hp_ge : i.succ ≤ ι ⟨p, hp15⟩ := by
       have hmemS : (⟨p, hp15⟩ : Fin 15) ∈ S := by rw [hS]; simp [hbad.1]
       exact (Finset.mem_filter.mp hmemS).2
      have hq_lt : ι ⟨q, hq15⟩ < i.succ := by
       have hnot : (⟨q, hq15⟩ : Fin 15) ∉ S := by
        rw [hS]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro ⟨h1a, h1b⟩
        rcases hbad.2 with h1 | h1 <;> exact h1 (by assumption)
       simpa [S] using hnot
      exact absurd (hp_ge.trans hle) (not_le_of_gt hq_lt)
     have h1 := zbo (z2 tR c) (zhu A B c) 8 13 _ hv_sound (by omega) hc3 l r hl8 hlr hr13 hnskip
     simpa using h1)
   linarith
 | S p q l r ihl ihr =>
  intro constr hcon hok
  unfold zfs at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hp15, hq15⟩, hokl⟩, hokr⟩
  rcases le_total (ι ⟨p, hp15⟩) (ι ⟨q, hq15⟩) with hpq | hqp
  ·
   refine ihl ((p, q) :: constr) ?_ hokl
   intro xy hxy
   rcases List.mem_cons.mp hxy with rfl | hmem
   · exact ⟨hp15, hq15, hpq⟩
   · exact hcon xy hmem
  ·
   refine ihr ((q, p) :: constr) ?_ hokr
   intro xy hxy
   rcases List.mem_cons.mp hxy with rfl | hmem
   · exact ⟨hq15, hp15, hqp⟩
   · exact hcon xy hmem
lemma zhp {n : ℕ} (P : Fin (n + 1) → V2) (hEsc : z5 P)
  (tR : ℝ) (ι : Fin 15 → Fin (n + 1))
  (hatt : ∀ k : Fin 15, dot2 (P (ι k)) (dir1 tR k) = supp P (dir1 tR k))
  (h3 : zu ι)
  (hFZ2 : ι 0 ≤ ι 5) (hFM : ι 0 < ι 6) (hMT : ι 6 < ι 14)
  (hFU : ι 0 < ι 7) (hUT : ι 7 < ι 14) (hTV : ι 14 < ι 8) :
  ∀ (bt : BinTree1) (A B : ℤ),
   -TMAX ≤ A ∧ A ≤ B ∧ B ≤ TMAX →
   (A : ℝ) / (QT : ℝ) ≤ tR ∧ tR ≤ (B : ℝ) / (QT : ℝ) →
   zay A B bt = true →
   Rour ≤ zp P := by
 intro bt
 induction bt with
 | L ct =>
  intro A B hAB ht hok
  exact zho P hEsc tR ι hatt h3 hFZ2 hFM hMT hFU hUT hTV A B hAB ht ct []
   (fun _ h => absurd h (List.not_mem_nil)) hok
 | B l r ihl ihr =>
  intro A B hAB ht hok
  unfold zay at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨hM2, hokl⟩, hokr⟩
  set M := (A + B) / 2
  have hAM : A ≤ M := by omega
  have hMB : M ≤ B := by omega
  rcases le_total tR ((M : ℝ) / (QT : ℝ)) with hle | hge
  · exact ihl A M ⟨hAB.1, hAM, hMB.trans hAB.2.2⟩ ⟨ht.1, hle⟩ hokl
  · exact ihr M B ⟨hAB.1.trans hAM, hMB, hAB.2.2⟩ ⟨hge, ht.2⟩ hokr
lemma zg7 {n : ℕ} (P : Fin (n + 1) → V2) (hEsc : z5 P)
  (tR tL : ℝ) (ι : Fin 19 → Fin (n + 1))
  (hatt : ∀ k : Fin 19, dot2 (P (ι k)) (dir2 tR tL k) = supp P (dir2 tR tL k))
  (h3 : zu ι)
  (hWF : ι 7 < ι 0) (hFX : ι 0 < ι 8)
  (hFU : ι 0 < ι 10) (hUT : ι 10 < ι 18) (hTV : ι 18 < ι 11)
  (AR BR AL BL : ℤ) (c : Cal2)
  (hR : -TMAX ≤ AR ∧ AR ≤ BR ∧ BR ≤ TMAX)
  (hL : -TMAX ≤ AL ∧ AL ≤ BL ∧ BL ≤ TMAX)
  (htR : (AR : ℝ) / (QT : ℝ) ≤ tR ∧ tR ≤ (BR : ℝ) / (QT : ℝ))
  (htL : (AL : ℝ) / (QT : ℝ) ≤ tL ∧ tL ≤ (BL : ℝ) / (QT : ℝ))
  (hok : zgr AR BR AL BL c = true) :
  Rour ≤ zp P := by
 unfold zgr at hok
 cases hval' : zf7 c
 · simp [hval'] at hok
 ·
  simp only [hval', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨hc1, hc2⟩, hc3⟩
  have hv_sound := zif c hR hL htR htL
  have hbal := zhl tR tL c
  have hesc := zfk P hEsc tR tL c hval' ι hatt
  have hled := zch P (zbj tR tL c) ι 1 (by norm_num) hbal.1 hbal.2 (by
   intro i
   have hcases := zey ι h3 hWF hFX hFU hUT hTV i.succ
   set S := Finset.univ.filter (fun k : Fin 19 => i.succ ≤ ι k)
   rcases hcases with hE | hU | ⟨l, r, hl1, hlr, hr7, hSc⟩ | ⟨l, hl8, hl11, hS⟩ | ⟨l, r, hl11, hlr, hr17, hS⟩
   · rw [hE]; simp [ze]
   · rw [hU, hbal.1, hbal.2]; simp [ze]
   ·
    rw [zgc (zbj tR tL c) S hbal.1 hbal.2, hSc]
    simpa using zbo (zbj tR tL c) (zht AR BR AL BL c) 1 7 _ hv_sound (by omega) hc1 l r hl1 hlr hr7 rfl
   ·
    rw [hS]
    simpa using zdc (zbj tR tL c) (zht AR BR AL BL c) 8 11 18 _ hv_sound (by omega) (by omega) (by omega) hc2 l hl8 hl11 rfl
   ·
    rw [hS]
    simpa using zbo (zbj tR tL c) (zht AR BR AL BL c) 11 17 _ hv_sound (by omega) hc3 l r hl11 hlr hr17 rfl)
  linarith
lemma zf0 {n : ℕ} (P : Fin (n + 1) → V2) (hEsc : z5 P)
  (tR tL : ℝ) (htRL : tR ≤ tL) (ι : Fin 19 → Fin (n + 1))
  (hatt : ∀ k : Fin 19, dot2 (P (ι k)) (dir2 tR tL k) = supp P (dir2 tR tL k))
  (h3 : zu ι)
  (hWF : ι 7 < ι 0) (hFX : ι 0 < ι 8)
  (hFU : ι 0 < ι 10) (hUT : ι 10 < ι 18) (hTV : ι 18 < ι 11) :
  ∀ (qt : QuadTree2) (AR BR AL BL : ℤ),
   AR < BL →
   -TMAX ≤ AR ∧ AR ≤ BR ∧ BR ≤ TMAX →
   -TMAX ≤ AL ∧ AL ≤ BL ∧ BL ≤ TMAX →
   (AR : ℝ) / (QT : ℝ) ≤ tR ∧ tR ≤ (BR : ℝ) / (QT : ℝ) →
   (AL : ℝ) / (QT : ℝ) ≤ tL ∧ tL ≤ (BL : ℝ) / (QT : ℝ) →
   zw AR BR AL BL qt = true →
   Rour ≤ zp P := by
 have hQTpos : (0 : ℝ) < (QT : ℝ) := by norm_num [QT]
 intro qt
 induction qt with
 | K =>
  intro AR BR AL BL hlt _ _ _ _ hok
  unfold zw at hok
  simp only [decide_eq_true_eq] at hok
  omega
 | L c =>
  intro AR BR AL BL _ hR hL htR htL hok
  exact zg7 P hEsc tR tL ι hatt h3 hWF hFX hFU hUT hTV AR BR AL BL c hR hL htR htL hok
 | Q q00 q01 q10 q11 ih00 ih01 ih10 ih11 =>
  intro AR BR AL BL hARBL hR hL htR htL hok
  unfold zw at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hMR2, hML2⟩, h00⟩, h01⟩, h10⟩, h11⟩
  set MR := (AR + BR) / 2
  set ML := (AL + BL) / 2
  have hR1 : AR ≤ MR := by omega
  have hR2 : MR ≤ BR := by omega
  have hL1 : AL ≤ ML := by omega
  have hL2 : ML ≤ BL := by omega
  rcases le_or_gt tR ((MR : ℝ) / (QT : ℝ)) with hRt | hRt
  ·
   rcases lt_or_ge tL ((ML : ℝ) / (QT : ℝ)) with hLt | hLt
   ·
    have hARML : AR < ML := by
     by_contra hge; push Not at hge
     have : (ML : ℝ) / (QT : ℝ) ≤ (AR : ℝ) / (QT : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hge) hQTpos.le
     linarith
    exact ih00 AR MR AL ML hARML ⟨hR.1, hR1, hR2.trans hR.2.2⟩ ⟨hL.1, hL1, hL2.trans hL.2.2⟩ ⟨htR.1, hRt⟩ ⟨htL.1, hLt.le⟩ h00
   · exact ih01 AR MR ML BL hARBL ⟨hR.1, hR1, hR2.trans hR.2.2⟩ ⟨hL.1.trans hL1, hL2, hL.2.2⟩ ⟨htR.1, hRt⟩ ⟨hLt, htL.2⟩ h01
  ·
   rcases lt_or_ge tL ((ML : ℝ) / (QT : ℝ)) with hLt | hLt
   ·
    have hMRML : MR < ML := by
     by_contra hge; push Not at hge
     have : (ML : ℝ) / (QT : ℝ) ≤ (MR : ℝ) / (QT : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hge) hQTpos.le
     linarith
    exact ih10 MR BR AL ML hMRML ⟨hR.1.trans hR1, hR2, hR.2.2⟩ ⟨hL.1, hL1, hL2.trans hL.2.2⟩ ⟨hRt.le, htR.2⟩ ⟨htL.1, hLt.le⟩ h10
   ·
    have hMRBL : MR < BL := by
     by_contra hge; push Not at hge
     have : (BL : ℝ) / (QT : ℝ) ≤ (MR : ℝ) / (QT : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hge) hQTpos.le
     linarith
    exact ih11 MR BR ML BL hMRBL ⟨hR.1.trans hR1, hR2, hR.2.2⟩ ⟨hL.1.trans hL1, hL2, hL.2.2⟩ ⟨hRt.le, htR.2⟩ ⟨hLt, htL.2⟩ h11
lemma zf4 {n : ℕ} (P : Fin (n + 1) → V2) (hEsc : z5 P)
  (bt : BinTree1) (hbt : zay (-TMAX) TMAX bt = true)
  (tR : ℝ) (htR : -(TMAX : ℝ) / (QT : ℝ) ≤ tR ∧ tR ≤ (TMAX : ℝ) / (QT : ℝ))
  (ι : Fin 15 → Fin (n + 1))
  (hatt : ∀ k : Fin 15, dot2 (P (ι k)) (dir1 tR k) = supp P (dir1 tR k))
  (h3 : zu ι)
  (hFZ2 : ι 0 ≤ ι 5) (hFM : ι 0 < ι 6) (hMT : ι 6 < ι 14)
  (hFU : ι 0 < ι 7) (hUT : ι 7 < ι 14) (hTV : ι 14 < ι 8) :
  Rour ≤ zp P := by
 have hT : -TMAX ≤ TMAX := by decide
 refine zhp P hEsc tR ι hatt h3 hFZ2 hFM hMT hFU hUT hTV bt (-TMAX) TMAX
  ⟨le_rfl, hT, le_rfl⟩ ?_ hbt
 simpa [Int.cast_neg] using htR
private lemma zil (tR tL : ℝ) (k : Fin 19) :
  dir2 tL tR k = zaa (dir2 tR tL k.rev) := by
 fin_cases k <;> (apply Prod.ext <;> (simp [dir2, zaa, Fin.rev]; try ring))
private lemma zb2 {n : ℕ} (P : Fin (n + 1) → V2) :
  zp (fun i => zaa (P i.rev)) = zp P := by
 unfold zp
 let e : Fin n ≃ Fin n := Fin.revPerm
 rw [← Equiv.sum_comp e]
 refine Finset.sum_congr rfl fun i _ => ?_
 have h1 : (e i).castSucc.rev = i.succ := by ext; simp [e, Fin.rev]; omega
 have h2 : (e i).succ.rev = i.castSucc := by ext; simp [e, Fin.rev]; omega
 change zt (zaa (P (e i).castSucc.rev)) (zaa (P (e i).succ.rev)) = _
 rw [h1, h2]
 unfold zt zn ze zaa
 congr 1; ring
private lemma zcm {n : ℕ} (P : Fin (n + 1) → V2) (v : V2) :
  supp (fun i => zaa (P i.rev)) (zaa v) = supp P v := by
 have hdot : ∀ u : V2, dot2 (zaa u) (zaa v) = dot2 u v := fun u => by
  unfold dot2 zaa; ring
 apply le_antisymm
 ·
  rw [supp, Finset.sup'_le_iff]
  intro i _; rw [hdot]; exact zo P v i.rev
 ·
  rw [supp, Finset.sup'_le_iff]
  intro i _
  have h := zo (fun j => zaa (P j.rev)) (zaa v) i.rev
  simpa [hdot] using h
private lemma zd3 {n : ℕ} (P : Fin (n + 1) → V2) (hEsc : z5 P) :
  z5 (fun i => zaa (P i.rev)) := by
 intro u hu
 have hu' : ze (zaa u) = 1 := by unfold ze zaa at *; linarith
 have he := hEsc (zaa u) hu'
 have h1 : zaa (zaa u) = u := by apply Prod.ext <;> dsimp [zaa] <;> ring
 have h2 : zaa (n1 (zaa u)) = n2 u := by apply Prod.ext <;> dsimp [zaa, n1, n2] <;> ring
 have h3 : zaa (n2 (zaa u)) = n1 u := by apply Prod.ext <;> dsimp [zaa, n1, n2] <;> ring
 have hs0 := zcm P (zaa u); rw [h1] at hs0
 have hs1 := zcm P (n1 (zaa u)); rw [h2] at hs1
 have hs2 := zcm P (n2 (zaa u)); rw [h3] at hs2
 rw [hs0, hs1, hs2]; linarith
lemma zf2 {n : ℕ} (P : Fin (n + 1) → V2) (hEsc : z5 P)
  (qt : QuadTree2) (hqt : zw (-TMAX) TMAX (-TMAX) TMAX qt = true)
  (tR tL : ℝ)
  (htR : -(TMAX : ℝ) / (QT : ℝ) ≤ tR ∧ tR ≤ (TMAX : ℝ) / (QT : ℝ))
  (htL : -(TMAX : ℝ) / (QT : ℝ) ≤ tL ∧ tL ≤ (TMAX : ℝ) / (QT : ℝ))
  (ι : Fin 19 → Fin (n + 1))
  (hatt : ∀ k : Fin 19, dot2 (P (ι k)) (dir2 tR tL k) = supp P (dir2 tR tL k))
  (h3 : zu ι)
  (hWF : ι 7 < ι 0) (hFX : ι 0 < ι 8) (hXT : ι 8 < ι 18)
  (hFU : ι 0 < ι 10) (hUT : ι 10 < ι 18) (hTV : ι 18 < ι 11) :
  Rour ≤ zp P := by
 have hT : -TMAX < TMAX := by decide
 rcases le_total tR tL with hle | hge
 ·
  refine zf0 P hEsc tR tL hle ι hatt h3 hWF hFX hFU hUT hTV qt
   (-TMAX) TMAX (-TMAX) TMAX hT ⟨le_rfl, hT.le, le_rfl⟩ ⟨le_rfl, hT.le, le_rfl⟩ ?_ ?_ hqt
  · simpa [Int.cast_neg] using htR
  · simpa [Int.cast_neg] using htL
 ·
  let P' : Fin (n + 1) → V2 := fun i => zaa (P i.rev)
  let ι' : Fin 19 → Fin (n + 1) := fun k => (ι k.rev).rev
  have hEsc' : z5 P' := zd3 P hEsc
  have hatt' : ∀ k : Fin 19, dot2 (P' (ι' k)) (dir2 tL tR k) = supp P' (dir2 tL tR k) := by
   intro k
   rw [zil tR tL k, zcm P (dir2 tR tL k.rev)]
   dsimp [P', ι']
   rw [Fin.rev_rev]
   have hdot : dot2 (zaa (P (ι k.rev))) (zaa (dir2 tR tL k.rev)) =
     dot2 (P (ι k.rev)) (dir2 tR tL k.rev) := by unfold dot2 zaa; ring
   rw [hdot]; exact hatt k.rev
  have h3' : zu ι' := by
   obtain ⟨a, b, hab, hp1, hp2, hp3⟩ := h3
   refine ⟨b.rev, a.rev, Fin.rev_le_rev.mpr hab, ?_, ?_, ?_⟩
   ·
    intro i j hij hjb
    have h1 : b ≤ j.rev := Fin.rev_le_rev.mp (by simpa using hjb)
    have h2 : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    exact Fin.rev_le_rev.mpr (hp3 j.rev i.rev h1 h2)
   ·
    intro i j hbi hij hja
    have h1 : a ≤ j.rev := Fin.rev_le_rev.mp (by simpa using hja)
    have h2 : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    have h3 : i.rev ≤ b := Fin.rev_le_rev.mp (by simpa using hbi)
    exact Fin.rev_le_rev.mpr (hp2 j.rev i.rev h1 h2 h3)
   ·
    intro i j hai hij
    have h1 : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    have h2 : i.rev ≤ a := Fin.rev_le_rev.mp (by simpa using hai)
    exact Fin.rev_le_rev.mpr (hp1 j.rev i.rev h1 h2)
  have hWF' : ι' 7 < ι' 0 := Fin.rev_lt_rev.mpr (by simpa [Fin.rev] using hTV)
  have hFX' : ι' 0 < ι' 8 := Fin.rev_lt_rev.mpr (by simpa [Fin.rev] using hUT)
  have hFU' : ι' 0 < ι' 10 := Fin.rev_lt_rev.mpr (by simpa [Fin.rev] using hXT)
  have hUT' : ι' 10 < ι' 18 := Fin.rev_lt_rev.mpr (by simpa [Fin.rev] using hFX)
  have hTV' : ι' 18 < ι' 11 := Fin.rev_lt_rev.mpr (by simpa [Fin.rev] using hWF)
  have hbound := zf0 P' hEsc' tL tR hge ι' hatt' h3' hWF' hFX' hFU' hUT' hTV' qt
   (-TMAX) TMAX (-TMAX) TMAX hT ⟨le_rfl, hT.le, le_rfl⟩ ⟨le_rfl, hT.le, le_rfl⟩
   (by simpa [Int.cast_neg] using htL) (by simpa [Int.cast_neg] using htR) hqt
  rwa [zb2 P] at hbound
lemma zdx : c0 / (1 + s0) < (TMAX : ℝ) / (QT : ℝ) := by
 have hsq := zfd; have hsp := zbq
 have h1s : 0 < 1 + s0 := by linarith [zb8]
 have hratio : (TMAX : ℝ) / (QT : ℝ) = (98500 : ℝ) / 778463 := by norm_num [TMAX, QT]
 rw [hratio, div_lt_div_iff₀ h1s (by norm_num)]
 unfold c0 s0
 have hne : sqS ≠ 0 := ne_of_gt hsp
 have h1 : (197 / sqS) * 778463 < 98500 * (1 + 766 / sqS) ↔
   197 * 778463 < 98500 * (sqS + 766) := by
  constructor
  · intro h; have := mul_lt_mul_of_pos_right h hsp; field_simp [hne] at this; linarith
  ·
   intro h; rw [show 1 + 766 / sqS = (sqS + 766) / sqS by field_simp [hne]]
   have hdiv := div_lt_div_of_pos_right h hsp
   have e1 : 197 * 778463 / sqS = 197 / sqS * 778463 := by ring
   have e2 : 98500 * (sqS + 766) / sqS = 98500 * ((sqS + 766) / sqS) := by ring
   linarith
 rw [h1]
 have hsq_bound : (197 * 778463 - 98500 * 766 : ℝ) ^ 2 < (98500 * sqS) ^ 2 := by
  rw [mul_pow, hsq]; norm_num
 nlinarith only [hsq_bound, hsp]
lemma zgq : zd (rho0, zm) = c0 / s0 := by
 have hn : zn (rho0, zm) = 1 := by
  unfold zn ze; rw [zbh, Real.sqrt_one]
 unfold zd; rw [hn]; unfold rho0 zm c0 s0
 field_simp [ne_of_gt zbq]; norm_num
lemma zhx : zd (-rho0, zm) = -(c0 / s0) := by
 have hn : zn (-rho0, zm) = 1 := by
  unfold zn ze; have : (-rho0) ^ 2 + zm ^ 2 = 1 := by linarith [zbh]
  rw [this, Real.sqrt_one]
 unfold zd; rw [hn]; unfold rho0 zm c0 s0
 field_simp [ne_of_gt zbq]; norm_num
lemma zen : zd (rho0, -zm) = s0 / c0 := by
 have hn : zn (rho0, -zm) = 1 := by
  unfold zn ze; have : rho0 ^ 2 + (-zm) ^ 2 = 1 := by linarith [zbh]
  rw [this, Real.sqrt_one]
 unfold zd; rw [hn]; unfold rho0 zm c0 s0
 field_simp [ne_of_gt zbq]; norm_num
lemma zfz : zd (-rho0, -zm) = -(s0 / c0) := by
 have hn : zn (-rho0, -zm) = 1 := by
  unfold zn ze; have : (-rho0) ^ 2 + (-zm) ^ 2 = 1 := by linarith [zbh]
  rw [this, Real.sqrt_one]
 unfold zd; rw [hn]; unfold rho0 zm c0 s0
 field_simp [ne_of_gt zbq]; norm_num
lemma zii {C S : ℝ} (hcs : C ^ 2 + S ^ 2 = 1) (hC : 0 < 1 + C) :
  z4 (S / (1 + C)) = C ∧ z3 (S / (1 + C)) = S := by
 have hne : 1 + C ≠ 0 := ne_of_gt hC
 have h1t : 1 + (S / (1 + C)) ^ 2 = 2 / (1 + C) := by
  field_simp [hne]; nlinarith only [hcs]
 constructor
 · unfold z4; rw [h1t]; field_simp [hne]; nlinarith only [hcs]
 · unfold z3; rw [h1t]; field_simp [hne]
theorem zei {n : V2} (hn1 : ze n = 1) (hn_pos : 0 < 1 + n.2)
  (hlo : 0 ≤ zd n) (hhi : zd n ≤ zd (rho0, zm)) :
  ∃ tR : ℝ,
   -(TMAX : ℝ) / (QT : ℝ) ≤ tR ∧ tR ≤ (TMAX : ℝ) / (QT : ℝ) ∧
   s0 ≤ z4 tR ∧ -c0 ≤ z3 tR ∧ z3 tR ≤ c0 ∧
   (c0 * z4 tR - s0 * z3 tR, s0 * z4 tR + c0 * z3 tR) = n := by
 have hn_norm : zn n = 1 := by unfold zn; rw [hn1, Real.sqrt_one]
 set c := zd n
 have hc_eq : c = n.1 / (1 + n.2) := by dsimp [c, zd]; rw [hn_norm]
 have h1c : 1 + c ^ 2 = 2 / (1 + n.2) := by
  rw [hc_eq]; field_simp [ne_of_gt hn_pos]; unfold ze at hn1; nlinarith only [hn1]
 have hn1_c : n.1 = 2 * c / (1 + c ^ 2) := by
  rw [h1c, hc_eq]; field_simp [ne_of_gt hn_pos]
 have hn2_c : n.2 = (1 - c ^ 2) / (1 + c ^ 2) := by
  rw [h1c, hc_eq]; field_simp [ne_of_gt hn_pos]; unfold ze at hn1; nlinarith only [hn1]
 have hc_le : c ≤ c0 / s0 := by rwa [zgq] at hhi
 have h1c_pos : 0 < 1 + c ^ 2 := by positivity
 have hnx_nn : 0 ≤ n.1 := by rw [hn1_c]; positivity
 have hcomb_nn : 0 ≤ rho0 * n.2 - zm * n.1 := by
  have hfac : (1 + c ^ 2) * (rho0 * n.2 - zm * n.1) = 2 * (c0 - s0 * c) * (s0 + c0 * c) := by
   rw [hn1_c, hn2_c, ← zia, ← zc7]
   field_simp [ne_of_gt h1c_pos]; ring
  have h1 : 0 ≤ c0 - s0 * c := by
   have := (le_div_iff₀ zb8).mp hc_le; linarith
  have h2 : 0 ≤ s0 + c0 * c := by nlinarith only [zb8, zdw, hlo]
  nlinarith only [hfac, h1c_pos, h1, h2]
 have hrho_pos : (0 : ℝ) < rho0 := by norm_num [rho0]
 let b : ℝ := n.1 / rho0
 let a : ℝ := (rho0 * n.2 - zm * n.1) / rho0
 have hb_nn : 0 ≤ b := div_nonneg hnx_nn hrho_pos.le
 have ha_nn : 0 ≤ a := div_nonneg hcomb_nn hrho_pos.le
 have hnx_ab : n.1 = rho0 * b := by dsimp [b]; exact (mul_div_cancel₀ _ (ne_of_gt hrho_pos)).symm
 have hny_ab : n.2 = a + zm * b := by dsimp [a, b]; field_simp [ne_of_gt hrho_pos]; ring
 have hab_sq : a ^ 2 + b ^ 2 + 2 * zm * a * b = 1 := by
  unfold ze at hn1
  rw [hnx_ab, hny_ab] at hn1
  linear_combination hn1 - b ^ 2 * zbh
 have hkap_lt : zm < 1 := by norm_num [zm]
 have hkap_pos : 0 < zm := by norm_num [zm]
 have hab_nn : 0 ≤ a * b := mul_nonneg ha_nn hb_nn
 have hab_ge1 : 1 ≤ a + b := by
  have hsq : 1 ≤ (a + b) ^ 2 := by nlinarith only [hab_sq, hab_nn, hkap_lt]
  nlinarith only [hsq, ha_nn, hb_nn]
 have hab_diff_le : -1 ≤ a - b ∧ a - b ≤ 1 := by
  have hsq : (a - b) ^ 2 ≤ 1 := by nlinarith only [hab_sq, hab_nn, hkap_pos]
  constructor <;> nlinarith only [hsq]
 let CR := (a + b) * s0
 let SR := (a - b) * c0
 have hCR_ge : s0 ≤ CR := by dsimp [CR]; nlinarith only [hab_ge1, zb8]
 have hSR_lo : -c0 ≤ SR := by dsimp [SR]; nlinarith only [hab_diff_le.1, zdw]
 have hSR_hi : SR ≤ c0 := by dsimp [SR]; nlinarith only [hab_diff_le.2, zdw]
 have hCS_sq : CR ^ 2 + SR ^ 2 = 1 := by
  dsimp [CR, SR]
  linear_combination (a ^ 2 + b ^ 2) * zad + (2 * a * b) * zc7 + hab_sq
 let tR := SR / (1 + CR)
 have h1CR_pos : 0 < 1 + CR := by linarith [zb8]
 have ⟨htC, htS⟩ := zii hCS_sq h1CR_pos
 have htR_hi : tR ≤ (TMAX : ℝ) / (QT : ℝ) := by
  have h1 : tR ≤ c0 / (1 + s0) := by
   dsimp [tR]
   rw [div_le_div_iff₀ h1CR_pos (by linarith [zb8])]
   nlinarith only [hSR_hi, hCR_ge, zdw, zb8]
  linarith [zdx]
 have htR_lo : -(TMAX : ℝ) / (QT : ℝ) ≤ tR := by
  have h1 : -(c0 / (1 + s0)) ≤ tR := by
   dsimp [tR]
   rw [← neg_div, div_le_div_iff₀ (by linarith [zb8]) h1CR_pos]
   nlinarith only [hSR_lo, hCR_ge, zdw, zb8]
  have h2 := zdx
  linarith [show -(TMAX : ℝ) / (QT : ℝ) = -((TMAX : ℝ) / (QT : ℝ)) by ring]
 refine ⟨tR, htR_lo, htR_hi, by rwa [htC], by rwa [htS], by rwa [htS], ?_⟩
 rw [htC, htS]
 apply Prod.ext
 · dsimp [CR, SR]; rw [hnx_ab]; linear_combination b * zia
 · dsimp [CR, SR]; rw [hny_ab]; linear_combination a * zad + b * zc7
theorem zgw {n : V2} (hn1 : ze n = 1) (hn_pos : 0 < 1 + n.2)
  (hlo : zd (-rho0, zm) ≤ zd n) (hhi : zd n ≤ 0) :
  ∃ tL : ℝ,
   -(TMAX : ℝ) / (QT : ℝ) ≤ tL ∧ tL ≤ (TMAX : ℝ) / (QT : ℝ) ∧
   s0 ≤ z4 tL ∧ -c0 ≤ z3 tL ∧ z3 tL ≤ c0 ∧
   (-c0 * z4 tL + s0 * z3 tL, s0 * z4 tL + c0 * z3 tL) = n := by
 let nr := zaa n
 have hnr1 : ze nr = 1 := by unfold ze nr zaa at *; linarith
 have hnr_pos : 0 < 1 + nr.2 := hn_pos
 have hcw_neg : zd nr = -zd n := by
  have hnn : zn nr = zn n := by unfold zn ze nr zaa; congr 1; ring
  unfold zd; rw [hnn]; dsimp [nr, zaa]; ring
 have hlo' : 0 ≤ zd nr := by linarith
 have hhi' : zd nr ≤ zd (rho0, zm) := by
  rw [zgq]; rw [zhx] at hlo; linarith
 obtain ⟨tL, h1, h2, h3, h4, h5, heq⟩ := zei hnr1 hnr_pos hlo' hhi'
 refine ⟨tL, h1, h2, h3, h4, h5, ?_⟩
 have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
 dsimp [nr, zaa] at hx hy
 apply Prod.ext <;> linarith
lemma zbx {u : V2} (h : ze u = 1) : zn u = 1 := by
 unfold zn; rw [h, Real.sqrt_one]
lemma zce :
  zd (-rho0, -zm) < zd (-s0, -c0) ∧
  zd (-s0, -c0) < zd (-s0, c0) ∧
  zd (-s0, c0) < zd (-rho0, zm) ∧
  zd (-rho0, zm) < zd (0, 1) ∧
  zd (0, 1) < zd (rho0, zm) ∧
  zd (rho0, zm) < zd (s0, c0) ∧
  zd (s0, c0) < zd (s0, -c0) ∧
  zd (s0, -c0) < zd (rho0, -zm) := by
 have hsq := zfd; have hsp := zbq
 have hcs := zad
 have h1 : zn (-s0, -c0) = 1 := zbx (by unfold ze; linarith)
 have h2 : zn (-s0, c0) = 1 := zbx (by unfold ze; linarith)
 have h3 : zn (0, 1) = 1 := zbx (by norm_num [ze])
 have h4 : zn (s0, c0) = 1 := zbx (by unfold ze; linarith)
 have h5 : zn (s0, -c0) = 1 := zbx (by unfold ze; linarith)
 have hcw_01 : zd (0, 1) = 0 := by unfold zd; rw [h3]; norm_num
 have hcw_sc_p : zd (s0, c0) = s0 / (1 + c0) := by unfold zd; rw [h4]
 have hcw_sc_m : zd (s0, -c0) = s0 / (1 - c0) := by unfold zd; rw [h5]; ring
 have hcw_msc_p : zd (-s0, c0) = -(s0 / (1 + c0)) := by unfold zd; rw [h2]; ring
 have hcw_msc_m : zd (-s0, -c0) = -(s0 / (1 - c0)) := by unfold zd; rw [h1]; ring
 have h1pc : 0 < 1 + c0 := by linarith [zdw]
 have h1mc : 0 < 1 - c0 := by linarith [zga]
 have hp1 : 0 < c0 / s0 := div_pos zdw zb8
 have hp2 : c0 / s0 < s0 / (1 + c0) := by
  rw [div_lt_div_iff₀ zb8 h1pc]
  have hc_lt : c0 < 1 / 3 := by
   unfold c0; rw [div_lt_iff₀ hsp]; nlinarith only [hsq, hsp]
  nlinarith only [hcs, hc_lt, zdw]
 have hp3 : s0 / (1 + c0) < s0 / (1 - c0) := by
  rw [div_lt_div_iff₀ h1pc h1mc]; nlinarith only [zb8, zdw]
 have hp4 : s0 / (1 - c0) < s0 / c0 := by
  rw [div_lt_div_iff₀ h1mc zdw]
  have hc_half : c0 < 1 / 2 := by
   unfold c0; rw [div_lt_iff₀ hsp]; nlinarith only [hsq, hsp]
  nlinarith only [zb8, hc_half]
 rw [zfz, zhx, zgq, zen, hcw_01, hcw_sc_p, hcw_sc_m, hcw_msc_p, hcw_msc_m]
 exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
lemma zds {C S : ℝ} (hcs : C ^ 2 + S ^ 2 = 1)
  (hC : s0 ≤ C) (hSlo : -c0 ≤ S) (hShi : S ≤ c0) :
  0 < zn (-C, -S) + (-C, -S).2 ∧
  zd (-s0, -c0) ≤ zd (-C, -S) ∧
  zd (-C, -S) ≤ zd (-s0, c0) := by
 have hCpos : 0 < C := lt_of_lt_of_le zb8 hC
 have h1mS : 0 < 1 - S := by linarith [zga]
 have h1pS : 0 < 1 + S := by linarith [zga]
 have h1mc : 0 < 1 - c0 := by linarith [zga]
 have h1pc : 0 < 1 + c0 := by linarith [zdw]
 have hn : zn (-C, -S) = 1 := zbx (by unfold ze; linarith)
 have h1 : zn (-s0, -c0) = 1 := zbx (by unfold ze; linarith [zad])
 have h2 : zn (-s0, c0) = 1 := zbx (by unfold ze; linarith [zad])
 refine ⟨by rw [hn]; dsimp; linarith, ?_, ?_⟩
 ·
  unfold zd; rw [hn, h1]; dsimp
  have hsq_le : (C / (1 - S)) ^ 2 ≤ (s0 / (1 - c0)) ^ 2 := by
   have hl : (C / (1 - S)) ^ 2 = (1 + S) / (1 - S) := by
    field_simp [ne_of_gt h1mS]; nlinarith only [hcs]
   have hr : (s0 / (1 - c0)) ^ 2 = (1 + c0) / (1 - c0) := by
    field_simp [ne_of_gt h1mc]; nlinarith only [zad]
   rw [hl, hr, div_le_div_iff₀ h1mS h1mc]; nlinarith only [hShi]
  have hl_nn : 0 ≤ C / (1 - S) := div_nonneg hCpos.le h1mS.le
  have hr_nn : 0 ≤ s0 / (1 - c0) := div_nonneg zb8.le h1mc.le
  have hle : C / (1 - S) ≤ s0 / (1 - c0) := by nlinarith only [hsq_le, hl_nn, hr_nn]
  rw [show -s0 / (1 + -c0) = -(s0 / (1 - c0)) by ring, show -C / (1 + -S) = -(C / (1 - S)) by ring]
  linarith
 ·
  unfold zd; rw [hn, h2]; dsimp
  have hsq_ge : (s0 / (1 + c0)) ^ 2 ≤ (C / (1 - S)) ^ 2 := by
   have hl : (s0 / (1 + c0)) ^ 2 = (1 - c0) / (1 + c0) := by
    field_simp [ne_of_gt h1pc]; nlinarith only [zad]
   have hr : (C / (1 - S)) ^ 2 = (1 + S) / (1 - S) := by
    field_simp [ne_of_gt h1mS]; nlinarith only [hcs]
   rw [hl, hr, div_le_div_iff₀ h1pc h1mS]; nlinarith only [hSlo]
  have hl_nn : 0 ≤ s0 / (1 + c0) := div_nonneg zb8.le h1pc.le
  have hr_nn : 0 ≤ C / (1 - S) := div_nonneg hCpos.le h1mS.le
  have hle : s0 / (1 + c0) ≤ C / (1 - S) := by nlinarith only [hsq_ge, hl_nn, hr_nn]
  rw [show -s0 / (1 + c0) = -(s0 / (1 + c0)) by ring, show -C / (1 + -S) = -(C / (1 - S)) by ring]
  linarith
lemma zgx {C S : ℝ} (hcs : C ^ 2 + S ^ 2 = 1)
  (hC : s0 ≤ C) (hSlo : -c0 ≤ S) (hShi : S ≤ c0) :
  0 < zn (C, -S) + (C, -S).2 ∧
  zd (s0, c0) ≤ zd (C, -S) ∧
  zd (C, -S) ≤ zd (s0, -c0) := by
 have ⟨h1, h2, h3⟩ := zds hcs hC hSlo hShi
 have hn1 : zn (C, -S) = zn (-C, -S) := by unfold zn ze; congr 1; ring
 have hneg : zd (C, -S) = -zd (-C, -S) := by unfold zd; rw [hn1]; dsimp; ring
 have hs1 : zd (s0, c0) = -zd (-s0, c0) := by
  have : zn (s0, c0) = zn (-s0, c0) := by unfold zn ze; congr 1; ring
  unfold zd; rw [this]; dsimp; ring
 have hs2 : zd (s0, -c0) = -zd (-s0, -c0) := by
  have : zn (s0, -c0) = zn (-s0, -c0) := by unfold zn ze; congr 1; ring
  unfold zd; rw [this]; dsimp; ring
 exact ⟨by rw [hn1]; exact h1, by linarith, by linarith⟩
lemma zem {C S : ℝ} (hcs : C ^ 2 + S ^ 2 = 1) (hC : s0 ≤ C) :
  let B : V2 := (c0 * C + s0 * S, -s0 * C + c0 * S)
  ze B = 1 ∧
  ((0 < 1 + B.2 ∧ zd (rho0, -zm) ≤ zd B) ∨ B = (0, -1)) := by
 intro B
 have hB1 : ze B = 1 := by
  dsimp [ze, B]
  linear_combination (C ^ 2 + S ^ 2) * zad + hcs
 refine ⟨hB1, ?_⟩
 have h1p_nn : 0 ≤ 1 + B.2 := by
  unfold ze at hB1; nlinarith only [hB1, sq_nonneg B.1, sq_nonneg (B.2 + 1)]
 rcases eq_or_lt_of_le h1p_nn with h0 | hpos
 ·
  right
  have hB2 : B.2 = -1 := by linarith
  have hB1x : B.1 = 0 := by unfold ze at hB1; rw [hB2] at hB1; nlinarith only [hB1, sq_nonneg B.1]
  exact Prod.ext hB1x hB2
 ·
  left
  refine ⟨hpos, ?_⟩
  rw [zen]
  unfold zd; rw [zbx hB1]
  rw [div_le_div_iff₀ zdw hpos]
  have hkey : c0 * B.1 - s0 * (1 + B.2) = C - s0 := by
   dsimp [B]; linear_combination C * zad
  linarith
lemma zhn {C S : ℝ} (hcs : C ^ 2 + S ^ 2 = 1) (hC : s0 ≤ C) :
  let BL : V2 := (-c0 * C - s0 * S, -s0 * C + c0 * S)
  ze BL = 1 ∧
  ((0 < 1 + BL.2 ∧ zd BL ≤ zd (-rho0, -zm)) ∨ BL = (0, -1)) := by
 intro BL
 have ⟨hB1, hdisj⟩ := zem hcs hC
 have hBL_eq : BL = zaa (c0 * C + s0 * S, -s0 * C + c0 * S) := by
  apply Prod.ext <;> dsimp [BL, zaa] <;> ring
 refine ⟨by rw [hBL_eq]; unfold ze zaa; unfold ze at hB1; linarith, ?_⟩
 rcases hdisj with ⟨hpos, hle⟩ | heq
 ·
  left
  refine ⟨by rw [hBL_eq]; exact hpos, ?_⟩
  have hnorm : zn BL = zn (c0 * C + s0 * S, -s0 * C + c0 * S) := by
   rw [hBL_eq]; unfold zn ze zaa; congr 1; ring
  have hcw : zd BL = -zd (c0 * C + s0 * S, -s0 * C + c0 * S) := by
   unfold zd; rw [hnorm, hBL_eq]; dsimp [zaa]; ring
  rw [hcw, zfz]; rw [zen] at hle; linarith
 · right; rw [hBL_eq, heq]; apply Prod.ext <;> dsimp [zaa] <;> ring
lemma zi {m : ℕ} (P : Fin (m + 1) → V2) (W : Fin (m + 1) ≃ Fin (m + 1)) (u : V2) :
  supp (P ∘ W) u = supp P u := by
 apply le_antisymm
 · rw [supp, Finset.sup'_le_iff]; intro k _; exact zo P u (W k)
 ·
  rw [supp, Finset.sup'_le_iff]; intro i _
  have h := zo (P ∘ W) u (W.symm i)
  simpa [Function.comp] using h
lemma zcs {m : ℕ} {P : Fin (m + 1) → V2} {W : Fin (m + 1) ≃ Fin (m + 1)}
  (hW : zbe m (P ∘ W)) :
  dot2 (P (W 0)) (0, -1) = supp P (0, -1) := by
 rw [← zi P W]
 apply le_antisymm (zo (P ∘ W) (0, -1) 0)
 rw [supp, Finset.sup'_le_iff]; intro k _
 have h0 : (P (W 0)).2 = 0 := hW.hy0
 have hk : 0 ≤ (P (W k)).2 := hW.hy_nn k
 dsimp [Function.comp, dot2]; linarith
lemma zbl {m : ℕ} {P : Fin (m + 1) → V2} {W : Fin (m + 1) ≃ Fin (m + 1)}
  (hW : zbe m (P ∘ W)) :
  dot2 (P (W (Fin.last m))) (0, -1) = supp P (0, -1) := by
 rw [← zi P W]
 apply le_antisymm (zo (P ∘ W) (0, -1) (Fin.last m))
 rw [supp, Finset.sup'_le_iff]; intro k _
 have hm : (P (W (Fin.last m))).2 = 0 := hW.hym
 have hk : 0 ≤ (P (W k)).2 := hW.hy_nn k
 dsimp [Function.comp, dot2]; linarith
lemma zgl {m : ℕ} {V : Fin (m + 1) → V2} (hV : zbe m V) :
  0 < supp V (0, 1) := by
 have hm2 : 2 ≤ m := hV.hm
 let j0 : Fin m := ⟨0, by omega⟩
 have hne1 : Fin.last m ≠ j0.castSucc := by
  intro h; have := congrArg Fin.val h; simp [j0] at this; omega
 have hne2 : Fin.last m ≠ j0.succ := by
  intro h; have := congrArg Fin.val h; simp [j0] at this; omega
 have hcr := hV.strict_right j0 (Fin.last m) hne1 hne2
 have hj0c : j0.castSucc = 0 := Fin.ext rfl
 rw [hj0c] at hcr
 unfold zh sub2 at hcr
 have h0 := hV.hy0; have hm := hV.hym; have hx := hV.hx
 rw [h0, hm] at hcr
 have hy1 : 0 < (V j0.succ).2 := by nlinarith
 have hle := zo V (0, 1) j0.succ
 dsimp [dot2] at hle; linarith
lemma zcc {m : ℕ} {V : Fin (m + 1) → V2} (hV : zbe m V) (j : Fin m) :
  dot2 (V j.castSucc) (outN V j) = supp V (outN V j) := by
 apply le_antisymm (zo V (outN V j) j.castSucc)
 rw [supp, Finset.sup'_le_iff]; intro k _; exact zdn hV j k
lemma zcu {m : ℕ} {V : Fin (m + 1) → V2} (hV : zbe m V) (j : Fin m) :
  dot2 (V j.succ) (outN V j) = supp V (outN V j) := by
 rw [zcv]; exact zcc hV j
lemma zf {u : V2} (hx : u.1 ≠ 0) : 0 < zn u + u.2 := by
 have hsq : zn u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by unfold ze; positivity)
 have hnn : 0 ≤ zn u := Real.sqrt_nonneg _
 have h1 : 0 < u.1 ^ 2 := sq_pos_of_ne_zero hx
 nlinarith
lemma zbn (u : V2) : zd (zaa u) = -zd u := by
 have hn : zn (zaa u) = zn u := by unfold zn ze zaa; congr 1; ring
 unfold zd; rw [hn]; dsimp [zaa]; ring
lemma zcf {u v : V2} (hu : 0 < u.1) (hv : 0 < v.1)
  (hcr : u.1 * v.2 < v.1 * u.2) : zd u < zd v := by
 have hnu : 0 < zn u + u.2 := zf (ne_of_gt hu)
 have hnv : 0 < zn v + v.2 := zf (ne_of_gt hv)
 unfold zd; rw [div_lt_div_iff₀ hnu hnv]
 set A := v.1 * zn u; set B := u.1 * zn v
 set C := v.1 * u.2; set D := u.1 * v.2
 have hsqU : zn u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by unfold ze; positivity)
 have hsqV : zn v ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by unfold ze; positivity)
 have hAB : A ^ 2 - B ^ 2 = C ^ 2 - D ^ 2 := by
  dsimp [A, B, C, D]
  linear_combination v.1 ^ 2 * hsqU - u.1 ^ 2 * hsqV
 have hid : ((A + C) - (B + D)) * (A + B) = (C - D) * ((A + C) + (B + D)) := by
  linear_combination hAB
 have hAC : 0 < A + C := by dsimp [A, C]; nlinarith
 have hBD : 0 < B + D := by dsimp [B, D]; nlinarith
 have hApos : 0 < A := mul_pos hv (by nlinarith [Real.sqrt_nonneg (ze u), hsqU])
 have hBpos : 0 < B := mul_pos hu (by nlinarith [Real.sqrt_nonneg (ze v), hsqV])
 have hCD : 0 < C - D := by dsimp [C, D]; linarith
 have hgt : B + D < A + C := by nlinarith only [hid, hAC, hBD, hApos, hBpos, hCD]
 dsimp [A, B, C, D] at hgt; linarith
lemma ze4 :
  zz 0 = (0, -1) ∧ zz 11 = (0, -1) ∧
  zz 5 = (rho0, zm) ∧ zz 6 = (-rho0, zm) ∧
  zz 10 = zaa (zz 1) ∧ zz 9 = zaa (zz 2) ∧
  zz 8 = zaa (zz 3) ∧ zz 7 = zaa (zz 4) ∧
  zz 6 = zaa (zz 5) := by
 have hD : (D12 : ℝ) = 125000 * 625565 * 625565 := by norm_num [D12]
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · apply Prod.ext <;> (unfold zz z9 zau zag; norm_num [D12])
 · apply Prod.ext <;> (unfold zz z9 zau zag; norm_num [D12])
 · apply Prod.ext <;> (unfold zz z9 zau zag rho0 zm; norm_num [D12, MuD, S0Z])
 · apply Prod.ext <;> (unfold zz z9 zau zag rho0 zm; norm_num [D12, MuD, S0Z])
 · apply Prod.ext <;> (unfold zz z9 zau zag zaa; push_cast; ring)
 · apply Prod.ext <;> (unfold zz z9 zau zag zaa; push_cast; ring)
 · apply Prod.ext <;> (unfold zz z9 zau zag zaa; push_cast; ring)
 · apply Prod.ext <;> (unfold zz z9 zau zag zaa; push_cast; ring)
 · apply Prod.ext <;> (unfold zz z9 zau zag zaa; push_cast; ring)
lemma zf1 :
  (∀ j : Fin 10, 0 < zn (zz ⟨10 - j.1, by omega⟩) + (zz ⟨10 - j.1, by omega⟩).2) ∧
  zd (zz 10) < zd (zz 9) ∧
  zd (zz 9) < zd (zz 8) ∧
  zd (zz 8) < zd (zz 7) ∧
  zd (zz 7) < zd (zz 6) ∧
  zd (zz 6) < zd (zz 5) ∧
  zd (zz 5) < zd (zz 4) ∧
  zd (zz 4) < zd (zz 3) ∧
  zd (zz 3) < zd (zz 2) ∧
  zd (zz 2) < zd (zz 1) := by
 have hsp := zbq; have hDp := zhc
 have hx5 : 0 < (zz 5).1 := by unfold zz z9 zau zag; norm_num [D12, MuD, S0Z]
 have hx4 : 0 < (zz 4).1 := by
  unfold zz z9 zau zag; dsimp [MuN, S0Z, D12]; positivity
 have hx3 : 0 < (zz 3).1 := by
  unfold zz z9 zau zag; dsimp [MuN, D12]; positivity
 have hx2 : 0 < (zz 2).1 := by unfold zz z9 zau zag; norm_num [D12, MuD, S0Z]
 have hx1 : 0 < (zz 1).1 := by
  unfold zz z9 zau zag; dsimp [MuN, S0Z, D12]; positivity
 have h54 : zd (zz 5) < zd (zz 4) := by
  apply zcf hx5 hx4
  unfold zz z9 zau zag
  dsimp [MuN, MuD, S0Z, D12]; push_cast
  have : 0 < sqS / ((125000 * 625565 * 625565 : ℝ) ^ 2) := by positivity
  nlinarith
 have h43 : zd (zz 4) < zd (zz 3) := by
  apply zcf hx4 hx3
  unfold zz z9 zau zag
  dsimp [MuN, S0Z, D12]; push_cast
  have : 0 < sqS ^ 2 / ((125000 * 625565 * 625565 : ℝ) ^ 2) := by positivity
  nlinarith
 have h32 : zd (zz 3) < zd (zz 2) := by
  apply zcf hx3 hx2
  unfold zz z9 zau zag
  dsimp [MuN, MuD, S0Z, D12]; push_cast
  have : 0 < sqS / ((125000 * 625565 * 625565 : ℝ) ^ 2) := by positivity
  nlinarith
 have h21 : zd (zz 2) < zd (zz 1) := by
  apply zcf hx2 hx1
  unfold zz z9 zau zag
  dsimp [MuN, MuD, S0Z, D12]; push_cast
  have : 0 < sqS / ((125000 * 625565 * 625565 : ℝ) ^ 2) := by positivity
  nlinarith
 have ⟨_, _, _, _, hr10, hr9, hr8, hr7, hr6⟩ := ze4
 have hcw5_pos : 0 < zd (zz 5) :=
  div_pos hx5 (zf (ne_of_gt hx5))
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h54, h43, h32, h21⟩
 ·
  intro j
  fin_cases j
  · exact zf (by change (zz 10).1 ≠ 0; rw [hr10]; dsimp [zaa]; linarith)
  · exact zf (by change (zz 9).1 ≠ 0; rw [hr9]; dsimp [zaa]; linarith)
  · exact zf (by change (zz 8).1 ≠ 0; rw [hr8]; dsimp [zaa]; linarith)
  · exact zf (by change (zz 7).1 ≠ 0; rw [hr7]; dsimp [zaa]; linarith)
  · exact zf (by change (zz 6).1 ≠ 0; rw [hr6]; dsimp [zaa]; linarith)
  · exact zf (ne_of_gt hx5)
  · exact zf (ne_of_gt hx4)
  · exact zf (ne_of_gt hx3)
  · exact zf (ne_of_gt hx2)
  · exact zf (ne_of_gt hx1)
 · rw [hr10, hr9, zbn, zbn]; linarith
 · rw [hr9, hr8, zbn, zbn]; linarith
 · rw [hr8, hr7, zbn, zbn]; linarith
 · rw [hr7, hr6, zbn, zbn]; linarith
 · rw [hr6, zbn]; linarith
private lemma zdt {N : ℕ} {α : Type*} [Preorder α]
  (f : Fin (N + 1) → α) (hstep : ∀ k : Fin N, f k.castSucc ≤ f k.succ) : Monotone f := by
 intro a b hab
 obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a.1 ≤ b.1 from hab)
 induction d generalizing b with
 | zero =>
  have heq : a = b := Fin.ext (by omega)
  rw [heq]
 | succ d ih =>
  have hlt : a.1 + d < N := by have := b.2; omega
  let prev : Fin (N + 1) := ⟨a.1 + d, by omega⟩
  have h1 : f a ≤ f prev := ih (b := prev) (by show a.1 ≤ a.1 + d; omega) rfl
  have h2 : f prev ≤ f b := by
   have hk := hstep ⟨a.1 + d, hlt⟩
   have hc1 : (⟨a.1 + d, hlt⟩ : Fin N).castSucc = prev := Fin.ext rfl
   have hc2 : (⟨a.1 + d, hlt⟩ : Fin N).succ = b := Fin.ext (by simp [Fin.val_succ]; omega)
   rwa [hc1, hc2] at hk
  exact h1.trans h2
lemma zb7 {m : ℕ} (P : Fin (m + 1) → V2) (hEsc : z5 P)
  (W : Fin (m + 1) ≃ Fin (m + 1)) (hW : zbe m (P ∘ W)) (h3 : zu W)
  (hFZ2 : W 0 ≤ W (zap (P ∘ W) (-rho0, zm)))
  (hZ1T : W (zaq (P ∘ W) (rho0, zm)) ≤ W (Fin.last m))
  (hFT : W 0 < W (Fin.last m))
  (hStrict : (W 0 < W (zaq (P ∘ W) (rho0, zm)) ∧
        W (zap (P ∘ W) (-rho0, zm)) < W (Fin.last m)) ∨
        Monotone W) :
  DR ≤ zp P := by
 have ⟨hpos10, hc10, hc9, hc8, hc7, hc6, hc5, hc4, hc3, hc2⟩ := zf1
 have ⟨ha0, ha11, ha5, ha6, _⟩ := ze4
 let V := P ∘ W
 let κ : Fin 12 → Fin (m + 1) := fun j =>
  match j.1 with
  | 0  => 0
  | 1  => zap V (zz 10)
  | 2  => zap V (zz 9)
  | 3  => zap V (zz 8)
  | 4  => zap V (zz 7)
  | 5  => zap V (zz 6)
  | 6  => zaq V (zz 5)
  | 7  => zaq V (zz 4)
  | 8  => zaq V (zz 3)
  | 9  => zaq V (zz 2)
  | 10 => zaq V (zz 1)
  | _  => Fin.last m
 have hp : ∀ k : Fin 10, 0 < zn (zz ⟨10 - k.1, by omega⟩) + (zz ⟨10 - k.1, by omega⟩).2 := hpos10
 have hstep : ∀ k : Fin 11, κ k.castSucc ≤ κ k.succ := by
  intro k
  fin_cases k
  · exact Fin.zero_le _
  · exact za6 hW (hp 0) (hp 1) hc10.le
  · exact za6 hW (hp 1) (hp 2) hc9.le
  · exact za6 hW (hp 2) (hp 3) hc8.le
  · exact za6 hW (hp 3) (hp 4) hc7.le
  ·
   exact (za6 hW (hp 4) (hp 5) hc6.le).trans
    (zcj V (zz 5) (zai V (zz 5)))
  · exact za9 hW (hp 5) (hp 6) hc5.le
  · exact za9 hW (hp 6) (hp 7) hc4.le
  · exact za9 hW (hp 7) (hp 8) hc3.le
  · exact za9 hW (hp 8) (hp 9) hc2.le
  · exact Fin.le_last _
 have hκ_mono : Monotone κ := zdt κ hstep
 let ι : Fin 12 → Fin (m + 1) := W ∘ κ
 have hatt : ∀ j : Fin 12, dot2 (P (ι j)) (zz j.rev) = supp P (zz j.rev) := by
  intro j
  fin_cases j
  · change dot2 (P (W 0)) (zz 11) = supp P (zz 11); rw [ha11]; exact zcs hW
  ·
   change dot2 (V (zap V (zz 10))) (zz 10) = supp P (zz 10)
   rw [zai, zi]
  ·
   change dot2 (V (zap V (zz 9))) (zz 9) = supp P (zz 9)
   rw [zai, zi]
  ·
   change dot2 (V (zap V (zz 8))) (zz 8) = supp P (zz 8)
   rw [zai, zi]
  ·
   change dot2 (V (zap V (zz 7))) (zz 7) = supp P (zz 7)
   rw [zai, zi]
  ·
   change dot2 (V (zap V (zz 6))) (zz 6) = supp P (zz 6)
   rw [zai, zi]
  ·
   change dot2 (V (zaq V (zz 5))) (zz 5) = supp P (zz 5)
   rw [zak, zi]
  ·
   change dot2 (V (zaq V (zz 4))) (zz 4) = supp P (zz 4)
   rw [zak, zi]
  ·
   change dot2 (V (zaq V (zz 3))) (zz 3) = supp P (zz 3)
   rw [zak, zi]
  ·
   change dot2 (V (zaq V (zz 2))) (zz 2) = supp P (zz 2)
   rw [zak, zi]
  ·
   change dot2 (V (zaq V (zz 1))) (zz 1) = supp P (zz 1)
   rw [zak, zi]
  · change dot2 (P (W (Fin.last m))) (zz 0) = supp P (zz 0); rw [ha0]; exact zbl hW
 have hι0 : ι 0 = W 0 := rfl
 have hι5 : ι 5 = W (zap V (-rho0, zm)) := by change W (zap V (zz 6)) = _; rw [ha6]
 have hι6 : ι 6 = W (zaq V (rho0, zm)) := by change W (zaq V (zz 5)) = _; rw [ha5]
 have hι11 : ι 11 = W (Fin.last m) := rfl
 have h3ι : zu ι := zb5 h3 hκ_mono (by omega)
 have hStrict' : (ι 0 < ι 6 ∧ ι 5 < ι 11) ∨ (∀ i j : Fin 12, i ≤ j → ι i ≤ ι j) := by
  rcases hStrict with ⟨h1, h2⟩ | hmonoW
  · left; rw [hι0, hι6, hι5, hι11]; exact ⟨h1, h2⟩
  · right; intro i j hij; exact hmonoW (hκ_mono hij)
 exact ze9 P hEsc ι hatt h3ι
  (by rw [hι0, hι5]; exact hFZ2)
  (by rw [hι6, hι11]; exact hZ1T)
  (by rw [hι0, hι11]; exact hFT)
  hStrict'
private lemma zb6 {m : ℕ} {W : Fin (m + 1) ≃ Fin (m + 1)}
  (h3 : zu W) (hFT : W 0 < W (Fin.last m)) :
  ∃ a b : Fin (m + 1), a ≤ b ∧ W a = 0 ∧ W b = Fin.last m ∧
   (∀ i j : Fin (m + 1), i ≤ j → j ≤ a → W j ≤ W i) ∧
   (∀ i j : Fin (m + 1), a ≤ i → i ≤ j → j ≤ b → W i ≤ W j) ∧
   (∀ i j : Fin (m + 1), b ≤ i → i ≤ j → W j ≤ W i) := by
 obtain ⟨a, b, hab, hp1, hp2, hp3⟩ := h3
 have ha0 : W a = 0 := by
  let k0 := W.symm 0
  have hk0 : W k0 = 0 := W.apply_symm_apply 0
  by_cases h1 : k0 ≤ a
  · exact le_antisymm ((hp1 k0 a h1 le_rfl).trans_eq hk0) (Fin.zero_le _)
  ·
   by_cases h2 : k0 ≤ b
   · exact le_antisymm ((hp2 a k0 le_rfl (le_of_not_ge h1) h2).trans_eq hk0) (Fin.zero_le _)
   ·
    have hle := hp3 k0 (Fin.last m) (le_of_not_ge h2) (Fin.le_last _)
    rw [hk0] at hle
    have hlast0 : W (Fin.last m) = 0 := le_antisymm hle (Fin.zero_le _)
    rw [hlast0] at hFT; exact absurd hFT (not_lt_of_ge (Fin.zero_le _))
 have hbm : W b = Fin.last m := by
  let km := W.symm (Fin.last m)
  have hkm : W km = Fin.last m := W.apply_symm_apply (Fin.last m)
  by_cases h1 : km ≤ a
  ·
   have hle := hp1 0 km (Fin.zero_le _) h1
   rw [hkm] at hle
   have h0m : W 0 = Fin.last m := le_antisymm (Fin.le_last _) hle
   rw [h0m] at hFT; exact absurd hFT (not_lt_of_ge (Fin.le_last _))
  ·
   by_cases h2 : km ≤ b
   · exact le_antisymm (Fin.le_last _) (hkm ▸ hp2 km b (le_of_not_ge h1) h2 le_rfl)
   · exact le_antisymm (Fin.le_last _) (hkm ▸ hp3 b km le_rfl (le_of_not_ge h2))
 exact ⟨a, b, hab, ha0, hbm, hp1, hp2, hp3⟩
private lemma ze2 {m : ℕ} {V : Fin (m + 1) → V2} (hV : zbe m V) :
  zae (m + 1) (fun k => V k.rev) := by
 have hm2 : 2 ≤ m := hV.hm
 refine ⟨by omega, ?_⟩
 intro r s hsr hssc
 by_cases hrm : r = Fin.last m
 ·
  subst hrm
  have hrev_last : (Fin.last m).rev = 0 := by ext; simp [Fin.rev]
  have hsc_last : zg (Fin.last m) = 0 := by ext; simp [zg]
  have hrev_0 : (0 : Fin (m + 1)).rev = Fin.last m := by ext; simp [Fin.rev]
  rw [hsc_last, hrev_last, hrev_0]
  have hsne0 : s.rev ≠ 0 := by intro h; exact hsr (by simpa using congrArg Fin.rev h)
  have hsnem : s.rev ≠ Fin.last m := by intro h; exact hssc (by rw [hsc_last]; simpa using congrArg Fin.rev h)
  have hys : 0 < (V s.rev).2 := by
   by_contra hle; push Not at hle
   have hy0' : (V s.rev).2 = 0 := le_antisymm hle (hV.hy_nn s.rev)
   have hs_lt : s.rev.1 < m := by
    have := s.rev.2
    have hne : s.rev.1 ≠ m := fun h => hsnem (Fin.ext h)
    omega
   have hs_pos : 0 < s.rev.1 := by
    have hne : s.rev.1 ≠ 0 := fun h => hsne0 (Fin.ext h)
    omega
   by_cases hk1 : s.rev.1 = 1
   ·
    let j0 : Fin m := ⟨0, by omega⟩
    have hcr := hV.strict_right j0 (Fin.last m)
     (by intro h; have := congrArg Fin.val h; simp [j0] at this; omega)
     (by intro h; have := congrArg Fin.val h; simp [j0] at this; omega)
    have hj1 : j0.succ = s.rev := Fin.ext (by change 0 + 1 = s.rev.1; omega)
    have hj0 : j0.castSucc = 0 := Fin.ext rfl
    rw [hj0, hj1] at hcr
    unfold zh sub2 at hcr; rw [hV.hy0, hV.hym, hy0'] at hcr; linarith
   ·
    let j0 : Fin m := ⟨0, by omega⟩
    have hcr0m := hV.strict_right j0 (Fin.last m)
     (by intro h; have := congrArg Fin.val h; simp [j0] at this; omega)
     (by intro h; have := congrArg Fin.val h; simp [j0] at this; omega)
    have hy1 : 0 < (V j0.succ).2 := by
     have hj0 : j0.castSucc = 0 := Fin.ext rfl
     rw [hj0] at hcr0m; unfold zh sub2 at hcr0m
     rw [hV.hy0, hV.hym] at hcr0m; nlinarith [hV.hx]
    have hcr0k := hV.strict_right j0 s.rev
     (by intro h; exact hsne0 (h.trans (Fin.ext rfl)))
     (by intro h; have h1 := congrArg Fin.val h; change s.rev.1 = 0 + 1 at h1; omega)
    have hxk_gt : (V 0).1 < (V s.rev).1 := by
     have hj0 : j0.castSucc = 0 := Fin.ext rfl
     rw [hj0] at hcr0k; unfold zh sub2 at hcr0k
     rw [hV.hy0, hy0'] at hcr0k; nlinarith
    let jk : Fin m := ⟨s.rev.1, hs_lt⟩
    have hcrk0 := hV.strict_right jk 0
     (by intro h; exact hsne0 (Fin.ext (congrArg Fin.val h).symm))
     (by intro h; have := congrArg Fin.val h; simp [jk] at this)
    have hjkc : jk.castSucc = s.rev := Fin.ext rfl
    rw [hjkc] at hcrk0
    unfold zh sub2 at hcrk0; rw [hV.hy0, hy0'] at hcrk0
    have hy_next : 0 ≤ (V jk.succ).2 := hV.hy_nn jk.succ
    nlinarith
  unfold zh sub2; rw [hV.hy0, hV.hym]; nlinarith [hV.hx, hys]
 ·
  have hr_lt : r.1 < m := by have := r.2; have : r.1 ≠ m := fun h => hrm (Fin.ext h); omega
  let j : Fin m := ⟨m - 1 - r.1, by omega⟩
  have h1 : r.rev = j.succ := Fin.ext (by simp [Fin.rev, j]; omega)
  have h2 : (zg r).rev = j.castSucc := Fin.ext (by
   simp [Fin.rev, zg, j, Nat.mod_eq_of_lt (by omega : r.1 + 1 < m + 1)]; omega)
  rw [h1, h2]
  have hne1 : s.rev ≠ j.castSucc := by intro h; exact hssc (by rw [← h2] at h; exact Fin.rev_injective h)
  have hne2 : s.rev ≠ j.succ := by intro h; exact hsr (by rw [← h1] at h; exact Fin.rev_injective h)
  have hcr := hV.strict_right j s.rev hne1 hne2
  unfold zh sub2 at hcr ⊢; linarith
private lemma zfx {m : ℕ} {U : Fin (m + 1) → V2}
  (hC : zae (m + 1) U) :
  ∀ k : Fin (m + 1), ∃ u : V2, ∀ j : Fin (m + 1), j ≠ k → dot2 (U j) u < dot2 (U k) u := by
 have hm3 : 3 ≤ m + 1 := hC.hm
 intro k
 let outE : Fin (m + 1) → V2 := fun r =>
  ((sub2 (U (zg r)) (U r)).2, -(sub2 (U (zg r)) (U r)).1)
 have hout : ∀ r s : Fin (m + 1),
   dot2 (U s) (outE r) - dot2 (U r) (outE r) =
   -zh (sub2 (U (zg r)) (U r)) (sub2 (U s) (U r)) := fun r s => by
  dsimp [dot2, outE, zh, sub2]; ring
 have hout_sc : ∀ r : Fin (m + 1), dot2 (U (zg r)) (outE r) = dot2 (U r) (outE r) := fun r => by
  have h := hout r (zg r); dsimp [zh, sub2] at h; linarith
 have hsp : zg (zaf k) = k := zc8 k
 have hne_pk : zaf k ≠ k := by
  intro h; have h1 := congrArg Fin.val h; dsimp [zaf] at h1
  have hk := k.2
  by_cases h0 : k.1 = 0
  · rw [h0] at h1; simp [Nat.mod_eq_of_lt (by omega : m < m + 1)] at h1; omega
  ·
   have : (k.1 + m) % (m + 1) = k.1 - 1 := by
    rw [show k.1 + m = (k.1 - 1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
   rw [this] at h1; omega
 have hne_ps : zaf k ≠ zg k := by
  intro h; have h1 := congrArg Fin.val h; dsimp [zaf, zg] at h1
  have hk := k.2
  by_cases h0 : k.1 = 0
  · rw [h0] at h1; simp [Nat.mod_eq_of_lt (by omega : m < m + 1), Nat.mod_eq_of_lt (by omega : 1 < m + 1)] at h1; omega
  ·
   have hp : (k.1 + m) % (m + 1) = k.1 - 1 := by
    rw [show k.1 + m = (k.1 - 1) + (m + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
   rw [hp] at h1
   by_cases h2 : k.1 + 1 < m + 1
   · rw [Nat.mod_eq_of_lt h2] at h1; omega
   · rw [show k.1 + 1 = m + 1 by omega, Nat.mod_self] at h1; omega
 have hne_sk : zg k ≠ k := fun h => hne_pk (by
  have := congrArg zaf h; rw [zhi] at this; exact this.symm)
 refine ⟨add2 (outE (zaf k)) (outE k), fun j hjk => ?_⟩
 have h1 : dot2 (U j) (outE (zaf k)) ≤ dot2 (U k) (outE (zaf k)) := by
  by_cases hjp : j = zaf k
  · rw [hjp]; have hsc := hout_sc (zaf k); rw [hsp] at hsc; exact le_of_eq hsc.symm
  ·
   have hlt := hC.strict_left (zaf k) j hjp (by rw [hsp]; exact hjk)
   have heq := hout (zaf k) j
   have hsc := hout_sc (zaf k); rw [hsp] at hsc; linarith
 have h2 : dot2 (U j) (outE k) ≤ dot2 (U k) (outE k) := by
  by_cases hjs : j = zg k
  · rw [hjs, hout_sc]
  ·
   have hlt := hC.strict_left k j hjk hjs
   have heq := hout k j; linarith
 have hstrict : dot2 (U j) (outE (zaf k)) < dot2 (U k) (outE (zaf k)) ∨
   dot2 (U j) (outE k) < dot2 (U k) (outE k) := by
  by_cases hjp : j = zaf k
  ·
   right
   have hlt := hC.strict_left k j hjk (by rw [hjp]; exact hne_ps)
   have heq := hout k j; linarith
  ·
   left
   have hlt := hC.strict_left (zaf k) j hjp (by rw [hsp]; exact hjk)
   have heq := hout (zaf k) j
   have hsc := hout_sc (zaf k); rw [hsp] at hsc; linarith
 have hadd : ∀ x : V2, dot2 x (add2 (outE (zaf k)) (outE k)) =
   dot2 x (outE (zaf k)) + dot2 x (outE k) := fun x => by dsimp [dot2, add2]; ring
 rw [hadd, hadd]
 rcases hstrict with hs | hs <;> linarith
private lemma zco {m : ℕ} (P : Fin (m + 1) → V2)
  (hMin : zat m P)
  (W : Fin (m + 1) ≃ Fin (m + 1)) (hW : zbe m (P ∘ W)) (h3 : zu W)
  (kM : Fin (m + 1)) (h : ℝ) (hh_pos : 0 < h)
  (hMy : (P (W kM)).2 = h) (hy_le : ∀ i : Fin (m + 1), (P i).2 ≤ h)
  (hFM : W 0 < W kM) (hMT : W kM < W (Fin.last m))
  (hT_lt : (W (Fin.last m)).1 < m) :
  (1 + Real.sqrt 2) * h ≤ zp P := by
 obtain ⟨a, b, hab, ha0, hbm, hp1, hp2, hp3⟩ := zb6 h3 (hFM.trans hMT)
 have hFT : W 0 < W (Fin.last m) := hFM.trans hMT
 have hiT_ge2 : 2 ≤ (W (Fin.last m)).1 := by
  have : (W 0).1 < (W kM).1 := hFM; have : (W kM).1 < (W (Fin.last m)).1 := hMT; omega
 let iL1 : Fin (m + 1) := ⟨(W (Fin.last m)).1 - 1, by omega⟩
 let k1_fin : Fin (m + 1) := W.symm iL1
 have hWk1 : W k1_fin = iL1 := W.apply_symm_apply iL1
 have ha_lt_k1 : a < k1_fin := by
  by_contra hle; push Not at hle
  have h1 := hp1 0 k1_fin (Fin.zero_le _) hle
  rw [hWk1] at h1
  have h0_lt : (W 0).1 < iL1.1 := by
   have : (W 0).1 < (W kM).1 := hFM; have : (W kM).1 < (W (Fin.last m)).1 := hMT
   dsimp [iL1]; omega
  exact not_lt_of_ge h1 h0_lt
 have hk1_lt_b : k1_fin < b := by
  by_contra hle; push Not at hle
  have h1 := hp3 k1_fin (Fin.last m) hle (Fin.le_last _)
  rw [hWk1] at h1
  have : iL1.1 < (W (Fin.last m)).1 := by dsimp [iL1]; omega
  exact not_lt_of_ge h1 this
 have hb_lt_m : b.1 < m := by
  by_contra hge; push Not at hge
  have hbe : b = Fin.last m := Fin.ext (by change b.1 = m; have := b.2; omega)
  rw [hbe] at hbm; rw [hbm] at hT_lt; simp at hT_lt
 let k1 : Fin m := ⟨k1_fin.1, by have : k1_fin.1 < b.1 := hk1_lt_b; omega⟩
 have hk1c : k1.castSucc = k1_fin := Fin.ext rfl
 have hk1_eq : (W k1.castSucc).1 + 1 = (W (Fin.last m)).1 := by
  rw [hk1c, hWk1]; dsimp [iL1]; omega
 have hk1_lt : k1.succ ≠ Fin.last m := by
  intro h; have h1 := congrArg Fin.val h
  have : k1_fin.1 < b.1 := hk1_lt_b
  simp [k1, Fin.val_succ] at h1; omega
 have hVisited : ∀ k : Fin (m + 1), k ≤ k1.castSucc ↔ (W k).1 ≤ (W k1.castSucc).1 := by
  intro k; rw [hk1c]
  constructor
  ·
   intro hle
   by_cases hka : k ≤ a
   ·
    have h1 := hp1 0 k (Fin.zero_le _) hka
    have h0lt : (W 0).1 < (W k1_fin).1 := by
     rw [hWk1]; dsimp [iL1]
     have : (W 0).1 < (W kM).1 := hFM; have : (W kM).1 < (W (Fin.last m)).1 := hMT; omega
    have : (W k).1 ≤ (W 0).1 := h1; omega
   · exact hp2 k k1_fin (le_of_not_ge hka) hle hk1_lt_b.le
  ·
   intro hle
   by_contra hgt; push Not at hgt
   by_cases hkb : k ≤ b
   ·
    have hle' := hp2 k1_fin k ha_lt_k1.le hgt.le hkb
    have hne : W k1_fin ≠ W k := fun heq => ne_of_lt hgt (W.injective heq)
    have hlt' : W k1_fin < W k := lt_of_le_of_ne hle' hne
    exact not_lt_of_ge hle hlt'
   ·
    have h1 := hp3 k (Fin.last m) (le_of_not_ge hkb) (Fin.le_last _)
    have : (W k1_fin).1 < (W (Fin.last m)).1 := by rw [hWk1]; dsimp [iL1]; omega
    have : (W (Fin.last m)).1 ≤ (W k).1 := h1; omega
 have hkM_le_k1 : kM ≤ k1.castSucc := by
  rw [hVisited]
  have : (W kM).1 < (W (Fin.last m)).1 := hMT; omega
 have hL2_le_L1 : (P (W k1.succ)).2 ≤ (P (W k1.castSucc)).2 := by
  by_contra hlt; push Not at hlt
  have ho1_neg : (outN (P ∘ W) k1).1 < 0 := by
   dsimp [outN, sub2, Function.comp]; linarith
  have ho_cw : zd (outN (P ∘ W) k1) < zd (0, 1) := by
   have hcw01 : zd (0, 1) = 0 := by
    unfold zd zn ze; norm_num
   rw [hcw01]
   exact div_neg_of_neg_of_pos ho1_neg (za8 hW k1)
  have hattM : dot2 ((P ∘ W) kM) (0, 1) = supp (P ∘ W) (0, 1) := by
   rw [zi]
   apply le_antisymm (zo P (0, 1) (W kM))
   rw [supp, Finset.sup'_le_iff]; intro i _
   dsimp [Function.comp, dot2]; rw [hMy]; linarith [hy_le i]
  have h01p : 0 < zn (0, 1) + ((0, 1) : V2).2 := by unfold zn ze; norm_num
  have hle := zaw hW (za8 hW k1) h01p ho_cw
   (zcu hW k1) hattM
  have : k1.castSucc < k1.succ := Fin.castSucc_lt_succ
  exact not_lt_of_ge (hle.trans hkM_le_k1) this
 have hDet_F_L1_S : ∀ k : Fin (m + 1), k1.castSucc < k →
   0 < det3 (P (W k1.castSucc)) (P (W 0)) (P (W k)) := by
  intro k hkgt
  have hCCW := ze2 hW
  have hExtCCW := zfx hCCW
  have hk1_pos : 0 < k1.castSucc.1 := by
   have hne0 : k1.castSucc ≠ 0 := by
    intro h0; rw [h0] at hkM_le_k1
    have : kM = 0 := le_antisymm hkM_le_k1 (Fin.zero_le _)
    rw [this] at hFM; exact lt_irrefl _ hFM
   have hne0v : k1.castSucc.1 ≠ 0 := fun h => hne0 (Fin.ext h)
   omega
  have hrev : ∀ x : Fin (m + 1), x.rev.1 = m - x.1 := fun x => by
   rw [Fin.val_rev]; have := x.2; omega
  have h1 : zc k1.castSucc.rev (0 : Fin (m + 1)).rev = k1.castSucc.1 := by
   unfold zc; rw [hrev, hrev]
   have hk1lt : k1.castSucc.1 < m + 1 := k1.castSucc.2
   have h0v : (0 : Fin (m + 1)).1 = 0 := rfl
   rw [h0v]
   have : m - 0 + (m + 1) - (m - k1.castSucc.1) = k1.castSucc.1 + (m + 1) := by omega
   rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk1lt]
  have h2 : zc k1.castSucc.rev k.rev = m + 1 - (k.1 - k1.castSucc.1) := by
   unfold zc; rw [hrev, hrev]
   have hklt : k.1 < m + 1 := k.2; have hlt : k1.castSucc.1 < k.1 := hkgt
   have : m - k.1 + (m + 1) - (m - k1.castSucc.1) = m + 1 - (k.1 - k1.castSucc.1) := by omega
   rw [this, Nat.mod_eq_of_lt (by omega)]
  have hpos := zbb (fun x => P (W x.rev)) hCCW hExtCCW
   (a := k1.castSucc.rev) (b := (0 : Fin (m + 1)).rev) (c := k.rev)
   (by rw [h1]; omega)
   (by rw [h1, h2]; have := k.2; have : k1.castSucc.1 < k.1 := hkgt; omega)
  simpa [Fin.rev_rev] using hpos
 exact zdu P hMin W hW kM h hh_pos hMy hy_le hFM hMT hT_lt
  k1 hk1_eq hk1_lt hVisited hDet_F_L1_S hL2_le_L1
  (zax P) (zca P) (zg4 P) (zaj P)
private lemma ze8 {m : ℕ} {P : Fin (m + 1) → V2} (hMin : zat m P) :
  zat m (fun i => zaa (P i.rev)) := by
 refine ⟨zd3 P hMin.1, ?_, ?_⟩
 · intro M hM Q hQ; rw [zb2 P]; exact hMin.2.1 M hM Q hQ
 · intro M hM Q hQ; rw [zb2 P]; exact hMin.2.2 M hM Q hQ
lemma zfj {m : ℕ} (P : Fin (m + 1) → V2)
  (hMin : zat m P)
  (W : Fin (m + 1) ≃ Fin (m + 1)) (hW : zbe m (P ∘ W)) (h3 : zu W)
  (kM : Fin (m + 1)) (h : ℝ) (hh_pos : 0 < h)
  (hMy : (P (W kM)).2 = h) (hy_le : ∀ i : Fin (m + 1), (P i).2 ≤ h)
  (hFM : W 0 < W kM) (hMT : W kM < W (Fin.last m))
  (hNonTerm : 0 < (W 0).1 ∨ (W (Fin.last m)).1 < m) :
  (1 + Real.sqrt 2) * h ≤ zp P := by
 rcases hNonTerm with hF_pos | hT_lt
 ·
  let P' : Fin (m + 1) → V2 := fun i => zaa (P i.rev)
  let W' : Fin (m + 1) ≃ Fin (m + 1) := (Fin.revPerm.trans W).trans Fin.revPerm
  have hW' : zbe m (P' ∘ W') := zgf hW
  have h3' : zu W' := zdd h3
  have hMin' : zat m P' := ze8 hMin
  have hW'app : ∀ k : Fin (m + 1), W' k = (W k.rev).rev := fun _ => rfl
  have hrev0 : (0 : Fin (m + 1)).rev = Fin.last m := Fin.ext (by rw [Fin.val_rev]; simp)
  have hrevm : (Fin.last m).rev = 0 := Fin.ext (by rw [Fin.val_rev]; simp)
  have hW'0 : W' 0 = (W (Fin.last m)).rev := by rw [hW'app, hrev0]
  have hW'm : W' (Fin.last m) = (W 0).rev := by rw [hW'app, hrevm]
  have hW'M : W' kM.rev = (W kM).rev := by
   rw [hW'app, Fin.rev_rev]
  have hMy' : (P' (W' kM.rev)).2 = h := by
   rw [hW'M]; dsimp [P', zaa]; rw [Fin.rev_rev]; exact hMy
  have hy_le' : ∀ i : Fin (m + 1), (P' i).2 ≤ h := fun i => hy_le i.rev
  have hFM' : W' 0 < W' kM.rev := by rw [hW'0, hW'M]; exact Fin.rev_lt_rev.mpr hMT
  have hMT' : W' kM.rev < W' (Fin.last m) := by rw [hW'M, hW'm]; exact Fin.rev_lt_rev.mpr hFM
  have hT_lt' : (W' (Fin.last m)).1 < m := by
   rw [hW'm, Fin.val_rev]; have := (W 0).2; omega
  have hres := zco P' hMin' W' hW' h3' kM.rev h hh_pos hMy' hy_le'
   hFM' hMT' hT_lt'
  rwa [zb2 P] at hres
 · exact zco P hMin W hW h3 kM h hh_pos hMy hy_le hFM hMT hT_lt
private lemma zcx {m : ℕ} {V : Fin (m + 1) → V2} (hV : zbe m V)
  {u : V2} (hup : 0 < zn u + u.2) {k : Fin (m + 1)} (hk : dot2 (V k) u = supp V u)
  (j : Fin m) (hle : k ≤ j.castSucc) :
  zd u ≤ zd (outN V j) := by
 have hk_lt : k.1 < m := by have := j.2; have : k.1 ≤ j.1 := hle; omega
 have h1 := zhe hV hup hk_lt hk
 rcases eq_or_lt_of_le (show k.1 ≤ j.1 from hle) with heq | hlt
 · have : (⟨k.1, hk_lt⟩ : Fin m) = j := Fin.ext heq; rwa [← this]
 · exact h1.trans (zcg hV (by show k.1 < j.1; exact hlt)).le
private lemma zcw {m : ℕ} {V : Fin (m + 1) → V2} (hV : zbe m V)
  {u : V2} (hup : 0 < zn u + u.2) {k : Fin (m + 1)} (hk : dot2 (V k) u = supp V u)
  (j : Fin m) (hle : j.succ ≤ k) :
  zd (outN V j) ≤ zd u := by
 have hk_pos : 0 < k.1 := by have : j.1 + 1 ≤ k.1 := hle; omega
 have h2 := zhd hV hup hk_pos hk
 rcases eq_or_lt_of_le (show j.1 ≤ k.1 - 1 by have : j.1 + 1 ≤ k.1 := hle; omega) with heq | hlt
 · have : j = ⟨k.1 - 1, by have := k.2; omega⟩ := Fin.ext heq; rwa [this]
 · exact (zcg hV (by show j.1 < k.1 - 1; exact hlt)).le.trans h2
private lemma zdb {m : ℕ} {P : Fin (m + 1) → V2}
  {W : Fin (m + 1) ≃ Fin (m + 1)} (hW : zbe m (P ∘ W)) (h3 : zu W)
  {kM : Fin (m + 1)} (hkM : dot2 ((P ∘ W) kM) (0, 1) = supp (P ∘ W) (0, 1))
  (hFM : W 0 < W kM) (hMT : W kM < W (Fin.last m))
  (hTZ1 : W (Fin.last m) < W (zaq (P ∘ W) (rho0, zm))) :
  ∃ (kR : Fin m) (tR : ℝ),
   kM ≤ kR.castSucc ∧ kR.succ ≤ zaq (P ∘ W) (rho0, zm) ∧
   W 0 < W kR.castSucc ∧ W kR.castSucc < W (Fin.last m) ∧ W (Fin.last m) < W kR.succ ∧
   -(TMAX : ℝ) / (QT : ℝ) ≤ tR ∧ tR ≤ (TMAX : ℝ) / (QT : ℝ) ∧
   s0 ≤ z4 tR ∧ -c0 ≤ z3 tR ∧ z3 tR ≤ c0 ∧
   dot2 (P (W kR.castSucc)) (c0 * z4 tR - s0 * z3 tR, s0 * z4 tR + c0 * z3 tR) =
    supp P (c0 * z4 tR - s0 * z3 tR, s0 * z4 tR + c0 * z3 tR) ∧
   dot2 (P (W kR.succ)) (c0 * z4 tR - s0 * z3 tR, s0 * z4 tR + c0 * z3 tR) =
    supp P (c0 * z4 tR - s0 * z3 tR, s0 * z4 tR + c0 * z3 tR) := by
 let V := P ∘ W
 set kZ1 := zaq V (rho0, zm)
 have h01p : 0 < zn (0, 1) + ((0, 1) : V2).2 := by unfold zn ze; norm_num
 have hZ1p : 0 < zn (rho0, zm) + ((rho0, zm) : V2).2 :=
  zf (ne_of_gt zbm)
 have hcw_01_Z1 : zd (0, 1) < zd (rho0, zm) := zce.2.2.2.2.1
 have hkM_le_Z1 : kM ≤ kZ1 := zaw hW h01p hZ1p hcw_01_Z1 hkM (zak V _)
 let SR := Finset.univ.filter (fun k : Fin (m + 1) => kM ≤ k ∧ k ≤ kZ1 ∧ W k < W (Fin.last m))
 have hSR_ne : SR.Nonempty := ⟨kM, by simp [SR, hkM_le_Z1, hMT]⟩
 set uR := SR.max' hSR_ne
 have huR_mem := Finset.mem_filter.mp (show uR ∈ SR from Finset.max'_mem SR hSR_ne)
 have ⟨hkM_le_uR, huR_le_Z1, hWuR_lt⟩ := huR_mem.2
 have huR_lt_Z1 : uR < kZ1 := lt_of_le_of_ne huR_le_Z1 (fun h => by rw [h] at hWuR_lt; exact lt_asymm hWuR_lt hTZ1)
 let kR : Fin m := ⟨uR.1, by have := kZ1.2; have : uR.1 < kZ1.1 := huR_lt_Z1; omega⟩
 have hkRc : kR.castSucc = uR := Fin.ext rfl
 have hkRs_le_Z1 : kR.succ ≤ kZ1 := by show uR.1 + 1 ≤ kZ1.1; have : uR.1 < kZ1.1 := huR_lt_Z1; omega
 have hWkRs_ge : W (Fin.last m) ≤ W kR.succ := by
  by_contra hlt; push Not at hlt
  have hmem : kR.succ ∈ SR := by
   simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and]
   exact ⟨hkM_le_uR.trans (by rw [← hkRc]; exact Fin.castSucc_lt_succ.le), hkRs_le_Z1, hlt⟩
  have hle : kR.succ ≤ uR := Finset.le_max' SR kR.succ hmem
  have : uR.1 + 1 ≤ uR.1 := hle; omega
 have hWkRs_gt : W (Fin.last m) < W kR.succ := lt_of_le_of_ne hWkRs_ge (fun heq => by
  have hm_eq : Fin.last m = kR.succ := W.injective heq
  have hZ1_m : kZ1 = Fin.last m := le_antisymm (Fin.le_last _) (hm_eq ▸ hkRs_le_Z1)
  rw [hZ1_m] at hTZ1; exact lt_irrefl _ hTZ1)
 obtain ⟨a, b, hab, _, _, hp1, hp2, hp3⟩ := zb6 h3 (hFM.trans hMT)
 have ha_lt_kM : a < kM := by
  by_contra hle; push Not at hle
  exact not_lt_of_ge (hp1 0 kM (Fin.zero_le _) hle) hFM
 have hkRc_lt_b : kR.castSucc < b := by
  by_contra hle; push Not at hle
  exact not_lt_of_ge (hp3 kR.castSucc (Fin.last m) hle (Fin.le_last _)) (hkRc.symm ▸ hWuR_lt)
 have hW0_lt_kRc : W 0 < W kR.castSucc :=
  hFM.trans_le (hp2 kM kR.castSucc ha_lt_kM.le (hkRc.symm ▸ hkM_le_uR) hkRc_lt_b.le)
 have ho_p := za8 hW kR
 have ho_lo : 0 ≤ zd (outN V kR) := by
  have hcw01 : zd (0, 1) = 0 := by unfold zd zn ze; norm_num
  rw [← hcw01]; exact zcx hW h01p hkM kR (hkRc.symm ▸ hkM_le_uR)
 have ho_hi : zd (outN V kR) ≤ zd (rho0, zm) :=
  zcw hW hZ1p (zak V _) kR hkRs_le_Z1
 have hon_pos : 0 < zn (outN V kR) := zan ho_p
 let r_inv := 1 / zn (outN V kR)
 have hr_pos : 0 < r_inv := div_pos one_pos hon_pos
 let nR := zas r_inv (outN V kR)
 have ⟨hnR1, hnRp⟩ := zbf ho_p
 have hcw_nR : zd nR = zd (outN V kR) := zbz hr_pos _
 obtain ⟨tR, htR1, htR2, hC, hS1, hS2, hnR_eq⟩ :=
  zei hnR1 hnRp (by rw [hcw_nR]; exact ho_lo) (by rw [hcw_nR]; exact ho_hi)
 refine ⟨kR, tR, hkRc.symm ▸ hkM_le_uR, hkRs_le_Z1, hW0_lt_kRc, hkRc.symm ▸ hWuR_lt, hWkRs_gt,
  htR1, htR2, hC, hS1, hS2, ?_, ?_⟩
 ·
  rw [hnR_eq, ← zi P W]
  exact (zbg V hr_pos kR.castSucc).mpr (zcc hW kR)
 ·
  rw [hnR_eq, ← zi P W]
  exact (zbg V hr_pos kR.succ).mpr (zcu hW kR)
private lemma zfa {m : ℕ} {P : Fin (m + 1) → V2}
  {W : Fin (m + 1) ≃ Fin (m + 1)} (hW : zbe m (P ∘ W)) (h3 : zu W)
  {kM : Fin (m + 1)} (hkM : dot2 ((P ∘ W) kM) (0, 1) = supp (P ∘ W) (0, 1))
  (hFM : W 0 < W kM) (hMT : W kM < W (Fin.last m))
  (hZ2F : W (zap (P ∘ W) (-rho0, zm)) < W 0) :
  ∃ (kL : Fin m) (tL : ℝ),
   zap (P ∘ W) (-rho0, zm) ≤ kL.castSucc ∧ kL.succ ≤ kM ∧
   W kL.castSucc < W 0 ∧ W 0 < W kL.succ ∧ W kL.succ < W (Fin.last m) ∧
   -(TMAX : ℝ) / (QT : ℝ) ≤ tL ∧ tL ≤ (TMAX : ℝ) / (QT : ℝ) ∧
   s0 ≤ z4 tL ∧ -c0 ≤ z3 tL ∧ z3 tL ≤ c0 ∧
   dot2 (P (W kL.castSucc)) (-c0 * z4 tL + s0 * z3 tL, s0 * z4 tL + c0 * z3 tL) =
    supp P (-c0 * z4 tL + s0 * z3 tL, s0 * z4 tL + c0 * z3 tL) ∧
   dot2 (P (W kL.succ)) (-c0 * z4 tL + s0 * z3 tL, s0 * z4 tL + c0 * z3 tL) =
    supp P (-c0 * z4 tL + s0 * z3 tL, s0 * z4 tL + c0 * z3 tL) := by
 let V := P ∘ W
 set kZ2 := zap V (-rho0, zm)
 have h01p : 0 < zn (0, 1) + ((0, 1) : V2).2 := by unfold zn ze; norm_num
 have hZ2p : 0 < zn (-rho0, zm) + ((-rho0, zm) : V2).2 :=
  zf (by linarith [zbm])
 have hcw_Z2_01 : zd (-rho0, zm) < zd (0, 1) := zce.2.2.2.1
 have hkZ2_le_M : kZ2 ≤ kM := zaw hW hZ2p h01p hcw_Z2_01 (zai V _) hkM
 let SL := Finset.univ.filter (fun k : Fin (m + 1) => kZ2 ≤ k ∧ k ≤ kM ∧ W k < W 0)
 have hSL_ne : SL.Nonempty := ⟨kZ2, by simp [SL, hkZ2_le_M, hZ2F]⟩
 set wL := SL.max' hSL_ne
 have hwL_mem := Finset.mem_filter.mp (show wL ∈ SL from Finset.max'_mem SL hSL_ne)
 have ⟨hkZ2_le_wL, hwL_le_M, hWwL_lt⟩ := hwL_mem.2
 have hwL_lt_M : wL < kM := lt_of_le_of_ne hwL_le_M (fun h => by rw [h] at hWwL_lt; exact lt_asymm hWwL_lt hFM)
 let kL : Fin m := ⟨wL.1, by have := kM.2; have : wL.1 < kM.1 := hwL_lt_M; omega⟩
 have hkLc : kL.castSucc = wL := Fin.ext rfl
 have hkLs_le_M : kL.succ ≤ kM := by show wL.1 + 1 ≤ kM.1; have : wL.1 < kM.1 := hwL_lt_M; omega
 have hWkLs_ge : W 0 ≤ W kL.succ := by
  by_contra hlt; push Not at hlt
  have hmem : kL.succ ∈ SL := by
   simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and]
   exact ⟨hkZ2_le_wL.trans (by rw [← hkLc]; exact Fin.castSucc_lt_succ.le), hkLs_le_M, hlt⟩
  have hle : kL.succ ≤ wL := Finset.le_max' SL kL.succ hmem
  have : wL.1 + 1 ≤ wL.1 := hle; omega
 have hWkLs_gt : W 0 < W kL.succ := lt_of_le_of_ne hWkLs_ge (fun heq => by
  have h0_eq : (0 : Fin (m + 1)) = kL.succ := W.injective heq
  have := congrArg Fin.val h0_eq; simp at this)
 obtain ⟨a, b, hab, _, _, hp1, hp2, hp3⟩ := zb6 h3 (hFM.trans hMT)
 have ha_lt_kLs : a < kL.succ := by
  by_contra hle; push Not at hle
  exact not_lt_of_ge (hp1 0 kL.succ (Fin.zero_le _) hle) hWkLs_gt
 have hkM_lt_b : kM < b := by
  by_contra hle; push Not at hle
  exact not_lt_of_ge (hp3 kM (Fin.last m) hle (Fin.le_last _)) hMT
 have hWkLs_lt_T : W kL.succ < W (Fin.last m) :=
  (hp2 kL.succ kM ha_lt_kLs.le hkLs_le_M hkM_lt_b.le).trans_lt hMT
 have ho_p := za8 hW kL
 have ho_lo : zd (-rho0, zm) ≤ zd (outN V kL) :=
  zcx hW hZ2p (zai V _) kL (hkLc.symm ▸ hkZ2_le_wL)
 have ho_hi : zd (outN V kL) ≤ 0 := by
  have hcw01 : zd (0, 1) = 0 := by unfold zd zn ze; norm_num
  rw [← hcw01]; exact zcw hW h01p hkM kL hkLs_le_M
 have hon_pos : 0 < zn (outN V kL) := zan ho_p
 let r_inv := 1 / zn (outN V kL)
 have hr_pos : 0 < r_inv := div_pos one_pos hon_pos
 let nL := zas r_inv (outN V kL)
 have ⟨hnL1, hnLp⟩ := zbf ho_p
 have hcw_nL : zd nL = zd (outN V kL) := zbz hr_pos _
 obtain ⟨tL, htL1, htL2, hC, hS1, hS2, hnL_eq⟩ :=
  zgw hnL1 hnLp (by rw [hcw_nL]; exact ho_lo) (by rw [hcw_nL]; exact ho_hi)
 refine ⟨kL, tL, hkLc.symm ▸ hkZ2_le_wL, hkLs_le_M, hkLc.symm ▸ hWwL_lt, hWkLs_gt, hWkLs_lt_T,
  htL1, htL2, hC, hS1, hS2, ?_, ?_⟩
 ·
  rw [hnL_eq, ← zi P W]
  exact (zbg V hr_pos kL.castSucc).mpr (zcc hW kL)
 ·
  rw [hnL_eq, ← zi P W]
  exact (zbg V hr_pos kL.succ).mpr (zcu hW kL)
lemma zc3 {m : ℕ} (P : Fin (m + 1) → V2) (hEsc : z5 P)
  (bt : BinTree1) (hbt : zay (-TMAX) TMAX bt = true)
  (W : Fin (m + 1) ≃ Fin (m + 1)) (hW : zbe m (P ∘ W)) (h3 : zu W)
  {kM : Fin (m + 1)} (hkM : dot2 ((P ∘ W) kM) (0, 1) = supp (P ∘ W) (0, 1))
  (hFM : W 0 < W kM) (hMT : W kM < W (Fin.last m))
  (hFZ2 : W 0 ≤ W (zap (P ∘ W) (-rho0, zm)))
  (hTZ1 : W (Fin.last m) < W (zaq (P ∘ W) (rho0, zm))) :
  Rour ≤ zp P := by
 let V := P ∘ W
 obtain ⟨kR, tR, hkM_le_R, hkRs_le_Z1, hFU, hUT, hTV, htR1, htR2, hCR, hSR1, hSR2, hatt7, hatt8⟩ :=
  zdb hW h3 hkM hFM hMT hTZ1
 have hcsR := za4 tR
 have ⟨hM3p, hM3lo, hM3hi⟩ := zds hcsR hCR hSR1 hSR2
 have ⟨hBR1, hBR_disj⟩ := zem hcsR hCR
 have hfix := zce
 have hp1 : 0 < zn (-rho0, -zm) + ((-rho0, -zm) : V2).2 :=
  zf (by linarith [zbm])
 have hp2 : 0 < zn (-s0, -c0) + ((-s0, -c0) : V2).2 :=
  zf (by linarith [zb8])
 have hp4 : 0 < zn (-s0, c0) + ((-s0, c0) : V2).2 :=
  zf (by linarith [zb8])
 have hp5 : 0 < zn (-rho0, zm) + ((-rho0, zm) : V2).2 :=
  zf (by linarith [zbm])
 have hp6 : 0 < zn (0, 1) + ((0, 1) : V2).2 := by unfold zn ze; norm_num
 have hp9 : 0 < zn (rho0, zm) + ((rho0, zm) : V2).2 :=
  zf (ne_of_gt zbm)
 have hp10 : 0 < zn (s0, c0) + ((s0, c0) : V2).2 :=
  zf (ne_of_gt zb8)
 have hp11 : 0 < zn (s0, -c0) + ((s0, -c0) : V2).2 :=
  zf (ne_of_gt zb8)
 have hp12 : 0 < zn (rho0, -zm) + ((rho0, -zm) : V2).2 :=
  zf (ne_of_gt zbm)
 have ⟨k13, hk12_le_13, hatt13⟩ : ∃ k13 : Fin (m + 1),
   zaq V (rho0, -zm) ≤ k13 ∧ dot2 (P (W k13)) (dir1 tR 13) = supp P (dir1 tR 13) := by
  rcases hBR_disj with ⟨hpos, hle⟩ | heq
  ·
   refine ⟨zaq V (dir1 tR 13), ?_, ?_⟩
   ·
    have hp13 : 0 < zn (dir1 tR 13) + (dir1 tR 13).2 := by
     change 0 < zn (c0 * z4 tR + s0 * z3 tR, -s0 * z4 tR + c0 * z3 tR) + _
     rw [zbx hBR1]; exact hpos
    exact za9 hW hp12 hp13 hle
   · rw [← zi P W]; exact zak V (dir1 tR 13)
  ·
   refine ⟨Fin.last m, Fin.le_last _, ?_⟩
   change dot2 (P (W (Fin.last m))) (c0 * z4 tR + s0 * z3 tR, -s0 * z4 tR + c0 * z3 tR) =
    supp P (c0 * z4 tR + s0 * z3 tR, -s0 * z4 tR + c0 * z3 tR)
   rw [heq]; exact zbl hW
 let κ : Fin 15 → Fin (m + 1) := fun j =>
  match j.1 with
  | 0  => 0
  | 1  => zap V (dir1 tR 1)
  | 2  => zap V (dir1 tR 2)
  | 3  => zap V (dir1 tR 3)
  | 4  => zap V (dir1 tR 4)
  | 5  => zap V (dir1 tR 5)
  | 6  => kM
  | 7  => kR.castSucc
  | 8  => kR.succ
  | 9  => zaq V (dir1 tR 9)
  | 10 => zaq V (dir1 tR 10)
  | 11 => zaq V (dir1 tR 11)
  | 12 => zaq V (dir1 tR 12)
  | 13 => k13
  | _  => Fin.last m
 have hstep : ∀ k : Fin 14, κ k.castSucc ≤ κ k.succ := by
  intro k; fin_cases k
  · exact Fin.zero_le _
  · exact za6 hW hp1 hp2 hfix.1.le
  · exact za6 hW hp2 hM3p hM3lo
  · exact za6 hW hM3p hp4 hM3hi
  · exact za6 hW hp4 hp5 hfix.2.2.1.le
  · exact zaw hW hp5 hp6 hfix.2.2.2.1 (zai V _) hkM
  · exact hkM_le_R
  · exact Fin.castSucc_lt_succ.le
  · exact hkRs_le_Z1
  · exact za9 hW hp9 hp10 hfix.2.2.2.2.2.1.le
  · exact za9 hW hp10 hp11 hfix.2.2.2.2.2.2.1.le
  · exact za9 hW hp11 hp12 hfix.2.2.2.2.2.2.2.le
  · exact hk12_le_13
  · exact Fin.le_last _
 have hκ_mono : Monotone κ := zdt κ hstep
 let ι : Fin 15 → Fin (m + 1) := W ∘ κ
 have hatt : ∀ k : Fin 15, dot2 (P (ι k)) (dir1 tR k) = supp P (dir1 tR k) := by
  intro k; fin_cases k
  · exact zcs hW
  · change dot2 (V (zap V (dir1 tR 1))) (dir1 tR 1) = supp P (dir1 tR 1); rw [zai, zi]
  · change dot2 (V (zap V (dir1 tR 2))) (dir1 tR 2) = supp P (dir1 tR 2); rw [zai, zi]
  · change dot2 (V (zap V (dir1 tR 3))) (dir1 tR 3) = supp P (dir1 tR 3); rw [zai, zi]
  · change dot2 (V (zap V (dir1 tR 4))) (dir1 tR 4) = supp P (dir1 tR 4); rw [zai, zi]
  · change dot2 (V (zap V (dir1 tR 5))) (dir1 tR 5) = supp P (dir1 tR 5); rw [zai, zi]
  · change dot2 (V kM) (0, 1) = supp P (0, 1); rw [hkM, zi]
  · exact hatt7
  · exact hatt8
  · change dot2 (V (zaq V (dir1 tR 9))) (dir1 tR 9) = supp P (dir1 tR 9); rw [zak, zi]
  · change dot2 (V (zaq V (dir1 tR 10))) (dir1 tR 10) = supp P (dir1 tR 10); rw [zak, zi]
  · change dot2 (V (zaq V (dir1 tR 11))) (dir1 tR 11) = supp P (dir1 tR 11); rw [zak, zi]
  · change dot2 (V (zaq V (dir1 tR 12))) (dir1 tR 12) = supp P (dir1 tR 12); rw [zak, zi]
  · exact hatt13
  · exact zbl hW
 exact zf4 P hEsc bt hbt tR ⟨htR1, htR2⟩ ι hatt
  (zb5 h3 hκ_mono (by omega))
  hFZ2 hFM hMT hFU hUT hTV
lemma ze7 {m : ℕ} (P : Fin (m + 1) → V2) (hEsc : z5 P)
  (qt : QuadTree2) (hqt : zw (-TMAX) TMAX (-TMAX) TMAX qt = true)
  (W : Fin (m + 1) ≃ Fin (m + 1)) (hW : zbe m (P ∘ W)) (h3 : zu W)
  {kM : Fin (m + 1)} (hkM : dot2 ((P ∘ W) kM) (0, 1) = supp (P ∘ W) (0, 1))
  (hFM : W 0 < W kM) (hMT : W kM < W (Fin.last m))
  (hZ2F : W (zap (P ∘ W) (-rho0, zm)) < W 0)
  (hTZ1 : W (Fin.last m) < W (zaq (P ∘ W) (rho0, zm))) :
  Rour ≤ zp P := by
 let V := P ∘ W
 obtain ⟨kR, tR, hkM_le_R, hkRs_le_Z1, hFU, hUT, hTV, htR1, htR2, hCR, hSR1, hSR2, hatt10, hatt11⟩ :=
  zdb hW h3 hkM hFM hMT hTZ1
 obtain ⟨kL, tL, hkZ2_le_L, hkLs_le_M, hWF, hFX, hXT, htL1, htL2, hCL, hSL1, hSL2, hatt7, hatt8⟩ :=
  zfa hW h3 hkM hFM hMT hZ2F
 have hcsR := za4 tR
 have hcsL := za4 tL
 have ⟨hM4p, hM4lo, hM4hi⟩ := zds hcsR hCR hSR1 hSR2
 have ⟨hM14p, hM14lo, hM14hi⟩ := zgx hcsL hCL hSL1 hSL2
 have ⟨hBR1, hBR_disj⟩ := zem hcsR hCR
 have ⟨hBL1, hBL_disj⟩ := zhn hcsL hCL
 have hfix := zce
 have hp2 : 0 < zn (-rho0, -zm) + ((-rho0, -zm) : V2).2 :=
  zf (by linarith [zbm])
 have hp3 : 0 < zn (-s0, -c0) + ((-s0, -c0) : V2).2 :=
  zf (by linarith [zb8])
 have hp5 : 0 < zn (-s0, c0) + ((-s0, c0) : V2).2 :=
  zf (by linarith [zb8])
 have hp6 : 0 < zn (-rho0, zm) + ((-rho0, zm) : V2).2 :=
  zf (by linarith [zbm])
 have hp12 : 0 < zn (rho0, zm) + ((rho0, zm) : V2).2 :=
  zf (ne_of_gt zbm)
 have hp13 : 0 < zn (s0, c0) + ((s0, c0) : V2).2 :=
  zf (ne_of_gt zb8)
 have hp15 : 0 < zn (s0, -c0) + ((s0, -c0) : V2).2 :=
  zf (ne_of_gt zb8)
 have hp16 : 0 < zn (rho0, -zm) + ((rho0, -zm) : V2).2 :=
  zf (ne_of_gt zbm)
 have ⟨k1, hk1_le_2, hatt1⟩ : ∃ k1 : Fin (m + 1),
   k1 ≤ zap V (-rho0, -zm) ∧ dot2 (P (W k1)) (dir2 tR tL 1) = supp P (dir2 tR tL 1) := by
  rcases hBL_disj with ⟨hpos, hle⟩ | heq
  ·
   refine ⟨zap V (dir2 tR tL 1), ?_, ?_⟩
   ·
    have hp1 : 0 < zn (dir2 tR tL 1) + (dir2 tR tL 1).2 := by
     change 0 < zn (-c0 * z4 tL - s0 * z3 tL, -s0 * z4 tL + c0 * z3 tL) + _
     rw [zbx hBL1]; exact hpos
    exact za6 hW hp1 hp2 hle
   · rw [← zi P W]; exact zai V (dir2 tR tL 1)
  ·
   refine ⟨0, Fin.zero_le _, ?_⟩
   change dot2 (P (W 0)) (-c0 * z4 tL - s0 * z3 tL, -s0 * z4 tL + c0 * z3 tL) =
    supp P (-c0 * z4 tL - s0 * z3 tL, -s0 * z4 tL + c0 * z3 tL)
   rw [heq]; exact zcs hW
 have ⟨k17, hk16_le_17, hatt17⟩ : ∃ k17 : Fin (m + 1),
   zaq V (rho0, -zm) ≤ k17 ∧ dot2 (P (W k17)) (dir2 tR tL 17) = supp P (dir2 tR tL 17) := by
  rcases hBR_disj with ⟨hpos, hle⟩ | heq
  ·
   refine ⟨zaq V (dir2 tR tL 17), ?_, ?_⟩
   ·
    have hp17 : 0 < zn (dir2 tR tL 17) + (dir2 tR tL 17).2 := by
     change 0 < zn (c0 * z4 tR + s0 * z3 tR, -s0 * z4 tR + c0 * z3 tR) + _
     rw [zbx hBR1]; exact hpos
    exact za9 hW hp16 hp17 hle
   · rw [← zi P W]; exact zak V (dir2 tR tL 17)
  ·
   refine ⟨Fin.last m, Fin.le_last _, ?_⟩
   change dot2 (P (W (Fin.last m))) (c0 * z4 tR + s0 * z3 tR, -s0 * z4 tR + c0 * z3 tR) =
    supp P (c0 * z4 tR + s0 * z3 tR, -s0 * z4 tR + c0 * z3 tR)
   rw [heq]; exact zbl hW
 let κ : Fin 19 → Fin (m + 1) := fun j =>
  match j.1 with
  | 0  => 0
  | 1  => k1
  | 2  => zap V (dir2 tR tL 2)
  | 3  => zap V (dir2 tR tL 3)
  | 4  => zap V (dir2 tR tL 4)
  | 5  => zap V (dir2 tR tL 5)
  | 6  => zap V (dir2 tR tL 6)
  | 7  => kL.castSucc
  | 8  => kL.succ
  | 9  => kM
  | 10 => kR.castSucc
  | 11 => kR.succ
  | 12 => zaq V (dir2 tR tL 12)
  | 13 => zaq V (dir2 tR tL 13)
  | 14 => zaq V (dir2 tR tL 14)
  | 15 => zaq V (dir2 tR tL 15)
  | 16 => zaq V (dir2 tR tL 16)
  | 17 => k17
  | _  => Fin.last m
 have hstep : ∀ k : Fin 18, κ k.castSucc ≤ κ k.succ := by
  intro k; fin_cases k
  · exact Fin.zero_le _
  · exact hk1_le_2
  · exact za6 hW hp2 hp3 hfix.1.le
  · exact za6 hW hp3 hM4p hM4lo
  · exact za6 hW hM4p hp5 hM4hi
  · exact za6 hW hp5 hp6 hfix.2.2.1.le
  · exact hkZ2_le_L
  · exact Fin.castSucc_lt_succ.le
  · exact hkLs_le_M
  · exact hkM_le_R
  · exact Fin.castSucc_lt_succ.le
  · exact hkRs_le_Z1
  · exact za9 hW hp12 hp13 hfix.2.2.2.2.2.1.le
  · exact za9 hW hp13 hM14p hM14lo
  · exact za9 hW hM14p hp15 hM14hi
  · exact za9 hW hp15 hp16 hfix.2.2.2.2.2.2.2.le
  · exact hk16_le_17
  · exact Fin.le_last _
 have hκ_mono : Monotone κ := zdt κ hstep
 let ι : Fin 19 → Fin (m + 1) := W ∘ κ
 have hatt : ∀ k : Fin 19, dot2 (P (ι k)) (dir2 tR tL k) = supp P (dir2 tR tL k) := by
  intro k; rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · exact zcs hW
  · exact hatt1
  · change dot2 (V (zap V (dir2 tR tL 2))) (dir2 tR tL 2) = supp P (dir2 tR tL 2); rw [zai, zi]
  · change dot2 (V (zap V (dir2 tR tL 3))) (dir2 tR tL 3) = supp P (dir2 tR tL 3); rw [zai, zi]
  · change dot2 (V (zap V (dir2 tR tL 4))) (dir2 tR tL 4) = supp P (dir2 tR tL 4); rw [zai, zi]
  · change dot2 (V (zap V (dir2 tR tL 5))) (dir2 tR tL 5) = supp P (dir2 tR tL 5); rw [zai, zi]
  · change dot2 (V (zap V (dir2 tR tL 6))) (dir2 tR tL 6) = supp P (dir2 tR tL 6); rw [zai, zi]
  · exact hatt7
  · exact hatt8
  · change dot2 (V kM) (0, 1) = supp P (0, 1); rw [hkM, zi]
  · exact hatt10
  · exact hatt11
  · change dot2 (V (zaq V (dir2 tR tL 12))) (dir2 tR tL 12) = supp P (dir2 tR tL 12); rw [zak, zi]
  · change dot2 (V (zaq V (dir2 tR tL 13))) (dir2 tR tL 13) = supp P (dir2 tR tL 13); rw [zak, zi]
  · change dot2 (V (zaq V (dir2 tR tL 14))) (dir2 tR tL 14) = supp P (dir2 tR tL 14); rw [zak, zi]
  · change dot2 (V (zaq V (dir2 tR tL 15))) (dir2 tR tL 15) = supp P (dir2 tR tL 15); rw [zak, zi]
  · change dot2 (V (zaq V (dir2 tR tL 16))) (dir2 tR tL 16) = supp P (dir2 tR tL 16); rw [zak, zi]
  · exact hatt17
  · exact zbl hW
 exact zf2 P hEsc qt hqt tR tL ⟨htR1, htR2⟩ ⟨htL1, htL2⟩ ι hatt
  (zb5 h3 hκ_mono (by omega))
  hWF hFX hXT hFU hUT hTV
private lemma zd7 {m : ℕ} (P : Fin (m + 1) → V2) (hEsc : z5 P)
  (hLen : zp P < Rour)
  (W : Fin (m + 1) ≃ Fin (m + 1)) (hW : zbe m (P ∘ W))
  {kM : Fin (m + 1)} (h : ℝ)
  (hMy : (P (W kM)).2 = h) (hy_le : ∀ i : Fin (m + 1), (P i).2 ≤ h)
  (hTwoGap : (1 + Real.sqrt 2) * h ≤ zp P)
  (hFM : W 0 < W kM) (hMT : W kM < W (Fin.last m))
  {iB : Fin (m + 1)} (hB : dot2 (P iB) (-rho0, zm) = supp P (-rho0, zm)) :
  iB < W (Fin.last m) := by
 let dx : ℝ := supp P (-rho0, zm) / rho0
 let Q : Fin (m + 1) → V2 := fun i => add2 (P i) (dx, 0)
 have hQEsc : z5 Q := zgj P (dx, 0) hEsc
 have hQLen : zp Q < Rour := by rwa [zer]
 have hQTwoGap : (1 + Real.sqrt 2) * h ≤ zp Q := by rwa [zer]
 have hQy : ∀ i : Fin (m + 1), 0 ≤ (Q i).2 ∧ (Q i).2 ≤ h := fun i => by
  dsimp [Q, add2]; rw [add_zero]
  exact ⟨by simpa [Function.comp] using hW.hy_nn (W.symm i), hy_le i⟩
 have hQleft : ∀ i : Fin (m + 1), A0 * (Q i).2 ≤ (Q i).1 := by
  intro i
  have h1 := zo P (-rho0, zm) i
  dsimp [Q, add2, dot2, dx] at h1 ⊢; rw [add_zero]
  have hA0 : A0 = zm / rho0 := by norm_num [A0, zm, rho0]
  rw [hA0, div_mul_eq_mul_div, ← sub_nonneg]
  have h2 : (P i).1 + supp P (-rho0, zm) / rho0 - zm * (P i).2 / rho0 =
    (supp P (-rho0, zm) - (-rho0 * (P i).1 + zm * (P i).2)) / rho0 := by
   field_simp [ne_of_gt zbm]; ring
  rw [h2]; exact div_nonneg (by linarith) zbm.le
 have hQBx : (Q iB).1 = A0 * (Q iB).2 := by
  dsimp [Q, add2, dx]; rw [add_zero]
  have hA0 : A0 = zm / rho0 := by norm_num [A0, zm, rho0]
  rw [hA0]; dsimp [dot2] at hB
  field_simp [ne_of_gt zbm]; linarith
 have hQFy : (Q (W 0)).2 = 0 := by dsimp [Q, add2]; rw [add_zero]; exact hW.hy0
 have hQTy : (Q (W (Fin.last m))).2 = 0 := by dsimp [Q, add2]; rw [add_zero]; exact hW.hym
 have hQFTx : (Q (W 0)).1 ≤ (Q (W (Fin.last m))).1 := by
  have h := hW.hx; dsimp [Function.comp] at h; dsimp [Q, add2]; linarith
 have hQMy : (Q (W kM)).2 = h := by dsimp [Q, add2]; rw [add_zero]; exact hMy
 exact zf3 Q h hQEsc hQLen hQTwoGap hQy hQleft
  (W 0) (W kM) (W (Fin.last m)) iB hFM hMT hQFy hQTy hQFTx hQMy hQBx
private lemma zec {m : ℕ} (P : Fin (m + 1) → V2)
  (W : Fin (m + 1) ≃ Fin (m + 1)) (u : V2) :
  let P' : Fin (m + 1) → V2 := fun i => zaa (P i.rev)
  let W' : Fin (m + 1) ≃ Fin (m + 1) := (Fin.revPerm.trans W).trans Fin.revPerm
  zap (P' ∘ W') (zaa u) = (zaq (P ∘ W) u).rev := by
 intro P' W'
 have hW'app : ∀ k : Fin (m + 1), W' k = (W k.rev).rev := fun _ => rfl
 have hdot : ∀ k : Fin (m + 1), dot2 ((P' ∘ W') k) (zaa u) = dot2 ((P ∘ W) k.rev) u := by
  intro k; change dot2 (zaa (P (W' k).rev)) (zaa u) = _
  rw [hW'app, Fin.rev_rev]; dsimp [Function.comp, dot2, zaa]; ring
 have hsup : supp (P' ∘ W') (zaa u) = supp (P ∘ W) u := by
  rw [zi, zi, zcm]
 apply le_antisymm
 ·
  apply zcz
  rw [hdot, Fin.rev_rev, hsup]; exact zak (P ∘ W) u
 ·
  have h1 := zai (P' ∘ W') (zaa u)
  rw [hdot, hsup] at h1
  have h2 := zcj (P ∘ W) u h1
  simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr h2
private lemma zed {m : ℕ} (P : Fin (m + 1) → V2)
  (W : Fin (m + 1) ≃ Fin (m + 1)) (u : V2) :
  let P' : Fin (m + 1) → V2 := fun i => zaa (P i.rev)
  let W' : Fin (m + 1) ≃ Fin (m + 1) := (Fin.revPerm.trans W).trans Fin.revPerm
  zaq (P' ∘ W') (zaa u) = (zap (P ∘ W) u).rev := by
 intro P' W'
 have hW'app : ∀ k : Fin (m + 1), W' k = (W k.rev).rev := fun _ => rfl
 have hdot : ∀ k : Fin (m + 1), dot2 ((P' ∘ W') k) (zaa u) = dot2 ((P ∘ W) k.rev) u := by
  intro k; change dot2 (zaa (P (W' k).rev)) (zaa u) = _
  rw [hW'app, Fin.rev_rev]; dsimp [Function.comp, dot2, zaa]; ring
 have hsup : supp (P' ∘ W') (zaa u) = supp (P ∘ W) u := by
  rw [zi, zi, zcm]
 apply le_antisymm
 ·
  have h1 := zak (P' ∘ W') (zaa u)
  rw [hdot, hsup] at h1
  have h2 := zcz (P ∘ W) u h1
  simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr h2
 ·
  apply zcj
  rw [hdot, Fin.rev_rev, hsup]; exact zai (P ∘ W) u
theorem zd8 {m : ℕ} (P : Fin (m + 1) → V2) (hMin : zat m P)
  (bt : BinTree1) (hbt : zay (-TMAX) TMAX bt = true)
  (qt : QuadTree2) (hqt : zw (-TMAX) TMAX (-TMAX) TMAX qt = true)
  (W : Fin (m + 1) ≃ Fin (m + 1)) (hW : zbe m (P ∘ W)) (h3 : zu W)
  (kM : Fin (m + 1)) (hkM : dot2 ((P ∘ W) kM) (0, 1) = supp (P ∘ W) (0, 1))
  (hFM : W 0 < W kM) (hMT : W kM < W (Fin.last m))
  (hNonTerm : 0 < (W 0).1 ∨ (W (Fin.last m)).1 < m) :
  Rour ≤ zp P := by
 by_contra hLen; push Not at hLen
 let V := P ∘ W
 let h : ℝ := (P (W kM)).2
 have hh_pos : 0 < h := by
  have hs := zgl hW
  dsimp [dot2, Function.comp] at hkM; dsimp [h]; linarith
 have hy_le : ∀ i : Fin (m + 1), (P i).2 ≤ h := by
  intro i
  have h1 := zo P (0, 1) i
  rw [← zi P W] at h1
  dsimp [dot2, Function.comp] at hkM h1; dsimp [h]; linarith
 have hTwoGap := zfj P hMin W hW h3 kM h hh_pos rfl hy_le hFM hMT hNonTerm
 let kZ2 := zap V (-rho0, zm)
 let kZ1 := zaq V (rho0, zm)
 have hZ2_lt_T : W kZ2 < W (Fin.last m) :=
  zd7 P hMin.1 hLen W hW h rfl hy_le hTwoGap hFM hMT
   (by rw [← zi P W]; exact zai V (-rho0, zm))
 let P' : Fin (m + 1) → V2 := fun i => zaa (P i.rev)
 let W' : Fin (m + 1) ≃ Fin (m + 1) := (Fin.revPerm.trans W).trans Fin.revPerm
 have hW' : zbe m (P' ∘ W') := zgf hW
 have h3' : zu W' := zdd h3
 have hEsc' : z5 P' := zd3 P hMin.1
 have hW'app : ∀ k : Fin (m + 1), W' k = (W k.rev).rev := fun _ => rfl
 have hrev0 : (0 : Fin (m + 1)).rev = Fin.last m := Fin.ext (by rw [Fin.val_rev]; simp)
 have hrevm : (Fin.last m).rev = 0 := Fin.ext (by rw [Fin.val_rev]; simp)
 have hW'0 : W' 0 = (W (Fin.last m)).rev := by rw [hW'app, hrev0]
 have hW'm : W' (Fin.last m) = (W 0).rev := by rw [hW'app, hrevm]
 have hW'M : W' kM.rev = (W kM).rev := by rw [hW'app, Fin.rev_rev]
 have hFM' : W' 0 < W' kM.rev := by rw [hW'0, hW'M]; exact Fin.rev_lt_rev.mpr hMT
 have hMT' : W' kM.rev < W' (Fin.last m) := by rw [hW'M, hW'm]; exact Fin.rev_lt_rev.mpr hFM
 have hF_lt_Z1 : W 0 < W kZ1 := by
  have hB' : dot2 (P' (W kZ1).rev) (-rho0, zm) = supp P' (-rho0, zm) := by
   have href : (-rho0, zm) = zaa (rho0, zm) := rfl
   rw [href, zcm]
   dsimp [P', dot2, zaa]; rw [Fin.rev_rev]
   have ha := zak V (rho0, zm)
   rw [zi] at ha
   dsimp [V, Function.comp, dot2] at ha; linarith
  have hlt' := zd7 P' hEsc' (by rwa [zb2 P]) W' hW' h
   (by rw [hW'M]; dsimp [P', zaa]; rw [Fin.rev_rev])
   (fun i => hy_le i.rev) (by rwa [zb2 P]) hFM' hMT' hB'
  rw [hW'm] at hlt'
  exact Fin.rev_lt_rev.mp hlt'
 rcases le_or_gt (W 0) (W kZ2) with hFZ2 | hZ2F
 ·
  rcases le_or_gt (W kZ1) (W (Fin.last m)) with hZ1T | hTZ1
  ·
   have hDR := zb7 P hMin.1 W hW h3 hFZ2 hZ1T (hFM.trans hMT)
    (Or.inl ⟨hF_lt_Z1, hZ2_lt_T⟩)
   linarith [zgs]
  ·
   have hR := zc3 P hMin.1 bt hbt W hW h3 hkM hFM hMT hFZ2 hTZ1
   linarith
 ·
  rcases le_or_gt (W kZ1) (W (Fin.last m)) with hZ1T | hTZ1
  ·
   have hkM' : dot2 ((P' ∘ W') kM.rev) (0, 1) = supp (P' ∘ W') (0, 1) := by
    rw [zi]
    have href : ((0, 1) : V2) = zaa (0, 1) := by dsimp [zaa]; simp
    rw [href, zcm, ← zi P W]
    change dot2 (zaa (P (W' kM.rev).rev)) (zaa (0, 1)) = _
    rw [hW'M, Fin.rev_rev]
    dsimp [V, Function.comp, dot2, zaa] at hkM ⊢; linarith
   have hkZ2'_eq : zap (P' ∘ W') (-rho0, zm) = kZ1.rev :=
    zec P W (rho0, zm)
   have hkZ1'_eq : zaq (P' ∘ W') (rho0, zm) = kZ2.rev := by
    have h := zed P W (-rho0, zm)
    have href : zaa (-rho0, zm) = (rho0, zm) := by apply Prod.ext <;> dsimp [zaa] <;> ring
    rwa [href] at h
   have hFZ2' : W' 0 ≤ W' (zap (P' ∘ W') (-rho0, zm)) := by
    rw [hW'0, hkZ2'_eq, hW'app, Fin.rev_rev]
    exact Fin.rev_le_rev.mpr hZ1T
   have hTZ1' : W' (Fin.last m) < W' (zaq (P' ∘ W') (rho0, zm)) := by
    rw [hW'm, hkZ1'_eq, hW'app, Fin.rev_rev]
    exact Fin.rev_lt_rev.mpr hZ2F
   have hR := zc3 P' hEsc' bt hbt W' hW' h3' hkM' hFM' hMT' hFZ2' hTZ1'
   rw [zb2 P] at hR; linarith
  ·
   have hR := ze7 P hMin.1 qt hqt W hW h3 hkM hFM hMT hZ2F hTZ1
   linarith
theorem moser_escape_lower_bound
  (bt : BinTree1) (hbt : zay (-TMAX) TMAX bt = true)
  (qt : QuadTree2) (hqt : zw (-TMAX) TMAX (-TMAX) TMAX qt = true) :
  ∀ (n0 : ℕ) (P0 : Fin (n0 + 1) → V2), z5 P0 → Rour ≤ zp P0 := by
 intro n0 P0 hEsc0
 obtain ⟨N, P, hEsc, hLenLe, hMinLen, hStrictSmaller⟩ := zfm P0 hEsc0
 suffices hP : Rour ≤ zp P by linarith
 by_cases hN1 : N ≤ 1
 ·
  have h1 := ze1 P hEsc hN1
  have hR1 : Rour ≤ 1 := by norm_num [Rour]
  linarith
 ·
  push Not at hN1
  have hN2 : 2 ≤ N := hN1
  have hMin : zat N P := ⟨hEsc, hMinLen, hStrictSmaller⟩
  have hExt : ∀ k : Fin (N + 1), ∃ u : V2, ∀ j ≠ k, dot2 (P j) u < dot2 (P k) u := by
   cases N with
   | zero => omega
   | succ N' => exact zeu P hEsc hStrictSmaller
  have hNoCross : ∀ i j : Fin N, i.1 + 1 < j.1 →
    ¬ za1 (P i.castSucc) (P i.succ) (P j.castSucc) (P j.succ) := by
   cases N with
   | zero => omega
   | succ N' =>
    intro i j hij ⟨s, t, hs0, hs1, ht0, ht1, hX⟩
    exact zf5 P hEsc (hMinLen (N' + 1) le_rfl) hExt i j hij s t hs0 hs1 ht0 ht1 hX
  obtain ⟨e, hC⟩ := ze0 (by omega : 3 ≤ N + 1) P hExt
  have hExt_e : ∀ i : Fin (N + 1), ∃ u : V2, ∀ j : Fin (N + 1), j ≠ i → dot2 (P (e j)) u < dot2 (P (e i)) u := by
   intro i; obtain ⟨u, hu⟩ := hExt (e i)
   exact ⟨u, fun j hji => hu (e j) (fun heq => hji (e.injective heq))⟩
  have hDeq := zdf P e hC hExt_e hNoCross
  have ⟨hBit1, hBit2⟩ := zh5 P e hC hExt_e hNoCross
  let v0 := e.symm 0
  let vm := e.symm (Fin.last N)
  let dM := zc v0 vm
  have hdM_eq : zc (e.symm 0) (e.symm (Fin.last N)) = dM := rfl
  have hdM_lt : dM < N + 1 := zab v0 vm
  have hdM_pos : 0 < dM := by
   by_contra h0; push Not at h0
   have heq := (zbs v0 vm).mp (Nat.eq_zero_of_le_zero h0)
   have h0m : (0 : Fin (N + 1)) = Fin.last N := by
    simpa [v0, vm] using congrArg e heq
   have := congrArg Fin.val h0m; simp at this; omega
  by_cases hd1 : dM = 1
  ·
   obtain ⟨cr, sr, sh, hcs, hW0, hWm, hW⟩ := zdh P e hC v0
   set P' : Fin (N + 1) → V2 := fun i => zao cr sr false sh (P i)
   set W : Fin (N + 1) ≃ Fin (N + 1) :=
    {
     toFun := fun k => e (z6 v0 k.1)
     invFun := fun i => ⟨zc (e.symm i) v0, zab _ _⟩
     left_inv := by
      intro k; ext; change zc (e.symm (e (z6 v0 k.1))) v0 = k.1
      rw [e.symm_apply_apply]; dsimp [zc, z6]
      rw [Nat.mod_eq_of_lt k.2]
      have hv0 := v0.2; have hk := k.2
      by_cases h1 : k.1 ≤ v0.1
      ·
       rw [show (v0.1 + (N + 1) - k.1) % (N + 1) = v0.1 - k.1 by
        rw [show v0.1 + (N + 1) - k.1 = (v0.1 - k.1) + (N + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
       rw [show v0.1 + (N + 1) - (v0.1 - k.1) = k.1 + (N + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      ·
       rw [Nat.mod_eq_of_lt (by omega : v0.1 + (N + 1) - k.1 < N + 1),
         show v0.1 + (N + 1) - (v0.1 + (N + 1) - k.1) = k.1 by omega, Nat.mod_eq_of_lt hk]
     right_inv := by
      intro i; change e (z6 v0 (zc (e.symm i) v0)) = i
      suffices h : z6 v0 (zc (e.symm i) v0) = e.symm i by rw [h, e.apply_symm_apply]
      ext; dsimp [z6, zc]
      set x := (e.symm i).1; have hx := (e.symm i).2; have hv0 := v0.2
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
      by_cases h1 : x ≤ v0.1
      ·
       rw [show (v0.1 + (N + 1) - x) % (N + 1) = v0.1 - x by
        rw [show v0.1 + (N + 1) - x = (v0.1 - x) + (N + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
       rw [show v0.1 + (N + 1) - (v0.1 - x) = x + (N + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      ·
       rw [Nat.mod_eq_of_lt (by omega : v0.1 + (N + 1) - x < N + 1),
         show v0.1 + (N + 1) - (v0.1 + (N + 1) - x) = x by omega, Nat.mod_eq_of_lt hx] }
   have hW_mono : Monotone W := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    ·
     by_cases hi0 : i.1 = 0
     · have : i = 0 := Fin.ext hi0; rw [this, hW0]; simp [v0]
     ·
      have h1 : zc v0 (z6 v0 i.1) = N + 1 - i.1 := by
       rw [zr v0 i.1 i.2, Nat.mod_eq_of_lt (by omega)]
      have h2 : zc v0 (z6 v0 j.1) = N + 1 - j.1 := by
       rw [zr v0 j.1 j.2, Nat.mod_eq_of_lt (by omega)]
      have hlt' : i.1 < j.1 := hlt
      exact (hBit2 (z6 v0 j.1) (z6 v0 i.1) (by rw [hdM_eq, h2]; omega) (by rw [h1, h2]; omega)).le
   have h3W : zu W := ⟨0, Fin.last N, Fin.zero_le _,
    fun i j hij hj => by
     have : i = j := le_antisymm hij (hj.trans (Fin.zero_le _)); rw [this],
    fun i j _ hij _ => hW_mono hij,
    fun i j hi hij => by
     have : i = j := le_antisymm hij ((Fin.le_last _).trans hi); rw [this]⟩
   have hW0_eq : W 0 = 0 := by rw [hW0]; simp [v0]
   have hWm_eq : W (Fin.last N) = Fin.last N := by
    rw [hWm]
    have hsc : zg v0 = vm := by
     have h1 : zc v0 (zg v0) = 1 := by
      have : zg v0 = z0 v0 1 := rfl
      rw [this, zl v0 1 (by omega)]
     have h2 : zc v0 (zg v0) = zc v0 vm := h1.trans hd1.symm
     ext; dsimp [zc] at h2
     have ha := v0.2; have hb := (zg v0).2; have hc := vm.2
     by_cases hA : v0.1 ≤ (zg v0).1 <;> by_cases hB : v0.1 ≤ vm.1
     ·
      rw [show (zg v0).1 + (N + 1) - v0.1 = ((zg v0).1 - v0.1) + (N + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        show vm.1 + (N + 1) - v0.1 = (vm.1 - v0.1) + (N + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
     ·
      rw [show (zg v0).1 + (N + 1) - v0.1 = ((zg v0).1 - v0.1) + (N + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega : vm.1 + (N + 1) - v0.1 < N + 1)] at h2; omega
     ·
      rw [Nat.mod_eq_of_lt (by omega : (zg v0).1 + (N + 1) - v0.1 < N + 1),
        show vm.1 + (N + 1) - v0.1 = (vm.1 - v0.1) + (N + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
     ·
      rw [Nat.mod_eq_of_lt (by omega : (zg v0).1 + (N + 1) - v0.1 < N + 1),
        Nat.mod_eq_of_lt (by omega : vm.1 + (N + 1) - v0.1 < N + 1)] at h2; omega
    rw [hsc]; simp [vm]
   have hDR := zb7 P' (zd4 hcs false sh hEsc) W hW h3W
    (by rw [hW0_eq]; exact Fin.zero_le _)
    (by rw [hWm_eq]; exact Fin.le_last _)
    (by rw [hW0_eq, hWm_eq]; show 0 < N; omega)
    (Or.inr hW_mono)
   rw [zck hcs false sh P] at hDR
   linarith [zgs]
  ·
   by_cases hdm : dM = N
   ·
    obtain ⟨cr, sr, sh, hcs, hW0, hWm, hW⟩ := zdg P e hC vm
    have hsc_vm : zg vm = v0 := by
     have h1 : zc v0 (z0 v0 N) = N := zl v0 N (by omega)
     have hvm_eq : vm = z0 v0 N := by
      have h2 : zc v0 vm = zc v0 (z0 v0 N) := hdm.trans h1.symm
      ext; dsimp [zc] at h2
      have ha := v0.2; have hb := vm.2; have hc := (z0 v0 N).2
      by_cases hA : v0.1 ≤ vm.1 <;> by_cases hB : v0.1 ≤ (z0 v0 N).1
      ·
       rw [show vm.1 + (N + 1) - v0.1 = (vm.1 - v0.1) + (N + 1) by omega,
         Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
         show (z0 v0 N).1 + (N + 1) - v0.1 = ((z0 v0 N).1 - v0.1) + (N + 1) by omega,
         Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
      ·
       rw [show vm.1 + (N + 1) - v0.1 = (vm.1 - v0.1) + (N + 1) by omega,
         Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
         Nat.mod_eq_of_lt (by omega : (z0 v0 N).1 + (N + 1) - v0.1 < N + 1)] at h2; omega
      ·
       rw [Nat.mod_eq_of_lt (by omega : vm.1 + (N + 1) - v0.1 < N + 1),
         show (z0 v0 N).1 + (N + 1) - v0.1 = ((z0 v0 N).1 - v0.1) + (N + 1) by omega,
         Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
      ·
       rw [Nat.mod_eq_of_lt (by omega : vm.1 + (N + 1) - v0.1 < N + 1),
         Nat.mod_eq_of_lt (by omega : (z0 v0 N).1 + (N + 1) - v0.1 < N + 1)] at h2; omega
     rw [hvm_eq]; ext; dsimp [zg, z0]
     rw [za7, Nat.add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt v0.2]
    set P' : Fin (N + 1) → V2 := fun i => zao cr sr true sh (P i)
    set W : Fin (N + 1) ≃ Fin (N + 1) :=
     {
      toFun := fun k => e (z0 (zg vm) k.1)
      invFun := fun i => ⟨zc (zg vm) (e.symm i), zab _ _⟩
      left_inv := by
       intro k; ext; change zc (zg vm) (e.symm (e (z0 (zg vm) k.1))) = k.1
       rw [e.symm_apply_apply]; exact zl _ k.1 k.2
      right_inv := by
       intro i; change e (z0 (zg vm) (zc (zg vm) (e.symm i))) = i
       suffices h : z0 (zg vm) (zc (zg vm) (e.symm i)) = e.symm i by rw [h, e.apply_symm_apply]
       ext; dsimp [z0, zc]
       set F := zg vm; set x := (e.symm i).1; have hx := (e.symm i).2; have hF := F.2
       rw [Nat.add_mod F.1, Nat.mod_mod, ← Nat.add_mod]
       have : F.1 + (x + (N + 1) - F.1) = x + (N + 1) := by omega
       rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx] }
    have hW_mono : Monotone W := by
     intro i j hij
     rcases eq_or_lt_of_le hij with rfl | hlt
     · exact le_rfl
     ·
      change e (z0 (zg vm) i.1) ≤ e (z0 (zg vm) j.1)
      rw [hsc_vm]
      have h1 := zl v0 i.1 i.2
      have h2 := zl v0 j.1 j.2
      have hlt' : i.1 < j.1 := hlt
      exact (hBit1 (z0 v0 i.1) (z0 v0 j.1) (by rw [h1, h2]; exact hlt')
       (by rw [hdM_eq, h2]; have := j.2; omega)).le
    have h3W : zu W := ⟨0, Fin.last N, Fin.zero_le _,
     fun i j hij hj => by have : i = j := le_antisymm hij (hj.trans (Fin.zero_le _)); rw [this],
     fun i j _ hij _ => hW_mono hij,
     fun i j hi hij => by have : i = j := le_antisymm hij ((Fin.le_last _).trans hi); rw [this]⟩
    have hW0_eq : W 0 = 0 := by rw [hW0, hsc_vm]; simp [v0]
    have hWm_eq : W (Fin.last N) = Fin.last N := by rw [hWm]; simp [vm]
    have hDR := zb7 P' (zd4 hcs true sh hEsc) W hW h3W
     (by rw [hW0_eq]; exact Fin.zero_le _)
     (by rw [hWm_eq]; exact Fin.le_last _)
     (by rw [hW0_eq, hWm_eq]; show 0 < N; omega)
     (Or.inr hW_mono)
    rw [zck hcs true sh P] at hDR
    linarith [zgs]
   ·
    have hdM_lo : 2 ≤ dM := by omega
    have hdM_hi : dM ≤ N - 1 := by omega
    have hDetCyc : ∀ {a b c : Fin (N + 1)},
      0 < zc a b → zc a b < zc a c →
      0 < det3 (P (e a)) (P (e b)) (P (e c)) := fun h1 h2 =>
     zbb (P ∘ e) hC hExt_e h1 h2
    rcases zhq P e hC hDetCyc hDeq hdM_lo hdM_hi with
     ⟨iF, hiF, vM, hFM, hMT, hNonTerm, hDetPos, hDetMax⟩ |
     ⟨jF, hjF, vM, hFM, hMT, hNonTerm, hDetPos, hDetMax⟩
    ·
     set F := z0 v0 iF
     obtain ⟨cr, sr, sh, hcs, hW0, hWm, hW⟩ := zdh P e hC F
     set P' : Fin (N + 1) → V2 := fun i => zao cr sr false sh (P i)
     let W : Fin (N + 1) ≃ Fin (N + 1) :=
      {
       toFun := fun k => e (z6 F k.1)
       invFun := fun i => ⟨zc (e.symm i) F, zab _ _⟩
       left_inv := by
        intro k; ext; change zc (e.symm (e (z6 F k.1))) F = k.1
        rw [e.symm_apply_apply]; dsimp [zc, z6]; rw [Nat.mod_eq_of_lt k.2]
        have hF := F.2; have hk := k.2
        by_cases h1 : k.1 ≤ F.1
        ·
         rw [show (F.1 + (N + 1) - k.1) % (N + 1) = F.1 - k.1 by
          rw [show F.1 + (N + 1) - k.1 = (F.1 - k.1) + (N + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
         rw [show F.1 + (N + 1) - (F.1 - k.1) = k.1 + (N + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        ·
         rw [Nat.mod_eq_of_lt (by omega : F.1 + (N + 1) - k.1 < N + 1),
           show F.1 + (N + 1) - (F.1 + (N + 1) - k.1) = k.1 by omega, Nat.mod_eq_of_lt hk]
       right_inv := by
        intro i; change e (z6 F (zc (e.symm i) F)) = i
        suffices h : z6 F (zc (e.symm i) F) = e.symm i by rw [h, e.apply_symm_apply]
        ext; dsimp [z6, zc]; set x := (e.symm i).1; have hx := (e.symm i).2; have hF := F.2
        rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
        by_cases h1 : x ≤ F.1
        ·
         rw [show (F.1 + (N + 1) - x) % (N + 1) = F.1 - x by
          rw [show F.1 + (N + 1) - x = (F.1 - x) + (N + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
         rw [show F.1 + (N + 1) - (F.1 - x) = x + (N + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        ·
         rw [Nat.mod_eq_of_lt (by omega : F.1 + (N + 1) - x < N + 1),
           show F.1 + (N + 1) - (F.1 + (N + 1) - x) = x by omega, Nat.mod_eq_of_lt hx] }
     have h3W : zu W := zeb e hBit1 hBit2 iF hiF
     have hMin' : zat N P' := zde hcs false sh hMin
     let kM := W.symm (e vM)
     have hWkM : W kM = e vM := W.apply_symm_apply (e vM)
     have hdet_iso : ∀ a b c : V2,
       det3 (zao cr sr false sh a) (zao cr sr false sh b) (zao cr sr false sh c) =
       det3 a b c := fun a b c => by
      dsimp [det3, zh, sub2, zao, add2, rot2]
      linear_combination ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) * hcs
     have hkM_att : dot2 ((P' ∘ W) kM) (0, 1) = supp (P' ∘ W) (0, 1) := by
      rw [zi]
      apply le_antisymm (zo P' (0, 1) (W kM))
      rw [supp, Finset.sup'_le_iff]; intro i _
      have hle := hDetMax (e.symm i)
      rw [e.apply_symm_apply] at hle
      have h1 := hdet_iso (P (e F)) (P (e (zg F))) (P i)
      have h2 := hdet_iso (P (e F)) (P (e (zg F))) (P (e vM))
      have hy0 : (P' (e F)).2 = 0 := by rw [← hW0]; exact hW.hy0
      have hym : (P' (e (zg F))).2 = 0 := by rw [← hWm]; exact hW.hym
      have hdx : (P' (e F)).1 < (P' (e (zg F))).1 := by rw [← hW0, ← hWm]; exact hW.hx
      have hd1 : det3 (P' (e F)) (P' (e (zg F))) (P' i) =
        ((P' (e (zg F))).1 - (P' (e F)).1) * (P' i).2 := by
       unfold det3 zh sub2; rw [hy0, hym]; ring
      have hd2 : det3 (P' (e F)) (P' (e (zg F))) (P' (e vM)) =
        ((P' (e (zg F))).1 - (P' (e F)).1) * (P' (e vM)).2 := by
       unfold det3 zh sub2; rw [hy0, hym]; ring
      dsimp [Function.comp, dot2]; rw [hWkM]
      nlinarith [h1, h2, hd1, hd2, hle, hdx]
     have hR := zd8 P' hMin' bt hbt qt hqt W hW h3W kM hkM_att
      (by rw [hW0, hWkM]; exact hFM)
      (by rw [hWkM, hWm]; exact hMT)
      (by rw [hW0, hWm]; exact hNonTerm)
     rwa [zck hcs false sh P] at hR
    ·
     have hjF' : jF < N + 1 - dM := by rwa [← hdM_eq]
     set T := z6 v0 (jF + 1)
     set F := zg T
     have hFeq : F = z6 v0 jF := by
      ext; dsimp [F, T, zg, z6]
      rw [Nat.mod_eq_of_lt (by omega : jF + 1 < N + 1), Nat.mod_eq_of_lt (by omega : jF < N + 1)]
      rw [za7]
      have : v0.1 + (N + 1) - (jF + 1) + 1 = v0.1 + (N + 1) - jF := by omega
      rw [this]
     obtain ⟨cr, sr, sh, hcs, hW0, hWm, hW⟩ := zdg P e hC T
     set P' : Fin (N + 1) → V2 := fun i => zao cr sr true sh (P i)
     let W : Fin (N + 1) ≃ Fin (N + 1) :=
      {
       toFun := fun k => e (z0 F k.1)
       invFun := fun i => ⟨zc F (e.symm i), zab _ _⟩
       left_inv := by
        intro k; ext; change zc F (e.symm (e (z0 F k.1))) = k.1
        rw [e.symm_apply_apply]; exact zl F k.1 k.2
       right_inv := by
        intro i; change e (z0 F (zc F (e.symm i))) = i
        suffices h : z0 F (zc F (e.symm i)) = e.symm i by rw [h, e.apply_symm_apply]
        ext; dsimp [z0, zc]
        set x := (e.symm i).1; have hx := (e.symm i).2; have hF := F.2
        rw [Nat.add_mod F.1, Nat.mod_mod, ← Nat.add_mod]
        have : F.1 + (x + (N + 1) - F.1) = x + (N + 1) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx] }
     have h3W : zu W := by
      have h := zdz e hBit1 hBit2 jF hjF
      dsimp only at h
      simpa [W, hFeq] using h
     have hMin' : zat N P' := zde hcs true sh hMin
     let kM := W.symm (e vM)
     have hWkM : W kM = e vM := W.apply_symm_apply (e vM)
     have hdet_iso : ∀ a b c : V2,
       det3 (zao cr sr true sh a) (zao cr sr true sh b) (zao cr sr true sh c) =
       -det3 a b c := fun a b c => by
      dsimp [det3, zh, sub2, zao, add2, rot2, zdp]
      linear_combination -((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) * hcs
     have hkM_att : dot2 ((P' ∘ W) kM) (0, 1) = supp (P' ∘ W) (0, 1) := by
      rw [zi]
      apply le_antisymm (zo P' (0, 1) (W kM))
      rw [supp, Finset.sup'_le_iff]; intro i _
      have hle := hDetMax (e.symm i)
      rw [e.apply_symm_apply] at hle
      have h1 := hdet_iso (P (e F)) (P (e T)) (P i)
      have h2 := hdet_iso (P (e F)) (P (e T)) (P (e vM))
      have hsw1 : -det3 (P (e F)) (P (e T)) (P i) = det3 (P (e T)) (P (e F)) (P i) := by
       unfold det3 zh sub2; ring
      have hsw2 : -det3 (P (e F)) (P (e T)) (P (e vM)) = det3 (P (e T)) (P (e F)) (P (e vM)) := by
       unfold det3 zh sub2; ring
      have hy0 : (P' (e F)).2 = 0 := by rw [← hW0]; exact hW.hy0
      have hym : (P' (e T)).2 = 0 := by rw [← hWm]; exact hW.hym
      have hdx : (P' (e F)).1 < (P' (e T)).1 := by rw [← hW0, ← hWm]; exact hW.hx
      have hd1 : det3 (P' (e F)) (P' (e T)) (P' i) =
        ((P' (e T)).1 - (P' (e F)).1) * (P' i).2 := by
       unfold det3 zh sub2; rw [hy0, hym]; ring
      have hd2 : det3 (P' (e F)) (P' (e T)) (P' (e vM)) =
        ((P' (e T)).1 - (P' (e F)).1) * (P' (e vM)).2 := by
       unfold det3 zh sub2; rw [hy0, hym]; ring
      dsimp [Function.comp, dot2]; rw [hWkM]
      nlinarith [h1, h2, hsw1, hsw2, hd1, hd2, hle, hdx]
     have hR := zd8 P' hMin' bt hbt qt hqt W hW h3W kM hkM_att
      (by rw [hW0, hWkM]; exact hFM)
      (by rw [hWkM, hWm]; exact hMT)
      (by rw [hW0, hWm]; exact hNonTerm)
     rwa [zck hcs true sh P] at hR
end
end MoserWormH1

theorem OMA.closed_R_MoserWorm_mosers_worm_problem_upper_bound_R1_H1 : OMA.R_MoserWorm_mosers_worm_problem_upper_bound_R1.H1 :=
  MoserWormH1.H1_of_escape_lower_bound
    (MoserWormH1.moser_escape_lower_bound
      MoserWormH1.rootBT1 MoserWormH1.rootBT1_ok
      MoserWormH1.rootQT2 MoserWormH1.rootQT2_ok)
end

section
open EuclideanGeometry MeasureTheory Set
open scoped ENNReal

namespace OMA.MoserWormTriangleArea

theorem area : OMA.R_MoserWorm_mosers_worm_problem_upper_bound_R1.H2 := by
  let a : ℝ := 129 / 500
  let b : ℝ := 501 / 500
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  let T : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ |p.1| / a + p.2 / b ≤ 1}
  let height : Set ℝ := Icc 0 b
  let width (y : ℝ) : ℝ := 2 * a * (1 - y / b)
  have hTm : MeasurableSet T := by
    have hineq : Continuous (fun p : ℝ × ℝ => |p.1| / a + p.2 / b) := by fun_prop
    exact ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le hineq continuous_const)).measurableSet
  let coord : ℝ² → ℝ × ℝ := fun x => (x 0, x 1)
  have hcoord : MeasurePreserving coord (volume : Measure ℝ²) volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hslices :
      (fun y => (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' T)) =
        height.indicator (fun y => ENNReal.ofReal (width y)) := by
    funext y
    by_cases hy : y ∈ height
    · have h0 : 0 ≤ y := hy.1
      rw [indicator_of_mem hy]
      have hset : (fun x => (x, y)) ⁻¹' T =
          Icc (-(a * (1 - y / b))) (a * (1 - y / b)) := by
        ext x
        change (0 ≤ y ∧ |x| / a + y / b ≤ 1) ↔
          -(a * (1 - y / b)) ≤ x ∧ x ≤ a * (1 - y / b)
        rw [← abs_le]
        constructor
        · intro hx
          have hle : |x| / a ≤ 1 - y / b := by linarith [hx.2]
          simpa [mul_comm] using (div_le_iff₀ ha).mp hle
        · intro hx
          have hle : |x| / a ≤ 1 - y / b := (div_le_iff₀ ha).mpr (by simpa [mul_comm] using hx)
          exact ⟨h0, by linarith⟩
      rw [hset, Real.volume_Icc]
      congr 1
      dsimp [width]
      ring
    · rw [indicator_of_notMem hy]
      have hset : (fun x => (x, y)) ⁻¹' T = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => hy ?_
        change 0 ≤ y ∧ |x| / a + y / b ≤ 1 at hx
        have hpos := div_nonneg (abs_nonneg x) ha.le
        have hle : y / b ≤ 1 := by linarith [hx.2]
        exact ⟨hx.1, by simpa using (div_le_iff₀ hb).mp hle⟩
      simp [hset]
  have hcont : Continuous width := by
    unfold width
    fun_prop
  have hint : Integrable width ((volume : Measure ℝ).restrict height) :=
    hcont.continuousOn.integrableOn_Icc
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict height] width := by
    refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun y hy => ?_)
    have hle : y / b ≤ 1 := (div_le_iff₀ hb).mpr (by simpa using hy.2)
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)
  change (volume : Measure ℝ²) (coord ⁻¹' T) = _
  rw [hcoord.measure_preimage hTm.nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) T = _
  rw [Measure.prod_apply_symm hTm, hslices, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  congr 1
  change ∫ y in Icc 0 b, width y = 64629 / 250000
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb.le]
  have hdiv : (fun y : ℝ => y / b) = fun y => y * b⁻¹ := funext fun y => div_eq_mul_inv y b
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 b :=
    continuous_const.intervalIntegrable 0 b
  have hlinear : IntervalIntegrable (fun y : ℝ => y / b) volume 0 b :=
    (continuous_id.div_const b).intervalIntegrable 0 b
  unfold width
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hconst hlinear,
    intervalIntegral.integral_const, hdiv, intervalIntegral.integral_mul_const, integral_id]
  norm_num [a, b]

end OMA.MoserWormTriangleArea

theorem OMA.closed_R_MoserWorm_mosers_worm_problem_upper_bound_R1_H2 : OMA.R_MoserWorm_mosers_worm_problem_upper_bound_R1.H2 :=
  OMA.MoserWormTriangleArea.area
end

theorem OMA.solution : type_of% @MoserWorm.mosers_worm_problem_upper_bound :=
  OMA.R_MoserWorm_mosers_worm_problem_upper_bound_R1.main OMA.closed_R_MoserWorm_mosers_worm_problem_upper_bound_R1_H1 OMA.closed_R_MoserWorm_mosers_worm_problem_upper_bound_R1_H2