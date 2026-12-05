import OMAStatements.S_mo_100869

/- 来源模块：ModuleObstruction。 -/
section

/-!
本文件只验证原题反例所需的代数关键引理，不代表原题已经解决。
基础环把仿射直线的 0、1 两点粘合；扭曲模要求这两点的值相差两倍。
所有论证都产生内核可检查的证明，不使用原题的未证明声明。
-/

open Polynomial

namespace MO100869

noncomputable section

variable (K : Type*) [Field K]

/-- 粘合 0 和 1 两点的节点仿射曲线坐标代数。 -/
def nodalA : Subalgebra K K[X] where
  carrier := {f | eval 0 f = eval 1 f}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change eval 0 (f + g) = eval 1 (f + g)
    simp only [eval_add]
    rw [hf, hg]
  mul_mem' := by
    intro f g hf hg
    change eval 0 (f * g) = eval 1 (f * g)
    simp only [eval_mul]
    rw [hf, hg]
  algebraMap_mem' := by
    intro c
    simp

/-- 扭曲粘合的模：在 1 的值是在 0 的值的两倍。 -/
def twistedL : Submodule (nodalA K) K[X] where
  carrier := {f | eval 1 f = 2 * eval 0 f}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change eval 1 (f + g) = 2 * eval 0 (f + g)
    simp only [eval_add]
    rw [hf, hg]
    ring
  smul_mem' := by
    intro a f hf
    change eval 1 ((a : K[X]) * f) = 2 * eval 0 ((a : K[X]) * f)
    simp only [eval_mul]
    have ha : eval 0 (a : K[X]) = eval 1 (a : K[X]) := a.property
    rw [← ha, hf]
    ring

/-- 第一个显式模元素。 -/
def firstSection : K[X] := X + 1

/-- 第二个显式模元素，在两个被粘合的点都为零。 -/
def secondSection : K[X] := X * (X - 1)

theorem firstSection_mem : firstSection K ∈ twistedL K := by
  change eval 1 (firstSection K) = 2 * eval 0 (firstSection K)
  norm_num [firstSection]

theorem secondSection_mem : secondSection K ∈ twistedL K := by
  change eval 1 (secondSection K) = 2 * eval 0 (secondSection K)
  norm_num [secondSection]

/-- 若该扭曲模由一个多项式生成，该多项式会同时整除两个互素截面。 -/
theorem twistedL_not_cyclic [CharZero K] :
    ¬ ∃ g : K[X], g ∈ twistedL K ∧
      ∀ f : K[X], f ∈ twistedL K →
        ∃ a : nodalA K, (a : K[X]) * g = f := by
  rintro ⟨g, hg, hgen⟩
  obtain ⟨a, ha⟩ := hgen (firstSection K) (firstSection_mem K)
  obtain ⟨b, hb⟩ := hgen (secondSection K) (secondSection_mem K)
  have hg_two : g ∣ (2 : K[X]) := by
    refine ⟨(a : K[X]) * (2 - X) + (b : K[X]), ?_⟩
    calc
      (2 : K[X]) = firstSection K * (2 - X) + secondSection K := by
        dsimp [firstSection, secondSection]
        ring
      _ = g * ((a : K[X]) * (2 - X) + (b : K[X])) := by
        rw [← ha, ← hb]
        ring
  have htwo_unit : IsUnit (2 : K[X]) := by
    change IsUnit (C (2 : K))
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  have hg_unit : IsUnit g := isUnit_of_dvd_unit hg_two htwo_unit
  obtain ⟨c, hc, hcg⟩ := Polynomial.isUnit_iff.mp hg_unit
  have htw : c = 2 * c := by
    change eval 1 g = 2 * eval 0 g at hg
    simpa only [← hcg, eval_C] using hg
  have hc_zero : c = 0 := by
    have hcancel : c + c = c + 0 := by
      simpa only [two_mul, add_zero] using htw.symm
    exact add_left_cancel hcancel
  exact hc.ne_zero hc_zero

end

end MO100869
end

/- 来源模块：DualFrame。 -/
section

/-!
构造两个互为对偶的扭曲模，给出显式双基恒等式和二生成分解。
这些引理是原题反例的代数部分，不代替后续的平坦性和射影纤维验证。
-/

open Polynomial

namespace MO100869

noncomputable section

variable (K : Type*) [Field K]

/-- 第一条对偶截面。 -/
def dualFirst : K[X] := C (1 / 6 : K) * (X ^ 2 - 4 * X + 6)

/-- 第二条对偶截面。 -/
def dualSecond : K[X] := C (1 / 6 : K) * (2 - X)

/-- 反向扭曲条件，避免在定义中对 2 作除法。 -/
def dualM : Submodule (nodalA K) K[X] where
  carrier := {f | 2 * eval 1 f = eval 0 f}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change 2 * eval 1 (f + g) = eval 0 (f + g)
    simp only [eval_add]
    rw [mul_add, hf, hg]
  smul_mem' := by
    intro a f hf
    change 2 * eval 1 ((a : K[X]) * f) = eval 0 ((a : K[X]) * f)
    simp only [eval_mul]
    have ha : eval 0 (a : K[X]) = eval 1 (a : K[X]) := a.property
    rw [← ha]
    calc
      2 * (eval 0 (a : K[X]) * eval 1 f) =
          eval 0 (a : K[X]) * (2 * eval 1 f) := by ring
      _ = eval 0 (a : K[X]) * eval 0 f := by rw [hf]

/-- 双框架的核心恒等式，之后用于构造局部自由化和全局分裂。 -/
theorem dual_frame_identity [CharZero K] :
    firstSection K * dualFirst K + secondSection K * dualSecond K = 1 := by
  calc
    firstSection K * dualFirst K + secondSection K * dualSecond K =
        C (1 / 6 : K) * 6 := by
      dsimp [firstSection, secondSection, dualFirst, dualSecond]
      ring
    _ = C ((1 / 6 : K) * 6) := by rw [map_mul]; rfl
    _ = 1 := by norm_num

theorem dualFirst_mem [CharZero K] : dualFirst K ∈ dualM K := by
  change 2 * eval 1 (dualFirst K) = eval 0 (dualFirst K)
  norm_num [dualFirst]

theorem dualSecond_mem [CharZero K] : dualSecond K ∈ dualM K := by
  change 2 * eval 1 (dualSecond K) = eval 0 (dualSecond K)
  norm_num [dualSecond]

/-- 两种扭曲条件相抵消，乘积才是基础代数中的合法系数。 -/
theorem pairing_mem_nodal {f g : K[X]}
    (hf : f ∈ twistedL K) (hg : g ∈ dualM K) : g * f ∈ nodalA K := by
  change eval 1 f = 2 * eval 0 f at hf
  change 2 * eval 1 g = eval 0 g at hg
  change eval 0 (g * f) = eval 1 (g * f)
  simp only [eval_mul]
  rw [hf, ← hg]
  ring

/-- 正向扭曲模由两条显式截面生成，系数确实属于 A 而非仅属于 K[t]。 -/
theorem twistedL_generated_by_two [CharZero K] {f : K[X]} (hf : f ∈ twistedL K) :
    ∃ a b : nodalA K,
      f = (a : K[X]) * firstSection K + (b : K[X]) * secondSection K := by
  let a : nodalA K := ⟨dualFirst K * f, pairing_mem_nodal K hf (dualFirst_mem K)⟩
  let b : nodalA K := ⟨dualSecond K * f, pairing_mem_nodal K hf (dualSecond_mem K)⟩
  refine ⟨a, b, ?_⟩
  change f = (dualFirst K * f) * firstSection K + (dualSecond K * f) * secondSection K
  calc
    f = f * 1 := by ring
    _ = f * (firstSection K * dualFirst K + secondSection K * dualSecond K) := by
      rw [dual_frame_identity]
    _ = (dualFirst K * f) * firstSection K +
        (dualSecond K * f) * secondSection K := by ring

/-- 对偶扭曲模同样二生成，是线性方程模的直接候选。 -/
theorem dualM_generated_by_two [CharZero K] {g : K[X]} (hg : g ∈ dualM K) :
    ∃ a b : nodalA K,
      g = (a : K[X]) * dualFirst K + (b : K[X]) * dualSecond K := by
  let a : nodalA K := ⟨g * firstSection K, pairing_mem_nodal K (firstSection_mem K) hg⟩
  let b : nodalA K := ⟨g * secondSection K, pairing_mem_nodal K (secondSection_mem K) hg⟩
  refine ⟨a, b, ?_⟩
  change g = (g * firstSection K) * dualFirst K + (g * secondSection K) * dualSecond K
  calc
    g = g * 1 := by ring
    _ = g * (firstSection K * dualFirst K + secondSection K * dualSecond K) := by
      rw [dual_frame_identity]
    _ = (g * firstSection K) * dualFirst K +
        (g * secondSection K) * dualSecond K := by ring

/-- 对偶模也不能由单个元素生成，故后续方程模不能是全局主模。 -/
theorem dualM_not_cyclic [CharZero K] :
    ¬ ∃ g : K[X], g ∈ dualM K ∧
      ∀ f : K[X], f ∈ dualM K →
        ∃ a : nodalA K, (a : K[X]) * g = f := by
  rintro ⟨g, hg, hgen⟩
  obtain ⟨a, ha⟩ := hgen (dualFirst K) (dualFirst_mem K)
  obtain ⟨b, hb⟩ := hgen (dualSecond K) (dualSecond_mem K)
  have hg_one : g ∣ (1 : K[X]) := by
    refine ⟨firstSection K * (a : K[X]) + secondSection K * (b : K[X]), ?_⟩
    calc
      (1 : K[X]) = firstSection K * dualFirst K +
          secondSection K * dualSecond K := (dual_frame_identity K).symm
      _ = g * (firstSection K * (a : K[X]) + secondSection K * (b : K[X])) := by
        rw [← ha, ← hb]
        ring
  have hg_unit : IsUnit g := isUnit_iff_dvd_one.mpr hg_one
  obtain ⟨c, hc, hcg⟩ := Polynomial.isUnit_iff.mp hg_unit
  have htw : 2 * c = c := by
    change 2 * eval 1 g = eval 0 g at hg
    simpa only [← hcg, eval_C] using hg
  have hc_zero : c = 0 := by
    have hcancel : c + c = c + 0 := by
      simpa only [two_mul, add_zero] using htw
    exact add_left_cancel hcancel
  exact hc.ne_zero hc_zero

end

end MO100869
end

/- 来源模块：EquationModule。 -/
section

/-!
把对偶扭曲模嵌入两个合法的 A 系数，得到一次方程的系数模。
本文件只处理一次齐次部分，不声称已经证明整个齐次理想的饱和或射影平坦性。
-/

open Polynomial

namespace MO100869

noncomputable section

variable (K : Type*) [Field K]

/-- 对偶截面乘以两个原截面；每个乘积都满足基础代数的粘合条件。 -/
def equationMap : dualM K →ₗ[nodalA K] (nodalA K × nodalA K) where
  toFun g :=
    (⟨(g : K[X]) * firstSection K, pairing_mem_nodal K (firstSection_mem K) g.property⟩,
     ⟨(g : K[X]) * secondSection K, pairing_mem_nodal K (secondSection_mem K) g.property⟩)
  map_add' f g := by
    apply Prod.ext
    · apply Subtype.ext
      change ((f : K[X]) + (g : K[X])) * firstSection K =
        (f : K[X]) * firstSection K + (g : K[X]) * firstSection K
      ring
    · apply Subtype.ext
      change ((f : K[X]) + (g : K[X])) * secondSection K =
        (f : K[X]) * secondSection K + (g : K[X]) * secondSection K
      ring
  map_smul' a g := by
    apply Prod.ext
    · apply Subtype.ext
      change ((a : K[X]) * (g : K[X])) * firstSection K =
        (a : K[X]) * ((g : K[X]) * firstSection K)
      ring
    · apply Subtype.ext
      change ((a : K[X]) * (g : K[X])) * secondSection K =
        (a : K[X]) * ((g : K[X]) * secondSection K)
      ring

/-- 两条系数同时为零时，双基恒等式恢复原截面，故嵌入没有核。 -/
theorem equationMap_injective [CharZero K] : Function.Injective (equationMap K) := by
  intro f g hfg
  have hu : (f : K[X]) * firstSection K = (g : K[X]) * firstSection K :=
    congrArg (fun p : nodalA K × nodalA K => ((p.1 : nodalA K) : K[X])) hfg
  have hv : (f : K[X]) * secondSection K = (g : K[X]) * secondSection K :=
    congrArg (fun p : nodalA K × nodalA K => ((p.2 : nodalA K) : K[X])) hfg
  apply Subtype.ext
  calc
    (f : K[X]) = (f : K[X]) *
        (firstSection K * dualFirst K + secondSection K * dualSecond K) := by
      rw [dual_frame_identity]; ring
    _ = ((f : K[X]) * firstSection K) * dualFirst K +
        ((f : K[X]) * secondSection K) * dualSecond K := by ring
    _ = ((g : K[X]) * firstSection K) * dualFirst K +
        ((g : K[X]) * secondSection K) * dualSecond K := by rw [hu, hv]
    _ = (g : K[X]) *
        (firstSection K * dualFirst K + secondSection K * dualSecond K) := by ring
    _ = (g : K[X]) := by rw [dual_frame_identity]; ring

/-- 候选齐次理想的一次部分，以两坐标系数模表示。 -/
def lineEquationModule : Submodule (nodalA K) (nodalA K × nodalA K) :=
  LinearMap.range (equationMap K)

/-- 一次方程的系数模不能由单个系数向量生成。 -/
theorem lineEquationModule_not_cyclic [CharZero K] :
    ¬ ∃ p : nodalA K × nodalA K, p ∈ lineEquationModule K ∧
      ∀ q : nodalA K × nodalA K, q ∈ lineEquationModule K →
        ∃ a : nodalA K, a • p = q := by
  rintro ⟨p, hp, hgen⟩
  obtain ⟨g, rfl⟩ := hp
  apply dualM_not_cyclic K
  refine ⟨(g : K[X]), g.property, ?_⟩
  intro f hf
  let fm : dualM K := ⟨f, hf⟩
  obtain ⟨a, ha⟩ := hgen ((equationMap K) fm) ⟨fm, rfl⟩
  have heq : (equationMap K) (a • g) = (equationMap K) fm := by
    rw [map_smul]
    exact ha
  have hscalar := equationMap_injective K heq
  exact ⟨a, congrArg (fun m : dualM K => (m : K[X])) hscalar⟩

end

end MO100869
end

/- 来源模块：HomogeneousIdeal。 -/
section

/-!
在真正的三元多项式环中定义两条一次方程。双基给出迹为一、行列式为零
的系数矩阵；其补矩阵诱导多项式代数的回缩，随后验证商代数的平坦性。
-/

namespace MO100869

noncomputable section

variable (K : Type*) [Field K]

/-- 第一条方程的第一系数，明确取值于 A。 -/
def coeff11 [CharZero K] : nodalA K :=
  ⟨dualFirst K * firstSection K, pairing_mem_nodal K (firstSection_mem K) (dualFirst_mem K)⟩

/-- 第一条方程的第二系数。 -/
def coeff12 [CharZero K] : nodalA K :=
  ⟨dualFirst K * secondSection K, pairing_mem_nodal K (secondSection_mem K) (dualFirst_mem K)⟩

/-- 第二条方程的第一系数。 -/
def coeff21 [CharZero K] : nodalA K :=
  ⟨dualSecond K * firstSection K, pairing_mem_nodal K (firstSection_mem K) (dualSecond_mem K)⟩

/-- 第二条方程的第二系数。 -/
def coeff22 [CharZero K] : nodalA K :=
  ⟨dualSecond K * secondSection K, pairing_mem_nodal K (secondSection_mem K) (dualSecond_mem K)⟩

variable [CharZero K]

/-- 对角系数给出基础的两个主开集覆盖所需的单位分解。 -/
theorem coefficient_trace : coeff11 K + coeff22 K = 1 := by
  apply Subtype.ext
  change dualFirst K * firstSection K + dualSecond K * secondSection K = 1
  simpa only [mul_comm] using dual_frame_identity K

/-- 两条方程的系数矩阵的行列式为零。 -/
theorem coefficient_determinant : coeff11 K * coeff22 K = coeff12 K * coeff21 K := by
  apply Subtype.ext
  change (dualFirst K * firstSection K) * (dualSecond K * secondSection K) =
    (dualFirst K * secondSection K) * (dualSecond K * firstSection K)
  ring

/-- 原题的三元标准分次多项式环；第三坐标在方程中保持自由。 -/
abbrev planeRing := MvPolynomial (Fin 3) (nodalA K)

open MvPolynomial

/-- 第一条一次齐次方程。 -/
def firstEquation : planeRing K := C (coeff11 K) * X 0 + C (coeff12 K) * X 1

/-- 第二条一次齐次方程。 -/
def secondEquation : planeRing K := C (coeff21 K) * X 0 + C (coeff22 K) * X 1

/-- 两条显式一次式生成的实际理想。 -/
def lineIdeal : Ideal (planeRing K) := Ideal.span {firstEquation K, secondEquation K}

/-- 补矩阵对应的坐标代换，第三坐标不变。 -/
def projectedVariable (i : Fin 3) : planeRing K :=
  if i = 0 then C (coeff22 K) * X 0 - C (coeff12 K) * X 1
  else if i = 1 then - C (coeff21 K) * X 0 + C (coeff11 K) * X 1
  else X i

/-- 坐标代换的代数同态。 -/
def lineProjection : planeRing K →ₐ[nodalA K] planeRing K := aeval (projectedVariable K)

/-- 投影将第一条方程消去。 -/
theorem lineProjection_first : lineProjection K (firstEquation K) = 0 := by
  have hdet : (C (coeff11 K) : planeRing K) * C (coeff22 K) =
      C (coeff12 K) * C (coeff21 K) := by
    rw [← map_mul, ← map_mul, coefficient_determinant]
  simp only [lineProjection, firstEquation, map_add, map_mul, aeval_C,
    algebraMap_eq, aeval_X, projectedVariable,
    show (1 : Fin 3) ≠ 0 from by decide, ↓reduceIte]
  calc
    (C (coeff11 K) * (C (coeff22 K) * X (0 : Fin 3) - C (coeff12 K) * X 1) +
        C (coeff12 K) * (- C (coeff21 K) * X 0 + C (coeff11 K) * X 1)) =
        (C (coeff11 K) * C (coeff22 K) - C (coeff12 K) * C (coeff21 K)) * X 0 := by ring
    _ = 0 := by rw [hdet, sub_self, zero_mul]

/-- 投影也将第二条方程消去。 -/
theorem lineProjection_second : lineProjection K (secondEquation K) = 0 := by
  have hdet : (C (coeff11 K) : planeRing K) * C (coeff22 K) =
      C (coeff12 K) * C (coeff21 K) := by
    rw [← map_mul, ← map_mul, coefficient_determinant]
  simp only [lineProjection, secondEquation, map_add, map_mul, aeval_C,
    algebraMap_eq, aeval_X, projectedVariable,
    show (1 : Fin 3) ≠ 0 from by decide, ↓reduceIte]
  calc
    (C (coeff21 K) * (C (coeff22 K) * X (0 : Fin 3) - C (coeff12 K) * X 1) +
        C (coeff22 K) * (- C (coeff21 K) * X 0 + C (coeff11 K) * X 1)) =
        (C (coeff11 K) * C (coeff22 K) - C (coeff12 K) * C (coeff21 K)) * X 1 := by ring
    _ = 0 := by rw [hdet, sub_self, zero_mul]

end

end MO100869
end

/- 来源模块：ProjectionKernel。 -/
section

/-!
验证坐标投影的核恰好是两条一次方程生成的理想。
这些核心引理供饱和性和三个标准仿射图的平坦性证明共同使用。
-/

namespace MO100869

noncomputable section

variable (K : Type*) [Field K] [CharZero K]

open MvPolynomial

/-- 显式指定基础环，避免嵌套多项式环的半环投影阻碍商类型推断。 -/
instance planeRingHasQuotient : HasQuotient (planeRing K) (Ideal (planeRing K)) :=
  @Ideal.instHasQuotient (planeRing K) (inferInstance : Ring (planeRing K))

/-- 投影消去两个理想生成元，因此消去整个理想。 -/
theorem lineIdeal_le_kernel : lineIdeal K ≤ RingHom.ker (lineProjection K) := by
  apply Ideal.span_le.mpr
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact lineProjection_first K
  · exact lineProjection_second K

/-- 第一坐标与其投影之差正好为第一条原始方程。 -/
theorem first_projection_defect : X (0 : Fin 3) - lineProjection K (X 0) = firstEquation K := by
  have ht : (C (coeff11 K) : planeRing K) + C (coeff22 K) = 1 := by
    rw [← map_add, coefficient_trace, map_one]
  have hh : (C (coeff22 K) : planeRing K) = 1 - C (coeff11 K) := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using ht
  simp only [lineProjection, aeval_X, projectedVariable, ↓reduceIte, firstEquation]
  rw [hh]
  ring

/-- 第二坐标的投影之差为第二条方程。 -/
theorem second_projection_defect : X (1 : Fin 3) - lineProjection K (X 1) = secondEquation K := by
  have ht : (C (coeff11 K) : planeRing K) + C (coeff22 K) = 1 := by
    rw [← map_add, coefficient_trace, map_one]
  have he : (C (coeff11 K) : planeRing K) = 1 - C (coeff22 K) :=
    eq_sub_iff_add_eq.mpr ht
  simp only [lineProjection, aeval_X, projectedVariable,
    show (1 : Fin 3) ≠ 0 from by decide, ↓reduceIte, secondEquation]
  rw [he]
  ring

/-- 每个坐标的投影改变量都在两条线性方程的理想中。 -/
theorem variable_projection_defect_mem (i : Fin 3) :
    X i - lineProjection K (X i) ∈ lineIdeal K := by
  fin_cases i
  · change X (0 : Fin 3) - lineProjection K (X 0) ∈ lineIdeal K
    rw [first_projection_defect K]
    exact Ideal.subset_span (by simp)
  · change X (1 : Fin 3) - lineProjection K (X 1) ∈ lineIdeal K
    rw [second_projection_defect K]
    exact Ideal.subset_span (by simp)
  · simp [lineProjection, projectedVariable]

/-- 多项式归纳把坐标改变量推广到任意多项式，不以未证明的商环性质作假设。 -/
theorem polynomial_projection_defect_mem (p : planeRing K) :
    p - lineProjection K p ∈ lineIdeal K := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineProjection]
  | add p q hp hq =>
      have hsum := (lineIdeal K).add_mem hp hq
      convert hsum using 1 <;> simp only [map_add] <;> ring
  | mul_X p i hp =>
      have hleft := (lineIdeal K).mul_mem_left (X i) hp
      have hright := (lineIdeal K).mul_mem_left (lineProjection K p)
        (variable_projection_defect_mem K i)
      have hsum := (lineIdeal K).add_mem hleft hright
      convert hsum using 1 <;> simp only [map_mul] <;> ring

/-- 投影的核恰好是实际定义的两生成理想。 -/
theorem lineProjection_kernel : RingHom.ker (lineProjection K) = lineIdeal K := by
  apply le_antisymm
  · intro p hp
    have hzero : lineProjection K p = 0 := hp
    simpa only [hzero, sub_zero p] using polynomial_projection_defect_mem K p
  · exact lineIdeal_le_kernel K

end

end MO100869
end

/- 来源模块：Saturation。 -/
section

/-!
第三坐标未出现在两条线性方程中。投影固定它，因此它在商环中是
非零因子；这给出无关理想饱和的精确代数检验。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable (K : Type*) [Field K] [CharZero K]

/-- 标准射影坐标的饱和性：同一指数的三个坐标幂乘入理想即可恢复原多项式。 -/
def PlaneSaturated {A : Type*} [CommRing A] (I : Ideal (MvPolynomial (Fin 3) A)) : Prop :=
  ∀ p, (∃ n : ℕ, ∀ i : Fin 3, (X i) ^ n * p ∈ I) → p ∈ I

/-- 投影严格固定第三坐标。 -/
theorem lineProjection_third : lineProjection K (X (2 : Fin 3)) = X 2 := by
  simp [lineProjection, projectedVariable]

/-- 乘第三坐标任意次幂不会把理想外的元素送入该理想。 -/
theorem lineIdeal_cancel_third_power (p : planeRing K) (n : ℕ)
    (hp : (X (2 : Fin 3)) ^ n * p ∈ lineIdeal K) : p ∈ lineIdeal K := by
  have hzero : lineProjection K ((X (2 : Fin 3)) ^ n * p) = 0 :=
    lineIdeal_le_kernel K hp
  rw [map_mul, map_pow, lineProjection_third K] at hzero
  have hpow : (X (2 : Fin 3) : planeRing K) ^ n ≠ 0 := pow_ne_zero n (X_ne_zero _)
  have hpzero : lineProjection K p = 0 := (mul_eq_zero.mp hzero).resolve_left hpow
  have hmem : p ∈ RingHom.ker (lineProjection K) := hpzero
  rw [lineProjection_kernel K] at hmem
  exact hmem

/-- 实际两生成理想是饱和理想，不是随意选择的同 Proj 非饱和表示。 -/
theorem lineIdeal_saturated : PlaneSaturated (A := nodalA K) (lineIdeal K) := by
  intro p hp
  obtain ⟨n, hn⟩ := hp
  exact lineIdeal_cancel_third_power K p n (hn 2)

end

end MO100869
end

/- 来源模块：Homogeneity。 -/
section

/-!
使用 Mathlib 的标准总次数分次验证两条方程及其生成理想的齐次性。
这里的次数一是实际嵌入次数，不是对抽象纤维外形的描述。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable (K : Type*) [Field K] [CharZero K]

/-- 本题明确选择所有三个变量次数均为一的标准分次。 -/
instance standardPlaneGrading (A : Type*) [CommRing A] :
    GradedAlgebra (homogeneousSubmodule (Fin 3) A) :=
  MvPolynomial.gradedAlgebra (σ := Fin 3) (R := A)

/-- 第一条方程的两个单项式均为一次。 -/
theorem firstEquation_homogeneous : (firstEquation K).IsHomogeneous 1 := by
  exact (isHomogeneous_C_mul_X (coeff11 K) (0 : Fin 3)).add
    (isHomogeneous_C_mul_X (coeff12 K) (1 : Fin 3))

/-- 第二条方程也为一次齐次式。 -/
theorem secondEquation_homogeneous : (secondEquation K).IsHomogeneous 1 := by
  exact (isHomogeneous_C_mul_X (coeff21 K) (0 : Fin 3)).add
    (isHomogeneous_C_mul_X (coeff22 K) (1 : Fin 3))

/-- 两个齐次生成元使整个理想按标准总次数分次齐次。 -/
theorem lineIdeal_homogeneous :
    (lineIdeal K).IsHomogeneous (homogeneousSubmodule (Fin 3) (nodalA K)) := by
  apply Ideal.homogeneous_span
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact ⟨1, firstEquation_homogeneous K⟩
  · exact ⟨1, secondEquation_homogeneous K⟩

end

end MO100869
end

/- 来源模块：FiniteType。 -/
section

/-!
本文件证明节点坐标代数的有限型性质，只是 MO100869 反例构造的辅助引理。
采用显式两个生成元，完全避免预先假设节点代数为 Noetherian 环。
证明不需要特征零；任意域上的粘合条件都适用。
-/

open Polynomial

namespace MO100869

noncomputable section

variable (K : Type*) [Field K]

/--
粘合条件给出精确分解：先除去常数项得到因子 X，再在 1 处求值
得到第二个因子 X - 1。因此余项是第二截面的倍数。
-/
private theorem nodalA_exists_const_add_section_mul (f : K[X]) (hf : f ∈ nodalA K) :
    ∃ q : K[X], f = C (eval 0 f) + secondSection K * q := by
  have hf01 : eval 0 f = eval 1 f := hf
  have hx : (X : K[X]) ∣ f - C (eval 0 f) := by
    simpa using (X_sub_C_dvd_sub_C_eval (p := f) (a := (0 : K)))
  obtain ⟨q, hq⟩ := hx
  have hq1 : IsRoot q (1 : K) := by
    change eval 1 q = 0
    have heval := congrArg (eval (1 : K)) hq
    simpa [← hf01] using heval.symm
  have hx1 : (X - 1 : K[X]) ∣ q := by
    simpa only [map_one] using (dvd_iff_isRoot.mpr hq1)
  obtain ⟨r, hr⟩ := hx1
  refine ⟨r, ?_⟩
  calc
    f = C (eval 0 f) + (f - C (eval 0 f)) := by ring
    _ = C (eval 0 f) + secondSection K * r := by
      rw [hq, hr]
      dsimp [secondSection]
      ring

/--
同时维护两个倍数属于生成子代数的归纳不变量。
乘以 X 时，第一个倍数变成第二个；第二个借助 X² = X + X*(X-1)
化为第二个倍数与两个第一截面因子的和，所以不引入额外生成元。
-/
private theorem section_mul_mem_nodal_adjoin (q : K[X]) :
    secondSection K * q ∈
        Algebra.adjoin K ({secondSection K, X * secondSection K} : Set K[X]) ∧
      (X * secondSection K) * q ∈
        Algebra.adjoin K ({secondSection K, X * secondSection K} : Set K[X]) := by
  let B : Subalgebra K K[X] :=
    Algebra.adjoin K ({secondSection K, X * secondSection K} : Set K[X])
  have ha : secondSection K ∈ B := Algebra.subset_adjoin (by simp)
  have hb : X * secondSection K ∈ B := Algebra.subset_adjoin (by simp)
  change secondSection K * q ∈ B ∧ (X * secondSection K) * q ∈ B
  induction q using Polynomial.induction_on with
  | C c =>
      have hc : C c ∈ B := B.algebraMap_mem c
      exact ⟨B.mul_mem ha hc, B.mul_mem hb hc⟩
  | add p q hp hq =>
      constructor
      · simpa only [mul_add] using B.add_mem hp.1 hq.1
      · simpa only [mul_add] using B.add_mem hp.2 hq.2
  | monomial n c hp =>
      -- 当前 Mathlib 的第三个归纳分支递增单项式次数，需要先展开幂。
      let p : K[X] := C c * X ^ n
      have hstep : C c * X ^ (n + 1) = p * X := by
        dsimp [p]
        rw [pow_succ, mul_assoc]
      rw [hstep]
      change secondSection K * p ∈ B ∧ (X * secondSection K) * p ∈ B at hp
      constructor
      · have hrewrite : secondSection K * (p * X) = (X * secondSection K) * p := by
          ring
        rw [hrewrite]
        exact hp.2
      · have hrewrite :
            (X * secondSection K) * (p * X) =
              (X * secondSection K) * p + secondSection K * (secondSection K * p) := by
          dsimp [secondSection]
          ring
        rw [hrewrite]
        exact B.add_mem hp.2 (B.mul_mem ha hp.1)

/-- 节点坐标代数由 X*(X-1) 与 X²*(X-1) 显式生成。 -/
theorem nodalA_eq_adjoin : nodalA K =
    Algebra.adjoin K ({secondSection K, X * secondSection K} : Set K[X]) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨q, hq⟩ := nodalA_exists_const_add_section_mul K f hf
    rw [hq]
    exact (Algebra.adjoin K
      ({secondSection K, X * secondSection K} : Set K[X])).add_mem
        ((Algebra.adjoin K
          ({secondSection K, X * secondSection K} : Set K[X])).algebraMap_mem (eval 0 f))
        (section_mul_mem_nodal_adjoin K q).1
  · apply Algebra.adjoin_le
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · change eval 0 (secondSection K) = eval 1 (secondSection K)
      simp [secondSection]
    · change eval 0 (X * secondSection K) = eval 1 (X * secondSection K)
      simp [secondSection]

/-- 任意域上的节点坐标代数都是有限型代数，不需要特征零假设。 -/
theorem nodalA_finiteType : Algebra.FiniteType K (nodalA K) := by
  classical
  apply (Subalgebra.fg_iff_finiteType (nodalA K)).mp
  refine ⟨{secondSection K, X * secondSection K}, ?_⟩
  simpa only [Finset.coe_insert, Finset.coe_singleton] using (nodalA_eq_adjoin K).symm

end

end MO100869
end

/- 来源模块：NonPrincipal。 -/
section

/-!
本文件只证明主代理定义的整个三元多项式理想非主。
通过原点取值和前两个变量的一次系数，将任意主生成元降为方程模的循环生成元。
论证不要求假定生成元齐次，也不重新定义系数、方程或理想。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable (K : Type*) [Field K]

/-- 把三个变量都置为零，得到以节点代数为值的原点代数同态。 -/
def origin : planeRing K →ₐ[nodalA K] nodalA K :=
  aeval (fun _ : Fin 3 => (0 : nodalA K))

/-- 先对前两个变量求偏导，再在原点取值，提取两个一次系数。 -/
def linearCoeffs (p : planeRing K) : nodalA K × nodalA K :=
  (origin K (pderiv (0 : Fin 3) p), origin K (pderiv (1 : Fin 3) p))

@[simp] theorem origin_C (a : nodalA K) : origin K (C a) = a := by
  simp [origin]

@[simp] theorem origin_X (i : Fin 3) : origin K (X i) = 0 := by
  simp [origin]

@[simp] theorem linearCoeffs_zero : linearCoeffs K 0 = 0 := by
  simp [linearCoeffs]

@[simp] theorem linearCoeffs_C (a : nodalA K) : linearCoeffs K (C a) = 0 := by
  simp [linearCoeffs]

/-- 一次系数对加法可加。 -/
theorem linearCoeffs_add (p q : planeRing K) :
    linearCoeffs K (p + q) = linearCoeffs K p + linearCoeffs K q := by
  simp [linearCoeffs, map_add]

/-- 偏导的乘积法则在原点给出一阶系数的精确乘积公式。 -/
theorem linearCoeffs_mul (p q : planeRing K) :
    linearCoeffs K (p * q) =
      origin K p • linearCoeffs K q + origin K q • linearCoeffs K p := by
  -- 显式逐坐标计算，避免交换律在嵌套的标量与乘积上引发过量化简搜索。
  apply Prod.ext
  · change origin K (pderiv (0 : Fin 3) (p * q)) =
      origin K p * origin K (pderiv (0 : Fin 3) q) +
        origin K q * origin K (pderiv (0 : Fin 3) p)
    rw [pderiv_mul, map_add, map_mul, map_mul]
    ring
  · change origin K (pderiv (1 : Fin 3) (p * q)) =
      origin K p * origin K (pderiv (1 : Fin 3) q) +
        origin K q * origin K (pderiv (1 : Fin 3) p)
    rw [pderiv_mul, map_add, map_mul, map_mul]
    ring

/-- 乘以基础代数中的常数，只会对一次系数作相同的标量乘法。 -/
theorem linearCoeffs_C_mul (a : nodalA K) (p : planeRing K) :
    linearCoeffs K (C a * p) = a • linearCoeffs K p := by
  rw [linearCoeffs_mul]
  simp

variable [CharZero K]

@[simp] theorem origin_firstEquation : origin K (firstEquation K) = 0 := by
  simp [firstEquation]

@[simp] theorem origin_secondEquation : origin K (secondEquation K) = 0 := by
  simp [secondEquation]

/-- 第一条方程的一次系数正是第一行显式矩阵系数。 -/
@[simp] theorem linearCoeffs_firstEquation :
    linearCoeffs K (firstEquation K) = (coeff11 K, coeff12 K) := by
  simp [linearCoeffs, firstEquation, origin]

/-- 第二条方程的一次系数正是第二行显式矩阵系数。 -/
@[simp] theorem linearCoeffs_secondEquation :
    linearCoeffs K (secondEquation K) = (coeff21 K, coeff22 K) := by
  simp [linearCoeffs, secondEquation, origin]

/-- 第一行系数是第一条对偶截面在已有方程映射下的像。 -/
private theorem firstEquation_linearCoeffs_mem :
    linearCoeffs K (firstEquation K) ∈ lineEquationModule K := by
  refine ⟨(⟨dualFirst K, dualFirst_mem K⟩ : dualM K), ?_⟩
  rw [linearCoeffs_firstEquation]
  rfl

/-- 第二行系数是第二条对偶截面在已有方程映射下的像。 -/
private theorem secondEquation_linearCoeffs_mem :
    linearCoeffs K (secondEquation K) ∈ lineEquationModule K := by
  refine ⟨(⟨dualSecond K, dualSecond_mem K⟩ : dualM K), ?_⟩
  rw [linearCoeffs_secondEquation]
  rfl

/--
对理想张成作归纳，同时保留原点为零与一次系数属于方程模两个性质。
乘法分支用原点为零消去乘积法则中的交叉项，故允许任意高次的乘数。
-/
theorem lineIdeal_origin_and_linearCoeffs (p : planeRing K) (hp : p ∈ lineIdeal K) :
    origin K p = 0 ∧ linearCoeffs K p ∈ lineEquationModule K := by
  change p ∈ Submodule.span (planeRing K)
    ({firstEquation K, secondEquation K} : Set (planeRing K)) at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact ⟨origin_firstEquation K, firstEquation_linearCoeffs_mem K⟩
      · exact ⟨origin_secondEquation K, secondEquation_linearCoeffs_mem K⟩
  | zero =>
      exact ⟨map_zero _, by simp⟩
  | add p q hp hq ihp ihq =>
      constructor
      · rw [map_add, ihp.1, ihq.1, add_zero]
      · rw [linearCoeffs_add]
        exact (lineEquationModule K).add_mem ihp.2 ihq.2
  | smul a p hp ih =>
      change origin K (a * p) = 0 ∧ linearCoeffs K (a * p) ∈ lineEquationModule K
      constructor
      · rw [map_mul, ih.1, mul_zero]
      · rw [linearCoeffs_mul, ih.1, zero_smul, add_zero]
        exact (lineEquationModule K).smul_mem (origin K a) ih.2

/--
每个方程模向量都能提升为理想中的显式一次式。
提升的两个系数由对偶扭曲模的真实二生成定理取得，确实属于节点代数。
-/
theorem lineEquationModule_lift (q : nodalA K × nodalA K)
    (hq : q ∈ lineEquationModule K) :
    ∃ p : planeRing K, p ∈ lineIdeal K ∧ linearCoeffs K p = q := by
  obtain ⟨m, rfl⟩ := hq
  obtain ⟨a, b, hab⟩ := dualM_generated_by_two K m.property
  let alpha : dualM K := ⟨dualFirst K, dualFirst_mem K⟩
  let beta : dualM K := ⟨dualSecond K, dualSecond_mem K⟩
  have hm : m = a • alpha + b • beta := by
    apply Subtype.ext
    exact hab
  have hfirst : firstEquation K ∈ lineIdeal K := Ideal.subset_span (by simp)
  have hsecond : secondEquation K ∈ lineIdeal K := Ideal.subset_span (by simp)
  refine ⟨C a * firstEquation K + C b * secondEquation K,
    (lineIdeal K).add_mem
      ((lineIdeal K).mul_mem_left (C a) hfirst)
      ((lineIdeal K).mul_mem_left (C b) hsecond), ?_⟩
  calc
    linearCoeffs K (C a * firstEquation K + C b * secondEquation K) =
        a • (equationMap K) alpha + b • (equationMap K) beta := by
      rw [linearCoeffs_add, linearCoeffs_C_mul, linearCoeffs_C_mul,
        linearCoeffs_firstEquation, linearCoeffs_secondEquation]
      rfl
    _ = (equationMap K) (a • alpha + b • beta) := by
      rw [map_add, map_smul, map_smul]
    _ = (equationMap K) m := by rw [← hm]

/--
整个理想不能由任意一个多项式生成；这里没有对假想生成元施加齐次假设。
若 p = h*F，则 F 的常数项为零使一次系数等于 origin(h) 乘以 F 的一次系数，
结合上一提升定理，将迫使已经证明非循环的方程模变成循环模。
-/
theorem lineIdeal_not_generated_by_one :
    ¬ ∃ F : planeRing K, ∀ p : planeRing K,
      p ∈ lineIdeal K ↔ ∃ a : planeRing K, a * F = p := by
  rintro ⟨F, hF⟩
  have hFmem : F ∈ lineIdeal K := (hF F).mpr ⟨1, one_mul F⟩
  obtain ⟨hFzero, hFcoeff⟩ := lineIdeal_origin_and_linearCoeffs K F hFmem
  apply lineEquationModule_not_cyclic K
  refine ⟨linearCoeffs K F, hFcoeff, ?_⟩
  intro q hq
  obtain ⟨p, hp, hpq⟩ := lineEquationModule_lift K q hq
  obtain ⟨a, ha⟩ := (hF p).mp hp
  refine ⟨origin K a, ?_⟩
  calc
    origin K a • linearCoeffs K F = linearCoeffs K (a * F) := by
      rw [linearCoeffs_mul, hFzero, zero_smul, add_zero]
    _ = linearCoeffs K p := by rw [ha]
    _ = q := hpq

/-- 以 Mathlib 的标准主理想定义表述最终非主结论。 -/
theorem lineIdeal_not_principal : ¬ (lineIdeal K).IsPrincipal := by
  rintro ⟨⟨F, hF⟩⟩
  apply lineIdeal_not_generated_by_one K
  refine ⟨F, ?_⟩
  intro p
  rw [hF]
  exact Ideal.mem_span_singleton'

end

end MO100869
end

/- 来源模块：Fibers。 -/
section

/-!
本文件保留三元多项式环中的完整嵌入，证明任意域值点的纤维理想
由一个非零的一次齐次多项式生成，不以抽象射影空间同构替代理想等式。
系数矩阵的迹为一、行列式为零，保证至少一行可在纤维中充当生成元。
-/

namespace MO100869

noncomputable section

open MvPolynomial

/-- 若第二个元素是第一个的倍数，则二者生成的理想等于第一个的主理想。 -/
private theorem span_pair_eq_singleton_of_mul {R : Type*} [CommSemiring R]
    (p q a : R) (ha : a * p = q) :
    Ideal.span ({p, q} : Set R) = Ideal.span ({p} : Set R) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mem_span_singleton'.mpr ⟨a, ha⟩
  · apply Ideal.span_mono
    intro r hr
    have hrp : r = p := Set.mem_singleton_iff.mp hr
    rw [hrp]
    simp

/--
域上秩一且迹为一的二阶矩阵给出一个非零一次齐次生成元。
只在当前分支已经证明非零的对角系数上作除法，故不额外限制目标域特征。
-/
private theorem fiber_matrix_principal (F : Type*) [Field F] (e f g h : F)
    (htrace : e + h = 1) (hdet : e * h = f * g) :
    ∃ G : MvPolynomial (Fin 3) F, G ≠ 0 ∧ G.IsHomogeneous 1 ∧
      Ideal.span ({C e * X (0 : Fin 3) + C f * X 1, C g * X (0 : Fin 3) + C h * X 1} :
        Set (MvPolynomial (Fin 3) F)) = Ideal.span {G} := by
  let P : MvPolynomial (Fin 3) F := C e * X (0 : Fin 3) + C f * X 1
  let Q : MvPolynomial (Fin 3) F := C g * X (0 : Fin 3) + C h * X 1
  change ∃ G : MvPolynomial (Fin 3) F, G ≠ 0 ∧ G.IsHomogeneous 1 ∧
    Ideal.span ({P, Q} : Set (MvPolynomial (Fin 3) F)) = Ideal.span {G}
  by_cases he : e = 0
  · have hh : h ≠ 0 := by
      have hh1 : h = 1 := by simpa [he] using htrace
      rw [hh1]
      exact one_ne_zero
    have hfh : (f / h) * h = f := div_mul_cancel₀ f hh
    have hfg : (f / h) * g = e := by
      apply mul_right_cancel₀ hh
      calc
        ((f / h) * g) * h = ((f / h) * h) * g := by ring
        _ = f * g := by rw [hfh]
        _ = e * h := hdet.symm
    have hmul : C (f / h) * Q = P := by
      dsimp [P, Q]
      calc
        C (f / h) * (C g * X (0 : Fin 3) + C h * X 1) =
            C ((f / h) * g) * X (0 : Fin 3) + C ((f / h) * h) * X 1 := by
          rw [map_mul, map_mul]
          ring
        _ = C e * X (0 : Fin 3) + C f * X 1 := by rw [hfg, hfh]
    refine ⟨Q, ?_, ?_, ?_⟩
    · intro hzero
      have hvalue := congrArg
        (fun p : MvPolynomial (Fin 3) F =>
          aeval (fun i : Fin 3 => if i = 1 then (1 : F) else 0) p) hzero
      apply hh
      simpa [Q] using hvalue
    · exact (isHomogeneous_C_mul_X g (0 : Fin 3)).add
        (isHomogeneous_C_mul_X h (1 : Fin 3))
    · calc
        Ideal.span ({P, Q} : Set (MvPolynomial (Fin 3) F)) = Ideal.span {Q, P} := by
          rw [Set.pair_comm P Q]
        _ = Ideal.span {Q} := span_pair_eq_singleton_of_mul Q P (C (f / h)) hmul
  · have hge : (g / e) * e = g := div_mul_cancel₀ g he
    have hgf : (g / e) * f = h := by
      apply mul_right_cancel₀ he
      calc
        ((g / e) * f) * e = ((g / e) * e) * f := by ring
        _ = g * f := by rw [hge]
        _ = h * e := by simpa only [mul_comm] using hdet.symm
    have hmul : C (g / e) * P = Q := by
      dsimp [P, Q]
      calc
        C (g / e) * (C e * X (0 : Fin 3) + C f * X 1) =
            C ((g / e) * e) * X (0 : Fin 3) + C ((g / e) * f) * X 1 := by
          rw [map_mul, map_mul]
          ring
        _ = C g * X (0 : Fin 3) + C h * X 1 := by rw [hge, hgf]
    refine ⟨P, ?_, ?_, ?_⟩
    · intro hzero
      have hvalue := congrArg
        (fun p : MvPolynomial (Fin 3) F =>
          aeval (fun i : Fin 3 => if i = 0 then (1 : F) else 0) p) hzero
      apply he
      simpa [P] using hvalue
    · exact (isHomogeneous_C_mul_X e (0 : Fin 3)).add
        (isHomogeneous_C_mul_X f (1 : Fin 3))
    · exact span_pair_eq_singleton_of_mul P Q (C (g / e)) hmul

variable (K : Type*) [Field K] [CharZero K]

/--
任意域值点上的完整纤维理想，是由一个非零一次齐次多项式生成的主理想。
结论在原有三个变量中给出理想的精确等式，不需要极大理想或代数几何 API。
-/
theorem lineIdeal_fiber_principal (F : Type*) [Field F] (φ : nodalA K →+* F) :
    ∃ G : MvPolynomial (Fin 3) F, G ≠ 0 ∧ G.IsHomogeneous 1 ∧
      Ideal.map (MvPolynomial.map φ) (lineIdeal K) = Ideal.span {G} := by
  have htrace : φ (coeff11 K) + φ (coeff22 K) = 1 := by
    simpa only [map_add, map_one] using congrArg φ (coefficient_trace K)
  have hdet : φ (coeff11 K) * φ (coeff22 K) = φ (coeff12 K) * φ (coeff21 K) := by
    simpa only [map_mul] using congrArg φ (coefficient_determinant K)
  have hmap : Ideal.map (MvPolynomial.map φ) (lineIdeal K) =
      Ideal.span ({C (φ (coeff11 K)) * X (0 : Fin 3) + C (φ (coeff12 K)) * X 1,
        C (φ (coeff21 K)) * X (0 : Fin 3) + C (φ (coeff22 K)) * X 1} :
          Set (MvPolynomial (Fin 3) F)) := by
    simp only [lineIdeal, Ideal.map_span, Set.image_pair, firstEquation, secondEquation,
      map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
  obtain ⟨G, hG, hhomogeneous, hspan⟩ := fiber_matrix_principal F
    (φ (coeff11 K)) (φ (coeff12 K)) (φ (coeff21 K)) (φ (coeff22 K)) htrace hdet
  exact ⟨G, hG, hhomogeneous, hmap.trans hspan⟩

end

end MO100869
end

/- 来源模块：CounterexampleCore。 -/
section

/-!
装配已验证条件；本模块明确保留尚待独立模块提供的三图平坦性作为参数。
它是条件引理，不代表完整反例已经通过。
基础域固定为复数，只作为一般全称断言的一个合法见证；原断言本身
仍量化任意代数闭域与任意有限生成代数，不增加整环或特征零前提。
-/

namespace MO100869

noncomputable section

open MvPolynomial

/-- 标准齐次理想定义与声明中逐齐次分量的表述一致。 -/
theorem lineIdeal_statement_homogeneous :
    OMA.S_mo_100869.planeHomogeneous (A := nodalA ℂ) (lineIdeal ℂ) := by
  intro p hp n
  exact MvPolynomial.homogeneousComponent_mem_of_mem (lineIdeal_homogeneous ℂ) hp n

/-- 在每个极大理想的剩余域上使用完整三坐标纤维理想等式。 -/
theorem lineIdeal_statement_fibers :
    OMA.S_mo_100869.closedPlaneCurveFibers (A := nodalA ℂ) (lineIdeal ℂ) 1 := by
  intro m hm
  have : m.IsMaximal := hm
  letI : Field (nodalA ℂ ⧸ m) := Ideal.Quotient.field m
  exact lineIdeal_fiber_principal ℂ (nodalA ℂ ⧸ m) (Ideal.Quotient.mk m)

/-- 全部原始条件成立，但理想不是主理想，所以一般全局方程断言为假。 -/
theorem counterexample_of_flatCharts
    (hflat : OMA.S_mo_100869.flatStandardCharts (A := nodalA ℂ) (lineIdeal ℂ)) :
    ¬ OMA.S_mo_100869.globalEquationAssertion := by
  intro h
  have hhom := lineIdeal_statement_homogeneous
  have hsat : OMA.S_mo_100869.planeSaturated (A := nodalA ℂ) (lineIdeal ℂ) :=
    lineIdeal_saturated ℂ
  have hfibers := lineIdeal_statement_fibers
  obtain ⟨F, _hdegree, hF⟩ :=
    h ℂ (nodalA ℂ) (nodalA_finiteType ℂ) (lineIdeal ℂ) 1 (by decide)
      hhom hsat hflat hfibers
  apply lineIdeal_not_generated_by_one ℂ
  refine ⟨F, ?_⟩
  intro p
  rw [hF]
  exact Ideal.mem_span_singleton'

end

end MO100869
end

/- 来源模块：ChartFlat。 -/
section

/-!
三个标准仿射图的平坦性。

对第 i 个图，将自由多项式环在投影坐标 Q(Xᵢ) 处局部化，再将每个
坐标 Q(Xⱼ) 同时除以 Q(Xᵢ)。两条一次关系因共同缩放而继续为零，
第 i 个坐标变成一。图的坐标环因此成为该平坦局部化的 A 模回缩。
这里的结论就是三个 Xi=1 去齐次图的模平坦性，不使用 Proj API。
-/

namespace MO100869

noncomputable section

/--
在抽象系数环上证明归一化回缩给出的标准图平坦性。

整个商代数构造先在这里完成，最终只把模平坦性的结论应用到具体节点环。
这样不需要在嵌套多项式的 Ring/Semiring 实例之间反复展开商同态。
-/
theorem normalized_chart_flat {A : Type*} [CommRing A]
    (Q : MvPolynomial (Fin 3) A →ₐ[A] MvPolynomial (Fin 3) A)
    (I : Ideal (MvPolynomial (Fin 3) A)) (i : Fin 3)
    (f : MvPolynomial (Fin 3) A →ₐ[A] Localization.Away (Q (MvPolynomial.X i)))
    (hkill : ∀ p, p ∈ I ⊔ Ideal.span {MvPolynomial.X i - 1} → f p = 0)
    (hvariable : ∀ j : Fin 3,
      f (MvPolynomial.X j) =
        algebraMap (MvPolynomial (Fin 3) A) (Localization.Away (Q (MvPolynomial.X i)))
          (Q (MvPolynomial.X j)) * IsLocalization.Away.invSelf (Q (MvPolynomial.X i)))
    (hprojection : ∀ j : Fin 3, MvPolynomial.X j - Q (MvPolynomial.X j) ∈ I) :
    Module.Flat A (MvPolynomial (Fin 3) A ⧸ (I ⊔ Ideal.span {MvPolynomial.X i - 1})) := by
  let H : Ideal (MvPolynomial (Fin 3) A) := I ⊔ Ideal.span {MvPolynomial.X i - 1}
  let B := MvPolynomial (Fin 3) A ⧸ H
  let T := Localization.Away (Q (MvPolynomial.X i))
  let π : MvPolynomial (Fin 3) A →ₐ[A] B :=
    Ideal.Quotient.mkₐ (A := MvPolynomial (Fin 3) A) A H
  let sectionMap : B →ₐ[A] T :=
    Ideal.Quotient.liftₐ (R₁ := A) (A := MvPolynomial (Fin 3) A) (B := T) H f hkill
  have hxi : π (MvPolynomial.X i) = 1 := by
    apply sub_eq_zero.mp
    change Ideal.Quotient.mk H (MvPolynomial.X i - 1) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (le_sup_right : Ideal.span {MvPolynomial.X i - 1} ≤ H)
      (Ideal.subset_span (by simp))
  have hproj (j : Fin 3) : π (Q (MvPolynomial.X j)) = π (MvPolynomial.X j) := by
    symm
    apply Ideal.Quotient.eq.mpr
    exact (le_sup_left : I ≤ H) (hprojection j)
  have hdenom : π (Q (MvPolynomial.X i)) = 1 := (hproj i).trans hxi
  let r : T →ₐ[A] B :=
    IsLocalization.Away.liftAlgHom (A := A) (R := MvPolynomial (Fin 3) A)
      (S := T) (P := B) (f := π) (Q (MvPolynomial.X i))
      (by rw [hdenom]; exact isUnit_one)
  have hr (p : MvPolynomial (Fin 3) A) :
      r (algebraMap (MvPolynomial (Fin 3) A) T p) = π p := by
    simp [r, IsLocalization.Away.liftAlgHom_apply]
  have hinv : r (IsLocalization.Away.invSelf (Q (MvPolynomial.X i))) = 1 := by
    have h := congrArg r
      (IsLocalization.Away.mul_invSelf (S := T) (Q (MvPolynomial.X i)))
    simpa only [map_mul, map_one, hr, hdenom, one_mul] using h
  have hcomp : r.comp f = π := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, hvariable, map_mul, hinv, mul_one]
    exact (hr (Q (MvPolynomial.X j))).trans (hproj j)
  have hsplit : r.comp sectionMap = AlgHom.id A B := by
    apply AlgHom.ext
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective
      (A := MvPolynomial (Fin 3) A) A H q
    change r (f p) = π p
    exact AlgHom.congr_fun hcomp p
  have : Module.Flat A T := by infer_instance
  exact Module.Flat.of_retract sectionMap.toLinearMap r.toLinearMap
    (congrArg AlgHom.toLinearMap hsplit)

variable (K : Type*) [Field K] [CharZero K]

open MvPolynomial

/-- 第 i 个标准图：在原来的两条关系之外再加入 Xi=1。 -/
def chartIdeal (i : Fin 3) : Ideal (planeRing K) :=
  lineIdeal K ⊔ Ideal.span {X i - 1}

/-- 标准图的实际坐标商环，保持原题给定的嵌入坐标。 -/
abbrev chartRing (i : Fin 3) := planeRing K ⧸ chartIdeal K i

/-- 局部化自由多项式环，而不是局部化尚待证明平坦的商环。 -/
abbrev chartLocalization (i : Fin 3) :=
  Localization.Away (lineProjection K (X i))

/-- 归一化同态：所有投影坐标共同乘以同一个分母逆元。 -/
def chartNormalization (i : Fin 3) :
    planeRing K →ₐ[nodalA K] chartLocalization K i :=
  aeval fun j =>
    algebraMap (planeRing K) (chartLocalization K i) (lineProjection K (X j)) *
      IsLocalization.Away.invSelf (lineProjection K (X i))

/-- 变量的像直接给出后续回缩所需的归一化公式。 -/
@[simp] theorem chartNormalization_X (i j : Fin 3) :
    chartNormalization K i (X j) =
      algebraMap (planeRing K) (chartLocalization K i) (lineProjection K (X j)) *
        IsLocalization.Away.invSelf (lineProjection K (X i)) :=
  aeval_X _ _

/-- 归一化固定基础代数的系数，沿实际的代数塔送入局部化。 -/
@[simp] theorem chartNormalization_C (i : Fin 3) (a : nodalA K) :
    chartNormalization K i (C a) =
      algebraMap (planeRing K) (chartLocalization K i) (C a) := by
  rw [chartNormalization, aeval_C]
  exact (IsScalarTower.algebraMap_apply
    (nodalA K) (planeRing K) (chartLocalization K i) a).symm

/-- 一次式只多出一个共同逆元；不把这个公式错误推广到任意次数。 -/
theorem chartNormalization_linear (i j l : Fin 3) (a b : nodalA K) :
    chartNormalization K i (C a * X j + C b * X l) =
      algebraMap (planeRing K) (chartLocalization K i)
        (lineProjection K (C a * X j + C b * X l)) *
          IsLocalization.Away.invSelf (lineProjection K (X i)) := by
  simp only [map_add, map_mul, chartNormalization_C, chartNormalization_X,
    lineProjection, aeval_C, aeval_X, algebraMap_eq]
  ring

/-- 第一条原始一次方程在归一化后仍为零。 -/
theorem chartNormalization_first (i : Fin 3) :
    chartNormalization K i (firstEquation K) = 0 := by
  change chartNormalization K i
    (C (coeff11 K) * X 0 + C (coeff12 K) * X 1) = 0
  rw [chartNormalization_linear]
  change algebraMap (planeRing K) (chartLocalization K i)
    (lineProjection K (firstEquation K)) * _ = 0
  rw [lineProjection_first, map_zero, zero_mul]

/-- 第二条方程与第一条使用同一逆元，因此同样被消去。 -/
theorem chartNormalization_second (i : Fin 3) :
    chartNormalization K i (secondEquation K) = 0 := by
  change chartNormalization K i
    (C (coeff21 K) * X 0 + C (coeff22 K) * X 1) = 0
  rw [chartNormalization_linear]
  change algebraMap (planeRing K) (chartLocalization K i)
    (lineProjection K (secondEquation K)) * _ = 0
  rw [lineProjection_second, map_zero, zero_mul]

/-- 除掉投影坐标之后，图中指定的坐标恰好等于一。 -/
theorem chartNormalization_self (i : Fin 3) :
    chartNormalization K i (X i) = 1 := by
  rw [chartNormalization_X]
  exact IsLocalization.Away.mul_invSelf _

/-- 两条一次关系和 Xi-1 均在归一化同态的核中。 -/
theorem chartIdeal_le_normalization_kernel (i : Fin 3) :
    chartIdeal K i ≤ RingHom.ker (chartNormalization K i) := by
  apply sup_le
  · apply Ideal.span_le.mpr
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact chartNormalization_first K i
    · exact chartNormalization_second K i
  · apply Ideal.span_le.mpr
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    change chartNormalization K i (X i - 1) = 0
    rw [map_sub, chartNormalization_self, map_one, sub_self]

/-- 每个实际去齐次图都满足归一化回缩定理的全部条件。 -/
theorem chartRing_flat (i : Fin 3) : Module.Flat (nodalA K) (chartRing K i) := by
  exact normalized_chart_flat (A := nodalA K) (lineProjection K) (lineIdeal K) i
    (chartNormalization K i) (fun _ hp => chartIdeal_le_normalization_kernel K i hp)
    (chartNormalization_X K i) (variable_projection_defect_mem K)

set_option synthInstance.maxHeartbeats 100000 in
/-- 完整保留三个坐标图的全称量词，不以整体齐次商环平坦性替代。 -/
theorem lineIdeal_flatCharts :
    ∀ i : Fin 3,
      Module.Flat (nodalA K)
        (planeRing K ⧸ (lineIdeal K ⊔ Ideal.span {X i - 1})) := by
  intro i
  exact chartRing_flat K i

end

end MO100869
end

/- 来源模块：Counterexample。 -/
section

/-!
把三图平坦性真正代入总装引理，得到不再带未闭合条件的完整反例。
-/

namespace MO100869

/-- 原题第一问的全局方程断言为假；全部前提已由构造的独立定理提供。 -/
theorem globalEquationAssertion_false : ¬ OMA.S_mo_100869.globalEquationAssertion := by
  exact counterexample_of_flatCharts (lineIdeal_flatCharts ℂ)

end MO100869
end

/- 来源模块：CoefficientIdeal。 -/
section

/-!
第二问使用的真正系数理想。

这里始终取所有系数生成的理想，不把一般环上的 `IsPrimitive` 当作
“系数生成单位理想”。后者必须能在任意系数基变换下继续成立。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable {σ A B : Type*} [CommRing A] [CommRing B]

/-- 多变量多项式所有系数生成的理想，包括零系数不改变这个理想。 -/
def coefficientIdeal (F : MvPolynomial σ A) : Ideal A :=
  Ideal.span (Set.range fun m => coeff m F)

/-- 每个系数都属于系数理想。 -/
theorem coeff_mem_coefficientIdeal (F : MvPolynomial σ A) (m : σ →₀ ℕ) :
    coeff m F ∈ coefficientIdeal F :=
  Ideal.subset_span ⟨m, rfl⟩

/-- 系数映射后的多项式为零，当且仅当原系数理想包含在映射的核中。 -/
theorem map_eq_zero_iff_coefficientIdeal_le_ker
    (F : MvPolynomial σ A) (f : A →+* B) :
    MvPolynomial.map f F = 0 ↔ coefficientIdeal F ≤ RingHom.ker f := by
  constructor
  · intro h
    apply Ideal.span_le.mpr
    rintro a ⟨m, rfl⟩
    change f (coeff m F) = 0
    simpa only [coeff_map, coeff_zero] using congrArg (coeff m) h
  · intro h
    ext m
    have hm := h (coeff_mem_coefficientIdeal F m)
    change f (coeff m F) = 0 at hm
    simpa only [coeff_map, coeff_zero] using hm

/-- 真正的单位系数条件在任意交换环同态下保持。 -/
theorem coefficientIdeal_map_eq_top
    (F : MvPolynomial σ A) (hF : coefficientIdeal F = ⊤) (f : A →+* B) :
    coefficientIdeal (MvPolynomial.map f F) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have hle : coefficientIdeal F ≤ Ideal.comap f
        (coefficientIdeal (MvPolynomial.map f F)) := by
      apply Ideal.span_le.mpr
      rintro a ⟨m, rfl⟩
      change f (coeff m F) ∈ coefficientIdeal (MvPolynomial.map f F)
      rw [← coeff_map]
      exact coeff_mem_coefficientIdeal _ _
  have h1 : (1 : A) ∈ coefficientIdeal F := by rw [hF]; trivial
  have hf1 : f 1 ∈ coefficientIdeal (MvPolynomial.map f F) := hle h1
  simpa only [map_one] using hf1

/-- 在非零目标环中，单位系数条件排除整个多项式消失。 -/
theorem map_ne_zero_of_coefficientIdeal_eq_top [Nontrivial B]
    (F : MvPolynomial σ A) (hF : coefficientIdeal F = ⊤) (f : A →+* B) :
    MvPolynomial.map f F ≠ 0 := by
  intro hzero
  have hle := (map_eq_zero_iff_coefficientIdeal_le_ker F f).mp hzero
  have h1 : (1 : A) ∈ RingHom.ker f := hle (by rw [hF]; trivial)
  change f 1 = 0 at h1
  have : (1 : B) = 0 := by simpa only [map_one] using h1
  exact one_ne_zero this

/-- 系数生成单位理想，恰好等价于所有闭点上的方程都非零。 -/
theorem coefficientIdeal_eq_top_iff_closed_fibers_nonzero
    (F : MvPolynomial σ A) :
    coefficientIdeal F = ⊤ ↔
      ∀ m : Ideal A, m.IsMaximal →
        MvPolynomial.map (Ideal.Quotient.mk m) F ≠ 0 := by
  constructor
  · intro hF m hm
    letI : m.IsMaximal := hm
    exact map_ne_zero_of_coefficientIdeal_eq_top F hF (Ideal.Quotient.mk m)
  · intro hF
    by_contra hproper
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (coefficientIdeal F) hproper
    apply hF m hm
    apply (map_eq_zero_iff_coefficientIdeal_le_ker F (Ideal.Quotient.mk m)).mpr
    simpa only [Ideal.mk_ker] using hle

end

end MO100869
end

/- 来源模块：CoefficientOperations。 -/
section

/-!
完整平坦性判据使用的系数理想有限生成性和代入单调性。
这里的有限生成只来自多项式的有限支集，不要求系数环为 Noether 环。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable {A σ τ : Type*} [CommRing A]

/-- 零系数不贡献生成元，因此系数理想由有限支集上的系数生成。 -/
theorem coefficientIdeal_eq_span_support (F : MvPolynomial σ A) :
    coefficientIdeal F =
      Ideal.span ((fun m => coeff m F) '' (F.support : Set (σ →₀ ℕ))) := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro a ⟨m, rfl⟩
    by_cases hm : coeff m F = 0
    · simp only [hm]
      exact Ideal.zero_mem _
    · exact Ideal.subset_span ⟨m, mem_support_iff.mpr hm, rfl⟩
  · apply Ideal.span_le.mpr
    rintro a ⟨m, _, rfl⟩
    exact coeff_mem_coefficientIdeal F m

/-- 每个多变量多项式的系数理想都是有限生成的。 -/
theorem coefficientIdeal_fg (F : MvPolynomial σ A) : (coefficientIdeal F).FG := by
  rw [coefficientIdeal_eq_span_support]
  exact Submodule.fg_span (F.support.finite_toSet.image _)

/-- 固定基底的多项式代入不会增大系数理想。 -/
theorem coefficientIdeal_algHom_le
    (F : MvPolynomial σ A) (φ : MvPolynomial σ A →ₐ[A] MvPolynomial τ A) :
    coefficientIdeal (φ F) ≤ coefficientIdeal F := by
  have hmem : F ∈ (coefficientIdeal F).map
      (MvPolynomial.C : A →+* MvPolynomial σ A) :=
    MvPolynomial.mem_map_C_iff.mpr (coeff_mem_coefficientIdeal F)
  have hmapped := Ideal.mem_map_of_mem φ.toRingHom hmem
  have hcomp : φ.toRingHom.comp (MvPolynomial.C : A →+* MvPolynomial σ A) =
      (MvPolynomial.C : A →+* MvPolynomial τ A) := by
    apply RingHom.ext
    intro a
    exact φ.commutes a
  rw [Ideal.map_map, hcomp] at hmapped
  apply Ideal.span_le.mpr
  rintro a ⟨m, rfl⟩
  exact MvPolynomial.mem_map_C_iff.mp hmapped m

end

end MO100869
end

/- 来源模块：UnimodularRegular。 -/
section

/-!
本文件为 MO100869 第二问提供独立的正则性论证。

系数条件始终是所有系数生成单位理想；不使用一般交换环上的
`IsPrimitive` 来代替这一条件。所有结论均允许零因子和零环。
-/

namespace MO100869

noncomputable section

variable {R S ι : Type*} [CommRing R] [CommRing S]

/-- 单变量多项式的系数生成单位理想时，每个标量湮灭子都是零。 -/
theorem polynomial_scalar_eq_zero_of_contentIdeal_eq_top
    (p : Polynomial R) (hp : p.contentIdeal = ⊤)
    (a : R) (ha : a • p = 0) : a = 0 := by
  let J : Ideal R := LinearMap.ker (LinearMap.mulLeft R a)
  have hle : p.contentIdeal ≤ J := by
    rw [Polynomial.contentIdeal_def]
    apply Ideal.span_le.mpr
    intro b hb
    obtain ⟨n, _, rfl⟩ := Polynomial.mem_coeffs_iff.mp hb
    change a * p.coeff n = 0
    simpa using congrArg (fun q : Polynomial R => q.coeff n) ha
  have h1mem : (1 : R) ∈ p.contentIdeal := by rw [hp]; trivial
  have h1 : (1 : R) ∈ J := hle h1mem
  simpa [J] using h1

/-- McCoy 定理把单位系数条件转化为单变量多项式的正则性。 -/
theorem polynomial_mem_nonZeroDivisors_of_contentIdeal_eq_top
    (p : Polynomial R) (hp : p.contentIdeal = ⊤) :
    p ∈ nonZeroDivisors (Polynomial R) := by
  apply Polynomial.mem_nonZeroDivisors_iff.mpr
  exact polynomial_scalar_eq_zero_of_contentIdeal_eq_top p hp

/-- 任意系数环同态均保持单位系数条件，不要求同态单射。 -/
theorem polynomial_map_mem_nonZeroDivisors_of_contentIdeal_eq_top
    (p : Polynomial R) (hp : p.contentIdeal = ⊤) (f : R →+* S) :
    p.map f ∈ nonZeroDivisors (Polynomial S) := by
  apply polynomial_mem_nonZeroDivisors_of_contentIdeal_eq_top
  rw [Polynomial.contentIdeal_map_eq_map_contentIdeal, hp, Ideal.map_top]

/--
一族单变量多项式的共同 McCoy 论证。

假设没有非零标量同时湮灭整族多项式，则任何共同的多项式湮灭子也为零。
证明按湮灭子的次数递归：若某个系数乘以湮灭子使次数下降，便对这个新的
共同湮灭子递归；否则比较最高项。这个形式可对多变量的变量数继续归纳。
-/
theorem polynomial_eq_zero_of_forall_mul_eq_zero
    (P : ι → Polynomial R)
    (h : ∀ a : R, (∀ i, a • P i = 0) → a = 0)
    (Q : Polynomial R) (hQ : ∀ i, P i * Q = 0) : Q = 0 := by
  suffices hc : ∀ i l, (P i).coeff l • Q = 0 by
    rw [← Polynomial.leadingCoeff_eq_zero]
    apply h
    intro i
    ext l
    simpa [mul_comm Q.leadingCoeff] using
      congrArg (fun q : Polynomial R => q.coeff Q.natDegree) (hc i l)
  intro i
  apply Nat.strong_decreasing_induction
  · use (P i).natDegree
    intro l hl
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl, zero_smul]
  intro l IH
  obtain hlt | heq := (Polynomial.natDegree_smul_le ((P i).coeff l) Q).lt_or_eq
  · apply polynomial_eq_zero_of_forall_mul_eq_zero P h ((P i).coeff l • Q)
    intro j
    rw [Polynomial.smul_eq_C_mul, mul_left_comm, hQ j, mul_zero]
  suffices (P i).coeff l * Q.leadingCoeff = 0 by
    rwa [← Polynomial.leadingCoeff_eq_zero, ← Polynomial.coeff_natDegree,
      Polynomial.coeff_smul, heq, Polynomial.coeff_natDegree, smul_eq_mul]
  let m := Q.natDegree
  suffices (P i * Q).coeff (l + m) = (P i).coeff l * Q.leadingCoeff by
    rw [← this, hQ i, Polynomial.coeff_zero]
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_single (l, m)
  · rintro ⟨j, k⟩ hjk hne
    -- 直接使用当前反对角线类型的成员定律，避免完整 Mathlib 导入改变名称解析后，
    -- 旧的简化引理不再匹配。后续算术只处理显式等式，不调用自动数值策略。
    have hsum : j + k = l + m :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
    obtain hj | rfl | hj := lt_trichotomy j l
    · have hk : m < k := by
        apply lt_of_not_ge
        intro hkm
        exact (ne_of_lt (Nat.add_lt_add_of_lt_of_le hj hkm)) hsum
      -- `m` 是次数的局部定义；显式恢复次数类型，避免把它当作独立算术变量。
      have hkdegree : Q.natDegree < k := hk
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkdegree, mul_zero]
    · have hk : k = m := Nat.add_left_cancel hsum
      exact (hne (Prod.ext rfl hk)).elim
    · rw [← Polynomial.coeff_C_mul, ← Polynomial.smul_eq_C_mul, IH _ hj,
        Polynomial.coeff_zero]
  · intro hnot
    exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
termination_by Q.natDegree

/--
有限多个变量上的共同 McCoy 论证。

把首个变量分离成单变量多项式，先对较小多项式环应用共同 McCoy，
再对所有单变量系数组成的族应用变量数归纳。整个过程不要求任何系数正则。
-/
theorem mvPolynomial_fin_eq_zero_of_forall_mul_eq_zero
    (n : ℕ) (P : ι → MvPolynomial (Fin n) R)
    (h : ∀ a : R, (∀ i, a • P i = 0) → a = 0)
    (Q : MvPolynomial (Fin n) R) (hQ : ∀ i, P i * Q = 0) : Q = 0 := by
  induction n generalizing ι with
  | zero =>
      let e := MvPolynomial.isEmptyAlgEquiv R (Fin 0)
      apply e.injective
      rw [map_zero]
      apply h
      intro i
      apply e.injective
      rw [map_zero]
      simpa only [map_smul, smul_eq_mul, map_mul, map_zero, mul_comm] using
        congrArg e (hQ i)
  | succ n ih =>
      let e := MvPolynomial.finSuccEquiv R n
      apply e.injective
      rw [map_zero]
      refine polynomial_eq_zero_of_forall_mul_eq_zero (fun i => e (P i)) ?_ (e Q) ?_
      · intro b hb
        refine ih (fun z : ι × ℕ => (e (P z.1)).coeff z.2) ?_ b ?_
        · intro a ha
          apply h a
          intro i
          apply e.injective
          rw [map_zero]
          apply Polynomial.ext
          intro k
          simpa only [map_smul, Polynomial.coeff_smul, Polynomial.coeff_zero] using
            ha (i, k)
        · intro z
          simpa only [Polynomial.coeff_smul, Polynomial.coeff_zero, smul_eq_mul,
            mul_comm] using
            congrArg (fun q : Polynomial (MvPolynomial (Fin n) R) => q.coeff z.2)
              (hb z.1)
      · intro i
        rw [← map_mul, hQ i, map_zero]

/-- 真正的多变量单位系数条件排除所有非零标量湮灭子。 -/
theorem mvPolynomial_scalar_eq_zero_of_coefficientIdeal_eq_top
    {σ : Type*} (F : MvPolynomial σ R) (hF : coefficientIdeal F = ⊤)
    (a : R) (ha : a • F = 0) : a = 0 := by
  let J : Ideal R := LinearMap.ker (LinearMap.mulLeft R a)
  have hle : coefficientIdeal F ≤ J := by
    apply Ideal.span_le.mpr
    rintro b ⟨m, rfl⟩
    change a * MvPolynomial.coeff m F = 0
    simpa using congrArg (MvPolynomial.coeff m) ha
  have h1mem : (1 : R) ∈ coefficientIdeal F := by rw [hF]; trivial
  have h1 : (1 : R) ∈ J := hle h1mem
  simpa [J] using h1

/-- 有限多变量情形：单位系数理想足以推出多项式正则。 -/
theorem mvPolynomial_fin_mem_nonZeroDivisors_of_coefficientIdeal_eq_top
    (n : ℕ) (F : MvPolynomial (Fin n) R) (hF : coefficientIdeal F = ⊤) :
    F ∈ nonZeroDivisors (MvPolynomial (Fin n) R) := by
  apply mem_nonZeroDivisors_iff_left.mpr
  intro Q hQ
  refine mvPolynomial_fin_eq_zero_of_forall_mul_eq_zero n (fun _ : Unit => F) ?_ Q
    (fun _ => hQ)
  · intro a ha
    exact mvPolynomial_scalar_eq_zero_of_coefficientIdeal_eq_top F hF a (ha ())

/-- 任意基变换后的有限多变量多项式仍正则；环同态可以非单射。 -/
theorem mvPolynomial_fin_map_mem_nonZeroDivisors_of_coefficientIdeal_eq_top
    (n : ℕ) (F : MvPolynomial (Fin n) R) (hF : coefficientIdeal F = ⊤)
    (f : R →+* S) :
    MvPolynomial.map f F ∈ nonZeroDivisors (MvPolynomial (Fin n) S) := by
  exact mvPolynomial_fin_mem_nonZeroDivisors_of_coefficientIdeal_eq_top n _
    (coefficientIdeal_map_eq_top F hF f)

/--
一般多变量 McCoy 判据，变量类型本身无需有限。

检验乘法消去时，方程中的两个多项式只涉及有限个变量；用 `rename` 的
单射性把它们同时降到有限变量环，再使用上面的共同 McCoy 归纳。
-/
theorem mvPolynomial_mem_nonZeroDivisors_iff
    {σ : Type*} (F : MvPolynomial σ R) :
    F ∈ nonZeroDivisors (MvPolynomial σ R) ↔
      ∀ a : R, a • F = 0 → a = 0 := by
  classical
  constructor
  · intro hF a ha
    have hCa : (MvPolynomial.C a : MvPolynomial σ R) = 0 :=
      (mem_nonZeroDivisors_iff_right.mp hF) _ (by
        simpa only [MvPolynomial.smul_eq_C_mul] using ha)
    exact (MvPolynomial.C_injective σ R) (by simpa only [map_zero] using hCa)
  · intro h
    apply mem_nonZeroDivisors_iff_left.mpr
    intro Q hprod
    obtain ⟨s, F', Q', hF', hQ'⟩ := MvPolynomial.exists_finset_rename₂ F Q
    let e := MvPolynomial.renameEquiv R (Fintype.equivFin s)
    have hprod' : F' * Q' = 0 := by
      apply MvPolynomial.rename_injective (Subtype.val : s → σ) Subtype.val_injective
      rw [map_mul, map_zero, ← hF', ← hQ']
      exact hprod
    have hz : e Q' = 0 := by
      refine mvPolynomial_fin_eq_zero_of_forall_mul_eq_zero (Fintype.card s)
        (fun _ : Unit => e F') ?_ (e Q') ?_
      · intro a ha
        have ha' : a • F' = 0 :=
          e.injective (by simpa only [map_smul, map_zero] using ha ())
        apply h a
        rw [hF']
        simpa only [map_smul, map_zero] using
          congrArg (MvPolynomial.rename (Subtype.val : s → σ)) ha'
      · intro _
        rw [← map_mul, hprod', map_zero]
    have hQzero : Q' = 0 := e.injective (by simpa only [map_zero] using hz)
    rw [hQ', hQzero, map_zero]

/-- 任意变量类型上的单位系数多项式均正则，包括零环和有零因子的交换环。 -/
theorem mvPolynomial_mem_nonZeroDivisors_of_coefficientIdeal_eq_top
    {σ : Type*} (F : MvPolynomial σ R) (hF : coefficientIdeal F = ⊤) :
    F ∈ nonZeroDivisors (MvPolynomial σ R) := by
  exact (mvPolynomial_mem_nonZeroDivisors_iff F).mpr
    (mvPolynomial_scalar_eq_zero_of_coefficientIdeal_eq_top F hF)

/-- 任意系数环同态下的正则性，变量类型也不必有限。 -/
theorem mvPolynomial_map_mem_nonZeroDivisors_of_coefficientIdeal_eq_top
    {σ : Type*} (F : MvPolynomial σ R) (hF : coefficientIdeal F = ⊤)
    (f : R →+* S) :
    MvPolynomial.map f F ∈ nonZeroDivisors (MvPolynomial σ S) := by
  exact mvPolynomial_mem_nonZeroDivisors_of_coefficientIdeal_eq_top _
    (coefficientIdeal_map_eq_top F hF f)

end

end MO100869
end

/- 来源模块：QuotientFlatCriterion。 -/
section

/-!
相对主理想商的平坦判据。

设 B 是平坦 A 代数。如果对每个 A 理想 I，元素 f 在 B/IB 中乘法单射，
则 B/(f) 仍是平坦 A 模。证明采用有限线性关系判据：提升商中的关系，
利用 B/IB 上的单射性消去提升产生的 f 倍误差，再把 B 中的平凡关系降到商。
整个论证不要求 A 或 B 是整环、Noether 环，也不预设商的平坦性。
-/

namespace MO100869

noncomputable section

/--
理想扩张中的消去性质蕴含相对主理想商平坦。

前提直接表达 `(IB : f) = IB` 中需要的包含方向；后面的定理将它
从所有 B/IB 上的非零因子条件推出。这里只使用有限多个关系系数。
-/
theorem flat_quotient_span_singleton_of_mul_mem
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (f : B)
    (hcancel : ∀ (I : Ideal A) (b : B),
      f * b ∈ I.map (algebraMap A B) → b ∈ I.map (algebraMap A B)) :
    Module.Flat A (B ⧸ Ideal.span {f}) := by
  classical
  let J : Ideal B := Ideal.span {f}
  let q : B →ₗ[A] B ⧸ J := (Ideal.Quotient.mkₐ (A := B) A J).toLinearMap
  have hq (v : B) : q v = Ideal.Quotient.mk J v := rfl
  apply Module.Flat.of_forall_isTrivialRelation
  intro n a x hx
  -- 逐项选择代表元，不对商映射引入任何额外截面假设。
  choose b hb using fun i : Fin n => Ideal.Quotient.mk_surjective (x i)
  have hbq (i : Fin n) : q (b i) = x i := (hq (b i)).trans (hb i)
  have hrel : (∑ i, a i • b i) ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (∑ i, a i • b i) = 0
    simpa only [map_sum, map_smul, hbq] using hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hrel
  let I : Ideal A := Ideal.span (Set.range a)
  have hfc : f * c ∈ I.map (algebraMap A B) := by
    rw [← hc]
    apply Submodule.sum_mem
    intro i hi
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))
  have hcI : c ∈ I.map (algebraMap A B) := hcancel I c hfc
  have hcspan : c ∈ Ideal.span (Set.range fun i => algebraMap A B (a i)) := by
    simpa only [I, Ideal.map_span, ← Set.range_comp', Function.comp_def] using hcI
  obtain ⟨d, hd⟩ := Ideal.mem_span_range_iff_exists_fun.mp hcspan
  -- 将 f*c 分配回各项，使修正后的提升在 B 中给出真正的零关系。
  let y : Fin n → B := fun i => b i - f * d i
  have hy : ∑ i, a i • y i = 0 := by
    dsimp only [y]
    simp only [smul_sub, Finset.sum_sub_distrib]
    have hsum : ∑ i, a i • (f * d i) = f * c := by
      rw [← hd, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Algebra.smul_def]
      ring
    rw [hsum, hc, sub_self]
  obtain ⟨k, e, z, he, hz⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := B) (f := a) (x := y) hy
  refine ⟨k, e, fun j => q (z j), ?_, hz⟩
  intro i
  have hqy : q (y i) = x i := by
    have hfd : q (f * d i) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact Ideal.mem_span_singleton.mpr ⟨d i, rfl⟩
    change q (b i - f * d i) = x i
    rw [map_sub, hfd, sub_zero, hbq]
  rw [← hqy, he i, map_sum]
  simp only [map_smul]

/--
所有基底理想的商中 f 都为非零因子时，B/(f) 是平坦 A 模。

非零因子用左乘零核表达，因此也涵盖 I=⊤ 时的零商环；
既不要求所有纤维非零，也不把待证的平坦性加入前提。
-/
theorem flat_quotient_span_singleton_of_quotient_mul_eq_zero
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (f : B)
    (hregular : ∀ (I : Ideal A) (b : B ⧸ I.map (algebraMap A B)),
      Ideal.Quotient.mk (I.map (algebraMap A B)) f * b = 0 → b = 0) :
    Module.Flat A (B ⧸ Ideal.span {f}) := by
  apply flat_quotient_span_singleton_of_mul_mem f
  intro I b hb
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hregular I
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hb

/--
使用 Mathlib 标准非零因子子幺半群表述的入口。

前提遍历 A 的所有理想，而不是仅遍历闭点或要求 f 在 B 中正则。
-/
theorem flat_quotient_span_singleton_of_nonZeroDivisors
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (f : B)
    (hregular : ∀ I : Ideal A,
      Ideal.Quotient.mk (I.map (algebraMap A B)) f ∈
        nonZeroDivisors (B ⧸ I.map (algebraMap A B))) :
    Module.Flat A (B ⧸ Ideal.span {f}) := by
  apply flat_quotient_span_singleton_of_quotient_mul_eq_zero f
  intro I
  exact mem_nonZeroDivisors_iff_left.mp (hregular I)

end

end MO100869
end

/- 来源模块：HypersurfaceFlat。 -/
section

/-!
第二问的一般多项式商平坦性总装接口。

先将“任意基底理想取商后，方程乘法仍单射”的纯系数条件接到一般商模
平坦判据上。这一步使用多项式系数映射的真实核，不改用闭点的集合论像。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable {σ A : Type*} [CommRing A]

/-- 任意系数理想取商后方程都为非零因子，则整体超曲面商对基底平坦。 -/
theorem hypersurface_flat_of_universally_regular
    (F : MvPolynomial σ A)
    (hregular : ∀ (I : Ideal A) (p : MvPolynomial σ (A ⧸ I)),
      MvPolynomial.map (Ideal.Quotient.mk I) F * p = 0 → p = 0) :
    Module.Flat A (MvPolynomial σ A ⧸ Ideal.span {F}) := by
  apply flat_quotient_span_singleton_of_mul_mem F
  intro I p hp
  have hker :
      RingHom.ker (MvPolynomial.map (σ := σ) (Ideal.Quotient.mk I)) =
        I.map (algebraMap A (MvPolynomial σ A)) := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker]
    rfl
  have hzero : MvPolynomial.map (Ideal.Quotient.mk I) (F * p) = 0 := by
    change F * p ∈ RingHom.ker (MvPolynomial.map (σ := σ) (Ideal.Quotient.mk I))
    rw [hker]
    exact hp
  have hpzero := hregular I (MvPolynomial.map (Ideal.Quotient.mk I) p)
    (by simpa only [map_mul] using hzero)
  rw [← hker]
  exact hpzero

end

end MO100869
end

/- 来源模块：HomogeneousFlatCharts。 -/
section

/-!
齐次主理想的整体商平坦性蕴含所有标准图平坦。

先对任意次数证明共同缩放公式，再将 Xi=1 图嵌入整体商在 Xi 处的
局部化。把局部化中的 Xi 送到1得到左逆，因此该图是平坦模的回缩。
证明保留任意交换基环、任意变量集及次数0；不使用系数判据。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable {A : Type*} [CommRing A] {σ : Type*}

/-- 总次数为d时，全部坐标同时乘t恰好使多项式值乘以t^d。 -/
theorem homogeneous_aeval_scale {B : Type*} [CommRing B] [Algebra A B]
    (F : MvPolynomial σ A) (d : ℕ) (hF : F.IsHomogeneous d)
    (x : σ → B) (t : B) :
    aeval (fun j => x j * t) F = aeval x F * t ^ d := by
  classical
  conv_lhs => rw [← F.support_sum_monomial_coeff]
  conv_rhs => rw [← F.support_sum_monomial_coeff]
  rw [map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [aeval_monomial, aeval_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← hF.degree_eq_sum_deg_support hm]
  exact (mul_assoc _ _ _).symm

/--
若归一化映射消去图理想，整体商的平坦性沿局部化和模回缩传到该图。
这里局部化的是实际商 S/I；本引理不要求 I 主生成或由一次式生成。
-/
theorem quotient_normalized_chart_flat
    (I : Ideal (MvPolynomial σ A)) (i : σ)
    (hflat : Module.Flat A (MvPolynomial σ A ⧸ I))
    (f : MvPolynomial σ A →ₐ[A]
      Localization.Away ((Ideal.Quotient.mk I) (X i)))
    (hkill : ∀ p, p ∈ I ⊔ Ideal.span {X i - 1} → f p = 0)
    (hvariable : ∀ j : σ,
      f (X j) =
        algebraMap (MvPolynomial σ A ⧸ I)
          (Localization.Away ((Ideal.Quotient.mk I) (X i)))
          ((Ideal.Quotient.mk I) (X j)) *
          IsLocalization.Away.invSelf ((Ideal.Quotient.mk I) (X i))) :
    Module.Flat A (MvPolynomial σ A ⧸ (I ⊔ Ideal.span {X i - 1})) := by
  let Q := MvPolynomial σ A ⧸ I
  let q : MvPolynomial σ A →ₐ[A] Q := Ideal.Quotient.mkₐ A I
  let H : Ideal (MvPolynomial σ A) := I ⊔ Ideal.span {X i - 1}
  let B := MvPolynomial σ A ⧸ H
  let π : MvPolynomial σ A →ₐ[A] B := Ideal.Quotient.mkₐ A H
  let T := Localization.Away (q (X i))
  -- 整体商到图商的自然同态，来自 I 包含于图理想 H。
  let ρ : Q →ₐ[A] B := Ideal.Quotient.liftₐ I π (by
    intro p hp
    change Ideal.Quotient.mk H p = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((le_sup_left : I ≤ H) hp))
  have hρ (p : MvPolynomial σ A) : ρ (q p) = π p := rfl
  have hxi : π (X i) = 1 := by
    apply sub_eq_zero.mp
    change Ideal.Quotient.mk H (X i - 1) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_right : Ideal.span {X i - 1} ≤ H) (Ideal.subset_span (by simp)))
  have hdenom : ρ (q (X i)) = 1 := (hρ (X i)).trans hxi
  -- 因 Xi 在图商中等于1，ρ延拓到整个局部化，而非只定义在分子上。
  let r : T →ₐ[A] B :=
    IsLocalization.Away.liftAlgHom (A := A) (R := Q) (S := T)
      (P := B) (f := ρ) (q (X i)) (by rw [hdenom]; exact isUnit_one)
  have hr (p : Q) : r (algebraMap Q T p) = ρ p := by
    simp [r, IsLocalization.Away.liftAlgHom_apply]
  have hinv : r (IsLocalization.Away.invSelf (q (X i))) = 1 := by
    have h := congrArg r (IsLocalization.Away.mul_invSelf (S := T) (q (X i)))
    simpa only [map_mul, map_one, hr, hdenom, one_mul] using h
  let sectionMap : B →ₐ[A] T := Ideal.Quotient.liftₐ H f hkill
  have hcomp : r.comp f = π := by
    apply MvPolynomial.algHom_ext
    intro j
    change r (f (X j)) = π (X j)
    calc
      r (f (X j)) = r (algebraMap Q T (q (X j)) *
          IsLocalization.Away.invSelf (q (X i))) := congrArg r (hvariable j)
      _ = ρ (q (X j)) * 1 := by rw [map_mul, hr, hinv]
      _ = π (X j) := by rw [mul_one, hρ]
  have hsplit : r.comp sectionMap = AlgHom.id A B := by
    apply AlgHom.ext
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective A H b
    change r (f p) = π p
    exact AlgHom.congr_fun hcomp p
  -- 局部化平坦性与平坦模的回缩封闭性完成传递。
  have : Module.Flat A Q := hflat
  have : Module.Flat A T := by infer_instance
  exact Module.Flat.of_retract sectionMap.toLinearMap r.toLinearMap
    (congrArg AlgHom.toLinearMap hsplit)

/-- 齐次主理想的实际整体坐标商环，不对系数或基环作额外限制。 -/
abbrev homogeneousPrincipalQuotient (F : MvPolynomial σ A) :=
  MvPolynomial σ A ⧸ Ideal.span {F}

/-- 在整体商中倒置第 i 个坐标；坐标为零时允许得到零环。 -/
abbrev homogeneousPrincipalChartLocalization (F : MvPolynomial σ A) (i : σ) :=
  Localization.Away ((Ideal.Quotient.mk (Ideal.span {F})) (X i))

/-- 每个变量的像都是其商类乘以同一个坐标逆元。 -/
def homogeneousChartNormalization (F : MvPolynomial σ A) (i : σ) :
    MvPolynomial σ A →ₐ[A] homogeneousPrincipalChartLocalization F i :=
  aeval fun j =>
    algebraMap (homogeneousPrincipalQuotient F) (homogeneousPrincipalChartLocalization F i)
      ((Ideal.Quotient.mk (Ideal.span {F})) (X j)) *
      IsLocalization.Away.invSelf ((Ideal.Quotient.mk (Ideal.span {F})) (X i))

@[simp]
theorem homogeneousChartNormalization_X (F : MvPolynomial σ A) (i j : σ) :
    homogeneousChartNormalization F i (X j) =
      algebraMap (homogeneousPrincipalQuotient F) (homogeneousPrincipalChartLocalization F i)
        ((Ideal.Quotient.mk (Ideal.span {F})) (X j)) *
        IsLocalization.Away.invSelf ((Ideal.Quotient.mk (Ideal.span {F})) (X i)) :=
  aeval_X _ _

/-- 任意次数的齐次方程在归一化后仍为零，关键因子为 Xi⁻ᵈ。 -/
theorem homogeneousChartNormalization_relation (F : MvPolynomial σ A)
    (d : ℕ) (hF : F.IsHomogeneous d) (i : σ) :
    homogeneousChartNormalization F i F = 0 := by
  let Q := homogeneousPrincipalQuotient F
  let q : MvPolynomial σ A →ₐ[A] Q := Ideal.Quotient.mkₐ A (Ideal.span {F})
  let T := homogeneousPrincipalChartLocalization F i
  let c : MvPolynomial σ A →ₐ[A] T := (IsScalarTower.toAlgHom A Q T).comp q
  have hc : aeval (fun j => c (X j)) = c := by
    apply MvPolynomial.algHom_ext
    intro j
    simp
  have hqF : q F = 0 := by
    change Ideal.Quotient.mk (Ideal.span {F}) F = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  change aeval (fun j => c (X j) * IsLocalization.Away.invSelf
    (S := T) ((Ideal.Quotient.mk (Ideal.span {F})) (X i))) F = 0
  rw [homogeneous_aeval_scale F d hF, hc]
  change algebraMap Q T (q F) * _ = 0
  rw [hqF, map_zero, zero_mul]

/-- 倒置的那个坐标被归一化为一，即便局部化是零环也成立。 -/
theorem homogeneousChartNormalization_self (F : MvPolynomial σ A) (i : σ) :
    homogeneousChartNormalization F i (X i) = 1 := by
  rw [homogeneousChartNormalization_X]
  exact IsLocalization.Away.mul_invSelf _

/-- 由 F 和 Xi-1 生成的整个图理想都包含在归一化映射的核中。 -/
theorem homogeneous_chart_ideal_le_kernel (F : MvPolynomial σ A)
    (d : ℕ) (hF : F.IsHomogeneous d) (i : σ) :
    Ideal.span {F} ⊔ Ideal.span {X i - 1} ≤
      RingHom.ker (homogeneousChartNormalization F i) := by
  apply sup_le
  · apply Ideal.span_le.mpr
    intro p hp
    change homogeneousChartNormalization F i p = 0
    rw [Set.mem_singleton_iff.mp hp]
    exact homogeneousChartNormalization_relation F d hF i
  · apply Ideal.span_le.mpr
    intro p hp
    change homogeneousChartNormalization F i p = 0
    rw [Set.mem_singleton_iff.mp hp]
    change homogeneousChartNormalization F i (X i - 1) = 0
    rw [map_sub, homogeneousChartNormalization_self, map_one, sub_self]

/--
整体齐次超曲面商 A-flat，则每个 Xi=1 去齐次图 A-flat。
变量集任意，d可以为0，F可以为0，A可以有零因子或为零环。
-/
theorem homogeneous_quotient_flat_charts (F : MvPolynomial σ A)
    (d : ℕ) (hF : F.IsHomogeneous d)
    (hflat : Module.Flat A (MvPolynomial σ A ⧸ Ideal.span {F})) :
    ∀ i : σ, Module.Flat A
      (MvPolynomial σ A ⧸ (Ideal.span {F} ⊔ Ideal.span {X i - 1})) := by
  intro i
  exact quotient_normalized_chart_flat (Ideal.span {F}) i hflat
    (homogeneousChartNormalization F i)
    (fun _ hp => homogeneous_chart_ideal_le_kernel F d hF i hp)
    (homogeneousChartNormalization_X F i)

/-- 原题三个坐标图的直接接口，保留实际嵌入坐标的商环。 -/
theorem homogeneous_flat_three_charts (F : MvPolynomial (Fin 3) A)
    (d : ℕ) (hF : F.IsHomogeneous d)
    (hflat : Module.Flat A (MvPolynomial (Fin 3) A ⧸ Ideal.span {F})) :
    ∀ i : Fin 3, Module.Flat A
      (MvPolynomial (Fin 3) A ⧸ (Ideal.span {F} ⊔ Ideal.span {X i - 1})) :=
  homogeneous_quotient_flat_charts F d hF hflat

end

end MO100869
end

/- 来源模块：FiberCriterion。 -/
section

/-!
第二问固定次数条件的精确代数接口。

对已经给定的 d 次齐次多项式 F，所有闭点纤维由非零 d 次方程定义，
当且仅当 F 的系数生成单位理想。这里保留嵌入纤维的完整理想等式。
本模块没有把平坦性当作前提，也不声称仅有平坦性就迫使系数理想为单位理想。
-/

namespace MO100869

noncomputable section

open MvPolynomial OMA.S_mo_100869

variable {A : Type*} [CommRing A]

/-- 单方程的闭纤维判据；此结论在一般交换环上成立。 -/
theorem closedPlaneCurveFibers_span_iff
    (F : MvPolynomial (Fin 3) A) (d : ℕ) (hF : F.IsHomogeneous d) :
    closedPlaneCurveFibers (Ideal.span {F}) d ↔ coefficientIdeal F = ⊤ := by
  rw [coefficientIdeal_eq_top_iff_closed_fibers_nonzero]
  constructor
  · intro h m hm hzero
    obtain ⟨G, hG, _, hIG⟩ := h m hm
    have hspan : Ideal.span {G} = ⊥ := by
      rw [← hIG, Ideal.map_span]
      simp [hzero]
    exact hG (Ideal.span_singleton_eq_bot.mp hspan)
  · intro h m hm
    refine ⟨MvPolynomial.map (Ideal.Quotient.mk m) F, h m hm,
      hF.map (Ideal.Quotient.mk m), ?_⟩
    rw [Ideal.map_span]
    simp

end

end MO100869
end

/- 来源模块：Part2Statement。 -/
section

/-!
MathOverflow 100869 第二问在原题固定次数纤维语境下的精确判据。

原题把“次数 d 的曲线族”定义为平坦族，且每个闭点纤维是次数 d 的
平面曲线。给定 d 次齐次式 F，以下命题在这个完整语境下陈述充要条件。
它没有把“单独平坦”错误地写成系数理想为单位理想的充要条件。

声明对任意交换环成立，因此保留并涵盖原文所有有限型代数闭域基底。
本文件只定义待证明的命题；真正证明放在第二问总装模块中。
-/

namespace MO100869

noncomputable section

/-- 原题固定正次数的单方程曲线族，恰好由单位系数条件刻画。 -/
def equationFlatCurveCriterion : Prop :=
  ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin 3) A) (d : ℕ),
    0 < d → F.IsHomogeneous d →
      (coefficientIdeal F = ⊤ ↔
        OMA.S_mo_100869.flatStandardCharts (Ideal.span {F}) ∧
        OMA.S_mo_100869.closedPlaneCurveFibers (Ideal.span {F}) d)

end

end MO100869
end

/- 来源模块：EquationCriterion。 -/
section

/-!
第二问的完整总装。

真正的系数单位理想在任意 A/I 上保持，有限多变量 McCoy 定理因此保证
每次基变换后的方程都是非零因子。一般商平坦判据先得到整体齐次商平坦，
再用齐次归一化回缩传到所有实际标准仿射图。最后同时保留闭点纤维条件。
-/

namespace MO100869

noncomputable section

variable {A : Type*} [CommRing A]

/-- 单位系数条件使任意有限多变量的超曲面商平坦，不要求方程齐次。 -/
theorem hypersurface_flat_of_coefficientIdeal_eq_top
    (n : ℕ) (F : MvPolynomial (Fin n) A) (hF : coefficientIdeal F = ⊤) :
    Module.Flat A (MvPolynomial (Fin n) A ⧸ Ideal.span {F}) := by
  apply hypersurface_flat_of_universally_regular F
  intro I p hp
  exact (mem_nonZeroDivisors_iff_left.mp
    (mvPolynomial_fin_map_mem_nonZeroDivisors_of_coefficientIdeal_eq_top
      n F hF (Ideal.Quotient.mk I))) p hp

/-- 任意次数齐次式满足单位系数条件时，全部三个标准图对原基底平坦。 -/
theorem homogeneous_equation_flat
    (F : MvPolynomial (Fin 3) A) (d : ℕ) (hF : F.IsHomogeneous d)
    (hcoeff : coefficientIdeal F = ⊤) :
    OMA.S_mo_100869.flatStandardCharts (Ideal.span {F}) := by
  exact homogeneous_flat_three_charts F d hF
    (hypersurface_flat_of_coefficientIdeal_eq_top 3 F hcoeff)

/--
原题固定次数语境下的充要条件：系数生成单位理想，恰好对应平坦且所有
闭点嵌入纤维保持该次数。必要方向来自纤维条件，不把单独平坦性过度推广。
-/
theorem fixed_degree_equation_family_iff
    (F : MvPolynomial (Fin 3) A) (d : ℕ) (hF : F.IsHomogeneous d) :
    coefficientIdeal F = ⊤ ↔
      OMA.S_mo_100869.flatStandardCharts (Ideal.span {F}) ∧
      OMA.S_mo_100869.closedPlaneCurveFibers (Ideal.span {F}) d := by
  constructor
  · intro hcoeff
    exact ⟨homogeneous_equation_flat F d hF hcoeff,
      (closedPlaneCurveFibers_span_iff F d hF).mpr hcoeff⟩
  · intro hfamily
    exact (closedPlaneCurveFibers_span_iff F d hF).mp hfamily.2

/-- 所有原题允许的基底、正次数和齐次方程均满足第二问的判据。 -/
theorem equationFlatCurveCriterion_true : equationFlatCurveCriterion := by
  intro A _ F d _ hF
  exact fixed_degree_equation_family_iff F d hF

end

end MO100869
end

/- 来源模块：FlatnessStatement。 -/
section

/-!
第二问不附加固定纤维条件时的完整平坦性声明。

系数理想由多项式的有限多个非零系数生成。它幂等，等价于由幂等元e
生成：在e分支上方程的系数生成单位理想，在1-e分支上方程为零。
因此允许平坦族在某些开闭分支上退化为整个平面，忠实保留原文的基底范围。
-/

namespace MO100869

noncomputable section

/-- 不限制各纤维仍为曲线时，平坦性本身等价于系数理想幂等。 -/
def equationFlatnessCriterion : Prop :=
  ∀ (A : Type) [CommRing A] (F : MvPolynomial (Fin 3) A) (d : ℕ),
    0 < d → F.IsHomogeneous d →
      (OMA.S_mo_100869.flatStandardCharts (Ideal.span {F}) ↔
        coefficientIdeal F * coefficientIdeal F = coefficientIdeal F)

end

end MO100869
end

/- 来源模块：FlatCoefficientNecessity。 -/
section

/-!
纯平坦性迫使多项式系数理想幂等：必要方向。

先在任意交换 A 代数 B 上证明：若 B/J 对 A 平坦，则
(IB ∩ J) ⊆ (IB)J。此接口不要求 B 对 A 平坦，可直接用于标准图的理想。
再令 B 为任意变量类型的多项式环、J=(F)、I 为 F 的系数理想，
得到 C(F)²=C(F)。不要求 F 齐次、非零，也不要求变量类型有限。
-/

namespace MO100869

noncomputable section

open TensorProduct MvPolynomial

/--
平坦商的核在模掉任意基底理想后仍单射，因此交中的元素已经属于理想倍核。

这里使用 Mathlib 已有的短正合列张量单射定理；没有要求环境模 M 平坦。
-/
private theorem mem_ideal_smul_of_flat_quotient
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (K : Submodule A M) [Module.Flat A (M ⧸ K)] (I : Ideal A)
    (x : M) (hxK : x ∈ K) (hxI : x ∈ I • (⊤ : Submodule A M)) :
    x ∈ I • K := by
  let xK : K := ⟨x, hxK⟩
  have hinj := LinearMap.lTensor_injective_of_exact_of_flat
    K.mkQ K.mkQ_surjective K.subtype K.injective_subtype
    (LinearMap.exact_subtype_mkQ K) (A ⧸ I)
  have hxt : (1 : A ⧸ I) ⊗ₜ[A] x = 0 := by
    apply (TensorProduct.quotTensorEquivQuotSMul M I).injective
    simpa only [map_zero, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
      Submodule.Quotient.mk_eq_zero] using hxI
  have hxKt : (1 : A ⧸ I) ⊗ₜ[A] xK = 0 := by
    apply hinj
    simpa only [LinearMap.lTensor_tmul, map_zero, Submodule.subtype_apply] using hxt
  have hxKin : xK ∈ I • (⊤ : Submodule A K) := by
    have hz := congrArg (TensorProduct.quotTensorEquivQuotSMul K I) hxKt
    simpa only [map_zero, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul,
      Submodule.Quotient.mk_eq_zero] using hz
  exact (Submodule.mem_smul_top_iff I K xK).mp hxKin

/--
一般理想版本的纯平坦必要条件，供三个去齐次标准图直接调用。

没有 B-flat 假设；输入只有 B/J 对 A 平坦。所有理想 I 都保留，
不缩成最大理想、闭点或有限生成理想。
-/
theorem ideal_inf_le_mul_of_flat_quotient
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (J : Ideal B) [Module.Flat A (B ⧸ J)] (I : Ideal A) :
    I.map (algebraMap A B) ⊓ J ≤ I.map (algebraMap A B) * J := by
  let K : Submodule A B := J.restrictScalars A
  let : Module.Flat A (B ⧸ K) := Module.Flat.of_linearEquiv
    (Submodule.Quotient.restrictScalarsEquiv A J)
  intro x hx
  have hxI : x ∈ I • (⊤ : Submodule A B) := by
    rw [Ideal.smul_top_eq_map]
    exact hx.1
  have hxIK : x ∈ I • K := mem_ideal_smul_of_flat_quotient K I x hx.2 hxI
  change x ∈ (I.map (algebraMap A B) * J).restrictScalars A
  rw [← Ideal.smul_eq_mul, Ideal.smul_restrictScalars]
  exact hxIK

/-- 扩张系数理想中的多项式，其每个系数仍在原理想中。 -/
private theorem coeff_mem_of_mem_extended_ideal
    {σ A : Type*} [CommRing A] (I : Ideal A) (p : MvPolynomial σ A)
    (hp : p ∈ I.map (algebraMap A (MvPolynomial σ A))) (m : σ →₀ ℕ) :
    coeff m p ∈ I := by
  have hle : I.map (algebraMap A (MvPolynomial σ A)) ≤
      RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk I)) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change MvPolynomial.map (Ideal.Quotient.mk I) (C a) = 0
    rw [MvPolynomial.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr ha, C_0]
  have hzero : MvPolynomial.map (Ideal.Quotient.mk I) p = 0 := hle hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [coeff_map, coeff_zero] using congrArg (coeff m) hzero

/-- 多项式本身属于其系数理想向多项式环的扩张。 -/
private theorem polynomial_mem_extended_coefficientIdeal
    {σ A : Type*} [CommRing A] (F : MvPolynomial σ A) :
    F ∈ (coefficientIdeal F).map (algebraMap A (MvPolynomial σ A)) := by
  classical
  have hsum : (∑ m ∈ F.support, monomial m (coeff m F)) ∈
      (coefficientIdeal F).map (algebraMap A (MvPolynomial σ A)) := by
    apply Submodule.sum_mem
    intro m hm
    have h := Ideal.mul_mem_right (monomial m (1 : A))
      ((coefficientIdeal F).map (algebraMap A (MvPolynomial σ A)))
      (Ideal.mem_map_of_mem (algebraMap A (MvPolynomial σ A))
        (coeff_mem_coefficientIdeal F m))
    simpa only [MvPolynomial.algebraMap_eq, C_mul_monomial, mul_one] using h
  simpa only [← F.as_sum] using hsum

/--
任意多变量多项式的主理想商对系数环平坦，必迫使系数理想幂等。

适用于任意 σ，且没有齐次性、有限型、整环或域假设。
F 属于其扩张系数理想与 (F) 的交，故 F=aF，其中 a 的系数在 C(F) 中；
逐系数计算右端即得到所有原系数都在 C(F)² 中。
-/
theorem coefficientIdeal_mul_self_of_flat_quotient
    {σ A : Type*} [CommRing A] (F : MvPolynomial σ A)
    [Module.Flat A (MvPolynomial σ A ⧸ Ideal.span {F})] :
    coefficientIdeal F * coefficientIdeal F = coefficientIdeal F := by
  classical
  let I : Ideal A := coefficientIdeal F
  have hF : F ∈ I.map (algebraMap A (MvPolynomial σ A)) * Ideal.span {F} :=
    ideal_inf_le_mul_of_flat_quotient (Ideal.span {F}) I
      ⟨polynomial_mem_extended_coefficientIdeal F, Ideal.subset_span (by simp)⟩
  obtain ⟨a, ha, haF⟩ := Ideal.mem_mul_span_singleton.mp hF
  apply le_antisymm Ideal.mul_le_left
  apply Ideal.span_le.mpr
  rintro c ⟨m, rfl⟩
  change coeff m F ∈ I * I
  have hcoeff : coeff m (a * F) ∈ I * I := by
    rw [coeff_mul]
    apply Submodule.sum_mem
    intro n hn
    exact Ideal.mul_mem_mul (coeff_mem_of_mem_extended_ideal I a ha n.1)
      (coeff_mem_coefficientIdeal F n.2)
  simpa only [haF] using hcoeff

end

end MO100869
end

/- 来源模块：IdempotentHypersurface。 -/
section

/-!
幂等系数理想的超曲面商平坦性充分性。

令 G=F+C(1-e)。系数落在(e)且e²=e给出C(e)F=F及C(1-e)F=0，
从而C(e)G=F、C(1-e)G=C(1-e)，并使G的系数理想为单位理想。
再把S/(F)构造成S/(G)×S的A模回缩，只使用传入的单位系数平坦入口。
这里不证明必要性、McCoy定理或一般乘积系数理想公式。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable {A : Type*} [CommRing A] {σ : Type*}

/-- 幂等系数理想使e作用为恒等，而互补幂等元消去整个方程。 -/
theorem idempotent_coefficient_support (F : MvPolynomial σ A) (e : A)
    (he : e * e = e) (hcoeff : coefficientIdeal F = Ideal.span {e}) :
    C e * F = F ∧ C (1 - e) * F = 0 := by
  have heF : C e * F = F := by
    ext m
    rw [coeff_C_mul]
    have hm : coeff m F ∈ Ideal.span {e} := by
      rw [← hcoeff]
      exact coeff_mem_coefficientIdeal F m
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hm
    rw [← ha]
    calc
      e * (a * e) = a * (e * e) := by ring
      _ = a * e := by rw [he]
  refine ⟨heF, ?_⟩
  rw [map_sub, map_one, sub_mul, one_mul, heF, sub_self]

/-- 补上互补幂等元后，G具备分裂构造需要的两条精确恒等式。 -/
theorem idempotent_completion_relations (F : MvPolynomial σ A) (e : A)
    (he : e * e = e) (hcoeff : coefficientIdeal F = Ideal.span {e}) :
    C e * (F + C (1 - e)) = F ∧
      C (1 - e) * (F + C (1 - e)) = C (1 - e) := by
  obtain ⟨heF, hcF⟩ := idempotent_coefficient_support F e he hcoeff
  have hec : e * (1 - e) = 0 := by simp [mul_sub, he]
  have hcc : (1 - e) * (1 - e) = 1 - e := by simp [mul_sub, sub_mul, he]
  constructor
  · rw [mul_add, heF, ← map_mul, hec, map_zero, add_zero]
  · rw [mul_add, hcF, ← map_mul, hcc, zero_add]

/-- 仅为本次幂等补全证明单位系数性，不依赖一般乘积系数理想判据。 -/
theorem idempotent_completion_coefficientIdeal (F : MvPolynomial σ A) (e : A)
    (he : e * e = e) (hcoeff : coefficientIdeal F = Ideal.span {e}) :
    coefficientIdeal (F + C (1 - e)) = ⊤ := by
  classical
  let G := F + C (1 - e)
  obtain ⟨heG, hcG⟩ := idempotent_completion_relations F e he hcoeff
  have hle : coefficientIdeal F ≤ coefficientIdeal G := by
    apply Ideal.span_le.mpr
    rintro a ⟨m, rfl⟩
    have hm := (coefficientIdeal G).mul_mem_left e (coeff_mem_coefficientIdeal G m)
    rw [← coeff_C_mul, heG] at hm
    exact hm
  have he_mem : e ∈ coefficientIdeal G := by
    apply hle
    rw [hcoeff]
    exact Ideal.mem_span_singleton_self e
  have hc_mem : 1 - e ∈ coefficientIdeal G := by
    have hm := (coefficientIdeal G).mul_mem_left (1 - e)
      (coeff_mem_coefficientIdeal G 0)
    rw [← coeff_C_mul, hcG] at hm
    simpa using hm
  apply (Ideal.eq_top_iff_one _).mpr
  convert (coefficientIdeal G).add_mem he_mem hc_mem using 1
  ring

/--
二个平坦模的有限乘积平坦。此处直接用张量积的二元分配同构，
避免给共享库添加实例，也不借助任何系数或局部化判据。
-/
private theorem idempotent_flat_prod (M N : Type*) [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] [Module.Flat A M] [Module.Flat A N] :
    Module.Flat A (M × N) := by
  apply Module.Flat.iff_rTensor_injectiveₛ.mpr
  intro P _ _ U
  let α := TensorProduct.prodRight A A U M N
  let β := TensorProduct.prodRight A A P M N
  have hcomm : β.toLinearMap.comp (U.subtype.rTensor (M × N)) =
      (LinearMap.prodMap (U.subtype.rTensor M) (U.subtype.rTensor N)).comp
        α.toLinearMap := by
    ext p v <;> simp [α, β]
  have hM := Module.Flat.rTensor_preserves_injective_linearMap (M := M)
    U.subtype U.injective_subtype
  have hN := Module.Flat.rTensor_preserves_injective_linearMap (M := N)
    U.subtype U.injective_subtype
  have hi : Function.Injective
      ((LinearMap.prodMap (U.subtype.rTensor M) (U.subtype.rTensor N)).comp
        α.toLinearMap) := by
    intro x y hxy
    apply α.injective
    exact Prod.ext (hM (congrArg Prod.fst hxy)) (hN (congrArg Prod.snd hxy))
  have hj : Function.Injective (β.toLinearMap.comp (U.subtype.rTensor (M × N))) := by
    rw [hcomm]
    exact hi
  intro x y hxy
  exact hj (congrArg β hxy)

/--
分裂代数桥梁：若eG=F且(1-e)F=0，S/(F)就是S/(G)×S的模回缩。
整个构造先在S上线性，再限制到A；只要求S/(G)已经A-flat。
-/
theorem hypersurface_flat_of_split_completion
    (F G : MvPolynomial σ A) (e : A)
    (heG : C e * G = F) (hcF : C (1 - e) * F = 0)
    (hflatG : Module.Flat A (MvPolynomial σ A ⧸ Ideal.span {G})) :
    Module.Flat A (MvPolynomial σ A ⧸ Ideal.span {F}) := by
  let S := MvPolynomial σ A
  let I : Ideal S := Ideal.span {F}
  let J : Ideal S := Ideal.span {G}
  let QF := S ⧸ I
  let QG := S ⧸ J
  have hIJ : I ≤ J := by
    apply (Ideal.span_singleton_le_iff_mem J).mpr
    exact Ideal.mem_span_singleton'.mpr ⟨C e, heG⟩
  -- 第一分量是自然商映射；第二分量乘以1-e并落回自由多项式环。
  let first : QF →ₗ[S] QG := I.liftQ J.mkQ (by
    intro p hp
    change Ideal.Quotient.mk J p = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hp))
  let complement : S →ₗ[S] S := LinearMap.mulLeft S (C (1 - e))
  have hIkill : I ≤ LinearMap.ker complement := by
    apply (Ideal.span_singleton_le_iff_mem (LinearMap.ker complement)).mpr
    change C (1 - e) * F = 0
    exact hcF
  let second : QF →ₗ[S] S := I.liftQ complement hIkill
  -- 乘以e的映射杀掉G，故能从QG下降到QF；它无需保持乘法单位。
  let multiplyE : S →ₗ[S] QF := I.mkQ.comp (LinearMap.mulLeft S (C e))
  have hJkill : J ≤ LinearMap.ker multiplyE := by
    apply (Ideal.span_singleton_le_iff_mem (LinearMap.ker multiplyE)).mpr
    change Ideal.Quotient.mk I (C e * G) = 0
    rw [heG]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F)
  let fromG : QG →ₗ[S] QF := J.liftQ multiplyE hJkill
  let into : QF →ₗ[A] QG × S := (first.restrictScalars A).prod (second.restrictScalars A)
  let back : QG × S →ₗ[A] QF :=
    (fromG.restrictScalars A).coprod (I.mkQ.restrictScalars A)
  have hsplit : back.comp into = LinearMap.id := by
    apply LinearMap.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective A I z
    change I.mkQ (C e * p) + I.mkQ (C (1 - e) * p) = I.mkQ p
    rw [← map_add]
    congr 1
    rw [map_sub, map_one]
    ring
  have : Module.Flat A QG := hflatG
  have : Module.Flat A S := by infer_instance
  have : Module.Flat A (QG × S) := idempotent_flat_prod QG S
  exact Module.Flat.of_retract into back hsplit

/--
充分性主接口：系数理想由幂等元生成时，单位系数情形的平坦入口
已经足以推出原超曲面商平坦。没有非零、整环、次数或首一假设。
-/
theorem idempotent_hypersurface_flat (F : MvPolynomial σ A) (e : A)
    (he : e * e = e) (hcoeff : coefficientIdeal F = Ideal.span {e})
    (hunit : ∀ G : MvPolynomial σ A, coefficientIdeal G = ⊤ →
      Module.Flat A (MvPolynomial σ A ⧸ Ideal.span {G})) :
    Module.Flat A (MvPolynomial σ A ⧸ Ideal.span {F}) := by
  have heG := (idempotent_completion_relations F e he hcoeff).1
  have hcF := (idempotent_coefficient_support F e he hcoeff).2
  exact hypersurface_flat_of_split_completion F (F + C (1 - e)) e heG hcF
    (hunit _ (idempotent_completion_coefficientIdeal F e he hcoeff))

/-- 与原题有限变量S=A[X₀,…,Xₙ₋₁]直接对应的接口。 -/
theorem idempotent_hypersurface_flat_fin (n : ℕ) (F : MvPolynomial (Fin n) A) (e : A)
    (he : e ^ 2 = e) (hcoeff : coefficientIdeal F = Ideal.span {e})
    (hunit : ∀ G : MvPolynomial (Fin n) A, coefficientIdeal G = ⊤ →
      Module.Flat A (MvPolynomial (Fin n) A ⧸ Ideal.span {G})) :
    Module.Flat A (MvPolynomial (Fin n) A ⧸ Ideal.span {F}) :=
  idempotent_hypersurface_flat F e (by simpa only [pow_two] using he) hcoeff hunit

end

end MO100869
end

/- 来源模块：Dehomogenization。 -/
section

/-!
齐次多项式在 X0=1 图上的系数不会合并。

把 X0 分离为单变量，另外两个变量的同一单项式只能来自一个 X0 次数，
因为原多项式的总次数固定。因此去齐次前后的系数理想完全相等。
该结论允许任意交换环，包括非约化环和零环。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable {A : Type*} [CommRing A]

/-- X0取1，剩余两个变量保持为自由变量的实际去齐次同态。 -/
def dehomogenizeZero : MvPolynomial (Fin 3) A →ₐ[A] MvPolynomial (Fin 2) A :=
  ((Polynomial.aeval (1 : MvPolynomial (Fin 2) A)).restrictScalars A).comp
    (MvPolynomial.finSuccEquiv A 2).toAlgHom

theorem dehomogenizeZero_apply (F : MvPolynomial (Fin 3) A) :
    dehomogenizeZero F = (MvPolynomial.finSuccEquiv A 2 F).eval 1 := rfl

@[simp] theorem dehomogenizeZero_X_zero :
    dehomogenizeZero (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) A) = 1 := by
  simp [dehomogenizeZero, MvPolynomial.finSuccEquiv_X_zero]

/-- 在固定总次数中，同一剩余单项式只保留唯一的X0次数。 -/
theorem coeff_dehomogenizeZero_of_degree
    (F : MvPolynomial (Fin 3) A) (d : ℕ) (hF : F.IsHomogeneous d)
    (i : ℕ) (m : Fin 2 →₀ ℕ) (hdegree : i + m.sum (fun _ k => k) = d) :
    coeff m (dehomogenizeZero F) = coeff (m.cons i) F := by
  classical
  let P := MvPolynomial.finSuccEquiv A 2 F
  have heval : dehomogenizeZero F = ∑ j ∈ P.support, P.coeff j := by
    simp only [dehomogenizeZero_apply, Polynomial.eval_eq_sum, Polynomial.sum,
      one_pow, mul_one, P]
  calc
    coeff m (dehomogenizeZero F) = ∑ j ∈ P.support, coeff m (P.coeff j) := by
      rw [heval, coeff_sum]
    _ = coeff m (P.coeff i) := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        by_contra hne
        change coeff m ((MvPolynomial.finSuccEquiv A 2 F).coeff j) ≠ 0 at hne
        rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hne
        have hjdegree : j + m.sum (fun _ k => k) = d := by
          simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one,
            Finsupp.sum_cons] using hF hne
        exact hji (Nat.add_right_cancel (hjdegree.trans hdegree.symm))
      · intro hi
        have hPi : P.coeff i = 0 := by simpa only [Polynomial.mem_support_iff, not_not] using hi
        rw [hPi, coeff_zero]
    _ = coeff (m.cons i) F := MvPolynomial.finSuccEquiv_coeff_coeff m F i

/-- 齐次性使去齐次保留完整系数理想，而不是只保留其根理想。 -/
theorem coefficientIdeal_dehomogenizeZero
    (F : MvPolynomial (Fin 3) A) (d : ℕ) (hF : F.IsHomogeneous d) :
    coefficientIdeal (dehomogenizeZero F) = coefficientIdeal F := by
  apply le_antisymm
  · exact coefficientIdeal_algHom_le F dehomogenizeZero
  · apply Ideal.span_le.mpr
    rintro a ⟨m, rfl⟩
    change coeff m F ∈ coefficientIdeal (dehomogenizeZero F)
    by_cases hm : coeff m F = 0
    · rw [hm]
      exact Ideal.zero_mem _
    · have hdegree : m 0 + m.tail.sum (fun _ k => k) = d := by
        have h := hF hm
        rw [← Finsupp.cons_tail m] at h
        simpa only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one,
          Finsupp.sum_cons] using h
      have hmem := coeff_mem_coefficientIdeal (dehomogenizeZero F) m.tail
      rw [coeff_dehomogenizeZero_of_degree F d hF (m 0) m.tail hdegree,
        Finsupp.cons_tail] at hmem
      exact hmem

end

end MO100869
end

/- 来源模块：FlatnessCriterion。 -/
section

/-!
第二问平坦性本身的完整判据。

必要性从 X0=1 的实际图商的平坦性出发，得到 F 在扩张系数理想与图理想
之交中满足纯性关系。将该关系去齐次，全部系数落入原系数理想的平方；
齐次性保证没有合并系数，故系数理想幂等。

充分性使用有限生成幂等理想由幂等元生成，以及幂等分裂回缩。它允许
方程在部分开闭分支上为零，不附加所有纤维仍然是曲线的隐藏前提。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable {A : Type*} [CommRing A]

/-- 幂等系数理想使整体超曲面商平坦；此处不要求方程齐次。 -/
theorem hypersurface_flat_of_idempotent_coefficientIdeal
    (n : ℕ) (F : MvPolynomial (Fin n) A)
    (hC : coefficientIdeal F * coefficientIdeal F = coefficientIdeal F) :
    Module.Flat A (MvPolynomial (Fin n) A ⧸ Ideal.span {F}) := by
  have hidem : IsIdempotentElem (coefficientIdeal F) := hC
  obtain ⟨e, he, hspan⟩ :=
    (Ideal.isIdempotentElem_iff_of_fg (coefficientIdeal F) (coefficientIdeal_fg F)).mp hidem
  have hcoeff : coefficientIdeal F = Ideal.span {e} := by
    simpa only [Ideal.submodule_span_eq] using hspan
  exact idempotent_hypersurface_flat F e he hcoeff
    (fun G hG => hypersurface_flat_of_coefficientIdeal_eq_top n G hG)

/-- 一个标准图平坦已足以迫使齐次方程的系数理想幂等。 -/
theorem coefficientIdeal_idempotent_of_homogeneous_flat_charts
    (F : MvPolynomial (Fin 3) A) (d : ℕ) (hF : F.IsHomogeneous d)
    (hflat : OMA.S_mo_100869.flatStandardCharts (Ideal.span {F})) :
    coefficientIdeal F * coefficientIdeal F = coefficientIdeal F := by
  let I : Ideal A := coefficientIdeal F
  let J : Ideal (MvPolynomial (Fin 3) A) :=
    Ideal.span {F} ⊔ Ideal.span {X (0 : Fin 3) - 1}
  let E3 : Ideal (MvPolynomial (Fin 3) A) := I.map (algebraMap A _)
  let E2 : Ideal (MvPolynomial (Fin 2) A) := I.map (algebraMap A _)
  let D : MvPolynomial (Fin 3) A →ₐ[A] MvPolynomial (Fin 2) A := dehomogenizeZero
  letI : Module.Flat A (MvPolynomial (Fin 3) A ⧸ J) := hflat 0
  have hFmem : F ∈ E3 := MvPolynomial.mem_map_C_iff.mpr (coeff_mem_coefficientIdeal F)
  have hFJ : F ∈ J :=
    (le_sup_left : Ideal.span {F} ≤ J) (Ideal.subset_span (by simp))
  have hFprod : F ∈ E3 * J :=
    ideal_inf_le_mul_of_flat_quotient J I ⟨hFmem, hFJ⟩
  have hcomp : D.toRingHom.comp (algebraMap A (MvPolynomial (Fin 3) A)) =
      algebraMap A (MvPolynomial (Fin 2) A) := by
    apply RingHom.ext
    intro a
    exact D.commutes a
  have hEmap : E3.map D.toRingHom = E2 := by
    change (I.map (algebraMap A (MvPolynomial (Fin 3) A))).map D.toRingHom = _
    rw [Ideal.map_map, hcomp]
  have hJmap : J.map D.toRingHom = Ideal.span {D F} := by
    dsimp only [J]
    rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span]
    simp [D]
  have hDFmem : D F ∈ E2 := by
    have h := Ideal.mem_map_of_mem D.toRingHom hFmem
    rwa [hEmap] at h
  have hspan : Ideal.span {D F} ≤ E2 := by
    apply Ideal.span_le.mpr
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact hDFmem
  have hDFprod : D F ∈ E2 * Ideal.span {D F} := by
    have h := Ideal.mem_map_of_mem D.toRingHom hFprod
    rwa [Ideal.map_mul, hEmap, hJmap] at h
  have hprodle : E2 * Ideal.span {D F} ≤ E2 * E2 := by
    apply Ideal.mul_le.mpr
    intro a ha b hb
    exact Ideal.mul_mem_mul ha (hspan hb)
  have hDFsquare : D F ∈ (I * I).map
      (MvPolynomial.C : A →+* MvPolynomial (Fin 2) A) := by
    rw [Ideal.map_mul]
    exact hprodle hDFprod
  have hCle : coefficientIdeal (dehomogenizeZero F) ≤ I * I := by
    apply Ideal.span_le.mpr
    rintro a ⟨m, rfl⟩
    exact MvPolynomial.mem_map_C_iff.mp hDFsquare m
  have hIle : I ≤ I * I := by
    rw [coefficientIdeal_dehomogenizeZero F d hF] at hCle
    exact hCle
  exact le_antisymm Ideal.mul_le_left hIle

/-- 任意齐次方程的纯平坦性，恰好等价于其系数理想幂等。 -/
theorem homogeneous_equation_flat_iff_coefficientIdeal_idempotent
    (F : MvPolynomial (Fin 3) A) (d : ℕ) (hF : F.IsHomogeneous d) :
    OMA.S_mo_100869.flatStandardCharts (Ideal.span {F}) ↔
      coefficientIdeal F * coefficientIdeal F = coefficientIdeal F := by
  constructor
  · exact coefficientIdeal_idempotent_of_homogeneous_flat_charts F d hF
  · intro hC
    exact homogeneous_flat_three_charts F d hF
      (hypersurface_flat_of_idempotent_coefficientIdeal 3 F hC)

/-- 原题第二问，覆盖一般基底及方程在部分分支上消失的退化情形。 -/
theorem equationFlatnessCriterion_true : equationFlatnessCriterion := by
  intro A _ F d _ hF
  exact homogeneous_equation_flat_iff_coefficientIdeal_idempotent F d hF

end

end MO100869
end

/- 来源模块：CompleteAnswer。 -/
section

/-!
原题两部分的共同验收入口。

第一部分给出无条件反例；第二部分同时给出纯平坦性的幂等系数判据和
固定次数曲线族的单位系数判据。把两者装配成同一个合取定理进行共同审计。
-/

namespace MO100869

/-- 第一问的反例与第二问的一般判据同时成立。 -/
theorem complete_answer :
    (¬ OMA.S_mo_100869.globalEquationAssertion) ∧
      equationFlatnessCriterion ∧ equationFlatCurveCriterion := by
  exact ⟨globalEquationAssertion_false, equationFlatnessCriterion_true,
    equationFlatCurveCriterion_true⟩

end MO100869
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_100869.main) := by
  exact MO100869.complete_answer.1
