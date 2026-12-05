import Mathlib

/-!
Source: https://mathoverflow.net/questions/100869
Credit: @sennsennsennshuu
Scope: the first global-equation assertion; all three affine charts and embedded closed fibers.
-/

/-!
MathOverflow 100869 第一个全局方程断言的代数表述。

设 S=A[X0,X1,X2]。对饱和齐次理想 I，闭子概形的第 i 个标准仿射图
的坐标代数是 S/(I+(Xi-1))；三个图的 A 平坦性恰好表达射影族平坦。
闭点 m 的嵌入纤维由系数约化后的 ideal map(I) 给出。这里保留完整
理想等式及固定次数，而不将纤维改成点集或抽象同构类型。

原文还有第二个关于给定单一多项式平坦性条件的问题；本命题只表述
第一个全局单生成断言。零环基底允许全局零多项式，避免人为制造退化反例。
-/

namespace OMA.S_mo_100869

noncomputable section

open MvPolynomial

/-- 标准总次数的齐次性，直接使用 Mathlib 的齐次分量。 -/
def planeHomogeneous {A : Type*} [CommRing A]
    (I : Ideal (MvPolynomial (Fin 3) A)) : Prop :=
  ∀ p ∈ I, ∀ n : ℕ, homogeneousComponent n p ∈ I

/-- 对无关理想 (X0,X1,X2) 的饱和性；共同指数与通常的理想幂定义等价。 -/
def planeSaturated {A : Type*} [CommRing A]
    (I : Ideal (MvPolynomial (Fin 3) A)) : Prop :=
  ∀ p, (∃ n : ℕ, ∀ i : Fin 3, (X i) ^ n * p ∈ I) → p ∈ I

/-- 三个标准仿射图全部平坦；没有要求整个齐次商代数平坦。 -/
def flatStandardCharts {A : Type*} [CommRing A]
    (I : Ideal (MvPolynomial (Fin 3) A)) : Prop :=
  ∀ i : Fin 3, Module.Flat A
    (MvPolynomial (Fin 3) A ⧸ (I ⊔ Ideal.span {X i - 1}))

/-- 保留嵌入的每个闭点纤维是同一个正次数 d 的平面曲线。 -/
def closedPlaneCurveFibers {A : Type*} [CommRing A]
    (I : Ideal (MvPolynomial (Fin 3) A)) (d : ℕ) : Prop :=
  ∀ m : Ideal A, m.IsMaximal →
    ∃ G : MvPolynomial (Fin 3) (A ⧸ m), G ≠ 0 ∧ G.IsHomogeneous d ∧
      Ideal.map (MvPolynomial.map (Ideal.Quotient.mk m)) I = Ideal.span {G}

/-- 原题第一问所假定的全局次数 d 单生成断言，保留一般代数闭域和有限型基底。 -/
def globalEquationAssertion : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k]
    (A : Type) [CommRing A] [Algebra k A], Algebra.FiniteType k A →
    ∀ (I : Ideal (MvPolynomial (Fin 3) A)) (d : ℕ), 0 < d →
      planeHomogeneous I → planeSaturated I → flatStandardCharts I →
      closedPlaneCurveFibers I d →
      ∃ F : MvPolynomial (Fin 3) A, F.IsHomogeneous d ∧ I = Ideal.span {F}

end

theorem main : globalEquationAssertion := by
  sorry

end OMA.S_mo_100869
