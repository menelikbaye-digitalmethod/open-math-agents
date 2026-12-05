import OMAStatements.S_mo_384949
import Mathlib

/-!
Proof of the conjecture in MathOverflow question 384949 (`OMA.S_mo_384949.main`).

Idea of the proof, step by step. Write `a = [x, y']` and `b = [x', y]`.

1. Both `(h, x, y)` and `(h, x', y')` are sl2-triples. By the finite dimensional sl2 theory in
   Mathlib (a primitive vector has a natural number as weight) we get three uniqueness
   principles in `g`: a vector of `h`-weight 4 killed by `y` is zero; a vector of `h`-weight -4
   killed by `x'` is zero; a vector of `h`-weight 0 killed by `y` and `x'` is also killed by `x`
   and `y'`, hence central, hence zero since `g` is simple.
2. Mimicking the loop algebra `sl2 ⊗ ℂ[t]` (with `x = e`, `x' = e t⁻¹`, `y = f`, `y' = f t`)
   we define recursively `E 0 = x`, `H 0 = h`, `F 0 = y`, `H (n+1) = -[y', E n]`,
   `E (n+1) = -(1/2) [x, H (n+1)]`, `F (n+1) = (1/2) [y', H n]` (playing `e t^n`, `h t^n`,
   `f t^n`), and prove by induction on `n` the bracket relations of the generators with these
   elements (for instance `[x, E n] = 0`, `[y, E n] = -H n`, `[x', E n] = 0`,
   `[x, F n] = H n`, `[y', F n] = 0`, `[x', F (n+1)] = H n`). Each step is a Jacobi identity
   computation, and the relations not given by a direct computation follow from the
   uniqueness principles of step 1.
3. Consequently `[a, E n] = 2 E (n+1)`, `[b, E (n+1)] = 2 E n`, `[y', E n] = [y, E (n+1)]`,
   `[b, H n] = 0` and `(ad y)^3 E n = 0`. Let `W` be the span of all `E n`; it is finite
   dimensional and stable under `S = (1/2) ad a`, so `S` has an eigenvector `w0 ∈ W` with
   eigenvalue `c`, and `c ≠ 0` because `(1/2) ad b` is a left inverse of `S` on `W`.
4. Let `V` be the set of `w ∈ W` with `S w = c w` and `J` the span of all `w`, `[y, w]`,
   `[y, [y, w]]` with `w ∈ V` (the analogue of `sl2 ⊗ Q` for an ideal `Q` of the coordinate
   ring). Using step 3, `J` is stable under the adjoint action of the five generators, hence it
   is an ideal of `g`; it contains `w0 ≠ 0`, so `J = g` by simplicity. On each spanning vector
   of `J` the operator `ad (a - c h)` vanishes, so `a - c h` is central and `a = c h`.
5. Then `2 x = [a, x'] = c [h, x'] = 2 c x'` and `-2 y' = [a, y] = c [h, y] = -2 c y`, so
   `x = c x'` and `y' = c y`. Thus `x, y, h` span `g` and the linear map
   `A ↦ A₀₁ x + A₁₀ y + A₀₀ h` from traceless `2 × 2` matrices is a bijective Lie algebra
   homomorphism (injective since `x, y, h` are eigenvectors of `ad h` with eigenvalues `2, -2, 0`;
   surjective since its range is a subalgebra containing the five generators).
-/

noncomputable section
namespace OMA.P_mo_384949

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

structure Rel (x y x' y' h : g) : Prop where
  xy : ⁅x, y⁆ = h
  hx : ⁅h, x⁆ = (2:ℂ) • x
  hy : ⁅h, y⁆ = -((2:ℂ) • y)
  xy' : ⁅x', y'⁆ = h
  hx' : ⁅h, x'⁆ = (2:ℂ) • x'
  hy' : ⁅h, y'⁆ = -((2:ℂ) • y')
  xx' : ⁅x, x'⁆ = 0
  yy' : ⁅y, y'⁆ = 0

lemma Rel.yx {x y x' y' h : g} (R : Rel x y x' y' h) : ⁅y, x⁆ = -h := by
  rw [← lie_skew y x, R.xy]
lemma Rel.x'x {x y x' y' h : g} (R : Rel x y x' y' h) : ⁅x', x⁆ = 0 := by
  rw [← lie_skew x' x, R.xx', neg_zero]
lemma Rel.y'y {x y x' y' h : g} (R : Rel x y x' y' h) : ⁅y', y⁆ = 0 := by
  rw [← lie_skew y' y, R.yy', neg_zero]
lemma Rel.yh {x y x' y' h : g} (R : Rel x y x' y' h) : ⁅y, h⁆ = (2:ℂ) • y := by
  rw [← lie_skew y h, R.hy, neg_neg]
lemma Rel.y'x' {x y x' y' h : g} (R : Rel x y x' y' h) : ⁅y', x'⁆ = -h := by
  rw [← lie_skew y' x', R.xy']

section defs
variable (x y y' h : g)

def EH : ℕ → g × g
  | 0 => (x, h)
  | n + 1 => ((-(1/2 : ℂ)) • ⁅x, -⁅y', (EH n).1⁆⁆, -⁅y', (EH n).1⁆)

def E (n : ℕ) : g := (EH x y' h n).1
def H (n : ℕ) : g := (EH x y' h n).2

def F : ℕ → g
  | 0 => y
  | n + 1 => (1/2 : ℂ) • ⁅y', H x y' h n⁆

@[simp] lemma E_zero : E x y' h 0 = x := rfl
@[simp] lemma H_zero : H x y' h 0 = h := rfl
lemma H_succ (n : ℕ) : H x y' h (n+1) = -⁅y', E x y' h n⁆ := rfl
lemma E_succ (n : ℕ) : E x y' h (n+1) = (-(1/2 : ℂ)) • ⁅x, H x y' h (n+1)⁆ := rfl
@[simp] lemma F_zero : F x y y' h 0 = y := rfl
lemma F_succ (n : ℕ) : F x y y' h (n+1) = (1/2 : ℂ) • ⁅y', H x y' h n⁆ := rfl

end defs

section rels
variable {x y x' y' h : g} (R : Rel x y x' y' h)
include R

lemma wE_wH (n : ℕ) : ⁅h, E x y' h n⁆ = (2:ℂ) • E x y' h n ∧ ⁅h, H x y' h n⁆ = 0 := by
  induction n with
  | zero => exact ⟨R.hx, lie_self h⟩
  | succ n ih =>
    have hH : ⁅h, H x y' h (n+1)⁆ = 0 := by
      rw [H_succ, lie_neg, leibniz_lie, R.hy', ih.1]
      simp only [neg_lie, lie_smul, smul_lie]
      module
    refine ⟨?_, hH⟩
    rw [E_succ, lie_smul, leibniz_lie, R.hx, hH]
    simp only [smul_lie, lie_zero, add_zero, smul_smul]
    module

lemma wE (n : ℕ) : ⁅h, E x y' h n⁆ = (2:ℂ) • E x y' h n := (wE_wH R n).1
lemma wH (n : ℕ) : ⁅h, H x y' h n⁆ = 0 := (wE_wH R n).2

lemma wF (n : ℕ) : ⁅h, F x y y' h n⁆ = -((2:ℂ) • F x y y' h n) := by
  cases n with
  | zero => exact R.hy
  | succ n =>
    rw [F_succ, lie_smul, leibniz_lie, R.hy', wH R]
    simp only [neg_lie, smul_lie, lie_zero, add_zero, smul_neg, smul_smul]
    ring_nf

-- defining relations
lemma yE (n : ℕ) : ⁅y', E x y' h n⁆ = -H x y' h (n+1) := by rw [H_succ, neg_neg]
lemma xH (n : ℕ) : ⁅x, H x y' h n⁆ = (-(2:ℂ)) • E x y' h n := by
  cases n with
  | zero =>
    rw [H_zero, E_zero, ← lie_skew, R.hx, neg_smul]
  | succ n =>
    rw [E_succ, smul_smul]; norm_num
lemma y'H (n : ℕ) : ⁅y', H x y' h n⁆ = (2:ℂ) • F x y y' h (n+1) := by
  rw [F_succ, smul_smul]; norm_num


lemma F_one : F x y y' h 1 = y' := by
  rw [F_succ, H_zero, ← lie_skew, R.hy', neg_neg, smul_smul]; norm_num

section U
variable [FiniteDimensional ℂ g]

lemma tri (hh : h ≠ 0) : IsSl2Triple h x y :=
  ⟨hh, R.xy, by rw [R.hx, two_smul, two_nsmul], by rw [R.hy, two_smul, two_nsmul]⟩
lemma tri' (hh : h ≠ 0) : IsSl2Triple h x' y' :=
  ⟨hh, R.xy', by rw [R.hx', two_smul, two_nsmul], by rw [R.hy', two_smul, two_nsmul]⟩

lemma U1 (hh : h ≠ 0) (z : g) (hz : ⁅h, z⁆ = (4:ℂ) • z) (hyz : ⁅y, z⁆ = 0) : z = 0 := by
  by_contra hne
  have P : (tri R hh).symm.HasPrimitiveVectorWith z (-4:ℂ) :=
    ⟨hne, by rw [neg_lie, hz, neg_smul], hyz⟩
  obtain ⟨n, hn⟩ := P.exists_nat
  have := congrArg Complex.re hn
  simp at this
  linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]

lemma U1' (hh : h ≠ 0) (z : g) (hz : ⁅h, z⁆ = (-4:ℂ) • z) (hxz : ⁅x', z⁆ = 0) : z = 0 := by
  by_contra hne
  have P : (tri' R hh).HasPrimitiveVectorWith z (-4:ℂ) := ⟨hne, hz, hxz⟩
  obtain ⟨n, hn⟩ := P.exists_nat
  have := congrArg Complex.re hn
  simp at this
  linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]

lemma U3 [LieAlgebra.IsSimple ℂ g] (hh : h ≠ 0)
    (hgen : LieSubalgebra.lieSpan ℂ g {x, y, x', y', h} = ⊤)
    (z : g) (hz : ⁅h, z⁆ = 0) (hyz : ⁅y, z⁆ = 0) (hxz : ⁅x', z⁆ = 0) : z = 0 := by
  by_contra hne
  have P : (tri R hh).symm.HasPrimitiveVectorWith z (0:ℂ) :=
    ⟨hne, by rw [neg_lie, hz, zero_smul, neg_zero], hyz⟩
  have hx : ⁅x, z⁆ = 0 := by
    have := P.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)
    simpa using this
  have P' : (tri' R hh).HasPrimitiveVectorWith z (0:ℂ) :=
    ⟨hne, by rw [hz, zero_smul], hxz⟩
  have hy' : ⁅y', z⁆ = 0 := by
    have := P'.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)
    simpa using this
  let C : LieSubalgebra ℂ g :=
    { carrier := {u | ⁅u, z⁆ = 0}
      add_mem' := by intro a b ha hb; simp_all [add_lie]
      zero_mem' := by simp
      smul_mem' := by intro c a ha; simp_all [smul_lie]
      lie_mem' := by intro a b ha hb; simp_all [lie_lie] }
  have hC : LieSubalgebra.lieSpan ℂ g {x, y, x', y', h} ≤ C := by
    rw [LieSubalgebra.lieSpan_le]
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  rw [hgen] at hC
  have hcen : z ∈ LieAlgebra.center ℂ g := by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro u; exact hC (LieSubalgebra.mem_top u)
  rw [LieAlgebra.center_eq_bot] at hcen
  exact hne hcen


variable [LieAlgebra.IsSimple ℂ g] (hh : h ≠ 0)
    (hgen : LieSubalgebra.lieSpan ℂ g {x, y, x', y', h} = ⊤)
include hh hgen

/-- The relations at level `n`. -/
def Lev (n : ℕ) : Prop :=
  ⁅x, E x y' h n⁆ = 0 ∧ ⁅y, E x y' h n⁆ = -H x y' h n ∧ ⁅x', E x y' h n⁆ = 0 ∧
  ⁅y, H x y' h n⁆ = (2:ℂ) • F x y y' h n ∧ ⁅x, F x y y' h n⁆ = H x y' h n ∧
  ⁅y, F x y y' h n⁆ = 0 ∧ ⁅y', F x y y' h n⁆ = 0 ∧ ⁅x', F x y y' h (n+1)⁆ = H x y' h n

omit hh hgen in
lemma lev_zero : Lev (x := x) (y := y) (x' := x') (y' := y') (h := h) 0 := by
  refine ⟨lie_self x, ?_, ?_, ?_, R.xy, lie_self y, ?_, ?_⟩
  · exact R.yx
  · exact R.x'x
  · exact R.yh
  · exact R.y'y
  · rw [F_one R, H_zero, R.xy']

lemma lev_succ (n : ℕ) (P : Lev (x := x) (y := y) (x' := x') (y' := y') (h := h) n) :
    Lev (x := x) (y := y) (x' := x') (y' := y') (h := h) (n+1) := by
  obtain ⟨pa, pb, pc, pf, pi, pj, pl, pk⟩ := P
  -- (g) at n
  have gg : ⁅x', H x y' h (n+1)⁆ = (-(2:ℂ)) • E x y' h n := by
    rw [H_succ, lie_neg, leibniz_lie, R.xy', pc, lie_zero, add_zero, wE R]
    module
  have ff : ⁅y, H x y' h (n+1)⁆ = (2:ℂ) • F x y y' h (n+1) := by
    rw [H_succ, lie_neg, leibniz_lie, R.yy', pb, zero_lie, zero_add, lie_neg, neg_neg, y'H R]
  have jj : ⁅y, F x y y' h (n+1)⁆ = 0 := by
    rw [F_succ, lie_smul, leibniz_lie, R.yy', pf, zero_lie, zero_add, lie_smul, pl, smul_zero,
      smul_zero]
  have kk : ⁅x', F x y y' h (n+2)⁆ = H x y' h (n+1) := by
    rw [F_succ, lie_smul, leibniz_lie, R.xy', wH R, gg, zero_add, lie_smul, H_succ]
    module
  have ii : ⁅x, F x y y' h (n+1)⁆ = H x y' h (n+1) := by
    have key := U3 R hh hgen (⁅x, F x y y' h (n+1)⁆ - H x y' h (n+1)) ?_ ?_ ?_
    · exact sub_eq_zero.mp key
    · rw [lie_sub, leibniz_lie, R.hx, wF R, wH R]
      simp only [smul_lie, lie_neg, lie_smul]
      module
    · rw [lie_sub, leibniz_lie, R.yx, jj, ff, neg_lie, wF R]
      simp only [lie_zero, add_zero]
      module
    · rw [lie_sub, leibniz_lie, R.x'x, pk, gg, xH R]
      simp only [zero_lie, zero_add]
      module
  have bb : ⁅y, E x y' h (n+1)⁆ = -H x y' h (n+1) := by
    rw [E_succ, lie_smul, leibniz_lie, R.yx, ff, neg_lie, wH R, lie_smul, ii]
    simp only [neg_zero, zero_add]
    module
  have cc : ⁅x', E x y' h (n+1)⁆ = 0 := by
    rw [E_succ, lie_smul, leibniz_lie, R.x'x, gg, lie_smul, pa]
    simp
  have aa : ⁅x, E x y' h (n+1)⁆ = 0 := by
    apply U1 R hh
    · rw [leibniz_lie, R.hx, wE R]
      simp only [smul_lie, lie_smul]
      module
    · rw [leibniz_lie, R.yx, bb, neg_lie, wE R, lie_neg, xH R]
      module
  have ll : ⁅y', F x y y' h (n+1)⁆ = 0 := by
    apply U1' R hh
    · rw [leibniz_lie, R.hy', wF R]
      simp only [smul_lie, lie_smul, neg_lie, lie_neg]
      module
    · rw [leibniz_lie, R.xy', pk, wF R, y'H R]
      module
  exact ⟨aa, bb, cc, ff, ii, jj, ll, kk⟩

lemma lev (n : ℕ) : Lev (x := x) (y := y) (x' := x') (y' := y') (h := h) n := by
  induction n with
  | zero => exact lev_zero R
  | succ n ih => exact lev_succ R hh hgen n ih


lemma aE (n : ℕ) : ⁅⁅x, y'⁆, E x y' h n⁆ = (2:ℂ) • E x y' h (n+1) := by
  rw [lie_lie, yE R, (lev R hh hgen n).1, lie_zero, sub_zero, lie_neg, xH R]
  module

lemma bE (n : ℕ) : ⁅⁅x', y⁆, E x y' h (n+1)⁆ = (2:ℂ) • E x y' h n := by
  rw [lie_lie, (lev R hh hgen (n+1)).2.1, (lev R hh hgen (n+1)).2.2.1, lie_zero, sub_zero,
    lie_neg, H_succ, lie_neg, leibniz_lie, R.xy', (lev R hh hgen n).2.2.1, lie_zero, add_zero,
    wE R]
  module

lemma y'E_eq (n : ℕ) : ⁅y', E x y' h n⁆ = ⁅y, E x y' h (n+1)⁆ := by
  rw [yE R, (lev R hh hgen (n+1)).2.1]

lemma bH (n : ℕ) : ⁅⁅x', y⁆, H x y' h n⁆ = 0 := by
  cases n with
  | zero =>
    rw [H_zero, ← lie_skew, leibniz_lie, R.hx', R.hy]
    simp only [smul_lie, lie_neg, lie_smul]
    module
  | succ n =>
    rw [lie_lie, (lev R hh hgen (n+1)).2.2.2.1, lie_smul, (lev R hh hgen n).2.2.2.2.2.2.2,
      H_succ, lie_neg, leibniz_lie, R.xy', (lev R hh hgen n).2.2.1, lie_zero, add_zero, wE R,
      lie_neg, lie_smul, (lev R hh hgen n).2.1]
    module

lemma y3E (n : ℕ) : ⁅y, ⁅y, ⁅y, E x y' h n⁆⁆⁆ = 0 := by
  rw [(lev R hh hgen n).2.1, lie_neg, (lev R hh hgen n).2.2.2.1, lie_neg, lie_smul,
    (lev R hh hgen n).2.2.2.2.2.1]
  simp


omit [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] R hh hgen in
lemma W_ind {P : g → Prop} (hp0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsm : ∀ (c : ℂ) a, P a → P (c • a)) (hE : ∀ n, P (E x y' h n)) :
    ∀ w ∈ Submodule.span ℂ (Set.range (E x y' h)), P w := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem v hv => obtain ⟨n, rfl⟩ := hv; exact hE n
  | zero => exact hp0
  | add a b _ _ ha hb => exact hadd a b ha hb
  | smul c a _ ha => exact hsm c a ha

lemma Wfacts : ∀ w ∈ Submodule.span ℂ (Set.range (E x y' h)),
    ⁅x, w⁆ = 0 ∧ ⁅x', w⁆ = 0 ∧ ⁅h, w⁆ = (2:ℂ) • w ∧
    ⁅y', w⁆ = ⁅y, (1/2:ℂ) • ⁅⁅x, y'⁆, w⁆⁆ ∧
    ⁅⁅x', y⁆, (1/2:ℂ) • ⁅⁅x, y'⁆, w⁆⁆ = (2:ℂ) • w ∧
    ⁅⁅x', y⁆, ⁅y, w⁆⁆ = 0 ∧ ⁅y, ⁅y, ⁅y, w⁆⁆⁆ = 0 ∧
    (1/2:ℂ) • ⁅⁅x, y'⁆, w⁆ ∈ Submodule.span ℂ (Set.range (E x y' h)) := by
  apply W_ind
  · simp
  · rintro a b ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [lie_add, a1, b1]
    · simp [lie_add, a2, b2]
    · simp [lie_add, a3, b3]
    · simp only [lie_add, smul_add, a4, b4]
    · simp only [lie_add, smul_add, a5, b5]
    · simp only [lie_add, a6, b6, add_zero]
    · simp only [lie_add, a7, b7, add_zero]
    · rw [lie_add, smul_add]; exact Submodule.add_mem _ a8 b8
  · rintro c a ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [lie_smul, a1]
    · simp [lie_smul, a2]
    · rw [lie_smul, a3, smul_comm]
    · simp only [lie_smul] at a4 ⊢; rw [a4, smul_comm]
    · simp only [lie_smul] at a5 ⊢; rw [smul_comm, a5, smul_comm]
    · rw [lie_smul, lie_smul, a6, smul_zero]
    · rw [lie_smul, lie_smul, lie_smul, a7, smul_zero]
    · rw [lie_smul, smul_comm]; exact Submodule.smul_mem _ c a8
  · intro n
    have h1 : (1/2:ℂ) • ⁅⁅x, y'⁆, E x y' h n⁆ = E x y' h (n+1) := by
      rw [aE R hh hgen, smul_smul]; norm_num
    refine ⟨(lev R hh hgen n).1, (lev R hh hgen n).2.2.1, wE R n, ?_, ?_, ?_, y3E R hh hgen n, ?_⟩
    · rw [h1, y'E_eq R hh hgen]
    · rw [h1, bE R hh hgen]
    · rw [(lev R hh hgen n).2.1, lie_neg, bH R hh hgen, neg_zero]
    · rw [h1]; exact Submodule.subset_span ⟨n+1, rfl⟩


lemma key (hx0 : x ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ ⁅x, y'⁆ = c • h := by
  set W := Submodule.span ℂ (Set.range (E x y' h)) with hW
  let S : Module.End ℂ g := (1/2:ℂ) • LieAlgebra.ad ℂ g ⁅x, y'⁆
  have hSapp : ∀ w, S w = (1/2:ℂ) • ⁅⁅x, y'⁆, w⁆ := fun w => rfl
  have hS : ∀ w ∈ W, S w ∈ W := fun w hw => by rw [hSapp]; exact (Wfacts R hh hgen w hw).2.2.2.2.2.2.2
  let T : Module.End ℂ W := S.restrict hS
  have hxW : x ∈ W := Submodule.subset_span ⟨0, rfl⟩
  have : Nontrivial W := ⟨⟨⟨x, hxW⟩, 0, fun e => hx0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨w0, hw0⟩ := hc.exists_hasEigenvector
  have e0 : S (w0 : g) = c • (w0 : g) := by
    have := Module.End.mem_eigenspace_iff.mp hw0.1
    exact congrArg Subtype.val this
  have w0ne : (w0 : g) ≠ 0 := fun e => hw0.2 (Subtype.ext e)
  -- the eigen-subspace data
  let V : Set g := {w | w ∈ W ∧ S w = c • w}
  have hcne : c ≠ 0 := by
    intro hc0
    have h5 := (Wfacts R hh hgen w0 w0.2).2.2.2.2.1
    rw [← hSapp, e0, hc0, zero_smul, lie_zero] at h5
    apply w0ne
    have : (2:ℂ) • (w0 : g) = 0 := h5.symm
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  -- facts about elements of V
  have Vf : ∀ w ∈ V, ⁅x, w⁆ = 0 ∧ ⁅x', w⁆ = 0 ∧ ⁅h, w⁆ = (2:ℂ) • w ∧
      ⁅y', w⁆ = c • ⁅y, w⁆ ∧ ⁅⁅x', y⁆, w⁆ = (2 / c) • w ∧ ⁅⁅x', y⁆, ⁅y, w⁆⁆ = 0 ∧
      ⁅y, ⁅y, ⁅y, w⁆⁆⁆ = 0 ∧ ⁅⁅x, y'⁆, w⁆ = (2 * c) • w := by
    rintro w ⟨hwW, hwS⟩
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, -⟩ := Wfacts R hh hgen w hwW
    rw [← hSapp, hwS] at f4 f5
    refine ⟨f1, f2, f3, by rw [f4, lie_smul], ?_, f6, f7, ?_⟩
    · rw [lie_smul] at f5
      calc ⁅⁅x', y⁆, w⁆ = c⁻¹ • (c • ⁅⁅x', y⁆, w⁆) := by rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
        _ = (2 / c) • w := by rw [f5, smul_smul]; ring_nf
    · have : (1/2:ℂ) • ⁅⁅x, y'⁆, w⁆ = c • w := by rw [← hSapp]; exact hwS
      calc ⁅⁅x, y'⁆, w⁆ = (2:ℂ) • ((1/2:ℂ) • ⁅⁅x, y'⁆, w⁆) := by rw [smul_smul]; norm_num
        _ = (2 * c) • w := by rw [this, smul_smul]
  let G : Set g := {v | ∃ w ∈ V, v = w ∨ v = ⁅y, w⁆ ∨ v = ⁅y, ⁅y, w⁆⁆}
  let J : Submodule ℂ g := Submodule.span ℂ G
  have m0 : ∀ w ∈ V, w ∈ J := fun w hw => Submodule.subset_span ⟨w, hw, Or.inl rfl⟩
  have m1 : ∀ w ∈ V, ⁅y, w⁆ ∈ J := fun w hw => Submodule.subset_span ⟨w, hw, Or.inr (Or.inl rfl)⟩
  have m2 : ∀ w ∈ V, ⁅y, ⁅y, w⁆⁆ ∈ J :=
    fun w hw => Submodule.subset_span ⟨w, hw, Or.inr (Or.inr rfl)⟩
  -- closure of `J` under a linear operator given closure on generators
  have clos : ∀ u : g, (∀ v ∈ G, ⁅u, v⁆ ∈ J) → ∀ v ∈ J, ⁅u, v⁆ ∈ J := by
    intro u hu v hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact hu v hv
    | zero => simp
    | add a b _ _ ha hb => rw [lie_add]; exact J.add_mem ha hb
    | smul r a _ ha => rw [lie_smul]; exact J.smul_mem r ha
  have hyh : ∀ w ∈ V, ⁅h, ⁅y, w⁆⁆ = 0 := by
    intro w hw
    rw [leibniz_lie, R.hy, (Vf w hw).2.2.1]
    simp only [neg_lie, smul_lie, lie_smul]
    module
  have cx : ∀ v ∈ J, ⁅x, v⁆ ∈ J := clos x (by
    rintro v ⟨w, hw, hv | hv | hv⟩ <;> rw [hv]
    · rw [(Vf w hw).1]; exact J.zero_mem
    · rw [leibniz_lie x y w, R.xy, (Vf w hw).2.2.1, (Vf w hw).1, lie_zero, add_zero]
      exact J.smul_mem _ (m0 w hw)
    · rw [leibniz_lie x y ⁅y, w⁆, R.xy, hyh w hw, zero_add, leibniz_lie x y w, R.xy,
        (Vf w hw).2.2.1, (Vf w hw).1, lie_zero, add_zero, lie_smul]
      exact J.smul_mem _ (m1 w hw))
  have cy : ∀ v ∈ J, ⁅y, v⁆ ∈ J := clos y (by
    rintro v ⟨w, hw, hv | hv | hv⟩ <;> rw [hv]
    · exact m1 w hw
    · exact m2 w hw
    · rw [(Vf w hw).2.2.2.2.2.2.1]; exact J.zero_mem)
  have ch : ∀ v ∈ J, ⁅h, v⁆ ∈ J := clos h (by
    rintro v ⟨w, hw, hv | hv | hv⟩ <;> rw [hv]
    · rw [(Vf w hw).2.2.1]; exact J.smul_mem _ (m0 w hw)
    · rw [hyh w hw]; exact J.zero_mem
    · rw [leibniz_lie h y ⁅y, w⁆, R.hy, hyh w hw, lie_zero, add_zero, neg_lie, smul_lie]
      exact J.neg_mem (J.smul_mem _ (m2 w hw)))
  have cy' : ∀ v ∈ J, ⁅y', v⁆ ∈ J := clos y' (by
    rintro v ⟨w, hw, hv | hv | hv⟩ <;> rw [hv]
    · rw [(Vf w hw).2.2.2.1]; exact J.smul_mem _ (m1 w hw)
    · rw [leibniz_lie y' y w, R.y'y, zero_lie, zero_add, (Vf w hw).2.2.2.1, lie_smul]
      exact J.smul_mem _ (m2 w hw)
    · rw [leibniz_lie y' y ⁅y, w⁆, R.y'y, zero_lie, zero_add, leibniz_lie y' y w, R.y'y,
        zero_lie, zero_add, (Vf w hw).2.2.2.1, lie_smul, lie_smul, (Vf w hw).2.2.2.2.2.2.1,
        smul_zero]
      exact J.zero_mem)
  have cx' : ∀ v ∈ J, ⁅x', v⁆ ∈ J := clos x' (by
    rintro v ⟨w, hw, hv | hv | hv⟩ <;> rw [hv]
    · rw [(Vf w hw).2.1]; exact J.zero_mem
    · rw [leibniz_lie x' y w, (Vf w hw).2.1, lie_zero, add_zero, (Vf w hw).2.2.2.2.1]
      exact J.smul_mem _ (m0 w hw)
    · rw [leibniz_lie x' y ⁅y, w⁆, (Vf w hw).2.2.2.2.2.1, zero_add, leibniz_lie x' y w,
        (Vf w hw).2.1, lie_zero, add_zero, (Vf w hw).2.2.2.2.1, lie_smul]
      exact J.smul_mem _ (m1 w hw))
  -- `J` is an ideal
  let N : LieSubalgebra ℂ g :=
    { carrier := {u | ∀ v ∈ J, ⁅u, v⁆ ∈ J}
      add_mem' := by
        intro a b ha hb v hv; rw [add_lie]; exact J.add_mem (ha v hv) (hb v hv)
      zero_mem' := by intro v _; simp
      smul_mem' := by
        intro r a ha v hv; rw [smul_lie]; exact J.smul_mem r (ha v hv)
      lie_mem' := by
        intro a b ha hb v hv
        rw [lie_lie]; exact J.sub_mem (ha _ (hb v hv)) (hb _ (ha v hv)) }
  have hN : LieSubalgebra.lieSpan ℂ g {x, y, x', y', h} ≤ N := by
    rw [LieSubalgebra.lieSpan_le]
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact cx
    · exact cy
    · exact cx'
    · exact cy'
    · exact ch
  rw [hgen] at hN
  let I : LieIdeal ℂ g :=
    { toSubmodule := J
      lie_mem := fun {u v} hv => hN (LieSubalgebra.mem_top u) v hv }
  have w0V : (w0 : g) ∈ V := ⟨w0.2, e0⟩
  have hItop : ∀ v : g, v ∈ J := by
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with hI | hI
    · exfalso
      have : (w0 : g) ∈ I := m0 _ w0V
      rw [hI, LieSubmodule.mem_bot] at this
      exact w0ne this
    · intro v
      have : v ∈ I := by rw [hI]; exact LieSubmodule.mem_top v
      exact this
  -- `⁅x, y'⁆ - c • h` is central
  have hz : ∀ v ∈ J, ⁅⁅x, y'⁆ - c • h, v⁆ = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, hw, hv⟩ := hv
      have hay : ⁅⁅x, y'⁆, y⁆ = (-(2:ℂ)) • y' := by
        rw [lie_lie, R.y'y, lie_zero, zero_sub, R.xy, ← lie_skew, R.hy', neg_neg, neg_smul]
      have hayw : ⁅⁅x, y'⁆, ⁅y, w⁆⁆ = 0 := by
        rw [leibniz_lie ⁅x, y'⁆ y w, hay, (Vf w hw).2.2.2.2.2.2.2, smul_lie, (Vf w hw).2.2.2.1,
          lie_smul]
        module
      rcases hv with hv | hv | hv <;> rw [hv]
      · rw [sub_lie, (Vf w hw).2.2.2.2.2.2.2, smul_lie, (Vf w hw).2.2.1]
        module
      · rw [sub_lie, smul_lie, hyh w hw, smul_zero, sub_zero, hayw]
      · rw [sub_lie, leibniz_lie ⁅x, y'⁆ y ⁅y, w⁆, hay, hayw, lie_zero, add_zero, smul_lie,
          smul_lie, leibniz_lie y' y w, R.y'y, zero_lie, zero_add, (Vf w hw).2.2.2.1, lie_smul,
          leibniz_lie h y ⁅y, w⁆, R.hy, hyh w hw, lie_zero, add_zero]
        simp only [neg_lie, smul_lie]
        module
    | zero => simp
    | add a b _ _ ha hb => rw [lie_add, ha, hb, add_zero]
    | smul r a _ ha => rw [lie_smul, ha, smul_zero]
  have hcen : ⁅x, y'⁆ - c • h ∈ LieAlgebra.center ℂ g := by
    rw [LieAlgebra.center, LieModule.mem_maxTrivSubmodule]
    intro u
    rw [← lie_skew, hz u (hItop u), neg_zero]
  rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot, sub_eq_zero] at hcen
  exact ⟨c, hcne, hcen⟩

end U

lemma brk (a1 a2 a0 b1 b2 b0 : ℂ) :
    ⁅a1 • x + a2 • y + a0 • h, b1 • x + b2 • y + b0 • h⁆ =
      (2 * a0 * b1 - 2 * a1 * b0) • x + (2 * a2 * b0 - 2 * a0 * b2) • y + (a1 * b2 - a2 * b1) • h := by
  have xh : ⁅x, h⁆ = -((2:ℂ) • x) := by rw [← lie_skew, R.hx]
  simp only [lie_add, add_lie, lie_smul, smul_lie, lie_self, R.xy, R.yx, R.hx, R.hy, xh, R.yh]
  module

lemma indep (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hh : h ≠ 0) (a1 a2 a0 : ℂ)
    (e : a1 • x + a2 • y + a0 • h = 0) : a1 = 0 ∧ a2 = 0 ∧ a0 = 0 := by
  have e1 : ⁅h, a1 • x + a2 • y + a0 • h⁆ = 0 := by rw [e, lie_zero]
  simp only [lie_add, lie_smul, R.hx, R.hy, lie_self, smul_zero, add_zero] at e1
  have e2 : ⁅h, a1 • (2:ℂ) • x + a2 • -((2:ℂ) • y)⁆ = 0 := by rw [e1, lie_zero]
  simp only [lie_add, lie_smul, lie_neg, R.hx, R.hy] at e2
  have h1 : ((8:ℂ) * a1) • x = 0 := by
    linear_combination (norm := module) (2:ℂ) • e1 + e2
  have ha1 : a1 = 0 := by
    rcases smul_eq_zero.mp h1 with h | h
    · simpa using h
    · exact absurd h hx0
  subst ha1
  have h2 : ((4:ℂ) * a2) • y = 0 := by
    linear_combination (norm := module) e2
  have ha2 : a2 = 0 := by
    rcases smul_eq_zero.mp h2 with h | h
    · simpa using h
    · exact absurd h hy0
  subst ha2
  simp only [zero_smul, zero_add] at e
  refine ⟨rfl, rfl, ?_⟩
  rcases smul_eq_zero.mp e with h | h
  · exact h
  · exact absurd h hh

end rels

lemma sl_tr (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : A.val 1 1 = -A.val 0 0 := by
  have : Matrix.trace A.val = 0 := A.2
  rw [Matrix.trace_fin_two] at this
  linear_combination this

theorem final {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSimple ℂ g] (x y x' y' h : g) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hh : h ≠ 0)
    (hgen : LieSubalgebra.lieSpan ℂ g {x, y, x', y', h} = ⊤) (R : Rel x y x' y' h) :
    Nonempty (g ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) ∧
      ∃ c : ℂ, x = c • x' ∧ y' = c • y := by
  obtain ⟨c, hc, hac⟩ := key R hh hgen hx0
  have e1 : ⁅⁅x, y'⁆, x'⁆ = (2:ℂ) • x := by
    rw [lie_lie, R.y'x', R.xx', lie_zero, sub_zero, lie_neg, ← lie_skew, R.hx, neg_neg]
  rw [hac, smul_lie, R.hx', smul_comm] at e1
  have hxc : x = c • x' := (smul_right_injective g (two_ne_zero : (2:ℂ) ≠ 0) e1).symm
  have e2 : ⁅⁅x, y'⁆, y⁆ = (-(2:ℂ)) • y' := by
    rw [lie_lie, R.y'y, lie_zero, zero_sub, R.xy, ← lie_skew, R.hy', neg_neg, neg_smul]
  rw [hac, smul_lie, R.hy, smul_neg, neg_smul, neg_inj, smul_comm] at e2
  have hyc : y' = c • y := (smul_right_injective g (two_ne_zero : (2:ℂ) ≠ 0) e2).symm
  refine ⟨?_, c, hxc, hyc⟩
  let φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ g :=
    { toFun := fun A => (A.val 0 1) • x + (A.val 1 0) • y + (A.val 0 0) • h
      map_add' := by
        intro A B
        simp only [show (A + B).val = A.val + B.val from rfl, Matrix.add_apply, add_smul]
        abel
      map_smul' := by
        intro r A
        simp only [show (r • A).val = r • A.val from rfl, Matrix.smul_apply, smul_eq_mul,
          mul_smul, RingHom.id_apply, smul_add]
      map_lie' := by
        intro A B
        have hA : A.val 1 1 = -A.val 0 0 := by
          exact sl_tr A
        have hB : B.val 1 1 = -B.val 0 0 := by
          exact sl_tr B
        change (⁅A, B⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).val 0 1 • x +
            (⁅A, B⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).val 1 0 • y +
            (⁅A, B⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).val 0 0 • h =
          ⁅A.val 0 1 • x + A.val 1 0 • y + A.val 0 0 • h,
            B.val 0 1 • x + B.val 1 0 • y + B.val 0 0 • h⁆
        rw [brk R, show (⁅A, B⁆ : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ).val =
          A.val * B.val - B.val * A.val from rfl]
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
        module }
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro A hA0
    obtain ⟨a1, a2, a0⟩ := indep R hx0 hy0 hh _ _ _ hA0
    have hA : A.val 1 1 = -A.val 0 0 := by
      exact sl_tr A
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a1, a2, a0, hA]
  have surj : Function.Surjective φ := by
    have hr : LieSubalgebra.lieSpan ℂ g {x, y, x', y', h} ≤ φ.range := by
      rw [LieSubalgebra.lieSpan_le]
      have hφ : ∀ A, φ A = (A.val 0 1) • x + (A.val 1 0) • y + (A.val 0 0) • h := fun A => rfl
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rw [SetLike.mem_coe, LieHom.mem_range]
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact ⟨LieAlgebra.SpecialLinear.single 0 1 (by decide) 1, by rw [hφ]; simp⟩
      · exact ⟨LieAlgebra.SpecialLinear.single 1 0 (by decide) 1, by rw [hφ]; simp⟩
      · refine ⟨LieAlgebra.SpecialLinear.single 0 1 (by decide) c⁻¹, ?_⟩
        rw [hφ, hxc]; simp [smul_smul, inv_mul_cancel₀ hc]
      · exact ⟨LieAlgebra.SpecialLinear.single 1 0 (by decide) c, by rw [hφ, hyc]; simp⟩
      · exact ⟨LieAlgebra.SpecialLinear.singleSubSingle 0 1 1, by rw [hφ]; simp⟩
    rw [hgen] at hr
    intro v
    exact (LieHom.mem_range φ v).mp (hr (LieSubalgebra.mem_top v))
  exact ⟨(LieEquiv.ofBijective φ ⟨inj, surj⟩).symm⟩

end OMA.P_mo_384949

theorem OMA.solution : type_of% @OMA.S_mo_384949.main := by
  intro g _ _ _ _ x y x' y' h hx0 hy0 _ _ hh0 hgen hxy hhx hhy hx'y' hhx' hhy' hxx' hyy'
  exact OMA.P_mo_384949.final x y x' y' h hx0 hy0 hh0 hgen
    ⟨hxy, hhx, hhy, hx'y', hhx', hhy', hxx', hyy'⟩
