import OMAStatements.S_mo_378115
import Mathlib

/-!
Proof for mo-378115 (the statement is a negation, so this is `OMA.solution`).
Counterexample: `V = ℝ²`, `Q = x² + y²` (`CliffordAlgebraQuaternion.Q 1 1`), and the split central
extension `E = ℤˣ × O(Q)` (`inl = MonoidHom.inl`, `rightHom = MonoidHom.snd`).
Suppose `j : E →* Cl(q)` is as asked, with `q = Q` or `q = -Q = CliffordAlgebraQuaternion.Q (-1) (-1)`.
For `a = (1, -id)` we have `a² = 1`, so `x = j a` satisfies `x² = 1`, and the twisted conjugation
condition reads `ι(-v) x = x̂ ι(v)`. In the quaternion picture `Cl(Q c c) ≅ ℍ[ℝ,c,0,c]`
(`c² = 1`), the grading automorphism satisfies `T(ŷ) k = k T(y)`; evaluating the condition at
`v = (1, 0)` and `(0, 1)` kills the `1`, `i`, `j` components of `T x`, so `T x = e k` and
`1 = T(x)² = -c² e² = -e²`, impossible.
-/

open OMA.S_mo_378115 CliffordAlgebraQuaternion CliffordAlgebra

namespace OMA.P_mo_378115

abbrev V := ℝ × ℝ

/-- `x² + y²`. -/
noncomputable abbrev Q0 : QuadraticForm ℝ V := CliffordAlgebraQuaternion.Q (1 : ℝ) 1

lemma Q0_posDef : Q0.PosDef := by
  intro v hv
  rcases v with ⟨a, b⟩
  simp only [Q0, Q_apply, one_mul]
  have : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (Prod.ext h.1 h.2)
  rcases this with h | h
  · have := mul_self_pos.2 h; nlinarith [mul_self_nonneg b]
  · have := mul_self_pos.2 h; nlinarith [mul_self_nonneg a]

lemma neg_Q0 : -Q0 = CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1) := by
  ext v
  simp [Q0, Q_apply]
  ring

/-- `-id` in the orthogonal group. -/
noncomputable def negO : orthogonal Q0 := ⟨LinearEquiv.neg ℝ, fun v => by simp⟩

/-- The trivial (split) central extension `ℤˣ × O(Q0)`. -/
noncomputable def S : GroupExtension ℤˣ (ℤˣ × orthogonal Q0) (orthogonal Q0) where
  inl := MonoidHom.inl _ _
  rightHom := MonoidHom.snd _ _
  inl_injective := fun a b h => (Prod.ext_iff.1 h).1
  range_inl_eq_ker_rightHom := by
    ext ⟨u, g⟩
    simp only [MonoidHom.mem_range, MonoidHom.inl_apply, MonoidHom.mem_ker, MonoidHom.coe_snd]
    constructor
    · rintro ⟨x, hx⟩; rw [Prod.ext_iff] at hx; exact hx.2.symm
    · intro hg; exact ⟨u, by rw [hg]⟩
  rightHom_surjective := fun g => ⟨(1, g), rfl⟩

lemma S_central : S.inl.range ≤ Subgroup.center (ℤˣ × orthogonal Q0) := by
  rintro _ ⟨u, rfl⟩
  rw [Subgroup.mem_center_iff]
  intro g
  refine Prod.ext (mul_comm _ _) ?_
  change g.2 * 1 = 1 * g.2
  rw [mul_one, one_mul]

/-- The key computation: no element of the Clifford algebra of `c x² + c y²` (`c² = 1`) of square
`1` acts on vectors by twisted conjugation as `-id`. -/
lemma key (q : QuadraticForm ℝ V) (c : ℝ) (hqc : q = CliffordAlgebraQuaternion.Q c c)
    (hc : c * c = 1) (x : CliffordAlgebra q) (hx : x * x = 1)
    (h : ∀ v : V, ι q (-v) * x = involute x * ι q v) : False := by
  subst hqc
  set kq : QuaternionAlgebra ℝ c 0 c := ⟨0, 0, 0, 1⟩ with hkq
  have hT : ∀ y : CliffordAlgebra (CliffordAlgebraQuaternion.Q c c),
      toQuaternion (involute y) * kq = kq * toQuaternion y := by
    intro y
    induction y using CliffordAlgebra.induction with
    | algebraMap r =>
        rw [AlgHom.commutes, AlgHom.commutes]
        exact (Algebra.commutes r kq)
    | ι v =>
        rw [involute_ι, map_neg, toQuaternion_ι]
        ext <;> simp [hkq] <;> ring
    | mul a b ha hb =>
        rw [map_mul, map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc, map_mul]
    | add a b ha hb =>
        rw [map_add, map_add, add_mul, ha, hb, map_add, mul_add]
  have hX2 := congrArg toQuaternion hx
  rw [map_mul, map_one] at hX2
  have h1 := congrArg toQuaternion (h (1, 0))
  have h2 := congrArg toQuaternion (h (0, 1))
  rw [map_mul, map_mul, toQuaternion_ι, toQuaternion_ι] at h1 h2
  have h0 := hT x
  set X := toQuaternion x
  set Z := toQuaternion (involute x)
  rw [QuaternionAlgebra.ext_iff] at hX2 h1 h2 h0
  simp [hkq] at hX2 h1 h2 h0
  obtain ⟨hr, -, -, -⟩ := hX2
  obtain ⟨-, h1re, -, h1J⟩ := h1
  obtain ⟨-, -, -, h2I⟩ := h2
  obtain ⟨-, h0J, h0I, h0re⟩ := h0
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have hJ : X.imJ = 0 := by
    have : c * X.imJ = 0 := by rw [h1J] at h0J ⊢; linarith
    exact (mul_eq_zero.1 this).resolve_left hc0
  have hI : X.imI = 0 := by
    have : c * X.imI = 0 := by rw [h2I] at h0I ⊢; linarith
    exact (mul_eq_zero.1 this).resolve_left hc0
  have hre : X.re = 0 := by linarith
  rw [hJ, hI, hre, hc] at hr
  nlinarith [sq_nonneg X.imK]

end OMA.P_mo_378115

open OMA.P_mo_378115 in
theorem OMA.solution : type_of% @OMA.S_mo_378115.main := by
  intro h
  obtain ⟨q, hq, j, -, -, -, hcond⟩ := h V Q0 (Or.inl Q0_posDef) _ S S_central
  set a : ℤˣ × orthogonal Q0 := (1, negO)
  have ha : a * a = 1 := by
    refine Prod.ext (by simp [a]) (Subtype.ext (LinearEquiv.ext fun v => ?_))
    change (LinearEquiv.neg ℝ) ((LinearEquiv.neg ℝ) v) = v
    simp
  have hx : j a * j a = 1 := by rw [← map_mul, ha, map_one]
  have hv : ∀ v : V, CliffordAlgebra.ι q (-v) * j a = CliffordAlgebra.involute (j a) * CliffordAlgebra.ι q v := by
    intro v
    have := hcond a v
    simpa [S, a, negO] using this
  rcases hq with rfl | rfl
  · exact key Q0 1 rfl (by norm_num) (j a) hx hv
  · exact key (-Q0) (-1) neg_Q0 (by norm_num) (j a) hx hv
