import OMAStatements.S_mo_159308

/-!
Disproof of MathOverflow 159308 (both versions).

Counterexample (after Ashot Minasyan's comment on the question: for `θ = id` the centralizer of
`h ∈ H` contains `C_G(h) × ⟨t⟩`). `G = Aff` is the group of affine maps `x ↦ 2^n x + b` of `ℚ`
(`n : ℤ`, `b : ℚ`), `H` is the subgroup of scalings `x ↦ 2^n x` (`b = 0`) and `θ : H → G` is the
inclusion. `H` is proper and malnormal: for `g = (s, b)` with `b ≠ 0`, conjugating the scaling
`(m, 0)` gives `(m, (1 - 2^m) b)`, a scaling only for `m = 0`. In `Γ` the stable letter `t`
commutes with `a = of (x ↦ 2x)`, and two homomorphisms `Γ → ℤ` (the `G`-exponent `n` and the
`t`-exponent sum) send `a ↦ (1, 0)` and `t ↦ (0, 1)`. Hence the centralizer of `a` has no cyclic
subgroup of finite index (positive powers of `a` and of `t` would both lie in it) and is in no
conjugate of `G` (every conjugate of `G` has `t`-exponent sum `0`).
-/

namespace OMA.P_mo_159308

open OMA.S_mo_159308

/-- The affine map `x ↦ 2 ^ n * x + b` of `ℚ`. -/
structure Aff where
  n : ℤ
  b : ℚ

theorem Aff.ext' {x y : Aff} (h1 : x.n = y.n) (h2 : x.b = y.b) : x = y := by
  cases x
  cases y
  simp only at h1 h2
  subst h1
  subst h2
  rfl

instance : Group Aff where
  mul g h := ⟨g.n + h.n, g.b + 2 ^ g.n * h.b⟩
  one := ⟨0, 0⟩
  inv g := ⟨-g.n, -(2 ^ (-g.n) * g.b)⟩
  mul_assoc x y z := by
    apply Aff.ext'
    · show x.n + y.n + z.n = x.n + (y.n + z.n)
      ring
    · show x.b + 2 ^ x.n * y.b + 2 ^ (x.n + y.n) * z.b = x.b + 2 ^ x.n * (y.b + 2 ^ y.n * z.b)
      rw [zpow_add₀ (two_ne_zero)]
      ring
  one_mul x := by
    apply Aff.ext'
    · show 0 + x.n = x.n
      ring
    · show (0 : ℚ) + 2 ^ (0 : ℤ) * x.b = x.b
      simp
  mul_one x := by
    apply Aff.ext'
    · show x.n + 0 = x.n
      ring
    · show x.b + 2 ^ x.n * (0 : ℚ) = x.b
      simp
  inv_mul_cancel x := by
    apply Aff.ext'
    · show -x.n + x.n = 0
      ring
    · show -(2 ^ (-x.n) * x.b) + 2 ^ (-x.n) * x.b = (0 : ℚ)
      ring

@[simp] theorem mul_n (g h : Aff) : (g * h).n = g.n + h.n := rfl
@[simp] theorem mul_b (g h : Aff) : (g * h).b = g.b + 2 ^ g.n * h.b := rfl
@[simp] theorem one_n : (1 : Aff).n = 0 := rfl
@[simp] theorem one_b : (1 : Aff).b = 0 := rfl
@[simp] theorem inv_n (g : Aff) : (g⁻¹).n = -g.n := rfl
@[simp] theorem inv_b (g : Aff) : (g⁻¹).b = -(2 ^ (-g.n) * g.b) := rfl

instance : Countable Aff := by
  have hinj : Function.Injective (fun g : Aff => (g.n, g.b)) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    exact Aff.ext' hxy.1 hxy.2
  exact hinj.countable

/-- The scalings `x ↦ 2 ^ n * x`. -/
def Hs : Subgroup Aff where
  carrier := {g | g.b = 0}
  one_mem' := rfl
  mul_mem' := by
    intro x y hx hy
    change x.b = 0 at hx
    change y.b = 0 at hy
    change (x * y).b = 0
    simp [hx, hy]
  inv_mem' := by
    intro x hx
    change x.b = 0 at hx
    change (x⁻¹).b = 0
    simp [hx]

theorem mem_Hs (g : Aff) : g ∈ Hs ↔ g.b = 0 := Iff.rfl

theorem Hs_ne_top : Hs ≠ ⊤ := by
  intro h
  have : (⟨0, 1⟩ : Aff) ∈ Hs := by rw [h]; exact Subgroup.mem_top _
  rw [mem_Hs] at this
  exact one_ne_zero this

theorem two_zpow_eq_one {m : ℤ} (h : (2 : ℚ) ^ m = 1) : m = 0 :=
  (zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h

theorem Hs_malnormal : IsMalnormal Hs := by
  intro g hg k hk hgk
  rw [mem_Hs] at hg hk hgk
  have key : (g * k * g⁻¹).b = (1 - 2 ^ k.n) * g.b := by
    simp only [mul_b, mul_n, inv_b, hk]
    rw [zpow_add₀ (two_ne_zero), zpow_neg]
    field_simp
    ring
  rw [key] at hgk
  have h1 : (1 : ℚ) - 2 ^ k.n = 0 := by
    rcases mul_eq_zero.1 hgk with h | h
    · exact h
    · exact absurd h hg
  have h2 : k.n = 0 := two_zpow_eq_one (by linarith)
  exact Aff.ext' h2 hk

theorem range_subtype_Hs : Hs.subtype.range = Hs := Subgroup.range_subtype Hs

/-- The HNN extension `⟨Aff, t | t h t⁻¹ = h (h ∈ Hs)⟩`. -/
abbrev Gam : Type :=
  HNNExtension Aff Hs Hs.subtype.range (MonoidHom.ofInjective Hs.subtype_injective)

/-- The doubling map `x ↦ 2 x`, an element of `Hs`. -/
def a0 : Hs := ⟨⟨1, 0⟩, rfl⟩

/-- Its image in the HNN extension. -/
noncomputable def a : Gam := HNNExtension.of (a0 : Aff)

theorem t_comm : (HNNExtension.t : Gam) * a = a * HNNExtension.t := by
  have h := HNNExtension.t_mul_of (φ := MonoidHom.ofInjective Hs.subtype_injective) a0
  rw [MonoidHom.ofInjective_apply] at h
  exact h

/-- The `G`-exponent: `Aff → ℤ`, `(n, b) ↦ n`. -/
def expG : Aff →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd g.n
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The homomorphism `Γ → ℤ` extending `expG` and killing `t`. -/
noncomputable def psi1 : Gam →* Multiplicative ℤ :=
  HNNExtension.lift expG 1 (by
    intro x
    rw [MonoidHom.ofInjective_apply]
    simp)

/-- The `t`-exponent sum `Γ → ℤ`. -/
noncomputable def psi2 : Gam →* Multiplicative ℤ :=
  HNNExtension.lift 1 (Multiplicative.ofAdd 1) (by
    intro x
    simp)

theorem psi1_a : psi1 a = Multiplicative.ofAdd 1 := by
  simp [psi1, a, a0, expG]

theorem psi2_a : psi2 a = 1 := by
  simp [psi2, a]

theorem psi2_t : psi2 (HNNExtension.t : Gam) = Multiplicative.ofAdd 1 := by
  simp [psi2]

theorem psi2_of (y : Aff) : psi2 (HNNExtension.of y : Gam) = 1 := by
  simp [psi2]

theorem a_ne_one : a ≠ 1 := by
  intro h
  have := psi1_a
  rw [h, map_one] at this
  exact absurd this.symm (by decide)

/-- The centralizer of `a`. -/
noncomputable abbrev C : Subgroup Gam := Subgroup.centralizer {a}

theorem a_mem : a ∈ C := Subgroup.mem_centralizer_singleton_iff.2 rfl

theorem t_mem : (HNNExtension.t : Gam) ∈ C :=
  Subgroup.mem_centralizer_singleton_iff.2 t_comm

theorem not_conj :
    ¬ ∃ g : Gam, ∀ x ∈ C, ∃ y : Aff, x = g * HNNExtension.of y * g⁻¹ := by
  rintro ⟨g, hg⟩
  obtain ⟨y, hy⟩ := hg _ t_mem
  have h := congrArg psi2 hy
  rw [psi2_t, map_mul, map_mul, map_inv, psi2_of, mul_one, mul_inv_cancel] at h
  exact absurd h (by decide)

theorem toAdd_zpow' (x : Multiplicative ℤ) (k : ℤ) :
    Multiplicative.toAdd (x ^ k) = k * Multiplicative.toAdd x := by
  rw [toAdd_zpow, smul_eq_mul]

theorem not_vc : ¬ IsVirtuallyCyclic C := by
  rintro ⟨N, hcyc, hfin⟩
  have hidx : N.index ≠ 0 := hfin.index_ne_zero
  obtain ⟨n, hn, -, hnN⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hidx ⟨a, a_mem⟩
  obtain ⟨m, hm, -, hmN⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hidx ⟨_, t_mem⟩
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨_, hnN⟩)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨_, hmN⟩)
  -- push the two equations down to `Γ`
  have hi' : ((g : C) : Gam) ^ i = a ^ n := by
    have := congrArg (fun z : N => ((z : C) : Gam)) hi
    simpa using this
  have hj' : ((g : C) : Gam) ^ j = (HNNExtension.t : Gam) ^ m := by
    have := congrArg (fun z : N => ((z : C) : Gam)) hj
    simpa using this
  set G0 : Gam := ((g : C) : Gam)
  -- apply the two exponent maps
  have e1 := congrArg (fun z => Multiplicative.toAdd (psi1 z)) hi'
  have e2 := congrArg (fun z => Multiplicative.toAdd (psi2 z)) hi'
  have e3 := congrArg (fun z => Multiplicative.toAdd (psi2 z)) hj'
  simp only [map_zpow, map_pow, psi1_a, psi2_a, psi2_t, toAdd_zpow', toAdd_pow, one_pow,
    toAdd_one, toAdd_ofAdd, nsmul_eq_mul, mul_one] at e1 e2 e3
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at e1
    exact hn0 (by exact_mod_cast e1.symm)
  have hq : Multiplicative.toAdd (psi2 G0) = 0 := by
    rcases mul_eq_zero.1 e2 with h | h
    · exact absurd h hi0
    · exact h
  rw [hq, mul_zero] at e3
  exact hm0 (by exact_mod_cast e3.symm)

theorem ic_vc {K : Type} [Group K] (h : IsInfiniteCyclic K) : IsVirtuallyCyclic K := by
  obtain ⟨hc, -⟩ := h
  exact ⟨⊤, inferInstance, ⟨by rw [Subgroup.index_top]; exact one_ne_zero⟩⟩

theorem key (P : (K : Type) → [Group K] → Prop)
    (hP : ∀ (K : Type) [Group K], P K → IsVirtuallyCyclic K) :
    ¬ MalnormalInBaseSuffices P := by
  intro h
  have hrange : Hs.subtype.range ≠ ⊤ := by rw [range_subtype_Hs]; exact Hs_ne_top
  have hmal' : IsMalnormal Hs.subtype.range := by rw [range_subtype_Hs]; exact Hs_malnormal
  rcases h Aff Hs Hs.subtype Hs.subtype_injective Hs_ne_top hrange Hs_malnormal hmal' a
      a_ne_one with h1 | h1
  · exact not_vc (hP _ h1)
  · exact not_conj h1

end OMA.P_mo_159308

open OMA.P_mo_159308 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159308.main) := by
  rintro (h | h)
  · exact key _ (fun _ _ hK => ic_vc hK) h
  · exact key _ (fun _ _ hK => hK) h
