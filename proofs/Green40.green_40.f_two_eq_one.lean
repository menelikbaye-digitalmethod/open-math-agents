import FormalConjectures.GreensOpenProblems.«40»

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the “License”);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an “AS IS” BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/-!
# Radius-two linear covering density

This proof follows the quadratic construction of Jensen Kohlmeyer and Liam Kruer.
This revision of Maxence Faldor's Lean formalization uses bundled bilinear maps.
[Upstream formalization](https://github.com/maxencefaldor/formal-conjectures/blob/08c3499c134bc446ba4b855a5e4f0cb197e79454/Solution.lean)
-/

open Filter Fintype LinearMap Topology
open LinearMap (BilinMap)
open scoped ENNReal Pointwise

namespace Green40

private lemma binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma add_eq_zero₂ {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {x y : M} : x + y = 0 ↔ x = y := by
  rw [← ZModModule.sub_eq_add, sub_eq_zero]

private def binaryLinear {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup N] [Module (ZMod 2) N] (f : M → N)
    (h : ∀ x y, f (x + y) = f x + f y) : M →ₗ[ZMod 2] N :=
  (AddMonoidHom.mk' f h).toZModLinearMap 2

section Bilinear

variable {A K H : Type} [AddCommGroup A] [AddCommGroup K] [AddCommGroup H]
  [Module (ZMod 2) A] [Module (ZMod 2) K] [Module (ZMod 2) H]

-- The diagonal of B gives a quadratic map with this polarization.
private def symm (B : BilinMap (ZMod 2) (A × K) H) (u v : A × K) : H :=
  B u v + B v u

private structure Good (B : BilinMap (ZMod 2) (A × K) H) : Prop where
  zero : ∀ z w, B (0, z) (0, w) = 0
  ker : ∀ {u v}, u.1 ≠ 0 → symm B u v = 0 → v = 0 ∨ v = u

private lemma Good.congr {A' K' H' : Type} [AddCommGroup A'] [AddCommGroup K']
    [AddCommGroup H'] [Module (ZMod 2) A'] [Module (ZMod 2) K'] [Module (ZMod 2) H']
    {B : BilinMap (ZMod 2) (A × K) H} (g : Good B)
    (eA : A' ≃ₗ[ZMod 2] A) (eK : K' ≃ₗ[ZMod 2] K) (eH : H ≃ₗ[ZMod 2] H') :
    Good ((B.compl₁₂ (eA.prodCongr eK).toLinearMap (eA.prodCongr eK).toLinearMap).compr₂
      eH.toLinearMap) := by
  let e := eA.prodCongr eK
  refine ⟨fun z w => ?_, fun {u v} hu hv => ?_⟩
  · simp [compr₂_apply, compl₁₂_apply, g.zero]
  · have hv' : symm B (e u) (e v) = 0 := by
      apply eH.map_eq_zero_iff.mp
      simpa [e, symm, compr₂_apply, compl₁₂_apply, map_add] using hv
    have hu' : (e u).1 ≠ 0 := fun h => hu (eA.map_eq_zero_iff.mp h)
    rcases g.ker hu' hv' with h | h
    · exact Or.inl (e.map_eq_zero_iff.mp h)
    · exact Or.inr (e.injective h)

end Bilinear

section Interpolation

variable {F : Type} [Field F] [Algebra (ZMod 2) F] [Fintype F] {m : ℕ}

private abbrev Fibers (F : Type) (m : ℕ) := F → Fin m → F

private def D : Fibers F m →ₗ[F] Fibers F m where
  toFun u s := s • u s + ∑ j, u j
  map_add' u v := by
    ext s : 1
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    abel
  map_smul' a u := by
    ext s : 1
    simp only [Pi.smul_apply, RingHom.id_apply, smul_add, Finset.smul_sum, smul_comm s a]

private def I : 𝔽₂ m →ₗ[ZMod 2] Fibers F m :=
  LinearMap.pi fun _ => LinearMap.pi fun i =>
    (Algebra.linearMap (ZMod 2) F).comp (LinearMap.proj i)

variable [DecidableEq F]

private def P (φ : F →ₗ[ZMod 2] ZMod 2) : Fibers F m →ₗ[ZMod 2] 𝔽₂ m :=
  binaryLinear (fun u j => φ (∑ s ∈ Finset.univ.erase 0, u s j)) (by
    intro u v
    ext j
    simp [Finset.sum_add_distrib])

-- The interpolation equation forces support on a single fiber.
private lemma interpolate {ρ : F} {u : Fibers F m} {h : 𝔽₂ m}
    (e : D u + ρ • u = I h) : u = Pi.single ρ (I h ρ) := by
  have he (s : F) : (s + ρ) • u s + ∑ j, u j = I h ρ := by
    have hs := congrFun e s
    change s • u s + (∑ j, u j) + ρ • u s = I h ρ at hs
    simpa [add_smul, add_right_comm] using hs
  have hs : ∑ j, u j = I h ρ := by simpa [ZModModule.add_self] using he ρ
  have hz (s : F) (ne : s ≠ ρ) : u s = 0 := by
    have h0 : (s + ρ) • u s = 0 := by simpa [hs] using he s
    exact (smul_eq_zero.mp h0).resolve_left (add_eq_zero₂.not.mpr ne)
  funext s
  by_cases hsr : s = ρ
  · subst s
    rw [Finset.sum_eq_single ρ (fun j _ hj => hz j hj) (by simp)] at hs
    simpa using hs
  · rw [Pi.single_eq_of_ne hsr, hz s hsr]

private lemma P_single (φ : F →ₗ[ZMod 2] ZMod 2) (hφ : φ 1 = 1)
    (ρ : F) (h : 𝔽₂ m) : P φ (Pi.single ρ (I h ρ)) = if ρ = 0 then 0 else h := by
  ext j
  change φ (∑ s ∈ Finset.univ.erase 0, (Pi.single ρ (I h ρ) : Fibers F m) s j) = _
  have hsingle (s : F) :
      (Pi.single ρ (I h ρ) : Fibers F m) s j = if s = ρ then I h ρ j else 0 := by
    by_cases hs : s = ρ
    · subst s
      simp
    · simp [hs]
  simp only [hsingle, Finset.sum_ite_eq', Finset.mem_erase, Finset.mem_univ, and_true]
  by_cases hρ : ρ = 0
  · simp [hρ]
  · have hI : I h ρ j = h j • (1 : F) := Algebra.algebraMap_eq_smul_one _
    simp [hρ, hI, hφ]

end Interpolation

section Doubling

variable {F K : Type} [Field F] [Algebra (ZMod 2) F] [Fintype F] [DecidableEq F]
  [AddCommGroup K] [Module (ZMod 2) K] {m : ℕ}

private def liftFun (φ : F →ₗ[ZMod 2] ZMod 2) (B : BilinMap (ZMod 2) (F × K) (𝔽₂ m))
    (p v : (F × F) × (K × Fibers F m)) : F × 𝔽₂ m × Fibers F m :=
  let a := p.1.1
  let b := p.1.2
  let z := p.2.1
  let x := v.1.1
  let y := v.1.2
  let w := v.2.1
  let u := v.2.2
  (a * y, B (a, z) (x, w) + B (b, z) (y, w) + P φ (a • u),
    a • D u + b • u + I (B (a, z) (x, w)))

private def liftB (φ : F →ₗ[ZMod 2] ZMod 2) (B : BilinMap (ZMod 2) (F × K) (𝔽₂ m)) :
    BilinMap (ZMod 2) ((F × F) × (K × Fibers F m)) (F × 𝔽₂ m × Fibers F m) := by
  refine mk₂ _ (liftFun φ B) ?_ ?_ ?_ ?_
  · intro p v w
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [liftFun, Prod.fst_add, Prod.snd_add, ← Prod.mk_add_mk,
        map_add, LinearMap.add_apply, add_mul, add_smul] <;> abel
  · intro c p v
    rcases binary c with rfl | rfl <;> simp [liftFun, Prod.mk_zero_zero]
  · intro p v w
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [liftFun, Prod.fst_add, Prod.snd_add, ← Prod.mk_add_mk,
        map_add, mul_add, smul_add] <;> abel
  · intro c p v
    rcases binary c with rfl | rfl <;> simp [liftFun, Prod.mk_zero_zero]

private lemma Good.lift {φ : F →ₗ[ZMod 2] ZMod 2} (hφ : φ 1 = 1)
    {B : BilinMap (ZMod 2) (F × K) (𝔽₂ m)} (g : Good B) : Good (liftB φ B) := by
  refine ⟨fun z w => ?_, ?_⟩
  · simp [liftB, liftFun, g.zero]
  rintro ⟨⟨a, b⟩, z, t⟩ ⟨⟨x, y⟩, w, u⟩ hab hv
  have h₁ : a * y + b * x = 0 := by
    simpa [symm, liftB, liftFun, mul_comm x b] using congrArg Prod.fst hv
  have h₂ : symm B (a, z) (x, w) + symm B (b, z) (y, w) + P φ (a • u + x • t) = 0 := by
    have hs := congrArg (fun p => p.2.1) hv
    simp only [symm, liftB, mk₂_apply, liftFun, Prod.snd_add, Prod.fst_add, Prod.snd_zero, Prod.fst_zero] at hs
    rw [← hs]
    simp only [symm, map_add]
    abel
  have h₃ : (a • D u + x • D t) + (b • u + y • t) + I (symm B (a, z) (x, w)) = 0 := by
    have hs := congrArg (fun p => p.2.2) hv
    simp only [symm, liftB, mk₂_apply, liftFun, Prod.snd_add, Prod.snd_zero] at hs
    rw [← hs]
    simp only [symm, map_add]
    abel
  -- The first coordinate relates y and x. Interpolation handles the case a ≠ 0.
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := by simpa [Prod.mk_eq_zero] using hab
    have hx : x = 0 := (mul_eq_zero.mp (by simpa using h₁ : b * x = 0)).resolve_left hb
    subst x
    have hk := g.ker (u := (b, z)) (v := (y, w)) hb (by simpa [symm, g.zero] using h₂)
    have he : b • u + y • t = 0 := by simpa [symm, g.zero] using h₃
    simp only [Prod.mk_eq_zero, Prod.mk.injEq] at hk
    rcases hk with ⟨hy, hw⟩ | ⟨hy, hw⟩ <;> subst y <;> subst w
    · have hu := (smul_eq_zero.mp (by simpa using he : b • u = 0)).resolve_left hb
      simp [hu]
    · have hu := add_eq_zero₂.mp
        ((smul_eq_zero.mp (by simpa only [smul_add] using he : b • (u + t) = 0)).resolve_left hb)
      simp [hu]
  · let ρ := b / a
    have hb : ρ * a = b := div_mul_cancel₀ b ha
    have hy : y = ρ * x := by
      apply mul_left_cancel₀ ha
      apply add_eq_zero₂.mp
      rwa [← mul_assoc, mul_comm a ρ, hb]
    have he : D (a • u + x • t) + ρ • (a • u + x • t) = I (symm B (a, z) (x, w)) :=
      add_eq_zero₂.mp (by
        simpa only [map_add, map_smul, RingHom.id_apply, smul_add, smul_smul, hb, ← hy]
          using h₃)
    have hp := congrArg (P φ) (interpolate he)
    rw [P_single _ hφ] at hp
    have hk : (x, w) = 0 ∨ (x, w) = (a, z) := by
      by_cases hρ : ρ = 0
      · have hb₀ : b = 0 := by rw [← hb, hρ, zero_mul]
        have hy₀ : y = 0 := by rw [hy, hρ, zero_mul]
        rw [hp, if_pos hρ, hb₀, hy₀] at h₂
        exact g.ker ha (by simpa [symm, g.zero] using h₂)
      · rw [hp, if_neg hρ, add_comm (symm B (a, z) (x, w)), add_assoc,
          ZModModule.add_self, add_zero] at h₂
        have hk := g.ker (u := (b, z)) (v := (y, w)) (hb ▸ mul_ne_zero hρ ha) h₂
        simpa [hy, ← hb, Prod.mk_eq_zero, hρ] using hk
    simp only [Prod.mk_eq_zero, Prod.mk.injEq] at hk
    rcases hk with ⟨hx, hw⟩ | ⟨hx, hw⟩ <;> subst x <;> subst w
    · have hu₀ : a • u = 0 := by
        simpa [symm, Prod.mk_zero_zero] using interpolate he
      have hu := (smul_eq_zero.mp hu₀).resolve_left ha
      simp [hy, hu]
    · have hu₀ : a • (u + t) = 0 := by
        simpa [symm, ZModModule.add_self, ← smul_add] using interpolate he
      have hu := add_eq_zero₂.mp ((smul_eq_zero.mp hu₀).resolve_left ha)
      simp [hy, hb, hu]

end Doubling

private abbrev CoverB (c k : ℕ) :=
  BilinMap (ZMod 2) (𝔽₂ c × 𝔽₂ k) (𝔽₂ (c + k - 1))

private lemma double {c k : ℕ} (hc : c ≠ 0) {B : CoverB c k} (g : Good B) :
    ∃ k', ∃ B' : CoverB (2 * c) k', Good B' := by
  classical
  let F := GaloisField 2 c
  let _ : Fintype F := Fintype.ofFinite F
  let m := c + k - 1
  let d := Module.finrank (ZMod 2) (Fibers F m)
  have hF : Module.finrank (ZMod 2) F = c := GaloisField.finrank 2 hc
  let eF : F ≃ₗ[ZMod 2] 𝔽₂ c := LinearEquiv.ofFinrankEq _ _
    (by rw [hF, Module.finrank_fin_fun])
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero : (1 : F) ≠ 0)
  have g' := g.congr eF (LinearEquiv.refl _ (𝔽₂ k)) (LinearEquiv.refl _ (𝔽₂ m))
  have g'' := g'.lift hφ
  let eA : 𝔽₂ (2 * c) ≃ₗ[ZMod 2] F × F := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun, Module.finrank_prod, hF]
    omega)
  let eK : 𝔽₂ (k + d) ≃ₗ[ZMod 2] 𝔽₂ k × Fibers F m := LinearEquiv.ofFinrankEq _ _ (by
    simp [Module.finrank_prod, d])
  have hH : Module.finrank (ZMod 2) (F × 𝔽₂ m × Fibers F m) =
      Module.finrank (ZMod 2) (𝔽₂ (2 * c + (k + d) - 1)) := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun, hF]
    change c + (c + k - 1 + d) = 2 * c + (k + d) - 1
    omega
  let eH := LinearEquiv.ofFinrankEq _ _ hH
  exact ⟨k + d, _, g''.congr eA eK eH⟩

private lemma exists_good : ∀ r : ℕ, ∃ k, ∃ B : CoverB (2 ^ r) k, Good B
  | 0 => by
    refine ⟨0, 0, fun z w => rfl, ?_⟩
    rintro ⟨u, z⟩ ⟨v, w⟩ hu -
    have inj : Function.Injective (fun a : 𝔽₂ 1 => a 0) :=
      fun a b e => funext fun i => by simpa only [Subsingleton.elim i 0] using e
    have h₁ : u 0 = 1 := (binary (u 0)).resolve_left fun e => hu (inj e)
    exact (binary (v 0)).imp
      (fun e => Prod.ext (inj e) (Subsingleton.elim _ _))
      (fun e => Prod.ext (inj (e.trans h₁.symm)) (Subsingleton.elim _ _))
  | r + 1 => by
    obtain ⟨k, B, g⟩ := exists_good r
    rw [pow_succ, mul_comm (2 ^ r)]
    exact double (by positivity) g

private lemma cardF2 (n : ℕ) : Nat.card (𝔽₂ n) = 2 ^ n := by
  simp [Nat.card_eq_fintype_card, 𝔽₂, 𝔽, ZMod.card]

private lemma lower : 1 ≤ f 2 := by
  refine le_liminf_of_le (by isBoundedDefault) <| Eventually.of_forall fun n => le_iInf₂ fun V hV => ?_
  have h : 2 ^ n ≤ Nat.card V * Nat.card (hammingBall n 2) := by
    rw [← cardF2, ← Nat.card_prod]
    refine Nat.card_le_card_of_surjective (fun p : V × hammingBall n 2 => p.1.val + p.2.val) ?_
    intro x
    obtain ⟨a, ha, b, hb, e⟩ := hV ▸ Set.mem_univ x
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), e⟩
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), one_mul]
  exact_mod_cast h

private lemma ball_bound (N : ℕ) : 2 * Nat.card (hammingBall N 2) ≤ (N + 2) ^ 2 := by
  let S (i : ℕ) := (Finset.univ : Finset (Fin N)).powersetCard i
  let U := (S 0 ∪ S 1) ∪ S 2
  let supp (x : 𝔽₂ N) := Finset.univ.filter (fun i => x i ≠ 0)
  have hm (x : hammingBall N 2) : supp x.val ∈ U := by
    have hx : (supp x.val).card ≤ 2 := x.property
    have he : (supp x.val).card = 0 ∨ (supp x.val).card = 1 ∨ (supp x.val).card = 2 := by omega
    simpa [U, S, Finset.mem_powersetCard, or_assoc, or_left_comm, or_comm] using he
  have hi : Function.Injective (fun x => (⟨supp x.val, hm x⟩ : U)) := by
    intro x y e
    refine Subtype.ext (funext fun i => ?_)
    have he : x.val i ≠ 0 ↔ y.val i ≠ 0 := by
      simpa [supp] using Finset.ext_iff.mp (congrArg Subtype.val e) i
    rcases binary (x.val i) with hx | hx <;> rcases binary (y.val i) with hy | hy <;> simp_all
  have hcard : Nat.card (hammingBall N 2) ≤ U.card := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _ hi
  have hU : U.card ≤ 1 + N + N.choose 2 := by
    calc
      U.card ≤ (S 0 ∪ S 1).card + (S 2).card := Finset.card_union_le _ _
      _ ≤ (S 0).card + (S 1).card + (S 2).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = _ := by simp [S, Finset.card_powersetCard]
  have hc := Nat.mul_div_le (N * (N - 1)) 2
  rw [← Nat.choose_two_right] at hc
  have hp : N * (N - 1) ≤ N ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left N (Nat.sub_le N 1)
  nlinarith only [hcard, hU, hc, hp]

-- The kernel of the parity-check map covers at radius two.
private lemma density_of_columns {N m : ℕ} {W : Type} [AddCommGroup W] [Module (ZMod 2) W]
    [Finite W] (col : Fin N → W) (cover : ∀ w, ∃ i j, col i + col j = w)
    (hw : Nat.card W = 2 ^ m) :
    minDensity N 2 ≤ (Nat.card (hammingBall N 2) : ℝ≥0∞) / 2 ^ m := by
  classical
  let e (i : Fin N) : 𝔽₂ N := Pi.single i 1
  let M : 𝔽₂ N →ₗ[ZMod 2] W := binaryLinear (fun x => ∑ i, x i • col i) (by
    intro u v
    simp [add_smul, Finset.sum_add_distrib])
  have hM (i : Fin N) : M (e i) = col i := by
    change (∑ j, (Pi.single i (1 : ZMod 2) : 𝔽₂ N) j • col j) = _
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => ?_) |>.trans ?_
    · simp [Pi.single_eq_of_ne hj]
    · simp
  have hpair (i j) : M (e i + e j) = col i + col j := by simp [hM]
  have hsurj : Function.Surjective M := fun w => by
    obtain ⟨i, j, h⟩ := cover w
    exact ⟨e i + e j, (hpair i j).trans h⟩
  have hsmall (i j) : e i + e j ∈ hammingBall N 2 := by
    change (Finset.univ.filter fun k => (e i + e j) k ≠ 0).card ≤ 2
    refine (Finset.card_le_card (t := {i, j}) ?_).trans Finset.card_le_two
    intro k hk
    contrapose! hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [e, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]
  have hcov : IsCoveringSubspace N 2 M.ker := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, j, h⟩ := cover (M x)
    refine ⟨x - (e i + e j), ?_, e i + e j, hsmall i j, sub_add_cancel _ _⟩
    simp [LinearMap.mem_ker, hpair, h]
  have hc := Submodule.card_eq_card_quotient_mul_card M.ker
  rw [cardF2, Nat.card_congr (M.quotKerEquivOfSurjective hsurj).toEquiv, hw] at hc
  have hc' : (2 : ℝ≥0∞) ^ N = (Nat.card M.ker : ℝ≥0∞) * 2 ^ m := by exact_mod_cast hc
  refine (iInf₂_le M.ker hcov).trans_eq ?_
  have hk : 0 < Nat.card M.ker := Nat.card_pos
  rw [hc', ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hk.ne') (by finiteness)]

-- Split the redundant syndrome coordinates into two complementary blocks.
private lemma columns {t k : ℕ} (ht : 0 < t) {B : CoverB (2 * t) k} (g : Good B) :
    ∃ N, 2 ^ (2 * t + k) ≤ N ∧ minDensity N 2 ≤ ((1 + 3 / 2 ^ t : ℝ≥0∞) ^ 2) := by
  classical
  let n := 2 * t + k
  let W := (𝔽₂ (2 * t) × 𝔽₂ k) × 𝔽₂ (n - 1)
  let Idx := (𝔽₂ (2 * t) × 𝔽₂ k) ⊕ (𝔽₂ k × 𝔽₂ (t - 1)) ⊕ 𝔽₂ (n - t)
  let split : 𝔽₂ (n - 1) ≃ₗ[ZMod 2] 𝔽₂ (t - 1) × 𝔽₂ (n - t) :=
    LinearEquiv.ofFinrankEq _ _ (by
      simp only [Module.finrank_prod, Module.finrank_fin_fun]
      dsimp [n]
      omega)
  let col : Idx → W
    | .inl u => (u, B u u)
    | .inr (.inl (z, v)) => ((0, z), split.symm (v, 0))
    | .inr (.inr v) => (0, split.symm (0, v))
  have hcover : ∀ w : W, ∃ i j : Idx, col i + col j = w := by
    rintro ⟨⟨a, z⟩, h⟩
    by_cases ha : a = 0
    · subst a
      refine ⟨.inr (.inl (z, (split h).1)), .inr (.inr (split h).2), Prod.ext ?_ ?_⟩
      · change ((0, z) : 𝔽₂ (2 * t) × 𝔽₂ k) + 0 = (0, z)
        exact add_zero _
      · change split.symm ((split h).1, 0) + split.symm (0, (split h).2) = h
        rw [← map_add]
        simp
    · let L := B (a, z) + B.flip (a, z)
      have hspan : L.ker ≤ Submodule.span (ZMod 2) {(a, z)} := by
        intro v hv
        rcases g.ker ha (show symm B (a, z) v = 0 from hv) with rfl | rfl
        · exact Submodule.zero_mem _
        · exact Submodule.subset_span (by simp)
      have hker := Submodule.finrank_mono hspan
      rw [finrank_span_singleton (K := ZMod 2) (show (a, z) ≠ 0 from
        fun e => ha (congrArg Prod.fst e))] at hker
      have hdim := L.finrank_range_add_finrank_ker
      simp only [Module.finrank_prod, Module.finrank_fin_fun] at hdim
      have hle := Submodule.finrank_le L.range
      rw [Module.finrank_fin_fun] at hle
      have hs : Function.Surjective L := range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by
        rw [Module.finrank_fin_fun]
        omega))
      obtain ⟨v, hv⟩ := hs (h + B (a, z) (a, z))
      change symm B (a, z) v = h + B (a, z) (a, z) at hv
      refine ⟨.inl v, .inl (v + (a, z)), Prod.ext ?_ ?_⟩
      · change v + (v + (a, z)) = (a, z)
        rw [← add_assoc, ZModModule.add_self, zero_add]
      · change B v v + B (v + (a, z)) (v + (a, z)) = h
        calc
          _ = (B v v + B v v) + (symm B (a, z) v + B (a, z) (a, z)) := by
            simp only [symm, map_add, LinearMap.add_apply]
            abel
          _ = h := by rw [ZModModule.add_self, zero_add, hv, add_assoc,
            ZModModule.add_self, add_zero]
  have hW : Nat.card W = 2 ^ (2 * n - 1) := by
    simp only [W, Nat.card_prod, cardF2, ← pow_add]
    congr 1
    dsimp [n]
    omega
  let N := Fintype.card Idx
  have hN : N = 2 ^ n + 2 ^ (k + (t - 1)) + 2 ^ (n - t) := by
    simp only [N, Idx, ← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_prod, cardF2, ← pow_add, n,
      add_assoc]
  have h₁ : 2 ^ (k + (t - 1)) ≤ 2 ^ (n - t) :=
    Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)
  have h₂ : 2 ≤ 2 ^ (n - t) := by
    simpa using Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by dsimp [n]; omega : 1 ≤ n - t)
  have hN' : N + 2 ≤ 2 ^ n + 3 * 2 ^ (n - t) := by omega
  refine ⟨N, (by rw [hN]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)), ?_⟩
  let e := Fintype.equivFin Idx
  refine (density_of_columns (col ∘ e.symm) (fun w => ?_) hW).trans ?_
  · obtain ⟨i, j, h⟩ := hcover w
    exact ⟨e i, e j, by simpa using h⟩
  have hpow : ((2 : ℝ≥0∞) ^ n) ^ 2 = 2 * 2 ^ (2 * n - 1) := by
    rw [← pow_mul, mul_comm (2 : ℝ≥0∞), ← pow_succ]
    congr 1
    dsimp [n]
    omega
  have hratio : (2 : ℝ≥0∞) ^ (n - t) / 2 ^ n = 1 / 2 ^ t := by
    have hd : (2 : ℝ≥0∞) ^ n = 2 ^ (n - t) * 2 ^ t := by
      rw [← pow_add, show n - t + t = n by dsimp [n]; omega]
    rw [hd]
    simpa using (ENNReal.mul_div_mul_left 1 (2 ^ t) (by positivity) (by finiteness) :
      (2 : ℝ≥0∞) ^ (n - t) * 1 / (2 ^ (n - t) * 2 ^ t) = 1 / 2 ^ t)
  calc
    _ = (2 * (Nat.card (hammingBall N 2) : ℝ≥0∞)) / ((2 : ℝ≥0∞) ^ n) ^ 2 := by
      rw [hpow, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    _ ≤ ((2 : ℝ≥0∞) ^ n + 3 * 2 ^ (n - t)) ^ 2 / ((2 : ℝ≥0∞) ^ n) ^ 2 := by
      apply ENNReal.div_le_div_right
      exact_mod_cast (ball_bound N).trans (Nat.pow_le_pow_left hN' 2)
    _ = (((2 : ℝ≥0∞) ^ n + 3 * 2 ^ (n - t)) / 2 ^ n) ^ 2 := by
      simp only [div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
    _ = _ := by
      rw [ENNReal.add_div, ENNReal.div_self (by positivity) (by finiteness),
        mul_div_assoc, hratio, mul_one_div]

private lemma le_approx (s : ℕ) : f 2 ≤ (1 + 3 / 2 ^ s : ℝ≥0∞) ^ 2 := by
  refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
  obtain ⟨M, hM⟩ := eventually_atTop.mp hb
  let t : ℕ := 2 ^ (s + M)
  have ht : s + M < t := Nat.lt_two_pow_self
  have hex := exists_good (s + M + 1)
  rw [pow_succ, mul_comm (2 ^ (s + M))] at hex
  obtain ⟨k, B, g⟩ := hex
  obtain ⟨N, hN, hd⟩ := columns (t := t) (by omega) g
  have hlarge : M ≤ N := by
    have := Nat.lt_two_pow_self (n := 2 * t + k)
    omega
  refine (hM N hlarge).trans (hd.trans ?_)
  gcongr
  · norm_num
  · omega

private lemma upper : f 2 ≤ 1 := by
  have hp := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
  have h₃ := ENNReal.Tendsto.const_mul (a := 3) hp (Or.inr (by norm_num))
  have h₁ : Tendsto (fun n : ℕ => (1 + 3 / 2 ^ n : ℝ≥0∞)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv, ENNReal.inv_pow] using (tendsto_const_nhds (x := (1 : ℝ≥0∞))).add h₃
  have h₂ : Tendsto (fun n : ℕ => (1 + 3 / 2 ^ n : ℝ≥0∞) ^ 2) atTop (𝓝 1) := by
    simpa [pow_two] using ENNReal.Tendsto.mul h₁ (Or.inl one_ne_zero) h₁ (Or.inl one_ne_zero)
  exact ge_of_tendsto' h₂ le_approx

end Green40

theorem OMA.solution : type_of% @Green40.green_40.f_two_eq_one :=
  le_antisymm Green40.upper Green40.lower

/-

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
