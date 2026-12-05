import OMAStatements.S_mo_260353

namespace MOSocleClean

open LinearMap Submodule

theorem finiteLengthDefect {A : Type*} [Ring A] {a : A}
    (ha : a ∈ sSup {I : Ideal A | IsAtom I}) :
    IsNoetherian A (range (LinearMap.mulRight A a)) ∧
      IsArtinian A (range (LinearMap.mulRight A a)) := by
  classical
  obtain ⟨s, hs, hmem⟩ := Submodule.mem_sSup_iff_exists_finset.mp ha
  let S : Submodule A A := ⨆ i : s, (i : Submodule A A)
  have haS : a ∈ S := by
    simpa only [S, iSup_subtype'] using hmem
  haveI (i : s) : IsSimpleModule A (i : Submodule A A) :=
    isSimpleModule_iff_isAtom.mpr (hs i.property)
  haveI (i : s) : IsNoetherian A (i : Submodule A A) := inferInstance
  haveI (i : s) : IsArtinian A (i : Submodule A A) := inferInstance
  haveI : IsNoetherian A S := isNoetherian_iSup
  haveI : IsArtinian A S := isArtinian_iSup
  have hle : range (LinearMap.mulRight A a) ≤ S := by
    rintro _ ⟨b, rfl⟩
    exact S.smul_mem b haS
  exact ⟨isNoetherian_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle),
    isArtinian_of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)⟩

section Module

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

theorem defectPower (f : Module.End A M) (n : ℕ) (x : M) :
    (f ^ n) ((f * f - f) x) = (f ^ (n + 2)) x - (f ^ (n + 1)) x := by
  have h : f ^ n * (f * f - f) = f ^ (n + 2) - f ^ (n + 1) := by
    rw [mul_sub, pow_add f n 2, pow_two, pow_succ f n]
  exact LinearMap.congr_fun h x

-- The stable kernels and ranges on the defect image eventually control both chains on M.
theorem stabilizes (f : Module.End A M)
    [IsNoetherian A (range (f * f - f))] [IsArtinian A (range (f * f - f))] :
    ∃ m : ℕ, ∀ n ≥ m,
      ker (f ^ n) = ker (f ^ m) ∧ range (f ^ n) = range (f ^ m) := by
  let D := range (f * f - f)
  have hD : ∀ x ∈ D, f x ∈ D := by
    rintro _ ⟨y, rfl⟩
    refine ⟨f y, ?_⟩
    have h : (f * f - f) * f = f * (f * f - f) := by
      rw [sub_mul, mul_sub, mul_assoc]
    exact LinearMap.congr_fun h y
  let g : Module.End A D := f.restrict hD
  have hpow (n : ℕ) (y : D) : ((g ^ n) y : M) = (f ^ n) (y : M) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply]
      change f (((g ^ n) y : D) : M) = f ((f ^ n) (y : M))
      rw [ih]
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr
    (show IsNoetherian A D from inferInstance) g.iterateKer
  obtain ⟨r, hr⟩ := IsArtinian.monotone_stabilizes g.iterateRange
  let b := max k r
  have steps (n : ℕ) (hn : b ≤ n) :
      ker (f ^ (n + 2)) = ker (f ^ (n + 1)) ∧
        range (f ^ (n + 2)) = range (f ^ (n + 1)) := by
    have hkn : k ≤ n := (le_max_left k r).trans hn
    have hrn : r ≤ n := (le_max_right k r).trans hn
    have hk' : ker (g ^ n) = ker (g ^ (n + 1)) :=
      (hk n hkn).symm.trans (hk _ (by omega))
    have hr' : range (g ^ n) = range (g ^ (n + 2)) :=
      (hr n hrn).symm.trans (hr _ (by omega))
    constructor
    · apply le_antisymm _ (f.iterateKer.monotone (by omega : n + 1 ≤ n + 2))
      intro x hx
      change (f ^ (n + 2)) x = 0 at hx
      change (f ^ (n + 1)) x = 0
      let y : D := ⟨(f * f - f) x, mem_range_self _ x⟩
      have hy : y ∈ ker (g ^ (n + 1)) := by
        apply mem_ker.mpr
        apply Subtype.ext
        rw [hpow]
        change (f ^ (n + 1)) ((f * f - f) x) = 0
        rw [defectPower, show n + 1 + 2 = n + 3 by omega,
          show n + 1 + 1 = n + 2 by omega, pow_succ' f (n + 2),
          Module.End.mul_apply, hx, map_zero, sub_zero]
      have hz : (g ^ n) y = 0 := mem_ker.mp (by rwa [hk'] : y ∈ ker (g ^ n))
      have hz' := congrArg Subtype.val hz
      rw [hpow] at hz'
      change (f ^ n) ((f * f - f) x) = 0 at hz'
      rw [defectPower, hx, zero_sub, neg_eq_zero] at hz'
      exact hz'
    · have hle : range (f ^ (n + 2)) ≤ range (f ^ (n + 1)) :=
        f.iterateRange.monotone (by omega : n + 1 ≤ n + 2)
      apply le_antisymm hle _
      rintro _ ⟨x, rfl⟩
      let y : D := ⟨(f * f - f) x, mem_range_self _ x⟩
      have hy : (g ^ n) y ∈ range (g ^ (n + 2)) := by
        rw [← hr']
        exact mem_range_self _ _
      obtain ⟨z, hz⟩ := hy
      have hz' := congrArg Subtype.val hz
      rw [hpow, hpow, defectPower] at hz'
      refine ⟨x - z, ?_⟩
      rw [map_sub, hz', sub_sub_cancel]
  refine ⟨b + 1, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ n hn ih =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain ⟨hK, hP⟩ := steps j (by omega)
    exact ⟨hK.trans ih.1, hP.trans ih.2⟩


theorem cleanEnd (f : Module.End A M)
    [IsNoetherian A (range (f * f - f))] [IsArtinian A (range (f * f - f))] :
    ∃ e : Module.End A M, e * e = e ∧ Function.Bijective (f - e) := by
  classical
  obtain ⟨n, hn⟩ := stabilizes f
  let K := ker (f ^ n)
  let P := range (f ^ n)
  have h2 := hn (n + n) (by omega)
  have hc : IsCompl K P := by
    constructor
    · apply Submodule.disjoint_def.mpr
      rintro _ hx ⟨y, rfl⟩
      have hy : y ∈ ker (f ^ (n + n)) := by
        simpa only [K, mem_ker, pow_add, Module.End.mul_apply] using hx
      exact mem_ker.mp (h2.1 ▸ hy)
    · apply codisjoint_iff.mpr
      rw [Submodule.eq_top_iff']
      intro x
      have hx : (f ^ n) x ∈ range (f ^ (n + n)) := by
        rw [h2.2]
        exact mem_range_self _ _
      obtain ⟨y, hy⟩ := hx
      rw [pow_add, Module.End.mul_apply] at hy
      exact Submodule.mem_sup.mpr ⟨x - (f ^ n) y,
        by simp only [K, mem_ker, map_sub, hy, sub_self],
        (f ^ n) y, mem_range_self _ _, sub_add_cancel _ _⟩
  -- On K, subtract the identity from a nilpotent. On P, leave the invertible map unchanged.
  let e : Module.End A M := K.projection P hc
  have e_mem (x : M) : e x ∈ K := projection_apply_mem hc x
  have e_ker {x : M} (hx : x ∈ K) : e x = x := projection_apply_of_mem_left hc hx
  have e_range {x : M} (hx : x ∈ P) : e x = 0 := projection_apply_of_mem_right hc hx
  refine ⟨e, LinearMap.ext fun x ↦ e_ker (e_mem x), ?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hfx : f x = e x := sub_eq_zero.mp hx
    have hxK : x ∈ K := by
      have hxK' : x ∈ ker (f ^ (n + 1)) := by
        rw [mem_ker, pow_succ, Module.End.mul_apply, hfx]
        exact mem_ker.mp (e_mem x)
      change x ∈ ker (f ^ n)
      rwa [← (hn (n + 1) (by omega)).1]
    have hxfix : f x = x := hfx.trans (e_ker hxK)
    have hfix (j : ℕ) : (f ^ j) x = x := by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ, Module.End.mul_apply, hxfix, ih]
    exact (hfix n).symm.trans (mem_ker.mp hxK)
  · intro x
    have hx : x ∈ K ⊔ P := by
      rw [hc.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨k, hk, p, hp, rfl⟩ := Submodule.mem_sup.mp hx
    have hp' : p ∈ range (f ^ (n + 1)) := by
      rw [(hn (n + 1) (by omega)).2]
      exact hp
    obtain ⟨y, hy⟩ := hp'
    rw [pow_succ', Module.End.mul_apply] at hy
    let s : Module.End A M := ∑ i ∈ Finset.range n, f ^ i
    have hs : (f - 1) * (-s) = 1 - f ^ n := by
      rw [mul_neg, sub_mul, one_mul, neg_sub, sub_eq_sub_iff_add_eq_add]
      calc
        _ = ∑ i ∈ Finset.range (n + 1), f ^ i := by
          exact (Finset.sum_range_succ (fun i ↦ f ^ i) n).symm
        _ = f * s + 1 := geom_sum_succ
        _ = 1 + f * s := add_comm _ _
    have hsk : -(s k) ∈ K := by
      apply K.neg_mem
      change (f ^ n) (s k) = 0
      simp only [s, LinearMap.sum_apply, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      have h := LinearMap.congr_fun ((Commute.refl f).pow_pow n i).eq k
      change (f ^ n) ((f ^ i) k) = (f ^ i) ((f ^ n) k) at h
      rw [h, mem_ker.mp hk, map_zero]
    have hpreK : (f - e) (-(s k)) = k := by
      have h := LinearMap.congr_fun hs k
      change f (-(s k)) - (-(s k)) = k - (f ^ n) k at h
      rw [mem_ker.mp hk, sub_zero] at h
      change f (-(s k)) - e (-(s k)) = k
      rwa [e_ker hsk]
    have hpreP : (f - e) ((f ^ n) y) = p := by
      change f ((f ^ n) y) - e ((f ^ n) y) = p
      rw [e_range (mem_range_self _ _), sub_zero, hy]
    exact ⟨-(s k) + (f ^ n) y, by rw [map_add, hpreK, hpreP]⟩

end Module

theorem cleanRing {A : Type*} [Ring A] (a : A)
    (ha : a * a - a ∈ sSup {I : Ideal A | IsAtom I}) :
    ∃ u e : A, IsUnit u ∧ e * e = e ∧ a = u + e := by
  let f : Module.End A A := LinearMap.mulRight A a
  have hd : f * f - f = LinearMap.mulRight A (a * a - a) := by
    apply LinearMap.ext
    intro x
    change x * a * a - x * a = x * (a * a - a)
    rw [mul_sub, mul_assoc]
  have hfin := finiteLengthDefect ha
  haveI : IsNoetherian A (range (f * f - f)) := by
    rw [hd]
    exact hfin.1
  haveI : IsArtinian A (range (f * f - f)) := by
    rw [hd]
    exact hfin.2
  obtain ⟨e, he, hu⟩ := cleanEnd f
  let u : Module.End A A := f - e
  have ev (g : Module.End A A) (x : A) : g x = x * g 1 := by
    simpa only [smul_eq_mul, mul_one] using g.map_smul x (1 : A)
  obtain ⟨v, hv⟩ := hu.2 1
  have hv' : v * u 1 = 1 := (ev u v).symm.trans hv
  have huv : u 1 * v = 1 := hu.1 (by rw [ev u (u 1 * v), mul_assoc, hv', mul_one])
  refine ⟨u 1, e 1, ⟨⟨u 1, v, huv, hv'⟩, rfl⟩, ?_, ?_⟩
  · exact (ev e (e 1)).symm.trans (LinearMap.congr_fun he 1)
  · change a = (1 * a - e 1) + e 1
    rw [one_mul, sub_add_cancel]

end MOSocleClean

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260353.main) := by
  rintro ⟨R, s, _, hnonclean, h⟩
  letI : Ring R := s
  apply hnonclean
  intro x
  obtain ⟨u, e, hu, he, hx⟩ := MOSocleClean.cleanRing (MulOpposite.op x) (h x)
  exact ⟨MulOpposite.unop u, MulOpposite.unop e, hu.unop,
    congrArg MulOpposite.unop he, congrArg MulOpposite.unop hx⟩
