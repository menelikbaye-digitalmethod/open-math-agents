import OMAStatements.S_mo_64976

namespace Mo64976

open Multiplicative Function SemidirectProduct Filter
open scoped BigOperators

abbrev Lamps (K : Type) := Multiplicative (K →₀ ZMod 2)

noncomputable def move {K : Type} [AddCommGroup K] (t : K) : MulAut (Lamps K) :=
  (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) (Equiv.addLeft t)).toAddEquiv.toMultiplicative

lemma move_apply {K : Type} [AddCommGroup K] (t : K) (s : Lamps K) (i : K) :
    (move t s).toAdd i = s.toAdd (i - t) := by
  change Finsupp.equivMapDomain (Equiv.addLeft t) s.toAdd i = _
  simp [Finsupp.equivMapDomain_apply, sub_eq_add_neg, add_comm]

noncomputable def motion (K : Type) [AddCommGroup K] : Multiplicative K →* MulAut (Lamps K) where
  toFun g := move g.toAdd
  map_one' := by
    apply MulEquiv.ext
    intro s
    apply toAdd.injective
    ext i
    change (move (0 : K) s).toAdd i = s.toAdd i
    rw [move_apply, sub_zero]
  map_mul' g h := by
    apply MulEquiv.ext
    intro s
    apply toAdd.injective
    ext i
    change (move (g.toAdd + h.toAdd) s).toAdd i = (move g.toAdd (move h.toAdd s)).toAdd i
    simp only [move_apply]
    rw [sub_add_eq_sub_sub]

abbrev Wreath (K : Type) [AddCommGroup K] := Lamps K ⋊[motion K] Multiplicative K

noncomputable def lampMap (m : ℕ) : Lamps ℤ →* Lamps (ZMod m) :=
  (Finsupp.mapDomain.addMonoidHom (fun i : ℤ => (i : ZMod m))).toMultiplicative

def shiftMap (m : ℕ) : Multiplicative ℤ →* Multiplicative (ZMod m) :=
  (Int.castAddHom (ZMod m)).toMultiplicative

lemma commute_maps (m : ℕ) (t : Multiplicative ℤ) :
    (lampMap m).comp ((motion ℤ) t).toMonoidHom =
      ((motion (ZMod m)) (shiftMap m t)).toMonoidHom.comp (lampMap m) := by
  apply MonoidHom.ext
  intro s
  apply toAdd.injective
  change Finsupp.mapDomain (fun i : ℤ => (i : ZMod m))
      (Finsupp.equivMapDomain (Equiv.addLeft t.toAdd) s.toAdd) =
    Finsupp.equivMapDomain (Equiv.addLeft ((t.toAdd : ℤ) : ZMod m))
      (Finsupp.mapDomain (fun i : ℤ => (i : ZMod m)) s.toAdd)
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext i
  simp [Int.cast_add]

noncomputable def reduce (m : ℕ) : Wreath ℤ →* Wreath (ZMod m) :=
  SemidirectProduct.map (lampMap m) (shiftMap m) (commute_maps m)

lemma casts_injective_finite (S : Finset ℤ) :
    ∃ m > 0, Set.InjOn (fun i : ℤ => (i : ZMod m)) (S : Set ℤ) := by
  classical
  let b := (S.product S).sup fun p => (p.2 - p.1).natAbs
  refine ⟨b + 1, by omega, ?_⟩
  intro i hi j hj he
  by_contra hne
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub i j (b + 1)).mp he
  have hle := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr (Ne.symm hne))
  have hmem : (i, j) ∈ S.product S := Finset.mem_product.mpr ⟨hi, hj⟩
  have hb : (j-i).natAbs ≤ b := Finset.le_sup (f := fun p : ℤ × ℤ => (p.2 - p.1).natAbs) hmem
  simp only [Int.natAbs_natCast] at hle
  omega

lemma wreath_residuallyFinite : Group.ResiduallyFinite (Wreath ℤ) := by
  classical
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro g hg
  let s := g.left.toAdd
  let t := g.right.toAdd
  obtain ⟨m, hm, hinj⟩ := casts_injective_finite ((insert 0 (insert t s.support)))
  have hnn : NeZero m := ⟨hm.ne'⟩
  let _ : Finite (Wreath (ZMod m)) :=
    Finite.of_equiv (Lamps (ZMod m) × Multiplicative (ZMod m)) SemidirectProduct.equivProd.symm
  refine ⟨Wreath (ZMod m), inferInstance, inferInstance, reduce m, ?_⟩
  intro he
  have ht : (t : ZMod m) = 0 := congrArg (fun z : Wreath (ZMod m) => z.right.toAdd) he
  have ht0 : t = 0 := hinj (by simp) (by simp) (by simpa using ht)
  have hs : Finsupp.mapDomain (fun i : ℤ => (i : ZMod m)) s = 0 :=
    congrArg (fun z : Wreath (ZMod m) => z.left.toAdd) he
  have hs0 : s = 0 := by
    ext i
    by_cases hi : i ∈ s.support
    · have hi' : i ∈ (↑(insert 0 (insert t s.support)) : Set ℤ) := by simp [hi]
      have hrel := Finsupp.mapDomain_apply' (↑(insert 0 (insert t s.support)) : Set ℤ) s
        (fun j hj => by simp [hj]) hinj hi'
      rw [hs, Finsupp.zero_apply] at hrel
      exact hrel.symm
    · simpa using Finsupp.notMem_support_iff.mp hi
  apply hg
  apply SemidirectProduct.ext
  · exact toAdd.injective hs0
  · exact toAdd.injective ht0

noncomputable abbrev Hilb := lp (fun _ : ℤ => ℂ) 2

noncomputable def sign (c : ZMod 2) : ℂ := if c = 0 then 1 else -1

lemma sign_zero : sign 0 = 1 := by simp [sign]
lemma sign_one : sign 1 = -1 := by simp [sign]
lemma sign_mul_sign (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  have all : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases all a with rfl | rfl <;> rcases all b with rfl | rfl <;>
    simp [sign_zero, sign_one, h11]

lemma norm_sign (c : ZMod 2) : ‖sign c‖ = 1 := by
  unfold sign
  split <;> simp

noncomputable def actFun (s : ℤ →₀ ZMod 2) (t : ℤ) (x : Hilb) : Hilb :=
  ⟨fun i => sign (s i) * x (i - t), by
    apply memℓp_gen
    have hs := (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    have hr := (Equiv.subRight t).summable_iff.mpr hs
    simpa [norm_mul, norm_sign, Function.comp_def] using hr⟩

lemma actFun_apply (s : ℤ →₀ ZMod 2) (t : ℤ) (x : Hilb) (i : ℤ) :
    actFun s t x i = sign (s i) * x (i - t) := rfl

noncomputable def actIso (s : ℤ →₀ ZMod 2) (t : ℤ) : Hilb →ₗᵢ[ℂ] Hilb where
  toFun := actFun s t
  map_add' x y := by
    apply lp.ext
    funext i
    simp [actFun_apply, mul_add]
  map_smul' c x := by
    apply lp.ext
    funext i
    simp [actFun_apply, smul_eq_mul, mul_left_comm]
  norm_map' x := by
    change ‖actFun s t x‖ = ‖x‖
    let p : ℝ := (2 : ENNReal).toReal
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    have hsum : (∑' i : ℤ, ‖actFun s t x i‖ ^ p) = (∑' i : ℤ, ‖x i‖ ^ p) := by
      calc
        _ = ∑' i : ℤ, ‖x (i-t)‖ ^ p := tsum_congr fun i => by
          rw [actFun_apply, norm_mul, norm_sign, one_mul]
        _ = _ := (Equiv.subRight t).tsum_eq (fun i : ℤ => ‖x i‖ ^ p)
    exact (lp.norm_eq_tsum_rpow hp _).trans
      ((congrArg (fun c : ℝ => c ^ (1 / p)) hsum).trans (lp.norm_eq_tsum_rpow hp x).symm)

lemma actIso_surjective (s : ℤ →₀ ZMod 2) (t : ℤ) : Surjective (actIso s t) := by
  intro x
  let s' := (move (-t) (ofAdd s)).toAdd
  refine ⟨actFun s' (-t) x, ?_⟩
  apply lp.ext
  funext i
  change sign (s i) * (sign (s' (i-t)) * x (i-t-(-t))) = x i
  have hs' : s' (i-t) = s i := by
    dsimp [s']
    rw [move_apply]
    congr 1
    omega
  have he : i-t-(-t) = i := by omega
  have hsign : sign (s i) * sign (s i) = 1 := by
    rw [← sign_mul_sign]
    have hh : s i + s i = 0 := by
      have h : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [← two_mul, h, zero_mul]
    rw [hh, sign_zero]
  rw [hs', he, ← mul_assoc, hsign, one_mul]

noncomputable def representation : Wreath ℤ →* (Hilb ≃ₗᵢ[ℂ] Hilb) where
  toFun g := LinearIsometryEquiv.ofSurjective (actIso g.left.toAdd g.right.toAdd)
    (actIso_surjective g.left.toAdd g.right.toAdd)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply lp.ext
    funext i
    change sign 0 * x (i-0) = x i
    rw [sign_zero, one_mul, sub_zero]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro x
    apply lp.ext
    funext i
    change sign ((g * h).left.toAdd i) * x (i - (g*h).right.toAdd) =
      sign (g.left.toAdd i) * (sign (h.left.toAdd (i - g.right.toAdd)) *
        x (i - g.right.toAdd - h.right.toAdd))
    have hl : (g*h).left.toAdd i = g.left.toAdd i + h.left.toAdd (i - g.right.toAdd) := by
      change (g.left.toAdd + (move g.right.toAdd h.left).toAdd) i = _
      rw [Finsupp.add_apply, move_apply]
    have hr : i - (g*h).right.toAdd = i - g.right.toAdd - h.right.toAdd := by
      change i - (g.right.toAdd + h.right.toAdd) = _
      omega
    rw [hl, hr, sign_mul_sign, mul_assoc]

lemma rep_apply (g : Wreath ℤ) (x : Hilb) (i : ℤ) :
    representation g x i = sign (g.left.toAdd i) * x (i - g.right.toAdd) := rfl

lemma irreducible : OMA.S_mo_64976.IsIrreducible representation := by
  classical
  have he : (lp.single 2 (0 : ℤ) (1 : ℂ) : Hilb) ≠ 0 := by
    intro h
    have hc := congrArg (fun x : Hilb => x (0 : ℤ)) h
    simp at hc
  refine ⟨⟨⟨_, 0, he⟩⟩, ?_⟩
  intro W hW hstable
  by_cases hz : W = ⊥
  · exact Or.inl hz
  right
  obtain ⟨x, hx, hx0⟩ := (W.ne_bot_iff).mp hz
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx0
    exact lp.ext (funext h)
  let g : Wreath ℤ := SemidirectProduct.inl (ofAdd (Finsupp.single i (1 : ZMod 2)))
  have hd : x - representation g x = lp.single 2 i (2 * x i) := by
    apply lp.ext
    funext j
    rw [lp.coeFn_sub, Pi.sub_apply, rep_apply]
    change x j - sign (Finsupp.single i (1 : ZMod 2) j) * x (j-0) =
      (lp.single 2 i (2 * x i) : Hilb) j
    by_cases hj : j = i
    · subst j
      simp [sign_one] <;> ring
    · simp [Finsupp.single_eq_of_ne hj, Pi.single_eq_of_ne hj, sign_zero]
  have hw : lp.single 2 i (2 * x i) ∈ W := hd ▸ W.sub_mem hx (hstable g x hx)
  have hei : lp.single 2 i (1 : ℂ) ∈ W := by
    have hc : (2 : ℂ) * x i ≠ 0 := mul_ne_zero (by norm_num) hi
    simpa only [← lp.single_smul, smul_eq_mul, inv_mul_cancel₀ hc] using
      W.smul_mem ((2 * x i)⁻¹) hw
  have hsing (j : ℤ) : lp.single 2 j (1 : ℂ) ∈ W := by
    let u : Wreath ℤ := SemidirectProduct.inr (ofAdd (j-i))
    have he : representation u (lp.single 2 i (1 : ℂ)) = lp.single 2 j 1 := by
      apply lp.ext
      funext k
      rw [rep_apply]
      change sign 0 * (lp.single 2 i (1 : ℂ) : Hilb) (k-(j-i)) = (lp.single 2 j 1 : Hilb) k
      rw [sign_zero, one_mul]
      by_cases hk : k = j
      · subst k
        rw [show j - (j-i) = i by omega, lp.single_apply_self, lp.single_apply_self]
      · have hh : k - (j-i) ≠ i := by omega
        rw [lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 i 1 hh,
          lp.single_apply_ne (E := fun _ : ℤ => ℂ) 2 j 1 hk]
    exact he ▸ hstable u _ hei
  apply top_unique
  intro y _
  have hy : HasSum (fun j : ℤ => lp.single 2 j (y j)) y :=
    lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) y
  apply hW.mem_of_tendsto hy
  exact Eventually.of_forall fun s => W.sum_mem fun j hj => by
    simpa only [← lp.single_smul, smul_eq_mul, mul_one] using W.smul_mem (y j) (hsing j)

lemma hilb_infinite : ¬ FiniteDimensional ℂ Hilb := by
  intro h
  let v : ℤ → Hilb := fun i => lp.single 2 i (1 : ℂ)
  have ho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (lp.single 2 i (1 : ℂ) : Hilb) (lp.single 2 j (1 : ℂ)) = _
    rw [lp.inner_single_left]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  have : Finite ℤ := Cardinal.lt_aleph0_iff_finite.mp ho.linearIndependent.lt_aleph0_of_finiteDimensional
  exact not_finite ℤ

end Mo64976

open OMA.S_mo_64976 Mo64976

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64976.main) := by
  intro h
  exact hilb_infinite (h (Wreath ℤ) wreath_residuallyFinite Hilb representation irreducible)
