import OMAStatements.S_mo_210745
import Mathlib

private lemma exists_symplectic_equiv {F : Type} [Field F] :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (ω : LinearMap.BilinForm F V),
      ω.IsAlt → ω.Nondegenerate → Module.finrank F V = 2 * n →
      ∃ e : ((Fin n → F) × (Fin n → F)) ≃ₗ[F] V,
        ∀ x y, ω (e x) (e y) = ∑ i : Fin n, (x.1 i * y.2 i - y.1 i * x.2 i) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ ω _ _ hdim
    have hsubV : Subsingleton V := Module.finrank_zero_iff.mp (by simpa using hdim)
    refine ⟨{
      toFun := fun _ => 0
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
    }, fun _ _ => by simp⟩
  | succ n ih =>
    intro V _ _ _ ω halt hnd hdim
    have hpos : 0 < Module.finrank F V := by omega
    have hnt : Nontrivial V := Module.finrank_pos_iff.mp hpos
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    have hex : ∃ y : V, ω u y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (hnd.1 u hall)
    obtain ⟨y, hy⟩ := hex
    let v : V := (ω u y)⁻¹ • y
    have huv : ω u v = 1 := by
      simp [v, map_smul, smul_eq_mul, inv_mul_cancel₀ hy]
    have hvu : ω v u = -1 := by
      rw [← halt.neg_eq u v, huv]
    have huu : ω u u = 0 := halt u
    have hvv : ω v v = 0 := halt v
    let U : Submodule F V := LinearMap.ker (ω u) ⊓ LinearMap.ker (ω v)
    have hmemU : ∀ z : V, z - ω z v • u - ω u z • v ∈ U := by
      intro z
      refine ⟨?_, ?_⟩
      · change ω u (z - ω z v • u - ω u z • v) = 0
        simp [map_sub, map_smul, huu, huv]
      · change ω v (z - ω z v • u - ω u z • v) = 0
        have hzv : ω z v = - ω v z := (halt.neg_eq v z).symm
        simp [map_sub, map_smul, hvu, hvv, hzv]
    let φ : ((F × F) × U) ≃ₗ[F] V := {
      toFun := fun p => p.1.1 • u + p.1.2 • v + p.2.1
      map_add' := fun p q => by
        simp [add_smul]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower, smul_add,
          RingHom.id_apply, smul_eq_mul, mul_smul]
      invFun := fun z => ((ω z v, ω u z), ⟨z - ω z v • u - ω u z • v, hmemU z⟩)
      left_inv := fun ⟨⟨a, b⟩, ⟨w, hw1, hw2⟩⟩ => by
        have hwu : ω u w = 0 := hw1
        have hwv : ω v w = 0 := hw2
        have hwv' : ω w v = 0 := by rw [← halt.neg_eq v w, hwv, neg_zero]
        have h1 : ω (a • u + b • v + w) v = a := by
          simp [map_add, map_smul, huv, hvv, hwv']
        have h2 : ω u (a • u + b • v + w) = b := by
          simp [map_add, map_smul, huu, huv, hwu]
        apply Prod.ext
        · exact Prod.ext h1 h2
        · apply Subtype.ext
          dsimp only
          rw [h1, h2]
          abel
      right_inv := fun z => by
        simp only
        abel
    }
    have hfinU : Module.finrank F U = 2 * n := by
      have h1 := φ.finrank_eq
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h1
      omega
    let ωU : LinearMap.BilinForm F U := ω.domRestrict₁₂ U U
    have haltU : ωU.IsAlt := fun w => halt w.1
    have hndU : ωU.Nondegenerate := by
      have hsepL : ωU.SeparatingLeft := by
        intro w hw
        ext
        apply hnd.1 w.1
        intro z
        have hdecomp : z = ω z v • u + ω u z • v + (z - ω z v • u - ω u z • v) := by abel
        have hwu : ω w.1 u = 0 := by
          rw [← halt.neg_eq u w.1]
          have : ω u w.1 = 0 := w.2.1
          simp [this]
        have hwv : ω w.1 v = 0 := by
          rw [← halt.neg_eq v w.1]
          have : ω v w.1 = 0 := w.2.2
          simp [this]
        have hww : ω w.1 (z - ω z v • u - ω u z • v) = 0 :=
          hw ⟨z - ω z v • u - ω u z • v, hmemU z⟩
        calc
          ω w.1 z = ω w.1 (ω z v • u + ω u z • v + (z - ω z v • u - ω u z • v)) := by
            rw [← hdecomp]
          _ = ω z v * ω w.1 u + ω u z * ω w.1 v + ω w.1 (z - ω z v • u - ω u z • v) := by
            rw [map_add, map_add, (ω w.1).map_smul, (ω w.1).map_smul, smul_eq_mul, smul_eq_mul]
          _ = 0 := by rw [hwu, hwv, hww]; ring
      refine ⟨hsepL, fun w hw => hsepL w fun w' => ?_⟩
      rw [← haltU.neg_eq w' w, hw w', neg_zero]
    obtain ⟨eU, heU⟩ := ih U ωU haltU hndU hfinU
    let e : ((Fin (n + 1) → F) × (Fin (n + 1) → F)) ≃ₗ[F] V := {
      toFun := fun p => p.1 0 • u + p.2 0 • v + (eU (Fin.tail p.1, Fin.tail p.2)).1
      map_add' := fun p q => by
        have ht1 : Fin.tail (p.1 + q.1) = Fin.tail p.1 + Fin.tail q.1 := by ext i; rfl
        have ht2 : Fin.tail (p.2 + q.2) = Fin.tail p.2 + Fin.tail q.2 := by ext i; rfl
        have hadd : (Fin.tail (p.1 + q.1), Fin.tail (p.2 + q.2)) =
            (Fin.tail p.1, Fin.tail p.2) + (Fin.tail q.1, Fin.tail q.2) :=
          Prod.ext ht1 ht2
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hadd, map_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := fun c p => by
        have ht1 : Fin.tail (c • p.1) = c • Fin.tail p.1 := by ext i; rfl
        have ht2 : Fin.tail (c • p.2) = c • Fin.tail p.2 := by ext i; rfl
        have hsm : (Fin.tail (c • p.1), Fin.tail (c • p.2)) =
            c • (Fin.tail p.1, Fin.tail p.2) :=
          Prod.ext ht1 ht2
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hsm, map_smul,
          Submodule.coe_smul_of_tower, smul_add, smul_assoc, RingHom.id_apply]
      invFun := fun z =>
        let r := φ.symm z
        let t := eU.symm r.2
        (Fin.cons r.1.1 t.1, Fin.cons r.1.2 t.2)
      left_inv := fun ⟨x, y⟩ => by
        dsimp only
        have hφ : φ.symm (x 0 • u + y 0 • v + (eU (Fin.tail x, Fin.tail y)).1) =
            ((x 0, y 0), eU (Fin.tail x, Fin.tail y)) :=
          φ.symm_apply_apply ((x 0, y 0), eU (Fin.tail x, Fin.tail y))
        rw [hφ]
        simp only [LinearEquiv.symm_apply_apply]
        exact Prod.ext (Fin.cons_self_tail x) (Fin.cons_self_tail y)
      right_inv := fun z => by
        dsimp only
        simp only [Fin.cons_zero, Fin.tail_cons, Prod.mk.eta, LinearEquiv.apply_symm_apply]
        exact φ.apply_symm_apply z
    }
    refine ⟨e, fun x y => ?_⟩
    set w1 := eU (Fin.tail x.1, Fin.tail x.2)
    set w2 := eU (Fin.tail y.1, Fin.tail y.2)
    have hw1u : ω w1.1 u = 0 := by rw [← halt.neg_eq u w1.1]; simp [show ω u w1.1 = 0 from w1.2.1]
    have hw1v : ω w1.1 v = 0 := by rw [← halt.neg_eq v w1.1]; simp [show ω v w1.1 = 0 from w1.2.2]
    have hw2u : ω u w2.1 = 0 := w2.2.1
    have hw2v : ω v w2.1 = 0 := w2.2.2
    have hcalc : ω (e x) (e y) =
        x.1 0 * y.2 0 - y.1 0 * x.2 0 + ωU w1 w2 := by
      change ω (x.1 0 • u + x.2 0 • v + w1.1) (y.1 0 • u + y.2 0 • v + w2.1) = _
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        huu, huv, hvu, hvv, hw1u, hw1v, hw2u, hw2v]
      change _ = _ + ω w1.1 w2.1
      ring
    rw [hcalc, heU (Fin.tail x.1, Fin.tail x.2) (Fin.tail y.1, Fin.tail y.2), Fin.sum_univ_succ]
    rfl

private lemma spread_from_ext
    {F K V : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ω : LinearMap.BilinForm F V) (halt : ω.IsAlt) (hnd : ω.Nondegenerate)
    (n r m : ℕ) (hrm : r * m = n) (hfinK : Module.finrank F K = r)
    (hdim : Module.finrank F V = 2 * n)
    (c : K) (hc : Algebra.trace F K c ≠ 0) :
    ∃ S : Set (Submodule F V),
      (∀ U ∈ S, Module.finrank F U = r) ∧
      (∀ U ∈ S, ∀ u ∈ U, ∀ v ∈ U, ω u v = 0) ∧
      (∀ U₁ ∈ S, ∀ U₂ ∈ S, U₁ ≠ U₂ → U₁ ⊓ U₂ = ⊥) ∧
      (∀ v : V, v ≠ 0 → ∃ U ∈ S, v ∈ U) := by
  let W := (Fin m → K) × (Fin m → K)
  have hdimW : Module.finrank F W = 2 * n := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype]
    simp [hfinK]
    rw [mul_comm] at hrm
    omega
  let Ω : LinearMap.BilinForm F W :=
    LinearMap.mk₂ F
      (fun x y : W => Algebra.trace F K (∑ i : Fin m, (x.1 i * y.2 i - y.1 i * x.2 i)))
      (fun x1 x2 y => by
        rw [← map_add, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        change (x1.1 i + x2.1 i) * y.2 i - y.1 i * (x1.2 i + x2.2 i) =
          (x1.1 i * y.2 i - y.1 i * x1.2 i) + (x2.1 i * y.2 i - y.1 i * x2.2 i)
        ring)
      (fun a x y => by
        rw [← map_smul, Finset.smul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        change (a • x.1 i) * y.2 i - y.1 i * (a • x.2 i) = a • (x.1 i * y.2 i - y.1 i * x.2 i)
        simp only [Algebra.smul_def]
        ring)
      (fun x y1 y2 => by
        rw [← map_add, ← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        change x.1 i * (y1.2 i + y2.2 i) - (y1.1 i + y2.1 i) * x.2 i =
          (x.1 i * y1.2 i - y1.1 i * x.2 i) + (x.1 i * y2.2 i - y2.1 i * x.2 i)
        ring)
      (fun a x y => by
        rw [← map_smul, Finset.smul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        change x.1 i * (a • y.2 i) - (a • y.1 i) * x.2 i = a • (x.1 i * y.2 i - y.1 i * x.2 i)
        simp only [Algebra.smul_def]
        ring)
  have haltΩ : Ω.IsAlt := by
    intro x
    change Algebra.trace F K (∑ i : Fin m, (x.1 i * x.2 i - x.1 i * x.2 i)) = 0
    simp
  have hndΩ : Ω.Nondegenerate := by
    have hsepL : Ω.SeparatingLeft := by
      intro x hx
      apply Prod.ext
      · funext i
        by_contra hxi
        let yv : Fin m → K := Pi.single i (c * (x.1 i)⁻¹)
        have h0 := hx (0, yv)
        change Algebra.trace F K (∑ j : Fin m, (x.1 j * yv j - 0 * x.2 j)) = 0 at h0
        have hsum : (∑ j : Fin m, (x.1 j * yv j - 0 * x.2 j)) = c := by
          rw [Finset.sum_eq_single i]
          · simp [yv, mul_left_comm, mul_inv_cancel₀ hxi]
          · intro j _ hji
            simp [yv, Pi.single_eq_of_ne hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hsum] at h0
        exact hc h0
      · funext i
        by_contra hxi
        let yv : Fin m → K := Pi.single i (c * (x.2 i)⁻¹)
        have h0 := hx (yv, 0)
        change Algebra.trace F K (∑ j : Fin m, (x.1 j * 0 - yv j * x.2 j)) = 0 at h0
        have hsum : (∑ j : Fin m, (x.1 j * 0 - yv j * x.2 j)) = -c := by
          rw [Finset.sum_eq_single i]
          · simp [yv, mul_assoc, inv_mul_cancel₀ hxi]
          · intro j _ hji
            simp [yv, Pi.single_eq_of_ne hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rw [hsum, map_neg, neg_eq_zero] at h0
        exact hc h0
    refine ⟨hsepL, fun y hy => hsepL y fun x => ?_⟩
    rw [← haltΩ.neg_eq x y, hy x, neg_zero]
  obtain ⟨eV, heV⟩ := exists_symplectic_equiv n V ω halt hnd hdim
  obtain ⟨eW, heW⟩ := exists_symplectic_equiv n W Ω haltΩ hndΩ hdimW
  let iso : W ≃ₗ[F] V := eW.symm.trans eV
  have hiso : ∀ x y : W, ω (iso x) (iso y) = Ω x y := by
    intro x y
    change ω (eV (eW.symm x)) (eV (eW.symm y)) = Ω x y
    rw [heV, ← heW, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let L : W → Submodule F W := fun w => (Submodule.span K ({w} : Set W)).restrictScalars F
  let S : Set (Submodule F V) :=
    {U : Submodule F V | ∃ w : W, w ≠ 0 ∧ U = (L w).map iso.toLinearMap}
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rintro U ⟨w, hw, rfl⟩
    rw [LinearEquiv.finrank_map_eq]
    have hKeq : K ≃ₗ[F] L w := {
      toFun := fun a => ⟨a • w, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩⟩
      map_add' := fun a b => Subtype.ext (add_smul a b w)
      map_smul' := fun a b => Subtype.ext (smul_assoc a b w)
      invFun := fun z => Classical.choose (Submodule.mem_span_singleton.mp z.2)
      left_inv := fun a => by
        dsimp only
        have hspec := Classical.choose_spec
          (Submodule.mem_span_singleton.mp
            (show a • w ∈ L w from Submodule.mem_span_singleton.mpr ⟨a, rfl⟩))
        exact smul_left_injective K hw hspec
      right_inv := fun z => Subtype.ext (Classical.choose_spec (Submodule.mem_span_singleton.mp z.2))
    }
    rw [← hKeq.finrank_eq, hfinK]
  · rintro U ⟨w, _, rfl⟩ u hu v hv
    rcases hu with ⟨u', hu', rfl⟩
    rcases hv with ⟨v', hv', rfl⟩
    rw [show iso.toLinearMap u' = iso u' from rfl, show iso.toLinearMap v' = iso v' from rfl, hiso]
    rcases Submodule.mem_span_singleton.mp hu' with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv' with ⟨b, rfl⟩
    change Algebra.trace F K (∑ i : Fin m,
      ((a • w).1 i * (b • w).2 i - (b • w).1 i * (a • w).2 i)) = 0
    have hzero : (∑ i : Fin m, ((a • w).1 i * (b • w).2 i - (b • w).1 i * (a • w).2 i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      change (a * w.1 i) * (b * w.2 i) - (b * w.1 i) * (a * w.2 i) = 0
      ring
    rw [hzero, map_zero]
  · rintro U₁ ⟨w₁, _, rfl⟩ U₂ ⟨w₂, _, rfl⟩ hne
    rw [eq_bot_iff]
    intro z hz
    rcases hz with ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hxeq⟩⟩
    have hx : x₁ = x₂ := iso.injective hxeq.symm
    subst hx
    by_contra hxz
    have hx0 : x₁ ≠ 0 := fun h => hxz (by simp [h])
    rcases Submodule.mem_span_singleton.mp hx₁ with ⟨a, ha⟩
    rcases Submodule.mem_span_singleton.mp hx₂ with ⟨b, hb⟩
    have ha0 : a ≠ 0 := by
      intro h; rw [h, zero_smul] at ha; exact hx0 ha.symm
    have hb0 : b ≠ 0 := by
      intro h; rw [h, zero_smul] at hb; exact hx0 hb.symm
    have hL : L w₁ = L w₂ := by
      ext y
      change y ∈ Submodule.span K ({w₁} : Set W) ↔ y ∈ Submodule.span K ({w₂} : Set W)
      simp only [Submodule.mem_span_singleton]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨t * a⁻¹ * b, ?_⟩
        calc
          (t * a⁻¹ * b) • w₂ = (t * a⁻¹) • (b • w₂) := by rw [mul_smul]
          _ = (t * a⁻¹) • (a • w₁) := by rw [hb, ← ha]
          _ = t • w₁ := by rw [← mul_smul, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
      · rintro ⟨t, rfl⟩
        refine ⟨t * b⁻¹ * a, ?_⟩
        calc
          (t * b⁻¹ * a) • w₁ = (t * b⁻¹) • (a • w₁) := by rw [mul_smul]
          _ = (t * b⁻¹) • (b • w₂) := by rw [ha, ← hb]
          _ = t • w₂ := by rw [← mul_smul, mul_assoc, inv_mul_cancel₀ hb0, mul_one]
    exact hne (congrArg (fun M : Submodule F W => M.map iso.toLinearMap) hL)
  · intro v hv
    let w := iso.symm v
    have hw : w ≠ 0 := by
      intro h
      exact hv (by rw [← iso.apply_symm_apply v]; exact (congrArg iso h).trans (map_zero iso))
    refine ⟨(L w).map iso.toLinearMap, ⟨w, hw, rfl⟩, ?_⟩
    exact ⟨w, Submodule.subset_span (Set.mem_singleton w), iso.apply_symm_apply v⟩

theorem OMA.solution : type_of% @OMA.S_mo_210745.main := by
  intro F _ _ V _ _ _ ω halt hnd n r _ hr hdvd hdim
  let p := ringChar F
  have : CharP F p := ringChar.charP F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have htr : ∃ c : FiniteField.Extension F p r, Algebra.trace F (FiniteField.Extension F p r) c ≠ 0 := by
    have hndT := traceForm_nondegenerate F (FiniteField.Extension F p r)
    by_contra hall
    push Not at hall
    have h1 : (1 : FiniteField.Extension F p r) = 0 := hndT.1 1 fun y => by
      simp [Algebra.traceForm_apply, hall y]
    exact one_ne_zero h1
  obtain ⟨c, hc⟩ := htr
  exact spread_from_ext ω halt hnd n r (n / r) (Nat.mul_div_cancel' hdvd)
    (FiniteField.finrank_extension F p r) hdim c hc
