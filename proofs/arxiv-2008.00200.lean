import OMAStatements.S_arxiv_2008_00200

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2008_00200

namespace Arxiv200800200Proof

/-! ### Section 1: Cayley graph helper & subgroup witness reduction -/

lemma cay_adj_iff {G : Type} [Group G] {S : Set G} (hSinv : S⁻¹ = S) (h1 : (1 : G) ∉ S)
    {x y : G} : (cay S).Adj x y ↔ x⁻¹ * y ∈ S := by
  simp only [cay, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · have : (y⁻¹ * x)⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr h
      rw [hSinv, mul_inv_rev, inv_inv] at this
      exact this
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    rw [inv_mul_cancel] at h
    exact h1 h

/-- If `H` embeds into `G` and has two generating symmetric 1-free connection sets with
    isomorphic Cayley graphs that are not `Aut(H)`-equivalent, then `G` is not a CI-group. -/
lemma not_isCI_of_witness {G H : Type} [Group G] [Group H] (f : H →* G) (hf : Function.Injective f)
    (S T : Set H) (hSinv : S⁻¹ = S) (hTinv : T⁻¹ = T) (hS1 : (1 : H) ∉ S) (hT1 : (1 : H) ∉ T)
    (hSgen : Subgroup.closure S = ⊤) (hTgen : Subgroup.closure T = ⊤)
    (e : cay S ≃g cay T) (hno : ∀ φ : H ≃* H, φ '' S ≠ T) : ¬ IsCI G := by
  intro hCI
  have hfSinv : (f '' S)⁻¹ = f '' S := by
    ext g
    simp only [Set.mem_inv, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hxEq⟩
      refine ⟨x⁻¹, ?_, ?_⟩
      · rw [← hSinv]; exact Set.inv_mem_inv.mpr hx
      · rw [map_inv, hxEq, inv_inv]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x⁻¹, ?_, ?_⟩
      · rw [← hSinv]; exact Set.inv_mem_inv.mpr hx
      · rw [map_inv]
  have hfTinv : (f '' T)⁻¹ = f '' T := by
    ext g
    simp only [Set.mem_inv, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hxEq⟩
      refine ⟨x⁻¹, ?_, ?_⟩
      · rw [← hTinv]; exact Set.inv_mem_inv.mpr hx
      · rw [map_inv, hxEq, inv_inv]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x⁻¹, ?_, ?_⟩
      · rw [← hTinv]; exact Set.inv_mem_inv.mpr hx
      · rw [map_inv]
  have hfS1 : (1 : G) ∉ f '' S := by
    rintro ⟨x, hx, hx1⟩
    rw [← map_one f] at hx1
    exact hS1 (hf hx1 ▸ hx)
  have hfT1 : (1 : G) ∉ f '' T := by
    rintro ⟨x, hx, hx1⟩
    rw [← map_one f] at hx1
    exact hT1 (hf hx1 ▸ hx)
  -- Extend `e : cay S ≃g cay T` to `E : cay (f '' S) ≃g cay (f '' T)` via left cosets of `f.range`
  let K : Subgroup G := f.range
  let rep : G → G := fun g => Quotient.out (QuotientGroup.mk (s := K) g)
  have hrep_mem : ∀ g : G, (rep g)⁻¹ * g ∈ K := by
    intro g
    have hq : (QuotientGroup.mk (s := K) (rep g)) = QuotientGroup.mk (s := K) g :=
      Quotient.out_eq _
    exact QuotientGroup.eq.mp hq
  let hpart : G → H := fun g => Classical.choose (hrep_mem g)
  have hhpart : ∀ g : G, f (hpart g) = (rep g)⁻¹ * g := fun g =>
    Classical.choose_spec (hrep_mem g)
  have hg_decomp : ∀ g : G, rep g * f (hpart g) = g := fun g => by
    rw [hhpart g, mul_inv_cancel_left]
  have hrep_mul : ∀ g : G, ∀ h : H, rep (rep g * f h) = rep g := by
    intro g h
    change Quotient.out (QuotientGroup.mk (s := K) (rep g * f h)) =
      Quotient.out (QuotientGroup.mk (s := K) g)
    congr 1
    rw [QuotientGroup.eq]
    have h1 : (rep g * f h)⁻¹ * g = (f h)⁻¹ * ((rep g)⁻¹ * g) := by group
    rw [h1]
    exact K.mul_mem (K.inv_mem ⟨h, rfl⟩) (hrep_mem g)
  have hhpart_mul : ∀ g : G, ∀ h : H, hpart (rep g * f h) = h := by
    intro g h
    apply hf
    rw [hhpart, hrep_mul, inv_mul_cancel_left]
  let Efun : G → G := fun g => rep g * f (e (hpart g))
  let Einv : G → G := fun g => rep g * f (e.symm (hpart g))
  have E_left : Function.LeftInverse Einv Efun := by
    intro g
    dsimp [Efun, Einv]
    rw [hrep_mul, hhpart_mul, e.symm_apply_apply, hg_decomp]
  have E_right : Function.RightInverse Einv Efun := by
    intro g
    dsimp [Efun, Einv]
    rw [hrep_mul, hhpart_mul, e.apply_symm_apply, hg_decomp]
  let Eequiv : G ≃ G := ⟨Efun, Einv, E_left, E_right⟩
  have hEiso : cay (f '' S) ≃g cay (f '' T) :=
    { toEquiv := Eequiv
      map_rel_iff' := by
        intro x y
        rw [cay_adj_iff hfSinv hfS1, cay_adj_iff hfTinv hfT1]
        constructor
        · rintro ⟨t, ht, hEq⟩
          change f t = (Efun x)⁻¹ * Efun y at hEq
          have hq : QuotientGroup.mk (s := K) (Efun x) = QuotientGroup.mk (s := K) (Efun y) := by
            rw [QuotientGroup.eq, ← hEq]
            exact ⟨t, rfl⟩
          have hr : rep x = rep y := by
            have hx : rep (Efun x) = rep x := hrep_mul x (e (hpart x))
            have hy : rep (Efun y) = rep y := hrep_mul y (e (hpart y))
            rw [← hx, ← hy]
            exact congrArg Quotient.out hq
          have hEq2 : f ((e (hpart x))⁻¹ * e (hpart y)) = f t := by
            rw [map_mul, map_inv]
            calc (f (e (hpart x)))⁻¹ * f (e (hpart y))
                = (rep x * f (e (hpart x)))⁻¹ * (rep x * f (e (hpart y))) := by group
              _ = (Efun x)⁻¹ * Efun y := by dsimp [Efun]; rw [hr]
              _ = f t := hEq.symm
          have ht' : (e (hpart x))⁻¹ * e (hpart y) ∈ T := hf hEq2 ▸ ht
          have hs' : (hpart x)⁻¹ * hpart y ∈ S := by
            rw [← cay_adj_iff hSinv hS1, ← e.map_rel_iff, cay_adj_iff hTinv hT1]
            exact ht'
          refine ⟨(hpart x)⁻¹ * hpart y, hs', ?_⟩
          calc f ((hpart x)⁻¹ * hpart y)
              = (f (hpart x))⁻¹ * f (hpart y) := by rw [map_mul, map_inv]
            _ = (rep x * f (hpart x))⁻¹ * (rep x * f (hpart y)) := by group
            _ = x⁻¹ * y := by rw [hg_decomp x, hr, hg_decomp y]
        · rintro ⟨s, hs, hEq⟩
          have hq : QuotientGroup.mk (s := K) x = QuotientGroup.mk (s := K) y := by
            rw [QuotientGroup.eq, ← hEq]
            exact ⟨s, rfl⟩
          have hr : rep x = rep y := congrArg Quotient.out hq
          have hEq2 : f ((hpart x)⁻¹ * hpart y) = f s := by
            rw [map_mul, map_inv]
            calc (f (hpart x))⁻¹ * f (hpart y)
                = (rep x * f (hpart x))⁻¹ * (rep x * f (hpart y)) := by group
              _ = x⁻¹ * y := by rw [hg_decomp x, hr, hg_decomp y]
              _ = f s := hEq.symm
          have hs' : (hpart x)⁻¹ * hpart y ∈ S := hf hEq2 ▸ hs
          have ht' : (e (hpart x))⁻¹ * e (hpart y) ∈ T := by
            rw [← cay_adj_iff hTinv hT1, e.map_rel_iff, cay_adj_iff hSinv hS1]
            exact hs'
          refine ⟨(e (hpart x))⁻¹ * e (hpart y), ht', ?_⟩
          change f ((e (hpart x))⁻¹ * e (hpart y)) = (Efun x)⁻¹ * Efun y
          dsimp [Efun]
          rw [map_mul, map_inv, hr]
          group }
  obtain ⟨ψ, hψ⟩ := hCI (f '' S) (f '' T) hfSinv hfTinv hfS1 hfT1 ⟨hEiso⟩
  -- Since `closure S = ⊤ = closure T`, `ψ` restricts to an automorphism of `H`
  have hK_S : Subgroup.closure (f '' S) = K := by
    rw [← MonoidHom.map_closure, hSgen, ← MonoidHom.range_eq_map]
  have hK_T : Subgroup.closure (f '' T) = K := by
    rw [← MonoidHom.map_closure, hTgen, ← MonoidHom.range_eq_map]
  have hψK : Subgroup.map ψ.toMonoidHom K = K := by
    calc Subgroup.map ψ.toMonoidHom K
        = Subgroup.map ψ.toMonoidHom (Subgroup.closure (f '' S)) := by rw [hK_S]
      _ = Subgroup.closure (ψ '' (f '' S)) := by rw [MonoidHom.map_closure]; rfl
      _ = Subgroup.closure (f '' T) := by rw [hψ]
      _ = K := hK_T
  let fEquiv : H ≃* K := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  have hψ_mem : ∀ g : G, g ∈ K → ψ g ∈ K := fun g hg => by
    rw [← hψK]; exact ⟨g, hg, rfl⟩
  have hψ_symm_mem : ∀ g : G, g ∈ K → ψ.symm g ∈ K := fun g hg => by
    have hy : g ∈ Subgroup.map ψ.toMonoidHom K := by rw [hψK]; exact hg
    rcases hy with ⟨x, hx, hxy⟩
    have : ψ.symm g = x := by rw [← hxy]; exact ψ.symm_apply_apply x
    exact this ▸ hx
  let ψK : K ≃* K :=
    { toFun := fun x => ⟨ψ x.1, hψ_mem x.1 x.2⟩
      invFun := fun y => ⟨ψ.symm y.1, hψ_symm_mem y.1 y.2⟩
      left_inv := fun x => Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (ψ.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul ψ x.1 y.1) }
  let φ : H ≃* H := (fEquiv.trans ψK).trans fEquiv.symm
  apply hno φ
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 : f (φ x) = ψ (f x) := by
      have : fEquiv (φ x) = ψK (fEquiv x) := fEquiv.apply_symm_apply _
      exact congrArg Subtype.val this
    have h2 : ψ (f x) ∈ f '' T := hψ ▸ ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    rcases h2 with ⟨y', hy', hy'Eq⟩
    have : φ x = y' := hf (h1.trans hy'Eq.symm)
    exact this ▸ hy'
  · intro hy
    have h2 : f y ∈ ψ '' (f '' S) := hψ.symm ▸ ⟨y, hy, rfl⟩
    rcases h2 with ⟨g, ⟨x, hx, rfl⟩, hgx⟩
    refine ⟨x, hx, ?_⟩
    apply hf
    have h1 : f (φ x) = ψ (f x) := by
      have : fEquiv (φ x) = ψK (fEquiv x) := fEquiv.apply_symm_apply _
      exact congrArg Subtype.val this
    exact h1.trans hgx

/-! ### Section 2: Generalised Dihedral Model `GenDih A` -/

structure GenDih (A : Type) where
  flip : Bool
  val : A
deriving DecidableEq

lemma GenDih.ext {A : Type} {x y : GenDih A} (h1 : x.flip = y.flip) (h2 : x.val = y.val) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

instance {A : Type} [AddCommGroup A] : Mul (GenDih A) :=
  ⟨fun x y => ⟨x.flip != y.flip, if x.flip then x.val - y.val else x.val + y.val⟩⟩

instance {A : Type} [AddCommGroup A] : One (GenDih A) :=
  ⟨⟨false, 0⟩⟩

instance {A : Type} [AddCommGroup A] : Inv (GenDih A) :=
  ⟨fun x => ⟨x.flip, if x.flip then x.val else -x.val⟩⟩

@[simp] lemma genDih_mul {A : Type} [AddCommGroup A] (x y : GenDih A) :
    x * y = ⟨x.flip != y.flip, if x.flip then x.val - y.val else x.val + y.val⟩ := rfl

@[simp] lemma genDih_one {A : Type} [AddCommGroup A] :
    (1 : GenDih A) = ⟨false, 0⟩ := rfl

@[simp] lemma genDih_inv {A : Type} [AddCommGroup A] (x : GenDih A) :
    x⁻¹ = ⟨x.flip, if x.flip then x.val else -x.val⟩ := rfl

instance {A : Type} [AddCommGroup A] : Group (GenDih A) where
  mul_assoc a b c := by
    cases a with | mk fa va =>
    cases b with | mk fb vb =>
    cases c with | mk fc vc =>
    cases fa <;> cases fb <;> cases fc <;> apply GenDih.ext <;> simp <;> abel
  one_mul a := by cases a with | mk fa va => cases fa <;> apply GenDih.ext <;> simp
  mul_one a := by cases a with | mk fa va => cases fa <;> apply GenDih.ext <;> simp
  inv_mul_cancel a := by cases a with | mk fa va => cases fa <;> apply GenDih.ext <;> simp

lemma genDih_inv_mul {A : Type} [AddCommGroup A] (x y : GenDih A) :
    x⁻¹ * y = ⟨x.flip != y.flip, if x.flip then x.val - y.val else y.val - x.val⟩ := by
  cases x with | mk fx vx =>
  cases y with | mk fy vy =>
  cases fx <;> cases fy <;> apply GenDih.ext <;> simp [sub_eq_add_neg, add_comm]

lemma genDih_true_pow_two {A : Type} [AddCommGroup A] (v : A) :
    (⟨true, v⟩ : GenDih A) ^ 2 = 1 := by
  rw [sq]; apply GenDih.ext <;> simp

lemma genDih_true_pow_odd {A : Type} [AddCommGroup A] (v : A) {n : ℕ} (hn : Odd n) :
    (⟨true, v⟩ : GenDih A) ^ n = ⟨true, v⟩ := by
  rcases hn with ⟨k, rfl⟩
  rw [pow_add, pow_mul, genDih_true_pow_two, one_pow, one_mul, pow_one]

lemma genDih_false_pow {A : Type} [AddCommGroup A] (v : A) (n : ℕ) :
    (⟨false, v⟩ : GenDih A) ^ n = ⟨false, n • v⟩ := by
  induction n with
  | zero => apply GenDih.ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih, succ_nsmul]
    apply GenDih.ext <;> simp

/-- Embed `GenDih A` into a generalised dihedral group `G`. -/
lemma genDih_emb {G A : Type} [Group G] [AddCommGroup A]
    (Asub : Subgroup G) (t : G) (ht : t ∉ Asub) (ht2 : t * t = 1)
    (htinv : ∀ a ∈ Asub, t * a * t⁻¹ = a⁻¹)
    (ι : Multiplicative A →* G) (hι_inj : Function.Injective ι)
    (hι_mem : ∀ x, ι x ∈ Asub) :
    ∃ f : GenDih A →* G, Function.Injective f := by
  have htinv' : t⁻¹ = t := by
    calc t⁻¹ = t⁻¹ * (t * t) := by rw [ht2, mul_one]
      _ = t := by group
  have hcomm : ∀ a ∈ Asub, t * a = a⁻¹ * t := by
    intro a ha
    have := htinv a ha
    rw [htinv'] at this
    calc t * a = (t * a * t) * t := by rw [mul_assoc, ht2, mul_one]
      _ = a⁻¹ * t := by rw [this]
  let f : GenDih A →* G :=
    { toFun := fun x => if x.flip then ι (Multiplicative.ofAdd x.val) * t
                        else ι (Multiplicative.ofAdd x.val)
      map_one' := by simp
      map_mul' := by
        rintro ⟨fa, va⟩ ⟨fb, vb⟩
        cases fa <;> cases fb
        · simp only [genDih_mul, Bool.bne_false, Bool.false_eq_true, ↓reduceIte]
          rw [ofAdd_add, map_mul]
        · simp only [genDih_mul, Bool.bne_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
          rw [ofAdd_add, map_mul, mul_assoc]
        · simp only [genDih_mul, Bool.bne_false, Bool.false_eq_true, ↓reduceIte]
          have h1 := hcomm (ι (Multiplicative.ofAdd vb)) (hι_mem _)
          rw [mul_assoc, h1, ← mul_assoc, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add,
              sub_eq_add_neg]
        · simp only [genDih_mul, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have h1 := hcomm (ι (Multiplicative.ofAdd vb)) (hι_mem _)
          calc ι (Multiplicative.ofAdd (va - vb))
              = ι (Multiplicative.ofAdd va) * (ι (Multiplicative.ofAdd vb))⁻¹ := by
                rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv]
            _ = ι (Multiplicative.ofAdd va) * ((ι (Multiplicative.ofAdd vb))⁻¹ * (t * t)) := by
                rw [ht2, mul_one]
            _ = ι (Multiplicative.ofAdd va) * (((ι (Multiplicative.ofAdd vb))⁻¹ * t) * t) := by
                rw [mul_assoc]
            _ = ι (Multiplicative.ofAdd va) * ((t * ι (Multiplicative.ofAdd vb)) * t) := by
                rw [← h1]
            _ = (ι (Multiplicative.ofAdd va) * t) * (ι (Multiplicative.ofAdd vb) * t) := by
                group }
  refine ⟨f, ?_⟩
  rintro ⟨fa, va⟩ ⟨fb, vb⟩ hEq
  cases fa <;> cases fb
  · simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, Bool.false_eq_true, ↓reduceIte] at hEq
    have := hι_inj hEq
    exact GenDih.ext rfl (Multiplicative.ofAdd.injective this)
  · exfalso
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, Bool.false_eq_true, ↓reduceIte] at hEq
    have hmem : ι (Multiplicative.ofAdd vb) * t ∈ Asub := hEq ▸ hι_mem _
    have : t ∈ Asub := by
      have := Asub.mul_mem (Asub.inv_mem (hι_mem (Multiplicative.ofAdd vb))) hmem
      simpa [mul_assoc] using this
    exact ht this
  · exfalso
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, Bool.false_eq_true, ↓reduceIte] at hEq
    have hmem : ι (Multiplicative.ofAdd va) * t ∈ Asub := hEq.symm ▸ hι_mem _
    have : t ∈ Asub := by
      have := Asub.mul_mem (Asub.inv_mem (hι_mem (Multiplicative.ofAdd va))) hmem
      simpa [mul_assoc] using this
    exact ht this
  · simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceIte] at hEq
    have hEq' : ι (Multiplicative.ofAdd va) = ι (Multiplicative.ofAdd vb) :=
      mul_right_cancel hEq
    exact GenDih.ext rfl (Multiplicative.ofAdd.injective (hι_inj hEq'))

/-- Every automorphism of `GenDih (ZMod p × ZMod p)` (`p` odd prime) preserves `{flip = false}`
    as an additive automorphism and acts affinely on `{flip = true}`. -/
lemma genDih_aut_form {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (φ : GenDih (ZMod p × ZMod p) ≃* GenDih (ZMod p × ZMod p)) :
    ∃ (L : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (w : ZMod p × ZMod p),
      (∀ v, φ ⟨false, v⟩ = ⟨false, L v⟩) ∧ (∀ v, φ ⟨true, v⟩ = ⟨true, L v + w⟩) := by
  have hpOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hfalse : ∀ v, (φ ⟨false, v⟩).flip = false := by
    intro v
    by_contra h
    have ht : (φ ⟨false, v⟩).flip = true := by cases h' : (φ ⟨false, v⟩).flip <;> simp_all
    have hpow : (⟨false, v⟩ : GenDih (ZMod p × ZMod p)) ^ p = 1 := by
      rw [genDih_false_pow]
      apply GenDih.ext
      · rfl
      · ext <;> simp [nsmul_eq_mul]
    have h1 : (φ ⟨false, v⟩) ^ p = 1 := by rw [← map_pow, hpow, map_one]
    have h2 : φ ⟨false, v⟩ = ⟨true, (φ ⟨false, v⟩).val⟩ := GenDih.ext ht rfl
    rw [h2, genDih_true_pow_odd _ hpOdd] at h1
    have := congrArg GenDih.flip h1
    simp at this
  have hfalse_inv : ∀ v, (φ.symm ⟨false, v⟩).flip = false := by
    intro v
    by_contra h
    have ht : (φ.symm ⟨false, v⟩).flip = true := by cases h' : (φ.symm ⟨false, v⟩).flip <;> simp_all
    have hpow : (⟨false, v⟩ : GenDih (ZMod p × ZMod p)) ^ p = 1 := by
      rw [genDih_false_pow]
      apply GenDih.ext
      · rfl
      · ext <;> simp [nsmul_eq_mul]
    have h1 : (φ.symm ⟨false, v⟩) ^ p = 1 := by rw [← map_pow, hpow, map_one]
    have h2 : φ.symm ⟨false, v⟩ = ⟨true, (φ.symm ⟨false, v⟩).val⟩ := GenDih.ext ht rfl
    rw [h2, genDih_true_pow_odd _ hpOdd] at h1
    have := congrArg GenDih.flip h1
    simp at this
  let L : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p) :=
    { toFun := fun v => (φ ⟨false, v⟩).val
      invFun := fun v => (φ.symm ⟨false, v⟩).val
      left_inv := fun v => by
        have h1 : φ ⟨false, v⟩ = ⟨false, (φ ⟨false, v⟩).val⟩ := GenDih.ext (hfalse v) rfl
        have := congrArg GenDih.val (by rw [← h1, φ.symm_apply_apply] : φ.symm ⟨false, (φ ⟨false, v⟩).val⟩ = ⟨false, v⟩)
        exact this
      right_inv := fun v => by
        have h1 : φ.symm ⟨false, v⟩ = ⟨false, (φ.symm ⟨false, v⟩).val⟩ := GenDih.ext (hfalse_inv v) rfl
        have := congrArg GenDih.val (by rw [← h1, φ.apply_symm_apply] : φ ⟨false, (φ.symm ⟨false, v⟩).val⟩ = ⟨false, v⟩)
        exact this
      map_add' := fun u v => by
        have hmul : (⟨false, u + v⟩ : GenDih (ZMod p × ZMod p)) = ⟨false, u⟩ * ⟨false, v⟩ := by
          apply GenDih.ext <;> simp [HMul.hMul, Mul.mul]
        rw [hmul, map_mul]
        have hu : φ ⟨false, u⟩ = ⟨false, (φ ⟨false, u⟩).val⟩ := GenDih.ext (hfalse u) rfl
        have hv : φ ⟨false, v⟩ = ⟨false, (φ ⟨false, v⟩).val⟩ := GenDih.ext (hfalse v) rfl
        rw [hu, hv]
        simp [HMul.hMul, Mul.mul] }
  have htrue0 : (φ ⟨true, 0⟩).flip = true := by
    by_contra h
    have hf0 : (φ ⟨true, 0⟩).flip = false := by cases h' : (φ ⟨true, 0⟩).flip <;> simp_all
    have h1 : φ ⟨true, 0⟩ = ⟨false, (φ ⟨true, 0⟩).val⟩ := GenDih.ext hf0 rfl
    have h2 : (⟨true, 0⟩ : GenDih (ZMod p × ZMod p)) = φ.symm ⟨false, (φ ⟨true, 0⟩).val⟩ := by
      rw [← h1, φ.symm_apply_apply]
    have := congrArg GenDih.flip h2
    rw [hfalse_inv] at this
    simp at this
  refine ⟨L, (φ ⟨true, 0⟩).val, fun v => GenDih.ext (hfalse v) rfl, fun v => ?_⟩
  have hmul : (⟨true, v⟩ : GenDih (ZMod p × ZMod p)) = ⟨false, v⟩ * ⟨true, 0⟩ := by
    apply GenDih.ext <;> simp [HMul.hMul, Mul.mul]
  rw [hmul, map_mul]
  have hv : φ ⟨false, v⟩ = ⟨false, L v⟩ := GenDih.ext (hfalse v) rfl
  have ht0 : φ ⟨true, 0⟩ = ⟨true, (φ ⟨true, 0⟩).val⟩ := GenDih.ext htrue0 rfl
  rw [hv, ht0]
  apply GenDih.ext <;> simp [HMul.hMul, Mul.mul]

/-! ### Section 3: The Explicit Non-CI Witnesses -/

/-- Witness 1: `Multiplicative (ZMod (p^2))` is not CI for any prime `p ≥ 5`. -/
lemma witness_zmod_p_sq {G : Type} [Group G] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (f : Multiplicative (ZMod (p ^ 2)) →* G) (hf : Function.Injective f) : ¬ IsCI G := by
  have hp0 : 0 < p := hp.pos
  have hp20 : 0 < p ^ 2 := by positivity
  have : NeZero (p ^ 2) := ⟨by positivity⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hcast_mod : ∀ z : ZMod (p ^ 2), π z = ((z.val % p : ℕ) : ZMod p) := fun z => by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast, ZMod.natCast_mod]
  let S : Set (Multiplicative (ZMod (p ^ 2))) :=
    {x | π (Multiplicative.toAdd x) = 1 ∨ π (Multiplicative.toAdd x) = -1 ∨
         Multiplicative.toAdd x = (p : ZMod (p ^ 2)) ∨ Multiplicative.toAdd x = -(p : ZMod (p ^ 2))}
  let T : Set (Multiplicative (ZMod (p ^ 2))) :=
    {x | π (Multiplicative.toAdd x) = 1 ∨ π (Multiplicative.toAdd x) = -1 ∨
         Multiplicative.toAdd x = (2 * p : ZMod (p ^ 2)) ∨ Multiplicative.toAdd x = -(2 * p : ZMod (p ^ 2))}
  have hS_iff : ∀ x : Multiplicative (ZMod (p ^ 2)),
      x ∈ S ↔ π (Multiplicative.toAdd x) = 1 ∨ π (Multiplicative.toAdd x) = -1 ∨
              Multiplicative.toAdd x = (p : ZMod (p ^ 2)) ∨ Multiplicative.toAdd x = -(p : ZMod (p ^ 2)) :=
    fun _ => Iff.rfl
  have hT_iff : ∀ x : Multiplicative (ZMod (p ^ 2)),
      x ∈ T ↔ π (Multiplicative.toAdd x) = 1 ∨ π (Multiplicative.toAdd x) = -1 ∨
              Multiplicative.toAdd x = (2 * p : ZMod (p ^ 2)) ∨ Multiplicative.toAdd x = -(2 * p : ZMod (p ^ 2)) :=
    fun _ => Iff.rfl
  have : Fact p.Prime := ⟨hp⟩
  have hSinv : S⁻¹ = S := by
    ext x
    simp only [Set.mem_inv, hS_iff, toAdd_inv, map_neg, neg_eq_iff_eq_neg, neg_neg]
    tauto
  have hTinv : T⁻¹ = T := by
    ext x
    simp only [Set.mem_inv, hT_iff, toAdd_inv, map_neg, neg_eq_iff_eq_neg, neg_neg]
    tauto
  have hS1 : (1 : Multiplicative (ZMod (p ^ 2))) ∉ S := by
    rw [hS_iff, toAdd_one, map_zero]
    rintro (h | h | h | h)
    · have : (1 : ZMod p) = 0 := h.symm
      exact one_ne_zero this
    · have : (1 : ZMod p) = 0 := by simpa using congrArg Neg.neg h.symm
      exact one_ne_zero this
    · have : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h.symm
      have : p ^ 2 ≤ p := Nat.le_of_dvd hp0 this
      nlinarith
    · have h' : (p : ZMod (p ^ 2)) = 0 := by simpa using congrArg Neg.neg h.symm
      have : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h'
      have : p ^ 2 ≤ p := Nat.le_of_dvd hp0 this
      nlinarith
  have hT1 : (1 : Multiplicative (ZMod (p ^ 2))) ∉ T := by
    rw [hT_iff, toAdd_one, map_zero]
    rintro (h | h | h | h)
    · exact one_ne_zero h.symm
    · exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrArg Neg.neg h.symm)
    · have h' : ((2 * p : ℕ) : ZMod (p ^ 2)) = 0 := by push_cast; exact h.symm
      have : p ^ 2 ∣ 2 * p := (ZMod.natCast_eq_zero_iff (2 * p) (p ^ 2)).mp h'
      have : p ^ 2 ≤ 2 * p := Nat.le_of_dvd (by omega) this
      nlinarith
    · have h' : ((2 * p : ℕ) : ZMod (p ^ 2)) = 0 := by
        push_cast; simpa using congrArg Neg.neg h.symm
      have : p ^ 2 ∣ 2 * p := (ZMod.natCast_eq_zero_iff (2 * p) (p ^ 2)).mp h'
      have : p ^ 2 ≤ 2 * p := Nat.le_of_dvd (by omega) this
      nlinarith
  have hgen1 : ∀ U : Set (Multiplicative (ZMod (p ^ 2))),
      Multiplicative.ofAdd (1 : ZMod (p ^ 2)) ∈ U → Subgroup.closure U = ⊤ := by
    intro U h1U
    rw [eq_top_iff]
    intro x _
    have hx : x = (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ (Multiplicative.toAdd x).val := by
      apply Multiplicative.toAdd.injective
      simp [toAdd_pow]
    rw [hx]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure h1U) _
  have hSgen : Subgroup.closure S = ⊤ := hgen1 S (by rw [hS_iff]; simp)
  have hTgen : Subgroup.closure T = ⊤ := hgen1 T (by rw [hT_iff]; simp)
  -- Graph isomorphism `σ(a + p*b) = a + p*(2*b)`
  let σfun : Multiplicative (ZMod (p ^ 2)) → Multiplicative (ZMod (p ^ 2)) := fun x =>
    let v := (Multiplicative.toAdd x).val
    Multiplicative.ofAdd (((v % p) + p * (2 * (v / p)) : ℕ) : ZMod (p ^ 2))
  -- Inverse: multiply `v / p` by `(p + 1) / 2` (inverse of 2 mod p)
  have h2inv : 2 * ((p + 1) / 2) ≡ 1 [MOD p] := by
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have : 2 * ((p + 1) / 2) = p + 1 := by omega
    rw [this, Nat.ModEq, Nat.add_mod_left]
  let σinv : Multiplicative (ZMod (p ^ 2)) → Multiplicative (ZMod (p ^ 2)) := fun x =>
    let v := (Multiplicative.toAdd x).val
    Multiplicative.ofAdd (((v % p) + p * (((p + 1) / 2) * (v / p)) : ℕ) : ZMod (p ^ 2))
  have hσ_val : ∀ k : ℕ, ∀ a b : ℕ, a < p →
      (((a + p * (k * b) : ℕ) : ZMod (p ^ 2)).val % p = a) ∧
      (((a + p * (k * b) : ℕ) : ZMod (p ^ 2)).val / p = (k * b) % p) := by
    intro k a b ha
    rw [ZMod.val_natCast]
    have hmod : (a + p * (k * b)) % (p ^ 2) = a + p * ((k * b) % p) := by
      have hdiv : k * b = (k * b) % p + p * ((k * b) / p) := (Nat.mod_add_div (k * b) p).symm
      have hlt : a + p * ((k * b) % p) < p ^ 2 := by
        have hm : (k * b) % p < p := Nat.mod_lt _ hp0
        nlinarith
      calc (a + p * (k * b)) % (p ^ 2)
          = (a + p * ((k * b) % p) + p ^ 2 * ((k * b) / p)) % (p ^ 2) := by
            congr 1; (conv_lhs => rw [hdiv]); ring
        _ = (a + p * ((k * b) % p)) % (p ^ 2) := Nat.add_mul_mod_self_left _ _ _
        _ = a + p * ((k * b) % p) := Nat.mod_eq_of_lt hlt
    rw [hmod]
    constructor
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · rw [Nat.add_mul_div_left _ _ hp0, Nat.div_eq_of_lt ha, zero_add]
  have hσ_left : Function.LeftInverse σinv σfun := by
    intro x
    apply Multiplicative.toAdd.injective
    dsimp [σfun, σinv]
    set v := (Multiplicative.toAdd x).val
    have ha : v % p < p := Nat.mod_lt _ hp0
    have h := hσ_val 2 (v % p) (v / p) ha
    rw [h.1, h.2]
    have hvb : v / p < p := by
      have hvlt : v < p ^ 2 := ZMod.val_lt _
      rw [sq] at hvlt
      exact Nat.div_lt_of_lt_mul hvlt
    have hmul : (((p + 1) / 2) * ((2 * (v / p)) % p)) % p = v / p := by
      calc (((p + 1) / 2) * ((2 * (v / p)) % p)) % p
          = (((p + 1) / 2) * (2 * (v / p))) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((2 * ((p + 1) / 2)) * (v / p)) % p := by ring_nf
        _ = (1 * (v / p)) % p := by rw [Nat.mul_mod, h2inv, ← Nat.mul_mod]
        _ = v / p := by rw [one_mul, Nat.mod_eq_of_lt hvb]
    have hvalEq : (((v % p + p * (((p + 1) / 2) * ((2 * (v / p)) % p)) : ℕ) : ZMod (p ^ 2))).val = v := by
      have h' := hσ_val ((p + 1) / 2) (v % p) ((2 * (v / p)) % p) ha
      have hdiv := Nat.mod_add_div (((v % p + p * (((p + 1) / 2) * ((2 * (v / p)) % p)) : ℕ) : ZMod (p ^ 2))).val p
      rw [h'.1, h'.2, hmul, Nat.mod_add_div] at hdiv
      exact hdiv.symm
    exact ZMod.val_injective _ hvalEq
  have hσ_right : Function.RightInverse σinv σfun := by
    intro x
    apply Multiplicative.toAdd.injective
    dsimp [σfun, σinv]
    set v := (Multiplicative.toAdd x).val
    have ha : v % p < p := Nat.mod_lt _ hp0
    have h := hσ_val ((p + 1) / 2) (v % p) (v / p) ha
    rw [h.1, h.2]
    have hvb : v / p < p := by
      have hvlt : v < p ^ 2 := ZMod.val_lt _
      rw [sq] at hvlt
      exact Nat.div_lt_of_lt_mul hvlt
    have hmul : (2 * ((((p + 1) / 2) * (v / p)) % p)) % p = v / p := by
      calc (2 * ((((p + 1) / 2) * (v / p)) % p)) % p
          = (2 * (((p + 1) / 2) * (v / p))) % p := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = ((2 * ((p + 1) / 2)) * (v / p)) % p := by ring_nf
        _ = (1 * (v / p)) % p := by rw [Nat.mul_mod, h2inv, ← Nat.mul_mod]
        _ = v / p := by rw [one_mul, Nat.mod_eq_of_lt hvb]
    have hvalEq : (((v % p + p * (2 * ((((p + 1) / 2) * (v / p)) % p)) : ℕ) : ZMod (p ^ 2))).val = v := by
      have h' := hσ_val 2 (v % p) ((((p + 1) / 2) * (v / p)) % p) ha
      have hdiv := Nat.mod_add_div (((v % p + p * (2 * ((((p + 1) / 2) * (v / p)) % p)) : ℕ) : ZMod (p ^ 2))).val p
      rw [h'.1, h'.2, hmul, Nat.mod_add_div] at hdiv
      exact hdiv.symm
    exact ZMod.val_injective _ hvalEq
  have hπ_σ : ∀ x, π (Multiplicative.toAdd (σfun x)) = π (Multiplicative.toAdd x) := by
    intro x
    dsimp [σfun]
    rw [hcast_mod, hcast_mod]
    have ha : (Multiplicative.toAdd x).val % p < p := Nat.mod_lt _ hp0
    rw [(hσ_val 2 _ _ ha).1]
  have hσ_diff : ∀ x y, π (Multiplicative.toAdd (x⁻¹ * y)) = 0 →
      Multiplicative.toAdd ((σfun x)⁻¹ * σfun y) = 2 * Multiplicative.toAdd (x⁻¹ * y) := by
    intro x y h0
    set vx := (Multiplicative.toAdd x).val
    set vy := (Multiplicative.toAdd y).val
    have hxy_mod : vx % p = vy % p := by
      have h1 : π (Multiplicative.toAdd y) = π (Multiplicative.toAdd x) := by
        rw [toAdd_mul, toAdd_inv, map_add, map_neg] at h0
        exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h0)
      rw [hcast_mod, hcast_mod] at h1
      have h2 := congrArg ZMod.val h1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0),
          Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)] at h2
      exact h2.symm
    have hx_eq : Multiplicative.toAdd x = ((vx % p : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((vx / p : ℕ) : ZMod (p ^ 2)) := by
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x)]
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    have hy_eq : Multiplicative.toAdd y = ((vy % p : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * ((vy / p : ℕ) : ZMod (p ^ 2)) := by
      rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd y)]
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    have hx_s : Multiplicative.toAdd (σfun x) =
        ((vx % p : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (2 * ((vx / p : ℕ) : ZMod (p ^ 2))) := by
      dsimp [σfun]; push_cast; rfl
    have hy_s : Multiplicative.toAdd (σfun y) =
        ((vy % p : ℕ) : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) * (2 * ((vy / p : ℕ) : ZMod (p ^ 2))) := by
      dsimp [σfun]; push_cast; rfl
    simp only [toAdd_mul, toAdd_inv]
    rw [hx_s, hy_s, hx_eq, hy_eq, hxy_mod]
    ring
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have : p ≤ 2 := Nat.le_of_dvd (by omega) this
    omega
  have h2p_mul : ∀ z : ZMod (p ^ 2), π z = 0 →
      (2 * z = (2 * p : ZMod (p ^ 2)) ↔ z = (p : ZMod (p ^ 2))) ∧
      (2 * z = -(2 * p : ZMod (p ^ 2)) ↔ z = -(p : ZMod (p ^ 2))) := by
    intro z hz
    have hzdvd : p ∣ z.val := by
      rw [hcast_mod] at hz
      have h1 := congrArg ZMod.val hz
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0), ZMod.val_zero] at h1
      exact Nat.dvd_of_mod_eq_zero h1
    rcases hzdvd with ⟨k, hk⟩
    have hz_eq : z = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
      rw [← ZMod.natCast_zmod_val z, hk]; push_cast; rfl
    have h_iff : ∀ a b : ZMod (p ^ 2),
        (p : ZMod (p ^ 2)) * (2 * a) = (p : ZMod (p ^ 2)) * (2 * b) ↔
        (p : ZMod (p ^ 2)) * a = (p : ZMod (p ^ 2)) * b := by
      intro a b
      constructor
      · intro h
        have h' : (2 * (a - b)) * (p : ZMod (p ^ 2)) = 0 := by linear_combination h
        have hval : p ^ 2 ∣ ((2 * (a - b)).val * p) := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast; rw [ZMod.natCast_zmod_val]; exact h'
        have hdvd : p ∣ (2 * (a - b)).val := by
          rcases hval with ⟨q, hq⟩
          exact ⟨q, by nlinarith⟩
        have h0p : π (2 * (a - b)) = 0 := by
          rw [hcast_mod, Nat.mod_eq_zero_of_dvd hdvd]; simp
        rw [map_mul, map_ofNat] at h0p
        have h0p' : π (a - b) = 0 := (mul_eq_zero.mp h0p).resolve_left h2ne
        have hdvd' : p ∣ (a - b).val := by
          rw [hcast_mod] at h0p'
          have h1 := congrArg ZMod.val h0p'
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0), ZMod.val_zero] at h1
          exact Nat.dvd_of_mod_eq_zero h1
        rcases hdvd' with ⟨m, hm⟩
        have hab : (p : ZMod (p ^ 2)) * (a - b) = 0 := by
          rw [← ZMod.natCast_zmod_val (a - b), hm]
          have : ((p * (p * m) : ℕ) : ZMod (p ^ 2)) = 0 := by
            rw [ZMod.natCast_eq_zero_iff, sq]; exact ⟨m, by ring⟩
          simpa [Nat.cast_mul, mul_assoc] using this
        linear_combination hab
      · intro h; linear_combination 2 * h
    rw [hz_eq]
    constructor
    · simpa [mul_comm, mul_left_comm, mul_assoc] using h_iff (k : ZMod (p ^ 2)) 1
    · simpa [mul_comm, mul_left_comm, mul_assoc] using h_iff (k : ZMod (p ^ 2)) (-1)
  let eIso : cay S ≃g cay T :=
    { toEquiv := ⟨σfun, σinv, hσ_left, hσ_right⟩
      map_rel_iff' := by
        intro x y
        dsimp
        rw [cay_adj_iff hSinv hS1, cay_adj_iff hTinv hT1, hS_iff, hT_iff]
        have hπeq : π (Multiplicative.toAdd ((σfun x)⁻¹ * σfun y)) = π (Multiplicative.toAdd (x⁻¹ * y)) := by
          simp only [toAdd_mul, toAdd_inv, map_add, map_neg, hπ_σ]
        by_cases h0 : π (Multiplicative.toAdd (x⁻¹ * y)) = 0
        · have h0' : π (Multiplicative.toAdd ((σfun x)⁻¹ * σfun y)) = 0 := hπeq.trans h0
          rw [h0, h0', hσ_diff x y h0]
          have h10 : (0 : ZMod p) ≠ 1 := zero_ne_one
          have hm10 : (0 : ZMod p) ≠ -1 := by intro h; exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrArg Neg.neg h.symm)
          simp only [h10, hm10, false_or]
          have hm := h2p_mul _ h0
          rw [hm.1, hm.2]
        · have hne_p : ∀ c : ZMod (p ^ 2), ∀ k : ZMod (p ^ 2),
              π c ≠ 0 → c ≠ k * (p : ZMod (p ^ 2)) := by
            intro c k hne hc
            apply hne
            rw [hc, map_mul, map_natCast, ZMod.natCast_self, mul_zero]
          have h0' : π (Multiplicative.toAdd ((σfun x)⁻¹ * σfun y)) ≠ 0 := by rw [hπeq]; exact h0
          have hs1 : Multiplicative.toAdd (x⁻¹ * y) ≠ (p : ZMod (p ^ 2)) := by
            simpa using hne_p _ 1 h0
          have hs2 : Multiplicative.toAdd (x⁻¹ * y) ≠ -(p : ZMod (p ^ 2)) := by
            simpa using hne_p _ (-1) h0
          have ht1 : Multiplicative.toAdd ((σfun x)⁻¹ * σfun y) ≠ (2 * p : ZMod (p ^ 2)) :=
            hne_p _ 2 h0'
          have ht2 : Multiplicative.toAdd ((σfun x)⁻¹ * σfun y) ≠ -(2 * p : ZMod (p ^ 2)) := by
            simpa using hne_p _ (-2) h0'
          simp only [hπeq, hs1, hs2, ht1, ht2, or_false] }
  -- Prove no `φ : Aut` maps `S` to `T`
  refine not_isCI_of_witness f hf S T hSinv hTinv hS1 hT1 hSgen hTgen eIso ?_
  intro φ hφ
  set r : ZMod (p ^ 2) := Multiplicative.toAdd (φ (Multiplicative.ofAdd 1))
  have hφ_mul : ∀ n : ℕ, Multiplicative.toAdd (φ (Multiplicative.ofAdd (n : ZMod (p ^ 2)))) = (n : ZMod (p ^ 2)) * r := by
    intro n
    have h1 : Multiplicative.ofAdd (n : ZMod (p ^ 2)) = (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ n := by
      apply Multiplicative.toAdd.injective; simp [toAdd_pow]
    rw [h1, map_pow, toAdd_pow, nsmul_eq_mul]
  have hrT : φ (Multiplicative.ofAdd 1) ∈ T := by
    rw [← hφ]; exact ⟨Multiplicative.ofAdd 1, by rw [hS_iff]; simp, rfl⟩
  have hπr_ne : π r ≠ 0 := by
    intro h0
    -- If `π r = 0`, then `p * r = 0`, contradicting injectivity of `φ`
    have hdvd : p ∣ r.val := by
      rw [hcast_mod] at h0
      have h1 := congrArg ZMod.val h0
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0), ZMod.val_zero] at h1
      exact Nat.dvd_of_mod_eq_zero h1
    rcases hdvd with ⟨k, hk⟩
    have hpr : (p : ZMod (p ^ 2)) * r = 0 := by
      rw [← ZMod.natCast_zmod_val r, hk]
      have : ((p * (p * k) : ℕ) : ZMod (p ^ 2)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, sq]; exact ⟨k, by ring⟩
      simpa [Nat.cast_mul, mul_assoc] using this
    have hφp : φ (Multiplicative.ofAdd (p : ZMod (p ^ 2))) = 1 := by
      apply Multiplicative.toAdd.injective
      rw [hφ_mul p, hpr, toAdd_one]
    have hp0' : (p : ZMod (p ^ 2)) = 0 := by
      have := φ.injective (hφp.trans (map_one φ).symm)
      exact congrArg Multiplicative.toAdd this
    have : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0'
    have : p ^ 2 ≤ p := Nat.le_of_dvd hp0 this
    nlinarith
  have hπr_pm : π r = 1 ∨ π r = -1 := by
    rw [hT_iff] at hrT
    rcases hrT with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; apply hπr_ne; dsimp only [r]; rw [h, map_mul, map_natCast, ZMod.natCast_self, mul_zero]
    · exfalso; apply hπr_ne; dsimp only [r]; rw [h, map_neg, map_mul, map_natCast, ZMod.natCast_self, mul_zero, neg_zero]
  have hφp_T : φ (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ∈ T := by
    rw [← hφ]; exact ⟨Multiplicative.ofAdd (p : ZMod (p ^ 2)), by rw [hS_iff]; simp, rfl⟩
  have hpr_pm : (p : ZMod (p ^ 2)) * r = (p : ZMod (p ^ 2)) ∨ (p : ZMod (p ^ 2)) * r = -(p : ZMod (p ^ 2)) := by
    rcases hπr_pm with h1 | hm1
    · left
      have h0 : π (r - 1) = 0 := by rw [map_sub, map_one, h1, sub_self]
      have hdvd : p ∣ (r - 1).val := by
        rw [hcast_mod] at h0
        have h' := congrArg ZMod.val h0
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0), ZMod.val_zero] at h'
        exact Nat.dvd_of_mod_eq_zero h'
      rcases hdvd with ⟨k, hk⟩
      have : (p : ZMod (p ^ 2)) * (r - 1) = 0 := by
        rw [← ZMod.natCast_zmod_val (r - 1), hk]
        have : ((p * (p * k) : ℕ) : ZMod (p ^ 2)) = 0 := by
          rw [ZMod.natCast_eq_zero_iff, sq]; exact ⟨k, by ring⟩
        simpa [Nat.cast_mul, mul_assoc] using this
      linear_combination this
    · right
      have h0 : π (r + 1) = 0 := by rw [map_add, map_one, hm1, neg_add_cancel]
      have hdvd : p ∣ (r + 1).val := by
        rw [hcast_mod] at h0
        have h' := congrArg ZMod.val h0
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0), ZMod.val_zero] at h'
        exact Nat.dvd_of_mod_eq_zero h'
      rcases hdvd with ⟨k, hk⟩
      have : (p : ZMod (p ^ 2)) * (r + 1) = 0 := by
        rw [← ZMod.natCast_zmod_val (r + 1), hk]
        have : ((p * (p * k) : ℕ) : ZMod (p ^ 2)) = 0 := by
          rw [ZMod.natCast_eq_zero_iff, sq]; exact ⟨k, by ring⟩
        simpa [Nat.cast_mul, mul_assoc] using this
      linear_combination this
  rw [hT_iff, hφ_mul p] at hφp_T
  have hπpr : π ((p : ZMod (p ^ 2)) * r) = 0 := by
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  rw [hπpr] at hφp_T
  have h10 : (0 : ZMod p) ≠ 1 := zero_ne_one
  have hm10 : (0 : ZMod p) ≠ -1 := by intro h; exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrArg Neg.neg h.symm)
  simp only [h10, hm10, false_or] at hφp_T
  -- Now `(p : ZMod (p^2)) * r ∈ {±p}` AND `∈ {±2p}`, impossible since `p ≥ 5`!
  rcases hpr_pm with h1 | h1 <;> rcases hφp_T with h2 | h2
  · have hEq : (p : ZMod (p ^ 2)) = 0 := by linear_combination h1 - h2
    have : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hEq
    have : p ^ 2 ≤ p := Nat.le_of_dvd hp0 this
    nlinarith
  · have hEq : ((3 * p : ℕ) : ZMod (p ^ 2)) = 0 := by push_cast; linear_combination h2 - h1
    have : p ^ 2 ∣ 3 * p := (ZMod.natCast_eq_zero_iff (3 * p) (p ^ 2)).mp hEq
    have : p ^ 2 ≤ 3 * p := Nat.le_of_dvd (by omega) this
    nlinarith
  · have hEq : ((3 * p : ℕ) : ZMod (p ^ 2)) = 0 := by push_cast; linear_combination h1 - h2
    have : p ^ 2 ∣ 3 * p := (ZMod.natCast_eq_zero_iff (3 * p) (p ^ 2)).mp hEq
    have : p ^ 2 ≤ 3 * p := Nat.le_of_dvd (by omega) this
    nlinarith
  · have hEq : (p : ZMod (p ^ 2)) = 0 := by linear_combination h2 - h1
    have : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hEq
    have : p ^ 2 ≤ p := Nat.le_of_dvd hp0 this
    nlinarith

/-- Witness 2: `Multiplicative (ZMod 27)` is not CI. -/
lemma witness_zmod_27 {G : Type} [Group G]
    (f : Multiplicative (ZMod 27) →* G) (hf : Function.Injective f) : ¬ IsCI G := by
  let S : Set (Multiplicative (ZMod 27)) :=
    {x | (Multiplicative.toAdd x).val % 9 = 1 ∨ (Multiplicative.toAdd x).val % 9 = 8 ∨
         Multiplicative.toAdd x = 3 ∨ Multiplicative.toAdd x = 24}
  let T : Set (Multiplicative (ZMod 27)) :=
    {x | (Multiplicative.toAdd x).val % 9 = 1 ∨ (Multiplicative.toAdd x).val % 9 = 8 ∨
         Multiplicative.toAdd x = 12 ∨ Multiplicative.toAdd x = 15}
  let σ : Multiplicative (ZMod 27) → Multiplicative (ZMod 27) := fun x =>
    let v := (Multiplicative.toAdd x).val
    Multiplicative.ofAdd (((v % 3) + 3 * ((4 * (v / 3)) % 9) : ℕ) : ZMod 27)
  let σi : Multiplicative (ZMod 27) → Multiplicative (ZMod 27) := fun x =>
    let v := (Multiplicative.toAdd x).val
    Multiplicative.ofAdd (((v % 3) + 3 * ((7 * (v / 3)) % 9) : ℕ) : ZMod 27)
  have hSinv : S⁻¹ = S := by
    ext x
    simp only [Set.mem_inv, S, Set.mem_ofPred_eq]
    revert x; decide
  have hTinv : T⁻¹ = T := by
    ext x
    simp only [Set.mem_inv, T, Set.mem_ofPred_eq]
    revert x; decide
  have hS1 : (1 : Multiplicative (ZMod 27)) ∉ S := by simp only [S, Set.mem_ofPred_eq]; decide
  have hT1 : (1 : Multiplicative (ZMod 27)) ∉ T := by simp only [T, Set.mem_ofPred_eq]; decide
  have hgen1 : ∀ U : Set (Multiplicative (ZMod 27)),
      Multiplicative.ofAdd (1 : ZMod 27) ∈ U → Subgroup.closure U = ⊤ := by
    intro U h1U
    rw [eq_top_iff]
    intro x _
    have hx : x = (Multiplicative.ofAdd (1 : ZMod 27)) ^ (Multiplicative.toAdd x).val := by
      apply Multiplicative.toAdd.injective
      simp [toAdd_pow]
    rw [hx]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure h1U) _
  have hSgen : Subgroup.closure S = ⊤ := hgen1 S (by simp only [S, Set.mem_ofPred_eq]; decide)
  have hTgen : Subgroup.closure T = ⊤ := hgen1 T (by simp only [T, Set.mem_ofPred_eq]; decide)
  have hL : Function.LeftInverse σi σ := by decide
  have hR : Function.RightInverse σi σ := by decide
  have hmap : ∀ x y : Multiplicative (ZMod 27), (σ x)⁻¹ * σ y ∈ T ↔ x⁻¹ * y ∈ S := by simp only [S, T, Set.mem_ofPred_eq]; decide
  let eIso : cay S ≃g cay T :=
    { toEquiv := ⟨σ, σi, hL, hR⟩
      map_rel_iff' := by
        intro x y
        dsimp
        rw [cay_adj_iff hSinv hS1, cay_adj_iff hTinv hT1]
        exact hmap x y }
  refine not_isCI_of_witness f hf S T hSinv hTinv hS1 hT1 hSgen hTgen eIso ?_
  intro φ hφ
  set r : ZMod 27 := Multiplicative.toAdd (φ (Multiplicative.ofAdd 1))
  have hφ_mul : ∀ n : ℕ, Multiplicative.toAdd (φ (Multiplicative.ofAdd (n : ZMod 27))) = (n : ZMod 27) * r := by
    intro n
    have h1 : Multiplicative.ofAdd (n : ZMod 27) = (Multiplicative.ofAdd (1 : ZMod 27)) ^ n := by
      apply Multiplicative.toAdd.injective; simp [toAdd_pow]
    rw [h1, map_pow, toAdd_pow, nsmul_eq_mul]
  have hrT : φ (Multiplicative.ofAdd 1) ∈ T := by
    rw [← hφ]; exact ⟨Multiplicative.ofAdd 1, by simp only [S, Set.mem_ofPred_eq]; decide, rfl⟩
  have h3rT : φ (Multiplicative.ofAdd (3 : ZMod 27)) ∈ T := by
    rw [← hφ]; exact ⟨Multiplicative.ofAdd 3, by simp only [S, Set.mem_ofPred_eq]; decide, rfl⟩
  have h3r : Multiplicative.toAdd (φ (Multiplicative.ofAdd (3 : ZMod 27))) = 3 * r := hφ_mul 3
  -- Finite check over all `r : ZMod 27`!
  have hfin : ∀ r : ZMod 27,
      (Multiplicative.ofAdd r ∈ T ∧ Multiplicative.ofAdd (3 * r) ∈ T) → False := by simp only [T, Set.mem_ofPred_eq]; decide
  exact hfin r ⟨by simpa [r] using hrT, by simpa [← h3r] using h3rT⟩

/-- Witness 3: `Multiplicative (ZMod 9 × ZMod 3)` is not CI. -/
lemma witness_zmod_9_3 {G : Type} [Group G]
    (f : Multiplicative (ZMod 9 × ZMod 3) →* G) (hf : Function.Injective f) : ¬ IsCI G := by
  let S : Set (Multiplicative (ZMod 9 × ZMod 3)) :=
    {x | (Multiplicative.toAdd x).1.val % 3 ≠ 0 ∨ Multiplicative.toAdd x = (3, 0) ∨ Multiplicative.toAdd x = (6, 0)}
  let T : Set (Multiplicative (ZMod 9 × ZMod 3)) :=
    {x | (Multiplicative.toAdd x).1.val % 3 ≠ 0 ∨ Multiplicative.toAdd x = (0, 1) ∨ Multiplicative.toAdd x = (0, 2)}
  let σ : Multiplicative (ZMod 9 × ZMod 3) → Multiplicative (ZMod 9 × ZMod 3) := fun x =>
    let p := Multiplicative.toAdd x
    Multiplicative.ofAdd ((((p.1.val % 3) + 3 * p.2.val : ℕ) : ZMod 9), ((p.1.val / 3 : ℕ) : ZMod 3))
  have hSinv : S⁻¹ = S := by ext x; simp only [Set.mem_inv, S, Set.mem_ofPred_eq]; revert x; decide
  have hTinv : T⁻¹ = T := by ext x; simp only [Set.mem_inv, T, Set.mem_ofPred_eq]; revert x; decide
  have hS1 : (1 : Multiplicative (ZMod 9 × ZMod 3)) ∉ S := by simp only [S, Set.mem_ofPred_eq]; decide
  have hT1 : (1 : Multiplicative (ZMod 9 × ZMod 3)) ∉ T := by simp only [T, Set.mem_ofPred_eq]; decide
  have hgen : ∀ U : Set (Multiplicative (ZMod 9 × ZMod 3)),
      Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3)) ∈ U →
      Multiplicative.ofAdd ((1 : ZMod 9), (1 : ZMod 3)) ∈ U →
      Subgroup.closure U = ⊤ := by
    intro U h10 h11
    have h01 : Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3)) ∈ Subgroup.closure U := by
      have : Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3)) =
          (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3)))⁻¹ * Multiplicative.ofAdd ((1 : ZMod 9), (1 : ZMod 3)) := by
        apply Multiplicative.toAdd.injective; simp
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure h10)) (Subgroup.subset_closure h11)
    rw [eq_top_iff]
    intro x _
    have hx : x = (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3))) ^ (Multiplicative.toAdd x).1.val *
                  (Multiplicative.ofAdd ((0 : ZMod 9), (1 : ZMod 3))) ^ (Multiplicative.toAdd x).2.val := by
      apply Multiplicative.toAdd.injective
      ext <;> simp [toAdd_mul, toAdd_pow]
    rw [hx]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure h10) _)
      (Subgroup.pow_mem _ h01 _)
  have hSgen : Subgroup.closure S = ⊤ := hgen S (by simp only [S, Set.mem_ofPred_eq]; decide) (by simp only [S, Set.mem_ofPred_eq]; decide)
  have hTgen : Subgroup.closure T = ⊤ := hgen T (by simp only [T, Set.mem_ofPred_eq]; decide) (by simp only [T, Set.mem_ofPred_eq]; decide)
  have hInv : Function.LeftInverse σ σ := by decide
  have hmap : ∀ x y : Multiplicative (ZMod 9 × ZMod 3), (σ x)⁻¹ * σ y ∈ T ↔ x⁻¹ * y ∈ S := by simp only [S, T, Set.mem_ofPred_eq]; decide
  let eIso : cay S ≃g cay T :=
    { toEquiv := ⟨σ, σ, hInv, hInv⟩
      map_rel_iff' := by
        intro x y
        dsimp
        rw [cay_adj_iff hSinv hS1, cay_adj_iff hTinv hT1]
        exact hmap x y }
  refine not_isCI_of_witness f hf S T hSinv hTinv hS1 hT1 hSgen hTgen eIso ?_
  intro φ hφ
  have h3 : (Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3))) =
      (Multiplicative.ofAdd ((1 : ZMod 9), (0 : ZMod 3))) ^ 3 := by decide
  have hmem : φ (Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3))) ∈ T := by
    rw [← hφ]; exact ⟨Multiplicative.ofAdd ((3 : ZMod 9), (0 : ZMod 3)), by simp only [S, Set.mem_ofPred_eq]; decide, rfl⟩
  rw [h3, map_pow] at hmem
  have hno3 : ∀ y : Multiplicative (ZMod 9 × ZMod 3), y ^ 3 ∉ T := by simp only [T, Set.mem_ofPred_eq]; decide
  exact hno3 _ hmem

/-- Witness 4: `GenDih (ZMod 3 × ZMod 3 × ZMod 3)` is not CI. -/
lemma witness_dih_3_cube {G : Type} [Group G]
    (f : GenDih (ZMod 3 × ZMod 3 × ZMod 3) →* G) (hf : Function.Injective f) : ¬ IsCI G := by
  let S : Set (GenDih (ZMod 3 × ZMod 3 × ZMod 3)) :=
    {g | g.flip = true ∧ g.val.2.2 = g.val.1 * g.val.2.1}
  let T : Set (GenDih (ZMod 3 × ZMod 3 × ZMod 3)) :=
    {g | g.flip = true ∧ g.val.2.2 = g.val.1 ^ 2 + g.val.2.1 ^ 2}
  let σ : GenDih (ZMod 3 × ZMod 3 × ZMod 3) → GenDih (ZMod 3 × ZMod 3 × ZMod 3) := fun g =>
    let (x, y, z) := g.val
    if g.flip then ⟨true, (x, y, z - x * y + x ^ 2 + y ^ 2)⟩
    else ⟨false, (-y, -x, z + x * y - x ^ 2 - y ^ 2)⟩
  let σi : GenDih (ZMod 3 × ZMod 3 × ZMod 3) → GenDih (ZMod 3 × ZMod 3 × ZMod 3) := fun g =>
    let (x, y, z) := g.val
    if g.flip then ⟨true, (x, y, z + x * y - x ^ 2 - y ^ 2)⟩
    else ⟨false, (-y, -x, z - x * y + x ^ 2 + y ^ 2)⟩
  have hSinv : S⁻¹ = S := by
    ext ⟨fl, x, y, z⟩
    cases fl <;> simp [S]
  have hTinv : T⁻¹ = T := by
    ext ⟨fl, x, y, z⟩
    cases fl <;> simp [T]
  have hS1 : (1 : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∉ S := by
    simp [S]
  have hT1 : (1 : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∉ T := by
    simp [T]
  have hgen : ∀ U : Set (GenDih (ZMod 3 × ZMod 3 × ZMod 3)),
      ⟨true, (0, 0, 0)⟩ ∈ U →
      ⟨false, (1, 0, 0)⟩ ∈ Subgroup.closure U →
      ⟨false, (0, 1, 0)⟩ ∈ Subgroup.closure U →
      ⟨false, (0, 0, 1)⟩ ∈ Subgroup.closure U →
      Subgroup.closure U = ⊤ := by
    intro U h0 hx hy hz
    rw [eq_top_iff]
    rintro ⟨fl, a, b, c⟩ _
    have hfalse : ⟨false, (a, b, c)⟩ ∈ Subgroup.closure U := by
      have heq : (⟨false, (a, b, c)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) =
          ⟨false, (1, 0, 0)⟩ ^ a.val * (⟨false, (0, 1, 0)⟩ ^ b.val * ⟨false, (0, 0, 1)⟩ ^ c.val) := by
        rw [genDih_false_pow, genDih_false_pow, genDih_false_pow]
        apply GenDih.ext <;> simp [Prod.smul_mk, nsmul_eq_mul]
      rw [heq]
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hx _)
        (Subgroup.mul_mem _ (Subgroup.pow_mem _ hy _) (Subgroup.pow_mem _ hz _))
    cases fl
    · exact hfalse
    · have heq : (⟨true, (a, b, c)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) =
          ⟨false, (a, b, c)⟩ * ⟨true, (0, 0, 0)⟩ := by
        apply GenDih.ext <;> simp [HMul.hMul, Mul.mul]
      rw [heq]
      exact Subgroup.mul_mem _ hfalse (Subgroup.subset_closure h0)
  have hSgen : Subgroup.closure S = ⊤ := by
    have h0 : (⟨true, (0, 0, 0)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∈ S := by simp [S]
    have hx : (⟨false, (1, 0, 0)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∈ Subgroup.closure S := by
      have : (⟨false, (1, 0, 0)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) =
          ⟨true, (1, 0, 0)⟩ * ⟨true, (0, 0, 0)⟩ := by apply GenDih.ext <;> simp [HMul.hMul, Mul.mul]
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp [S])) (Subgroup.subset_closure h0)
    have hy : (⟨false, (0, 1, 0)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∈ Subgroup.closure S := by
      have : (⟨false, (0, 1, 0)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) =
          ⟨true, (0, 1, 0)⟩ * ⟨true, (0, 0, 0)⟩ := by apply GenDih.ext <;> simp [HMul.hMul, Mul.mul]
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp [S])) (Subgroup.subset_closure h0)
    have hz : (⟨false, (0, 0, 1)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∈ Subgroup.closure S := by
      have h111 : (⟨false, (1, 1, 1)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∈ Subgroup.closure S := by
        have : (⟨false, (1, 1, 1)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) =
            ⟨true, (1, 1, 1)⟩ * ⟨true, (0, 0, 0)⟩ := by apply GenDih.ext <;> simp [HMul.hMul, Mul.mul]
        rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp [S])) (Subgroup.subset_closure h0)
      have : (⟨false, (0, 0, 1)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) =
          ⟨false, (1, 1, 1)⟩ * (⟨false, (1, 0, 0)⟩⁻¹ * ⟨false, (0, 1, 0)⟩⁻¹) := by
        apply GenDih.ext <;> simp [HMul.hMul, Mul.mul, Inv.inv]
      rw [this]
      exact Subgroup.mul_mem _ h111 (Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) (Subgroup.inv_mem _ hy))
    exact hgen S h0 hx hy hz
  have hTgen : Subgroup.closure T = ⊤ := by
    have h0 : (⟨true, (0, 0, 0)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∈ T := by simp [T]
    have h101 : (⟨false, (1, 0, 1)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∈ Subgroup.closure T := by
      have : (⟨false, (1, 0, 1)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) =
          ⟨true, (1, 0, 1)⟩ * ⟨true, (0, 0, 0)⟩ := by apply GenDih.ext <;> simp [HMul.hMul, Mul.mul]
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp [T])) (Subgroup.subset_closure h0)
    have h201 : (⟨false, (2, 0, 1)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∈ Subgroup.closure T := by
      have : (⟨false, (2, 0, 1)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) =
          ⟨true, (2, 0, 1)⟩ * ⟨true, (0, 0, 0)⟩ := by apply GenDih.ext <;> simp [HMul.hMul, Mul.mul]
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp [T]; decide)) (Subgroup.subset_closure h0)
    have h011 : (⟨false, (0, 1, 1)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∈ Subgroup.closure T := by
      have : (⟨false, (0, 1, 1)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) =
          ⟨true, (0, 1, 1)⟩ * ⟨true, (0, 0, 0)⟩ := by apply GenDih.ext <;> simp [HMul.hMul, Mul.mul]
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp [T])) (Subgroup.subset_closure h0)
    have hz : (⟨false, (0, 0, 1)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∈ Subgroup.closure T := by
      have : (⟨false, (0, 0, 1)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) =
          (⟨false, (1, 0, 1)⟩ * ⟨false, (2, 0, 1)⟩)⁻¹ := by
        apply GenDih.ext; · rfl
        · simp; decide
      rw [this]; exact Subgroup.inv_mem _ (Subgroup.mul_mem _ h101 h201)
    have hx : (⟨false, (1, 0, 0)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∈ Subgroup.closure T := by
      have : (⟨false, (1, 0, 0)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) =
          ⟨false, (1, 0, 1)⟩ * ⟨false, (0, 0, 1)⟩⁻¹ := by
        apply GenDih.ext <;> simp [HMul.hMul, Mul.mul, Inv.inv]
      rw [this]; exact Subgroup.mul_mem _ h101 (Subgroup.inv_mem _ hz)
    have hy : (⟨false, (0, 1, 0)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) ∈ Subgroup.closure T := by
      have : (⟨false, (0, 1, 0)⟩ : GenDih (ZMod 3 × ZMod 3 × ZMod 3)) =
          ⟨false, (0, 1, 1)⟩ * ⟨false, (0, 0, 1)⟩⁻¹ := by
        apply GenDih.ext <;> simp [HMul.hMul, Mul.mul, Inv.inv]
      rw [this]; exact Subgroup.mul_mem _ h011 (Subgroup.inv_mem _ hz)
    exact hgen T h0 hx hy hz
  have hL : Function.LeftInverse σi σ := by
    rintro ⟨fl, x, y, z⟩
    cases fl <;> apply GenDih.ext <;> simp [σ, σi] <;> ring
  have hR : Function.RightInverse σi σ := by
    rintro ⟨fl, x, y, z⟩
    cases fl <;> apply GenDih.ext <;> simp [σ, σi] <;> ring
  have hmap : ∀ g1 g2 : GenDih (ZMod 3 × ZMod 3 × ZMod 3), (σ g1)⁻¹ * σ g2 ∈ T ↔ g1⁻¹ * g2 ∈ S := by
    rintro ⟨f1, x1, y1, z1⟩ ⟨f2, x2, y2, z2⟩
    cases f1 <;> cases f2
    · simp [σ, S, T]
    · simp only [σ, genDih_inv_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.bne_true, Bool.not_false,
        Set.mem_ofPred_eq, S, T, true_and, Prod.mk_sub_mk]
      have hchar : (3 : ZMod 3) = 0 := rfl
      have hdiff : (z2 - x2 * y2 + x2 ^ 2 + y2 ^ 2 - (z1 + x1 * y1 - x1 ^ 2 - y1 ^ 2)) -
          ((x2 - -y1) ^ 2 + (y2 - -x1) ^ 2) - ((z2 - z1) - (x2 - x1) * (y2 - y1)) =
          -3 * (x1 * y2 + y1 * x2) := by ring
      rw [hchar, neg_zero, zero_mul] at hdiff
      constructor
      · intro h; linear_combination h - hdiff
      · intro h; linear_combination h + hdiff
    · simp only [σ, genDih_inv_mul, ↓reduceIte, Bool.false_eq_true, Bool.bne_false,
        Set.mem_ofPred_eq, S, T, true_and, Prod.mk_sub_mk]
      have hchar : (3 : ZMod 3) = 0 := rfl
      have hdiff : (z1 - x1 * y1 + x1 ^ 2 + y1 ^ 2 - (z2 + x2 * y2 - x2 ^ 2 - y2 ^ 2)) -
          ((x1 - -y2) ^ 2 + (y1 - -x2) ^ 2) - ((z1 - z2) - (x1 - x2) * (y1 - y2)) =
          -3 * (x2 * y1 + y2 * x1) := by ring
      rw [hchar, neg_zero, zero_mul] at hdiff
      constructor
      · intro h; linear_combination h - hdiff
      · intro h; linear_combination h + hdiff
    · simp [σ, S, T]
  let eIso : cay S ≃g cay T :=
    { toEquiv := ⟨σ, σi, hL, hR⟩
      map_rel_iff' := by
        intro x y
        dsimp
        rw [cay_adj_iff hSinv hS1, cay_adj_iff hTinv hT1]
        exact hmap x y }
  refine not_isCI_of_witness f hf S T hSinv hTinv hS1 hT1 hSgen hTgen eIso ?_
  intro φ hφ
  -- Three distinct elements `s1, s2, s3 ∈ S` with `s1 * s2 * s3 = s2`
  let s1 : GenDih (ZMod 3 × ZMod 3 × ZMod 3) := ⟨true, (0, 0, 0)⟩
  let s2 : GenDih (ZMod 3 × ZMod 3 × ZMod 3) := ⟨true, (1, 0, 0)⟩
  let s3 : GenDih (ZMod 3 × ZMod 3 × ZMod 3) := ⟨true, (2, 0, 0)⟩
  have hs1 : s1 ∈ S := by simp [S, s1]
  have hs2 : s2 ∈ S := by simp [S, s2]
  have hs3 : s3 ∈ S := by simp [S, s3]
  have h12 : s1 ≠ s2 := by decide
  have hrel : s1 * s2 * s3 = s2 := by decide
  have ht1 : φ s1 ∈ T := by rw [← hφ]; exact ⟨s1, hs1, rfl⟩
  have ht2 : φ s2 ∈ T := by rw [← hφ]; exact ⟨s2, hs2, rfl⟩
  have ht3 : φ s3 ∈ T := by rw [← hφ]; exact ⟨s3, hs3, rfl⟩
  have hne : φ s1 ≠ φ s2 := fun h => h12 (φ.injective h)
  have htrel : φ s1 * φ s2 * φ s3 = φ s2 := by rw [← map_mul, ← map_mul, hrel]
  rcases h1 : φ s1 with ⟨f1, x1, y1, z1⟩
  rcases h2 : φ s2 with ⟨f2, x2, y2, z2⟩
  rcases h3 : φ s3 with ⟨f3, x3, y3, z3⟩
  rw [h1] at ht1 hne htrel
  rw [h2] at ht2 hne htrel
  rw [h3] at ht3 htrel
  rcases ht1 with ⟨rfl, hz1⟩
  rcases ht2 with ⟨rfl, hz2⟩
  rcases ht3 with ⟨rfl, hz3⟩
  simp only [genDih_mul, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Bool.bne_true, Bool.not_false, Prod.mk_sub_mk, Prod.mk_add_mk, GenDih.mk.injEq, Prod.mk.injEq,
    true_and] at htrel
  rcases htrel with ⟨hx, hy, hz⟩
  have hx3 : x3 = 2 * x2 - x1 := by linear_combination hx
  have hy3 : y3 = 2 * y2 - y1 := by linear_combination hy
  dsimp only at hz1 hz2 hz3
  rw [hz1, hz2, hz3, hx3, hy3] at hz
  have hdec : ∀ a1 b1 a2 b2 : ZMod 3,
      a1 ^ 2 + b1 ^ 2 - (a2 ^ 2 + b2 ^ 2) + ((2 * a2 - a1) ^ 2 + (2 * b2 - b1) ^ 2) = a2 ^ 2 + b2 ^ 2 →
      a1 = a2 ∧ b1 = b2 := by decide
  have hxy : x1 = x2 ∧ y1 = y2 := hdec x1 y1 x2 y2 hz
  obtain ⟨hxe, hye⟩ := hxy
  have hze : z1 = z2 := by rw [hz1, hz2, hxe, hye]
  exact hne (by rw [hxe, hye, hze])

/-- Helper: generating set for `GenDih (ZMod p × ZMod p)`. -/
lemma genDih_p2_closure_top {p : ℕ} [Fact p.Prime] (U : Set (GenDih (ZMod p × ZMod p)))
    (h10 : ⟨false, (1, 0)⟩ ∈ U) (ht0 : ⟨true, (0, 0)⟩ ∈ U)
    (c : ZMod p) (ht1 : ⟨true, (c, 1)⟩ ∈ U) : Subgroup.closure U = ⊤ := by
  have h01 : (⟨false, (0, 1)⟩ : GenDih (ZMod p × ZMod p)) ∈ Subgroup.closure U := by
    have hc1 : (⟨false, (c, 1)⟩ : GenDih (ZMod p × ZMod p)) ∈ Subgroup.closure U := by
      have : (⟨false, (c, 1)⟩ : GenDih (ZMod p × ZMod p)) = ⟨true, (c, 1)⟩ * ⟨true, (0, 0)⟩ := by
        apply GenDih.ext <;> simp [HMul.hMul, Mul.mul]
      rw [this]; exact Subgroup.mul_mem _ (Subgroup.subset_closure ht1) (Subgroup.subset_closure ht0)
    have hc0 : (⟨false, (c, 0)⟩ : GenDih (ZMod p × ZMod p)) ∈ Subgroup.closure U := by
      have : (⟨false, (c, 0)⟩ : GenDih (ZMod p × ZMod p)) = ⟨false, (1, 0)⟩ ^ c.val := by
        rw [genDih_false_pow]; apply GenDih.ext <;> simp [Prod.smul_mk, nsmul_eq_mul]
      rw [this]; exact Subgroup.pow_mem _ (Subgroup.subset_closure h10) _
    have : (⟨false, (0, 1)⟩ : GenDih (ZMod p × ZMod p)) = ⟨false, (c, 1)⟩ * ⟨false, (c, 0)⟩⁻¹ := by
      apply GenDih.ext <;> simp [HMul.hMul, Mul.mul, Inv.inv]
    rw [this]; exact Subgroup.mul_mem _ hc1 (Subgroup.inv_mem _ hc0)
  rw [eq_top_iff]
  rintro ⟨fl, a, b⟩ _
  have hfalse : (⟨false, (a, b)⟩ : GenDih (ZMod p × ZMod p)) ∈ Subgroup.closure U := by
    have : (⟨false, (a, b)⟩ : GenDih (ZMod p × ZMod p)) =
        ⟨false, (1, 0)⟩ ^ a.val * ⟨false, (0, 1)⟩ ^ b.val := by
      rw [genDih_false_pow, genDih_false_pow]
      apply GenDih.ext <;> simp [Prod.smul_mk, nsmul_eq_mul]
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure h10) _)
      (Subgroup.pow_mem _ h01 _)
  cases fl
  · exact hfalse
  · have : (⟨true, (a, b)⟩ : GenDih (ZMod p × ZMod p)) = ⟨false, (a, b)⟩ * ⟨true, (0, 0)⟩ := by
      apply GenDih.ext <;> simp [HMul.hMul, Mul.mul]
    rw [this]; exact Subgroup.mul_mem _ hfalse (Subgroup.subset_closure ht0)

/-- Witness 5a: `GenDih (ZMod p × ZMod p)` is not CI when `p ≥ 5` prime and `-1` is a square mod `p`. -/
lemma witness_dih_p2_sq {G : Type} [Group G] {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hm1 : IsSquare (-1 : ZMod p))
    (f : GenDih (ZMod p × ZMod p) →* G) (hf : Function.Injective f) : ¬ IsCI G := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  -- Pick a non-square `c : ZMod p`
  have hnonsq : ∃ c : ZMod p, ¬ IsSquare c := by
    by_contra hall
    push Not at hall
    have hsurj : Function.Surjective (fun x : (ZMod p)ˣ => x ^ 2) := by
      intro y
      obtain ⟨r, hr⟩ := hall y.1
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr
      exact ⟨Units.mk0 r hr0, Units.ext (by simpa [sq] using hr.symm)⟩
    have hinj : Function.Injective (fun x : (ZMod p)ˣ => x ^ 2) :=
      (Finite.injective_iff_surjective).mpr hsurj
    have h1 : (1 : (ZMod p)ˣ) ^ 2 = (-1 : (ZMod p)ˣ) ^ 2 := by simp
    have h2 : (1 : ZMod p) = -1 := congrArg Units.val (hinj h1)
    have h20 : (2 : ZMod p) = 0 := by linear_combination h2
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have : p ≤ 2 := Nat.le_of_dvd (by omega) this
    omega
  obtain ⟨c, hc_nsq⟩ := hnonsq
  have hc0 : c ≠ 0 := by rintro rfl; exact hc_nsq ⟨0, by simp⟩
  let S : Set (GenDih (ZMod p × ZMod p)) :=
    {g | (g.flip = true ∧ g.val.1 = g.val.2 ^ 2) ∨
         (g.flip = false ∧ (g.val = (1, 0) ∨ g.val = (-1, 0)))}
  let T : Set (GenDih (ZMod p × ZMod p)) :=
    {g | (g.flip = true ∧ g.val.1 = c * g.val.2 ^ 2) ∨
         (g.flip = false ∧ (g.val = (1, 0) ∨ g.val = (-1, 0)))}
  have hSinv : S⁻¹ = S := by
    ext ⟨fl, x, y⟩
    cases fl; · simp [S, neg_eq_iff_eq_neg]; tauto
    · simp [S]
  have hTinv : T⁻¹ = T := by
    ext ⟨fl, x, y⟩
    cases fl; · simp [T, neg_eq_iff_eq_neg]; tauto
    · simp [T]
  have hS1 : (1 : GenDih (ZMod p × ZMod p)) ∉ S := by
    simp only [genDih_one, S, Set.mem_ofPred_eq, Bool.false_eq_true, false_and,
      true_and, false_or]
    rintro (h | h)
    · exact zero_ne_one (congrArg Prod.fst h)
    · have h' : (0 : ZMod p) = -1 := congrArg Prod.fst h
      exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination h')
  have hT1 : (1 : GenDih (ZMod p × ZMod p)) ∉ T := by
    simp only [genDih_one, T, Set.mem_ofPred_eq, Bool.false_eq_true, false_and,
      true_and, false_or]
    rintro (h | h)
    · exact zero_ne_one (congrArg Prod.fst h)
    · have h' : (0 : ZMod p) = -1 := congrArg Prod.fst h
      exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination h')
  have hSgen : Subgroup.closure S = ⊤ :=
    genDih_p2_closure_top S (by simp [S]) (by simp [S]) 1 (by simp [S])
  have hTgen : Subgroup.closure T = ⊤ :=
    genDih_p2_closure_top T (by simp [T]) (by simp [T]) c (by simp [T])
  let σ : GenDih (ZMod p × ZMod p) → GenDih (ZMod p × ZMod p) := fun g =>
    let (x, y) := g.val
    if g.flip then ⟨true, (x + (c - 1) * y ^ 2, y)⟩
    else ⟨false, (x + (1 - c⁻¹) * y ^ 2, c⁻¹ * y)⟩
  let σi : GenDih (ZMod p × ZMod p) → GenDih (ZMod p × ZMod p) := fun g =>
    let (x, y) := g.val
    if g.flip then ⟨true, (x - (c - 1) * y ^ 2, y)⟩
    else ⟨false, (x - (1 - c⁻¹) * (c * y) ^ 2, c * y)⟩
  have hL : Function.LeftInverse σi σ := by
    rintro ⟨fl, x, y⟩
    cases fl
    · apply GenDih.ext <;> simp [σ, σi, mul_inv_cancel_left₀ hc0]
    · apply GenDih.ext <;> simp [σ, σi]
  have hR : Function.RightInverse σi σ := by
    rintro ⟨fl, x, y⟩
    cases fl
    · apply GenDih.ext <;> simp [σ, σi, inv_mul_cancel_left₀ hc0]
    · apply GenDih.ext <;> simp [σ, σi]
  have hmap : ∀ g1 g2 : GenDih (ZMod p × ZMod p), (σ g1)⁻¹ * σ g2 ∈ T ↔ g1⁻¹ * g2 ∈ S := by
    rintro ⟨f1, x1, y1⟩ ⟨f2, x2, y2⟩
    cases f1 <;> cases f2
    · simp only [σ, genDih_inv_mul, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
        Set.mem_ofPred_eq, S, T, false_and, true_and, false_or, Prod.mk_sub_mk, Prod.mk.injEq]
      have hy : c⁻¹ * y2 - c⁻¹ * y1 = 0 ↔ y2 - y1 = 0 := by
        rw [← mul_sub, mul_eq_zero, or_iff_right (inv_ne_zero hc0)]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hy0 : y2 = y1 := sub_eq_zero.mp (hy.mp h2)
        left; refine ⟨?_, sub_eq_zero.mpr hy0⟩; subst hy0; linear_combination h1
      · have hy0 : y2 = y1 := sub_eq_zero.mp (hy.mp h2)
        right; refine ⟨?_, sub_eq_zero.mpr hy0⟩; subst hy0; linear_combination h1
      · have hy0 : y2 = y1 := sub_eq_zero.mp h2
        left; refine ⟨?_, hy.mpr h2⟩; subst hy0; linear_combination h1
      · have hy0 : y2 = y1 := sub_eq_zero.mp h2
        right; refine ⟨?_, hy.mpr h2⟩; subst hy0; linear_combination h1
    · simp only [σ, genDih_inv_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.bne_true, Bool.not_false,
        Set.mem_ofPred_eq, S, T, true_and, false_and, or_false, Prod.mk_sub_mk]
      have halg : x2 + (c - 1) * y2 ^ 2 - (x1 + (1 - c⁻¹) * y1 ^ 2) - c * (y2 - c⁻¹ * y1) ^ 2 =
          (x2 - x1) - (y2 - y1) ^ 2 := by
        field_simp [hc0]; ring
      constructor
      · intro h; linear_combination h - halg
      · intro h; linear_combination h + halg
    · simp only [σ, genDih_inv_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.bne_false,
        Set.mem_ofPred_eq, S, T, true_and, false_and, or_false, Prod.mk_sub_mk]
      have halg : x1 + (c - 1) * y1 ^ 2 - (x2 + (1 - c⁻¹) * y2 ^ 2) - c * (y1 - c⁻¹ * y2) ^ 2 =
          (x1 - x2) - (y1 - y2) ^ 2 := by
        field_simp [hc0]; ring
      constructor
      · intro h; linear_combination h - halg
      · intro h; linear_combination h + halg
    · simp only [σ, genDih_inv_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, bne_self_eq_false,
        Set.mem_ofPred_eq, S, T, false_and, true_and, false_or, Prod.mk_sub_mk, Prod.mk.injEq]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        have hy0 : y1 = y2 := sub_eq_zero.mp h2 <;> subst hy0
      · left; exact ⟨by linear_combination h1, sub_self _⟩
      · right; exact ⟨by linear_combination h1, sub_self _⟩
      · left; exact ⟨by linear_combination h1, sub_self _⟩
      · right; exact ⟨by linear_combination h1, sub_self _⟩
  let eIso : cay S ≃g cay T :=
    { toEquiv := ⟨σ, σi, hL, hR⟩
      map_rel_iff' := by
        intro x y
        dsimp
        rw [cay_adj_iff hSinv hS1, cay_adj_iff hTinv hT1]
        exact hmap x y }
  refine not_isCI_of_witness f hf S T hSinv hTinv hS1 hT1 hSgen hTgen eIso ?_
  intro φ hφ
  obtain ⟨L, w, hLf, hLt⟩ := genDih_aut_form hp2 φ
  -- `L (1, 0) ∈ {(1, 0), (-1, 0)}`
  have hL10 : L (1, 0) = (1, 0) ∨ L (1, 0) = (-1, 0) := by
    have hm : φ ⟨false, (1, 0)⟩ ∈ T := by rw [← hφ]; exact ⟨⟨false, (1, 0)⟩, by simp [S], rfl⟩
    rw [hLf] at hm
    simpa [T] using hm
  -- Express `L (a, b) = (ε * a + μ * b, λ * b)`
  set ε : ZMod p := (L (1, 0)).1
  set μ : ZMod p := (L (0, 1)).1
  set lam : ZMod p := (L (0, 1)).2
  have hε : ε = 1 ∨ ε = -1 := by
    rcases hL10 with h | h <;> [left; right] <;> simp [ε, h]
  have hL10_2 : (L (1, 0)).2 = 0 := by rcases hL10 with h | h <;> simp [h]
  have hL_formula : ∀ a b : ZMod p, L (a, b) = (ε * a + μ * b, lam * b) := by
    intro a b
    have hlin : ∀ (u : ZMod p × ZMod p) (k : ZMod p), L (k • u) = k • L u := by
      intro u k
      have hk : k • u = k.val • u := by ext <;> simp [smul_eq_mul, nsmul_eq_mul]
      have hk2 : k • L u = k.val • L u := by ext <;> simp [smul_eq_mul, nsmul_eq_mul]
      rw [hk, hk2, map_nsmul]
    have hab : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [hab, map_add, hlin, hlin]
    ext <;> simp [ε, μ, lam, hL10_2, mul_comm]
  -- For every `y : ZMod p`, `φ ⟨true, (y^2, y)⟩ ∈ T`
  have hquad : ∀ y : ZMod p, ε * y ^ 2 + μ * y + w.1 = c * (lam * y + w.2) ^ 2 := by
    intro y
    have hm : φ ⟨true, (y ^ 2, y)⟩ ∈ T := by
      rw [← hφ]; exact ⟨⟨true, (y ^ 2, y)⟩, by simp [S], rfl⟩
    rw [hLt, hL_formula] at hm
    simpa [T] using hm
  -- Second difference `y = 0, 1, 2` gives `2 * ε = 2 * c * lam ^ 2`
  have h0 := hquad 0
  have h1 := hquad 1
  have h2 := hquad 2
  have h2eq : 2 * ε = 2 * (c * lam ^ 2) := by linear_combination h0 - 2 * h1 + h2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have : p ≤ 2 := Nat.le_of_dvd (by omega) this
    omega
  have hεeq : ε = c * lam ^ 2 := mul_left_cancel₀ h2ne h2eq
  have hlam0 : lam ≠ 0 := by
    intro hlam
    rw [hlam] at hεeq
    simp at hεeq
    rcases hε with h | h <;> [exact one_ne_zero (h.symm.trans hεeq);
      exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination -(h.symm.trans hεeq))]
  have hc_eq : c = ε * (lam⁻¹) ^ 2 := by
    rw [hεeq]; field_simp [hlam0]
  apply hc_nsq
  rw [hc_eq]
  rcases hε with h | h
  · rw [h, one_mul]; exact ⟨lam⁻¹, by ring⟩
  · rcases hm1 with ⟨i, hi⟩
    rw [h, hi]; exact ⟨i * lam⁻¹, by ring⟩

/-- Witness 5b: `GenDih (ZMod p × ZMod p)` is not CI when `p ≥ 7` prime and `-1` is NOT a square mod `p`. -/
lemma witness_dih_p2_nsq {G : Type} [Group G] {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    (hm1 : ¬ IsSquare (-1 : ZMod p))
    (f : GenDih (ZMod p × ZMod p) →* G) (hf : Function.Injective f) : ¬ IsCI G := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  let E : Set (ZMod p) := {0, 1, 3}
  let S : Set (GenDih (ZMod p × ZMod p)) :=
    {g | (g.flip = true ∧ g.val.1 - g.val.2 ^ 2 ∈ E) ∨
         (g.flip = false ∧ (g.val = (1, 0) ∨ g.val = (-1, 0)))}
  let T : Set (GenDih (ZMod p × ZMod p)) :=
    {g | (g.flip = true ∧ g.val.1 + g.val.2 ^ 2 ∈ E) ∨
         (g.flip = false ∧ (g.val = (1, 0) ∨ g.val = (-1, 0)))}
  have hSinv : S⁻¹ = S := by
    ext ⟨fl, x, y⟩
    cases fl; · simp [S, neg_eq_iff_eq_neg]; tauto
    · simp [S]
  have hTinv : T⁻¹ = T := by
    ext ⟨fl, x, y⟩
    cases fl; · simp [T, neg_eq_iff_eq_neg]; tauto
    · simp [T]
  have hS1 : (1 : GenDih (ZMod p × ZMod p)) ∉ S := by
    simp only [genDih_one, S, Set.mem_ofPred_eq, Bool.false_eq_true, false_and,
      true_and, false_or]
    rintro (h | h)
    · exact zero_ne_one (congrArg Prod.fst h)
    · have h' : (0 : ZMod p) = -1 := congrArg Prod.fst h
      exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination h')
  have hT1 : (1 : GenDih (ZMod p × ZMod p)) ∉ T := by
    simp only [genDih_one, T, Set.mem_ofPred_eq, Bool.false_eq_true, false_and,
      true_and, false_or]
    rintro (h | h)
    · exact zero_ne_one (congrArg Prod.fst h)
    · have h' : (0 : ZMod p) = -1 := congrArg Prod.fst h
      exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination h')
  have hSgen : Subgroup.closure S = ⊤ :=
    genDih_p2_closure_top S (by simp [S]) (by simp [S, E]) 1 (by simp [S, E])
  have hTgen : Subgroup.closure T = ⊤ :=
    genDih_p2_closure_top T (by simp [T]) (by simp [T, E]) (-1) (by simp [T, E])
  let σ : GenDih (ZMod p × ZMod p) → GenDih (ZMod p × ZMod p) := fun g =>
    let (x, y) := g.val
    if g.flip then ⟨true, (x - 2 * y ^ 2, y)⟩
    else ⟨false, (x + 2 * y ^ 2, -y)⟩
  let σi : GenDih (ZMod p × ZMod p) → GenDih (ZMod p × ZMod p) := fun g =>
    let (x, y) := g.val
    if g.flip then ⟨true, (x + 2 * y ^ 2, y)⟩
    else ⟨false, (x - 2 * y ^ 2, -y)⟩
  have hL : Function.LeftInverse σi σ := by
    rintro ⟨fl, x, y⟩; cases fl <;> apply GenDih.ext <;> simp [σ, σi]
  have hR : Function.RightInverse σi σ := by
    rintro ⟨fl, x, y⟩; cases fl <;> apply GenDih.ext <;> simp [σ, σi]
  have hmap : ∀ g1 g2 : GenDih (ZMod p × ZMod p), (σ g1)⁻¹ * σ g2 ∈ T ↔ g1⁻¹ * g2 ∈ S := by
    rintro ⟨f1, x1, y1⟩ ⟨f2, x2, y2⟩
    cases f1 <;> cases f2
    · simp only [σ, genDih_inv_mul, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
        Set.mem_ofPred_eq, S, T, false_and, true_and, false_or, Prod.mk_sub_mk, Prod.mk.injEq]
      have hy : -y2 - -y1 = 0 ↔ y2 - y1 = 0 := by
        constructor <;> intro h <;> linear_combination -h
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hy0 : y2 = y1 := sub_eq_zero.mp (hy.mp h2)
        left; refine ⟨?_, sub_eq_zero.mpr hy0⟩; subst hy0; linear_combination h1
      · have hy0 : y2 = y1 := sub_eq_zero.mp (hy.mp h2)
        right; refine ⟨?_, sub_eq_zero.mpr hy0⟩; subst hy0; linear_combination h1
      · have hy0 : y2 = y1 := sub_eq_zero.mp h2
        left; refine ⟨?_, hy.mpr h2⟩; subst hy0; linear_combination h1
      · have hy0 : y2 = y1 := sub_eq_zero.mp h2
        right; refine ⟨?_, hy.mpr h2⟩; subst hy0; linear_combination h1
    · simp only [σ, genDih_inv_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.bne_true, Bool.not_false,
        Set.mem_ofPred_eq, S, T, true_and, false_and, or_false, Prod.mk_sub_mk]
      have halg : x2 - 2 * y2 ^ 2 - (x1 + 2 * y1 ^ 2) + (y2 - -y1) ^ 2 = x2 - x1 - (y2 - y1) ^ 2 := by ring
      rw [halg]
    · simp only [σ, genDih_inv_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.bne_false,
        Set.mem_ofPred_eq, S, T, true_and, false_and, or_false, Prod.mk_sub_mk]
      have halg : x1 - 2 * y1 ^ 2 - (x2 + 2 * y2 ^ 2) + (y1 - -y2) ^ 2 = x1 - x2 - (y1 - y2) ^ 2 := by ring
      rw [halg]
    · simp only [σ, genDih_inv_mul, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, bne_self_eq_false,
        Set.mem_ofPred_eq, S, T, false_and, true_and, false_or, Prod.mk_sub_mk, Prod.mk.injEq]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        have hy0 : y1 = y2 := sub_eq_zero.mp h2 <;> subst hy0
      · left; exact ⟨by linear_combination h1, sub_self _⟩
      · right; exact ⟨by linear_combination h1, sub_self _⟩
      · left; exact ⟨by linear_combination h1, sub_self _⟩
      · right; exact ⟨by linear_combination h1, sub_self _⟩
  let eIso : cay S ≃g cay T :=
    { toEquiv := ⟨σ, σi, hL, hR⟩
      map_rel_iff' := by
        intro x y
        dsimp
        rw [cay_adj_iff hSinv hS1, cay_adj_iff hTinv hT1]
        exact hmap x y }
  refine not_isCI_of_witness f hf S T hSinv hTinv hS1 hT1 hSgen hTgen eIso ?_
  intro φ hφ
  obtain ⟨L, w, hLf, hLt⟩ := genDih_aut_form hp2 φ
  have hL10 : L (1, 0) = (1, 0) ∨ L (1, 0) = (-1, 0) := by
    have hm : φ ⟨false, (1, 0)⟩ ∈ T := by rw [← hφ]; exact ⟨⟨false, (1, 0)⟩, by simp [S], rfl⟩
    rw [hLf] at hm
    simpa [T] using hm
  set ε : ZMod p := (L (1, 0)).1
  set μ : ZMod p := (L (0, 1)).1
  set lam : ZMod p := (L (0, 1)).2
  have hε : ε = 1 ∨ ε = -1 := by
    rcases hL10 with h | h <;> [left; right] <;> simp [ε, h]
  have hL10_2 : (L (1, 0)).2 = 0 := by rcases hL10 with h | h <;> simp [h]
  have hL_formula : ∀ a b : ZMod p, L (a, b) = (ε * a + μ * b, lam * b) := by
    intro a b
    have hlin : ∀ (u : ZMod p × ZMod p) (k : ZMod p), L (k • u) = k • L u := by
      intro u k
      have hk : k • u = k.val • u := by ext <;> simp [smul_eq_mul, nsmul_eq_mul]
      have hk2 : k • L u = k.val • L u := by ext <;> simp [smul_eq_mul, nsmul_eq_mul]
      rw [hk, hk2, map_nsmul]
    have hab : (a, b) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [hab, map_add, hlin, hlin]
    ext <;> simp [ε, μ, lam, hL10_2, mul_comm]
  -- Define quadratic `q y = a * y^2 + b * y + d` where `a = ε + lam^2`, `b = μ + 2*lam*w.2`, `d = w.1 + w.2^2`
  let a : ZMod p := ε + lam ^ 2
  let b : ZMod p := μ + 2 * lam * w.2
  let d : ZMod p := w.1 + w.2 ^ 2
  have hq_mem : ∀ (t : ZMod p), t ∈ E → ∀ y : ZMod p, a * y ^ 2 + b * y + d + ε * t ∈ E := by
    intro t ht y
    have hm : φ ⟨true, (y ^ 2 + t, y)⟩ ∈ T := by
      rw [← hφ]
      refine ⟨⟨true, (y ^ 2 + t, y)⟩, ?_, rfl⟩
      simp [S, ht]
    rw [hLt, hL_formula] at hm
    simp only [T, Set.mem_ofPred_eq, Bool.true_eq_false, false_and, or_false, true_and,
      Prod.fst_add, Prod.snd_add] at hm
    have hEq : a * y ^ 2 + b * y + d + ε * t = ε * (y ^ 2 + t) + μ * y + w.1 + (lam * y + w.2) ^ 2 := by
      dsimp [a, b, d]; ring
    rw [hEq]; exact hm
  -- Step 1: `a = 0` (otherwise quadratic takes at most 2 preimages per element of `E`, giving `p ≤ 6`)
  have ha0 : a = 0 := by
    by_contra hane
    let q : ZMod p → ZMod p := fun y => a * y ^ 2 + b * y + d
    have hqE : ∀ y : ZMod p, q y ∈ ({0, 1, 3} : Finset (ZMod p)) := by
      intro y
      have := hq_mem 0 (by simp [E]) y
      simpa [q, E] using this
    have hfib : ∀ r : ZMod p, (Finset.univ.filter (fun y : ZMod p => q y = r)).card ≤ 2 := by
      intro r
      by_contra hgt
      push Not at hgt
      obtain ⟨y1, hy1, y2, hy2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun y : ZMod p => q y = r)).card)
      -- Need 3 distinct roots!
      have hcard3 : 2 < (Finset.univ.filter (fun y : ZMod p => q y = r)).card := hgt
      have hsub : 0 < ((Finset.univ.filter (fun y : ZMod p => q y = r)).erase y1 |>.erase y2).card := by
        have h1 : ((Finset.univ.filter (fun y : ZMod p => q y = r)).erase y1).card =
            (Finset.univ.filter (fun y : ZMod p => q y = r)).card - 1 := Finset.card_erase_of_mem hy1
        have hy2' : y2 ∈ (Finset.univ.filter (fun y : ZMod p => q y = r)).erase y1 :=
          Finset.mem_erase.mpr ⟨h12.symm, hy2⟩
        rw [Finset.card_erase_of_mem hy2', h1]; omega
      obtain ⟨y3, hy3⟩ := Finset.card_pos.mp hsub
      have hy3_2 : y3 ≠ y2 := (Finset.mem_erase.mp hy3).1
      have hy3_1 : y3 ≠ y1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy3).2).1
      have hq1 : q y1 = r := (Finset.mem_filter.mp hy1).2
      have hq2 : q y2 = r := (Finset.mem_filter.mp hy2).2
      have hq3 : q y3 = r := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy3).2).2).2
      have hd12 : (y1 - y2) * (a * (y1 + y2) + b) = 0 := by
        have : (y1 - y2) * (a * (y1 + y2) + b) = q y1 - q y2 := by dsimp [q]; ring
        rw [this, hq1, hq2, sub_self]
      have hd13 : (y1 - y3) * (a * (y1 + y3) + b) = 0 := by
        have : (y1 - y3) * (a * (y1 + y3) + b) = q y1 - q y3 := by dsimp [q]; ring
        rw [this, hq1, hq3, sub_self]
      have hlin12 : a * (y1 + y2) + b = 0 :=
        (mul_eq_zero.mp hd12).resolve_left (sub_ne_zero.mpr h12)
      have hlin13 : a * (y1 + y3) + b = 0 :=
        (mul_eq_zero.mp hd13).resolve_left (sub_ne_zero.mpr hy3_1.symm)
      have hdiff : a * (y2 - y3) = 0 := by linear_combination hlin12 - hlin13
      exact (mul_eq_zero.mp hdiff).elim hane (sub_ne_zero.mpr hy3_2.symm)
    have hsum : (Finset.univ : Finset (ZMod p)).card ≤
        ∑ r ∈ ({0, 1, 3} : Finset (ZMod p)), (Finset.univ.filter (fun y : ZMod p => q y = r)).card := by
      rw [← Finset.card_biUnion]
      · exact Finset.card_le_card (fun y _ => Finset.mem_biUnion.mpr ⟨q y, hqE y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      · intro r1 _ r2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact hne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
    have hle6 : ∑ r ∈ ({0, 1, 3} : Finset (ZMod p)), (Finset.univ.filter (fun y : ZMod p => q y = r)).card ≤ 6 := by
      calc ∑ r ∈ ({0, 1, 3} : Finset (ZMod p)), (Finset.univ.filter (fun y : ZMod p => q y = r)).card
          ≤ ∑ _r ∈ ({0, 1, 3} : Finset (ZMod p)), 2 := Finset.sum_le_sum (fun r _ => hfib r)
        _ = ({0, 1, 3} : Finset (ZMod p)).card * 2 := by simp
        _ ≤ 3 * 2 := Nat.mul_le_mul_right 2 (by
            calc ({0, 1, 3} : Finset (ZMod p)).card ≤ ({1, 3} : Finset (ZMod p)).card + 1 := Finset.card_insert_le _ _
              _ ≤ ({3} : Finset (ZMod p)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ = 3 := by simp)
        _ = 6 := by norm_num
    have hcardp : (Finset.univ : Finset (ZMod p)).card = p := ZMod.card p
    omega
  -- Step 2: `ε = -1` (since `ε = -lam^2` and `-1` is not a square!)
  have hε_neg : ε = -1 := by
    rcases hε with h1 | hm
    · exfalso
      apply hm1
      refine ⟨lam, ?_⟩
      have : lam ^ 2 = -1 := by linear_combination ha0 - h1
      simpa [sq] using this.symm
    · exact hm
  -- Step 3: `b = 0` (otherwise `y ↦ b * y + d` is injective on `ZMod p` of size `p ≥ 7`, can't land in `E` of size `≤ 3`)
  have hb0 : b = 0 := by
    by_contra hbne
    let l : ZMod p → ZMod p := fun y => b * y + d
    have hlinj : Function.Injective l := fun y1 y2 h => by
      have : b * (y1 - y2) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hbne)
    have himg : Finset.univ.image l ⊆ ({0, 1, 3} : Finset (ZMod p)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
      have := hq_mem 0 (by simp [E]) y
      rw [ha0, zero_mul, zero_add, mul_zero, add_zero] at this
      simpa [l, E] using this
    have hcard : p ≤ 3 := by
      calc p = (Finset.univ : Finset (ZMod p)).card := (ZMod.card p).symm
        _ = (Finset.univ.image l).card := (Finset.card_image_of_injective _ hlinj).symm
        _ ≤ ({0, 1, 3} : Finset (ZMod p)).card := Finset.card_le_card himg
        _ ≤ 3 := by
          calc ({0, 1, 3} : Finset (ZMod p)).card ≤ ({1, 3} : Finset (ZMod p)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({3} : Finset (ZMod p)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp
    omega
  -- Step 4: `{d, d - 1, d - 3} ⊆ {0, 1, 3}`, impossible for `p ≥ 7`!
  have hd0 : d ∈ E := by
    have := hq_mem 0 (by simp [E]) 0
    simpa [ha0, hb0] using this
  have hd1 : d - 1 ∈ E := by
    have := hq_mem 1 (by simp [E]) 0
    simpa [ha0, hb0, hε_neg, sub_eq_add_neg] using this
  have hd3 : d - 3 ∈ E := by
    have := hq_mem 3 (by simp [E]) 0
    simpa [ha0, hb0, hε_neg, sub_eq_add_neg] using this
  have hcast_ne : ∀ n : ℕ, 0 < n → n < p → (n : ZMod p) ≠ 0 := by
    intro n hn0 hnp h
    have : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
    have : p ≤ n := Nat.le_of_dvd hn0 this
    omega
  simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff] at hd0 hd1 hd3
  rcases hd0 with hd | hd | hd
  · -- d = 0: -1 ∈ {0, 1, 3}
    rw [hd] at hd1
    rcases hd1 with h | h | h
    · exact hcast_ne 1 (by omega) (by omega) (by push_cast; linear_combination -h)
    · exact hcast_ne 2 (by omega) (by omega) (by push_cast; linear_combination -h)
    · exact hcast_ne 4 (by omega) (by omega) (by push_cast; linear_combination -h)
  · -- d = 1: -2 ∈ {0, 1, 3}
    rw [hd] at hd3
    rcases hd3 with h | h | h
    · exact hcast_ne 2 (by omega) (by omega) (by push_cast; linear_combination -h)
    · exact hcast_ne 3 (by omega) (by omega) (by push_cast; linear_combination -h)
    · exact hcast_ne 5 (by omega) (by omega) (by push_cast; linear_combination -h)
  · -- d = 3: 2 ∈ {0, 1, 3}
    rw [hd] at hd1
    rcases hd1 with h | h | h
    · exact hcast_ne 2 (by omega) (by omega) (by push_cast; linear_combination h)
    · exact hcast_ne 1 (by omega) (by omega) (by push_cast; linear_combination h)
    · exact hcast_ne 1 (by omega) (by omega) (by push_cast; linear_combination -h)

/-! ### Section 4: Finite Abelian `p`-Group Subgroup Extraction & Main Theorem -/

/-- Build an injective hom `Multiplicative (ZMod n) →* G` from an element of order `n`. -/
lemma hom_zmod_of_order {G : Type} [Group G] {n : ℕ} [NeZero n] (g : G) (hg : orderOf g = n) :
    ∃ f : Multiplicative (ZMod n) →* G, Function.Injective f := by
  have hgn : g ^ n = 1 := hg ▸ pow_orderOf_eq_one g
  let f : Multiplicative (ZMod n) →* G :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [toAdd_mul, ZMod.val_add]
        rw [← pow_add]
        have hmod : g ^ ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) =
            g ^ (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % n) := by
          conv_lhs => rw [← Nat.mod_add_div ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) n]
          rw [pow_add, pow_mul, hgn, one_pow, mul_one]
        exact hmod.symm }
  refine ⟨f, ?_⟩
  intro x y hEq
  apply Multiplicative.toAdd.injective
  apply ZMod.val_injective
  set a := (Multiplicative.toAdd x).val
  set b := (Multiplicative.toAdd y).val
  have ha : a < orderOf g := hg.symm ▸ ZMod.val_lt _
  have hb : b < orderOf g := hg.symm ▸ ZMod.val_lt _
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · exfalso
    have hpow : g ^ (b - a) = 1 := by
      have : g ^ a * g ^ (b - a) = g ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one]; exact hEq.symm
      exact mul_left_cancel this
    have hdvd : orderOf g ∣ b - a := orderOf_dvd_iff_pow_eq_one.mpr hpow
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
    omega
  · exact heq
  · exfalso
    have hpow : g ^ (a - b) = 1 := by
      have : g ^ b * g ^ (a - b) = g ^ b * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one]; exact hEq
      exact mul_left_cancel this
    have hdvd : orderOf g ∣ a - b := orderOf_dvd_iff_pow_eq_one.mpr hpow
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
    omega

/-- Build an injective hom `Multiplicative (ZMod m × ZMod n) →* G` from commuting `a, b` with
    `orderOf a = m`, `orderOf b = n`, and `∀ i < m, ∀ j < n, a^i * b^j = 1 → i = 0 ∧ j = 0`. -/
lemma hom_zmod_prod {G : Type} [Group G] {m n : ℕ} [NeZero m] [NeZero n]
    (a b : G) (hab : a * b = b * a) (ha : orderOf a = m) (hb : orderOf b = n)
    (hind : ∀ i < m, ∀ j < n, a ^ i * b ^ j = 1 → i = 0 ∧ j = 0) :
    ∃ f : Multiplicative (ZMod m × ZMod n) →* G, Function.Injective f ∧
      ∀ x, f x ∈ Subgroup.closure ({a, b} : Set G) := by
  have hcomm : Commute a b := hab
  have hma : a ^ m = 1 := ha ▸ pow_orderOf_eq_one a
  have hnb : b ^ n = 1 := hb ▸ pow_orderOf_eq_one b
  have hmod_a : ∀ k : ℕ, a ^ (k % m) = a ^ k := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k m, pow_add, pow_mul, hma, one_pow, mul_one]
  have hmod_b : ∀ k : ℕ, b ^ (k % n) = b ^ k := fun k => by
    conv_rhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, hnb, one_pow, mul_one]
  let f : Multiplicative (ZMod m × ZMod n) →* G :=
    { toFun := fun x => a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add, hmod_a, hmod_b, pow_add]
        have hc := (hcomm.pow_left (Multiplicative.toAdd y).1.val).pow_right (Multiplicative.toAdd x).2.val
        calc a ^ (Multiplicative.toAdd x).1.val * a ^ (Multiplicative.toAdd y).1.val *
              (b ^ (Multiplicative.toAdd x).2.val * b ^ (Multiplicative.toAdd y).2.val)
            = a ^ (Multiplicative.toAdd x).1.val *
              (a ^ (Multiplicative.toAdd y).1.val * b ^ (Multiplicative.toAdd x).2.val) *
              b ^ (Multiplicative.toAdd y).2.val := by group
          _ = a ^ (Multiplicative.toAdd x).1.val *
              (b ^ (Multiplicative.toAdd x).2.val * a ^ (Multiplicative.toAdd y).1.val) *
              b ^ (Multiplicative.toAdd y).2.val := by rw [hc.eq]
          _ = a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val *
              (a ^ (Multiplicative.toAdd y).1.val * b ^ (Multiplicative.toAdd y).2.val) := by group }
  refine ⟨f, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨h1, h2⟩ := hind _ (ZMod.val_lt _) _ (ZMod.val_lt _) hx
    apply Multiplicative.toAdd.injective
    ext <;> apply ZMod.val_injective <;> simp [h1, h2]
  · intro x
    exact Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)

/-- Build an injective hom `Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) →* G`. -/
lemma hom_zmod_3_cube {G : Type} [Group G] (a b c : G)
    (hab : a * b = b * a) (hac : a * c = c * a) (hbc : b * c = c * b)
    (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (hc : c ^ 3 = 1)
    (hind : ∀ i < 3, ∀ j < 3, ∀ k < 3, a ^ i * b ^ j * c ^ k = 1 → i = 0 ∧ j = 0 ∧ k = 0) :
    ∃ f : Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) →* G, Function.Injective f ∧
      ∀ x, f x ∈ Subgroup.closure ({a, b, c} : Set G) := by
  have hmod : ∀ g : G, g ^ 3 = 1 → ∀ k : ℕ, g ^ (k % 3) = g ^ k := fun g hg k => by
    conv_rhs => rw [← Nat.mod_add_div k 3, pow_add, pow_mul, hg, one_pow, mul_one]
  let f : Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) →* G :=
    { toFun := fun x =>
        a ^ (Multiplicative.toAdd x).1.val *
        b ^ (Multiplicative.toAdd x).2.1.val *
        c ^ (Multiplicative.toAdd x).2.2.val
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add,
          hmod a ha, hmod b hb, hmod c hc, pow_add]
        have h1 : Commute (a ^ (Multiplicative.toAdd y).1.val) (b ^ (Multiplicative.toAdd x).2.1.val) :=
          (Commute.pow_left hab _).pow_right _
        have h2 : Commute (a ^ (Multiplicative.toAdd y).1.val) (c ^ (Multiplicative.toAdd x).2.2.val) :=
          (Commute.pow_left hac _).pow_right _
        have h3 : Commute (b ^ (Multiplicative.toAdd y).2.1.val) (c ^ (Multiplicative.toAdd x).2.2.val) :=
          (Commute.pow_left hbc _).pow_right _
        set a1 := a ^ (Multiplicative.toAdd x).1.val
        set a2 := a ^ (Multiplicative.toAdd y).1.val
        set b1 := b ^ (Multiplicative.toAdd x).2.1.val
        set b2 := b ^ (Multiplicative.toAdd y).2.1.val
        set c1 := c ^ (Multiplicative.toAdd x).2.2.val
        set c2 := c ^ (Multiplicative.toAdd y).2.2.val
        calc a1 * a2 * (b1 * b2) * (c1 * c2)
            = a1 * (a2 * b1) * b2 * c1 * c2 := by group
          _ = a1 * (b1 * a2) * b2 * c1 * c2 := by rw [h1.eq]
          _ = a1 * b1 * a2 * (b2 * c1) * c2 := by group
          _ = a1 * b1 * a2 * (c1 * b2) * c2 := by rw [h3.eq]
          _ = a1 * b1 * (a2 * c1) * b2 * c2 := by group
          _ = a1 * b1 * (c1 * a2) * b2 * c2 := by rw [h2.eq]
          _ = a1 * b1 * c1 * (a2 * b2 * c2) := by group }
  refine ⟨f, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hind _ (ZMod.val_lt _) _ (ZMod.val_lt _) _ (ZMod.val_lt _) hx
    apply Multiplicative.toAdd.injective
    ext <;> apply ZMod.val_injective <;> simp [h1, h2, h3]
  · intro x
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _))
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)

end Arxiv200800200Proof

open Arxiv200800200Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_00200.main := by
  intro G _ _ hGD hCI p hp hp2
  have : Fact p.Prime := ⟨hp⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨hv1, hne32⟩ := hneg
  rcases hGD with ⟨A, hAidx, hAcomm, t, htA, ht2, htinv⟩
  -- `Nat.card G = Nat.card A * 2` so `(Nat.card A).factorization p = (Nat.card G).factorization p`
  have hcardG : Nat.card G = Nat.card A * 2 := by
    have := Subgroup.card_mul_index A
    rw [hAidx] at this
    exact this.symm
  have hcardA0 : Nat.card A ≠ 0 := Nat.card_pos.ne'
  have hfac : (Nat.card A).factorization p = (Nat.card G).factorization p := by
    rw [hcardG, Nat.factorization_mul hcardA0 (by norm_num : (2 : ℕ) ≠ 0), Finsupp.add_apply]
    have : (2 : ℕ).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => by
        have := Nat.le_of_dvd (by norm_num) h; have := hp.two_le; omega)
    omega
  -- Take a Sylow `p`-subgroup `P` of `A`
  let P : Sylow p A := default
  have hPcard : Nat.card P = p ^ (Nat.card G).factorization p := by
    rw [← hfac, P.card_eq_multiplicity]
  have hP_order : ∀ x : P, ∃ k : ℕ, orderOf x = p ^ k := by
    intro x
    have hdvd : orderOf x ∣ Nat.card P := orderOf_dvd_natCard x
    rw [hPcard] at hdvd
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd; exact ⟨k, hk⟩
  -- Split into `p ≥ 5` vs `p = 3`
  have hp3_or_5 : p = 3 ∨ 5 ≤ p := by
    have h2 := hp.two_le
    by_cases h3 : p = 3
    · exact Or.inl h3
    · right
      have h4 : p ≠ 4 := fun h => by subst h; norm_num at hp
      omega
  rcases hp3_or_5 with rfl | hp5
  · -- Case `p = 3`: `(Nat.card G).factorization 3 ≥ 3`, so `27 ≤ Nat.card P`
    have hv3 : 3 ≤ (Nat.card G).factorization 3 := by
      have : (Nat.card G).factorization 3 ≠ 2 := hne32 rfl
      omega
    have hP27 : 27 ≤ Nat.card P := by
      rw [hPcard]
      calc 27 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ (Nat.card G).factorization 3 := Nat.pow_le_pow_right (by norm_num) hv3
    by_cases hex9 : ∃ x : P, x ^ 9 ≠ 1
    · -- Some `x : P` has `27 ∣ orderOf x`, giving an element of order 27!
      obtain ⟨x, hx9⟩ := hex9
      obtain ⟨k, hk⟩ := hP_order x
      have hk3 : 3 ≤ k := by
        by_contra hlt
        push Not at hlt
        have hdvd : 3 ^ k ∣ 9 := by
          have : 9 = 3 ^ 2 := by norm_num
          rw [this]; exact Nat.pow_dvd_pow 3 (by omega)
        have : x ^ 9 = 1 := by
          rw [← orderOf_dvd_iff_pow_eq_one, hk]; exact hdvd
        exact hx9 this
      let g : G := ((x : A) : G) ^ (3 ^ (k - 3))
      have hordx : orderOf ((x : A) : G) = 3 ^ k := by
        rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hk]
      have hordg : orderOf g = 27 := by
        dsimp [g]
        rw [orderOf_pow' _ (by positivity), hordx]
        have hgcd : Nat.gcd (3 ^ k) (3 ^ (k - 3)) = 3 ^ (k - 3) :=
          Nat.gcd_eq_right (Nat.pow_dvd_pow 3 (by omega))
        rw [hgcd, Nat.pow_div (by omega : k - 3 ≤ k) (by norm_num)]
        have : k - (k - 3) = 3 := by omega
        rw [this]
      obtain ⟨f, hf⟩ := hom_zmod_of_order g hordg
      exact witness_zmod_27 f hf hCI
    · push Not at hex9
      by_cases hex3 : ∃ x : P, x ^ 3 ≠ 1
      · -- Some `x : P` has `orderOf x = 9`, and every element has `y ^ 9 = 1`. Find `b ∉ ⟨x⟩` with `b ^ 3 = 1`!
        obtain ⟨x, hx3⟩ := hex3
        obtain ⟨k, hk⟩ := hP_order x
        have hk2 : k = 2 := by
          have hle : k ≤ 2 := by
            by_contra hgt; push Not at hgt
            have hdvd : orderOf x ∣ 9 := orderOf_dvd_iff_pow_eq_one.mpr (hex9 x)
            rw [hk] at hdvd
            have : 3 ^ k ≤ 9 := Nat.le_of_dvd (by norm_num) hdvd
            have : 27 ≤ 3 ^ k := calc 27 = 3 ^ 3 := by norm_num
              _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hgt
            omega
          have hge : 2 ≤ k := by
            by_contra hlt; push Not at hlt
            have hdvd : 3 ^ k ∣ 3 := by simpa using Nat.pow_dvd_pow 3 (by omega : k ≤ 1)
            exact hx3 (orderOf_dvd_iff_pow_eq_one.mp (hk.symm ▸ hdvd))
          omega
        have hordx : orderOf x = 9 := by rw [hk, hk2]; norm_num
        have hsub_lt : Nat.card (Subgroup.zpowers x) < Nat.card P := by
          rw [Nat.card_zpowers, hordx]; omega
        have hex_out : ∃ y : P, y ∉ Subgroup.zpowers x := by
          by_contra hall; push Not at hall
          have hce : Nat.card (Subgroup.zpowers x) = Nat.card P :=
            Nat.card_congr ⟨Subtype.val, fun y => ⟨y, hall y⟩, fun _ => rfl, fun _ => rfl⟩
          omega
        obtain ⟨y, hy⟩ := hex_out
        -- Construct `b : P` with `b ∉ zpowers x` and `b ^ 3 = 1`
        have hb_ex : ∃ b : P, b ∉ Subgroup.zpowers x ∧ b ^ 3 = 1 := by
          by_cases hy3 : y ^ 3 = 1
          · exact ⟨y, hy, hy3⟩
          · by_cases hy3in : y ^ 3 ∈ Subgroup.zpowers x
            · rcases Subgroup.mem_zpowers_iff.mp hy3in with ⟨m, hm⟩
              -- `(x ^ m) ^ 3 = y ^ 9 = 1`, so `3 ∣ m`!
              have h3m : (3 : ℤ) ∣ m := by
                have hx3m : x ^ (3 * m) = 1 := by
                  rw [mul_comm, zpow_mul, hm, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast,
                      ← pow_mul, show 3 * 3 = 9 by rfl, hex9 y]
                have hdvd : (orderOf x : ℤ) ∣ 3 * m := orderOf_dvd_iff_zpow_eq_one.mpr hx3m
                rw [hordx] at hdvd
                norm_num at hdvd
                omega
              rcases h3m with ⟨q, rfl⟩
              refine ⟨y * x ^ (-q), ?_, ?_⟩
              · intro hmem
                apply hy
                have : y = (y * x ^ (-q)) * x ^ q := by group
                rw [this]
                exact Subgroup.mul_mem _ hmem (Subgroup.zpow_mem _ (Subgroup.mem_zpowers x) q)
              · have hcomm : Commute y (x ^ (-q)) := by
                  apply Subtype.ext; apply Subtype.ext
                  exact hAcomm _ ((y : A).2) _ ((x ^ (-q) : A).2)
                rw [hcomm.mul_pow, ← zpow_natCast (x ^ (-q)) 3, ← zpow_mul, ← hm]
                have : x ^ (3 * q) * x ^ (-q * (3 : ℕ)) = 1 := by
                  rw [← zpow_add]; simp [mul_comm]
                exact this
            · refine ⟨y ^ 3, hy3in, ?_⟩
              rw [← pow_mul]; exact hex9 y
        obtain ⟨b, hb_out, hb3⟩ := hb_ex
        have hordb : orderOf b = 3 := by
          obtain ⟨kb, hkb⟩ := hP_order b
          have hb1 : b ≠ 1 := fun h => hb_out (h ▸ Subgroup.one_mem _)
          have hle : kb ≤ 1 := by
            have hdvd : 3 ^ kb ∣ 3 := hkb ▸ orderOf_dvd_iff_pow_eq_one.mpr hb3
            have : 3 ^ kb ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
            by_contra hgt; push Not at hgt
            have : 9 ≤ 3 ^ kb := calc 9 = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ kb := Nat.pow_le_pow_right (by norm_num) hgt
            omega
          have hge : 1 ≤ kb := by
            by_contra h0; push Not at h0
            have hk0 : kb = 0 := by omega
            rw [hk0, pow_zero] at hkb
            exact hb1 (orderOf_eq_one_iff.mp hkb)
          have : kb = 1 := by omega
          rw [hkb, this, pow_one]
        let aG : G := ((x : A) : G)
        let bG : G := ((b : A) : G)
        have hordaG : orderOf aG = 9 := by
          dsimp [aG]; rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hordx]
        have hordbG : orderOf bG = 3 := by
          dsimp [bG]; rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hordb]
        have hind : ∀ i < 9, ∀ j < 3, aG ^ i * bG ^ j = 1 → i = 0 ∧ j = 0 := by
          intro i hi j hj hEq
          have hEqP : x ^ i * b ^ j = 1 := by
            apply Subtype.ext; apply Subtype.ext
            simpa [aG, bG] using hEq
          have hj0 : j = 0 := by
            by_contra hjne
            have hbj : b ^ j ∈ Subgroup.zpowers x := by
              have : b ^ j = (x ^ i)⁻¹ := eq_inv_of_mul_eq_one_right hEqP
              rw [this]; exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) i)
            have hj12 : j = 1 ∨ j = 2 := by omega
            rcases hj12 with rfl | rfl
            · exact hb_out (by simpa using hbj)
            · have : b = (b ^ 2) ^ 2 := by
                rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, hb3, one_mul, pow_one]
              rw [this] at hb_out
              exact hb_out (Subgroup.pow_mem _ hbj 2)
          subst hj0
          simp only [pow_zero, mul_one] at hEqP
          have hi0 : i = 0 := by
            have hdvd : 9 ∣ i := hordx ▸ orderOf_dvd_iff_pow_eq_one.mpr hEqP
            exact Nat.eq_zero_of_dvd_of_lt hdvd hi
          exact ⟨hi0, rfl⟩
        obtain ⟨f, hf, _⟩ := hom_zmod_prod aG bG (hAcomm _ (x : A).2 _ (b : A).2) hordaG hordbG hind
        exact witness_zmod_9_3 f hf hCI
      · -- Every element of `P` has `x ^ 3 = 1`! Pick `a, b, c` linearly independent over `F_3`!
        push Not at hex3
        have ha_ex : ∃ a : P, a ≠ 1 := by
          have : 1 < Nat.card P := by omega
          have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp this; exact exists_ne (1 : P)
        obtain ⟨a, ha1⟩ := ha_ex
        have horda : orderOf a = 3 := by
          obtain ⟨k, hk⟩ := hP_order a
          have hdvd : 3 ^ k ∣ 3 := hk ▸ orderOf_dvd_iff_pow_eq_one.mpr (hex3 a)
          have hle : 3 ^ k ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
          have hk0 : k ≠ 0 := fun h => ha1 (orderOf_eq_one_iff.mp (by rw [hk, h, pow_zero]))
          have hk1 : k = 1 := by
            by_contra hne
            have : 9 ≤ 3 ^ k := calc 9 = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          rw [hk, hk1, pow_one]
        have hb_ex : ∃ b : P, b ∉ Subgroup.zpowers a := by
          have hlt : Nat.card (Subgroup.zpowers a) < Nat.card P := by
            rw [Nat.card_zpowers, horda]; omega
          by_contra hall; push Not at hall
          have hce : Nat.card (Subgroup.zpowers a) = Nat.card P :=
            Nat.card_congr ⟨Subtype.val, fun y => ⟨y, hall y⟩, fun _ => rfl, fun _ => rfl⟩
          omega
        obtain ⟨b, hb_out⟩ := hb_ex
        -- Bound `Nat.card (Subgroup.closure {a, b}) ≤ 9 < 27 ≤ Nat.card P`
        let K2 : Subgroup P := Subgroup.closure ({a, b} : Set P)
        have hK2_le : Nat.card K2 ≤ 9 := by
          let g : Fin 3 × Fin 3 → K2 := fun ⟨i, j⟩ =>
            ⟨a ^ i.1 * b ^ j.1, Subgroup.mul_mem _
              (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
              (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)⟩
          have hsurj : Function.Surjective g := by
            rintro ⟨z, hz⟩
            have hmem : z ∈ ({u : P | ∃ i < 3, ∃ j < 3, u = a ^ i * b ^ j} : Set P) := by
              -- Show this set is a subgroup containing `a` and `b`
              let S2 : Subgroup P :=
                { carrier := {u : P | ∃ i < 3, ∃ j < 3, u = a ^ i * b ^ j}
                  mul_mem' := by
                    rintro u v ⟨i1, hi1, j1, hj1, rfl⟩ ⟨i2, hi2, j2, hj2, rfl⟩
                    refine ⟨(i1 + i2) % 3, Nat.mod_lt _ (by norm_num), (j1 + j2) % 3, Nat.mod_lt _ (by norm_num), ?_⟩
                    have hmod : ∀ w : P, ∀ k : ℕ, w ^ (k % 3) = w ^ k := fun w k => by
                      conv_rhs => rw [← Nat.mod_add_div k 3, pow_add, pow_mul, hex3 w, one_pow, mul_one]
                    rw [hmod, hmod, pow_add, pow_add]
                    have hc : Commute (a ^ i2) (b ^ j1) := by
                      apply Subtype.ext; apply Subtype.ext
                      exact hAcomm _ ((a ^ i2 : A).2) _ ((b ^ j1 : A).2)
                    calc a ^ i1 * b ^ j1 * (a ^ i2 * b ^ j2)
                        = a ^ i1 * (b ^ j1 * a ^ i2) * b ^ j2 := by group
                      _ = a ^ i1 * (a ^ i2 * b ^ j1) * b ^ j2 := by rw [← hc.eq]
                      _ = a ^ i1 * a ^ i2 * (b ^ j1 * b ^ j2) := by group
                  one_mem' := ⟨0, by norm_num, 0, by norm_num, by simp⟩
                  inv_mem' := by
                    rintro u ⟨i, hi, j, hj, rfl⟩
                    refine ⟨(3 - i) % 3, Nat.mod_lt _ (by norm_num), (3 - j) % 3, Nat.mod_lt _ (by norm_num), ?_⟩
                    have hinv : ∀ w : P, ∀ k < 3, (w ^ k)⁻¹ = w ^ ((3 - k) % 3) := fun w k hk => by
                      have hmod : w ^ ((3 - k) % 3) = w ^ (3 - k) := by
                        conv_rhs => rw [← Nat.mod_add_div (3 - k) 3, pow_add, pow_mul, hex3 w, one_pow, mul_one]
                      rw [hmod]
                      apply inv_eq_of_mul_eq_one_right
                      rw [← pow_add, Nat.add_sub_of_le (by omega), hex3 w]
                    have hc : Commute (b ^ j)⁻¹ (a ^ i)⁻¹ := by
                      apply Subtype.ext; apply Subtype.ext
                      exact hAcomm _ (((b ^ j)⁻¹ : A).2) _ (((a ^ i)⁻¹ : A).2)
                    rw [mul_inv_rev, hc.eq, hinv a i hi, hinv b j hj] }
              have hle : K2 ≤ S2 := (Subgroup.closure_le _).mpr (by
                rintro u (rfl | rfl)
                · exact ⟨1, by norm_num, 0, by norm_num, by simp⟩
                · exact ⟨0, by norm_num, 1, by norm_num, by simp⟩)
              exact hle hz
            rcases hmem with ⟨i, hi, j, hj, rfl⟩
            exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
          calc Nat.card K2 ≤ Nat.card (Fin 3 × Fin 3) := Nat.card_le_card_of_surjective g hsurj
            _ = 9 := by simp
        have hc_ex : ∃ c : P, c ∉ K2 := by
          by_contra hall; push Not at hall
          have hce : Nat.card K2 = Nat.card P :=
            Nat.card_congr ⟨Subtype.val, fun y => ⟨y, hall y⟩, fun _ => rfl, fun _ => rfl⟩
          omega
        obtain ⟨c, hc_out⟩ := hc_ex
        let aG : G := ((a : A) : G)
        let bG : G := ((b : A) : G)
        let cG : G := ((c : A) : G)
        have ha3G : aG ^ 3 = 1 := by
          have := congrArg (fun x : P => ((x : A) : G)) (hex3 a); simpa [aG] using this
        have hb3G : bG ^ 3 = 1 := by
          have := congrArg (fun x : P => ((x : A) : G)) (hex3 b); simpa [bG] using this
        have hc3G : cG ^ 3 = 1 := by
          have := congrArg (fun x : P => ((x : A) : G)) (hex3 c); simpa [cG] using this
        have hind : ∀ i < 3, ∀ j < 3, ∀ k < 3, aG ^ i * bG ^ j * cG ^ k = 1 → i = 0 ∧ j = 0 ∧ k = 0 := by
          intro i hi j hj k hk hEq
          have hEqP : a ^ i * b ^ j * c ^ k = 1 := by
            apply Subtype.ext; apply Subtype.ext; simpa [aG, bG, cG] using hEq
          have hk0 : k = 0 := by
            by_contra hkne
            have hck : c ^ k ∈ K2 := by
              have : c ^ k = (a ^ i * b ^ j)⁻¹ := eq_inv_of_mul_eq_one_right hEqP
              rw [this]
              exact Subgroup.inv_mem _ (Subgroup.mul_mem _
                (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
                (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _))
            have hk12 : k = 1 ∨ k = 2 := by omega
            rcases hk12 with rfl | rfl
            · exact hc_out (by simpa using hck)
            · have : c = (c ^ 2) ^ 2 := by
                rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, hex3 c, one_mul, pow_one]
              rw [this] at hc_out
              exact hc_out (Subgroup.pow_mem _ hck 2)
          subst hk0
          simp only [pow_zero, mul_one] at hEqP
          have hj0 : j = 0 := by
            by_contra hjne
            have hbj : b ^ j ∈ Subgroup.zpowers a := by
              have : b ^ j = (a ^ i)⁻¹ := eq_inv_of_mul_eq_one_right hEqP
              rw [this]; exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)
            have hj12 : j = 1 ∨ j = 2 := by omega
            rcases hj12 with rfl | rfl
            · exact hb_out (by simpa using hbj)
            · have : b = (b ^ 2) ^ 2 := by
                rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_add, hex3 b, one_mul, pow_one]
              rw [this] at hb_out
              exact hb_out (Subgroup.pow_mem _ hbj 2)
          subst hj0
          simp only [pow_zero, mul_one] at hEqP
          have hi0 : i = 0 := by
            have hdvd : 3 ∣ i := horda ▸ orderOf_dvd_iff_pow_eq_one.mpr hEqP
            exact Nat.eq_zero_of_dvd_of_lt hdvd hi
          exact ⟨hi0, rfl, rfl⟩
        obtain ⟨ι, hι_inj, hι_mem⟩ := hom_zmod_3_cube aG bG cG
          (hAcomm _ (a : A).2 _ (b : A).2) (hAcomm _ (a : A).2 _ (c : A).2)
          (hAcomm _ (b : A).2 _ (c : A).2) ha3G hb3G hc3G hind
        have hιA : ∀ x, ι x ∈ A := fun x =>
          ((Subgroup.closure_le _).mpr (by rintro u (rfl | rfl | rfl); exact (a : A).2; exact (b : A).2; exact (c : A).2)) (hι_mem x)
        obtain ⟨f, hf⟩ := genDih_emb A t htA ht2 htinv ι hι_inj hιA
        exact witness_dih_3_cube f hf hCI
  · -- Case `p ≥ 5`: `(Nat.card G).factorization p ≥ 2`, so `p ^ 2 ≤ Nat.card P`
    have hv2 : 2 ≤ (Nat.card G).factorization p := by omega
    have hPp2 : p ^ 2 ≤ Nat.card P := by
      rw [hPcard]; exact Nat.pow_le_pow_right hp.pos hv2
    by_cases hexp : ∃ x : P, x ^ p ≠ 1
    · -- Some `x : P` has `p ^ 2 ∣ orderOf x`, giving an element of order `p ^ 2`!
      obtain ⟨x, hxp⟩ := hexp
      obtain ⟨k, hk⟩ := hP_order x
      have hk2 : 2 ≤ k := by
        by_contra hlt; push Not at hlt
        have hdvd : p ^ k ∣ p := by simpa using Nat.pow_dvd_pow p (by omega : k ≤ 1)
        exact hxp (orderOf_dvd_iff_pow_eq_one.mp (hk.symm ▸ hdvd))
      let g : G := ((x : A) : G) ^ (p ^ (k - 2))
      have hordx : orderOf ((x : A) : G) = p ^ k := by
        rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hk]
      have hordg : orderOf g = p ^ 2 := by
        dsimp [g]
        rw [orderOf_pow' _ (by positivity), hordx]
        have hgcd : Nat.gcd (p ^ k) (p ^ (k - 2)) = p ^ (k - 2) :=
          Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega))
        rw [hgcd, Nat.pow_div (by omega : k - 2 ≤ k) hp.pos]
        have : k - (k - 2) = 2 := by omega
        rw [this]
      have : NeZero (p ^ 2) := ⟨by positivity⟩
      obtain ⟨f, hf⟩ := hom_zmod_of_order g hordg
      exact witness_zmod_p_sq hp hp5 f hf hCI
    · -- Every element of `P` has `x ^ p = 1`! Pick `a ≠ 1` and `b ∉ ⟨a⟩`!
      push Not at hexp
      have ha_ex : ∃ a : P, a ≠ 1 := by
        have : 1 < Nat.card P := by nlinarith
        have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp this; exact exists_ne (1 : P)
      obtain ⟨a, ha1⟩ := ha_ex
      have horda : orderOf a = p := by
        obtain ⟨k, hk⟩ := hP_order a
        have hdvd : p ^ k ∣ p := hk ▸ orderOf_dvd_iff_pow_eq_one.mpr (hexp a)
        have hle : p ^ k ≤ p := Nat.le_of_dvd hp.pos hdvd
        have hk0 : k ≠ 0 := fun h => ha1 (orderOf_eq_one_iff.mp (by rw [hk, h, pow_zero]))
        have hk1 : k = 1 := by
          by_contra hne
          have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
          nlinarith
        rw [hk, hk1, pow_one]
      have hb_ex : ∃ b : P, b ∉ Subgroup.zpowers a := by
        have hlt : Nat.card (Subgroup.zpowers a) < Nat.card P := by
          rw [Nat.card_zpowers, horda]; nlinarith
        by_contra hall; push Not at hall
        have hce : Nat.card (Subgroup.zpowers a) = Nat.card P :=
          Nat.card_congr ⟨Subtype.val, fun y => ⟨y, hall y⟩, fun _ => rfl, fun _ => rfl⟩
        omega
      obtain ⟨b, hb_out⟩ := hb_ex
      have hordb : orderOf b = p := by
        obtain ⟨k, hk⟩ := hP_order b
        have hb1 : b ≠ 1 := fun h => hb_out (h ▸ Subgroup.one_mem _)
        have hdvd : p ^ k ∣ p := hk ▸ orderOf_dvd_iff_pow_eq_one.mpr (hexp b)
        have hle : p ^ k ≤ p := Nat.le_of_dvd hp.pos hdvd
        have hk0 : k ≠ 0 := fun h => hb1 (orderOf_eq_one_iff.mp (by rw [hk, h, pow_zero]))
        have hk1 : k = 1 := by
          by_contra hne
          have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
          nlinarith
        rw [hk, hk1, pow_one]
      let aG : G := ((a : A) : G)
      let bG : G := ((b : A) : G)
      have hordaG : orderOf aG = p := by
        dsimp [aG]; rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, horda]
      have hordbG : orderOf bG = p := by
        dsimp [bG]; rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hordb]
      have hind : ∀ i < p, ∀ j < p, aG ^ i * bG ^ j = 1 → i = 0 ∧ j = 0 := by
        intro i hi j hj hEq
        have hEqP : a ^ i * b ^ j = 1 := by
          apply Subtype.ext; apply Subtype.ext; simpa [aG, bG] using hEq
        have hj0 : j = 0 := by
          by_contra hjne
          have hbj : b ^ j ∈ Subgroup.zpowers a := by
            have : b ^ j = (a ^ i)⁻¹ := eq_inv_of_mul_eq_one_right hEqP
            rw [this]; exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)
          have hjz : (j : ZMod p) ≠ 0 := by
            intro h; have := (ZMod.natCast_eq_zero_iff j p).mp h
            have := Nat.le_of_dvd (by omega) this; omega
          let u : ℕ := ((j : ZMod p)⁻¹).val
          have hu : (j * u) % p = 1 := by
            have h1 : ((j * u : ℕ) : ZMod p) = 1 := by
              push_cast; simp [u, mul_inv_cancel₀ hjz]
            have h2 := congrArg ZMod.val h1
            have : Fact (1 < p) := ⟨hp.one_lt⟩
            rwa [ZMod.val_natCast, ZMod.val_one p] at h2
          have : b = (b ^ j) ^ u := by
            rw [← pow_mul]
            conv_rhs => rw [← Nat.mod_add_div (j * u) p, pow_add, pow_mul, hexp b, one_pow, mul_one, hu, pow_one]
          rw [this] at hb_out
          exact hb_out (Subgroup.pow_mem _ hbj u)
        subst hj0
        simp only [pow_zero, mul_one] at hEqP
        have hi0 : i = 0 := by
          have hdvd : p ∣ i := horda ▸ orderOf_dvd_iff_pow_eq_one.mpr hEqP
          exact Nat.eq_zero_of_dvd_of_lt hdvd hi
        exact ⟨hi0, rfl⟩
      obtain ⟨ι, hι_inj, hι_mem⟩ := hom_zmod_prod aG bG (hAcomm _ (a : A).2 _ (b : A).2) hordaG hordbG hind
      have hιA : ∀ x, ι x ∈ A := fun x =>
        ((Subgroup.closure_le _).mpr (by rintro u (rfl | rfl); exact (a : A).2; exact (b : A).2)) (hι_mem x)
      obtain ⟨f, hf⟩ := genDih_emb A t htA ht2 htinv ι hι_inj hιA
      by_cases hm1 : IsSquare (-1 : ZMod p)
      · exact witness_dih_p2_sq hp5 hm1 f hf hCI
      · have hp7 : 7 ≤ p := by
          have hpne5 : p ≠ 5 := by
            rintro rfl
            exact hm1 ⟨(2 : ZMod 5), rfl⟩
          have hpne6 : p ≠ 6 := fun h => by subst h; norm_num at hp
          omega
        exact witness_dih_p2_nsq hp7 hm1 f hf hCI
