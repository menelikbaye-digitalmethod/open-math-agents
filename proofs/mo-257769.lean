import OMAStatements.S_mo_257769

/-!
Crux. For every field k : Type u, every natural number n, every Dynkin
orientation E : Fin n → Fin n → Prop, and every admissible two-sided ideal I
of PathAlgebra k E, put R := PathAlgebra k E ⧸ I.asIdeal. For every short exact
sequence 0 → X → Y → C → 0 of finitely generated left R-modules with X and Y
indecomposable, X → Y irreducible, and C simple, every minimal right almost
split homomorphism p : M → C from a finitely generated left R-module has
indecomposable domain. Here p is nonsplit, every nonsplit epimorphism and
every nonepimorphism Z → C from a finitely generated left R-module Z factors
through p, and every endomorphism d : M → M with p ∘ d = p is invertible.

For the finite family, use representations of the hereditary quiver and
restrict to those annihilated by I. Reflect at successive sinks in a fixed
topological order. At a sink, an indecomposable is either the sink simple
or the incoming sum map is onto. In the latter case replace the sink space
by the kernel of that map. Source reflection recovers the original object
and its endomorphisms. The reflection on dimensions preserves the positive
definite Dynkin form, so there are finitely many possible dimensions along
an orbit. An orbit that never reaches a sink simple gives a periodic orbit
of full sweeps. Its average is a nonzero nonnegative vector fixed by the
sweep. Each vertex changes only once in a sweep, so a fixed vector satisfies
twice its value at each vertex equals the sum of its neighbors. Positive
definiteness rules this out. Two indecomposables of the same dimension vector follow the same
reflection trace and reduce to the same sink simple. Choose one module
for each realized vector of norm squared two.

The lemmas below implement the dual of Krause's nonsimple argument. For
right almost split existence, take the sum of bases of nonisomorphic
indecomposables' maps to the cokernel. Minimize middle dimension by taking
the range of any noninvertible endomorphism preserving the map.

For a simple at v, embed the minimal right almost split domain in the
product of the coinduced modules at the outgoing neighbors by factoring
through a pullback. Two direct summands use disjoint outgoing coordinates.
Irreducibility forces the quotient to factor through each summand, while
the indecomposable kernel can fail surjectivity on at most one outgoing
arrow. A presentation supported on a single surjective arrow is impossible.
If the presentation uses several arrows, the two disjoint supports imply
that v has three outgoing arrows and is a source. Then each arm map lands
in the simple, and the irreducibility dichotomy applied to that arm gives
the same obstruction.
-/

namespace OMA
open CategoryTheory CategoryTheory.Limits OMA.S_mo_257769
open CategoryTheory.Preadditive

universe u

section Extensions

variable {R : Type u} [Ring R]
variable {X Y : ModuleCat.{u} R}

private noncomputable abbrev pullExtension (S : ShortComplex (ModuleCat.{u} R))
    {Z : ModuleCat.{u} R} (t : Z ⟶ S.X₃) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (pullback.lift S.f 0 (by rw [S.zero, zero_comp]))
    (pullback.snd S.g t) (pullback.lift_snd _ _ _)

private lemma pullExtension_f_fst (S : ShortComplex (ModuleCat.{u} R))
    {Z : ModuleCat.{u} R} (t : Z ⟶ S.X₃) :
    (pullExtension S t).f ≫ pullback.fst S.g t = S.f :=
  pullback.lift_fst _ _ _

private lemma pullExtension_shortExact (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) {Z : ModuleCat.{u} R} (t : Z ⟶ S.X₃) :
    (pullExtension S t).ShortExact := by
  let T := pullExtension S t
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  have hmono : Mono T.f := mono_of_mono_fac (pullExtension_f_fst S t)
  have hT : IsLimit (KernelFork.ofι T.f T.zero) := by
    apply KernelFork.IsLimit.ofι'
    intro W v hv
    have hv' : (v ≫ pullback.fst S.g t) ≫ S.g = 0 := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact (show v ≫ T.g = 0 from hv) ▸ zero_comp
    obtain ⟨w, hw⟩ := KernelFork.IsLimit.lift' hS.fIsKernel
      (v ≫ pullback.fst S.g t) hv'
    change W ⟶ S.X₁ at w
    change w ≫ S.f = _ at hw
    refine ⟨w, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, pullExtension_f_fst S t]
      exact hw
    · change (w ≫ T.f) ≫ T.g = v ≫ T.g
      rw [Category.assoc, T.zero, comp_zero, hv]
  exact ShortComplex.ShortExact.mk' (T.exact_of_f_is_kernel hT) hmono
    (Abelian.epi_pullback_of_epi_f S.g t)

private lemma finite_middle {S : ShortComplex (ModuleCat.{u} R)}
    (hs : S.ShortExact) [Module.Finite R S.X₁] [Module.Finite R S.X₃] :
    Module.Finite R S.X₂ :=
  Module.Finite.of_exact
    (LinearMap.exact_iff.mpr ((S.moduleCat_exact_iff_range_eq_ker).mp hs.exact).symm)
    ((ModuleCat.epi_iff_surjective S.g).mp hs.epi_g)

private lemma irreducible_extension_dichotomy
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (hX : Module.Finite R S.X₁) (hirr : IsIrreducibleMap S.f)
    {Z : ModuleCat.{u} R} (hZ : Module.Finite R Z) (t : Z ⟶ S.X₃) :
    (∃ a : Z ⟶ S.X₂, a ≫ S.g = t) ∨ (∃ b : S.X₂ ⟶ Z, b ≫ t = S.g) := by
  let T := pullExtension S t
  let d : T.X₂ ⟶ S.X₂ := pullback.fst S.g t
  have hd : T.f ≫ d = S.f := pullExtension_f_fst S t
  have hpb : d ≫ S.g = T.g ≫ t := pullback.condition
  have hT : T.ShortExact := pullExtension_shortExact S hS t
  have : Module.Finite R T.X₁ := hX
  have : Module.Finite R T.X₃ := hZ
  rcases hirr.2.2 T.X₂ (finite_middle hT) T.f d hd with ⟨⟨⟨r⟩⟩⟩ | ⟨⟨⟨s⟩⟩⟩
  · let σ := ShortComplex.Splitting.ofExactOfRetraction T hT.exact r.retraction r.id hT.epi_g
    exact Or.inl ⟨σ.s ≫ d, by rw [Category.assoc, hpb, ← Category.assoc, σ.s_g, Category.id_comp]⟩
  · exact Or.inr ⟨s.section_ ≫ T.g, by rw [Category.assoc, ← hpb, ← Category.assoc, s.id,
      Category.id_comp]⟩

private lemma cokernel_shortExact (f : X ⟶ Y) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  exact ShortComplex.ShortExact.mk' (S.exact_of_g_is_cokernel (cokernelIsCokernel f))
    (show Mono f from inferInstance) (show Epi (cokernel.π f) from inferInstance)

private lemma nonsplit_cokernel {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (hf : ¬ IsSplitMono S.f) : ¬ IsSplitEpi S.g := by
  rintro ⟨⟨s⟩⟩
  let σ := ShortComplex.Splitting.ofExactOfSection S hS.exact s.section_ s.id hS.mono_f
  exact hf (IsSplitMono.mk' ⟨σ.r, σ.f_r⟩)

private lemma finite_target {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) [Module.Finite R S.X₂] : Module.Finite R S.X₃ :=
  Module.Finite.of_surjective S.g.hom ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)

private lemma right_extension_iso
    {S T : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (hT : T.ShortExact)
    (e₁ : S.X₁ ≅ T.X₁) (e₃ : S.X₃ ≅ T.X₃)
    (hEnd : ∀ b : T.X₁ ⟶ T.X₁, b ≠ 0 → IsIso b)
    (hns : ¬ IsSplitEpi T.g)
    (d : S.X₂ ⟶ T.X₂) (hd : d ≫ T.g = S.g ≫ e₃.hom) :
    ∃ b : S.X₁ ⟶ T.X₁, IsIso b ∧ b ≫ T.f = S.f ≫ d ∧ IsIso d := by
  letI : Mono T.f := hT.mono_f
  letI : Epi S.g := hS.epi_g
  have hw : (S.f ≫ d) ≫ T.g = 0 := by
    rw [Category.assoc, hd, S.zero_assoc, zero_comp]
  let b := hT.exact.lift (S.f ≫ d) hw
  have hb : b ≫ T.f = S.f ≫ d := hT.exact.lift_f _ _
  have hne : b ≠ 0 := by
    intro h
    have hzero : S.f ≫ d = 0 := by rw [← hb, h, zero_comp]
    let c := hS.exact.desc d hzero
    have hc : S.g ≫ c = d := hS.exact.g_desc _ _
    apply hns
    refine IsSplitEpi.mk' ⟨e₃.inv ≫ c, ?_⟩
    have hcg : c ≫ T.g = e₃.hom := by
      apply (cancel_epi S.g).mp
      simpa only [← Category.assoc, hc] using hd
    rw [Category.assoc, hcg, Iso.inv_hom_id]
  have hne' : e₁.inv ≫ b ≠ 0 := by
    intro h
    exact hne ((cancel_epi e₁.inv).mp (h.trans comp_zero.symm))
  letI : IsIso (e₁.inv ≫ b) := hEnd _ hne'
  letI : IsIso b := IsIso.of_isIso_comp_left e₁.inv b
  let φ : S ⟶ T := ⟨b, d, e₃.hom, by exact hb, by exact hd⟩
  exact ⟨b, inferInstance, hb,
    ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' φ hS hT
      (show IsIso b from inferInstance) (show IsIso e₃.hom from inferInstance)⟩

private noncomputable abbrev pushExtension (S : ShortComplex (ModuleCat.{u} R))
    {Z : ModuleCat.{u} R} (a : S.X₁ ⟶ Z) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (pushout.inr S.f a)
    (pushout.desc S.g 0 (by rw [S.zero, comp_zero]))
    (pushout.inr_desc _ _ _)

private lemma pushExtension_inl_g (S : ShortComplex (ModuleCat.{u} R))
    {Z : ModuleCat.{u} R} (a : S.X₁ ⟶ Z) :
    pushout.inl S.f a ≫ (pushExtension S a).g = S.g :=
  pushout.inl_desc _ _ _

private lemma pushExtension_shortExact (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.ShortExact) {Z : ModuleCat.{u} R} (a : S.X₁ ⟶ Z) :
    (pushExtension S a).ShortExact := by
  let T := pushExtension S a
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  letI : Epi T.g := epi_of_epi_fac (pushExtension_inl_g S a)
  have hT : IsColimit (CokernelCofork.ofπ T.g T.zero) := by
    apply CokernelCofork.IsColimit.ofπ'
    intro W v hv
    have hv' : S.f ≫ pushout.inl S.f a ≫ v = 0 := by
      rw [← Category.assoc, pushout.condition, Category.assoc]
      change a ≫ T.f ≫ v = 0
      rw [hv, comp_zero]
    let w := hS.exact.desc (pushout.inl S.f a ≫ v) hv'
    refine ⟨w, ?_⟩
    apply pushout.hom_ext
    · rw [← Category.assoc, pushExtension_inl_g S a]
      exact hS.exact.g_desc _ _
    · change T.f ≫ T.g ≫ w = T.f ≫ v
      rw [← Category.assoc, T.zero, zero_comp, hv]
  exact ShortComplex.ShortExact.mk' (T.exact_of_g_is_cokernel hT)
    (Abelian.mono_pushout_of_mono_f S.f a) inferInstance

private lemma extension_of_extendable_map
    {S T : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (hT : T.ShortExact)
    (e₃ : S.X₃ ≅ T.X₃) (hX : Module.Finite R S.X₁) (hY : Module.Finite R S.X₂)
    (hL : Module.Finite R T.X₁)
    (hirr : IsIrreducibleMap S.f) (hnT : ¬ IsSplitMono T.f)
    (hLeft : ∀ (Z : ModuleCat.{u} R), Module.Finite R Z →
      ∀ a : T.X₁ ⟶ Z, ¬ IsSplitMono a → ∃ b : T.X₂ ⟶ Z, T.f ≫ b = a)
    (hEnd : ∀ b : S.X₁ ⟶ S.X₁, b ≠ 0 → IsIso b)
    (hCom : ∀ b : S.X₁ ⟶ S.X₁, ∃ d : S.X₂ ⟶ S.X₂, S.f ≫ d = b ≫ S.f)
    {J : ModuleCat.{u} R} (hJ : Module.Finite R J)
    (j : S.X₁ ⟶ J) [Mono j] (s : S.X₂ ⟶ T.X₁) :
    ∃ c : J ⟶ T.X₁, j ≫ c = S.f ≫ s := by
  let a := S.f ≫ s
  change ∃ c : J ⟶ T.X₁, j ≫ c = a
  by_contra! h
  let U := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
  let V := pushExtension U a
  have hU : U.ShortExact := cokernel_shortExact j
  have hV : V.ShortExact := pushExtension_shortExact U hU a
  letI : Epi T.g := hT.epi_g
  letI : Mono V.f := hV.mono_f
  have : Module.Finite R U.X₂ := hJ
  have : Module.Finite R V.X₁ := hL
  have : Module.Finite R V.X₃ := finite_target (S := U) hU
  have hnV : ¬ IsSplitMono V.f := by
    rintro ⟨⟨r⟩⟩
    apply h (pushout.inl U.f a ≫ r.retraction)
    change U.f ≫ pushout.inl U.f a ≫ r.retraction = a
    rw [← Category.assoc, pushout.condition, Category.assoc]
    change a ≫ V.f ≫ r.retraction = a
    rw [r.id, Category.comp_id]
  obtain ⟨g, hg⟩ := hLeft V.X₂ (finite_middle hV) V.f hnV
  have hg0 : T.f ≫ g ≫ V.g = 0 := by rw [← Category.assoc, hg, V.zero]
  let c := hT.exact.desc (g ≫ V.g) hg0
  have hc : T.g ≫ c = g ≫ V.g := hT.exact.g_desc _ _
  let W := pullExtension U (e₃.hom ≫ c)
  have hW : W.ShortExact := pullExtension_shortExact U hU _
  letI : Epi W.g := hW.epi_g
  have : Module.Finite R W.X₁ := hX
  have : Module.Finite R W.X₃ := finite_target (S := S) hS
  have hLift : ∃ b : W.X₂ ⟶ T.X₁, W.f ≫ b = a := by
    if hs : IsSplitEpi W.g then
      obtain ⟨⟨r⟩⟩ := hs
      let σ := ShortComplex.Splitting.ofExactOfSection W hW.exact r.section_ r.id hW.mono_f
      exact ⟨σ.r ≫ a, by rw [← Category.assoc, σ.f_r, Category.id_comp]⟩
    else
      have hd' : ∃ d : W.X₂ ⟶ S.X₂, d ≫ S.g = W.g := by
        rcases irreducible_extension_dichotomy hS hX hirr (finite_middle hW) W.g with
          ⟨d, hd⟩ | ⟨d, hd⟩
        · exact ⟨d, hd⟩
        · obtain ⟨_, _, _, hdIso⟩ := right_extension_iso hS hW (Iso.refl _) (Iso.refl _)
            hEnd hs d (by simpa using hd)
          letI : IsIso d := hdIso
          refine ⟨inv d, ?_⟩
          rw [← hd, IsIso.inv_hom_id_assoc]
      obtain ⟨d, hd⟩ := hd'
      obtain ⟨b, hbIso, hb, _⟩ := right_extension_iso hW hS (Iso.refl _) (Iso.refl _)
        hEnd (nonsplit_cokernel hS hirr.1) d (by simpa using hd)
      letI : IsIso b := hbIso
      obtain ⟨d', hd'⟩ := hCom (inv b)
      refine ⟨d ≫ d' ≫ s, ?_⟩
      rw [← Category.assoc, ← Category.assoc, ← hb, Category.assoc b, hd',
        IsIso.hom_inv_id_assoc]
  obtain ⟨b, hb⟩ := hLift
  let v : W.X₂ ⟶ V.X₂ := pullback.fst U.g (e₃.hom ≫ c) ≫ pushout.inl U.f a
  have hv : W.f ≫ v = a ≫ V.f := by
    rw [← Category.assoc, pullExtension_f_fst]
    exact pushout.condition
  have hδ : W.f ≫ (v - b ≫ V.f) = 0 := by
    rw [comp_sub, hv, ← Category.assoc, hb, sub_self]
  let m := hW.exact.desc (v - b ≫ V.f) hδ
  have hm : W.g ≫ m = v - b ≫ V.f := hW.exact.g_desc _ _
  have hm' : m ≫ V.g = e₃.hom ≫ c := by
    apply (cancel_epi W.g).mp
    rw [← Category.assoc, hm, sub_comp, Category.assoc b, V.zero, comp_zero, sub_zero]
    dsimp only [v]
    rw [Category.assoc, pushExtension_inl_g, pullback.condition]
  have hε : (g - T.g ≫ e₃.inv ≫ m) ≫ V.g = 0 := by
    rw [sub_comp, Category.assoc, Category.assoc, hm', Iso.inv_hom_id_assoc, ← hc, sub_self]
  let r := hV.exact.lift _ hε
  have hr : r ≫ V.f = g - T.g ≫ e₃.inv ≫ m := hV.exact.lift_f _ _
  apply hnT
  refine IsSplitMono.mk' ⟨r, (cancel_mono V.f).mp ?_⟩
  rw [Category.assoc, hr, comp_sub, hg, T.zero_assoc, zero_comp, sub_zero, Category.id_comp]

private lemma iso_of_splitMono_into_indecomposable
    (hY : Indecomposable Y) (hX : ¬ IsZero X)
    (f : X ⟶ Y) (r : Y ⟶ X) (hr : f ≫ r = 𝟙 X) : IsIso f := by
  letI : Mono f := mono_of_mono_fac hr
  let T := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hT : T.ShortExact := cokernel_shortExact f
  let σ := ShortComplex.Splitting.ofExactOfRetraction T hT.exact r hr hT.epi_g
  have hz : IsZero T.X₃ := (hY.2 _ _ σ.isoBinaryBiproduct).resolve_left hX
  have hg : T.g = 0 := hz.eq_of_tgt _ _
  have hid := σ.id
  rw [hg, zero_comp, add_zero] at hid
  exact ⟨⟨r, hr, hid⟩⟩

private lemma minimal_summand
    {M C A B : ModuleCat.{u} R} (p : M ⟶ C)
    (hmin : ∀ d : M ⟶ M, d ≫ p = p → IsIso d)
    (u : A ⟶ M) (u' : M ⟶ A) (v : B ⟶ M)
    (hu : u ≫ u' = 𝟙 A) (hv : v ≫ u' = 0) (hA : ¬ IsZero A)
    (b : A ⟶ B) (hb : b ≫ v ≫ p = u ≫ p) : False := by
  let d : M ⟶ M := 𝟙 M - u' ≫ u + u' ≫ b ≫ v
  have hd : d ≫ p = p := by
    simp only [d, add_comp, sub_comp, Category.id_comp, Category.assoc, hb, sub_add_cancel]
  letI : IsIso d := hmin _ hd
  have hz : d ≫ u' = 0 := by
    simp only [d, add_comp, sub_comp, Category.id_comp, Category.assoc, hu, hv,
      Category.comp_id, comp_zero, sub_self, add_zero]
  have hz' : u' = 0 := (cancel_epi d).mp (hz.trans comp_zero.symm)
  exact hA ((IsZero.iff_id_eq_zero A).mpr (by rw [← hu, hz', comp_zero]))

private lemma factors_through_summands
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (hX : Module.Finite R S.X₁) (hY : Indecomposable S.X₂) (hirr : IsIrreducibleMap S.f)
    {M A B : ModuleCat.{u} R} (p : M ⟶ S.X₃) (e : M ≅ A ⊞ B)
    (hA : Module.Finite R A) (hB : Module.Finite R B)
    (hnA : ¬ IsZero A) (hnB : ¬ IsZero B)
    (hfac : ∃ a : S.X₂ ⟶ M, a ≫ p = S.g)
    (hmin : ∀ d : M ⟶ M, d ≫ p = p → IsIso d) :
    (∃ a : S.X₂ ⟶ A, a ≫ biprod.inl ≫ e.inv ≫ p = S.g) ∧
    (∃ b : S.X₂ ⟶ B, b ≫ biprod.inr ≫ e.inv ≫ p = S.g) := by
  let u : A ⟶ M := biprod.inl ≫ e.inv
  let u' : M ⟶ A := e.hom ≫ biprod.fst
  let v : B ⟶ M := biprod.inr ≫ e.inv
  let v' : M ⟶ B := e.hom ≫ biprod.snd
  have huu : u ≫ u' = 𝟙 A := by simp [u, u']
  have hvv : v ≫ v' = 𝟙 B := by simp [v, v']
  have huv : u ≫ v' = 0 := by simp [u, v']
  have hvu : v ≫ u' = 0 := by simp [v, u']
  change (∃ a : S.X₂ ⟶ A, a ≫ u ≫ p = S.g) ∧ (∃ b : S.X₂ ⟶ B, b ≫ v ≫ p = S.g)
  have hNoLift (a : A ⟶ S.X₂) (b : B ⟶ S.X₂)
      (ha : a ≫ S.g = u ≫ p) (hb : b ≫ S.g = v ≫ p) : False := by
    obtain ⟨r, hr⟩ := hfac
    let s := e.hom ≫ biprod.desc a b
    have hs : s ≫ S.g = p := by
      apply (cancel_epi e.inv).mp
      simp only [s]
      apply biprod.hom_ext'
      · simpa [Category.assoc, u] using ha
      · simpa [Category.assoc, v] using hb
    have hsr : (s ≫ r) ≫ p = p := by rw [Category.assoc, hr, hs]
    letI : IsIso (s ≫ r) := hmin _ hsr
    let r' := r ≫ inv (s ≫ r)
    have hs' : s ≫ r' = 𝟙 M := by
      change s ≫ r ≫ inv (s ≫ r) = 𝟙 M
      rw [← Category.assoc, IsIso.hom_inv_id]
    have hdec : (u ≫ s) ≫ r' ≫ u' = 𝟙 A := by
      simp only [Category.assoc, ← Category.assoc s, hs', Category.id_comp, huu]
    letI : IsIso (u ≫ s) := iso_of_splitMono_into_indecomposable hY hnA
      _ (r' ≫ u') hdec
    have hzero : u ≫ s ≫ r' ≫ v' = 0 := by
      rw [← Category.assoc s, hs', Category.id_comp, huv]
    have hzero' : r' ≫ v' = 0 := (cancel_epi (u ≫ s)).mp
      (by simpa only [Category.assoc, comp_zero] using hzero)
    have hz : v' = 0 := by
      rw [← Category.id_comp v', ← hs', Category.assoc, hzero', comp_zero]
    exact hnB ((IsZero.iff_id_eq_zero B).mpr (by rw [← hvv, hz, comp_zero]))
  rcases irreducible_extension_dichotomy hS hX hirr hA (u ≫ p) with ⟨a, ha⟩ | hAu
  · rcases irreducible_extension_dichotomy hS hX hirr hB (v ≫ p) with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact (hNoLift a b ha hb).elim
    · exact (minimal_summand p hmin u u' v huu hvu hnA (a ≫ b)
        (by rw [Category.assoc, hb, ha])).elim
  · refine ⟨hAu, ?_⟩
    apply (irreducible_extension_dichotomy hS hX hirr hB (v ≫ p)).resolve_left
    rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := hAu
    exact minimal_summand p hmin v v' u hvv huv hnB (b ≫ a)
      (by rw [Category.assoc, ha, hb])

private lemma indecomposable_target
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (hX : Module.Finite R S.X₁) (hY : Module.Finite R S.X₂)
    (hirr : IsIrreducibleMap S.f) : Indecomposable S.X₃ := by
  have hns := nonsplit_cokernel hS hirr.1
  have : Epi S.g := hS.epi_g
  refine ⟨fun h => hns (IsSplitEpi.mk' ⟨0, h.eq_of_src _ _⟩), ?_⟩
  intro A B e
  by_contra h
  push Not at h
  have : Module.Finite R S.X₃ := finite_target hS
  let a : A ⟶ S.X₃ := biprod.inl ≫ e.inv
  let b : B ⟶ S.X₃ := biprod.inr ≫ e.inv
  have hA : Module.Finite R A := by
    have hp : Epi (e.hom ≫ biprod.fst : S.X₃ ⟶ A) := inferInstance
    exact Module.Finite.of_surjective _ ((ModuleCat.epi_iff_surjective _).mp hp)
  have hB : Module.Finite R B := by
    have hp : Epi (e.hom ≫ biprod.snd : S.X₃ ⟶ B) := inferInstance
    exact Module.Finite.of_surjective _ ((ModuleCat.epi_iff_surjective _).mp hp)
  obtain ⟨ra, hra⟩ : ∃ ra : A ⟶ S.X₂, ra ≫ S.g = a := by
    apply (irreducible_extension_dichotomy hS hX hirr hA a).resolve_right
    rintro ⟨d, hd⟩
    have hz : S.g ≫ e.hom ≫ biprod.snd = 0 := by
      rw [← hd]
      simp [a, Category.assoc]
    have : (biprod.snd : A ⊞ B ⟶ B) = 0 := by
      exact (cancel_epi (S.g ≫ e.hom)).mp (by simpa [Category.assoc] using hz)
    exact h.2 ((IsZero.iff_id_eq_zero B).mpr (by rw [← biprod.inr_snd, this, comp_zero]))
  obtain ⟨rb, hrb⟩ : ∃ rb : B ⟶ S.X₂, rb ≫ S.g = b := by
    apply (irreducible_extension_dichotomy hS hX hirr hB b).resolve_right
    rintro ⟨d, hd⟩
    have hz : S.g ≫ e.hom ≫ biprod.fst = 0 := by
      rw [← hd]
      simp [b, Category.assoc]
    have : (biprod.fst : A ⊞ B ⟶ A) = 0 := by
      exact (cancel_epi (S.g ≫ e.hom)).mp (by simpa [Category.assoc] using hz)
    exact h.1 ((IsZero.iff_id_eq_zero A).mpr (by rw [← biprod.inl_fst, this, comp_zero]))
  apply hns
  refine IsSplitEpi.mk' ⟨e.hom ≫ biprod.desc ra rb, ?_⟩
  rw [Category.assoc, ← cancel_epi e.inv]
  simp only [Iso.inv_hom_id_assoc, Category.comp_id]
  apply biprod.hom_ext' <;> simp [hra, hrb, a, b]

private lemma zero_of_factors_nonsplit
    {M C : ModuleCat.{u} R} {p : M ⟶ C}
    (hns : ¬ IsSplitEpi p) (hEnd : ∀ b : C ⟶ C, b ≠ 0 → IsIso b) (b : C ⟶ M) :
    b ≫ p = 0 := by
  by_contra h
  letI : IsIso (b ≫ p) := hEnd _ h
  apply hns
  refine IsSplitEpi.mk' ⟨inv (b ≫ p) ≫ b, ?_⟩
  rw [Category.assoc, IsIso.inv_hom_id]

private lemma simple_of_decomposable_middle [IsNoetherianRing R]
    {S T : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (hT : T.ShortExact)
    (e₃ : S.X₃ ≅ T.X₃)
    (hX : Module.Finite R S.X₁) (hYfin : Module.Finite R S.X₂)
    (hL : Module.Finite R T.X₁) (hM : Module.Finite R T.X₂)
    (hY : Indecomposable S.X₂) (hirr : IsIrreducibleMap S.f)
    (hnT : ¬ IsSplitMono T.f)
    (hLeft : ∀ (Z : ModuleCat.{u} R), Module.Finite R Z →
      ∀ a : T.X₁ ⟶ Z, ¬ IsSplitMono a → ∃ b : T.X₂ ⟶ Z, T.f ≫ b = a)
    (hRight : ∀ (Z : ModuleCat.{u} R), Module.Finite R Z →
      ∀ a : Z ⟶ T.X₃, ¬ IsSplitEpi a → ∃ b : Z ⟶ T.X₂, b ≫ T.g = a)
    (hmin : ∀ d : T.X₂ ⟶ T.X₂, d ≫ T.g = T.g → IsIso d)
    (hEnd : ∀ b : S.X₁ ⟶ S.X₁, b ≠ 0 → IsIso b)
    (hEndC : ∀ b : S.X₃ ⟶ S.X₃, b ≠ 0 → IsIso b)
    (hCom : ∀ b : S.X₁ ⟶ S.X₁, ∃ d : S.X₂ ⟶ S.X₂, S.f ≫ d = b ≫ S.f)
    {J : ModuleCat.{u} R} [Injective J] (hJ : Module.Finite R J)
    (j : S.X₁ ⟶ J) [Mono j]
    {A B : ModuleCat.{u} R} (e : T.X₂ ≅ A ⊞ B) (hnA : ¬ IsZero A) (hnB : ¬ IsZero B) :
    Simple S.X₃ := by
  letI : Mono S.f := hS.mono_f
  letI : Epi S.g := hS.epi_g
  letI : Mono T.f := hT.mono_f
  have hC : Module.Finite R S.X₃ := finite_target hS
  have hns := nonsplit_cokernel hS hirr.1
  let p := T.g ≫ e₃.inv
  have hpns : ¬ IsSplitEpi p := by
    rintro ⟨⟨r⟩⟩
    apply nonsplit_cokernel hT hnT
    refine IsSplitEpi.mk' ⟨e₃.inv ≫ r.section_, ?_⟩
    have hr : (r.section_ ≫ T.g) ≫ e₃.inv = 𝟙 S.X₃ := by
      simpa only [Category.assoc, p] using r.id
    have hr' : r.section_ ≫ T.g = e₃.hom := (cancel_mono e₃.inv).mp
      (hr.trans e₃.hom_inv_id.symm)
    rw [Category.assoc, hr', e₃.inv_hom_id]
  have hpmin (d : T.X₂ ⟶ T.X₂) (hd : d ≫ p = p) : IsIso d :=
    hmin d ((cancel_mono e₃.inv).mp (by simpa only [Category.assoc, p] using hd))
  have hfac : ∃ a : S.X₂ ⟶ T.X₂, a ≫ p = S.g := by
    obtain ⟨a, ha⟩ := hRight S.X₂ hYfin (S.g ≫ e₃.hom) (by
      rintro ⟨⟨r⟩⟩
      apply hns
      refine IsSplitEpi.mk' ⟨e₃.hom ≫ r.section_, ?_⟩
      apply (cancel_mono e₃.hom).mp
      simp only [Category.assoc, r.id, Category.comp_id, Category.id_comp])
    exact ⟨a, by simp [p, ← Category.assoc a, ha, Category.assoc]⟩
  let u : A ⟶ T.X₂ := biprod.inl ≫ e.inv
  let u' : T.X₂ ⟶ A := e.hom ≫ biprod.fst
  let v : B ⟶ T.X₂ := biprod.inr ≫ e.inv
  letI : Epi u' := inferInstanceAs (Epi (e.hom ≫ biprod.fst))
  have hA : Module.Finite R A :=
    Module.Finite.of_surjective u'.hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  have hB : Module.Finite R B :=
    Module.Finite.of_surjective (e.hom ≫ biprod.snd).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
    factors_through_summands hS hX hY hirr p e hA hB hnA hnB hfac hpmin
  change a ≫ u ≫ p = S.g at ha
  change b ≫ v ≫ p = S.g at hb
  have hz : (a ≫ u - b ≫ v) ≫ T.g = 0 := by
    apply (cancel_mono e₃.inv).mp
    change (a ≫ u - b ≫ v) ≫ p = 0 ≫ e₃.inv
    simp only [zero_comp, sub_comp, Category.assoc, ha, hb, sub_self]
  let s := hT.exact.lift (a ≫ u - b ≫ v) hz
  have hs : s ≫ T.f = a ≫ u - b ≫ v := hT.exact.lift_f _ _
  obtain ⟨c, hc⟩ := extension_of_extendable_map hS hT e₃ hX hYfin hL hirr hnT
    hLeft hEnd hCom hJ j s
  let d := c ≫ T.f ≫ u'
  let w := Injective.factorThru j S.f
  have hw : S.f ≫ w = j := Injective.comp_factorThru j S.f
  have hfd : j ≫ d = S.f ≫ a := by
    have huu : u ≫ u' = 𝟙 A := by simp [u, u']
    have hvu : v ≫ u' = 0 := by simp [v, u']
    change j ≫ c ≫ T.f ≫ u' = S.f ≫ a
    rw [← Category.assoc j, hc, Category.assoc, ← Category.assoc s,
      hs, sub_comp, Category.assoc a, huu, Category.comp_id, Category.assoc b, hvu, comp_zero,
      sub_zero]
  have hzero : S.f ≫ (a - w ≫ d) = 0 := by
    rw [comp_sub, ← Category.assoc S.f w, hw, hfd, sub_self]
  let c' := hS.exact.desc (a - w ≫ d) hzero
  have hc' : S.g ≫ c' = a - w ≫ d := hS.exact.g_desc _ _
  have hq : S.g = w ≫ d ≫ u ≫ p := by
    have he := zero_of_factors_nonsplit hpns hEndC (c' ≫ u)
    have he' : (S.g ≫ c') ≫ u ≫ p = 0 := by rw [Category.assoc, ← Category.assoc c', he, comp_zero]
    rw [hc', sub_comp, ha, Category.assoc, sub_eq_zero] at he'
    exact he'
  refine ⟨?_⟩
  intro Z t ht
  constructor
  · intro hIso h0
    letI : IsIso t := hIso
    have hId : 𝟙 S.X₃ = 0 := calc
      𝟙 S.X₃ = inv t ≫ t := (IsIso.inv_hom_id t).symm
      _ = inv t ≫ 0 := congrArg (fun a : Z ⟶ S.X₃ => inv t ≫ a) h0
      _ = 0 := comp_zero
    exact (indecomposable_target hS hX hYfin hirr).1
      ((IsZero.iff_id_eq_zero S.X₃).mpr hId)
  · intro ht0
    by_contra hIso
    have : IsNoetherian R Z :=
      isNoetherian_of_injective t.hom ((ModuleCat.mono_iff_injective _).mp ht)
    have hZ : Module.Finite R Z := inferInstance
    obtain ⟨r, hr⟩ := (irreducible_extension_dichotomy hS hX hirr hZ t).resolve_right (by
      rintro ⟨r, hr⟩
      letI : Epi t := epi_of_epi_fac hr
      exact hIso (isIso_of_mono_of_epi t))
    let l := Injective.factorThru (r ≫ w) t
    have hl : t ≫ l = r ≫ w := Injective.comp_factorThru _ _
    have hf := zero_of_factors_nonsplit hpns hEndC (l ≫ d ≫ u)
    apply ht0
    calc
      t = r ≫ S.g := hr.symm
      _ = (r ≫ w) ≫ d ≫ u ≫ p := by rw [hq]; simp only [Category.assoc]
      _ = t ≫ ((l ≫ d ≫ u) ≫ p) := by rw [← hl]; simp only [Category.assoc]
      _ = 0 := by rw [hf, comp_zero]

private lemma ar_of_minimal_right
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (hC : Module.Finite R S.X₃) (hns : ¬ IsSplitEpi S.g)
    (hRight : ∀ (Z : ModuleCat.{u} R), Module.Finite R Z →
      ∀ a : Z ⟶ S.X₃, ¬ IsSplitEpi a → ∃ b : Z ⟶ S.X₂, b ≫ S.g = a)
    (hmin : ∀ d : S.X₂ ⟶ S.X₂, d ≫ S.g = S.g → IsIso d) :
    IsARSequence S.f S.g := by
  letI : Mono S.f := hS.mono_f
  have hnf : ¬ IsSplitMono S.f := by
    rintro ⟨⟨r⟩⟩
    let σ := ShortComplex.Splitting.ofExactOfRetraction S hS.exact r.retraction r.id hS.epi_g
    exact hns (IsSplitEpi.mk' ⟨σ.s, σ.s_g⟩)
  refine ⟨hS.mono_f, hS.epi_g, (S.moduleCat_exact_iff_range_eq_ker.mp hS.exact),
    hnf, hns, ?_, hRight⟩
  intro Z hZ a ha
  let V := pushExtension S a
  let k : S.X₂ ⟶ V.X₂ := pushout.inl S.f a
  have hV : V.ShortExact := pushExtension_shortExact S hS a
  have hk : k ≫ V.g = S.g := pushExtension_inl_g S a
  have hkf : S.f ≫ k = a ≫ V.f := pushout.condition
  have : Module.Finite R V.X₁ := hZ
  have : Module.Finite R V.X₃ := hC
  by_cases hsp : IsSplitEpi V.g
  · obtain ⟨⟨r⟩⟩ := hsp
    let σ := ShortComplex.Splitting.ofExactOfSection V hV.exact r.section_ r.id hV.mono_f
    exact ⟨k ≫ σ.r, by rw [← Category.assoc, hkf, Category.assoc, σ.f_r, Category.comp_id]⟩
  · obtain ⟨b, hb⟩ := hRight V.X₂ (finite_middle hV) V.g hsp
    have hkb : (k ≫ b) ≫ S.g = S.g := by rw [Category.assoc, hb, hk]
    letI : IsIso (k ≫ b) := hmin _ hkb
    have hi : inv (k ≫ b) ≫ S.g = S.g := by
      apply (cancel_epi (k ≫ b)).mp
      rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp, hkb]
    have hzero : (V.f ≫ b) ≫ S.g = 0 := by rw [Category.assoc, hb, V.zero]
    have hzero' : (S.f ≫ inv (k ≫ b)) ≫ S.g = 0 := by rw [Category.assoc, hi, S.zero]
    let r := hS.exact.lift (V.f ≫ b) hzero
    let r' := hS.exact.lift (S.f ≫ inv (k ≫ b)) hzero'
    have hr : r ≫ S.f = V.f ≫ b := hS.exact.lift_f _ _
    have hr' : r' ≫ S.f = S.f ≫ inv (k ≫ b) := hS.exact.lift_f _ _
    exfalso
    apply ha
    refine IsSplitMono.mk' ⟨r ≫ r', (cancel_mono S.f).mp ?_⟩
    calc
      (a ≫ r ≫ r') ≫ S.f = a ≫ r ≫ S.f ≫ inv (k ≫ b) := by
        simp only [Category.assoc, hr']
      _ = S.f ≫ (k ≫ b) ≫ inv (k ≫ b) := by
        rw [← Category.assoc r, hr, ← Category.assoc a, ← Category.assoc a, ← hkf]
        simp only [Category.assoc]
      _ = 𝟙 S.X₁ ≫ S.f := by rw [IsIso.hom_inv_id, Category.comp_id, Category.id_comp]

end Extensions

private lemma boundAlgebra_finite (k : Type u) [Field k] {n : ℕ} {E : Fin n → Fin n → Prop}
    (I : TwoSidedIdeal (PathAlgebra k E)) : Module.Finite k (PathAlgebra k E ⧸ I.asIdeal) := by
  let m := (PathAlgebra k E).val.toLinearMap
  have : IsNoetherian k (PathAlgebra k E) := isNoetherian_of_injective m Subtype.val_injective
  exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ k I.asIdeal).toLinearMap
    (Ideal.Quotient.mkₐ_surjective k I.asIdeal)

private lemma boundAlgebra_noetherian (k : Type u) [Field k] {n : ℕ}
    {E : Fin n → Fin n → Prop} (I : TwoSidedIdeal (PathAlgebra k E)) :
    IsNoetherianRing (PathAlgebra k E ⧸ I.asIdeal) := by
  have := boundAlgebra_finite k I
  exact IsNoetherianRing.of_finite k _

private lemma finite_injective_embedding {k R : Type u} [Field k] [Ring R] [Algebra k R]
    [Module.Finite k R] (X : ModuleCat.{u} R) [Module.Finite R X] :
    ∃ J : ModuleCat.{u} R, Module.Finite R J ∧ Injective J ∧ ∃ j : X ⟶ J, Mono j := by
  let F := ModuleCat.restrictScalars.{u} (algebraMap k R)
  let G := ModuleCat.coextendScalars.{u, u, u} (algebraMap k R)
  let adj : F ⊣ G := ModuleCat.restrictCoextendScalarsAdj (algebraMap k R)
  let Y := F.obj X
  let D := F.obj (ModuleCat.of R R)
  let J := G.obj Y
  letI : Module k X := Module.restrictScalars k R X
  letI : IsScalarTower k R X := IsScalarTower.restrictScalars k R X
  have hX : Module.Finite k X := Module.Finite.trans (R := k) R X
  have : Module.Finite k Y := hX
  let m : R →ₗ[k] D :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => Algebra.smul_def r x }
  have : Module.Finite k D := Module.Finite.of_surjective m (fun x => ⟨x, rfl⟩)
  letI : Module k J := Module.restrictScalars k R J
  letI : IsScalarTower k R J := IsScalarTower.restrictScalars k R J
  let eR := ModuleCat.CoextendScalars.equiv (algebraMap k R) Y
  let e : J ≃ₗ[k] (D →ₗ[k] Y) :=
    { eR.toAddEquiv with
      map_smul' := fun r g => by
        apply LinearMap.ext
        intro s
        change eR g ((show R from s) * algebraMap k R r) = r • eR g s
        rw [← Algebra.commutes r (show R from s)]
        exact (eR g).map_smul r s }
  have : Module.Finite k J := Module.Finite.equiv e.symm
  letI : Injective Y := ⟨by
    intro A B g f hf
    obtain ⟨s, hs⟩ := f.hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
    refine ⟨ModuleCat.ofHom (g.hom.comp s), ?_⟩
    ext x
    change g.hom (s (f.hom x)) = g.hom x
    rw [show s (f.hom x) = x from DFunLike.congr_fun hs x]⟩
  refine ⟨J, Module.Finite.of_restrictScalars_finite k R J,
    Injective.injective_of_adjoint adj Y, adj.unit.app X, ?_⟩
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y hxy
  have h := congrArg (fun g : J => eR g (1 : R)) hxy
  change (1 : R) • x = (1 : R) • y at h
  simpa using h

private def scalarEnd {k R : Type u} [Field k] [Ring R] [Algebra k R]
    (M : ModuleCat.{u} R) (c : k) : M ⟶ M :=
  ModuleCat.ofHom
    { toFun := fun x => algebraMap k R c • x
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun r x => by
        change algebraMap k R c • (r • x) = r • (algebraMap k R c • x)
        rw [smul_smul, smul_smul, Algebra.commutes] }

private lemma scalar_end_properties {k R : Type u} [Field k] [Ring R] [Algebra k R]
    {X Y : ModuleCat.{u} R} (f : X ⟶ Y)
    (hScalar : ∀ b : X ⟶ X, ∃ c : k, ∀ x, b.hom x = algebraMap k R c • x) :
    (∀ b : X ⟶ X, b ≠ 0 → IsIso b) ∧
    (∀ b : X ⟶ X, ∃ d : Y ⟶ Y, f ≫ d = b ≫ f) := by
  have he (b : X ⟶ X) : ∃ c : k, b = scalarEnd X c := by
    obtain ⟨c, hc⟩ := hScalar b
    refine ⟨c, ?_⟩
    ext x
    exact hc x
  constructor
  · intro b hb
    obtain ⟨c, rfl⟩ := he b
    have hc : c ≠ 0 := by
      rintro rfl
      apply hb
      ext x
      change algebraMap k R 0 • x = 0
      rw [map_zero, zero_smul]
    refine ⟨⟨scalarEnd X c⁻¹, ?_, ?_⟩⟩
    · ext x
      change algebraMap k R c⁻¹ • (algebraMap k R c • x) = x
      rw [smul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]
    · ext x
      change algebraMap k R c • (algebraMap k R c⁻¹ • x) = x
      rw [smul_smul, ← map_mul, mul_inv_cancel₀ hc, map_one, one_smul]
  · intro b
    obtain ⟨c, rfl⟩ := he b
    refine ⟨scalarEnd Y c, ?_⟩
    ext x
    exact (f.hom.map_smul (algebraMap k R c) x).symm

private structure QuiverRep (k : Type u) [Field k] {n : ℕ}
    (E : Fin n → Fin n → Prop) where
  space : Fin n → ModuleCat.{u} k
  arrow : ∀ {i j}, E i j → space i →ₗ[k] space j

private structure RepHom {k : Type u} [Field k] {n : ℕ}
    {E : Fin n → Fin n → Prop} (V W : QuiverRep k E) where
  app : ∀ i, V.space i →ₗ[k] W.space i
  natural : ∀ {i j} (h : E i j) (x : V.space i),
    app j (V.arrow h x) = W.arrow h (app i x)

private structure RepIso {k : Type u} [Field k] {n : ℕ}
    {E : Fin n → Fin n → Prop} (V W : QuiverRep k E) where
  app : ∀ i, V.space i ≃ₗ[k] W.space i
  natural : ∀ {i j} (h : E i j) (x : V.space i),
    app j (V.arrow h x) = W.arrow h (app i x)

private def RepIndecomposable {k : Type u} [Field k] {n : ℕ}
    {E : Fin n → Fin n → Prop} (V : QuiverRep k E) : Prop :=
  (∃ i, ∃ x : V.space i, x ≠ 0) ∧
    ∀ f : RepHom V V, (∀ i x, f.app i (f.app i x) = f.app i x) →
      (∀ i x, f.app i x = 0) ∨ (∀ i x, f.app i x = x)

private def RepScalar {k : Type u} [Field k] {n : ℕ}
    {E : Fin n → Fin n → Prop} (V : QuiverRep k E) : Prop :=
  ∀ f : RepHom V V, ∃ c : k, ∀ i x, f.app i x = c • x

private lemma module_idempotent {A : Type u} [Ring A] {X : ModuleCat.{u} A}
    (hX : Indecomposable X) (d : Module.End A X) (hd : IsIdempotentElem d) :
    (∀ x, d x = 0) ∨ (∀ x, d x = x) := by
  let P := ModuleCat.of A d.range
  let Q := ModuleCat.of A d.ker
  obtain ⟨hc, _⟩ := LinearMap.isIdempotentElem_iff_eq_projection_range_ker.mp hd
  let e : X ≅ P ⊞ Q := (d.range.prodEquivOfIsCompl d.ker hc).symm.toModuleIso ≪≫
    (ModuleCat.biprodIsoProd P Q).symm
  rcases hX.2 P Q e with hP | hQ
  · left
    have hSub : Subsingleton P := ModuleCat.subsingleton_of_isZero hP
    intro x
    exact congrArg Subtype.val (hSub.elim (d.rangeRestrict x) 0)
  · right
    have hSub : Subsingleton Q := ModuleCat.subsingleton_of_isZero hQ
    intro x
    have hker : x - d x ∈ d.ker := by
      rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, hd.eq, sub_self]
    have hzero : x - d x = 0 := congrArg Subtype.val (hSub.elim ⟨x - d x, hker⟩ 0)
    exact (sub_eq_zero.mp hzero).symm

section PathCoordinates

variable {k : Type u} [Field k] {n : ℕ} {E : Fin n → Fin n → Prop}

private abbrev vertexUnit (i : Fin n) : PathAlgebra k E :=
  pathBasis (@Quiver.Path.nil _ (quiverOf E) i)

private abbrev arrowUnit {i j : Fin n} (h : E i j) : PathAlgebra k E :=
  pathBasis (@Quiver.Hom.toPath _ (quiverOf E) i j ⟨h⟩)

private lemma pathUnit_mul {i j l : Fin n} (p : DirectedPath E i j) (q : DirectedPath E j l) :
    pathBasis (k := k) q * pathBasis p = pathBasis (@Quiver.Path.comp _ (quiverOf E) _ _ _ p q) := by
  apply Subtype.ext
  change Matrix.single l j (1 : k) * Matrix.single j i 1 = Matrix.single l i 1
  rw [Matrix.single_mul_single_same, one_mul]

private lemma pathUnit_mul_zero {i j l m : Fin n} (p : DirectedPath E i j)
    (q : DirectedPath E l m) (h : j ≠ l) : pathBasis (k := k) q * pathBasis p = 0 := by
  apply Subtype.ext
  change Matrix.single m l (1 : k) * Matrix.single j i 1 = 0
  apply Matrix.single_mul_single_of_ne
  exact h.symm

private lemma vertices_sum : ∑ i : Fin n, vertexUnit (k := k) (E := E) i = 1 := by
  apply Subtype.ext
  change (PathAlgebra k E).val (∑ i : Fin n, vertexUnit i) = (PathAlgebra k E).val 1
  rw [map_sum, map_one]
  exact Matrix.sum_single_one

private lemma pathUnits_span :
    Submodule.span k {a : PathAlgebra k E |
      ∃ (i j : Fin n) (p : DirectedPath E i j), a = pathBasis p} = ⊤ := by
  classical
  rw [Submodule.eq_top_iff']
  intro a
  let U := Submodule.span k {b : PathAlgebra k E |
    ∃ (i j : Fin n) (p : DirectedPath E i j), b = pathBasis p}
  let f (i j : Fin n) : PathAlgebra k E :=
    if h : Nonempty (DirectedPath E j i) then a.val i j • pathBasis (Classical.choice h) else 0
  have hf (i j : Fin n) : f i j ∈ U := by
    by_cases h : Nonempty (DirectedPath E j i)
    · simp only [f, dif_pos h]
      exact U.smul_mem _ (Submodule.subset_span ⟨j, i, Classical.choice h, rfl⟩)
    · simp only [f, dif_neg h]
      exact U.zero_mem
  have hfval (i j : Fin n) : (f i j).val = Matrix.single i j (a.val i j) := by
    by_cases h : Nonempty (DirectedPath E j i)
    · simp only [f, dif_pos h]
      change a.val i j • Matrix.single i j (1 : k) = _
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    · have ha : a.val i j = 0 := a.property i j ⟨fun p => h ⟨p⟩⟩
      simp only [f, dif_neg h, ha]
      exact (Matrix.single_zero _ _).symm
  have ha : a = ∑ i, ∑ j, f i j := by
    apply Subtype.ext
    change (PathAlgebra k E).val a = (PathAlgebra k E).val (∑ i, ∑ j, f i j)
    simp only [map_sum]
    change a.val = ∑ i, ∑ j, (f i j).val
    simp_rw [hfval]
    exact Matrix.matrix_eq_sum_single a.val
  rw [ha]
  exact U.sum_mem fun i _ => U.sum_mem fun j _ => hf i j

variable {A : Type u} [Ring A] [Algebra k A]
variable (ρ : PathAlgebra k E →ₐ[k] A)

local instance restrictModule (X : ModuleCat.{u} A) : Module k X :=
  Module.restrictScalars k A X

local instance restrictTower (X : ModuleCat.{u} A) : IsScalarTower k A X :=
  IsScalarTower.restrictScalars k A X

private abbrev act (X : ModuleCat.{u} A) : PathAlgebra k E →ₐ[k] Module.End k X :=
  (Algebra.lsmul k k X).comp ρ

private abbrev vertexSpace (X : ModuleCat.{u} A) (i : Fin n) : Submodule k X :=
  LinearMap.range (act ρ X (vertexUnit i))

private abbrev vertexProj (X : ModuleCat.{u} A) (i : Fin n) :
    X →ₗ[k] vertexSpace ρ X i :=
  LinearMap.rangeRestrict (act ρ X (vertexUnit i))

private lemma vertices_resolve (X : ModuleCat.{u} A) (x : X) :
    ∑ i : Fin n, (vertexProj ρ X i x : X) = x := by
  change ∑ i : Fin n, act ρ X (vertexUnit i) x = x
  rw [← LinearMap.sum_apply, ← map_sum, vertices_sum, map_one]
  rfl

private lemma vertexProj_same (X : ModuleCat.{u} A) (i : Fin n) (x : vertexSpace ρ X i) :
    vertexProj ρ X i x = x := by
  obtain ⟨z, hz⟩ := x.property
  apply Subtype.ext
  change act ρ X (vertexUnit i) x.val = x.val
  rw [← hz, ← Module.End.mul_apply, ← map_mul, pathUnit_mul]
  rfl

private lemma vertexProj_other (X : ModuleCat.{u} A) {i j : Fin n} (h : j ≠ i)
    (x : vertexSpace ρ X j) : vertexProj ρ X i x = 0 := by
  obtain ⟨z, hz⟩ := x.property
  apply Subtype.ext
  change act ρ X (vertexUnit i) x.val = 0
  rw [← hz, ← Module.End.mul_apply, ← map_mul, pathUnit_mul_zero _ _ h, map_zero]
  rfl

private abbrev moduleRep (X : ModuleCat.{u} A) : QuiverRep k E where
  space i := ModuleCat.of k (vertexSpace ρ X i)
  arrow {i j} h := (vertexProj ρ X j).comp
    ((act ρ X (arrowUnit h)).comp (vertexSpace ρ X i).subtype)

private lemma moduleRep_arrow_val (X : ModuleCat.{u} A) {i j : Fin n} (h : E i j)
    (x : (moduleRep ρ X).space i) :
    ((moduleRep ρ X).arrow h x : X) = act ρ X (arrowUnit h) x := by
  change act ρ X (vertexUnit j) (act ρ X (arrowUnit h) x) = _
  rw [← Module.End.mul_apply, ← map_mul, pathUnit_mul]
  rfl

private lemma act_vertex_resolve (X : ModuleCat.{u} A) {i j : Fin n}
    (p : DirectedPath E i j) (x : X) :
    act ρ X (pathBasis p) (vertexProj ρ X i x) = act ρ X (pathBasis p) x := by
  letI : Quiver (Fin n) := quiverOf E
  change act ρ X (pathBasis p) (act ρ X (vertexUnit i) x) = _
  rw [← Module.End.mul_apply, ← map_mul, pathUnit_mul, Quiver.Path.nil_comp]

private lemma vertexProj_act_other (X : ModuleCat.{u} A) {i j l : Fin n}
    (p : DirectedPath E i j) (h : j ≠ l) (x : X) :
    vertexProj ρ X l (act ρ X (pathBasis p) x) = 0 := by
  apply Subtype.ext
  change act ρ X (vertexUnit l) (act ρ X (pathBasis p) x) = 0
  rw [← Module.End.mul_apply, ← map_mul, pathUnit_mul_zero _ _ h, map_zero]
  rfl

private lemma moduleRep_finite [Module.Finite k A] (X : ModuleCat.{u} A) [Module.Finite A X]
    (i : Fin n) : Module.Finite k ((moduleRep ρ X).space i) := by
  have : Module.Finite k X := Module.Finite.trans (R := k) A X
  exact Module.Finite.of_surjective (vertexProj ρ X i) (fun x => by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨y, Subtype.ext hy⟩)

variable {ρ} {X Y : ModuleCat.{u} A}

private def glueLinear (f : RepHom (moduleRep ρ X) (moduleRep ρ Y)) : X →ₗ[k] Y :=
  ∑ i : Fin n, (vertexSpace ρ Y i).subtype.comp ((f.app i).comp (vertexProj ρ X i))

private lemma glueLinear_apply (f : RepHom (moduleRep ρ X) (moduleRep ρ Y)) (x : X) :
    glueLinear f x = ∑ i : Fin n, (f.app i (vertexProj ρ X i x) : Y) := by
  simp only [glueLinear, LinearMap.sum_apply]
  rfl

private lemma glueLinear_component (f : RepHom (moduleRep ρ X) (moduleRep ρ Y))
    (i : Fin n) (x : vertexSpace ρ X i) :
    glueLinear f (x : X) = (f.app i x : Y) := by
  classical
  rw [glueLinear_apply, Fintype.sum_eq_single i]
  · rw [vertexProj_same]
  · intro j h
    rw [vertexProj_other ρ X h.symm, map_zero]
    rfl

private lemma vertexProj_glueLinear (f : RepHom (moduleRep ρ X) (moduleRep ρ Y))
    (i : Fin n) (x : X) :
    vertexProj ρ Y i (glueLinear f x) = f.app i (vertexProj ρ X i x) := by
  classical
  rw [glueLinear_apply, map_sum, Fintype.sum_eq_single i]
  · exact vertexProj_same ρ Y i _
  · intro j h
    exact vertexProj_other ρ Y h _

private lemma glueLinear_arrow (f : RepHom (moduleRep ρ X) (moduleRep ρ Y))
    {i j : Fin n} (h : E i j) (x : X) :
    glueLinear f (act ρ X (arrowUnit h) x) = act ρ Y (arrowUnit h) (glueLinear f x) := by
  calc
    _ = glueLinear f (((moduleRep ρ X).arrow h (vertexProj ρ X i x)) : X) := by
      rw [moduleRep_arrow_val, act_vertex_resolve]
    _ = (f.app j ((moduleRep ρ X).arrow h (vertexProj ρ X i x)) : Y) :=
      glueLinear_component f j _
    _ = ((moduleRep ρ Y).arrow h (f.app i (vertexProj ρ X i x)) : Y) := by rw [f.natural]
    _ = _ := by rw [moduleRep_arrow_val, ← vertexProj_glueLinear, act_vertex_resolve]

private lemma glueLinear_path (f : RepHom (moduleRep ρ X) (moduleRep ρ Y))
    {i j : Fin n} (p : DirectedPath E i j) (x : X) :
    glueLinear f (act ρ X (pathBasis p) x) = act ρ Y (pathBasis p) (glueLinear f x) := by
  letI := quiverOf E
  induction p with
  | nil =>
    exact (glueLinear_component f i (vertexProj ρ X i x)).trans
      (congrArg Subtype.val (vertexProj_glueLinear f i x)).symm
  | cons p e ih =>
    have hp : pathBasis (p.cons e) = arrowUnit (k := k) e.down * pathBasis p := by
      rw [pathUnit_mul, Quiver.Path.comp_toPath_eq_cons]
      rfl
    rw [hp, map_mul, Module.End.mul_apply, glueLinear_arrow, ih, map_mul, Module.End.mul_apply]

private lemma glueLinear_commutes (f : RepHom (moduleRep ρ X) (moduleRep ρ Y))
    (a : PathAlgebra k E) (x : X) :
    glueLinear f (act ρ X a x) = act ρ Y a (glueLinear f x) := by
  have ha : a ∈ Submodule.span k {b : PathAlgebra k E |
      ∃ (i j : Fin n) (p : DirectedPath E i j), b = pathBasis p} := by
    rw [pathUnits_span]
    trivial
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, j, p, rfl⟩ := ha
    exact glueLinear_path f p x
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | smul c a _ ha => simp only [map_smul, LinearMap.smul_apply, ha]

private def glueHom (hρ : Function.Surjective ρ)
    (f : RepHom (moduleRep ρ X) (moduleRep ρ Y)) : X ⟶ Y :=
  ModuleCat.ofHom
    { toFun := glueLinear f
      map_add' := (glueLinear f).map_add
      map_smul' := by
        intro a x
        obtain ⟨b, rfl⟩ := hρ a
        exact glueLinear_commutes f b x }

private lemma moduleHom_ext_components {f g : X ⟶ Y}
    (h : ∀ (i : Fin n) (x : vertexSpace ρ X i), f.hom x = g.hom x) : f = g := by
  ext x
  rw [← vertices_resolve ρ X x, map_sum, map_sum]
  exact Finset.sum_congr rfl (fun i _ => h i _)

private def restrictHom (f : X ⟶ Y) : RepHom (moduleRep ρ X) (moduleRep ρ Y) where
  app i := (vertexProj ρ Y i).comp ((f.hom.restrictScalars k).comp (vertexSpace ρ X i).subtype)
  natural {i j} h x := by
    have hres (l : Fin n) (y : vertexSpace ρ X l) :
        (vertexProj ρ Y l (f.hom y) : Y) = f.hom y := by
      change ρ (vertexUnit l) • f.hom y = f.hom y
      rw [← f.hom.map_smul]
      exact congrArg (fun z : vertexSpace ρ X l => f.hom z) (vertexProj_same ρ X l y)
    apply Subtype.ext
    change (vertexProj ρ Y j (f.hom (((moduleRep ρ X).arrow h x) : X)) : Y) =
      ((moduleRep ρ Y).arrow h (vertexProj ρ Y i (f.hom x)) : Y)
    rw [hres, moduleRep_arrow_val, moduleRep_arrow_val, hres]
    exact f.hom.map_smul _ _

private lemma restrictHom_val (f : X ⟶ Y) (i : Fin n) (x : vertexSpace ρ X i) :
    ((restrictHom f).app i x : Y) = f.hom x := by
  change ρ (vertexUnit i) • f.hom x = f.hom x
  rw [← f.hom.map_smul]
  exact congrArg (fun z : vertexSpace ρ X i => f.hom z) (vertexProj_same ρ X i x)

private noncomputable def moduleIsoOfRepIso (hρ : Function.Surjective ρ)
    (e : RepIso (moduleRep ρ X) (moduleRep ρ Y)) : X ≅ Y := by
  let f : RepHom (moduleRep ρ X) (moduleRep ρ Y) := ⟨fun i => e.app i, e.natural⟩
  let g : RepHom (moduleRep ρ Y) (moduleRep ρ X) :=
    ⟨fun i => (e.app i).symm, fun {i j} h x => by
      apply (e.app j).injective
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      rw [e.natural, LinearEquiv.apply_symm_apply]⟩
  refine ⟨glueHom hρ f, glueHom hρ g, ?_, ?_⟩
  · apply moduleHom_ext_components (ρ := ρ)
    intro i x
    change glueLinear g (glueLinear f (x : X)) = (x : X)
    rw [glueLinear_component f i x, glueLinear_component g i (f.app i x)]
    exact congrArg Subtype.val ((e.app i).symm_apply_apply x)
  · apply moduleHom_ext_components (ρ := ρ)
    intro i x
    change glueLinear f (glueLinear g (x : Y)) = (x : Y)
    rw [glueLinear_component g i x, glueLinear_component f i (g.app i x)]
    exact congrArg Subtype.val ((e.app i).apply_symm_apply x)

private lemma moduleRep_indecomposable (hρ : Function.Surjective ρ) (hX : Indecomposable X) :
    RepIndecomposable (moduleRep ρ X) := by
  constructor
  · by_contra! h
    apply hX.1
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun x y => ?_⟩
    have hz (z : X) : z = 0 := by
      rw [← vertices_resolve ρ X z]
      exact Finset.sum_eq_zero fun i _ => congrArg Subtype.val (h i (vertexProj ρ X i z))
    rw [hz x, hz y]
  · intro f hf
    let d := (glueHom hρ f).hom
    have hd : IsIdempotentElem d := by
      change d * d = d
      have h : glueHom hρ f ≫ glueHom hρ f = glueHom hρ f := by
        apply moduleHom_ext_components (ρ := ρ)
        intro i x
        change glueLinear f (glueLinear f (x : X)) = glueLinear f (x : X)
        rw [glueLinear_component f i x, glueLinear_component f i (f.app i x), hf]
      exact congrArg ModuleCat.Hom.hom h
    rcases module_idempotent hX d hd with hz | he
    · left
      intro i x
      apply Subtype.ext
      change (f.app i x : X) = 0
      rw [← glueLinear_component f i x]
      exact hz x
    · right
      intro i x
      apply Subtype.ext
      change (f.app i x : X) = (x : X)
      rw [← glueLinear_component f i x]
      exact he x

private lemma moduleRep_scalar (h : RepScalar (moduleRep ρ X)) :
    ∀ b : X ⟶ X, ∃ c : k, ∀ x, b.hom x = algebraMap k A c • x := by
  intro b
  obtain ⟨c, hc⟩ := h (restrictHom (ρ := ρ) b)
  refine ⟨c, ?_⟩
  have hb : b = scalarEnd X c := by
    apply moduleHom_ext_components (ρ := ρ)
    intro i x
    change b.hom x = algebraMap k A c • (x : X)
    rw [← restrictHom_val (ρ := ρ) b i x, hc]
    rfl
  subst b
  intro x
  rfl

end PathCoordinates

section SinkReflection

variable {k : Type u} [Field k] {n : ℕ} {E : Fin n → Fin n → Prop}

private def reverseAt (E : Fin n → Fin n → Prop) (s i j : Fin n) : Prop :=
  if i = s ∨ j = s then E j i else E i j

private def IsSink (E : Fin n → Fin n → Prop) (s : Fin n) : Prop :=
  ∀ j, ¬ E s j

private abbrev Incoming (V : QuiverRep k E) (s : Fin n) :=
  ∀ i : {i : Fin n // E i s}, V.space i.val

private noncomputable def incomingMap (V : QuiverRep k E) (s : Fin n) :
    Incoming V s →ₗ[k] V.space s := by
  classical
  exact ∑ i : {i : Fin n // E i s},
    (V.arrow i.property).comp (LinearMap.proj i)

private lemma incomingMap_single (V : QuiverRep k E) (s : Fin n)
    (i : {i : Fin n // E i s}) (x : V.space i.val) :
    incomingMap V s (Pi.single i x) = V.arrow i.property x := by
  classical
  rw [incomingMap, LinearMap.sum_apply, Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

private def incomingOnHom {V W : QuiverRep k E} (f : RepHom V W) (s : Fin n) :
    Incoming V s →ₗ[k] Incoming W s :=
  LinearMap.pi fun i => (f.app i.val).comp (LinearMap.proj i)

private lemma incomingOnHom_commutes {V W : QuiverRep k E} (f : RepHom V W)
    (s : Fin n) (x : Incoming V s) :
    f.app s (incomingMap V s x) = incomingMap W s (incomingOnHom f s x) := by
  classical
  simp only [incomingMap, LinearMap.sum_apply, map_sum, LinearMap.comp_apply,
    LinearMap.proj_apply, incomingOnHom, LinearMap.pi_apply]
  exact Finset.sum_congr rfl fun i _ => f.natural i.property (x i)

private def replaceSpace (V : QuiverRep k E) (s : Fin n)
    (U : ModuleCat.{u} k) (i : Fin n) : ModuleCat.{u} k :=
  if i = s then U else V.space i

private def atReplaced (V : QuiverRep k E) (s : Fin n) (U : ModuleCat.{u} k) :
    replaceSpace V s U s ≃ₗ[k] U :=
  (eqToIso (if_pos rfl : replaceSpace V s U s = U)).toLinearEquiv

private def awayReplaced (V : QuiverRep k E) (s : Fin n) (U : ModuleCat.{u} k)
    {i : Fin n} (hi : i ≠ s) : replaceSpace V s U i ≃ₗ[k] V.space i :=
  (eqToIso (if_neg hi : replaceSpace V s U i = V.space i)).toLinearEquiv

private noncomputable abbrev sinkKernel (V : QuiverRep k E) (s : Fin n) : ModuleCat.{u} k :=
  ModuleCat.of k (incomingMap V s).ker

private noncomputable def atReflected (V : QuiverRep k E) (s : Fin n) :
    replaceSpace V s (sinkKernel V s) s ≃ₗ[k] (incomingMap V s).ker :=
  atReplaced V s (sinkKernel V s)

private noncomputable def awayReflected (V : QuiverRep k E) (s : Fin n)
    {i : Fin n} (h : i ≠ s) : replaceSpace V s (sinkKernel V s) i ≃ₗ[k] V.space i :=
  awayReplaced V s (sinkKernel V s) h

private noncomputable abbrev sinkReflect (V : QuiverRep k E) (s : Fin n) (hs : IsSink E s) :
    QuiverRep k (reverseAt E s) where
  space := replaceSpace V s (sinkKernel V s)
  arrow {i j} h := by
    by_cases hi : i = s
    · subst i
      have h' : E j s := by simpa [reverseAt] using h
      have hj : j ≠ s := fun he => hs s (he ▸ h')
      exact (awayReflected V s hj).symm.toLinearMap.comp
        ((LinearMap.proj ⟨j, h'⟩).comp ((incomingMap V s).ker.subtype.comp (atReflected V s).toLinearMap))
    · by_cases hj : j = s
      · subst j
        exact (hs i (by simpa [reverseAt] using h)).elim
      · have h' : E i j := by simpa [reverseAt, hi, hj] using h
        exact (awayReflected V s hj).symm.toLinearMap.comp
          ((V.arrow h').comp (awayReflected V s hi).toLinearMap)

private lemma reflect_arrow_from (V : QuiverRep k E) (s : Fin n) (hs : IsSink E s)
    {j : Fin n} (h : E j s) (x : (sinkReflect V s hs).space s) :
    awayReflected V s (fun he : j = s => hs s (he ▸ h))
      ((sinkReflect V s hs).arrow (show reverseAt E s s j by simpa [reverseAt] using h) x) =
        (atReflected V s x).val ⟨j, h⟩ := by
  unfold sinkReflect
  simp

private lemma reflect_arrow_away (V : QuiverRep k E) (s : Fin n) (hs : IsSink E s)
    {i j : Fin n} (hi : i ≠ s) (hj : j ≠ s) (h : E i j)
    (x : (sinkReflect V s hs).space i) :
    awayReflected V s hj
      ((sinkReflect V s hs).arrow (show reverseAt E s i j by simpa [reverseAt, hi, hj] using h) x) =
        V.arrow h (awayReflected V s hi x) := by
  unfold sinkReflect
  simp [hi, hj]

private noncomputable def kernelMap {V W : QuiverRep k E} (f : RepHom V W) (s : Fin n) :
    (incomingMap V s).ker →ₗ[k] (incomingMap W s).ker :=
  ((incomingOnHom f s).comp (incomingMap V s).ker.subtype).codRestrict _ fun x => by
    change incomingMap W s (incomingOnHom f s x.val) = 0
    rw [← incomingOnHom_commutes, show incomingMap V s x.val = 0 from x.property, map_zero]

private noncomputable def reflectApp {V W : QuiverRep k E} (f : RepHom V W)
    (s : Fin n) (hs : IsSink E s) (i : Fin n) :
    (sinkReflect V s hs).space i →ₗ[k] (sinkReflect W s hs).space i := by
  by_cases hi : i = s
  · subst i
    exact (atReflected W s).symm.toLinearMap.comp
      ((kernelMap f s).comp (atReflected V s).toLinearMap)
  · exact (awayReflected W s hi).symm.toLinearMap.comp
      ((f.app i).comp (awayReflected V s hi).toLinearMap)

private lemma reflectApp_at {V W : QuiverRep k E} (f : RepHom V W)
    (s : Fin n) (hs : IsSink E s) (x : (sinkReflect V s hs).space s) :
    atReflected W s (reflectApp f s hs s x) = kernelMap f s (atReflected V s x) := by
  simp [reflectApp]

private lemma reflectApp_away {V W : QuiverRep k E} (f : RepHom V W)
    (s : Fin n) (hs : IsSink E s) {i : Fin n} (hi : i ≠ s)
    (x : (sinkReflect V s hs).space i) :
    awayReflected W s hi (reflectApp f s hs i x) = f.app i (awayReflected V s hi x) := by
  simp [reflectApp, hi]

private noncomputable def reflectHom {V W : QuiverRep k E} (f : RepHom V W)
    (s : Fin n) (hs : IsSink E s) : RepHom (sinkReflect V s hs) (sinkReflect W s hs) where
  app := reflectApp f s hs
  natural {i j} h x := by
    by_cases hi : i = s
    · subst i
      have h' : E j s := by simpa [reverseAt] using h
      have hj : j ≠ s := fun he => hs s (he ▸ h')
      apply (awayReflected W s hj).injective
      rw [reflectApp_away, reflect_arrow_from V s hs h', reflect_arrow_from W s hs h',
        reflectApp_at]
      rfl
    · by_cases hj : j = s
      · subst j
        exact (hs i (by simpa [reverseAt] using h)).elim
      · have h' : E i j := by simpa [reverseAt, hi, hj] using h
        apply (awayReflected W s hj).injective
        rw [reflectApp_away, reflect_arrow_away V s hs hi hj h',
          reflect_arrow_away W s hs hi hj h', reflectApp_away]
        exact f.natural h' _

private noncomputable def unreflectAway {V W : QuiverRep k E} {s : Fin n} {hs : IsSink E s}
    (f : RepHom (sinkReflect V s hs) (sinkReflect W s hs)) {i : Fin n} (hi : i ≠ s) :
    V.space i →ₗ[k] W.space i :=
  (awayReflected W s hi).toLinearMap.comp
    ((f.app i).comp (awayReflected V s hi).symm.toLinearMap)

private noncomputable def unreflectTuple {V W : QuiverRep k E} {s : Fin n} {hs : IsSink E s}
    (f : RepHom (sinkReflect V s hs) (sinkReflect W s hs)) :
    Incoming V s →ₗ[k] Incoming W s :=
  LinearMap.pi fun i =>
    (unreflectAway f (fun h : i.val = s => hs s (by simpa only [h] using i.property))).comp (LinearMap.proj i)

private lemma unreflectTuple_ker {V W : QuiverRep k E} {s : Fin n} {hs : IsSink E s}
    (f : RepHom (sinkReflect V s hs) (sinkReflect W s hs)) (x : (incomingMap V s).ker) :
    unreflectTuple f x.val =
      (atReflected W s (f.app s ((atReflected V s).symm x))).val := by
  funext i
  let y := (atReflected V s).symm x
  have hi : i.val ≠ s := fun h => hs s (by simpa only [h] using i.property)
  have hn := congrArg (awayReflected W s hi)
    (f.natural (show reverseAt E s s i.val by simpa [reverseAt] using i.property) y)
  rw [reflect_arrow_from W s hs i.property] at hn
  have harg := reflect_arrow_from V s hs i.property y
  rw [show atReflected V s y = x from (atReflected V s).apply_symm_apply x] at harg
  have harg' := (awayReflected V s hi).symm_apply_eq.mpr harg.symm
  change awayReflected W s hi (f.app i.val ((awayReflected V s hi).symm (x.val i))) = _
  rw [harg']
  exact hn

private noncomputable def unreflectTip {V W : QuiverRep k E} {s : Fin n} {hs : IsSink E s}
    (f : RepHom (sinkReflect V s hs) (sinkReflect W s hs))
    (hV : Function.Surjective (incomingMap V s)) : V.space s →ₗ[k] W.space s :=
  ((incomingMap V s).ker.liftQ ((incomingMap W s).comp (unreflectTuple f)) (by
    intro x hx
    change incomingMap W s (unreflectTuple f x) = 0
    rw [unreflectTuple_ker f ⟨x, hx⟩]
    exact (atReflected W s (f.app s ((atReflected V s).symm ⟨x, hx⟩))).property)).comp
      ((incomingMap V s).quotKerEquivOfSurjective hV).symm.toLinearMap

private lemma unreflectTip_apply {V W : QuiverRep k E} {s : Fin n} {hs : IsSink E s}
    (f : RepHom (sinkReflect V s hs) (sinkReflect W s hs))
    (hV : Function.Surjective (incomingMap V s)) (x : Incoming V s) :
    unreflectTip f hV (incomingMap V s x) = incomingMap W s (unreflectTuple f x) := by
  simp only [unreflectTip, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]

private noncomputable def unreflectApp {V W : QuiverRep k E} {s : Fin n} {hs : IsSink E s}
    (f : RepHom (sinkReflect V s hs) (sinkReflect W s hs))
    (hV : Function.Surjective (incomingMap V s)) (i : Fin n) : V.space i →ₗ[k] W.space i := by
  by_cases hi : i = s
  · subst i
    exact unreflectTip f hV
  · exact unreflectAway f hi

private lemma unreflectApp_at {V W : QuiverRep k E} {s : Fin n} {hs : IsSink E s}
    (f : RepHom (sinkReflect V s hs) (sinkReflect W s hs))
    (hV : Function.Surjective (incomingMap V s)) :
    unreflectApp f hV s = unreflectTip f hV := by simp [unreflectApp]

private lemma unreflectApp_away {V W : QuiverRep k E} {s : Fin n} {hs : IsSink E s}
    (f : RepHom (sinkReflect V s hs) (sinkReflect W s hs))
    (hV : Function.Surjective (incomingMap V s)) {i : Fin n} (hi : i ≠ s) :
    unreflectApp f hV i = unreflectAway f hi := by simp [unreflectApp, hi]

private noncomputable def unreflectHom {V W : QuiverRep k E} {s : Fin n} {hs : IsSink E s}
    (f : RepHom (sinkReflect V s hs) (sinkReflect W s hs))
    (hV : Function.Surjective (incomingMap V s)) : RepHom V W where
  app := unreflectApp f hV
  natural {i j} h x := by
    have hi : i ≠ s := fun he => hs j (he ▸ h)
    by_cases hj : j = s
    · subst j
      let q : {l : Fin n // E l s} := ⟨i, h⟩
      rw [unreflectApp_at, unreflectApp_away _ _ hi, ← incomingMap_single V s q x,
        unreflectTip_apply, ← incomingMap_single W s q (unreflectAway f hi x)]
      congr 1
      funext l
      by_cases hl : l = q
      · subst l
        simp [unreflectTuple, q]
      · simp [unreflectTuple, Pi.single_eq_of_ne hl]
    · have h' : reverseAt E s i j := by simpa [reverseAt, hi, hj] using h
      have hn := congrArg (awayReflected W s hj)
        (f.natural h' ((awayReflected V s hi).symm x))
      rw [reflect_arrow_away W s hs hi hj h] at hn
      have hx := reflect_arrow_away V s hs hi hj h ((awayReflected V s hi).symm x)
      rw [LinearEquiv.apply_symm_apply] at hx
      have hx' := (awayReflected V s hj).symm_apply_eq.mpr hx.symm
      rw [unreflectApp_away _ _ hi, unreflectApp_away _ _ hj]
      change awayReflected W s hj (f.app j ((awayReflected V s hj).symm (V.arrow h x))) = _
      rw [hx']
      exact hn

private def repHomId (V : QuiverRep k E) : RepHom V V :=
  ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩

private def repHomZero (V : QuiverRep k E) : RepHom V V :=
  ⟨fun _ => 0, fun _ _ => by simp⟩

private def repHomScalar (V : QuiverRep k E) (c : k) : RepHom V V :=
  ⟨fun _ => c • LinearMap.id, fun _ _ => by simp⟩

private def repHomComp {U V W : QuiverRep k E} (f : RepHom U V) (g : RepHom V W) :
    RepHom U W :=
  ⟨fun i => (g.app i).comp (f.app i), fun h x => by
    simp only [LinearMap.comp_apply, f.natural, g.natural]⟩

private lemma homAgreeAway {V W : QuiverRep k E} {s : Fin n}
    (hs : IsSink E s) (hV : Function.Surjective (incomingMap V s)) {f g : RepHom V W}
    (h : ∀ i, i ≠ s → ∀ x, f.app i x = g.app i x) (i : Fin n) (x : V.space i) :
    f.app i x = g.app i x := by
  by_cases hi : i = s
  · subst i
    obtain ⟨y, rfl⟩ := hV x
    rw [incomingOnHom_commutes, incomingOnHom_commutes]
    congr 1
    funext j
    exact h j.val (fun he => by
      exact hs s (by simpa only [he] using j.property)) (y j)
  · exact h i hi x

private lemma reflectedAgreeAway {V W : QuiverRep k E} {s : Fin n} {hs : IsSink E s}
    {f g : RepHom (sinkReflect V s hs) (sinkReflect W s hs)}
    (h : ∀ i, i ≠ s → ∀ x, f.app i x = g.app i x)
    (i : Fin n) (x : (sinkReflect V s hs).space i) : f.app i x = g.app i x := by
  by_cases hi : i = s
  · subst i
    apply (atReflected W s).injective
    apply Subtype.ext
    funext j
    have hj : j.val ≠ s := fun he => hs s (by simpa only [he] using j.property)
    let h' : reverseAt E s s j.val := by simpa [reverseAt] using j.property
    calc
      _ = awayReflected W s hj ((sinkReflect W s hs).arrow h' (f.app s x)) :=
        (reflect_arrow_from W s hs j.property _).symm
      _ = awayReflected W s hj (f.app j.val ((sinkReflect V s hs).arrow h' x)) := by
        rw [f.natural h' x]
      _ = awayReflected W s hj (g.app j.val ((sinkReflect V s hs).arrow h' x)) := by
        rw [h j.val hj]
      _ = awayReflected W s hj ((sinkReflect W s hs).arrow h' (g.app s x)) := by
        rw [g.natural h' x]
      _ = _ := reflect_arrow_from W s hs j.property _
  · exact h i hi x

private lemma unreflectHom_evalAway {V W : QuiverRep k E} {s : Fin n} {hs : IsSink E s}
    (f : RepHom (sinkReflect V s hs) (sinkReflect W s hs))
    (hV : Function.Surjective (incomingMap V s)) {i : Fin n} (hi : i ≠ s) (x : V.space i) :
    (unreflectHom f hV).app i x =
      awayReflected W s hi (f.app i ((awayReflected V s hi).symm x)) := by
  change unreflectApp f hV i x = _
  rw [unreflectApp_away _ _ hi]
  rfl

private lemma sinkReflect_indecomposable {V : QuiverRep k E} (hV : RepIndecomposable V)
    {s : Fin n} (hs : IsSink E s) (h : Function.Surjective (incomingMap V s)) :
    RepIndecomposable (sinkReflect V s hs) := by
  constructor
  · by_contra! hz
    obtain ⟨i, x, hx⟩ := hV.1
    have hz' (j : Fin n) (hj : j ≠ s) (y : V.space j) : y = 0 := by
      have hzero := hz j ((awayReflected V s hj).symm y)
      calc
        y = awayReflected V s hj ((awayReflected V s hj).symm y) :=
          ((awayReflected V s hj).apply_symm_apply y).symm
        _ = 0 := by rw [hzero, map_zero]
    apply hx
    by_cases hi : i = s
    · subst i
      obtain ⟨y, rfl⟩ := h x
      have he : y = 0 := funext fun j =>
        hz' j.val (fun he => hs s (by simpa only [he] using j.property)) (y j)
      rw [he, map_zero]
    · exact hz' i hi x
  · intro f hf
    let g := unreflectHom f h
    have hg (i : Fin n) (x : V.space i) : g.app i (g.app i x) = g.app i x := by
      apply homAgreeAway hs h (f := repHomComp g g) (g := g) ?_ i x
      intro j hj y
      change g.app j (g.app j y) = g.app j y
      simp only [g, unreflectHom_evalAway f h hj, LinearEquiv.symm_apply_apply, hf]
    rcases hV.2 g hg with hg0 | hg1
    · left
      intro i x
      apply reflectedAgreeAway (f := f) (g := repHomZero _) ?_ i x
      intro j hj y
      have he := hg0 j (awayReflected V s hj y)
      simp only [g, unreflectHom_evalAway f h hj, LinearEquiv.symm_apply_apply] at he
      change f.app j y = 0
      apply (awayReflected V s hj).injective
      rw [map_zero]
      exact he
    · right
      intro i x
      apply reflectedAgreeAway (f := f) (g := repHomId _) ?_ i x
      intro j hj y
      have he := hg1 j (awayReflected V s hj y)
      change f.app j y = y
      apply (awayReflected V s hj).injective
      simpa only [g, unreflectHom_evalAway f h hj, LinearEquiv.symm_apply_apply] using he

private lemma scalar_of_sinkReflect {V : QuiverRep k E} {s : Fin n} (hs : IsSink E s)
    (hV : Function.Surjective (incomingMap V s)) (h : RepScalar (sinkReflect V s hs)) :
    RepScalar V := by
  intro f
  obtain ⟨c, hc⟩ := h (reflectHom f s hs)
  refine ⟨c, fun i x => homAgreeAway hs hV (f := f) (g := repHomScalar V c) ?_ i x⟩
  intro j hj y
  have h' := reflectApp_away f s hs hj ((awayReflected V s hj).symm y)
  change awayReflected V s hj ((reflectHom f s hs).app j ((awayReflected V s hj).symm y)) =
    f.app j (awayReflected V s hj ((awayReflected V s hj).symm y)) at h'
  rw [hc j ((awayReflected V s hj).symm y), map_smul, LinearEquiv.apply_symm_apply] at h'
  exact h'.symm

private def repIsoHom {V W : QuiverRep k E} (e : RepIso V W) : RepHom V W :=
  ⟨fun i => (e.app i).toLinearMap, e.natural⟩

private def repIsoSymm {V W : QuiverRep k E} (e : RepIso V W) : RepIso W V :=
  ⟨fun i => (e.app i).symm, fun {i j} h x => by
    apply (e.app j).injective
    rw [LinearEquiv.apply_symm_apply, e.natural, LinearEquiv.apply_symm_apply]⟩

private def repIsoTrans {U V W : QuiverRep k E} (e : RepIso U V) (f : RepIso V W) : RepIso U W :=
  ⟨fun i => (e.app i).trans (f.app i), fun {i j} h x => by
    simp only [LinearEquiv.trans_apply, e.natural, f.natural]⟩

private noncomputable def unreflectIso {V W : QuiverRep k E} {s : Fin n} (hs : IsSink E s)
    (hV : Function.Surjective (incomingMap V s)) (hW : Function.Surjective (incomingMap W s))
    (e : RepIso (sinkReflect V s hs) (sinkReflect W s hs)) : RepIso V W := by
  let f := unreflectHom (repIsoHom e) hV
  let g := unreflectHom (repIsoHom (repIsoSymm e)) hW
  have hinv (i : Fin n) (x : V.space i) : g.app i (f.app i x) = x := by
    apply homAgreeAway hs hV (f := repHomComp f g) (g := repHomId V) ?_ i x
    intro j hj y
    change g.app j (f.app j y) = y
    simp [f, g, unreflectHom_evalAway _ _ hj, repIsoHom, repIsoSymm]
  have hhom (i : Fin n) (x : W.space i) : f.app i (g.app i x) = x := by
    apply homAgreeAway hs hW (f := repHomComp g f) (g := repHomId W) ?_ i x
    intro j hj y
    change f.app j (g.app j y) = y
    simp [f, g, unreflectHom_evalAway _ _ hj, repIsoHom, repIsoSymm]
  refine ⟨fun i => LinearEquiv.ofLinearMap (f.app i) (g.app i) ?_ ?_, f.natural⟩
  · ext x
    exact hhom i x
  · ext x
    exact hinv i x

private def onlyTipApp (V : QuiverRep k E) (s : Fin n) (d : Module.End k (V.space s))
    (i : Fin n) : Module.End k (V.space i) := by
  by_cases hi : i = s
  · subst i
    exact d
  · exact 0

private lemma onlyTipApp_at (V : QuiverRep k E) (s : Fin n)
    (d : Module.End k (V.space s)) : onlyTipApp V s d s = d := by simp [onlyTipApp]

private lemma onlyTipApp_away (V : QuiverRep k E) (s : Fin n)
    (d : Module.End k (V.space s)) {i : Fin n} (hi : i ≠ s) :
    onlyTipApp V s d i = 0 := by simp [onlyTipApp, hi]

private def onlyTipHom (V : QuiverRep k E) (s : Fin n) (hs : IsSink E s)
    (d : Module.End k (V.space s)) (hd : ∀ i (h : E i s) x, d (V.arrow h x) = 0) :
    RepHom V V where
  app := onlyTipApp V s d
  natural {i j} h x := by
    have hi : i ≠ s := fun he => hs j (he ▸ h)
    rw [onlyTipApp_away V s d hi, LinearMap.zero_apply, map_zero]
    by_cases hj : j = s
    · subst j
      rw [onlyTipApp_at]
      exact hd i h x
    · rw [onlyTipApp_away V s d hj, LinearMap.zero_apply]

private def SinkSimple (V : QuiverRep k E) (s : Fin n) : Prop :=
  (∀ i, i ≠ s → ∀ x : V.space i, x = 0) ∧ Nonempty (V.space s ≃ₗ[k] k)

private lemma sinkSimple_or_surjective {V : QuiverRep k E} (hV : RepIndecomposable V)
    (s : Fin n) (hs : IsSink E s) :
    SinkSimple V s ∨ Function.Surjective (incomingMap V s) := by
  classical
  by_cases hsurj : Function.Surjective (incomingMap V s)
  · exact Or.inr hsurj
  left
  let P := (incomingMap V s).range
  obtain ⟨Q, hPQ⟩ := P.exists_isCompl
  let d := Q.projection P hPQ.symm
  have he : ∀ i (h : E i s) x, d (V.arrow h x) = 0 := by
    intro i h x
    apply Submodule.projection_apply_of_mem_right
    exact ⟨Pi.single ⟨i, h⟩ x, incomingMap_single V s ⟨i, h⟩ x⟩
  let f := onlyTipHom V s hs d he
  have hf (i : Fin n) (x : V.space i) : f.app i (f.app i x) = f.app i x := by
    change onlyTipApp V s d i (onlyTipApp V s d i x) = onlyTipApp V s d i x
    by_cases hi : i = s
    · subst i
      rw [onlyTipApp_at]
      exact Submodule.projection_apply_of_mem_left hPQ.symm
        (Submodule.projection_apply_mem hPQ.symm x)
    · simp [onlyTipApp_away V s d hi]
  have hd (i : Fin n) (hi : i ≠ s) (x : V.space i) : x = 0 := by
    rcases hV.2 f hf with hz | hId
    · exfalso
      apply hsurj
      apply LinearMap.range_eq_top.mp
      have hQ : Q = ⊥ := by
        apply bot_unique
        intro x hx
        have hzx := hz s x
        change onlyTipApp V s d s x = 0 at hzx
        rw [onlyTipApp_at, show d x = x from Submodule.projection_apply_of_mem_left hPQ.symm hx] at hzx
        rw [hzx]
        exact zero_mem _
      simpa [hQ, P] using hPQ.sup_eq_top
    · have hx := hId i x
      change onlyTipApp V s d i x = x at hx
      rw [onlyTipApp_away V s d hi, LinearMap.zero_apply] at hx
      exact hx.symm
  refine ⟨hd, ?_⟩
  obtain ⟨i, x, hx⟩ := hV.1
  have hi : i = s := by
    by_contra hn
    exact hx (hd i hn x)
  subst i
  let U := Submodule.span k ({x} : Set (V.space s))
  obtain ⟨T, hUT⟩ := U.exists_isCompl
  let e := U.projection T hUT
  have hAnn (j : Fin n) (hj : E j s) (y : V.space j) : e (V.arrow hj y) = 0 := by
    rw [hd j (fun he => hs s (he ▸ hj)) y, map_zero, map_zero]
  let g := onlyTipHom V s hs e hAnn
  have hg (i : Fin n) (y : V.space i) : g.app i (g.app i y) = g.app i y := by
    change onlyTipApp V s e i (onlyTipApp V s e i y) = onlyTipApp V s e i y
    by_cases hi : i = s
    · subst i
      rw [onlyTipApp_at]
      exact Submodule.projection_apply_of_mem_left hUT (Submodule.projection_apply_mem hUT y)
    · simp [onlyTipApp_away V s e hi]
  have htop : U = ⊤ := by
    rcases hV.2 g hg with hz | hId
    · have hzx := hz s x
      change onlyTipApp V s e s x = 0 at hzx
      rw [onlyTipApp_at, show e x = x from Submodule.projection_apply_of_mem_left hUT
        (Submodule.subset_span (Set.mem_singleton x))] at hzx
      exact (hx hzx).elim
    · apply Submodule.eq_top_iff'.mpr
      intro y
      have hy := hId s y
      change onlyTipApp V s e s y = y at hy
      rw [onlyTipApp_at] at hy
      rw [← hy]
      exact Submodule.projection_apply_mem hUT y
  have htop' : (LinearMap.toSpanSingleton k (V.space s) x).range = ⊤ :=
    (LinearMap.range_toSpanSingleton x).trans htop
  exact ⟨(LinearEquiv.ofBijective _ ⟨LinearMap.ker_eq_bot.mp
    (LinearMap.ker_toSpanSingleton k hx), LinearMap.range_eq_top.mp htop'⟩).symm⟩

private noncomputable def iso_of_sinkSimple {V W : QuiverRep k E} {s : Fin n}
    (hs : IsSink E s) (hV : SinkSimple V s) (hW : SinkSimple W s) : RepIso V W where
  app i := by
    by_cases hi : i = s
    · subst i
      exact hV.2.some.trans hW.2.some.symm
    · letI : Subsingleton (V.space i) := ⟨fun x y => (hV.1 i hi x).trans (hV.1 i hi y).symm⟩
      letI : Subsingleton (W.space i) := ⟨fun x y => (hW.1 i hi x).trans (hW.1 i hi y).symm⟩
      exact LinearEquiv.ofSubsingleton _ _
  natural {i j} h x := by
    have hi : i ≠ s := fun he => hs j (he ▸ h)
    rw [hV.1 i hi x, map_zero, map_zero, map_zero, map_zero]

private lemma scalar_of_sinkSimple {V : QuiverRep k E} {s : Fin n} (hV : SinkSimple V s) :
    RepScalar V := by
  intro f
  obtain ⟨e⟩ := hV.2
  let c := e (f.app s (e.symm 1))
  have hs (x : V.space s) : x = e x • e.symm 1 := by
    apply e.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  refine ⟨c, fun i x => ?_⟩
  by_cases hi : i = s
  · subst i
    calc
      f.app s x = e x • f.app s (e.symm 1) := by
        conv_lhs => rw [hs x, map_smul]
      _ = e x • (c • e.symm 1) := congrArg _ (hs _)
      _ = c • (e x • e.symm 1) := smul_comm _ _ _
      _ = c • x := congrArg _ (hs x).symm
  · rw [hV.1 i hi x, map_zero, smul_zero]

private lemma sinkReflect_finite {V : QuiverRep k E} {s : Fin n} (hs : IsSink E s)
    (hFin : ∀ i, Module.Finite k (V.space i)) (i : Fin n) :
    Module.Finite k ((sinkReflect V s hs).space i) := by
  by_cases hi : i = s
  · subst i
    haveI (j : {j : Fin n // E j s}) : Module.Finite k (V.space j.val) := hFin j.val
    exact Module.Finite.equiv (atReflected V s).symm
  · haveI := hFin i
    exact Module.Finite.equiv (awayReflected V s hi).symm

private noncomputable def repDim (V : QuiverRep k E) (i : Fin n) : ℤ :=
  Module.finrank k (V.space i)

private lemma reflect_dim_away {V : QuiverRep k E} {s : Fin n} (hs : IsSink E s)
    {i : Fin n} (hi : i ≠ s) :
    repDim (sinkReflect V s hs) i = repDim V i := by
  exact congrArg Int.ofNat (awayReflected V s hi).finrank_eq

private lemma reflect_dim_at {V : QuiverRep k E} {s : Fin n} (hs : IsSink E s)
    (hFin : ∀ i, Module.Finite k (V.space i)) (hSurj : Function.Surjective (incomingMap V s)) :
    repDim (sinkReflect V s hs) s =
      (∑ i : Fin n, @ite ℤ (E i s) (Classical.propDecidable _) (repDim V i) 0) - repDim V s := by
  classical
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun i => E i s) (Finset.filter (fun i => E i s) Finset.univ)
    (fun i => by simp) (repDim V)]
  haveI (i : {i : Fin n // E i s}) : Module.Finite k (V.space i.val) := hFin i.val
  have he := (incomingMap V s).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, Module.finrank_pi_fintype] at he
  have hf : (Module.finrank k (V.space s) : ℤ) +
      (Module.finrank k (incomingMap V s).ker : ℤ) =
      ∑ i : {i : Fin n // E i s}, (Module.finrank k (V.space i.val) : ℤ) := by
    exact_mod_cast he
  rw [repDim, (atReflected V s).finrank_eq, repDim]
  simp only [repDim]
  omega

private noncomputable def reflectVector (E : Fin n → Fin n → Prop) (s : Fin n)
    (d : Fin n → ℤ) (i : Fin n) : ℤ := by
  classical
  exact if i = s then (∑ j : Fin n, if E j s then d j else 0) - d s else d i

private lemma reflect_dim {V : QuiverRep k E} {s : Fin n} (hs : IsSink E s)
    (hFin : ∀ i, Module.Finite k (V.space i)) (hSurj : Function.Surjective (incomingMap V s)) :
    repDim (sinkReflect V s hs) = reflectVector E s (repDim V) := by
  funext i
  by_cases hi : i = s
  · subst i
    simpa only [reflectVector, eq_self, if_true] using reflect_dim_at hs hFin hSurj
  · simpa only [reflectVector, if_neg hi] using reflect_dim_away (V := V) hs hi

private def simpleVector (s i : Fin n) : ℤ :=
  if i = s then 1 else 0

private lemma dim_of_sinkSimple {V : QuiverRep k E} {s : Fin n} (h : SinkSimple V s) :
    repDim V = simpleVector s := by
  funext i
  by_cases hi : i = s
  · subst i
    simp only [repDim, simpleVector, if_pos rfl]
    exact_mod_cast h.2.some.finrank_eq.trans (CommSemiring.finrank_self k)
  · letI : Subsingleton (V.space i) :=
      ⟨fun x y => (h.1 i hi x).trans (h.1 i hi y).symm⟩
    have hz : Module.finrank k (V.space i) = 0 := Module.finrank_zero_of_subsingleton
    simp [repDim, simpleVector, hi, hz]

private lemma sinkSimple_of_dim {V : QuiverRep k E} {s : Fin n}
    (hFin : ∀ i, Module.Finite k (V.space i)) (h : repDim V = simpleVector s) :
    SinkSimple V s := by
  constructor
  · intro i hi x
    haveI := hFin i
    have he := congrFun h i
    simp only [repDim, simpleVector, if_neg hi] at he
    have hz : Module.finrank k (V.space i) = 0 := by exact_mod_cast he
    exact (Module.finrank_zero_iff.mp hz).elim x 0
  · haveI := hFin s
    have he := congrFun h s
    simp only [repDim, simpleVector, eq_self, if_true] at he
    exact ⟨LinearEquiv.ofFinrankEq (R := k) (V.space s) k (by
      rw [CommSemiring.finrank_self]
      exact_mod_cast he)⟩

private lemma repDim_nonneg (V : QuiverRep k E) (i : Fin n) : 0 ≤ repDim V i :=
  Int.ofNat_nonneg _

private lemma repDim_ne_zero {V : QuiverRep k E}
    (hFin : ∀ i, Module.Finite k (V.space i)) (hV : RepIndecomposable V) :
    repDim V ≠ 0 := by
  intro hz
  obtain ⟨i, x, hx⟩ := hV.1
  haveI := hFin i
  have he := congrFun hz i
  change (Module.finrank k (V.space i) : ℤ) = 0 at he
  have hn : Module.finrank k (V.space i) = 0 := by exact_mod_cast he
  exact hx ((Module.finrank_zero_iff.mp hn).elim x 0)

private inductive NegativeTrace : (Fin n → Fin n → Prop) → (Fin n → ℤ) → Prop
  | negative {F d} (i : Fin n) (h : d i < 0) : NegativeTrace F d
  | reflect {F d} (s : Fin n) (hs : IsSink F s)
      (h : NegativeTrace (reverseAt F s) (reflectVector F s d)) : NegativeTrace F d

private inductive SimpleTrace : (Fin n → Fin n → Prop) → (Fin n → ℤ) → Prop
  | simple {F} (s : Fin n) (hs : IsSink F s) : SimpleTrace F (simpleVector s)
  | reflect {F d} (s : Fin n) (hs : IsSink F s) (hne : d ≠ simpleVector s)
      (h : SimpleTrace (reverseAt F s) (reflectVector F s d)) : SimpleTrace F d

private lemma simpleTrace_of_negativeTrace {d : Fin n → ℤ} (h : NegativeTrace E d) :
    ∀ (V : QuiverRep k E), (∀ i, Module.Finite k (V.space i)) →
      RepIndecomposable V → repDim V = d → SimpleTrace E d := by
  induction h with
  | negative i h =>
    intro V _ _ hd
    exact (not_lt_of_ge (repDim_nonneg V i) (congrFun hd i ▸ h)).elim
  | @reflect F d s hs h ih =>
    intro V hFin hV hd
    by_cases hsimple : d = simpleVector s
    · rw [hsimple]
      exact .simple s hs
    · have hsurj : Function.Surjective (incomingMap V s) :=
        (sinkSimple_or_surjective hV s hs).resolve_left fun hV' =>
          hsimple (hd.symm.trans (dim_of_sinkSimple hV'))
      apply SimpleTrace.reflect s hs hsimple
      apply ih (sinkReflect V s hs) (sinkReflect_finite hs hFin)
        (sinkReflect_indecomposable hV hs hsurj)
      rw [reflect_dim hs hFin hsurj, hd]

private lemma same_dim_of_simpleTrace {d : Fin n → ℤ} (h : SimpleTrace E d) :
    ∀ (V W : QuiverRep k E), (∀ i, Module.Finite k (V.space i)) →
      (∀ i, Module.Finite k (W.space i)) → RepIndecomposable V → RepIndecomposable W →
      repDim V = d → repDim W = d → Nonempty (RepIso V W) := by
  induction h with
  | simple s hs =>
    intro V W hVFin hWFin _ _ hdV hdW
    exact ⟨iso_of_sinkSimple hs (sinkSimple_of_dim hVFin hdV) (sinkSimple_of_dim hWFin hdW)⟩
  | @reflect F d s hs hne h ih =>
    intro V W hVFin hWFin hV hW hdV hdW
    have hVSurj : Function.Surjective (incomingMap V s) :=
      (sinkSimple_or_surjective hV s hs).resolve_left fun h' => hne (hdV.symm.trans (dim_of_sinkSimple h'))
    have hWSurj : Function.Surjective (incomingMap W s) :=
      (sinkSimple_or_surjective hW s hs).resolve_left fun h' => hne (hdW.symm.trans (dim_of_sinkSimple h'))
    obtain ⟨e⟩ := ih (sinkReflect V s hs) (sinkReflect W s hs)
      (sinkReflect_finite hs hVFin) (sinkReflect_finite hs hWFin)
      (sinkReflect_indecomposable hV hs hVSurj) (sinkReflect_indecomposable hW hs hWSurj)
      (by rw [reflect_dim hs hVFin hVSurj, hdV]) (by rw [reflect_dim hs hWFin hWSurj, hdW])
    exact ⟨unreflectIso hs hVSurj hWSurj e⟩

private lemma scalar_of_simpleTrace {d : Fin n → ℤ} (h : SimpleTrace E d) :
    ∀ (V : QuiverRep k E), (∀ i, Module.Finite k (V.space i)) →
      RepIndecomposable V → repDim V = d → RepScalar V := by
  induction h with
  | simple s hs =>
    intro V hFin _ hd
    exact scalar_of_sinkSimple (sinkSimple_of_dim hFin hd)
  | @reflect F d s hs hne h ih =>
    intro V hFin hV hd
    have hSurj : Function.Surjective (incomingMap V s) :=
      (sinkSimple_or_surjective hV s hs).resolve_left fun h' => hne (hd.symm.trans (dim_of_sinkSimple h'))
    apply scalar_of_sinkReflect hs hSurj
    exact ih (sinkReflect V s hs) (sinkReflect_finite hs hFin) (sinkReflect_indecomposable hV hs hSurj)
      (by rw [reflect_dim hs hFin hSurj, hd])

private lemma norm_of_simpleTrace {d : Fin n → ℤ} (h : SimpleTrace E d)
    (Q : (Fin n → ℤ) → ℤ) (q : ℤ) (hSimple : ∀ i, Q (simpleVector i) = q)
    (A : Fin n → Fin n → Prop)
    (hA : ∀ i j, (E i j ∨ E j i) ↔ A i j)
    (hReflect : ∀ (F : Fin n → Fin n → Prop) s d,
      (∀ i j, (F i j ∨ F j i) ↔ A i j) → IsSink F s →
      Q (reflectVector F s d) = Q d) : Q d = q := by
  induction h with
  | simple s _ => exact hSimple s
  | @reflect F d s hs _ _ ih =>
    rw [← hReflect F s d hA hs]
    apply ih
    intro i j
    rw [← hA]
    by_cases hij : i = s ∨ j = s
    · have hji : j = s ∨ i = s := hij.symm
      simp only [reverseAt, if_pos hij, if_pos hji, or_comm]
    · have hji : ¬(j = s ∨ i = s) := fun he => hij he.symm
      simp only [reverseAt, if_neg hij, if_neg hji]

private lemma finite_norm_fibre {ι : Type*} [Fintype ι] (L : (Fin n → ℤ) → (ι → ℤ))
    (hL : Function.Injective L) (q : ℤ) :
    Finite {d : Fin n → ℤ // ∑ i, (L d i)^2 = q} := by
  classical
  have hb (d : {d : Fin n → ℤ // ∑ i, (L d i)^2 = q}) (i : ι) :
      L d.1 i ∈ Set.Icc (-q - 1) (q + 1) := by
    have he : (L d.1 i)^2 ≤ q := by
      calc
        (L d.1 i)^2 ≤ ∑ j, (L d.1 j)^2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (L d.1 j)) (Finset.mem_univ i)
        _ = q := d.2
    have hsq : 0 ≤ (L d.1 i)^2 := sq_nonneg _
    have hp : 0 ≤ (L d.1 i) * (L d.1 i + 1) := by
      by_cases h : 0 ≤ L d.1 i
      · exact mul_nonneg h (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hm : 0 ≤ (L d.1 i) * (L d.1 i - 1) := by
      by_cases h : 0 < L d.1 i
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    constructor <;> nlinarith
  let f : {d : Fin n → ℤ // ∑ i, (L d i)^2 = q} → (ι → Set.Icc (-q - 1) (q + 1)) :=
    fun d i => ⟨L d.1 i, hb d i⟩
  apply Finite.of_injective f
  intro d e hd
  apply Subtype.ext
  apply hL
  funext i
  exact congrArg Subtype.val (congrFun hd i)

end SinkReflection

section FiniteFamily

variable {k : Type u} [Field k] {n : ℕ} {E : Fin n → Fin n → Prop}
variable {A : Type u} [Ring A] [Algebra k A] [Module.Finite k A]
variable (ρ : PathAlgebra k E →ₐ[k] A)

private lemma finite_family_of_traces (hρ : Function.Surjective ρ)
    (P : (Fin n → ℤ) → Prop) [Finite {d // P d}]
    (hP : ∀ d, SimpleTrace E d → P d)
    (hTrace : ∀ (d : Fin n → ℤ), d ≠ 0 → (∀ i, 0 ≤ d i) → NegativeTrace E d) :
    ∃ (m : ℕ) (D : Fin m → ModuleCat.{u} A),
      (∀ j, Module.Finite A (D j) ∧ Indecomposable (D j)) ∧
      (∀ (W : ModuleCat.{u} A), Module.Finite A W → Indecomposable W →
        ∃ j, Nonempty (W ≅ D j)) ∧
      (∀ j (b : D j ⟶ D j), ∃ c : k, ∀ x : D j, b.hom x = algebraMap k A c • x) := by
  classical
  let realized (d : Fin n → ℤ) :=
    ∃ W : ModuleCat.{u} A, Module.Finite A W ∧ Indecomposable W ∧ repDim (moduleRep ρ W) = d
  let T := {d // realized d}
  have ht (d : T) : SimpleTrace E d.1 := by
    obtain ⟨W, hFin, hW, hDim⟩ := d.2
    letI := hFin
    have h' := moduleRep_indecomposable hρ hW
    have hFin' := moduleRep_finite ρ W
    have h := hTrace (repDim (moduleRep ρ W)) (repDim_ne_zero hFin' h') (repDim_nonneg _)
    rw [← hDim]
    exact simpleTrace_of_negativeTrace h (moduleRep ρ W) hFin' h' rfl
  haveI : Finite T := Finite.of_injective (fun d : T => (⟨d.1, hP d.1 (ht d)⟩ : {d // P d}))
    (fun d e he => Subtype.ext (congrArg (fun x : {d // P d} => x.1) he))
  letI := Fintype.ofFinite T
  let e := Fintype.equivFin T
  let D (j : Fin (Fintype.card T)) := (e.symm j).2.choose
  have hD (j : Fin (Fintype.card T)) :
      Module.Finite A (D j) ∧ Indecomposable (D j) ∧ repDim (moduleRep ρ (D j)) = (e.symm j).1 :=
    (e.symm j).2.choose_spec
  refine ⟨Fintype.card T, D, fun j => ⟨(hD j).1, (hD j).2.1⟩, ?_, ?_⟩
  · intro W hFin hW
    let d : T := ⟨repDim (moduleRep ρ W), W, hFin, hW, rfl⟩
    let j := e d
    letI := hFin
    letI := (hD j).1
    have hd : repDim (moduleRep ρ (D j)) = d.1 := by
      simpa only [j, Equiv.symm_apply_apply] using (hD j).2.2
    obtain ⟨b⟩ := same_dim_of_simpleTrace (ht d) _ _ (moduleRep_finite ρ W) (moduleRep_finite ρ (D j))
      (moduleRep_indecomposable hρ hW) (moduleRep_indecomposable hρ (hD j).2.1) rfl hd
    exact ⟨j, ⟨moduleIsoOfRepIso hρ b⟩⟩
  · intro j
    letI := (hD j).1
    apply moduleRep_scalar
    exact scalar_of_simpleTrace (ht (e.symm j)) _ (moduleRep_finite ρ (D j))
      (moduleRep_indecomposable hρ (hD j).2.1) (hD j).2.2

end FiniteFamily


section DynkinRoots

variable {n : ℕ}

private def chainAdjacent (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

private def forkAdjacent (i j : Fin n) : Prop :=
  (1 ≤ i.val ∧ 1 ≤ j.val ∧ chainAdjacent i j) ∨
    (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0)

private def unitCoord (a : Fin (n + 1)) : Fin (n + 1) → ℤ :=
  Pi.single a 1

private lemma unitCoord_apply (a b : Fin (n + 1)) :
    (Pi.single a (1 : ℤ) : Fin (n + 1) → ℤ) b = if a.val = b.val then 1 else 0 := by
  by_cases h : a = b
  · subst b
    simp [unitCoord]
  · have hn : a.val ≠ b.val := fun he => h (Fin.ext he)
    simp [unitCoord, Pi.single_eq_of_ne (show b ≠ a from fun he => h he.symm), hn]

private def rootA (i : Fin n) : Fin (n + 1) → ℤ :=
  unitCoord i.succ - unitCoord i.castSucc

private def rootD (hn : 4 ≤ n) (i : Fin n) : Fin (n + 1) → ℤ :=
  if i.val = 0 then unitCoord ⟨0, by omega⟩ + unitCoord ⟨1, by omega⟩ else
    unitCoord i.castSucc - unitCoord ⟨i.val - 1, by omega⟩

private noncomputable def gramEntry (A : Fin n → Fin n → Prop) (i j : Fin n) : ℤ := by
  classical
  exact if i = j then 2 else if A i j then -1 else 0

private lemma gram_rootA (i j : Fin n) :
    dotProduct (rootA i) (rootA j) = gramEntry chainAdjacent i j := by
  classical
  simp only [rootA, sub_dotProduct, dotProduct_sub, unitCoord, single_one_dotProduct]
  simp only [unitCoord_apply, Fin.val_succ, Fin.val_castSucc]
  unfold gramEntry chainAdjacent
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | rfl

private lemma gram_rootD (hn : 4 ≤ n) (i j : Fin n) :
    dotProduct (rootD hn i) (rootD hn j) = gramEntry forkAdjacent i j := by
  classical
  unfold rootD
  split_ifs with hi hj <;>
    simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, unitCoord,
      single_one_dotProduct] <;>
    simp only [unitCoord_apply, Fin.val_castSucc] <;>
    unfold gramEntry forkAdjacent chainAdjacent <;>
    simp only [Fin.ext_iff] <;>
    split_ifs <;> norm_num at * <;> omega

private def rootEmbedding {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (d : Fin n → ℤ) : ι → ℤ := ∑ i, d i • a i

private lemma rootEmbedding_add {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (d e : Fin n → ℤ) : rootEmbedding a (d + e) = rootEmbedding a d + rootEmbedding a e := by
  simp only [rootEmbedding, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma rootEmbedding_sub {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (d e : Fin n → ℤ) : rootEmbedding a (d - e) = rootEmbedding a d - rootEmbedding a e := by
  simp only [rootEmbedding, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

private lemma rootEmbedding_single {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ) (s : Fin n) (c : ℤ) :
    rootEmbedding a (Pi.single s c) = c • a s := by
  rw [rootEmbedding, Fintype.sum_eq_single s]
  · rw [Pi.single_eq_same]
  · intro j hj
    rw [Pi.single_eq_of_ne hj, zero_smul]

private lemma dot_rootEmbedding {ι : Type*} [Fintype ι] {A : Fin n → Fin n → Prop}
    {F : Fin n → Fin n → Prop} (a : Fin n → ι → ℤ)
    (ha : ∀ i j, dotProduct (a i) (a j) = gramEntry A i j)
    (hA : ∀ i j, (F i j ∨ F j i) ↔ A i j) (s : Fin n) (hs : IsSink F s) (d : Fin n → ℤ) :
    dotProduct (rootEmbedding a d) (a s) =
      2 * d s - (∑ j : Fin n, @ite ℤ (F j s) (Classical.propDecidable _) (d j) 0) := by
  classical
  simp only [rootEmbedding, sum_dotProduct, smul_dotProduct, ha, smul_eq_mul]
  have hh (j : Fin n) : d j * gramEntry A j s =
      (if j = s then 2 * d j else 0) - (if F j s then d j else 0) := by
    have he : A j s ↔ F j s := (hA j s).symm.trans (or_iff_left (hs j))
    by_cases hj : j = s
    · subst j
      simp [gramEntry, hs s, mul_comm]
    · by_cases he' : F j s <;> simp [gramEntry, hj, he, he']
  rw [Finset.sum_congr rfl (fun j _ => hh j), Finset.sum_sub_distrib]
  simp

private lemma embedding_reflect {ι : Type*} [Fintype ι] {A F : Fin n → Fin n → Prop}
    (a : Fin n → ι → ℤ) (ha : ∀ i j, dotProduct (a i) (a j) = gramEntry A i j)
    (hA : ∀ i j, (F i j ∨ F j i) ↔ A i j) (s : Fin n) (hs : IsSink F s) (d : Fin n → ℤ) :
    rootEmbedding a (reflectVector F s d) =
      rootEmbedding a d - (dotProduct (rootEmbedding a d) (a s)) • a s := by
  let c := dotProduct (rootEmbedding a d) (a s)
  have h : reflectVector F s d = d - Pi.single s c := by
    funext i
    by_cases hi : i = s
    · subst i
      simp only [reflectVector, eq_self, if_true, Pi.sub_apply, Pi.single_eq_same, c,
        dot_rootEmbedding a ha hA s hs d]
      ring
    · simp [reflectVector, hi, Pi.single_eq_of_ne hi]
  rw [h, rootEmbedding_sub, rootEmbedding_single]

private lemma norm_reflect {ι : Type*} [Fintype ι] {A F : Fin n → Fin n → Prop}
    (a : Fin n → ι → ℤ) (ha : ∀ i j, dotProduct (a i) (a j) = gramEntry A i j)
    (hA : ∀ i j, (F i j ∨ F j i) ↔ A i j) (s : Fin n) (hs : IsSink F s) (d : Fin n → ℤ) :
    (∑ i, (rootEmbedding a (reflectVector F s d) i)^2) = ∑ i, (rootEmbedding a d i)^2 := by
  simp only [pow_two]
  change dotProduct (rootEmbedding a (reflectVector F s d)) (rootEmbedding a (reflectVector F s d)) =
    dotProduct (rootEmbedding a d) (rootEmbedding a d)
  rw [embedding_reflect a ha hA s hs d]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, ha s s]
  rw [dotProduct_comm (a s) (rootEmbedding a d)]
  simp only [gramEntry, eq_self, if_true]
  ring

private lemma last_nonzero (d : Fin n → ℤ) (hd : d ≠ 0) :
    ∃ i, d i ≠ 0 ∧ ∀ j : Fin n, i.val < j.val → d j = 0 := by
  classical
  let S := Finset.univ.filter fun i : Fin n => d i ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    apply hd
    funext i
    by_contra hi
    change d i ≠ 0 at hi
    exact h ⟨i, by simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hi⟩
  let i := S.max' hS
  refine ⟨i, ?_, fun j hj => ?_⟩
  · simpa [S] using S.max'_mem hS
  · by_contra hj'
    have hjS : j ∈ S := by simp [S, hj']
    exact (not_le_of_gt (show i < j from hj)) (S.le_max' j hjS)

private lemma embedding_at {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (d : Fin n → ℤ) (j : ι) :
    rootEmbedding a d j = ∑ i, d i * a i j := by
  simp only [rootEmbedding, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma rootEmbedding_zero {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ) :
    rootEmbedding a 0 = 0 := by
  ext j
  simp [embedding_at]

private lemma rootEmbedding_injective {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (h : ∀ d, rootEmbedding a d = 0 → d = 0) : Function.Injective (rootEmbedding a) := by
  intro d e he
  apply sub_eq_zero.mp
  apply h
  rw [rootEmbedding_sub, he, sub_self]

private lemma rootA_injective : Function.Injective (rootEmbedding (rootA (n := n))) := by
  apply rootEmbedding_injective
  intro d he
  by_contra hn
  obtain ⟨i, hi, hGt⟩ := last_nonzero d hn
  have hz := congrFun he i.succ
  rw [embedding_at, Fintype.sum_eq_single i] at hz
  · have hne : i.val ≠ i.val + 1 := by omega
    apply hi
    simpa [rootA, unitCoord, unitCoord_apply, hne] using hz
  · intro j hj
    by_cases hlt : i.val < j.val
    · simp [hGt j hlt]
    · have h1 : j.val ≠ i.val := fun eq => hj (Fin.ext eq)
      have h2 : j.val ≠ i.val + 1 := by omega
      simp [rootA, unitCoord, unitCoord_apply, h1, h2]

private lemma orthogonal_embedding_eq_zero {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (ha : Function.Injective (rootEmbedding a)) (d : Fin n → ℤ)
    (hd : ∀ j, dotProduct (rootEmbedding a d) (a j) = 0) : d = 0 := by
  have hz : dotProduct (rootEmbedding a d) (rootEmbedding a d) = 0 := by
    conv_lhs => arg 2; unfold rootEmbedding
    simp only [dotProduct_sum, dotProduct_smul, hd, smul_zero, Finset.sum_const_zero]
  apply ha
  rw [rootEmbedding_zero]
  funext i
  have he : (rootEmbedding a d i)^2 ≤ 0 := by
    calc
      (rootEmbedding a d i)^2 ≤ ∑ j, (rootEmbedding a d j)^2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (rootEmbedding a d j)) (Finset.mem_univ i)
      _ = 0 := by simpa only [pow_two, dotProduct] using hz
  change rootEmbedding a d i = 0
  by_contra hn
  exact (not_lt_of_ge he) (sq_pos_of_ne_zero hn)

private lemma rootD_injective (hn : 4 ≤ n) : Function.Injective (rootEmbedding (rootD hn)) := by
  classical
  apply rootEmbedding_injective
  intro d he
  by_contra hd
  obtain ⟨i, hi, hGt⟩ := last_nonzero d hd
  by_cases h2 : 2 ≤ i.val
  · have hz := congrFun he i.castSucc
    rw [embedding_at, Fintype.sum_eq_single i] at hz
    · have hn0 : i.val ≠ 0 := by omega
      have hn1 : i.val - 1 ≠ i.val := by omega
      apply hi
      simpa [rootD, unitCoord, unitCoord_apply, hn0, hn1] using hz
    · intro j hj
      by_cases hlt : i.val < j.val
      · simp [hGt j hlt]
      · have hj' : j.val ≠ i.val := fun h => hj (Fin.ext h)
        have hj'' : j.val - 1 ≠ i.val := by omega
        have hi0 : 0 ≠ i.val := by omega
        have hi1 : 1 ≠ i.val := by omega
        by_cases hj0 : j.val = 0 <;>
          simp [rootD, unitCoord, unitCoord_apply, hj0, hj', hj'', hi0, hi1]
  · let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    have hzero (j : Fin n) (hj0 : j ≠ j0) (hj1 : j ≠ j1) : d j = 0 := by
      have hj0' : j.val ≠ 0 := fun eq => hj0 (Fin.ext eq)
      have hj1' : j.val ≠ 1 := fun eq => hj1 (Fin.ext eq)
      exact hGt j (by omega)
    have hsum (c : Fin (n + 1)) : rootEmbedding (rootD hn) d c =
        d j0 * rootD hn j0 c + d j1 * rootD hn j1 c := by
      rw [embedding_at, ← Finset.sum_subset
        (s₁ := {j0, j1}) (Finset.subset_univ _)
        (fun j _ hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rw [hzero j hj.1 hj.2, zero_mul])]
      rw [Finset.sum_pair (show j0 ≠ j1 from fun eq => by have hv := congrArg Fin.val eq; change 0 = 1 at hv; omega)]
    have h0 : d j0 - d j1 = 0 := by
      have hz := congrFun he j0.castSucc
      rw [hsum] at hz
      simpa [rootD, unitCoord, unitCoord_apply, j0, j1, sub_eq_add_neg] using hz
    have h1 : d j0 + d j1 = 0 := by
      have hz := congrFun he j1.castSucc
      rw [hsum] at hz
      simpa [rootD, unitCoord, unitCoord_apply, j0, j1] using hz
    apply hi
    by_cases hi0 : i = j0
    · rw [hi0]
      omega
    · by_cases hi1 : i = j1
      · rw [hi1]
        omega
      · exact hzero i hi0 hi1

private noncomputable def chainHeight (E : Fin n → Fin n → Prop) : ℕ → ℤ
  | 0 => 0
  | t + 1 => chainHeight E t +
      if h : t + 1 < n then
        @ite ℤ (E ⟨t, by omega⟩ ⟨t + 1, h⟩) (Classical.propDecidable _) 1 (-1)
      else 0

private lemma chainHeight_up {E : Fin n → Fin n → Prop} {i j : Fin n}
    (hij : i.val + 1 = j.val) (h : E i j) :
    chainHeight E i.val < chainHeight E j.val := by
  classical
  have hj : i.val + 1 < n := hij ▸ j.isLt
  have he : (⟨i.val + 1, hj⟩ : Fin n) = j := Fin.ext hij
  rw [← hij, chainHeight, dif_pos hj]
  simp only [he, Fin.eta, if_pos h, if_true]
  omega

private lemma chainHeight_down {E : Fin n → Fin n → Prop} {i j : Fin n}
    (hij : j.val + 1 = i.val) (h : ¬ E j i) :
    chainHeight E i.val < chainHeight E j.val := by
  classical
  have hi : j.val + 1 < n := hij ▸ i.isLt
  have he : (⟨j.val + 1, hi⟩ : Fin n) = i := Fin.ext hij
  rw [← hij, chainHeight, dif_pos hi]
  simp only [he, Fin.eta, if_neg h, if_false]
  omega

private lemma dynkinHeight {E : Fin n → Fin n → Prop} (hE : IsDynkinOrientation E) :
    ∃ height : Fin n → ℤ, ∀ i j, E i j → height i < height j := by
  classical
  obtain ⟨hAsym, hA | hD⟩ := hE
  · refine ⟨fun i => chainHeight E i.val, ?_⟩
    intro i j h
    rcases (hA.2 i j).mp (Or.inl h) with h' | h'
    · exact chainHeight_up h' h
    · exact chainHeight_down h' (hAsym i j h)
  · let z : Fin n := ⟨0, by have := hD.1; omega⟩
    let b : Fin n := ⟨2, by have := hD.1; omega⟩
    let height (i : Fin n) : ℤ :=
      if i.val = 0 then chainHeight E 2 + (if E z b then -1 else 1)
      else chainHeight E i.val
    refine ⟨height, ?_⟩
    intro i j h
    rcases (hD.2 i j).mp (Or.inl h) with ⟨hi, hj, h' | h'⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · simpa [height, show i.val ≠ 0 by omega, show j.val ≠ 0 by omega] using chainHeight_up h' h
    · simpa [height, show i.val ≠ 0 by omega, show j.val ≠ 0 by omega] using
        chainHeight_down h' (hAsym i j h)
    · have ei : i = z := Fin.ext hi
      have ej : j = b := Fin.ext hj
      subst i
      subst j
      simp [height, z, b, h]
    · have ei : i = b := Fin.ext hi
      have ej : j = z := Fin.ext hj
      subst i
      subst j
      simp [height, z, b, hAsym _ _ h]

private def markedOrientation (E : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (i j : Fin n) : Prop :=
  if (i ∈ U ↔ j ∈ U) then E i j else E j i

private lemma markedOrientation_erase (E : Fin n → Fin n → Prop) (U : Finset (Fin n))
    {s : Fin n} (hs : s ∈ U) :
    reverseAt (markedOrientation E U) s = markedOrientation E (U.erase s) := by
  funext i j
  by_cases hi : i = s
  · subst i
    by_cases hj : j = s
    · subst j
      simp [reverseAt, markedOrientation]
    · by_cases hU : j ∈ U <;> simp [reverseAt, markedOrientation, hs, hj, hU]
  · by_cases hj : j = s
    · subst j
      by_cases hU : i ∈ U <;> simp [reverseAt, markedOrientation, hs, hi, hU]
    · simp [reverseAt, markedOrientation, hi, hj]

private inductive SinkSweep : (Fin n → Fin n → Prop) → (Fin n → Fin n → Prop) →
    List (Fin n) → Prop
  | nil (F) : SinkSweep F F []
  | cons {F G l} (s : Fin n) (hs : IsSink F s)
      (tail : SinkSweep (reverseAt F s) G l) : SinkSweep F G (s :: l)

private lemma fullSinkSweep {E : Fin n → Fin n → Prop}
    (height : Fin n → ℤ) (hh : ∀ i j, E i j → height i < height j) :
    ∃ l : List (Fin n), l.Nodup ∧ (∀ i, i ∈ l) ∧ SinkSweep E E l := by
  classical
  have hbuild (U : Finset (Fin n)) :
      (∀ i, i ∉ U → ∀ j, j ∈ U → ¬ E i j) →
      ∃ l : List (Fin n), l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ U) ∧
        SinkSweep (markedOrientation E U) E l := by
    induction U using Finset.strongInductionOn
    rename_i U ih
    intro hU
    by_cases hn : U.Nonempty
    · obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image U height hn
      have hsink : IsSink (markedOrientation E U) s := by
        intro j h
        by_cases hj : j ∈ U
        · have he : E s j := by simpa [markedOrientation, hs, hj] using h
          exact (not_lt_of_ge (hmax j hj)) (hh _ _ he)
        · have he : E j s := by simpa [markedOrientation, hs, hj] using h
          exact hU j hj s hs he
      have hU' : ∀ i, i ∉ U.erase s → ∀ j, j ∈ U.erase s → ¬ E i j := by
        intro i hi j hj h
        have hjU := (Finset.mem_erase.mp hj).2
        by_cases hEq : i = s
        · subst i
          exact (not_lt_of_ge (hmax j hjU)) (hh _ _ h)
        · exact hU i (fun hiU => hi (Finset.mem_erase.mpr ⟨hEq, hiU⟩)) j hjU h
      obtain ⟨l, hl, hmem, hSweep⟩ := ih (U.erase s) (Finset.erase_ssubset hs) hU'
      refine ⟨s :: l, List.nodup_cons.mpr ⟨fun h => Finset.notMem_erase s U ((hmem s).mp h), hl⟩,
        ?_, SinkSweep.cons s hsink ?_⟩
      · intro i
        simp only [List.mem_cons, hmem, Finset.mem_erase]
        by_cases hi : i = s
        · subst i
          simp [hs]
        · simp [hi]
      · rw [markedOrientation_erase E U hs]
        exact hSweep
    · have hzero : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst U
      have hmarked : markedOrientation E ∅ = E := by
        funext i j
        simp [markedOrientation]
      rw [hmarked]
      exact ⟨[], List.nodup_nil, by simp, SinkSweep.nil E⟩
  obtain ⟨l, hl, hmem, hSweep⟩ := hbuild Finset.univ
    (fun i hi => (hi (Finset.mem_univ i)).elim)
  refine ⟨l, hl, fun i => (hmem i).mpr (Finset.mem_univ i), ?_⟩
  have hmarked : markedOrientation E Finset.univ = E := by
    funext i j
    simp [markedOrientation]
  rwa [hmarked] at hSweep

private lemma reverseAt_adjacency (F : Fin n → Fin n → Prop) (s i j : Fin n) :
    (reverseAt F s i j ∨ reverseAt F s j i) ↔ F i j ∨ F j i := by
  by_cases hij : i = s ∨ j = s
  · simp only [reverseAt, if_pos hij, if_pos hij.symm, or_comm]
  · have hji : ¬(j = s ∨ i = s) := fun he => hij he.symm
    simp only [reverseAt, if_neg hij, if_neg hji]

private def rootReflection {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (s : Fin n) (d : Fin n → ℤ) : Fin n → ℤ :=
  d - Pi.single s (dotProduct (rootEmbedding a d) (a s))

private lemma rootReflection_eq {ι : Type*} [Fintype ι] {A F : Fin n → Fin n → Prop}
    (a : Fin n → ι → ℤ) (ha : ∀ i j, dotProduct (a i) (a j) = gramEntry A i j)
    (hA : ∀ i j, (F i j ∨ F j i) ↔ A i j) (s : Fin n) (hs : IsSink F s) (d : Fin n → ℤ) :
    rootReflection a s d = reflectVector F s d := by
  funext i
  by_cases hi : i = s
  · subst i
    simp only [rootReflection, reflectVector, eq_self, if_true, Pi.sub_apply, Pi.single_eq_same,
      dot_rootEmbedding a ha hA s hs d]
    ring
  · simp [rootReflection, reflectVector, hi, Pi.single_eq_of_ne hi]

private lemma rootReflection_add {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (s : Fin n) (d e : Fin n → ℤ) :
    rootReflection a s (d + e) = rootReflection a s d + rootReflection a s e := by
  ext i
  by_cases hi : i = s
  · subst i
    simp only [rootReflection, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, rootEmbedding_add,
      add_dotProduct]
    ring
  · simp [rootReflection, Pi.single_eq_of_ne hi]

private def sweepVector {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ) :
    List (Fin n) → (Fin n → ℤ) → (Fin n → ℤ)
  | [], d => d
  | s :: l, d => sweepVector a l (rootReflection a s d)

private lemma sweepVector_add {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (l : List (Fin n)) (d e : Fin n → ℤ) :
    sweepVector a l (d + e) = sweepVector a l d + sweepVector a l e := by
  induction l generalizing d e with
  | nil => rfl
  | cons s l ih => simp only [sweepVector, rootReflection_add, ih]

private lemma sweepVector_sum {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (l : List (Fin n)) {β : Type*} (T : Finset β) (f : β → Fin n → ℤ) :
    sweepVector a l (∑ b ∈ T, f b) = ∑ b ∈ T, sweepVector a l (f b) := by
  classical
  let g : (Fin n → ℤ) →+ (Fin n → ℤ) :=
    AddMonoidHom.mk' (sweepVector a l) (sweepVector_add a l)
  exact map_sum g f T

private lemma sweepVector_away {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (l : List (Fin n)) (d : Fin n → ℤ) {i : Fin n} (hi : i ∉ l) :
    sweepVector a l d i = d i := by
  induction l generalizing d with
  | nil => rfl
  | cons s l ih =>
    have h : i ≠ s ∧ i ∉ l := by simpa only [List.mem_cons, not_or] using hi
    rw [sweepVector, ih _ h.2]
    simp [rootReflection, Pi.single_eq_of_ne h.1]

private lemma sweepVector_fixed_pairing {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (l : List (Fin n)) (hl : l.Nodup) (d : Fin n → ℤ)
    (hd : sweepVector a l d = d) (i : Fin n) (hi : i ∈ l) :
    dotProduct (rootEmbedding a d) (a i) = 0 := by
  induction l with
  | nil => simp at hi
  | cons s l ih =>
    obtain ⟨hs, hl'⟩ := List.nodup_cons.mp hl
    have hAt := congrFun hd s
    change sweepVector a l (rootReflection a s d) s = d s at hAt
    rw [sweepVector_away a l _ hs] at hAt
    simp only [rootReflection, Pi.sub_apply, Pi.single_eq_same, sub_eq_self] at hAt
    have hstep : rootReflection a s d = d := by
      simp [rootReflection, hAt]
    rw [sweepVector, hstep] at hd
    rcases List.mem_cons.mp hi with rfl | hi'
    · exact hAt
    · exact ih hl' hd hi'

private lemma sweepVector_norm {ι : Type*} [Fintype ι] {A F G : Fin n → Fin n → Prop}
    {l : List (Fin n)} (h : SinkSweep F G l)
    (a : Fin n → ι → ℤ) (ha : ∀ i j, dotProduct (a i) (a j) = gramEntry A i j)
    (hA : ∀ i j, (F i j ∨ F j i) ↔ A i j) (d : Fin n → ℤ) :
    (∑ i, (rootEmbedding a (sweepVector a l d) i)^2) = ∑ i, (rootEmbedding a d i)^2 := by
  induction h generalizing d with
  | nil => rfl
  | @cons F G l s hs _ ih =>
    rw [sweepVector, ih (fun i j => (reverseAt_adjacency F s i j).trans (hA i j)),
      rootReflection_eq a ha hA s hs, norm_reflect a ha hA s hs]

private lemma negativeTrace_of_sweep {ι : Type*} [Fintype ι] {A F G : Fin n → Fin n → Prop}
    {l : List (Fin n)} (h : SinkSweep F G l)
    (a : Fin n → ι → ℤ) (ha : ∀ i j, dotProduct (a i) (a j) = gramEntry A i j)
    (hA : ∀ i j, (F i j ∨ F j i) ↔ A i j) (d : Fin n → ℤ) :
    NegativeTrace G (sweepVector a l d) → NegativeTrace F d := by
  induction h generalizing d with
  | nil => exact id
  | @cons F G l s hs _ ih =>
    intro hd
    apply NegativeTrace.reflect s hs
    rw [← rootReflection_eq a ha hA s hs]
    exact ih (fun i j => (reverseAt_adjacency F s i j).trans (hA i j)) _ hd

private lemma negativeTrace_of_roots {ι : Type*} [Fintype ι] {A E : Fin n → Fin n → Prop}
    (a : Fin n → ι → ℤ) (ha : ∀ i j, dotProduct (a i) (a j) = gramEntry A i j)
    (hA : ∀ i j, (E i j ∨ E j i) ↔ A i j) (hinj : Function.Injective (rootEmbedding a))
    (height : Fin n → ℤ) (hh : ∀ i j, E i j → height i < height j)
    (d : Fin n → ℤ) (hd : d ≠ 0) : NegativeTrace E d := by
  classical
  obtain ⟨l, hl, hall, hSweep⟩ := fullSinkSweep height hh
  let v : ℕ → Fin n → ℤ := Nat.rec d fun _ w => sweepVector a l w
  have hv (t : ℕ) : v (t + 1) = sweepVector a l (v t) := rfl
  let Q (w : Fin n → ℤ) := ∑ i, (rootEmbedding a w i)^2
  have hQ (t : ℕ) : Q (v t) = Q d := by
    induction t with
    | zero => rfl
    | succ t ih => rw [hv, ← ih]; exact sweepVector_norm hSweep a ha hA _
  haveI : Finite {w // Q w = Q d} := finite_norm_fibre _ hinj _
  let f (t : ℕ) : {w // Q w = Q d} := ⟨v t, hQ t⟩
  obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have cycle (i j : ℕ) (hlt : i < j) (he : v i = v j) :
      ∃ t, NegativeTrace E (v t) := by
    by_contra hn
    have hpos (t : ℕ) (s : Fin n) : 0 ≤ v t s := by
      by_contra h
      exact hn ⟨t, NegativeTrace.negative s (lt_of_not_ge h)⟩
    let m := j - i
    let w : Fin n → ℤ := ∑ t ∈ Finset.range m, v (i + t)
    have htel (r : ℕ) :
        (∑ t ∈ Finset.range r, v (i + t + 1)) -
          (∑ t ∈ Finset.range r, v (i + t)) = v (i + r) - v i := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        change _ = v (i + r + 1) - v i
        calc
          _ = ((∑ t ∈ Finset.range r, v (i + t + 1)) -
              (∑ t ∈ Finset.range r, v (i + t))) + (v (i + r + 1) - v (i + r)) := by abel
          _ = _ := by rw [ih]; abel
    have hw : sweepVector a l w = w := by
      apply sub_eq_zero.mp
      change sweepVector a l (∑ t ∈ Finset.range m, v (i + t)) - w = 0
      rw [sweepVector_sum]
      simp_rw [← hv]
      change (∑ t ∈ Finset.range m, v (i + t + 1)) -
        (∑ t ∈ Finset.range m, v (i + t)) = 0
      rw [htel, show i + m = j by dsimp [m]; omega, he, sub_self]
    have hfixed : w = 0 := orthogonal_embedding_eq_zero a hinj w
      (fun s => sweepVector_fixed_pairing a l hl w hw s (hall s))
    have hvi : v i = 0 := by
      funext s
      apply le_antisymm _ (hpos i s)
      have hs := congrFun hfixed s
      change w s = 0 at hs
      have hb : v (i + 0) s ≤ ∑ t ∈ Finset.range m, v (i + t) s :=
        Finset.single_le_sum (fun t _ => hpos (i + t) s) (Finset.mem_range.mpr (by dsimp [m]; omega))
      rw [Nat.add_zero, ← Finset.sum_apply] at hb
      change v i s ≤ w s at hb
      rwa [hs] at hb
    apply hd
    apply hinj
    rw [rootEmbedding_zero]
    have hz : Q d = 0 := by rw [← hQ i, hvi]; simp [Q, rootEmbedding_zero]
    have hroot : rootEmbedding a d = 0 := by
      funext s
      have hb : (rootEmbedding a d s)^2 ≤ ∑ t, (rootEmbedding a d t)^2 :=
        Finset.single_le_sum (fun t _ => sq_nonneg (rootEmbedding a d t)) (Finset.mem_univ s)
      change (rootEmbedding a d s)^2 ≤ Q d at hb
      rw [hz] at hb
      exact sq_eq_zero_iff.mp (le_antisymm hb (sq_nonneg _))
    exact hroot
  have hEq' : v i = v j := congrArg Subtype.val hEq
  obtain ⟨t, ht⟩ := (lt_or_gt_of_ne hij).elim (fun h => cycle i j h hEq')
    (fun h => cycle j i h hEq'.symm)
  have hback (t : ℕ) : NegativeTrace E (v t) → NegativeTrace E d := by
    induction t with
    | zero => exact id
    | succ t ih =>
      rw [hv]
      exact fun h => ih (negativeTrace_of_sweep hSweep a ha hA _ h)
  exact hback t ht


private lemma norm_simpleVector {ι : Type*} [Fintype ι] {A : Fin n → Fin n → Prop}
    (a : Fin n → ι → ℤ) (ha : ∀ i j, dotProduct (a i) (a j) = gramEntry A i j)
    (s : Fin n) : (∑ i, (rootEmbedding a (simpleVector s) i)^2) = 2 := by
  have he : simpleVector s = (Pi.single s 1 : Fin n → ℤ) := by
    funext i
    by_cases hi : i = s <;> simp [simpleVector, hi, Pi.single_eq_of_ne]
  rw [he, rootEmbedding_single, one_smul]
  simp only [pow_two]
  change dotProduct (a s) (a s) = 2
  simp [ha, gramEntry]

private lemma finite_family_of_roots {k : Type u} [Field k] {R : Type u} [Ring R]
    [Algebra k R] [Module.Finite k R] {A E : Fin n → Fin n → Prop}
    (ρ : PathAlgebra k E →ₐ[k] R) (hρ : Function.Surjective ρ)
    {ι : Type*} [Fintype ι] (a : Fin n → ι → ℤ)
    (ha : ∀ i j, dotProduct (a i) (a j) = gramEntry A i j)
    (hA : ∀ i j, (E i j ∨ E j i) ↔ A i j) (hinj : Function.Injective (rootEmbedding a))
    (height : Fin n → ℤ) (hh : ∀ i j, E i j → height i < height j) :
    ∃ (m : ℕ) (D : Fin m → ModuleCat.{u} R),
      (∀ j, Module.Finite R (D j) ∧ Indecomposable (D j)) ∧
      (∀ (W : ModuleCat.{u} R), Module.Finite R W → Indecomposable W →
        ∃ j, Nonempty (W ≅ D j)) ∧
      (∀ j (b : D j ⟶ D j), ∃ c : k, ∀ x : D j, b.hom x = algebraMap k R c • x) := by
  let Q (d : Fin n → ℤ) := ∑ i, (rootEmbedding a d i)^2
  letI : Finite {d // Q d = 2} := finite_norm_fibre _ hinj _
  apply finite_family_of_traces ρ hρ (fun d => Q d = 2)
  · intro d ht
    exact norm_of_simpleTrace ht Q 2 (norm_simpleVector a ha) A hA
      (fun F s w hF hs => norm_reflect a ha hF s hs w)
  · intro d hd _
    exact negativeTrace_of_roots a ha hA hinj height hh d hd

private lemma finite_family_of_dynkin {k : Type u} [Field k] {R : Type u} [Ring R]
    [Algebra k R] [Module.Finite k R] {E : Fin n → Fin n → Prop}
    (ρ : PathAlgebra k E →ₐ[k] R) (hρ : Function.Surjective ρ) (hE : IsDynkinOrientation E) :
    ∃ (m : ℕ) (D : Fin m → ModuleCat.{u} R),
      (∀ j, Module.Finite R (D j) ∧ Indecomposable (D j)) ∧
      (∀ (W : ModuleCat.{u} R), Module.Finite R W → Indecomposable W →
        ∃ j, Nonempty (W ≅ D j)) ∧
      (∀ j (b : D j ⟶ D j), ∃ c : k, ∀ x : D j, b.hom x = algebraMap k R c • x) := by
  obtain ⟨height, hh⟩ := dynkinHeight hE
  obtain hA | hD := hE.2
  · exact finite_family_of_roots ρ hρ rootA gram_rootA hA.2 rootA_injective height hh
  · exact finite_family_of_roots ρ hρ (rootD hD.1) (gram_rootD hD.1) hD.2
      (rootD_injective hD.1) height hh

private lemma rootA_cut_dot (i s : Fin n) :
    dotProduct (rootA s) (fun j : Fin (n + 1) => if j.val ≤ i.val then -1 else 1) =
      (if s = i then 2 else 0) := by
  simp only [rootA, sub_dotProduct, unitCoord, single_one_dotProduct, Fin.val_succ, Fin.val_castSucc,
    Fin.ext_iff]
  split_ifs <;> omega

private lemma rootA_twice_coordinate_le_norm (d : Fin n → ℤ) (i : Fin n) :
    2 * d i ≤ ∑ j, (rootEmbedding rootA d j)^2 := by
  let g (j : Fin (n + 1)) : ℤ := if j.val ≤ i.val then -1 else 1
  have h : dotProduct (rootEmbedding rootA d) g = 2 * d i := by
    simp only [rootEmbedding, sum_dotProduct, smul_dotProduct, smul_eq_mul, g, rootA_cut_dot]
    rw [Fintype.sum_eq_single i]
    · simp [mul_comm]
    · intro s hs
      simp [hs]
  rw [← h]
  apply Finset.sum_le_sum
  intro j _
  change rootEmbedding rootA d j * g j ≤ (rootEmbedding rootA d j)^2
  set b := rootEmbedding rootA d j
  have h1 : b ≤ b^2 := by
    have hp : 0 ≤ b * (b - 1) := by
      by_cases hb : 0 < b
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith
  have h2 : -b ≤ b^2 := by
    have hp : 0 ≤ b * (b + 1) := by
      by_cases hb : 0 ≤ b
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith
  by_cases hj : j.val ≤ i.val <;> simp [g, hj, h1, h2]

private lemma chain_indec_thin {k : Type u} [Field k] {E : Fin n → Fin n → Prop}
    (hAsym : ∀ i j, E i j → ¬ E j i)
    (hA : ∀ i j, (E i j ∨ E j i) ↔ chainAdjacent i j) (V : QuiverRep k E)
    (hFin : ∀ i, Module.Finite k (V.space i)) (hV : RepIndecomposable V)
    (i : Fin n) : Module.finrank k (V.space i) ≤ 1 := by
  have hE : IsDynkinOrientation E := ⟨hAsym, Or.inl ⟨by have := i.isLt; omega, hA⟩⟩
  obtain ⟨height, hh⟩ := dynkinHeight hE
  have h := negativeTrace_of_roots rootA gram_rootA hA rootA_injective height hh (repDim V)
    (repDim_ne_zero hFin hV)
  have ht := simpleTrace_of_negativeTrace h V hFin hV rfl
  let Q (d : Fin n → ℤ) := ∑ j, (rootEmbedding rootA d j)^2
  have hQ := norm_of_simpleTrace ht Q 2 (norm_simpleVector rootA gram_rootA)
    chainAdjacent hA (fun F s w hF hs => norm_reflect rootA gram_rootA hF s hs w)
  have hi := rootA_twice_coordinate_le_norm (repDim V) i
  change _ ≤ Q _ at hi
  rw [hQ] at hi
  dsimp [repDim] at hi
  omega

private lemma chain_indec_source_zero {k : Type u} [Field k] {E : Fin n → Fin n → Prop}
    (hAsym : ∀ i j, E i j → ¬ E j i)
    (hA : ∀ i j, (E i j ∨ E j i) ↔ chainAdjacent i j) (V : QuiverRep k E)
    (hFin : ∀ i, Module.Finite k (V.space i)) (hV : RepIndecomposable V)
    {i j : Fin n} (h : E i j) (hns : ¬ Function.Surjective (V.arrow h)) :
    ∀ x : V.space i, x = 0 := by
  classical
  letI (s : Fin n) : Module.Finite k (V.space s) := hFin s
  obtain ⟨y, hy⟩ := not_forall.mp hns
  have hny : y ≠ 0 := fun he => hy ⟨0, (map_zero _).trans he.symm⟩
  have hz : V.arrow h = 0 := by
    ext x
    by_contra hn
    obtain ⟨z, hz⟩ := finrank_le_one_iff.mp
      (chain_indec_thin hAsym hA V hFin hV j)
    obtain ⟨d, hd⟩ := hz (V.arrow h x)
    obtain ⟨c, hc⟩ := hz y
    have hd0 : d ≠ 0 := by
      intro h0
      exact hn (by simpa [h0] using hd.symm)
    apply hy
    refine ⟨(c / d) • x, ?_⟩
    rw [map_smul, ← hd, smul_smul, div_mul_cancel₀ _ hd0, hc]
  let t := min i.val j.val
  have hc : chainAdjacent i j := (hA i j).mp (Or.inl h)
  have hcut {a b : Fin n} (e : E a b) (hlt : a.val ≤ t) (hgt : t < b.val) :
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    have hab := (hA a b).mp (Or.inl e)
    dsimp [chainAdjacent] at hc hab
    simp only [Fin.ext_iff]
    dsimp [t] at hlt hgt
    omega
  have hcut' {a b : Fin n} (e : E a b) (hgt : t < a.val) (hlt : b.val ≤ t) :
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    have hab := (hA a b).mp (Or.inl e)
    dsimp [chainAdjacent] at hc hab
    simp only [Fin.ext_iff]
    dsimp [t] at hlt hgt
    omega
  have hzero {a b : Fin n} (e : E a b)
      (hcross : (a = i ∧ b = j) ∨ (a = j ∧ b = i)) : V.arrow e = 0 := by
    rcases hcross with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hz
    · exact (hAsym _ _ h e).elim
  let P : RepHom V V :=
    ⟨fun a => if a.val ≤ t then LinearMap.id else 0, fun {a b} e x => by
      by_cases ha : a.val ≤ t <;> by_cases hb : b.val ≤ t
      · simp [ha, hb]
      · simp [ha, hb, hzero e (hcut e ha (by omega))]
      · simp [ha, hb, hzero e (hcut' e (by omega) hb)]
      · simp [ha, hb]⟩
  have hP : ∀ a x, P.app a (P.app a x) = P.app a x := by
    intro a x
    by_cases ha : a.val ≤ t <;> simp [P, ha]
  have hs : (i.val ≤ t ∧ t < j.val) ∨ (j.val ≤ t ∧ t < i.val) := by
    dsimp [chainAdjacent] at hc
    dsimp [t]
    omega
  intro x
  rcases hV.2 P hP with hP | hP <;> rcases hs with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · simpa [P, hi] using hP i x
  · exact (hny (by simpa [P, hj] using hP j y)).elim
  · exact (hny (by simpa [P, not_le.mpr hj, eq_comm] using hP j y)).elim
  · simpa [P, not_le.mpr hi, eq_comm] using hP i x

private abbrev repImage {k : Type u} [Field k] {E : Fin n → Fin n → Prop}
    {V : QuiverRep k E} (d : RepHom V V) : QuiverRep k E where
  space a := ModuleCat.of k (d.app a).range
  arrow {a b} h := (((V.arrow h).comp (d.app a).range.subtype).codRestrict
    (d.app b).range fun ⟨_, z, hz⟩ => ⟨V.arrow h z, by
      change d.app b (V.arrow h z) = V.arrow h _
      rw [d.natural, hz]
      rfl⟩)

private def repComplement {k : Type u} [Field k] {E : Fin n → Fin n → Prop}
    {V : QuiverRep k E} (d : RepHom V V) : RepHom V V :=
  ⟨fun a => LinearMap.id - d.app a, fun {_ _} h x => by
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, d.natural]⟩

set_option maxHeartbeats 600000 in
private lemma chain_arrow_split {k : Type u} [Field k] {E : Fin n → Fin n → Prop}
    (hAsym : ∀ i j, E i j → ¬ E j i)
    (hA : ∀ i j, (E i j ∨ E j i) ↔ chainAdjacent i j) (V : QuiverRep k E)
    (hFin : ∀ i, Module.Finite k (V.space i))
    {i j : Fin n} (h : E i j) (hns : ¬ Function.Surjective (V.arrow h)) :
    ∃ d : RepHom V V, (∀ a x, d.app a (d.app a x) = d.app a x) ∧
      (∀ x, d.app i x = 0) ∧ (∃ y, d.app j y ≠ 0) := by
  classical
  let rank (W : QuiverRep k E) := ∑ a, Module.finrank k (W.space a)
  generalize hr : rank V = r
  induction r using Nat.strong_induction_on generalizing V with
  | h r ih =>
    by_cases hv : RepIndecomposable V
    · obtain ⟨y, hy⟩ := not_forall.mp hns
      refine ⟨⟨fun _ => LinearMap.id, fun _ _ => rfl⟩, fun _ _ => rfl,
        chain_indec_source_zero hAsym hA V hFin hv h hns, y, ?_⟩
      exact fun hz => hy ⟨0, (map_zero _).trans hz.symm⟩
    · have hv0 : ∃ a, ∃ x : V.space a, x ≠ 0 := by
        obtain ⟨y, hy⟩ := not_forall.mp hns
        exact ⟨j, y, fun hz => hy ⟨0, (map_zero _).trans hz.symm⟩⟩
      have he := hv
      unfold RepIndecomposable at he
      simp only [hv0, true_and, not_forall, not_or, _root_.not_imp] at he
      obtain ⟨d, hd, ⟨a, x, hx⟩, b, y, hy⟩ := he
      let e := repComplement d
      have heq (a) (x : V.space a) : e.app a x = x - d.app a x := rfl
      have heid (a) (x : V.space a) : e.app a (e.app a x) = e.app a x := by
        simp [heq, map_sub, hd]
      have hrange (p : RepHom V V) (hp : ∀ a x, p.app a (p.app a x) = p.app a x)
          (s) (z : V.space s) (hz : p.app s z ≠ z) : rank (repImage p) < r := by
        rw [← hr]
        have hi (a : Fin n) : Module.finrank k ((repImage p).space a) ≤
            Module.finrank k (V.space a) := Submodule.finrank_le _
        apply Finset.sum_lt_sum (fun a _ => hi a)
        refine ⟨s, Finset.mem_univ _, ?_⟩
        letI := hFin s
        apply Submodule.finrank_lt
        intro htop
        obtain ⟨t, ht⟩ : z ∈ (p.app s).range := htop.ge Submodule.mem_top
        exact hz (by rw [← ht, hp])
      have advance (p : RepHom V V) (hp : ∀ a x, p.app a (p.app a x) = p.app a x)
          (hpR : rank (repImage p) < r)
          (hpS : ¬ Function.Surjective ((repImage p).arrow h)) :
          ∃ d : RepHom V V, (∀ a x, d.app a (d.app a x) = d.app a x) ∧
            (∀ x, d.app i x = 0) ∧ (∃ y, d.app j y ≠ 0) := by
        obtain ⟨q, hq, hqi, z, hz⟩ := ih _ hpR (repImage p)
          (fun a => by letI := hFin a; exact inferInstance) hpS rfl
        let f : RepHom V V :=
          ⟨fun a => (p.app a).range.subtype.comp ((q.app a).comp (p.app a).rangeRestrict),
            fun {a b} t v => by
              have hv : (p.app b).rangeRestrict (V.arrow t v) =
                  (repImage p).arrow t ((p.app a).rangeRestrict v) :=
                Subtype.ext (p.natural t v)
              change (q.app b ((p.app b).rangeRestrict (V.arrow t v))).val =
                V.arrow t (q.app a ((p.app a).rangeRestrict v)).val
              rw [hv, q.natural]
              rfl⟩
        have hproj (s) (u : (repImage p).space s) : (p.app s).rangeRestrict u.val = u := by
          obtain ⟨v, hv⟩ := u.property
          apply Subtype.ext
          change p.app s u.val = u.val
          rw [← hv, hp]
        refine ⟨f, fun a u => ?_, fun u => congrArg Subtype.val (hqi _), z.val, ?_⟩
        · change (q.app a ((p.app a).rangeRestrict
            (q.app a ((p.app a).rangeRestrict u)).val)).val = _
          rw [hproj, hq]
          rfl
        · change (q.app j ((p.app j).rangeRestrict z.val)).val ≠ 0
          rw [hproj]
          exact fun he => hz (Subtype.ext he)
      by_cases hds : Function.Surjective ((repImage d).arrow h)
      · apply advance e heid (hrange e heid a x (by
          simpa [heq] using hx))
        intro hes
        apply hns
        intro w
        obtain ⟨z, hz⟩ := hds ((d.app j).rangeRestrict w)
        obtain ⟨t, ht⟩ := hes ((e.app j).rangeRestrict w)
        refine ⟨z.val + t.val, ?_⟩
        change V.arrow h (z.val + t.val) = w
        have hz' : V.arrow h z.val = d.app j w := congrArg Subtype.val hz
        have ht' : V.arrow h t.val = e.app j w := congrArg Subtype.val ht
        rw [map_add, hz', ht']
        rw [heq, add_sub_cancel]
      · exact advance d hd (hrange d hd b y hy) hds

end DynkinRoots

section RightAlmostSplit

variable {k R : Type u} [Field k] [Ring R] [Algebra k R] [Module.Finite k R]

local instance (W : ModuleCat.{u} R) : Module k W := Module.restrictScalars k R W
local instance (W : ModuleCat.{u} R) : IsScalarTower k R W := IsScalarTower.restrictScalars k R W

private lemma finite_over_field (W : ModuleCat.{u} R) [Module.Finite R W] :
    Module.Finite k W :=
  Module.Finite.trans (R := k) R W

private lemma finite_rank_strict {A B : ModuleCat.{u} R} [Module.Finite R B]
    (f : A ⟶ B) (hf : Function.Injective f.hom) (hn : ¬ Function.Surjective f.hom) :
    Module.finrank k A < Module.finrank k B := by
  haveI := finite_over_field (k := k) B
  let g := f.hom.restrictScalars k
  have h : g.range ≠ ⊤ := fun he => hn ((LinearMap.range_eq_top (f := g)).mp he)
  rw [← LinearMap.finrank_range_of_inj (f := g) hf]
  exact Submodule.finrank_lt h

private lemma finite_biprod_components {Z A B : ModuleCat.{u} R}
    (e : Z ≅ A ⊞ B) [Module.Finite R Z] :
    Module.Finite R A ∧ Module.Finite R B :=
  ⟨Module.Finite.of_surjective _ ((ModuleCat.epi_iff_surjective
    (e.hom ≫ biprod.fst)).mp inferInstance),
    Module.Finite.of_surjective _ ((ModuleCat.epi_iff_surjective
      (e.hom ≫ biprod.snd)).mp inferInstance)⟩

private lemma rank_biprod_component {Z A B : ModuleCat.{u} R} [Module.Finite R Z]
    (s : A ⟶ Z) [Mono s] (t : Z ⟶ B) [Epi t] (h : s ≫ t = 0)
    (hn : ¬ IsZero B) : Module.finrank k A < Module.finrank k Z := by
  apply finite_rank_strict s ((ModuleCat.mono_iff_injective _).mp inferInstance)
  intro hs
  letI : Epi s := (ModuleCat.epi_iff_surjective _).mpr hs
  have ht : t = 0 := (cancel_epi s).mp (h.trans comp_zero.symm)
  exact hn ((IsZero.iff_id_eq_zero B).mpr ((cancel_epi t).mp (by simp [ht])))

private def RightAlmostSplit {W C : ModuleCat.{u} R} (p : W ⟶ C) : Prop :=
  ¬ IsSplitEpi p ∧ ∀ (Z : ModuleCat.{u} R), Module.Finite R Z →
    ∀ t : Z ⟶ C, ¬ IsSplitEpi t → ∃ b : Z ⟶ W, b ≫ p = t

include k

private lemma factor_of_factor_indecomposables {W C : ModuleCat.{u} R} (p : W ⟶ C)
    (h : ∀ (Z : ModuleCat.{u} R), Module.Finite R Z → Indecomposable Z →
      ∀ t : Z ⟶ C, ¬ IsSplitEpi t → ∃ b : Z ⟶ W, b ≫ p = t) :
    ∀ (Z : ModuleCat.{u} R), Module.Finite R Z →
      ∀ t : Z ⟶ C, ¬ IsSplitEpi t → ∃ b : Z ⟶ W, b ≫ p = t := by
  classical
  have haux (d : ℕ) : ∀ (Z : ModuleCat.{u} R), Module.finrank k Z = d →
      Module.Finite R Z → ∀ t : Z ⟶ C, ¬ IsSplitEpi t → ∃ b : Z ⟶ W, b ≫ p = t := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro Z hd hZ t ht
      letI := hZ
      by_cases hz : IsZero Z
      · exact ⟨0, hz.eq_of_src _ _⟩
      by_cases hi : Indecomposable Z
      · exact h Z hZ hi t ht
      have hex : ∃ (A B : ModuleCat.{u} R) (e : Z ≅ A ⊞ B), ¬ IsZero A ∧ ¬ IsZero B := by
        by_contra hh
        apply hi
        refine ⟨hz, fun A B e => ?_⟩
        by_contra! hab
        exact hh ⟨A, B, e, hab⟩
      obtain ⟨A, B, e, hnA, hnB⟩ := hex
      obtain ⟨hA, hB⟩ := finite_biprod_components e
      let a : A ⟶ Z := biprod.inl ≫ e.inv
      let b : B ⟶ Z := biprod.inr ≫ e.inv
      letI : Mono a := inferInstanceAs (Mono (biprod.inl ≫ e.inv))
      letI : Mono b := inferInstanceAs (Mono (biprod.inr ≫ e.inv))
      have haRank : Module.finrank k A < d := by
        rw [← hd]
        exact rank_biprod_component a (e.hom ≫ biprod.snd) (by simp [a, Category.assoc]) hnB
      have hbRank : Module.finrank k B < d := by
        rw [← hd]
        exact rank_biprod_component b (e.hom ≫ biprod.fst) (by simp [b, Category.assoc]) hnA
      have haNS : ¬ IsSplitEpi (a ≫ t) := by
        rintro ⟨⟨r⟩⟩
        exact ht (IsSplitEpi.mk' ⟨r.section_ ≫ a, by simpa only [Category.assoc] using r.id⟩)
      have hbNS : ¬ IsSplitEpi (b ≫ t) := by
        rintro ⟨⟨r⟩⟩
        exact ht (IsSplitEpi.mk' ⟨r.section_ ≫ b, by simpa only [Category.assoc] using r.id⟩)
      obtain ⟨ra, hra⟩ := ih _ haRank A rfl hA (a ≫ t) haNS
      obtain ⟨rb, hrb⟩ := ih _ hbRank B rfl hB (b ≫ t) hbNS
      refine ⟨e.hom ≫ biprod.desc ra rb, ?_⟩
      apply (cancel_epi e.inv).mp
      apply biprod.hom_ext'
      · simpa [Category.assoc, a] using hra
      · simpa [Category.assoc, b] using hrb
  intro Z hZ t ht
  exact haux (Module.finrank k Z) Z rfl hZ t ht

private lemma finite_right_almost_split {C : ModuleCat.{u} R} [Module.Finite R C]
    (hC : Indecomposable C) (hEnd : ∀ b : C ⟶ C, b ≠ 0 → IsIso b)
    {m : ℕ} (D : Fin m → ModuleCat.{u} R)
    (hD : ∀ j, Module.Finite R (D j) ∧ Indecomposable (D j))
    (hcover : ∀ (W : ModuleCat.{u} R), Module.Finite R W → Indecomposable W →
      ∃ j, Nonempty (W ≅ D j)) :
    ∃ (W : ModuleCat.{u} R) (p : W ⟶ C), Module.Finite R W ∧ RightAlmostSplit p := by
  classical
  let J := {j : Fin m // ¬ Nonempty (D j ≅ C)}
  let V (j : J) := D j.val
  let H (j : J) := V j →ₗ[R] C
  letI (j : J) : Module.Finite R (V j) := (hD j.val).1
  letI : Module.Finite k C := finite_over_field C
  letI (j : J) : Module.Finite k (V j) := finite_over_field (V j)
  letI (j : J) : Module.Finite k (H j) :=
    Module.Finite.of_injective (LinearMap.restrictScalarsₗ k R (V j) C k)
      (LinearMap.restrictScalars_injective k)
  let B (j : J) := Fin (Module.finrank k (H j))
  let basis (j : J) : Module.Basis (B j) k (H j) := Module.finBasis k (H j)
  let T (j : J) := B j → V j
  let W := ModuleCat.of R (∀ j : J, T j)
  let q (j : J) : T j →ₗ[R] C := ∑ i : B j, (basis j i).comp (LinearMap.proj i)
  let p : W ⟶ C := ModuleCat.ofHom (∑ j : J, (q j).comp (LinearMap.proj j))
  have hW : Module.Finite R W := inferInstanceAs (Module.Finite R (∀ j : J, B j → V j))
  have hp (w : W) : p.hom w = ∑ j : J, ∑ i : B j, basis j i (w j i) := by
    simp only [p, q, ModuleCat.hom_ofHom, LinearMap.sum_apply, LinearMap.comp_apply]
    rfl
  have hcomponent (j : J) (i : B j) : ¬ IsSplitEpi (ModuleCat.ofHom (basis j i)) := by
    rintro ⟨⟨s⟩⟩
    letI : IsIso s.section_ :=
      iso_of_splitMono_into_indecomposable (hD j.val).2 hC.1 _ _ s.id
    exact j.2 ⟨(asIso s.section_).symm⟩
  refine ⟨W, p, hW, ?_, factor_of_factor_indecomposables (k := k) p ?_⟩
  · rintro ⟨⟨s⟩⟩
    have hz : s.section_ ≫ p = 0 := by
      ext x
      change p.hom (s.section_.hom x) = 0
      rw [hp]
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro i _
      let b : C ⟶ V j := ModuleCat.ofHom
        ((LinearMap.proj i).comp ((LinearMap.proj j).comp s.section_.hom))
      have he := zero_of_factors_nonsplit (hcomponent j i) hEnd b
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x
    exact hC.1 ((IsZero.iff_id_eq_zero C).mpr (s.id.symm.trans hz))
  · intro Z hZ hZI t ht
    obtain ⟨j, ⟨e⟩⟩ := hcover Z hZ hZI
    by_cases he : Nonempty (D j ≅ C)
    · obtain ⟨e'⟩ := he
      let s := e ≪≫ e'
      have hzero : s.inv ≫ t = 0 := zero_of_factors_nonsplit ht hEnd s.inv
      exact ⟨0, by rw [zero_comp, ← s.hom_inv_id_assoc t, hzero, comp_zero]⟩
    · let j' : J := ⟨j, he⟩
      let a : H j' := (e.inv ≫ t).hom
      let b : V j' →ₗ[R] T j' := LinearMap.pi (fun i =>
        (scalarEnd (V j') ((basis j').repr a i)).hom)
      let l : V j' ⟶ W := ModuleCat.ofHom ((LinearMap.single R T j').comp b)
      refine ⟨e.hom ≫ l, ?_⟩
      have hl : l ≫ p = e.inv ≫ t := by
        ext x
        change p.hom (Pi.single j' (b x)) = a x
        rw [hp, Fintype.sum_eq_single j']
        · simp only [Pi.single_eq_same]
          have hb := DFunLike.congr_fun ((basis j').sum_repr a) x
          rw [← hb, LinearMap.sum_apply]
          apply Finset.sum_congr rfl
          intro i _
          change basis j' i (algebraMap k R ((basis j').repr a i) • x) =
            (((basis j').repr a i) • basis j' i) x
          rw [map_smul]
          rfl
        · intro j'' hj
          rw [Pi.single_eq_of_ne hj]
          change (∑ i : B j'', basis j'' i 0) = 0
          simp
      rw [Category.assoc, hl, Iso.hom_inv_id_assoc]

private lemma minimal_right_almost_split {C : ModuleCat.{u} R}
    (h : ∃ (W : ModuleCat.{u} R) (p : W ⟶ C), Module.Finite R W ∧ RightAlmostSplit p) :
    ∃ (W : ModuleCat.{u} R) (p : W ⟶ C), Module.Finite R W ∧ RightAlmostSplit p ∧
      (∀ d : W ⟶ W, d ≫ p = p → IsIso d) := by
  classical
  let P (r : ℕ) := ∃ (W : ModuleCat.{u} R) (p : W ⟶ C), Module.Finite R W ∧
    RightAlmostSplit p ∧ Module.finrank k W = r
  have he : ∃ r, P r := by
    obtain ⟨W, p, hW, hp⟩ := h
    exact ⟨_, W, p, hW, hp, rfl⟩
  obtain ⟨W, p, hW, hp, hr⟩ := Nat.find_spec he
  refine ⟨W, p, hW, hp, fun d hd => ?_⟩
  letI := hW
  haveI := finite_over_field (k := k) W
  have hsurj : Function.Surjective d.hom := by
    by_contra hn
    let V := ModuleCat.of R d.hom.range
    let inc : V ⟶ W := ModuleCat.ofHom d.hom.range.subtype
    let d' : W ⟶ V := ModuleCat.ofHom d.hom.rangeRestrict
    have hcomp : d' ≫ inc = d := by ext; rfl
    let q := inc ≫ p
    have hq : RightAlmostSplit q := by
      constructor
      · rintro ⟨⟨s⟩⟩
        exact hp.1 (IsSplitEpi.mk' ⟨s.section_ ≫ inc, by simpa only [Category.assoc] using s.id⟩)
      · intro Z hZ t ht
        obtain ⟨a, ha⟩ := hp.2 Z hZ t ht
        exact ⟨a ≫ d', by rw [Category.assoc, ← Category.assoc d', hcomp, hd, ha]⟩
    have hr' : Module.finrank k V < Module.finrank k W :=
      finite_rank_strict inc Subtype.val_injective (by
        rintro hsurj
        exact hn (fun x => by
          obtain ⟨y, hy⟩ := hsurj x
          obtain ⟨z, hz⟩ := y.2
          exact ⟨z, hz.trans hy⟩))
    exact (not_lt_of_ge (Nat.find_min' he ⟨V, q, Module.Finite.range _, hq, rfl⟩)) (hr ▸ hr')
  letI : Epi d := (ModuleCat.epi_iff_surjective _).mpr hsurj
  letI : Mono d := (ModuleCat.mono_iff_injective _).mpr
    ((LinearMap.injective_iff_surjective (f := d.hom.restrictScalars k)).mpr hsurj)
  exact isIso_of_mono_of_epi d

end RightAlmostSplit

section SimpleCoordinates

variable {k R : Type u} [Field k] [Ring R] [Algebra k R]
variable {n : ℕ} {E : Fin n → Fin n → Prop} (ρ : PathAlgebra k E →ₐ[k] R)

local instance (W : ModuleCat.{u} R) : Module k W := Module.restrictScalars k R W
local instance (W : ModuleCat.{u} R) : IsScalarTower k R W := IsScalarTower.restrictScalars k R W

private lemma path_height {i j : Fin n} (p : DirectedPath E i j)
    (height : Fin n → ℤ) (hh : ∀ i j, E i j → height i < height j) :
    height i ≤ height j ∧ (i ≠ j → height i < height j) := by
  letI : Quiver (Fin n) := quiverOf E
  induction p with
  | nil => exact ⟨le_rfl, fun h => (h rfl).elim⟩
  | @cons l j p a ih =>
    have h := lt_of_le_of_lt ih.1 (hh l j a.down)
    exact ⟨h.le, fun _ => h⟩

private lemma dynkin_arm_cut (hE : IsDynkinOrientation E) {v w : Fin n} (e : E v w) :
    ∃ P : Fin n → Prop, ¬ P v ∧ P w ∧
      ∀ a b, E a b → (¬ (P a ↔ P b)) → a = v ∧ b = w := by
  classical
  have orient {a b : Fin n} (h : E a b)
      (hab : (a = v ∧ b = w) ∨ (a = w ∧ b = v)) : a = v ∧ b = w := by
    rcases hab with hab | ⟨rfl, rfl⟩
    · exact hab
    · exact (hE.1 _ _ e h).elim
  rcases hE.2 with ⟨_, hA⟩ | ⟨_, hD⟩
  · have hvw := (hA v w).mp (Or.inl e)
    rcases hvw with h | h
    · refine ⟨fun a => v.val < a.val, by omega, by omega, ?_⟩
      intro a b hab hc
      have hd := (hA a b).mp (Or.inl hab)
      apply orient hab
      simp only [Fin.ext_iff]
      omega
    · refine ⟨fun a => a.val < v.val, by omega, by omega, ?_⟩
      intro a b hab hc
      have hd := (hA a b).mp (Or.inl hab)
      apply orient hab
      simp only [Fin.ext_iff]
      omega
  · have hvw : forkAdjacent v w := (hD v w).mp (Or.inl e)
    have hd (a b) (e : E a b) : forkAdjacent a b := (hD a b).mp (Or.inl e)
    rcases hvw with ⟨hv, hw, h⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩
    · let r (a : Fin n) := if a.val = 0 then 2 else a.val
      have hr (a : Fin n) (ha : 1 ≤ a.val) : r a = a.val := if_neg (by omega)
      have cross (a b) (hab : E a b) (hc : ¬ (v.val < r a ↔ v.val < r b))
          (hvw : v.val + 1 = w.val) : a = v ∧ b = w := by
        apply orient hab
        rcases hd a b hab with ⟨ha, hb, h⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [hr a ha, hr b hb] at hc
          simp only [chainAdjacent] at h
          simp only [Fin.ext_iff]
          omega
        · simp [r, ha, hb] at hc
        · simp [r, ha, hb] at hc
      rcases h with h | h
      · exact ⟨fun a => v.val < r a, by dsimp only; rw [hr v hv]; omega,
          by dsimp only; rw [hr w hw]; omega, fun a b hab hc => cross a b hab hc h⟩
      · refine ⟨fun a => r a < v.val, by dsimp only; rw [hr v hv]; omega,
          by dsimp only; rw [hr w hw]; omega, ?_⟩
        intro a b hab hc
        dsimp only at hc
        apply orient hab
        rcases hd a b hab with ⟨ha, hb, hh⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [hr a ha, hr b hb] at hc
          simp only [chainAdjacent] at hh
          simp only [Fin.ext_iff]
          omega
        · simp [r, ha, hb] at hc
        · simp [r, ha, hb] at hc
    · refine ⟨fun a => a.val ≠ 0, by simp [hv], by simp [hw], ?_⟩
      intro a b hab hc
      apply orient hab
      have hh := hd a b hab
      simp only [forkAdjacent, Fin.ext_iff] at hh ⊢
      omega
    · refine ⟨fun a => a.val = 0, by simp [hv], hw, ?_⟩
      intro a b hab hc
      apply orient hab
      have hh := hd a b hab
      simp only [forkAdjacent, Fin.ext_iff] at hh ⊢
      omega

private lemma outgoing_no_path (hE : IsDynkinOrientation E) {v a b : Fin n}
    (ea : E v a) (eb : E v b) (hab : a ≠ b) : IsEmpty (DirectedPath E a b) := by
  obtain ⟨P, hv, ha, hcut⟩ := dynkin_arm_cut hE ea
  have hb : ¬ P b := fun h => hab (hcut _ _ eb (fun h' => hv (h'.mpr h))).2.symm
  letI : Quiver (Fin n) := quiverOf E
  have hp {i j : Fin n} (p : DirectedPath E i j) : P i → P j := by
    induction p with
    | nil => exact id
    | @cons l j p t ih =>
      intro hi
      have hl := ih hi
      by_contra hj
      exact hv ((hcut _ _ t.down (fun he => hj (he.mp hl))).1 ▸ hl)
  exact ⟨fun p => hb (hp p ha)⟩

private lemma rep_idempotent_on_arm {V : QuiverRep k E} (hV : RepIndecomposable V)
    {v w : Fin n} (e : E v w) {P : Fin n → Prop} (hv : ¬ P v) (hw : P w)
    (hcut : ∀ a b, E a b → ¬ (P a ↔ P b) → a = v ∧ b = w)
    (d : ∀ a, V.space a →ₗ[k] V.space a)
    (hnat : ∀ {a b} (t : E a b), P a → P b → ∀ x, d b (V.arrow t x) = V.arrow t (d a x))
    (hkill : ∀ x, d w (V.arrow e x) = 0)
    (hid : ∀ a, P a → ∀ x, d a (d a x) = d a x) (hnz : ∃ y, d w y ≠ 0) :
    ∀ a, ¬ P a → ∀ x : V.space a, x = 0 := by
  classical
  let f : RepHom V V := ⟨fun a => if P a then d a else 0, ?_⟩
  swap
  · intro a b t x
    by_cases ha : P a <;> by_cases hb : P b
    · simpa only [if_pos ha, if_pos hb] using hnat t ha hb x
    · obtain ⟨rfl, rfl⟩ := hcut a b t (fun hh => hb (hh.mp ha))
      exact (hv ha).elim
    · obtain ⟨rfl, rfl⟩ := hcut a b t (fun hh => ha (hh.mpr hb))
      simpa only [if_pos hb, if_neg ha, LinearMap.zero_apply, map_zero] using hkill x
    · simp only [if_neg ha, if_neg hb, LinearMap.zero_apply, map_zero]
  have hf : ∀ a x, f.app a (f.app a x) = f.app a x := by
    intro a x
    by_cases ha : P a
    · simpa only [f, if_pos ha] using hid a ha x
    · simp [f, ha]
  rcases hV.2 f hf with h | h
  · obtain ⟨y, hy⟩ := hnz
    exact (hy (by simpa only [f, if_pos hw] using h w y)).elim
  · intro a ha x
    simpa only [f, if_neg ha, LinearMap.zero_apply, eq_comm] using h a x

private lemma chain_bad_arm {F : Fin n → Fin n → Prop} {V : QuiverRep k E} {W : QuiverRep k F}
    (hV : RepIndecomposable V) (hFin : ∀ i, Module.Finite k (W.space i))
    (hF : ∀ i j, F i j → ¬ F j i) (hA : ∀ i j, (F i j ∨ F j i) ↔ chainAdjacent i j)
    {v w : Fin n} (e : E v w) {P : Fin n → Prop} (hv : ¬ P v) (hw : P w)
    (hcut : ∀ a b, E a b → ¬ (P a ↔ P b) → a = v ∧ b = w)
    (d : ∀ a, W.space a ≃ₗ[k] V.space a)
    (hEdge : ∀ {a b}, E a b → (P a ∧ P b) ∨ (a = v ∧ b = w) → F a b)
    (hArrow : ∀ {a b} (t : E a b) (h : (P a ∧ P b) ∨ (a = v ∧ b = w)) (x : W.space a),
      d b (W.arrow (hEdge t h) x) = V.arrow t (d a x))
    (hn : ¬ Function.Surjective (V.arrow e)) :
    ∀ a, ¬ P a → ∀ x : V.space a, x = 0 := by
  have he := hEdge e (Or.inr ⟨rfl, rfl⟩)
  have hns : ¬ Function.Surjective (W.arrow he) := by
    intro hs
    apply hn
    intro y
    obtain ⟨x, hx⟩ := hs ((d w).symm y)
    refine ⟨d v x, ?_⟩
    rw [← hArrow e (Or.inr ⟨rfl, rfl⟩), hx, LinearEquiv.apply_symm_apply]
  obtain ⟨q, hq, hqv, y, hy⟩ := chain_arrow_split hF hA W hFin he hns
  let g (a : Fin n) := (d a).toLinearMap.comp ((q.app a).comp (d a).symm.toLinearMap)
  have hg (a) (x : V.space a) : g a x = d a (q.app a ((d a).symm x)) := rfl
  apply rep_idempotent_on_arm hV e hv hw hcut g
  · intro a b t ha hb x
    have h : (P a ∧ P b) ∨ (a = v ∧ b = w) := Or.inl ⟨ha, hb⟩
    have hh := hArrow t h ((d a).symm x)
    rw [LinearEquiv.apply_symm_apply] at hh
    rw [hg, hg, ← hh, LinearEquiv.symm_apply_apply, q.natural]
    exact hArrow t h _
  · intro x
    have hh := hArrow e (Or.inr ⟨rfl, rfl⟩) ((d v).symm x)
    rw [LinearEquiv.apply_symm_apply] at hh
    rw [← hh, hg, LinearEquiv.symm_apply_apply, q.natural, hqv, map_zero, map_zero]
  · intro a _ x
    simp only [hg, LinearEquiv.symm_apply_apply, hq]
  · refine ⟨d w y, ?_⟩
    intro he
    apply hy
    apply (d w).injective
    rw [map_zero]
    simpa only [hg, LinearEquiv.symm_apply_apply] using he

private lemma leaf_bad_arm {V : QuiverRep k E} (hV : RepIndecomposable V)
    {v w : Fin n} (e : E v w) (hne : v ≠ w)
    (hAsym : ∀ a b, E a b → ¬ E b a)
    (hleaf : ∀ a b, E a b → a = w ∨ b = w → a = v ∧ b = w)
    (hn : ¬ Function.Surjective (V.arrow e)) :
    ∀ a, a ≠ w → ∀ x : V.space a, x = 0 := by
  classical
  let K := (V.arrow e).range
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective K.subtype K.ker_subtype
  let p : V.space w →ₗ[k] V.space w := LinearMap.id - K.subtype.comp r
  have hp (x : V.space w) : p x = x - (r x : V.space w) := rfl
  have hpr (y : K) : r y.val = y := DFunLike.congr_fun hr y
  have hkill (y : K) : p y.val = 0 := by rw [hp, hpr, sub_self]
  have hid (x : V.space w) : p (p x) = p x := by rw [hp x, map_sub, hkill, sub_zero]; exact hp x
  obtain ⟨y, hy⟩ := not_forall.mp hn
  have hny : p y ≠ 0 := by
    intro h
    rw [hp, sub_eq_zero] at h
    exact hy (h.symm ▸ (r y).property)
  let d (a : Fin n) : V.space a →ₗ[k] V.space a := if h : a = w then h.symm ▸ p else 0
  have hd : d w = p := by simp [d]
  refine rep_idempotent_on_arm hV e (P := fun a => a = w) hne rfl ?_ d ?_ ?_ ?_ ?_
  · intro a b t hab
    apply hleaf a b t
    by_contra hc
    exact hab (iff_of_false (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h)))
  · intro a b t ha hb x
    subst a
    subst b
    exact (hAsym _ _ t t).elim
  · intro x
    rw [hd]
    exact hkill ((V.arrow e).rangeRestrict x)
  · intro a ha x
    subst a
    rw [hd]
    exact hid x
  · exact ⟨y, by rwa [hd]⟩

set_option maxHeartbeats 700000 in
private lemma at_most_one_bad_arrow (hE : IsDynkinOrientation E) (V : QuiverRep k E)
    (hV : RepIndecomposable V) (hFin : ∀ i, Module.Finite k (V.space i))
    {v w t : Fin n} (e : E v w) (f : E v t)
    (he : ¬ Function.Surjective (V.arrow e)) (hf : ¬ Function.Surjective (V.arrow f)) : w = t := by
  classical
  by_contra hn
  have hne : w ≠ t := hn
  have conclude {a : Fin n} (g : E v a) (hg : ¬ Function.Surjective (V.arrow g))
      {P : Fin n → Prop} (hP : P a)
      (hcut : ∀ i j, E i j → ¬ (P i ↔ P j) → i = v ∧ j = a)
      (hv : ¬ P v) (hz : ∀ i, ¬ P i → ∀ x : V.space i, x = 0)
      {b : Fin n} (hb : b ≠ a) (hvb : E v b)
      (hbad : ¬ Function.Surjective (V.arrow hvb)) : False := by
    apply hbad
    intro y
    have hout : ¬ P b := fun hp => hb (hcut _ _ hvb (fun h => hv (h.mpr hp))).2
    exact ⟨0, (map_zero _).trans (hz b hout y).symm⟩
  rcases hE.2 with ⟨_, hA⟩ | ⟨_, hD⟩
  · obtain ⟨P, hv, hw, hcut⟩ := dynkin_arm_cut hE e
    have hz := chain_bad_arm hV (W := V) hFin hE.1 hA e hv hw hcut
      (fun _ => LinearEquiv.refl _ _) (fun g _ => g) (fun _ _ _ => rfl) he
    exact conclude e he hw hcut hv hz hne.symm f hf
  · have hadj (a b) (g : E a b) : forkAdjacent a b := (hD a b).mp (Or.inl g)
    have safe {a b : Fin n} (g : E v a) (hbad : ¬ Function.Surjective (V.arrow g))
        (g' : E v b) (hbad' : ¬ Function.Surjective (V.arrow g')) (hne : b ≠ a)
        (hsafe : a.val = 0 ∨ a.val = 1 ∨ (2 ≤ v.val ∧ v.val + 1 = a.val)) : False := by
      by_cases hleaf' : a.val = 0 ∨ a.val = 1
      · have hv : v.val = 2 := by
          have h := hadj v a g
          simp only [forkAdjacent, chainAdjacent] at h
          omega
        have hleaf (i j) (f : E i j) (h : i = a ∨ j = a) : i = v ∧ j = a := by
          have hij := hadj i j f
          simp only [Fin.ext_iff, forkAdjacent, chainAdjacent] at hij h ⊢
          by_cases hji : i.val = a.val
          · have hi : i = a := Fin.ext hji
            have hj : j = v := Fin.ext (by omega)
            exact (hE.1 _ _ g (by simpa only [hi, hj] using f)).elim
          · omega
        have hvne : v ≠ a := fun h => by
          have hh := congrArg Fin.val h
          omega
        have hz := leaf_bad_arm hV g hvne hE.1 hleaf hbad
        apply hbad'
        intro y
        exact ⟨0, (map_zero _).trans (hz b hne y).symm⟩
      · obtain ⟨hv, ha⟩ := hsafe.resolve_left (fun h => hleaf' (Or.inl h))
          |>.resolve_left (fun h => hleaf' (Or.inr h))
        let P (i : Fin n) := v.val < i.val
        have hcut (i j) (f : E i j) (h : ¬ (P i ↔ P j)) : i = v ∧ j = a := by
          have hij := hadj i j f
          have h' : (i = v ∧ j = a) ∨ (i = a ∧ j = v) := by
            simp only [P] at h
            simp only [Fin.ext_iff, forkAdjacent, chainAdjacent] at hij ⊢
            omega
          rcases h' with h' | ⟨hi, hj⟩
          · exact h'
          · exact (hE.1 _ _ g (by simpa only [hi, hj] using f)).elim
        let F (i j : Fin n) := if i.val = 0 ∨ j.val = 0 then i.val = 0 ∧ j.val = 1 else E i j
        have hF (i j) (f : F i j) : ¬ F j i := by
          by_cases h : i.val = 0 ∨ j.val = 0
          · have h' : j.val = 0 ∨ i.val = 0 := h.symm
            simp only [F, if_pos h, if_pos h'] at f ⊢
            omega
          · have h' : ¬ (j.val = 0 ∨ i.val = 0) := fun hh => h hh.symm
            simpa only [F, if_neg h, if_neg h'] using hE.1 i j (by simpa only [F, if_neg h] using f)
        have hFA (i j) : (F i j ∨ F j i) ↔ chainAdjacent i j := by
          by_cases h : i.val = 0 ∨ j.val = 0
          · have h' : j.val = 0 ∨ i.val = 0 := h.symm
            simp only [F, if_pos h, if_pos h', chainAdjacent]
            omega
          · have h' : ¬ (j.val = 0 ∨ i.val = 0) := fun hh => h hh.symm
            simp only [F, if_neg h, if_neg h']
            rw [hD i j]
            simp only [forkAdjacent, chainAdjacent]
            omega
        let W : QuiverRep k F := ⟨V.space, fun {i j} f => if h : i.val = 0 ∨ j.val = 0 then 0
          else V.arrow (by simpa only [F, if_neg h] using f)⟩
        have hpos {i j : Fin n} (h : (P i ∧ P j) ∨ (i = v ∧ j = a)) :
            ¬ (i.val = 0 ∨ j.val = 0) := by
          rcases h with ⟨hi, hj⟩ | ⟨rfl, rfl⟩
          · simp only [P] at hi hj
            omega
          · omega
        have hEdge {i j} (f : E i j) (h : (P i ∧ P j) ∨ (i = v ∧ j = a)) : F i j := by
          simpa only [F, if_neg (hpos h)] using f
        have hv' : ¬ P v := by simp [P]
        have ha' : P a := by simp only [P]; omega
        have hz := chain_bad_arm hV (W := W) hFin hF hFA g hv' ha' hcut
          (fun _ => LinearEquiv.refl _ _) hEdge (fun {_ _} f h x => by
            simp only [W, dif_neg (hpos h), LinearEquiv.refl_apply]) hbad
        exact conclude g hbad ha' hcut hv' hz hne g' hbad'
    have hw := hadj v w e
    have ht := hadj v t f
    have hne' : w.val ≠ t.val := fun he => hne (Fin.ext he)
    simp only [forkAdjacent, chainAdjacent] at hw ht
    by_cases hs : w.val = 0 ∨ w.val = 1 ∨ (2 ≤ v.val ∧ v.val + 1 = w.val)
    · exact safe e he f hf hne.symm hs
    · apply safe f hf e he hne
      omega


private lemma target_acts_on_path (C : ModuleCat.{u} R) {i j : Fin n}
    (p : DirectedPath E i j) (x : C) :
    (vertexProj ρ C j (act ρ C (pathBasis p) x) : C) = act ρ C (pathBasis p) x := by
  letI : Quiver (Fin n) := quiverOf E
  change act ρ C (vertexUnit j) (act ρ C (pathBasis p) x) = _
  rw [← Module.End.mul_apply, ← map_mul, pathUnit_mul, Quiver.Path.comp_nil]

private lemma simple_at_vertex (hρ : Function.Surjective ρ) (hE : IsDynkinOrientation E)
    (C : ModuleCat.{u} R) [Simple C] (hC : ¬ IsZero C) :
    ∃ v : Fin n, SinkSimple (moduleRep ρ C) v := by
  classical
  obtain ⟨height, hh⟩ := dynkinHeight hE
  let T := Finset.univ.filter (fun i => ∃ x : vertexSpace ρ C i, x ≠ 0)
  have hT : T.Nonempty := by
    by_contra hn
    apply hC
    apply ModuleCat.isZero_iff_subsingleton.mpr
    have hzero (x : C) : x = 0 := by
      rw [← vertices_resolve ρ C x]
      apply Finset.sum_eq_zero
      intro i _
      by_contra h
      exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, vertexProj ρ C i x,
        fun he => h (congrArg Subtype.val he)⟩⟩
    exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image T height hT
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hv).2
  have hx' : (x : C) ≠ 0 := fun he => hx (Subtype.ext he)
  let line := (LinearMap.toSpanSingleton k C (x : C)).range
  let evaluate : PathAlgebra k E →ₗ[k] C :=
    { toFun := fun a => act ρ C a x
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by
        exact DFunLike.congr_fun ((act ρ C).toLinearMap.map_smul c a) (x : C) }
  have hpaths (i j : Fin n) (p : DirectedPath E i j) : evaluate (pathBasis p) ∈ line := by
    by_cases hi : i = v
    · subst i
      by_cases hj : j = v
      · subst j
        have hp : pathBasis (k := k) p = vertexUnit v := rfl
        rw [hp]
        exact ⟨1, by
          change (1 : k) • (x : C) = (vertexProj ρ C v x : C)
          rw [one_smul, vertexProj_same]⟩
      · have hlt := (path_height p height hh).2 (Ne.symm hj)
        have hz : vertexProj ρ C j (evaluate (pathBasis p)) = 0 := by
          by_contra hn
          exact (not_lt_of_ge (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, _, hn⟩))) hlt
        have he : evaluate (pathBasis p) = 0 :=
          (target_acts_on_path ρ C p x).symm.trans (congrArg Subtype.val hz)
        rw [he]
        exact line.zero_mem
    · have hz : evaluate (pathBasis p) = 0 := by
        change act ρ C (pathBasis p) (x : C) = 0
        rw [← act_vertex_resolve ρ C p (x : C), vertexProj_other ρ C (Ne.symm hi), Submodule.coe_zero,
          map_zero]
      rw [hz]
      exact line.zero_mem
  have hAct (a : PathAlgebra k E) : evaluate a ∈ line := by
    have hspan : (⊤ : Submodule k (PathAlgebra k E)) ≤ line.comap evaluate := by
      rw [← pathUnits_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, j, p, rfl⟩
      exact hpaths i j p
    exact hspan Submodule.mem_top
  let U : Submodule R C :=
    { carrier := line
      zero_mem' := line.zero_mem
      add_mem' := line.add_mem
      smul_mem' := by
        intro r y hy
        obtain ⟨c, hc⟩ := hy
        change c • (x : C) = y at hc
        obtain ⟨a, rfl⟩ := hρ r
        change ρ a • y ∈ line
        rw [← hc]
        change (act ρ C a) (c • (x : C)) ∈ line
        rw [map_smul]
        exact line.smul_mem c (hAct a) }
  let inc : ModuleCat.of R U ⟶ C := ModuleCat.ofHom U.subtype
  letI : Mono inc := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  have hin : inc ≠ 0 := by
    intro he
    have hz := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he)
      (⟨(x : C), ⟨1, one_smul k _⟩⟩ : U)
    exact hx' hz
  letI : IsIso inc := isIso_of_mono_of_nonzero hin
  have hxspan (y : C) : ∃ c : k, c • (x : C) = y := by
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective inc).mp inferInstance y
    exact z.property
  refine ⟨v, ?_, ?_⟩
  · intro i hi y
    obtain ⟨c, hc⟩ := hxspan y
    have hy := congrArg (vertexProj ρ C i) hc
    rw [map_smul, vertexProj_other ρ C (Ne.symm hi), smul_zero, vertexProj_same] at hy
    exact hy.symm
  · let p := LinearMap.toSpanSingleton k (vertexSpace ρ C v) x
    have hsurj : Function.Surjective p := by
      intro y
      obtain ⟨c, hc⟩ := hxspan y
      exact ⟨c, Subtype.ext hc⟩
    have hinj : Function.Injective p := by
      intro a b he
      have hh' : (a - b) • x = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr he
      exact sub_eq_zero.mp ((smul_eq_zero.mp hh').resolve_right hx)
    exact ⟨(LinearEquiv.ofBijective p ⟨hinj, hsurj⟩).symm⟩

private abbrev outgoingMap (Y : ModuleCat.{u} R) (v : Fin n) :
    vertexSpace ρ Y v →ₗ[k] (∀ w : {w : Fin n // E v w}, vertexSpace ρ Y w.val) :=
  LinearMap.pi fun w => (moduleRep ρ Y).arrow w.property

private lemma simple_map_kills_outgoing_kernel (hρ : Function.Surjective ρ)
    (hAsym : ∀ i j, E i j → ¬ E j i) {C Y : ModuleCat.{u} R} [Simple C]
    {v : Fin n} (hC : SinkSimple (moduleRep ρ C) v) (q : Y ⟶ C) (hq : ¬ IsSplitEpi q)
    (x : vertexSpace ρ Y v) (hx : outgoingMap ρ Y v x = 0) :
    (restrictHom (ρ := ρ) q).app v x = 0 := by
  classical
  obtain ⟨e⟩ := hC.2
  by_contra hn
  let t : (moduleRep ρ C).space v →ₗ[k] (moduleRep ρ Y).space v :=
    (LinearMap.toSpanSingleton k _ x).comp e.toLinearMap
  let s : RepHom (moduleRep ρ C) (moduleRep ρ Y) :=
    ⟨fun i => if h : i = v then h.symm ▸ t else 0, fun {i j} h z => by
      by_cases hi : i = v
      · subst i
        have hj : j ≠ v := by
          rintro rfl
          exact hAsym _ _ h h
        have haz : (moduleRep ρ Y).arrow h x = 0 := congrFun hx ⟨j, h⟩
        simp only [dif_neg hj, dif_pos rfl, LinearMap.zero_apply]
        change 0 = (moduleRep ρ Y).arrow h (e z • x)
        rw [map_smul, haz, smul_zero]
      · rw [hC.1 i hi z]
        simp only [dif_neg hi, map_zero, LinearMap.zero_apply]⟩
  let a := glueHom hρ s
  have hab : a ≫ q ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (e.symm 1).val
    change q.hom (glueLinear s (e.symm 1).val) = 0 at h0
    rw [glueLinear_component s v (e.symm 1)] at h0
    have hs : s.app v (e.symm 1) = x := by simp [s, t]
    rw [hs, ← restrictHom_val (ρ := ρ) q v x] at h0
    exact hn (Subtype.ext h0)
  letI : Mono (a ≫ q) := mono_of_nonzero_from_simple hab
  letI : IsIso (a ≫ q) := isIso_of_mono_of_nonzero hab
  apply hq
  exact IsSplitEpi.mk' ⟨inv (a ≫ q) ≫ a, by rw [Category.assoc, IsIso.inv_hom_id]⟩

private lemma simple_map_factors_outgoing (hρ : Function.Surjective ρ)
    (hAsym : ∀ i j, E i j → ¬ E j i) {C Y : ModuleCat.{u} R} [Simple C]
    {v : Fin n} (hC : SinkSimple (moduleRep ρ C) v) (q : Y ⟶ C) (hq : ¬ IsSplitEpi q)
    (e : vertexSpace ρ C v ≃ₗ[k] k) :
    ∃ φ : (∀ w : {w : Fin n // E v w}, vertexSpace ρ Y w.val) →ₗ[k] k,
      ∀ x, φ (outgoingMap ρ Y v x) = e ((restrictHom (ρ := ρ) q).app v x) := by
  let B := outgoingMap ρ Y v
  let f := e.toLinearMap.comp ((restrictHom (ρ := ρ) q).app v)
  have hk : B.ker ≤ f.ker := by
    intro x hx
    change e ((restrictHom (ρ := ρ) q).app v x) = 0
    rw [simple_map_kills_outgoing_kernel ρ hρ hAsym hC q hq x hx, map_zero]
  let g := (B.ker.liftQ f hk).comp B.quotKerEquivRange.symm.toLinearMap
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective B.range.subtype
    B.range.ker_subtype
  refine ⟨g.comp r, fun x => ?_⟩
  change g (r (B.range.subtype (B.rangeRestrict x))) = f x
  have hr' : r (B.range.subtype (B.rangeRestrict x)) = B.rangeRestrict x :=
    DFunLike.congr_fun hr (B.rangeRestrict x)
  rw [hr']
  change (B.ker.liftQ f hk) (B.quotKerEquivRange.symm (B.rangeRestrict x)) = f x
  have he : B.quotKerEquivRange.symm (B.rangeRestrict x) = B.ker.mkQ x := by
    apply B.quotKerEquivRange.injective
    exact B.quotKerEquivRange.apply_symm_apply _
  rw [he]
  rfl

private lemma simple_quotient_not_through_arrow
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    {v w : Fin n} (e : E v w) (hw : w ≠ v) (hC : SinkSimple (moduleRep ρ S.X₃) v)
    (honto : Function.Surjective ((moduleRep ρ S.X₁).arrow e))
    (η : vertexSpace ρ S.X₃ v ≃ₗ[k] k)
    (φ : vertexSpace ρ S.X₂ w →ₗ[k] k) :
    ¬ ∀ x : vertexSpace ρ S.X₂ v,
      φ ((moduleRep ρ S.X₂).arrow e x) = η ((restrictHom (ρ := ρ) S.g).app v x) := by
  intro hφ
  let f := restrictHom (ρ := ρ) S.f
  let g := restrictHom (ρ := ρ) S.g
  have hSzero (z : S.X₁) : S.g.hom (S.f.hom z) = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom S.zero) z
  have hgzero (z : vertexSpace ρ S.X₁ v) : g.app v (f.app v z) = 0 := by
    apply Subtype.ext
    change ((restrictHom (ρ := ρ) S.g).app v ((restrictHom (ρ := ρ) S.f).app v z) : S.X₃) = 0
    rw [restrictHom_val, restrictHom_val]
    exact hSzero z
  have hwonto (y : vertexSpace ρ S.X₂ w) : ∃ z : vertexSpace ρ S.X₁ w, f.app w z = y := by
    have hg : S.g.hom y = 0 := (restrictHom_val (ρ := ρ) S.g w y).symm.trans
      (congrArg Subtype.val (hC.1 w hw (g.app w y)))
    have hy : (y : S.X₂) ∈ S.g.hom.ker := hg
    rw [← S.moduleCat_exact_iff_range_eq_ker.mp hS.exact] at hy
    obtain ⟨z, hz⟩ := hy
    refine ⟨vertexProj ρ S.X₁ w z, ?_⟩
    apply Subtype.ext
    change ((restrictHom (ρ := ρ) S.f).app w (vertexProj ρ S.X₁ w z) : S.X₂) = y.val
    rw [restrictHom_val]
    change S.f.hom (ρ (vertexUnit w) • z) = y.val
    rw [map_smul, hz]
    exact congrArg Subtype.val (vertexProj_same ρ S.X₂ w y)
  have hv (x : vertexSpace ρ S.X₂ v) : g.app v x = 0 := by
    obtain ⟨z, hz⟩ := hwonto ((moduleRep ρ S.X₂).arrow e x)
    obtain ⟨t, ht⟩ := honto z
    have hfx : (moduleRep ρ S.X₂).arrow e (f.app v t) = (moduleRep ρ S.X₂).arrow e x :=
      (f.natural e t).symm.trans (by rw [ht, hz])
    have hh := hφ (f.app v t)
    rw [hfx, hφ, hgzero, map_zero] at hh
    exact η.injective (hh.trans (map_zero η).symm)
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g (η.symm 1).val
  have h := congrArg (vertexProj ρ S.X₃ v) hx
  have hp : g.app v (vertexProj ρ S.X₂ v x) = vertexProj ρ S.X₃ v (S.g.hom x) := by
    apply Subtype.ext
    change ((restrictHom (ρ := ρ) S.g).app v (vertexProj ρ S.X₂ v x) : S.X₃) = _
    rw [restrictHom_val]
    exact S.g.hom.map_smul (ρ (vertexUnit v)) x
  change vertexProj ρ S.X₃ v (S.g.hom x) = _ at h
  rw [← hp, hv, vertexProj_same] at h
  have hh := congrArg η h
  rw [map_zero, LinearEquiv.apply_symm_apply] at hh
  exact zero_ne_one hh

private noncomputable abbrev regularRestricted :=
  (ModuleCat.restrictScalars.{u} (algebraMap k R)).obj (ModuleCat.of R R)

private noncomputable abbrev dualRegular :=
  (ModuleCat.coextendScalars.{u, u, u} (algebraMap k R)).obj (ModuleCat.of k k)

private noncomputable abbrev dualRegularEquiv :
    dualRegular (k := k) (R := R) ≃ₗ[R] (regularRestricted (k := k) (R := R) →ₗ[k] k) :=
  ModuleCat.CoextendScalars.equiv (algebraMap k R) (ModuleCat.of k k)

private noncomputable def dualLeftMul (a : R) : dualRegular (k := k) (R := R) ⟶ dualRegular (k := k) (R := R) := by
  let e := dualRegularEquiv (k := k) (R := R)
  let m : regularRestricted (k := k) (R := R) →ₗ[k] regularRestricted (k := k) (R := R) :=
    { toFun := fun r => a * (show R from r)
      map_add' := fun r s => mul_add a (show R from r) (show R from s)
      map_smul' := fun c r => by
        change a * (algebraMap k R c * (show R from r)) = algebraMap k R c * (a * (show R from r))
        rw [← mul_assoc, ← Algebra.commutes c a, mul_assoc] }
  exact ModuleCat.ofHom (X := dualRegular (k := k) (R := R))
    (Y := dualRegular (k := k) (R := R))
    { toFun := fun z => e.symm ((e z).comp m)
      map_add' := fun z w => e.injective (by
        change e (e.symm ((e (z + w)).comp m)) = e (e.symm ((e z).comp m) + e.symm ((e w).comp m))
        rw [e.apply_symm_apply, e.map_add (e.symm ((e z).comp m)) (e.symm ((e w).comp m)),
          e.apply_symm_apply, e.apply_symm_apply, e.map_add z w] <;> rfl)
      map_smul' := fun r z => e.injective (by
        ext s
        change e z ((a * (show R from s)) * r) = e z (a * ((show R from s) * r))
        rw [mul_assoc]) }

private lemma dualLeftMul_eval (a : R) (z : dualRegular (k := k) (R := R)) (r : R) :
    dualRegularEquiv (k := k) ((dualLeftMul (k := k) a).hom z) r =
      dualRegularEquiv (k := k) z (a * r) := by
  unfold dualLeftMul
  change (dualRegularEquiv (k := k) (R := R))
      ((dualRegularEquiv (k := k) (R := R)).symm _) r = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private lemma dualLeftMul_comp (a b : R) :
    dualLeftMul (k := k) a ≫ dualLeftMul (k := k) b = dualLeftMul (k := k) (a * b) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply (dualRegularEquiv (k := k) (R := R)).injective
  apply LinearMap.ext
  intro r
  change dualRegularEquiv (k := k) ((dualLeftMul (k := k) b).hom
    ((dualLeftMul (k := k) a).hom z)) r = _
  calc
    _ = dualRegularEquiv (k := k) ((dualLeftMul (k := k) a).hom z) (b * (show R from r)) :=
      dualLeftMul_eval b _ (show R from r)
    _ = dualRegularEquiv (k := k) z (a * (b * (show R from r))) := dualLeftMul_eval a _ _
    _ = dualRegularEquiv (k := k) z (a * b * (show R from r)) := by rw [mul_assoc]
    _ = _ := (dualLeftMul_eval (a * b) z (show R from r)).symm

private noncomputable abbrev dualAtVertex (v : Fin n) :=
  ModuleCat.of R (dualLeftMul (k := k) (ρ (vertexUnit v))).hom.range

private noncomputable def dualAtVertexIncl (v : Fin n) :
    dualAtVertex ρ v ⟶ dualRegular (k := k) (R := R) :=
  ModuleCat.ofHom (dualLeftMul (k := k) (ρ (vertexUnit v))).hom.range.subtype

private noncomputable def dualAtVertexProj (v : Fin n) :
    dualRegular (k := k) (R := R) ⟶ dualAtVertex ρ v :=
  ModuleCat.ofHom (dualLeftMul (k := k) (ρ (vertexUnit v))).hom.rangeRestrict

private lemma dualAtVertexIncl_proj (v : Fin n) :
    dualAtVertexIncl ρ v ≫ dualAtVertexProj ρ v = 𝟙 _ := by
  have h : ρ (vertexUnit v) * ρ (vertexUnit v) = ρ (vertexUnit v) := by
    rw [← map_mul, pathUnit_mul]
    rfl
  have h' := (dualLeftMul_comp (k := k) (ρ (vertexUnit v)) (ρ (vertexUnit v))).trans
    (congrArg (dualLeftMul (k := k)) h)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨y, hy⟩ := z.property
  apply Subtype.ext
  change (dualLeftMul (k := k) (ρ (vertexUnit v))).hom z.val = z.val
  rw [← hy]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h') y

private noncomputable def liftToDual {Y : ModuleCat.{u} R} (φ : Y →ₗ[k] k) :
    Y ⟶ dualRegular (k := k) (R := R) :=
  ModuleCat.RestrictionCoextensionAdj.HomEquiv.fromRestriction (algebraMap k R)
    (ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{u} (algebraMap k R)).obj Y)
      (Y := ModuleCat.of k k) φ)

private lemma liftToDual_eval {Y : ModuleCat.{u} R} (φ : Y →ₗ[k] k) (y : Y) (r : R) :
    dualRegularEquiv (k := k) ((liftToDual φ).hom y) r = φ (r • y) := rfl

private lemma liftToDual_precomp {Y : ModuleCat.{u} R} (φ : Y →ₗ[k] k) (a : R) :
    liftToDual φ ≫ dualLeftMul (k := k) a =
      liftToDual (φ.comp (Algebra.lsmul k k Y a)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply (dualRegularEquiv (k := k) (R := R)).injective
  apply LinearMap.ext
  intro r
  change dualRegularEquiv (k := k) ((dualLeftMul (k := k) a).hom ((liftToDual φ).hom z)) r = _
  calc
    _ = dualRegularEquiv (k := k) ((liftToDual φ).hom z) (a * (show R from r)) :=
      dualLeftMul_eval a _ (show R from r)
    _ = φ ((a * (show R from r)) • z) := liftToDual_eval φ z _
    _ = φ (a • ((show R from r) • z)) := congrArg φ (mul_smul a (show R from r) z)
    _ = _ := (liftToDual_eval (φ.comp (Algebra.lsmul k k Y a)) z (show R from r)).symm

private lemma dual_hom_ext_at_one {Y : ModuleCat.{u} R}
    {a b : Y ⟶ dualRegular (k := k) (R := R)}
    (h : ∀ y : Y, dualRegularEquiv (k := k) (a.hom y) (1 : R) =
      dualRegularEquiv (k := k) (b.hom y) (1 : R)) : a = b := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  apply (dualRegularEquiv (k := k) (R := R)).injective
  apply LinearMap.ext
  intro r
  have he := h ((show R from r) • y)
  rw [a.hom.map_smul, b.hom.map_smul] at he
  change dualRegularEquiv (k := k) (a.hom y) (1 * (show R from r)) =
    dualRegularEquiv (k := k) (b.hom y) (1 * (show R from r)) at he
  exact (congrArg (dualRegularEquiv (k := k) (a.hom y)) (one_mul (show R from r))).symm.trans
    (he.trans (congrArg (dualRegularEquiv (k := k) (b.hom y)) (one_mul (show R from r))))

private abbrev Outgoing (v : Fin n) := {w : Fin n // E v w}

noncomputable local instance outgoingFintype (v : Fin n) : Fintype (Outgoing (E := E) v) :=
  Fintype.ofFinite _

private noncomputable abbrev armDuals (v : Fin n) :=
  ModuleCat.of R (∀ w : Outgoing (E := E) v, dualAtVertex ρ w.val)

private noncomputable def armEval {v : Fin n} (w : Outgoing (E := E) v) :
    armDuals ρ v ⟶ dualRegular (k := k) (R := R) :=
  ModuleCat.ofHom (LinearMap.proj w) ≫ dualAtVertexIncl ρ w.val

private lemma dual_eval_smul (z : dualRegular (k := k) (R := R)) (r t : R) :
    dualRegularEquiv (k := k) (r • z) t = dualRegularEquiv (k := k) z (t * r) := rfl

private lemma dualAtVertex_eval {w : Fin n} (z : dualAtVertex ρ w) (r : R) :
    dualRegularEquiv (k := k) ((dualAtVertexIncl ρ w).hom z) r =
      dualRegularEquiv (k := k) ((dualAtVertexIncl ρ w).hom z) (ρ (vertexUnit w) * r) := by
  have h : dualAtVertexIncl ρ w ≫ dualLeftMul (k := k) (ρ (vertexUnit w)) =
      dualAtVertexIncl ρ w := by
    change dualAtVertexIncl ρ w ≫ (dualAtVertexProj ρ w ≫ dualAtVertexIncl ρ w) = _
    rw [← Category.assoc, dualAtVertexIncl_proj, Category.id_comp]
  rw [← dualLeftMul_eval]
  exact congrArg (fun z => dualRegularEquiv (k := k) z r)
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z).symm

private noncomputable def dualEvalOne : dualRegular (k := k) (R := R) →ₗ[k] k where
  toFun z := dualRegularEquiv (k := k) z (1 : R)
  map_add' x y := by rw [map_add]; rfl
  map_smul' c z := by
    change dualRegularEquiv (k := k) (algebraMap k R c • z) (1 : R) =
      c • dualRegularEquiv (k := k) z (1 : R)
    rw [dual_eval_smul, one_mul]
    have h := (dualRegularEquiv (k := k) z).map_smul c
      (show regularRestricted (k := k) (R := R) from (1 : R))
    change dualRegularEquiv (k := k) z (algebraMap k R c * 1) = _ at h
    exact (congrArg (fun r : R => dualRegularEquiv (k := k) z r)
      (mul_one (algebraMap k R c))).symm.trans h

private noncomputable def armCoord {Y : ModuleCat.{u} R} {v : Fin n}
    (a : Y ⟶ armDuals ρ v) (w : Outgoing (E := E) v) : vertexSpace ρ Y w.val →ₗ[k] k :=
  (dualEvalOne.comp ((a ≫ armEval ρ w).hom.restrictScalars k)).comp (vertexSpace ρ Y w.val).subtype

private lemma armCoord_proj {Y : ModuleCat.{u} R} {v : Fin n}
    (a : Y ⟶ armDuals ρ v) (w : Outgoing (E := E) v) (y : Y) :
    armCoord ρ a w (vertexProj ρ Y w.val y) =
      dualRegularEquiv (k := k) ((a ≫ armEval ρ w).hom y) (1 : R) := by
  let b := a ≫ armEval ρ w
  change dualRegularEquiv (k := k) (b.hom (ρ (vertexUnit w.val) • y)) (1 : R) = _
  rw [map_smul, dual_eval_smul, one_mul]
  have h := dualAtVertex_eval ρ (a.hom y w) 1
  rw [mul_one] at h
  exact h.symm

private lemma armCoord_comp {X Y : ModuleCat.{u} R} {v : Fin n}
    (d : X ⟶ Y) (a : Y ⟶ armDuals ρ v) (w : Outgoing (E := E) v)
    (x : vertexSpace ρ X w.val) :
    armCoord ρ (d ≫ a) w x = armCoord ρ a w ((restrictHom (ρ := ρ) d).app w.val x) := by
  change dualRegularEquiv (k := k) ((a ≫ armEval ρ w).hom (d.hom x)) (1 : R) =
    dualRegularEquiv (k := k) ((a ≫ armEval ρ w).hom
      ((restrictHom (ρ := ρ) d).app w.val x : Y)) (1 : R)
  rw [restrictHom_val]

private lemma armCoord_ext {Y : ModuleCat.{u} R} {v : Fin n} {a b : Y ⟶ armDuals ρ v}
    (h : ∀ w x, armCoord ρ a w x = armCoord ρ b w x) : a = b := by
  have hw (w : Outgoing (E := E) v) : a ≫ armEval ρ w = b ≫ armEval ρ w := by
    apply dual_hom_ext_at_one
    intro y
    rw [← armCoord_proj, ← armCoord_proj]
    exact h w _
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  funext w
  apply Subtype.ext
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (hw w)) y

private noncomputable def armSum (v : Fin n) :
    armDuals ρ v ⟶ dualRegular (k := k) (R := R) := by
  classical
  exact ∑ w : Outgoing (E := E) v, armEval ρ w ≫ dualLeftMul (k := k) (ρ (arrowUnit w.property))

private lemma armSum_eval {Y : ModuleCat.{u} R} {v : Fin n}
    (a : Y ⟶ armDuals ρ v) (y : Y) :
    dualRegularEquiv (k := k) ((a ≫ armSum ρ v).hom y) (1 : R) =
      ∑ w : Outgoing (E := E) v, armCoord ρ a w
        ((moduleRep ρ Y).arrow w.property (vertexProj ρ Y v y)) := by
  classical
  unfold armSum
  rw [Preadditive.comp_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  change dualEvalOne (k := k) (∑ w : Outgoing (E := E) v, (a ≫ armEval ρ w ≫
    dualLeftMul (k := k) (ρ (arrowUnit w.property))).hom y) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Category.assoc]
  let b := a ≫ armEval ρ w
  change dualRegularEquiv (k := k)
    ((dualLeftMul (k := k) (ρ (arrowUnit w.property))).hom (b.hom y)) (1 : R) = _
  rw [dualLeftMul_eval, mul_one, ← one_mul (ρ (arrowUnit w.property)), ← dual_eval_smul, ← b.hom.map_smul]
  rw [← armCoord_proj]
  congr 1
  apply Subtype.ext
  rw [moduleRep_arrow_val]
  exact (target_acts_on_path ρ Y
    (@Quiver.Hom.toPath _ (quiverOf E) v w.val ⟨w.property⟩) y).trans
      (act_vertex_resolve ρ Y
        (@Quiver.Hom.toPath _ (quiverOf E) v w.val ⟨w.property⟩) y).symm

private noncomputable def liftToArms {Y : ModuleCat.{u} R} {v : Fin n}
    (φ : ∀ w : Outgoing (E := E) v, vertexSpace ρ Y w.val →ₗ[k] k) : Y ⟶ armDuals ρ v :=
  ModuleCat.ofHom (LinearMap.pi fun w => ((liftToDual ((φ w).comp (vertexProj ρ Y w.val))) ≫
    dualAtVertexProj ρ w.val).hom)

private lemma liftToArms_coord {Y : ModuleCat.{u} R} {v : Fin n}
    (φ : ∀ w : Outgoing (E := E) v, vertexSpace ρ Y w.val →ₗ[k] k)
    (w : Outgoing (E := E) v) (x : vertexSpace ρ Y w.val) :
    armCoord ρ (liftToArms ρ φ) w x = φ w x := by
  change dualRegularEquiv (k := k) ((dualLeftMul (k := k) (ρ (vertexUnit w.val))).hom
    ((liftToDual ((φ w).comp (vertexProj ρ Y w.val))).hom x)) (1 : R) = _
  rw [dualLeftMul_eval, mul_one, liftToDual_eval]
  change φ w (vertexProj ρ Y w.val (vertexProj ρ Y w.val x)) = _
  rw [vertexProj_same, vertexProj_same]

private noncomputable def simpleDualIncl {C : ModuleCat.{u} R} {v : Fin n}
    (η : vertexSpace ρ C v ≃ₗ[k] k) : C ⟶ dualRegular (k := k) (R := R) :=
  liftToDual (η.toLinearMap.comp (vertexProj ρ C v))

private lemma simpleDualIncl_eval {C Y : ModuleCat.{u} R} {v : Fin n}
    (η : vertexSpace ρ C v ≃ₗ[k] k) (q : Y ⟶ C) (y : Y) :
    dualRegularEquiv (k := k) ((q ≫ simpleDualIncl ρ η).hom y) (1 : R) =
      η ((restrictHom (ρ := ρ) q).app v (vertexProj ρ Y v y)) := by
  change dualRegularEquiv (k := k) ((simpleDualIncl ρ η).hom (q.hom y)) (1 : R) = _
  rw [simpleDualIncl, liftToDual_eval, one_smul]
  change η (vertexProj ρ C v (q.hom y)) = η (vertexProj ρ C v (q.hom (vertexProj ρ Y v y)))
  congr 1
  apply Subtype.ext
  change ρ (vertexUnit v) • q.hom y = ρ (vertexUnit v) • q.hom (ρ (vertexUnit v) • y)
  rw [q.hom.map_smul, smul_smul, ← map_mul, pathUnit_mul]
  rfl

private lemma simpleDualIncl_nonzero {C : ModuleCat.{u} R} {v : Fin n}
    (η : vertexSpace ρ C v ≃ₗ[k] k) : simpleDualIncl ρ η ≠ 0 := by
  intro h
  have h' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) (η.symm 1).val
  change (simpleDualIncl ρ η).hom (η.symm 1).val = 0 at h'
  have he := congrArg (fun z => dualRegularEquiv (k := k) z (1 : R)) h'
  have hz : dualRegularEquiv (k := k) (0 : dualRegular (k := k) (R := R)) (1 : R) = 0 := by
    exact LinearMap.congr_fun (map_zero (dualRegularEquiv (k := k) (R := R))) (1 : R)
  rw [simpleDualIncl, liftToDual_eval, one_smul, hz] at he
  change η (vertexProj ρ C v (η.symm 1).val) = 0 at he
  rw [vertexProj_same, LinearEquiv.apply_symm_apply] at he
  exact one_ne_zero he

private lemma nonsplit_lifts_to_arms (hρ : Function.Surjective ρ)
    (hE : IsDynkinOrientation E) {C Y : ModuleCat.{u} R} [Simple C] {v : Fin n}
    (hC : SinkSimple (moduleRep ρ C) v) (η : vertexSpace ρ C v ≃ₗ[k] k)
    (q : Y ⟶ C) (hq : ¬ IsSplitEpi q) :
    ∃ a : Y ⟶ armDuals ρ v, a ≫ armSum ρ v = q ≫ simpleDualIncl ρ η := by
  classical
  obtain ⟨φ, hφ⟩ := simple_map_factors_outgoing ρ hρ hE.1 hC q hq η
  let ψ (w : Outgoing (E := E) v) := φ.comp (LinearMap.single k (fun t : Outgoing (E := E) v => vertexSpace ρ Y t.val) w)
  refine ⟨liftToArms ρ ψ, dual_hom_ext_at_one (fun y => ?_)⟩
  rw [armSum_eval, simpleDualIncl_eval]
  simp_rw [liftToArms_coord]
  rw [← hφ]
  let x := outgoingMap ρ Y v (vertexProj ρ Y v y)
  change ∑ w, φ (Pi.single w (x w)) = φ x
  rw [← map_sum, LinearMap.sum_single_apply]

private lemma finite_armDuals [Module.Finite k R] (v : Fin n) : Module.Finite R (armDuals ρ v) := by
  classical
  let D := regularRestricted (k := k) (R := R)
  let m : R →ₗ[k] D :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => Algebra.smul_def r x }
  have : Module.Finite k D := Module.Finite.of_surjective m (fun x => ⟨x, rfl⟩)
  let G := dualRegular (k := k) (R := R)
  let eR := dualRegularEquiv (k := k) (R := R)
  let e : G ≃ₗ[k] (D →ₗ[k] k) :=
    { eR.toAddEquiv with
      map_smul' := fun r z => by
        apply LinearMap.ext
        intro s
        change eR z ((show R from s) * algebraMap k R r) = r • eR z s
        rw [← Algebra.commutes r (show R from s)]
        exact (eR z).map_smul r s }
  have hG : Module.Finite k G := Module.Finite.equiv e.symm
  haveI : Module.Finite R G := Module.Finite.of_restrictScalars_finite k R G
  haveI (w : Outgoing (E := E) v) : Module.Finite R (dualAtVertex ρ w.val) :=
    Module.Finite.of_surjective (dualAtVertexProj ρ w.val).hom (by
      rintro ⟨g, x, hx⟩
      exact ⟨x, Subtype.ext hx⟩)
  change Module.Finite R (∀ w : Outgoing (E := E) v, dualAtVertex ρ w.val)
  infer_instance

private lemma mono_to_arms [Module.Finite k R] [IsNoetherianRing R]
    (hρ : Function.Surjective ρ) (hE : IsDynkinOrientation E)
    {C M : ModuleCat.{u} R} [Simple C] {v : Fin n}
    (hC : SinkSimple (moduleRep ρ C) v) (η : vertexSpace ρ C v ≃ₗ[k] k)
    (p : M ⟶ C) (hp : RightAlmostSplit p)
    (hmin : ∀ d : M ⟶ M, d ≫ p = p → IsIso d) :
    ∃ a : M ⟶ armDuals ρ v, Mono a ∧ a ≫ armSum ρ v = p ≫ simpleDualIncl ρ η := by
  classical
  let g := armSum ρ v
  let j := simpleDualIncl ρ η
  let Q := pullback g j
  let m : Q ⟶ armDuals ρ v := pullback.fst g j
  let t : Q ⟶ C := pullback.snd g j
  have hqt : m ≫ armSum ρ v = t ≫ simpleDualIncl ρ η := pullback.condition
  letI : Mono j := mono_of_nonzero_from_simple (simpleDualIncl_nonzero ρ η)
  letI : Mono m := inferInstanceAs (Mono (pullback.fst g j))
  haveI : Module.Finite R (armDuals ρ v) := finite_armDuals ρ v
  haveI : IsNoetherian R Q := isNoetherian_of_injective m.hom
    ((ModuleCat.mono_iff_injective m).mp inferInstance)
  have hn : ¬ IsSplitEpi t := by
    rintro ⟨⟨s⟩⟩
    have hz : s.section_ ≫ m = 0 := by
      apply armCoord_ext ρ
      intro w x
      have hne : w.val ≠ v := fun h => hE.1 _ _ w.property (by simpa only [h] using w.property)
      rw [hC.1 w.val hne x, map_zero, map_zero]
    have eq := congrArg (fun a => s.section_ ≫ a) hqt
    rw [← Category.assoc, hz, zero_comp, ← Category.assoc, s.id, Category.id_comp] at eq
    exact simpleDualIncl_nonzero ρ η eq.symm
  obtain ⟨b, hb⟩ := hp.2 Q inferInstance t hn
  obtain ⟨a, ha⟩ := nonsplit_lifts_to_arms ρ hρ hE hC η p hp.1
  let l : M ⟶ Q := pullback.lift a p ha
  have hl : l ≫ t = p := pullback.lift_snd _ _ _
  have ha' : l ≫ m = a := pullback.lift_fst _ _ _
  letI : IsIso (l ≫ b) := hmin _ (by rw [Category.assoc, hb, hl])
  letI : Mono l := mono_of_mono l b
  exact ⟨a, ha' ▸ inferInstanceAs (Mono (l ≫ m)), ha⟩

private lemma vertex_mul_mul_vertex (c : PathAlgebra k E) (i j : Fin n) :
    ((vertexUnit i * c * vertexUnit j : PathAlgebra k E).val) = Matrix.single i j (c.val i j) := by
  change Matrix.single i i 1 * c.val * Matrix.single j j 1 = _
  rw [Matrix.single_mul_mul_single, one_mul, mul_one]

private lemma vertex_sandwich_eq_zero (c : PathAlgebra k E) {i j : Fin n}
    (h : IsEmpty (DirectedPath E j i)) : vertexUnit i * c * vertexUnit j = 0 := by
  apply Subtype.ext
  rw [vertex_mul_mul_vertex, c.property i j h, Matrix.single_zero]
  rfl

private lemma vertex_sandwich_self (c : PathAlgebra k E) (i : Fin n) :
    vertexUnit i * c * vertexUnit i = c.val i i • vertexUnit i := by
  apply Subtype.ext
  rw [vertex_mul_mul_vertex]
  change _ = c.val i i • Matrix.single i i 1
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

private lemma dual_eval_vertex {Y : ModuleCat.{u} R} {i j : Fin n}
    (b : Y ⟶ dualAtVertex ρ j) (x : vertexSpace ρ Y i) (r : R) :
    dualRegularEquiv (k := k) ((b ≫ dualAtVertexIncl ρ j).hom x) r =
      dualRegularEquiv (k := k) ((b ≫ dualAtVertexIncl ρ j).hom x)
        (ρ (vertexUnit j) * r * ρ (vertexUnit i)) := by
  let f := b ≫ dualAtVertexIncl ρ j
  have hx : ρ (vertexUnit i) • (x : Y) = x := congrArg Subtype.val (vertexProj_same ρ Y i x)
  have h : ρ (vertexUnit i) • f.hom x = f.hom x := by
    rw [← map_smul, hx]
  change dualRegularEquiv (k := k) (f.hom x) r = _
  calc
    _ = dualRegularEquiv (k := k) (f.hom x) (r * ρ (vertexUnit i)) := by
      rw [← dual_eval_smul, h]
    _ = _ := by
      rw [mul_assoc]
      exact dualAtVertex_eval ρ (b.hom x) _

private lemma rho_smul_restricted (c : k) (b : PathAlgebra k E) :
    (show regularRestricted (k := k) (R := R) from ρ (c • b)) =
      c • (show regularRestricted (k := k) (R := R) from ρ b) := by
  change ρ (c • b) = algebraMap k R c * ρ b
  rw [map_smul, Algebra.smul_def]

private noncomputable def armProj {v : Fin n} (w : Outgoing (E := E) v) :
    armDuals ρ v ⟶ dualAtVertex ρ w.val :=
  ModuleCat.ofHom (LinearMap.proj w)

private lemma armCoord_injective (hρ : Function.Surjective ρ) (hE : IsDynkinOrientation E)
    {Y : ModuleCat.{u} R} {v : Fin n} (a : Y ⟶ armDuals ρ v) [Mono a]
    (w : Outgoing (E := E) v) : Function.Injective (armCoord ρ a w) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  change armCoord ρ a w x = 0 at hx
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective a).mp inferInstance
  change a.hom x = a.hom 0
  rw [map_zero]
  funext t
  apply Subtype.ext
  apply (dualRegularEquiv (k := k) (R := R)).injective
  apply LinearMap.ext
  intro r
  obtain ⟨c, hc⟩ := hρ (show R from r)
  change dualRegularEquiv (k := k) ((a ≫ armEval ρ t).hom x) (show R from r) = _
  have hz : dualRegularEquiv (k := k) (0 : dualRegular (k := k) (R := R)) r = 0 := by
    exact LinearMap.congr_fun (map_zero (dualRegularEquiv (k := k) (R := R))) r
  rw [show (dualRegularEquiv (k := k) (R := R)) ((0 : armDuals ρ v) t).val r = 0 from hz, ← hc]
  change dualRegularEquiv (k := k) (((a ≫ armProj ρ t) ≫ dualAtVertexIncl ρ t.val).hom x) (ρ c) = 0
  rw [dual_eval_vertex, ← map_mul, ← map_mul]
  by_cases htw : t = w
  · subst t
    rw [vertex_sandwich_self]
    have hh := armCoord_proj ρ a w (x : Y)
    rw [vertexProj_same] at hh
    change armCoord ρ a w x = dualRegularEquiv (k := k)
      (((a ≫ armProj ρ w) ≫ dualAtVertexIncl ρ w.val).hom x) (1 : R) at hh
    have he := dualAtVertex_eval ρ (a.hom x w) 1
    rw [mul_one] at he
    change dualRegularEquiv (k := k) (((a ≫ armProj ρ w) ≫ dualAtVertexIncl ρ w.val).hom x)
      (1 : R) = _ at he
    let ψ := dualRegularEquiv (k := k) (((a ≫ armProj ρ w) ≫ dualAtVertexIncl ρ w.val).hom x)
    change ψ (show regularRestricted (k := k) (R := R) from ρ (c.val w.val w.val • vertexUnit w.val)) = 0
    have hψ : ψ (ρ (vertexUnit w.val)) = 0 := he.symm.trans (hh.symm.trans hx)
    calc
      _ = ψ (c.val w.val w.val • (show regularRestricted (k := k) (R := R) from ρ (vertexUnit w.val))) :=
        congrArg ψ (rho_smul_restricted ρ _ _)
      _ = _ := (ψ.map_smul _ _).trans (by
        change c.val w.val w.val • ψ (ρ (vertexUnit w.val)) = 0
        exact (congrArg (fun t : k => c.val w.val w.val • t) hψ).trans (smul_zero _))
  · have hne : w.val ≠ t.val := fun h => htw (Subtype.ext h.symm)
    rw [vertex_sandwich_eq_zero c (outgoing_no_path hE w.property t.property hne), map_zero]
    exact LinearMap.map_zero _

private lemma armDual_vertex_other (hρ : Function.Surjective ρ) (hE : IsDynkinOrientation E)
    {v : Fin n} {w t : Outgoing (E := E) v} (hne : t ≠ w)
    (x : vertexSpace ρ (dualAtVertex ρ w.val) t.val) : x = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  apply (dualRegularEquiv (k := k) (R := R)).injective
  apply LinearMap.ext
  intro r
  obtain ⟨c, hc⟩ := hρ (show R from r)
  let b := 𝟙 (dualAtVertex ρ w.val)
  have he : dualRegularEquiv (k := k) ((b ≫ dualAtVertexIncl ρ w.val).hom x) (ρ c) = 0 := by
    rw [dual_eval_vertex, ← map_mul, ← map_mul]
    have ht : t.val ≠ w.val := fun h => hne (Subtype.ext h)
    rw [vertex_sandwich_eq_zero c (outgoing_no_path hE t.property w.property ht), map_zero]
    exact LinearMap.map_zero _
  have hz := (LinearMap.congr_fun (map_zero (dualRegularEquiv (k := k) (R := R))) r).symm
  exact ((congrArg (fun r' : R =>
      dualRegularEquiv (k := k) ((b ≫ dualAtVertexIncl ρ w.val).hom x) r') hc).symm.trans
    (he.trans hz))

private lemma armCoord_disjoint (hρ : Function.Surjective ρ) (hE : IsDynkinOrientation E)
    {M A B : ModuleCat.{u} R} {v : Fin n} (a : M ⟶ armDuals ρ v) [Mono a]
    (u : A ⟶ M) (b : B ⟶ M) (r : M ⟶ A) (hu : u ≫ r = 𝟙 A) (hb : b ≫ r = 0)
    (w : Outgoing (E := E) v) :
    (∀ x, armCoord ρ (u ≫ a) w x = 0) ∨ (∀ y, armCoord ρ (b ≫ a) w y = 0) := by
  classical
  by_cases h : ∀ x, armCoord ρ (u ≫ a) w x = 0
  · exact Or.inl h
  · right
    obtain ⟨x, hx⟩ := not_forall.mp h
    intro y
    rw [armCoord_comp] at hx ⊢
    let x' := (restrictHom (ρ := ρ) u).app w.val x
    let y' := (restrictHom (ρ := ρ) b).app w.val y
    let φ := armCoord ρ a w
    have hxy : φ (φ y' • x') = φ (φ x' • y') := by
      rw [φ.map_smul, φ.map_smul]
      exact mul_comm _ _
    have he := congrArg ((restrictHom (ρ := ρ) r).app w.val)
      ((armCoord_injective ρ hρ hE a w) hxy)
    have hx' : (restrictHom (ρ := ρ) r).app w.val x' = x := by
      apply Subtype.ext
      rw [restrictHom_val]
      change r.hom ((restrictHom (ρ := ρ) u).app w.val x : M) = _
      rw [restrictHom_val]
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hu) x.val
    have hy' : (restrictHom (ρ := ρ) r).app w.val y' = 0 := by
      apply Subtype.ext
      rw [restrictHom_val]
      change r.hom ((restrictHom (ρ := ρ) b).app w.val y : M) = 0
      rw [restrictHom_val]
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hb) y.val
    rw [map_smul, map_smul, hx', hy', smul_zero] at he
    have hxn : x ≠ 0 := by
      intro hx0
      apply hx
      rw [hx0, map_zero, map_zero]
    exact (smul_eq_zero.mp he).resolve_right hxn

private lemma dynkin_three_outgoing_source (hE : IsDynkinOrientation E)
    {v : Fin n} {a b c : Outgoing (E := E) v}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ∀ d, ¬ E d v := by
  intro d hd
  have ha : a.val.val ≠ d.val := fun h => hE.1 _ _ a.property (Fin.ext h ▸ hd)
  have hb : b.val.val ≠ d.val := fun h => hE.1 _ _ b.property (Fin.ext h ▸ hd)
  have hc : c.val.val ≠ d.val := fun h => hE.1 _ _ c.property (Fin.ext h ▸ hd)
  have hab' : a.val.val ≠ b.val.val := fun h => hab (Subtype.ext (Fin.ext h))
  have hac' : a.val.val ≠ c.val.val := fun h => hac (Subtype.ext (Fin.ext h))
  have hbc' : b.val.val ≠ c.val.val := fun h => hbc (Subtype.ext (Fin.ext h))
  rcases hE.2 with ⟨_, hA⟩ | ⟨_, hD⟩
  · have h1 := (hA v a.val).mp (Or.inl a.property)
    have h2 := (hA v b.val).mp (Or.inl b.property)
    have h3 := (hA v c.val).mp (Or.inl c.property)
    omega
  · have h1 : forkAdjacent v a.val := (hD v a.val).mp (Or.inl a.property)
    have h2 : forkAdjacent v b.val := (hD v b.val).mp (Or.inl b.property)
    have h3 : forkAdjacent v c.val := (hD v c.val).mp (Or.inl c.property)
    have h4 : forkAdjacent v d := (hD v d).mp (Or.inr hd)
    simp only [forkAdjacent, chainAdjacent] at h1 h2 h3 h4
    omega

private lemma source_no_path {v j : Fin n} (hsource : ∀ i, ¬ E i v) (hj : j ≠ v) :
    IsEmpty (DirectedPath E j v) := by
  letI : Quiver (Fin n) := quiverOf E
  refine ⟨fun p => ?_⟩
  cases p with
  | nil => exact hj rfl
  | cons p a => exact hsource _ a.down

private lemma source_vertex_mul {v : Fin n} (hsource : ∀ i, ¬ E i v) (c : PathAlgebra k E) :
    vertexUnit v * c = c.val v v • vertexUnit v := by
  apply Subtype.ext
  ext i j
  change (Matrix.single v v (1 : k) * c.val) i j = (c.val v v • Matrix.single v v (1 : k)) i j
  by_cases hi : i = v
  · subst i
    rw [Matrix.single_mul_apply_same, one_mul]
    by_cases hj : j = v
    · subst j
      simp [Matrix.single_apply]
    · rw [c.property v j (source_no_path hsource hj)]
      simp [Matrix.single_apply, Ne.symm hj, hj]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]
    simp [Matrix.single_apply, Ne.symm hi]

private lemma vertex_proj_at_source {v : Fin n} (hsource : ∀ i, ¬ E i v)
    (Y : ModuleCat.{u} R) (c : PathAlgebra k E) (y : Y) :
    vertexProj ρ Y v (ρ c • y) = c.val v v • vertexProj ρ Y v y := by
  apply Subtype.ext
  change ρ (vertexUnit v) • (ρ c • y) =
    algebraMap k R (c.val v v) • (ρ (vertexUnit v) • y)
  rw [smul_smul, ← map_mul, source_vertex_mul hsource c, map_smul, Algebra.smul_def, mul_smul]

private lemma dual_factor_at_source (hρ : Function.Surjective ρ)
    {v : Fin n} (hsource : ∀ i, ¬ E i v) {C Z : ModuleCat.{u} R} [Simple C]
    (η : vertexSpace ρ C v ≃ₗ[k] k) (g : Z ⟶ dualRegular (k := k) (R := R))
    (hg : g ≫ dualLeftMul (k := k) (ρ (vertexUnit v)) = g) :
    ∃ t : Z ⟶ C, t ≫ simpleDualIncl ρ η = g := by
  let j := simpleDualIncl ρ η
  letI : Mono j := mono_of_nonzero_from_simple (simpleDualIncl_nonzero ρ η)
  have hj := (ModuleCat.mono_iff_injective j).mp inferInstance
  let F (z : Z) : C := (η.symm (dualEvalOne (k := k) (g.hom z))).val
  have hfix (z : Z) (r : R) :
      dualRegularEquiv (k := k) (g.hom z) (ρ (vertexUnit v) * r) =
        dualRegularEquiv (k := k) (g.hom z) r :=
    (dualLeftMul_eval (ρ (vertexUnit v)) (g.hom z) r).symm.trans
      (congrArg (fun x => dualRegularEquiv (k := k) x r)
        (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hg) z))
  have he (z : Z) : j.hom (F z) = g.hom z := by
    apply (dualRegularEquiv (k := k) (R := R)).injective
    apply LinearMap.ext
    intro r
    obtain ⟨c, hc⟩ := hρ (show R from r)
    change dualRegularEquiv (k := k) ((simpleDualIncl ρ η).hom (F z)) (show R from r) = _
    rw [← hc, simpleDualIncl, liftToDual_eval]
    change η (vertexProj ρ C v (ρ c • F z)) = _
    rw [vertex_proj_at_source ρ hsource, map_smul]
    have hF : vertexProj ρ C v (F z) = η.symm (dualEvalOne (k := k) (g.hom z)) :=
      vertexProj_same ρ C v _
    rw [hF, LinearEquiv.apply_symm_apply]
    have h := hfix z 1
    rw [mul_one] at h
    change c.val v v • dualRegularEquiv (k := k) (g.hom z) (1 : R) = _
    rw [← h, ← hfix z (ρ c), ← map_mul, source_vertex_mul hsource]
    exact ((dualRegularEquiv (k := k) (g.hom z)).map_smul _ _).symm.trans
      (congrArg (dualRegularEquiv (k := k) (g.hom z)) (rho_smul_restricted ρ (c.val v v) _)).symm
  let t : Z ⟶ C := ModuleCat.ofHom
    { toFun := F
      map_add' := fun x y => hj (by
        change j.hom (F (x + y)) = j.hom (F x + F y)
        rw [he, map_add, j.hom.map_add, he, he])
      map_smul' := fun r x => hj (by
        change j.hom (F (r • x)) = j.hom (r • F x)
        rw [he, g.hom.map_smul, j.hom.map_smul, he]) }
  refine ⟨t, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact he

private noncomputable def armIncl {v : Fin n} (w : Outgoing (E := E) v) :
    dualAtVertex ρ w.val ⟶ armDuals ρ v := by
  classical
  exact ModuleCat.ofHom (LinearMap.single R (fun t : Outgoing (E := E) v => dualAtVertex ρ t.val) w)

private lemma armIncl_proj {v : Fin n} (w : Outgoing (E := E) v) :
    armIncl ρ w ≫ armProj ρ w = 𝟙 _ := by
  classical
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change Pi.single (M := fun r : Outgoing (E := E) v => dualAtVertex ρ r.val) w x w = x
  simp

private lemma armIncl_eval_other {v : Fin n} {w t : Outgoing (E := E) v} (h : t ≠ w) :
    armIncl ρ w ≫ armEval ρ t = 0 := by
  classical
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (dualAtVertexIncl ρ t.val).hom (Pi.single (M := fun r : Outgoing (E := E) v => dualAtVertex ρ r.val) w x t) = 0
  rw [Pi.single_eq_of_ne h, map_zero]

private lemma armCoord_eq_zero_of_eval {Y : ModuleCat.{u} R} {v : Fin n}
    {a : Y ⟶ armDuals ρ v} {w : Outgoing (E := E) v}
    (h : a ≫ armEval ρ w = 0) (x : vertexSpace ρ Y w.val) : armCoord ρ a w x = 0 := by
  rw [← vertexProj_same ρ Y w.val x, armCoord_proj, h]
  change dualEvalOne (k := k) (0 : dualRegular (k := k) (R := R)) = 0
  exact map_zero _

private lemma armSum_fixed {v : Fin n} :
    armSum ρ v ≫ dualLeftMul (k := k) (ρ (vertexUnit v)) = armSum ρ v := by
  classical
  unfold armSum
  rw [Preadditive.sum_comp]
  apply Finset.sum_congr rfl
  intro w _
  rw [Category.assoc, dualLeftMul_comp, ← map_mul, pathUnit_mul]
  rfl

private lemma one_arrow_factor_impossible
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) (hE : IsDynkinOrientation E)
    {v : Fin n} (hC : SinkSimple (moduleRep ρ S.X₃) v)
    (η : vertexSpace ρ S.X₃ v ≃ₗ[k] k)
    (a : S.X₂ ⟶ armDuals ρ v) (ha : a ≫ armSum ρ v = S.g ≫ simpleDualIncl ρ η)
    (w : Outgoing (E := E) v) (hw : Function.Surjective ((moduleRep ρ S.X₁).arrow w.property))
    (hzero : ∀ t : Outgoing (E := E) v, t ≠ w → ∀ x, armCoord ρ a t x = 0) : False := by
  classical
  have hne : w.val ≠ v := fun h => hE.1 _ _ w.property (by simpa only [h] using w.property)
  apply simple_quotient_not_through_arrow ρ hS w.property hne hC hw η (armCoord ρ a w)
  intro x
  have he := congrArg (fun f : S.X₂ ⟶ dualRegular (k := k) (R := R) =>
    dualRegularEquiv (k := k) (f.hom x.val) (1 : R)) ha
  rw [armSum_eval, simpleDualIncl_eval, vertexProj_same] at he
  rw [Finset.sum_eq_single w] at he
  · exact he
  · intro t _ ht
    exact hzero t ht _
  · simp

private lemma some_arm_value {C Y : ModuleCat.{u} R} {v : Fin n}
    (η : vertexSpace ρ C v ≃ₗ[k] k) (q : Y ⟶ C) [Epi q]
    (a : Y ⟶ armDuals ρ v) (ha : a ≫ armSum ρ v = q ≫ simpleDualIncl ρ η) :
    ∃ (w : Outgoing (E := E) v) (y : Y), armCoord ρ a w
      ((moduleRep ρ Y).arrow w.property (vertexProj ρ Y v y)) ≠ 0 := by
  classical
  by_contra! h
  have hz : a ≫ armSum ρ v = 0 := by
    apply dual_hom_ext_at_one
    intro y
    rw [armSum_eval]
    trans (0 : k)
    · exact Finset.sum_eq_zero (fun w _ => h w y)
    · change 0 = dualEvalOne (k := k) (0 : dualRegular (k := k) (R := R))
      exact (map_zero _).symm
  exact simpleDualIncl_nonzero ρ η ((cancel_epi q).mp (by rw [← ha, hz, comp_zero]))

private lemma arm_at_source_impossible [Module.Finite k R] (hρ : Function.Surjective ρ)
    (hE : IsDynkinOrientation E) {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (hX : Module.Finite R S.X₁) (hirr : IsIrreducibleMap S.f)
    [Simple S.X₃] {v : Fin n} (hsource : ∀ i, ¬ E i v)
    (hC : SinkSimple (moduleRep ρ S.X₃) v) (η : vertexSpace ρ S.X₃ v ≃ₗ[k] k)
    (a b : S.X₂ ⟶ armDuals ρ v)
    (ha : a ≫ armSum ρ v = S.g ≫ simpleDualIncl ρ η)
    (hb : b ≫ armSum ρ v = S.g ≫ simpleDualIncl ρ η)
    (w : Outgoing (E := E) v) (hw : Function.Surjective ((moduleRep ρ S.X₁).arrow w.property))
    (y : S.X₂) (hval : armCoord ρ a w
        ((moduleRep ρ S.X₂).arrow w.property (vertexProj ρ S.X₂ v y)) ≠ 0)
    (hbzero : ∀ x, armCoord ρ b w x = 0) : False := by
  classical
  let Z := dualAtVertex ρ w.val
  let d := armIncl ρ w
  let g := armSum ρ v
  let j := simpleDualIncl ρ η
  obtain ⟨t, ht⟩ := dual_factor_at_source ρ hρ hsource η (d ≫ g)
    (by rw [Category.assoc, armSum_fixed])
  haveI : Module.Finite R (armDuals ρ v) := finite_armDuals ρ v
  letI : Epi (armProj ρ w) := epi_of_epi_fac (armIncl_proj ρ w)
  have hZ : Module.Finite R Z := Module.Finite.of_surjective _
    ((ModuleCat.epi_iff_surjective (armProj ρ w)).mp inferInstance)
  have hzero {U : ModuleCat.{u} R} (p : U ⟶ Z) (r : Outgoing (E := E) v) (hr : r ≠ w)
      (x : vertexSpace ρ U r.val) : armCoord ρ (p ≫ d) r x = 0 := by
    apply armCoord_eq_zero_of_eval ρ _ x
    rw [Category.assoc, armIncl_eval_other ρ hr, comp_zero]
  have htn : t ≠ 0 := by
    intro ht0
    let p := a ≫ armProj ρ w
    have hf : (p ≫ d) ≫ g = 0 := by rw [Category.assoc, ← ht, ht0, zero_comp, comp_zero]
    have he := congrArg (fun h : S.X₂ ⟶ dualRegular (k := k) (R := R) =>
      dualEvalOne (k := k) (h.hom y)) hf
    change dualRegularEquiv (k := k) (((p ≫ d) ≫ armSum ρ v).hom y) (1 : R) =
      dualEvalOne (k := k) 0 at he
    rw [armSum_eval, map_zero] at he
    rw [Finset.sum_eq_single w] at he
    · apply hval
      have heq : (p ≫ d) ≫ armEval ρ w = a ≫ armEval ρ w := by
        change ((a ≫ armProj ρ w) ≫ d) ≫ (armProj ρ w ≫ dualAtVertexIncl ρ w.val) = _
        simp only [Category.assoc, ← Category.assoc d, d, armIncl_proj, Category.id_comp]
        rfl
      have hc (x : vertexSpace ρ S.X₂ w.val) : armCoord ρ (p ≫ d) w x = armCoord ρ a w x := by
        rw [← vertexProj_same ρ S.X₂ w.val x, armCoord_proj, armCoord_proj, heq]
      exact (hc _).symm.trans he
    · intro r _ hr
      exact hzero p r hr _
    · simp
  rcases irreducible_extension_dichotomy hS hX hirr hZ t with ⟨l, hl⟩ | ⟨p, hp⟩
  · have hzb : l ≫ b = 0 := by
      apply armCoord_ext ρ
      intro r x
      have hz : armCoord ρ (0 : Z ⟶ armDuals ρ v) r x = 0 := by
        apply armCoord_eq_zero_of_eval ρ _ x
        exact zero_comp
      rw [hz, armCoord_comp]
      by_cases hr : r = w
      · subst r
        exact hbzero _
      · rw [armDual_vertex_other ρ hρ hE hr x, map_zero, map_zero]
    have hh : t ≫ j = 0 := by
      rw [← hl, Category.assoc, ← hb, ← Category.assoc, hzb, zero_comp]
    letI : Mono j := mono_of_nonzero_from_simple (simpleDualIncl_nonzero ρ η)
    exact htn ((cancel_mono j).mp (by rw [hh, zero_comp]))
  · apply one_arrow_factor_impossible ρ hS hE hC η (p ≫ d) _ w hw (hzero p)
    rw [Category.assoc, ← ht, ← Category.assoc, hp]


private lemma incompatible_arm_presentations [Module.Finite k R] (hρ : Function.Surjective ρ)
    (hE : IsDynkinOrientation E) {S : ShortComplex (ModuleCat.{u} R)}
    (hS : S.ShortExact) (hX : Module.Finite R S.X₁) (hirr : IsIrreducibleMap S.f)
    [Simple S.X₃] {v : Fin n} (hC : SinkSimple (moduleRep ρ S.X₃) v)
    (η : vertexSpace ρ S.X₃ v ≃ₗ[k] k)
    (a b : S.X₂ ⟶ armDuals ρ v)
    (ha : a ≫ armSum ρ v = S.g ≫ simpleDualIncl ρ η)
    (hb : b ≫ armSum ρ v = S.g ≫ simpleDualIncl ρ η)
    (hdis : ∀ w : Outgoing (E := E) v,
      (∀ x, armCoord ρ a w x = 0) ∨ (∀ x, armCoord ρ b w x = 0))
    (hgood : ∀ (w : Outgoing (E := E) v) x, armCoord ρ a w x ≠ 0 →
      Function.Surjective ((moduleRep ρ S.X₁).arrow w.property)) : False := by
  classical
  haveI : Epi S.g := hS.epi_g
  obtain ⟨w, y, hy⟩ := some_arm_value ρ η S.g a ha
  obtain ⟨t, z, hz⟩ := some_arm_value ρ η S.g b hb
  have hbzero := (hdis w).resolve_left (fun h => hy (h _))
  have hazero := (hdis t).resolve_right (fun h => hz (h _))
  have hwt : w ≠ t := by
    intro he
    subst t
    exact hz (hbzero _)
  have hw := hgood w _ hy
  by_cases hone : ∀ s : Outgoing (E := E) v, s ≠ w → ∀ x, armCoord ρ a s x = 0
  · exact one_arrow_factor_impossible ρ hS hE hC η a ha w hw hone
  · push Not at hone
    obtain ⟨s, hsw, x, hx⟩ := hone
    have hst : s ≠ t := by
      intro he
      subst s
      exact hx (hazero x)
    exact arm_at_source_impossible ρ hρ hE hS hX hirr
      (dynkin_three_outgoing_source hE hwt hsw.symm hst.symm) hC η a b ha hb w hw y hy hbzero

private lemma simple_ar_summands_impossible [Module.Finite k R] [IsNoetherianRing R]
    (hρ : Function.Surjective ρ) (hE : IsDynkinOrientation E)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    (hXfin : Module.Finite R S.X₁) (hYfin : Module.Finite R S.X₂)
    (hX : Indecomposable S.X₁) (hY : Indecomposable S.X₂) (hirr : IsIrreducibleMap S.f)
    [Simple S.X₃] {v : Fin n} (hC : SinkSimple (moduleRep ρ S.X₃) v)
    (η : vertexSpace ρ S.X₃ v ≃ₗ[k] k)
    {M A B : ModuleCat.{u} R} (p : M ⟶ S.X₃) (hM : Module.Finite R M)
    (hRight : RightAlmostSplit p) (hmin : ∀ d : M ⟶ M, d ≫ p = p → IsIso d)
    (e : M ≅ A ⊞ B) (hnA : ¬ IsZero A) (hnB : ¬ IsZero B) : False := by
  classical
  letI : Module.Finite R S.X₁ := hXfin
  letI : Module.Finite R M := hM
  obtain ⟨a, haMono, ha⟩ := mono_to_arms ρ hρ hE hC η p hRight hmin
  letI : Mono a := haMono
  obtain ⟨hA, hB⟩ := finite_biprod_components e
  obtain ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ := factors_through_summands hS hXfin hY hirr p e hA hB hnA hnB
    (hRight.2 _ hYfin _ (nonsplit_cokernel hS hirr.1)) hmin
  let u : A ⟶ M := biprod.inl ≫ e.inv
  let z : B ⟶ M := biprod.inr ≫ e.inv
  let r : M ⟶ A := e.hom ≫ biprod.fst
  let a' := a₁ ≫ u ≫ a
  let b' := a₂ ≫ z ≫ a
  have ha' : a' ≫ armSum ρ v = S.g ≫ simpleDualIncl ρ η := by
    calc
      _ = (a₁ ≫ u ≫ p) ≫ simpleDualIncl ρ η := by simp only [a', Category.assoc, ha]
      _ = _ := congrArg (fun g => g ≫ simpleDualIncl ρ η) ha₁
  have hb' : b' ≫ armSum ρ v = S.g ≫ simpleDualIncl ρ η := by
    calc
      _ = (a₂ ≫ z ≫ p) ≫ simpleDualIncl ρ η := by simp only [b', Category.assoc, ha]
      _ = _ := congrArg (fun g => g ≫ simpleDualIncl ρ η) ha₂
  have hdis (w : Outgoing (E := E) v) :
      (∀ x, armCoord ρ a' w x = 0) ∨ (∀ x, armCoord ρ b' w x = 0) := by
    rcases armCoord_disjoint ρ hρ hE a u z r (by simp [u, r]) (by simp [z, r]) w with h | h
    · left
      intro x
      change armCoord ρ (a₁ ≫ u ≫ a) w x = 0
      exact (armCoord_comp ρ a₁ (u ≫ a) w x).trans (h _)
    · right
      intro x
      change armCoord ρ (a₂ ≫ z ≫ a) w x = 0
      exact (armCoord_comp ρ a₂ (z ≫ a) w x).trans (h _)
  by_cases hgood : ∀ (w : Outgoing (E := E) v) x, armCoord ρ a' w x ≠ 0 →
      Function.Surjective ((moduleRep ρ S.X₁).arrow w.property)
  · exact incompatible_arm_presentations ρ hρ hE hS hXfin hirr hC η a' b' ha' hb' hdis hgood
  · push Not at hgood
    obtain ⟨w, x, hx, hn⟩ := hgood
    apply incompatible_arm_presentations ρ hρ hE hS hXfin hirr hC η b' a' hb' ha'
      (fun t => (hdis t).symm)
    intro t y hy
    by_contra ht
    have he : w.val = t.val := at_most_one_bad_arrow hE (moduleRep ρ S.X₁)
      (moduleRep_indecomposable hρ hX) (moduleRep_finite ρ S.X₁) w.property t.property hn ht
    have he' : w = t := Subtype.ext he
    subst t
    exact hy ((hdis w).resolve_left (fun h => hx (h x)) y)

end SimpleCoordinates

end OMA

open OMA OMA.S_mo_257769 CategoryTheory CategoryTheory.Limits

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_257769.main := by
  classical
  intro k _ n E hE I hI
  dsimp only
  intro X Y hXfin hYfin hX hY f hf hirr
  let R := PathAlgebra k E ⧸ I.asIdeal
  let ρ : PathAlgebra k E →ₐ[k] R := Ideal.Quotient.mkₐ k I.asIdeal
  have hρ : Function.Surjective ρ := Ideal.Quotient.mkₐ_surjective k I.asIdeal
  letI : Module.Finite k R := boundAlgebra_finite k I
  letI : IsNoetherianRing R := boundAlgebra_noetherian k I
  letI : Module.Finite R X := hXfin
  letI : Module.Finite R Y := hYfin
  letI : Mono f := hf
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := cokernel_shortExact f
  have hC : Indecomposable S.X₃ := indecomposable_target hS hXfin hYfin hirr
  letI : Module.Finite R S.X₃ := finite_target hS
  obtain ⟨m, D, hD, hcover, hScalar⟩ := finite_family_of_dynkin ρ hρ hE
  have hScalar' (W : ModuleCat.{_} R) (hWfin : Module.Finite R W) (hW : Indecomposable W)
      (b : W ⟶ W) : ∃ c : k, ∀ x, b.hom x = algebraMap k R c • x := by
    obtain ⟨j, ⟨e⟩⟩ := hcover W hWfin hW
    obtain ⟨c, hc⟩ := hScalar j (e.inv ≫ b ≫ e.hom)
    refine ⟨c, fun x => ?_⟩
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    have h := hc (e.hom.hom x)
    change e.hom.hom (b.hom (e.inv.hom (e.hom.hom x))) = _ at h
    have he : e.inv.hom (e.hom.hom x) = x :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e.hom_inv_id) x
    rw [he] at h
    simpa only [map_smul] using h
  obtain ⟨hEnd, hCom⟩ := scalar_end_properties (k := k) f (hScalar' X hXfin hX)
  have hEndC := (scalar_end_properties (k := k) (𝟙 S.X₃) (hScalar' S.X₃ (finite_target hS) hC)).1
  obtain ⟨M, p, hM, hRight, hmin⟩ := minimal_right_almost_split (k := k)
    (finite_right_almost_split (k := k) hC hEndC D hD hcover)
  obtain ⟨a, ha⟩ := hRight.2 Y hYfin S.g (nonsplit_cokernel hS hirr.1)
  letI : Epi p := epi_of_epi_fac ha
  let T := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hT : T.ShortExact := ShortComplex.ShortExact.mk'
    (T.exact_of_f_is_kernel (kernelIsKernel p)) inferInstance inferInstance
  have hL : Module.Finite R T.X₁ := by
    letI : Module.Finite R M := hM
    letI : IsNoetherian R M := inferInstance
    letI : IsNoetherian R T.X₁ := isNoetherian_of_injective (kernel.ι p).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
    infer_instance
  have hAR : IsARSequence T.f T.g := ar_of_minimal_right hT (finite_target (S := S) hS) hRight.1 hRight.2 hmin
  have hMI : Indecomposable M := by
    refine ⟨fun hz => hC.1 ((IsZero.iff_id_eq_zero S.X₃).mpr
      ((cancel_epi p).mp (hz.eq_of_src _ _))), ?_⟩
    intro A B e
    by_contra! h
    obtain ⟨J, hJ, hIJ, j, hj⟩ := finite_injective_embedding (k := k) X
    letI := hIJ
    letI := hj
    have hSimple : Simple S.X₃ :=
      simple_of_decomposable_middle hS hT (Iso.refl _) hXfin hYfin hL hM hY hirr hAR.2.2.2.1
        hAR.2.2.2.2.2.1 hRight.2 hmin hEnd hEndC hCom hJ j e h.1 h.2
    letI := hSimple
    obtain ⟨v, hv⟩ := simple_at_vertex ρ hρ hE S.X₃ hC.1
    obtain ⟨η⟩ := hv.2
    exact simple_ar_summands_impossible ρ hρ hE hS hXfin hYfin hX hY hirr hv η
      p hM hRight hmin e h.1 h.2
  exact ⟨T.X₁, M, hL, hM, hMI, T.f, p, hAR⟩
