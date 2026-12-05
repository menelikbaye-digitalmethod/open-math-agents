import OMAStatements.S_mo_413590

open OMA.S_mo_413590

private theorem mem_cell_iff {G W : Type*} [Group G] [Group W]
    {B N : Subgroup G} {π : N →* W} {w : W} {x : G} :
    x ∈ bruhatCell B π w ↔
      ∃ n : N, π n = w ∧ ∃ a ∈ B, ∃ b ∈ B, x = a * (n : G) * b := by
  simp only [bruhatCell, Set.mem_ofPred_eq, DoubleCoset.mem_doubleCoset, SetLike.mem_coe]

private theorem mem_image_cell_iff {G H W : Type*} [Group G] [Group H] [Group W]
    {B N : Subgroup G} {π : N →* W} {φ : G →* H} (hker : φ.ker ≤ B) {w : W} {x : G} :
    φ x ∈ φ '' bruhatCell B π w ↔ x ∈ bruhatCell B π w := by
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨n, hn, a, ha, b, hb, hy⟩ := mem_cell_iff.mp hy
    have hk : x * y⁻¹ ∈ B := hker (by
      change φ (x * y⁻¹) = 1
      simp [he])
    refine mem_cell_iff.mpr ⟨n, hn, x * y⁻¹ * a, B.mul_mem hk ha, b, hb, ?_⟩
    calc
      x = (x * y⁻¹) * y := by simp [mul_assoc]
      _ = (x * y⁻¹ * a) * (n : G) * b := by rw [hy]; simp only [mul_assoc]
  · exact Set.mem_image_of_mem φ

private theorem conj_image_mul {H : Type*} [Group H] (a b : H) (s : Set H) :
    MulAut.conj (a * b) '' s = MulAut.conj a '' (MulAut.conj b '' s) := by
  simp only [Set.image_image, map_mul, MulAut.coe_mul, Function.comp_def]

private theorem conjugatesImage_iff {G H : Type*} [Group G] [Group H]
    (B : Subgroup G) (φ : G →* H) (g : H) (h : G) :
    conjugatesImage B φ g h ↔ (φ h)⁻¹ * g ∈ Subgroup.normalizer (B.map φ : Set H) := by
  rw [Subgroup.mem_normalizer_iff_conj_image_eq, conjugatesImage]
  constructor
  · intro he
    rw [conj_image_mul, he, ← conj_image_mul, inv_mul_cancel, map_one]
    simp
  · intro he
    have hc : φ h * ((φ h)⁻¹ * g) = g := by simp
    calc
      MulAut.conj g '' (B.map φ : Set H) =
          MulAut.conj (φ h) '' (MulAut.conj ((φ h)⁻¹ * g) '' (B.map φ : Set H)) := by
            rw [← conj_image_mul, hc]
      _ = MulAut.conj (φ h) '' (B.map φ : Set H) := congrArg (fun s => MulAut.conj (φ h) '' s) he

theorem OMA.solution : type_of% @OMA.S_mo_413590.main := by
  intro G H W _ _ _ B N π S tits bruhat hself φ ξ hker hadapted _ hξ
  let K := ξ.ker
  let stabilizer := Subgroup.normalizer (B.map φ : Set H)
  let Bhat := stabilizer.comap K.subtype
  let Nhat := (N.map φ).comap K.subtype
  have hφ (x : G) : ξ (φ x) = 1 := by
    apply MulEquiv.ext
    intro w
    change (ξ (φ x)) w = w
    have he : φ '' bruhatCell B π ((ξ (φ x)) w) = φ '' bruhatCell B π w := by
      simpa using hξ (φ x) x rfl w
    obtain ⟨n, hn⟩ := tits.weyl_surjective w
    have hncell : (n : G) ∈ bruhatCell B π w :=
      ⟨n, hn, DoubleCoset.mem_doubleCoset_self B B n⟩
    have hnimage : φ (n : G) ∈ φ '' bruhatCell B π ((ξ (φ x)) w) :=
      he.symm ▸ Set.mem_image_of_mem φ hncell
    exact (bruhat n).unique ((mem_image_cell_iff hker).mp hnimage) hncell
  have factor (g : H) : ∃ h : G, ∃ c ∈ stabilizer, g = φ h * c := by
    obtain ⟨h, hh⟩ := hadapted g
    exact ⟨h, (φ h)⁻¹ * g, (conjugatesImage_iff B φ g h).mp hh, by simp⟩
  have hs : stabilizer.map ξ = ξ.range := by
    ext v
    constructor
    · rintro ⟨g, _, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨x, c, hc, hg⟩ := factor g
      exact ⟨c, hc, by rw [hg, map_mul, hφ, one_mul]⟩
  have hN : N.map φ ≤ K := by
    rintro _ ⟨x, _, rfl⟩
    exact hφ x
  change stabilizer.map ξ = ξ.range ∧ N.map φ ≤ K ∧
    ∃ πhat : Nhat →* W, IsTitsSystem Bhat Nhat πhat S ∧ _
  refine ⟨hs, hN, ?_⟩
  have mem_image_B (x : G) : φ x ∈ B.map φ ↔ x ∈ B := by
    change x ∈ (B.map φ).comap φ ↔ x ∈ B
    rw [Subgroup.comap_map_eq_self hker]
  have mem_stabilizer (x : G) : φ x ∈ stabilizer ↔ x ∈ B := by
    constructor
    · intro hx
      have hx' : x ∈ Subgroup.normalizer (B : Set G) := by
        apply Subgroup.mem_normalizer_iff.mpr
        intro b
        have hb := Subgroup.mem_normalizer_iff.mp hx (φ b)
        simpa only [← map_inv, ← map_mul, mem_image_B] using hb
      rwa [hself] at hx'
    · intro hx
      exact Subgroup.le_normalizer (Subgroup.mem_map_of_mem φ hx)
  let φ₀ : G →* K := φ.codRestrict K hφ
  have mem_Bhat (x : G) : φ₀ x ∈ Bhat ↔ x ∈ B := mem_stabilizer x
  let fN : N →* Nhat :=
    (φ₀.comp N.subtype).codRestrict Nhat (fun n => ⟨n, n.property, rfl⟩)
  have fN_surjective : Function.Surjective fN := by
    intro nhat
    obtain ⟨n, hn, he⟩ := nhat.property
    exact ⟨⟨n, hn⟩, Subtype.ext (Subtype.ext he)⟩
  have fN_ker : fN.ker ≤ π.ker := by
    intro n hn
    rw [tits.weyl_kernel]
    apply hker
    change φ (n : G) = 1
    exact congrArg (fun nhat : Nhat => ((nhat : K) : H)) (MonoidHom.mem_ker.mp hn)
  let πhat : Nhat →* W := fN.liftOfSurjective fN_surjective ⟨π, fN_ker⟩
  have πhat_apply (n : N) : πhat (fN n) = π n :=
    fN.liftOfRightInverse_comp_apply (Function.surjInv fN_surjective)
      (Function.rightInverse_surjInv fN_surjective) ⟨π, fN_ker⟩ n
  refine ⟨πhat, ?_, ?_⟩
  · have map_cell (w : W) (x : G) (hx : x ∈ bruhatCell B π w) :
        φ₀ x ∈ bruhatCell Bhat πhat w := by
      obtain ⟨n, hn, a, ha, b, hb, hx⟩ := mem_cell_iff.mp hx
      exact mem_cell_iff.mpr
        ⟨fN n, (πhat_apply n).trans hn, φ₀ a, (mem_Bhat a).mpr ha,
          φ₀ b, (mem_Bhat b).mpr hb, by
            change φ₀ x = φ₀ a * φ₀ (n : G) * φ₀ b
            simp only [hx, map_mul]⟩
    have cell_mul_right {w : W} {x c : K} (hx : x ∈ bruhatCell Bhat πhat w) (hc : c ∈ Bhat) :
        x * c ∈ bruhatCell Bhat πhat w := by
      obtain ⟨n, hn, a, ha, b, hb, hx⟩ := mem_cell_iff.mp hx
      exact mem_cell_iff.mpr ⟨n, hn, a, ha, b * c, Bhat.mul_mem hb hc, by rw [hx, mul_assoc]⟩
    refine ⟨?_, ?_, ?_, tits.simple_generates, tits.simple_order, ?_, ?_⟩
    · apply top_unique
      intro g _
      obtain ⟨x, c, hc, hg⟩ := factor (g : H)
      have hck : c ∈ K := by
        have hgk : ξ (g : H) = 1 := g.property
        rwa [hg, map_mul, hφ, one_mul] at hgk
      let c₀ : K := ⟨c, hck⟩
      have hc₀ : c₀ ∈ Bhat := hc
      obtain ⟨w, hw, _⟩ := bruhat x
      obtain ⟨n, _, a, ha, b, hb, hx⟩ := mem_cell_iff.mp hw
      have hprod : g = φ₀ a * (fN n : K) * (φ₀ b * c₀) := by
        apply Subtype.ext
        change (g : H) = φ a * φ (n : G) * (φ b * c)
        rw [hg, hx]
        simp only [map_mul, mul_assoc]
      rw [hprod]
      have hleft : Bhat ≤ Bhat ⊔ Nhat := le_sup_left
      have hright : Nhat ≤ Bhat ⊔ Nhat := le_sup_right
      exact (Bhat ⊔ Nhat).mul_mem
        ((Bhat ⊔ Nhat).mul_mem (hleft ((mem_Bhat a).mpr ha)) (hright (fN n).property))
        (hleft (Bhat.mul_mem ((mem_Bhat b).mpr hb) hc₀))
    · intro w
      obtain ⟨n, hn⟩ := tits.weyl_surjective w
      exact ⟨fN n, (πhat_apply n).trans hn⟩
    · ext nhat
      obtain ⟨n, rfl⟩ := fN_surjective nhat
      have hn : π n = 1 ↔ (n : G) ∈ B := by
        change n ∈ π.ker ↔ n ∈ B.comap N.subtype
        rw [tits.weyl_kernel]
      change πhat (fN n) = 1 ↔ φ₀ (n : G) ∈ Bhat
      rw [πhat_apply, mem_Bhat, hn]
    · intro ns hs w x hx
      obtain ⟨s, rfl⟩ := fN_surjective ns
      rw [πhat_apply] at hs ⊢
      obtain ⟨nw, hnw, a, ha, b, hb, hx⟩ := mem_cell_iff.mp hx
      obtain ⟨n, rfl⟩ := fN_surjective nw
      rw [πhat_apply] at hnw
      have haStab : (a : H) ∈ stabilizer := ha
      have hak : ξ (a : H) = 1 := a.property
      have hconj : conjugatesImage B φ (a : H) 1 :=
        (conjugatesImage_iff B φ (a : H) 1).mpr (by
          simpa only [map_one, inv_one, one_mul] using haStab)
      have hcell : MulAut.conj (a : H) '' (φ '' bruhatCell B π w) =
          φ '' bruhatCell B π w := by
        simpa [hak] using (hξ (a : H) 1 hconj w).symm
      have hncell : (n : G) ∈ bruhatCell B π w :=
        ⟨n, hnw, DoubleCoset.mem_doubleCoset_self B B n⟩
      have hconjmem : MulAut.conj (a : H) (φ (n : G)) ∈ φ '' bruhatCell B π w := by
        rw [← hcell]
        exact Set.mem_image_of_mem _ (Set.mem_image_of_mem φ hncell)
      obtain ⟨y, hy, hey⟩ := hconjmem
      have hey' : φ₀ y = a * φ₀ (n : G) * a⁻¹ := by
        apply Subtype.ext
        exact hey
      have hprod : (fN s : K) * x = φ₀ ((s : G) * y) * (a * b) := by
        rw [hx, map_mul, hey']
        change φ₀ (s : G) * (a * φ₀ (n : G) * b) = _
        simp [mul_assoc]
      rw [hprod]
      have hab : a * b ∈ Bhat := Bhat.mul_mem ha hb
      rcases tits.simple_mul s hs w y hy with h | h
      · exact Or.inl (cell_mul_right (map_cell _ _ h) hab)
      · exact Or.inr (cell_mul_right (map_cell _ _ h) hab)
    · intro ns hs
      obtain ⟨s, rfl⟩ := fN_surjective ns
      rw [πhat_apply] at hs
      obtain ⟨b, hb, hbad⟩ := tits.simple_conj s hs
      refine ⟨φ₀ b, (mem_Bhat b).mpr hb, ?_⟩
      change φ₀ (s : G) * φ₀ b * (φ₀ (s : G))⁻¹ ∉ Bhat
      simpa only [← map_inv, ← map_mul, mem_Bhat] using hbad
  · intro n nhat he
    have he' : nhat = fN n := Subtype.ext (Subtype.ext he)
    rw [he', πhat_apply]
