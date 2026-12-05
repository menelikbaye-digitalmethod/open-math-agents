import OMAStatements.S_mo_157586

-- Problem: mo-157586 (statement written in this run, statements/mo-157586.lean)
-- Credit: @julianibarz

namespace OMA.MO157586Proof

variable {G : Type*} [Group G]

/-- The coordinate permutation action on the base of the wreath product. -/
def shift (H : Subgroup G) : G →* MulAut (G ⧸ H → G) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      invFun := fun f x => f (g • x)
      left_inv := by intro f; funext x; simp [smul_smul]
      right_inv := by intro f; funext x; simp [smul_smul]
      map_mul' := by intros; rfl }
  map_one' := by ext f x; simp [MulAut.one_def]
  map_mul' := by
    intro g h
    ext f x
    change f ((g * h)⁻¹ • x) = f (h⁻¹ • (g⁻¹ • x))
    rw [mul_inv_rev, mul_smul]

abbrev Wreath (H : Subgroup G) :=
  SemidirectProduct (G ⧸ H → G) G (shift H)

abbrev root (H : Subgroup G) : G ⧸ H := ((1 : G) : G ⧸ H)

theorem fixes_root (H : Subgroup G) (g : G) : g • root H = root H ↔ g ∈ H := by
  rw [← MulAction.mem_stabilizer_iff, MulAction.stabilizer_quotient]

abbrev project (H : Subgroup G) : Wreath H →* G := SemidirectProduct.rightHom

abbrev middle (H : Subgroup G) : Subgroup (Wreath H) := H.comap (project H)

/-- Evaluation in the distinguished coordinate is multiplicative on the block stabilizer. -/
def evaluate (H : Subgroup G) : middle H →* G where
  toFun w := w.val.left (root H)
  map_one' := rfl
  map_mul' w v := by
    have hw : w.val.right ∈ H := w.property
    have hfix : w.val.right⁻¹ • root H = root H :=
      (fixes_root H _).2 (H.inv_mem hw)
    change w.val.left (root H) * v.val.left (w.val.right⁻¹ • root H) =
      w.val.left (root H) * v.val.left (root H)
    rw [hfix]

def bottom (H : Subgroup G) : Subgroup (Wreath H) :=
  (H.comap (evaluate H)).map (middle H).subtype

theorem mem_bottom (H : Subgroup G) (w : Wreath H) :
    w ∈ bottom H ↔ w.right ∈ H ∧ w.left (root H) ∈ H := by
  constructor
  · rintro ⟨⟨w, hright⟩, hleft, rfl⟩
    exact ⟨hright, hleft⟩
  · rintro ⟨hright, hleft⟩
    exact ⟨⟨w, hright⟩, hleft, rfl⟩

theorem evaluate_surjective (H : Subgroup G) : Function.Surjective (evaluate H) := by
  intro g
  exact ⟨⟨SemidirectProduct.inl (fun _ => g), H.one_mem⟩, rfl⟩

/-- Conjugating a base element by a block mover shifts the coordinate read at the root. -/
theorem conjugate_base (H : Subgroup G) (w : Wreath H) (f : G ⧸ H → G) :
    ((w⁻¹ * SemidirectProduct.inl f * w : Wreath H).left (root H)) =
      (w.left (w.right • root H))⁻¹ * f (w.right • root H) *
        w.left (w.right • root H) := by
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
    SemidirectProduct.mul_right, SemidirectProduct.inv_right,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, mul_one]
  change (w.left (w.right⁻¹⁻¹ • root H))⁻¹ * f (w.right⁻¹⁻¹ • root H) *
    w.left (w.right⁻¹⁻¹ • root H) = _
  rw [inv_inv]

theorem kernel_le_of_moves (H : Subgroup G) {K : Subgroup (Wreath H)}
    (hK : bottom H ≤ K) {w : Wreath H} (hw : w ∈ K) (hm : w.right ∉ H) :
    (project H).ker ≤ K := by
  classical
  have hmove : w.right • root H ≠ root H := fun h => hm ((fixes_root H _).1 h)
  intro v hv
  have hvright : v.right = 1 := hv
  -- Isolate the root coordinate of the arbitrary base element v.
  let f : G ⧸ H → G := fun x => if x = root H then v.left (root H) else 1
  let b : Wreath H := SemidirectProduct.inl f
  have hb : w⁻¹ * b * w ∈ bottom H := by
    rw [mem_bottom]
    constructor
    · have hright : (w⁻¹ * b * w).right = 1 := by simp [b]
      rw [hright]
      exact H.one_mem
    · change (w⁻¹ * SemidirectProduct.inl f * w : Wreath H).left (root H) ∈ H
      have hf : f (w.right • root H) = 1 := if_neg hmove
      rw [conjugate_base, hf, mul_one, inv_mul_cancel]
      exact H.one_mem
  have hbK : b ∈ K := by
    have h := K.mul_mem (K.mul_mem hw (hK hb)) (K.inv_mem hw)
    simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using h
  have hrest : b⁻¹ * v ∈ bottom H := by
    rw [mem_bottom]
    constructor
    · have hright : (b⁻¹ * v).right = 1 := by simp [b, hvright]
      rw [hright]
      exact H.one_mem
    · have hleft : (b⁻¹ * v).left (root H) = 1 := by
        simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
          SemidirectProduct.inv_right, b, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, inv_one, map_one, MulAut.one_apply, Pi.mul_apply]
        simp [f]
      rw [hleft]
      exact H.one_mem
  have h := K.mul_mem hbK (hK hrest)
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using h

theorem map_bottom_project (H : Subgroup G) : (bottom H).map (project H) = H := by
  apply le_antisymm
  · rintro g ⟨w, hw, rfl⟩
    exact ((mem_bottom H w).1 hw).1
  · intro g hg
    refine ⟨SemidirectProduct.inr g, (mem_bottom H _).2 ⟨hg, H.one_mem⟩, rfl⟩

theorem eq_top_of_not_le_middle (H : Subgroup G) (hH : IsCoatom H)
    {K : Subgroup (Wreath H)} (hK : bottom H ≤ K) (hn : ¬ K ≤ middle H) : K = ⊤ := by
  obtain ⟨w, hw, hm⟩ := SetLike.not_le_iff_exists.mp hn
  have hker := kernel_le_of_moves H hK hw hm
  have hmap : H ≤ K.map (project H) := (map_bottom_project H).ge.trans (Subgroup.map_mono hK)
  have htop : K.map (project H) = ⊤ := by
    rcases hH.le_iff.mp hmap with ht | he
    · exact ht
    · have hwm := Subgroup.mem_map_of_mem (project H) hw
      rw [he] at hwm
      exact (hm hwm).elim
  rw [← Subgroup.comap_map_eq_self hker, htop, Subgroup.comap_top]

theorem bottom_restrict (H : Subgroup G) :
    (bottom H).comap (middle H).subtype = H.comap (evaluate H) :=
  Subgroup.comap_map_eq_self_of_injective (middle H).subtype_injective _

theorem bottom_lt_middle (H : Subgroup G) (hH : IsCoatom H) : bottom H < middle H := by
  refine lt_of_le_not_ge (Subgroup.map_subtype_le _) ?_
  intro h
  have ht : (H.comap (evaluate H)) = ⊤ := by
    rw [← bottom_restrict, Subgroup.comap_subtype, Subgroup.subgroupOf_eq_top]
    exact h
  exact (Subgroup.isCoatom_comap_of_surjective (evaluate_surjective H) hH).1 ht

theorem intermediate_eq_middle (H : Subgroup G) (hH : IsCoatom H)
    (K : Subgroup (Wreath H)) (ha : bottom H < K) (hb : K < ⊤) : K = middle H := by
  have hle : K ≤ middle H :=
    not_not.mp fun hn => hb.ne (eq_top_of_not_le_middle H hH ha.le hn)
  have hmax : IsCoatom ((bottom H).comap (middle H).subtype) := by
    rw [bottom_restrict]
    exact Subgroup.isCoatom_comap_of_surjective (evaluate_surjective H) hH
  have hsub : (bottom H).comap (middle H).subtype < K.comap (middle H).subtype := by
    refine lt_of_le_not_ge (Subgroup.comap_mono ha.le) ?_
    intro h
    apply ha.not_ge
    intro w hw
    exact h (x := ⟨w, hle hw⟩) hw
  exact le_antisymm hle (Subgroup.subgroupOf_eq_top.mp (hmax.lt_iff.mp hsub))

end OMA.MO157586Proof

open OMA.S_mo_157586 OMA.MO157586Proof

theorem OMA.solution : type_of% @OMA.S_mo_157586.main := by
  intro I hI
  let : Finite I.ambient := I.finite_ambient
  let J : Inclusion :=
    { ambient := GrpCat.of (Wreath I.lower)
      finite_ambient := Finite.of_equiv _ SemidirectProduct.equivProd.symm
      lower := bottom I.lower }
  have hproj : Function.Surjective (project I.lower) := SemidirectProduct.rightHom_surjective
  have hupper : Relation.EqvGen quotientStep ({ J with lower := middle I.lower } : Inclusion) I :=
    .rel _ _ ⟨project I.lower, hproj, I.lower.ker_le_comap _,
      Subgroup.map_comap_eq_self_of_surjective hproj I.lower⟩
  refine ⟨J, middle I.lower, bottom_lt_middle I.lower hI, ?_, ?_, ?_, hupper⟩
  · exact (Subgroup.isCoatom_comap_of_surjective hproj hI).lt_top
  · exact intermediate_eq_middle I.lower hI
  · refine .trans _ I _ (.rel _ _ ?_) (.symm _ _ hupper)
    change ∃ φ : middle I.lower →* I.ambient, Function.Surjective φ ∧
      φ.ker ≤ (bottom I.lower).comap (middle I.lower).subtype ∧
      ((bottom I.lower).comap (middle I.lower).subtype).map φ = I.lower
    refine ⟨evaluate I.lower, evaluate_surjective I.lower, ?_, ?_⟩
    · rw [bottom_restrict]
      exact I.lower.ker_le_comap _
    · rw [bottom_restrict]
      exact Subgroup.map_comap_eq_self_of_surjective (evaluate_surjective I.lower) I.lower
