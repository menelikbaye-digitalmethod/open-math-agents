import OMAStatements.S_mo_446050

open scoped commutatorElement DirectSum
open Subgroup SemidirectProduct OMA.S_mo_446050

/-! The lower central series and the mixed commutator bound -/

namespace OMA.S_mo_446050.Proof

variable {P : Type*} [Group P]

theorem map_le_bot_of_le {N X : Subgroup P} [N.Normal] (h : X ≤ N) :
    X.map (QuotientGroup.mk' N) = ⊥ := by
  rw [eq_bot_iff, map_le_iff_le_comap]
  change X ≤ (QuotientGroup.mk' N).ker
  rwa [QuotientGroup.ker_mk']

theorem le_of_map_le_bot {N X : Subgroup P} [N.Normal]
    (h : X.map (QuotientGroup.mk' N) = ⊥) : X ≤ N := by
  rw [eq_bot_iff, map_le_iff_le_comap] at h
  change X ≤ (QuotientGroup.mk' N).ker at h
  rwa [QuotientGroup.ker_mk'] at h

theorem three {A B C N : Subgroup P} [N.Normal]
    (h₁ : ⁅⁅B, C⁆, A⁆ ≤ N) (h₂ : ⁅⁅C, A⁆, B⁆ ≤ N) : ⁅⁅A, B⁆, C⁆ ≤ N := by
  apply le_of_map_le_bot
  have h₁' := map_le_bot_of_le h₁
  have h₂' := map_le_bot_of_le h₂
  simp only [map_commutator] at h₁' h₂' ⊢
  exact commutator_commutator_eq_bot_of_rotate h₁' h₂'

/-- Indices start at zero, so term i has weight i + 1. -/
abbrev Series (A : Subgroup P) (i : ℕ) := A.lowerCentralSeries i

theorem weight (A : Subgroup P) [A.Normal] (i j : ℕ) :
    ⁅Series A i, Series A j⁆ ≤ Series A (i + j + 1) := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add]
    change ⁅A, Series A j⁆ ≤ Series A (j + 1)
    rw [commutator_comm A]
    exact le_rfl
  | succ i ih =>
    change ⁅⁅Series A i, A⁆, Series A j⁆ ≤ Series A (i + 1 + j + 1)
    apply three
    · rw [commutator_comm A, commutator_comm _ (Series A i)]
      change ⁅Series A i, Series A (j + 1)⁆ ≤ _
      rw [show i + 1 + j + 1 = i + (j + 1) + 1 by omega]
      exact ih (j + 1)
    · rw [commutator_comm (Series A j)]
      have h := commutator_mono (ih j) (show A ≤ A from le_rfl)
      change _ ≤ Series A (i + j + 1 + 1) at h
      rw [show i + 1 + j + 1 = i + j + 1 + 1 by omega]
      exact h

theorem mixed_base {A B : Subgroup P} [A.Normal] (h : ⁅B, A⁆ ≤ Series A 1)
    (j : ℕ) : ⁅B, Series A j⁆ ≤ Series A (j + 1) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [commutator_comm B]
    change ⁅⁅Series A j, A⁆, B⁆ ≤ Series A (j + 1 + 1)
    apply three
    · rw [commutator_comm A]
      exact (commutator_mono h le_rfl).trans (by
        simpa [Nat.add_comm 1 j] using weight A 1 j)
    · exact commutator_mono ih le_rfl

theorem mixed {A B : Subgroup P} [A.Normal] (h : ⁅B, A⁆ ≤ Series A 1)
    (i j : ℕ) : ⁅Series B i, Series A j⁆ ≤ Series A (i + j + 1) := by
  induction i generalizing j with
  | zero => simpa using mixed_base h j
  | succ i ih =>
    change ⁅⁅Series B i, B⁆, Series A j⁆ ≤ Series A (i + 1 + j + 1)
    apply three
    · rw [commutator_comm _ (Series B i)]
      exact (commutator_mono le_rfl (mixed_base h j)).trans (by
        rw [show i + 1 + j + 1 = i + (j + 1) + 1 by omega]
        exact ih (j + 1))
    · rw [commutator_comm (Series A j), commutator_comm _ B]
      exact (commutator_mono le_rfl (ih j)).trans (by
        rw [show i + 1 + j + 1 = i + j + 1 + 1 by omega]
        exact mixed_base h (i + j + 1))

theorem sup_comm_le {A B C N : Subgroup P} [N.Normal]
    (ha : ⁅A, C⁆ ≤ N) (hb : ⁅B, C⁆ ≤ N) : ⁅A ⊔ B, C⁆ ≤ N := by
  apply le_of_map_le_bot
  rw [map_commutator, Subgroup.map_sup, commutator_eq_bot_iff_le_centralizer, sup_le_iff]
  have ha' := map_le_bot_of_le ha
  have hb' := map_le_bot_of_le hb
  rw [map_commutator, commutator_eq_bot_iff_le_centralizer] at ha' hb'
  exact ⟨ha', hb'⟩

theorem split {A B : Subgroup P} [A.Normal] (htop : A ⊔ B = ⊤)
    (h : ⁅B, A⁆ ≤ Series A 1) (n : ℕ) :
    Series (⊤ : Subgroup P) n = Series A n ⊔ Series B n := by
  induction n with
  | zero => exact htop.symm
  | succ n ih =>
    let N := Series A (n + 1) ⊔ Series B (n + 1)
    have nh : N.Normal := by
      rw [← commutator_top_left_le_iff, ← htop, ← le_normalizer_iff_commutator_le_right]
      apply sup_le
      · rw [le_normalizer_iff_commutator_le_right]
        rw [commutator_comm A]
        refine (sup_comm_le (N := Series A (n + 1)) (commutator_le_left _ _) ?_).trans le_sup_left
        exact (mixed h (n + 1) 0).trans (A.lowerCentralSeries_antitone (by omega))
      · change B ≤ normalizer ((Series A (n + 1) ⊔ Series B (n + 1) : Subgroup P) : Set P)
        apply (le_inf ?_ ?_).trans (normalizer_inf_normalizer_le_normalizer_sup _ _)
        · exact (Series A (n + 1)).normalizer_eq_top ▸ le_top
        · exact B.self_le_normalizer_lowerCentralSeries _
    let : N.Normal := nh
    apply le_antisymm
    · change ⁅Series (⊤ : Subgroup P) n, ⊤⁆ ≤ N
      rw [ih, ← htop]
      apply sup_comm_le
      · rw [commutator_comm]
        apply sup_comm_le
        · rw [commutator_comm]; exact le_sup_left
        · exact (mixed_base h n).trans le_sup_left
      · rw [commutator_comm]
        apply sup_comm_le
        · rw [commutator_comm]; exact (by simpa using mixed h n 0 : ⁅Series B n, A⁆ ≤ _).trans le_sup_left
        · rw [commutator_comm]; exact le_sup_right
    · exact sup_le (lowerCentralSeries_mono _ le_top) (lowerCentralSeries_mono _ le_top)

end OMA.S_mo_446050.Proof

/-! Homogeneous quotient groups and their splitting -/

namespace OMA.S_mo_446050.Proof

variable {K J G H : Type*} [Group K] [Group J] [Group G] [Group H]
variable {f : G →* MulAut H}

theorem pieceClass_surj (K : Type*) [Group K] (n : ℕ) :
    Function.Surjective (pieceClass (K := K) (n := n)) := by
  rintro ⟨_, ⟨x, hx, rfl⟩⟩
  exact ⟨⟨x, hx⟩, rfl⟩

theorem pieceClass_eq {n : ℕ} {x y : L K n} :
    pieceClass x = pieceClass y ↔ (x : K) / (y : K) ∈ L K (n + 1) := by
  rw [← Subtype.coe_inj]
  exact QuotientGroup.eq_iff_div_mem

theorem map_L_le (u : K →* J) (n : ℕ) : (L K n).map u ≤ L J n := by
  rw [map_lowerCentralSeries]
  exact lowerCentralSeries_mono n le_top

def pieceMap (u : K →* J) (n : ℕ) : Piece K n →* Piece J n :=
  ((QuotientGroup.map (L K (n + 1)) (L J (n + 1)) u
      (map_le_iff_le_comap.mp (map_L_le u (n + 1)))).comp
    (Piece K n).subtype).codRestrict (Piece J n) (by
      rintro ⟨_, ⟨x, hx, rfl⟩⟩
      exact ⟨u x, map_L_le u n (mem_map_of_mem u hx), rfl⟩)

@[simp] theorem pieceMap_class (u : K →* J) {n : ℕ} (x : L K n) :
    pieceMap u n (pieceClass x) =
      pieceClass ⟨u x, map_L_le u n (mem_map_of_mem u x.property)⟩ := rfl

theorem inl_action (g : G) (h : H) :
    (inl (φ := f)) (f g h * h⁻¹) = ⁅inr (φ := f) g, inl (φ := f) h⁆ := by
  rw [map_mul, inl_aut, map_inv, map_inv, commutatorElement_def]

abbrev A (f : G →* MulAut H) (n : ℕ) := (L H n).map (inl (φ := f))
abbrev B (f : G →* MulAut H) (n : ℕ) := (L G n).map (inr (φ := f))

theorem A_series (f : G →* MulAut H) (n : ℕ) : A f n = Series (A f 0) n :=
  map_lowerCentralSeries _ _ _

theorem B_series (f : G →* MulAut H) (n : ℕ) : B f n = Series (B f 0) n :=
  map_lowerCentralSeries _ _ _

theorem A_normal (f : G →* MulAut H) (n : ℕ) : (A f n).Normal := by
  rw [A_series]
  have : (A f 0).Normal := by
    change ((⊤ : Subgroup H).map (inl (φ := f))).Normal
    rw [← MonoidHom.range_eq_map, range_inl_eq_ker_rightHom]
    infer_instance
  infer_instance

theorem mixed_start (hf : TrivialOnAbelianization f) : ⁅B f 0, A f 0⁆ ≤ Series (A f 0) 1 := by
  rw [← A_series, commutator_le]
  rintro _ ⟨g, -, rfl⟩ _ ⟨h, -, rfl⟩
  rw [← inl_action]
  exact mem_map_of_mem _ (hf g h)

theorem s_split (hf : TrivialOnAbelianization f) (n : ℕ) :
    L (SemidirectProduct H G f) n = A f n ⊔ B f n := by
  have : (A f 0).Normal := A_normal f 0
  rw [A_series, B_series]
  apply split _ (mixed_start hf)
  rw [eq_top_iff]
  intro x _
  rw [mem_sup_of_normal_left]
  exact ⟨inl x.left, mem_map_of_mem _ (mem_top _),
    inr x.right, mem_map_of_mem _ (mem_top _), inl_left_mul_inr_right _⟩

theorem s_mem_iff (hf : TrivialOnAbelianization f) {n : ℕ} {x : SemidirectProduct H G f} :
    x ∈ L (SemidirectProduct H G f) n ↔ x.left ∈ L H n ∧ x.right ∈ L G n := by
  have : (A f n).Normal := A_normal f n
  rw [s_split hf, mem_sup_of_normal_left]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨g, hg, rfl⟩, rfl⟩
    simpa using And.intro hh hg
  · rintro ⟨hh, hg⟩
    exact ⟨inl x.left, mem_map_of_mem _ hh, inr x.right, mem_map_of_mem _ hg,
      inl_left_mul_inr_right _⟩

theorem action_weight (hf : TrivialOnAbelianization f) {i j : ℕ}
    (g : L G i) (h : L H j) : f g h * (h : H)⁻¹ ∈ L H (i + j + 1) := by
  have : (A f 0).Normal := A_normal f 0
  have hle : ⁅B f i, A f j⁆ ≤ A f (i + j + 1) := by
    rw [A_series f j, B_series, A_series f (i + j + 1)]
    exact mixed (mixed_start hf) i j
  have hm := hle (commutator_mem_commutator (mem_map_of_mem (inr (φ := f)) g.property)
    (mem_map_of_mem (inl (φ := f)) h.property))
  rw [← inl_action] at hm
  obtain ⟨_, hx, he⟩ := hm
  exact inl_injective (φ := f) he ▸ hx

def assembly (f : G →* MulAut H) (n : ℕ) : Piece H n × Piece G n →*
    Piece (SemidirectProduct H G f) n :=
  (pieceMap inl n).coprod (pieceMap inr n)

@[simp] theorem assembly_class (f : G →* MulAut H) {n : ℕ} (h : L H n) (g : L G n) :
    assembly f n (pieceClass h, pieceClass g) =
      pieceClass ⟨(⟨h, g⟩ : SemidirectProduct H G f),
        by
          rw [mk_eq_inl_mul_inr]
          exact (L _ n).mul_mem
            (map_L_le (inl (φ := f)) n (mem_map_of_mem _ h.property))
            (map_L_le (inr (φ := f)) n (mem_map_of_mem _ g.property))⟩ := by
  simp only [assembly, MonoidHom.coprod_apply, pieceMap_class, ← map_mul]
  congr 1
  exact Subtype.ext (mk_eq_inl_mul_inr _ _).symm

noncomputable def assemblyEquiv (hf : TrivialOnAbelianization f) (n : ℕ) :
    Piece H n × Piece G n ≃* Piece (SemidirectProduct H G f) n :=
  MulEquiv.ofBijective (assembly f n) (by
    constructor
    · rw [← MonoidHom.ker_eq_bot_iff]
      apply eq_bot_iff.mpr
      rintro ⟨a, b⟩ hab
      obtain ⟨h, rfl⟩ := pieceClass_surj H n a
      obtain ⟨g, rfl⟩ := pieceClass_surj G n b
      change assembly f n (pieceClass h, pieceClass g) = 1 at hab
      rw [assembly_class, ← map_one (pieceClass (K := SemidirectProduct H G f) (n := n)),
        pieceClass_eq] at hab
      simp only [OneMemClass.coe_one, div_one] at hab
      obtain ⟨hh, hg⟩ := s_mem_iff hf |>.mp hab
      rw [mem_bot, Prod.mk_eq_one, ← map_one (pieceClass (K := H) (n := n)),
        ← map_one (pieceClass (K := G) (n := n)), pieceClass_eq, pieceClass_eq]
      simpa using And.intro hh hg
    · intro c
      obtain ⟨x, rfl⟩ := pieceClass_surj (SemidirectProduct H G f) n c
      obtain ⟨hh, hg⟩ := s_mem_iff hf |>.mp x.property
      refine ⟨(pieceClass ⟨x.val.left, hh⟩, pieceClass ⟨x.val.right, hg⟩), ?_⟩
      rw [assembly_class])

end OMA.S_mo_446050.Proof

/-! Commutators in the homogeneous quotients -/

namespace OMA.S_mo_446050.Proof

variable {K G H : Type*} [Group K] [Group G] [Group H]
variable {f : G →* MulAut H}

def HomogeneousBracket {K : Type*} [Group K] {i j : ℕ}
    (a : Piece K i) (b : Piece K j) (c : Piece K (i + j + 1)) : Prop :=
  ∃ (x : L K i) (y : L K j) (z : L K (i + j + 1)),
    pieceClass x = a ∧ pieceClass y = b ∧ pieceClass z = c ∧
    (z : K) = ⁅(x : K), (y : K)⁆

abbrev modPiece (K : Type*) [Group K] (n : ℕ) := QuotientGroup.mk' (L K (n + 1))

theorem weight_mem {i j : ℕ} {a b : K} (ha : a ∈ L K i) (hb : b ∈ L K j) :
    ⁅a, b⁆ ∈ L K (i + j + 1) :=
  weight ⊤ i j (commutator_mem_commutator ha hb)

theorem central_mod {n : ℕ} {a : K} (ha : a ∈ L K n) (b : K) :
    Commute (modPiece K n a) (modPiece K n b) := by
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator ha (mem_top _))

theorem comm_mul_left_mod {n : ℕ} {a b c : K} (ha : ⁅a, c⁆ ∈ L K n)
    (hb : ⁅b, c⁆ ∈ L K n) :
    modPiece K n ⁅a * b, c⁆ = modPiece K n ⁅a, c⁆ * modPiece K n ⁅b, c⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul]
  simp only [map_mul, map_inv]
  rw [← (central_mod hb a).eq, mul_assoc (modPiece K n ⁅b, c⁆), mul_inv_cancel, mul_one]
  exact (central_mod ha ⁅b, c⁆).symm.eq

theorem comm_mul_right_mod {n : ℕ} {a b c : K} (_hb : ⁅a, b⁆ ∈ L K n)
    (hc : ⁅a, c⁆ ∈ L K n) :
    modPiece K n ⁅a, b * c⁆ = modPiece K n ⁅a, b⁆ * modPiece K n ⁅a, c⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  simp only [map_mul, map_inv, mul_assoc]
  rw [← mul_assoc (modPiece K n b), ← (central_mod hc b).eq, mul_inv_cancel_right]

theorem comm_eq_mod {i j : ℕ} {a a' b b' : K}
    (ha : a ∈ L K i) (hb : b' ∈ L K j)
    (haa : a / a' ∈ L K (i + 1)) (hbb : b / b' ∈ L K (j + 1)) :
    modPiece K (i + j + 1) ⁅a, b⁆ = modPiece K (i + j + 1) ⁅a', b'⁆ := by
  let n := i + j + 1
  have hr : ⁅a, b / b'⁆ ∈ L K (n + 1) := by
    rw [show n + 1 = i + (j + 1) + 1 by dsimp [n]; omega]
    exact weight_mem ha hbb
  have ha' : a' ∈ L K i := by
    have hi := (⊤ : Subgroup K).lowerCentralSeries_antitone (Nat.le_succ i) haa
    simpa using (L K i).mul_mem ((L K i).inv_mem hi) ha
  have hl : ⁅a / a', b'⁆ ∈ L K (n + 1) := by
    rw [show n + 1 = (i + 1) + j + 1 by dsimp [n]; omega]
    exact weight_mem haa hb
  have lower := (⊤ : Subgroup K).lowerCentralSeries_antitone (Nat.le_succ n)
  have h₁ := comm_mul_right_mod (lower hr) (weight_mem ha hb)
  have h₂ := comm_mul_left_mod (lower hl) (weight_mem ha' hb)
  have hr' : modPiece K n ⁅a, b / b'⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hr
  have hl' : modPiece K n ⁅a / a', b'⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hl
  rw [div_mul_cancel, hr', one_mul] at h₁
  rw [div_mul_cancel, hl', one_mul] at h₂
  exact h₁.trans h₂

theorem bracket_unique {i j : ℕ} {a : Piece K i} {b : Piece K j}
    {c d : Piece K (i + j + 1)}
    (hc : HomogeneousBracket a b c) (hd : HomogeneousBracket a b d) : c = d := by
  obtain ⟨x, y, z, hx, hy, rfl, hz⟩ := hc
  obtain ⟨x', y', z', hx', hy', rfl, hz'⟩ := hd
  apply Subtype.ext
  change modPiece K _ (z : K) = modPiece K _ (z' : K)
  rw [hz, hz']
  exact comm_eq_mod x.property y'.property
    (pieceClass_eq.mp (hx.trans hx'.symm)) (pieceClass_eq.mp (hy.trans hy'.symm))

theorem bracket_class {i j : ℕ} (x : L K i) (y : L K j) :
    HomogeneousBracket (pieceClass x) (pieceClass y)
      (pieceClass ⟨⁅(x : K), (y : K)⁆, weight_mem x.property y.property⟩) :=
  ⟨x, y, _, rfl, rfl, rfl, rfl⟩

end OMA.S_mo_446050.Proof

/-! The Lie ring on the direct sum -/

namespace OMA.S_mo_446050.Proof

variable {K : Type*} [Group K]

noncomputable def gradedBracket {i j : ℕ} (a : Piece K i) (b : Piece K j) :
    Piece K (i + j + 1) :=
  Classical.choose (show ∃ c, HomogeneousBracket a b c from by
    obtain ⟨x, rfl⟩ := pieceClass_surj K i a
    obtain ⟨y, rfl⟩ := pieceClass_surj K j b
    exact ⟨_, bracket_class x y⟩)

theorem gradedBracket_graph {i j : ℕ} (a : Piece K i) (b : Piece K j) :
    HomogeneousBracket a b (gradedBracket a b) :=
  Classical.choose_spec _

@[simp] theorem gradedBracket_class {i j : ℕ} (a : L K i) (b : L K j) :
    gradedBracket (pieceClass a) (pieceClass b) =
      pieceClass ⟨⁅(a : K), (b : K)⁆, weight_mem a.property b.property⟩ :=
  bracket_unique (gradedBracket_graph _ _) (bracket_class a b)

theorem gradedBracket_mul_left {i j : ℕ} (a b : Piece K i) (c : Piece K j) :
    gradedBracket (a * b) c = gradedBracket a c * gradedBracket b c := by
  obtain ⟨x, rfl⟩ := pieceClass_surj K i a
  obtain ⟨y, rfl⟩ := pieceClass_surj K i b
  obtain ⟨z, rfl⟩ := pieceClass_surj K j c
  simp only [← map_mul pieceClass, gradedBracket_class]
  apply Subtype.ext
  change modPiece K _ ⁅(x : K) * (y : K), (z : K)⁆ =
    modPiece K _ ⁅(x : K), (z : K)⁆ * modPiece K _ ⁅(y : K), (z : K)⁆
  exact comm_mul_left_mod (weight_mem x.property z.property) (weight_mem y.property z.property)

theorem gradedBracket_mul_right {i j : ℕ} (a : Piece K i) (b c : Piece K j) :
    gradedBracket a (b * c) = gradedBracket a b * gradedBracket a c := by
  obtain ⟨x, rfl⟩ := pieceClass_surj K i a
  obtain ⟨y, rfl⟩ := pieceClass_surj K j b
  obtain ⟨z, rfl⟩ := pieceClass_surj K j c
  simp only [← map_mul pieceClass, gradedBracket_class]
  apply Subtype.ext
  change modPiece K _ ⁅(x : K), (y : K) * (z : K)⁆ =
    modPiece K _ ⁅(x : K), (y : K)⁆ * modPiece K _ ⁅(x : K), (z : K)⁆
  exact comm_mul_right_mod (weight_mem x.property y.property) (weight_mem x.property z.property)

theorem gradedBracket_one_left {i j : ℕ} (b : Piece K j) :
    gradedBracket (1 : Piece K i) b = 1 := by
  have h := gradedBracket_mul_left (1 : Piece K i) 1 b
  rw [one_mul, eq_comm, mul_eq_left] at h
  exact h

theorem gradedBracket_one_right {i j : ℕ} (a : Piece K i) :
    gradedBracket a (1 : Piece K j) = 1 := by
  have h := gradedBracket_mul_right a (1 : Piece K j) 1
  rw [one_mul, eq_comm, mul_eq_left] at h
  exact h

noncomputable def gradedBilin (K : Type*) [Group K] (i j : ℕ) :
    AddPiece K i →+ AddPiece K j →+ AddPiece K (i + j + 1) where
  toFun a :=
    { toFun := fun b => gradedBracket a b
      map_zero' := gradedBracket_one_right a
      map_add' := gradedBracket_mul_right a }
  map_zero' := AddMonoidHom.ext gradedBracket_one_left
  map_add' a b := AddMonoidHom.ext (gradedBracket_mul_left a b)

section Extend

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
variable {A : ι → Type*} {B : κ → Type*} {C : Type*}
variable [∀ i, AddCommGroup (A i)] [∀ j, AddCommGroup (B j)] [AddCommGroup C]

def extendBilin (b : ∀ i j, A i →+ B j →+ C) : (⨁ i, A i) →+ (⨁ j, B j) →+ C :=
  DirectSum.toAddMonoid fun i =>
    { toFun := fun x => DirectSum.toAddMonoid (fun j => b i j x)
      map_zero' := by
        apply DirectSum.addHom_ext
        intro j y
        simp
      map_add' x y := by
        apply DirectSum.addHom_ext
        intro j z
        simp }

@[simp] theorem extendBilin_of (b : ∀ i j, A i →+ B j →+ C) (i : ι) (j : κ) (x : A i) (y : B j) :
    extendBilin b (DirectSum.of A i x) (DirectSum.of B j y) = b i j x y := by
  rw [extendBilin, DirectSum.toAddMonoid_of]
  exact DirectSum.toAddMonoid_of _ _ _

end Extend

noncomputable def totalBracket (K : Type*) [Group K] :
    GradedAdd K →+ GradedAdd K →+ GradedAdd K :=
  extendBilin fun i j =>
    { toFun := fun a => (DirectSum.of (AddPiece K) (i + j + 1)).comp (gradedBilin K i j a)
      map_zero' := AddMonoidHom.ext (fun x => by simp)
      map_add' a b := AddMonoidHom.ext (fun x => by simp) }

@[simp] theorem totalBracket_class {i j : ℕ} (x : L K i) (y : L K j) :
    totalBracket K (homogeneousClass (Additive.ofMul x)) (homogeneousClass (Additive.ofMul y)) =
      homogeneousClass (Additive.ofMul
        (⟨⁅(x : K), (y : K)⁆, weight_mem x.property y.property⟩ : L K (i + j + 1))) := by
  change extendBilin _ (DirectSum.of (AddPiece K) i (Additive.ofMul (pieceClass x)))
    (DirectSum.of (AddPiece K) j (Additive.ofMul (pieceClass y))) = _
  rw [extendBilin_of]
  change DirectSum.of (AddPiece K) (i+j+1)
    (Additive.ofMul (gradedBracket (pieceClass x) (pieceClass y))) = _
  rw [gradedBracket_class]
  rfl

theorem homogeneousClass_reindex {i j : ℕ} (e : i = j) (x : K) (hx : x ∈ L K i) :
    homogeneousClass (Additive.ofMul (⟨x, hx⟩ : L K i)) =
      homogeneousClass (Additive.ofMul (⟨x, e ▸ hx⟩ : L K j)) := by
  cases e
  rfl

theorem component_rep (K : Type*) [Group K] (i : ℕ) (a : AddPiece K i) :
    ∃ x : L K i, homogeneousClass (Additive.ofMul x) = DirectSum.of (AddPiece K) i a := by
  obtain ⟨x, hx⟩ := pieceClass_surj K i a.toMul
  exact ⟨x, congrArg (fun b : Piece K i => DirectSum.of (AddPiece K) i (Additive.ofMul b)) hx⟩

theorem totalBracket_skew (x y : GradedAdd K) :
    totalBracket K x y + totalBracket K y x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, AddMonoidHom.add_apply]
    calc
      _ = (totalBracket K a y + totalBracket K y a) +
          (totalBracket K b y + totalBracket K y b) := by abel
      _ = 0 := by rw [ha, hb, add_zero]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add b c hb hc =>
      simp only [map_add, AddMonoidHom.add_apply]
      calc
        _ = (totalBracket K (DirectSum.of (AddPiece K) i a) b +
              totalBracket K b (DirectSum.of (AddPiece K) i a)) +
            (totalBracket K (DirectSum.of (AddPiece K) i a) c +
              totalBracket K c (DirectSum.of (AddPiece K) i a)) := by abel
        _ = 0 := by rw [hb, hc, add_zero]
    | of j b =>
      obtain ⟨x, hx⟩ := component_rep K i a
      obtain ⟨y, hy⟩ := component_rep K j b
      rw [← hx, ← hy, totalBracket_class, totalBracket_class,
        homogeneousClass_reindex (show j + i + 1 = i + j + 1 by omega)]
      rw [← map_add, ← map_zero (homogeneousClass (K := K) (i := i+j+1))]
      apply congrArg (homogeneousClass (K := K) (i := i+j+1))
      apply Subtype.ext
      change ⁅(x : K), (y : K)⁆ * ⁅(y : K), (x : K)⁆ = 1
      rw [← commutatorElement_inv (x : K), mul_inv_cancel]


theorem totalBracket_self (x : GradedAdd K) : totalBracket K x x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    obtain ⟨x, hx⟩ := component_rep K i a
    rw [← hx, totalBracket_class, ← map_zero (homogeneousClass (K := K) (i := i+i+1))]
    apply congrArg (homogeneousClass (K := K) (i := i+i+1))
    exact Subtype.ext (commutatorElement_self _)
  | add x y hx hy =>
    simp only [map_add, AddMonoidHom.add_apply]
    calc
      _ = (totalBracket K x x + totalBracket K y y) +
          (totalBracket K x y + totalBracket K y x) := by abel
      _ = 0 := by rw [hx, hy, totalBracket_skew, add_zero, add_zero]

noncomputable def jacobiSum (K : Type*) [Group K] (x y z : GradedAdd K) : GradedAdd K :=
  totalBracket K (totalBracket K x y) z +
    totalBracket K (totalBracket K y z) x +
    totalBracket K (totalBracket K z x) y

theorem jacobiSum_rotate (x y z : GradedAdd K) :
    jacobiSum K x y z = jacobiSum K y z x := by unfold jacobiSum; abel

theorem jacobiSum_add (x x' y z : GradedAdd K) :
    jacobiSum K (x + x') y z = jacobiSum K x y z + jacobiSum K x' y z := by
  simp only [jacobiSum, map_add, AddMonoidHom.add_apply]
  abel

theorem hall_conj_mod {i j k : ℕ} {x y z : K} (hx : x ∈ L K i)
    (hy : y ∈ L K j) (hz : z ∈ L K k) :
    modPiece K (i + j + 1 + k + 1) ⁅⁅x, y⁆, y * z * y⁻¹⁆ =
      modPiece K (i + j + 1 + k + 1) ⁅⁅x, y⁆, z⁆ := by
  apply comm_eq_mod (weight_mem hx hy) hz
  · simp
  · rw [div_eq_mul_inv, ← commutatorElement_def, ← commutatorElement_inv z y]
    exact (L K (k+1)).inv_mem (commutator_mem_commutator hz (mem_top y))

theorem jacobiSum_class {i j k : ℕ} (x : L K i) (y : L K j) (z : L K k) :
    jacobiSum K (homogeneousClass (Additive.ofMul x)) (homogeneousClass (Additive.ofMul y))
      (homogeneousClass (Additive.ofMul z)) = 0 := by
  unfold jacobiSum
  simp only [totalBracket_class]
  rw [homogeneousClass_reindex (show j + k + 1 + i + 1 = i + j + 1 + k + 1 by omega),
    homogeneousClass_reindex (show k + i + 1 + j + 1 = i + j + 1 + k + 1 by omega), ← map_add,
    ← map_add]
  let n := i + j + 1 + k + 1
  change DirectSum.of (AddPiece K) n (Additive.ofMul (pieceClass _)) = 0
  rw [← map_zero (DirectSum.of (AddPiece K) n)]
  apply congrArg (DirectSum.of (AddPiece K) n)
  apply Subtype.ext
  change modPiece K n (⁅⁅(x : K), (y : K)⁆, (z : K)⁆ * ⁅⁅(y : K), (z : K)⁆, (x : K)⁆ *
    ⁅⁅(z : K), (x : K)⁆, (y : K)⁆) = 1
  have hyz := hall_conj_mod y.property z.property x.property
  have hzx := hall_conj_mod z.property x.property y.property
  rw [show j + k + 1 + i + 1 = n by dsimp [n]; omega] at hyz
  rw [show k + i + 1 + j + 1 = n by dsimp [n]; omega] at hzx
  simp only [map_mul]
  rw [← hall_conj_mod x.property y.property z.property, ← hyz, ← hzx,
    ← map_mul, ← map_mul, commutatorElement_commutatorElement_conj_mul, map_one]

theorem jacobiSum_zero (x y z : GradedAdd K) : jacobiSum K x y z = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp [jacobiSum]
  | add a b ha hb => rw [jacobiSum_add, ha, hb, add_zero]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp [jacobiSum]
    | add b c hb hc =>
      rw [jacobiSum_rotate, jacobiSum_add]
      rw [jacobiSum_rotate b, jacobiSum_rotate z, hb, jacobiSum_rotate c, jacobiSum_rotate z, hc,
        add_zero]
    | of j b =>
      induction z using DirectSum.induction_on with
      | zero => simp [jacobiSum]
      | add c d hc hd =>
        rw [jacobiSum_rotate, jacobiSum_rotate (DirectSum.of (AddPiece K) j b), jacobiSum_add]
        rw [jacobiSum_rotate c, jacobiSum_rotate d, hc, hd, add_zero]
      | of k c =>
        obtain ⟨x, hx⟩ := component_rep K i a
        obtain ⟨y, hy⟩ := component_rep K j b
        obtain ⟨z, hz⟩ := component_rep K k c
        rw [← hx, ← hy, ← hz]
        exact jacobiSum_class x y z

theorem bracket_leibniz (x y z : GradedAdd K) :
    totalBracket K x (totalBracket K y z) =
      totalBracket K (totalBracket K x y) z + totalBracket K y (totalBracket K x z) := by
  have hxy := eq_neg_of_add_eq_zero_left (totalBracket_skew x (totalBracket K y z))
  have hzx : totalBracket K (totalBracket K z x) y = totalBracket K y (totalBracket K x z) := by
    rw [eq_neg_of_add_eq_zero_left (totalBracket_skew z x), map_neg, AddMonoidHom.neg_apply,
      eq_neg_of_add_eq_zero_left (totalBracket_skew (totalBracket K x z) y), neg_neg]
  apply eq_of_sub_eq_zero
  calc
    _ = -(jacobiSum K x y z) := by rw [hxy, ← hzx]; unfold jacobiSum; abel
    _ = 0 := by rw [jacobiSum_zero, neg_zero]

noncomputable instance lowerCentralLieRing (K : Type*) [Group K] : LieRing (AssociatedGraded K) where
  toAddCommGroup := (inferInstance : AddCommGroup (GradedAdd K))
  bracket x y := totalBracket K x y
  add_lie x y z := DFunLike.congr_fun ((totalBracket K).map_add x y) z
  lie_add x y z := (totalBracket K x).map_add y z
  lie_self := totalBracket_self
  leibniz_lie := bracket_leibniz

theorem realizesLowerCentralBracket (K : Type*) [Group K] :
    IsLowerCentralLieRing K (lowerCentralLieRing K) := by
  refine ⟨rfl, ?_⟩
  intro i j x y
  exact ⟨⟨_, weight_mem x.property y.property⟩, rfl, totalBracket_class x y⟩

end OMA.S_mo_446050.Proof

/-! The induced derivation action and the graded Lie isomorphism -/

namespace OMA.S_mo_446050.Proof

variable {K J G H : Type*} [Group K] [Group J] [Group G] [Group H]
variable {f : G →* MulAut H}

def gradedMapAdd (u : K →* J) : GradedAdd K →+ GradedAdd J :=
  DFinsupp.mapRange.addMonoidHom (fun n => (pieceMap u n).toAdditive)

noncomputable def gradedMap (u : K →* J) : AssociatedGraded K →+ AssociatedGraded J :=
  gradedMapAdd u

@[simp] theorem gradedMapAdd_of (u : K →* J) (i : ℕ) (a : AddPiece K i) :
    gradedMapAdd u (DirectSum.of (AddPiece K) i a) =
      DirectSum.of (AddPiece J) i ((pieceMap u i).toAdditive a) :=
  DFinsupp.mapRange_single (hf := fun n => ((pieceMap u n).toAdditive).map_zero)

@[simp] theorem gradedMapAdd_class (u : K →* J) {i : ℕ} (x : L K i) :
    gradedMapAdd u (homogeneousClass (Additive.ofMul x)) =
      homogeneousClass (Additive.ofMul ⟨u x, map_L_le u i (mem_map_of_mem u x.property)⟩) := by
  change gradedMapAdd u (DirectSum.of (AddPiece K) i (Additive.ofMul (pieceClass x))) = _
  rw [gradedMapAdd_of]
  exact congrArg (fun a : Piece J i => DirectSum.of (AddPiece J) i (Additive.ofMul a))
    (pieceMap_class u x)

theorem gradedMapAdd_bracket (u : K →* J) (x y : GradedAdd K) :
    gradedMapAdd u (totalBracket K x y) = totalBracket J (gradedMapAdd u x) (gradedMapAdd u y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, AddMonoidHom.add_apply, ha, hb]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add b c hb hc => simp only [map_add, hb, hc]
    | of j b =>
      obtain ⟨x, hx⟩ := component_rep K i a
      obtain ⟨y, hy⟩ := component_rep K j b
      rw [← hx, ← hy, totalBracket_class, gradedMapAdd_class, gradedMapAdd_class, gradedMapAdd_class,
        totalBracket_class]
      apply congrArg (fun a : L J (i+j+1) => homogeneousClass (Additive.ofMul a))
      exact Subtype.ext (map_commutatorElement u (x : K) (y : K))

@[simp] theorem gradedMap_lie (u : K →* J) (x y : AssociatedGraded K) :
    gradedMap u ⁅x, y⁆ = ⁅gradedMap u x, gradedMap u y⁆ :=
  gradedMapAdd_bracket u x y

noncomputable def totalAssembly (f : G →* MulAut H) :
    AssociatedGraded H × AssociatedGraded G →+ AssociatedGraded (SemidirectProduct H G f) :=
  (gradedMap (inl (φ := f))).coprod (gradedMap (inr (φ := f)))

theorem totalAssembly_eval (f : G →* MulAut H) (n : ℕ)
    (x : GradedAdd H) (y : GradedAdd G) :
    (show GradedAdd (SemidirectProduct H G f) from totalAssembly f (x, y)) n =
      Additive.ofMul (assembly f n ((x n).toMul, (y n).toMul)) := rfl

noncomputable def totalAssemblyEquiv (hf : TrivialOnAbelianization f) :
    AssociatedGraded H × AssociatedGraded G ≃+ AssociatedGraded (SemidirectProduct H G f) :=
  AddEquiv.ofBijective (totalAssembly f) (by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ h
      have coords (n : ℕ) :
          (Additive.toMul ((show GradedAdd H from a) n),
            Additive.toMul ((show GradedAdd G from b) n)) =
          (Additive.toMul ((show GradedAdd H from c) n),
            Additive.toMul ((show GradedAdd G from d) n)) := by
        apply (assemblyEquiv hf n).injective
        exact congrArg (fun z : GradedAdd (SemidirectProduct H G f) => (z n).toMul) h
      exact Prod.ext (DirectSum.ext (fun n => congrArg Prod.fst (coords n)))
        (DirectSum.ext (fun n => congrArg Prod.snd (coords n)))
    · intro z
      let u (n : ℕ) (a : AddPiece (SemidirectProduct H G f) n) :=
        (assemblyEquiv hf n).symm a.toMul
      let x : GradedAdd H := DFinsupp.mapRange (fun n a => Additive.ofMul ((u n a).1))
        (fun n => congrArg Prod.fst ((assemblyEquiv hf n).symm.map_one)) z
      let y : GradedAdd G := DFinsupp.mapRange (fun n a => Additive.ofMul ((u n a).2))
        (fun n => congrArg Prod.snd ((assemblyEquiv hf n).symm.map_one)) z
      refine ⟨(x,y), DirectSum.ext (fun n => ?_)⟩
      rw [totalAssembly_eval]
      exact (assemblyEquiv hf n).apply_symm_apply ((show GradedAdd (SemidirectProduct H G f) from z) n))

@[simp] theorem totalAssemblyEquiv_apply (hf : TrivialOnAbelianization f)
    (x : AssociatedGraded H) (y : AssociatedGraded G) :
    totalAssemblyEquiv hf (x,y) = gradedMap (inl (φ := f)) x + gradedMap (inr (φ := f)) y :=
  rfl

theorem totalAssembly_of (f : G →* MulAut H) (n : ℕ) (a : AddPiece H n) (b : AddPiece G n) :
    totalAssembly f (DirectSum.of (AddPiece H) n a, DirectSum.of (AddPiece G) n b) =
      DirectSum.of (AddPiece (SemidirectProduct H G f)) n (Additive.ofMul (assembly f n (a.toMul,b.toMul))) := by
  change gradedMapAdd (inl (φ := f)) (DirectSum.of _ n a) +
    gradedMapAdd (inr (φ := f)) (DirectSum.of _ n b) = _
  rw [gradedMapAdd_of, gradedMapAdd_of]
  exact (map_add (DirectSum.of (AddPiece (SemidirectProduct H G f)) n) _ _).symm

theorem totalAssembly_proj (f : G →* MulAut H) (x : AssociatedGraded H) (y : AssociatedGraded G) :
    gradedMap (rightHom (φ := f)) (totalAssembly f (x,y)) = y := by
  apply DirectSum.ext
  intro n
  change (pieceMap (rightHom (φ := f)) n).toAdditive
    ((show GradedAdd (SemidirectProduct H G f) from totalAssembly f (x,y)) n) =
      (show GradedAdd G from y) n
  refine (congrArg ((pieceMap (rightHom (φ := f)) n).toAdditive) (totalAssembly_eval f n x y)).trans ?_
  let a := ((show GradedAdd H from x) n).toMul
  let b := ((show GradedAdd G from y) n).toMul
  change pieceMap (rightHom (φ := f)) n (assembly f n (a,b)) = b
  obtain ⟨h, hh⟩ := pieceClass_surj H n a
  obtain ⟨g, hg⟩ := pieceClass_surj G n b
  rw [← hh, ← hg, assembly_class, pieceMap_class]
  rfl

theorem gradedMap_inl_injective (hf : TrivialOnAbelianization f) :
    Function.Injective (gradedMap (inl (φ := f))) := by
  intro x y h
  apply congrArg Prod.fst ((totalAssemblyEquiv hf).injective (show
    totalAssemblyEquiv hf (x,0) = totalAssemblyEquiv hf (y,0) by simpa only
      [totalAssemblyEquiv_apply, map_zero, add_zero] using h))

noncomputable def infinitesimalAction (hf : TrivialOnAbelianization f) (g : AssociatedGraded G) :
    AssociatedGraded H →+ AssociatedGraded H :=
  ((AddMonoidHom.fst _ _).comp (totalAssemblyEquiv hf).symm.toAddMonoidHom).comp
    ((totalBracket _ (gradedMap (inr (φ := f)) g)).comp (gradedMap (inl (φ := f))))

theorem action_ambient (hf : TrivialOnAbelianization f)
    (g : AssociatedGraded G) (h : AssociatedGraded H) :
    gradedMap (inl (φ := f)) (infinitesimalAction hf g h) =
      ⁅gradedMap (inr (φ := f)) g, gradedMap (inl (φ := f)) h⁆ := by
  let c := ⁅gradedMap (inr (φ := f)) g, gradedMap (inl (φ := f)) h⁆
  let p := (totalAssemblyEquiv hf).symm c
  have he : totalAssembly f p = c := (totalAssemblyEquiv hf).apply_symm_apply c
  have p0 : p.2 = 0 := by
    have hi : gradedMap (rightHom (φ := f)) (gradedMap (inl (φ := f)) h) = 0 := by
      have hp := totalAssembly_proj f h 0
      change gradedMap (rightHom (φ := f))
        (gradedMap (inl (φ := f)) h + gradedMap (inr (φ := f)) 0) = 0 at hp
      simpa only [map_zero, add_zero] using hp
    rw [← totalAssembly_proj f p.1 p.2]
    change gradedMap (rightHom (φ := f)) (totalAssembly f p) = 0
    rw [he]
    simp only [c, gradedMap_lie, hi, lie_zero]
  change gradedMap (inl (φ := f)) p.1 = c
  simpa only [totalAssemblyEquiv_apply, p0, map_zero, add_zero] using
    (show totalAssemblyEquiv hf (p.1,p.2) = c from he)

noncomputable def gradeDerivation (hf : TrivialOnAbelianization f) (g : AssociatedGraded G) :
    LieDerivation ℤ (AssociatedGraded H) (AssociatedGraded H) where
  toLinearMap := (infinitesimalAction hf g).toIntLinearMap
  leibniz' a b := by
    change infinitesimalAction hf g ⁅a,b⁆ =
      ⁅a,infinitesimalAction hf g b⁆ - ⁅b,infinitesimalAction hf g a⁆
    apply gradedMap_inl_injective hf
    simp only [map_sub, gradedMap_lie, action_ambient]
    rw [leibniz_lie, ← lie_skew ⁅gradedMap (inr (φ := f)) g, gradedMap (inl (φ := f)) a⁆]
    abel

@[simp] theorem gradeDerivation_apply (hf : TrivialOnAbelianization f)
    (g : AssociatedGraded G) (h : AssociatedGraded H) :
    gradeDerivation hf g h = infinitesimalAction hf g h := rfl

noncomputable def gradeAction (hf : TrivialOnAbelianization f) :
    AssociatedGraded G →ₗ⁅ℤ⁆ LieDerivation ℤ (AssociatedGraded H) (AssociatedGraded H) where
  toLinearMap :=
    (show AssociatedGraded G →+ LieDerivation ℤ (AssociatedGraded H) (AssociatedGraded H) from
      { toFun := gradeDerivation hf
        map_zero' := by
          ext h
          apply gradedMap_inl_injective hf
          simp only [gradeDerivation_apply, action_ambient, map_zero, zero_lie, LieDerivation.zero_apply]
        map_add' := by
          intro a b
          ext h
          apply gradedMap_inl_injective hf
          simp only [LieDerivation.add_apply, gradeDerivation_apply, action_ambient, map_add,
            add_lie] }).toIntLinearMap
  map_lie' := by
    intro x y
    change gradeDerivation hf ⁅x,y⁆ = ⁅gradeDerivation hf x, gradeDerivation hf y⁆
    ext h
    apply gradedMap_inl_injective hf
    simp only [LieDerivation.commutator_apply, gradeDerivation_apply, action_ambient, map_sub,
      gradedMap_lie]
    rw [leibniz_lie]
    abel

@[simp] theorem gradeAction_apply (hf : TrivialOnAbelianization f)
    (g : AssociatedGraded G) (h : AssociatedGraded H) :
    gradeAction hf g h = infinitesimalAction hf g h := rfl

theorem gradeAction_spec (hf : TrivialOnAbelianization f) :
    IsInducedAction f (gradeAction hf) := by
  intro i j x y
  let z : L H (i + j + 1) := ⟨f x y * (y : H)⁻¹, action_weight hf x y⟩
  refine ⟨z, rfl, ?_⟩
  apply gradedMap_inl_injective hf
  change gradedMap (inl (φ := f))
    (infinitesimalAction hf (homogeneousClass (Additive.ofMul x)) (homogeneousClass (Additive.ofMul y))) = _
  refine (action_ambient hf _ _).trans ?_
  change totalBracket _ (gradedMapAdd (inr (φ := f)) (homogeneousClass (Additive.ofMul x)))
    (gradedMapAdd (inl (φ := f)) (homogeneousClass (Additive.ofMul y))) =
      gradedMapAdd (inl (φ := f)) (homogeneousClass (Additive.ofMul z))
  rw [gradedMapAdd_class, gradedMapAdd_class, gradedMapAdd_class, totalBracket_class]
  apply congrArg (fun a : L (SemidirectProduct H G f) (i+j+1) => homogeneousClass (Additive.ofMul a))
  apply Subtype.ext
  exact (inl_action (f := f) (x : G) (y : H)).symm

noncomputable def splitLieEquiv (hf : TrivialOnAbelianization f) :
    LieAlgebra.SemiDirectSum (AssociatedGraded H) (AssociatedGraded G) (gradeAction hf) ≃ₗ⁅ℤ⁆
      AssociatedGraded (SemidirectProduct H G f) where
  __ := (LieAlgebra.SemiDirectSum.toProdl (gradeAction hf)).trans
    (totalAssemblyEquiv hf).toIntLinearEquiv
  map_lie' := by
    intro x y
    change totalAssemblyEquiv hf
      (⁅x.left,y.left⁆ + gradeAction hf x.right y.left - gradeAction hf y.right x.left,
        ⁅x.right,y.right⁆) =
      ⁅totalAssemblyEquiv hf (x.left,x.right),totalAssemblyEquiv hf (y.left,y.right)⁆
    simp only [totalAssemblyEquiv_apply, map_add, map_sub, gradedMap_lie,
      gradeAction_apply, action_ambient, add_lie, lie_add]
    rw [← lie_skew (gradedMap (inl (φ := f)) x.left) (gradedMap (inr (φ := f)) y.right)]
    abel

theorem splitLieEquiv_degree (hf : TrivialOnAbelianization f) (n : ℕ) :
    (splitLieEquiv hf) '' {x | x.left ∈ Set.range (DirectSum.of (AddPiece H) n) ∧
              x.right ∈ Set.range (DirectSum.of (AddPiece G) n)} =
            Set.range (DirectSum.of (AddPiece (SemidirectProduct H G f)) n) := by
  ext z
  constructor
  · rintro ⟨x, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
    refine ⟨_, (totalAssembly_of f n a b).symm.trans ?_⟩
    exact congrArg (totalAssembly f) (Prod.ext ha hb)
  · rintro ⟨c, rfl⟩
    obtain ⟨⟨a,b⟩, hab⟩ := (assemblyEquiv hf n).surjective c.toMul
    refine ⟨⟨DirectSum.of (AddPiece H) n (Additive.ofMul a),
      DirectSum.of (AddPiece G) n (Additive.ofMul b)⟩, ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩, ?_⟩
    change totalAssembly f (DirectSum.of (AddPiece H) n (Additive.ofMul a),
      DirectSum.of (AddPiece G) n (Additive.ofMul b)) = _
    rw [totalAssembly_of]
    exact congrArg (fun x => DirectSum.of (AddPiece (SemidirectProduct H G f)) n (Additive.ofMul x)) hab

theorem graded_lie_splits (hf : TrivialOnAbelianization f) : GradedLieSplits f := by
  let S := SemidirectProduct H G f
  exact ⟨lowerCentralLieRing H, lowerCentralLieRing G, lowerCentralLieRing S,
    realizesLowerCentralBracket H, realizesLowerCentralBracket G, realizesLowerCentralBracket S,
    gradeAction hf, gradeAction_spec hf, splitLieEquiv hf, splitLieEquiv_degree hf⟩

end OMA.S_mo_446050.Proof

theorem OMA.solution : type_of% @OMA.S_mo_446050.main := by
  intro G H _ _ f hf _ _
  exact OMA.S_mo_446050.Proof.graded_lie_splits hf
