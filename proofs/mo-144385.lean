import OMAStatements.S_mo_144385


open CategoryTheory CategoryTheory.Limits Order Set TopologicalSpace

namespace Research144385

private abbrev alex {E : Type*} (r : E → E → Prop) : TopologicalSpace E where
  IsOpen U := ∀ x y, r x y → x ∈ U → y ∈ U
  isOpen_univ := by simp
  isOpen_inter := by
    intro U V hU hV x y h xy
    exact ⟨hU x y h xy.1, hV x y h xy.2⟩
  isOpen_sUnion := by
    intro S hS x y h hx
    obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.1 hx
    exact Set.mem_sUnion.2 ⟨U, hU, hS U hU x y h hxU⟩

private abbrev O {E : Type*} (r : E → E → Prop) := @Opens E (alex r)

private theorem oExt {E : Type*} {r : E → E → Prop} {U V : O r}
    (h : (U : Set E) = (V : Set E)) : U = V :=
  @Opens.ext E (alex r) U V h

private theorem oUpper {E : Type*} {r : E → E → Prop} (U : O r) :
    ∀ x y, r x y → x ∈ (U : Set E) → y ∈ (U : Set E) :=
  @Opens.isOpen E (alex r) U

private noncomputable def finiteFrameHom {M N : Type*} [Frame M] [Frame N] [Finite M]
    (m : M → N) (hto : m ⊤ = ⊤) (hbo : m ⊥ = ⊥)
    (hinf : ∀ U V, m (U ⊓ V) = m U ⊓ m V)
    (hsup : ∀ U V, m (U ⊔ V) = m U ⊔ m V) : FrameHom M N := by
  refine ⟨⟨⟨m, hinf⟩, hto⟩, ?_⟩
  intro S
  change m (sSup S) = sSup (m '' S)
  induction S, (Set.toFinite S) using Set.Finite.induction_on with
  | empty => simpa using hbo
  | @insert x S _ _ ih => rw [sSup_insert, Set.image_insert_eq, sSup_insert, hsup, ih]

private def rX (x y : Fin 2) : Prop := x = 0 ∧ y = 1
private def rX' (_ _ : Fin 2) : Prop := False
private def rB (x y : Fin 3) : Prop := x < y
private def rA (x y : Fin 3) : Prop := x ≠ 2 ∧ y = 2
private def rC (x y : Fin 3) : Prop := x = 1 ∧ y = 2
private def p (x : Fin 3) : Fin 2 := if x = 0 then 0 else 1

private theorem pb : ∀ x y, rB x y → rX (p x) (p y) ∨ p x = p y := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [rB, p, rX]

private theorem pa : ∀ x y, rA x y → rX (p x) (p y) ∨ p x = p y := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all [rA, p, rX]

private theorem pc : ∀ x y, rC x y → p x = p y := by
  intro x y h
  obtain ⟨rfl, rfl⟩ := h
  decide

private def preimageWeak {E F : Type*} {r : E → E → Prop} {s : F → F → Prop}
    (m : E → F) (hm : ∀ x y, r x y → s (m x) (m y) ∨ m x = m y) :
    FrameHom (O s) (O r) := by
  letI : TopologicalSpace E := alex r
  letI : TopologicalSpace F := alex s
  let k : ContinuousMap E F := ⟨m, continuous_def.2 (by
    intro U hU
    change ∀ x y, s x y → x ∈ U → y ∈ U at hU
    change ∀ x y, r x y → m x ∈ U → m y ∈ U
    intro x y hxy hx
    rcases hm x y hxy with hr | he
    · exact hU _ _ hr hx
    · rwa [← he])⟩
  exact Opens.comap k

private noncomputable def gF : Frm.of (O rX) ⟶ Frm.of (O rX') :=
  Frm.ofHom (preimageWeak id fun _ _ h => h.elim)
private noncomputable def bF : Frm.of (O rX) ⟶ Frm.of (O rB) :=
  Frm.ofHom (preimageWeak p pb)
private noncomputable def aF : Frm.of (O rX) ⟶ Frm.of (O rA) :=
  Frm.ofHom (preimageWeak p pa)
private noncomputable def fF : Frm.of (O rB) ⟶ Frm.of (O rA) :=
  Frm.ofHom (preimageWeak id fun x y h => by
    obtain ⟨hx, rfl⟩ := h
    apply Or.inl
    change x < 2
    exact lt_of_le_of_ne (by omega) hx)
private noncomputable def iF : Frm.of (O rA) ⟶ Frm.of (O rC) :=
  Frm.ofHom (preimageWeak id fun x y h => by
    obtain ⟨rfl, rfl⟩ := h
    left
    change (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) = 2
    decide)
private noncomputable def jF : Frm.of (O rX') ⟶ Frm.of (O rC) :=
  Frm.ofHom (preimageWeak p fun x y h => Or.inr (pc x y h))

private def mkO {E : Type*} {r : E → E → Prop} (U : Set E)
    (h : ∀ x y, r x y → x ∈ U → y ∈ U) : O r := @Opens.mk E (alex r) U h

private def qX : O rX := mkO {1} (by
  intro x y h hx
  simp [h.2])
private def rX'0 : O rX' := mkO {0} (by intro x y h hx; exact h.elim)
private def qX'1 : O rX' := mkO {1} (by intro x y h hx; exact h.elim)
private def wB : O rB := mkO {2} (by
  intro x y h hx
  simp only [Set.mem_singleton_iff] at hx
  subst x
  have : y.val < 3 := y.isLt
  have : (2 : Fin 3) < y := h
  omega)
private def wC : O rC := mkO {2} (by
  intro x y h hx
  simp [h.2])
private def qC : O rC := mkO {1, 2} (by
  intro x y h hx
  simp [h.2])
private def rC0 : O rC := mkO {0} (by
  intro x y h hx
  simp [h.1] at hx)
private def hA : O rA := mkO {0, 2} (by
  intro x y h hx
  simp [h.2])

private theorem ext3 {r : Fin 3 → Fin 3 → Prop} {U V : O r}
    (h0 : (0 : Fin 3) ∈ (U : Set _) ↔ (0 : Fin 3) ∈ (V : Set _))
    (h1 : (1 : Fin 3) ∈ (U : Set _) ↔ (1 : Fin 3) ∈ (V : Set _))
    (h2 : (2 : Fin 3) ∈ (U : Set _) ↔ (2 : Fin 3) ∈ (V : Set _)) : U = V := by
  apply oExt
  ext x
  fin_cases x <;> assumption

private theorem nextC (U : O rC) (h : (1 : Fin 3) ∈ (U : Set _)) :
    (2 : Fin 3) ∈ (U : Set _) :=
  oUpper U 1 2 ⟨rfl, rfl⟩ h

private theorem nextA (U : O rA) {x : Fin 3} (hx : x ≠ 2) (h : x ∈ (U : Set _)) :
    (2 : Fin 3) ∈ (U : Set _) :=
  oUpper U x 2 ⟨hx, rfl⟩ h

private theorem nextB (U : O rB) {x y : Fin 3} (hxy : x < y) (hx : x ∈ (U : Set _)) :
    y ∈ (U : Set _) :=
  oUpper U x y hxy hx

private noncomputable def rPart {T : Type*} [Frame T] (R : T) (U : O rC) : T := by
  classical
  exact if (0 : Fin 3) ∈ (U : Set _) then R else ⊥

private noncomputable def qPart {T : Type*} [Frame T] (Q W : T) (U : O rC) : T := by
  classical
  exact if (1 : Fin 3) ∈ (U : Set _) then Q else if (2 : Fin 3) ∈ (U : Set _) then W else ⊥

set_option maxHeartbeats 1800000 in
private noncomputable def pushFrame {T : Type*} [Frame T] (R Q W : T)
    (hW : W ≤ Q) (hRQ : IsCompl R Q) : FrameHom (O rC) T := by
  classical
  let : Finite (O rC) := Finite.of_injective
    (fun U : O rC => (U : Set (Fin 3))) (fun U V h => oExt h)
  let F0 := rPart R
  let F1 := qPart Q W
  have h0_le (U) : F0 U ≤ R := by
    change (if (0 : Fin 3) ∈ (U : Set _) then R else ⊥) ≤ R
    split <;> simp
  have h1_le (U) : F1 U ≤ Q := by
    change (if (1 : Fin 3) ∈ (U : Set _) then Q else
      if (2 : Fin 3) ∈ (U : Set _) then W else ⊥) ≤ Q
    split
    · exact le_rfl
    · split
      · exact hW
      · exact bot_le
  have h01 (U V) : F0 U ⊓ F1 V = ⊥ :=
    le_antisymm (hRQ.inf_eq_bot ▸ inf_le_inf (h0_le U) (h1_le V)) bot_le
  have h10 (U V) : F1 U ⊓ F0 V = ⊥ := by rw [inf_comm, h01]
  have hi0 (U V : O rC) : F0 (U ⊓ V) = F0 U ⊓ F0 V := by
    by_cases hU : (0 : Fin 3) ∈ (U : Set _) <;>
      by_cases hV : (0 : Fin 3) ∈ (V : Set _) <;>
      simp [F0, rPart, hU, hV]
  have hs0 (U V : O rC) : F0 (U ⊔ V) = F0 U ⊔ F0 V := by
    by_cases hU : (0 : Fin 3) ∈ (U : Set _) <;>
      by_cases hV : (0 : Fin 3) ∈ (V : Set _) <;>
      simp [F0, rPart, hU, hV]
  have hi1 (U V : O rC) : F1 (U ⊓ V) = F1 U ⊓ F1 V := by
    have hu := nextC U
    have hv := nextC V
    by_cases hU1 : (1 : Fin 3) ∈ (U : Set _) <;>
      by_cases hV1 : (1 : Fin 3) ∈ (V : Set _) <;>
      by_cases hU2 : (2 : Fin 3) ∈ (U : Set _) <;>
      by_cases hV2 : (2 : Fin 3) ∈ (V : Set _) <;>
      simp_all [F1, qPart, inf_eq_left.mpr hW, inf_eq_right.mpr hW]
  have hs1 (U V : O rC) : F1 (U ⊔ V) = F1 U ⊔ F1 V := by
    by_cases hU1 : (1 : Fin 3) ∈ (U : Set _) <;>
      by_cases hV1 : (1 : Fin 3) ∈ (V : Set _) <;>
      by_cases hU2 : (2 : Fin 3) ∈ (U : Set _) <;>
      by_cases hV2 : (2 : Fin 3) ∈ (V : Set _) <;>
      simp [F1, qPart, hU1, hV1, hU2, hV2, sup_eq_left.mpr hW, sup_eq_right.mpr hW]
  refine finiteFrameHom (fun U => F0 U ⊔ F1 U) ?_ ?_ ?_ ?_
  · simpa [F0, F1, rPart, qPart] using hRQ.sup_eq_top
  · simp [F0, F1, rPart, qPart]
  · intro U V
    rw [hi0, hi1, inf_sup_left, inf_sup_right, inf_sup_right, h01, h10]
    simp
  · intro U V
    rw [hs0, hs1]
    ac_rfl

@[local simp] private theorem mem_mkO {E : Type*} {r : E → E → Prop}
    (U : Set E) (h) (x : E) : x ∈ (mkO (r := r) U h : O r) ↔ x ∈ U := Iff.rfl

private theorem ext2 {r : Fin 2 → Fin 2 → Prop} {U V : O r}
    (h0 : (0 : Fin 2) ∈ (U : Set _) ↔ (0 : Fin 2) ∈ (V : Set _))
    (h1 : (1 : Fin 2) ∈ (U : Set _) ↔ (1 : Fin 2) ∈ (V : Set _)) : U = V := by
  apply oExt
  ext x
  fin_cases x <;> assumption

private theorem open_fibers {r : Fin 3 → Fin 3 → Prop} (π : Frm.of (O rX) ⟶ Frm.of (O r))
    (hπ : ∀ (U : O rX), @Opens.carrier _ (alex r) (π U) =
      p ⁻¹' (@Opens.carrier _ (alex rX) U))
    (h2 : ∀ (U : O r), (U : Set (Fin 3)).Nonempty → (2 : Fin 3) ∈ (U : Set _)) :
    ∃ direct : O r → O rX, GaloisConnection direct π ∧
      ∀ (v : O r) (w : O rX), direct (v ⊓ π w) = direct v ⊓ w := by
  let direct (v : O r) : O rX := mkO (p '' (v : Set _)) (by
    intro x y h hx
    obtain ⟨z, hz, _⟩ := hx
    refine ⟨2, h2 v ⟨z, hz⟩, ?_⟩
    simp [p, h.2])
  refine ⟨direct, ?_, ?_⟩
  · intro v w
    change p '' (v : Set _) ⊆ (w : Set _) ↔ (v : Set _) ⊆ @Opens.carrier _ (alex r) (π w)
    rw [hπ, Set.image_subset_iff]
    rfl
  · intro v w
    apply oExt
    change p '' ((v : Set _) ∩ @Opens.carrier _ (alex r) (π w)) =
      p '' (v : Set _) ∩ (w : Set _)
    rw [hπ, Set.image_inter_preimage]
    rfl

private theorem subtypeB_nonempty (U : O rB) (h : (U : Set (Fin 3)).Nonempty) :
    (2 : Fin 3) ∈ (U : Set _) := by
  obtain ⟨x, hx⟩ := h
  by_cases he : x = 2
  · rwa [he] at hx
  · exact nextB U (lt_of_le_of_ne (by omega) he) hx

private theorem subtypeA_nonempty (U : O rA) (h : (U : Set (Fin 3)).Nonempty) :
    (2 : Fin 3) ∈ (U : Set _) := by
  obtain ⟨x, hx⟩ := h
  by_cases he : x = 2
  · rwa [he] at hx
  · exact nextA U he hx

private theorem g_inj : Function.Injective gF := by
  intro U V h
  apply oExt
  exact congrArg (fun x : O rX' => (x : Set (Fin 2))) h

private theorem not_iso_f : ¬ IsIso fF := by
  intro h
  obtain ⟨U, hU⟩ := (ConcreteCategory.bijective_of_isIso fF).2 hA
  have he : (U : Set (Fin 3)) = {0, 2} :=
    congrArg (fun V : O rA => (V : Set (Fin 3))) hU
  have h0 : (0 : Fin 3) ∈ (U : Set _) := by
    rw [he]
    simp
  have h1 := nextB U (show (0 : Fin 3) < 1 by decide) h0
  rw [he] at h1
  simp at h1

private def qB : O rB := mkO {1, 2} (by
  intro x y h hx
  fin_cases x <;> fin_cases y <;> simp_all [rB])
private def qA : O rA := mkO {1, 2} (by intro x y h hx; simp [h.2])
private def wA : O rA := mkO {2} (by intro x y h hx; simp [h.2])

private theorem g_q : gF qX = qX'1 := by
  apply oExt
  rfl
private theorem j_q : jF qX'1 = qC := by
  apply oExt
  ext x
  change p x ∈ ({1} : Set (Fin 2)) ↔ x ∈ ({1, 2} : Set (Fin 3))
  fin_cases x <;> simp [p]
private theorem j_r : jF rX'0 = rC0 := by
  apply oExt
  ext x
  change p x ∈ ({0} : Set (Fin 2)) ↔ x ∈ ({0} : Set (Fin 3))
  fin_cases x <;> simp [p]
private theorem b_q : bF qX = qB := by
  apply oExt
  ext x
  change p x ∈ ({1} : Set (Fin 2)) ↔ x ∈ ({1, 2} : Set (Fin 3))
  fin_cases x <;> simp [p]
private theorem a_q : aF qX = qA := by
  apply oExt
  ext x
  change p x ∈ ({1} : Set (Fin 2)) ↔ x ∈ ({1, 2} : Set (Fin 3))
  fin_cases x <;> simp [p]
private theorem f_w : fF wB = wA := by
  apply oExt
  rfl
private theorem il_w : (fF ≫ iF) wB = wC := by
  apply oExt
  rfl
private theorem ia_q : iF (aF qX) = qC := by
  rw [a_q]
  apply oExt
  rfl
private theorem il_q : (fF ≫ iF) (bF qX) = qC := by
  rw [b_q]
  apply oExt
  rfl
private theorem ih_A : iF hA = rC0 ⊔ wC := by
  apply oExt
  ext x
  change x ∈ ({0, 2} : Set (Fin 3)) ↔ x ∈ ({0} : Set (Fin 3)) ∪ {2}
  simp [or_comm]
private theorem sup_A : aF qX ⊔ hA = ⊤ := by
  rw [a_q]
  apply ext3 <;> simp [qA, hA]
private theorem inf_A : aF qX ⊓ hA = fF wB := by
  rw [a_q, f_w]
  apply ext3 <;> simp [qA, hA, wA]

private theorem disjoint_base : IsCompl rX'0 qX'1 := by
  have hi : rX'0 ⊓ qX'1 = ⊥ := by
    apply ext2 <;> simp [rX'0, qX'1]
  have hs : rX'0 ⊔ qX'1 = ⊤ := by
    apply ext2 <;> simp [rX'0, qX'1]
  exact ⟨disjoint_iff_inf_le.mpr hi.le, codisjoint_iff_le_sup.mpr hs.ge⟩

private theorem splitX' (U : O rX') :
    U = ⊥ ∨ U = rX'0 ∨ U = qX'1 ∨ U = ⊤ := by
  classical
  by_cases h0 : (0 : Fin 2) ∈ U <;> by_cases h1 : (1 : Fin 2) ∈ U
  · exact Or.inr (Or.inr (Or.inr (by apply ext2 <;> simp [h0, h1])))
  · exact Or.inr (Or.inl (by apply ext2 <;> simp [h0, h1, rX'0]))
  · exact Or.inr (Or.inr (Or.inl (by apply ext2 <;> simp [h0, h1, qX'1])))
  · exact Or.inl (by apply ext2 <;> simp [h0, h1])

private theorem splitB (U : O rB) :
    U = ⊥ ∨ U = wB ∨ U = bF qX ∨ U = ⊤ := by
  classical
  by_cases h0 : (0 : Fin 3) ∈ U
  · have h1 := nextB U (show (0 : Fin 3) < 1 by decide) h0
    have h2 := nextB U (show (0 : Fin 3) < 2 by decide) h0
    exact Or.inr (Or.inr (Or.inr (by apply ext3 <;> simp [h0, h1, h2])))
  by_cases h1 : (1 : Fin 3) ∈ U
  · have h2 := nextB U (show (1 : Fin 3) < 2 by decide) h1
    exact Or.inr (Or.inr (Or.inl (by rw [b_q]; apply ext3 <;> simp [h0, h1, h2, qB])))
  by_cases h2 : (2 : Fin 3) ∈ U
  · exact Or.inr (Or.inl (by apply ext3 <;> simp [h0, h1, h2, wB]))
  · exact Or.inl (by apply ext3 <;> simp [h0, h1, h2])

private theorem splitA (U : O rA) :
    U = ⊥ ∨ U = fF wB ∨ U = aF qX ∨ U = hA ∨ U = ⊤ := by
  classical
  by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U
  · have h2 := nextA U (show (0 : Fin 3) ≠ 2 by decide) h0
    exact Or.inr (Or.inr (Or.inr (Or.inr (by apply ext3 <;> simp [h0, h1, h2]))))
  · have h2 := nextA U (show (0 : Fin 3) ≠ 2 by decide) h0
    exact Or.inr (Or.inr (Or.inr (Or.inl (by apply ext3 <;> simp [h0, h1, h2, hA]))))
  · have h2 := nextA U (show (1 : Fin 3) ≠ 2 by decide) h1
    exact Or.inr (Or.inr (Or.inl (by rw [a_q]; apply ext3 <;> simp [h0, h1, h2, qA])))
  by_cases h2 : (2 : Fin 3) ∈ U
  · exact Or.inr (Or.inl (by rw [f_w]; apply ext3 <;> simp [h0, h1, h2, wA]))
  · exact Or.inl (by apply ext3 <;> simp [h0, h1, h2])

private theorem splitC (U : O rC) :
    U = ⊥ ∨ U = wC ∨ U = qC ∨ U = rC0 ∨ U = rC0 ⊔ wC ∨ U = ⊤ := by
  classical
  by_cases h0 : (0 : Fin 3) ∈ U <;> by_cases h1 : (1 : Fin 3) ∈ U
  · have h2 := nextC U h1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by apply ext3 <;> simp [h0, h1, h2])))))
  · by_cases h2 : (2 : Fin 3) ∈ U
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        apply ext3 <;> simp [h0, h1, h2, rC0, wC])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by apply ext3 <;> simp [h0, h1, h2, rC0]))))
  · have h2 := nextC U h1
    exact Or.inr (Or.inr (Or.inl (by apply ext3 <;> simp [h0, h1, h2, qC])))
  · by_cases h2 : (2 : Fin 3) ∈ U
    · exact Or.inr (Or.inl (by apply ext3 <;> simp [h0, h1, h2, wC]))
    · exact Or.inl (by apply ext3 <;> simp [h0, h1, h2])

private theorem push_w {T : Type*} [Frame T] {R Q W : T} (hW) (hRQ) :
    pushFrame R Q W hW hRQ wC = W := by
  classical
  change rPart R wC ⊔ qPart Q W wC = W
  simp [rPart, qPart, wC]

private theorem push_q {T : Type*} [Frame T] {R Q W : T} (hW) (hRQ) :
    pushFrame R Q W hW hRQ qC = Q := by
  classical
  change rPart R qC ⊔ qPart Q W qC = Q
  simp [rPart, qPart, qC]

private theorem push_r {T : Type*} [Frame T] {R Q W : T} (hW) (hRQ) :
    pushFrame R Q W hW hRQ rC0 = R := by
  classical
  change rPart R rC0 ⊔ qPart Q W rC0 = R
  simp [rPart, qPart, rC0]

private theorem morph_eqC {T : Frm} {u v : Frm.of (O rC) ⟶ T}
    (hw : u wC = v wC) (hq : u qC = v qC) (hr : u rC0 = v rC0) : u = v := by
  apply Frm.ext
  intro U
  rcases splitC U with h | h | h | h | h | h
  · rw [h, map_bot, map_bot]
  · rwa [h]
  · rwa [h]
  · rwa [h]
  · rw [h, map_sup, map_sup, hr, hw]
  · rw [h, map_top, map_top]

private theorem map_compl {T : Frm} (m : Frm.of (O rX') ⟶ T) :
    IsCompl (m rX'0) (m qX'1) := by
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rw [← map_inf, disjoint_base.inf_eq_bot, map_bot]
  · rw [← map_sup, disjoint_base.sup_eq_top, map_top]

private theorem fa : bF ≫ fF = aF := by
  apply Frm.ext
  intro U
  apply oExt
  rfl

private theorem commA : aF ≫ iF = gF ≫ jF := by
  apply Frm.ext
  intro U
  apply oExt
  rfl

private theorem commB : bF ≫ (fF ≫ iF) = gF ≫ jF := by
  rw [← Category.assoc, fa, commA]

private theorem same_q {Z : Frm} {z : Frm.of (O rX) ⟶ Z} (s : PushoutCocone z gF) :
    s.inl (z qX) = s.inr qX'1 := by
  rw [← g_q]
  exact congrArg (fun m : Frm.of (O rX) ⟶ s.pt => m qX) s.condition

private noncomputable def mediator {T : Frm} (m : Frm.of (O rX') ⟶ T) (W : T)
    (hW : W ≤ m qX'1) : Frm.of (O rC) ⟶ T :=
  Frm.ofHom (pushFrame (m rX'0) (m qX'1) W hW (map_compl m))

private theorem med_w {T : Frm} (m : Frm.of (O rX') ⟶ T) (W : T) (hW) :
    mediator m W hW wC = W := push_w hW (map_compl m)
private theorem med_q {T : Frm} (m : Frm.of (O rX') ⟶ T) (W : T) (hW) :
    mediator m W hW qC = m qX'1 := push_q hW (map_compl m)
private theorem med_r {T : Frm} (m : Frm.of (O rX') ⟶ T) (W : T) (hW) :
    mediator m W hW rC0 = m rX'0 := push_r hW (map_compl m)

private theorem med_right {T : Frm} (m : Frm.of (O rX') ⟶ T) (W : T) (hW) :
    jF ≫ mediator m W hW = m := by
  apply Frm.ext
  intro U
  rcases splitX' U with h | h | h | h
  · rw [h, map_bot, map_bot]
  · rw [h, Frm.comp_apply, j_r, med_r]
  · rw [h, Frm.comp_apply, j_q, med_q]
  · rw [h, map_top, map_top]

private theorem preW : wB ≤ bF qX := by
  rw [b_q]
  change ({2} : Set (Fin 3)) ⊆ {1, 2}
  simp

private noncomputable def medB (s : PushoutCocone bF gF) : Frm.of (O rC) ⟶ s.pt :=
  mediator s.inr (s.inl wB) ((OrderHomClass.monotone s.inl.hom preW).trans_eq (same_q s))

private theorem medB_left (s : PushoutCocone bF gF) : (fF ≫ iF) ≫ medB s = s.inl := by
  apply Frm.ext
  intro U
  rcases splitB U with h | h | h | h
  · rw [h, map_bot, map_bot]
  · rw [h, Frm.comp_apply, il_w]
    exact med_w _ _ _
  · rw [h, Frm.comp_apply, il_q, medB, med_q, same_q s]
  · rw [h, map_top, map_top]

private theorem isPB : IsPushout bF gF (fF ≫ iF) jF := by
  apply IsPushout.of_isColimit' (CommSq.mk commB)
  refine PushoutCocone.IsColimit.mk commB medB medB_left (fun s => med_right _ _ _) ?_
  intro s m hl hr
  apply morph_eqC
  · have h := congrArg (fun k : Frm.of (O rB) ⟶ s.pt => k wB) hl
    change m ((fF ≫ iF) wB) = s.inl wB at h
    rw [il_w] at h
    rw [medB, med_w]
    exact h
  · have h := congrArg (fun k : Frm.of (O rX') ⟶ s.pt => k qX'1) hr
    change m (jF qX'1) = s.inr qX'1 at h
    rw [j_q] at h
    rw [medB, med_q]
    exact h
  · have h := congrArg (fun k : Frm.of (O rX') ⟶ s.pt => k rX'0) hr
    change m (jF rX'0) = s.inr rX'0 at h
    rw [j_r] at h
    rw [medB, med_r]
    exact h

private theorem preWA : fF wB ≤ aF qX := by
  rw [← inf_A]
  exact inf_le_left

private noncomputable def medA (s : PushoutCocone aF gF) : Frm.of (O rC) ⟶ s.pt :=
  mediator s.inr (s.inl (fF wB)) ((OrderHomClass.monotone s.inl.hom preWA).trans_eq (same_q s))

private theorem image_h (s : PushoutCocone aF gF) :
    s.inl hA = s.inr rX'0 ⊔ s.inl (fF wB) := by
  let R := s.inr rX'0
  let Q := s.inr qX'1
  let H := s.inl hA
  let W := s.inl (fF wB)
  have hc : IsCompl R Q := map_compl s.inr
  have hhq : Q ⊔ H = ⊤ := by
    change s.inr qX'1 ⊔ s.inl hA = ⊤
    rw [← same_q s, ← map_sup, sup_A, map_top]
  have hi : Q ⊓ H = W := by
    change s.inr qX'1 ⊓ s.inl hA = s.inl (fF wB)
    rw [← same_q s, ← map_inf, inf_A]
  have hrh : R ⊓ H = R := by
    have hh : R ⊓ (Q ⊔ H) = R := by rw [hhq, inf_top_eq]
    rwa [inf_sup_left, hc.inf_eq_bot, bot_sup_eq] at hh
  change H = R ⊔ W
  calc
    H = (R ⊔ Q) ⊓ H := by rw [hc.sup_eq_top, top_inf_eq]
    _ = R ⊔ W := by rw [inf_sup_right, hrh, hi]

private theorem medA_left (s : PushoutCocone aF gF) : iF ≫ medA s = s.inl := by
  apply Frm.ext
  intro U
  rcases splitA U with h | h | h | h | h
  · rw [h, map_bot, map_bot]
  · rw [h, Frm.comp_apply]
    have hw : iF (fF wB) = wC := il_w
    rw [hw, medA, med_w]
  · rw [h, Frm.comp_apply, ia_q, medA, med_q, same_q s]
  · rw [h, Frm.comp_apply, ih_A, map_sup, medA, med_r, med_w, image_h]
  · rw [h, map_top, map_top]

private theorem isPA : IsPushout aF gF iF jF := by
  apply IsPushout.of_isColimit' (CommSq.mk commA)
  refine PushoutCocone.IsColimit.mk commA medA medA_left (fun s => med_right _ _ _) ?_
  intro s m hl hr
  apply morph_eqC
  · have h := congrArg (fun k : Frm.of (O rA) ⟶ s.pt => k (fF wB)) hl
    have hw : iF (fF wB) = wC := il_w
    change m (iF (fF wB)) = s.inl (fF wB) at h
    rw [hw] at h
    rw [medA, med_w]
    exact h
  · have h := congrArg (fun k : Frm.of (O rX') ⟶ s.pt => k qX'1) hr
    change m (jF qX'1) = s.inr qX'1 at h
    rw [j_q] at h
    rw [medA, med_q]
    exact h
  · have h := congrArg (fun k : Frm.of (O rX') ⟶ s.pt => k rX'0) hr
    change m (jF rX'0) = s.inr rX'0 at h
    rw [j_r] at h
    rw [medA, med_r]
    exact h

end Research144385

theorem OMA.solution : type_of% @OMA.S_mo_144385.main := by
  refine ⟨Frm.of (Research144385.O Research144385.rX),
    Frm.of (Research144385.O Research144385.rX'),
    Frm.of (Research144385.O Research144385.rB),
    Frm.of (Research144385.O Research144385.rA),
    Frm.of (Research144385.O Research144385.rC),
    Research144385.gF, Research144385.bF, Research144385.aF, Research144385.fF,
    Research144385.iF, Research144385.jF,
    Research144385.g_inj, ?_, ?_, Research144385.fa, Research144385.isPA,
    Research144385.isPB, Research144385.not_iso_f⟩
  · exact Research144385.open_fibers Research144385.bF (fun _ => rfl)
      Research144385.subtypeB_nonempty
  · exact Research144385.open_fibers Research144385.aF (fun _ => rfl)
      Research144385.subtypeA_nonempty
