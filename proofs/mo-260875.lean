import OMAStatements.S_mo_260875

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace Counterexample

abbrev K := ZMod 3
abbrev Vec (F : Type) (n : ℕ) := Fin n → F
abbrev V := Vec K

section Vectors
variable {F : Type} [Field F]

def e {n : ℕ} (i : Fin n) : Vec F n := Pi.single i 1

def extend {M : Type} [AddCommMonoid M] [Module F M] {n : ℕ}
    (f : Fin n → M) : Vec F n →ₗ[F] M :=
  ∑ i, (LinearMap.proj i : Vec F n →ₗ[F] F).smulRight (f i)

@[simp] lemma extend_apply {M : Type} [AddCommMonoid M] [Module F M] {n : ℕ}
    (f : Fin n → M) (v : Vec F n) : extend f v = ∑ i, v i • f i := by
  simp [extend]

@[simp] lemma extend_e {M : Type} [AddCommMonoid M] [Module F M] {n : ℕ}
    (f : Fin n → M) (i : Fin n) : extend f (e (F := F) i) = f i := by
  simp [e, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

lemma ext_e {M : Type} [AddCommMonoid M] [Module F M] {n : ℕ}
    {f g : Vec F n →ₗ[F] M} (h : ∀ i, f (e (F := F) i) = g (e (F := F) i)) : f = g := by
  apply LinearMap.pi_ext
  intro i x
  have he : Pi.single (M := fun _ : Fin n => F) i x = x • e (F := F) i := by
    ext z
    by_cases hh : z = i
    · subst z
      simp [e]
    · simp [Pi.single_eq_of_ne hh, e]
  rw [he, map_smul, map_smul, h]

def eo {n : ℕ} (i : Option (Fin n)) : Vec F n := i.elim 0 e

end Vectors

/-
Mare's example from https://mathoverflow.net/a/459771.
Products follow the direction of paths. The basis consists of the five vertex idempotents,
the nine arrows in the order of the answer, then the surviving paths
21, 43, 52, 53, 79, 84, 96, 521 and 843, where the digits index arrows.
The table records the products of these basis vectors, with none denoting zero.
-/
def tab (i j : Fin 23) : Option (Fin 23) :=
  match i.val, j.val with
  | 0, 0 => some 0
  | 0, 5 => some 5
  | 1, 1 => some 1
  | 1, 6 => some 6
  | 1, 7 => some 7
  | 1, 14 => some 14
  | 2, 2 => some 2
  | 2, 8 => some 8
  | 2, 15 => some 15
  | 3, 3 => some 3
  | 3, 9 => some 9
  | 3, 10 => some 10
  | 3, 11 => some 11
  | 3, 16 => some 16
  | 3, 17 => some 17
  | 3, 18 => some 18
  | 3, 21 => some 21
  | 4, 4 => some 4
  | 4, 12 => some 12
  | 4, 13 => some 13
  | 4, 19 => some 19
  | 4, 20 => some 20
  | 4, 22 => some 22
  | 5, 3 => some 5
  | 6, 0 => some 6
  | 6, 5 => some 14
  | 7, 4 => some 7
  | 7, 13 => some 14
  | 8, 1 => some 8
  | 8, 7 => some 15
  | 9, 1 => some 9
  | 9, 6 => some 16
  | 9, 7 => some 17
  | 9, 14 => some 21
  | 10, 3 => some 10
  | 10, 11 => some 17
  | 10, 18 => some 21
  | 11, 4 => some 11
  | 11, 13 => some 18
  | 11, 20 => some 21
  | 12, 2 => some 12
  | 12, 8 => some 19
  | 12, 15 => some 22
  | 13, 3 => some 13
  | 13, 9 => some 19
  | 13, 10 => some 20
  | 13, 17 => some 22
  | 14, 3 => some 14
  | 15, 4 => some 15
  | 16, 0 => some 16
  | 16, 5 => some 21
  | 17, 4 => some 17
  | 17, 13 => some 21
  | 18, 3 => some 18
  | 18, 10 => some 21
  | 19, 1 => some 19
  | 19, 7 => some 22
  | 20, 3 => some 20
  | 20, 11 => some 22
  | 21, 3 => some 21
  | 22, 4 => some 22
  | _, _ => none

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma tab_assoc : ∀ i j k : Fin 23,
    (tab i j).bind (fun l => tab l k) = (tab j k).bind (fun l => tab i l) := by
  decide
def source (i : Fin 23) : Fin 5 := ![0, 1, 2, 3, 4, 0, 1, 1, 2, 3, 3, 3, 4, 4, 1, 2, 3, 3, 3, 4, 4, 3, 4] i
def target (i : Fin 23) : Fin 5 := ![0, 1, 2, 3, 4, 3, 0, 4, 1, 1, 3, 4, 2, 3, 3, 4, 0, 4, 3, 1, 3, 3, 4] i
def degree (i : Fin 23) : Fin 5 := ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3] i

def vertex (i : Fin 5) : Fin 23 := Fin.castLE (by decide) i

lemma tab_vertex_l : ∀ (s : Fin 5) (i : Fin 23),
    tab (vertex s) i = if s = source i then some i else none := by
  decide

lemma tab_vertex_r : ∀ (s : Fin 5) (i : Fin 23),
    tab i (vertex s) = if s = target i then some i else none := by
  decide

section AlgebraConstruction

variable {F : Type} [Field F]

def Alg (F : Type) := Vec F 23

instance : AddCommGroup (Alg F) := inferInstanceAs (AddCommGroup (Vec F 23))
instance : Module F (Alg F) := inferInstanceAs (Module F (Vec F 23))

def bmul : Vec F 23 →ₗ[F] Vec F 23 →ₗ[F] Vec F 23 :=
  extend (fun i => extend (fun j => eo (tab i j)))

@[simp] lemma bmul_e (i j : Fin 23) : bmul (e (F := F) i) (e j) = eo (tab i j) := by
  unfold bmul
  rw [extend_e, extend_e]

lemma bmul_eo (i j : Option (Fin 23)) :
    bmul (eo (F := F) i) (eo j) = eo (i.bind (fun a => j.bind (tab a))) := by
  cases i <;> cases j <;> simp [eo, bmul_e]

lemma assoc_of_basis (b : Vec F 23 →ₗ[F] Vec F 23 →ₗ[F] Vec F 23)
    (ht : ∀ i j k : Fin 23, b (b (e (F := F) i) (e j)) (e k) =
      b (e i) (b (e j) (e k))) (x y z : Vec F 23) :
    b (b x y) z = b x (b y z) := by
  have hx : ∀ y z, (b.flip z).comp (b.flip y) = b.flip (b y z) := by
    intro y z
    apply ext_e
    intro i
    change b (b (e (F := F) i) y) z = b (e i) (b y z)
    have hy : (b.flip z).comp (b (e (F := F) i)) = (b (e i)).comp (b.flip z) := by
      apply ext_e
      intro j
      change b (b (e (F := F) i) (e j)) z = b (e i) (b (e j) z)
      have hz : b (b (e (F := F) i) (e j)) = (b (e i)).comp (b (e j)) := by
        apply ext_e
        exact ht i j
      exact DFunLike.congr_fun hz z
    exact DFunLike.congr_fun hy y
  exact DFunLike.congr_fun (hx y z) x

lemma bmul_assoc (x y z : Vec F 23) : bmul (bmul x y) z = bmul x (bmul y z) := by
  apply assoc_of_basis bmul (x := x) (y := y) (z := z)
  intro i j k
  have h₁ := bmul_e (F := F) i j
  have h₂ := bmul_e (F := F) j k
  have h₃ := bmul_eo (F := F) (tab i j) (some k)
  have h₄ := bmul_eo (F := F) (some i) (tab j k)
  have he (i : Fin 23) : eo (F := F) (some i) = e i := rfl
  simp only [he] at h₃ h₄
  have ht : (tab i j).bind (fun a => (some k).bind (tab a)) =
      (some i).bind (fun a => (tab j k).bind (tab a)) := tab_assoc i j k
  calc
    _ = bmul (eo (tab i j)) (e k) := congrArg (fun v => bmul v (e k)) h₁
    _ = eo ((tab i j).bind (fun a => (some k).bind (tab a))) := h₃
    _ = eo ((some i).bind (fun a => (tab j k).bind (tab a))) := congrArg eo ht
    _ = bmul (e i) (eo (tab j k)) := h₄.symm
    _ = _ := congrArg (bmul (e i)) h₂.symm

def identV : Vec F 23 := ∑ i : Fin 5, e (vertex i)

lemma ident_left_data (i : Fin 23) : bmul (F := F) identV (e i) = e i := by
  change (bmul.flip (e i)) identV = _
  rw [identV, map_sum]
  have h (s : Fin 5) : eo (F := F) (tab (vertex s) i) =
      if s = source i then e i else 0 := by
    rw [tab_vertex_l]
    split <;> rfl
  simp only [LinearMap.flip_apply, bmul_e, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma ident_right_data (i : Fin 23) : bmul (e i) (identV (F := F)) = e i := by
  rw [identV, map_sum]
  have h (s : Fin 5) : eo (F := F) (tab i (vertex s)) =
      if s = target i then e i else 0 := by
    rw [tab_vertex_r]
    split <;> rfl
  simp only [bmul_e, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma bmul_one_left : bmul.flip (identV (F := F)) = LinearMap.id := by
  apply ext_e
  exact ident_right_data

lemma bmul_one_right : bmul (identV (F := F)) = LinearMap.id := by
  apply ext_e
  exact ident_left_data

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1000000 in
instance : Ring (Alg F) where
  mul x y := bmul (F := F) x y
  one := identV (F := F)
  mul_assoc := bmul_assoc (F := F)
  one_mul x := DFunLike.congr_fun (bmul_one_right (F := F)) (show Vec F 23 from x)
  mul_one x := DFunLike.congr_fun (bmul_one_left (F := F)) (show Vec F 23 from x)
  left_distrib x y z := (bmul (F := F) x).map_add y z
  right_distrib x y z := DFunLike.congr_fun (map_add (bmul (F := F)) x y) z
  zero_mul x := DFunLike.congr_fun (map_zero (bmul (F := F))) x
  mul_zero x := by
    change bmul (F := F) x (0 : Vec F 23) = 0
    exact (bmul (F := F) x).map_zero

set_option maxRecDepth 1024 in
instance : Algebra F (Alg F) := Algebra.ofModule (fun k x y =>
  DFunLike.congr_fun (LinearMap.map_smul (bmul (F := F)) k x) y) (fun k x y =>
  LinearMap.map_smul (bmul (F := F) x) k y)

instance : Module.Finite F (Alg F) := inferInstanceAs (Module.Finite F (Vec F 23))
instance : Finite (Alg K) := inferInstanceAs (Finite (Vec K 23))

end AlgebraConstruction

abbrev A := Alg K

instance : Finite Aᵐᵒᵖ := Finite.of_equiv A MulOpposite.opEquiv

end Counterexample


open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace Counterexample

section Shifts

variable {R : Type} [Ring R]
variable {S : ShortComplex (ModuleCat R)} {X : ModuleCat R}

lemma ext_of_pointwise {α : Type} [Zero α] (h : ∀ a : α, a = 0) : Subsingleton α :=
  ⟨fun a b => (h a).trans (h b).symm⟩

lemma shiftRight (h : S.ShortExact) (J : Injective S.X₂) (n : ℕ)
    (hz : Subsingleton (Ext X S.X₃ n)) : Subsingleton (Ext X S.X₁ (n + 1)) := by
  have := J
  apply ext_of_pointwise
  intro x
  obtain ⟨y, rfl⟩ := postcomp_extClass_surjective_of_projective_X₂ h X n x
  rw [hz.elim y 0, map_zero]

lemma shiftRightBack (h : S.ShortExact) (J : Injective S.X₂) (n : ℕ)
    (hz : Subsingleton (Ext X S.X₁ (n+2))) :
    Subsingleton (Ext X S.X₃ (n+1)) := by
  have := J
  apply ext_of_pointwise
  intro x
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ X h x
    (rfl : n+1+1 = n+2) (hz.elim _ 0)
  rw [y.eq_zero_of_injective, Ext.zero_comp]

lemma extTargetRetract {Y Z : ModuleCat R} (r : Retract Y Z) (n : ℕ)
    (h : Subsingleton (Ext X Z n)) : Subsingleton (Ext X Y n) := by
  apply ext_of_pointwise
  intro x
  have hx := h.elim (x.comp (Ext.mk₀ r.i) (add_zero n)) 0
  calc
    x = (x.comp (Ext.mk₀ r.i) (add_zero n)).comp (Ext.mk₀ r.r) (add_zero n) := by
      rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, r.retract,
        Ext.comp_mk₀_id]
    _ = 0 := by rw [hx, Ext.zero_comp]

lemma extOfEnds (h : S.ShortExact) (n : ℕ)
    (h₁ : Subsingleton (Ext X S.X₁ n)) (h₃ : Subsingleton (Ext X S.X₃ n)) :
    Subsingleton (Ext X S.X₂ n) := by
  apply ext_of_pointwise
  intro z
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ X h z (h₃.elim _ 0)
  rw [h₁.elim y 0, Ext.zero_comp]

lemma projectiveOfExtClassZero (h : S.ShortExact) [Projective S.X₂]
    (hz : h.extClass = 0) : Projective S.X₃ := by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ S.X₃ h
    (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1) (by rw [hz, Ext.comp_zero])
  obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective y
  have rr : f ≫ S.g = 𝟙 S.X₃ := by
    apply Ext.homEquiv₀.symm.injective
    simpa only [Ext.homEquiv₀_symm_apply, Ext.mk₀_comp_mk₀] using hy
  exact (show Retract S.X₃ S.X₂ from ⟨f, S.g, rr⟩).projective

lemma pd_of_ext_on_finite [Finite R] (n : ℕ) (X : ModuleCat R) [Finite X]
    (h : ∀ Y : ModuleCat R, Finite Y → Subsingleton (Ext X Y (n + 1))) :
    HasProjectiveDimensionLE X n := by
  induction n generalizing X with
  | zero =>
    let S := X.projectiveShortComplex
    have hS : S.ShortExact := X.shortExact_projectiveShortComplex
    have : Projective S.X₂ := by
      change Projective X.projectiveShortComplex.X₂
      infer_instance
    have : Finite (Shrink R) := Finite.of_equiv R (equivShrink R)
    have : Finite (X →₀ Shrink R) := Finite.of_equiv (X → Shrink R) Finsupp.equivFunOnFinite.symm
    have hK : Finite S.X₁ := by
      change Finite (↥(LinearMap.ker _))
      infer_instance
    have : Projective X := projectiveOfExtClassZero hS ((h S.X₁ hK).elim _ 0)
    infer_instance
  | succ n ih =>
    let S := X.projectiveShortComplex
    have hS : S.ShortExact := X.shortExact_projectiveShortComplex
    have : Projective S.X₂ := by
      change Projective X.projectiveShortComplex.X₂
      infer_instance
    have : Finite (Shrink R) := Finite.of_equiv R (equivShrink R)
    have : Finite (X →₀ Shrink R) := Finite.of_equiv (X → Shrink R) Finsupp.equivFunOnFinite.symm
    have : Finite S.X₁ := by
      change Finite (↥(LinearMap.ker _))
      infer_instance
    have hx : HasProjectiveDimensionLE S.X₁ n := ih S.X₁ (fun Y hY => by
      apply ext_of_pointwise
      intro z
      obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y z
        (by omega : 1 + (n + 1) = n + 1 + 1) ((h Y hY).elim _ 0)
      rw [y.eq_zero_of_projective, Ext.comp_zero])
    exact (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mpr hx

section Filtration

variable {ι : Type} (simple : ι → ModuleCat R)

/-- The Ext vanishing test only needs an embedded member of the family in each nonzero finite
module. Iterating on the quotient gives a filtration. -/
lemma ext_on_finite_of_test
    (test : ∀ Y : ModuleCat R, Finite Y → Nontrivial Y →
      ∃ i, ∃ f : simple i ⟶ Y, Mono f ∧ Nontrivial (simple i))
    (n : ℕ) (h : ∀ i, Subsingleton (Ext X (simple i) n)) (Y : ModuleCat R) [Finite Y] :
    Subsingleton (Ext X Y n) := by
  suffices ∀ m : ℕ, ∀ Y : ModuleCat R, ∀ [Finite Y], Nat.card Y = m →
      Subsingleton (Ext X Y n) from this _ Y rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro Y hFin hm
    cases subsingleton_or_nontrivial Y with
    | inl hY =>
      have hzero := (ModuleCat.isZero_iff_subsingleton (M := Y)).2 hY
      apply ext_of_pointwise
      intro x
      rw [← Ext.comp_mk₀_id x, hzero.eq_of_tgt (𝟙 Y) 0, Ext.mk₀_zero, Ext.comp_zero]
    | inr hY =>
      obtain ⟨i, f, hmno, hS⟩ := test Y hFin hY
      have : Nontrivial (simple i) := hS
      let Q := ModuleCat.of R (Y ⧸ LinearMap.range f.hom)
      let g : Y ⟶ Q := ModuleCat.ofHom (Submodule.mkQ _)
      have hg : Function.Surjective g := Submodule.mkQ_surjective _
      have hz : f ≫ g = 0 := by
        ext x
        exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self f.hom x)
      let C := ShortComplex.mk f g hz
      have he : C.ShortExact :=
        { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).2
            (fun x => (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl)
          mono_f := hmno
          epi_g := (ModuleCat.epi_iff_surjective g).mpr hg }
      have : Finite Q := Finite.of_surjective g hg
      have hlt : Nat.card Q < m := by
        rw [← hm]
        letI := Fintype.ofFinite Y
        letI := Fintype.ofFinite Q
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        apply Fintype.card_lt_of_surjective_not_injective g hg
        intro hf
        have injf := (ModuleCat.mono_iff_injective f).mp hmno
        obtain ⟨z, hz₀⟩ := exists_ne (0 : simple i)
        apply hz₀
        apply injf
        apply hf
        simpa using DFunLike.congr_fun (ModuleCat.hom_ext_iff.1 hz) z
      exact extOfEnds he n (h i) (ih _ hlt Q rfl)

end Filtration
end Shifts
end Counterexample

namespace Counterexample

open CategoryTheory CategoryTheory.Limits

structure Coords (F : Type) [Field F] (R : Type) [Ring R] [Algebra F R] where
  lin : R ≃ₗ[F] Vec F 23
  tab : Fin 23 → Fin 23 → Option (Fin 23)
  basis_mul : ∀ i j, lin (lin.symm (e i) * lin.symm (e j)) = eo (tab i j)
  one_coord : lin 1 = identV

namespace Coords

variable {F : Type} [Field F] {R : Type} [Ring R] [Algebra F R] (d : Coords F R)

def b (i : Fin 23) : R := d.lin.symm (e i)

@[simp] lemma lin_b (i : Fin 23) : d.lin (d.b i) = e i := d.lin.apply_symm_apply _

lemma b_mul (i j : Fin 23) : d.b i * d.b j =
    (d.tab i j).elim 0 d.b := by
  apply d.lin.injective
  rw [show d.lin (d.b i * d.b j) = eo (d.tab i j) from d.basis_mul i j]
  cases d.tab i j <;> simp [eo, Option.elim]

lemma sum_b : (∑ i : Fin 5, d.b (vertex i)) = 1 := by
  apply d.lin.injective
  rw [map_sum, d.one_coord]
  simp [identV]

end Coords

set_option maxRecDepth 1024 in
def leftCoords (F : Type) [Field F] : Coords F (Alg F) where
  lin := LinearEquiv.refl F (Vec F 23)
  tab := tab
  basis_mul i j := bmul_e (F := F) i j
  one_coord := rfl

set_option maxRecDepth 1024 in
def rightCoords (F : Type) [Field F] : Coords F (Alg F)ᵐᵒᵖ where
  lin := (MulOpposite.opLinearEquiv F (M := Alg F)).symm.trans (leftCoords F).lin
  tab i j := tab j i
  basis_mul i j := bmul_e (F := F) j i
  one_coord := rfl

abbrev lcoord : Coords K A := leftCoords K
abbrev rcoord : Coords K Aᵐᵒᵖ := rightCoords K

abbrev Row (F : Type) (n : ℕ) := List (Fin n × F)
abbrev Table (F : Type) (m n : ℕ) := Fin m → Row F n

section Sparse

variable {F : Type} [Field F]

def sv {n : ℕ} (r : Row F n) : Vec F n := (r.map fun (j,c) => c • e j).sum

def lm {m n : ℕ} (a : Table F m n) : Vec F m →ₗ[F] Vec F n := extend (sv ∘ a)

def ev {m n : ℕ} (a : Table F m n) (r : Row F m) (j : Fin n) : F :=
  (r.map fun (i,c) => c * sv (a i) j).sum

@[simp] lemma lm_e {m n : ℕ} (a : Table F m n) (i : Fin m) : lm a (e i) = sv (a i) :=
  extend_e _ _

lemma lm_sv {m n : ℕ} (a : Table F m n) (r : Row F m) (j : Fin n) :
    lm a (sv r) j = ev a r j := by
  induction r with
  | nil => simp [sv, ev]
  | cons x xs h =>
    rcases x with ⟨i,c⟩
    have hs : sv ((i,c)::xs) = c • e i + sv xs := rfl
    rw [hs, map_add, map_smul, lm_e]
    change c * sv (a i) j + lm a (sv xs) j = c * sv (a i) j + ev a xs j
    rw [h]

end Sparse

structure Rep {F : Type} [Field F] {R : Type} [Ring R] [Algebra F R] (d : Coords F R) (n : ℕ) where
  act : Fin 23 → Table F n n
  act_one : ∀ i j : Fin n,
    (∑ k : Fin 5, sv (act (vertex k) i) j) = e i j
  act_mul : ∀ (i j : Fin 23) (s t : Fin n),
    ev (act i) (act j s) t =
      ((d.tab i j).elim 0 (fun k => sv (act k s))) t

namespace Rep

variable {F : Type} [Field F] {R : Type} [Ring R] [Algebra F R] {d : Coords F R}
variable {n m : ℕ}

def opLin (M : Rep d n) : Vec F 23 →ₗ[F] Vec F n →ₗ[F] Vec F n := extend (lm ∘ M.act)

@[simp] lemma opLin_e (M : Rep d n) (i : Fin 23) : M.opLin (e i) = lm (M.act i) :=
  extend_e _ _

def objLin (M : Rep d n) (a : R) : Vec F n →ₗ[F] Vec F n := M.opLin (d.lin a)

@[simp] lemma objLin_b (M : Rep d n) (i : Fin 23) :
    M.objLin (d.b i) = lm (M.act i) := by
  rw [objLin, Coords.lin_b, opLin_e]

lemma eq_on_b {T : Type} [AddCommMonoid T] [Module F T] {f g : R →ₗ[F] T}
    (h : ∀ i, f (d.b i) = g (d.b i)) : f = g := by
  have h' : f.comp d.lin.symm.toLinearMap = g.comp d.lin.symm.toLinearMap := ext_e h
  apply LinearMap.ext
  intro x
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    using DFunLike.congr_fun h' (d.lin x)

lemma eq_comp (M : Rep d n) (a b : R) :
    M.objLin (a * b) = (M.objLin a).comp (M.objLin b) := by
  have hb (i j : Fin 23) :
      M.objLin (d.b i * d.b j) = (M.objLin (d.b i)).comp (M.objLin (d.b j)) := by
    rw [Coords.b_mul, objLin_b, objLin_b]
    apply ext_e
    intro s
    ext t
    rw [LinearMap.comp_apply, lm_e, lm_sv, M.act_mul]
    cases d.tab i j
    · simp [objLin]
    · simp
  let L : R →ₗ[F] Vec F n →ₗ[F] Vec F n := M.opLin.comp d.lin.toLinearMap
  let c : (Vec F n →ₗ[F] Vec F n) →ₗ[F] (Vec F n →ₗ[F] Vec F n) →ₗ[F]
      Vec F n →ₗ[F] Vec F n := LinearMap.llcomp F (Vec F n) (Vec F n) (Vec F n)
  have hy (i : Fin 23) :
      L.comp (LinearMap.mul F R (d.b i)) = (c (L (d.b i))).comp L := by
    apply eq_on_b (d := d)
    intro j
    simpa only [L, LinearMap.comp_apply, LinearMap.mul_apply', c, LinearMap.llcomp_apply',
      objLin, LinearEquiv.coe_coe]
      using hb i j
  have hx (y : R) : L.comp ((LinearMap.mul F R).flip y) =
      (c.flip (L y)).comp L := by
    apply eq_on_b (d := d)
    intro i
    exact DFunLike.congr_fun (hy i) y
  simpa only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply',
      c, LinearMap.llcomp_apply', L, objLin, LinearEquiv.coe_coe]
    using DFunLike.congr_fun (hx b) a

lemma eq_one (M : Rep d n) : M.objLin 1 = LinearMap.id := by
  apply ext_e
  intro i
  ext j
  rw [objLin, d.one_coord, identV, map_sum]
  simpa only [LinearMap.sum_apply, Finset.sum_apply, opLin_e, lm_e, LinearMap.id_apply]
    using M.act_one i j

def Carrier {n : ℕ} (_ : Rep d n) := Vec F n

instance (M : Rep d n) : AddCommGroup M.Carrier := inferInstanceAs (AddCommGroup (Vec F n))
instance [Finite F] (M : Rep d n) : Finite M.Carrier := inferInstanceAs (Finite (Vec F n))

instance (M : Rep d n) : SMul R M.Carrier := ⟨fun a v => M.objLin a v⟩

lemma smul_apply (M : Rep d n) (a : R) (v : M.Carrier) :
    a • v = M.objLin a v := rfl

instance (M : Rep d n) : Module R M.Carrier :=
  Module.ofMinimalAxioms
    (fun a => map_add (M.objLin a))
    (fun a b v => DFunLike.congr_fun (map_add (M.opLin.comp d.lin.toLinearMap) a b) v)
    (fun a b v => DFunLike.congr_fun (M.eq_comp a b) v)
    (fun v => DFunLike.congr_fun M.eq_one v)

abbrev obj (M : Rep d n) : ModuleCat R := ModuleCat.of R M.Carrier

instance [Finite F] (M : Rep d n) : Finite M.obj := inferInstanceAs (Finite M.Carrier)

def linHom (M : Rep d n) (N : Rep d m) (f : Table F n m)
    (hf : ∀ (a : Fin 23) (i : Fin n) (j : Fin m),
      ev f (M.act a i) j = ev (N.act a) (f i) j) :
    M.obj ⟶ N.obj :=
  ModuleCat.ofHom
    { toFun := lm f
      map_add' := map_add _
      map_smul' := by
        intro a v
        have h₁ (i : Fin 23) :
            (lm f).comp (M.objLin (d.b i)) = (N.objLin (d.b i)).comp (lm f) := by
          rw [objLin_b, objLin_b]
          apply ext_e
          intro s
          ext t
          simp only [LinearMap.comp_apply, lm_e, lm_sv]
          exact hf i s t
        let L : R →ₗ[F] Vec F n →ₗ[F] Vec F m :=
          (LinearMap.llcomp F (Vec F n) (Vec F n) (Vec F m) (lm f)).comp
            (M.opLin.comp d.lin.toLinearMap)
        let G : R →ₗ[F] Vec F n →ₗ[F] Vec F m :=
          ((LinearMap.llcomp F (Vec F n) (Vec F m) (Vec F m)).flip (lm f)).comp
            (N.opLin.comp d.lin.toLinearMap)
        have h₂ : L = G := by
          apply eq_on_b
          intro b
          exact h₁ b
        exact DFunLike.congr_fun (DFunLike.congr_fun h₂ a) v }

end Rep
end Counterexample

namespace Counterexample

open CategoryTheory CategoryTheory.Limits

section MatrixChecks

variable {F : Type} [Field F] {a b c : ℕ}

lemma comp_id_of_rows (f : Table F a b) (g : Table F b a)
    (eq : ∀ i j : Fin a, ev g (f i) j = e i j) :
    (lm g).comp (lm f) = LinearMap.id := by
  apply ext_e
  intro i
  funext j
  simpa only [LinearMap.comp_apply, lm_e, lm_sv, LinearMap.id_apply] using eq i j

lemma comp_zero_of_rows (f : Table F a b) (g : Table F b c)
    (eq : ∀ (i : Fin a) (j : Fin c), ev g (f i) j = 0) :
    (lm g).comp (lm f) = 0 := by
  apply ext_e
  intro i
  funext j
  simpa only [LinearMap.comp_apply, lm_e, lm_sv, LinearMap.zero_apply, Pi.zero_apply] using eq i j

lemma decomp_of_rows (f : Table F a b) (g : Table F b c) (l : Table F b a) (r : Table F c b)
    (eq : ∀ i j : Fin b, ev f (l i) j + ev r (g i) j = e i j) :
    (lm f).comp (lm l) + (lm r).comp (lm g) = LinearMap.id := by
  apply ext_e
  intro i
  funext j
  simpa only [LinearMap.add_apply, Pi.add_apply, LinearMap.comp_apply,
    lm_e, lm_sv, LinearMap.id_apply] using eq i j

lemma sum_comp_id_of_rows (f₁ f₂ : Table F a b) (g₁ g₂ : Table F b a)
    (eq : ∀ i j : Fin a, ev g₁ (f₁ i) j + ev g₂ (f₂ i) j = e i j) :
    (lm g₁).comp (lm f₁) + (lm g₂).comp (lm f₂) = LinearMap.id := by
  apply ext_e
  intro i
  funext j
  simpa only [LinearMap.add_apply, Pi.add_apply, LinearMap.comp_apply,
    lm_e, lm_sv, LinearMap.id_apply] using eq i j

lemma id_on_apply {n : ℕ} {p : Vec F n →ₗ[F] Vec F n}
    (hp : p = LinearMap.id) (x : Vec F n) : p x = x := DFunLike.congr_fun hp x

lemma zero_on_apply {n m : ℕ} {p : Vec F n →ₗ[F] Vec F m}
    (hp : p = 0) (x : Vec F n) : p x = 0 := DFunLike.congr_fun hp x

end MatrixChecks

section ModuleChecks
variable {F : Type} [Field F] {R : Type} [Ring R] [Algebra F R] {d : Coords F R}
variable {a b c : ℕ} (X : Rep d a) (Y : Rep d b) (Z : Rep d c)

structure CertifiedHom where
  data : Table F a b
  valid : ∀ (i : Fin 23) (j : Fin a) (k : Fin b),
    ev data (X.act i j) k = ev (Y.act i) (data j) k

variable {X Y Z}

namespace CertifiedHom

def hom (f : CertifiedHom X Y) : X.obj ⟶ Y.obj := X.linHom Y f.data f.valid

lemma leftinv (f : CertifiedHom X Y) (l : Table F b a)
    (hf : ∀ i j : Fin a, ev l (f.data i) j = e i j) :
    Function.LeftInverse (lm l) f.hom :=
  fun x => id_on_apply (comp_id_of_rows f.data l hf) x

lemma rightinv (f : CertifiedHom X Y) (r : Table F b a)
    (hf : ∀ i j : Fin b, ev f.data (r i) j = e i j) :
    Function.RightInverse (lm r) f.hom :=
  fun x => id_on_apply (comp_id_of_rows r f.data hf) x

def retract (f : CertifiedHom X Y) (g : CertifiedHom Y X)
    (h : ∀ i j : Fin a, ev g.data (f.data i) j = e i j) :
    Retract X.obj Y.obj :=
  ⟨f.hom, g.hom, ModuleCat.hom_ext <| LinearMap.ext fun x => id_on_apply (comp_id_of_rows f.data g.data h) x⟩

abbrev complex (f : CertifiedHom X Y) (g : CertifiedHom Y Z)
    (h : ∀ (i : Fin a) (j : Fin c), ev g.data (f.data i) j = 0) :
    ShortComplex (ModuleCat R) :=
  ShortComplex.mk f.hom g.hom (ModuleCat.hom_ext <| LinearMap.ext fun x =>
    zero_on_apply (comp_zero_of_rows f.data g.data h) x)

lemma shortExact (f : CertifiedHom X Y) (g : CertifiedHom Y Z)
    (h : ∀ (i : Fin a) (j : Fin c), ev g.data (f.data i) j = 0)
    (l : Table F b a) (r : Table F c b)
    (hl : ∀ i j : Fin a, ev l (f.data i) j = e i j)
    (hr : ∀ i j : Fin c, ev g.data (r i) j = e i j)
    (hd : ∀ i j : Fin b, ev f.data (l i) j + ev r (g.data i) j = e i j) :
    (f.complex g h).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (fun y =>
    ⟨fun hy => ⟨lm l y, by
        have hh : (show Vec F b from f.hom (lm l y)) + lm r (g.hom y) = y :=
          id_on_apply (decomp_of_rows f.data g.data l r hd) y
        change g.hom y = 0 at hy
        have hg : (lm r) (g.hom y) = 0 := by
          rw [hy]
          exact (lm r).map_zero
        rw [hg, add_zero] at hh
        exact hh⟩,
      fun ⟨x, hx⟩ => by
        rw [← hx]
        exact zero_on_apply (comp_zero_of_rows f.data g.data h) x⟩)
  mono_f := (ModuleCat.mono_iff_injective _).mpr (f.leftinv l hl).injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (g.rightinv r hr).surjective

end CertifiedHom
end ModuleChecks
end Counterexample

namespace Counterexample

open CategoryTheory CategoryTheory.Limits

section Standard

variable {F : Type} [Field F] {R : Type} [Ring R] [Algebra F R] {d : Coords F R}

abbrev Reg : ModuleCat R := ModuleCat.of R R

noncomputable abbrev Coind : ModuleCat R :=
  (ModuleCat.coextendScalars (algebraMap F R)).obj (ModuleCat.of F F)

lemma coind_injective : Injective (Coind (F := F) (R := R)) := by
  have : Module.Injective F F := Module.injective_of_isSemisimpleRing F F
  have : Injective (ModuleCat.of F F) := Module.injective_object_of_injective_module F F
  exact (ModuleCat.restrictCoextendScalarsAdj (algebraMap F R)).map_injective _ inferInstance

lemma regAction_matches (M : Rep d 23)
    (h : ∀ a i, sv (M.act a i) = eo (d.tab a i)) (r : R) (v : Vec F 23) :
    M.objLin r v = d.lin (r * d.lin.symm v) := by
  let L := M.opLin.comp d.lin.toLinearMap
  let U := ((LinearMap.mul F R).compr₂ d.lin.toLinearMap).compl₂ d.lin.symm.toLinearMap
  have H : L = U := by
    apply Rep.eq_on_b (d := d)
    intro a
    apply ext_e
    intro i
    have hl : L (d.b a) (e i) = sv (M.act a i) := by
      change M.objLin (d.b a) (e i) = _
      rw [Rep.objLin_b, lm_e]
    rw [hl, h]
    exact (d.basis_mul a i).symm
  exact LinearMap.congr_fun₂ H r v

def regIso (M : Rep d 23) (h : ∀ a i, sv (M.act a i) = eo (d.tab a i)) :
    M.obj ≅ (Reg (R := R)) :=
  (show M.Carrier ≃ₗ[R] R from
    { toAddEquiv := d.lin.symm.toAddEquiv
      map_smul' := fun r v => d.lin.injective (by
        change d.lin (d.lin.symm (M.objLin r v)) = d.lin (r * d.lin.symm v)
        rw [LinearEquiv.apply_symm_apply]
        exact regAction_matches M h r v) }).toModuleIso

noncomputable abbrev Rest (F R : Type) [Field F] [Ring R] [Algebra F R] :=
  (ModuleCat.restrictScalars (algebraMap F R)).obj (Reg (R := R))

noncomputable def restCoord (d : Coords F R) : Rest F R ≃ₗ[F] Vec F 23 :=
  { toAddEquiv := d.lin.toAddEquiv
    map_smul' := fun s r => by
      change d.lin ((algebraMap F R s) * (show R from r)) = s • d.lin (show R from r)
      rw [← Algebra.smul_def, map_smul] }

noncomputable def evalEncoding (d : Coords F R) (v : Vec F 23) : Rest F R →ₗ[F] F :=
  (extend (fun i => v i)).comp (restCoord d).toLinearMap

@[simp] lemma evalEncoding_b (d : Coords F R) (v : Vec F 23) (i : Fin 23) :
    evalEncoding d v (d.b i) = v i := by
  change extend (fun i => v i) (d.lin (d.b i)) = _
  rw [Coords.lin_b, extend_e]

lemma ext_on_b_dual (d : Coords F R) {f g : Rest F R →ₗ[F] F}
    (h : ∀ i, f (d.b i) = g (d.b i)) : f = g := by
  have h' : f.comp (restCoord d).symm.toLinearMap =
      g.comp (restCoord d).symm.toLinearMap := ext_e h
  apply LinearMap.ext
  intro r
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    using DFunLike.congr_fun h' (restCoord d r)

noncomputable def evalLin (d : Coords F R) : Vec F 23 →ₗ[F] (Rest F R →ₗ[F] F) :=
  { toFun := evalEncoding d
    map_add' x y := ext_on_b_dual d (fun i => by
      change evalEncoding d (x+y) (d.b i) =
        evalEncoding d x (d.b i) + evalEncoding d y (d.b i)
      simp only [evalEncoding_b, Pi.add_apply])
    map_smul' s x := ext_on_b_dual d (fun i => by
      change evalEncoding d (s • x) (d.b i) = s • evalEncoding d x (d.b i)
      simp only [evalEncoding_b, Pi.smul_apply]) }

@[simp] lemma evalLin_apply (d : Coords F R) (v : Vec F 23) :
    evalLin d v = evalEncoding d v := rfl

noncomputable def rightActionLin (d : Coords F R) : R →ₗ[F] Rest F R →ₗ[F] Rest F R :=
  LinearMap.mk₂ F (fun r a => (show R from a) * r)
    (fun r r' a => mul_add (show R from a) r r')
    (fun s r a =>
      (Algebra.mul_smul_comm s (show R from a) r).trans (Algebra.smul_def s _))
    (fun r a b => add_mul (show R from a) (show R from b) r)
    (fun s r a => mul_assoc (algebraMap F R s) (show R from a) r)

set_option maxRecDepth 2000 in
lemma coindAction_matches (M : Rep d 23)
    (h : ∀ a i j, sv (M.act a i) j =
      (d.tab j a).elim 0 (fun p => e i p))
    (r : R) (v : Vec F 23) :
    evalEncoding d (M.objLin r v) = (evalEncoding d v).comp (rightActionLin d r) := by
  let L : R →ₗ[F] Vec F 23 →ₗ[F] (Rest F R →ₗ[F] F) :=
    (M.opLin.comp d.lin.toLinearMap).compr₂ (evalLin d)
  let C : (Rest F R →ₗ[F] F) →ₗ[F] (Rest F R →ₗ[F] Rest F R) →ₗ[F]
      Rest F R →ₗ[F] F := LinearMap.llcomp F (Rest F R) (Rest F R) F
  let U : R →ₗ[F] Vec F 23 →ₗ[F] (Rest F R →ₗ[F] F) :=
    C.flip.compl₁₂ (rightActionLin d) (evalLin d)
  have H : L = U := by
    refine Rep.eq_on_b (f := L) (g := U) (d := d) (fun a => ?_)
    refine ext_e (f := L (d.b a)) (g := U (d.b a)) (fun i => ?_)
    apply ext_on_b_dual d
    intro j
    have hL : L (d.b a) (e i) = evalEncoding d (M.objLin (d.b a) (e i)) := rfl
    have hU : U (d.b a) (e i) = (evalEncoding d (e i)).comp (rightActionLin d (d.b a)) := rfl
    let evaluation : (Rest F R →ₗ[F] F) → F := fun f => f (d.b j)
    have hv : M.objLin (d.b a) (e i) = sv (M.act a i) := by
      rw [Rep.objLin_b, lm_e]
    have left : L (d.b a) (e i) (d.b j) = sv (M.act a i) j :=
      (congrArg evaluation hL).trans
        ((congrArg (fun z => evalEncoding d z (d.b j)) hv).trans (evalEncoding_b d _ j))
    let g : R → F := fun x => evalEncoding d (e i) (show Rest F R from x)
    have right : U (d.b a) (e i) (d.b j) = (d.tab j a).elim 0 (fun p => e i p) := by
      calc
        _ = evaluation ((evalEncoding d (e i)).comp (rightActionLin d (d.b a))) :=
          congrArg evaluation hU
        _ = g (d.b j * d.b a) := rfl
        _ = g ((d.tab j a).elim 0 d.b) := congrArg g (d.b_mul j a)
        _ = _ := by
          cases d.tab j a
          · exact (evalEncoding d (e i)).map_zero
          · exact evalEncoding_b d (e i) _
    exact left.trans ((h a i j).trans right.symm)
  simpa only [L, U, C, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    LinearMap.comp_apply, LinearMap.llcomp_apply', Rep.objLin, evalLin_apply, LinearEquiv.coe_coe]
    using LinearMap.congr_fun₂ H r v

noncomputable def coindIso (M : Rep d 23)
    (h : ∀ a i j, sv (M.act a i) j =
      (d.tab j a).elim 0 (fun p => e i p)) :
    M.obj ≅ Coind (F := F) (R := R) :=
  (show M.Carrier ≃ₗ[R] (Coind (F := F) (R := R)) from
    { toFun := evalEncoding d
      invFun := fun f i => f (d.b i)
      left_inv := fun v => funext (evalEncoding_b d v)
      right_inv := fun _ => ext_on_b_dual d (fun _ => evalEncoding_b d _ _)
      map_add' := fun x y => (evalLin d).map_add x y
      map_smul' := fun r x => coindAction_matches M h r x }).toModuleIso

end Standard

section SumCertificates

variable {R : Type} [Ring R] {X Y : ModuleCat R}

lemma injective_from_two [Injective Y] (f₁ f₂ : X ⟶ Y) (g₁ g₂ : Y ⟶ X)
    (h : f₁ ≫ g₁ + f₂ ≫ g₂ = 𝟙 X) : Injective X where
  factors q i _ := by
    obtain ⟨g, hg⟩ := Injective.factors (q ≫ f₁) i
    obtain ⟨k, hk⟩ := Injective.factors (q ≫ f₂) i
    use g ≫ g₁ + k ≫ g₂
    rw [Preadditive.comp_add, ← Category.assoc, hg, ← Category.assoc, hk,
      Category.assoc, Category.assoc, ← Preadditive.comp_add, h, Category.comp_id]

noncomputable def piRetract (ι : Type) (r : Retract X Y) :
    Retract (ModuleCat.of R (ι → X)) (ModuleCat.of R (ι → Y)) where
  i := ModuleCat.ofHom <| LinearMap.pi fun i => r.i.hom.comp (LinearMap.proj i)
  r := ModuleCat.ofHom <| LinearMap.pi fun i => r.r.hom.comp (LinearMap.proj i)
  retract := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext i
    change r.r.hom (r.i.hom (x i)) = x i
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp r.retract) (x i)

end SumCertificates

end Counterexample

namespace Counterexample

open CategoryTheory

section

variable {F : Type} [Field F] {m n : ℕ}

def col (r : Row F n) (j : Fin n) : F :=
  (r.map fun (i,c) => if i = j then c else 0).sum

lemma sv_col (r : Row F n) (j : Fin n) : sv r j = col r j := by
  induction r with
  | nil => rfl
  | cons pair r ih =>
    rcases pair with ⟨i,c⟩
    change (c • e (F := F) i + sv r : Vec F n) j = (if i = j then c else 0) + col r j
    rw [Pi.add_apply, ih]
    by_cases h : i = j
    · subst j
      simp [e]
    · simp [e, Pi.single_eq_of_ne (Ne.symm h), h]

lemma col_off_support (r : Row F n) (j : Fin n) (h : j ∉ r.map Prod.fst) :
    col r j = 0 := by
  induction r with
  | nil => rfl
  | cons pair r ih =>
    rcases pair with ⟨i,c⟩
    have h' : j ≠ i ∧ j ∉ r.map Prod.fst := by simpa using h
    change (if i = j then c else 0) + col r j = 0
    simp [Ne.symm h'.1, ih h'.2]

variable [DecidableEq F] in
def agree (r s : Row F n) : Bool :=
  ((r.map Prod.fst) ++ (s.map Prod.fst)).all (fun j => decide (col r j = col s j))

variable [DecidableEq F] in
lemma agree_sound (r s : Row F n) (h : agree r s = true) : sv r = sv s := by
  funext j
  rw [sv_col, sv_col]
  by_cases hm : j ∈ r.map Prod.fst ++ s.map Prod.fst
  · exact of_decide_eq_true (List.all_eq_true.mp h j hm)
  · have hm' : j ∉ r.map Prod.fst ∧ j ∉ s.map Prod.fst := by simpa using hm
    rw [col_off_support _ _ hm'.1, col_off_support _ _ hm'.2]

def rowComp (f : Table F m n) (r : Row F m) : Row F n :=
  r.flatMap fun (i,c) => (f i).map (fun (j,t) => (j,c*t))

lemma sv_append (r s : Row F n) : sv (r ++ s) = sv r + sv s := by
  simp [sv]

lemma sv_scale (c : F) (r : Row F n) :
    sv (r.map fun (j,t) => (j,c*t)) = c • sv r := by
  induction r with
  | nil => simp [sv]
  | cons pair r ih =>
    rcases pair with ⟨j,t⟩
    change (c*t) • e j + sv (r.map fun (j,t) => (j,c*t)) = c • (t • e j + sv r)
    rw [ih, smul_add, mul_smul]

lemma rowComp_sound (f : Table F m n) (r : Row F m) :
    sv (rowComp f r) = (lm f) (sv r) := by
  induction r with
  | nil => simp [rowComp, sv]
  | cons pair r ih =>
    rcases pair with ⟨i,c⟩
    change sv ((f i).map (fun (j,t) => (j,c*t)) ++ rowComp f r) =
      lm f (c • e i + sv r)
    rw [sv_append, ih, sv_scale, map_add, map_smul, lm_e]

end

section

variable {F : Type} [Field F] [DecidableEq F] {R : Type} [Ring R] [Algebra F R] {d : Coords F R}
variable {n m : ℕ}

def certifiedRep (act : Fin 23 → Table F n n)
    (one_ok : ∀ i j : Fin n,
      (∑ k : Fin 5, col (act (vertex k) i) j) = e i j)
    (mul_ok : ∀ (i j : Fin 23) (s : Fin n),
      agree (rowComp (act i) (act j s)) ((d.tab i j).elim [] (fun k => act k s)) = true) :
    Rep d n where
  act := act
  act_one i j := by
    simpa only [sv_col] using one_ok i j
  act_mul i j s t := by
    have h := congrFun (agree_sound _ _ (mul_ok i j s)) t
    rw [rowComp_sound, lm_sv] at h
    cases ht : d.tab i j <;> simpa [ht, sv, Option.elim] using h

def certifiedHom (X : Rep d n) (Y : Rep d m) (f : Table F n m)
    (ok : ∀ (a : Fin 23) (i : Fin n),
      agree (rowComp f (X.act a i)) (rowComp (Y.act a) (f i)) = true) :
    CertifiedHom X Y :=
  ⟨f, fun a i j => by
    have h := congrFun (agree_sound _ _ (ok a i)) j
    simpa only [rowComp_sound, lm_sv] using h⟩

end
end Counterexample

namespace Counterexample

open CategoryTheory CategoryTheory.Limits

/-
Sparse rows record the images of the basis vectors. Coefficients are taken in ZMod 3.
The checks certify module actions, morphisms, and linear splittings used for exactness.
-/

def arrRows {m n : ℕ} (a : Array (Row K n)) (i : Fin m) : Row K n :=
  (a[i.val]?).getD []

def arrAct {n : ℕ} (a : Array (Array (Row K n))) (i : Fin 23) : Table K n n :=
  arrRows ((a[i.val]?).getD #[])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftRegular : Rep lcoord 23 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [], [(5, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], [], [(6, 1)], [(7, 1)], [], [], [], [], [], [], [(14, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [(2, 1)], [], [], [], [], [], [(8, 1)], [], [], [], [], [], [], [(15, 1)], [], [], [], [], [], [], []],
    #[[], [], [], [(3, 1)], [], [], [], [], [], [(9, 1)], [(10, 1)], [(11, 1)], [], [], [], [], [(16, 1)], [(17, 1)], [(18, 1)], [], [], [(21, 1)], []],
    #[[], [], [], [], [(4, 1)], [], [], [], [], [], [], [], [(12, 1)], [(13, 1)], [], [], [], [], [], [(19, 1)], [(20, 1)], [], [(22, 1)]],
    #[[], [], [], [(5, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[(6, 1)], [], [], [], [], [(14, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [(7, 1)], [], [], [], [], [], [], [], [], [(14, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [(8, 1)], [], [], [], [], [], [(15, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [(9, 1)], [], [], [], [], [(16, 1)], [(17, 1)], [], [], [], [], [], [], [(21, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [], [(10, 1)], [], [], [], [], [], [], [], [(17, 1)], [], [], [], [], [], [], [(21, 1)], [], [], [], []],
    #[[], [], [], [], [(11, 1)], [], [], [], [], [], [], [], [], [(18, 1)], [], [], [], [], [], [], [(21, 1)], [], []],
    #[[], [], [(12, 1)], [], [], [], [], [], [(19, 1)], [], [], [], [], [], [], [(22, 1)], [], [], [], [], [], [], []],
    #[[], [], [], [(13, 1)], [], [], [], [], [], [(19, 1)], [(20, 1)], [], [], [], [], [], [], [(22, 1)], [], [], [], [], []],
    #[[], [], [], [(14, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [(15, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[(16, 1)], [], [], [], [], [(21, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [(17, 1)], [], [], [], [], [], [], [], [], [(21, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [(18, 1)], [], [], [], [], [], [], [(21, 1)], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [(19, 1)], [], [], [], [], [], [(22, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [(20, 1)], [], [], [], [], [], [], [], [(22, 1)], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [(21, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [(22, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def dualRightRegular : Rep lcoord 23 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [], [], [(6, 1)], [], [], [], [], [], [], [], [], [], [(16, 1)], [], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], [], [], [], [(8, 1)], [(9, 1)], [], [], [], [], [], [], [], [], [], [(19, 1)], [], [], []],
    #[[], [], [(2, 1)], [], [], [], [], [], [], [], [], [], [(12, 1)], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [(3, 1)], [], [(5, 1)], [], [], [], [], [(10, 1)], [], [], [(13, 1)], [(14, 1)], [], [], [], [(18, 1)], [], [(20, 1)], [(21, 1)], []],
    #[[], [], [], [], [(4, 1)], [], [], [(7, 1)], [], [], [], [(11, 1)], [], [], [], [(15, 1)], [], [(17, 1)], [], [], [], [], [(22, 1)]],
    #[[], [], [], [], [], [(0, 1)], [], [], [], [], [], [], [], [], [(6, 1)], [], [], [], [], [], [], [(16, 1)], []],
    #[[], [], [], [], [], [], [(1, 1)], [], [], [], [], [], [], [], [], [], [(9, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [(1, 1)], [], [], [], [], [], [], [], [(8, 1)], [], [(9, 1)], [], [], [], [], [(19, 1)]],
    #[[], [], [], [], [], [], [], [], [(2, 1)], [], [], [], [], [], [], [], [], [], [], [(12, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [], [], [], [], [(13, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [], [], [], [], [(13, 1)], [(18, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [(10, 1)], [], [], [], [], [(20, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [(4, 1)], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [(4, 1)], [(7, 1)], [], [], [], [(11, 1)], [], [], [(17, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [(1, 1)], [], [], [], [], [], [], [(9, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(2, 1)], [], [], [], [], [], [], [(12, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [(13, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [(10, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(4, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(4, 1)], [(11, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(3, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(4, 1)]]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def dualLeftRegular : Rep rcoord 23 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [], [(5, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], [], [(6, 1)], [(7, 1)], [], [], [], [], [], [], [(14, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [(2, 1)], [], [], [], [], [], [(8, 1)], [], [], [], [], [], [], [(15, 1)], [], [], [], [], [], [], []],
    #[[], [], [], [(3, 1)], [], [], [], [], [], [(9, 1)], [(10, 1)], [(11, 1)], [], [], [], [], [(16, 1)], [(17, 1)], [(18, 1)], [], [], [(21, 1)], []],
    #[[], [], [], [], [(4, 1)], [], [], [], [], [], [], [], [(12, 1)], [(13, 1)], [], [], [], [], [], [(19, 1)], [(20, 1)], [], [(22, 1)]],
    #[[], [], [], [], [], [(3, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(0, 1)], [], [], [], [], [], [], [], [(5, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [(4, 1)], [], [], [], [], [], [], [(13, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [(1, 1)], [], [], [], [], [], [], [(7, 1)], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [(1, 1)], [], [], [], [], [], [], [(6, 1)], [(7, 1)], [], [], [], [(14, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [], [(11, 1)], [], [], [], [(18, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [(4, 1)], [], [], [], [], [], [], [(13, 1)], [], [], [(20, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [(2, 1)], [], [], [], [], [], [], [(8, 1)], [], [], [(15, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [(9, 1)], [(10, 1)], [], [(17, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(4, 1)], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(0, 1)], [], [], [], [], [(5, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(4, 1)], [], [], [], [(13, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [(10, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(1, 1)], [], [], [(7, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [(11, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(3, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(4, 1)]]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftRegularIso : leftRegular.obj ≅ (Reg (R := A)) :=
  regIso leftRegular (fun a i => funext fun j =>
    (show ∀ a i j, sv (leftRegular.act a i) j = eo (lcoord.tab a i) j from by decide +kernel) a i j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma dualRightInjective : Injective dualRightRegular.obj := by
  haveI : Injective (Coind (F := K) (R := A)) := coind_injective
  exact (coindIso dualRightRegular (by decide +kernel)).retract.injective

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma dualLeftInjective : Injective dualLeftRegular.obj := by
  haveI : Injective (Coind (F := K) (R := Aᵐᵒᵖ)) := coind_injective
  exact (coindIso dualLeftRegular (by decide +kernel)).retract.injective


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftPI : Rep lcoord 14 :=
  certifiedRep (arrAct #[
    #[[], [(1, 1)], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [(4, 1)], [], [], [], [], [(9, 1)], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [(11, 1)], [], []],
    #[[(0, 1)], [], [(2, 1)], [], [], [(5, 1)], [], [(7, 1)], [], [], [(10, 1)], [], [(12, 1)], []],
    #[[], [], [], [(3, 1)], [], [], [(6, 1)], [], [(8, 1)], [], [], [], [], [(13, 1)]],
    #[[(1, 1)], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [(4, 1)], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [(4, 1)], [], [], [], [], [(9, 1)], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [(11, 1)], [], [], [], []],
    #[[], [], [], [], [(7, 1)], [], [], [], [], [(12, 1)], [], [], [], []],
    #[[(2, 1)], [], [], [], [], [(7, 1)], [], [], [], [], [(12, 1)], [], [], []],
    #[[], [], [], [(5, 1)], [], [], [(7, 1)], [], [(10, 1)], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [(13, 1)], [], []],
    #[[(3, 1)], [], [(6, 1)], [], [], [], [], [], [], [], [], [], [(13, 1)], []],
    #[[(4, 1)], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [(11, 1)], [], [], [], [], []],
    #[[], [(7, 1)], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [(7, 1)], [], [], [], [], [(12, 1)], [], [], [], [], []],
    #[[(5, 1)], [], [(7, 1)], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [(13, 1)], [], [], [], []],
    #[[(6, 1)], [], [], [], [], [], [], [], [], [], [(13, 1)], [], [], []],
    #[[(7, 1)], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [(13, 1)], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rightPdual : Rep lcoord 14 :=
  certifiedRep (arrAct #[
    #[[], [], [], [], [(4, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], [], [], [], [], [], [], [(11, 1)], [], []],
    #[[], [], [], [], [], [], [], [], [], [(9, 1)], [], [], [], []],
    #[[(0, 1)], [], [(2, 1)], [], [], [], [(6, 1)], [(7, 1)], [], [], [(10, 1)], [], [(12, 1)], []],
    #[[], [], [], [(3, 1)], [], [(5, 1)], [], [], [(8, 1)], [], [], [], [], [(13, 1)]],
    #[[], [], [], [], [], [], [], [(4, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [(1, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [(1, 1)], [], [], [], [], [], [], [], [(11, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [(9, 1)], [], []],
    #[[], [(0, 1)], [], [], [], [], [], [], [], [], [], [(10, 1)], [], []],
    #[[], [], [(0, 1)], [], [], [], [], [(6, 1)], [], [], [], [], [(10, 1)], []],
    #[[], [], [], [(0, 1)], [], [(2, 1)], [], [], [], [], [], [], [], [(12, 1)]],
    #[[], [], [], [], [], [], [], [], [], [(8, 1)], [], [], [], []],
    #[[], [], [], [], [], [], [(3, 1)], [(5, 1)], [], [], [(8, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [(1, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [(9, 1)]],
    #[[], [], [], [], [(0, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [(0, 1)], [], [], [], [], [], [], [], [(10, 1)]],
    #[[], [], [], [], [], [], [(0, 1)], [(2, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [(8, 1)], [], []],
    #[[], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [(8, 1)], []],
    #[[], [], [], [], [], [], [], [(0, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [(8, 1)]]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftPI_regular_i : CertifiedHom leftPI leftRegular :=
  certifiedHom leftPI leftRegular (arrRows #[[(3, 1)], [(5, 1)], [(10, 1)], [(13, 1)], [(14, 1)], [(18, 1)], [(20, 1)], [(21, 1)], [(4, 1)], [(7, 1)], [(11, 1)], [(15, 1)], [(17, 1)], [(22, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftPI_regular_r : CertifiedHom leftRegular leftPI :=
  certifiedHom leftRegular leftPI (arrRows #[[], [], [], [(0, 1)], [(8, 1)], [(1, 1)], [], [(9, 1)], [], [], [(2, 1)], [(10, 1)], [], [(3, 1)], [(4, 1)], [(11, 1)], [], [(12, 1)], [(5, 1)], [], [(6, 1)], [(7, 1)], [(13, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftPI_regular : Retract leftPI.obj leftRegular.obj := leftPI_regular_i.retract leftPI_regular_r (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftPI_dual_i : CertifiedHom leftPI rightPdual :=
  certifiedHom leftPI rightPdual (arrRows #[[(7, 1)], [(4, 1)], [(6, 1)], [(5, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(0, 1)], [(13, 1)], [(11, 1)], [(12, 1)], [(9, 1)], [(10, 1)], [(8, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftPI_dual_r : CertifiedHom rightPdual leftPI :=
  certifiedHom rightPdual leftPI (arrRows #[[(7, 1)], [(4, 1)], [(5, 1)], [(6, 1)], [(1, 1)], [(3, 1)], [(2, 1)], [(0, 1)], [(13, 1)], [(11, 1)], [(12, 1)], [(9, 1)], [(10, 1)], [(8, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftPI_dual : Retract leftPI.obj rightPdual.obj := leftPI_dual_i.retract leftPI_dual_r (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rightPdual_dualRegular_i : CertifiedHom rightPdual dualRightRegular :=
  certifiedHom rightPdual dualRightRegular (arrRows #[[(3, 1)], [(9, 1)], [(10, 1)], [(11, 1)], [(16, 1)], [(17, 1)], [(18, 1)], [(21, 1)], [(4, 1)], [(12, 1)], [(13, 1)], [(19, 1)], [(20, 1)], [(22, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rightPdual_dualRegular_r : CertifiedHom dualRightRegular rightPdual :=
  certifiedHom dualRightRegular rightPdual (arrRows #[[], [], [], [(0, 1)], [(8, 1)], [], [], [], [], [(1, 1)], [(2, 1)], [(3, 1)], [(9, 1)], [(10, 1)], [], [], [(4, 1)], [(5, 1)], [(6, 1)], [(11, 1)], [(12, 1)], [(7, 1)], [(13, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rightPdual_dualRegular : Retract rightPdual.obj dualRightRegular.obj := rightPdual_dualRegular_i.retract rightPdual_dualRegular_r (by decide +kernel)

lemma rightPdual_inj : Injective rightPdual.obj := letI := dualRightInjective; rightPdual_dualRegular.injective

lemma leftPI_inj : Injective leftPI.obj := letI := rightPdual_inj; leftPI_dual.injective

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftPI_embed1 : CertifiedHom leftRegular leftPI :=
  certifiedHom leftRegular leftPI (arrRows #[[(1, 1)], [], [], [], [], [], [(4, 1)], [], [], [], [], [], [], [], [], [], [(7, 1)], [], [], [], [], [], []]) (by decide +kernel)

def leftPI_back1 : Table K 14 23 := arrRows #[[], [(0, 1)], [], [], [(6, 1)], [], [], [(16, 1)], [], [], [], [], [], []]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftPI_embed2 : CertifiedHom leftRegular leftPI :=
  certifiedHom leftRegular leftPI (arrRows #[[], [(9, 1)], [], [], [], [], [], [], [(11, 1)], [(12, 1)], [], [], [], [], [], [], [], [], [], [(13, 1)], [], [], []]) (by decide +kernel)

def leftPI_back2 : Table K 14 23 := arrRows #[[], [], [], [], [], [], [], [], [], [(1, 1)], [], [(8, 1)], [(9, 1)], [(19, 1)]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftPI_embed3 : CertifiedHom leftRegular leftPI :=
  certifiedHom leftRegular leftPI (arrRows #[[], [], [(11, 1)], [], [], [], [], [], [], [], [], [], [(13, 1)], [], [], [], [], [], [], [], [], [], []]) (by decide +kernel)

def leftPI_back3 : Table K 14 23 := arrRows #[[], [], [], [], [], [], [], [], [], [], [], [(2, 1)], [], [(12, 1)]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftPI_embed4 : CertifiedHom leftRegular leftPI :=
  certifiedHom leftRegular leftPI (arrRows #[[], [], [], [(0, 1)], [], [(1, 1)], [], [], [], [], [(2, 1)], [], [], [(3, 1)], [(4, 1)], [], [], [], [(5, 1)], [], [(6, 1)], [(7, 1)], []]) (by decide +kernel)

def leftPI_back4 : Table K 14 23 := arrRows #[[(3, 1)], [(5, 1)], [(10, 1)], [(13, 1)], [(14, 1)], [(18, 1)], [(20, 1)], [(21, 1)], [], [], [], [], [], []]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftPI_embed5 : CertifiedHom leftRegular leftPI :=
  certifiedHom leftRegular leftPI (arrRows #[[], [], [], [], [(8, 1)], [], [], [(9, 1)], [], [], [], [(10, 1)], [], [], [], [(11, 1)], [], [(12, 1)], [], [], [], [], [(13, 1)]]) (by decide +kernel)

def leftPI_back5 : Table K 14 23 := arrRows #[[], [], [], [], [], [], [], [], [(4, 1)], [(7, 1)], [(11, 1)], [(15, 1)], [(17, 1)], [(22, 1)]]

/- The witness w0 is the field dual of the right projective at vertex 3.
The objects w1, w2 and w3 are its successive kernels in the displayed projective resolution. -/


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def w0 : Rep lcoord 3 :=
  certifiedRep (arrAct #[
    #[[], [], []],
    #[[], [(1, 1)], []],
    #[[(0, 1)], [], []],
    #[[], [], []],
    #[[], [], [(2, 1)]],
    #[[], [], []],
    #[[], [], []],
    #[[], [], [(1, 1)]],
    #[[], [(0, 1)], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], [(0, 1)]],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def w1 : Rep lcoord 3 :=
  certifiedRep (arrAct #[
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[(0, 1)], [(1, 1)], []],
    #[[], [], [(2, 1)]],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[(1, 1)], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [(2, 1)], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[(2, 1)], [], []],
    #[[], [], []],
    #[[], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def w2 : Rep lcoord 5 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], []],
    #[[], [(1, 1)], [], [], []],
    #[[], [], [], [], []],
    #[[], [], [(2, 1)], [(3, 1)], []],
    #[[], [], [], [], [(4, 1)]],
    #[[], [], [], [], []],
    #[[(1, 1)], [], [], [], []],
    #[[], [], [], [], [(1, 1)]],
    #[[], [], [], [], []],
    #[[], [(3, 1)], [], [], []],
    #[[], [], [(3, 1)], [], []],
    #[[], [], [], [], [(2, 1)]],
    #[[], [], [], [], []],
    #[[], [], [], [], []],
    #[[], [], [], [], []],
    #[[], [], [], [], []],
    #[[(3, 1)], [], [], [], []],
    #[[], [], [], [], [(3, 1)]],
    #[[], [], [], [], []],
    #[[], [], [], [], []],
    #[[], [], [], [], []],
    #[[], [], [], [], []],
    #[[], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def w3 : Rep lcoord 4 :=
  certifiedRep (arrAct #[
    #[[], [], [], []],
    #[[(0, 1)], [], [], []],
    #[[], [(1, 1)], [], []],
    #[[], [], [(2, 1)], []],
    #[[], [], [], [(3, 1)]],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[(1, 2)], [], [], []],
    #[[(2, 1)], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [(3, 1)], [], []],
    #[[], [], [(3, 2)], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[(3, 2)], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wProj1 : Rep lcoord 6 :=
  certifiedRep (arrAct #[
    #[[], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], []],
    #[[], [], [], [(3, 1)], [], []],
    #[[], [], [(2, 1)], [], [(4, 1)], []],
    #[[(0, 1)], [], [], [], [], [(5, 1)]],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[(1, 1)], [], [], [], [], []],
    #[[], [(3, 1)], [], [], [], []],
    #[[], [(4, 1)], [], [], [], []],
    #[[], [], [(4, 1)], [], [], []],
    #[[(2, 1)], [], [], [], [], []],
    #[[], [], [], [(5, 1)], [], []],
    #[[], [], [], [], [(5, 1)], []],
    #[[], [], [], [], [], []],
    #[[(3, 1)], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[(4, 1)], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [(5, 1)], [], [], [], []],
    #[[], [], [(5, 1)], [], [], []],
    #[[], [], [], [], [], []],
    #[[(5, 1)], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wExact1_f : CertifiedHom w1 wProj1 :=
  certifiedHom w1 wProj1 (arrRows #[[(2, 1)], [(4, 1)], [(5, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wExact1_g : CertifiedHom wProj1 w0 :=
  certifiedHom wProj1 w0 (arrRows #[[(2, 1)], [(1, 1)], [], [(0, 1)], [], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma wExact1 : (wExact1_f.complex wExact1_g (by decide +kernel)).ShortExact :=
  wExact1_f.shortExact wExact1_g (by decide +kernel) (arrRows #[[], [], [(0, 1)], [], [(1, 1)], [(2, 1)]]) (arrRows #[[(3, 1)], [(1, 1)], [(0, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wProj1_regular_i : CertifiedHom wProj1 leftRegular :=
  certifiedHom wProj1 leftRegular (arrRows #[[(4, 1)], [(7, 1)], [(11, 1)], [(15, 1)], [(17, 1)], [(22, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wProj1_regular_r : CertifiedHom leftRegular wProj1 :=
  certifiedHom leftRegular wProj1 (arrRows #[[], [], [], [], [(0, 1)], [], [], [(1, 1)], [], [], [], [(2, 1)], [], [], [], [(3, 1)], [], [(4, 1)], [], [], [], [], [(5, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wProj1_regular : Retract wProj1.obj leftRegular.obj := wProj1_regular_i.retract wProj1_regular_r (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wProj2 : Rep lcoord 8 :=
  certifiedRep (arrAct #[
    #[[], [(1, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [(4, 1)], [], [], []],
    #[[], [], [], [], [], [], [], []],
    #[[(0, 1)], [], [(2, 1)], [], [], [(5, 1)], [], [(7, 1)]],
    #[[], [], [], [(3, 1)], [], [], [(6, 1)], []],
    #[[(1, 1)], [], [], [], [], [], [], []],
    #[[], [(4, 1)], [], [], [], [], [], []],
    #[[], [], [], [(4, 1)], [], [], [], []],
    #[[], [], [], [], [], [], [], []],
    #[[], [], [], [], [(7, 1)], [], [], []],
    #[[(2, 1)], [], [], [], [], [(7, 1)], [], []],
    #[[], [], [], [(5, 1)], [], [], [(7, 1)], []],
    #[[], [], [], [], [], [], [], []],
    #[[(3, 1)], [], [(6, 1)], [], [], [], [], []],
    #[[(4, 1)], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], []],
    #[[], [(7, 1)], [], [], [], [], [], []],
    #[[], [], [], [(7, 1)], [], [], [], []],
    #[[(5, 1)], [], [(7, 1)], [], [], [], [], []],
    #[[], [], [], [], [], [], [], []],
    #[[(6, 1)], [], [], [], [], [], [], []],
    #[[(7, 1)], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wExact2_f : CertifiedHom w2 wProj2 :=
  certifiedHom w2 wProj2 (arrRows #[[(1, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(3, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wExact2_g : CertifiedHom wProj2 w1 :=
  certifiedHom wProj2 w1 (arrRows #[[(0, 1)], [], [(1, 1)], [], [], [], [(2, 1)], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma wExact2 : (wExact2_f.complex wExact2_g (by decide +kernel)).ShortExact :=
  wExact2_f.shortExact wExact2_g (by decide +kernel) (arrRows #[[], [(0, 1)], [], [(4, 1)], [(1, 1)], [(2, 1)], [], [(3, 1)]]) (arrRows #[[(0, 1)], [(2, 1)], [(6, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wProj2_regular_i : CertifiedHom wProj2 leftRegular :=
  certifiedHom wProj2 leftRegular (arrRows #[[(3, 1)], [(5, 1)], [(10, 1)], [(13, 1)], [(14, 1)], [(18, 1)], [(20, 1)], [(21, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wProj2_regular_r : CertifiedHom leftRegular wProj2 :=
  certifiedHom leftRegular wProj2 (arrRows #[[], [], [], [(0, 1)], [], [(1, 1)], [], [], [], [], [(2, 1)], [], [], [(3, 1)], [(4, 1)], [], [], [], [(5, 1)], [], [(6, 1)], [(7, 1)], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wProj2_regular : Retract wProj2.obj leftRegular.obj := wProj2_regular_i.retract wProj2_regular_r (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wProj3 : Rep lcoord 9 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [(4, 1)], [], [], [], []],
    #[[], [], [], [], [], [], [(6, 1)], [], []],
    #[[], [], [(2, 1)], [], [], [(5, 1)], [], [(7, 1)], []],
    #[[], [], [], [(3, 1)], [], [], [], [], [(8, 1)]],
    #[[], [], [], [], [], [], [], [], []],
    #[[(1, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [], [(4, 1)], [], [], [], [], []],
    #[[], [], [], [], [(6, 1)], [], [], [], []],
    #[[], [(2, 1)], [], [], [(7, 1)], [], [], [], []],
    #[[], [], [], [], [], [(7, 1)], [], [], []],
    #[[], [], [], [(5, 1)], [], [], [], [], []],
    #[[], [], [], [], [], [], [(8, 1)], [], []],
    #[[], [], [], [], [], [], [], [(8, 1)], []],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [], [(6, 1)], [], [], [], [], []],
    #[[(2, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [], [(7, 1)], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [(8, 1)], [], [], [], []],
    #[[], [], [], [], [], [(8, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [], [(8, 1)], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wExact3_f : CertifiedHom w3 wProj3 :=
  certifiedHom w3 wProj3 (arrRows #[[(1, 1), (4, 2)], [(6, 1)], [(2, 1), (7, 2)], [(8, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wExact3_g : CertifiedHom wProj3 w2 :=
  certifiedHom wProj3 w2 (arrRows #[[(0, 1)], [(1, 1)], [(3, 1)], [(4, 1)], [(1, 1)], [(2, 1)], [], [(3, 1)], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma wExact3 : (wExact3_f.complex wExact3_g (by decide +kernel)).ShortExact :=
  wExact3_f.shortExact wExact3_g (by decide +kernel) (arrRows #[[], [], [], [], [(0, 2)], [], [(1, 1)], [(2, 2)], [(3, 1)]]) (arrRows #[[(0, 1)], [(1, 1)], [(5, 1)], [(2, 1)], [(3, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wProj3_regular_i : CertifiedHom wProj3 leftRegular :=
  certifiedHom wProj3 leftRegular (arrRows #[[(0, 1)], [(6, 1)], [(16, 1)], [(4, 1)], [(7, 1)], [(11, 1)], [(15, 1)], [(17, 1)], [(22, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wProj3_regular_r : CertifiedHom leftRegular wProj3 :=
  certifiedHom leftRegular wProj3 (arrRows #[[(0, 1)], [], [], [], [(3, 1)], [], [(1, 1)], [(4, 1)], [], [], [], [(5, 1)], [], [], [], [(6, 1)], [(2, 1)], [(7, 1)], [], [], [], [], [(8, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def wProj3_regular : Retract wProj3.obj leftRegular.obj := wProj3_regular_i.retract wProj3_regular_r (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftP2 : Rep lcoord 4 :=
  certifiedRep (arrAct #[
    #[[], [], [], []],
    #[[(0, 1)], [], [], []],
    #[[], [(1, 1)], [], []],
    #[[], [], [(2, 1)], []],
    #[[], [], [], [(3, 1)]],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[(1, 1)], [], [], []],
    #[[(2, 1)], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [(3, 1)], [], []],
    #[[], [], [(3, 1)], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[(3, 1)], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftP2_regular_i : CertifiedHom leftP2 leftRegular :=
  certifiedHom leftP2 leftRegular (arrRows #[[(1, 1)], [(8, 1)], [(9, 1)], [(19, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftP2_regular_r : CertifiedHom leftRegular leftP2 :=
  certifiedHom leftRegular leftP2 (arrRows #[[], [(0, 1)], [], [], [], [], [], [], [(1, 1)], [(2, 1)], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftP2_regular : Retract leftP2.obj leftRegular.obj := leftP2_regular_i.retract leftP2_regular_r (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def w3_projective_i : CertifiedHom w3 leftP2 :=
  certifiedHom w3 leftP2 (arrRows #[[(0, 1)], [(1, 2)], [(2, 1)], [(3, 2)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def w3_projective_r : CertifiedHom leftP2 w3 :=
  certifiedHom leftP2 w3 (arrRows #[[(0, 1)], [(1, 2)], [(2, 1)], [(3, 2)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def w3_projective : Retract w3.obj leftP2.obj := w3_projective_i.retract w3_projective_r (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def leftS2 : Rep lcoord 1 :=
  certifiedRep (arrAct #[
    #[[]],
    #[[(0, 1)]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def w3_top2 : CertifiedHom w3 leftS2 :=
  certifiedHom w3 leftS2 (arrRows #[[(0, 1)], [], [], []]) (by decide +kernel)

/- The chains c1 through c5 start at the five right simple modules.
The chains c6 and c7 start at the duals of the left modules
P2 / span(a5, a8*a4) and P4 / span(a7*a9, a5*a2*a1), respectively.
The second index is the number of cokernels taken so far. -/


set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1_0 : Rep rcoord 1 :=
  certifiedRep (arrAct #[
    #[[(0, 1)]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1_1 : Rep rcoord 2 :=
  certifiedRep (arrAct #[
    #[[], []],
    #[[(0, 1)], []],
    #[[], []],
    #[[], [(1, 1)]],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], [(0, 1)]],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1_2 : Rep rcoord 2 :=
  certifiedRep (arrAct #[
    #[[], []],
    #[[], []],
    #[[(0, 1)], []],
    #[[], []],
    #[[], [(1, 1)]],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], [(0, 1)]],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2_0 : Rep rcoord 1 :=
  certifiedRep (arrAct #[
    #[[]],
    #[[(0, 1)]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2_1 : Rep rcoord 3 :=
  certifiedRep (arrAct #[
    #[[], [], []],
    #[[], [], []],
    #[[(0, 1)], [], []],
    #[[], [(1, 1)], []],
    #[[], [], [(2, 1)]],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], [(0, 1)]],
    #[[], [], [(1, 1)]],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2_2 : Rep rcoord 7 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [(2, 1)], [(3, 1)], [(4, 1)], [], []],
    #[[], [], [], [], [], [(5, 1)], [(6, 1)]],
    #[[], [], [], [], [], [], []],
    #[[], [(0, 1)], [], [], [], [], []],
    #[[], [(5, 2)], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [(1, 1)], [], []],
    #[[], [], [], [], [(3, 1)], [], []],
    #[[], [], [], [(5, 2)], [(6, 1)], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(2, 1)]],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [(0, 1)], [], []],
    #[[], [], [], [], [(5, 2)], [], []],
    #[[], [], [], [], [(2, 1)], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c2_3 : Rep rcoord 10 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [(1, 1)], [(2, 1)], [], [], [], [], [], [], []],
    #[[], [], [], [(3, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [], []],
    #[[], [], [], [], [], [], [], [], [(8, 1)], [(9, 1)]],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [(0, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [(2, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [], [(2, 1)], [(1, 1)], [(2, 1)], [], []],
    #[[], [], [], [], [], [], [(5, 2), (7, 1)], [], [], []],
    #[[], [], [], [], [], [], [(8, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [(3, 1)]],
    #[[], [], [], [], [], [], [], [], [(4, 1)], [(7, 1)]],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(0, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(4, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [(2, 1)]],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3_0 : Rep rcoord 1 :=
  certifiedRep (arrAct #[
    #[[]],
    #[[]],
    #[[(0, 1)]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3_1 : Rep rcoord 1 :=
  certifiedRep (arrAct #[
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[(0, 1)]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c3_2 : Rep rcoord 5 :=
  certifiedRep (arrAct #[
    #[[], [], [], [], []],
    #[[(0, 1)], [], [], [], []],
    #[[], [(1, 1)], [], [], []],
    #[[], [], [(2, 1)], [(3, 1)], []],
    #[[], [], [], [], [(4, 1)]],
    #[[], [], [], [], []],
    #[[], [], [], [], []],
    #[[], [], [], [], []],
    #[[], [(0, 1)], [], [], []],
    #[[], [], [], [(0, 1)], []],
    #[[], [], [], [(2, 1)], []],
    #[[], [], [], [], []],
    #[[], [], [], [], [(1, 1)]],
    #[[], [], [], [], [(3, 1)]],
    #[[], [], [], [], []],
    #[[], [], [], [], []],
    #[[], [], [], [], []],
    #[[], [], [], [], []],
    #[[], [], [], [], []],
    #[[], [], [], [], [(0, 1)]],
    #[[], [], [], [], [(2, 1)]],
    #[[], [], [], [], []],
    #[[], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4_0 : Rep rcoord 1 :=
  certifiedRep (arrAct #[
    #[[]],
    #[[]],
    #[[]],
    #[[(0, 1)]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]],
    #[[]]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4_1 : Rep rcoord 7 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [(2, 1)], [(3, 1)], [(4, 1)], [], []],
    #[[], [], [], [], [], [(5, 1)], [(6, 1)]],
    #[[], [], [], [], [], [], []],
    #[[], [(0, 1)], [], [], [], [], []],
    #[[], [(5, 1)], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [(1, 1)], [], []],
    #[[], [], [], [], [(3, 1)], [], []],
    #[[], [], [], [(5, 1)], [(6, 1)], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(2, 1)]],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [(0, 1)], [], []],
    #[[], [], [], [], [(5, 1)], [], []],
    #[[], [], [], [], [(2, 1)], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c4_2 : Rep rcoord 10 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [(1, 1)], [(2, 1)], [], [], [], [], [], [], []],
    #[[], [], [], [(3, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [], []],
    #[[], [], [], [], [], [], [], [], [(8, 1)], [(9, 1)]],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [(0, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [(2, 2)], [], [], [], [], [], []],
    #[[], [], [], [], [], [(2, 1)], [(1, 1)], [(2, 1)], [], []],
    #[[], [], [], [], [], [], [(5, 2), (7, 1)], [], [], []],
    #[[], [], [], [], [], [], [(8, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [(3, 1)]],
    #[[], [], [], [], [], [], [], [], [(4, 1)], [(7, 2)]],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(0, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(4, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [(2, 2)]],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c5_2 : Rep rcoord 7 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [(2, 1)], [(3, 1)], [(4, 1)], [], []],
    #[[], [], [], [], [], [(5, 1)], [(6, 1)]],
    #[[], [], [], [], [], [], []],
    #[[], [(0, 1)], [], [], [], [], []],
    #[[], [(5, 1)], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [(1, 1)], [], []],
    #[[], [], [], [], [(3, 1)], [], []],
    #[[], [], [], [(5, 1)], [(6, 2)], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(2, 1)]],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [(0, 1)], [], []],
    #[[], [], [], [], [(5, 1)], [], []],
    #[[], [], [], [], [(2, 2)], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], []],
    #[[], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6_0 : Rep rcoord 2 :=
  certifiedRep (arrAct #[
    #[[], []],
    #[[(0, 1)], []],
    #[[], [(1, 1)]],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], [(0, 1)]],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6_1 : Rep rcoord 2 :=
  certifiedRep (arrAct #[
    #[[], []],
    #[[], []],
    #[[], []],
    #[[(0, 1)], []],
    #[[], [(1, 1)]],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], [(0, 1)]],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6_2 : Rep rcoord 6 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [(2, 1)], [(3, 1)], [(4, 1)], []],
    #[[], [], [], [], [], [(5, 1)]],
    #[[], [], [], [], [], []],
    #[[], [(0, 1)], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [(1, 1)], []],
    #[[], [], [], [], [(3, 1)], []],
    #[[], [], [], [], [(5, 1)], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], [(2, 1)]],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [(0, 1)], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [(2, 1)], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c6_3 : Rep rcoord 13 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [(1, 1)], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [(2, 1)], [(3, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [(10, 1)], [(11, 1)], [(12, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [(0, 1)], [(1, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [(11, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(2, 1)], [], [], [(3, 1)], [], [], []],
    #[[], [], [], [], [], [], [(5, 2), (7, 1)], [], [], [(8, 1)], [], [], []],
    #[[], [], [], [], [], [], [(10, 1)], [], [(11, 1)], [(12, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [(4, 1)], [], [(7, 2)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(0, 1)], [], [], [(1, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [(11, 1)], [], [], []],
    #[[], [], [], [], [], [], [(4, 1)], [], [], [(7, 2)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7_0 : Rep rcoord 6 :=
  certifiedRep (arrAct #[
    #[[], [(1, 1)], [], [], [], []],
    #[[], [], [], [], [(4, 1)], []],
    #[[], [], [], [], [], []],
    #[[(0, 1)], [], [(2, 1)], [], [], []],
    #[[], [], [], [(3, 1)], [], [(5, 1)]],
    #[[], [(0, 1)], [], [], [], []],
    #[[], [], [], [], [(1, 1)], []],
    #[[], [], [], [], [(3, 1)], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [(0, 1)], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [(0, 1)], [], [(2, 1)]],
    #[[], [], [], [], [(0, 1)], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], [(0, 1)]],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7_1 : Rep rcoord 2 :=
  certifiedRep (arrAct #[
    #[[], []],
    #[[], []],
    #[[], []],
    #[[(0, 1)], [(1, 1)]],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], [(0, 1)]],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []],
    #[[], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7_2 : Rep rcoord 6 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [(2, 1)], [(3, 1)], [], []],
    #[[], [], [], [], [(4, 1)], [(5, 1)]],
    #[[], [], [], [], [], []],
    #[[], [(0, 1)], [], [], [], []],
    #[[], [(4, 1)], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [(1, 1)], [], []],
    #[[], [], [], [(2, 1)], [], []],
    #[[], [], [(4, 1)], [(5, 1)], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [(0, 1)], [], []],
    #[[], [], [], [(4, 1)], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c7_3 : Rep rcoord 9 :=
  certifiedRep (arrAct #[
    #[[], [], [], [], [], [], [], [], []],
    #[[(0, 1)], [(1, 1)], [], [], [], [], [], [], []],
    #[[], [], [(2, 1)], [(3, 1)], [], [], [], [], []],
    #[[], [], [], [], [(4, 1)], [(5, 1)], [(6, 1)], [], []],
    #[[], [], [], [], [], [], [], [(7, 1)], [(8, 1)]],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [(0, 2)], [(1, 1)], [], [], [], [], []],
    #[[], [], [], [], [(0, 1)], [], [(1, 1)], [], []],
    #[[], [], [], [], [], [], [(5, 2)], [], []],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [(2, 1)], [(3, 1)]],
    #[[], [], [], [], [], [], [], [(4, 2), (5, 1)], [(6, 1)]],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [(0, 2)], [(1, 1)]],
    #[[], [], [], [], [], [], [], [], [(5, 2)]],
    #[[], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj1_1 : Rep rcoord 3 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], []],
    #[[], [(1, 1)], []],
    #[[], [], []],
    #[[], [], [(2, 1)]],
    #[[], [], []],
    #[[], [], []],
    #[[], [(0, 1)], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], [(1, 1)]],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], [(0, 1)]],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []],
    #[[], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact1_1_f : CertifiedHom c1_0 cInj1_1 :=
  certifiedHom c1_0 cInj1_1 (arrRows #[[(0, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact1_1_g : CertifiedHom cInj1_1 c1_1 :=
  certifiedHom cInj1_1 c1_1 (arrRows #[[], [(0, 1)], [(1, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact1_1 : (cExact1_1_f.complex cExact1_1_g (by decide +kernel)).ShortExact :=
  cExact1_1_f.shortExact cExact1_1_g (by decide +kernel) (arrRows #[[(0, 1)], [], []]) (arrRows #[[(1, 1)], [(2, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj1_1_dualRegular_i : CertifiedHom cInj1_1 dualLeftRegular :=
  certifiedHom cInj1_1 dualLeftRegular (arrRows #[[(0, 1)], [(6, 1)], [(16, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj1_1_dualRegular_r : CertifiedHom dualLeftRegular cInj1_1 :=
  certifiedHom dualLeftRegular cInj1_1 (arrRows #[[(0, 1)], [], [], [], [], [], [(1, 1)], [], [], [], [], [], [], [], [], [], [(2, 1)], [], [], [], [], [], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj1_1_dualRegular : Retract cInj1_1.obj dualLeftRegular.obj := cInj1_1_dualRegular_i.retract cInj1_1_dualRegular_r (by decide +kernel)

lemma cInj1_1_inj : Injective cInj1_1.obj := letI := dualLeftInjective; cInj1_1_dualRegular.injective

lemma cExact1_1_inj : Injective cInj1_1.obj := cInj1_1_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj1_2 : Rep rcoord 4 :=
  certifiedRep (arrAct #[
    #[[], [], [], []],
    #[[(0, 1)], [], [], []],
    #[[], [(1, 1)], [], []],
    #[[], [], [(2, 1)], []],
    #[[], [], [], [(3, 1)]],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [(0, 1)], [], []],
    #[[], [], [(0, 1)], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], [(1, 1)]],
    #[[], [], [], [(2, 1)]],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], [(0, 1)]],
    #[[], [], [], []],
    #[[], [], [], []],
    #[[], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact1_2_f : CertifiedHom c1_1 cInj1_2 :=
  certifiedHom c1_1 cInj1_2 (arrRows #[[(0, 1)], [(2, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact1_2_g : CertifiedHom cInj1_2 c1_2 :=
  certifiedHom cInj1_2 c1_2 (arrRows #[[], [(0, 1)], [], [(1, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact1_2 : (cExact1_2_f.complex cExact1_2_g (by decide +kernel)).ShortExact :=
  cExact1_2_f.shortExact cExact1_2_g (by decide +kernel) (arrRows #[[(0, 1)], [], [(1, 1)], []]) (arrRows #[[(1, 1)], [(3, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj1_2_dualRegular_i : CertifiedHom cInj1_2 dualLeftRegular :=
  certifiedHom cInj1_2 dualLeftRegular (arrRows #[[(1, 1)], [(8, 1)], [(9, 1)], [(19, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj1_2_dualRegular_r : CertifiedHom dualLeftRegular cInj1_2 :=
  certifiedHom dualLeftRegular cInj1_2 (arrRows #[[], [(0, 1)], [], [], [], [], [], [], [(1, 1)], [(2, 1)], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj1_2_dualRegular : Retract cInj1_2.obj dualLeftRegular.obj := cInj1_2_dualRegular_i.retract cInj1_2_dualRegular_r (by decide +kernel)

lemma cInj1_2_inj : Injective cInj1_2.obj := letI := dualLeftInjective; cInj1_2_dualRegular.injective

lemma cExact1_2_inj : Injective cInj1_2.obj := cInj1_2_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact2_1_f : CertifiedHom c2_0 cInj1_2 :=
  certifiedHom c2_0 cInj1_2 (arrRows #[[(0, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact2_1_g : CertifiedHom cInj1_2 c2_1 :=
  certifiedHom cInj1_2 c2_1 (arrRows #[[], [(0, 1)], [(1, 1)], [(2, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact2_1 : (cExact2_1_f.complex cExact2_1_g (by decide +kernel)).ShortExact :=
  cExact2_1_f.shortExact cExact2_1_g (by decide +kernel) (arrRows #[[(0, 1)], [], [], []]) (arrRows #[[(1, 1)], [(2, 1)], [(3, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma cExact2_1_inj : Injective cInj1_2.obj := cInj1_2_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj2_2 : Rep rcoord 10 :=
  certifiedRep (arrAct #[
    #[[], [], [], [(3, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(6, 1)], [], [], []],
    #[[(0, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [], [(2, 1)], [], [(4, 1)], [], [], [(7, 1)], [], [(9, 1)]],
    #[[], [(1, 1)], [], [], [], [(5, 1)], [], [], [(8, 1)], []],
    #[[], [], [], [(2, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(3, 1)], [], [], []],
    #[[], [], [], [], [], [], [(5, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [(6, 1)]],
    #[[], [], [], [], [(2, 1)], [], [], [], [], [(7, 1)]],
    #[[], [], [], [], [], [], [], [(5, 1)], [], [(8, 1)]],
    #[[], [(0, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [(2, 1)], [], [], [(4, 1)], []],
    #[[], [], [], [], [], [], [(2, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [(3, 1)]],
    #[[], [], [], [], [], [], [], [], [], [(5, 1)]],
    #[[], [], [], [], [], [], [], [(2, 1)], [], [(4, 1)]],
    #[[], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [(2, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [(2, 1)]],
    #[[], [], [], [], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact2_2_f : CertifiedHom c2_1 cInj2_2 :=
  certifiedHom c2_1 cInj2_2 (arrRows #[[(0, 1)], [(2, 1)], [(1, 1), (5, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact2_2_g : CertifiedHom cInj2_2 c2_2 :=
  certifiedHom cInj2_2 c2_2 (arrRows #[[], [(5, 1)], [], [(0, 1)], [(2, 1)], [(5, 2)], [(1, 1)], [(3, 1)], [(6, 1)], [(4, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact2_2 : (cExact2_2_f.complex cExact2_2_g (by decide +kernel)).ShortExact :=
  cExact2_2_f.shortExact cExact2_2_g (by decide +kernel) (arrRows #[[(0, 1)], [], [(1, 1)], [], [], [(2, 1)], [], [], [], []]) (arrRows #[[(3, 1)], [(6, 1)], [(4, 1)], [(7, 1)], [(9, 1)], [(1, 1)], [(8, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj2_2_dualRegular_i : CertifiedHom cInj2_2 dualLeftRegular :=
  certifiedHom cInj2_2 dualLeftRegular (arrRows #[[(2, 1)], [(12, 1)], [(3, 1)], [(5, 1)], [(10, 1)], [(13, 1)], [(14, 1)], [(18, 1)], [(20, 1)], [(21, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj2_2_dualRegular_r : CertifiedHom dualLeftRegular cInj2_2 :=
  certifiedHom dualLeftRegular cInj2_2 (arrRows #[[], [], [(0, 1)], [(2, 1)], [], [(3, 1)], [], [], [], [], [(4, 1)], [], [(1, 1)], [(5, 1)], [(6, 1)], [], [], [], [(7, 1)], [], [(8, 1)], [(9, 1)], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj2_2_dualRegular : Retract cInj2_2.obj dualLeftRegular.obj := cInj2_2_dualRegular_i.retract cInj2_2_dualRegular_r (by decide +kernel)

lemma cInj2_2_inj : Injective cInj2_2.obj := letI := dualLeftInjective; cInj2_2_dualRegular.injective

lemma cExact2_2_inj : Injective cInj2_2.obj := cInj2_2_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj2_3 : Rep rcoord 17 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [(4, 1)], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], [], [], [(7, 1)], [], [], [], [], [(12, 1)], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [(14, 1)], [], []],
    #[[], [], [(2, 1)], [(3, 1)], [], [(5, 1)], [], [], [(8, 1)], [], [(10, 1)], [], [], [(13, 1)], [], [(15, 1)], []],
    #[[], [], [], [], [], [], [(6, 1)], [], [], [(9, 1)], [], [(11, 1)], [], [], [], [], [(16, 1)]],
    #[[], [], [], [], [(3, 1)], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [(0, 1)], [], [], [], [], [], [(4, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [(6, 1)], [], [], [], [], [(11, 1)], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [(12, 1)], [], []],
    #[[], [], [(1, 1)], [], [], [], [], [], [], [], [(7, 1)], [], [], [], [], [(12, 1)], []],
    #[[], [], [], [], [], [(3, 1)], [], [], [], [], [(8, 1)], [], [], [], [], [(13, 1)], []],
    #[[], [], [], [], [], [], [], [], [(6, 1)], [], [(9, 1)], [], [], [(11, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(14, 1)]],
    #[[], [], [], [], [], [], [(3, 1)], [], [], [(5, 1)], [], [], [], [], [], [], [(15, 1)]],
    #[[], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [(11, 1)], [], []],
    #[[], [], [(0, 1)], [], [], [], [], [], [], [], [(4, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [(6, 1)], [], [], [], [], [(11, 1)], []],
    #[[], [], [], [], [], [], [], [], [(3, 1)], [], [(5, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(12, 1)]],
    #[[], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [], [(13, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(11, 1)]]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact2_3_f : CertifiedHom c2_2 cInj2_3 :=
  certifiedHom c2_2 cInj2_3 (arrRows #[[(0, 1)], [(1, 1), (12, 2)], [(3, 1)], [(13, 2)], [(2, 1), (8, 1), (15, 2)], [(11, 1)], [(6, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact2_3_g : CertifiedHom cInj2_3 c2_3 :=
  certifiedHom cInj2_3 c2_3 (arrRows #[[], [(2, 1)], [(5, 1)], [], [(0, 1)], [(4, 1)], [], [(1, 1)], [(5, 2), (7, 1)], [(8, 1)], [(6, 1)], [], [(2, 1)], [], [(3, 1)], [(7, 1)], [(9, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact2_3 : (cExact2_3_f.complex cExact2_3_g (by decide +kernel)).ShortExact :=
  cExact2_3_f.shortExact cExact2_3_g (by decide +kernel) (arrRows #[[(0, 1)], [], [], [(2, 1)], [], [], [(6, 1)], [], [], [], [], [(5, 1)], [(1, 2)], [(3, 2)], [], [(4, 2)], []]) (arrRows #[[(4, 1)], [(7, 1)], [(1, 1)], [(14, 1)], [(5, 1)], [(2, 1)], [(10, 1)], [(2, 1), (8, 1)], [(9, 1)], [(16, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj2_3_dualRegular_i : CertifiedHom cInj2_3 dualLeftRegular :=
  certifiedHom cInj2_3 dualLeftRegular (arrRows #[[(0, 1)], [(6, 1)], [(16, 1)], [(3, 1)], [(5, 1)], [(10, 1)], [(13, 1)], [(14, 1)], [(18, 1)], [(20, 1)], [(21, 1)], [(4, 1)], [(7, 1)], [(11, 1)], [(15, 1)], [(17, 1)], [(22, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj2_3_dualRegular_r : CertifiedHom dualLeftRegular cInj2_3 :=
  certifiedHom dualLeftRegular cInj2_3 (arrRows #[[(0, 1)], [], [], [(3, 1)], [(11, 1)], [(4, 1)], [(1, 1)], [(12, 1)], [], [], [(5, 1)], [(13, 1)], [], [(6, 1)], [(7, 1)], [(14, 1)], [(2, 1)], [(15, 1)], [(8, 1)], [], [(9, 1)], [(10, 1)], [(16, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj2_3_dualRegular : Retract cInj2_3.obj dualLeftRegular.obj := cInj2_3_dualRegular_i.retract cInj2_3_dualRegular_r (by decide +kernel)

lemma cInj2_3_inj : Injective cInj2_3.obj := letI := dualLeftInjective; cInj2_3_dualRegular.injective

lemma cExact2_3_inj : Injective cInj2_3.obj := cInj2_3_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact3_1_f : CertifiedHom c3_0 c1_2 :=
  certifiedHom c3_0 c1_2 (arrRows #[[(0, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact3_1_g : CertifiedHom c1_2 c3_1 :=
  certifiedHom c1_2 c3_1 (arrRows #[[], [(0, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact3_1 : (cExact3_1_f.complex cExact3_1_g (by decide +kernel)).ShortExact :=
  cExact3_1_f.shortExact cExact3_1_g (by decide +kernel) (arrRows #[[(0, 1)], []]) (arrRows #[[(1, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1_2_dualRegular_i : CertifiedHom c1_2 dualLeftRegular :=
  certifiedHom c1_2 dualLeftRegular (arrRows #[[(2, 1)], [(12, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1_2_dualRegular_r : CertifiedHom dualLeftRegular c1_2 :=
  certifiedHom dualLeftRegular c1_2 (arrRows #[[], [], [(0, 1)], [], [], [], [], [], [], [], [], [], [(1, 1)], [], [], [], [], [], [], [], [], [], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1_2_dualRegular : Retract c1_2.obj dualLeftRegular.obj := c1_2_dualRegular_i.retract c1_2_dualRegular_r (by decide +kernel)

lemma c1_2_inj : Injective c1_2.obj := letI := dualLeftInjective; c1_2_dualRegular.injective

lemma cExact3_1_inj : Injective c1_2.obj := c1_2_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj3_2 : Rep rcoord 6 :=
  certifiedRep (arrAct #[
    #[[], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], []],
    #[[], [], [], [(3, 1)], [], []],
    #[[], [], [(2, 1)], [], [(4, 1)], []],
    #[[(0, 1)], [], [], [], [], [(5, 1)]],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], []],
    #[[], [(0, 1)], [], [], [], []],
    #[[], [], [], [(1, 1)], [], []],
    #[[], [], [], [], [(1, 1)], []],
    #[[], [], [], [], [(2, 1)], []],
    #[[], [], [(0, 1)], [], [], []],
    #[[], [], [], [], [], [(3, 1)]],
    #[[], [], [], [], [], [(4, 1)]],
    #[[], [], [], [], [], []],
    #[[], [], [], [(0, 1)], [], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [(0, 1)], []],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], [(1, 1)]],
    #[[], [], [], [], [], [(2, 1)]],
    #[[], [], [], [], [], []],
    #[[], [], [], [], [], [(0, 1)]]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact3_2_f : CertifiedHom c3_1 cInj3_2 :=
  certifiedHom c3_1 cInj3_2 (arrRows #[[(0, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact3_2_g : CertifiedHom cInj3_2 c3_2 :=
  certifiedHom cInj3_2 c3_2 (arrRows #[[], [(0, 1)], [(2, 1)], [(1, 1)], [(3, 1)], [(4, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact3_2 : (cExact3_2_f.complex cExact3_2_g (by decide +kernel)).ShortExact :=
  cExact3_2_f.shortExact cExact3_2_g (by decide +kernel) (arrRows #[[(0, 1)], [], [], [], [], []]) (arrRows #[[(1, 1)], [(3, 1)], [(2, 1)], [(4, 1)], [(5, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj3_2_dualRegular_i : CertifiedHom cInj3_2 dualLeftRegular :=
  certifiedHom cInj3_2 dualLeftRegular (arrRows #[[(4, 1)], [(7, 1)], [(11, 1)], [(15, 1)], [(17, 1)], [(22, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj3_2_dualRegular_r : CertifiedHom dualLeftRegular cInj3_2 :=
  certifiedHom dualLeftRegular cInj3_2 (arrRows #[[], [], [], [], [(0, 1)], [], [], [(1, 1)], [], [], [], [(2, 1)], [], [], [], [(3, 1)], [], [(4, 1)], [], [], [], [], [(5, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj3_2_dualRegular : Retract cInj3_2.obj dualLeftRegular.obj := cInj3_2_dualRegular_i.retract cInj3_2_dualRegular_r (by decide +kernel)

lemma cInj3_2_inj : Injective cInj3_2.obj := letI := dualLeftInjective; cInj3_2_dualRegular.injective

lemma cExact3_2_inj : Injective cInj3_2.obj := cInj3_2_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj4_1 : Rep rcoord 8 :=
  certifiedRep (arrAct #[
    #[[], [(1, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [(4, 1)], [], [], []],
    #[[], [], [], [], [], [], [], []],
    #[[(0, 1)], [], [(2, 1)], [], [], [(5, 1)], [], [(7, 1)]],
    #[[], [], [], [(3, 1)], [], [], [(6, 1)], []],
    #[[], [(0, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [(1, 1)], [], [], []],
    #[[], [], [], [], [(3, 1)], [], [], []],
    #[[], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [(4, 1)]],
    #[[], [], [(0, 1)], [], [], [], [], [(5, 1)]],
    #[[], [], [], [], [], [(3, 1)], [], [(6, 1)]],
    #[[], [], [], [], [], [], [], []],
    #[[], [], [], [(0, 1)], [], [], [(2, 1)], []],
    #[[], [], [], [], [(0, 1)], [], [], []],
    #[[], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [(1, 1)]],
    #[[], [], [], [], [], [], [], [(3, 1)]],
    #[[], [], [], [], [], [(0, 1)], [], [(2, 1)]],
    #[[], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(0, 1)], []],
    #[[], [], [], [], [], [], [], [(0, 1)]],
    #[[], [], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact4_1_f : CertifiedHom c4_0 cInj4_1 :=
  certifiedHom c4_0 cInj4_1 (arrRows #[[(0, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact4_1_g : CertifiedHom cInj4_1 c4_1 :=
  certifiedHom cInj4_1 c4_1 (arrRows #[[], [(0, 1)], [(2, 1)], [(5, 1)], [(1, 1)], [(3, 1)], [(6, 1)], [(4, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact4_1 : (cExact4_1_f.complex cExact4_1_g (by decide +kernel)).ShortExact :=
  cExact4_1_f.shortExact cExact4_1_g (by decide +kernel) (arrRows #[[(0, 1)], [], [], [], [], [], [], []]) (arrRows #[[(1, 1)], [(4, 1)], [(2, 1)], [(5, 1)], [(7, 1)], [(3, 1)], [(6, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj4_1_dualRegular_i : CertifiedHom cInj4_1 dualLeftRegular :=
  certifiedHom cInj4_1 dualLeftRegular (arrRows #[[(3, 1)], [(5, 1)], [(10, 1)], [(13, 1)], [(14, 1)], [(18, 1)], [(20, 1)], [(21, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj4_1_dualRegular_r : CertifiedHom dualLeftRegular cInj4_1 :=
  certifiedHom dualLeftRegular cInj4_1 (arrRows #[[], [], [], [(0, 1)], [], [(1, 1)], [], [], [], [], [(2, 1)], [], [], [(3, 1)], [(4, 1)], [], [], [], [(5, 1)], [], [(6, 1)], [(7, 1)], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj4_1_dualRegular : Retract cInj4_1.obj dualLeftRegular.obj := cInj4_1_dualRegular_i.retract cInj4_1_dualRegular_r (by decide +kernel)

lemma cInj4_1_inj : Injective cInj4_1.obj := letI := dualLeftInjective; cInj4_1_dualRegular.injective

lemma cExact4_1_inj : Injective cInj4_1.obj := cInj4_1_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact4_2_f : CertifiedHom c4_1 cInj2_3 :=
  certifiedHom c4_1 cInj2_3 (arrRows #[[(0, 1)], [(1, 1), (12, 1)], [(3, 1)], [(13, 1)], [(2, 1), (8, 1), (15, 1)], [(11, 1)], [(6, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact4_2_g : CertifiedHom cInj2_3 c4_2 :=
  certifiedHom cInj2_3 c4_2 (arrRows #[[], [(2, 1)], [(5, 1)], [], [(0, 1)], [(4, 1)], [], [(1, 1)], [(5, 2), (7, 1)], [(8, 1)], [(6, 1)], [], [(2, 2)], [], [(3, 1)], [(7, 2)], [(9, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact4_2 : (cExact4_2_f.complex cExact4_2_g (by decide +kernel)).ShortExact :=
  cExact4_2_f.shortExact cExact4_2_g (by decide +kernel) (arrRows #[[(0, 1)], [], [], [(2, 1)], [], [], [(6, 1)], [], [], [], [], [(5, 1)], [(1, 1)], [(3, 1)], [], [(4, 1)], []]) (arrRows #[[(4, 1)], [(7, 1)], [(1, 1)], [(14, 1)], [(5, 1)], [(2, 1)], [(10, 1)], [(2, 1), (8, 1)], [(9, 1)], [(16, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma cExact4_2_inj : Injective cInj2_3.obj := cInj2_3_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact5_1_f : CertifiedHom c3_1 cInj3_2 :=
  certifiedHom c3_1 cInj3_2 (arrRows #[[(0, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact5_1_g : CertifiedHom cInj3_2 c3_2 :=
  certifiedHom cInj3_2 c3_2 (arrRows #[[], [(0, 1)], [(2, 1)], [(1, 1)], [(3, 1)], [(4, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact5_1 : (cExact5_1_f.complex cExact5_1_g (by decide +kernel)).ShortExact :=
  cExact5_1_f.shortExact cExact5_1_g (by decide +kernel) (arrRows #[[(0, 1)], [], [], [], [], []]) (arrRows #[[(1, 1)], [(3, 1)], [(2, 1)], [(4, 1)], [(5, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma cExact5_1_inj : Injective cInj3_2.obj := cInj3_2_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj5_2 : Rep rcoord 12 :=
  certifiedRep (arrAct #[
    #[[], [], [], [], [], [(5, 1)], [], [], [], [], [], []],
    #[[(0, 1)], [], [], [], [], [], [], [], [(8, 1)], [], [], []],
    #[[], [(1, 1)], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [(2, 1)], [], [(4, 1)], [], [(6, 1)], [], [], [(9, 1)], [], [(11, 1)]],
    #[[], [], [], [(3, 1)], [], [], [], [(7, 1)], [], [], [(10, 1)], []],
    #[[], [], [], [], [], [(4, 1)], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [(5, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [(7, 1)], [], [], []],
    #[[], [(0, 1)], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [(0, 1)], [], [], [], [], [], [], [], [], [(8, 1)]],
    #[[], [], [], [], [], [], [(4, 1)], [], [], [], [], [(9, 1)]],
    #[[], [], [], [], [], [], [], [], [], [(7, 1)], [], [(10, 1)]],
    #[[], [], [], [(1, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [], [(2, 1)], [], [], [], [(4, 1)], [], [], [(6, 1)], []],
    #[[], [], [], [], [], [], [], [], [(4, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [(5, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [(7, 1)]],
    #[[], [], [], [], [], [], [], [], [], [(4, 1)], [], [(6, 1)]],
    #[[], [], [], [(0, 1)], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [(4, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [(4, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact5_2_f : CertifiedHom c3_2 cInj5_2 :=
  certifiedHom c3_2 cInj5_2 (arrRows #[[(0, 1)], [(1, 1)], [(4, 1)], [(2, 1), (6, 1)], [(3, 1), (10, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact5_2_g : CertifiedHom cInj5_2 c5_2 :=
  certifiedHom cInj5_2 c5_2 (arrRows #[[], [], [(2, 1)], [(6, 1)], [], [(0, 1)], [(2, 2)], [(5, 1)], [(1, 1)], [(3, 1)], [(6, 2)], [(4, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact5_2 : (cExact5_2_f.complex cExact5_2_g (by decide +kernel)).ShortExact :=
  cExact5_2_f.shortExact cExact5_2_g (by decide +kernel) (arrRows #[[(0, 1)], [(1, 1)], [], [], [(2, 1)], [], [(3, 1)], [], [], [], [(4, 1)], []]) (arrRows #[[(5, 1)], [(8, 1)], [(2, 1)], [(9, 1)], [(11, 1)], [(7, 1)], [(3, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj5_2_dualRegular_i : CertifiedHom cInj5_2 dualLeftRegular :=
  certifiedHom cInj5_2 dualLeftRegular (arrRows #[[(1, 1)], [(8, 1)], [(9, 1)], [(19, 1)], [(3, 1)], [(5, 1)], [(10, 1)], [(13, 1)], [(14, 1)], [(18, 1)], [(20, 1)], [(21, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj5_2_dualRegular_r : CertifiedHom dualLeftRegular cInj5_2 :=
  certifiedHom dualLeftRegular cInj5_2 (arrRows #[[], [(0, 1)], [], [(4, 1)], [], [(5, 1)], [], [], [(1, 1)], [(2, 1)], [(6, 1)], [], [], [(7, 1)], [(8, 1)], [], [], [], [(9, 1)], [(3, 1)], [(10, 1)], [(11, 1)], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj5_2_dualRegular : Retract cInj5_2.obj dualLeftRegular.obj := cInj5_2_dualRegular_i.retract cInj5_2_dualRegular_r (by decide +kernel)

lemma cInj5_2_inj : Injective cInj5_2.obj := letI := dualLeftInjective; cInj5_2_dualRegular.injective

lemma cExact5_2_inj : Injective cInj5_2.obj := cInj5_2_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact6_1_f : CertifiedHom c6_0 cInj1_2 :=
  certifiedHom c6_0 cInj1_2 (arrRows #[[(0, 1)], [(1, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact6_1_g : CertifiedHom cInj1_2 c6_1 :=
  certifiedHom cInj1_2 c6_1 (arrRows #[[], [], [(0, 1)], [(1, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact6_1 : (cExact6_1_f.complex cExact6_1_g (by decide +kernel)).ShortExact :=
  cExact6_1_f.shortExact cExact6_1_g (by decide +kernel) (arrRows #[[(0, 1)], [(1, 1)], [], []]) (arrRows #[[(2, 1)], [(3, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma cExact6_1_inj : Injective cInj1_2.obj := cInj1_2_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact6_2_f : CertifiedHom c6_1 cInj4_1 :=
  certifiedHom c6_1 cInj4_1 (arrRows #[[(0, 1)], [(3, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact6_2_g : CertifiedHom cInj4_1 c6_2 :=
  certifiedHom cInj4_1 c6_2 (arrRows #[[], [(0, 1)], [(2, 1)], [], [(1, 1)], [(3, 1)], [(5, 1)], [(4, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact6_2 : (cExact6_2_f.complex cExact6_2_g (by decide +kernel)).ShortExact :=
  cExact6_2_f.shortExact cExact6_2_g (by decide +kernel) (arrRows #[[(0, 1)], [], [], [(1, 1)], [], [], [], []]) (arrRows #[[(1, 1)], [(4, 1)], [(2, 1)], [(5, 1)], [(7, 1)], [(6, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma cExact6_2_inj : Injective cInj4_1.obj := cInj4_1_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj6_3 : Rep rcoord 19 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [(4, 1)], [], [], [], [], [], [], [], [(12, 1)], [], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [], [], [], [(7, 1)], [], [], [], [], [], [], [], [(15, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [(2, 1)], [(3, 1)], [], [(5, 1)], [], [], [(8, 1)], [], [(10, 1)], [(11, 1)], [], [(13, 1)], [], [], [(16, 1)], [], [(18, 1)]],
    #[[], [], [], [], [], [], [(6, 1)], [], [], [(9, 1)], [], [], [], [], [(14, 1)], [], [], [(17, 1)], []],
    #[[], [], [], [], [(3, 1)], [], [], [], [], [], [], [], [(11, 1)], [], [], [], [], [], []],
    #[[], [(0, 1)], [], [], [], [], [], [(4, 1)], [], [], [], [], [], [], [], [(12, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [(6, 1)], [], [], [], [], [], [], [], [(14, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [(1, 1)], [], [], [], [], [], [], [], [(7, 1)], [], [], [], [], [], [], [], [(15, 1)]],
    #[[], [], [], [], [], [(3, 1)], [], [], [], [], [(8, 1)], [], [], [(11, 1)], [], [], [], [], [(16, 1)]],
    #[[], [], [], [], [], [], [], [], [(6, 1)], [], [(9, 1)], [], [], [], [], [], [(14, 1)], [], [(17, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(3, 1)], [], [], [(5, 1)], [], [], [], [], [(11, 1)], [], [], [(13, 1)], []],
    #[[], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [], [], [(11, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [(0, 1)], [], [], [], [], [], [], [], [(4, 1)], [], [], [], [], [], [], [], [(12, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [(6, 1)], [], [], [], [], [], [], [], [(14, 1)]],
    #[[], [], [], [], [], [], [], [], [(3, 1)], [], [(5, 1)], [], [], [], [], [], [(11, 1)], [], [(13, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [], [], [(11, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [], [], [(11, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact6_3_f : CertifiedHom c6_2 cInj6_3 :=
  certifiedHom c6_2 cInj6_3 (arrRows #[[(0, 1)], [(1, 1)], [(3, 1)], [(11, 1)], [(2, 1), (8, 1), (13, 1)], [(6, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact6_3_g : CertifiedHom cInj6_3 c6_3 :=
  certifiedHom cInj6_3 c6_3 (arrRows #[[], [], [(5, 1)], [], [(0, 1)], [(4, 1)], [], [(2, 1)], [(5, 2), (7, 1)], [(10, 1)], [(6, 1)], [], [(1, 1)], [(7, 2)], [(11, 1)], [(3, 1)], [(8, 1)], [(12, 1)], [(9, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact6_3 : (cExact6_3_f.complex cExact6_3_g (by decide +kernel)).ShortExact :=
  cExact6_3_f.shortExact cExact6_3_g (by decide +kernel) (arrRows #[[(0, 1)], [(1, 1)], [], [(2, 1)], [], [], [(5, 1)], [], [], [], [], [(3, 1)], [], [(4, 1)], [], [], [], [], []]) (arrRows #[[(4, 1)], [(12, 1)], [(7, 1)], [(15, 1)], [(5, 1)], [(2, 1)], [(10, 1)], [(2, 1), (8, 1)], [(16, 1)], [(18, 1)], [(9, 1)], [(14, 1)], [(17, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj6_3_f1 : CertifiedHom cInj6_3 dualLeftRegular :=
  certifiedHom cInj6_3 dualLeftRegular (arrRows #[[(0, 1)], [(6, 1)], [(16, 1)], [(3, 1)], [(5, 1)], [(10, 1)], [(13, 1)], [(14, 1)], [(18, 1)], [(20, 1)], [(21, 1)], [], [], [], [], [], [], [], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj6_3_f2 : CertifiedHom cInj6_3 dualLeftRegular :=
  certifiedHom cInj6_3 dualLeftRegular (arrRows #[[], [], [], [], [], [], [], [], [], [], [], [(3, 1)], [(5, 1)], [(10, 1)], [(13, 1)], [(14, 1)], [(18, 1)], [(20, 1)], [(21, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj6_3_g1 : CertifiedHom dualLeftRegular cInj6_3 :=
  certifiedHom dualLeftRegular cInj6_3 (arrRows #[[(0, 1)], [], [], [(3, 1)], [], [(4, 1)], [(1, 1)], [], [], [], [(5, 1)], [], [], [(6, 1)], [(7, 1)], [], [(2, 1)], [], [(8, 1)], [], [(9, 1)], [(10, 1)], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj6_3_g2 : CertifiedHom dualLeftRegular cInj6_3 :=
  certifiedHom dualLeftRegular cInj6_3 (arrRows #[[], [], [], [(11, 1)], [], [(12, 1)], [], [], [], [], [(13, 1)], [], [], [(14, 1)], [(15, 1)], [], [], [], [(16, 1)], [], [(17, 1)], [(18, 1)], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cInj6_3_inj : Injective cInj6_3.obj := by
  have : Injective dualLeftRegular.obj := dualLeftInjective
  apply injective_from_two cInj6_3_f1.hom cInj6_3_f2.hom cInj6_3_g1.hom cInj6_3_g2.hom
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact id_on_apply (sum_comp_id_of_rows cInj6_3_f1.data cInj6_3_f2.data cInj6_3_g1.data cInj6_3_g2.data (by decide +kernel)) v

lemma cExact6_3_inj : Injective cInj6_3.obj := cInj6_3_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact7_1_f : CertifiedHom c7_0 cInj4_1 :=
  certifiedHom c7_0 cInj4_1 (arrRows #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [(6, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact7_1_g : CertifiedHom cInj4_1 c7_1 :=
  certifiedHom cInj4_1 c7_1 (arrRows #[[], [], [], [], [], [(0, 1)], [], [(1, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact7_1 : (cExact7_1_f.complex cExact7_1_g (by decide +kernel)).ShortExact :=
  cExact7_1_f.shortExact cExact7_1_g (by decide +kernel) (arrRows #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], [(4, 1)], [], [(5, 1)], []]) (arrRows #[[(5, 1)], [(7, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma cExact7_1_inj : Injective cInj4_1.obj := cInj4_1_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact7_2_f : CertifiedHom c7_1 cInj4_1 :=
  certifiedHom c7_1 cInj4_1 (arrRows #[[(0, 1)], [(2, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact7_2_g : CertifiedHom cInj4_1 c7_2 :=
  certifiedHom cInj4_1 c7_2 (arrRows #[[], [(0, 1)], [], [(4, 1)], [(1, 1)], [(2, 1)], [(5, 1)], [(3, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact7_2 : (cExact7_2_f.complex cExact7_2_g (by decide +kernel)).ShortExact :=
  cExact7_2_f.shortExact cExact7_2_g (by decide +kernel) (arrRows #[[(0, 1)], [], [(1, 1)], [], [], [], [], []]) (arrRows #[[(1, 1)], [(4, 1)], [(5, 1)], [(7, 1)], [(3, 1)], [(6, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma cExact7_2_inj : Injective cInj4_1.obj := cInj4_1_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj7_3 : Rep rcoord 15 :=
  certifiedRep (arrAct #[
    #[[(0, 1)], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [(1, 1)], [], [], [(4, 1)], [], [], [], [], [], [(10, 1)], [], [], [], []],
    #[[], [], [], [], [], [], [(6, 1)], [], [], [], [], [], [(12, 1)], [], []],
    #[[], [], [(2, 1)], [], [], [(5, 1)], [], [(7, 1)], [], [], [], [(11, 1)], [], [(13, 1)], []],
    #[[], [], [], [(3, 1)], [], [], [], [], [(8, 1)], [(9, 1)], [], [], [], [], [(14, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [(0, 1)], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [(3, 1)], [], [], [], [], [], [(9, 1)], [], [], [], []],
    #[[], [], [], [], [], [], [(4, 1)], [], [], [], [], [], [(10, 1)], [], []],
    #[[], [], [(1, 1)], [], [], [], [], [(4, 1)], [], [], [], [], [], [(10, 1)], []],
    #[[], [], [], [], [], [], [], [(5, 1)], [], [], [], [], [], [(11, 1)], []],
    #[[], [], [], [], [], [(3, 1)], [], [], [], [], [], [(9, 1)], [], [], []],
    #[[], [], [], [], [], [], [], [], [(6, 1)], [], [], [], [], [], [(12, 1)]],
    #[[], [], [], [], [], [], [], [], [(7, 1)], [], [], [], [], [], [(13, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [(9, 1)], [], []],
    #[[], [], [(0, 1)], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [(9, 1)], []],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [(4, 1)], [], [], [], [], [], [(10, 1)]],
    #[[], [], [], [], [], [], [], [], [(5, 1)], [], [], [], [], [], [(11, 1)]],
    #[[], [], [], [], [], [], [], [], [], [], [], [], [], [], []],
    #[[], [], [], [], [], [], [], [], [(3, 1)], [], [], [], [], [], [(9, 1)]]]
  ) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact7_3_f : CertifiedHom c7_2 cInj7_3 :=
  certifiedHom c7_2 cInj7_3 (arrRows #[[(0, 1)], [(1, 1), (4, 1)], [(5, 1)], [(2, 1), (7, 1), (11, 1)], [(3, 1)], [(9, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cExact7_3_g : CertifiedHom cInj7_3 c7_3 :=
  certifiedHom cInj7_3 c7_3 (arrRows #[[], [(0, 1)], [(4, 1)], [], [(0, 2)], [], [(2, 1)], [(4, 2), (5, 1)], [(7, 1)], [], [(1, 1)], [(5, 2)], [(3, 1)], [(6, 1)], [(8, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cExact7_3 : (cExact7_3_f.complex cExact7_3_g (by decide +kernel)).ShortExact :=
  cExact7_3_f.shortExact cExact7_3_g (by decide +kernel) (arrRows #[[(0, 1)], [], [], [(4, 1)], [(1, 1)], [(2, 1)], [], [], [], [(5, 1)], [], [(3, 1)], [], [], []]) (arrRows #[[(1, 1)], [(10, 1)], [(6, 1)], [(12, 1)], [(2, 1)], [(2, 1), (7, 1)], [(13, 1)], [(8, 1)], [(14, 1)]])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj7_3_f1 : CertifiedHom cInj7_3 dualLeftRegular :=
  certifiedHom cInj7_3 dualLeftRegular (arrRows #[[(0, 1)], [(6, 1)], [(16, 1)], [(4, 1)], [(7, 1)], [(11, 1)], [(15, 1)], [(17, 1)], [(22, 1)], [], [], [], [], [], []]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj7_3_f2 : CertifiedHom cInj7_3 dualLeftRegular :=
  certifiedHom cInj7_3 dualLeftRegular (arrRows #[[], [], [], [], [], [], [], [], [], [(4, 1)], [(7, 1)], [(11, 1)], [(15, 1)], [(17, 1)], [(22, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj7_3_g1 : CertifiedHom dualLeftRegular cInj7_3 :=
  certifiedHom dualLeftRegular cInj7_3 (arrRows #[[(0, 1)], [], [], [], [(3, 1)], [], [(1, 1)], [(4, 1)], [], [], [], [(5, 1)], [], [], [], [(6, 1)], [(2, 1)], [(7, 1)], [], [], [], [], [(8, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cInj7_3_g2 : CertifiedHom dualLeftRegular cInj7_3 :=
  certifiedHom dualLeftRegular cInj7_3 (arrRows #[[], [], [], [], [(9, 1)], [], [], [(10, 1)], [], [], [], [(11, 1)], [], [], [], [(12, 1)], [], [(13, 1)], [], [], [], [], [(14, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma cInj7_3_inj : Injective cInj7_3.obj := by
  have : Injective dualLeftRegular.obj := dualLeftInjective
  apply injective_from_two cInj7_3_f1.hom cInj7_3_f2.hom cInj7_3_g1.hom cInj7_3_g2.hom
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  exact id_on_apply (sum_comp_id_of_rows cInj7_3_f1.data cInj7_3_f2.data cInj7_3_g1.data cInj7_3_g2.data (by decide +kernel)) v

lemma cExact7_3_inj : Injective cInj7_3.obj := cInj7_3_inj

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1_2_injRet_i : CertifiedHom c1_2 c1_2 :=
  certifiedHom c1_2 c1_2 (arrRows #[[(0, 1)], [(1, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1_2_injRet_r : CertifiedHom c1_2 c1_2 :=
  certifiedHom c1_2 c1_2 (arrRows #[[(0, 1)], [(1, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def c1_2_injRet : Retract c1_2.obj c1_2.obj := c1_2_injRet_i.retract c1_2_injRet_r (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cRet2_i : CertifiedHom c2_2 c6_3 :=
  certifiedHom c2_2 c6_3 (arrRows #[[(1, 1)], [(3, 1)], [(7, 2)], [(8, 1)], [(9, 1)], [(11, 2)], [(12, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cRet2_r : CertifiedHom c6_3 c2_2 :=
  certifiedHom c6_3 c2_2 (arrRows #[[], [(0, 1)], [], [(1, 1)], [], [(2, 2)], [], [(2, 2)], [(3, 1)], [(4, 1)], [], [(5, 2)], [(6, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cRet2 : Retract c2_2.obj c6_3.obj := cRet2_i.retract cRet2_r (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cRet3_i : CertifiedHom c3_2 c7_3 :=
  certifiedHom c3_2 c7_3 (arrRows #[[(1, 1)], [(3, 1)], [(5, 2)], [(6, 1)], [(8, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cRet3_r : CertifiedHom c7_3 c3_2 :=
  certifiedHom c7_3 c3_2 (arrRows #[[], [(0, 1)], [], [(1, 1)], [(2, 2)], [(2, 2)], [(3, 1)], [], [(4, 1)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cRet3 : Retract c3_2.obj c7_3.obj := cRet3_i.retract cRet3_r (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cRet5_i : CertifiedHom c5_2 c6_3 :=
  certifiedHom c5_2 c6_3 (arrRows #[[(1, 1)], [(3, 1)], [(7, 1)], [(8, 1)], [(9, 1)], [(11, 1)], [(12, 2)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cRet5_r : CertifiedHom c6_3 c5_2 :=
  certifiedHom c6_3 c5_2 (arrRows #[[], [(0, 1)], [], [(1, 1)], [], [(2, 1)], [], [(2, 1)], [(3, 1)], [(4, 1)], [], [(5, 1)], [(6, 2)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cRet5 : Retract c5_2.obj c6_3.obj := cRet5_i.retract cRet5_r (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cRet4_i : CertifiedHom c4_2 c2_3 :=
  certifiedHom c4_2 c2_3 (arrRows #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 2)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(9, 2)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cRet4_r : CertifiedHom c2_3 c4_2 :=
  certifiedHom c2_3 c4_2 (arrRows #[[(0, 1)], [(1, 1)], [(2, 1)], [(3, 2)], [(4, 1)], [(5, 1)], [(6, 1)], [(7, 1)], [(8, 1)], [(9, 2)]]) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def cRet4 : Retract c4_2.obj c2_3.obj := cRet4_i.retract cRet4_r (by decide +kernel)

end Counterexample

namespace Counterexample

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

def simpleRep : Fin 5 → Rep rcoord 1 := ![c1_0, c2_0, c3_0, c4_0, c3_1]

def simples (i : Fin 5) : ModuleCat Aᵐᵒᵖ := (simpleRep i).obj

lemma basis_zero_or_vertex : ∀ a : Fin 23, 5 ≤ a.val ∨ ∃ i : Fin 5, vertex i = a := by
  decide

lemma source_vertex : ∀ p : Fin 5, source (vertex p) = p := by decide +kernel

set_option maxRecDepth 10000 in
lemma right_degree_increases : ∀ a j k : Fin 23,
    5 ≤ a.val → rcoord.tab a j = some k → degree j < degree k := by decide +kernel

lemma coordinate_expansion {F : Type} [Field F] {R : Type} [Ring R] [Algebra F R]
    (d : Coords F R) (r : R) : ∑ i, d.lin r i • d.b i = r := by
  have h : extend d.b = d.lin.symm.toLinearMap := ext_e fun i => extend_e _ _
  calc
    _ = extend d.b (d.lin r) := (extend_apply d.b (d.lin r)).symm
    _ = r := DFunLike.congr_fun h (d.lin r) |>.trans (d.lin.symm_apply_apply r)

lemma some_vertex_detects {R : Type} [Ring R] {F : Type} [Field F] [Algebra F R]
    (d : Coords F R) (Y : ModuleCat R) (x : Y) (hx : x ≠ 0) :
    ∃ p : Fin 5, d.b (vertex p) • x ≠ 0 := by
  classical
  by_contra! H
  apply hx
  calc
    x = (∑ p : Fin 5, d.b (vertex p)) • x := by rw [d.sum_b, one_smul]
    _ = 0 := by simp only [Finset.sum_smul, H, Finset.sum_const_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma simple_scalar_action (p : Fin 5) (a : Aᵐᵒᵖ) (v : (simpleRep p).Carrier) :
    a • v = (fun t => rcoord.lin a (vertex p) * v t) := by
  have h : ∀ (p : Fin 5) (i : Fin 23) (j t : Fin 1),
      sv ((simpleRep p).act i j) t = e (F := K) i (vertex p) * e (F := K) j t := by
    decide
  let pr := (LinearMap.proj (vertex p) : V 23 →ₗ[K] K).smulRight
    (LinearMap.id : V 1 →ₗ[K] V 1)
  have hh : (simpleRep p).opLin = pr := by
    apply ext_e
    intro i
    rw [Rep.opLin_e]
    apply ext_e
    intro j
    funext t
    rw [lm_e, h]
    rfl
  change (simpleRep p).opLin (rcoord.lin a) v = _
  rw [hh]
  rfl

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1000000 in
lemma simples_embed (Y : ModuleCat Aᵐᵒᵖ) (_ : Finite Y) (hY : Nontrivial Y) :
    ∃ p, ∃ f : simples p ⟶ Y, Mono f ∧ Nontrivial (simples p) := by
  classical
  have := hY
  let d := rcoord
  letI : Module K Y := Module.compHom Y (algebraMap K Aᵐᵒᵖ)
  obtain ⟨x, hx⟩ := exists_ne (0 : Y)
  obtain ⟨p,hp⟩ := some_vertex_detects d Y x hx
  let T := Finset.univ.filter (fun i : Fin 23 => d.b i • x ≠ 0)
  have hn : T.Nonempty := ⟨vertex p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image T degree hn
  let y : Y := d.b j • x
  have hy : y ≠ 0 := (Finset.mem_filter.mp hj).2
  have hy₀ (a : Fin 23) (ha : 5 ≤ a.val) : d.b a • y = 0 := by
    change d.b a • d.b j • x = 0
    rw [← mul_smul, Coords.b_mul]
    cases h : d.tab a j with
    | none => simp
    | some k =>
      by_contra hk
      have hT : k ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      exact (not_lt_of_ge (hmax k hT)) (right_degree_increases a j k ha h)
  obtain ⟨p,hp⟩ := some_vertex_detects d Y y hy
  let z : Y := d.b (vertex p) • y
  have hxz (a : Fin 23) : d.b a • z = if a = vertex p then z else 0 := by
    change d.b a • d.b (vertex p) • y = _
    rw [← mul_smul, Coords.b_mul]
    have htab : d.tab a (vertex p) = if p = source a then some a else none :=
      tab_vertex_l p a
    rw [htab]
    rcases basis_zero_or_vertex a with ha | ⟨q,rfl⟩
    · have hne : a ≠ vertex p := fun h => by
        rw [h] at ha
        exact (Nat.not_lt_of_ge ha) p.isLt
      split <;> simp [hne, hy₀ a ha]
    · rw [source_vertex]
      by_cases h : q = p
      · subst q
        simp [z]
      · have he : vertex q ≠ vertex p := fun h' => by
          have hh := congrArg source h'
          rw [source_vertex, source_vertex] at hh
          exact h hh
        simp [h, Ne.symm h, he]
  have hz (a : Aᵐᵒᵖ) : a • z = d.lin a (vertex p) • z := by
    conv_lhs => rw [← coordinate_expansion d a]
    rw [Finset.sum_smul]
    have hs (i : Fin 23) :
        (d.lin a i • d.b i) • z =
          if i = vertex p then d.lin a (vertex p) • z else 0 := by
      rw [Algebra.smul_def, mul_smul, hxz]
      split
      · rename_i h
        subst i
        rfl
      · simp
    simp only [hs, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  let h : simples p ⟶ Y := ModuleCat.ofHom
    { toFun := fun v => (show V 1 from v) 0 • z
      map_add' := fun u v => add_smul ((show V 1 from u) 0) ((show V 1 from v) 0) z
      map_smul' := by
        intro a v
        change (show V 1 from a • v) 0 • z = a • (show V 1 from v) 0 • z
        rw [show (a • v : (simpleRep p).Carrier) = (fun t => rcoord.lin a (vertex p) * v t)
          from simple_scalar_action p a v]
        change (rcoord.lin a (vertex p) * v 0) • z = a • v 0 • z
        rw [mul_smul]
        change rcoord.lin a (vertex p) • (v 0 • z) = a • v 0 • z
        have move (s : K) (r : Aᵐᵒᵖ) (w : Y) : r • s • w = s • r • w := by
          change r • algebraMap K Aᵐᵒᵖ s • w = algebraMap K Aᵐᵒᵖ s • r • w
          rw [← mul_smul, ← mul_smul, Algebra.commutes]
        rw [move, hz]
        exact smul_comm _ _ _ }
  refine ⟨p, h, (ModuleCat.mono_iff_injective _).mpr ?_, ?_⟩
  · intro u v huv
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact smul_left_injective K hp huv
  · exact inferInstanceAs (Nontrivial (V 1))

lemma from_injective {X Y : ModuleCat Aᵐᵒᵖ} (J : Injective Y) (n : ℕ) :
    Subsingleton (Ext X Y (n + 1)) := by
  have := J
  exact ext_of_pointwise (fun x => x.eq_zero_of_injective)

lemma ext_test (X : ModuleCat Aᵐᵒᵖ) (m : ℕ)
    (h : HasProjectiveDimensionLE X (m + 3)) :
    ∀ i, Subsingleton (Ext X (simples i) (m + 3)) := by
  have := h
  have zeroH (Y : ModuleCat Aᵐᵒᵖ) : Subsingleton (Ext X Y (m + 4)) :=
    HasProjectiveDimensionLT.subsingleton X (m+4) _ le_rfl Y
  have c2H : Subsingleton (Ext X c2_3.obj (m+1)) :=
    shiftRightBack cExact2_3 cExact2_3_inj m
      (shiftRightBack cExact2_2 cExact2_2_inj (m+1)
        (shiftRightBack cExact2_1 cExact2_1_inj (m+2) (zeroH c2_0.obj)))
  have c6H : Subsingleton (Ext X c6_3.obj (m+1)) :=
    shiftRightBack cExact6_3 cExact6_3_inj m
      (shiftRightBack cExact6_2 cExact6_2_inj (m+1)
        (shiftRightBack cExact6_1 cExact6_1_inj (m+2) (zeroH c6_0.obj)))
  have c7H : Subsingleton (Ext X c7_3.obj (m+1)) :=
    shiftRightBack cExact7_3 cExact7_3_inj m
      (shiftRightBack cExact7_2 cExact7_2_inj (m+1)
        (shiftRightBack cExact7_1 cExact7_1_inj (m+2) (zeroH c7_0.obj)))
  intro i
  fin_cases i
  · exact shiftRight cExact1_1 cExact1_1_inj (m+2)
      (shiftRight cExact1_2 cExact1_2_inj (m+1) (from_injective c1_2_inj m))
  · exact shiftRight cExact2_1 cExact2_1_inj (m+2)
      (shiftRight cExact2_2 cExact2_2_inj (m+1) (extTargetRetract cRet2 _ c6H))
  · exact shiftRight cExact3_1 cExact3_1_inj (m+2)
      (shiftRight cExact3_2 cExact3_2_inj (m+1) (extTargetRetract cRet3 _ c7H))
  · exact shiftRight cExact4_1 cExact4_1_inj (m+2)
      (shiftRight cExact4_2 cExact4_2_inj (m+1) (extTargetRetract cRet4 _ c2H))
  · exact shiftRight cExact5_1 cExact5_1_inj (m+2)
      (shiftRight cExact5_2 cExact5_2_inj (m+1) (extTargetRetract cRet5 _ c6H))

lemma finite_pd_le_two (X : ModuleCat.{0} Aᵐᵒᵖ) [Finite X] (n : ℕ)
    (h : HasProjectiveDimensionLE X n) : HasProjectiveDimensionLE X 2 := by
  induction n with
  | zero =>
    have := h
    exact hasProjectiveDimensionLT_of_ge X 1 3 (by omega)
  | succ n ih =>
    by_cases hn : n+1 ≤ 2
    · have := h
      exact hasProjectiveDimensionLT_of_ge X (n+1+1) 3 (by omega)
    · obtain ⟨m, hm⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
      subst n
      apply ih
      exact pd_of_ext_on_finite (m+2) X fun Y hY => by
        have := hY
        exact ext_on_finite_of_test simples simples_embed (m+3) (ext_test X m h) Y

end Counterexample

namespace Counterexample

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

lemma regularProjective : Projective leftRegular.obj := by
  have : Projective (Reg (R := A)) := inferInstanceAs (Projective (ModuleCat.of A A))
  exact leftRegularIso.retract.projective

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma w2_not_projective : ¬ Projective w2.obj := by
  intro hP
  have : Projective (wExact3_f.complex wExact3_g (by decide +kernel)).X₃ := hP
  let s := wExact3.splittingOfProjective
  let g : wProj3.obj ⟶ leftS2.obj := s.r ≫ w3_top2.hom
  have hg : wExact3_f.hom ≫ g = w3_top2.hom := by
    change (wExact3_f.complex wExact3_g (by decide +kernel)).f ≫ s.r ≫ w3_top2.hom = _
    rw [← Category.assoc, s.f_r, Category.id_comp]
  let x : w3.obj := e 0
  have hz (a : Fin 23) (ha : a = 6 ∨ a = 7) (z : leftS2.obj) :
      lcoord.b a • z = 0 := by
    have htable : ∀ (a : Fin 23), a = 6 ∨ a = 7 →
        ∀ i j : Fin 1, sv (leftS2.act a i) j = 0 := by decide +kernel
    have hl : lm (leftS2.act a) = (0 : V 1 →ₗ[K] V 1) := by
      apply ext_e
      intro i
      funext j
      simpa only [lm_e, LinearMap.zero_apply, Pi.zero_apply] using htable a ha i j
    change (leftS2.objLin (lcoord.b a)) (show V 1 from z) = (0 : V 1)
    rw [Rep.objLin_b, hl, LinearMap.zero_apply]
  let b0 : wProj3.obj := e 0
  let b3 : wProj3.obj := e 3
  have hvec : wExact3_f.hom x =
      lcoord.b 6 • b0 + (lcoord.b 7 • b3 + lcoord.b 7 • b3) := by
    have hh : ∀ j : Fin 9,
        sv (wExact3_f.data 0) j =
          sv (wProj3.act 6 0) j + (sv (wProj3.act 7 3) j + sv (wProj3.act 7 3) j) := by decide +kernel
    change lm wExact3_f.data (e 0) =
      wProj3.objLin (lcoord.b 6) (e 0) +
        (wProj3.objLin (lcoord.b 7) (e 3) + wProj3.objLin (lcoord.b 7) (e 3))
    funext j
    simpa only [lm_e, Rep.objLin_b, Pi.add_apply] using hh j
  have he : g (wExact3_f.hom x) = w3_top2.hom x :=
    DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hg) x
  have hzero : g (wExact3_f.hom x) = 0 := by
    rw [hvec]
    change g.hom _ = _
    rw [map_add, map_add, map_smul, map_smul]
    simp only [hz 6 (Or.inl rfl), hz 7 (Or.inr rfl), add_zero]
  have hnz : w3_top2.hom x ≠ 0 := by
    intro hz
    have h0 := congrArg (fun v : V 1 => v 0) hz
    exact (by decide +kernel : (1 : K) ≠ 0) h0
  exact hnz (he.symm.trans hzero)

lemma lower_witness :
    HasProjectiveDimensionLE w0.obj 3 ∧ ¬ HasProjectiveDimensionLE w0.obj 2 := by
  have := regularProjective
  have p₁ := wProj1_regular.projective
  have p₂ := wProj2_regular.projective
  have p₃ := wProj3_regular.projective
  have := leftP2_regular.projective
  have pw := w3_projective.projective
  refine ⟨?_, ?_⟩
  · exact (wExact1.hasProjectiveDimensionLT_X₃_iff 2 p₁).mpr
      ((wExact2.hasProjectiveDimensionLT_X₃_iff 1 p₂).mpr
        ((wExact3.hasProjectiveDimensionLT_X₃_iff 0 p₃).mpr
          ((projective_iff_hasProjectiveDimensionLE_zero _).mp pw)))
  · intro h
    exact w2_not_projective ((projective_iff_hasProjectiveDimensionLE_zero _).mpr
      ((wExact2.hasProjectiveDimensionLT_X₃_iff 0 p₂).mp
        ((wExact1.hasProjectiveDimensionLT_X₃_iff 1 p₁).mp h)))

def qfFamily : Fin 5 → CertifiedHom leftRegular leftPI :=
  ![leftPI_embed1, leftPI_embed2, leftPI_embed3, leftPI_embed4, leftPI_embed5]

def qfBack : Fin 5 → Table K 14 23 :=
  ![leftPI_back1,leftPI_back2,leftPI_back3,leftPI_back4,leftPI_back5]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma qfFamily_extract (x : V 23) :
    ∑ i : Fin 5, lm (qfBack i) (lm (qfFamily i).data x) = x := by
  have data : ∀ j k : Fin 23,
      (∑ i : Fin 5, ev (qfBack i) ((qfFamily i).data j) k) = e j k := by decide +kernel
  have h :
      (∑ i : Fin 5, (lm (qfBack i)).comp (lm (qfFamily i).data)) = LinearMap.id := by
    apply ext_e
    intro j
    funext k
    simpa only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.comp_apply, lm_e, lm_sv,
      LinearMap.id_apply] using data j k
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
    using DFunLike.congr_fun h x

noncomputable def qfModule : ModuleCat A := ModuleCat.of A (Fin 5 → leftPI.obj)

lemma qfProjective : Projective qfModule := by
  let Q := ModuleCat.of A (Fin 5 → A)
  have : Projective Q := inferInstanceAs (Projective (ModuleCat.of A (Fin 5 → A)))
  exact (piRetract (Fin 5) (leftPI_regular.trans leftRegularIso.retract)).projective

lemma qfInjective : Injective qfModule := by
  have := leftPI_inj
  have := Module.injective_module_of_injective_object A leftPI.obj
  exact Module.injective_object_of_injective_module A (Fin 5 → leftPI.obj)

noncomputable def qfMap : leftRegular.obj ⟶ qfModule :=
  ModuleCat.ofHom (LinearMap.pi (fun i => (qfFamily i).hom.hom))

lemma qfMapMono : Mono qfMap := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  have hc (i : Fin 5) : lm (qfFamily i).data x = lm (qfFamily i).data y :=
    congrFun h i
  change (show V 23 from x) = (show V 23 from y)
  rw [← qfFamily_extract x, ← qfFamily_extract y]
  exact Finset.sum_congr rfl (fun i _ => congrArg (lm (qfBack i)) (hc i))

end Counterexample

open CategoryTheory
open OMA.S_mo_260875 Counterexample

namespace Counterexample

lemma isQF3 : QF3 A := by
  have : Mono qfMap := qfMapMono
  exact ⟨qfModule, qfProjective, qfInjective, leftRegularIso.inv ≫ qfMap, inferInstance⟩

lemma lowers_findim : (3 : WithBot ℕ∞) ≤ findim A := by
  have h := lower_witness
  have hn : projectiveDimension w0.obj ≠ ⊤ :=
    (projectiveDimension_ne_top_iff _).2 ⟨3,h.1⟩
  have hf : Module.Finite A w0.obj := Module.Finite.of_finite
  calc
    _ ≤ projectiveDimension w0.obj := (projectiveDimension_ge_iff _ 3).2 h.2
    _ ≤ ⨆ (M : ModuleCat A) (_ : Module.Finite A M) (_ : projectiveDimension M ≠ ⊤),
          projectiveDimension M :=
      le_iSup_of_le w0.obj (le_iSup_of_le hf (le_iSup_of_le hn le_rfl))
    _ ≤ findim A := le_max_right _ _

lemma bounds_op_findim : findim Aᵐᵒᵖ ≤ (2 : WithBot ℕ∞) := by
  apply max_le (show (0 : WithBot ℕ∞) ≤ 2 from by decide +kernel)
  refine iSup_le fun X => iSup_le fun h => iSup_le fun hX => ?_
  have := h
  have : Finite X := Module.finite_of_finite Aᵐᵒᵖ
  obtain ⟨n,hn⟩ := (projectiveDimension_ne_top_iff X).1 hX
  exact (projectiveDimension_le_iff X 2).2 (finite_pd_le_two X n hn)

end Counterexample

/-- Mare's five-vertex algebra disproves the proposed equality. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260875.main) := by
  intro H
  have h := H K A isQF3
  have hh := lowers_findim.trans (h.le.trans bounds_op_findim)
  exact (by decide +kernel : ¬ (3 : WithBot ℕ∞) ≤ 2) hh
