import OMAStatements.S_mo_371085
/- References:
Mare, Isomorphism of algebras depending on the field, MathOverflow (2020), https://mathoverflow.net/questions/371085
Jerzy Łoś, ultraproduct theorem (1955), background for the finite-equation transfer, https://plato.stanford.edu/entries/model-theory/
-/
import Mathlib

open Filter OMA.S_mo_371085

namespace Mo371085

section Paths

variable {q : FiniteQuiver} {A : Type*}

def evPath [Monoid A] (g : Symbols q → A) (w : Word q) : A :=
  g (Sum.inl w.1) * (w.2.map (fun a => g (Sum.inr a))).prod

def basic [Semiring A] (g : Symbols q → A) : Prop :=
  (∑ v, g (Sum.inl v)) = 1 ∧
  (∀ v w, g (Sum.inl v) * g (Sum.inl w) = if v = w then g (Sum.inl v) else 0) ∧
  (∀ a, g (Sum.inl (q.source a)) * g (Sum.inr a) * g (Sum.inl (q.target a)) = g (Sum.inr a))

def evRel [Ring A] (g : Symbols q → A) (r : Word q →₀ ℤ) : A :=
  r.sum (fun w n => n • evPath g w)

lemma left_arrow [Semiring A] {g : Symbols q → A} (h : basic g) (v) (a) :
    g (Sum.inl v) * g (Sum.inr a) = if v = q.source a then g (Sum.inr a) else 0 := by
  conv_lhs => rw [← h.2.2 a, ← mul_assoc, ← mul_assoc, h.2.1]
  split_ifs with e
  · subst v
    exact h.2.2 a
  · rw [zero_mul, zero_mul]

lemma right_arrow [Semiring A] {g : Symbols q → A} (h : basic g) (a) :
    g (Sum.inr a) * g (Sum.inl (q.target a)) = g (Sum.inr a) := by
  conv_lhs => rw [← h.2.2 a, mul_assoc, h.2.1, if_pos rfl]
  exact h.2.2 a

lemma ev_cons [Semiring A] {g : Symbols q → A} (h : basic g) (v) (a) (l) :
    evPath g (v, a :: l) = if q.source a = v then g (Sum.inr a) * evPath g (q.target a, l) else 0 := by
  simp only [evPath, List.map_cons, List.prod_cons, ← mul_assoc]
  rw [left_arrow h, right_arrow h]
  by_cases e : q.source a = v
  · simp [e]
  · simp [e, Ne.symm e]

lemma ev_invalid [Semiring A] {g : Symbols q → A} (h : basic g) (l) (v) :
    ¬ follows q v l → evPath g (v, l) = 0 := by
  induction l generalizing v with
  | nil => simp [follows]
  | cons a l ih =>
    rw [ev_cons h]
    intro hn
    split_ifs with e
    · rw [ih _ (fun hl => hn ⟨e, hl⟩), mul_zero]
    · rfl

lemma ev_append [Monoid A] (g : Symbols q → A) (v) (l m) :
    evPath g (v, l ++ m) = evPath g (v, l) * (m.map (fun a => g (Sum.inr a))).prod := by
  simp [evPath, mul_assoc]

lemma ev_long [Semiring A] {g : Symbols q → A} {N : ℕ}
    (hN : ∀ w : Word q, w.2.length = N → evPath g w = 0)
    (w : Word q) (hw : N ≤ w.2.length) : evPath g w = 0 := by
  obtain ⟨v, l⟩ := w
  rw [← List.take_append_drop N l, ev_append, hN, zero_mul]
  simp [Nat.min_eq_left hw]

lemma ev_mul_vertex [Semiring A] {g : Symbols q → A} (h : basic g) (l) (v w) :
    evPath g (v, l) * g (Sum.inl w) = 0 ∨ evPath g (v, l) * g (Sum.inl w) = evPath g (v, l) := by
  induction l generalizing v with
  | nil =>
    simp only [evPath, List.map_nil, List.prod_nil, mul_one, h.2.1]
    split_ifs <;> simp
  | cons a l ih =>
    rw [ev_cons h]
    split_ifs with e
    · rw [mul_assoc]
      rcases ih (q.target a) with hz | he
      · exact Or.inl (by rw [hz, mul_zero])
      · exact Or.inr (by rw [he])
    · simp

def ShortWord (q : FiniteQuiver) (N : ℕ) := {w : Word q // w.2.length < N}

instance (q : FiniteQuiver) (N : ℕ) : Finite (ShortWord q N) := by
  let encode (w : ShortWord q N) : Fin q.vertices × (Σ k : Fin N, Fin k.val → Fin q.arrows) :=
    (w.val.1, ⟨⟨w.val.2.length, w.property⟩, w.val.2.get⟩)
  let decode (x : Fin q.vertices × (Σ k : Fin N, Fin k.val → Fin q.arrows)) : Word q :=
    (x.1, List.ofFn x.2.2)
  apply Finite.of_injective encode
  intro a b e
  apply Subtype.ext
  simpa [encode, decode, List.ofFn_get] using congrArg decode e

variable {K : Type} [Field K] (q) (s : Relations q)

abbrev quotMap : Free q K →ₐ[K] BoundAlgebra q s K := RingQuot.mkAlgHom K (equations q s K)

def gens (i : Symbols q) : BoundAlgebra q s K := quotMap q s (FreeAlgebra.ι K i)

lemma evPath_map {q : FiniteQuiver} [Monoid A] {B H : Type*} [Monoid B] [FunLike H A B]
    [MonoidHomClass H A B] (f : H) (g : Symbols q → A) (w) :
    f (evPath g w) = evPath (fun j => f (g j)) w := by
  simp only [evPath, map_mul, map_list_prod, List.map_map, Function.comp_def]

lemma evPath_gens (w : Word q) :
    evPath (gens (K := K) q s) w = quotMap q s (pathWord q K w) := by
  exact (evPath_map (quotMap q s).toMonoidHom (FreeAlgebra.ι K) w).symm

lemma evRel_map {q : FiniteQuiver} [Ring A] {B H : Type*} [Ring B] [FunLike H A B]
    [RingHomClass H A B] (f : H) (g : Symbols q → A) (r) :
    f (evRel g r) = evRel (fun j => f (g j)) r := by
  simp only [evRel, map_finsuppSum, map_zsmul]
  exact Finsupp.sum_congr (fun w _ => congrArg (fun x => r w • x) (evPath_map f g w))

lemma evRel_gens (r : Word q →₀ ℤ) :
    evRel (gens (K := K) q s) r = quotMap q s (r.sum (fun w n => n • pathWord q K w)) :=
  (evRel_map (quotMap q s).toRingHom (FreeAlgebra.ι K) r).symm

lemma gens_basic : basic (gens (K := K) q s) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := RingQuot.mkAlgHom_rel K (s := equations q s K) (Or.inl ⟨rfl, rfl⟩)
    simpa [vertex, gens, ← map_sum] using h
  · intro v w
    have h := RingQuot.mkAlgHom_rel K (s := equations q s K)
      (Or.inr (Or.inl ⟨v, w, rfl, rfl⟩))
    by_cases e : v = w <;> simpa [vertex, gens, e] using h
  · intro a
    have h := RingQuot.mkAlgHom_rel K (s := equations q s K)
      (Or.inr (Or.inr (Or.inl ⟨a, rfl, rfl⟩)))
    simpa [vertex, arrow, gens] using h

lemma gens_rel (r : Word q →₀ ℤ) (hr : r ∈ s) : evRel (gens (K := K) q s) r = 0 := by
  rw [evRel_gens, ← map_zero (quotMap q s)]
  exact RingQuot.mkAlgHom_rel K (Or.inr (Or.inr (Or.inr ⟨r, hr, rfl, rfl⟩)))

variable [Ring A] [Algebra K A]

noncomputable def presentedHom (g : Symbols q → A) (h : basic g) (hr : ∀ r ∈ s, evRel g r = 0) :
    BoundAlgebra q s K →ₐ[K] A :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K g, by
    intro x y he
    have hi (i : Symbols q) : (FreeAlgebra.lift K g) (FreeAlgebra.ι K i) = g i := by simp
    rcases he with ⟨rfl, rfl⟩ | ⟨v, w, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨r, hm, rfl, rfl⟩
    · simpa [vertex, hi] using h.1
    · by_cases e : v = w <;> simpa [vertex, hi, e] using h.2.1 v w
    · simpa [vertex, arrow, hi] using h.2.2 a
    · change (FreeAlgebra.lift K g) (evRel (FreeAlgebra.ι K) r) = _
      rw [map_zero]
      have he := evRel_map (FreeAlgebra.lift K g).toRingHom (FreeAlgebra.ι K) r
      change (FreeAlgebra.lift K g) (evRel (FreeAlgebra.ι K) r) =
        evRel (fun j => (FreeAlgebra.lift K g) (FreeAlgebra.ι K j)) r at he
      rw [he]
      simpa only [hi] using hr r hm⟩

lemma presentedHom_gens (g : Symbols q → A) (h : basic g) (hr : ∀ r ∈ s, evRel g r = 0) (i) :
    presentedHom q s g h hr (gens (K := K) q s i) = g i := by
  unfold gens presentedHom
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

lemma hom_ext {f g : BoundAlgebra q s K →ₐ[K] A} (h : ∀ i, f (gens q s i) = g (gens q s i)) : f = g := by
  have he : f.comp (quotMap q s) = g.comp (quotMap q s) := FreeAlgebra.hom_ext (funext h)
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K (equations q s K) x
  exact DFunLike.congr_fun he y

lemma span_words {N : ℕ}
    (hz : ∀ w : Word q, w.2.length = N → evPath (gens (K := K) q s) w = 0) :
    Submodule.span K (Set.range (fun w : ShortWord q N => evPath (gens (K := K) q s) w.val)) = ⊤ := by
  let S := Submodule.span K (Set.range (fun w : ShortWord q N => evPath (gens (K := K) q s) w.val))
  change S = ⊤
  have hp (w : Word q) : evPath (gens (K := K) q s) w ∈ S := by
    by_cases h : w.2.length < N
    · exact Submodule.subset_span ⟨⟨w, h⟩, rfl⟩
    · rw [ev_long hz w (Nat.le_of_not_gt h)]
      exact S.zero_mem
  have h_one : (1 : BoundAlgebra q s K) ∈ S := by
    rw [← (gens_basic (K := K) q s).1]
    apply Submodule.sum_mem
    intro v hv
    simpa [evPath] using hp (v, [])
  have hs (i : Symbols q) (x : BoundAlgebra q s K) (hx : x ∈ S) : x * gens q s i ∈ S := by
    refine Submodule.span_induction (p := fun x _ => x * gens q s i ∈ S) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨⟨v, l⟩, hlen⟩, rfl⟩
      cases i with
      | inl w =>
        rcases ev_mul_vertex (gens_basic (K := K) q s) l v w with e | e <;> rw [e]
        · exact S.zero_mem
        · exact hp (v, l)
      | inr a =>
        simpa [ev_append, List.map_singleton, List.prod_singleton] using hp (v, l ++ [a])
    · simp [S]
    · intro a b _ _ ha hb
      rw [add_mul]
      exact S.add_mem ha hb
    · intro c a _ ha
      rw [smul_mul_assoc]
      exact S.smul_mem c ha
  have hc (y : Free q K) : ∀ x ∈ S, x * quotMap q s y ∈ S := by
    refine FreeAlgebra.induction K (Symbols q) ?_ ?_ ?_ ?_ y
    · intro r x hx
      rw [AlgHom.commutes, ← Algebra.commutes r x, ← Algebra.smul_def]
      exact S.smul_mem r hx
    · exact hs
    · intro a b ha hb x hx
      rw [map_mul, ← mul_assoc]
      exact hb _ (ha _ hx)
    · intro a b ha hb x hx
      rw [map_add, mul_add]
      exact S.add_mem (ha _ hx) (hb _ hx)
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K (equations q s K) x
  simpa only [one_mul] using hc y 1 h_one

lemma all_length (hs : nilpotentArrows q s K) :
    ∃ N : ℕ, 0 < N ∧ ∀ w : Word q, w.2.length = N → evPath (gens (K := K) q s) w = 0 := by
  obtain ⟨N, hN, hz⟩ := hs
  refine ⟨N, by omega, fun w hw => ?_⟩
  by_cases h : follows q w.1 w.2
  · rw [evPath_gens]
    change (↑(quotMap (K := K) q s) : Free q K →+* BoundAlgebra q s K) (pathWord q K w) = 0
    rw [RingQuot.mkAlgHom_coe]
    exact hz w h hw
  · obtain ⟨v, l⟩ := w
    exact ev_invalid (gens_basic q s) l v h

end Paths
section Ultraproduct

variable {I : Type} (u : Ultrafilter I) (A : I → Type)

/-- Families represent the same ultraproduct element when they agree on a set in the ultrafilter. -/
def eventualCon [∀ i, Ring (A i)] : RingCon (∀ i, A i) where
  r x y := ∀ᶠ i in (u : Filter I), x i = y i
  iseqv := ⟨fun _ => Eventually.of_forall (fun _ => rfl),
    fun h => h.mono (fun _ hi => hi.symm),
    fun hxy hyz => (hxy.and hyz).mono (fun _ h => h.1.trans h.2)⟩
  add' h₁ h₂ := (h₁.and h₂).mono (fun _ h => congrArg₂ (· + ·) h.1 h.2)
  mul' h₁ h₂ := (h₁.and h₂).mono (fun _ h => congrArg₂ (· * ·) h.1 h.2)

abbrev Ultraproduct [∀ i, Ring (A i)] := (eventualCon u A).Quotient

abbrev prodMk [∀ i, Ring (A i)] : (∀ i, A i) →+* Ultraproduct u A := (eventualCon u A).mk'

lemma prodMk_surj [∀ i, Ring (A i)] : Function.Surjective (prodMk u A) :=
  (eventualCon u A).mk'_surjective

lemma prodMk_eq [∀ i, Ring (A i)] {x y : ∀ i, A i} :
    prodMk u A x = prodMk u A y ↔ ∀ᶠ i in (u : Filter I), x i = y i :=
  (eventualCon u A).eq

instance [∀ i, Field (A i)] : Nontrivial (Ultraproduct u A) := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have he := (prodMk_eq u A (x := 0) (y := 1)).1 (by simpa using h)
  obtain ⟨i, hi⟩ := Eventually.exists he
  exact zero_ne_one hi

noncomputable instance [∀ i, Field (A i)] : Field (Ultraproduct u A) := by
  apply Field.ofIsUnitOrEqZero
  intro x
  obtain ⟨a, rfl⟩ := prodMk_surj u A x
  by_cases hz : prodMk u A a = 0
  · exact Or.inr hz
  · left
    let b : ∀ i, A i := fun i => (a i)⁻¹
    have hne : ∀ᶠ i in (u : Filter I), a i ≠ 0 := by
      apply Ultrafilter.eventually_not.mpr
      intro he
      apply hz
      rw [← map_zero (prodMk u A)]
      exact (prodMk_eq u A).2 he
    have hmul : prodMk u A a * prodMk u A b = 1 := by
      rw [← map_mul, ← map_one (prodMk u A)]
      exact (prodMk_eq u A).2 (hne.mono (fun _ h => mul_inv_cancel₀ h))
    exact ⟨⟨_, _, hmul, by rw [mul_comm, hmul]⟩, rfl⟩

variable {A} {B : I → Type} [∀ i, Ring (A i)] [∀ i, Ring (B i)]

def prodMap (f : ∀ i, A i →+* B i) : Ultraproduct u A →+* Ultraproduct u B :=
  (eventualCon u A).lift
    ((prodMk u B).comp (RingHom.pi (fun i => (f i).comp (Pi.evalRingHom A i))))
    (fun _ _ h => (prodMk_eq u B).2 (h.mono (fun i hi => congrArg (f i) hi)))

lemma prodMap_mk (f : ∀ i, A i →+* B i) (x : ∀ i, A i) :
    prodMap u f (prodMk u A x) = prodMk u B (fun i => f i (x i)) :=
  RingCon.lift_mk' _ _

variable (F : I → Type) [∀ i, Field (F i)] [∀ i, Algebra (F i) (A i)]

noncomputable instance productAlgebra : Algebra (Ultraproduct u F) (Ultraproduct u A) :=
  (prodMap u (fun i => algebraMap (F i) (A i))).toAlgebra' (by
    intro c x
    obtain ⟨r, rfl⟩ := prodMk_surj u F c
    obtain ⟨a, rfl⟩ := prodMk_surj u A x
    rw [prodMap_mk, ← map_mul, ← map_mul]
    exact congrArg (prodMk u A) (funext (fun i => Algebra.commutes (r i) (a i))))

lemma prod_algebraMap (x : ∀ i, F i) :
    algebraMap (Ultraproduct u F) (Ultraproduct u A) (prodMk u F x) =
      prodMk u A (fun i => algebraMap (F i) (A i) (x i)) :=
  prodMap_mk u _ _

variable [∀ i, Algebra (F i) (B i)]

noncomputable def prodAlgEquiv (e : ∀ i, A i ≃ₐ[F i] B i) :
    Ultraproduct u A ≃ₐ[Ultraproduct u F] Ultraproduct u B := by
  let f : Ultraproduct u A →ₐ[Ultraproduct u F] Ultraproduct u B :=
    { toRingHom := prodMap u (fun i => (e i).toRingHom)
      commutes' := fun r => by
        obtain ⟨c, rfl⟩ := prodMk_surj u F r
        rw [prod_algebraMap, prod_algebraMap]
        change prodMap u _ (prodMk u A _) = _
        rw [prodMap_mk]
        exact congrArg (prodMk u B) (funext (fun i => (e i).commutes (c i))) }
  apply AlgEquiv.ofBijective f
  constructor
  · intro a b h
    obtain ⟨x, rfl⟩ := prodMk_surj u A a
    obtain ⟨y, rfl⟩ := prodMk_surj u A b
    change prodMap u _ (prodMk u A x) = prodMap u _ (prodMk u A y) at h
    rw [prodMap_mk, prodMap_mk, prodMk_eq] at h
    exact (prodMk_eq u A).2 (h.mono (fun i hi => (e i).injective hi))
  · intro b
    obtain ⟨y, rfl⟩ := prodMk_surj u B b
    refine ⟨prodMk u A (fun i => (e i).symm (y i)), ?_⟩
    change prodMap u _ (prodMk u A _) = _
    rw [prodMap_mk]
    exact congrArg (prodMk u B) (funext (fun i => (e i).apply_symm_apply (y i)))

end Ultraproduct

section Matrices

variable {I : Type} (u : Ultrafilter I) (F : I → Type) [∀ i, Field (F i)] (d : ℕ)

def collectMatrix : (∀ i, Matrix (Fin d) (Fin d) (F i)) →+* Matrix (Fin d) (Fin d) (Ultraproduct u F) where
  toFun a := Matrix.of (fun r c => prodMk u F (fun i => a i r c))
  map_one' := by
    ext r c
    by_cases h : r = c
    · subst c
      simp only [Matrix.of_apply, Pi.one_apply, Matrix.one_apply_eq]
      exact (prodMk u F).map_one
    · simp only [Matrix.of_apply, Pi.one_apply, Matrix.one_apply_ne h]
      exact (prodMk u F).map_zero
  map_zero' := by
    ext r c
    exact (prodMk u F).map_zero
  map_add' a b := by
    ext r c
    exact (prodMk u F).map_add _ _
  map_mul' a b := by
    ext r c
    change prodMk u F (fun i => (a i * b i) r c) =
      ∑ j, prodMk u F (fun i => a i r j) * prodMk u F (fun i => b i j c)
    simp only [Matrix.mul_apply, ← map_mul, ← map_sum]
    congr 1
    funext i
    simp only [Finset.sum_apply, Pi.mul_apply]

lemma collect_eq {a b : ∀ i, Matrix (Fin d) (Fin d) (F i)} :
    collectMatrix u F d a = collectMatrix u F d b ↔ ∀ᶠ i in (u : Filter I), a i = b i := by
  constructor
  · intro h
    have hrc (r c : Fin d) : ∀ᶠ i in (u : Filter I), a i r c = b i r c :=
      (prodMk_eq u F).1 (congrArg (fun m => m r c) h)
    have hrc' := Filter.eventually_all.2 (fun r => Filter.eventually_all.2 (hrc r))
    exact hrc'.mono (fun _ h => Matrix.ext h)
  · intro h
    ext r c
    exact (prodMk_eq u F).2 (h.mono (fun _ hi => congrArg (fun m => m r c) hi))

lemma collect_surj : Function.Surjective (collectMatrix u F d) := by
  intro a
  choose f hf using fun r c => prodMk_surj u F (a r c)
  refine ⟨fun i => Matrix.of (fun r c => f r c i), ?_⟩
  ext r c
  exact hf r c

lemma collect_scalar (x : ∀ i, F i) :
    collectMatrix u F d (fun i => algebraMap (F i) (Matrix (Fin d) (Fin d) (F i)) (x i)) =
      algebraMap (Ultraproduct u F) (Matrix (Fin d) (Fin d) (Ultraproduct u F)) (prodMk u F x) := by
  ext r c
  by_cases h : r = c
  · subst c
    simp [collectMatrix, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  · simp [collectMatrix, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_ne h]
    exact (prodMk u F).map_zero

end Matrices
section Relations

variable {q : FiniteQuiver} {A : Type*} [Ring A]

abbrev ExactWord (q : FiniteQuiver) (N : ℕ) := {w : Word q // w.2.length = N}

instance (q : FiniteQuiver) (N : ℕ) : Finite (ExactWord q N) := by
  let embed (w : ExactWord q N) : ShortWord q (N + 1) := ⟨w.val, by simp [w.property]⟩
  apply Finite.of_injective embed
  intro a b h
  apply Subtype.ext
  exact congrArg (fun w : ShortWord q (N + 1) => w.val) h

/-- Discard the terms that vanish at the fixed path length or above it. -/
def cutRel (N : ℕ) (r : Word q →₀ ℤ) : Word q →₀ ℤ :=
  r.filter (fun w => w.2.length < N)

lemma evRel_cut {g : Symbols q → A} {N : ℕ}
    (hN : ∀ w : Word q, w.2.length = N → evPath g w = 0) (r : Word q →₀ ℤ) :
    evRel g (cutRel N r) = evRel g r := by
  simp only [evRel, cutRel, Finsupp.support_filter, Finsupp.sum, Finset.sum_filter, Finsupp.filter_apply]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs with hw
  · rfl
  · rw [ev_long hN w (Nat.le_of_not_gt hw), zsmul_zero]

lemma cut_coeff (s : Relations q) (hs : signedPaths q s) {N : ℕ} {r : Word q →₀ ℤ}
    (hr : r ∈ s) (w : Word q) :
    cutRel N r w = 0 ∨ cutRel N r w = 1 ∨ cutRel N r w = -1 := by
  by_cases e : w.2.length < N
  · simp only [cutRel, Finsupp.filter_apply, if_pos e]
    by_cases hn : r w = 0
    · exact Or.inl hn
    · exact Or.inr (hs r hr w (Finsupp.mem_support_iff.mpr hn)).2.2
  · simp [cutRel, e]

def CutRelations (s : Relations q) (N : ℕ) := {r : Word q →₀ ℤ // r ∈ cutRel N '' s}

lemma finite_cut (s : Relations q) (hs : signedPaths q s) (N : ℕ) : Finite (CutRelations s N) := by
  let encode (r : CutRelations s N) (w : ShortWord q N) : Fin 3 :=
    if r.val w.val = 0 then 0 else if r.val w.val = 1 then 1 else 2
  apply Finite.of_injective encode
  intro a b e
  apply Subtype.ext
  ext w
  obtain ⟨a', ha', ea⟩ := a.property
  obtain ⟨b', hb', eb⟩ := b.property
  change a.val w = b.val w
  by_cases hw : w.2.length < N
  · have hcode := congrFun e ⟨w, hw⟩
    change (if a.val w = 0 then (0 : Fin 3) else if a.val w = 1 then 1 else 2) =
      (if b.val w = 0 then 0 else if b.val w = 1 then 1 else 2) at hcode
    rw [← ea, ← eb] at hcode ⊢
    rcases cut_coeff s hs (N := N) ha' w with h | h | h <;>
      rcases cut_coeff s hs (N := N) hb' w with h' | h' | h' <;> simp [h, h'] at hcode ⊢
  · rw [← ea, ← eb]
    simp [cutRel, hw]

end Relations

section Evaluation

variable {I : Type} {q : FiniteQuiver} {A : I → Type} [∀ i, Ring (A i)]
variable {B : Type} [Ring B] (u : Ultrafilter I)

lemma basic_map {D : Type*} [Ring D] (f : B →+* D) {g : Symbols q → B} (h : basic g) :
    basic (fun j => f (g j)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_sum, h.1, map_one]
  · intro v w
    rw [← map_mul, h.2.1]
    split_ifs <;> simp
  · intro a
    rw [← map_mul, ← map_mul, h.2.2]

lemma basic_pi {g : Symbols q → ∀ i, A i} (h : ∀ i, basic (fun j => g j i)) : basic g := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    simpa only [Finset.sum_apply, Pi.one_apply] using (h i).1
  · intro v w
    funext i
    by_cases e : v = w <;> simpa [e] using (h i).2.1 v w
  · intro a
    funext i
    exact (h i).2.2 a

lemma basic_eventually (f : (∀ i, A i) →+* B)
    (he : ∀ x y, f x = f y → ∀ᶠ i in (u : Filter I), x i = y i)
    {g : Symbols q → ∀ i, A i} (h : basic (fun j => f (g j))) :
    ∀ᶠ i in (u : Filter I), basic (fun j => g j i) := by
  have hsum : ∀ᶠ i in (u : Filter I), (∑ v, g (Sum.inl v) i) = 1 := by
    simpa only [Finset.sum_apply, Pi.one_apply] using he (∑ v, g (Sum.inl v)) 1 (by
      rw [map_sum, map_one]; exact h.1)
  have hvis (v w : Fin q.vertices) : ∀ᶠ i in (u : Filter I),
      g (Sum.inl v) i * g (Sum.inl w) i = if v = w then g (Sum.inl v) i else 0 := by
    have hvw := he (g (Sum.inl v) * g (Sum.inl w)) (if v = w then g (Sum.inl v) else 0) (by
      rw [map_mul]
      by_cases e : v = w <;> simpa [e] using h.2.1 v w)
    by_cases e : v = w <;> simpa [e] using hvw
  have hArr (a : Fin q.arrows) : ∀ᶠ i in (u : Filter I),
      g (Sum.inl (q.source a)) i * g (Sum.inr a) i * g (Sum.inl (q.target a)) i = g (Sum.inr a) i := by
    exact he (g (Sum.inl (q.source a)) * g (Sum.inr a) * g (Sum.inl (q.target a)))
      (g (Sum.inr a)) (by rw [map_mul, map_mul]; exact h.2.2 a)
  filter_upwards [hsum, Filter.eventually_all.2 (fun v => Filter.eventually_all.2 (hvis v)),
    Filter.eventually_all.2 hArr] with i h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

lemma evPath_pi (g : Symbols q → ∀ i, A i) (w : Word q) (i : I) :
    evPath g w i = evPath (fun j => g j i) w :=
  evPath_map (Pi.evalRingHom A i).toMonoidHom g w

lemma evRel_pi (g : Symbols q → ∀ i, A i) (r : Word q →₀ ℤ) (i : I) :
    evRel g r i = evRel (fun j => g j i) r :=
  evRel_map (Pi.evalRingHom A i) g r

end Evaluation

section PartialMap

variable {I : Type} (u : Ultrafilter I) {A B : I → Type} [∀ i, Ring (A i)] [∀ i, Ring (B i)]

noncomputable def partialProdMap {p : I → Prop} (hp : ∀ᶠ i in (u : Filter I), p i)
    (f : ∀ i, p i → A i →+* B i) : Ultraproduct u A →+* Ultraproduct u B := by
  classical
  let act (x : ∀ i, A i) (i : I) : B i := if h : p i then f i h (x i) else 0
  let map : (∀ i, A i) →+* Ultraproduct u B :=
    { toFun := fun x => prodMk u B (act x)
      map_one' := by
        rw [← map_one (prodMk u B)]
        apply (prodMk_eq u B).2
        filter_upwards [hp] with i hi
        simp [act, hi]
      map_zero' := by
        rw [← map_zero (prodMk u B)]
        apply (prodMk_eq u B).2
        filter_upwards [hp] with i hi
        simp [act, hi]
      map_add' := fun x y => by
        rw [← map_add]
        apply (prodMk_eq u B).2
        filter_upwards [hp] with i hi
        simp [act, hi]
      map_mul' := fun x y => by
        rw [← map_mul]
        apply (prodMk_eq u B).2
        filter_upwards [hp] with i hi
        simp [act, hi] }
  exact (eventualCon u A).lift map (by
    intro x y h
    apply (prodMk_eq u B).2
    exact h.mono (fun i hi => by simp only [act, hi]))

lemma partialProdMap_mk {p : I → Prop} (hp : ∀ᶠ i in (u : Filter I), p i)
    (f : ∀ i, p i → A i →+* B i) (x : ∀ i, A i) (y : ∀ i, B i)
    (he : ∀ᶠ i in (u : Filter I), ∀ h : p i, f i h (x i) = y i) :
    partialProdMap u hp f (prodMk u A x) = prodMk u B y := by
  classical
  change prodMk u B (fun i => if h : p i then f i h (x i) else 0) = prodMk u B y
  apply (prodMk_eq u B).2
  filter_upwards [hp, he] with i hi hh
  simpa only [dif_pos hi] using hh hi

end PartialMap
section PresentedProduct

variable {I : Type} (u : Ultrafilter I) (F : I → Type) [∀ i, Field (F i)]
variable (q : FiniteQuiver) (s : Relations q)

abbrev BoundFamily (i : I) := BoundAlgebra q s (F i)

def familyGens (j : Symbols q) : (i : I) → BoundFamily F q s i :=
  fun i => gens (K := F i) q s j

noncomputable def canonical : BoundAlgebra q s (Ultraproduct u F) →ₐ[Ultraproduct u F] Ultraproduct u (BoundFamily F q s) := by
  let G := familyGens F q s
  let projection := prodMk u (BoundFamily F q s)
  apply presentedHom q s (fun j => projection (G j))
  · have hb : basic G := basic_pi (g := G) (fun i => gens_basic (K := F i) q s)
    exact basic_map (B := (i : I) → BoundFamily F q s i) (D := Ultraproduct u (BoundFamily F q s)) projection hb
  · intro r hr
    have hmap := evRel_map (A := (i : I) → BoundFamily F q s i)
      (B := Ultraproduct u (BoundFamily F q s)) projection G r
    rw [← hmap, ← map_zero projection]
    apply congrArg projection
    funext i
    exact (evRel_pi G r i).trans (gens_rel q s r hr)

lemma canonical_gens (j : Symbols q) :
    canonical u F q s (gens q s j) = prodMk u (BoundFamily F q s) (familyGens F q s j) := by
  unfold canonical
  exact presentedHom_gens (K := Ultraproduct u F) q s _ _ _ j

lemma canonical_path (w : Word q) :
    canonical u F q s (evPath (gens q s) w) =
      prodMk u (BoundFamily F q s) (fun i => evPath (gens (K := F i) q s) w) := by
  rw [evPath_map]
  simp only [canonical_gens]
  rw [← evPath_map (prodMk u (BoundFamily F q s))]
  exact congrArg (prodMk u (BoundFamily F q s)) (funext (evPath_pi (familyGens F q s) w))

lemma length_eventually {N : ℕ}
    (hn : ∀ w : Word q, w.2.length = N → evPath (gens (K := Ultraproduct u F) q s) w = 0) :
    ∀ᶠ i in (u : Filter I), ∀ w : Word q, w.2.length = N → evPath (gens (K := F i) q s) w = 0 := by
  have h : ∀ᶠ i in (u : Filter I), ∀ w : ExactWord q N, evPath (gens (K := F i) q s) w.val = 0 := by
    apply Filter.eventually_all.2
    intro w
    apply (prodMk_eq u (BoundFamily F q s) (y := 0)).1
    rw [map_zero, ← canonical_path, hn w.val w.property, map_zero]
  exact h.mono (fun _ hi w hw => hi ⟨w, hw⟩)

lemma exists_coeff {K : Type} [Field K] {N : ℕ} [Fintype (ShortWord q N)]
    (hz : ∀ w : Word q, w.2.length = N → evPath (gens (K := K) q s) w = 0)
    (x : BoundAlgebra q s K) :
    ∃ c : ShortWord q N → K, (∑ w, c w • evPath (gens (K := K) q s) w.val) = x := by
  let v : ShortWord q N → BoundAlgebra q s K := fun w => evPath (gens q s) w.val
  have h := LinearMap.range_eq_top.mp ((Fintype.range_linearCombination K v).trans (span_words q s hz)) x
  simpa only [Fintype.linearCombination_apply] using h

/-- Use the same finite spanning words at almost every index and in the ultraproduct. -/
lemma canonical_surj {N : ℕ}
    (hn : ∀ w : Word q, w.2.length = N → evPath (gens (K := Ultraproduct u F) q s) w = 0) :
    Function.Surjective (canonical u F q s) := by
  classical
  letI := Fintype.ofFinite (ShortWord q N)
  intro y
  obtain ⟨x, rfl⟩ := prodMk_surj u (BoundFamily F q s) y
  let Ok (i : I) := ∀ w : Word q, w.2.length = N → evPath (gens (K := F i) q s) w = 0
  let c (i : I) : ShortWord q N → F i :=
    if h : Ok i then (exists_coeff q s h (x i)).choose else 0
  refine ⟨∑ w : ShortWord q N, prodMk u F (fun i => c i w) • evPath (gens q s) w.val, ?_⟩
  simp only [map_sum, map_smul, canonical_path]
  simp only [Algebra.smul_def, prod_algebraMap, ← map_mul, ← map_sum]
  apply (prodMk_eq u (BoundFamily F q s)).2
  filter_upwards [length_eventually u F q s hn] with i hi
  simp only [Finset.sum_apply, Pi.mul_apply, ← Algebra.smul_def, c, dif_pos (show Ok i from hi)]
  exact (exists_coeff q s hi (x i)).choose_spec

abbrev MatrixFamily (d : ℕ) (i : I) := Matrix (Fin d) (Fin d) (F i)

def collected (d : ℕ) : Ultraproduct u (MatrixFamily F d) →+* Matrix (Fin d) (Fin d) (Ultraproduct u F) :=
  (eventualCon u (MatrixFamily F d)).lift (collectMatrix u F d) (fun _ _ h => (collect_eq u F d).2 h)

lemma collected_mk (d : ℕ) (x : ∀ i, MatrixFamily F d i) :
    collected u F d (prodMk u (MatrixFamily F d) x) = collectMatrix u F d x :=
  RingCon.lift_mk' _ _

/-- Lift the generator matrices of the regular representation to almost every index. -/
lemma canonical_inj {N : ℕ} (hs : signedPaths q s)
    (hn : ∀ w : Word q, w.2.length = N → evPath (gens (K := Ultraproduct u F) q s) w = 0) :
    Function.Injective (canonical u F q s) := by
  classical
  let K := Ultraproduct u F
  let B := BoundAlgebra q s K
  let d := Module.finrank K B
  let E := Matrix (Fin d) (Fin d) K
  letI : Fintype (ShortWord q N) := Fintype.ofFinite _
  let coeff : (ShortWord q N → K) →ₗ[K] B := Fintype.linearCombination K (fun w => evPath (gens q s) w.val)
  letI : Module.Finite K B := Module.Finite.of_surjective coeff (by
    intro b
    simpa only [Fintype.linearCombination_apply, coeff] using exists_coeff q s hn b)
  let ρ : B →ₐ[K] E := (LinearMap.toMatrixAlgEquiv (Module.finBasis K B)).toAlgHom.comp (Algebra.lmul K B)
  have hρ : Function.Injective ρ := by
    intro x y h
    have he := (LinearMap.toMatrixAlgEquiv (Module.finBasis K B)).injective h
    have hh := LinearMap.congr_fun he 1
    change x * 1 = y * 1 at hh
    simpa only [mul_one] using hh
  choose g hg using fun j : Symbols q => collect_surj u F d (ρ (gens q s j))
  have hb : ∀ᶠ i in (u : Filter I), basic (fun j => g j i) := by
    apply basic_eventually u (collectMatrix u F d) (fun _ _ => (collect_eq u F d).1)
    simp only [hg]
    exact basic_map ρ.toRingHom (gens_basic (K := K) q s)
  have hw : ∀ᶠ i in (u : Filter I), ∀ w : Word q, w.2.length = N → evPath (fun j => g j i) w = 0 := by
    have h : ∀ᶠ i in (u : Filter I), ∀ w : ExactWord q N, evPath (fun j => g j i) w.val = 0 := by
      apply Filter.eventually_all.2
      intro w
      have he : collectMatrix u F d (evPath g w.val) = collectMatrix u F d 0 := by
        rw [map_zero, evPath_map]
        simp only [hg]
        rw [← evPath_map ρ, hn w.val w.property, map_zero]
      exact ((collect_eq u F d).1 he).mono (fun i hi => (evPath_pi g w.val i).symm.trans hi)
    exact h.mono (fun _ hi w hw => hi ⟨w, hw⟩)
  letI : Finite (CutRelations s N) := finite_cut s hs N
  have hc : ∀ᶠ i in (u : Filter I), ∀ r : CutRelations s N, evRel (fun j => g j i) r.val = 0 := by
    apply Filter.eventually_all.2
    intro r
    obtain ⟨r', hr', er'⟩ := r.property
    have hz : evRel (gens (K := K) q s) r.val = 0 := by
      rw [← er', evRel_cut hn]
      exact gens_rel q s r' hr'
    have he : collectMatrix u F d (evRel g r.val) = collectMatrix u F d 0 := by
      rw [map_zero, evRel_map]
      simp only [hg]
      rw [← evRel_map ρ, hz, map_zero]
    exact ((collect_eq u F d).1 he).mono (fun i hi => (evRel_pi g r.val i).symm.trans hi)
  let Ok (i : I) := basic (fun j => g j i) ∧ ∀ r ∈ s, evRel (fun j => g j i) r = 0
  have hp : ∀ᶠ i in (u : Filter I), Ok i := by
    filter_upwards [hb, hw, hc] with i hbi hwi hci
    refine ⟨hbi, fun r hr => ?_⟩
    rw [← evRel_cut hwi]
    exact hci ⟨cutRel N r, ⟨r, hr, rfl⟩⟩
  let f (i : I) (hi : Ok i) : BoundFamily F q s i →ₐ[F i] MatrixFamily F d i :=
    presentedHom q s (fun j => g j i) hi.1 hi.2
  let φ : Ultraproduct u (BoundFamily F q s) →ₐ[K] E :=
    { toRingHom := (collected u F d).comp (partialProdMap u hp (fun i hi => (f i hi).toRingHom))
      commutes' := fun x => by
        obtain ⟨a, rfl⟩ := prodMk_surj u F x
        rw [prod_algebraMap]
        change collected u F d (partialProdMap u hp _ (prodMk u (BoundFamily F q s) _)) = _
        rw [partialProdMap_mk u hp _ _ (fun i => algebraMap (F i) (MatrixFamily F d i) (a i))]
        · rw [collected_mk]
          exact collect_scalar u F d a
        · exact Eventually.of_forall (fun i hi => (f i hi).commutes (a i)) }
  have hcomp : φ.comp (canonical u F q s) = ρ := by
    apply hom_ext q s
    intro j
    change φ (canonical u F q s (gens q s j)) = _
    rw [canonical_gens]
    change collected u F d (partialProdMap u hp _ (prodMk u (BoundFamily F q s) _)) = _
    rw [partialProdMap_mk u hp _ _ (g j)]
    · rw [collected_mk]
      exact hg j
    · exact Eventually.of_forall (fun i hi => presentedHom_gens q s _ hi.1 hi.2 j)
  intro x y eq
  apply hρ
  rw [← hcomp]
  exact congrArg φ eq

noncomputable def presentedEquiv (hs : signedPaths q s) (hn : nilpotentArrows q s (Ultraproduct u F)) :
    BoundAlgebra q s (Ultraproduct u F) ≃ₐ[Ultraproduct u F] Ultraproduct u (BoundFamily F q s) :=
  AlgEquiv.ofBijective (canonical u F q s) (by
    obtain ⟨N, _, hz⟩ := all_length q s hn
    exact ⟨canonical_inj u F q s hs hz, canonical_surj u F q s hz⟩)

end PresentedProduct

noncomputable def primeAt (i : ℕ) : ℕ := (Nat.exists_infinite_primes (i + 1)).choose

lemma lt_primeAt (i : ℕ) : i < primeAt i := (Nat.exists_infinite_primes (i + 1)).choose_spec.1

instance primeAt_prime (i : ℕ) : Fact (Nat.Prime (primeAt i)) :=
  ⟨(Nat.exists_infinite_primes (i + 1)).choose_spec.2⟩

abbrev PrimeField (i : ℕ) := ZMod (primeAt i)

noncomputable def primeLimit : Ultrafilter ℕ := Ultrafilter.of atTop

lemma characteristic_zero : CharP (Ultraproduct primeLimit PrimeField) 0 := by
  refine ⟨fun n => ?_⟩
  rw [zero_dvd_iff, ← map_natCast (prodMk primeLimit PrimeField), ← map_zero (prodMk primeLimit PrimeField), prodMk_eq]
  constructor
  · intro h
    by_contra hn
    have hbig := (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le (atTop : Filter ℕ))
    obtain ⟨i, hi, hz⟩ := (hbig.and h).exists
    have hdvd := (ZMod.natCast_eq_zero_iff n (primeAt i)).1 hz
    exact (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)) (hi.trans_lt (lt_primeAt i))
  · rintro rfl
    exact Eventually.of_forall (fun i => (Nat.cast_zero : ((0 : ℕ) : PrimeField i) = 0))

end Mo371085

open Mo371085

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371085.main) := by
  intro h
  obtain ⟨q, s, t, hs, ht, h⟩ := h {0} (by simp)
  let K := Mo371085.Ultraproduct primeLimit PrimeField
  letI : CharP K 0 := characteristic_zero
  obtain ⟨hn₁, hn₂, he⟩ := h K
  have ep (i : ℕ) : Nonempty (BoundAlgebra q s (PrimeField i) ≃ₐ[PrimeField i] BoundAlgebra q t (PrimeField i)) := by
    apply (h (PrimeField i)).2.2.mpr
    rw [ringChar.eq (PrimeField i) (primeAt i)]
    simpa only [Finset.mem_singleton] using ((Nat.zero_le i).trans_lt (lt_primeAt i)).ne'
  have e : BoundAlgebra q s K ≃ₐ[K] BoundAlgebra q t K :=
    (presentedEquiv primeLimit PrimeField q s hs hn₁).trans
      ((prodAlgEquiv primeLimit PrimeField (fun i => (ep i).some)).trans
        (presentedEquiv primeLimit PrimeField q t ht hn₂).symm)
  exact he.mp ⟨e⟩ (by simp [ringChar.eq K 0])
