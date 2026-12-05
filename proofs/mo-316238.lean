import OMAStatements.S_mo_316238
import Mathlib
open CategoryTheory OMA.S_mo_316238
universe u
private theorem single {U : Z.{u}} (h : UniverseClosed U) {a : Z} (ha : a ∈ U) : ({a} : Z) ∈ U := by
  simpa using h.doubleton ha ha
private theorem pairU {U : Z.{u}} (h : UniverseClosed U) {a b : Z} (ha : a ∈ U) (hb : b ∈ U) : a.pair b ∈ U := by
  exact h.doubleton (single h ha) (h.doubleton ha hb)
private theorem ranges {U : Z.{u}} (h : UniverseClosed U) {I : Type u} (e : I ↪ Z) (he : ZFSet.range e ∈ U) (f : I → Z) (hf : ∀ i, f i ∈ U) : ZFSet.range f ∈ U := by
  have hh := h.unions e (fun i => ({f i} : Z)) he (fun i => single h (hf i))
  convert hh using 1
  ext z
  simp [ZFSet.mem_range, eq_comm]
private theorem point {I : Type u} {f : I → Z.{u}} {U : Z} (h : UniverseClosed U) (hf : ZFSet.range f ∈ U) (i : I) : f i ∈ U := h.trans (ZFSet.mem_range.mpr ⟨i,rfl⟩) hf
private theorem graphU {U : Z.{u}} (h : UniverseClosed U) {I : Type u} (e : I ↪ Z) (he : ZFSet.range e ∈ U) (f : I → Z) (hf : ∀ i, f i ∈ U) : graph e f ∈ U := ranges h e he _ (fun i => pairU h (point h he i) (hf i))
private theorem graphInj {I : Type u} (e : I ↪ Z.{u}) {f g : I → Z} (h : graph e f = graph e g) (i : I) : f i = g i := by
  have hm : (e i).pair (f i) ∈ graph e f := ZFSet.mem_range.mpr ⟨i,rfl⟩
  rw [h] at hm
  obtain ⟨j,hj⟩ := ZFSet.mem_range.mp hm
  have hh : e j = e i ∧ g j = f i := by simpa using hj
  cases e.injective hh.1
  exact hh.2.symm
private theorem aux {D : Type*} [Category D] {A B A' B' : D} {a : A ⟶ B} {b : A' ⟶ B'} (p : A = A') (q : B' = B) (h : (⟨A,B,a⟩ : Σ X Y : D, X ⟶ Y) = ⟨A',B',b⟩) : a = eqToHom p ≫ b ≫ eqToHom q := by
  subst A'
  subst B'
  simpa using h
private theorem subsetU {U a b : Z.{u}} (h : UniverseClosed U) (hab : a ⊆ b) (hb : b ∈ U) : a ∈ U := h.trans (ZFSet.mem_powerset.mpr hab) (h.power hb)
theorem OMA.solution : type_of% @OMA.S_mo_316238.main := by
  intro U h C D _ _ c d hc ha hd hm
  have arrU {X Y : D} (f : X ⟶ Y) : d.arr ⟨X,Y,f⟩ ∈ U := point h (hm X Y) f
  have obU (F : C ⥤ D) : objCode c d F ∈ U := pairU h (graphU h c.obj hc _ (fun _ => hd _)) (graphU h c.arr ha _ (fun _ => arrU _))
  refine ⟨?_,obU,?_⟩
  · intro F G he
    have hh := ZFSet.pair_injective he
    have ho (X : C) := d.obj.injective (graphInj c.obj hh.1 X)
    refine CategoryTheory.Functor.ext ho ?_
    intro X Y f
    exact aux _ _ (d.arr.injective (graphInj c.arr hh.2 ⟨X,Y,f⟩))
  · intro F G
    let e : (F ⟶ G) ↪ Z := ⟨fun t => graph c.obj (fun X => d.arr ⟨_,_,t.app X⟩), by
          intro s t he
          apply NatTrans.ext
          funext X
          simpa using d.arr.injective (graphInj c.obj he X)⟩
    refine ⟨?_,?_⟩
    · intro s t he
      exact e.injective (ZFSet.pair_injective (ZFSet.pair_injective he).2).2
    · let H (X : C) := ZFSet.range (fun f : F.obj X ⟶ G.obj X => (c.obj X).pair (d.arr ⟨_,_,f⟩))
      have hH (X : C) : H X ∈ U := by
        let k : (F.obj X ⟶ G.obj X) ↪ Z := ⟨fun f => d.arr ⟨_,_,f⟩, by intro a b hab; simpa using d.arr.injective hab⟩
        exact ranges h k (hm _ _) _ (fun f => pairU h (point h hc X) (arrU f))
      have he : ZFSet.range e ∈ U := by
        refine subsetU h (b := (ZFSet.iUnion H).powerset) ?_ (h.power (h.unions c.obj H hc hH))
        intro z hz
        obtain ⟨t,rfl⟩ := ZFSet.mem_range.mp hz
        apply ZFSet.mem_powerset.mpr
        intro v hv
        obtain ⟨X,rfl⟩ := ZFSet.mem_range.mp hv
        exact ZFSet.mem_iUnion.mpr ⟨X,ZFSet.mem_range.mpr ⟨t.app X,rfl⟩⟩
      exact ranges h e he _ (fun t => pairU h (obU F) (pairU h (obU G) (point h he t)))
