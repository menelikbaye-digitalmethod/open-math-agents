import OMAStatements.S_mo_286280
import Mathlib

open OMA.S_mo_286280
namespace TensorProof
variable {k n r : ℕ}
private abbrev Match (r n : ℕ) := {s : Finset (Edge r n) // Perfect s}
private noncomputable def proj (s : Match r n) (j : Fin r) : s.val ≃ Fin n := by
  classical
  apply Equiv.ofBijective (fun x => x.val j)
  constructor
  · intro x y h
    obtain ⟨a, _, u⟩ := s.property j (y.val j)
    exact Subtype.ext ((u _ ⟨x.property,h⟩).trans (u _ ⟨y.property,rfl⟩).symm)
  · intro v
    obtain ⟨a, ha, _⟩ := s.property j v
    exact ⟨⟨a,ha.1⟩,ha.2⟩
private noncomputable def encode (s : Match (k+1) n) (j : Fin k) := (proj s 0).symm.trans (proj s j.succ)
private lemma row_encode (s : Match (k+1) n) (i : Fin n) :
    row (encode s) i = ((proj s 0).symm i).val := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · exact ((proj s 0).apply_symm_apply i).symm
  · rfl
private noncomputable def decode (p : Fin k → Equiv.Perm (Fin n)) : Match (k+1) n := by
  classical
  refine ⟨Finset.univ.image (row p), ?_⟩
  intro j
  refine Fin.cases ?_ (fun l => ?_) j
  · intro v
    refine ⟨row p v, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩, ?_⟩
    rintro x ⟨hx,hv⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    change i = v at hv
    rw [hv]
  · intro v
    refine ⟨row p ((p l).symm v), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (p l).apply_symm_apply _⟩, ?_⟩
    rintro x ⟨hx,hv⟩
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact congrArg (row p) ((p l).eq_symm_apply.mpr hv)
private noncomputable def anch : Match (k+1) n ≃ (Fin k → Equiv.Perm (Fin n)) where
  toFun := encode
  invFun := decode
  left_inv s := by
    classical
    apply Subtype.ext
    ext x
    change x ∈ Finset.univ.image (row (encode s)) ↔ _
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,rfl⟩
      rw [row_encode]
      exact Subtype.property _
    · intro hx
      let a : s.val := ⟨x,hx⟩
      exact ⟨proj s 0 a, (row_encode _ _).trans (congrArg Subtype.val ((proj s 0).symm_apply_apply a))⟩
  right_inv p := by
    funext j
    ext i
    let s := decode p
    let a : s.val := ⟨row p i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have h : (proj s 0).symm i = a := (proj s 0).symm_apply_eq.mpr rfl
    simp only [encode, Equiv.trans_apply]
    rw [h]
    rfl
private lemma formula (R : Type*) [CommSemiring R] (k n : ℕ) (A : Edge (k+1) n → R) :
    permanent A = ∑ p : Fin k → Equiv.Perm (Fin n), ∏ i, A (row p i) := by
  classical
  unfold permanent
  rw [← anch.sum_comp (fun p => ∏ i, A (row p i))]
  apply Finset.sum_congr rfl
  intro s _
  change _ = ∏ i, A (row (encode s) i)
  simp only [row_encode]
  rw [← Finset.prod_coe_sort, Equiv.prod_comp (proj s 0).symm (fun a => A a.val)]
private def rel (q : Equiv.Perm (Fin r)) (p : Fin r → Equiv.Perm (Fin n)) : Equiv.Perm (Edge r n) :=
  ((q.symm.arrowCongr (Equiv.refl _))).trans (Equiv.piCongrRight p)
private lemma relPerfect (q : Equiv.Perm (Fin r)) (p : Fin r → Equiv.Perm (Fin n)) (s : Finset (Edge r n)) :
    Perfect s ↔ Perfect ((rel q p).finsetCongr s) := by
  classical
  let e := rel q p
  have h (x : Edge r n) (j) : e x j = p j (x (q j)) := rfl
  change Perfect s ↔ Perfect (s.map e.toEmbedding)
  constructor
  · intro hs j v
    obtain ⟨a,ha,u⟩ := hs (q j) ((p j).symm v)
    refine ⟨e a, ⟨Finset.mem_map.mpr ⟨a,ha.1,rfl⟩, (h a j).trans ((p j).eq_symm_apply.mp ha.2)⟩, ?_⟩
    rintro y ⟨hy,hv⟩
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    exact congrArg e (u _ ⟨hb,(p j).eq_symm_apply.mpr hv⟩)
  · intro hs j v
    let l := q.symm j
    have hl : q l = j := q.apply_symm_apply _
    obtain ⟨y,⟨hy,hv⟩,u⟩ := hs l (p l v)
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hy
    refine ⟨a,⟨ha,?_⟩,?_⟩
    · rw [← hl]
      exact (p l).injective hv
    · rintro b ⟨hb,hb'⟩
      apply e.injective
      apply u
      exact ⟨Finset.mem_map.mpr ⟨b,hb,rfl⟩, by rw [h,hl,hb']⟩
private lemma graphCard (M : Edge k n → Fin n) : (graph M).card = n^k := by
  have inj : Function.Injective (fun x : Edge k n => (Fin.cons (M x) x : Edge (k+1) n)) := by
    intro x y h
    funext j
    exact congrFun h j.succ
  simp [graph,Finset.card_image_of_injective _ inj,Edge]
end TensorProof
open TensorProof

theorem OMA.solution : type_of% @OMA.S_mo_286280.main := by
  classical
  refine ⟨formula, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ r n A q p
    let e := rel q p
    let t := Equiv.subtypeEquiv e.finsetCongr (relPerfect q p)
    unfold permanent
    rw [← t.sum_comp (fun s => ∏ x ∈ s.val, A x)]
    apply Finset.sum_congr rfl
    intro s _
    change _ = ∏ x ∈ s.val.map e.toEmbedding, A x
    rw [Finset.prod_map]
    rfl
  · intro R _ n B
    rw [formula R 1]
    exact (Equiv.funUnique (Fin 1) (Equiv.Perm (Fin n))).sum_comp (fun p => ∏ i, B i (p i))
  · intro k n M
    constructor
    · intro h j x
      suffices inj : Function.Injective (fun v => M (Function.update x j v)) from ⟨inj,Finite.surjective_of_injective inj⟩
      intro a b hab
      have he := h j _ _ (fun l hl => by simp [Function.update_of_ne hl]) hab
      simpa using congrFun he j
    · intro h j x y ho hm
      have hy : Function.update x j (y j) = y := Function.update_eq_iff.mpr ⟨rfl,ho⟩
      have hj : x j = y j := (h j x).1 (by simpa only [Function.update_eq_self,hy] using hm)
      funext l
      by_cases hl : l = j
      · simpa [hl] using hj
      · exact ho l hl
  · intro R _ k n A c
    constructor
    · simp [latinPermanent,Finset.prod_mul_distrib,graphCard,Finset.mul_sum]
    · simp [formula,Finset.prod_mul_distrib,Finset.mul_sum]
  · intro k n M _
    refine ⟨graphCard M,?_⟩
    intro hk hn h
    have c := Fintype.card_congr (proj ⟨graph M,h⟩ 0)
    simp only [Fintype.card_coe,Fintype.card_fin] at c
    rw [graphCard] at c
    have lt : n ^ 1 < n ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
    simp [c] at lt
