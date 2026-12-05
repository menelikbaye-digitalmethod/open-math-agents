import OMAStatements.S_mo_186358
import Mathlib

open OMA.S_mo_186358
open scoped Pointwise

private theorem fil_le {B : Type*} [CommRing B] {J : Ideal B}
    (δ : DividedPowers J) (n : ℕ) : pdFiltration δ (n+1) ≤ J := by
  apply Ideal.span_le.mpr
  rintro z ⟨k,x,m,hx,hm,hw,rfl⟩
  have hk : k ≠ 0 := by rintro rfl; simp at hw
  exact Ideal.prod_mem J (Finset.mem_univ ⟨0,Nat.pos_of_ne_zero hk⟩)
    (δ.dpow_mem (Nat.ne_of_gt (hm _)) (hx _))

private theorem pow_le_fil {B : Type*} [CommRing B] {J : Ideal B}
    (δ : DividedPowers J) (r : ℕ) : J ^ r ≤ pdFiltration δ r := by
  rw [show J ^ r = Ideal.span ((J : Set B) ^ r) from Submodule.pow_eq_span_pow_set J r]
  apply Ideal.span_le.mpr
  intro z hz
  obtain ⟨x,hx⟩ := Set.mem_pow.mp hz
  apply Ideal.subset_span
  refine ⟨r,fun i => x i,fun _ => 1,fun i => (x i).property,fun _ => Nat.zero_lt_one,by simp,?_⟩
  rw [← hx, List.prod_ofFn]
  exact Finset.prod_congr rfl (fun i _ => (δ.dpow_one (x i).property).symm)

 theorem OMA.solution : type_of% @OMA.S_mo_186358.main := by
  intro A B _ _ I J f δ e he hf n
  let r := n + 1
  let F := pdFiltration δ r
  have hA : I ^ r ≤ I := Ideal.pow_le_self (by omega)
  have hB : F ≤ J := fil_le δ n
  have hpow : J ^ r ≤ F := pow_le_fil δ r
  have hmap : Ideal.map f (I ^ r) ≤ F := by
    rw [Ideal.map_pow]
    exact (pow_le_pow_left' hf r).trans hpow
  let a := Ideal.Quotient.factor hA
  let b := Ideal.Quotient.factor hB
  let g := Ideal.Quotient.lift (I ^ r) ((Ideal.Quotient.mk F).comp f)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hmap (Ideal.mem_map_of_mem f hx)))
  have comm : b.comp g = e.toRingHom.comp a := by
    apply RingHom.ext
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (DFunLike.congr_fun he y).symm
  have comm_apply (y : A ⧸ I ^ r) : b (g y) = e (a y) := DFunLike.congr_fun comm y
  have hnilB : ∀ z : B ⧸ F, b z = 0 → z ^ r = 0 := by
    intro z hz
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hpow (Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp hz) r)
  have hnilA : ∀ z : A ⧸ I ^ r, a z = 0 → z ^ r = 0 := by
    intro z hz
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp hz) r
  refine ⟨g,rfl,?_,?_⟩
  · intro z
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (e.symm (b z))
    let w := Ideal.Quotient.mk (I ^ r) y
    have hh : b (z - g w) = 0 := by
      rw [map_sub, sub_eq_zero, comm_apply]
      change b z = e (Ideal.Quotient.mk I y)
      rw [hy,e.apply_symm_apply]
    use (Polynomial.X - Polynomial.C w)^r
    constructor
    · exact (Polynomial.monic_X_sub_C w).pow r
    · rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      exact hnilB _ hh
  · intro K _ _
    have factorA (q : (A ⧸ I ^ r) →+* K) : ∃ l : (A ⧸ I) →+* K, l.comp a = q := by
      let l := Ideal.Quotient.lift I (q.comp (Ideal.Quotient.mk (I ^ r))) (by
        intro x hx
        have hz := hnilA (Ideal.Quotient.mk (I ^ r) x) (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
        have h := congrArg q hz
        rw [map_pow,map_zero] at h
        exact IsNilpotent.eq_zero ⟨r,h⟩)
      refine ⟨l,?_⟩
      apply RingHom.ext
      intro x
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    have factorB (q : (B ⧸ F) →+* K) : ∃ l : (B ⧸ J) →+* K, l.comp b = q := by
      let l := Ideal.Quotient.lift J (q.comp (Ideal.Quotient.mk F)) (by
        intro x hx
        have hz := hnilB (Ideal.Quotient.mk F x) (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
        have h := congrArg q hz
        rw [map_pow,map_zero] at h
        exact IsNilpotent.eq_zero ⟨r,h⟩)
      refine ⟨l,?_⟩
      apply RingHom.ext
      intro x
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl
    constructor
    · intro q₁ q₂ hq
      obtain ⟨l₁,rfl⟩ := factorB q₁
      obtain ⟨l₂,rfl⟩ := factorB q₂
      congr 1
      apply RingHom.ext
      intro z
      obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (e.symm z)
      have hh := DFunLike.congr_fun hq (Ideal.Quotient.mk (I ^ r) y)
      change l₁ (b (g _)) = l₂ (b (g _)) at hh
      rw [comm_apply] at hh
      change l₁ (e (Ideal.Quotient.mk I y)) = l₂ (e (Ideal.Quotient.mk I y)) at hh
      rwa [hy,e.apply_symm_apply] at hh
    · intro q
      obtain ⟨l,rfl⟩ := factorA q
      refine ⟨(l.comp e.symm.toRingHom).comp b, ?_⟩
      apply RingHom.ext
      intro z
      change l (e.symm (b (g z))) = l (a z)
      rw [comm_apply,e.symm_apply_apply]
