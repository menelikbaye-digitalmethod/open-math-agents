import OMAStatements.S_mo_267807
import Mathlib
open OMA.S_mo_267807
universe u
private def post {R B T U : Type u} [CommRing R] [CommRing B] [CommRing T] [CommRing U] [Algebra R B] [Algebra R T] [Algebra R U] (L : Law R B) (k : T →ₐ[R] U) : letI := L.grp T; letI := L.grp U; (B →ₐ[R] T) →+ (B →ₐ[R] U) := by
  letI := L.grp T
  letI := L.grp U
  exact AddMonoidHom.mk' (fun x => k.comp x) (L.natural k)
theorem OMA.solution : type_of% @OMA.S_mo_267807.main := by
  intro R B _ _ _ L
  constructor
  · intro f
    refine ⟨f.val (AlgHom.id R B), ?_, ?_⟩
    · intro T _ _ x
      simpa using f.natural x (AlgHom.id R B)
    · intro b h
      exact (h B (AlgHom.id R B)).symm
  constructor
  · letI := L.grp (TensorProduct R B B)
    letI := L.grp R
    letI := L.grp B
    let i : B →ₐ[R] TensorProduct R B B := Algebra.TensorProduct.includeLeft
    let j : B →ₐ[R] TensorProduct R B B := Algebra.TensorProduct.includeRight
    refine ⟨i+j, 0, -AlgHom.id R B, ?_⟩
    intro T _ _ x y
    letI := L.grp T
    constructor
    · rw [L.natural]
      simp [pair,i,j]
    constructor
    · exact (post L (Algebra.ofId R T)).map_zero
    · simpa [post] using (post L x).map_neg (AlgHom.id R B)
  · intro p n
    letI := L.grp B
    let a := (p^n) • (AlgHom.id R B)
    let z : B →ₐ[R] B := 0
    refine ⟨Ideal.span (Set.range (fun b : B => a b - z b)), ?_⟩
    intro T _ _ x
    letI := L.grp T
    have ha : x.comp a = (p^n) • x := by simpa [post,a] using (post L x).map_nsmul (p^n) (AlgHom.id R B)
    have hz : x.comp z = 0 := (post L x).map_zero
    rw [← ha, ← hz, Ideal.span_le]
    constructor
    · intro h
      ext b
      have hb := h (Set.mem_range_self b)
      change x (a b - z b) = 0 at hb
      simpa only [map_sub, sub_eq_zero, AlgHom.comp_apply] using hb
    · intro h t ht
      obtain ⟨b,rfl⟩ := ht
      change x (a b - z b) = 0
      simpa only [map_sub, sub_eq_zero, AlgHom.comp_apply] using DFunLike.congr_fun h b
