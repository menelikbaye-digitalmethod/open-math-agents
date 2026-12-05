import OMAStatements.S_mo_417741
import Mathlib

private def eqv (F : Type) [Field F] :
    (Multiplicative (ZMod 2) →* GL (Fin 1) F) ≃ {a : F // a ^ 2 = 1} where
  toFun φ := ⟨(φ (.ofAdd 1) : Matrix (Fin 1) (Fin 1) F) 0 0, by
    have h := congrArg (fun u : GL (Fin 1) F => (u : Matrix (Fin 1) (Fin 1) F) 0 0)
      (show φ (.ofAdd 1) * φ (.ofAdd 1) = 1 by rw [← map_mul, ← ofAdd_add]; exact map_one φ)
    simpa [sq, Matrix.mul_apply] using h⟩
  invFun a :=
    let u : GL (Fin 1) F := ⟨Matrix.diagonal fun _ => a.1, Matrix.diagonal fun _ => a.1,
      by rw [Matrix.diagonal_mul_diagonal, ← sq, a.2, Matrix.diagonal_one],
      by rw [Matrix.diagonal_mul_diagonal, ← sq, a.2, Matrix.diagonal_one]⟩
    have hu : u * u = 1 := Units.ext <| by
      change Matrix.diagonal _ * Matrix.diagonal _ = 1
      rw [Matrix.diagonal_mul_diagonal, ← sq, a.2, Matrix.diagonal_one]
    have h2 : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide
    { toFun x := if x.toAdd = 0 then 1 else u
      map_one' := rfl
      map_mul' x y := by
        simp only [toAdd_mul]
        by_cases hx : x.toAdd = 0 <;> by_cases hy : y.toAdd = 0
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy, h2 _ _ hx hy, hu] }
  left_inv φ := MonoidHom.ext fun x => by
    have h1 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    by_cases hx : x.toAdd = 0
    · simp [show x = 1 from Multiplicative.toAdd.injective hx]
    · simp only [MonoidHom.coe_mk, OneHom.coe_mk,
        show x = .ofAdd 1 from Multiplicative.toAdd.injective (h1 _ hx)]
      exact Units.ext (Matrix.ext fun i j => by fin_cases i; fin_cases j; rfl)
  right_inv a := Subtype.ext (by simp)

private lemma card_hom (F : Type) [Field F] :
    Nat.card (Multiplicative (ZMod 2) →* GL (Fin 1) F) = ({1, -1} : Set F).ncard := by
  rw [Nat.card_congr (eqv F), ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp [sq_eq_one_iff])

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417741.main) := by
  intro h
  obtain ⟨P, hP⟩ := h (Multiplicative (ZMod 2)) 1 one_pos
  have hodd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : P.eval (p : ℚ) = 2 := by
    have : Fact p.Prime := ⟨hp⟩
    have e := hP p 1 one_pos
    have hne : (1 : GaloisField p 1) ≠ -1 := fun h1 => hp2 <|
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp <|
        (CharP.cast_eq_zero_iff (GaloisField p 1) p 2).mp (by push_cast; linear_combination h1)
    rw [pow_one, card_hom, Set.ncard_pair hne] at e
    exact_mod_cast e.symm
  have hroot : P - Polynomial.C 2 = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine ((Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).image
      Nat.cast_injective.injOn).mono ?_
    rintro _ ⟨p, ⟨hp, hp2⟩, rfl⟩
    simp [Polynomial.IsRoot, hodd p hp hp2]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have e := hP 2 1 one_pos
  have hm : (-1 : GaloisField 2 1) = 1 := by
    have h2 : ((2 : ℕ) : GaloisField 2 1) = 0 := CharP.cast_eq_zero _ 2
    push_cast at h2; linear_combination -h2
  rw [pow_one, card_hom, hm, Set.pair_eq_singleton, Set.ncard_singleton,
    sub_eq_zero.mp hroot, Polynomial.eval_C] at e
  norm_num at e
