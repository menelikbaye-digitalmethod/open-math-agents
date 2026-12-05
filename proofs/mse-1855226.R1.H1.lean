import OMAReductions.R_mse_1855226_R1
import Mathlib

open OMA.S_mse_1855226
open Term (add mul)

private abbrev x₀ : Term := .var 0
private abbrev x₁ : Term := .var 1
private abbrev x₂ : Term := .var 2

private noncomputable def semiringBasis : Finset (Term × Term) := by
  classical
  exact {(add (add x₀ x₁) x₂, add x₀ (add x₁ x₂)),
    (add x₀ x₁, add x₁ x₀),
    (add Term.zero x₀, x₀),
    (mul (mul x₀ x₁) x₂, mul x₀ (mul x₁ x₂)),
    (mul x₀ x₁, mul x₁ x₀),
    (mul Term.one x₀, x₀),
    (mul Term.zero x₀, Term.zero),
    (mul x₀ (add x₁ x₂), add (mul x₀ x₁) (mul x₀ x₂))}

private theorem natAlg_satisfies_basis (e : Term × Term) (he : e ∈ semiringBasis) :
    Satisfies natAlg e := by
  classical
  simp only [semiringBasis, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro env <;>
    simp only [eval, natAlg]
  · exact add_assoc _ _ _
  · exact add_comm _ _
  · exact zero_add _
  · exact mul_assoc _ _ _
  · exact mul_comm _ _
  · exact one_mul _
  · exact zero_mul _
  · exact mul_add _ _ _

private def assignment {α : Type} (a b c : α) : ℕ → α
  | 0 => a
  | 1 => b
  | _ => c

private abbrev commSemiringOfBasis {α : Type} (A : Alg α)
    (hA : ∀ e ∈ semiringBasis, Satisfies A e) : CommSemiring α := by
  classical
  have holds (e : Term × Term) (he : e ∈ semiringBasis) (a b c : α) :=
    hA e he (assignment a b c)
  have addAssoc (a b c : α) : A.add (A.add a b) c = A.add a (A.add b c) :=
    holds (add (add x₀ x₁) x₂, add x₀ (add x₁ x₂)) (by simp [semiringBasis]) a b c
  have addComm (a b : α) : A.add a b = A.add b a :=
    holds (add x₀ x₁, add x₁ x₀) (by simp [semiringBasis]) a b a
  have zeroAdd (a : α) : A.add A.zero a = a :=
    holds (add Term.zero x₀, x₀) (by simp [semiringBasis]) a a a
  have mulAssoc (a b c : α) : A.mul (A.mul a b) c = A.mul a (A.mul b c) :=
    holds (mul (mul x₀ x₁) x₂, mul x₀ (mul x₁ x₂)) (by simp [semiringBasis]) a b c
  have mulComm (a b : α) : A.mul a b = A.mul b a :=
    holds (mul x₀ x₁, mul x₁ x₀) (by simp [semiringBasis]) a b a
  have oneMul (a : α) : A.mul A.one a = a :=
    holds (mul Term.one x₀, x₀) (by simp [semiringBasis]) a a a
  have zeroMul (a : α) : A.mul A.zero a = A.zero :=
    holds (mul Term.zero x₀, Term.zero) (by simp [semiringBasis]) a a a
  have leftDistrib (a b c : α) : A.mul a (A.add b c) = A.add (A.mul a b) (A.mul a c) :=
    holds (mul x₀ (add x₁ x₂), add (mul x₀ x₁) (mul x₀ x₂)) (by simp [semiringBasis]) a b c
  exact
    { zero := A.zero
      one := A.one
      add := A.add
      mul := A.mul
      add_assoc := addAssoc
      add_comm := addComm
      zero_add := zeroAdd
      add_zero := fun a => (addComm a A.zero).trans (zeroAdd a)
      nsmul := @nsmulRec α ⟨A.zero⟩ ⟨A.add⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      mul_assoc := mulAssoc
      mul_comm := mulComm
      one_mul := oneMul
      mul_one := fun a => (mulComm a A.one).trans (oneMul a)
      zero_mul := zeroMul
      mul_zero := fun a => (mulComm a A.zero).trans (zeroMul a)
      left_distrib := leftDistrib
      right_distrib := fun a b c => calc
        A.mul (A.add a b) c = A.mul c (A.add a b) := mulComm _ _
        _ = A.add (A.mul c a) (A.mul c b) := leftDistrib _ _ _
        _ = A.add (A.mul a c) (A.mul b c) := congrArg₂ A.add (mulComm _ _) (mulComm _ _) }

private def algebraOfSemiring {α : Type} [CommSemiring α] (gcd lcm : α → α → α) : Alg α where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  gcd := gcd
  lcm := lcm

private def Represents (t : Term) (p : MvPolynomial ℕ ℕ) : Prop :=
  ∀ (α : Type) [CommSemiring α] (gcd lcm : α → α → α) (env : ℕ → α),
    eval (algebraOfSemiring gcd lcm) env t = MvPolynomial.eval₂Hom (Nat.castRingHom α) env p

-- The natural-number grid in the integers determines a multivariate polynomial.
private theorem polynomial_eq_of_nat_evals {p q : MvPolynomial ℕ ℕ}
    (h : ∀ env : ℕ → ℕ, MvPolynomial.eval env p = MvPolynomial.eval env q) : p = q := by
  let cast := Nat.castRingHom ℤ
  have injectiveCast : Function.Injective cast := Nat.cast_injective
  apply MvPolynomial.map_injective cast injectiveCast
  apply MvPolynomial.funext_set (fun _ => Set.range cast)
    (fun _ => Set.infinite_range_of_injective injectiveCast)
  intro env henv
  choose v hv using fun n => henv n (Set.mem_univ n)
  have henv' : env = cast ∘ v := funext fun n => (hv n).symm
  rw [henv']
  simpa only [MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp] using congrArg cast (h v)

theorem OMA.solution : OMA.R_mse_1855226_R1.H1 := by
  refine ⟨semiringBasis, natAlg_satisfies_basis, ?_⟩
  intro α A hA e hred hnat
  -- The semiring term predicate gives a polynomial for each side of the identity.
  have hpolys : (∃ p, Represents e.1 p) ∧ (∃ q, Represents e.2 q) := by
    refine hred (fun t => ∃ p, Represents t p) ?_ ?_ ?_ ?_ ?_
    · intro n
      refine ⟨MvPolynomial.X n, ?_⟩
      intro β _ gcd lcm env
      simp only [eval, MvPolynomial.eval₂Hom_X']
    · refine ⟨0, ?_⟩
      intro β _ gcd lcm env
      simp only [eval, algebraOfSemiring, map_zero]
    · refine ⟨1, ?_⟩
      intro β _ gcd lcm env
      simp only [eval, algebraOfSemiring, map_one]
    · rintro s t ⟨p, hp⟩ ⟨q, hq⟩
      refine ⟨p + q, ?_⟩
      intro β _ gcd lcm env
      simp only [eval, hp β gcd lcm env, hq β gcd lcm env, map_add]
      rfl
    · rintro s t ⟨p, hp⟩ ⟨q, hq⟩
      refine ⟨p * q, ?_⟩
      intro β _ gcd lcm env
      simp only [eval, hp β gcd lcm env, hq β gcd lcm env, map_mul]
      rfl
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hpolys
  have hpq : p = q := by
    apply polynomial_eq_of_nat_evals
    intro env
    simpa only [MvPolynomial.eval, Nat.castRingHom_nat] using
      (hp ℕ Nat.gcd Nat.lcm env).symm.trans ((hnat env).trans (hq ℕ Nat.gcd Nat.lcm env))
  subst q
  let : CommSemiring α := commSemiringOfBasis A hA
  intro env
  exact (hp α A.gcd A.lcm env).trans (hq α A.gcd A.lcm env).symm
