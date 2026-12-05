import OMAStatements.S_oeis_a341761
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots

/-! # Counting distinct nonempty contiguous subwords

A window is determined by its last position and a first position at most
that large. Its list of letters includes both ends. Renaming letters
injectively preserves the complexity, and a word with all letters
distinct attains the total number of windows.
-/

namespace Conjectures.Subword
open Finset
variable {n : ℕ} {α β : Type*}

abbrev Window (n : ℕ) := (last : Fin n) × Fin (last.val+1)

def subword (w : Fin n → α) (p : Window n) : List α :=
  w ⟨p.2.val,by have := p.1.isLt; have := p.2.isLt; omega⟩ ::
    List.ofFn (fun j : Fin (p.1.val-p.2.val) =>
      w ⟨p.2.val+j.val+1,by have := p.1.isLt; have := p.2.isLt; have := j.isLt; omega⟩)

noncomputable def complexity (w : Fin n → α) : ℕ := by
  classical
  exact (univ.image (subword w)).card

theorem complexity_rename (w : Fin n → α) (e : α ↪ β) :
    complexity (fun i => e (w i)) = complexity w := by
  classical
  have hr : subword (fun i => e (w i))=List.map e ∘ subword w := by
    funext p
    simp [subword,Function.comp_def,List.map_ofFn]
  unfold complexity
  rw [hr,← image_image,card_image_of_injective _ (List.map_injective_iff.mpr e.injective)]

private theorem window_injective (w : Fin n → α) (hw : Function.Injective w) :
    Function.Injective (subword w) := by
  rintro ⟨b,a⟩ ⟨d,c⟩ he
  have ha := congrArg List.head? he
  simp [subword] at ha
  have hac := congrArg Fin.val (hw ha)
  change a.val=c.val at hac
  have hl : (b.val-a.val)+1 = (d.val-c.val)+1 := by
    simpa [subword] using congrArg List.length he
  have hbd : b=d := Fin.ext (by have := a.isLt; have := c.isLt; omega)
  subst d
  have ha' : a=c := Fin.ext hac
  subst c
  rfl

theorem window_card (n : ℕ) : Fintype.card (Window n)=n*(n+1)/2 := by
  change Fintype.card (Sigma _) = _
  simp only [Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  have h (m : ℕ) : 2*(∑ i ∈ range m,(i+1))=m*(m+1) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,Nat.mul_add,ih];ring
  rw [← h n,Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem complexity_injective (w : Fin n → α) (hw : Function.Injective w) :
    complexity w=n*(n+1)/2 := by
  classical
  rw [complexity,card_image_of_injective _ (window_injective w hw),card_univ,window_card]

end Conjectures.Subword

/-! # The leading coefficient of Shiyao Guo's subword polynomial

Group words by their equality relation on the positions. For a fixed
relation with k classes, a word chooses an injection of those classes
into the alphabet. All such words have the same complexity, giving a
polynomial term in the falling factorial basis. Only the discrete
relation can contribute to degree n.
-/

namespace A341761
noncomputable section
open Finset Polynomial Conjectures.Subword
variable {n q : ℕ}

private noncomputable instance relations (n : ℕ) : Fintype (Setoid (Fin n)) := by
  classical
  let : Finite (Setoid (Fin n)) := Finite.of_injective
    (fun r : Setoid (Fin n) => r.r) fun _ _ h => Setoid.eq_iff_rel_eq.mpr h
  exact Fintype.ofFinite _

def total (n q : ℕ) : ℕ := ∑ w : Fin n → Fin q, complexity w

private abbrev label (r : Setoid (Fin n)) := @Quotient.mk'' _ r

private def fiberEquiv (r : Setoid (Fin n)) (q : ℕ) :
    {w : Fin n → Fin q // Setoid.ker w=r} ≃ (Quotient r ↪ Fin q) where
  toFun w := ⟨Quotient.lift w.val w.property.ge,
    (Setoid.lift_injective_iff_ker_eq_of_le w.property.ge).mpr w.property⟩
  invFun e := ⟨fun i => e (label r i), Setoid.ext fun _ _ => e.injective.eq_iff.trans Quotient.eq⟩
  left_inv _ := rfl
  right_inv e := by ext ⟨i⟩; rfl

def P (n : ℕ) : ℤ[X] :=
  ∑ r : Setoid (Fin n), C (complexity (label r) : ℤ) * descPochhammer ℤ (Nat.card (Quotient r))

theorem eval_P (n q : ℕ) : (P n).eval (q:ℤ) = total n q := by
  classical
  unfold P total
  push_cast
  rw [← (Equiv.sigmaFiberEquiv (Setoid.ker (α:=Fin n) (β:=Fin q))).sum_comp
    (fun w => (complexity w:ℤ)),Fintype.sum_sigma]
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro r _
  rw [← (fiberEquiv r q).symm.sum_comp]
  simp only [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial]
  have he (e : Quotient r ↪ Fin q) :
      complexity (((fiberEquiv r q).symm e).val) = complexity (label r) :=
    complexity_rename (label r) e
  simp only [Equiv.sigmaFiberEquiv_apply,he,sum_const,card_univ,nsmul_eq_mul]
  simp [Nat.card_eq_fintype_card,mul_comm]

theorem coefficient (n : ℕ) : (P n).coeff n = (n*(n+1)/2 : ℕ) := by
  classical
  unfold P
  rw [finsetSum_coeff,sum_eq_single (⊥ : Setoid (Fin n))]
  · rw [coeff_C_mul]
    have hb : Nat.card (Quotient (⊥ : Setoid (Fin n)))=n := by
      simpa using Nat.card_congr (Setoid.quotientBotEquiv (α:=Fin n))
    have hi : Function.Injective (label (⊥ : Setoid (Fin n))) :=
      fun _ _ h => Quotient.exact h
    have hc := (monic_descPochhammer ℤ n).coeff_natDegree
    rw [descPochhammer_natDegree] at hc
    rw [hb,hc,mul_one,complexity_injective _ hi]
  · intro r _ hr
    have hi : ¬ Function.Injective (label r) := by
      intro hi
      exact hr (by simpa using Setoid.ker_eq_bot_iff.mpr hi)
    have hs := Fintype.card_lt_of_surjective_not_injective (label r) Quotient.mk''_surjective hi
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt,mul_zero]
    simpa [Nat.card_eq_fintype_card,descPochhammer_natDegree] using hs
  · simp

theorem unique_polynomial (n : ℕ) (p : ℤ[X]) (hp : ∀ q : ℕ, p.eval (q:ℤ)=total n q) :
    p=P n := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℤ))).mono
  rintro _ ⟨q,rfl⟩
  exact (hp q).trans (eval_P n q).symm

/-- The polynomial for each row and its coefficient are determined by the
actual subword counts at every finite alphabet size, including zero. -/
theorem conjecture (n : ℕ) :
    (∃ p : ℤ[X], ∀ q : ℕ, p.eval (q:ℤ) = total n q) ∧
    ∀ p : ℤ[X], (∀ q : ℕ, p.eval (q:ℤ) = total n q) →
      p.coeff n = (n*(n+1)/2 : ℕ) := by
  refine ⟨⟨P n,eval_P n⟩,?_⟩
  intro p hp
  rw [unique_polynomial n p hp,coefficient]

end
end A341761

theorem OMA.solution : type_of% @OMA.S_oeis_a341761.main :=
  A341761.conjecture
