import OMAStatements.S_mo_413347
import Mathlib

/-!
Proof of mo-413347. Let `C` be the class of noncommutative rings `R` with a surjective ring map
`ψ : R → B` onto a commutative ring whose kernel squares to zero. Such `R` has property P: if `a`
is not a unit, neither is `ψ a` (units lift modulo a square-zero ideal), so `ψ a` lies in a
maximal ideal `p` of `B`, and the kernel of `R → B/p` is a proper completely prime two-sided ideal
containing `a`. The class is closed under `R ↦ R[X]` (use `Polynomial.map ψ`), and it contains
the upper triangular `2 × 2` matrices over `ℚ` (with `ψ` the diagonal).
-/

open OMA.S_mo_413347

universe u

namespace OMA.P_mo_413347

theorem isUnit_lift {R B : Type*} [Ring R] [CommRing B] (ψ : R →+* B)
    (hs : Function.Surjective ψ) (hn : ∀ n m : R, ψ n = 0 → ψ m = 0 → n * m = 0)
    (a : R) (ha : IsUnit (ψ a)) : IsUnit a := by
  obtain ⟨c, hc⟩ := ha.exists_right_inv
  obtain ⟨b, rfl⟩ := hs c
  have h1 : ψ (a * b - 1) = 0 := by rw [map_sub, map_mul, hc, map_one, sub_self]
  have h2 : ψ (b * a - 1) = 0 := by rw [map_sub, map_mul, mul_comm, hc, map_one, sub_self]
  set n := a * b - 1
  set m := b * a - 1
  have hr : a * (b * (1 - n)) = 1 := by
    have : a * b = 1 + n := by simp [n]
    rw [← mul_assoc, this, add_mul, one_mul, mul_sub, mul_one, hn n n h1 h1]; abel
  have hl : ((1 - m) * b) * a = 1 := by
    have : b * a = 1 + m := by simp [m]
    rw [mul_assoc, this, sub_mul, one_mul, mul_add, mul_one, hn m m h2 h2]; abel
  have heq : (1 - m) * b = b * (1 - n) := by
    calc (1 - m) * b = ((1 - m) * b) * (a * (b * (1 - n))) := by rw [hr, mul_one]
      _ = (((1 - m) * b) * a) * (b * (1 - n)) := by simp only [mul_assoc]
      _ = b * (1 - n) := by rw [hl, one_mul]
  exact ⟨⟨a, b * (1 - n), hr, by rw [← heq]; exact hl⟩, rfl⟩

theorem propP {R B : Type u} [Ring R] [CommRing B] (ψ : R →+* B)
    (hs : Function.Surjective ψ) (hn : ∀ n m : R, ψ n = 0 → ψ m = 0 → n * m = 0) :
    PropertyP R := by
  intro a ha
  have hψ : ¬ IsUnit (ψ a) := fun h => ha (isUnit_lift ψ hs hn a h)
  have hspan : Ideal.span {ψ a} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact hψ
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hspan
  let f : R →+* B ⧸ p := (Ideal.Quotient.mk p).comp ψ
  refine ⟨TwoSidedIdeal.ker f, ?_, ?_, ?_⟩
  · rw [TwoSidedIdeal.mem_ker]
    simp only [f, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span rfl)
  · rw [TwoSidedIdeal.mem_ker]
    simp only [f, map_one]
    exact one_ne_zero
  · intro x y hxy
    rw [TwoSidedIdeal.mem_ker] at hxy
    have h' : ψ x * ψ y ∈ p := by
      rw [← map_mul, ← Ideal.Quotient.eq_zero_iff_mem]; exact hxy
    rcases hp.isPrime.mem_or_mem h' with h | h
    · left; rw [TwoSidedIdeal.mem_ker]; exact Ideal.Quotient.eq_zero_iff_mem.2 h
    · right; rw [TwoSidedIdeal.mem_ker]; exact Ideal.Quotient.eq_zero_iff_mem.2 h

/-- The class of rings in the proof. -/
def Good (R : Type u) [Ring R] : Prop :=
  (∃ x y : R, x * y ≠ y * x) ∧ ∃ (B : Type u) (_ : CommRing B) (ψ : R →+* B),
    Function.Surjective ψ ∧ ∀ n m : R, ψ n = 0 → ψ m = 0 → n * m = 0

theorem good_poly (R : Type u) [Ring R] (h : Good R) : Good (Polynomial R) := by
  obtain ⟨⟨x, y, hxy⟩, B, _, ψ, hs, hn⟩ := h
  refine ⟨⟨Polynomial.C x, Polynomial.C y, ?_⟩, Polynomial B, inferInstance,
    Polynomial.mapRingHom ψ, Polynomial.map_surjective ψ hs, ?_⟩
  · rw [← Polynomial.C_mul, ← Polynomial.C_mul]
    exact fun e => hxy (Polynomial.C_injective e)
  · intro p q hp hq
    ext k
    rw [Polynomial.coeff_mul, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro ij _
    apply hn
    · have := congrArg (fun r => Polynomial.coeff r ij.1) hp
      simpa [Polynomial.coeff_map] using this
    · have := congrArg (fun r => Polynomial.coeff r ij.2) hq
      simpa [Polynomial.coeff_map] using this

abbrev K : Type u := ULift.{u} ℚ

/-- Upper triangular `2 × 2` matrices. -/
def T : Subring (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 1 0 = 0}
  mul_mem' := by
    intro M N hM hN
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]; simp
  one_mem' := by simp
  add_mem' := by intro M N hM hN; simp only [Set.mem_ofPred_eq] at *; simp [hM, hN]
  zero_mem' := by simp
  neg_mem' := by intro M hM; simp only [Set.mem_ofPred_eq] at *; simp [hM]

def diagHom : T →+* K × K where
  toFun M := ((M : Matrix (Fin 2) (Fin 2) K) 0 0, (M : Matrix (Fin 2) (Fin 2) K) 1 1)
  map_one' := by simp
  map_mul' := by
    intro M N
    have hM : (M : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := M.2
    have hN : (N : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := N.2
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]
  map_zero' := by simp
  map_add' := by intro M N; simp

theorem diagHom_apply (M : T) :
    diagHom M = ((M : Matrix (Fin 2) (Fin 2) K) 0 0, (M : Matrix (Fin 2) (Fin 2) K) 1 1) := rfl

theorem mem_T (M : Matrix (Fin 2) (Fin 2) K) (h : M 1 0 = 0) : M ∈ T := h

theorem good_T : Good T := by
  refine ⟨?_, K × K, inferInstance, diagHom, ?_, ?_⟩
  · refine ⟨⟨!![1, 0; 0, 0], mem_T _ (by simp)⟩, ⟨!![0, 1; 0, 0], mem_T _ (by simp)⟩, ?_⟩
    intro h
    have := congrArg (fun M : T => (M : Matrix (Fin 2) (Fin 2) K) 0 1) h
    simp at this
  · rintro ⟨a, c⟩
    exact ⟨⟨!![a, 0; 0, c], mem_T _ (by simp)⟩, by rw [diagHom_apply]; simp⟩
  · intro n m hn hm
    have hn' := congrArg Prod.fst hn
    have hn'' := congrArg Prod.snd hn
    have hm' := congrArg Prod.fst hm
    have hm'' := congrArg Prod.snd hm
    simp only [diagHom_apply, Prod.fst_zero, Prod.snd_zero] at hn' hn'' hm' hm''
    have h1 : (n : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := n.2
    have h2 : (m : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := m.2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hn', hn'', hm', hm'', h1, h2]

end OMA.P_mo_413347

open OMA.P_mo_413347 in
theorem OMA.solution : type_of% @OMA.S_mo_413347.main := by
  refine ⟨{R | Good R}, ⟨RingCat.of T, good_T⟩, ?_⟩
  intro R hR
  obtain ⟨hnc, B, _, ψ, hs, hn⟩ := hR
  exact ⟨hnc, propP ψ hs hn, good_poly R ⟨hnc, B, inferInstance, ψ, hs, hn⟩⟩
