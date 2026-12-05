import OMAStatements.S_oeis_a204573
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Barker's base-six square-truncation conjecture

Source: https://oeis.org/A204573, Colin Barker, September 20, 2014.
Jianing Song’s November 2026 formulas in A204519 identify the square roots
of the outputs. We verify the three Pell orbits from the defining predicate,
including completeness and their ordering, then square their second coordinates.

Scan integers x in increasing order beginning with 0. When floor(x²/6) is a
square, output that square. Distinct x can yield the same output. This gives
the OEIS multiplicities and its one-based offset, with three initial zeros.
The value assigned at index zero pads the ordinary generating function.
-/

namespace A204573
open PowerSeries

open OMA.S_oeis_a204573

private def advance (p : ℕ × ℕ) : ℕ × ℕ :=
  (5*p.1+12*p.2, 2*p.1+5*p.2)

private def point : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | 1 => (2,0)
  | 2 => (3,1)
  | n+3 => advance (point n)

private def good (x y : ℕ) : Prop := 6*y^2 ≤ x^2 ∧ x^2 ≤ 6*y^2+5
private instance (x y : ℕ) : Decidable (good x y) := inferInstanceAs (Decidable (6*y^2 ≤ x^2 ∧ x^2 ≤ 6*y^2+5))

private theorem valid (n : ℕ) : good (point n).1 (point n).2 := by
  match n with
  | 0 | 1 | 2 => decide
  | n+3 =>
    rcases valid n with ⟨lo,hi⟩
    simp only [point, advance, good]
    constructor <;> nlinarith only [lo,hi]

private theorem ordered (n : ℕ) :
    (point n).1 < (point (n+1)).1 ∧ (point n).2 ≤ (point (n+1)).2 := by
  match n with
  | 0 | 1 | 2 => decide
  | n+3 =>
    obtain ⟨hx,hy⟩ := ordered n
    change (advance (point n)).1 < (advance (point (n+1))).1 ∧
      (advance (point n)).2 ≤ (advance (point (n+1))).2
    simp only [advance]
    constructor <;> omega

private theorem small : ∀ x : Fin 12, ∀ y : Fin 5, good x y →
    x.val = 0 ∨ ∃ i : Fin 6, point i.val = (x.val,y.val) := by decide

private theorem exhaust (x y : ℕ) (hg : good x y) :
    x=0 ∨ ∃ i, point i = (x,y) := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    rcases hg with ⟨lo,hi⟩
    by_cases hy : y < 5
    · have hx : x < 12 := by
        by_contra! hx
        nlinarith only [Nat.mul_self_le_mul_self (show y ≤ 4 by omega),
          Nat.mul_self_le_mul_self hx, hi]
      rcases small ⟨x,hx⟩ ⟨y,hy⟩ ⟨lo,hi⟩ with h | ⟨i,he⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,he⟩
    · have h₁ : 12*y ≤ 5*x := by
        apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
        nlinarith only [lo,Nat.zero_le (y^2)]
      have h₂ : 2*x ≤ 5*y := by
        apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
        nlinarith only [Nat.mul_self_le_mul_self (show 5 ≤ y by omega), hi]
      have h₃ : 4*x < 12*y := by
        by_contra! h
        nlinarith [Nat.mul_self_le_mul_self h, Nat.mul_self_le_mul_self (show 5 ≤ y by omega)]
      let u := 5*x-12*y
      let v := 5*y-2*x
      have hu : u+12*y = 5*x := Nat.sub_add_cancel h₁
      have hv : v+2*x = 5*y := Nat.sub_add_cancel h₂
      let u := 5*x-12*y
      let v := 5*y-2*x
      have hu : u+12*y = 5*x := by dsimp [u]; omega
      have hv : v+2*x = 5*y := by dsimp [v]; omega
      have inv : advance (u,v) = (x,y) := by
        simp only [advance, Prod.mk.injEq]
        omega
      have guv : good u v := by
        have h : good (advance (u,v)).1 (advance (u,v)).2 := by rw [inv]; exact ⟨lo,hi⟩
        obtain ⟨h₁,h₂⟩ := h
        simp only [advance] at h₁ h₂
        constructor <;> nlinarith only [h₁,h₂]
      rcases ih u (by omega) v guv with hz | ⟨i,he⟩
      · have hv₀ : v = 0 := by
          obtain ⟨h,_⟩ := guv
          rw [hz] at h
          nlinarith
        simp [advance,hz,hv₀] at inv
        omega
      · right
        exact ⟨i+3, by rw [point,he,inv]⟩

private def roots : ℕ → ℕ
  | 0 => 0
  | n+1 => (point n).1

private theorem roots_increasing : StrictMono roots := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => decide
  | succ n => exact (ordered n).1

private theorem roots_range : Set.range roots = {x | IsSquare (x^2/6)} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | zero => exact ⟨0,rfl⟩
    | succ i =>
      obtain ⟨lo,hi⟩ := valid i
      refine ⟨(point i).2,?_⟩
      change (point i).1^2/6=(point i).2*(point i).2
      rw [← pow_two]
      omega
  · rintro ⟨y,hy⟩
    rw [← pow_two] at hy
    have lo : 6*y^2 ≤ x^2 := by omega
    have hi : x^2 ≤ 6*y^2+5 := by omega
    rcases exhaust x y ⟨lo,hi⟩ with hz | ⟨i,he⟩
    · exact ⟨0,by simp [roots,hz]⟩
    · exact ⟨i+1,by simp [roots,he]⟩

private theorem indexed : Nat.nth (fun x => IsSquare (x^2/6)) = roots := by
  have hinf : {x : ℕ | IsSquare (x^2/6)}.Infinite :=
    roots_range ▸ Set.infinite_range_of_injective roots_increasing.injective
  apply (Nat.nth_strictMono hinf).range_inj roots_increasing |>.mp
  exact (Nat.range_nth_of_infinite hinf).trans roots_range.symm

private theorem a_eq (k : ℕ) : a (k+2) = (point k).2^2 := by
  simp only [a,Nat.succ_ne_zero,↓reduceIte,indexed]
  change (point k).1^2/6 = (point k).2^2
  obtain ⟨lo,hi⟩ := valid k
  omega

/-- Barker’s recurrence holds for every index strictly greater than ten. -/
theorem recurrence (n : ℕ) (hn : 10 < n) :
    (a n : ℤ) = 99*a (n-3)-99*a (n-6)+a (n-9) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 11 k]
  rw [show k+11-3=k+8 by omega,show k+11-6=k+5 by omega,show k+11-9=k+2 by omega]
  rw [show k+11=k+9+2 by omega,show k+8=k+6+2 by omega,show k+5=k+3+2 by omega]
  simp only [a_eq]
  change (((advance (advance (advance (point k)))).2^2:ℕ):ℤ) =
    99*((((advance (advance (point k))).2^2:ℕ):ℤ)) -
    99*((((advance (point k)).2^2:ℕ):ℤ)) + (((point k).2^2:ℕ):ℤ)
  simp only [advance,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- The empirical ordinary generating function with its denominator cleared. -/
theorem generating_function :
    (1-99*X^3+99*X^6-X^9)*PowerSeries.mk (fun n => (a n : ℤ)) =
      (X^4*(X^6+16*X^5+4*X^4+22*X^3+16*X^2+4*X+1) : PowerSeries ℤ) := by
  let F : PowerSeries ℤ := PowerSeries.mk fun n => (a n : ℤ)
  let P : PowerSeries ℤ := X^10 + C 16*X^9 + C 4*X^8 + C 22*X^7 + C 16*X^6 + C 4*X^5 + X^4
  have h : F-C 99*(X^3*F)+C 99*(X^6*F)-X^9*F=P := by
    ext n
    by_cases hn : n ≤ 10
    · interval_cases n <;> simp only [map_sub,map_add,coeff_C_mul,coeff_X_pow_mul',
        P,coeff_X_pow,F,coeff_mk] <;> norm_num [a,indexed,roots,point,advance]
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 11 ≤ n by omega)
    rw [Nat.add_comm] at hk; subst n
    have shift (i j : ℕ) (he : k+11=j+i) : coeff (k+11) (X^i*F) = coeff j F :=
      he ▸ coeff_X_pow_mul F i j
    simp only [map_sub,map_add,coeff_C_mul,shift 3 (k+8) rfl,shift 6 (k+5) rfl,
      shift 9 (k+2) rfl,F,coeff_mk,P,coeff_X_pow]
    simp (disch := omega) only [if_neg,add_zero,mul_zero]
    have hr := recurrence (k+11) (by omega)
    rw [show k+11-3=k+8 by omega,show k+11-6=k+5 by omega,show k+11-9=k+2 by omega] at hr
    linarith
  change (1-99*X^3+99*X^6-X^9)*F=_
  simp only [P,map_ofNat] at h
  linear_combination h

end A204573

theorem OMA.solution : type_of% @OMA.S_oeis_a204573.main :=
  ⟨A204573.recurrence,A204573.generating_function⟩
