import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.Fermat

-- Proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1
-- uses note #255004
-- Credit: @xlh1551 (note #255004 certificates and supplier classification), assembled and verified by @7fff-zip
-- Module UnitaryFermatCore
/-! The unique odd prime which repeats to an odd exponent and is two modulo three
must divide the Fermat number selected by the two-adic valuation of v₂(n).
The balance and prime-source lemmas used here are due to @adammcarter. -/
namespace UnitaryFermatCore
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem table : ∀ q : Fin 2100, q.val%6=5 → 2^2048 % q.val = 1 →
    q.val=5 ∨ q.val=17 ∨ q.val=257 ∨ q.val=641 := by decide +kernel

end UnitaryFermatCore

-- Module OddFiveSeedBalance
namespace OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

end OddFiveSeeds

-- Module OddFiveSeedArithmetic
namespace OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)

end OddFiveSeeds

-- Module OddFiveDivisorCount

namespace OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

end OddFiveSeeds

-- Module OddFivePolynomialTransfer
namespace OddFiveSeeds
open Polynomial

end OddFiveSeeds

-- Module OddFiveOrderCongruences
namespace OddFiveSeeds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

end OddFiveSeeds

-- Module OddFiveDoublePrimitive
namespace OddFiveSeeds

end OddFiveSeeds

-- Module OddFiveWeightedBudget
namespace OddFiveSeeds

end OddFiveSeeds

-- Module OddFivePrimitiveDivisors

namespace OddFiveSeeds
open Polynomial

end OddFiveSeeds

-- Module EvenFiveGenericOrders

namespace EvenFiveOrders
open Polynomial OddFiveSeeds

end EvenFiveOrders

-- Module EvenFiveCompanion
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

end EvenFiveCompanion

-- Module EvenFiveFermatIndex
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

end EvenFiveCompanion

-- Module EvenFiveCoreCertificate
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- A descending chain of simple prime components which would supply 3. -/
inductive ThreeChain : ℕ → Prop where
  | endAt {p : ℕ} (res : p%3=2) : ThreeChain p
  | fromNext {p q : ℕ} (qp : q.Prime) (q2 : q≠2) (q5 : q≠5) (small : q< p)
      (edge : q∣p+1) (tail : ThreeChain q) : ThreeChain p

end EvenFiveCompanion

-- Module EvenFiveCoreFilters
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

end EvenFiveCompanion

-- Module EvenFiveCoreModNine
namespace EvenFiveCompanion
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

end EvenFiveCompanion

-- Module EvenFiveSourceBalance
namespace EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def simple (n : ℕ) := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5}:Finset ℕ))

end EvenFiveSource

-- Module FiveLeafProduct

/- The next three geometric-product bounds are by @adammcarter, reproduced
from the merged reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1. The
rectangle bound below combines the two exponent directions for kernel 5. -/
namespace FiveLeafProduct
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem fiber_bound {u : ℕ} (hu : 3 ≤ u) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
  obtain ⟨a, ha⟩ : ∃ a, a + 1 = 2 * u := ⟨2 * u - 1, by omega⟩
  have htb := tail_bound Q.card Q a rfl (by omega)
    (fun q hq => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      have h2k : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
        simpa using this
      have : 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ h2k
      omega)
    (fun q hq q' hq' hlt => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      obtain ⟨k', hk', he'⟩ := hQ q' hq'
      have hkk : k < k' := by
        by_contra hcon
        have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
      have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 1) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      rw [pow_succ] at this
      linarith)
  refine htb.trans ?_
  have haq : (a : ℚ) + 1 = 2 * (u : ℚ) := by exact_mod_cast ha
  have huq : (3 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
  have e : (a : ℚ) = 2 * (u : ℚ) - 1 := by linarith
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem zleaf_bound {z : ℕ} (hz : 4 ≤ z) (i : ℕ) (hi : 1 ≤ i) (L : Finset ℕ)
    (hL : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((z : ℚ) ^ i) / ((z : ℚ) ^ i - 3) := by
  choose! K J hKJ using hL
  have hzi : ∀ j, i ≤ j → 4 ≤ z ^ j := fun j hj => by
    calc 4 ≤ z := hz
      _ = z ^ 1 := (pow_one z).symm
      _ ≤ z ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := L.image J)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have hfib : ∀ j ∈ L.image J, ∏ q ∈ L.filter (fun q => J q = j),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((z : ℚ) ^ j) / ((z : ℚ) ^ j - 2) := by
    intro j hj
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
    have h3 : 3 ≤ z ^ (J q0) := by have := hzi _ (hKJ q0 hq0).2.1; omega
    have h := fiber_bound h3 (L.filter (fun q => J q = J q0)) (fun q hq => by
      obtain ⟨hqL, hJ⟩ := Finset.mem_filter.mp hq
      exact ⟨K q, (hKJ q hqL).1, by rw [← hJ]; exact (hKJ q hqL).2.2⟩)
    push_cast at h
    exact h
  refine (Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q hq => ?_) hfib).trans ?_
  · obtain ⟨hk, hj, he⟩ := hKJ q (Finset.mem_filter.mp hq).1
    have h1 : 2 ^ 1 ≤ 2 ^ K q := Nat.pow_le_pow_right (by norm_num) hk
    have h2 : 1 ≤ z ^ J q := Nat.one_le_pow _ _ (by omega)
    have h3 := Nat.mul_le_mul h1 h2
    exact B_nonneg (by omega)
  · have hg := geom_bound (z := z) (c := 2) (v := 1) (by omega) (L.image J).card (L.image J) i rfl
      (by have := hzi i le_rfl; omega)
      (fun j hj => by
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
        exact (hKJ q0 hq0).2.1)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hg
    norm_num at hg ⊢
    exact hg

def envelope (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)

/-- A uniform tail for the two-exponent, summed over J possible five-exponents. -/
theorem wide_tail {T J : ℕ} (tbig : 3≤2^T) (L : Finset ℕ)
    (form : ∀ q∈L, ∃ k j : ℕ, T< k ∧ j< J ∧ q+1=2^k*5^j) :
    (∏ q∈L,envelope q) ≤ ((2:ℚ)^T/((2:ℚ)^T-2))^J := by
  classical
  choose! k j spec using form
  rw [←Finset.prod_fiberwise_of_maps_to (g:=j) (t:=Finset.range J)
    (fun q qm => Finset.mem_range.mpr (spec q qm).2.1)]
  let u := 2^T
  have fiber (a : ℕ) (am : a∈Finset.range J) :
      (∏ q∈L.filter (fun q => j q=a),envelope q) ≤ (2:ℚ)^T/((2:ℚ)^T-2) := by
    have lo : u≤ u*5^a := Nat.le_mul_of_pos_right _ (by positivity)
    have hu : 3≤ u*5^a := tbig.trans lo
    have bound := fiber_bound hu (L.filter (fun q => j q=a)) (by
      intro q qm
      obtain ⟨mem,ja⟩ := Finset.mem_filter.mp qm
      obtain ⟨tk,_,eq⟩ := spec q mem
      refine ⟨k q-T,by omega,?_⟩
      rw [eq,ja,←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (by omega)]
      )
    have cap : (u:ℚ) ≤ ↑(u*5^a) := by exact_mod_cast lo
    have pos : (3:ℚ)≤ u := by exact_mod_cast tbig
    have uc : (u:ℚ)=(2:ℚ)^T := by simp [u]
    rw [←uc]
    exact bound.trans (by rw [div_le_div_iff₀ (by linarith) (by linarith)];nlinarith)
  have pos (a : ℕ) (am : a∈Finset.range J) :
      0≤ ∏ q∈L.filter (fun q => j q=a),envelope q := by
    apply Finset.prod_nonneg
    intro q qm
    obtain ⟨mem,_⟩ := Finset.mem_filter.mp qm
    obtain ⟨tk,_,eq⟩ := spec q mem
    have size := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt tk)
    have wide := Nat.le_mul_of_pos_right (2^(k q)) (by positivity : 0<5^(j q))
    exact B_nonneg (by omega)
  simpa only [Finset.prod_const,Finset.card_range] using Finset.prod_le_prod pos fiber

/-- Bound any finite set of smooth prime successors from a finite rectangle,
with a rational error bound for both infinite tails. -/
theorem rectangle {T J : ℕ} (tbig : 3≤2^T) (jpos : 1≤ J) (L K : Finset ℕ) (β : ℕ → ℚ)
    (form : ∀ q∈L, ∃ t a : ℕ, 1≤ t ∧ q+1=2^t*5^a)
    (small : ∀ q∈L, ∀ t a : ℕ, t≤ T → a< J → q+1=2^t*5^a → q∈K)
    (pos : ∀ q∈L, 0≤β q) (cap : ∀ q∈L, β q≤ envelope q) (unused : ∀ q∈K, 1≤β q) :
    (∏ q∈L,β q) ≤ (∏ q∈K,β q) * ((2:ℚ)^T/((2:ℚ)^T-2))^J * ((5:ℚ)^J/((5:ℚ)^J-3)) := by
  classical
  choose! t a spec using form
  let A := L.filter (fun q => a q< J)
  let B := L.filter (fun q => ¬a q< J)
  let S := A.filter (fun q => t q≤ T)
  let W := A.filter (fun q => ¬t q≤ T)
  have ab : (∏q∈A,β q)*(∏q∈B,β q)=∏q∈L,β q := Finset.prod_filter_mul_prod_filter_not .. 
  have sw : (∏q∈S,β q)*(∏q∈W,β q)=∏q∈A,β q := Finset.prod_filter_mul_prod_filter_not ..
  have sb : S⊆K := by
    intro q sm
    obtain ⟨am,tm⟩ := Finset.mem_filter.mp sm
    obtain ⟨lm,jm⟩ := Finset.mem_filter.mp am
    exact small q lm _ _ tm jm (spec q lm).2
  have ss := Finset.prod_le_prod_of_subset_of_one_le (f:=β) sb
    (fun q qm => pos q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1) (fun q qm _ => unused q qm)
  have wb : (∏q∈W,β q) ≤ ((2:ℚ)^T/((2:ℚ)^T-2))^J := by
    apply le_trans (Finset.prod_le_prod (g:=envelope)
      (fun q qm => pos q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1)
      (fun q qm => cap q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1))
    apply wide_tail tbig
    intro q qm
    obtain ⟨am,tm⟩ := Finset.mem_filter.mp qm
    obtain ⟨lm,jm⟩ := Finset.mem_filter.mp am
    exact ⟨t q,a q,by omega,jm,(spec q lm).2⟩
  have bb : (∏q∈B,β q) ≤ (5:ℚ)^J/((5:ℚ)^J-3) := by
    apply le_trans (Finset.prod_le_prod (g:=envelope) (fun q qm => pos q (Finset.mem_filter.mp qm).1)
      (fun q qm => cap q (Finset.mem_filter.mp qm).1))
    apply zleaf_bound (by decide : 4≤5) J jpos
    intro q qm
    obtain ⟨lm,jm⟩ := Finset.mem_filter.mp qm
    exact ⟨t q,a q,(spec q lm).1,by omega,(spec q lm).2⟩
  rw [←ab,←sw]
  have spos := Finset.prod_nonneg (s:=S) (f:=β) (fun q qm => pos q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1)
  have wpos := Finset.prod_nonneg (s:=W) (f:=β) (fun q qm => pos q (Finset.mem_filter.mp (Finset.mem_filter.mp qm).1).1)
  have bpos := Finset.prod_nonneg (s:=B) (f:=β) (fun q qm => pos q (Finset.mem_filter.mp qm).1)
  exact mul_le_mul (mul_le_mul ss wb wpos (spos.trans ss)) bb bpos (mul_nonneg (spos.trans ss) (wpos.trans wb))

end FiveLeafProduct

-- Module FiveLeafTable

namespace FiveLeafProduct

def smallLeaves : Finset ℕ := {3, 7, 19, 31, 79, 127, 199, 499, 1249, 1279, 1999, 4999, 5119, 8191, 12799, 20479, 49999, 51199, 79999, 81919, 199999, 799999}

private def divisors : List ℕ := [
  0, 2, 2, 2, 2, 2,
  0, 3, 7, 3, 0, 3,
  0, 0, 3, 0, 3, 29,
  0, 3, 0, 3, 0, 3,
  3, 0, 3, 0, 3, 0,
  0, 3, 17, 3, 7, 3,
  3, 11, 3, 19, 3, 0,
  0, 3, 7, 3, 0, 3,
  3, 0, 3, 11, 3, 0,
  7, 3, 0, 3, 23, 3,
  3, 0, 3, 31, 3, 11,
  23, 3, 0, 3, 7, 3,
  3, 0, 3, 79, 3, 2411,
  0, 3, 7, 3, 719, 3,
  3, 0, 3, 839, 3, 3251]

private def entry (t a : ℕ) : Bool :=
  let q := 2^t*5^a-1
  let d := divisors[t*6+a]?.getD 0
  decide (q∈smallLeaves ∨ q≤1 ∨ (2≤ d ∧ d< q ∧ d∣q))
  
set_option maxRecDepth 4096 in
private theorem smallTable : (List.range 15).all (fun t =>
    t==0 || (List.range 6).all (entry t))=true := by decide +kernel

theorem leaf_in_table {q t a : ℕ} (pp : q.Prime) (pos : 0< t) (lo : t≤14)
    (hi : a<6) (val : q+1=2^t*5^a) : q∈smallLeaves := by
  have row := List.all_eq_true.mp smallTable t (List.mem_range.mpr (by omega))
  have nonzero : (t==0)=false := by simp [Nat.ne_of_gt pos]
  simp only [nonzero,Bool.false_or] at row
  have cell := List.all_eq_true.mp row a (List.mem_range.mpr hi)
  have same : 2^t*5^a-1=q := by omega
  dsimp only [entry] at cell
  rw [same] at cell
  rcases of_decide_eq_true cell with good | tiny | ⟨lb,lt,dv⟩
  · exact good
  · have := pp.two_le;omega
  · exact (Nat.not_prime_of_dvd_of_lt dv lb lt pp).elim

end FiveLeafProduct

-- Module FiveLeafSource

namespace FiveLeafProduct
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

end FiveLeafProduct

-- Module FiveLeafWeights

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def tailFactor : ℚ := ((2:ℚ)^14/((2:ℚ)^14-2))^6 * ((5:ℚ)^6/((5:ℚ)^6-3))

end FiveLeafProduct

-- Module FiveSparseCertificate

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

structure WeightRow where
  child : ℕ
  numerator : ℕ
  cutoff : ℕ
  deriving Inhabited, Repr

def component (p : ℕ) : ℚ := 1+1/(p:ℚ)

def sparseWeight (rows : List WeightRow) (p : ℕ) : ℚ :=
  if p=3 then (4/3)*(131074/131072) else
  match rows.find? (fun r => r.child==p) with
  | none => envelope p
  | some r => min (envelope p) (max (component p) ((r.numerator:ℚ)/100000000))

def validEdge (rows : List WeightRow) (missing c p : ℕ) : Bool :=
  decide (p≤2 ∨ p=missing ∨ component c*sparseWeight rows p≤ sparseWeight rows c) ||
  (List.range 255).any (fun j => let d := j+2;decide (d< p ∧ d∣p)) ||
  (List.range (min c 130)).any (fun j =>
    let d := j+2
    decide (d< c ∧ d%2=1 ∧ ¬5∣d ∧ d∣p+1))

def validRow (rows : List WeightRow) (missing : ℕ) (r : WeightRow) : Bool :=
  decide (2≤ r.cutoff ∧ component r.child*envelope r.cutoff ≤ sparseWeight rows r.child) &&
  (List.range (r.cutoff/r.child+2)).all (fun j => validEdge rows missing r.child (j*r.child-1))

def validRows (rows : List WeightRow) (missing : ℕ) : Bool := rows.all (validRow rows missing)

theorem sparse_bounds (rows : List WeightRow) {p : ℕ} (large : 2≤ p) :
    component p≤ sparseWeight rows p ∧ sparseWeight rows p≤ envelope p := by
  by_cases eq : p=3
  · subst p;norm_num [sparseWeight,envelope,component]
  have base := one_add_le_B large
  rw [sparseWeight,if_neg eq]
  split
  · exact ⟨base,le_refl _⟩
  · exact ⟨le_min base (le_max_left ..),min_le_left ..⟩

private theorem validEdge_sound {rows : List WeightRow} {missing c p : ℕ}
    (valid : validEdge rows missing c p=true) (pp : p.Prime) (odd : p≠2) (ne : p≠missing)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤ d) :
    component c*sparseWeight rows p≤ sparseWeight rows c := by
  rw [validEdge,Bool.or_eq_true,Bool.or_eq_true] at valid
  rcases valid with (base|fail)|other
  · rcases of_decide_eq_true base with small|wrong|bound
    · have := pp.two_le;omega
    · exact (ne wrong).elim
    · exact bound
  · obtain ⟨j,_,bad⟩ := List.any_eq_true.mp fail
    obtain ⟨lt,dv⟩ := of_decide_eq_true bad
    exact (Nat.not_prime_of_dvd_of_lt dv (by omega) lt pp).elim
  · obtain ⟨j,_,bad⟩ := List.any_eq_true.mp other
    obtain ⟨lt,od,nfive,dv⟩ := of_decide_eq_true bad
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (by omega : j+2≠1)
    have r2 : r≠2 := by rintro rfl;omega
    have r5 : r≠5 := fun eq => nfive (eq ▸ rd)
    have enough := least r rp r2 (by simpa using r5) (rd.trans dv)
    have bound := Nat.le_of_dvd (by omega : 0< j+2) rd
    omega

theorem sparse_ordinary_step {n missing : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (abs : missing∉simple n) (rows : List WeightRow) (valid : validRows rows missing=true) :
    ∀ p∈simple n, ∀ c∈simple n, c≠3 → c∣p+1 →
      (∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤ d) →
      sparseWeight rows c≠envelope c → component c*sparseWeight rows p≤ sparseWeight rows c := by
  intro p pm c cm eq dv least diff
  obtain ⟨hP,_,_⟩ := setup h hs
  have pp := hP p pm
  have bound := (sparse_bounds rows pp.1.two_le).2
  have cp := (hP c cm).1
  cases find : rows.find? (fun r => r.child==c) with
  | none => exact (diff (by simp [sparseWeight,eq,find])).elim
  | some r =>
    have mem := List.mem_of_find?_eq_some find
    have same : r.child=c := by simpa using List.find?_some find
    have ok := List.all_eq_true.mp valid r mem
    unfold validRow at ok
    rw [Bool.and_eq_true] at ok
    obtain ⟨head,table⟩ := ok
    obtain ⟨cut,top⟩ := of_decide_eq_true head
    rw [same] at top
    by_cases high : r.cutoff≤ p
    · exact (mul_le_mul_of_nonneg_left (bound.trans (B_anti cut high)) (by dsimp [component];positivity)).trans top
    · obtain ⟨j,jp⟩ := dv
      have jp' : j*c=p+1 := by rw [Nat.mul_comm];exact jp.symm
      have floor : j≤ r.cutoff/c := (Nat.le_div_iff_mul_le cp.pos).mpr (by omega)
      have validAt := List.all_eq_true.mp table j (List.mem_range.mpr (by rw [same];omega))
      rw [same,jp',Nat.add_sub_cancel] at validAt
      exact validEdge_sound validAt pp.1 pp.2 (fun eq => abs (eq ▸ pm)) least

end FiveLeafProduct

-- Module FiveSparseMass

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem mass_for_weight {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (missing : q∉simple n) (W : ℕ → ℚ)
    (bounds : ∀ p, 2≤ p → component p≤ W p ∧ W p≤ envelope p)
    (steps : ∀ p∈simple n, ∀ c∈simple n, c∣p+1 →
      (∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤ d) →
      W c≠envelope c → component c*W p≤ W c) :
    (2:ℚ)≤(1+1/(2:ℚ)^(padicValNat 2 n))*(1+1/(5:ℚ)^(n.factorization 5))*
      (∏ s∈smallLeaves.erase q,W s)*tailFactor := by
  classical
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨L,sub,leaf,abund⟩ := master_gen hP (hK5 _) (by positivity) E W
    (fun p pm => bounds p (hP p pm).1.two_le)
    steps
  have form (p : ℕ) (mem : p∈L) : ∃ t a : ℕ, 1≤ t ∧ p+1=2^t*5^a := by
    obtain ⟨t,a,f⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=p+1) (z:=5) (Nat.succ_ne_zero p)
      (fun c cp c2 cd => Finset.mem_singleton.mp (leaf p mem c cp c2 cd))
    have prime := hP p (sub mem)
    have odd := Nat.odd_iff.mp (prime.1.odd_of_ne_two prime.2)
    have fiveOdd := Nat.odd_iff.mp ((by decide : Odd 5).pow (n:=a))
    refine ⟨t,a,?_,f⟩
    by_contra! zz
    rw [show t=0 by omega,pow_zero,one_mul] at f
    omega
  have small (p : ℕ) (mem : p∈L) (t a : ℕ) (bound : t≤14) (ab : a<6) (eq : p+1=2^t*5^a) :
      p∈smallLeaves.erase q := by
    have prime := hP p (sub mem)
    have odd := Nat.odd_iff.mp (prime.1.odd_of_ne_two prime.2)
    have fiveOdd := Nat.odd_iff.mp ((by decide : Odd 5).pow (n:=a))
    have pos : 0< t := by by_contra! zz;rw [Nat.eq_zero_of_le_zero zz,pow_zero,one_mul] at eq;omega
    exact Finset.mem_erase.mpr ⟨fun eq => missing (eq ▸ sub mem),leaf_in_table prime.1 pos bound ab eq⟩
  have lb : ∀ p∈smallLeaves.erase q,1≤ W p := by
    intro p pm
    have mem := Finset.mem_of_mem_erase pm
    have pos : 2≤ p := by
      by_contra! sm
      have : p=0 ∨ p=1 := by omega
      rcases this with rfl|rfl <;> norm_num [smallLeaves] at mem
    exact le_trans (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(p:ℚ))) (show 1+1/(p:ℚ)≤ W p from (bounds p pos).1)
  have rect := rectangle (by decide : 3≤2^14) (by decide : 1≤6) L (smallLeaves.erase q) W form small
    (fun p pm => (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (show 1+1/(p:ℚ)≤ W p from (bounds p (hP p (sub pm)).1.two_le).1))
    (fun p pm => (bounds p (hP p (sub pm)).1.two_le).2) lb
  have frac : ((1+5^n.factorization 5 : ℕ):ℚ)/((5^n.factorization 5:ℕ):ℚ)=1+1/(5:ℚ)^(n.factorization 5) := by
    push_cast; field_simp; ring
  rw [frac] at abund
  exact abund.trans (by
    simpa only [tailFactor,mul_assoc] using mul_le_mul_of_nonneg_left rect
      (by positivity : (0:ℚ)≤(1+1/(2:ℚ)^padicValNat 2 n)*(1+1/(5:ℚ)^n.factorization 5)))


def sparseTest (rows : List WeightRow) (q : ℕ) : ℚ :=
    (1+1/(2:ℚ)^16)*(1+1/(5:ℚ)^16)*(∏ p∈smallLeaves.erase q,sparseWeight rows p)*tailFactor

end FiveLeafProduct

-- Module FiveSparseRows103

namespace FiveLeafProduct
private def rows : List WeightRow := [
  ⟨7, 123640651, 26⟩,
  ⟨13, 108185569, 438⟩,
  ⟨19, 109715143, 49⟩,
  ⟨31, 105155064, 109⟩,
  ⟨37, 104229385, 136⟩,
  ⟨61, 101868968, 887⟩,
  ⟨73, 101486506, 1740⟩,
  ⟨79, 102289753, 199⟩,
  ⟨127, 100859270, 2806⟩,
  ⟨157, 101011131, 539⟩,
  ⟨199, 100771533, 749⟩,
  ⟨313, 100371820, 3836⟩,
  ⟨337, 100458028, 1245⟩,
  ⟨397, 100267675, 12703⟩,
  ⟨487, 100225920, 9739⟩,
  ⟨499, 100363480, 1230⟩,
  ⟨673, 100160814, 16385⟩,
  ⟨997, 100162753, 3207⟩,
  ⟨1249, 100092281, 16385⟩,
  ⟨1279, 100149131, 2823⟩,
  ⟨1459, 100115066, 4303⟩,
  ⟨1993, 100062389, 16385⟩,
  ⟨1999, 100062540, 15990⟩,
  ⟨2503, 100052164, 16385⟩,
  ⟨2539, 100071306, 6270⟩,
  ⟨2557, 100070889, 6297⟩,
  ⟨2917, 100046494, 16384⟩,
  ⟨4999, 100032214, 16385⟩,
  ⟨5077, 100031907, 16384⟩,
  ⟨5113, 100031768, 16385⟩,
  ⟨5119, 100031745, 16385⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
private theorem checks : validRows rows 103=true ∧ sparseTest rows 103<2 := by decide +kernel

def certificate103 : List WeightRow := rows

theorem valid103 : validRows certificate103 103=true := checks.1

end FiveLeafProduct

-- Module FiveSparseResidues

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem no_103_when_five_two_mod_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2) :
    103∉simple n := by
  intro pm
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,_,_,_,_,_,s8⟩ := facts hP (hK5 _) E
  let j := n.factorization 5/4
  have eq : n.factorization 5=2*(2*j+1) := by dsimp [j];omega
  have seed : 13∣1+5^n.factorization 5 := by
    rw [eq,pow_mul,Nat.add_comm]
    exact (show 13∣5^2+1 by decide).trans (by simpa only [one_pow] using
      (show Odd (2*j+1) from ⟨j,rfl⟩).nat_add_dvd_pow_add_pow (5^2) 1)
  exact s8 13 (by decide) (by decide) (by decide) seed 103 pm (by decide)

end FiveLeafProduct

-- Module FiveRootThirteenWeights

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

/-- With thirteen already supplied by the five-seed, the chain above seven has exactly two terms. -/
def seedWeight (rows : List WeightRow) (T : ℚ) (a K p : ℕ) : ℚ :=
  if p=3 then component 3*T else if p=7 then component 7*component 13
  else if p=13 then component 13 else if p=a then min (sparseWeight rows p) (component p*envelope K)
  else sparseWeight rows p

theorem seed_bounds {rows : List WeightRow} {T : ℚ} {a K p : ℕ} (tl : 1≤ T) (tu : T≤3/2)
    (kl : 2≤ K) (pl : 2≤ p) :
    component p≤ seedWeight rows T a K p ∧ seedWeight rows T a K p≤ envelope p := by
  have orig := sparse_bounds rows pl
  have bc : 1≤ envelope K := (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(K:ℚ))).trans (one_add_le_B kl)
  unfold seedWeight
  split_ifs with e3 e7 e13 ea
  · subst p; norm_num [component,envelope] at * <;> constructor <;> linarith
  · subst p; norm_num [component,envelope]
  · subst p;exact ⟨le_rfl,orig.1.trans orig.2⟩
  · exact ⟨le_min orig.1 (le_mul_of_one_le_right (by dsimp [component];positivity) bc),(min_le_left ..).trans orig.2⟩
  · exact orig

theorem seed_thirteen {e : ℕ} (res : e%4=2) : 13∣1+5^e := by
  let j := e/4
  have eq : e=2*(2*j+1) := by dsimp [j];omega
  rw [eq,pow_mul,Nat.add_comm]
  exact (show 13∣5^2+1 by decide).trans (by simpa only [one_pow] using
    (show Odd (2*j+1) from ⟨j,rfl⟩).nat_add_dvd_pow_add_pow (5^2) 1)

theorem seed_steps {n q a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (rows : List WeightRow) (missing : q∉simple n) (valid : validRows rows q=true)
    (T : ℚ) (tl : 1≤ T) (tu : T≤3/2) (kl : 2≤ K)
    (source : ∀ p∈simple n, 3∣p+1 → seedWeight rows T a K p≤ T)
    (extra : ∀ p∈simple n, a∣p+1 → K≤ p) :
    ∀ p∈simple n, ∀ c∈simple n, c∣p+1 →
      (∀ d : ℕ, d.Prime → d≠2 → d∉({5}:Finset ℕ) → d∣p+1 → c≤ d) →
      seedWeight rows T a K c≠envelope c → component c*seedWeight rows T a K p≤ seedWeight rows T a K c := by
  intro p pm c cm dv least diff
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,s7,s8⟩ := facts hP (hK5 _) E
  have seed := seed_thirteen res
  have root := s7 13 (by decide) (by decide) (by decide) seed
  have nn : 0≤ component c := by dsimp [component];positivity
  by_cases c3 : c=3
  · subst c;rw [show seedWeight rows T a K 3=component 3*T by simp [seedWeight]]
    exact mul_le_mul_of_nonneg_left (source p pm dv) nn
  by_cases c7 : c=7
  · subst c
    have eq := s3 7 (by decide) (by decide) (by decide) p pm 13 root dv (by decide)
    subst p;simp [seedWeight]
  by_cases c13 : c=13
  · subst c;exact (s8 13 (by decide) (by decide) (by decide) seed p pm dv).elim
  have cp := hP c cm
  have pp := hP p pm
  have twice := two_mul_le cp.1 cp.2 pp.1 pp.2 dv
  have p3 : p≠3 := by intro eq;subst p;have := cp.1.two_le;omega
  have p7 : p≠7 := by
    rintro rfl
    have cd : c∣2^3 := dv
    exact cp.2 ((Nat.prime_dvd_prime_iff_eq cp.1 Nat.prime_two).mp (cp.1.dvd_of_dvd_pow cd))
  have oldp : seedWeight rows T a K p≤ sparseWeight rows p := by
    rw [seedWeight,if_neg p3,if_neg p7]
    split_ifs with eq _
    · subst p;exact (sparse_bounds rows (by decide : 2≤13)).1
    · exact min_le_left ..
    · exact le_rfl
  have ordinary : component c*seedWeight rows T a K p≤ sparseWeight rows c := by
    by_cases sat : sparseWeight rows c=envelope c
    · rw [sat];exact (mul_le_mul_of_nonneg_left (oldp.trans (sparse_bounds rows pp.1.two_le).2) nn).trans (B_step cp.1.two_le twice)
    exact (mul_le_mul_of_nonneg_left oldp nn).trans (sparse_ordinary_step h hs missing rows valid p pm c cm c3 dv least sat)
  conv_rhs => rw [seedWeight,if_neg c3,if_neg c7,if_neg c13]
  split_ifs with eq
  · subst c
    exact le_min ordinary (mul_le_mul_of_nonneg_left ((seed_bounds tl tu kl pp.1.two_le).2.trans (B_anti kl (extra p pm dv))) nn)
  · exact ordinary

end FiveLeafProduct

-- Module FiveSparseRows37

namespace FiveLeafProduct
private def rows37 : List WeightRow := [
  ⟨7, 124438035, 24⟩,
  ⟨13, 108883280, 182⟩,
  ⟨19, 106030485, 276⟩,
  ⟨31, 105155064, 109⟩,
  ⟨61, 101868968, 887⟩,
  ⟨79, 102289753, 199⟩,
  ⟨103, 101105902, 1497⟩,
  ⟨127, 100859270, 2806⟩,
  ⟨151, 100728960, 3019⟩,
  ⟨157, 101011131, 539⟩,
  ⟨199, 100771533, 749⟩,
  ⟨313, 100371820, 3836⟩,
  ⟨397, 100267675, 12703⟩,
  ⟨487, 100225920, 9739⟩,
  ⟨499, 100363480, 1230⟩,
  ⟨823, 100133729, 16385⟩,
  ⟨997, 100162753, 3207⟩,
  ⟨1249, 100092281, 16385⟩,
  ⟨1279, 100149131, 2823⟩,
  ⟨1993, 100062389, 16385⟩,
  ⟨1999, 100062540, 15990⟩,
  ⟨2503, 100052164, 16385⟩,
  ⟨2539, 100071306, 6270⟩,
  ⟨2557, 100070889, 6297⟩,
  ⟨4999, 100032214, 16385⟩,
  ⟨5077, 100031907, 16384⟩,
  ⟨5113, 100031768, 16385⟩,
  ⟨5119, 100031745, 16385⟩]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
private theorem checks37 : validRows rows37 37=true ∧ sparseTest rows37 37<2 := by decide +kernel

def certificate37 : List WeightRow := rows37

theorem valid37 : validRows certificate37 37=true := checks37.1

end FiveLeafProduct

-- Module FiveFiniteSupplier

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

def seedTest (rows : List WeightRow) (T : ℚ) (a K q : ℕ) : ℚ :=
    (1+1/(2:ℚ)^16)*(1+1/(5:ℚ)^16)*(∏ p∈smallLeaves.erase q,seedWeight rows T a K p)*tailFactor

theorem force_seed {n q a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5)
    (rows : List WeightRow) (valid : validRows rows q=true)
    (T : ℚ) (tl : 1≤ T) (tu : T≤3/2) (kl : 2≤ K)
    (source : ∀ p∈simple n, 3∣p+1 → seedWeight rows T a K p≤ T)
    (extra : ∀ p∈simple n, a∣p+1 → K≤ p) (cert : seedTest rows T a K q<2) : q∈simple n := by
  by_contra missing
  have room := mass_for_weight h hs missing (seedWeight rows T a K) (fun _ => seed_bounds tl tu kl)
    (seed_steps h hs res rows missing valid T tl tu kl source extra)
  have bin : (1:ℚ)+1/2^(padicValNat 2 n) ≤ 1+1/2^16 := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have five : (1:ℚ)+1/5^n.factorization 5 ≤ 1+1/5^16 := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) large)
  have posW : 0≤∏s∈smallLeaves.erase q,seedWeight rows T a K s := by
    apply Finset.prod_nonneg
    intro s mem
    have sm := Finset.mem_of_mem_erase mem
    have lb : 2≤ s := by
      by_contra! z
      have alt : s=0 ∨ s=1 := by omega
      rcases alt with rfl|rfl <;> norm_num [smallLeaves] at sm
    exact (by dsimp [component];positivity : 0≤ component s).trans (seed_bounds tl tu kl lb).1
  have tail : 0≤ tailFactor := by decide +kernel
  exact (not_le_of_gt cert) (room.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul bin five (by positivity) (by positivity)) posW) tail))

set_option maxRecDepth 8192 in
private theorem first_test : seedTest certificate103 (envelope 283) 0 2 103<2 := by decide +kernel

theorem exists_small_supplier {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) :
    ∃ p∈simple n, 3∣p+1 ∧ p<283 := by
  by_contra! allLarge
  obtain ⟨hP,_,_⟩ := setup h hs
  apply no_103_when_five_two_mod_four h hs res
  apply force_seed h hs res big large certificate103 valid103 (envelope 283) (by decide +kernel) (by decide +kernel) (by decide : 2≤2) _ _ first_test
  · intro p pm edge
    exact (seed_bounds (by decide +kernel : 1≤ envelope 283) (by decide +kernel : envelope 283≤3/2) (by decide : 2≤2) (hP p pm).1.two_le).2.trans
      (B_anti (by decide : 2≤283) (allLarge p pm edge))
  · intro p pm _;exact (hP p pm).1.two_le

end FiveLeafProduct

-- Module FiveSupplierCases

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private def others : List ℕ := [11,17,23,29,47]
private def candidates : Finset ℕ := {11,23,29,47,59,113,149,191,227,239,257}

private theorem finite_check : ∀ i : Fin 283, let p := i.val
    p.Prime → p≠2 → p≠5 → 3∣p+1 → ¬9∣p+1 → ¬7∣p+1 → ¬13∣p+1 →
    (others.all (fun v => decide (¬v∣p+1)))=true → p∈candidates := by decide +kernel

private theorem initial_supplier_list {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (pm : p∈simple n) (edge : 3∣p+1) (limit : p<283) : p∈candidates := by
  obtain ⟨hP,not5,E⟩ := setup h hs
  obtain ⟨s1,_,s3,_,_,s6,s7,s8⟩ := facts hP (hK5 _) E
  have seed := seed_thirteen res
  have root := s7 13 (by decide) (by decide) (by decide) seed
  have ne5 : p≠5 := by rintro rfl; exact not5 pm
  refine finite_check ⟨p,limit⟩ (hP p pm).1 (hP p pm).2 ne5 edge
    (s6 3 (by decide) (by decide) (by decide) p pm) ?_ (s8 13 (by decide) (by decide) (by decide) seed p pm) ?_
  · intro sev
    have := s3 7 (by decide) (by decide) (by decide) p pm 13 root sev (by decide)
    omega
  · apply List.all_eq_true.mpr
    intro v mem
    apply decide_eq_true
    intro dv
    have opts : ∀ v∈others, v.Prime ∧ v≠2 ∧ v≠5 ∧ 3∣v+1 := by
      intro v vm; simp [others] at vm
      rcases vm with rfl|rfl|rfl|rfl|rfl <;> decide
    obtain ⟨vp,v2,v5,ve⟩ := opts v mem
    have vm := s1 v vp v2 (by simpa using v5) p pm dv
    have eq := s3 3 (by decide) (by decide) (by decide) p pm v vm edge ve
    subst v;have small := two_mul_le (hP p pm).1 (hP p pm).2 (hP p pm).1 (hP p pm).2 dv
    have := (hP p pm).1.two_le;omega

private theorem no_257 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) : 257∉simple n := by
  intro pm
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨s1,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  have a := s1 43 (by decide) (by decide) (by decide) 257 pm (by decide)
  have b := s1 11 (by decide) (by decide) (by decide) 43 a (by decide)
  have := s3 3 (by decide) (by decide) (by decide) 257 pm 11 b (by decide) (by decide)
  omega

set_option maxRecDepth 8192 in
private theorem test_113 : seedTest certificate37 (envelope 113) 0 2 37<2 := by decide +kernel

private theorem no_113 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) : 113∉simple n := by
  intro mem
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  have q37 : 37∈simple n := by
    apply force_seed h hs res big large certificate37 valid37 (envelope 113) (by decide +kernel) (by decide +kernel) (by decide : 2≤2) _ _ test_113
    · intro p pm edge
      have eq := s3 3 (by decide) (by decide) (by decide) p pm 113 mem edge (by decide)
      subst p;exact (seed_bounds (by decide +kernel : 1≤ envelope 113) (by decide +kernel : envelope 113≤3/2) (by decide : 2≤2) (by decide : 2≤113)).2
    · intro p pm _;exact (hP p pm).1.two_le
  have := s3 19 (by decide) (by decide) (by decide) 113 mem 37 q37 (by decide) (by decide)
  omega

private theorem exclude_with_parent {n a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5)
    (ae : 3∣a+1) (amin : 13< a) (kl : 2≤ K)
    (tl : 1≤ component a*envelope K) (tu : component a*envelope K≤3/2)
    (extra : ∀ p∈simple n, a∣p+1 → K≤ p)
    (cert : seedTest certificate103 (component a*envelope K) a K 103<2) : a∉simple n := by
  intro am
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  apply no_103_when_five_two_mod_four h hs res
  apply force_seed h hs res big large certificate103 valid103 _ tl tu kl _ extra cert
  intro p pm edge
  have eq := s3 3 (by decide) (by decide) (by decide) p pm a am edge ae
  subst p
  simp only [seedWeight,if_neg (by omega : a≠3),if_neg (by omega : a≠7),if_neg (by omega : a≠13) ]
  exact min_le_right ..

private theorem parent_cutoff {n a K : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (am : a∈simple n) (ae : 3∣a+1) (amin : 13< a)
    (cert : ∀ y : Fin K, a∣y.val+1 → y.val≠2 → y.val%3=1 → ¬y.val.Prime) :
    ∀ y∈simple n, a∣y+1 → K≤ y := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  intro y ym dv
  by_contra! low
  have yp := hP y ym
  have twice := two_mul_le (hP a am).1 (hP a am).2 yp.1 yp.2 dv
  have oth : ¬3∣y+1 := by
    intro edge
    have := s3 3 (by decide) (by decide) (by decide) y ym a am edge ae
    omega
  have un : ¬3∣y := by
    intro by3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three yp.1).mp by3
    omega
  have rem : y%3=1 := by omega
  exact cert ⟨y,low⟩ dv yp.2 rem yp.1

set_option maxRecDepth 8192 in
private theorem last_three (a : ℕ) (inset : a∈({191,227,239}:Finset ℕ)) :
    ∃ K : ℕ, 2≤ K ∧ (∀ y : Fin K, a∣y.val+1 → y.val≠2 → y.val%3=1 → ¬y.val.Prime) ∧
      1≤ component a*envelope K ∧ component a*envelope K≤3/2 ∧
      seedTest certificate103 (component a*envelope K) a K 103<2 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at inset
  rcases inset with rfl|rfl|rfl
  · exact ⟨1909,by decide +kernel⟩
  · exact ⟨907,by decide +kernel⟩
  · exact ⟨955,by decide +kernel⟩

/-- Every candidate with both exponents at least 16 and the exponent of five
two modulo four has a unique simple supplier of three from an explicit list. -/
theorem six_suppliers {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) :
    ∃ p∈({11,23,29,47,59,149}:Finset ℕ), p∈simple n ∧ 3∣p+1 ∧
      ∀ y∈simple n, 3∣y+1 → y=p := by
  obtain ⟨p,pm,edge,limit⟩ := exists_small_supplier h hs res big large
  have list := initial_supplier_list h hs res pm edge limit
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  have excluded (z : ℕ) (zm : z∈({191,227,239}:Finset ℕ)) (ze : 3∣z+1) (hi : 13< z) : z∉simple n := by
    intro zmem
    obtain ⟨K,kl,par,tl,tu,cert⟩ := last_three z zm
    exact exclude_with_parent h hs res big large ze hi kl tl tu (parent_cutoff h hs zmem ze hi par) cert zmem
  refine ⟨p,?_,pm,edge,fun y ym yedge => s3 3 (by decide) (by decide) (by decide) y ym p pm yedge edge⟩
  simp only [candidates,Finset.mem_insert,Finset.mem_singleton] at list ⊢
  rcases list with ok|ok|ok|ok|ok|rfl|ok|rfl|rfl|rfl|rfl
  all_goals first | tauto | exact (no_113 h hs res big large pm).elim | exact (no_257 h hs pm).elim |
    exact (excluded _ (by decide) (by decide) (by decide) pm).elim

end FiveLeafProduct

-- Module FiveFinalSuppliers

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private def fixedRows : List WeightRow := [
  ⟨19, 109705098, 49⟩,
  ⟨31, 105155064, 109⟩,
  ⟨37, 104219843, 137⟩,
  ⟨61, 101868968, 887⟩,
  ⟨73, 101477215, 1890⟩,
  ⟨79, 102285500, 200⟩,
  ⟨127, 100850036, 3220⟩,
  ⟨149, 100741826, 2850⟩,
  ⟨157, 101006931, 546⟩,
  ⟨199, 100766676, 762⟩,
  ⟨313, 100367646, 4168⟩,
  ⟨397, 100262842, 18308⟩,
  ⟨487, 100225920, 9739⟩,
  ⟨499, 100354293, 1304⟩,
  ⟨997, 100153584, 3759⟩,
  ⟨1249, 100088078, 24978⟩,
  ⟨1279, 100141803, 3148⟩,
  ⟨1459, 100105901, 5358⟩,
  ⟨1489, 100070213, 65537⟩,
  ⟨1993, 100053229, 65535⟩,
  ⟨1999, 100062465, 16087⟩,
  ⟨2383, 100046163, 47651⟩,
  ⟨2503, 100048003, 24853⟩,
  ⟨2539, 100062145, 8793⟩,
  ⟨2557, 100063567, 8182⟩,
  ⟨2917, 100037335, 65529⟩,
  ⟨4999, 100023057, 65524⟩,
  ⟨5077, 100022750, 65517⟩,
  ⟨5113, 100024449, 40901⟩,
  ⟨5119, 100022588, 65525⟩,
  ⟨8191, 100021367, 21842⟩,
  ⟨12703, 100010925, 65519⟩,
  ⟨12799, 100010866, 65518⟩,
  ⟨15991, 100012433, 32369⟩,
  ⟨16381, 100009157, 65528⟩,
  ⟨20023, 100008047, 65520⟩,
  ⟨20479, 100007935, 65537⟩,
  ⟨31981, 100006179, 65531⟩]

private def cost := sparseWeight fixedRows 149

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3200000 in
private theorem checked149 : validRows fixedRows 103=true ∧ 1≤ cost ∧ cost≤3/2 ∧
    seedTest fixedRows cost 0 2 103<2 := by decide +kernel

theorem exclude_supplier_149 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) : 149∉simple n := by
  intro am
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,_,_⟩ := facts hP (hK5 _) E
  obtain ⟨table,tl,tu,num⟩ := checked149
  apply no_103_when_five_two_mod_four h hs res
  apply force_seed h hs res big large fixedRows table cost tl tu (by decide : 2≤2) _ _ num
  · intro p pm edge
    have eq := s3 3 (by decide) (by decide) (by decide) p pm 149 am edge (by decide)
    subst p;simp [seedWeight,cost]
  · intro p pm _;exact (hP p pm).1.two_le

theorem five_suppliers {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤ padicValNat 2 n) (large : 16≤ n.factorization 5) :
    ∃ p∈({11,23,29,47,59}:Finset ℕ), p∈simple n ∧ 3∣p+1 ∧
      ∀ y∈simple n, 3∣y+1 → y=p := by
  obtain ⟨p,pin,pm,edge,only⟩ := six_suppliers h hs res big large
  refine ⟨p,?_,pm,edge,only⟩
  have ne : p≠149 := fun eq => exclude_supplier_149 h hs res big large (eq ▸ pm)
  simp only [Finset.mem_insert,Finset.mem_singleton] at pin ⊢
  tauto

end FiveLeafProduct

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n h hs big large res
  obtain ⟨p, hpin, hpm, _, _⟩ := FiveLeafProduct.five_suppliers h hs res big large
  exact ⟨p, hpin, Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hpm).1)⟩
