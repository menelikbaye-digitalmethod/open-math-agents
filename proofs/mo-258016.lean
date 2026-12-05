import OMAStatements.S_mo_258016
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Problem: a common shift making all gcd(a + x_i, a + y_i) > 1 (MathOverflow 258016)
-- Upstream: formal-conjectures statements/mo-258016.lean (declaration OMA.S_mo_258016.main)
-- Credit: @yhay81
-- Hall's marriage theorem gives distinct primes p_i ∣ y_i - x_i; the Chinese remainder theorem
-- gives a ≡ -x_i (mod p_i), so p_i divides both a + x_i and a + y_i.

namespace OMA.P258016

theorem subset_biUnion (k : ℕ) (d : Fin k → ℤ) (S : Finset (Fin k)) :
    (∏ i ∈ S, d i).natAbs.primeFactors ⊆ S.biUnion (fun i => (d i).natAbs.primeFactors) := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hdvd, hne⟩ := hp
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hdvd' : (p : ℤ) ∣ ∏ i ∈ S, d i := Int.natCast_dvd.2 hdvd
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hpz _).1 hdvd'
  rw [Finset.mem_biUnion]
  refine ⟨i, hi, ?_⟩
  rw [Nat.mem_primeFactors]
  refine ⟨hpp, Int.natCast_dvd.1 hpi, ?_⟩
  intro h0
  apply hne
  rw [Int.natAbs_eq_zero] at h0 ⊢
  exact Finset.prod_eq_zero hi h0

theorem crt_dvd (n p : ℕ) (x : ℤ) (hp : 0 < p) (h : n ≡ ((-x) % (p : ℤ)).toNat [MOD p]) :
    (p : ℤ) ∣ (n : ℤ) + x := by
  have h1 : (n : ℤ) ≡ (((-x) % (p : ℤ)).toNat : ℤ) [ZMOD p] := Int.natCast_modEq_iff.2 h
  have h2 : ((((-x) % (p : ℤ)).toNat : ℕ) : ℤ) = (-x) % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  rw [h2] at h1
  have h3 : (n : ℤ) ≡ -x [ZMOD p] := h1.trans (Int.mod_modEq _ _)
  have h4 := h3.symm.dvd
  simpa using h4

end OMA.P258016

open OMA.P258016 in
theorem OMA.solution : type_of% @OMA.S_mo_258016.main := by
  intro k x y hS
  classical
  have hall : ∀ S : Finset (Fin k),
      S.card ≤ (S.biUnion (fun i => (y i - x i).natAbs.primeFactors)).card :=
    fun S => (hS S).trans (Finset.card_le_card (subset_biUnion k (fun i => y i - x i) S))
  obtain ⟨f, hinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun i => (y i - x i).natAbs.primeFactors)).1 hall
  have hprime : ∀ i, (f i).Prime := fun i => (Nat.mem_primeFactors.1 (hf i)).1
  have hdvd : ∀ i, f i ∣ (y i - x i).natAbs := fun i => (Nat.mem_primeFactors.1 (hf i)).2.1
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin k)), f i ≠ 0 := fun i _ => (hprime i).ne_zero
  have pp : Set.Pairwise ((Finset.univ : Finset (Fin k)) : Set (Fin k)) (Function.onFun Nat.Coprime f) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hprime i) (hprime j)).2 (fun h => hij (hinj h))
  obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset (fun i => ((-x i) % (f i : ℤ)).toNat) f
    Finset.univ hs pp
  refine ⟨n, fun i => ?_⟩
  have hpos : 0 < f i := (hprime i).pos
  have h1 : (f i : ℤ) ∣ (n : ℤ) + x i := crt_dvd n (f i) (x i) hpos (hn i (Finset.mem_univ i))
  have h2 : (f i : ℤ) ∣ (n : ℤ) + y i := by
    have : (f i : ℤ) ∣ y i - x i := Int.natCast_dvd.2 (hdvd i)
    have e : (n : ℤ) + y i = ((n : ℤ) + x i) + (y i - x i) := by ring
    rw [e]
    exact dvd_add h1 this
  have hg : f i ∣ Int.gcd ((n : ℤ) + x i) ((n : ℤ) + y i) := by
    exact Int.dvd_gcd h1 h2
  have hgpos : 0 < Int.gcd ((n : ℤ) + x i) ((n : ℤ) + y i) := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    have := Int.natCast_dvd.1 (Int.natCast_dvd.2 (hdvd i))
    have hxy : y i - x i = 0 := by linarith [h0.1, h0.2]
    have hne : (y i - x i).natAbs ≠ 0 := (Nat.mem_primeFactors.1 (hf i)).2.2
    exact hne (by rw [hxy]; rfl)
  have := Nat.le_of_dvd hgpos hg
  have := (hprime i).two_le
  omega
