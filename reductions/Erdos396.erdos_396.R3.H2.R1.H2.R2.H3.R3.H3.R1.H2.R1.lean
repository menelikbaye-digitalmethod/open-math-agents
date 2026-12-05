import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R1
import Mathlib

/-!
The period is the lcm of s! and lcm(1,...,s) times the primorial through 2s.
It fixes the exact contribution of all primes through 2s on each length-s
window. Above 2s the only test in H2 concerns a prime occurring once, and it
is applied to the much smaller cofactor. There is no test on higher powers.

For the carry shift see Pomerance, Divisors of the Middle Binomial Coefficient,
Theorem 4, and Justin Dehorty's small-prime barrier. Pixelstorm44 (#72706)
used runs testing every prime and a squared factorial for alignment. Its
single-site exceptional-set bound has a checked proof by RGerhardt-Pressmind
(#91016). The small-prime window calculation also builds on #61951.
Here H1 charges losses along this progression and H2 is the open frequency
problem restricted to the primes with exponent exactly one in the window.
-/

-- Credit: @Denyven
namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R1_H2_R1
open Finset

private lemma period_wide (s : ℕ) (positive : 0 < s) :
    s < Nat.lcm s.factorial (Nat.lcmUpto s * primorial (2*s)) := by
  have sd : s ∣ Nat.lcmUpto s := Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨positive,le_rfl⟩)
  have pd := Nat.prime_two.dvd_primorial_iff.mpr (by omega : 2 ≤ 2*s)
  have both := (Nat.mul_dvd_mul sd pd).trans (Nat.dvd_lcm_right s.factorial _)
  have pos := Nat.lcm_pos (Nat.factorial_pos s) (Nat.mul_pos (Nat.lcmUpto_pos s) (primorial_pos (2*s)))
  have bound := Nat.le_of_dvd pos both
  omega

private lemma period_supply {s p u : ℕ} (prime : p.Prime) (cutoff : p ≤ 2*s)
    (upos : 0 < u) (small : u ≤ s) :
    p^(u.factorization p+1) ∣ Nat.lcm s.factorial (Nat.lcmUpto s * primorial (2*s)) := by
  have ud : u ∣ Nat.lcmUpto s := Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨upos,small⟩)
  have low : p^(u.factorization p) ∣ u :=
    (prime.pow_dvd_iff_le_factorization upos.ne').mpr le_rfl
  rw [pow_succ]
  exact (Nat.mul_dvd_mul (low.trans ud) (prime.dvd_primorial_iff.mpr cutoff)).trans
    (Nat.dvd_lcm_right _ _)

private lemma anchor_profile {k n p : ℕ} (start : k < n) (prime : p.Prime) (cutoff : p ≤ 2*(k+1))
    (anchor : Nat.lcm (k+1).factorial (Nat.lcmUpto (k+1) * primorial (2*(k+1))) ∣ n+1) :
    p^((k+1).factorial.factorization p) ∣ n+1 ∧
    ∑ i ∈ range (k+1), (n-i).factorization p = (k+1).factorial.factorization p := by
  constructor
  · exact ((prime.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr le_rfl).trans
      ((Nat.dvd_lcm_left _ _).trans anchor)
  · calc
      _ = ∑ i ∈ range (k+1), (i+1).factorization p := by
        apply sum_congr rfl
        intro i hi
        have inside := mem_range.mp hi
        let a := (i+1).factorization p
        have plus : p^(a+1) ∣ n+1 :=
          (period_supply prime cutoff (by omega : 0 < i+1) (by omega)).trans anchor
        have pos : n-i ≠ 0 := by omega
        apply Nat.le_antisymm
        · by_contra! excess
          have q : p^(a+1) ∣ n-i := (prime.pow_dvd_iff_le_factorization pos).mpr excess
          have impossible := Nat.dvd_sub plus q
          rw [show n+1-(n-i)=i+1 by omega] at impossible
          exact Nat.pow_succ_factorization_not_dvd (by omega : i+1≠0) prime impossible
        · apply (prime.pow_dvd_iff_le_factorization pos).mp
          have q : p^a ∣ i+1 := (prime.pow_dvd_iff_le_factorization (by omega : i+1 ≠ 0)).mpr le_rfl
          have common := (pow_dvd_pow p (Nat.le_succ a)).trans plus
          simpa only [show n+1-(i+1)=n-i by omega] using Nat.dvd_sub common q
      _ = (k+1).factorial.factorization p := by
        rw [← prod_range_add_one_eq_factorial (k+1),
          Nat.factorization_prod_apply (g:=fun i : ℕ => i+1) (fun i _ => Nat.succ_ne_zero i)]

/-- Starts which pass the simple-cofactor test but lose a required carry
are negligible to every fixed inverse power of the logarithm. -/
def H1 : Prop :=
  ∀ k e A : ℕ, ∃ J : ℕ, ∀ N ≥ J, ∃ b : Finset ℕ,
    (A*(Nat.log 2 (N+2))^e)*b.card ≤ N ∧
    ∀ t < N,
    let s := k+1
    let n := Nat.lcm s.factorial (Nat.lcmUpto s * primorial (2*s))*(t+1)-1
    (∀ i ≤ k, ∀ p : ℕ, p.Prime → 2*s < p → (n-i).factorization p = 1 →
      p ∣ ((n-i)/p).centralBinom) →
    (∃ p : ℕ, p.Prime ∧ 2*s < p ∧
      ((Ico 1 (2*n+1)).filter (fun j => p^j ≤ 2*(n%p^j))).card <
      ∑ i ∈ range s, (n-i).factorization p) → t ∈ b

/-- The remaining frequency question. Only simple large prime divisors are
tested. Their cofactors need one Kummer carry, and any fixed log loss is allowed. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ e A : ℕ, ∀ J : ℕ, ∃ N ≥ J, ∃ S : Finset ℕ,
    S ⊆ range N ∧ N < (A*(Nat.log 2 (N+2))^e)*S.card ∧
    ∀ t ∈ S,
    let s := k+1
    let n := Nat.lcm s.factorial (Nat.lcmUpto s * primorial (2*s))*(t+1)-1
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → 2*s < p → (n-i).factorization p = 1 →
      p ∣ ((n-i)/p).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R1.H2 := by
  intro loss supply _ _ _ _ k
  let s := k+1
  let M := Nat.lcm s.factorial (Nat.lcmUpto s * primorial (2*s))
  obtain ⟨e,A,freq⟩ := supply k
  obtain ⟨J,scarce⟩ := loss k e A
  obtain ⟨N,late,S,inside,many,one⟩ := freq J
  obtain ⟨b,price,cover⟩ := scarce N late
  have outside : ¬ S ⊆ b := by
    intro sub
    exact (not_lt_of_ge ((Nat.mul_le_mul_left _ (card_le_card sub)).trans price)) many
  obtain ⟨t,ht,clean⟩ := not_subset.mp outside
  let n := M*(t+1)-1
  have wide : s < M := period_wide s (by dsimp [s]; omega)
  have room := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
  have start : k < n := by dsimp [n,s] at *; omega
  have anchor : M ∣ n+1 := by
    dsimp only [n]
    rw [Nat.sub_add_cancel (by omega)]
    exact dvd_mul_right _ _
  refine ⟨2*s,n,start,fun p => s.factorial.factorization p,?_,?_⟩
  · intro p prime small
    obtain ⟨dvd,eq⟩ := anchor_profile start prime small anchor
    exact ⟨dvd,eq.le⟩
  · intro p prime large
    by_contra! miss
    exact clean (cover t (mem_range.mp (inside ht)) (one t ht) ⟨p,prime,large,miss⟩)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R1_H2_R1
