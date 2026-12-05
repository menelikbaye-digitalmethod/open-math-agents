import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4
import Mathlib.Data.Nat.Choose.Factorization

/-!
The forward product uses the factorial-square formulation of Erdős 727.
At primes above the window length only one shift contributes. The fixed-prime
exception estimate therefore upgrades the individual square tests to the whole
product. One copy pays for every denominator in the central-binomial recurrence.
The other copy survives at any endpoint inside the window, allowing the endpoint
to be selected after the starting index is known.
-/
namespace OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3

open Finset
open scoped Classical

/-- Positive upper density for the square test on individual forward shifts.
Primes up to the length of the window are omitted. -/
def H1 : Prop := ∀ L : ℕ, ∃ c : ℕ, ∀ A : ℕ, ∃ N > A,
    N < c * ((range N).filter (fun x => ∀ j < L, ∀ p : ℕ, p.Prime → L < p →
      2 * (x+j+1).factorization p ≤ x.centralBinom.factorization p)).card

/-- For any fixed finite initial segment of primes, the exceptional set where
the doubled valuation of a rising factorial exceeds the central-binomial
valuation has density zero. -/
def H2 : Prop := ∀ B L c : ℕ, ∃ A : ℕ, ∀ N > A,
    c * ((range N).filter (fun x => ∃ p ≤ B, p.Prime ∧
      x.centralBinom.factorization p < 2 * (∏ j ∈ range L, (x+j+1)).factorization p)).card ≤ N

lemma transport (x t : ℕ) :
    x.centralBinom ∣ (∏ j ∈ range t, (x+j+1)) * (x+t).centralBinom := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ, show x+t.succ = (x+t)+1 by omega, mul_assoc,
      Nat.succ_mul_centralBinom_succ]
    rw [mul_left_comm]
    exact dvd_mul_of_dvd_right ih _

lemma square_window (h₁ : H1) (h₂ : H2) (L : ℕ) :
    ∃ x : ℕ, (∏ j ∈ range L, (x+j+1)) ^ 2 ∣ x.centralBinom := by
  classical
  obtain ⟨c, hc⟩ := h₁ L
  obtain ⟨A, hA⟩ := h₂ L L c
  obtain ⟨N, hN, hmany⟩ := hc A
  specialize hA N hN
  obtain ⟨x, hx, hgood⟩ : ∃ x : ℕ,
      (∀ j < L, ∀ p : ℕ, p.Prime → L < p →
        2*(x+j+1).factorization p ≤ x.centralBinom.factorization p) ∧
      ¬ ∃ p ≤ L, p.Prime ∧
        x.centralBinom.factorization p < 2*(∏ j ∈ range L, (x+j+1)).factorization p := by
    by_contra! h
    apply (not_lt_of_ge (le_trans (Nat.mul_le_mul_left c (Finset.card_le_card ?_)) hA)) hmany
    intro x hm
    obtain ⟨hr, hg⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hr, h x hg⟩
  refine ⟨x, (Nat.factorization_le_iff_dvd (by positivity) (Nat.centralBinom_ne_zero _)).mp ?_⟩
  intro p
  rw [Nat.factorization_pow]
  change 2 * (∏ j ∈ range L, (x+j+1)).factorization p ≤ _
  by_cases hp : p.Prime
  · by_cases hL : p ≤ L
    · exact le_of_not_gt (fun hh => hgood ⟨p, hL, hp, hh⟩)
    · rw [Nat.factorization_prod_apply (fun j _ => by omega)]
      by_cases he : ∃ j < L, p ∣ x+j+1
      · obtain ⟨j, hj, hd⟩ := he
        rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
        · exact hx j hj p hp (by omega)
        · intro b hb hbj
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hd'
          have hb' := mem_range.mp hb
          have eqmod : (x+j+1) % p = (x+b+1) % p := by
            rw [Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_zero_of_dvd hd']
          have eq : j ≡ b [MOD p] := by
            apply Nat.ModEq.add_left_cancel' (x+1)
            simpa only [Nat.ModEq, show x+1+j = x+j+1 by omega,
              show x+1+b = x+b+1 by omega] using eqmod
          exact hbj (eq.eq_of_lt_of_lt (by omega) (by omega)).symm
      · rw [sum_eq_zero (fun j hj => Nat.factorization_eq_zero_of_not_dvd
            (fun h => he ⟨j, mem_range.mp hj, h⟩))]
        simp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R4.H2 := by
  intro h₁ h₂ k
  let M := ∏ p ∈ (Icc 1 (k+1)).filter Nat.Prime, p^(k+1)
  have hM : 0 < M := OMA.R_Erdos396_erdos_396_R4_H2_R4.primorial_pow_pos k
  let L := k+M
  obtain ⟨x, hs⟩ := square_window h₁ h₂ L
  let a := x+k+1
  let m := a / M + 1
  let n := m*M-1
  have hm : 1 ≤ m := Nat.succ_pos _
  have he : m*M = a-a%M+M := by
    dsimp [m]
    rw [Nat.add_mul, one_mul]
    have := Nat.mod_add_div a M
    rw [Nat.mul_comm M] at this
    omega
  have hr := Nat.mod_lt a hM
  have low : x+k < n := by dsimp [n]; dsimp [a] at *; omega
  have high : n ≤ x+L := by dsimp [n,L]; dsimp [a] at *; omega
  let t := n-x
  have ht : t ≤ L := by dsimp [t]; omega
  have hn : x+t = n := by dsimp [t]; omega
  let P := ∏ j ∈ range L, (x+j+1)
  let Q := ∏ j ∈ range t, (x+j+1)
  have hQ : Q ∣ P := prod_dvd_prod_of_subset _ _ _ (range_mono ht)
  have hQP : Q*P ∣ Q*n.centralBinom :=
    (Nat.mul_dvd_mul_right hQ P).trans (by
      rw [← pow_two]
      exact hs.trans (hn ▸ transport x t))
  have hP : P ∣ n.centralBinom := Nat.dvd_of_mul_dvd_mul_left
    (show 0 < Q by dsimp [Q]; positivity) hQP
  have hshift (i : ℕ) (hi : i ≤ k) : n-i ∣ P := by
    let j := n-i-x-1
    have hj : j < L := by dsimp [j]; omega
    have heq : x+j+1 = n-i := by dsimp [j]; omega
    exact heq ▸ (Finset.dvd_prod_of_mem (fun j => x+j+1) (mem_range.mpr hj))
  refine ⟨m, hm, (by change k < n; omega), ?_, ?_⟩
  · intro p hp _ hbig i hi hd
    change 2*n < p^2 at hbig
    change p ∣ n-i at hd
    have hpow : p^2 ∣ x.centralBinom := (pow_dvd_pow_of_dvd (hd.trans (hshift i hi)) 2).trans hs
    have hval := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero x)).mp hpow
    rw [Nat.centralBinom_eq_two_mul_choose] at hval
    have hub := Nat.factorization_choose_le_one (n := 2*x) (k := x) (p := p) (by omega : 2*x < p^2)
    omega
  · intro p _ _ _ i hi _
    exact (Nat.factorization_le_iff_dvd (show n-i ≠ 0 by omega)
      (Nat.centralBinom_ne_zero n)).mpr ((hshift i hi).trans hP) p

end OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3
