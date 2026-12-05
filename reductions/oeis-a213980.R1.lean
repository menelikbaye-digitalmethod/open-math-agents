import OMAStatements.S_oeis_a213980
import Mathlib

namespace OMA.R_oeis_a213980_R1

open ArithmeticFunction OMA.S_oeis_a213980

/-- Write N as a common multiple of 1,...,K+1 with all the quotients minus one prime. -/
def H1 : Prop := ∀ K B : ℕ, ∃ N : ℕ, B < N ∧ ∀ d : ℕ, 1 ≤ d → d ≤ K+1 →
    ∃ q : ℕ, q.Prime ∧ N = d*(q+1)

/-- The number of prime factors with multiplicity stays bounded on each individual orbit. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ K : ℕ, ∀ i : ℕ, cardFactors (f^[i] n) ≤ K

/-- With N = (K+1)! t the linear forms in the first hypothesis are admissible.
Choosing t to be a multiple of the tested prime makes each form minus one modulo it. -/
lemma no_fixed_prime {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∃ t : ℕ, ∀ d : ℕ, 1 ≤ d → d ≤ K+1 → ¬ p ∣ ((K+1).factorial / d)*t-1 := by
  refine ⟨p, ?_⟩
  intro d hd hl bad
  let A := (K+1).factorial / d
  have hdv := Nat.dvd_factorial hd hl
  have ha : 0<A := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hdv) hd
  have pos : 1 ≤ A*p := Nat.mul_pos ha hp.pos
  have hdiff : p ∣ A*p-1 := bad
  have hprod : p ∣ (A*p-1)+1 := by rw [Nat.sub_add_cancel pos]; exact dvd_mul_left _ _
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hdiff).mpr hprod)

lemma omega_lt {d : ℕ} (hd : 0<d) : cardFactors d < d := by
  have h := List.pow_card_le_prod d.primeFactorsList 2
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rw [Nat.prod_primeFactorsList hd.ne'] at h
  exact d.primeFactorsList.length.lt_two_pow_self.trans_le h

/-- No jump with at most K prime factors can cross this prime from below. -/
lemma barrier {K N : ℕ} (hN : 2<N) (forms : ∀ d : ℕ, 1 ≤ d → d ≤ K+1 →
    ∃ q : ℕ, q.Prime ∧ N=d*(q+1)) :
    (N-1).Prime ∧ ∀ y : ℕ, y<N → cardFactors y ≤ K → f y < N := by
  obtain ⟨p,hp,he⟩ := forms 1 (by decide) (by omega)
  have htop : N-1=p := by omega
  refine ⟨htop ▸ hp, ?_⟩
  intro y hy hK
  by_cases far : y+K ≤ N
  · unfold f
    omega
  let d := N-y
  have hd : 0<d := by dsimp [d]; omega
  obtain ⟨q,hq,eq⟩ := forms d hd (by dsimp [d]; omega)
  have hm : y=d*q := by rw [Nat.mul_add_one] at eq; dsimp [d] at *; omega
  have ov := cardFactors_mul hd.ne' hq.ne_zero
  rw [cardFactors_apply_prime hq, ← hm] at ov
  have := omega_lt hd
  unfold f
  dsimp [d] at *
  omega

/-- Boundedness is necessary, since a prime is a fixed point. -/
lemma necessary (hit : ∀ n : ℕ, 2≤n → ∃ i : ℕ, (f^[i] n).Prime) : H2 := by
  intro n hn
  obtain ⟨j,hp⟩ := hit n hn
  let p := f^[j] n
  have fixp : f p = p := by
    unfold f
    rw [cardFactors_apply_prime (show p.Prime from hp)]
    omega
  refine ⟨(Finset.range j).sup (fun i => cardFactors (f^[i] n)) + 1, ?_⟩
  intro i
  by_cases hij : i<j
  · exact (Finset.le_sup (f := fun i => cardFactors (f^[i] n)) (Finset.mem_range.mpr hij)).trans
      (Nat.le_succ _)
  · obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
    rw [hs, Nat.add_comm j s, Function.iterate_add_apply]
    change cardFactors (f^[s] p) ≤ _
    rw [Function.iterate_fixed fixp, cardFactors_apply_prime (show p.Prime from hp)]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213980.main := by
  intro blocks bounded n hn
  obtain ⟨K,hK⟩ := bounded n hn
  obtain ⟨N,hN,cells⟩ := blocks K n
  obtain ⟨_,closed⟩ := barrier (by omega : 2<N) cells
  have upper (i : ℕ) : f^[i] n < N := by
    induction i with
    | zero => exact hN
    | succ i ih => rw [Function.iterate_succ_apply']; exact closed _ ih (hK i)
  by_contra! avoids
  have inc (i : ℕ) : n+i ≤ f^[i] n := by
    induction i with
    | zero => simp
    | succ i ih =>
      have pos := cardFactors_pos_iff_one_lt.mpr (show 1 < f^[i] n by omega)
      have ne : cardFactors (f^[i] n) ≠ 1 := fun h => avoids i (cardFactors_eq_one_iff_prime.mp h)
      rw [Function.iterate_succ_apply']
      change n + (i+1) ≤ f^[i] n + cardFactors (f^[i] n) - 1
      omega
  have := upper N
  have := inc N
  omega

end OMA.R_oeis_a213980_R1
