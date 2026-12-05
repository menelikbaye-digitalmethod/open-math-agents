import OMAStatements.S_oeis_a373487

namespace OMA.A373487Proof

open OMA.S_oeis_a373487

/-- The explicit list of primes below `114`. -/
def S : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113}

theorem filter_prime_eq (n : ℕ) (hn : n ≤ 113) :
    (Finset.range (n + 1)).filter Nat.Prime = S.filter (· ≤ n) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, S, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hpr⟩
    refine ⟨?_, by omega⟩
    have : p ≤ 113 := by omega
    interval_cases p <;> first | omega | (exfalso; norm_num at hpr)
  · rintro ⟨hp, hle⟩
    refine ⟨by omega, ?_⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> norm_num

theorem primorial_eq (n : ℕ) (hn : n ≤ 113) :
    primorial n = ∏ p ∈ S.filter (· ≤ n), p := by
  rw [primorial, filter_prime_eq n hn]

def X : ℕ := 559469993635709872356669612125495026320977730

theorem primorial_113 : primorial 113 = 31610054640417607788145206291543662493274686990 := by
  rw [primorial_eq 113 le_rfl]; decide

theorem primorial_le {m n : ℕ} (h : m ≤ n) : primorial m ≤ primorial n := by
  apply Nat.le_of_dvd (primorial_pos n)
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

theorem X_lt : X < primorial 113 := by
  rw [primorial_113]; decide

theorem digit_eq (p : ℕ) (hp : p ≤ 113) :
    digit p X = X / (∏ q ∈ S.filter (· ≤ p - 1), q) % p := by
  rw [digit, primorial_eq (p - 1) (by omega)]

theorem primorialExp_X : primorialExp X = 855523 := by
  unfold primorialExp
  rw [← Finset.prod_subset (s₁ := (Finset.range 114).filter Nat.Prime)]
  · rw [filter_prime_eq 113 le_rfl]
    rw [Finset.prod_congr rfl (fun p hp => by
      rw [digit_eq p (by simp only [Finset.mem_filter] at hp; exact hp.2)])]
    decide
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by unfold X at *; omega, hp.2⟩
  · intro p hp hnot
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hp hnot
    have h114 : 114 ≤ p := by
      by_contra h; exact hnot (by omega) hp.2
    have hdig : digit p X = 0 := by
      unfold digit
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le X_lt (primorial_le (by omega)))]
      simp
    rw [hdig, pow_zero]

theorem arithDeriv_855523 : arithDeriv 855523 = 27911 := by
  have h : (855523 : ℕ) = 113 ^ 2 * 67 := by norm_num
  have p113 : Nat.Prime 113 := by norm_num
  have p67 : Nat.Prime 67 := by norm_num
  have hpf : (855523 : ℕ).primeFactors = {113, 67} := by
    rw [h, Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_pow _ (by norm_num),
      p113.primeFactors, p67.primeFactors]
    rfl
  have hf : (855523 : ℕ).factorization = Finsupp.single 113 2 + Finsupp.single 67 1 := by
    rw [h, Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow,
      p113.factorization, p67.factorization]
    simp
  unfold arithDeriv
  rw [hpf, Finset.sum_pair (by norm_num), hf]
  simp

theorem digit_113 : digit 113 X = 2 := by
  rw [digit_eq 113 le_rfl]; decide

end OMA.A373487Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373487.main) := by
  intro h
  have hd : OMA.S_oeis_a373487.a327860 OMA.A373487Proof.X ∣ OMA.A373487Proof.X := by
    rw [OMA.S_oeis_a373487.a327860, OMA.A373487Proof.primorialExp_X,
      OMA.A373487Proof.arithDeriv_855523]
    unfold OMA.A373487Proof.X
    norm_num
  have h1 := h _ hd 113 (by norm_num)
  rw [OMA.A373487Proof.digit_113] at h1
  omega
