import FormalConjectures.ErdosProblems.«647»
import Mathlib.Data.Finset.NatDivisors

/-! A refinement of the progression sieve for the fixed-window variant of Erdős problem 647. -/
-- Credit: @aptimass
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos647_erdos_647_variants_infinite_R2

open ArithmeticFunction.sigma

/-- One witness per width, with six prime tests and two more tests allowing
one extra factor of five. Only the remaining offsets require divisor counts. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ t : ℕ, K < t ∧
    (∀ j ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ((2520 / j) * t - 1).Prime) ∧
    (∀ j ∈ ({5, 10} : Finset ℕ), let q := (2520 / j) * t - 1
      q.Prime ∨ ∃ p : ℕ, p.Prime ∧ q = 5 * p) ∧
    ∀ j : ℕ, 0 < j → j < K → j ∉ ({1, 2, 3, 4, 5, 6, 10, 12} : Finset ℕ) →
      (2520 * t - j).divisors.card ≤ j + 2

/-- Removing every factor of five preserves the residue three modulo four.
Under either divisor budget, the remaining factor must be prime. -/
def H2 : Prop :=
  ∀ q c : ℕ, q % 4 = 3 → 6 ≤ c → c ≤ 7 →
    ((5 * q).divisors.card ≤ c ↔ q.Prime ∨ ∃ p : ℕ, p.Prime ∧ q = 5 * p)

private lemma mul_prime_bound (d : ℕ) {p : ℕ} (hp : p.Prime) :
    (d * p).divisors.card ≤ d.divisors.card * 2 := by
  rw [Nat.divisors_mul]
  have h := Finset.card_mul_le (s := d.divisors) (t := p.divisors)
  simpa [hp.divisors, hp.ne_one.symm] using h

lemma four_divisors {a b n : ℕ} (ha : 1 < a) (hb : 1 < b) (han : a < n)
    (hbn : b < n) (hab : a ≠ b) (da : a ∣ n) (db : b ∣ n) : 4 ≤ n.divisors.card := by
  have hn : n ≠ 0 := by omega
  have hs : ({1,a,b,n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [Nat.mem_divisors, *]
  simpa (disch := simp <;> omega) only [Finset.card_insert_of_notMem, Finset.card_singleton]
    using Finset.card_le_card hs

lemma prime_of_three_mod_four {n : ℕ} (hn : n % 4 = 3) (hc : n.divisors.card ≤ 3) :
    n.Prime := by
  by_contra hnp
  obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hnp
  have ha1 : 1 < a := by
    by_contra h
    interval_cases a <;> simp_all
  have hb1 : 1 < b := by
    by_contra h
    interval_cases b <;> simp_all
  have hne : a ≠ b := by
    rintro rfl
    rw [← hab, Nat.mul_mod] at hn
    have := Nat.mod_lt a (by decide : 0 < 4)
    interval_cases a % 4 <;> norm_num at hn
  have := four_divisors ha1 hb1 ha hb hne (hab ▸ dvd_mul_right a b) (hab ▸ dvd_mul_left b a)
  omega

lemma five_cofactor {q : ℕ} (hq : q % 4 = 3) (hc : (5*q).divisors.card ≤ 7) :
    q.Prime ∨ ∃ p : ℕ, p.Prime ∧ q = 5*p := by
  have hp : Nat.Prime 5 := by decide
  obtain ⟨e,b,hb,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : q ≠ 0) 5 (by decide)
  have hm : 5^e % 4 = 1 := by
    simpa [Nat.ModEq] using (show Nat.ModEq 4 5 1 by decide).pow e
  have hb3 : b % 4 = 3 := by simpa [he, Nat.mul_mod, hm] using hq
  have hcop := (hp.coprime_iff_not_dvd.mpr hb).pow_left (e+1)
  have he' : 5*q = 5^(e+1)*b := by rw [he, pow_succ]; ring
  rw [he', hcop.card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map,
    Finset.card_range] at hc
  have hbound : b.divisors.card ≤ 3 := by nlinarith
  have hbp := prime_of_three_mod_four hb3 hbound
  have hcard : b.divisors.card = 2 := by simp [hbp.divisors, hbp.ne_one.symm]
  rw [hcard] at hc
  have : e ≤ 1 := by omega
  interval_cases e
  · left; simpa [he] using hbp
  · exact Or.inr ⟨b,hbp,by simpa using he⟩

theorem cofactor_classification : H2 := by
  intro q c hq hlo hhi
  constructor
  · intro h
    exact five_cofactor hq (le_trans h hhi)
  · rintro (hp | ⟨p, hp, rfl⟩)
    · exact (mul_prime_bound 5 hp).trans ((by decide : (5 : ℕ).divisors.card * 2 ≤ 6).trans hlo)
    · rw [← Nat.mul_assoc]
      exact (mul_prime_bound 25 hp).trans ((by decide : (25 : ℕ).divisors.card * 2 ≤ 6).trans hlo)

private lemma six_bounds {j t : ℕ} (hj : j ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ))
    (hp : ((2520 / j) * t - 1).Prime) : (2520 * t - j).divisors.card ≤ j + 2 := by
  have htab : ∀ i ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ),
      i ∣ 2520 ∧ i.divisors.card * 2 ≤ i + 2 := by decide
  obtain ⟨hd, hc⟩ := htab j hj
  have he : j * ((2520 / j) * t - 1) = 2520 * t - j := by
    rw [Nat.mul_sub, ← Nat.mul_assoc, Nat.mul_div_cancel' hd, Nat.mul_one]
  rw [← he]
  exact (mul_prime_bound j hp).trans hc

/-- The tests at five and ten are individually exact along the progression. -/
lemma five_ten_iff (arith : H2) {j t : ℕ} (ht : 0 < t) (hj : j ∈ ({5, 10} : Finset ℕ)) :
    (2520 * t - j).divisors.card ≤ j + 2 ↔
      ((2520 / j) * t - 1).Prime ∨ ∃ p : ℕ, p.Prime ∧ (2520 / j) * t - 1 = 5 * p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl
  · change _ ↔ (504*t-1).Prime ∨ ∃ p : ℕ, p.Prime ∧ 504*t-1 = 5*p
    rw [show 2520*t-5 = 5*(504*t-1) by omega]
    exact arith _ 7 (by omega) (by decide) (by decide)
  · change _ ↔ (252*t-1).Prime ∨ ∃ p : ℕ, p.Prime ∧ 252*t-1 = 5*p
    have hc : Nat.Coprime 2 (5*(252*t-1)) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    rw [show 2520*t-10 = 2*(5*(252*t-1)) by omega, hc.card_divisors_mul,
      show (2 : ℕ).divisors.card = 2 by decide, ← arith _ 6 (by omega) (by decide) (by decide)]
    omega

theorem main : H1 → H2 → type_of% @Erdos647.erdos_647.variants.infinite := by
  intro candidates arith k
  apply Set.infinite_of_forall_exists_gt
  intro bound
  obtain ⟨t, ht, hp, h5, hr⟩ := candidates (max k bound)
  have hk := le_max_left k bound
  have hb := le_max_right k bound
  refine ⟨2520 * t, ?_, by omega⟩
  change (⨆ m : Set.Ioo (2520*t-k) (2520*t), (m : ℕ) + σ 0 m) ≤ 2520*t+2
  apply ciSup_le'
  rintro ⟨m, hlow, hhigh⟩
  change m + σ 0 m ≤ 2520*t+2
  rw [ArithmeticFunction.sigma_zero_apply]
  let j := 2520*t-m
  have hj : 0 < j := by dsimp [j]; omega
  have hjk : j < max k bound := by dsimp [j]; omega
  have hcount : (2520*t-j).divisors.card ≤ j+2 := by
    by_cases hs : j ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ)
    · exact six_bounds hs (hp j hs)
    by_cases hf : j ∈ ({5, 10} : Finset ℕ)
    · exact (five_ten_iff arith (by omega) hf).2 (h5 j hf)
    apply hr j hj hjk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs hf ⊢
    tauto
  rw [show 2520*t-j = m by dsimp [j]; omega] at hcount
  dsimp [j] at hcount
  omega

end OMA.R_Erdos647_erdos_647_variants_infinite_R2
