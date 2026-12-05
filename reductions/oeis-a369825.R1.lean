import OMAStatements.S_oeis_a369825
import Mathlib

/-!
# Prime entrances and their factorial bound in the greedy radical sequence

For Michael De Vlieger’s greedy sequence A369825, every prime p divides one of the first p! terms. At its first appearance after the two seeds, the term is exactly p times the current quotient. For each positive j < p, the history already contains the quotient times j. Thus prime factors enter in order. These are unconditional theorems about the registered sequence.

The conjecture concerns steps with quotient one. It remains to show that such a term contains some previously unseen prime factor. The reduction splits the outstanding task by showing that all earlier prime factors must already have appeared as terms, and that positive nonprimes below the next unseen prime must also have appeared. Together these conditions give a fresh factor. The sequence rule then forces both conclusions: the term is the least absent prime and divides no previous term.

For the effective bound, as long as p is absent the product radical divides (p-1)!. The greedy choice is smaller than p times its quotient, so every term is positive and strictly below p!. Distinctness makes p! such terms impossible. The source notes already describe the primorial pattern and the two mechanisms of prime entry. The contribution formalizes the new-prime mechanism and supplies the uniform first-appearance bound. Source: https://oeis.org/A369825 and https://oeis.org/A369825/a369825.txt .
-/

namespace OMA.PrimeEntrance

open UniqueFactorizationMonoid OMA.S_oeis_a369825

theorem member_dvd_product {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ∣ l.prod := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | hl
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hl) _

theorem member_le_sum {a : ℕ} {l : List ℕ} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | hl
    · simp
    · simpa using le_trans (ih hl) (Nat.le_add_left l.sum b)

theorem next_spec (l : List ℕ) (hq : 0 < quotient l) :
    IsLeast {m : ℕ | 0 < m ∧ quotient l ∣ m ∧ m ∉ l} (nextTerm l) := by
  let q := quotient l
  have hx : l.sum < q * (l.sum + 1) := by
    change 0 < q at hq
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (by simpa using Nat.mul_le_mul_right (l.sum+1) hq)
  have ex : ({m : ℕ | 0 < m ∧ quotient l ∣ m ∧ m ∉ l} : Set ℕ).Nonempty :=
    ⟨q * (l.sum + 1), by omega, dvd_mul_right _ _, fun hm => (Nat.not_le_of_lt hx) (member_le_sum hm)⟩
  exact ⟨Nat.sInf_mem ex, fun _ hm => Nat.sInf_le hm⟩

theorem quotient_properties (l : List ℕ) (hl : 2 ≤ l.length) (hprod : l.prod ≠ 0) :
    0 < quotient l ∧ quotient l ∣ radical l.prod := by
  have hi : l.length - 2 < l.length := by omega
  have hm : l[l.length - 2]! ∈ l := by
    rw [getElem!_pos l _ hi]
    exact List.getElem_mem hi
  have hd := radical_dvd_radical (member_dvd_product hm) hprod
  obtain ⟨c, hc⟩ := hd
  have hp := Nat.radical_pos l[l.length - 2]!
  have hpos := Nat.radical_pos l.prod
  have hn : 0 < c := by by_contra! hz; simp_all
  unfold quotient
  rw [hc, Nat.mul_div_cancel_left _ hp]
  exact ⟨hn, dvd_mul_left _ _⟩

/-- When a prime first divides the selected entry, its cofactor is exactly the
current quotient. Every smaller positive multiplier has already been used. -/
theorem first_prime_step (l : List ℕ) {p : ℕ} (hp : p.Prime)
    (hq : 0 < quotient l) (hdiv : quotient l ∣ l.prod)
    (fresh : ¬ p ∣ l.prod) (entry : p ∣ nextTerm l) :
    nextTerm l = quotient l * p ∧
    ∀ j, 0 < j → j < p → quotient l * j ∈ l := by
  obtain ⟨⟨hpos, ⟨k, hk⟩, _⟩, hmin⟩ := next_spec l hq
  have hpk : p ∣ k := (hp.dvd_mul.mp (hk ▸ entry)).resolve_left (fun h => fresh (h.trans hdiv))
  have kpos : 0 < k := by by_contra! hn; simp_all
  have hpmin : nextTerm l ≤ quotient l * p := by
    apply hmin
    exact ⟨Nat.mul_pos hq hp.pos, dvd_mul_right _ _,
      fun hm => fresh ((dvd_mul_left p (quotient l)).trans (member_dvd_product hm))⟩
  have heq : nextTerm l = quotient l * p :=
    Nat.le_antisymm hpmin (hk ▸ Nat.mul_le_mul_left _ (Nat.le_of_dvd kpos hpk))
  refine ⟨heq, fun j hj hjp => ?_⟩
  by_contra hn
  have hle := hmin (show quotient l * j ∈ {m : ℕ | 0 < m ∧ quotient l ∣ m ∧ m ∉ l} from
    ⟨Nat.mul_pos hq hj, dvd_mul_right _ _, hn⟩)
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hjp hq)) (heq ▸ hle)

end OMA.PrimeEntrance

namespace OMA.PrimeEntrance

open UniqueFactorizationMonoid OMA.S_oeis_a369825

theorem history_length (n : ℕ) : (history n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history, ih]

theorem history_next (n : ℕ) (hn : 2 ≤ n) :
    history (n+1) = history n ++ [nextTerm (history n)] := by
  simp [history, show n ≠ 0 by omega, show n ≠ 1 by omega]

theorem history_regular (n : ℕ) : (history n).prod ≠ 0 ∧ (history n).Nodup := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rcases n with _ | n
    · simp [history]
    rcases n with _ | n
    · simp [history]
    have hl : 2 ≤ (history (n+2)).length := by rw [history_length]; omega
    have hq := (quotient_properties _ hl ih.1).1
    obtain ⟨⟨ht, _, hnew⟩, _⟩ := next_spec _ hq
    rw [history_next _ (by omega)]
    exact ⟨by simpa [List.prod_append] using mul_ne_zero ih.1 (Nat.ne_of_gt ht),
      by
        simp [List.nodup_append]
        exact ⟨ih.2, fun _ ha e => hnew (e ▸ ha)⟩⟩

/-- At every new prime entrance all smaller primes have already appeared as
divisors; in particular the support cannot skip any prime. -/
theorem step_primes_in_order (n : ℕ) (hn : 2 ≤ n) {p : ℕ} (hp : p.Prime)
    (fresh : ¬ p ∣ (history n).prod) (entered : p ∣ (history (n+1)).prod) :
    a (n+1) = quotient (history n) * p ∧
      ∀ j, 0 < j → j < p → j ∣ (history n).prod := by
  have hl : 2 ≤ (history n).length := by simpa [history_length] using hn
  obtain ⟨hq, hd⟩ := quotient_properties _ hl (history_regular n).1
  have he := hp.dvd_mul.mp (show p ∣ (history n).prod * nextTerm (history n) by
    simpa [history_next n hn, List.prod_append] using entered)
  obtain ⟨ht, hb⟩ := first_prime_step _ hp hq (hd.trans radical_dvd_self) fresh (he.resolve_left fresh)
  refine ⟨?_, fun j hj hjp => (dvd_mul_left j _).trans (member_dvd_product (hb j hj hjp))⟩
  simpa [a, history_next n hn] using ht

/-- If a prime has appeared as a factor, every smaller positive integer already
divides the history product. This includes every smaller prime. -/
theorem support_downward (n : ℕ) {p j : ℕ} (hp : p.Prime)
    (hj : 0 < j) (hjp : j < p) (h : p ∣ (history n).prod) : j ∣ (history n).prod := by
  induction n with
  | zero => exact False.elim (hp.not_dvd_one (by simpa [history] using h))
  | succ n ih =>
    rcases n with _ | n
    · exact False.elim (hp.not_dvd_one (by simpa [history] using h))
    rcases n with _ | n
    · have hd : p ∣ 2 := by simpa [history] using h
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
      have : j = 1 := by omega
      simp [this]
    have hn : 2 ≤ n+2 := by omega
    have hdiv : (history (n+2)).prod ∣ (history (n+2+1)).prod := by
      rw [history_next _ hn, List.prod_append]
      exact dvd_mul_right _ _
    by_cases he : p ∣ (history (n+2)).prod
    · exact (ih he).trans hdiv
    · exact ((step_primes_in_order _ hn hp he h).2 j hj hjp).trans hdiv

end OMA.PrimeEntrance

namespace OMA.PrimeEntrance

open UniqueFactorizationMonoid OMA.S_oeis_a369825

theorem radical_before_prime (n : ℕ) {p : ℕ} (hp : p.Prime)
    (fresh : ¬ p ∣ (history n).prod) : radical (history n).prod ∣ (p-1).factorial := by
  apply (Nat.radical_dvd_iff (Nat.factorial_ne_zero _)).2
  intro q hq
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  have hlt : q < p := by
    rcases lt_trichotomy q p with h | rfl | h
    · exact h
    · exact (fresh hqd).elim
    · exact (fresh (support_downward n hqp hp.pos h hqd)).elim
  exact Nat.mem_primeFactors.mpr ⟨hqp, Nat.dvd_factorial hqp.pos (by omega), Nat.factorial_ne_zero _⟩

theorem entries_before_prime (n : ℕ) {p : ℕ} (hp : p.Prime)
    (fresh : ¬ p ∣ (history n).prod) :
    ∀ m ∈ history n, 0 < m ∧ m < p.factorial := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rcases n with _ | n
    · have hfac := Nat.self_le_factorial p
      have hp2 := hp.two_le
      simp [history]
      omega
    rcases n with _ | n
    · have hp2 := hp.two_le
      have hne : p ≠ 2 := by
        rintro rfl
        exact fresh (by decide)
      have hfac := Nat.self_le_factorial p
      simp [history]
      omega
    have hn : 2 ≤ n+2 := by omega
    have hprod : (history (n+2+1)).prod = (history (n+2)).prod * nextTerm (history (n+2)) := by
      simp [history_next _ hn, List.prod_append]
    rw [hprod] at fresh
    have hprev : ¬p ∣ (history (n+2)).prod := fun h => fresh (dvd_mul_of_dvd_left h _)
    have hterm : ¬p ∣ nextTerm (history (n+2)) := fun h => fresh (dvd_mul_of_dvd_right h _)
    obtain ⟨hq, hd⟩ := quotient_properties _ (by rw [history_length]; omega) (history_regular (n+2)).1
    obtain ⟨⟨htpos, _, _⟩, hmin⟩ := next_spec _ hq
    let Q := quotient (history (n+2))
    have cand : Q*p ∉ history (n+2) :=
      fun hm => hprev ((dvd_mul_left p Q).trans (member_dvd_product hm))
    have hle : nextTerm (history (n+2)) ≤ Q*p := hmin ⟨Nat.mul_pos hq hp.pos, dvd_mul_right _ _, cand⟩
    have hstrict : nextTerm (history (n+2)) < Q*p := lt_of_le_of_ne hle (fun e => hterm (e ▸ dvd_mul_left p Q))
    have hb : Q ≤ (p-1).factorial := Nat.le_of_dvd (Nat.factorial_pos _) (hd.trans (radical_before_prime _ hp hprev))
    have hfac : (p-1).factorial * p = p.factorial := by
      cases p with
      | zero => exact (hp.ne_zero rfl).elim
      | succ p => simp [Nat.factorial_succ, Nat.mul_comm]
    intro m hm
    rw [history_next _ hn, List.mem_append, List.mem_singleton] at hm
    rcases hm with h | rfl
    · exact ih hprev _ h
    · exact ⟨htpos, hfac ▸ lt_of_lt_of_le hstrict (Nat.mul_le_mul_right p hb)⟩

/-- Every prime occurs by a computable one-based index. No asymptotic
assumption on the distribution of values of the quotient is needed. -/
theorem every_prime_by_factorial {p : ℕ} (hp : p.Prime) : p ∣ (history p.factorial).prod := by
  by_contra fresh
  have hr := history_regular p.factorial
  have bound := entries_before_prime p.factorial hp fresh
  have hs : (history p.factorial).toFinset ⊆ Finset.Ico 1 p.factorial := by
    intro x hx
    exact Finset.mem_Ico.mpr (bound x (List.mem_toFinset.mp hx))
  have hc := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hr.2, history_length, Nat.card_Ico] at hc
  have := Nat.factorial_pos p
  omega

end OMA.PrimeEntrance

namespace OMA.PrimeEntrance

open UniqueFactorizationMonoid OMA.S_oeis_a369825

theorem history_snoc (n : ℕ) : history (n+1) = history n ++ [a (n+1)] := by
  simp [a, history]

theorem lookup_entry (n i : ℕ) (h : i < n) : (history n)[i]! = a (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hi : i < (history n ++ [a (n+1)]).length := by simp [history_length]; omega
    rw [history_snoc n, getElem!_pos (history n ++ [a (n+1)]) i hi]
    by_cases hlt : i < n
    · have hin : i < (history n).length := by simpa [history_length] using hlt
      rw [List.getElem_append_left hin]
      simpa [getElem!_pos (history n) i hin] using ih hlt
    · have : i = n := by omega
      subst i
      simp [List.getElem_append_right, history_length]

theorem entry_mem {n j : ℕ} (hj : 0 < j) (hn : j ≤ n) : a j ∈ history n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  have hi : j < n := by omega
  have hl : j < (history n).length := by simpa [history_length] using hi
  rw [← lookup_entry n j hi, getElem!_pos (history n) j hl]
  exact List.getElem_mem hl

theorem quotient_one {n : ℕ} (hn : 3 ≤ n)
    (hr : radical (a (n-2)) = radical (history (n-1)).prod) :
    quotient (history (n-1)) = 1 := by
  have hi : (n-1)-2 < n-1 := by omega
  have e := lookup_entry (n-1) ((n-1)-2) hi
  have hindex : n-1-2+1=n-2 := by omega
  rw [hindex] at e
  simp only [quotient, history_length, e, hr]
  exact Nat.div_self (Nat.radical_pos _)

/-- The residual condition just asks for any previously unseen prime factor.
The sequence rule then forces the exact prime, its minimality, and the absence
of all earlier multiples. -/
theorem direct_entry {n : ℕ} (hn : 3 ≤ n)
    (hr : radical (a (n-2)) = radical (history (n-1)).prod)
    (fresh : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ (history (n-1)).prod ∧ p ∣ a n) :
    IsLeast {p : ℕ | p.Prime ∧ p ∉ history (n-1)} (a n) ∧
      ∀ j : ℕ, 1 ≤ j → j < n → ¬ a n ∣ a j := by
  obtain ⟨p, hp, hf, he⟩ := fresh
  have hnn : 2 ≤ n-1 := by omega
  have hn' : n-1+1=n := by omega
  have hstep := step_primes_in_order (n-1) hnn hp hf
  have mem : a n ∈ history (n-1+1) := entry_mem (by omega) (by omega)
  obtain ⟨eq, _⟩ := hstep (he.trans (member_dvd_product mem))
  rw [hn',quotient_one hn hr, one_mul] at eq
  have hnext : a n = nextTerm (history (n-1)) := by
    conv_lhs => rw [← hn']
    simp [a, history_next _ hnn]
  obtain ⟨_, min⟩ := next_spec (history (n-1)) (by rw [quotient_one hn hr]; decide)
  refine ⟨⟨⟨eq ▸ hp, fun h => hf (eq ▸ member_dvd_product h)⟩, ?_⟩, ?_⟩
  · intro q hq
    rw [hnext]
    exact min ⟨hq.1.pos, by rw [quotient_one hn hr]; exact one_dvd _, hq.2⟩
  · intro j hj hjn hd
    rw [eq] at hd
    exact hf (hd.trans (member_dvd_product (entry_mem hj (by omega))))

end OMA.PrimeEntrance

namespace OMA.R_oeis_a369825_R1
open UniqueFactorizationMonoid OMA.S_oeis_a369825

/-- At a direct step, the primes that have occurred as factors have all
already occurred as terms. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n →
    radical (a (n-2)) = radical (history (n-1)).prod →
    ∀ p : ℕ, p.Prime → p ∣ (history (n-1)).prod → p ∈ history (n-1)

/-- The positive nonprimes below the next unseen prime factor have already
occurred at every direct step. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n →
    radical (a (n-2)) = radical (history (n-1)).prod →
    ∀ m : ℕ, 0 < m → ¬ m.Prime →
      (∀ p : ℕ, p.Prime → p ≤ m → p ∣ (history (n-1)).prod) → m ∈ history (n-1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369825.main := by
  intro h₁ h₂ n hn hr
  apply OMA.PrimeEntrance.direct_entry hn hr
  let l := history (n-1)
  have hq : quotient l = 1 := OMA.PrimeEntrance.quotient_one hn hr
  have hprev : 2 ≤ n-1 := by omega
  have hs : n-1+1=n := by omega
  have hnext : a n = nextTerm l := by
    conv_lhs => rw [← hs]
    simp [a, OMA.PrimeEntrance.history_next _ hprev, l]
  obtain ⟨⟨hpos, _, hnew⟩, min⟩ := OMA.PrimeEntrance.next_spec l (by rw [hq]; decide)
  by_contra! old
  by_cases prime : (a n).Prime
  · apply hnew
    rw [← hnext]
    exact h₁ n hn hr _ prime (by
      by_contra fresh
      exact old _ prime fresh (dvd_refl _))
  · apply hnew
    rw [← hnext]
    apply h₂ n hn hr _ (hnext ▸ hpos) prime
    intro p hp hle
    have hlt : p < a n := lt_of_le_of_ne hle (fun e => prime (e ▸ hp))
    apply OMA.PrimeEntrance.member_dvd_product
    by_contra hmissing
    have hb : nextTerm l ≤ p := min ⟨hp.pos, by rw [hq]; exact one_dvd _, hmissing⟩
    omega

end OMA.R_oeis_a369825_R1
