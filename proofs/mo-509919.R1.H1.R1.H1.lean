import OMAReductions.R_mo_509919_R1_H1_R1

/-! Classification by the prime factors of a sum of smallest divisor squares. -/
-- Credit: @DTitovAI

open Nat

private theorem dvd_prime_mul_cases (p m d : ℕ) (hp : p.Prime) :
    d ∣ p * m ↔ d ∣ m ∨ ∃ e, e ∣ m ∧ p * e = d := by
  constructor
  · intro h
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    rcases (Nat.dvd_prime hp).mp hu with rfl | rfl
    · exact Or.inl (by simpa using hv)
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (h | ⟨e, he, rfl⟩)
    · exact h.trans ⟨p, mul_comm _ _⟩
    · exact mul_dvd_mul_left p he

private theorem dvd_two_primes (p q d : ℕ) (hp : p.Prime) (hq : q.Prime) :
    d ∣ p * q ↔ d = 1 ∨ d = p ∨ d = q ∨ d = p * q := by
  rw [dvd_prime_mul_cases p q d hp, Nat.dvd_prime hq]
  simp only [Nat.dvd_prime hq, or_and_right, exists_or, exists_eq_left, exists_eq_left', mul_one, eq_comm]
  tauto

private theorem dvd_three_primes (p q r d : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    d ∣ p * (q * r) ↔
      d = 1 ∨ d = p ∨ d = q ∨ d = r ∨
        d = p * q ∨ d = p * r ∨ d = q * r ∨ d = p * (q * r) := by
  rw [dvd_prime_mul_cases p (q * r) d hp, dvd_two_primes q r d hq hr]
  simp only [dvd_two_primes q r _ hq hr, or_and_right, exists_or, exists_eq_left, exists_eq_left',
    mul_one, eq_comm]
  tauto

private theorem sorted_divisors {n : ℕ} {l : List ℕ} (hn : n ≠ 0)
    (hs : l.SortedLT) (hm : ∀ d, d ∈ l ↔ d ∣ n) :
    n.divisors.sort = l := by
  apply (Finset.sortedLT_sort _).eq_of_mem_iff hs
  intro d
  rw [Finset.mem_sort, Nat.mem_divisors, and_iff_left hn, hm d]

private theorem prefix_bound (u v : List ℕ) (d n k : ℕ) (hd : n ≤ d ^ 2)
    (he : n = (((1 :: (u ++ d :: v)).take k).map (fun a => a ^ 2)).sum) :
    k ≤ u.length + 1 := by
  cases k with
  | zero => simp
  | succ k =>
    by_contra! hh
    have hu : u.length < k := by omega
    have hi : u.length < ((u ++ d :: v).take k).length := by
      simp only [List.length_take, List.length_append, List.length_cons]
      omega
    have hm : d ∈ (u ++ d :: v).take k := by
      refine List.mem_iff_getElem.mpr ⟨u.length, hi, ?_⟩
      simp [List.getElem_append_right]
    have hsq : d ^ 2 ∈ (((u ++ d :: v).take k).map (fun a => a ^ 2)) :=
      List.mem_map.mpr ⟨d, hm, rfl⟩
    have hsum := List.single_le_sum (fun a _ => Nat.zero_le a) _ hsq
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, one_pow] at he
    omega

private theorem not_dvd_one_add {p s : ℕ} (hp : 1 < p) (hs : p ∣ s) : ¬ p ∣ s + 1 := by
  intro h
  have h₁ : p ∣ 1 := by simpa using Nat.dvd_sub h hs
  have := Nat.le_of_dvd (by decide : 0 < 1) h₁
  omega

private theorem no_repeated_prime_equation {p q : ℕ} (_hp : 2 ≤ p) (hq : 2 ≤ q)
    (he : p ^ 2 * q = 1 + p ^ 2 + q ^ 2) : False := by
  have hc : (q - 1) * p ^ 2 = q ^ 2 + 1 := by
    rw [Nat.sub_mul, one_mul, mul_comm q, he]
    omega
  have hprod : (q - 1) * (q + 1) + 2 = q ^ 2 + 1 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  have hh : q - 1 ∣ (q - 1) * (q + 1) + 2 := by
    rw [hprod, ← hc]
    exact ⟨_, rfl⟩
  have hdiv : q - 1 ∣ 2 :=
    (Nat.dvd_add_iff_right (show q - 1 ∣ (q - 1) * (q + 1) from ⟨_, rfl⟩)).2 hh
  have hq₃ : q ≤ 3 := by
    have := Nat.le_of_dvd (by decide : 0 < 2) hdiv
    omega
  have hp5 : p * p = 5 := by
    interval_cases q <;> norm_num [pow_two, mul_add, mul_one] at he ⊢ <;> omega
  exact Nat.not_exists_sq (by decide : 2 * 2 < 5) (by decide : 5 < (2+1)*(2+1)) ⟨p, hp5⟩

private theorem no_three_square_equation {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (he : p * (q * r) = 1 + p^2 + q^2 + r^2) : False := by
  have hp2 := hp.two_le
  rcases hp.eq_two_or_odd with rfl | hpo
  · have he' : (2 : ℤ) * ((q : ℤ) * (r : ℤ)) = 1 + 2^2 + (q : ℤ)^2 + (r : ℤ)^2 := by
      exact_mod_cast he
    nlinarith only [he', sq_nonneg ((q : ℤ) - r)]
  · have hqo := hq.eq_two_or_odd.resolve_left (by omega)
    have hro := hr.eq_two_or_odd.resolve_left (by omega)
    have hm := congrArg (fun v : ℕ => v % 2) he
    simp [Nat.mul_mod, Nat.add_mod, Nat.pow_mod, hpo, hqo, hro] at hm

private theorem three_product_equation {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (he : p * (q * r) = 1 + p^2 + q^2 + (p*q)^2) :
    p * (q * r) = 130 := by
  have he' : p * (q * r) = (p^2 + 1) * (q^2 + 1) := he.trans (by ring)
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpq_div : p ∣ q^2 + 1 := by
    have h : p ∣ (p^2+1)*(q^2+1) := by rw [← he']; exact ⟨_, rfl⟩
    exact (hp.dvd_mul.mp h).resolve_left
      (not_dvd_one_add (by omega) (show p ∣ p^2 from dvd_pow_self p (by decide)))
  have hqp_div : q ∣ p^2 + 1 := by
    have h : q ∣ (p^2+1)*(q^2+1) := by
      rw [← he']
      exact ⟨p*r, by ring⟩
    exact (hq.dvd_mul.mp h).resolve_right
      (not_dvd_one_add (by omega) (show q ∣ q^2 from dvd_pow_self q (by decide)))
  obtain ⟨u, hu⟩ := hqp_div
  obtain ⟨v, hv⟩ := hpq_div
  have huv : r = u * v := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p * q)
    calc
      (p * q) * r = p * (q * r) := by ring
      _ = (p^2+1)*(q^2+1) := he'
      _ = (p*q)*(u*v) := by rw [hu, hv]; ring
  have hv₁ : v ≠ 1 := by
    intro h
    rw [h, mul_one] at hv
    have hq_sq : q ≤ q^2 := by simpa [pow_two] using Nat.mul_le_mul_left q (show 1 ≤ q by omega)
    omega
  have hu₁ : u = 1 := by
    rcases (Nat.dvd_prime hr).mp ⟨v, huv⟩ with h | h
    · exact h
    · exfalso
      apply hv₁
      apply Nat.eq_of_mul_eq_mul_left hr.pos
      rw [← h, mul_one, ← huv, h]
  rw [hu₁, mul_one] at hu
  have hp_eq : p = 2 := by
    rcases hp.eq_two_or_odd with h | hpo
    · exact h
    · have hqo := hq.eq_two_or_odd.resolve_left (by omega)
      have hm := congrArg (fun z : ℕ => z % 2) hu
      simp [Nat.add_mod, Nat.pow_mod, hpo, hqo] at hm
  subst p
  norm_num at hu
  subst q
  norm_num at he ⊢
  omega

open OMA.S_mo_509919

private theorem mul_gt_left {a b : ℕ} (ha : 0 < a) (hb : 1 < b) : a < a*b := by
  simpa using Nat.mul_lt_mul_of_pos_left hb ha

private theorem mul_ge_left {a b : ℕ} (hb : 0 < b) : a ≤ a*b := by
  simpa using Nat.mul_le_mul_left a hb

private theorem no_two_term_sum {a n : ℕ} (ha : 1 < a) (had : a ∣ n) :
    n ≠ 1 + a^2 := by
  intro h
  have hdiv : a ∣ a^2 + 1 := by rw [← add_comm 1, ← h]; exact had
  exact not_dvd_one_add ha (dvd_pow_self a (by decide : 2 ≠ 0)) hdiv

private theorem impossible_prime_power {p e k : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : p^e = sumSqSmallestDivisors k (p^e)) : False := by
  have hn0 : p^e ≠ 0 := (pow_pos hp.pos e).ne'
  unfold sumSqSmallestDivisors at h
  have h₁ : 1 ∈ (p^e).divisors.sort :=
    by rw [Finset.mem_sort]; exact Nat.mem_divisors.mpr ⟨one_dvd _, hn0⟩
  have hs := Finset.sortedLT_sort (p^e).divisors
  generalize hl : (p^e).divisors.sort = l at h h₁ hs
  cases l with
  | nil => simp at h₁
  | cons a tail =>
    have ha_mem : a ∈ (p^e).divisors := by
      rw [← Finset.mem_sort (r := (· ≤ ·)), hl]
      simp
    have ha_dvd := (Nat.mem_divisors.mp ha_mem).1
    have hap : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd (pow_pos hp.pos _)
    have ha_le : a ≤ 1 := by
      rcases List.mem_cons.mp h₁ with hh | hh
      · omega
      · exact ((List.pairwise_cons.mp hs.pairwise).1 1 hh).le
    have ha : a = 1 := by omega
    subst a
    have htail : ∀ d ∈ tail, p ∣ d := by
      intro d hd
      have hd₁ : 1 < d := (List.pairwise_cons.mp hs.pairwise).1 d hd
      have hd_mem : d ∈ (p^e).divisors := by
        rw [← Finset.mem_sort (r := (· ≤ ·)), hl]
        simp [hd]
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.mem_divisors.mp hd_mem).1
      rw [hj]
      apply dvd_pow_self p
      intro hj₀
      simp [hj₀] at hj
      omega
    cases k with
    | zero => exact hn0 (by simpa using h)
    | succ k =>
      let t := ((tail.take k).map (fun d => d^2)).sum
      have hsum : p ∣ t := by
        apply List.dvd_sum
        intro x hx
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
        exact (htail d (List.mem_of_mem_take hd)).trans (dvd_pow_self d (by decide : 2 ≠ 0))
      have h' : p^e = 1 + t := by
        simpa only [List.take_succ_cons, List.map_cons, List.sum_cons, one_pow] using h
      have hd : p ∣ t + 1 := by rw [← add_comm 1, ← h']; exact dvd_pow_self p he.ne'
      exact (not_dvd_one_add hp.one_lt hsum) hd

private theorem impossible_two_primes {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (h : p*q = sumSqSmallestDivisors k (p*q)) : False := by
  have hs : (p*q).divisors.sort = [1,p,q,p*q] := by
    refine sorted_divisors (mul_ne_zero hp.ne_zero hq.ne_zero) (List.IsChain.sortedLT ?_) ?_
    · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
      exact ⟨hp.one_lt, hpq, by simpa [mul_comm p q] using mul_gt_left hq.pos hp.one_lt⟩
    · intro d
      simp only [List.mem_cons, List.not_mem_nil, or_false, dvd_two_primes _ _ _ hp hq]
  have hbig : p*q ≤ q^2 := by
    simpa [pow_two] using Nat.mul_le_mul_right q hpq.le
  unfold sumSqSmallestDivisors at h
  rw [hs] at h
  have hk := prefix_bound [p] [p*q] q (p*q) k hbig h
  have hn := mul_ge_left (a := p) hq.pos
  have hp2 := hp.two_le
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k
  · simp at h
    omega
  · simp at h
    omega
  · exact no_two_term_sum hp.one_lt (show p ∣ p*q from ⟨q, rfl⟩) (by simpa using h)

private theorem impossible_prefix {a b d n k : ℕ} {v : List ℕ}
    (hn : 1 < n) (ha : 1 < a) (had : a ∣ n) (hd : n ≤ d^2)
    (hthree : n ≠ 1 + a^2 + b^2) (hs : n.divisors.sort = 1 :: a :: b :: d :: v)
    (h : n = sumSqSmallestDivisors k n) : False := by
  unfold sumSqSmallestDivisors at h
  rw [hs] at h
  have hk := prefix_bound [a,b] v d n k hd h
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k
  · simp at h
    omega
  · simp at h
    omega
  · exact no_two_term_sum ha had (by simpa using h)
  · exact hthree (by simpa [add_assoc] using h)

set_option maxHeartbeats 1000000 in
private theorem impossible_repeated_prime {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (h : p^2*q = sumSqSmallestDivisors k (p^2*q)) : False := by
  let n := p^2*q
  have hn0 : 0 < n := mul_pos (pow_pos hp.pos _) hq.pos
  have hp_sq_dvd : p ∣ p^2 := dvd_pow_self p (by decide)
  have hpD : p ∣ n := hp_sq_dvd.trans ⟨q, rfl⟩
  have hqD : q ∣ n := ⟨p^2, by dsimp [n]; ring⟩
  have hn : 1 < n := hp.one_lt.trans_le (Nat.le_of_dvd hn0 hpD)
  have hp_lt_sq : p < p^2 := by simpa [pow_two] using mul_gt_left hp.pos hp.one_lt
  have hp_lt_pq : p < p*q := mul_gt_left hp.pos hq.one_lt
  have hq_lt_pq : q < p*q := by simpa [mul_comm] using mul_gt_left hq.pos hp.one_lt
  have hpq_lt_n : p*q < n := by
    have hlt : p*q < (p*q)*p := mul_gt_left (mul_pos hp.pos hq.pos) hp.one_lt
    simpa [n, pow_two, mul_assoc, mul_left_comm, mul_comm] using hlt
  have hsq_lt_n : p^2 < n := mul_gt_left (pow_pos hp.pos _) hq.one_lt
  have hdvd (d : ℕ) : d ∣ n ↔ d = 1 ∨ d = p ∨ d = q ∨ d = p^2 ∨ d = p*q ∨ d = n := by
    have hm := dvd_three_primes p p q d hp hp hq
    simp only [n, pow_two] at * 
    rw [mul_assoc]
    rw [hm]
    simp only [← mul_assoc]
    tauto
  have hthree : n ≠ 1 + p^2 + q^2 := no_repeated_prime_equation hp.two_le hq.two_le
  have hPSq : q < p^2 → n ≤ (p^2)^2 := by
    intro hq'
    simpa only [n, pow_two] using Nat.mul_le_mul_left (p*p) (show q ≤ p*p by simpa [pow_two] using hq'.le)
  rcases lt_or_gt_of_ne hpq with hpq' | hqp
  · have hsq_ne : p^2 ≠ q := by
      intro he
      rw [← he, pow_two] at hq
      exact Nat.not_prime_mul hp.one_lt.ne' hp.one_lt.ne' hq
    rcases lt_or_gt_of_ne hsq_ne with hs_lt | hq_lt
    · have hs : n.divisors.sort = [1,p,p^2,q,p*q,n] := by
        refine sorted_divisors hn0.ne' (List.IsChain.sortedLT ?_) ?_
        · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
          exact ⟨hp.one_lt, hp_lt_sq, hs_lt, hq_lt_pq, hpq_lt_n⟩
        · intro d
          simp only [List.mem_cons, List.not_mem_nil, or_false, hdvd] <;> tauto
      have hbig : n ≤ q^2 := by
        simpa [n, pow_two] using Nat.mul_le_mul_right q (show p*p ≤ q by simpa [pow_two] using hs_lt.le)
      have htr : n ≠ 1 + p^2 + (p^2)^2 := by
        intro he
        have hdiv : p ∣ (p^2 + (p^2)^2) + 1 := by
          have he' : n = (p^2 + (p^2)^2) + 1 := he.trans (by ring)
          rwa [← he']
        have hsum := Nat.dvd_add hp_sq_dvd (hp_sq_dvd.trans (dvd_pow_self (p^2) (by decide : 2 ≠ 0)))
        exact (not_dvd_one_add hp.one_lt hsum) hdiv
      exact impossible_prefix hn hp.one_lt hpD hbig htr hs h
    · have hs : n.divisors.sort = [1,p,q,p^2,p*q,n] := by
        refine sorted_divisors hn0.ne' (List.IsChain.sortedLT ?_) ?_
        · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
          have hlt : p^2 < p*q := by
            simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hpq' hp.pos
          exact ⟨hp.one_lt, hpq', hq_lt, hlt, hpq_lt_n⟩
        · intro d
          simp only [List.mem_cons, List.not_mem_nil, or_false, hdvd]
      exact impossible_prefix hn hp.one_lt hpD (hPSq hq_lt) hthree hs h
  · have hs : n.divisors.sort = [1,q,p,p*q,p^2,n] := by
      refine sorted_divisors hn0.ne' (List.IsChain.sortedLT ?_) ?_
      · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
        have hlt : p*q < p^2 := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hqp hp.pos
        exact ⟨hq.one_lt, hqp, hp_lt_pq, hlt, hsq_lt_n⟩
      · intro d
        simp only [List.mem_cons, List.not_mem_nil, or_false, hdvd] <;> tauto
    have hbig : n ≤ (p*q)^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (by simpa [pow_two] using mul_ge_left (a := q) hq.pos)
    have htr : n ≠ 1 + q^2 + p^2 := by simpa only [add_right_comm 1] using hthree
    exact impossible_prefix hn hq.one_lt hqD hbig htr hs h

private theorem fourth_term_sum {a b c d n k : ℕ} {v : List ℕ}
    (hn : 1 < n) (ha : 1 < a) (had : a ∣ n) (hd : n ≤ d^2)
    (hthree : n ≠ 1 + a^2 + b^2) (hs : n.divisors.sort = 1 :: a :: b :: c :: d :: v)
    (h : n = sumSqSmallestDivisors k n) : n = 1 + a^2 + b^2 + c^2 := by
  unfold sumSqSmallestDivisors at h
  rw [hs] at h
  have hk := prefix_bound [a,b,c] v d n k hd h
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k
  · simp at h
    omega
  · simp at h
    omega
  · exact (no_two_term_sum ha had (by simpa using h)).elim
  · exact (hthree (by simpa [add_assoc] using h)).elim
  · simpa [add_assoc] using h

private theorem distinct_prime_product {p q r k : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (h : p*(q*r) = sumSqSmallestDivisors k (p*(q*r))) :
    p*(q*r) = 130 := by
  let n := p*(q*r)
  have hn0 : 0 < n := mul_pos hp.pos (mul_pos hq.pos hr.pos)
  have hpD : p ∣ n := ⟨q*r, rfl⟩
  have hn : 1 < n := hp.one_lt.trans_le (Nat.le_of_dvd hn0 hpD)
  have hdvd (d : ℕ) := dvd_three_primes p q r d hp hq hr
  have hq_lt_pq : q < p*q := by simpa [mul_comm] using mul_gt_left hq.pos hp.one_lt
  have hr_lt_pr : r < p*r := by simpa [mul_comm] using mul_gt_left hr.pos hp.one_lt
  have hpq_lt_pr : p*q < p*r := Nat.mul_lt_mul_of_pos_left hqr hp.pos
  have hpr_lt_qr : p*r < q*r := Nat.mul_lt_mul_of_pos_right hpq hr.pos
  have hqr_lt_n : q*r < n := by
    simpa [n, mul_comm] using mul_gt_left (mul_pos hq.pos hr.pos) hp.one_lt
  have hpq_ne : p*q ≠ r := by
    intro he
    rw [← he] at hr
    exact Nat.not_prime_mul hp.one_lt.ne' hq.one_lt.ne' hr
  have hthree : n ≠ 1+p^2+q^2 := by
    have hp_sq := Nat.pow_le_pow_left hpq.le 2
    have hq2 := hq.two_le
    have hmin : 2 * (q * (q+1)) ≤ n :=
      Nat.mul_le_mul hp.two_le (Nat.mul_le_mul_left q (Nat.succ_le_of_lt hqr))
    have hlt : 1+p^2+q^2 < 2 * (q*(q+1)) := by nlinarith only [hp_sq, hq2]
    exact (hlt.trans_le hmin).ne'
  rcases lt_or_gt_of_ne hpq_ne with hab | hba
  · have hs : n.divisors.sort = [1,p,q,p*q,r,p*r,q*r,n] := by
      refine sorted_divisors hn0.ne' (List.IsChain.sortedLT ?_) ?_
      · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
        exact ⟨hp.one_lt, hpq, hq_lt_pq, hab, hr_lt_pr, hpr_lt_qr, hqr_lt_n⟩
      · intro d
        simp only [List.mem_cons, List.not_mem_nil, or_false, n, hdvd] <;> tauto
    have hbig : n ≤ r^2 := by
      simpa [n, pow_two, mul_assoc] using Nat.mul_le_mul_right r hab.le
    exact three_product_equation hp hq hr hpq (fourth_term_sum hn hp.one_lt hpD hbig hthree hs h)
  · have hs : n.divisors.sort = [1,p,q,r,p*q,p*r,q*r,n] := by
      refine sorted_divisors hn0.ne' (List.IsChain.sortedLT ?_) ?_
      · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
        exact ⟨hp.one_lt, hpq, hqr, hba, hpq_lt_pr, hpr_lt_qr, hqr_lt_n⟩
      · intro d
        simp only [List.mem_cons, List.not_mem_nil, or_false, n, hdvd] <;> tauto
    have hbig : n ≤ (p*q)^2 := by
      simpa [n, pow_two, mul_assoc] using Nat.mul_le_mul_left (p*q) hba.le
    exact (no_three_square_equation hp hq hr hpq hqr
      (fourth_term_sum hn hp.one_lt hpD hbig hthree hs h)).elim

theorem OMA.solution : OMA.R_mo_509919_R1_H1_R1.H1 := by
  intro n k hlength _ h
  by_cases hn : n = 0
  · exact Or.inl hn
  have hprod := Nat.prod_primeFactorsList hn
  have hs := (Nat.primeFactorsList_sorted n).pairwise
  have hp := fun d hd => Nat.prime_of_mem_primeFactorsList (n := n) (p := d) hd
  generalize hl : n.primeFactorsList = l at hlength hprod hs hp
  match l with
  | [] =>
    exact Or.inr (Or.inl (by simpa using hprod.symm))
  | [p] =>
    have hP := hp p (by simp)
    have he : p = n := by simpa using hprod
    rw [← he] at h ⊢
    exact (impossible_prime_power (e := 1) hP (by decide) (by simpa using h)).elim
  | [p,q] =>
    have hP := hp p (by simp)
    have hQ := hp q (by simp)
    have hle : p ≤ q := (List.pairwise_cons.mp hs).1 q (by simp)
    have he : p*q = n := by simpa using hprod
    rw [← he] at h ⊢
    rcases hle.lt_or_eq with hlt | rfl
    · exact (impossible_two_primes hP hQ hlt h).elim
    · exact (impossible_prime_power (e := 2) hP (by decide) (by simpa [pow_two] using h)).elim
  | [p,q,r] =>
    have hP := hp p (by simp)
    have hQ := hp q (by simp)
    have hR := hp r (by simp)
    have hpq : p ≤ q := (List.pairwise_cons.mp hs).1 q (by simp)
    have hqr : q ≤ r := (List.pairwise_cons.mp ((List.pairwise_cons.mp hs).2)).1 r (by simp)
    have he : p*(q*r) = n := by simpa using hprod
    rw [← he] at h ⊢
    rcases hpq.lt_or_eq with hpq' | rfl <;> rcases hqr.lt_or_eq with hqr' | rfl
    · exact Or.inr (Or.inr (distinct_prime_product hP hQ hR hpq' hqr' h))
    · exact (impossible_repeated_prime hQ hP hpq'.ne.symm
        (by simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using h)).elim
    · exact (impossible_repeated_prime hP hR hqr'.ne
        (by simpa [pow_two, mul_assoc] using h)).elim
    · exact (impossible_prime_power (e := 3) hP (by decide)
        (by simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h)).elim
  | _ :: _ :: _ :: _ :: _ =>
    simp at hlength <;> omega
