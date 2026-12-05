import OMAReductions.R_oeis_a117339_R2_H2_R1_H1_R1

/-!
For equal odd seeds with 7-smooth sum at least 64, the pair at index two
or three already has a 7-smooth sum at most the original seed. Write the
seed as `q*t`, where `q` is its largest prime factor. The first update gives
`2*t`. For `q = 3` or `5`, the next update gives `t`. For `q = 7`, the next
sum is `9*t`; we distinguish its largest prime factor among `3`, `5`, and `7`.
-/

namespace OMA.A117339Diagonal
open OMA.S_oeis_a117339

def factorsLE (n k : ℕ) : Prop := ∀ p ∈ n.primeFactorsList, p ≤ k

def largest (n : ℕ) : ℕ := n.primeFactorsList.getLastD 1

lemma largest_eq_last {n : ℕ} (h : n.primeFactorsList ≠ []) :
    largest n = n.primeFactorsList.getLast h := by
  simp [largest, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]

lemma largest_mem {n : ℕ} (h : 1 < n) : largest n ∈ n.primeFactorsList := by
  rw [largest_eq_last ((Nat.primeFactorsList_ne_nil _).mpr h)]
  exact List.getLast_mem _

lemma factorsLE_largest (n : ℕ) : factorsLE n (largest n) := by
  intro p hp
  rw [largest_eq_last (List.ne_nil_of_mem hp)]
  exact (Nat.primeFactorsList_sorted n).pairwise.rel_getLast hp

lemma factorsLE_mono {n k l : ℕ} (h : factorsLE n k) (hkl : k ≤ l) : factorsLE n l :=
  fun p hp => (h p hp).trans hkl

lemma factorsLE_of_dvd {m n k : ℕ} (hn : 0 < n) (hd : m ∣ n) (h : factorsLE n k) : factorsLE m k := by
  intro p hp
  exact h p ((Nat.mem_primeFactorsList_iff_dvd (by omega : n ≠ 0) (Nat.prime_of_mem_primeFactorsList hp)).mpr ((Nat.dvd_of_mem_primeFactorsList hp).trans hd))

lemma factorsLE_self {n : ℕ} (hn : 0 < n) : factorsLE n n :=
  fun _ hp => Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactorsList hp)

lemma factorsLE_mul {u v k : ℕ} (hu : 0 < u) (hv : 0 < v) (h₁ : factorsLE u k) (h₂ : factorsLE v k) : factorsLE (u * v) k := by
  intro p hp
  exact ((Nat.mem_primeFactorsList_mul (by omega : u ≠ 0) (by omega : v ≠ 0)).mp hp).elim (h₁ p) (h₂ p)

lemma reduce_prime_times {p t : ℕ} (hp : p.Prime) (ht : 1 < t) (hb : factorsLE t p) :
    reduceSum (p * t) = t := by
  have hp2 := hp.two_le
  have hbound := factorsLE_mul hp.pos (by omega) (factorsLE_self hp.pos) hb
  have hprod : 1 < p * t := by nlinarith
  have hmem : p ∈ (p * t).primeFactorsList := (Nat.mem_primeFactorsList_iff_dvd (by omega) hp).mpr (dvd_mul_right _ _)
  have hl : largest (p * t) = p := le_antisymm (hbound _ (largest_mem hprod)) (factorsLE_largest _ _ hmem)
  change (if (p * t).Prime then p * t else (p * t) / largest (p * t)) = t
  rw [if_neg (Nat.not_prime_mul (by omega) (by omega)), hl]
  exact Nat.mul_div_cancel_left _ hp.pos

lemma odd_diagonal (x : ℕ) (hx : 0 < x) (ho : Odd x) (hs : factorsLE (x+x) 7)
    (hbig : 64 ≤ x+x) : ∃ i : ℕ, factorsLE (term x x i + term x x (i+1)) 7 ∧
      term x x i + term x x (i+1) ≤ x := by
  have hxB : factorsLE x 7 := factorsLE_of_dvd (by omega) (dvd_add (dvd_refl x) (dvd_refl x)) hs
  let q := largest x
  have hmem : q ∈ x.primeFactorsList := largest_mem (by omega)
  have hqprime := Nat.prime_of_mem_primeFactorsList hmem
  have hqle := hxB q hmem
  have hq2 : q ≠ 2 := by
    intro heq
    have hd := Nat.dvd_of_mem_primeFactorsList hmem
    rw [heq] at hd
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  have hqcases : q = 3 ∨ q = 5 ∨ q = 7 := by
    have hlow := hqprime.two_le
    interval_cases q <;> norm_num at *
  obtain ⟨t, hxt⟩ := Nat.dvd_of_mem_primeFactorsList hmem
  have ht : 1 < t := by by_contra! h; nlinarith
  have hbt : factorsLE t q := factorsLE_of_dvd hx (by rw [hxt]; exact dvd_mul_left _ _) (factorsLE_largest x)
  have hbt7 := factorsLE_mono hbt hqle
  have hbtwo : factorsLE (2*t) q :=
    factorsLE_mul (by decide) (by omega) (factorsLE_mono (factorsLE_self (by decide)) hqprime.two_le) hbt
  have z2 : term x x 2 = 2*t := by
    change reduceSum (x+x) = _
    rw [show x+x = q*(2*t) by rw [hxt]; ring]
    exact reduce_prime_times hqprime (by omega) hbtwo
  have z3eq : term x x 3 = reduceSum ((q+2)*t) := by
    change reduceSum (x + term x x 2) = _
    rw [z2, hxt]; congr 1; ring
  -- The first new term is twice x/q. Its successor depends only on the
  -- largest prime factor of (q+2)t.
  by_cases hq7 : q = 7
  · have z3base : term x x 3 = reduceSum (9*t) := by simpa [hq7] using z3eq
    let r := largest (9*t)
    have hrMem : r ∈ (9*t).primeFactorsList := largest_mem (by omega)
    have hrprime := Nat.prime_of_mem_primeFactorsList hrMem
    have h9 : factorsLE 9 7 := by
      have h3 : factorsLE 3 7 := factorsLE_mono (factorsLE_self (by decide)) (by decide)
      exact factorsLE_mul (u := 3) (v := 3) (by decide) (by decide) h3 h3
    have hrle := factorsLE_mul (by decide : 0<9) (by omega) h9 hbt7 _ hrMem
    have hr3 : 3 ≤ r := factorsLE_largest (9*t) 3 <|
      (Nat.mem_primeFactorsList_iff_dvd (by omega) (by decide : Nat.Prime 3)).mpr
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) t)
    have hrcases : r = 3 ∨ r = 5 ∨ r = 7 := by
      interval_cases r <;> norm_num at *
    have z3div : term x x 3 = (9*t)/r := by
      rw [z3base]; exact if_neg (Nat.not_prime_mul (by decide) (by omega))
    rcases hrcases with hr | hr
    · have z3 : term x x 3 = 3*t := by rw [z3div, hr]; omega
      refine ⟨2, ?_⟩
      change factorsLE (term x x 2 + term x x 3) 7 ∧ _
      have hsum : term x x 2 + term x x 3 = 5*t := by rw [z2,z3]; omega
      rw [hsum]; exact ⟨factorsLE_mul (by decide) (by omega) (factorsLE_mono (factorsLE_self (by decide)) (by decide)) hbt7, by rw [hxt,hq7]; omega⟩
    · have hrdiv : r ∣ t := by
        have hd := hrprime.dvd_mul.mp (Nat.dvd_of_mem_primeFactorsList hrMem)
        exact hd.resolve_left (by rcases hr with h|h <;> rw [h] <;> decide)
      obtain ⟨u, htu⟩ := hrdiv
      have hu : 0 < u := Nat.pos_of_mul_pos_left (show 0 < r * u by omega)
      have hbU : factorsLE u 7 := factorsLE_of_dvd (by omega) (by rw [htu]; exact dvd_mul_left _ _) hbt7
      have z3 : term x x 3 = 9*u := by
        rw [z3div, htu, show 9*(r*u) = (9*u)*r by ring, Nat.mul_div_cancel _ hrprime.pos]
      have z4eq : term x x 4 = reduceSum ((2*r+9)*u) := by
        change reduceSum (term x x 2 + term x x 3) = _
        rw [z2,z3,htu]; congr 1; ring
      have hlargePrime : (2*r+9).Prime := by rcases hr with h|h <;> rw [h] <;> decide
      -- With u=1, the next sum (19 or 23) is prime, so the recurrence keeps it.
      -- With u>1, dividing by that prime leaves exactly u.
      by_cases hu1 : u=1
      · have z4 : term x x 4 = 2*r+9 := by
          rw [z4eq, hu1, mul_one]; exact if_pos hlargePrime
        refine ⟨3, ?_⟩
        change factorsLE (term x x 3 + term x x 4) 7 ∧ term x x 3 + term x x 4 ≤ x
        rw [z3,z4,hxt,hq7,htu,hu1]
        rcases hr with h|h <;> rw [h]
        · exact ⟨factorsLE_mul (u := 4) (v := 7) (by decide) (by decide) (factorsLE_mono (factorsLE_self (by decide)) (by decide)) (factorsLE_self (by decide)), by decide⟩
        · have h2 : factorsLE 2 7 := factorsLE_mono (factorsLE_self (by decide)) (by decide)
          have h4 : factorsLE 4 7 := factorsLE_mono (factorsLE_self (by decide)) (by decide)
          have h8 : factorsLE 8 7 := factorsLE_mul (u := 2) (v := 4) (by decide) (by decide) h2 h4
          exact ⟨factorsLE_mul (u := 4) (v := 8) (by decide) (by decide) h4 h8, by decide⟩
      · have z4 : term x x 4 = u := z4eq.trans <| reduce_prime_times hlargePrime (by omega) (factorsLE_mono hbU (by omega))
        refine ⟨3, ?_⟩
        change factorsLE (term x x 3 + term x x 4) 7 ∧ term x x 3 + term x x 4 ≤ x
        rw [z3,z4,show 9*u+u=10*u by omega]
        have h10 : factorsLE 10 7 := factorsLE_mul (u := 2) (v := 5) (by decide) (by decide) (factorsLE_mono (factorsLE_self (by decide)) (by decide)) (factorsLE_mono (factorsLE_self (by decide)) (by decide))
        refine ⟨factorsLE_mul (by decide) hu h10 hbU, ?_⟩
        rw [hxt, hq7, htu]; rcases hr with h|h <;> rw [h] <;> omega
  · have hq35 : q = 3 ∨ q = 5 := by rcases hqcases with h|h|h <;> omega
    have hp : (q+2).Prime := by rcases hq35 with h|h <;> rw [h] <;> decide
    have z3 : term x x 3 = t := z3eq.trans (reduce_prime_times hp ht (factorsLE_mono hbt (by omega)))
    refine ⟨2, ?_⟩
    change factorsLE (term x x 2 + term x x 3) 7 ∧ term x x 2 + term x x 3 ≤ x
    rw [z2,z3,show 2*t+t = 3*t by omega]
    refine ⟨factorsLE_mul (by decide) (by omega) (factorsLE_mono (factorsLE_self (by decide)) (by decide)) hbt7, ?_⟩
    rw [hxt]; rcases hq35 with h|h <;> rw [h] <;> omega

end OMA.A117339Diagonal

theorem OMA.solution : OMA.R_oeis_a117339_R2_H2_R1_H1_R1.H2 :=
  OMA.A117339Diagonal.odd_diagonal
