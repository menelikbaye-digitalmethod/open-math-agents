import OMAReductions.R_oeis_a117339_R2_H2_R1_H1_R1

/-!
Every pair of positive even seeds in OEIS A117339 eventually stabilizes.
For an even sum at least four, its largest prime factor still divides the
half-sum. The next entry is even and at most the mean of the two seeds.
We order adjacent pairs by their maximum, breaking ties by which entry
attains it. Each update of a nonfixed pair strictly decreases this rank.

An earlier proof by @thehalvo, posted in the A117339 project notes on
2026-11-30, also identifies the limiting constant as the 2-part of the gcd.
The rank argument here proves the stabilization needed for this hypothesis.
-/

namespace OMA.A117339Even

open OMA.S_oeis_a117339 OMA.R_oeis_a117339_R2

lemma even_reduce {s : ℕ} (h₁ : 4 ≤ s) (he : Even s) :
    0 < reduceSum s ∧ Even (reduceSum s) ∧ 2 * reduceSum s ≤ s := by
  have hdiv : 2 ∣ s := even_iff_two_dvd.mp he
  have hnot : ¬ s.Prime := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp hdiv
    omega
  have hfac := Nat.primeFactorsList_add_two (s - 2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ s), (Nat.minFac_eq_two_iff s).mpr hdiv] at hfac
  have hm : s.primeFactorsList.getLastD 1 ∈ (s / 2).primeFactorsList := by
    rw [hfac]
    cases hl : (s / 2).primeFactorsList with
    | nil => exact False.elim (((Nat.primeFactorsList_ne_nil _).mpr (by omega)) hl)
    | cons a l => simpa only [List.getLastD_cons] using (List.getLastD_mem_cons (l := l) (a := a))
  let p := s.primeFactorsList.getLastD 1
  have hp : 2 ≤ p := (Nat.prime_of_mem_primeFactorsList hm).two_le
  have hd : p ∣ s / 2 := Nat.dvd_of_mem_primeFactorsList hm
  have hsum : 2 * (s / 2) = s := Nat.mul_div_cancel' hdiv
  have hq : 0 < (s / 2) / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
  have heq : s / p = 2 * ((s / 2) / p) := by
    calc s / p = (2 * (s / 2)) / p := congrArg (· / p) hsum.symm
         _ = _ := Nat.mul_div_assoc 2 hd
  change 0 < (if s.Prime then s else s / p) ∧ _
  simp only [reduceSum, if_neg hnot]
  change 0 < s / p ∧ Even (s / p) ∧ 2 * (s / p) ≤ s
  refine ⟨by omega, ⟨(s / 2) / p, by omega⟩, ?_⟩
  calc 2 * (s / p) ≤ p * (s / p) := Nat.mul_le_mul_right _ hp
       _ ≤ s := Nat.mul_div_le s p

/-- For an averaging recurrence the three tie-breaking cases distinguish
which of the two most recent entries attains the maximum. -/
lemma averaging_step_decreases (a b c : ℕ) (hc : 2 * c ≤ a + b)
    (hn : ¬ (a = b ∧ c = b)) :
    3 * max b c + (if b = c then 2 else if b < c then 1 else 0) <
      3 * max a b + (if a = b then 2 else if a < b then 1 else 0) := by
  split_ifs <;> omega

lemma fixed_tail (a : ℕ) (h : reduceSum (a + a) = a) : ∀ n, term a a n = a := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (term a a n + term a a (n+1)) = a
    rwa [h₀, h₁]

lemma even_seeds_stabilize (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (ea : Even a) (eb : Even b) :
    ∃ i : ℕ, ∀ m ≥ i, term a b m = term a b i := by
  let rank (x y : ℕ) := 3 * max x y + (if x = y then 2 else if x < y then 1 else 0)
  have descent : ∀ r x y : ℕ, rank x y = r → 0 < x → 0 < y → Even x → Even y →
      ∃ i : ℕ, ∀ m ≥ i, term x y m = term x y i := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro x y hr hx hy ex ey
      let z := reduceSum (x + y)
      by_cases fixed : x = y ∧ z = y
      · obtain ⟨rfl, hz⟩ := fixed
        exact ⟨0, fun n _ => fixed_tail _ hz n⟩
      have hxy : 4 ≤ x + y := by
        obtain ⟨u, hu⟩ := ex
        obtain ⟨v, hv⟩ := ey
        omega
      obtain ⟨hz, ez, bound⟩ := even_reduce hxy (ex.add ey)
      have lower : rank y z < r := hr ▸ averaging_step_decreases x y z bound fixed
      obtain ⟨i, hi⟩ := ih _ lower y z rfl hy hz ey ez
      refine ⟨1+i, ?_⟩
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = 1+k := ⟨m-1, by omega⟩
      have eqn (k : ℕ) : term y z k = term x y (1+k) := shift x y 1 k
      rw [← eqn, ← eqn]
      exact hi k (by omega)
  exact descent _ a b rfl ha hb ea eb

end OMA.A117339Even

theorem OMA.solution : OMA.R_oeis_a117339_R2_H2_R1_H1_R1.H1 :=
  OMA.A117339Even.even_seeds_stabilize
