import FormalConjectures.Arxiv.«1207.5099».SubprimeFibonacci

-- Reduction Arxiv.1207.5099.conjecture.R1
-- Credit: @perturbedmuffin

/-!
# Prime steps and odd composite steps

The potential a+2b is preserved by even composite steps, grows by at most
a factor of two at a prime sum, and is at most 5/6 of its previous value
at an odd composite sum. Four such contractions pay for one prime step. The
hypotheses ask for this balance at arbitrarily late prefixes of injective
trajectories starting just after a prime sum.
-/

namespace OMA.R_Arxiv_1207_5099_conjecture_R1

open Arxiv.«1207.5099»

/-- Frequency balance from an increasing prime-ending seed with even first term. -/
def H1 : Prop :=
  ∀ a p : ℕ, 0 < a → a < p → p.Prime → a % 2 = 0 →
    let state := fun i : ℕ => (step^[i]) (a, p)
    Function.Injective state → ∀ N : ℕ, ∃ k ≥ N,
      4 * ((Finset.range k).filter
        (fun i => ((state i).1 + (state i).2).Prime)).card ≤
      ((Finset.range k).filter (fun i =>
        ¬ ((state i).1 + (state i).2).Prime ∧ ((state i).1 + (state i).2) % 2 = 1)).card

/-- Frequency balance from an increasing prime-ending seed with odd first term. -/
def H2 : Prop :=
  ∀ a p : ℕ, 0 < a → a < p → p.Prime → a % 2 = 1 →
    let state := fun i : ℕ => (step^[i]) (a, p)
    Function.Injective state → ∀ N : ℕ, ∃ k ≥ N,
      4 * ((Finset.range k).filter
        (fun i => ((state i).1 + (state i).2).Prime)).card ≤
      ((Finset.range k).filter (fun i =>
        ¬ ((state i).1 + (state i).2).Prime ∧ ((state i).1 + (state i).2) % 2 = 1)).card

private def weight (s : ℕ × ℕ) : ℕ := s.1 + 2 * s.2

private def stateSum (s : ℕ × ℕ) : ℕ := s.1 + s.2

private def primeCount (s : ℕ × ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => (stateSum ((step^[i]) s)).Prime)).card

private def compositeCount (s : ℕ × ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i =>
    ¬ (stateSum ((step^[i]) s)).Prime ∧ stateSum ((step^[i]) s) % 2 = 1)).card

theorem count_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.range (n+1)).filter P).card =
      ((Finset.range n).filter P).card + if P n then 1 else 0 := by
  rw [Finset.range_add_one]
  by_cases hn : P n <;> simp [Finset.filter_insert, hn]

theorem step_weight_bounds (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    let V := x + 2 * y
    let W := (step (x, y)).1 + 2 * (step (x, y)).2
    if (x + y).Prime then W ≤ 2 * V
    else if (x + y) % 2 = 1 then 6 * W ≤ 5 * V
    else W = V := by
  dsimp only
  have hsum : ¬ x + y < 2 := by omega
  by_cases hp : (x + y).Prime
  · simp only [if_pos hp, step, subprimePart, if_neg hsum]
    omega
  · by_cases ho : (x + y) % 2 = 1
    · have hm₂ : 2 ≤ (x + y).minFac := (Nat.minFac_prime (by omega)).two_le
      have hmne : (x + y).minFac ≠ 2 := by
        intro heq
        have hd : 2 ∣ x + y := (Nat.minFac_eq_two_iff _).mp heq
        omega
      have hm₃ : 3 ≤ (x + y).minFac := by omega
      have hdiv : 3 * ((x + y) / (x + y).minFac) ≤ x + y := calc
        3 * ((x + y) / (x + y).minFac) ≤
            (x + y).minFac * ((x + y) / (x + y).minFac) :=
          Nat.mul_le_mul_right _ hm₃
        _ = x + y := Nat.mul_div_cancel' (Nat.minFac_dvd _)
      simp only [if_neg hp, if_pos ho, step, subprimePart, if_neg hsum]
      omega
    · have hd : 2 ∣ x + y := by omega
      have hm : (x + y).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr hd
      simp only [if_neg hp, if_neg ho, step, subprimePart, if_neg hsum, hm]
      omega

theorem step_positive (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    0 < (step (x, y)).1 ∧ 0 < (step (x, y)).2 := by
  refine ⟨hy, ?_⟩
  change 0 < subprimePart (x + y)
  have hsum : ¬ x + y < 2 := by omega
  by_cases hp : (x + y).Prime
  · simp only [subprimePart, if_neg hsum, if_pos hp]
    omega
  · simp only [subprimePart, if_neg hsum, if_neg hp]
    exact Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos _)


theorem iterate_positive
    (s : ℕ × ℕ) (hs₁ : 0 < s.1) (hs₂ : 0 < s.2) (n : ℕ) :
    0 < ((step^[n]) s).1 ∧ 0 < ((step^[n]) s).2 := by
  induction n with
  | zero => exact ⟨hs₁, hs₂⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_positive _ _ ih.1 ih.2

theorem weight_ledger
    (s : ℕ × ℕ) (hs₁ : 0 < s.1) (hs₂ : 0 < s.2) (n : ℕ) :
    6 ^ compositeCount s n * weight ((step^[n]) s) ≤
      2 ^ primeCount s n * 5 ^ compositeCount s n * weight s := by
  induction n with
  | zero => simp [primeCount, compositeCount]
  | succ n ih =>
    let u := (step^[n]) s
    let p := primeCount s n
    let c := compositeCount s n
    have hP : primeCount s (n+1) = p + if (stateSum u).Prime then 1 else 0 :=
      count_succ _ _
    have hC : compositeCount s (n+1) = c +
        if ¬ (stateSum u).Prime ∧ stateSum u % 2 = 1 then 1 else 0 :=
      count_succ _ _
    have hp := iterate_positive s hs₁ hs₂ n
    have hloc :
        if (stateSum u).Prime then weight (step u) ≤ 2 * weight u
        else if stateSum u % 2 = 1 then 6 * weight (step u) ≤ 5 * weight u
        else weight (step u) = weight u :=
      step_weight_bounds u.1 u.2 hp.1 hp.2
    change 6^c * weight u ≤ 2^p * 5^c * weight s at ih
    rw [hP, hC, Function.iterate_succ_apply']
    by_cases hprime : (stateSum u).Prime
    · simp only [hprime, if_true, not_true_eq_false, false_and, if_false, Nat.add_zero] at hloc ⊢
      calc
        6^c * weight (step u) ≤ 6^c * (2 * weight u) := Nat.mul_le_mul_left _ hloc
        _ = 2 * (6^c * weight u) := by ring
        _ ≤ 2 * (2^p * 5^c * weight s) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ring
    · by_cases hodd : stateSum u % 2 = 1
      · simp only [hprime, hodd, if_false, not_false_eq_true, true_and, if_true, Nat.add_zero] at hloc ⊢
        calc
          6^(c+1) * weight (step u) = 6^c * (6 * weight (step u)) := by rw [pow_succ]; ring
          _ ≤ 6^c * (5 * weight u) := Nat.mul_le_mul_left _ hloc
          _ = 5 * (6^c * weight u) := by ring
          _ ≤ 5 * (2^p * 5^c * weight s) := Nat.mul_le_mul_left _ ih
          _ = _ := by rw [pow_succ]; ring
      · simp only [hprime, hodd, if_false, not_false_eq_true, true_and, Nat.add_zero] at hloc ⊢
        simpa only [u, hloc] using ih

theorem balanced_factors (p c : ℕ) (h : 4 * p ≤ c) : 2^p * 5^c ≤ 6^c := by
  let r := c - 4*p
  have hc : c = 4*p+r := by dsimp [r]; omega
  have hp : (2 * 5^4 : ℕ)^p ≤ (6^4 : ℕ)^p := by
    exact Nat.pow_le_pow_left (by norm_num) _
  have hr : (5 : ℕ)^r ≤ (6 : ℕ)^r := by
    exact Nat.pow_le_pow_left (by decide) _
  calc
    2^p * 5^c = (2 * 5^4)^p * 5^r := by rw [hc, pow_add, pow_mul, mul_pow]; ring
    _ ≤ (6^4)^p * 6^r := Nat.mul_le_mul hp hr
    _ = 6^c := by rw [hc, pow_add, pow_mul]

theorem weight_le_of_balance {p c V W : ℕ}
    (h : 6^c * W ≤ 2^p * 5^c * V) (hc : 4 * p ≤ c) : W ≤ V := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 6^c)
  exact h.trans (Nat.mul_le_mul_right _ (balanced_factors p c hc))

theorem periodic_of_often_bounded (s : ℕ × ℕ) (B : ℕ)
    (h : ∀ K : ℕ, ∃ n ≥ K, ((step^[n]) s).1 + 2 * ((step^[n]) s).2 ≤ B) :
    EventuallyPeriodic s := by
  let t : ℕ → ℕ := Nat.rec (h 0).choose (fun _ n => (h (n + 1)).choose)
  have htlt : StrictMono t := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (h (t k + 1)).choose_spec.1
  have htb (k : ℕ) : ((step^[t k]) s).1 + 2 * ((step^[t k]) s).2 ≤ B := by
    cases k with
    | zero => exact (h 0).choose_spec.2
    | succ k => exact (h (t k + 1)).choose_spec.2
  let f (k : ℕ) : Fin (B + 1) × Fin (B + 1) :=
    (⟨((step^[t k]) s).1, by have := htb k; omega⟩,
      ⟨((step^[t k]) s).2, by have := htb k; omega⟩)
  have cycle {a b : ℕ} (hab : a < b) (he : f a = f b) : EventuallyPeriodic s := by
    have hab' := htlt hab
    refine ⟨t a, t b - t a, by omega, ?_⟩
    change (step^[t b - t a]) ((step^[t a]) s) = (step^[t a]) s
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab'.le]
    exact Prod.ext (congrArg (fun p : Fin (B + 1) × Fin (B + 1) => p.1.val) he.symm)
      (congrArg (fun p : Fin (B + 1) × Fin (B + 1) => p.2.val) he.symm)
  obtain ⟨a, b, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact cycle hab he
  · exact cycle hba he.symm


theorem periodic_of_repeat (s : ℕ × ℕ) {a b : ℕ} (hab : a < b)
    (h : (step^[a]) s = (step^[b]) s) : EventuallyPeriodic s := by
  refine ⟨a, b-a, by omega, ?_⟩
  change (step^[b-a]) ((step^[a]) s) = (step^[a]) s
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
  exact h.symm

theorem periodic_of_tail (s : ℕ × ℕ) (t : ℕ) (h : EventuallyPeriodic ((step^[t]) s)) :
    EventuallyPeriodic s := by
  obtain ⟨m,p,hp,hm⟩ := h
  exact ⟨m+t,p,hp,by simpa only [Function.iterate_add_apply] using hm⟩

theorem periodic_prime_seed (h1 : H1) (h2 : H2) (a p : ℕ)
    (ha : 0 < a) (hap : a < p) (hp : p.Prime) : EventuallyPeriodic (a,p) := by
  by_contra h
  have hinj : Function.Injective (fun i : ℕ => (step^[i]) (a,p)) := by
    intro m n he
    by_contra! hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact h (periodic_of_repeat (a,p) hlt he)
    · exact h (periodic_of_repeat (a,p) hgt he.symm)
  have hb : ∀ N : ℕ, ∃ k ≥ N, 4 * primeCount (a,p) k ≤ compositeCount (a,p) k := by
    rcases Nat.mod_two_eq_zero_or_one a with he | ho
    · exact h1 a p ha hap hp he hinj
    · exact h2 a p ha hap hp ho hinj
  apply h (periodic_of_often_bounded (a,p) (weight (a,p)) ?_)
  intro N
  obtain ⟨k,hk,heat⟩ := hb N
  exact ⟨k,hk,weight_le_of_balance (weight_ledger (a,p) ha hp.pos k) heat⟩

theorem main : H1 → H2 → type_of% @Arxiv.«1207.5099».conjecture := by
  intro h1 h2 x y hx hy
  let s := (x,y)
  by_cases hprime : ∃ k : ℕ, (stateSum ((step^[k]) s)).Prime
  · obtain ⟨k,hk⟩ := hprime
    let u := (step^[k]) s
    have hpos := iterate_positive s hx hy k
    have hu : 0 < u.1 := hpos.1
    have htail : (step^[k+1]) s = (u.2,u.1+u.2) := by
      rw [Function.iterate_succ_apply']
      exact Prod.ext rfl (subprime_part_of_prime hk)
    apply periodic_of_tail s (k+1)
    rw [htail]
    exact periodic_prime_seed h1 h2 u.2 (u.1+u.2) hpos.2 (by omega) hk
  · have hzero (k : ℕ) : primeCount s k = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro i _ hi
      exact hprime ⟨i,hi⟩
    apply periodic_of_often_bounded s (weight s)
    intro N
    refine ⟨N,le_rfl,weight_le_of_balance (weight_ledger s hx hy N) ?_⟩
    simp [hzero]

end OMA.R_Arxiv_1207_5099_conjecture_R1
