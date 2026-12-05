import OMAStatements.S_oeis_a331784

/-!
Gus Wiseman's prime-index conjecture for A331784 and A331912 (OEIS, 2020).
H1 counts positive integers whose marked prime factors, counted with multiplicity,
number at most one. H2 counts them with distinct factors. A prime is marked
exactly when its own prime index belongs to the set being counted.
Both rules uniquely specify the registered sets. Each contains all primes.
We invert the inclusive count at the offset-one nth term by comparing the
iterated logarithms of x and x/log(log x).
-/
namespace OMA.R_oeis_a331784_R1

open OMA.S_oeis_a331784 Filter Asymptotics
open scoped Classical Topology Asymptotics

private theorem bound (c : ℕ → Finset ℕ → ℕ) {k N} (h : k ∈ build c N) :
    0 < k ∧ k ≤ N := by
  induction N with
  | zero => simp [build] at h
  | succ n ih =>
    simp only [build] at h
    split at h
    · rcases Finset.mem_insert.mp h with rfl | h
      · omega
      · have := ih h; omega
    · have := ih h; omega

private theorem stable (c : ℕ → Finset ℕ → ℕ) {k N} (h : k ≤ N) :
    k ∈ build c N ↔ 0 < k ∧ k ∈ build c k := by
  induction N with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [build]
  | succ n ih =>
    by_cases he : k = n + 1
    · subst k; simp
    · have hh : k ≤ n := by omega
      conv_lhs => rw [build]
      split <;> simp [he, ih hh]

private theorem accept (c : ℕ → Finset ℕ → ℕ) (n : ℕ) :
    (0 < n+1 ∧ n+1 ∈ build c (n+1)) ↔ c (n+1) (build c n) ≤ 1 := by
  have hh : n+1 ∉ build c n := fun h => by have := bound c h; omega
  rw [build]
  split <;> simp_all

private theorem idx_eq (p : ℕ) (hp : p.Prime) :
    p.primeCounting = Nat.count Nat.Prime p + 1 := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, hp]

private theorem idx_lt (p : ℕ) (hp : p.Prime) : p.primeCounting < p := by
  have h := Nat.add_two_le_nth_prime (Nat.count Nat.Prime p)
  rw [Nat.nth_count hp] at h
  rw [idx_eq p hp]
  omega

private theorem idx_inj {u v : ℕ} (hu : u.Prime) (hv : v.Prime)
    (h : u.primeCounting = v.primeCounting) : u = v := by
  rw [idx_eq u hu, idx_eq v hv] at h
  exact Nat.count_injective hu hv (by omega)

theorem fixed_mult (n : ℕ) : P1 n ↔ 0 < n ∧ (n.primeFactorsList.filter (fun p => P1 p.primeCounting)).length ≤ 1 := by
  classical
  cases n with
  | zero => simp [P1]
  | succ k =>
    rw [P1, accept]
    simp only [Nat.zero_lt_succ, true_and, cnt1, List.filter_map, List.length_map]
    apply iff_of_eq
    congr 2
    apply List.filter_congr
    intro p hp
    have h := (idx_lt p (Nat.prime_of_mem_primeFactorsList hp)).trans_le
      (Nat.le_of_mem_primeFactorsList hp)
    have hh : p.primeCounting ∈ build cnt1 k ↔ P1 p.primeCounting :=
      stable cnt1 (by omega)
    by_cases hmem : p.primeCounting ∈ build cnt1 k
    · simp [Function.comp_apply, hmem, hh.mp hmem]
    · simp [Function.comp_apply, hmem, mt hh.mpr hmem]

theorem fixed_distinct (n : ℕ) : P2 n ↔ 0 < n ∧ (n.primeFactors.filter (fun p => P2 p.primeCounting)).card ≤ 1 := by
  classical
  cases n with
  | zero => simp [P2]
  | succ k =>
    rw [P2, accept]
    simp only [Nat.zero_lt_succ, true_and, cnt2, Finset.filter_image]
    rw [Finset.card_image_of_injOn]
    · apply iff_of_eq
      congr 2
      apply Finset.filter_congr
      intro p hp
      have h := (idx_lt p (Nat.prime_of_mem_primeFactors hp)).trans_le
        (Nat.le_of_mem_primeFactors hp)
      exact stable cnt2 (by omega)
    · intro u hu v hv he
      exact idx_inj (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hu).1)
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hv).1) he

theorem primes_mult {p : ℕ} (hp : p.Prime) : P1 p := by
  classical
  apply (fixed_mult p).2
  refine ⟨hp.pos, ?_⟩
  rw [Nat.primeFactorsList_prime hp]
  exact (List.length_filter_le ..).trans (by simp)

theorem primes_distinct {p : ℕ} (hp : p.Prime) : P2 p := by
  classical
  apply (fixed_distinct p).2
  refine ⟨hp.pos, ?_⟩
  exact (Finset.card_filter_le ..).trans (by simp [hp.primeFactors])

private theorem agree_prime {P Q : ℕ → Prop} {n p : ℕ}
    (h : ∀ m < n, P m ↔ Q m) (hp : p ∈ n.primeFactorsList) :
    P p.primeCounting ↔ Q p.primeCounting := by
  have hp' := Nat.prime_of_mem_primeFactorsList hp
  have h1 := Nat.add_two_le_nth_prime (Nat.count Nat.Prime p)
  rw [Nat.nth_count hp'] at h1
  have h2 := Nat.le_of_mem_primeFactorsList hp
  apply h
  change Nat.count Nat.Prime (p+1) < n
  rw [Nat.count_succ, if_pos hp']
  omega

theorem unique_mult (P : ℕ → Prop)
    (h : ∀ n, P n ↔ 0 < n ∧ (n.primeFactorsList.filter (fun p => P p.primeCounting)).length ≤ 1) : P = P1 := by
  classical
  funext n
  apply propext
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [h n, fixed_mult n]
    suffices he : (n.primeFactorsList.filter (fun p => P p.primeCounting)).length =
        (n.primeFactorsList.filter (fun p => P1 p.primeCounting)).length by rw [he]
    congr 1
    apply List.filter_congr
    intro p hp
    have eqv := agree_prime ih hp
    by_cases hP : P p.primeCounting
    · simp [hP, eqv.mp hP]
    · simp [hP, mt eqv.mpr hP]

theorem unique_distinct (P : ℕ → Prop)
    (h : ∀ n, P n ↔ 0 < n ∧ (n.primeFactors.filter (fun p => P p.primeCounting)).card ≤ 1) : P = P2 := by
  classical
  funext n
  apply propext
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [h n, fixed_distinct n]
    suffices he : (n.primeFactors.filter (fun p => P p.primeCounting)).card =
        (n.primeFactors.filter (fun p => P2 p.primeCounting)).card by rw [he]
    congr 1
    apply Finset.filter_congr
    intro p hp
    exact agree_prime ih (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)

private theorem log_scale :
    (fun x : ℝ => Real.log ((x:ℝ) / Real.log (Real.log x))) ~[atTop] Real.log := by
  have h := Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have h' := Real.isLittleO_log_id_atTop.comp_tendsto
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have little : (fun x : ℝ => Real.log (Real.log (Real.log x))) =o[atTop] Real.log :=
    h'.trans h
  apply (IsEquivalent.refl.sub_isLittleO little).congr_left
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0)] with x hx hl
  exact (Real.log_div hx.ne' hl.ne').symm

theorem inverse_asymptotic (P : ℕ → Prop) (inf : (Set.ofPred P).Infinite)
    (h : (fun x : ℕ => (Nat.count P (x+1) : ℝ)) ~[atTop] (fun x => (x:ℝ) / Real.log (Real.log x))) :
    (fun n : ℕ => (Nat.nth P (n-1) : ℝ)) ~[atTop]
      (fun n => (n:ℝ)*Real.log (Real.log n)) := by
  classical
  let t (n : ℕ) := Nat.nth P (n-1)
  have ht : Tendsto t atTop atTop :=
    (Nat.nth_strictMono inf).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  let u (n : ℕ) : ℝ := t n
  have hu : Tendsto u atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : (fun n : ℕ => (n:ℝ)) ~[atTop] (fun n => u n / Real.log (Real.log (u n))) := by
    apply (h.comp_tendsto ht).congr_left
    filter_upwards [eventually_ge_atTop 1] with n hn
    change (Nat.count P (Nat.nth P (n-1) + 1) : ℝ) = n
    rw [Nat.count_nth_succ_of_infinite inf]
    exact_mod_cast (by omega : n-1+1=n)
  have hs : Tendsto (fun n => u n / Real.log (Real.log (u n))) atTop atTop := he.tendsto_atTop hn
  have hl : (fun n : ℕ => Real.log n) ~[atTop] (fun n => Real.log (u n)) :=
    (he.log hs).trans (log_scale.comp_tendsto hu)
  have hll := hl.log (Real.tendsto_log_atTop.comp hu)
  apply (he.mul hll).symm.congr_left
  filter_upwards [(Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hu)).eventually_gt_atTop 0]
    with n hn
  change u n / Real.log (Real.log (u n)) * Real.log (Real.log (u n)) = u n
  exact div_mul_cancel₀ _ hn.ne'

theorem marked_prime_count (P : ℕ → Prop) (h0 : ¬P 0) (x : ℕ) :
    Nat.count (fun p => p.Prime ∧ P p.primeCounting) (x+1) = Nat.count P (x.primeCounting+1) := by
  classical
  induction x with
  | zero => simp [Nat.count_one, h0]
  | succ x ih =>
    rw [Nat.count_succ _ (x+1), ih]
    have hx : (x+1).primeCounting = x.primeCounting + (if (x+1).Prime then 1 else 0) :=
      Nat.count_succ Nat.Prime (x+1)
    by_cases hp : (x+1).Prime
    · simp only [hp, if_true] at hx
      rw [hx, Nat.count_succ P (x.primeCounting+1)]
      simp [hp]
    · simp [hx, hp]

theorem source_ratio
    (h1 : (fun x : ℕ => (Nat.count P1 (x+1) : ℝ)) ~[atTop] (fun x => (x:ℝ) / Real.log (Real.log x)))
    (h2 : (fun x : ℕ => (Nat.count P2 (x+1) : ℝ)) ~[atTop] (fun x => (x:ℝ) / Real.log (Real.log x))) :
    type_of% @OMA.S_oeis_a331784.main := by
  have i1 : (Set.ofPred P1).Infinite :=
    Nat.infinite_setOfPred_prime.mono (fun _ h => primes_mult h)
  have i2 : (Set.ofPred P2).Infinite :=
    Nat.infinite_setOfPred_prime.mono (fun _ h => primes_distinct h)
  have ab := (inverse_asymptotic P2 i2 h2).trans (inverse_asymptotic P1 i1 h1).symm
  have top : Tendsto a atTop atTop :=
    (Nat.nth_strictMono i1).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  apply (isEquivalent_iff_tendsto_one ?_).mp ab
  have h : Tendsto (fun n => (a n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp top
  exact h.eventually_ne_atTop 0

def H1 : Prop := ∀ P : ℕ → Prop,
  (∀ n : ℕ, P n ↔ 0 < n ∧
    (n.primeFactorsList.filter (fun p => P p.primeCounting)).length ≤ 1) →
  (fun x : ℕ => (Nat.count P (x+1) : ℝ)) ~[atTop]
    (fun x => (x:ℝ) / Real.log (Real.log x))

def H2 : Prop := ∀ P : ℕ → Prop,
  (∀ n : ℕ, P n ↔ 0 < n ∧
    (n.primeFactors.filter (fun p => P p.primeCounting)).card ≤ 1) →
  (fun x : ℕ => (Nat.count P (x+1) : ℝ)) ~[atTop]
    (fun x => (x:ℝ) / Real.log (Real.log x))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331784.main := by
  intro h₁ h₂
  exact source_ratio (h₁ P1 fixed_mult) (h₂ P2 fixed_distinct)

end OMA.R_oeis_a331784_R1
