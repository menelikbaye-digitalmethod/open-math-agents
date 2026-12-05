import OMAStatements.S_oeis_a381240

-- Problem: oeis-a381240
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a381240.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A381240
open OMA.S_oeis_a381240

theorem prim_succ (s : ℕ) : A002110 (s + 1) = A002110 s * Nat.nth Nat.Prime s :=
  Finset.prod_range_succ _ _

theorem prim_pos (s : ℕ) : 0 < A002110 s :=
  Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)

theorem nth_strict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem prim_pf (s : ℕ) :
    (A002110 s).primeFactors = (Finset.range s).image (Nat.nth Nat.Prime) := by
  classical
  let t := (Finset.range s).image (Nat.nth Nat.Prime)
  have h : A002110 s = ∏ p ∈ t, p := by
    unfold A002110
    rw [Finset.prod_image (fun i _ j _ h => nth_strict.injective h)]
  rw [h, Nat.primeFactors_prod]
  rintro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact Nat.prime_nth_prime i

theorem prim_rad (s : ℕ) : rad (A002110 s) = A002110 s := by
  classical
  rw [rad, prim_pf, Finset.prod_image (fun i _ j _ h => nth_strict.injective h)]
  rfl

theorem prim_phi_succ (s : ℕ) :
    (A002110 (s + 1)).totient = (A002110 s).totient * (Nat.nth Nat.Prime s - 1) := by
  have hp := Nat.prime_nth_prime s
  have hn : ¬Nat.nth Nat.Prime s ∣ A002110 s := by
    intro h
    have hm := (Nat.mem_primeFactors.mpr ⟨hp, h, (prim_pos s).ne'⟩)
    rw [prim_pf] at hm
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_range.mp hi).ne (nth_strict.injective he)
  rw [prim_succ, Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hn).symm, Nat.totient_prime hp]

private def unitFactor (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

private theorem unit_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ unitFactor p := by
  have h : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_le
  have h' : (p : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  exact sub_nonneg.mpr h'

private theorem unit_mono {p t : ℕ} (hp : p.Prime) (h : p ≤ t) :
    unitFactor p ≤ unitFactor t := by
  unfold unitFactor
  apply sub_le_sub_left
  apply inv_anti₀
  · exact_mod_cast hp.pos
  · exact_mod_cast h

private theorem ratio_prod (n : ℕ) (hn : 0 < n) :
    (n.totient : ℚ) / n = ∏ p ∈ n.primeFactors, unitFactor p := by
  rw [Nat.totient_eq_mul_prod_factors, div_eq_iff (by exact_mod_cast hn.ne')]
  unfold unitFactor
  ring

private theorem prim_ratio (s : ℕ) :
    ((A002110 s).totient : ℚ) / A002110 s =
      ∏ i ∈ Finset.range s, unitFactor (Nat.nth Nat.Prime i) := by
  classical
  rw [ratio_prod _ (prim_pos _), prim_pf, Finset.prod_image]
  exact fun i _ j _ h => nth_strict.injective h

private theorem index_le_value {d : ℕ} (k : Fin d → ℕ) (hk : StrictMono k)
    (a : Fin d) : a.val ≤ k a := by
  cases d with
  | zero => exact Fin.elim0 a
  | succ d =>
    induction a using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ a ih =>
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hk Fin.castSucc_lt_succ))

private theorem ranked_le (t : Finset ℕ) (hpr : ∀ v ∈ t, Nat.Prime v)
    (i : Fin t.card) : Nat.nth Nat.Prime i ≤ t.orderEmbOfFin rfl i := by
  classical
  let e := t.orderEmbOfFin rfl
  have he (a : Fin t.card) : (e a).Prime := by
    apply hpr
    exact (t.orderIsoOfFin rfl a).property
  let k (a : Fin t.card) := Nat.count Nat.Prime (e a)
  have hki (a : Fin t.card) : Nat.nth Nat.Prime (k a) = e a := Nat.nth_count (he a)
  have hmono : StrictMono k := by
    intro a b hab
    apply (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
    rw [hki, hki]
    exact e.strictMono hab
  rw [← hki i]
  exact nth_strict.monotone (index_le_value k hmono i)

private theorem ranked_prod {M : Type*} [CommMonoid M] (t : Finset ℕ) (g : ℕ → M) :
    (∏ p ∈ t, g p) = ∏ a : Fin t.card, g (t.orderEmbOfFin rfl a) := by
  classical
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ t rfl]
  rw [Finset.prod_map]
  rfl

theorem prim_le_rad (n : ℕ) : A002110 n.primeFactors.card ≤ rad n := by
  classical
  rw [A002110, ← Fin.prod_univ_eq_prod_range, rad, ranked_prod n.primeFactors]
  apply Finset.prod_le_prod
  · exact fun _ _ => Nat.zero_le _
  · exact fun i _ => ranked_le _ (fun _ h => Nat.prime_of_mem_primeFactors h) i

private theorem prim_ratio_anti : Antitone fun s =>
    ∏ i ∈ Finset.range s, unitFactor (Nat.nth Nat.Prime i) := by
  apply antitone_nat_of_succ_le
  intro s
  rw [Finset.prod_range_succ]
  refine mul_le_of_le_one_right ?_ ?_
  · exact Finset.prod_nonneg fun i _ => unit_nonneg (Nat.prime_nth_prime i)
  · unfold unitFactor
    exact sub_le_self _ (by positivity)

theorem tot_ratio_le (n s : ℕ) (hn : 0 < n) (hs : n.primeFactors.card ≤ s) :
    ((A002110 s).totient : ℚ) / A002110 s ≤ (n.totient : ℚ) / n := by
  classical
  rw [prim_ratio, ratio_prod n hn]
  refine le_trans (prim_ratio_anti hs) ?_
  dsimp only
  rw [← Fin.prod_univ_eq_prod_range, ranked_prod n.primeFactors]
  apply Finset.prod_le_prod
  · exact fun i _ => unit_nonneg (Nat.prime_nth_prime _)
  · exact fun i _ => unit_mono (Nat.prime_nth_prime _) (ranked_le _ (fun _ h =>
      Nat.prime_of_mem_primeFactors h) i)

theorem prim_strict : StrictMono A002110 := by
  apply strictMono_nat_of_lt_succ
  intro s
  rw [prim_succ]
  exact lt_mul_of_one_lt_right (prim_pos _) (Nat.prime_nth_prime s).one_lt

theorem prim_record (s : ℕ) (hs : 1 < s) : IsRecordIndex (A002110 s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  refine ⟨prim_pos _, fun j hj hjR => ?_⟩
  have hr : j.primeFactors.card ≤ k := by
    by_contra! h
    have h1 := prim_strict.monotone h
    have h2 := prim_le_rad j
    have h3 : rad j ≤ j := Nat.le_of_dvd hj (Nat.prod_primeFactors_dvd j)
    omega
  let P := A002110 k
  let q := Nat.nth Nat.Prime k
  have hp : 0 < P := prim_pos _
  have hp' : 1 < P := by
    have h := prim_strict (show 0 < k by omega)
    simpa only [show A002110 0 = 1 by simp [A002110]] using h
  have hphi := Nat.totient_lt P hp'
  have hphi0 : 0 < P.totient := Nat.totient_pos.mpr hp
  have hq : 0 < q := (Nat.prime_nth_prime k).pos
  have hratio := (div_le_div_iff₀ (show (0:ℚ) < P by exact_mod_cast hp)
    (show (0:ℚ) < j by exact_mod_cast hj)).mp (tot_ratio_le j k hj hr)
  have hratio' : P.totient * j ≤ j.totient * P := by exact_mod_cast hratio
  have hdiff : (j-j.totient)*P ≤ j*(P-P.totient) := by
    zify [Nat.totient_le j, Nat.totient_le P] at *
    nlinarith
  have hj' : j < P*q := by simpa only [prim_succ] using hjR
  have hdiff' : (j-j.totient)*P < q*(P-P.totient)*P := by
    calc
      _ ≤ j*(P-P.totient) := hdiff
      _ < (P*q)*(P-P.totient) := Nat.mul_lt_mul_of_pos_right hj' (Nat.sub_pos_of_lt hphi)
      _ = _ := by ring
  have hsmall : j-j.totient < q*(P-P.totient) := Nat.lt_of_mul_lt_mul_right hdiff'
  have heq : q*(P-P.totient) + P.totient*(q-1) + P.totient = P*q := by
    zify [Nat.totient_le P, show 1 ≤ q by omega]
    ring
  rw [f, f, prim_rad, Nat.div_self (prim_pos _), Nat.divisors_one, Finset.card_singleton,
    prim_phi_succ, prim_succ]
  change j - j.totient - _ < P*q - P.totient*(q-1) - 1
  omega

end A381240

namespace A381240
open OMA.S_oeis_a381240

theorem phi_multiple {Q k : ℕ} (hm : 0 < Q*k) :
    (Q*k).totient ≤ k * Q.totient := by
  let g := fun p : ℕ => (1 : ℚ) - (p : ℚ)⁻¹
  have hs := Nat.primeFactors_mono (dvd_mul_right Q k) hm.ne'
  have hprod : (∏ p ∈ (Q*k).primeFactors, g p) ≤ ∏ p ∈ Q.primeFactors, g p := by
    apply Finset.prod_le_prod_of_subset_of_le_one hs
    · intro p hp
      have hp' : (1 : ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')
    · intro p _ _
      dsimp [g]
      exact sub_le_self _ (by positivity)
  have ht : (((Q*k).totient : ℕ) : ℚ) ≤ (k : ℚ)*Q.totient := by
    rw [Nat.totient_eq_mul_prod_factors (Q*k), Nat.totient_eq_mul_prod_factors Q]
    push_cast
    change (Q : ℚ)*k*_ ≤ k*((Q : ℚ)*_)
    calc
      _ ≤ ((Q : ℚ)*k)*(∏ p ∈ Q.primeFactors, g p) := by gcongr
      _ = _ := by ring
  exact_mod_cast ht

theorem competitor_bound {n Q : ℕ} (hQ : 1 < Q) (hn : Q < n) (hrad : rad Q = Q)
    (ht : n * Q.totient + n + Q * (Q - Q.totient - 1) ≤ n.totient * Q) :
    ¬ IsRecordIndex n := by
  let k := (n-1)/Q
  have hk : 0 < k := (Nat.div_pos (by omega) (by omega))
  have hm : 0 < Q*k := Nat.mul_pos (by omega) hk
  have hlt : Q*k < n := by
    have := Nat.mul_div_le (n-1) Q
    dsimp [k]
    omega
  have hgap : n ≤ Q*k + Q := by
    have h₁ := Nat.mod_add_div (n-1) Q
    have h₂ := Nat.mod_lt (n-1) (show 0 < Q by omega)
    dsimp [k]
    omega
  have hdiv : Q ∣ rad (Q*k) := by
    nth_rw 1 [← hrad]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (dvd_mul_right Q k) hm.ne')
  have hrle := Nat.le_of_dvd (show 0 < rad (Q*k) from
    Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp) hdiv
  have hτ : ((Q*k)/rad (Q*k)).divisors.card ≤ k := by
    calc
      _ ≤ (Q*k)/rad (Q*k) := Nat.card_divisors_le_self _
      _ ≤ (Q*k)/Q := Nat.div_le_div_left hrle (by omega)
      _ = k := Nat.mul_div_cancel_left _ (by omega)
  have hφ := phi_multiple hm
  let c := Q - Q.totient - 1
  have hφlt := Nat.totient_lt Q hQ
  have he : c + Q.totient + 1 = Q := by dsimp [c]; omega
  have hlow : k*c ≤ f (Q*k) := by
    unfold f
    apply Nat.le_sub_of_add_le
    apply Nat.le_sub_of_add_le
    nlinarith only [hτ, hφ, congrArg (k * ·) he]
  have hu : f n + n.totient ≤ n := by
    unfold f
    have := Nat.totient_le n
    omega
  have hhi : f n ≤ k*c := by
    apply Nat.le_of_mul_le_mul_right (c := Q) _ (by omega)
    change n * Q.totient + n + Q*c ≤ n.totient*Q at ht
    nlinarith only [Nat.mul_le_mul_right Q hu, Nat.mul_le_mul_right c hgap,
      congrArg (n * ·) he, ht]
  exact fun hr => (not_lt_of_ge (hhi.trans hlow)) (hr.2 (Q*k) hm hlt)

theorem next_bound (s : ℕ) : Nat.nth Nat.Prime (s+1) ≤ 2 * Nat.nth Nat.Prime s := by
  have hp := Nat.nth_mem_of_infinite (p := Nat.Prime) Nat.infinite_setOfPred_prime s
  obtain ⟨p, pp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul _ hp.ne_zero
  apply le_trans _ hhi
  by_contra! hf
  exact (not_lt_of_ge (Nat.le_nth_of_lt_nth_succ hf pp)) hlo

end A381240

namespace A381240
open OMA.S_oeis_a381240

theorem powerful_iff {n : ℕ} (hn : 0 < n) : Powerful n ↔ rad n ^ 2 ∣ n := by
  constructor
  · intro h
    unfold rad
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hne
      apply Nat.coprime_iff_isRelPrime.mp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hq' := Nat.prime_of_mem_primeFactors hq
      exact ((Nat.coprime_primes hp' hq').2 hne).pow_left 2 |>.pow_right 2
    · exact fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  · intro h p hp hpn
    have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
    have hd : p ∣ rad n := Finset.dvd_prod_of_mem id hm
    exact (pow_dvd_pow_of_dvd hd 2).trans h

def value (n : ℕ) : ℕ :=
  let r := rad n
  let u := n / r
  n - u * (∏ p ∈ n.primeFactors, (p - 1)) - u.divisors.card

theorem value_eq (n : ℕ) : value n = f n := by
  unfold f value
  rw [Nat.totient_eq_div_primeFactors_mul]
  rfl

def below (n m : ℕ) : Prop :=
  ∀ t : ℕ, m < t ↔ ∀ j : ℕ, 1 ≤ j → j < n → f j < t

theorem below_two : below 2 0 := by
  intro t
  have hf : f 1 = 0 := by simp [f]
  constructor
  · intro h j hj hj'
    obtain rfl : j = 1 := by omega
    simpa [hf] using h
  · intro h
    simpa [hf] using h 1 (by decide) (by decide)

theorem below_step {n m : ℕ} (hn : 1 ≤ n) (h : below n m) :
    below (n+1) (max m (value n)) := by
  intro t
  rw [max_lt_iff, value_eq, h t]
  constructor
  · rintro ⟨h₁,h₂⟩ j hj hlt
    rcases Nat.lt_or_ge j n with hl | hg
    · exact h₁ j hj hl
    · obtain rfl : j = n := by omega
      exact h₂
  · intro h₁
    exact ⟨fun j hj hj' => h₁ j hj (by omega), h₁ n hn (by omega)⟩

def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, m =>
    let v := value n
    decide ((m < v ∧ rad n ^ 2 ∣ n) ↔ n = 900 ∨ n = 1800) &&
      scan k (n+1) (max m v)

theorem scan_sound {k a m : ℕ} (ha : 1 ≤ a) (hm : below a m)
    (hc : scan k a m = true) {n : ℕ} (hl : a ≤ n) (hr : n < a+k) :
    (IsRecordIndex n ∧ Powerful n ↔ n=900 ∨ n=1800) := by
  induction k generalizing a m with
  | zero => omega
  | succ k ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases Nat.eq_or_lt_of_le hl with he | he
    · subst n
      rw [← hc.1, powerful_iff (by omega), value_eq, hm (f a)]
      simp [IsRecordIndex, ha]
    · exact ih (a:=a+1) (m:=max m (value a)) (by omega) (below_step ha hm) hc.2 (by omega) (by omega)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem small_check : scan 1998 2 0 = true := by decide +kernel

theorem small_case {n : ℕ} (hn : 1 < n) (h : n < 2000) :
    (IsRecordIndex n ∧ Powerful n ↔ n=900 ∨ n=1800) :=
  scan_sound (a:=2) (k:=1998) (m:=0) (by decide) below_two small_check hn h

def excluded (n : ℕ) : Bool :=
  match n with
  | 2700 => decide (value 2700 ≤ value 2640)
  | 3528 => decide (value 3528 ≤ value 3510)
  | 3600 => decide (value 3600 ≤ value 3570)
  | 4356 => decide (value 4356 ≤ value 4290)
  | 4500 => decide (value 4500 ≤ value 4410)
  | 44100 => decide (value 44100 ≤ value 43890)
  | 88200 => decide (value 88200 ≤ value 87780)
  | _ => false

set_option maxRecDepth 60000 in
theorem excluded_sound {n : ℕ} (h : excluded n = true) : ¬ IsRecordIndex n := by
  intro hr
  unfold excluded at h
  split at h <;> try simp only [decide_eq_true_eq, value_eq] at h
  all_goals first | exact (not_lt_of_ge h) (hr.2 _ (by decide) (by decide)) | cases h

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem three_check : ∀ d : Fin 70, d.val.primeFactors.card = 3 →
    ∀ u : Fin 6, let n := d.val^2*u.val
      2000 ≤ n → n < 4830 → rad n = d.val → excluded n = true := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem four_check : ∀ d : Fin 317, d.val.primeFactors.card = 4 →
    ∀ u : Fin 3, let n := d.val^2*u.val
      2000 ≤ n → n < 100000 → rad n = d.val → excluded n = true := by decide +kernel

end A381240

namespace A381240
open OMA.S_oeis_a381240

theorem prim_two_val : A002110 2 = 6 := by
  norm_num [A002110, Finset.prod_range_succ]

theorem prim_three_val : A002110 3 = 30 := by
  change A002110 (2+1) = 30
  rw [prim_succ, prim_two_val]
  norm_num

theorem prim_four_val : A002110 4 = 210 := by
  change A002110 (3+1) = 210
  rw [prim_succ, prim_three_val]
  norm_num

theorem prim_five_val : A002110 5 = 2310 := by
  change A002110 (4+1) = 2310
  rw [prim_succ, prim_four_val]
  norm_num

theorem phi_six_val : Nat.totient 6 = 2 := by rw [Nat.totient_eq_div_primeFactors_mul]; decide +kernel
theorem phi_thirty_val : Nat.totient 30 = 8 := by rw [Nat.totient_eq_div_primeFactors_mul]; decide +kernel
theorem phi_210_val : Nat.totient 210 = 48 := by rw [Nat.totient_eq_div_primeFactors_mul]; decide +kernel
theorem phi_2310_val : Nat.totient 2310 = 480 := by rw [Nat.totient_eq_div_primeFactors_mul]; decide +kernel

theorem threshold {n s : ℕ} (hn : 0 < n) (hr : n.primeFactors.card ≤ s)
    (hQ : 1 < A002110 (s+1)) (hQn : A002110 (s+1) < n)
    (ht : A002110 (s+1) * (A002110 (s+1) - (A002110 (s+1)).totient - 1) ≤
      n * ((A002110 s).totient - 1)) : ¬ IsRecordIndex n := by
  let P := A002110 s
  let Q := A002110 (s+1)
  let a := P.totient
  let b := Q.totient
  let q := Nat.nth Nat.Prime s
  have eQ : Q = P*q := prim_succ s
  have eb : b = a*(q-1) := prim_phi_succ s
  have hq : 0 < q := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime s).pos
  have ha : 0 < a := Nat.totient_pos.mpr (prim_pos s)
  have hq' : q-1+1=q := by omega
  have ha' : a-1+1=a := by omega
  have he : b+a=a*q := by nlinarith only [eb, congrArg (a * ·) hq']
  have hh := tot_ratio_le n s hn hr
  have hP : (0 : ℚ) < P := by exact_mod_cast prim_pos s
  have hN : (0 : ℚ) < n := by exact_mod_cast hn
  have hh' := (div_le_div_iff₀ hP hN).mp hh
  have hx : a*n ≤ n.totient*P := by exact_mod_cast hh'
  apply competitor_bound hQ hQn (prim_rad _)
  change n*b+n+Q*(Q-b-1) ≤ n.totient*Q
  change Q*(Q-b-1) ≤ n*(a-1) at ht
  calc
    _ ≤ n*b+n+n*(a-1) := by omega
    _ = (a*n)*q := by nlinarith only [congrArg (n * ·) he, congrArg (n * ·) ha']
    _ ≤ (n.totient*P)*q := Nat.mul_le_mul_right _ hx
    _ = _ := by rw [eQ, Nat.mul_assoc]

theorem growth {s : ℕ} (hs : 5 ≤ s) :
    Nat.nth Nat.Prime s < A002110 s ∧
    (Nat.nth Nat.Prime s)^2 ≤ (A002110 s).totient-1 := by
  induction s, hs using Nat.le_induction with
  | base =>
    have hl : Nat.nth Nat.Prime 5 ≤ 13 := by
      by_contra! h
      have t := Nat.le_nth_of_lt_nth_succ (k:=4) h (show Nat.Prime 13 by norm_num)
      norm_num at t
    rw [prim_five_val, phi_2310_val]
    exact ⟨by omega, (Nat.pow_le_pow_left hl 2).trans (by decide)⟩
  | succ s hs ih =>
    let q := Nat.nth Nat.Prime s
    let t := Nat.nth Nat.Prime (s+1)
    let a := (A002110 s).totient
    have hq : 5 ≤ q := by
      have := Nat.nth_monotone Nat.infinite_setOfPred_prime (show 2 ≤ s by omega)
      simpa [q] using this
    have ht : t ≤ 2*q := next_bound s
    change q < A002110 s ∧ q^2 ≤ a-1 at ih
    have hP : 2 < A002110 s := by omega
    have hsq : 0 < q^2 := by positivity
    have hprev := ih.2
    have ha : q^2+1 ≤ a := by omega
    rw [prim_phi_succ, prim_succ]
    change t < (A002110 s)*q ∧ t^2 ≤ a*(q-1)-1
    constructor
    · exact ht.trans_lt (Nat.mul_lt_mul_of_pos_right hP (by omega))
    · have hx : 4*(q^2+1) ≤ a*(q-1) := by
        rw [Nat.mul_comm 4]
        exact Nat.mul_le_mul ha (by omega)
      have hy := Nat.pow_le_pow_left ht 2
      nlinarith only [hx,hy,Nat.sub_add_cancel (show 1 ≤ a*(q-1) by omega)]

theorem large_count {n : ℕ} (hn : 1 < n) (hp : Powerful n)
    (hr : 5 ≤ n.primeFactors.card) : ¬ IsRecordIndex n := by
  let s := n.primeFactors.card
  let P := A002110 s
  let q := Nat.nth Nat.Prime s
  let Q := A002110 (s+1)
  obtain ⟨hg, hφ⟩ := growth hr
  change q < P at hg
  change q^2 ≤ P.totient-1 at hφ
  have hd := Nat.le_of_dvd (show 0 < n by omega) ((powerful_iff (by omega)).mp hp)
  have hP2 : P^2 ≤ n := (Nat.pow_le_pow_left (prim_le_rad n) 2).trans hd
  have hQ : Q = P*q := prim_succ s
  have hqp := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime s).two_le
  change 2 ≤ q at hqp
  have hP := prim_pos s
  change 0 < P at hP
  apply threshold (s:=s) (by omega) (le_refl _)
  · change 1 < Q
    rw [hQ]
    nlinarith
  · change Q < n
    rw [hQ]
    exact (show P*q < P^2 by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hg hP).trans_le hP2
  · change Q*(Q-Q.totient-1) ≤ n*(P.totient-1)
    calc
      _ ≤ Q*Q := Nat.mul_le_mul_left _ (by omega)
      _ = P^2*q^2 := by rw [hQ]; ring
      _ ≤ _ := Nat.mul_le_mul hP2 hφ

theorem finite_three {n : ℕ} (hr : n.primeFactors.card = 3) (hp : Powerful n)
    (hn : 2000 ≤ n) (hb : n < 4830) : ¬ IsRecordIndex n := by
  have hd := (powerful_iff (n:=n) (by omega)).mp hp
  have hle := Nat.le_of_dvd (show 0 < n by omega) hd
  obtain ⟨u, hu⟩ := hd
  have hrad := prim_le_rad n
  rw [hr, prim_three_val] at hrad
  have hd' : rad n < 70 := by
    by_contra! hf
    have := Nat.pow_le_pow_left hf 2
    omega
  have hu' : u < 6 := by
    by_contra! hf
    have := Nat.mul_le_mul (Nat.pow_le_pow_left hrad 2) hf
    omega
  apply excluded_sound
  have hc := three_check ⟨rad n,hd'⟩ (by simpa only [rad, Nat.primeFactors_prod_primeFactors] using hr)
    ⟨u,hu'⟩
  exact hu ▸ hc (hu ▸ hn) (hu ▸ hb) (congrArg rad hu.symm)

theorem finite_four {n : ℕ} (hr : n.primeFactors.card = 4) (hp : Powerful n)
    (hn : 2000 ≤ n) (hb : n < 100000) : ¬ IsRecordIndex n := by
  have hd := (powerful_iff (n:=n) (by omega)).mp hp
  have hle := Nat.le_of_dvd (show 0 < n by omega) hd
  obtain ⟨u, hu⟩ := hd
  have hrad := prim_le_rad n
  rw [hr, prim_four_val] at hrad
  have hd' : rad n < 317 := by
    by_contra! hf
    have := Nat.pow_le_pow_left hf 2
    omega
  have hu' : u < 3 := by
    by_contra! hf
    have := Nat.mul_le_mul (Nat.pow_le_pow_left hrad 2) hf
    omega
  apply excluded_sound
  have hc := four_check ⟨rad n,hd'⟩ (by simpa only [rad, Nat.primeFactors_prod_primeFactors] using hr)
    ⟨u,hu'⟩
  exact hu ▸ hc (hu ▸ hn) (hu ▸ hb) (congrArg rad hu.symm)

theorem powerful_records (n : ℕ) (hn : 1 < n) :
    IsRecordIndex n ∧ Powerful n ↔ n=900 ∨ n=1800 := by
  by_cases hs : n < 2000
  · exact small_case hn hs
  have hl : 2000 ≤ n := by omega
  suffices h : Powerful n → ¬ IsRecordIndex n by
    constructor
    · exact fun ⟨hr,hp⟩ => (h hp hr).elim
    · omega
  intro hp
  by_cases h₂ : n.primeFactors.card ≤ 2
  · apply threshold (s:=2) (by omega) h₂
    all_goals norm_num [prim_three_val, prim_two_val, phi_thirty_val, phi_six_val] <;> omega
  by_cases h₃ : n.primeFactors.card = 3
  · by_cases hb : n < 4830
    · exact finite_three h₃ hp hl hb
    · apply threshold (s:=3) (by omega) h₃.le
      all_goals norm_num [prim_four_val, prim_three_val, phi_210_val, phi_thirty_val] <;> omega
  by_cases h₄ : n.primeFactors.card = 4
  · by_cases hb : n < 100000
    · exact finite_four h₄ hp hl hb
    · apply threshold (s:=4) (by omega) h₄.le
      all_goals norm_num [prim_five_val, prim_four_val, phi_2310_val, phi_210_val] <;> omega
  exact large_count hn hp (by omega)

end A381240

theorem OMA.solution : type_of% @OMA.S_oeis_a381240.main :=
  ⟨A381240.prim_record, A381240.powerful_records⟩
