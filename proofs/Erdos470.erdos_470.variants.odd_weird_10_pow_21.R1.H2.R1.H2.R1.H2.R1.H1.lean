import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Forall2
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith

/-! Nine-prime odd primitive abundant numbers below 10^21 with v_5(n) <= 1 are pseudoperfect. -/

namespace OddWeird9V5

open Finset ArithmeticFunction

def primes22 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

def allCompBetween (a b : ℕ) : Bool :=
  (List.range' (a + 1) (b - a - 1)).all (fun k => !decide (Nat.Prime k))

def chainOk : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && allCompBetween a b && chainOk (b :: rest)

theorem primes22_chainOk : chainOk primes22 = true := by decide

theorem primes22_ge_two : ∀ q ∈ primes22, 2 ≤ q := by decide

lemma allCompBetween_spec {a b p : ℕ} (h : allCompBetween a b = true)
    (hp : p.Prime) (hgt : a < p) : b ≤ p := by
  by_contra hlt
  have hlt' : p < b := Nat.lt_of_not_ge hlt
  have hmem : p ∈ List.range' (a + 1) (b - a - 1) := by
    rw [List.mem_range']
    refine ⟨p - (a + 1), by omega, by omega⟩
  have hnp := (List.all_eq_true.mp h) p hmem
  simp [hp] at hnp

lemma forall2_ge_of_chainOk : ∀ {qs ps : List ℕ},
    chainOk qs = true →
    ps.Pairwise (· < ·) →
    (∀ p ∈ ps, p.Prime) →
    ps.length ≤ qs.length →
    (∀ q p, qs.head? = some q → ps.head? = some p → q ≤ p) →
    List.Forall₂ (· ≤ ·) (qs.take ps.length) ps
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, _, _, hlen, _ => by simp at hlen
  | q :: qs, p :: ps, hch, hpw, hpr, hlen, hhd => by
    have hqp : q ≤ p := hhd q p rfl rfl
    simp only [List.length_cons, List.take_succ_cons]
    refine List.Forall₂.cons hqp ?_
    cases ps with
    | nil => simp
    | cons p2 ps' =>
      cases qs with
      | nil => simp at hlen
      | cons q2 qs' =>
        simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
        have hp_lt_p2 : p < p2 := (List.pairwise_cons.mp hpw).1 p2 (by simp)
        have hq_lt_p2 : q < p2 := lt_of_le_of_lt hqp hp_lt_p2
        have hp2_prime : p2.Prime := hpr p2 (by simp)
        have hq2_le_p2 : q2 ≤ p2 := allCompBetween_spec hch.1.2 hp2_prime hq_lt_p2
        exact forall2_ge_of_chainOk hch.2 (List.pairwise_cons.mp hpw).2
          (fun x hx => hpr x (by simp [hx])) (by simp at hlen ⊢; omega)
          (fun a b ha hb => by simp at ha hb; subst ha; subst hb; exact hq2_le_p2)

lemma prod_pred_le_of_forall2 : ∀ {as bs : List ℕ},
    List.Forall₂ (· ≤ ·) as bs →
    (∀ a ∈ as, 2 ≤ a) →
    bs.prod * (as.map (· - 1)).prod ≤ (bs.map (· - 1)).prod * as.prod
  | [], [], _, _ => by simp
  | a :: as, b :: bs, h, h2 => by
    cases h with
    | cons hab hrest =>
      have ha2 : 2 ≤ a := h2 a (by simp)
      have hb2 : 2 ≤ b := le_trans ha2 hab
      have hstep : b * (a - 1) ≤ (b - 1) * a := by
        zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
        nlinarith
      have ih := prod_pred_le_of_forall2 hrest (fun x hx => h2 x (by simp [hx]))
      simp only [List.prod_cons, List.map_cons]
      calc (b * bs.prod) * ((a - 1) * (as.map (· - 1)).prod)
          = (b * (a - 1)) * (bs.prod * (as.map (· - 1)).prod) := by ring
        _ ≤ ((b - 1) * a) * ((bs.map (· - 1)).prod * as.prod) :=
            Nat.mul_le_mul hstep ih
        _ = ((b - 1) * (bs.map (· - 1)).prod) * (a * as.prod) := by ring

def tailNum (qs : List ℕ) (r : ℕ) : ℕ := (qs.take r).prod
def tailDen (qs : List ℕ) (r : ℕ) : ℕ := ((qs.take r).map (· - 1)).prod

def enumPrefixes (rem : ℕ) (qs acc : List ℕ) (num den : ℕ) : Option (List (List ℕ × ℕ)) :=
  match rem, qs with
  | 0, _ => some []
  | 1, q :: _ => some [(5 :: acc.reverse, q)]
  | 1, [] => none
  | _ + 2, [] => none
  | r + 2, q :: qs' =>
    if (q :: qs').length < r + 2 then none
    else if num * tailNum (q :: qs') (r + 2) ≤ den * tailDen (q :: qs') (r + 2) then
      some []
    else
      match enumPrefixes (r + 1) qs' (q :: acc) (num * q) (den * (q - 1)),
            enumPrefixes (r + 2) qs' acc num den with
      | some l1, some l2 => some (l1 ++ l2)
      | _, _ => none

def validPrefixes8 : List (List ℕ × ℕ) :=
  (enumPrefixes 8 primes22 [] 3 5).getD []

theorem enumPrefixes_isSome : (enumPrefixes 8 primes22 [] 3 5).isSome = true := by decide

theorem validPrefixes8_eq : enumPrefixes 8 primes22 [] 3 5 = some validPrefixes8 := by
  unfold validPrefixes8
  have h := enumPrefixes_isSome
  cases hEq : enumPrefixes 8 primes22 [] 3 5 with
  | none => simp [hEq] at h
  | some xs => rfl

lemma enumPrefixes_sound : ∀ {qs : List ℕ} {rem : ℕ} {acc ps : List ℕ} {num den : ℕ}
    {res : List (List ℕ × ℕ)},
    enumPrefixes rem qs acc num den = some res →
    chainOk qs = true →
    (∀ q ∈ qs, 2 ≤ q) →
    1 ≤ rem →
    ps.length = rem →
    ps.Pairwise (· < ·) →
    (∀ p ∈ ps, p.Prime) →
    (∀ q p, qs.head? = some q → ps.head? = some p → q ≤ p) →
    den * (ps.map (· - 1)).prod < num * ps.prod →
    ∃ P8 p9_min q, (P8, p9_min) ∈ res ∧ q.Prime ∧ p9_min ≤ q ∧
      (5 :: acc.reverse) ++ ps = P8 ++ [q] := by
  intro qs
  induction qs with
  | nil =>
    intro rem acc ps num den res henum _ _ hrem
    cases rem with
    | zero => omega
    | succ r =>
      cases r with
      | zero => simp [enumPrefixes] at henum
      | succ r' => simp [enumPrefixes] at henum
  | cons q qs' ih =>
    intro rem acc ps num den res henum hch hq2 hrem hlen hpw hpr hhd hineq
    cases rem with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        simp only [enumPrefixes, Option.some.injEq] at henum
        subst henum
        cases ps with
        | nil => simp at hlen
        | cons p ps' =>
          cases ps' with
          | cons _ _ => simp at hlen
          | nil =>
            refine ⟨5 :: acc.reverse, q, p, by simp, hpr p (by simp), hhd q p rfl rfl, by simp⟩
      | succ r' =>
        simp only [enumPrefixes] at henum
        split_ifs at henum with hshort hprune
        · exfalso
          have hlen_le : ps.length ≤ (q :: qs').length := by omega
          have hf2 := forall2_ge_of_chainOk hch hpw hpr hlen_le hhd
          have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => hq2 x (List.mem_of_mem_take hx))
          rw [hlen] at hpp
          have hden_pos : 0 < tailDen (q :: qs') (r' + 2) := by
            unfold tailDen
            apply List.prod_pos
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have hy2 := hq2 y (List.mem_of_mem_take hy)
            omega
          have hmul1 : den * (ps.map (· - 1)).prod * tailNum (q :: qs') (r' + 2) <
              num * ps.prod * tailNum (q :: qs') (r' + 2) := by
            have htn : 0 < tailNum (q :: qs') (r' + 2) := by
              unfold tailNum
              apply List.prod_pos
              intro x hx
              have hx2 := hq2 x (List.mem_of_mem_take hx)
              omega
            exact Nat.mul_lt_mul_of_pos_right hineq htn
          have hmul2 : num * ps.prod * tailDen (q :: qs') (r' + 2) ≤
              num * (ps.map (· - 1)).prod * tailNum (q :: qs') (r' + 2) := by
            calc num * ps.prod * tailDen (q :: qs') (r' + 2)
                = num * (ps.prod * tailDen (q :: qs') (r' + 2)) := by ring
              _ ≤ num * ((ps.map (· - 1)).prod * tailNum (q :: qs') (r' + 2)) :=
                  Nat.mul_le_mul_left num hpp
              _ = num * (ps.map (· - 1)).prod * tailNum (q :: qs') (r' + 2) := by ring
          have hmul3 : num * (ps.map (· - 1)).prod * tailNum (q :: qs') (r' + 2) ≤
              den * (ps.map (· - 1)).prod * tailDen (q :: qs') (r' + 2) := by
            calc num * (ps.map (· - 1)).prod * tailNum (q :: qs') (r' + 2)
                = (ps.map (· - 1)).prod * (num * tailNum (q :: qs') (r' + 2)) := by ring
              _ ≤ (ps.map (· - 1)).prod * (den * tailDen (q :: qs') (r' + 2)) :=
                  Nat.mul_le_mul_left _ hprune
              _ = den * (ps.map (· - 1)).prod * tailDen (q :: qs') (r' + 2) := by ring
          have hmul4 : den * (ps.map (· - 1)).prod * tailDen (q :: qs') (r' + 2) <
              num * ps.prod * tailDen (q :: qs') (r' + 2) :=
            Nat.mul_lt_mul_of_pos_right hineq hden_pos
          omega
        · cases h1 : enumPrefixes (r' + 1) qs' (q :: acc) (num * q) (den * (q - 1)) with
          | none => simp [h1] at henum
          | some l1 =>
            cases h2 : enumPrefixes (r' + 2) qs' acc num den with
            | none => simp [h1, h2] at henum
            | some l2 =>
              simp only [h1, h2, Option.some.injEq] at henum
              subst henum
              cases ps with
              | nil => simp at hlen
              | cons p ps' =>
                have hqp : q ≤ p := hhd q p rfl rfl
                have hq2' : ∀ x ∈ qs', 2 ≤ x := fun x hx => hq2 x (by simp [hx])
                have hch' : chainOk qs' = true := by
                  cases qs' with
                  | nil => rfl
                  | cons q2 qs'' =>
                    simp only [chainOk, Bool.and_eq_true] at hch
                    exact hch.2
                by_cases hpeq : p = q
                · subst hpeq
                  have hhd' : ∀ a b, qs'.head? = some a → ps'.head? = some b → a ≤ b := by
                    intro a b ha hb
                    cases qs' with
                    | nil => simp at ha
                    | cons q2 qs'' =>
                      simp only [List.head?_cons, Option.some.injEq] at ha
                      subst ha
                      cases ps' with
                      | nil => simp at hb
                      | cons p2 ps'' =>
                        simp only [List.head?_cons, Option.some.injEq] at hb
                        subst hb
                        simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
                        exact allCompBetween_spec hch.1.2 (hpr p2 (by simp))
                          ((List.pairwise_cons.mp hpw).1 p2 (by simp))
                  have hineq' : (den * (p - 1)) * (ps'.map (· - 1)).prod <
                      (num * p) * ps'.prod := by
                    simp only [List.map_cons, List.prod_cons] at hineq
                    linarith
                  obtain ⟨P8, p9_min, qfin, hmem1, hqf, hge, heq⟩ :=
                    ih h1 hch' hq2' (by omega) (by simp at hlen; omega)
                      (List.pairwise_cons.mp hpw).2 (fun x hx => hpr x (by simp [hx]))
                      hhd' hineq'
                  refine ⟨P8, p9_min, qfin, List.mem_append_left _ hmem1, hqf, hge, ?_⟩
                  simpa [List.reverse_cons, List.append_assoc] using heq
                · have hqlt : q < p := lt_of_le_of_ne hqp (Ne.symm hpeq)
                  have hhd' : ∀ a b, qs'.head? = some a → (p :: ps').head? = some b → a ≤ b := by
                    intro a b ha hb
                    cases qs' with
                    | nil => simp at ha
                    | cons q2 qs'' =>
                      simp only [List.head?_cons, Option.some.injEq] at ha hb
                      subst ha; subst hb
                      simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hch
                      exact allCompBetween_spec hch.1.2 (hpr p (by simp)) hqlt
                  obtain ⟨P8, p9_min, qfin, hmem2, hqf, hge, heq⟩ :=
                    ih h2 hch' hq2' (by omega) hlen hpw hpr hhd' hineq
                  exact ⟨P8, p9_min, qfin, List.mem_append_right _ hmem2, hqf, hge, heq⟩

lemma sort_primeFactors_spec {n : ℕ} :
    let ps := n.primeFactors.sort (· ≤ ·)
    ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, p.Prime) ∧ ps.length = n.primeFactors.card ∧
    ps.prod = ∏ p ∈ n.primeFactors, p ∧
    (ps.map (· - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
  intro ps
  have hle : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort n.primeFactors (· ≤ ·)
  have hnd : ps.Nodup := Finset.sort_nodup n.primeFactors (· ≤ ·)
  have hlt : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have h1 := hle i j hi hj hij
    have hne : ps[i] ≠ ps[j] := by
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      simp at this
      omega
    exact lt_of_le_of_ne h1 hne
  have hpr : ∀ p ∈ ps, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)
  have hlen : ps.length = n.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hto : ps.toFinset = n.primeFactors := by
    ext p
    simp [ps]
  have hprod : ps.prod = ∏ p ∈ n.primeFactors, p := by
    rw [← hto, List.prod_toFinset _ hnd]
    simp
  have hpred : (ps.map (· - 1)).prod = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← hto, List.prod_toFinset _ hnd]
  exact ⟨hlt, hpr, hlen, hprod, hpred⟩

theorem five_dvd_and_val_one {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (h3 : ¬ 3 ∣ n) (hcard : n.primeFactors.card = 9) (hv5 : n.factorization 5 ≤ 1) :
    5 ∣ n ∧ n.factorization 5 = 1 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp [Nat.Abundant] at ha
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    simp [Nat.Abundant] at ha
  have h5 : 5 ∣ n := by
    by_contra h5nd
    have hsig : 2 * n < sigma 1 n := by
      rw [sigma_one_apply]
      exact Nat.abundant_iff_sum_divisors.mp ha
    have hlt := SevenPrimeSupport.sigma_mul_prod_pred_lt n hn2
    have hprod_lt : 2 * (∏ p ∈ n.primeFactors, (p - 1)) < ∏ p ∈ n.primeFactors, p := by
      have h1 : 2 * n * ∏ p ∈ n.primeFactors, (p - 1) < n * ∏ p ∈ n.primeFactors, p := by
        calc 2 * n * ∏ p ∈ n.primeFactors, (p - 1)
            < sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) :=
              Nat.mul_lt_mul_of_pos_right hsig (Finset.prod_pos fun p hp => by
                have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
          _ < n * ∏ p ∈ n.primeFactors, p := hlt
      have hn_pos : 0 < n := by omega
      exact (Nat.mul_lt_mul_left hn_pos).mp (by linarith)
    obtain ⟨hpw, hpr, hlen, hprod, hpred⟩ := @sort_primeFactors_spec n
    set ps := n.primeFactors.sort (· ≤ ·)
    have hge7 : ∀ p ∈ ps, 7 ≤ p := by
      intro p hp
      have hpm : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hpd := Nat.dvd_of_mem_primeFactors hpm
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
      have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpd
      have hp5 : p ≠ 5 := by rintro rfl; exact h5nd hpd
      have := hpp.two_le
      by_contra hlt7
      interval_cases p <;> first | exact absurd hpp (by decide) | simp_all
    have hhd : ∀ q p, primes22.head? = some q → ps.head? = some p → q ≤ p := by
      intro q p hq hp
      simp [primes22] at hq
      subst hq
      exact hge7 p (List.mem_of_head? hp)
    have hf2 := forall2_ge_of_chainOk primes22_chainOk hpw hpr (by simp [primes22, hlen, hcard]) hhd
    have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => primes22_ge_two x (List.mem_of_mem_take hx))
    rw [hlen, hcard] at hpp
    have hnum_le : (primes22.take 9).prod ≤ 2 * ((primes22.take 9).map (· - 1)).prod := by decide
    have hden_pos : 0 < ((primes22.take 9).map (· - 1)).prod := by decide
    rw [← hprod, ← hpred] at hprod_lt
    have h1 : ps.prod * ((primes22.take 9).map (· - 1)).prod ≤
        (ps.map (· - 1)).prod * (primes22.take 9).prod := hpp
    have h2 : (ps.map (· - 1)).prod * (primes22.take 9).prod ≤
        (ps.map (· - 1)).prod * (2 * ((primes22.take 9).map (· - 1)).prod) :=
      Nat.mul_le_mul_left _ hnum_le
    have h3' : 2 * (ps.map (· - 1)).prod * ((primes22.take 9).map (· - 1)).prod <
        ps.prod * ((primes22.take 9).map (· - 1)).prod :=
      Nat.mul_lt_mul_of_pos_right hprod_lt hden_pos
    linarith
  have hvpos : 0 < n.factorization 5 :=
    Nat.Prime.factorization_pos_of_dvd (by decide) hn0 h5
  exact ⟨h5, by omega⟩

theorem classify_support_nine {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (h3 : ¬ 3 ∣ n) (hcard : n.primeFactors.card = 9) (hv5 : n.factorization 5 ≤ 1) :
    n.factorization 5 = 1 ∧
    ∃ P8 p9_min q, (P8, p9_min) ∈ validPrefixes8 ∧ q.Prime ∧ p9_min ≤ q ∧
      n.primeFactors.sort (· ≤ ·) = P8 ++ [q] := by
  obtain ⟨h5, hv5_eq⟩ := five_dvd_and_val_one ho ha h3 hcard hv5
  have hn0 : n ≠ 0 := by rintro rfl; simp [Nat.Abundant] at ha
  obtain ⟨m, hnm⟩ := h5
  have hm0 : m ≠ 0 := by rintro rfl; simp at hnm; exact hn0 hnm
  have h5m : ¬ 5 ∣ m := by
    intro h5d
    have h25 : 5 ^ 2 ∣ n := by
      rw [hnm, sq]
      exact mul_dvd_mul_left 5 h5d
    have h2le : 2 ≤ n.factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn0).mp h25
    omega
  have hcop : Nat.Coprime 5 m := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5m
  have hpf_m : m.primeFactors = n.primeFactors.erase 5 := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq, hm0, hn0, not_false_eq_true,
      and_true]
    constructor
    · rintro ⟨hp, hpm⟩
      refine ⟨?_, hp, hnm ▸ dvd_mul_of_dvd_right hpm 5⟩
      rintro rfl
      exact h5m hpm
    · rintro ⟨hp5, hp, hpn⟩
      rw [hnm] at hpn
      rcases hp.dvd_mul.mp hpn with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h) hp5
      · exact ⟨hp, h⟩
  have h5mem : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, ⟨m, hnm⟩, hn0⟩
  have hcard_m : m.primeFactors.card = 8 := by
    rw [hpf_m, Finset.card_erase_of_mem h5mem, hcard]
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    subst hm1
    simp at hcard_m
  have hsig_n : sigma 1 n = 6 * sigma 1 m := by
    rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop]
    have hsig5 : sigma 1 5 = 6 := by
      rw [← pow_one 5, sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      decide
    rw [hsig5]
  have hsig_m : 5 * m < 3 * sigma 1 m := by
    have hsig : 2 * n < sigma 1 n := by
      rw [sigma_one_apply]
      exact Nat.abundant_iff_sum_divisors.mp ha
    rw [hsig_n, hnm] at hsig
    omega
  have hlt_m := SevenPrimeSupport.sigma_mul_prod_pred_lt m hm2
  have hineq_m : 5 * (∏ p ∈ m.primeFactors, (p - 1)) < 3 * (∏ p ∈ m.primeFactors, p) := by
    have hpos : 0 < ∏ p ∈ m.primeFactors, (p - 1) := Finset.prod_pos fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
    have h1 : 5 * m * (∏ p ∈ m.primeFactors, (p - 1)) <
        3 * m * (∏ p ∈ m.primeFactors, p) := by
      calc 5 * m * (∏ p ∈ m.primeFactors, (p - 1))
          < (3 * sigma 1 m) * (∏ p ∈ m.primeFactors, (p - 1)) :=
            Nat.mul_lt_mul_of_pos_right hsig_m hpos
        _ = 3 * (sigma 1 m * ∏ p ∈ m.primeFactors, (p - 1)) := by ring
        _ < 3 * (m * ∏ p ∈ m.primeFactors, p) := Nat.mul_lt_mul_of_pos_left hlt_m (by omega)
        _ = 3 * m * (∏ p ∈ m.primeFactors, p) := by ring
    have hm_pos : 0 < m := by omega
    exact (Nat.mul_lt_mul_left hm_pos).mp (by linarith)
  obtain ⟨hpw, hpr, hlen, hprod, hpred⟩ := @sort_primeFactors_spec m
  set ps := m.primeFactors.sort (· ≤ ·)
  have hge7 : ∀ p ∈ ps, 7 ≤ p := by
    intro p hp
    have hpm : p ∈ m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpd : p ∣ n := hnm ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpm) 5
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpd
    have hp5 : p ≠ 5 := by
      rintro rfl
      exact h5m (Nat.dvd_of_mem_primeFactors hpm)
    have := hpp.two_le
    by_contra hlt7
    interval_cases p <;> first | exact absurd hpp (by decide) | simp_all
  have hhd : ∀ q p, primes22.head? = some q → ps.head? = some p → q ≤ p := by
    intro q p hq hp
    simp [primes22] at hq
    subst hq
    exact hge7 p (List.mem_of_head? hp)
  rw [← hprod, ← hpred] at hineq_m
  obtain ⟨P8, p9_min, q, hmem, hqp, hge, heq⟩ :=
    enumPrefixes_sound validPrefixes8_eq primes22_chainOk primes22_ge_two
      (by omega) (by rw [hlen, hcard_m]) hpw hpr hhd hineq_m
  have hsort_n : n.primeFactors.sort (· ≤ ·) = 5 :: ps := by
    have hins : n.primeFactors = insert 5 m.primeFactors := by
      rw [hpf_m, Finset.insert_erase h5mem]
    have hlt5 : ∀ p ∈ m.primeFactors, 5 < p := fun p hp => by
      have := hge7 p ((Finset.mem_sort (· ≤ ·)).mpr hp); omega
    have hnd : (5 :: ps).Nodup := by
      rw [List.nodup_cons]
      refine ⟨fun h => by have := hge7 5 h; omega, Finset.sort_nodup m.primeFactors (· ≤ ·)⟩
    have hpw_le : (5 :: ps).Pairwise (· ≤ ·) := by
      rw [List.pairwise_cons]
      exact ⟨fun p hp => by have := hge7 p hp; omega, Finset.pairwise_sort _ _⟩
    have hmem_eq : ∀ x, x ∈ n.primeFactors.sort (· ≤ ·) ↔ x ∈ 5 :: ps := by
      intro x
      simp [hins, ps]
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) hpw_le
      ((List.perm_ext_iff_of_nodup (Finset.sort_nodup n.primeFactors (· ≤ ·)) hnd).mpr hmem_eq)
  refine ⟨hv5_eq, P8, p9_min, q, hmem, hqp, hge, ?_⟩
  rw [hsort_n]
  simpa using heq


def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · have hxlo : a ≤ x - v := by omega
    have hxhi : x - v ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hcover (x - v) hxlo hxhi
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

lemma cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d; simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && tightlySorted (b :: rest)

lemma tightlySorted_pairwise : ∀ {ds : List ℕ}, tightlySorted ds = true → ds.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := tightlySorted_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

lemma tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

def ratioFiveOk : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b ≤ 5 * a) && ratioFiveOk (b :: rest)

lemma ratioFive_window_mul : ∀ {ds : List ℕ} {a last M r' : ℕ},
    ratioFiveOk ds = true →
    ds.head? = some a →
    ds.getLast? = some last →
    a * r' ≤ M → M ≤ last * r' →
    ∃ d ∈ ds, M ≤ d * r' ∧ d * r' ≤ 5 * M := by
  intro ds
  induction ds with
  | nil => intro _ _ _ _ _ hh; simp at hh
  | cons x xs ih =>
    intro a last M r' hr hh hl hlo hhi
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases xs with
    | nil =>
      simp at hl
      subst hl
      exact ⟨x, by simp, by omega, by omega⟩
    | cons y ys =>
      simp only [ratioFiveOk, Bool.and_eq_true, decide_eq_true_eq] at hr
      by_cases hMy : M ≤ y * r'
      · refine ⟨y, by simp, hMy, ?_⟩
        calc y * r' ≤ (5 * x) * r' := Nat.mul_le_mul_right r' hr.1
          _ = 5 * (x * r') := by ring
          _ ≤ 5 * M := Nat.mul_le_mul_left 5 hlo
      · have hyM : y * r' ≤ M := by omega
        have hl' : (y :: ys).getLast? = some last := by simpa using hl
        obtain ⟨d, hd, h1, h2⟩ := ih hr.2 rfl hl' hyM hhi
        exact ⟨d, by simp [hd], h1, h2⟩

def mergeSortedAux : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeSortedAux fuel xs (y :: ys)
    else y :: mergeSortedAux fuel (x :: xs) ys

def mergeSorted (xs ys : List ℕ) : List ℕ :=
  mergeSortedAux (xs.length + ys.length) xs ys

def sqfDivs : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let ds := sqfDivs ps
    mergeSorted ds (ds.map (· * p))

def checkCore (ps : List ℕ) (C : ℕ) : Bool :=
  let u := ps.prod
  let L := sqfDivs ps
  let P := L.dropLast
  let H := P.take 8
  let T := P.drop 8
  tightlySorted L &&
  decide (L.length = 2 ^ ps.length) &&
  L.all (fun d => decide (u % d = 0)) &&
  decide (L.head? = some 1) &&
  decide (L.getLast? = some u) &&
  ratioFiveOk L &&
  decide (2 * C ≤ H.sum) &&
  bitIntervalOk H C (H.sum - C) &&
  growIntervalOk C (H.sum - C) T &&
  decide (3 * u ≤ 4 * P.sum)

structure CoreCert (u C : ℕ) : Prop where
  u_ge : 1000000 ≤ u
  C_le : C ≤ 28
  d5 : 5 ∣ u
  d7 : 7 ∣ u
  d11 : 11 ∣ u
  d13 : 13 ∣ u
  s_ge : 3 * u ≤ 4 * (∑ d ∈ u.properDivisors, d)
  covered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)
  window : ∀ M r', 0 < r' → r' ≤ M → M ≤ u * r' → ∃ d, d ∣ u ∧ M ≤ d * r' ∧ d * r' ≤ 5 * M

lemma coprime_list_prod_right {p : ℕ} : ∀ {ps : List ℕ},
    (∀ q ∈ ps, p.Coprime q) → p.Coprime ps.prod
  | [], _ => by simp
  | q :: qs, h => by
    rw [List.prod_cons]
    exact (h q (by simp)).mul_right (coprime_list_prod_right (fun x hx => h x (by simp [hx])))

lemma sum_toFinset_eq_sum : ∀ {l : List ℕ}, l.Nodup → ∑ d ∈ l.toFinset, d = l.sum
  | [], _ => by simp
  | a :: as, h => by
    obtain ⟨hna, hnd⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hna), List.sum_cons,
      sum_toFinset_eq_sum hnd]

lemma card_divisors_sqf : ∀ {ps : List ℕ},
    ps.Pairwise (· ≠ ·) → (∀ p ∈ ps, p.Prime) → ps.prod.divisors.card = 2 ^ ps.length
  | [], _, _ => by simp
  | p :: ps, hpw, hpr => by
    have hp : p.Prime := hpr p (by simp)
    have hcop : Nat.Coprime p ps.prod := by
      apply coprime_list_prod_right
      intro q hq
      have hq' := hpr q (by simp [hq])
      have hne := (List.pairwise_cons.mp hpw).1 q hq
      exact (Nat.coprime_primes hp hq').mpr hne
    rw [List.prod_cons, List.length_cons, pow_succ', hcop.card_divisors_mul,
      Nat.Prime.divisors hp, Finset.card_pair hp.ne_one.symm,
      card_divisors_sqf (List.pairwise_cons.mp hpw).2 (fun q hq => hpr q (by simp [hq]))]

lemma coreCert_of_check {ps : List ℕ} {C : ℕ}
    (hpw : ps.Pairwise (· ≠ ·)) (hpr : ∀ p ∈ ps, p.Prime)
    (hu_ge : 1000000 ≤ ps.prod) (hC_le : C ≤ 28)
    (h5 : 5 ∈ ps) (h7 : 7 ∈ ps) (h11 : 11 ∈ ps) (h13 : 13 ∈ ps)
    (hchk : checkCore ps C = true) : CoreCert ps.prod C := by
  simp only [checkCore, Bool.and_eq_true, decide_eq_true_eq] at hchk
  set u := ps.prod
  set L := sqfDivs ps
  set P := L.dropLast
  set H := P.take 8
  set T := P.drop 8
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsort, hlen⟩, hdiv⟩, hhead⟩, hlast⟩, hrat⟩, h2C⟩, hbit⟩, hgrow⟩, hsge⟩
  have hu_pos : 0 < u := by omega
  have hnd : L.Nodup := tightlySorted_nodup hsort
  have hLsub : L.toFinset ⊆ u.divisors := by
    intro d hd
    have hdL : d ∈ L := List.mem_toFinset.mp hd
    have hdvd : u % d = 0 := by simpa using (List.all_eq_true.mp hdiv) d hdL
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hdvd, by omega⟩
  have hcard_eq : u.divisors.card = L.toFinset.card := by
    rw [card_divisors_sqf hpw hpr, List.toFinset_card_of_nodup hnd, hlen]
  have hLeq : L.toFinset = u.divisors :=
    Finset.eq_of_subset_of_card_le hLsub hcard_eq.le
  have hLne : L ≠ [] := by
    intro he
    rw [he] at hhead
    simp at hhead
  have hLsplit : L = P ++ [u] := by
    have h1 := List.dropLast_append_getLast hLne
    have h2 : L.getLast hLne = u := by
      have := List.getLast?_eq_some_getLast hLne
      rw [hlast] at this
      exact (Option.some.inj this).symm
    rw [← h2]
    exact h1.symm
  have hPnd : P.Nodup := by
    have hnd' := hnd
    rw [hLsplit] at hnd'
    exact (List.nodup_append.mp hnd').1
  have hu_not_P : u ∉ P := by
    have hnd' := hnd
    rw [hLsplit] at hnd'
    intro hmem
    exact (List.nodup_append.mp hnd').2.2 u hmem u (by simp) rfl
  have hPeq : P.toFinset = u.properDivisors := by
    have h1 : u.properDivisors = u.divisors.erase u := by
      ext d
      simp only [Nat.mem_properDivisors, Finset.mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨hd, hlt⟩; exact ⟨Nat.ne_of_lt hlt, hd, hu_pos.ne'⟩
      · rintro ⟨hne, hd, _⟩; exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hu_pos hd) hne⟩
    rw [h1, ← hLeq, hLsplit]
    ext d
    simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_erase, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset]
    constructor
    · intro hd; exact ⟨fun h => hu_not_P (h ▸ hd), Or.inl hd⟩
    · rintro ⟨hne, hd | rfl⟩
      · exact hd
      · exact absurd rfl hne
  have hPsum : ∑ d ∈ u.properDivisors, d = P.sum := by
    rw [← hPeq]
    exact sum_toFinset_eq_sum hPnd
  have hHT : H ++ T = P := List.take_append_drop 8 P
  have hHnd : H.Nodup := by
    rw [← hHT] at hPnd
    exact (List.nodup_append.mp hPnd).1
  have hcovH : Covered H.toFinset C (H.sum - C) := cover_of_bitIntervalOk hHnd hbit
  have hcovP : Covered (H ++ T).toFinset C (H.sum - C + T.sum) :=
    cover_of_growIntervalOk (hHT.symm ▸ hPnd) hcovH hgrow
  have hsumHT : H.sum + T.sum = P.sum := by
    rw [← List.sum_append, hHT]
  have hcov_final : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hHT, show H.sum - C + T.sum = P.sum - C by omega] at hcovP
    rwa [hPeq, ← hPsum] at hcovP
  refine ⟨hu_ge, hC_le, List.dvd_prod h5, List.dvd_prod h7, List.dvd_prod h11, List.dvd_prod h13,
    by rw [hPsum]; exact hsge, hcov_final, ?_⟩
  intro M r' _ hM1 hMu
  obtain ⟨d, hdL, h1, h2⟩ := ratioFive_window_mul hrat hhead hlast (by simpa using hM1) hMu
  have hdvd : d ∣ u := Nat.dvd_of_mem_divisors (hLeq ▸ List.mem_toFinset.mpr hdL)
  exact ⟨d, hdvd, h1, h2⟩

theorem core1_cert : CoreCert ([5, 7, 11, 13, 17, 19] : List ℕ).prod 16 :=
  coreCert_of_check (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
theorem core2_cert : CoreCert ([5, 7, 11, 13, 17, 23, 29] : List ℕ).prod 28 :=
  coreCert_of_check (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
theorem core3_cert : CoreCert ([5, 7, 11, 13, 17, 23, 31] : List ℕ).prod 28 :=
  coreCert_of_check (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
theorem core4_cert : CoreCert ([5, 7, 11, 13, 19, 23, 29] : List ℕ).prod 23 :=
  coreCert_of_check (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 4000 in
theorem core5_cert : CoreCert ([5, 7, 11, 13, 19, 23, 31] : List ℕ).prod 23 :=
  coreCert_of_check (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

-- Lifting central coverage to smooth multiples u * m (primes of m in [7, 83])

def GapUpTo (n G : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ G + ∑ x ∈ n.properDivisors.filter (· < d), x

lemma five_mul_le_of_properDivisor {a d : ℕ} (ha : 1 ≤ a) (hodd : Odd a) (h3 : ¬ 3 ∣ a)
    (hda : d ∣ a) (hdlt : d < a) : 5 * d ≤ a := by
  obtain ⟨k, hk⟩ := hda
  have hk_gt1 : 1 < k := by
    by_contra hk1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : k ≤ 1) with hk0 | hk1'
    · rw [hk0, mul_zero] at hk; omega
    · rw [hk1', mul_one] at hk; omega
  have hk2 : ¬ 2 ∣ k := fun h2 => (Nat.not_even_iff_odd.mpr hodd)
    (even_iff_two_dvd.mpr (hk ▸ dvd_mul_of_dvd_right h2 d))
  have hk3 : ¬ 3 ∣ k := fun h3k => h3 (hk ▸ dvd_mul_of_dvd_right h3k d)
  have hk5 : 5 ≤ k := by
    by_contra hlt5
    interval_cases k
    · exact hk2 (by decide)
    · exact hk3 (by decide)
    · exact hk2 (by decide)
  calc 5 * d ≤ k * d := Nat.mul_le_mul_right d hk5
    _ = a := by rw [mul_comm, ← hk]

lemma small_gap_check : ∀ d ≤ 28,
    d ≤ 4 + ∑ x ∈ ({1, 5, 7, 11, 13} : Finset ℕ).filter (· < d), x := by
  intro d hd
  set F := ({1, 5, 7, 11, 13} : Finset ℕ).filter (· < d)
  by_cases h1 : d ≤ 4
  · omega
  by_cases h2 : d ≤ 5
  · have hsub : ({1} : Finset ℕ) ⊆ F := by
      intro x hx; simp only [Finset.mem_singleton] at hx; subst hx
      exact Finset.mem_filter.mpr ⟨by simp, by omega⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    simp at hle
    omega
  by_cases h3 : d ≤ 10
  · have hsub : ({1, 5} : Finset ℕ) ⊆ F := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by simp, by omega⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    simp at hle
    omega
  by_cases h4 : d ≤ 17
  · have hsub : ({1, 5, 7} : Finset ℕ) ⊆ F := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by simp, by omega⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    simp at hle
    omega
  · have hsub : ({1, 5, 7, 11} : Finset ℕ) ⊆ F := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by simp, by omega⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    simp at hle
    omega

lemma gapUpTo_four {a C : ℕ} (ha : 1000 ≤ a) (hC : C ≤ 28)
    (hodd : Odd a) (h3 : ¬ 3 ∣ a) (h5 : 5 ∣ a) (h7 : 7 ∣ a) (h11 : 11 ∣ a) (h13 : 13 ∣ a)
    (hs : 3 * a ≤ 4 * (∑ d ∈ a.properDivisors, d))
    (hcov : Covered a.properDivisors C ((∑ d ∈ a.properDivisors, d) - C)) :
    GapUpTo a 4 := by
  intro d hd
  set s := ∑ x ∈ a.properDivisors, x
  have hda : d ∣ a := (Nat.mem_properDivisors.mp hd).1
  have hdlt : d < a := (Nat.mem_properDivisors.mp hd).2
  have hd_le_div5 : 5 * d ≤ a := five_mul_le_of_properDivisor (by linarith) hodd h3 hda hdlt
  by_cases hdC : C < d
  · have hlo : C ≤ d - 1 := Nat.le_sub_one_of_lt hdC
    have hhi : d - 1 ≤ s - C := by
      clear hodd h3 h5 h7 h11 h13 hda hd hdlt hcov
      omega
    obtain ⟨t, ht, hsum⟩ := hcov (d - 1) hlo hhi
    have htsub : t ⊆ a.properDivisors.filter (· < d) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨ht hx, ?_⟩
      have hxle : x ≤ ∑ y ∈ t, y :=
        Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hx
      clear hodd h3 h5 h7 h11 h13 hda hd hdlt hcov hs
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) htsub
    clear hodd h3 h5 h7 h11 h13 hda hd hdlt hcov hs
    omega
  · have hsmall : ({1, 5, 7, 11, 13} : Finset ℕ) ⊆ a.properDivisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨one_dvd a, by linarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨h5, by linarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨h7, by linarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨h11, by linarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨h13, by linarith⟩
    have hsub : ({1, 5, 7, 11, 13} : Finset ℕ).filter (· < d) ⊆
        a.properDivisors.filter (· < d) := Finset.filter_subset_filter _ hsmall
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    have hcheck := small_gap_check d (by linarith)
    linarith

lemma cover_of_fresh_finset_steps {D E : Finset ℕ} {C : ℕ}
    (hcover : Covered D C ((∑ x ∈ D, x) - C))
    (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hE : E = ∅
    · subst hE
      simpa using hcover
    · obtain ⟨d, hdE, hmax⟩ := Finset.exists_max_image E id (Finset.nonempty_iff_ne_empty.mpr hE)
      let E' := E.erase d
      have hsub : E' ⊂ E := Finset.erase_ssubset hdE
      have hdis' : Disjoint D E' := hdis.mono_right (Finset.erase_subset d E)
      have hfilter_eq : ∀ y ∈ E', E'.filter (· < y) = E.filter (· < y) := by
        intro y hy
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨⟨_, hz⟩, hzy⟩; exact ⟨hz, hzy⟩
        · rintro ⟨hz, hzy⟩
          have hzd : z ≠ d := by
            have hyE : y ∈ E := Finset.mem_of_mem_erase hy
            have := hmax y hyE
            simp at this
            omega
          exact ⟨⟨hzd, hz⟩, hzy⟩
      have hstep' : ∀ y ∈ E', y + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E'.filter (· < y), x) + 1 := by
        intro y hy
        rw [hfilter_eq y hy]
        exact hstep y (Finset.mem_of_mem_erase hy)
      have hcov' := ih E' hsub hdis' hstep'
      have hflt_d : E.filter (· < d) = E' := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨hz, hzd⟩; exact ⟨Nat.ne_of_lt hzd, hz⟩
        · rintro ⟨hne, hz⟩
          have := hmax z hz
          simp at this
          exact ⟨hz, lt_of_le_of_ne this hne⟩
      have hsd := hstep d hdE
      rw [hflt_d] at hsd
      have hd_not : d ∉ D ∪ E' := by
        simp only [Finset.mem_union, Finset.mem_erase, not_or, E']
        exact ⟨Finset.disjoint_right.mp hdis hdE, fun h => h.1 rfl⟩
      have hsumE : ∑ x ∈ E, x = d + ∑ x ∈ E', x :=
        (Finset.add_sum_erase E (fun x : ℕ => x) hdE).symm
      have hstep_ins : C + d ≤ ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + 1 := by omega
      have hins := subsetSumIntervalInsert hd_not hcov' hstep_ins
      have hunion : insert d (D ∪ E') = D ∪ E := by
        rw [← Finset.union_insert, Finset.insert_erase hdE]
      rw [hunion] at hins
      rw [hsumE]
      have heq_end : ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + d =
          ((∑ x ∈ D, x) + (d + ∑ x ∈ E', x)) - C := by omega
      rwa [heq_end] at hins

lemma cover_raise_existing_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound : q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let u := ordCompl[q] n
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (Nat.ordCompl_pos q hn.ne').ne'
  have hqu : ¬ q ∣ u := Nat.not_dvd_ordCompl hq hn.ne'
  have ha_pos : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
  have hnq_eq : u * q ^ n.factorization q = n := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self n q
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors :=
    (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ n.factorization q := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha_pos
    have hult : u < n := by
      rw [← hnq_eq]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu_pos
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (hnq_eq ▸ dvd_mul_right u _), (Nat.le_of_dvd hu_pos hdu).trans_lt hult⟩
  have hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr
            ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    rw [← hIsum] at hgw
    change q * G + 2 * C ≤ (∑ x ∈ u.divisors, x) + 1 at hbound
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

lemma cover_mul_fresh_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound1 : q * G + 2 * C ≤ (∑ d ∈ n.properDivisors, d) + 1)
    (hbound2 : n + 2 * C ≤ (q + 1) * (∑ d ∈ n.properDivisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let D := n.properDivisors
  let M := D.image (q * ·)
  have hDisDM : Disjoint D M := by
    apply Finset.disjoint_left.mpr
    intro x hx hxM
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxM
    exact hqn ((dvd_mul_right q y).trans (Nat.mem_properDivisors.mp hx).1)
  have hstepM : ∀ d ∈ M, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ M.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hfilt : (D.filter (· < w)).image (q * ·) ⊆ M.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨y, hyD, rfl⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hfilt
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    dsimp only [D] at hle ⊢
    omega
  have hcov1 := cover_of_fresh_finset_steps hcover hDisDM hstepM
  have hsumM : ∑ x ∈ M, x = q * ∑ x ∈ D, x := by
    unfold M
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
  rw [hsumM] at hcov1
  have hn_not : n ∉ D ∪ M := by
    simp only [Finset.mem_union, not_or]
    refine ⟨fun h => lt_irrefl n (Nat.mem_properDivisors.mp h).2, fun h => ?_⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
    exact hqn ⟨y, hy.symm⟩
  have hstep_n : C + n ≤ ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + 1 := by
    have : (q + 1) * (∑ x ∈ D, x) = (∑ x ∈ D, x) + q * ∑ x ∈ D, x := by ring
    dsimp only [D] at this ⊢
    omega
  have hcov2 := subsetSumIntervalInsert hn_not hcov1 hstep_n
  have hunion : insert n (D ∪ M) = (n * q).properDivisors := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Nat.mem_properDivisors, D, M]
    constructor
    · rintro (hxn | ⟨hd, hlt⟩ | ⟨y, ⟨hy, hylt⟩, rfl⟩)
      · rw [hxn]
        exact ⟨dvd_mul_right n q, by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn⟩
      · exact ⟨hd.trans (dvd_mul_right n q), hlt.trans (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn)⟩
      · exact ⟨mul_comm n q ▸ mul_dvd_mul_left q hy, mul_comm n q ▸ Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
    · rintro ⟨hdvd, hlt⟩
      by_cases hqx : q ∣ x
      · obtain ⟨y, rfl⟩ := hqx
        refine Or.inr (Or.inr ⟨y, ⟨?_, ?_⟩, rfl⟩)
        · exact (Nat.mul_dvd_mul_iff_left hq.pos).mp (mul_comm n q ▸ hdvd)
        · exact (Nat.mul_lt_mul_left hq.pos).mp (mul_comm n q ▸ hlt)
      · have hcop := (hq.coprime_iff_not_dvd.mpr hqx).symm
        have hxn : x ∣ n := hcop.dvd_of_dvd_mul_right hdvd
        rcases eq_or_lt_of_le (Nat.le_of_dvd hn hxn) with rfl | hxlt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hxn, hxlt⟩)
  have hsum_eq : ∑ d ∈ (n * q).properDivisors, d = (∑ x ∈ D, x) + q * ∑ x ∈ D, x + n := by
    rw [← hunion, Finset.sum_insert hn_not, Finset.sum_union hDisDM, hsumM]
    ring
  rw [hunion] at hcov2
  have heq_hi : ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + n =
      (∑ d ∈ (n * q).properDivisors, d) - C := by
    rw [hsum_eq]
    omega
  rwa [heq_hi] at hcov2

lemma properDivisors_sum_mul_prime_ge {a q : ℕ} (_ha : 0 < a) (hq : q.Prime) :
    q * (∑ d ∈ a.properDivisors, d) ≤ ∑ d ∈ (a * q).properDivisors, d := by
  have himg : a.properDivisors.image (q * ·) ⊆ (a * q).properDivisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm a q]
    exact Nat.mem_properDivisors.mpr
      ⟨mul_dvd_mul_left q hdvd, Nat.mul_lt_mul_of_pos_left hlt hq.pos⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) himg
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
  exact hle

theorem cover_mul_smooth {u m C : ℕ} (hc : CoreCert u C)
    (hu_odd : Odd u) (hu3 : ¬ 3 ∣ u) (hu_sqf : Squarefree u)
    (hm : 0 < m) (hprimes : ∀ q, q.Prime → q ∣ m → 7 ≤ q ∧ q ≤ 83) :
    3 * (u * m) ≤ 4 * (∑ d ∈ (u * m).properDivisors, d) ∧
    Covered (u * m).properDivisors C ((∑ d ∈ (u * m).properDivisors, d) - C) := by
  revert hm hprimes
  induction m using induction_on_primes with
  | zero => intro hm; omega
  | one =>
    intro _ _
    simpa using ⟨hc.s_ge, hc.covered⟩
  | prime_mul q k hq ih =>
    intro hqk hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hqk
    have ⟨hq7, hq83⟩ := hprimes q hq (dvd_mul_right q k)
    have hprimes_k : ∀ p, p.Prime → p ∣ k → 7 ≤ p ∧ p ≤ 83 :=
      fun p hp hpk => hprimes p hp (dvd_mul_of_dvd_right hpk q)
    obtain ⟨hs_a, hcov_a⟩ := ih hk hprimes_k
    set a := u * k
    have ha_pos : 0 < a := Nat.mul_pos (by have := hc.u_ge; omega) hk
    have ha_ge : 1000000 ≤ a := le_trans hc.u_ge (Nat.le_mul_of_pos_right u hk)
    have ha_odd : Odd a := by
      refine hu_odd.mul ?_
      rw [Nat.odd_iff]
      by_contra h2
      have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
      have := (hprimes_k 2 Nat.prime_two h2k).1
      omega
    have ha3 : ¬ 3 ∣ a := by
      intro h3a
      rcases Nat.prime_three.dvd_mul.mp h3a with h | h
      · exact hu3 h
      · have := (hprimes_k 3 Nat.prime_three h).1; omega
    have hgap : GapUpTo a 4 :=
      gapUpTo_four (by omega) hc.C_le ha_odd ha3
        (hc.d5.trans (dvd_mul_right u k))
        (hc.d7.trans (dvd_mul_right u k))
        (hc.d11.trans (dvd_mul_right u k))
        (hc.d13.trans (dvd_mul_right u k))
        hs_a hcov_a
    have haq_eq : u * (q * k) = a * q := by ring
    rw [haq_eq]
    have hs_aq : 3 * (a * q) ≤ 4 * ∑ d ∈ (a * q).properDivisors, d := by
      have hge := properDivisors_sum_mul_prime_ge ha_pos hq
      calc 3 * (a * q) = q * (3 * a) := by ring
        _ ≤ q * (4 * ∑ d ∈ a.properDivisors, d) := Nat.mul_le_mul_left q hs_a
        _ = 4 * (q * ∑ d ∈ a.properDivisors, d) := by ring
        _ ≤ 4 * ∑ d ∈ (a * q).properDivisors, d := Nat.mul_le_mul_left 4 hge
    refine ⟨hs_aq, ?_⟩
    by_cases hqa : q ∣ a
    · apply cover_raise_existing_prime ha_pos hq hqa hgap hcov_a
      have hu_dvd_a : u ∣ a := dvd_mul_right u k
      have hord_dvd : ordCompl[q] u ∣ ordCompl[q] a := by
        have h1 : ordCompl[q] u ∣ a := (Nat.ordCompl_dvd u q).trans hu_dvd_a
        have hcop : Nat.Coprime (ordCompl[q] u) (q ^ a.factorization q) :=
          ((hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by have := hc.u_ge; omega))).symm).pow_right _
        rw [← Nat.ordProj_mul_ordCompl_eq_self a q] at h1
        exact hcop.dvd_of_dvd_mul_left h1
      have hord_pos : 0 < ordCompl[q] a :=
        Nat.pos_of_ne_zero (Nat.ordCompl_pos q ha_pos.ne').ne'
      have hself_le : ordCompl[q] a ≤ ∑ d ∈ (ordCompl[q] a).divisors, d :=
        Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors_self _ hord_pos.ne')
      have hord_u_ge : 1000000 ≤ q * ordCompl[q] u := by
        have hval : u.factorization q ≤ 1 := by
          by_contra hgt
          have hsq : q * q ∣ u := by
            rw [← sq]
            exact (Nat.Prime.pow_dvd_iff_le_factorization hq (by have := hc.u_ge; omega)).mpr (by omega)
          exact hq.ne_one (Nat.isUnit_iff.mp (hu_sqf q hsq))
        have hproj : u = q ^ u.factorization q * ordCompl[q] u :=
          (Nat.ordProj_mul_ordCompl_eq_self u q).symm
        have hle_q : q ^ u.factorization q ≤ q := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hval with h0 | h1
          · rw [h0, pow_zero]; omega
          · rw [h1, pow_one]
        have := hc.u_ge
        calc 1000000 ≤ u := this
          _ = q ^ u.factorization q * ordCompl[q] u := hproj
          _ ≤ q * ordCompl[q] u := Nat.mul_le_mul_right _ hle_q
      have hord_le : ordCompl[q] u ≤ ordCompl[q] a := Nat.le_of_dvd hord_pos hord_dvd
      have hC := hc.C_le
      nlinarith
    · apply cover_mul_fresh_prime ha_pos hq hqa hgap hcov_a
      · have hC := hc.C_le; omega
      · have hC := hc.C_le; nlinarith


lemma smooth_prefix_divisor {r M : ℕ} (hr : 0 < r) (hM : 1 ≤ M)
    (hprimes : ∀ p, p.Prime → p ∣ r → p ≤ 83) :
    ∃ r', r' ∣ r ∧ r' ≤ M ∧ (r' = r ∨ M < 83 * r') := by
  revert hr hprimes
  induction r using induction_on_primes with
  | zero => intro hr; omega
  | one => intro _ _; exact ⟨1, dvd_refl 1, hM, Or.inl rfl⟩
  | prime_mul p k hp ih =>
    intro hpk hprimes
    have hk : 0 < k := Nat.pos_of_mul_pos_left hpk
    have hp83 : p ≤ 83 := hprimes p hp (dvd_mul_right p k)
    obtain ⟨r', hr'k, hr'le, hor⟩ := ih hk (fun q hq hqk => hprimes q hq (dvd_mul_of_dvd_right hqk p))
    rcases hor with _ | hgt
    · by_cases hfit : p * k ≤ M
      · exact ⟨p * k, dvd_refl _, hfit, Or.inl rfl⟩
      · refine ⟨k, dvd_mul_left k p, by omega, Or.inr ?_⟩
        calc M < p * k := by omega
          _ ≤ 83 * k := Nat.mul_le_mul_right k hp83
    · exact ⟨r', dvd_mul_of_dvd_right hr'k p, hr'le, Or.inr hgt⟩

lemma D_mul_lt {w sw q : ℕ} (h1 : 1 ≤ q) (h2 : sw < 2 * w) (h3 : 2 * w * (q - 1) < sw * q) :
    (2 * w - sw) * q < 2 * w := by
  zify [h1, h2.le] at h3 ⊢
  nlinarith

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := @Nat.sum_divisors_eq_sum_properDivisors_add_self n
  omega

theorem pseudoperfect_of_excess_ge_C {n w u r q e C : ℕ}
    (hn_eq : n = w * q ^ e) (hw_eq : w = u * r)
    (hq : q.Prime) (hqw : ¬ q ∣ w) (hq31 : 31 ≤ q) (he : 1 ≤ e)
    (hu : 1000000 ≤ u) (hr : 0 < r) (hC : C ≤ 28)
    (hwin_mul : ∀ M r', 0 < r' → r' ≤ M → M ≤ u * r' → ∃ d, d ∣ u ∧ M ≤ d * r' ∧ d * r' ≤ 5 * M)
    (hprimes_r : ∀ p, p.Prime → p ∣ r → p ≤ 83)
    (h2sig : 2 ∣ ∑ d ∈ w.divisors, d)
    (hs_ge : 3 * w ≤ 4 * (∑ d ∈ w.properDivisors, d))
    (hcov : Covered w.properDivisors C ((∑ d ∈ w.properDivisors, d) - C))
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE_ge : C ≤ ∑ d ∈ n.divisors, d - 2 * n) :
    n.Pseudoperfect := by
  have hw_pos : 0 < w := by rw [hw_eq]; exact Nat.mul_pos (by omega) hr
  have hw_ge : 1000000 ≤ w := by rw [hw_eq]; exact le_trans hu (Nat.le_mul_of_pos_right u hr)
  have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
  have hqe_gt1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hw_pos hqe_pos
  have hw_lt_n : w < n := by
    rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqe_gt1 hw_pos
  have hw_dvd_n : w ∣ n := hn_eq ▸ dvd_mul_right w (q ^ e)
  have hw_pdiv : w ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hw_dvd_n, hw_lt_n⟩
  have hw_sub : w.properDivisors ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd1, hd2⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hd1.trans hw_dvd_n, hd2.trans hw_lt_n⟩
  set s := ∑ d ∈ w.properDivisors, d
  set sw := ∑ d ∈ w.divisors, d
  have hsw_eq : sw = s + w := @Nat.sum_divisors_eq_sum_properDivisors_add_self w
  have hw_def : sw < 2 * w := by
    have hd := hprim w hw_pdiv
    unfold Nat.Deficient at hd
    omega
  set D := 2 * w - sw
  have hD_even : 2 ∣ D := by
    obtain ⟨k, hk⟩ := h2sig
    exact ⟨w - k, by omega⟩
  have hD_ge2 : 2 ≤ D := by
    obtain ⟨k, hk⟩ := hD_even
    omega
  -- Key identity: sigma(n) = sw + q * sigma(m) where m = w * q^(e-1)
  set m := w * q ^ (e - 1)
  have hm_mul : m * q = n := by
    rw [hn_eq]
    have : q ^ (e - 1) * q = q ^ e := by
      rw [← pow_succ, Nat.sub_add_cancel he]
    calc w * q ^ (e - 1) * q = w * (q ^ (e - 1) * q) := by ring
      _ = w * q ^ e := by rw [this]
  have hm_pdiv : m ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨q, hm_mul.symm⟩, ?_⟩
    have hm_pos : 0 < m := Nat.mul_pos hw_pos (pow_pos hq.pos _)
    rw [← hm_mul]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hm_pos
  have hcop_wq : Nat.Coprime w (q ^ e) :=
    ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
  have hcop_wqe1 : Nat.Coprime w (q ^ (e - 1)) :=
    ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right (e - 1)
  have hsw_sig : sw = sigma 1 w := (sigma_one_apply w).symm
  have hsig_n : ∑ d ∈ n.divisors, d = sw * sigma 1 (q ^ e) := by
    rw [← sigma_one_apply, hsw_sig, hn_eq,
      isMultiplicative_sigma.map_mul_of_coprime hcop_wq]
  have hsig_m : ∑ d ∈ m.divisors, d = sw * sigma 1 (q ^ (e - 1)) := by
    rw [← sigma_one_apply, hsw_sig]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_wqe1
  have hsig_q_rec : sigma 1 (q ^ e) = 1 + q * sigma 1 (q ^ (e - 1)) := by
    have he1 : e = (e - 1) + 1 := (Nat.sub_add_cancel he).symm
    conv_lhs => rw [he1]
    rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq,
      Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']
  have hsig_split : ∑ d ∈ n.divisors, d = sw + q * ∑ d ∈ m.divisors, d := by
    rw [hsig_n, hsig_m, hsig_q_rec]
    ring
  have hm_def : ∑ d ∈ m.divisors, d < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    have hmt := @Nat.sum_divisors_eq_sum_properDivisors_add_self m
    omega
  have hm_even : 2 ∣ ∑ d ∈ m.divisors, d := by
    rw [hsig_m]
    exact dvd_mul_of_dvd_left h2sig _
  have hm_gap : 2 ≤ 2 * m - ∑ d ∈ m.divisors, d := by
    obtain ⟨k, hk⟩ := hm_even
    omega
  have hab_n : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  set E := ∑ d ∈ n.divisors, d - 2 * n
  have hE_ub : E + 2 * q ≤ sw := by
    have h2n : 2 * n = q * (2 * m) := by rw [← hm_mul]; ring
    have hq2 : 2 * q ≤ q * (2 * m - ∑ d ∈ m.divisors, d) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left q hm_gap
    have hsub_mul : q * (2 * m - ∑ d ∈ m.divisors, d) = q * (2 * m) - q * ∑ d ∈ m.divisors, d :=
      Nat.mul_sub_left_distrib q (2 * m) _
    have hle_qm : q * ∑ d ∈ m.divisors, d ≤ q * (2 * m) := Nat.mul_le_mul_left q hm_def.le
    have hsub_le : 2 * q ≤ q * (2 * m) - q * ∑ d ∈ m.divisors, d := hsub_mul ▸ hq2
    have hle2 : q * ∑ d ∈ m.divisors, d + 2 * q ≤ 2 * n := by
      have hadd := Nat.add_le_add_right hsub_le (q * ∑ d ∈ m.divisors, d)
      rw [Nat.sub_add_cancel hle_qm] at hadd
      linarith
    have hle3 : ∑ d ∈ n.divisors, d + 2 * q ≤ sw + 2 * n := by linarith
    have hE_eq : E + 2 * n = ∑ d ∈ n.divisors, d := Nat.sub_add_cancel hab_n.le
    linarith
  -- Also D * q < 2 * w from n.Abundant:
  have hDq : D * q < 2 * w := by
    have hab : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    rw [hsig_n, hn_eq] at hab
    have hqp1 := SevenPrimeSupport.sigma_prime_pow_mul_pred_add_one hq e
    have hmul : 2 * w * q ^ e * (q - 1) < sw * (sigma 1 (q ^ e) * (q - 1)) := by
      have h1 : 2 * (w * q ^ e) * (q - 1) < sw * sigma 1 (q ^ e) * (q - 1) :=
        Nat.mul_lt_mul_of_pos_right hab (by have := hq.two_le; omega)
      linarith
    have hlt2 : 2 * w * (q - 1) * q ^ e < sw * q * q ^ e := by
      calc 2 * w * (q - 1) * q ^ e = 2 * w * q ^ e * (q - 1) := by ring
        _ < sw * (sigma 1 (q ^ e) * (q - 1)) := hmul
        _ ≤ sw * q ^ (e + 1) := Nat.mul_le_mul_left sw (by omega)
        _ = sw * q * q ^ e := by rw [pow_succ]; ring
    have hlt3 : 2 * w * (q - 1) < sw * q := (Nat.mul_lt_mul_right hqe_pos).mp hlt2
    exact D_mul_lt hq.one_lt.le hw_def hlt3
  have h31D : 31 * D < 2 * w := by
    calc 31 * D = D * 31 := mul_comm _ _
      _ ≤ D * q := Nat.mul_le_mul_left D hq31
      _ < 2 * w := hDq
  -- Case 1: E <= s - C
  by_cases h1 : E ≤ s - C
  · obtain ⟨t, ht, hsum⟩ := hcov E hE_ge h1
    exact pseudoperfect_of_excess_subset ha (ht.trans hw_sub) hsum
  -- Case 2: w + C <= E
  by_cases h2 : w + C ≤ E
  · have hlo : C ≤ E - w := by omega
    have hhi : E - w ≤ s - C := by omega
    obtain ⟨t, ht, hsum⟩ := hcov (E - w) hlo hhi
    have hw_not_t : w ∉ t := fun hm => lt_irrefl w (Nat.mem_properDivisors.mp (ht hm)).2
    refine pseudoperfect_of_excess_subset ha
      (Finset.insert_subset hw_pdiv (ht.trans hw_sub)) ?_
    rw [Finset.sum_insert hw_not_t, hsum]
    omega
  -- Case 3: s - C < E < w + C
  by_cases h3a : s - 2 * C + 1 < q
  · -- Subcase 3a: q huge -> D = 2 -> E < 4*C <= s - C, contradiction!
    have h3q : 2 * w < 3 * q := by omega
    have hD2 : D = 2 := by
      have : D < 3 := (Nat.mul_lt_mul_right hq.pos).mp (hDq.trans h3q)
      obtain ⟨k, hk⟩ := hD_even
      omega
    have hE_small : E < 4 * C := by omega
    omega
  -- Now q <= s - 2 * C + 1
  by_cases h3b : D + 2 * C ≤ q
  · -- Subcase 3b: insert q directly
    have hq_not : q ∉ w.properDivisors := fun hm => hqw (Nat.mem_properDivisors.mp hm).1
    have hq_pdiv : q ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) w, ?_⟩
      have hq_le_qe : q ≤ q ^ e := by
        simpa only [pow_one] using Nat.pow_le_pow_right hq.pos he
      have hw1 : 1 < w := by omega
      calc q ≤ q ^ e := hq_le_qe
        _ = 1 * q ^ e := (one_mul _).symm
        _ < w * q ^ e := Nat.mul_lt_mul_of_pos_right hw1 hqe_pos
        _ = n := hn_eq.symm
    have hcov_q := subsetSumIntervalInsert hq_not hcov (by omega)
    obtain ⟨t, ht, hsum⟩ := hcov_q E hE_ge (by omega)
    exact pseudoperfect_of_excess_subset ha
      (ht.trans (Finset.insert_subset hq_pdiv hw_sub)) hsum
  · -- Subcase 3c: q < D + 2 * C -> pick smooth divisor d' | w in [2*q, 10*q], set t = q * (w / d')
    have h2q_le_w : 2 * q ≤ w := by omega
    -- Get r' | r with r' <= 2*q and (r' = r or 2*q < 83 * r')
    obtain ⟨r', hr'r, hr'le, hor⟩ := smooth_prefix_divisor hr (by omega : 1 ≤ 2 * q) hprimes_r
    have hr'pos : 0 < r' := Nat.pos_of_dvd_of_pos hr'r hr
    have h2q_le_ur' : 2 * q ≤ u * r' := by
      rcases hor with rfl | hgt
      · rwa [← hw_eq]
      · calc 2 * q ≤ 83 * r' := by omega
          _ ≤ u * r' := Nat.mul_le_mul_right r' (by omega)
    obtain ⟨u', hu'u, hlo_d, hhi_d⟩ := hwin_mul (2 * q) r' hr'pos hr'le h2q_le_ur'
    set d' := u' * r'
    have hd'w : d' ∣ w := hw_eq ▸ mul_dvd_mul hu'u hr'r
    set v := w / d'
    have hvd' : v * d' = w := Nat.div_mul_cancel hd'w
    set x := q * v
    have hx_not : x ∉ w.properDivisors := fun hm =>
      hqw ((dvd_mul_right q v).trans (Nat.mem_properDivisors.mp hm).1)
    have hx_pdiv : x ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
      · rw [hn_eq]
        have hv_dvd : v ∣ w := ⟨d', hvd'.symm⟩
        have hq_dvd : q ∣ q ^ e := dvd_pow_self q (by omega)
        change q * v ∣ w * q ^ e
        rw [mul_comm q v]
        exact mul_dvd_mul hv_dvd hq_dvd
      · have hx_lt_w : x < w := by
          have hv_pos : 0 < v := Nat.pos_of_ne_zero fun hvz => by
            rw [hvz, zero_mul] at hvd'
            omega
          calc x = q * v := rfl
            _ < d' * v := Nat.mul_lt_mul_of_pos_right (by omega) hv_pos
            _ = w := by rw [mul_comm, hvd']
        exact hx_lt_w.trans hw_lt_n
    have h2x_le_w : 2 * x ≤ w := by
      calc 2 * x = (2 * q) * v := by ring
        _ ≤ d' * v := Nat.mul_le_mul_right v hlo_d
        _ = w := by rw [mul_comm, hvd']
    have hw_le_10x : w ≤ 10 * x := by
      calc w = d' * v := by rw [mul_comm, hvd']
        _ ≤ (5 * (2 * q)) * v := Nat.mul_le_mul_right v hhi_d
        _ = 10 * x := by ring
    have hcov_x := subsetSumIntervalInsert hx_not hcov (by omega)
    obtain ⟨t, ht, hsum⟩ := hcov_x E hE_ge (by omega)
    exact pseudoperfect_of_excess_subset ha
      (ht.trans (Finset.insert_subset hx_pdiv hw_sub)) hsum

theorem pseudoperfect_of_small_even_excess {n : ℕ}
    (ha : n.Abundant) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n) (h13 : 13 ∣ n)
    (hn17 : 17 < n)
    (heven : 2 ∣ ∑ d ∈ n.divisors, d - 2 * n)
    (hlt : ∑ d ∈ n.divisors, d - 2 * n < 28)
    (hne2 : ∑ d ∈ n.divisors, d - 2 * n ≠ 2)
    (hne4 : ∑ d ∈ n.divisors, d - 2 * n ≠ 4)
    (hne10 : ∑ d ∈ n.divisors, d - 2 * n ≠ 10)
    (h22 : ∑ d ∈ n.divisors, d - 2 * n = 22 → 17 ∣ n) :
    n.Pseudoperfect := by
  set E := ∑ d ∈ n.divisors, d - 2 * n
  have hmem : ∀ a, a ∣ n → a < n → a ∈ n.properDivisors :=
    fun a h1 h2 => Nat.mem_properDivisors.mpr ⟨h1, h2⟩
  have h1 : 1 ∈ n.properDivisors := hmem 1 (one_dvd n) (by linarith)
  have hp5 : 5 ∈ n.properDivisors := hmem 5 h5 (by linarith)
  have hp7 : 7 ∈ n.properDivisors := hmem 7 h7 (by linarith)
  have hp11 : 11 ∈ n.properDivisors := hmem 11 h11 (by linarith)
  have hp13 : 13 ∈ n.properDivisors := hmem 13 h13 (by linarith)
  obtain ⟨k, hk⟩ := heven
  have hk14 : k < 14 := by linarith
  interval_cases k
  · exact pseudoperfect_of_excess_subset (t := ∅) ha (Finset.empty_subset _)
      (by change _ = E; rw [hk]; simp)
  · exact absurd hk hne2
  · exact absurd hk hne4
  · exact pseudoperfect_of_excess_subset (t := {1, 5}) ha
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by change _ = E; rw [hk]; simp)
  · exact pseudoperfect_of_excess_subset (t := {1, 7}) ha
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by change _ = E; rw [hk]; simp)
  · exact absurd hk hne10
  · exact pseudoperfect_of_excess_subset (t := {5, 7}) ha
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by change _ = E; rw [hk]; simp)
  · exact pseudoperfect_of_excess_subset (t := {1, 13}) ha
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by change _ = E; rw [hk]; simp)
  · exact pseudoperfect_of_excess_subset (t := {5, 11}) ha
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by change _ = E; rw [hk]; simp)
  · exact pseudoperfect_of_excess_subset (t := {5, 13}) ha
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by change _ = E; rw [hk]; simp)
  · exact pseudoperfect_of_excess_subset (t := {7, 13}) ha
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by change _ = E; rw [hk]; simp)
  · have hp17 : 17 ∈ n.properDivisors := hmem 17 (h22 hk) hn17
    exact pseudoperfect_of_excess_subset (t := {5, 17}) ha
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by change _ = E; rw [hk]; simp)
  · exact pseudoperfect_of_excess_subset (t := {11, 13}) ha
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
      (by change _ = E; rw [hk]; simp)
  · exact pseudoperfect_of_excess_subset (t := {1, 5, 7, 13}) ha
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
      (by change _ = E; rw [hk]; simp)


def LIMIT : ℕ := 10 ^ 21

def sigmaPP (p e : ℕ) : ℕ := (p ^ (e + 1) - 1) / (p - 1)

def checkE2Range (w s D p9_min E q : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * q * q ≥ LIMIT then true
    else if D * q ≥ 2 * w then true
    else
      let Ac := 2 * w - D * q
      let rhs := s + E * (q - 1)
      if rhs % (Ac * q * q) == 0 then false
      else checkE2Range w s D p9_min E (q + 1) fuel

def checkLeaf (w s p8 p9_min E : ℕ) : Bool :=
  if s ≥ 2 * w then true
  else if s * p9_min ≤ 2 * w * (p9_min - 1) then true
  else
    let D := 2 * w - s
    let e1Bad :=
      s > E && (s - E) % D == 0 &&
        let q := (s - E) / D
        q > p8 && w * q < LIMIT
    if e1Bad then false
    else if w * p9_min * p9_min ≥ LIMIT then true
    else
      let num := 2 * w * p9_min * p9_min - s
      let den := D * p9_min * p9_min + E
      let lo := max p9_min ((num + den - 1) / den)
      checkE2Range w s D p9_min E lo 30

def forbOk (forb : List ℕ) (sp : ℕ) : Bool :=
  forb.all (fun q => sp % q != 0)

def remMinProd (step : ℕ) (ps : List ℕ) (p9_min : ℕ) : ℕ :=
  ps.foldl (fun acc p => acc * p ^ step) p9_min

def remNumProd (ps : List ℕ) (p9_min : ℕ) : ℕ :=
  ps.foldl (fun acc p => acc * p) p9_min

def remDenProd (ps : List ℕ) (p9_min : ℕ) : ℕ :=
  ps.foldl (fun acc p => acc * (p - 1)) (p9_min - 1)

def dfsExpLoop (p step p8 p9_min E remMin remNum remDen : ℕ)
    (forb : List ℕ) (w s : ℕ)
    (recurse : ℕ → ℕ → Bool) (pw sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * pw * remMin ≥ LIMIT then true
    else
      let okCur :=
        if forbOk forb sp then
          let nw := w * pw
          let ns := s * sp
          if ns < 2 * nw && ns * remNum > 2 * nw * remDen then
            recurse nw ns
          else true
        else true
      if !okCur then false
      else
        let pw' := pw * p ^ step
        let sp' := if step == 1 then sp * p + 1 else (sp * p + 1) * p + 1
        dfsExpLoop p step p8 p9_min E remMin remNum remDen forb w s recurse pw' sp' fuel

def dfsCheck (p8 p9_min E : ℕ) (forb : List ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], w, s => checkLeaf w s p8 p9_min E
  | p :: rest, w, s =>
    let step := if E == 4 then 2 else 1
    let remMin := remMinProd step rest p9_min
    let remNum := remNumProd rest p9_min
    let remDen := remDenProd rest p9_min
    let pw0 := p ^ step
    let sp0 := if step == 1 then p + 1 else p * p + p + 1
    dfsExpLoop p step p8 p9_min E remMin remNum remDen forb w s
      (dfsCheck p8 p9_min E forb rest) pw0 sp0 30

def checkPrefixE (P8 : List ℕ) (p9_min E : ℕ) : Bool :=
  let forb := P8.filter (fun q => E % q != 0)
  let p8 := P8.getLastD 0
  dfsCheck p8 p9_min E forb P8.tail 5 6

def checkPrefix (P8 : List ℕ) (p9_min : ℕ) : Bool :=
  let es := if P8.contains 17 then [2, 4, 10] else [2, 4, 10, 22]
  es.all (fun E => checkPrefixE P8 p9_min E)

lemma sigma_one_apply_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simpa [Finset.sum_range_succ, add_comm] using h

lemma sigma_prime_pow_succ {p k : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ (k + 1)) = sigma 1 (p ^ k) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp only [pow_succ]

lemma checkE2Range_sound : ∀ {fuel w s D p9_min E q_cur q e : ℕ},
    checkE2Range w s D p9_min E q_cur fuel = true →
    1 ≤ q → 2 ≤ e → q_cur ≤ q →
    w * q ^ e < LIMIT →
    D * q < 2 * w →
    (2 * w - D * q) * q ^ e = s + E * (q - 1) →
    False
  | 0, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _ => by simp [checkE2Range] at hchk
  | fuel + 1, w, s, D, p9_min, E, q_cur, q, e, hchk, hq1, he, hle, hlim, hDq, heq => by
    simp only [checkE2Range] at hchk
    split_ifs at hchk with h1 h2 h3
    · have hq2 : q_cur * q_cur ≤ q ^ e := by
        calc q_cur * q_cur ≤ q * q := Nat.mul_le_mul hle hle
          _ = q ^ 2 := (sq q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
      have : w * q_cur * q_cur ≤ w * q ^ e := by
        calc w * q_cur * q_cur = w * (q_cur * q_cur) := by ring
          _ ≤ w * q ^ e := Nat.mul_le_mul_left w hq2
      omega
    · have : D * q_cur ≤ D * q := Nat.mul_le_mul_left D hle
      omega
    · by_cases hqq : q = q_cur
      · subst hqq
        have hq2_dvd : q * q ∣ q ^ e := by
          rw [← sq]
          exact pow_dvd_pow q he
        have hdvd : (2 * w - D * q) * q * q ∣ s + E * (q - 1) := by
          rw [← heq, mul_assoc]
          exact mul_dvd_mul_left (2 * w - D * q) hq2_dvd
        have hmod : (s + E * (q - 1)) % ((2 * w - D * q) * q * q) = 0 :=
          Nat.mod_eq_zero_of_dvd hdvd
        simp [hmod] at h3
      · exact checkE2Range_sound hchk hq1 he (by omega) hlim hDq heq

lemma key_e2_eq {w s q qe E : ℕ}
    (hq1 : 1 ≤ q) (hs : s ≤ 2 * w) (hDq : (2 * w - s) * q ≤ 2 * w)
    (h1 : s * (qe * q) = (2 * w * qe + E) * (q - 1) + s) :
    (2 * w - (2 * w - s) * q) * qe = s + E * (q - 1) := by
  zify [hq1, hs, hDq] at h1 ⊢
  ring_nf at h1 ⊢
  linarith

lemma lo_bound_e2 {w s D p2 q E : ℕ}
    (hDql : D * q ≤ 2 * w) (hs_le : s ≤ 2 * w * p2)
    (h1 : (2 * w - D * q) * p2 ≤ s + E * (q - 1))
    (h2 : E * (q - 1) ≤ E * q) :
    2 * w * p2 - s ≤ (D * p2 + E) * q := by
  zify [hDql, hs_le] at h1 h2 ⊢
  ring_nf at h1 h2 ⊢
  linarith

lemma checkLeaf_sound {n w p8 p9_min q e E : ℕ}
    (hchk : checkLeaf w (sigma 1 w) p8 p9_min E = true)
    (hn_eq : n = w * q ^ e) (hn_lim : n < LIMIT)
    (_hw_pos : 0 < w) (hq : q.Prime) (hqw : ¬ q ∣ w) (he : 1 ≤ e)
    (hp8q : p8 < q) (hp9q : p9_min ≤ q) (hp9_ge2 : 2 ≤ p9_min) (hE_pos : 0 < E)
    (hw_def : sigma 1 w < 2 * w)
    (hsig_n : sigma 1 n = 2 * n + E) : False := by
  set s := sigma 1 w
  have hcop : Nat.Coprime w (q ^ e) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
  have hsn : sigma 1 n = s * sigma 1 (q ^ e) := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
  have hq1_lt : 2 * w * (q - 1) < s * q := by
    have h1 : 2 * w * q ^ e < s * sigma 1 (q ^ e) := by rw [← hsn, hsig_n, hn_eq]; linarith
    have hqp := SevenPrimeSupport.sigma_prime_pow_mul_pred_add_one hq e
    have h2 : 2 * w * (q - 1) * q ^ e < s * q * q ^ e := by
      calc 2 * w * (q - 1) * q ^ e = (2 * w * q ^ e) * (q - 1) := by ring
        _ < (s * sigma 1 (q ^ e)) * (q - 1) := Nat.mul_lt_mul_of_pos_right h1 (by have := hq.two_le; omega)
        _ = s * (sigma 1 (q ^ e) * (q - 1)) := by ring
        _ ≤ s * q ^ (e + 1) := Nat.mul_le_mul_left s (by omega)
        _ = s * q * q ^ e := by rw [pow_succ]; ring
    exact (Nat.mul_lt_mul_right hqe_pos).mp h2
  have hp9_gt : 2 * w * (p9_min - 1) < s * p9_min := by
    have hstep : q * (p9_min - 1) ≤ (q - 1) * p9_min := by
      zify [show 1 ≤ p9_min by omega, show 1 ≤ q by omega]
      nlinarith
    have h1 : 2 * w * (p9_min - 1) * q < s * p9_min * q := by
      calc 2 * w * (p9_min - 1) * q = 2 * w * (q * (p9_min - 1)) := by ring
        _ ≤ 2 * w * ((q - 1) * p9_min) := Nat.mul_le_mul_left (2 * w) hstep
        _ = (2 * w * (q - 1)) * p9_min := by ring
        _ < (s * q) * p9_min := Nat.mul_lt_mul_of_pos_right hq1_lt (by omega)
        _ = s * p9_min * q := by ring
    exact (Nat.mul_lt_mul_right hq.pos).mp h1
  simp only [checkLeaf] at hchk
  rw [if_neg (by omega), if_neg (by omega)] at hchk
  set D := 2 * w - s
  have hD_pos : 0 < D := by omega
  have hDq : D * q < 2 * w := by
    dsimp only [D]
    zify [show 1 ≤ q by omega, hw_def.le] at hq1_lt ⊢
    nlinarith
  by_cases he1 : e = 1
  · subst he1
    have hsq1 : sigma 1 (q ^ 1) = q + 1 := by
      rw [pow_one, sigma_one_apply_prime hq]
    rw [hsn, hsq1, hn_eq, pow_one] at hsig_n
    have hDq_eq : D * q + E = s := by
      dsimp only [D]
      zify [hw_def.le] at hsig_n ⊢
      nlinarith
    have hsE : E < s := by nlinarith
    have hdiv_eq : (s - E) / D = q := by
      have : s - E = q * D := by rw [mul_comm q D]; omega
      rw [this, Nat.mul_div_cancel _ hD_pos]
    have hmod_eq : (s - E) % D = 0 := by
      have : s - E = q * D := by rw [mul_comm q D]; omega
      rw [this, Nat.mul_mod_left]
    have hwq : w * q < LIMIT := by simpa [hn_eq] using hn_lim
    have he1Bad : (decide (s > E) && ((s - E) % D == 0) &&
        (decide ((s - E) / D > p8) && decide (w * ((s - E) / D) < LIMIT))) = true := by
      simp [hsE, hmod_eq, hdiv_eq, hp8q, hwq]
    simp [he1Bad] at hchk
  · have he2 : 2 ≤ e := by omega
    have hlim2 : w * p9_min * p9_min < LIMIT := by
      have h1 : p9_min * p9_min ≤ q ^ e := by
        calc p9_min * p9_min ≤ q * q := Nat.mul_le_mul hp9q hp9q
          _ = q ^ 2 := (sq q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos he2
      have h2 : w * p9_min * p9_min ≤ n := by
        rw [hn_eq]
        calc w * p9_min * p9_min = w * (p9_min * p9_min) := by ring
          _ ≤ w * q ^ e := Nat.mul_le_mul_left w h1
      omega
    split_ifs at hchk with hb1 hb2
    · omega
    · -- Prove (2 * w - D * q) * q ^ e = s + E * (q - 1)
      have hqp := SevenPrimeSupport.sigma_prime_pow_mul_pred_add_one hq e
      have hmul_eq : s * (sigma 1 (q ^ e) * (q - 1)) = (2 * w * q ^ e + E) * (q - 1) := by
        rw [← mul_assoc, ← hsn, hsig_n, hn_eq]
        ring
      have hkey : (2 * w - D * q) * q ^ e = s + E * (q - 1) := by
        have h1 : s * (q ^ e * q) = (2 * w * q ^ e + E) * (q - 1) + s := by
          have : s * (sigma 1 (q ^ e) * (q - 1) + 1) = s * q ^ (e + 1) :=
            congrArg (s * ·) hqp
          rw [pow_succ] at this
          linarith
        exact key_e2_eq hq.one_lt.le hw_def.le hDq.le h1
      -- Prove lo <= q
      have hlo_le : max p9_min
          ((2 * w * p9_min * p9_min - s + (D * p9_min * p9_min + E) - 1) /
            (D * p9_min * p9_min + E)) ≤ q := by
        apply max_le hp9q
        set num := 2 * w * p9_min * p9_min - s
        set den := D * p9_min * p9_min + E
        have hden_pos : 0 < den := by positivity
        have hbound : num ≤ den * q := by
          have hp2_le : p9_min * p9_min ≤ q ^ e := by
            calc p9_min * p9_min ≤ q * q := Nat.mul_le_mul hp9q hp9q
              _ = q ^ 2 := (sq q).symm
              _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos he2
          have h1 : (2 * w - D * q) * (p9_min * p9_min) ≤ s + E * (q - 1) := by
            rw [← hkey]
            exact Nat.mul_le_mul_left _ hp2_le
          have h2 : E * (q - 1) ≤ E * q := Nat.mul_le_mul_left E (Nat.sub_le q 1)
          have hs_le : s ≤ 2 * w * (p9_min * p9_min) := by
            have hp2_pos : 1 ≤ p9_min * p9_min := Nat.mul_pos (by omega) (by omega)
            calc s ≤ 2 * w := hw_def.le
              _ = 2 * w * 1 := (mul_one _).symm
              _ ≤ 2 * w * (p9_min * p9_min) := Nat.mul_le_mul_left (2 * w) hp2_pos
          have h3 := lo_bound_e2 hDq.le hs_le h1 h2
          simpa [num, den, mul_assoc] using h3
        have hdiv : (num + den - 1) / den ≤ q := by
          have : num + den - 1 < (q + 1) * den := by
            rw [add_mul, one_mul, mul_comm q den]
            omega
          have := (Nat.div_lt_iff_lt_mul hden_pos).mpr this
          omega
        exact hdiv
      exact checkE2Range_sound hchk hq.one_lt.le he2 hlo_le (hn_eq ▸ hn_lim) hDq hkey

lemma remMinProd_eq (step : ℕ) (ps : List ℕ) (p9_min : ℕ) :
    remMinProd step ps p9_min = p9_min * (ps.map (· ^ step)).prod := by
  unfold remMinProd
  induction ps generalizing p9_min with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih]
    ring

lemma remNumProd_eq (ps : List ℕ) (p9_min : ℕ) :
    remNumProd ps p9_min = p9_min * ps.prod := by
  unfold remNumProd
  induction ps generalizing p9_min with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.prod_cons]
    rw [ih]
    ring

lemma remDenProd_eq (ps : List ℕ) (p9_min : ℕ) :
    remDenProd ps p9_min = (p9_min - 1) * (ps.map (· - 1)).prod := by
  unfold remDenProd
  induction ps generalizing p9_min with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have hfold : ∀ (init : ℕ) (l : List ℕ),
        l.foldl (fun acc x => acc * (x - 1)) init = init * (l.map (· - 1)).prod := by
      intro init l
      induction l generalizing init with
      | nil => simp
      | cons a as ihl =>
        simp only [List.foldl_cons, List.map_cons, List.prod_cons]
        rw [ihl]; ring
    rw [hfold]
    ring

lemma sigma_prime_pow_even_of_odd_exp {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    2 ∣ sigma 1 (p ^ (2 * k + 1)) := by
  induction k with
  | zero =>
    rw [mul_zero, zero_add, pow_one, sigma_one_apply_prime hp]
    obtain ⟨m, rfl⟩ := hp_odd
    exact ⟨m + 1, by omega⟩
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [h1, sigma_prime_pow_succ hp, sigma_prime_pow_succ hp]
    obtain ⟨a, ha⟩ := ih
    obtain ⟨m, rfl⟩ := hp_odd
    refine ⟨a * (2 * m + 1) * (2 * m + 1) + m + 1, ?_⟩
    rw [ha]
    ring

lemma even_exp_of_excess_four {n p : ℕ} (hn_odd : Odd n) (hv5 : n.factorization 5 = 1)
    (hsig : sigma 1 n = 2 * n + 4) (hp : p.Prime) (hp5 : p ≠ 5) (hpn : p ∣ n) :
    2 ∣ n.factorization p := by
  by_contra hnot
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn_odd
  have hodd_a : ∃ k, n.factorization p = 2 * k + 1 := ⟨n.factorization p / 2, by omega⟩
  obtain ⟨k, hk⟩ := hodd_a
  have hp_odd : Odd p := by
    rw [Nat.odd_iff]
    by_contra h2
    have hp2 : p = 2 := by
      have := hp.eq_two_or_odd
      omega
    subst hp2
    exact (Nat.not_even_iff_odd.mpr hn_odd) (even_iff_two_dvd.mpr hpn)
  have h2p : 2 ∣ sigma 1 (p ^ n.factorization p) := hk ▸ sigma_prime_pow_even_of_odd_exp hp hp_odd
  have hcop5p : Nat.Coprime (5 ^ 1) (p ^ n.factorization p) := by
    rw [pow_one]
    exact ((Nat.coprime_primes (by decide) hp).mpr hp5.symm).pow_right _
  have h5_dvd : 5 ^ 1 ∣ n := by
    rw [← hv5]
    exact Nat.ordProj_dvd n 5
  have hp_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hmul_dvd : 5 ^ 1 * p ^ n.factorization p ∣ n := hcop5p.mul_dvd_of_dvd_of_dvd h5_dvd hp_dvd
  have hcop_rest : Nat.Coprime (5 ^ 1 * p ^ n.factorization p) (n / (5 ^ 1 * p ^ n.factorization p)) := by
    apply Nat.Coprime.mul_left
    · rw [pow_one]
      apply (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
      intro h5r
      have h25 : 5 ^ 2 ∣ n := by
        have hmul := Nat.mul_div_cancel' hmul_dvd
        rw [← hmul, sq]
        have : 5 * 5 ∣ 5 ^ 1 * p ^ n.factorization p * (n / (5 ^ 1 * p ^ n.factorization p)) := by
          calc 5 * 5 ∣ 5 * (n / (5 ^ 1 * p ^ n.factorization p)) := mul_dvd_mul_left 5 h5r
            _ ∣ (5 ^ 1 * p ^ n.factorization p) * (n / (5 ^ 1 * p ^ n.factorization p)) := by
              rw [pow_one]; exact mul_dvd_mul_right (dvd_mul_right 5 _) _
        exact this
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hn0).mp h25
      omega
    · apply Nat.Coprime.pow_left
      apply (hp.coprime_iff_not_dvd).mpr
      intro hpr
      have hpa1 : p ^ (n.factorization p + 1) ∣ n := by
        have hmul := Nat.mul_div_cancel' hmul_dvd
        rw [pow_succ]
        conv_rhs => rw [← hmul]
        calc p ^ n.factorization p * p ∣ p ^ n.factorization p * (n / (5 ^ 1 * p ^ n.factorization p)) :=
              mul_dvd_mul_left _ hpr
          _ ∣ (5 ^ 1 * p ^ n.factorization p) * (n / (5 ^ 1 * p ^ n.factorization p)) :=
              mul_dvd_mul_right (dvd_mul_left _ _) _
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hn0).mp hpa1
      omega
  have hsig_dvd : sigma 1 (5 ^ 1) * sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
    have hmul := Nat.mul_div_cancel' hmul_dvd
    conv_rhs => rw [← hmul]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_rest,
      isMultiplicative_sigma.map_mul_of_coprime hcop5p]
    exact dvd_mul_right _ _
  have h25 : 2 ∣ sigma 1 (5 ^ 1) := by
    rw [pow_one, sigma_one_apply_prime (by decide : Nat.Prime 5)]
    decide
  have h4 : 4 ∣ sigma 1 n := (mul_dvd_mul h25 h2p).trans hsig_dvd
  rw [hsig] at h4
  obtain ⟨m, rfl⟩ := hn_odd
  obtain ⟨t, ht⟩ := h4
  omega

lemma not_dvd_sigma_pp_of_excess {n p r E : ℕ} (hn0 : n ≠ 0)
    (hsig : sigma 1 n = 2 * n + E) (hp : p.Prime) (hrn : r ∣ n) (hrE : ¬ r ∣ E) :
    ¬ r ∣ sigma 1 (p ^ n.factorization p) := by
  intro hrsp
  have hcop : Nat.Coprime (p ^ n.factorization p) (ordCompl[p] n) :=
    (Nat.coprime_ordCompl hp hn0).pow_left _
  have hsn : sigma 1 n = sigma 1 (p ^ n.factorization p) * sigma 1 (ordCompl[p] n) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  have hrsig : r ∣ sigma 1 n := hsn ▸ dvd_mul_of_dvd_left hrsp _
  rw [hsig] at hrsig
  have hr2n : r ∣ 2 * n := dvd_mul_of_dvd_right hrn 2
  exact hrE ((Nat.dvd_add_right hr2n).mp hrsig)

lemma dfsExpLoop_sound : ∀ {fuel k pw sp p step p8 p9_min E remMin remNum remDen : ℕ}
    {forb : List ℕ} {w s m : ℕ}
    {recurse : ℕ → ℕ → Bool},
    dfsExpLoop p step p8 p9_min E remMin remNum remDen forb w s recurse pw sp fuel = true →
    p.Prime → (step = 1 ∨ step = 2) →
    k ≤ m → pw = p ^ (step * k) → sp = sigma 1 (p ^ (step * k)) →
    w * p ^ (step * m) * remMin < LIMIT →
    forbOk forb (sigma 1 (p ^ (step * m))) = true →
    s * sigma 1 (p ^ (step * m)) < 2 * (w * p ^ (step * m)) →
    2 * (w * p ^ (step * m)) * remDen < (s * sigma 1 (p ^ (step * m))) * remNum →
    (recurse (w * p ^ (step * m)) (s * sigma 1 (p ^ (step * m))) = true → False) →
    False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _ => by
      simp [dfsExpLoop] at hchk
  | fuel + 1, k, pw, sp, p, step, p8, p9_min, E, remMin, remNum, remDen,
      forb, w, s, m, recurse, hchk, hp, hstep, hkm, hpw, hsp, hlim, hforb, hdef, hab, hrec => by
    simp only [dfsExpLoop] at hchk
    have hpw_le : pw ≤ p ^ (step * m) := by
      rw [hpw]
      exact Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left step hkm)
    have hlim_cur : w * pw * remMin < LIMIT := by
      have : w * pw * remMin ≤ w * p ^ (step * m) * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left w hpw_le)
      omega
    rw [if_neg (by omega)] at hchk
    by_cases hkeq : k = m
    · subst hkeq
      rw [hpw, hsp, hforb] at hchk
      simp only [ite_true] at hchk
      have hcond : (decide (s * sigma 1 (p ^ (step * k)) < 2 * (w * p ^ (step * k))) &&
          decide (s * sigma 1 (p ^ (step * k)) * remNum > 2 * (w * p ^ (step * k)) * remDen)) = true := by
        simp [hdef, hab]
      rw [if_pos hcond] at hchk
      cases hrv : recurse (w * p ^ (step * k)) (s * sigma 1 (p ^ (step * k))) with
      | false => simp [hrv] at hchk
      | true => exact hrec hrv
    · have hklt : k + 1 ≤ m := by omega
      have hnext : dfsExpLoop p step p8 p9_min E remMin remNum remDen forb w s recurse
          (pw * p ^ step) (if step == 1 then sp * p + 1 else (sp * p + 1) * p + 1) fuel = true := by
        split_ifs at hchk <;> simp_all
      have hpw' : pw * p ^ step = p ^ (step * (k + 1)) := by
        rw [hpw, ← pow_add, show step * k + step = step * (k + 1) by ring]
      have hsp' : (if step == 1 then sp * p + 1 else (sp * p + 1) * p + 1) =
          sigma 1 (p ^ (step * (k + 1))) := by
        rcases hstep with rfl | rfl
        · simp only [beq_self_eq_true, ite_true, one_mul, hsp]
          exact (sigma_prime_pow_succ hp).symm
        · simp only [show ((2 : ℕ) == 1) = false by decide, Bool.false_eq_true, ite_false, hsp]
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, sigma_prime_pow_succ hp,
            sigma_prime_pow_succ hp]
      exact dfsExpLoop_sound hnext hp hstep hklt hpw' hsp' hlim hforb hdef hab hrec

lemma prime_dvd_map_pow_prod {r : ℕ} (hr : r.Prime) {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, x.Prime) → r ∣ (l.map (fun x => x ^ f x)).prod → r ∈ l
  | [], _, h => by simp at h; exact (hr.ne_one h).elim
  | a :: as, hpr, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases hr.dvd_mul.mp h with h1 | h2
    · have ha := hpr a (by simp)
      have heq := (Nat.prime_dvd_prime_iff_eq hr ha).mp (hr.dvd_of_dvd_pow h1)
      simp [heq]
    · exact List.mem_cons_of_mem a (prime_dvd_map_pow_prod hr (fun x hx => hpr x (by simp [hx])) h2)

lemma prod_map_pow_le_of_le (l : List ℕ) (step : ℕ) (f : ℕ → ℕ)
    (hpos : ∀ r ∈ l, 0 < r) (hle : ∀ r ∈ l, step ≤ f r) :
    (l.map (· ^ step)).prod ≤ (l.map (fun r => r ^ f r)).prod := by
  induction l with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul
      (Nat.pow_le_pow_right (hpos r (by simp)) (hle r (by simp)))
      (ih (fun x hx => hpos x (by simp [hx])) (fun x hx => hle x (by simp [hx])))

lemma dfsCheck_sound : ∀ {rest : List ℕ} {w n p8 p9_min q e E : ℕ} {forb : List ℕ}
    {f : ℕ → ℕ},
    dfsCheck p8 p9_min E forb rest w (sigma 1 w) = true →
    rest.Pairwise (· < ·) →
    (∀ p ∈ rest, p.Prime) →
    q.Prime → p8 < q → p9_min ≤ q → 2 ≤ p9_min → 1 ≤ e → 0 < E →
    (∀ p ∈ rest, p < q) →
    0 < w → (∀ p ∈ rest, ¬ p ∣ w) → ¬ q ∣ w →
    n = w * (rest.map (fun p => p ^ f p)).prod * q ^ e →
    n < LIMIT →
    (∀ p ∈ rest, (if E == 4 then 2 else 1) ≤ f p ∧ (if E == 4 then 2 else 1) ∣ f p) →
    (∀ p ∈ rest, ∀ r ∈ forb, ¬ r ∣ sigma 1 (p ^ f p)) →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    sigma 1 n = 2 * n + E →
    False
  | [], w, n, p8, p9_min, q, e, E, forb, f, hchk, _, _, hq, hp8q, hp9q, hp9_ge2, he, hE,
      _, hw_pos, _, hqw, hn_eq, hn_lim, _, _, hprim, hsig_n => by
    simp only [dfsCheck] at hchk
    simp only [List.map_nil, List.prod_nil, mul_one] at hn_eq
    have hw_pdiv : w ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_right w _, ?_⟩
      rw [hn_eq]
      have h1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left h1 hw_pos
    have hw_def : sigma 1 w < 2 * w := by
      have hd := hprim w hw_pdiv
      unfold Nat.Deficient at hd
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    exact checkLeaf_sound hchk hn_eq hn_lim hw_pos hq hqw he hp8q hp9q hp9_ge2 hE hw_def hsig_n
  | p :: rest', w, n, p8, p9_min, q, e, E, forb, f, hchk, hpw, hpr, hq, hp8q, hp9q, hp9_ge2,
      he, hE, hltq, hw_pos, hndw, hqw, hn_eq, hn_lim, hexp, hforb_spec, hprim, hsig_n => by
    simp only [dfsCheck] at hchk
    set step := if E == 4 then 2 else 1
    have hstep_cases : step = 1 ∨ step = 2 := by
      unfold step; split_ifs <;> simp
    have hp : p.Prime := hpr p (by simp)
    have ⟨ha_ge, ha_dvd⟩ := hexp p (by simp)
    obtain ⟨m, hm_eq⟩ := ha_dvd
    have hm_pos : 1 ≤ m := by
      rcases hstep_cases with hs | hs <;> rw [hs] at ha_ge hm_eq <;> omega
    have hpw0 : p ^ step = p ^ (step * 1) := by simp
    have hsp0 : (if step == 1 then p + 1 else p * p + p + 1) = sigma 1 (p ^ (step * 1)) := by
      rcases hstep_cases with hs | hs
      · simp [hs, sigma_one_apply_prime hp]
      · simp only [hs, show ((2 : ℕ) == 1) = false by decide, Bool.false_eq_true, ite_false, mul_one]
        rw [show (2 : ℕ) = 1 + 1 by rfl, sigma_prime_pow_succ hp, pow_one,
          sigma_one_apply_prime hp]
        ring
    have hpw_rest' : rest'.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
    have hpr_rest' : ∀ r ∈ rest', r.Prime := fun r hr => hpr r (by simp [hr])
    have hp_lt_rest' : ∀ r ∈ rest', p < r := (List.pairwise_cons.mp hpw).1
    have hp_lt_q : p < q := hltq p (by simp)
    have hpw_pos : 0 < p ^ f p := pow_pos hp.pos _
    set nw := w * p ^ f p
    have hnw_pos : 0 < nw := Nat.mul_pos hw_pos hpw_pos
    have hcop_wp : Nat.Coprime w (p ^ f p) :=
      ((hp.coprime_iff_not_dvd.mpr (hndw p (by simp))).symm).pow_right _
    have hsig_nw : sigma 1 nw = sigma 1 w * sigma 1 (p ^ f p) :=
      isMultiplicative_sigma.map_mul_of_coprime hcop_wp
    set tail := (rest'.map (fun r => r ^ f r)).prod * q ^ e
    have hn_split : n = nw * tail := by
      simp only [List.map_cons, List.prod_cons] at hn_eq
      rw [hn_eq]; ring
    have htail_ge2 : 2 ≤ tail := by
      have hprod_pos : 0 < (rest'.map (fun r => r ^ f r)).prod := by
        apply List.prod_pos
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact pow_pos (hpr_rest' r hr).pos _
      have hqe2 : 2 ≤ q ^ e := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
      have : 1 * 2 ≤ (rest'.map (fun r => r ^ f r)).prod * q ^ e := Nat.mul_le_mul hprod_pos hqe2
      omega
    have hnw_pdiv : nw ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨hn_split ▸ dvd_mul_right nw tail, ?_⟩
      rw [hn_split]
      have : nw * 1 < nw * tail := Nat.mul_lt_mul_of_pos_left (by omega) hnw_pos
      simpa using this
    have hnw_def : sigma 1 w * sigma 1 (p ^ f p) < 2 * (w * p ^ f p) := by
      rw [← hsig_nw]
      have hd := hprim nw hnw_pdiv
      unfold Nat.Deficient at hd
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    -- remMinProd <= tail
    have hremMin_le : remMinProd step rest' p9_min ≤ tail := by
      rw [remMinProd_eq]
      have h1 : p9_min ≤ q ^ e := le_trans hp9q (Nat.le_self_pow (by omega) q)
      have h2 : (rest'.map (· ^ step)).prod ≤ (rest'.map (fun r => r ^ f r)).prod :=
        prod_map_pow_le_of_le rest' step f
          (fun r hr => (hpr_rest' r hr).pos)
          (fun r hr => (hexp r (by simp [hr])).1)
      calc p9_min * (rest'.map (· ^ step)).prod
          ≤ q ^ e * (rest'.map (fun r => r ^ f r)).prod := Nat.mul_le_mul h1 h2
        _ = tail := by ring
    have hlim_cur : w * p ^ (step * m) * remMinProd step rest' p9_min < LIMIT := by
      rw [← hm_eq]
      calc nw * remMinProd step rest' p9_min ≤ nw * tail := Nat.mul_le_mul_left nw hremMin_le
        _ = n := hn_split.symm
        _ < LIMIT := hn_lim
    -- forbOk
    have hforb_cur : forbOk forb (sigma 1 (p ^ (step * m))) = true := by
      rw [← hm_eq, forbOk, List.all_eq_true]
      intro r hr
      simp only [bne_iff_ne, ne_eq]
      intro hmod
      exact hforb_spec p (by simp) r hr (Nat.dvd_of_mod_eq_zero hmod)
    -- Abundancy bound: 2 * nw * remDenProd < sigma 1 nw * remNumProd
    have hcop_nw_tail : Nat.Coprime nw tail := by
      apply Nat.Coprime.mul_right
      · apply coprime_list_prod_right
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        have hrp := hpr_rest' r hr
        apply Nat.Coprime.pow_right
        apply Nat.Coprime.mul_left
        · exact (hrp.coprime_iff_not_dvd.mpr (hndw r (by simp [hr]))).symm
        · exact ((Nat.coprime_primes hp hrp).mpr (Nat.ne_of_lt (hp_lt_rest' r hr))).pow_left _
      · apply Nat.Coprime.pow_right
        apply Nat.Coprime.mul_left
        · exact (hq.coprime_iff_not_dvd.mpr hqw).symm
        · exact ((Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hp_lt_q)).pow_left _
    have hpf_tail : tail.primeFactors = (q :: rest').toFinset := by
      ext r
      simp only [Nat.mem_primeFactors, ne_eq, show tail ≠ 0 by omega, not_false_eq_true, and_true,
        List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
      constructor
      · rintro ⟨hr, hrt⟩
        rcases hr.dvd_mul.mp hrt with h1 | h2
        · exact Or.inr (prime_dvd_map_pow_prod hr hpr_rest' h1)
        · have hrq := hr.dvd_of_dvd_pow h2
          exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hq).mp hrq)
      · rintro (rfl | hr)
        · exact ⟨hq, dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _⟩
        · have hrp := hpr_rest' r hr
          have hrf : 1 ≤ f r := by
            have := (hexp r (by simp [hr])).1
            rcases hstep_cases with hs | hs <;> rw [hs] at this <;> omega
          have hmem : r ^ f r ∈ rest'.map (fun x => x ^ f x) := List.mem_map.mpr ⟨r, hr, rfl⟩
          exact ⟨hrp, dvd_mul_of_dvd_left ((dvd_pow_self r (by omega)).trans (List.dvd_prod hmem)) _⟩
    have hnd_qrest : (q :: rest').Nodup := by
      rw [List.nodup_cons]
      exact ⟨fun h => lt_irrefl q (hltq q (by simp [h])), hpw_rest'.imp Nat.ne_of_lt⟩
    have hprod_pf : ∏ r ∈ tail.primeFactors, r = q * rest'.prod := by
      rw [hpf_tail, List.prod_toFinset _ hnd_qrest]; simp
    have hpred_pf : ∏ r ∈ tail.primeFactors, (r - 1) = (q - 1) * (rest'.map (· - 1)).prod := by
      rw [hpf_tail]
      have h1 : ∀ (l : List ℕ), l.Nodup → ∏ r ∈ l.toFinset, (r - 1) = (l.map (· - 1)).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ihl =>
          obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hl
          rw [List.toFinset_cons, Finset.prod_insert (by simpa using hna),
            List.map_cons, List.prod_cons, ihl hnd']
      rw [h1 _ hnd_qrest, List.map_cons, List.prod_cons]
    have hsig_tail_lt := SevenPrimeSupport.sigma_mul_prod_pred_lt tail htail_ge2
    rw [hprod_pf, hpred_pf] at hsig_tail_lt
    have hab_cur : 2 * (w * p ^ (step * m)) * remDenProd rest' p9_min <
        (sigma 1 w * sigma 1 (p ^ (step * m))) * remNumProd rest' p9_min := by
      rw [← hm_eq, ← hsig_nw, remDenProd_eq, remNumProd_eq]
      have hsn_eq : sigma 1 nw * sigma 1 tail = 2 * (nw * tail) + E := by
        rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_nw_tail, ← hn_split, hsig_n]
      have hlt_main : 2 * nw * tail < sigma 1 nw * sigma 1 tail := by linarith
      have hden_pos : 0 < (q - 1) * (rest'.map (· - 1)).prod := by
        apply Nat.mul_pos (by have := hq.two_le; omega)
        apply List.prod_pos
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        have := (hpr_rest' r hr).two_le; omega
      have h1 : 2 * nw * tail * ((q - 1) * (rest'.map (· - 1)).prod) <
          sigma 1 nw * (tail * (q * rest'.prod)) := by
        calc 2 * nw * tail * ((q - 1) * (rest'.map (· - 1)).prod)
            < (sigma 1 nw * sigma 1 tail) * ((q - 1) * (rest'.map (· - 1)).prod) :=
              Nat.mul_lt_mul_of_pos_right hlt_main hden_pos
          _ = sigma 1 nw * (sigma 1 tail * ((q - 1) * (rest'.map (· - 1)).prod)) := by ring
          _ < sigma 1 nw * (tail * (q * rest'.prod)) :=
              Nat.mul_lt_mul_of_pos_left hsig_tail_lt (by
                have : 0 < sigma 1 nw := by
                  rw [sigma_one_apply]
                  exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hnw_pos)
                    ⟨1, Nat.one_mem_divisors.mpr hnw_pos.ne'⟩
                exact this)
      have h2 : 2 * nw * ((q - 1) * (rest'.map (· - 1)).prod) <
          sigma 1 nw * (q * rest'.prod) := by
        have htail_pos : 0 < tail := by omega
        exact (Nat.mul_lt_mul_left htail_pos).mp (by linarith)
      have hq_mono : q * (p9_min - 1) ≤ (q - 1) * p9_min := by
        zify [show 1 ≤ p9_min by omega, show 1 ≤ q by omega]
        nlinarith
      have h3 : 2 * nw * ((p9_min - 1) * (rest'.map (· - 1)).prod) * q <
          sigma 1 nw * (p9_min * rest'.prod) * q := by
        calc 2 * nw * ((p9_min - 1) * (rest'.map (· - 1)).prod) * q
            = 2 * nw * (q * (p9_min - 1)) * (rest'.map (· - 1)).prod := by ring
          _ ≤ 2 * nw * ((q - 1) * p9_min) * (rest'.map (· - 1)).prod :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq_mono)
          _ = (2 * nw * ((q - 1) * (rest'.map (· - 1)).prod)) * p9_min := by ring
          _ < (sigma 1 nw * (q * rest'.prod)) * p9_min :=
              Nat.mul_lt_mul_of_pos_right h2 (by omega)
          _ = sigma 1 nw * (p9_min * rest'.prod) * q := by ring
      exact (Nat.mul_lt_mul_right hq.pos).mp h3
    apply dfsExpLoop_sound hchk hp hstep_cases hm_pos hpw0 hsp0 hlim_cur hforb_cur
      (hm_eq ▸ hnw_def) hab_cur
    intro hrec
    rw [← hm_eq, ← hsig_nw] at hrec
    have hnd_nw : ∀ r ∈ rest', ¬ r ∣ nw := by
      intro r hr hdiv
      have hrp := hpr_rest' r hr
      rcases hrp.dvd_mul.mp hdiv with h1 | h2
      · exact hndw r (by simp [hr]) h1
      · have h3 := hrp.dvd_of_dvd_pow h2
        have heq := (Nat.prime_dvd_prime_iff_eq hrp hp).mp h3
        have := hp_lt_rest' r hr
        omega
    have hq_nw : ¬ q ∣ nw := by
      intro hdiv
      rcases hq.dvd_mul.mp hdiv with h1 | h2
      · exact hqw h1
      · have h3 := hq.dvd_of_dvd_pow h2
        have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp h3
        omega
    exact dfsCheck_sound hrec hpw_rest' hpr_rest' hq hp8q hp9q hp9_ge2 he hE
      (fun r hr => hltq r (by simp [hr])) hnw_pos hnd_nw hq_nw
      (by rw [hn_split]; dsimp only [tail]; ring) hn_lim
      (fun r hr => hexp r (by simp [hr]))
      (fun r hr => hforb_spec r (by simp [hr]))
      hprim hsig_n

lemma getLastD_mem_of_cons (a d : ℕ) (t : List ℕ) : (a :: t).getLastD d ∈ a :: t := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil a t)]
  exact List.getLast_mem (List.cons_ne_nil a t)

lemma prod_map_eq_finset_prod_of_nodup {l : List ℕ} {g : ℕ → ℕ} (hnd : l.Nodup) :
    (l.map g).prod = ∏ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hna), ih hnd']

theorem checkPrefixE_sound {n p9_min q E : ℕ} {P8 : List ℕ}
    (hchk : checkPrefixE P8 p9_min E = true)
    (hn_lim : n < LIMIT) (hn_odd : Odd n) (hv5 : n.factorization 5 = 1)
    (hsort : n.primeFactors.sort (· ≤ ·) = P8 ++ [q])
    (hP8_hd : P8.head? = some 5)
    (hp9q : p9_min ≤ q) (hp9_ge2 : 2 ≤ p9_min) (hE_pos : 0 < E)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E) :
    False := by
  cases P8 with
  | nil => simp at hP8_hd
  | cons a t =>
    simp at hP8_hd
    subst hP8_hd
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn_odd
    have hsort_pw_le : (n.primeFactors.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hsort_nd : (n.primeFactors.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ (· ≤ ·)
    have hsort_pw : (n.primeFactors.sort (· ≤ ·)).Pairwise (· < ·) := by
      have h1 := hsort_pw_le.and hsort_nd
      exact h1.imp (fun {x y} h => lt_of_le_of_ne h.1 h.2)
    rw [hsort] at hsort_pw hsort_nd
    simp only [List.cons_append] at hsort_pw hsort_nd
    have hmem_pf : ∀ x, x ∈ 5 :: (t ++ [q]) ↔ x ∈ n.primeFactors := by
      intro x
      rw [← List.cons_append, ← hsort, Finset.mem_sort]
    have hpw_5 : ∀ x ∈ t ++ [q], 5 < x := (List.pairwise_cons.mp hsort_pw).1
    have hpw_tq : (t ++ [q]).Pairwise (· < ·) := (List.pairwise_cons.mp hsort_pw).2
    have hpw_t : t.Pairwise (· < ·) := (List.pairwise_append.mp hpw_tq).1
    have ht_lt_q : ∀ p ∈ t, p < q := fun p hp => (List.pairwise_append.mp hpw_tq).2.2 p hp q (by simp)
    have h5_lt_q : 5 < q := hpw_5 q (by simp)
    have hpr_all : ∀ x ∈ 5 :: (t ++ [q]), x.Prime := fun x hx =>
      Nat.prime_of_mem_primeFactors ((hmem_pf x).mp hx)
    have hpr_t : ∀ p ∈ t, p.Prime := fun p hp => hpr_all p (by simp [hp])
    have hq : q.Prime := hpr_all q (by simp)
    have hp8_lt_q : (5 :: t).getLastD 0 < q := by
      have hm := getLastD_mem_of_cons 5 0 t
      rcases List.mem_cons.mp hm with heq | hmt
      · rw [heq]; exact h5_lt_q
      · exact ht_lt_q _ hmt
    have hq_exp : 1 ≤ n.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((hmem_pf q).mp (by simp)))
    have hnd5 : ∀ p ∈ t, ¬ p ∣ 5 := by
      intro p hp hdiv
      have h5p := hpw_5 p (by simp [hp])
      have hle := Nat.le_of_dvd (by decide) hdiv
      omega
    have hnq5 : ¬ q ∣ 5 := by
      intro hdiv
      have hle := Nat.le_of_dvd (by decide) hdiv
      omega
    have hpf_eq : n.primeFactors = (5 :: (t ++ [q])).toFinset := by
      ext x
      rw [List.mem_toFinset, hmem_pf x]
    have hn_eq : n = 5 * (t.map (fun p => p ^ n.factorization p)).prod * q ^ n.factorization q := by
      have hprod := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization, hpf_eq,
        ← prod_map_eq_finset_prod_of_nodup hsort_nd] at hprod
      simp only [List.map_cons, List.map_append, List.map_nil,
        List.prod_cons, List.prod_append, List.prod_nil, mul_one, hv5, pow_one] at hprod
      linarith
    have hexp : ∀ p ∈ t, (if E == 4 then 2 else 1) ≤ n.factorization p ∧
        (if E == 4 then 2 else 1) ∣ n.factorization p := by
      intro p hp
      have hpfp : p ∈ n.primeFactors := (hmem_pf p).mp (by simp [hp])
      have hpos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpfp)
      by_cases hE4 : E = 4
      · subst hE4
        simp only [beq_self_eq_true, ite_true]
        have h2d := even_exp_of_excess_four hn_odd hv5 hsig_n (hpr_t p hp)
          (by have := hpw_5 p (by simp [hp]); omega) (Nat.dvd_of_mem_primeFactors hpfp)
        exact ⟨by obtain ⟨k, hk⟩ := h2d; omega, h2d⟩
      · simp only [beq_iff_eq, hE4, ite_false]
        exact ⟨hpos, one_dvd _⟩
    have hforb : ∀ p ∈ t, ∀ r ∈ (5 :: t).filter (fun q => E % q != 0),
        ¬ r ∣ sigma 1 (p ^ n.factorization p) := by
      intro p hp r hr
      simp only [List.mem_filter, bne_iff_ne, ne_eq] at hr
      have hrn : r ∣ n := Nat.dvd_of_mem_primeFactors ((hmem_pf r).mp (by
        rcases List.mem_cons.mp hr.1 with rfl | hrt
        · simp
        · simp [hrt]))
      have hrE : ¬ r ∣ E := fun hd => hr.2 (Nat.mod_eq_zero_of_dvd hd)
      exact not_dvd_sigma_pp_of_excess hn0 hsig_n (hpr_t p hp) hrn hrE
    simp only [checkPrefixE, List.tail_cons] at hchk
    have hsig5 : (6 : ℕ) = sigma 1 5 := by rw [sigma_one_apply_prime (by decide : Nat.Prime 5)]
    rw [hsig5] at hchk
    exact dfsCheck_sound hchk hpw_t hpr_t hq hp8_lt_q hp9q hp9_ge2 hq_exp hE_pos ht_lt_q
      (by decide) hnd5 hnq5 hn_eq hn_lim hexp hforb hprim hsig_n


-- Final assembly: core selection, prefix verification, and main theorem

def corePrimes1 : List ℕ := [5, 7, 11, 13, 17, 19]
def corePrimes2 : List ℕ := [5, 7, 11, 13, 17, 23, 29]
def corePrimes3 : List ℕ := [5, 7, 11, 13, 17, 23, 31]
def corePrimes4 : List ℕ := [5, 7, 11, 13, 19, 23, 29]
def corePrimes5 : List ℕ := [5, 7, 11, 13, 19, 23, 31]

def hasCore (P8 core : List ℕ) : Bool :=
  core.all (fun p => P8.contains p)

def prefixMetaOk (entry : List ℕ × ℕ) : Bool :=
  let P8 := entry.1
  let p9_min := entry.2
  (P8.head? == some 5) &&
  decide (31 ≤ p9_min) &&
  P8.all (fun p => decide (p ≤ 83)) &&
  (hasCore P8 corePrimes1 || hasCore P8 corePrimes2 || hasCore P8 corePrimes3 ||
   hasCore P8 corePrimes4 || hasCore P8 corePrimes5)

theorem validPrefixes8_metaOk : validPrefixes8.all prefixMetaOk = true := by decide

theorem validPrefixes8_smallExcessOk :
    validPrefixes8.all (fun entry => checkPrefix entry.1 entry.2) = true := by decide

lemma prod_dvd_of_pairwise_coprime {w : ℕ} : ∀ {l : List ℕ},
    l.Pairwise Nat.Coprime → (∀ p ∈ l, p ∣ w) → l.prod ∣ w
  | [], _, _ => one_dvd w
  | a :: as, hpw, hdvd => by
    rw [List.prod_cons]
    obtain ⟨hcop_a, hpw_as⟩ := List.pairwise_cons.mp hpw
    have ha : a ∣ w := hdvd a (by simp)
    have has : as.prod ∣ w :=
      prod_dvd_of_pairwise_coprime hpw_as (fun p hp => hdvd p (by simp [hp]))
    exact (coprime_list_prod_right hcop_a).mul_dvd_of_dvd_of_dvd ha has

lemma squarefree_prod_of_primes : ∀ {l : List ℕ},
    l.Nodup → (∀ p ∈ l, p.Prime) → Squarefree l.prod
  | [], _, _ => squarefree_one
  | p :: ps, hnd, hpr => by
    obtain ⟨hnp, hnd'⟩ := List.nodup_cons.mp hnd
    have hp : p.Prime := hpr p (by simp)
    have hpr' : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (by simp [hq])
    rw [List.prod_cons]
    refine (Nat.squarefree_mul ?_).mpr ⟨hp.squarefree, squarefree_prod_of_primes hnd' hpr'⟩
    exact coprime_list_prod_right fun q hq =>
      (Nat.coprime_primes hp (hpr' q hq)).mpr (fun heq => hnp (heq ▸ hq))

lemma two_dvd_sum_divisors_of_val_five_eq_one {m : ℕ} (hm0 : m ≠ 0) (hv5 : m.factorization 5 = 1) :
    2 ∣ ∑ d ∈ m.divisors, d := by
  have hm_eq : m = 5 * ordCompl[5] m := by
    have h5 : 5 ^ m.factorization 5 = 5 := by rw [hv5, pow_one]
    exact (Nat.ordProj_mul_ordCompl_eq_self m 5).symm.trans (congrArg (· * ordCompl[5] m) h5)
  have h5_ndvd : ¬ 5 ∣ ordCompl[5] m := Nat.not_dvd_ordCompl (by decide) hm0
  have hcop : Nat.Coprime 5 (ordCompl[5] m) :=
    (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5_ndvd
  have hsig : sigma 1 m = 6 * sigma 1 (ordCompl[5] m) := by
    conv_lhs => rw [hm_eq]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_apply_prime (by decide : Nat.Prime 5)]
  rw [← sigma_one_apply, hsig]
  exact ⟨3 * sigma 1 (ordCompl[5] m), by ring⟩

lemma pseudoperfect_of_core {n w q e C : ℕ} {P8 core : List ℕ}
    (hc : CoreCert core.prod C)
    (hcore_cop : core.Pairwise Nat.Coprime)
    (hcore_nd : core.Nodup)
    (hcore_pr : ∀ p ∈ core, p.Prime)
    (hhas : hasCore P8 core = true)
    (hn_eq : n = w * q ^ e) (hq : q.Prime) (hqw : ¬ q ∣ w) (hq31 : 31 ≤ q) (he : 1 ≤ e)
    (hw_pos : 0 < w) (hw_odd : Odd w) (hw3 : ¬ 3 ∣ w) (hw5 : w.factorization 5 = 1)
    (h2sig_w : 2 ∣ ∑ d ∈ w.divisors, d)
    (hP8_dvd_w : ∀ p ∈ P8, p ∣ w)
    (hP8_le83 : ∀ p ∈ P8, p ≤ 83)
    (hw_prime_mem : ∀ p, p.Prime → p ∣ w → p ∈ P8)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h2E : 2 ∣ ∑ d ∈ n.divisors, d - 2 * n)
    (hne2 : ∑ d ∈ n.divisors, d - 2 * n ≠ 2)
    (hne4 : ∑ d ∈ n.divisors, d - 2 * n ≠ 4)
    (hne10 : ∑ d ∈ n.divisors, d - 2 * n ≠ 10)
    (h22 : ∑ d ∈ n.divisors, d - 2 * n = 22 → 17 ∣ n) :
    n.Pseudoperfect := by
  set u := core.prod
  have hu_dvd_w : u ∣ w := prod_dvd_of_pairwise_coprime hcore_cop fun p hp => by
    have hmem : p ∈ P8 := by
      have h1 := (List.all_eq_true.mp hhas) p hp
      simpa [List.contains_iff_mem] using h1
    exact hP8_dvd_w p hmem
  obtain ⟨r, hw_eq⟩ := hu_dvd_w
  have hr_pos : 0 < r := Nat.pos_of_mul_pos_left (hw_eq ▸ hw_pos)
  have hu_dvd_n : u ∣ n := (hw_eq ▸ dvd_mul_right u r).trans (hn_eq ▸ dvd_mul_right w (q ^ e))
  have hu_odd : Odd u := Odd.of_dvd_nat hw_odd (hw_eq ▸ dvd_mul_right u r)
  have hu3 : ¬ 3 ∣ u := fun h => hw3 (h.trans (hw_eq ▸ dvd_mul_right u r))
  have hu_sqf : Squarefree u := squarefree_prod_of_primes hcore_nd hcore_pr
  have hprimes_r : ∀ p, p.Prime → p ∣ r → 7 ≤ p ∧ p ≤ 83 := by
    intro p hp hpr
    have hpw : p ∣ w := hw_eq ▸ dvd_mul_of_dvd_right hpr u
    have hp83 : p ≤ 83 := hP8_le83 p (hw_prime_mem p hp hpw)
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hw_odd) (even_iff_two_dvd.mpr hpw)
    have hp3 : p ≠ 3 := by rintro rfl; exact hw3 hpw
    have hp5 : p ≠ 5 := by
      rintro rfl
      have h25 : 5 ^ 2 ∣ w := by
        rw [hw_eq, sq]
        exact mul_dvd_mul hc.d5 hpr
      have h2le : 2 ≤ w.factorization 5 :=
        (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hw_pos.ne').mp h25
      omega
    have := hp.two_le
    refine ⟨?_, hp83⟩
    by_contra hlt
    interval_cases p <;> first | exact absurd hp (by decide) | simp_all
  by_cases hE_ge : C ≤ ∑ d ∈ n.divisors, d - 2 * n
  · obtain ⟨hs_ge, hcov⟩ := cover_mul_smooth hc hu_odd hu3 hu_sqf hr_pos hprimes_r
    rw [← hw_eq] at hs_ge hcov
    exact pseudoperfect_of_excess_ge_C hn_eq hw_eq hq hqw hq31 he hc.u_ge hr_pos hc.C_le
      hc.window (fun p hp hpr => (hprimes_r p hp hpr).2) h2sig_w hs_ge hcov ha hprim hE_ge
  · have hE_lt28 : ∑ d ∈ n.divisors, d - 2 * n < 28 := by
      have := hc.C_le
      omega
    have hn_pos : 0 < n := by
      rw [hn_eq]
      exact Nat.mul_pos hw_pos (pow_pos hq.pos e)
    have hn17 : 17 < n := by
      have hle : u ≤ n := Nat.le_of_dvd hn_pos hu_dvd_n
      have := hc.u_ge
      omega
    exact pseudoperfect_of_small_even_excess ha
      (hc.d5.trans hu_dvd_n) (hc.d7.trans hu_dvd_n) (hc.d11.trans hu_dvd_n) (hc.d13.trans hu_dvd_n)
      hn17 h2E hE_lt28 hne2 hne4 hne10 h22

theorem odd_weird_9_v5_le_1 :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn_lim ho ha hprim h3 hcard hv5
  obtain ⟨hv5_eq, P8, p9_min, q, hmem, hq, hp9q, hsort⟩ :=
    classify_support_nine ho ha h3 hcard hv5
  have hmeta := (List.all_eq_true.mp validPrefixes8_metaOk) (P8, p9_min) hmem
  have hsmall := (List.all_eq_true.mp validPrefixes8_smallExcessOk) (P8, p9_min) hmem
  simp only [prefixMetaOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hmeta
  obtain ⟨⟨⟨hP8_hd, hp9_31⟩, hP8_le83_all⟩, hcores⟩ := hmeta
  have hP8_le83 : ∀ p ∈ P8, p ≤ 83 := fun p hp => by
    have := (List.all_eq_true.mp hP8_le83_all) p hp
    simpa using this
  have hn0 : n ≠ 0 := by rintro rfl; simp at ho
  have hsort_nd : (P8 ++ [q]).Nodup := hsort ▸ Finset.sort_nodup n.primeFactors (· ≤ ·)
  have hsort_pw_le : (P8 ++ [q]).Pairwise (· ≤ ·) :=
    hsort ▸ Finset.pairwise_sort n.primeFactors (· ≤ ·)
  have hsort_pw : (P8 ++ [q]).Pairwise (· < ·) :=
    (hsort_pw_le.and hsort_nd).imp (fun {x y} h => lt_of_le_of_ne h.1 h.2)
  have hmem_pf : ∀ p, p ∈ P8 ++ [q] ↔ p ∈ n.primeFactors := by
    intro p
    rw [← hsort, Finset.mem_sort]
  have hP8_lt_q : ∀ p ∈ P8, p < q :=
    fun p hp => (List.pairwise_append.mp hsort_pw).2.2 p hp q (by simp)
  set e := n.factorization q
  set w := ordCompl[q] n
  have he : 1 ≤ e :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((hmem_pf q).mp (by simp)))
  have hn_eq : n = w * q ^ e := by
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self n q).symm
  have hqw : ¬ q ∣ w := Nat.not_dvd_ordCompl hq hn0
  have hw_pos : 0 < w := Nat.ordCompl_pos q hn0
  have hw_dvd_n : w ∣ n := Nat.ordCompl_dvd n q
  have hw_odd : Odd w := Odd.of_dvd_nat ho hw_dvd_n
  have hw3 : ¬ 3 ∣ w := fun h => h3 (h.trans hw_dvd_n)
  have h5_mem_P8 : 5 ∈ P8 := List.mem_of_head? hP8_hd
  have h5_lt_q : 5 < q := hP8_lt_q 5 h5_mem_P8
  have hw5 : w.factorization 5 = 1 := by
    have hqe0 : q ^ e ≠ 0 := pow_ne_zero e hq.ne_zero
    have hfac : n.factorization 5 = w.factorization 5 + (q ^ e).factorization 5 := by
      conv_lhs => rw [hn_eq]
      rw [Nat.factorization_mul hw_pos.ne' hqe0]
      rfl
    have hqf5 : (q ^ e).factorization 5 = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, hq.factorization]
      simp [Nat.ne_of_gt h5_lt_q]
    omega
  have h2sig_w : 2 ∣ ∑ d ∈ w.divisors, d :=
    two_dvd_sum_divisors_of_val_five_eq_one hw_pos.ne' hw5
  have h2sig_n : 2 ∣ ∑ d ∈ n.divisors, d :=
    two_dvd_sum_divisors_of_val_five_eq_one hn0 hv5_eq
  have h2E : 2 ∣ ∑ d ∈ n.divisors, d - 2 * n := by
    obtain ⟨k, hk⟩ := h2sig_n
    have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    exact ⟨k - n, by omega⟩
  have hP8_dvd_w : ∀ p ∈ P8, p ∣ w := by
    intro p hp
    have hpf := (hmem_pf p).mp (by simp [hp])
    have hpp := Nat.prime_of_mem_primeFactors hpf
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
    rw [hn_eq] at hpn
    have hpltq : p < q := hP8_lt_q p hp
    have hcop : Nat.Coprime p (q ^ e) :=
      ((Nat.coprime_primes hpp hq).mpr (Nat.ne_of_lt hpltq)).pow_right e
    exact hcop.dvd_of_dvd_mul_right hpn
  have hw_prime_mem : ∀ p, p.Prime → p ∣ w → p ∈ P8 := by
    intro p hp hpw
    have hpn : p ∣ n := hpw.trans hw_dvd_n
    have hmem_all := (hmem_pf p).mpr (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)
    simp only [List.mem_append, List.mem_singleton] at hmem_all
    rcases hmem_all with hp8 | rfl
    · exact hp8
    · exact absurd hpw hqw
  have hq31 : 31 ≤ q := le_trans hp9_31 hp9q
  have hp9_ge2 : 2 ≤ p9_min := by omega
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hE_elim : ∀ E, checkPrefixE P8 p9_min E = true → 0 < E →
      ∑ d ∈ n.divisors, d - 2 * n ≠ E := by
    intro E hchk hEpos hEq
    have hsig_eq : sigma 1 n = 2 * n + E := by
      rw [sigma_one_apply]
      omega
    exact checkPrefixE_sound hchk hn_lim ho hv5_eq hsort hP8_hd hp9q hp9_ge2 hEpos hprim hsig_eq
  have hchk_in : ∀ E ∈ (if P8.contains 17 then [2, 4, 10] else [2, 4, 10, 22]),
      checkPrefixE P8 p9_min E = true :=
    fun E hE => (List.all_eq_true.mp hsmall) E hE
  have hne2 : ∑ d ∈ n.divisors, d - 2 * n ≠ 2 :=
    hE_elim 2 (hchk_in 2 (by split_ifs <;> simp)) (by decide)
  have hne4 : ∑ d ∈ n.divisors, d - 2 * n ≠ 4 :=
    hE_elim 4 (hchk_in 4 (by split_ifs <;> simp)) (by decide)
  have hne10 : ∑ d ∈ n.divisors, d - 2 * n ≠ 10 :=
    hE_elim 10 (hchk_in 10 (by split_ifs <;> simp)) (by decide)
  have h22 : ∑ d ∈ n.divisors, d - 2 * n = 22 → 17 ∣ n := by
    intro hEq22
    by_cases h17 : P8.contains 17 = true
    · have h17m : 17 ∈ P8 := by simpa [List.contains_iff_mem] using h17
      exact (hP8_dvd_w 17 h17m).trans hw_dvd_n
    · have hchk22 : checkPrefixE P8 p9_min 22 = true :=
        hchk_in 22 (by rw [if_neg h17]; simp)
      exact absurd hEq22 (hE_elim 22 hchk22 (by decide))
  rcases hcores with (((h1 | h2) | h3c) | h4) | h5c
  · exact pseudoperfect_of_core core1_cert (by decide) (by decide) (by decide) h1
      hn_eq hq hqw hq31 he hw_pos hw_odd hw3 hw5 h2sig_w hP8_dvd_w hP8_le83 hw_prime_mem
      ha hprim h2E hne2 hne4 hne10 h22
  · exact pseudoperfect_of_core core2_cert (by decide) (by decide) (by decide) h2
      hn_eq hq hqw hq31 he hw_pos hw_odd hw3 hw5 h2sig_w hP8_dvd_w hP8_le83 hw_prime_mem
      ha hprim h2E hne2 hne4 hne10 h22
  · exact pseudoperfect_of_core core3_cert (by decide) (by decide) (by decide) h3c
      hn_eq hq hqw hq31 he hw_pos hw_odd hw3 hw5 h2sig_w hP8_dvd_w hP8_le83 hw_prime_mem
      ha hprim h2E hne2 hne4 hne10 h22
  · exact pseudoperfect_of_core core4_cert (by decide) (by decide) (by decide) h4
      hn_eq hq hqw hq31 he hw_pos hw_odd hw3 hw5 h2sig_w hP8_dvd_w hP8_le83 hw_prime_mem
      ha hprim h2E hne2 hne4 hne10 h22
  · exact pseudoperfect_of_core core5_cert (by decide) (by decide) (by decide) h5c
      hn_eq hq hqw hq31 he hw_pos hw_odd hw3 hw5 h2sig_w hP8_dvd_w hP8_le83 hw_prime_mem
      ha hprim h2E hne2 hne4 hne10 h22

end OddWeird9V5

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OddWeird9V5.odd_weird_9_v5_le_1
