import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1
import Mathlib

namespace OddWeird10No11

open Finset ArithmeticFunction




lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ a) * (p - 1) + 1 = p ^ (a + 1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (a + 1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rw [hp1] at h
  exact h

theorem sigma_mul_prod_pred_lt (n : ℕ) (hn : 2 ≤ n) :
    ArithmeticFunction.sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) <
      n * ∏ p ∈ n.primeFactors, p := by
  have hn0 : n ≠ 0 := by omega
  have hσ : ArithmeticFunction.sigma 1 n =
      ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0, Finsupp.prod,
      Nat.support_factorization]
  have hnprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  calc ArithmeticFunction.sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1)
      = ∏ p ∈ n.primeFactors,
          (ArithmeticFunction.sigma 1 (p ^ n.factorization p) * (p - 1)) := by
        rw [hσ, Finset.prod_mul_distrib]
    _ < ∏ p ∈ n.primeFactors, (p ^ n.factorization p * p) := by
        apply Finset.prod_lt_prod_of_nonempty
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have h := sigma_prime_pow_mul_pred_add_one hpp (n.factorization p)
          have h2 : 2 ≤ p ^ (n.factorization p + 1) :=
            le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
          omega
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have h := sigma_prime_pow_mul_pred_add_one hpp (n.factorization p)
          rw [pow_succ] at h
          omega
        · exact hne
    _ = n * ∏ p ∈ n.primeFactors, p := by
        rw [Finset.prod_mul_distrib, ← hnprod]

def primes48 : List ℕ :=
  [5, 7, 13, 17, 19, 23, 29, 31, 37, 41,
   43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
   139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233]

def isCompOr11 (k : ℕ) : Bool :=
  k == 11 ||
  (decide (2 < k) && k % 2 == 0) ||
  (decide (3 < k) && k % 3 == 0) ||
  (decide (5 < k) && k % 5 == 0) ||
  (decide (7 < k) && k % 7 == 0) ||
  (decide (11 < k) && k % 11 == 0) ||
  (decide (13 < k) && k % 13 == 0)

lemma not_prime_of_isCompOr11 {k : ℕ} (h : isCompOr11 k = true) (hk11 : k ≠ 11) : ¬ k.Prime := by
  intro hp
  have hdvd_not : ∀ d, 2 ≤ d → d < k → k % d = 0 → False := by
    intro d hd2 hdk hmod
    have hd : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl <;> omega
  simp only [isCompOr11, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (((((h11 | ⟨h2, m2⟩) | ⟨h3, m3⟩) | ⟨h5, m5⟩) | ⟨h7, m7⟩) | ⟨h11', m11⟩) | ⟨h13, m13⟩
  · exact hk11 h11
  · exact hdvd_not 2 (by omega) h2 m2
  · exact hdvd_not 3 (by omega) h3 m3
  · exact hdvd_not 5 (by omega) h5 m5
  · exact hdvd_not 7 (by omega) h7 m7
  · exact hdvd_not 11 (by omega) h11' m11
  · exact hdvd_not 13 (by omega) h13 m13

def allCompBetweenNo11 (a b : ℕ) : Bool :=
  (List.range' (a + 1) (b - a - 1)).all isCompOr11

def chainOkNo11 : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && allCompBetweenNo11 a b && chainOkNo11 (b :: rest)

theorem primes48_chainOk : chainOkNo11 primes48 = true := by decide

theorem primes48_ge_two : ∀ q ∈ primes48, 2 ≤ q := by decide

lemma allCompBetweenNo11_spec {a b p : ℕ} (h : allCompBetweenNo11 a b = true)
    (hp : p.Prime) (hp11 : p ≠ 11) (hgt : a < p) : b ≤ p := by
  by_contra hlt
  have hlt' : p < b := Nat.lt_of_not_ge hlt
  have hmem : p ∈ List.range' (a + 1) (b - a - 1) := by
    rw [List.mem_range']
    refine ⟨p - (a + 1), by omega, by omega⟩
  have hnp := (List.all_eq_true.mp h) p hmem
  exact not_prime_of_isCompOr11 hnp hp11 hp

lemma forall2_ge_of_chainOkNo11 : ∀ {qs ps : List ℕ},
    chainOkNo11 qs = true →
    ps.Pairwise (· < ·) →
    (∀ p ∈ ps, p.Prime) →
    (∀ p ∈ ps, p ≠ 11) →
    ps.length ≤ qs.length →
    (∀ q p, qs.head? = some q → ps.head? = some p → q ≤ p) →
    List.Forall₂ (· ≤ ·) (qs.take ps.length) ps
  | _, [], _, _, _, _, _, _ => by simp
  | [], _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | q :: qs, p :: ps, hch, hpw, hpr, h11, hlen, hhd => by
    have hqp : q ≤ p := hhd q p rfl rfl
    simp only [List.length_cons, List.take_succ_cons]
    refine List.Forall₂.cons hqp ?_
    cases ps with
    | nil => simp
    | cons p2 ps' =>
      cases qs with
      | nil => simp at hlen
      | cons q2 qs' =>
        simp only [chainOkNo11, Bool.and_eq_true, decide_eq_true_eq] at hch
        have hp_lt_p2 : p < p2 := (List.pairwise_cons.mp hpw).1 p2 (by simp)
        have hq_lt_p2 : q < p2 := lt_of_le_of_lt hqp hp_lt_p2
        have hp2_prime : p2.Prime := hpr p2 (by simp)
        have hp2_11 : p2 ≠ 11 := h11 p2 (by simp)
        have hq2_le_p2 : q2 ≤ p2 := allCompBetweenNo11_spec hch.1.2 hp2_prime hp2_11 hq_lt_p2
        exact forall2_ge_of_chainOkNo11 hch.2 (List.pairwise_cons.mp hpw).2
          (fun x hx => hpr x (by simp [hx])) (fun x hx => h11 x (by simp [hx]))
          (by simp at hlen ⊢; omega)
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
  | 1, q :: _ => some [(acc.reverse, q)]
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

def validPrefixes9 : List (List ℕ × ℕ) :=
  (enumPrefixes 10 primes48 [] 1 2).getD []

theorem enumPrefixes_isSome : (enumPrefixes 10 primes48 [] 1 2).isSome = true := by decide

theorem validPrefixes9_eq : enumPrefixes 10 primes48 [] 1 2 = some validPrefixes9 := by
  unfold validPrefixes9
  have h := enumPrefixes_isSome
  cases hEq : enumPrefixes 10 primes48 [] 1 2 with
  | none => simp [hEq] at h
  | some xs => rfl

lemma enumPrefixes_sound : ∀ {qs : List ℕ} {rem : ℕ} {acc ps : List ℕ} {num den : ℕ}
    {res : List (List ℕ × ℕ)},
    enumPrefixes rem qs acc num den = some res →
    chainOkNo11 qs = true →
    (∀ q ∈ qs, 2 ≤ q) →
    1 ≤ rem →
    ps.length = rem →
    ps.Pairwise (· < ·) →
    (∀ p ∈ ps, p.Prime) →
    (∀ p ∈ ps, p ≠ 11) →
    (∀ q p, qs.head? = some q → ps.head? = some p → q ≤ p) →
    den * (ps.map (· - 1)).prod < num * ps.prod →
    ∃ P9 p10_min q, (P9, p10_min) ∈ res ∧ q.Prime ∧ p10_min ≤ q ∧
      acc.reverse ++ ps = P9 ++ [q] := by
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
    intro rem acc ps num den res henum hch hq2 hrem hlen hpw hpr h11 hhd hineq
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
            refine ⟨acc.reverse, q, p, by simp, hpr p (by simp), hhd q p rfl rfl, by simp⟩
      | succ r' =>
        unfold enumPrefixes at henum
        by_cases hshort : (q :: qs').length < r' + 2
        · simp only [List.length_cons] at hshort
          simp [show qs'.length + 1 < r' + 2 by omega] at henum
        · rw [if_neg hshort] at henum
          by_cases hprune : num * tailNum (q :: qs') (r' + 2) ≤ den * tailDen (q :: qs') (r' + 2)
          · exfalso
            have hlen_le : ps.length ≤ (q :: qs').length := by omega
            have hf2 := forall2_ge_of_chainOkNo11 hch hpw hpr h11 hlen_le hhd
            have hpp := prod_pred_le_of_forall2 hf2 (fun x hx => hq2 x (List.mem_of_mem_take hx))
            rw [hlen] at hpp
            have hden_pos : 0 < tailDen (q :: qs') (r' + 2) := by
              unfold tailDen
              apply List.prod_pos
              intro x hx
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              have hy2 := hq2 y (List.mem_of_mem_take hy)
              omega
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
          · rw [if_neg hprune] at henum
            cases h1 : enumPrefixes (r' + 1) qs' (q :: acc) (num * q) (den * (q - 1)) with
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
                  have hch' : chainOkNo11 qs' = true := by
                    cases qs' with
                    | nil => rfl
                    | cons q2 qs'' =>
                      simp only [chainOkNo11, Bool.and_eq_true] at hch
                      exact hch.2
                  by_cases hpeq : p = q
                  · subst p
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
                          simp only [chainOkNo11, Bool.and_eq_true, decide_eq_true_eq] at hch
                          exact allCompBetweenNo11_spec hch.1.2 (hpr p2 (by simp))
                            (h11 p2 (by simp)) ((List.pairwise_cons.mp hpw).1 p2 (by simp))
                    have hineq' : (den * (q - 1)) * (ps'.map (· - 1)).prod <
                        (num * q) * ps'.prod := by
                      simp only [List.map_cons, List.prod_cons] at hineq
                      linarith
                    obtain ⟨P9, p10_min, qfin, hmem1, hqf, hge, heq⟩ :=
                      ih h1 hch' hq2' (by omega) (by simp at hlen; omega)
                        (List.pairwise_cons.mp hpw).2 (fun x hx => hpr x (by simp [hx]))
                        (fun x hx => h11 x (by simp [hx])) hhd' hineq'
                    refine ⟨P9, p10_min, qfin, List.mem_append_left _ hmem1, hqf, hge, ?_⟩
                    simpa [List.reverse_cons, List.append_assoc] using heq
                  · have hqlt : q < p := lt_of_le_of_ne hqp (Ne.symm hpeq)
                    have hhd' : ∀ a b, qs'.head? = some a → (p :: ps').head? = some b → a ≤ b := by
                      intro a b ha hb
                      cases qs' with
                      | nil => simp at ha
                      | cons q2 qs'' =>
                        simp only [List.head?_cons, Option.some.injEq] at ha hb
                        subst ha; subst hb
                        simp only [chainOkNo11, Bool.and_eq_true, decide_eq_true_eq] at hch
                        exact allCompBetweenNo11_spec hch.1.2 (hpr p (by simp))
                          (h11 p (by simp)) hqlt
                    obtain ⟨P9, p10_min, qfin, hmem2, hqf, hge, heq⟩ :=
                      ih h2 hch' hq2' (by omega) hlen hpw hpr h11 hhd' hineq
                    exact ⟨P9, p10_min, qfin, List.mem_append_right _ hmem2, hqf, hge, heq⟩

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
    rw [← hto]
    have h1 : ∀ (l : List ℕ), l.Nodup → (l.map (· - 1)).prod = ∏ x ∈ l.toFinset, (x - 1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hl
        rw [List.map_cons, List.prod_cons, List.toFinset_cons,
          Finset.prod_insert (by simpa using hna), ih hnd']
    exact h1 ps hnd
  exact ⟨hlt, hpr, hlen, hprod, hpred⟩

theorem classify_support_ten {n : ℕ} (ho : Odd n) (ha : n.Abundant)
    (h3 : ¬ 3 ∣ n) (hcard : n.primeFactors.card = 10) (h11 : ¬ 11 ∣ n) :
    ∃ P9 p10_min q, (P9, p10_min) ∈ validPrefixes9 ∧ q.Prime ∧ p10_min ≤ q ∧
      n.primeFactors.sort (· ≤ ·) = P9 ++ [q] := by
  have hn0 : n ≠ 0 := by rintro rfl; simp [Nat.Abundant] at ha
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    simp [Nat.Abundant] at ha
  have hsig : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hlt := sigma_mul_prod_pred_lt n hn2
  have hprod_lt : 2 * (∏ p ∈ n.primeFactors, (p - 1)) < 1 * (∏ p ∈ n.primeFactors, p) := by
    have h1 : 2 * n * ∏ p ∈ n.primeFactors, (p - 1) < n * ∏ p ∈ n.primeFactors, p := by
      calc 2 * n * ∏ p ∈ n.primeFactors, (p - 1)
          < sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) :=
            Nat.mul_lt_mul_of_pos_right hsig (Finset.prod_pos fun p hp => by
              have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
        _ < n * ∏ p ∈ n.primeFactors, p := hlt
    have hn_pos : 0 < n := by omega
    have h2 : 2 * (∏ p ∈ n.primeFactors, (p - 1)) < ∏ p ∈ n.primeFactors, p :=
      (Nat.mul_lt_mul_left hn_pos).mp (by linarith)
    linarith
  obtain ⟨hpw, hpr, hlen, hprod, hpred⟩ := @sort_primeFactors_spec n
  set ps := n.primeFactors.sort (· ≤ ·)
  have hge5 : ∀ p ∈ ps, 5 ≤ p := by
    intro p hp
    have hpm : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpd := Nat.dvd_of_mem_primeFactors hpm
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
    have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpd
    have := hpp.two_le
    by_contra hlt5
    interval_cases p
    · exact hp2 rfl
    · exact hp3 rfl
    · exact absurd hpp (by decide)
  have hne11 : ∀ p ∈ ps, p ≠ 11 := by
    intro p hp
    have hpm : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hpd := Nat.dvd_of_mem_primeFactors hpm
    rintro rfl
    exact h11 hpd
  have hhd : ∀ q p, primes48.head? = some q → ps.head? = some p → q ≤ p := by
    intro q p hq hp
    simp [primes48] at hq
    subst hq
    exact hge5 p (List.mem_of_head? hp)
  rw [← hprod, ← hpred] at hprod_lt
  obtain ⟨P9, p10_min, q, hmem, hqp, hge, heq⟩ :=
    enumPrefixes_sound validPrefixes9_eq primes48_chainOk primes48_ge_two
      (by omega) (by rw [hlen, hcard]) hpw hpr hne11 hhd hprod_lt
  exact ⟨P9, p10_min, q, hmem, hqp, hge, by simpa using heq⟩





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

def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

def sqfDivs : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let ds := sqfDivs ps
    sortList (ds ++ ds.map (· * p))

def gap4Ok (H : List ℕ) (C : ℕ) : Bool :=
  (List.range (C + 1)).all (fun d => decide (d ≤ 4 + (H.filter (fun x => decide (x < d))).sum))

def smallCovOk (H : List ℕ) (C : ℕ) (bad : List ℕ) : Bool :=
  let bits := subsetBits H
  (List.range C).all (fun E => E % 4 != 2 || bad.contains E || bits.testBit E)

def checkCore (ps : List ℕ) (C : ℕ) (bad : List ℕ) : Bool :=
  let u := ps.prod
  let L := sqfDivs ps
  let P := L.dropLast
  let H := P.take 10
  let T := P.drop 10
  tightlySorted L &&
  decide (L.length = 2 ^ ps.length) &&
  L.all (fun d => decide (u % d = 0)) &&
  decide (L.head? = some 1) &&
  decide (L.getLast? = some u) &&
  ratioFiveOk L &&
  decide (2 * C ≤ H.sum) &&
  bitIntervalOk H C (H.sum - C) &&
  growIntervalOk C (H.sum - C) T &&
  decide (3 * u ≤ 5 * P.sum) &&
  gap4Ok H C &&
  smallCovOk H C bad

structure CoreCert (u C : ℕ) (bad : List ℕ) : Prop where
  u_ge : 3000000 ≤ u
  C_le : C ≤ 82
  s_ge : 3 * u ≤ 5 * (∑ d ∈ u.properDivisors, d)
  covered : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C)
  gap4_small : ∀ d ≤ C, d ≤ 4 + ∑ x ∈ u.properDivisors.filter (· < d), x
  small_cov : ∀ E < C, E % 4 = 2 → E ∉ bad → ∃ t ⊆ u.properDivisors, ∑ d ∈ t, d = E
  window : ∀ M r', 0 < r' → r' ≤ M → M ≤ u * r' → ∃ d, d ∣ u ∧ M ≤ d * r' ∧ d * r' ≤ 5 * M

lemma coprime_list_prod_right {p : ℕ} : ∀ {ps : List ℕ},
    (∀ q ∈ ps, Nat.Coprime p q) → Nat.Coprime p ps.prod
  | [], _ => Nat.coprime_one_right p
  | q :: qs, h => by
    rw [List.prod_cons]
    exact (h q (by simp)).mul_right (coprime_list_prod_right (fun r hr => h r (by simp [hr])))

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

lemma list_sum_eq_toFinset_sum : ∀ {L : List ℕ}, L.Nodup → L.sum = ∑ d ∈ L.toFinset, d
  | [], _ => by simp
  | a :: as, hnd => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hna), List.sum_cons,
      list_sum_eq_toFinset_sum hnd']

lemma coreCert_of_check {ps : List ℕ} {C : ℕ} {bad : List ℕ}
    (hpw : ps.Pairwise (· ≠ ·)) (hpr : ∀ p ∈ ps, p.Prime)
    (hu_ge : 3000000 ≤ ps.prod) (hC_le : C ≤ 82)
    (hchk : checkCore ps C bad = true) : CoreCert ps.prod C bad := by
  set u := ps.prod
  set L := sqfDivs ps
  set P := L.dropLast
  set H := P.take 10
  set T := P.drop 10
  simp only [checkCore, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsort, hlen⟩, hdiv⟩, hhead⟩, hlast⟩, hrat⟩, h2C⟩, hbit⟩, hgrow⟩, hsge⟩, hgap4⟩, hscov⟩
  change tightlySorted L = true at hsort
  change L.length = 2 ^ ps.length at hlen
  change L.all (fun d => decide (u % d = 0)) = true at hdiv
  change L.head? = some 1 at hhead
  change L.getLast? = some u at hlast
  change ratioFiveOk L = true at hrat
  change 2 * C ≤ H.sum at h2C
  change bitIntervalOk H C (H.sum - C) = true at hbit
  change growIntervalOk C (H.sum - C) T = true at hgrow
  change 3 * u ≤ 5 * P.sum at hsge
  change gap4Ok H C = true at hgap4
  change smallCovOk H C bad = true at hscov
  have hu_pos : 0 < u := by omega
  have hu0 : u ≠ 0 := by omega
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
      have := List.getLast?_eq_getLast_of_ne_nil hLne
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
      · rintro ⟨hd, hlt⟩; exact ⟨Nat.ne_of_lt hlt, hd, hu0⟩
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
    rw [← hPeq, list_sum_eq_toFinset_sum hPnd]
  have hHT : H ++ T = P := List.take_append_drop 10 P
  have hHnd : H.Nodup := by
    rw [← hHT] at hPnd
    exact (List.nodup_append.mp hPnd).1
  have hHsub : H.toFinset ⊆ u.properDivisors := by
    rw [← hPeq, ← hHT]
    intro x hx
    simp only [List.mem_toFinset, List.mem_append] at hx ⊢
    exact Or.inl hx
  have hcovH : Covered H.toFinset C (H.sum - C) := cover_of_bitIntervalOk hHnd hbit
  have hcovP : Covered (H ++ T).toFinset C (H.sum - C + T.sum) :=
    cover_of_growIntervalOk (hHT.symm ▸ hPnd) hcovH hgrow
  have hsumHT : H.sum + T.sum = P.sum := by
    rw [← List.sum_append, hHT]
  have hcov_final : Covered u.properDivisors C ((∑ d ∈ u.properDivisors, d) - C) := by
    rw [hPsum, ← hPeq]
    rw [hHT] at hcovP
    rwa [show H.sum - C + T.sum = P.sum - C by omega] at hcovP
  refine ⟨hu_ge, hC_le, by rw [hPsum]; exact hsge, hcov_final, ?_, ?_, ?_⟩
  · intro d hdC
    have hdmem : d ∈ List.range (C + 1) := List.mem_range.mpr (by omega)
    have hdg : d ≤ 4 + (H.filter (fun x => decide (x < d))).sum := by
      simpa [gap4Ok] using (List.all_eq_true.mp hgap4) d hdmem
    have hfnd : (H.filter (fun x => decide (x < d))).Nodup := hHnd.filter _
    have hfsum : (H.filter (fun x => decide (x < d))).sum =
        ∑ x ∈ (H.filter (fun x => decide (x < d))).toFinset, x :=
      list_sum_eq_toFinset_sum hfnd
    have hfsub : (H.filter (fun x => decide (x < d))).toFinset ⊆ u.properDivisors.filter (· < d) := by
      intro x hx
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
      exact Finset.mem_filter.mpr ⟨hHsub (List.mem_toFinset.mpr hx.1), hx.2⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hfsub
    omega
  · intro E hEC hE4 hEnbad
    have hEmem : E ∈ List.range C := List.mem_range.mpr hEC
    have hsc := (List.all_eq_true.mp hscov) E hEmem
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq] at hsc
    rcases hsc with (h1 | h2) | h3
    · exact absurd hE4 h1
    · exact absurd h2 hEnbad
    · obtain ⟨t, ht, hsum⟩ := testBit_subsetBits hHnd h3
      exact ⟨t, ht.trans hHsub, hsum⟩
  · intro M r' _ hM1 hMu
    obtain ⟨d, hdL, h1, h2⟩ := ratioFive_window_mul hrat hhead hlast (by simpa using hM1) hMu
    have hdvd : d ∣ u := Nat.dvd_of_mem_divisors (hLeq ▸ List.mem_toFinset.mpr hdL)
    exact ⟨d, hdvd, h1, h2⟩

theorem core1_cert : CoreCert ([5, 7, 13, 17, 19, 23] : List ℕ).prod 70 [2, 10, 34] :=
  coreCert_of_check (by decide) (by decide) (by decide) (by decide) (by decide)

theorem core2_cert : CoreCert ([5, 7, 13, 17, 19, 29] : List ℕ).prod 64 [2, 10] :=
  coreCert_of_check (by decide) (by decide) (by decide) (by decide) (by decide)

theorem core3_cert : CoreCert ([5, 7, 13, 17, 19, 31] : List ℕ).prod 47 [2, 10, 34, 46] :=
  coreCert_of_check (by decide) (by decide) (by decide) (by decide) (by decide)

theorem core4_cert : CoreCert ([5, 7, 13, 17, 23, 29] : List ℕ).prod 69 [2, 10, 62] :=
  coreCert_of_check (by decide) (by decide) (by decide) (by decide) (by decide)

theorem core5_cert : CoreCert ([5, 7, 13, 19, 23, 29] : List ℕ).prod 82 [2, 10, 22, 46] :=
  coreCert_of_check (by decide) (by decide) (by decide) (by decide) (by decide)

-- Lifting central coverage to smooth multiples u * m (primes of m in [5, 227])

def GapUpTo (n G : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ G + ∑ x ∈ n.properDivisors.filter (· < d), x

lemma gapUpTo_four {u a C : ℕ} (hu : 3000000 ≤ u) (hC : C ≤ 82)
    (hua : u ∣ a) (ha_pos : 0 < a) (hodd : Odd a) (h3 : ¬ 3 ∣ a)
    (hgap_u : ∀ d ≤ C, d ≤ 4 + ∑ x ∈ u.properDivisors.filter (· < d), x)
    (hs : 3 * a ≤ 5 * (∑ d ∈ a.properDivisors, d))
    (hcov : Covered a.properDivisors C ((∑ d ∈ a.properDivisors, d) - C)) :
    GapUpTo a 4 := by
  intro d hd
  set s := ∑ x ∈ a.properDivisors, x
  have ha_ge : 3000000 ≤ a := le_trans hu (Nat.le_of_dvd ha_pos hua)
  have hda : d ∣ a := (Nat.mem_properDivisors.mp hd).1
  have hd_le_div5 : 5 * d ≤ a := by
    obtain ⟨k, hk⟩ := hda
    have hk_gt1 : 1 < k := by
      by_contra hk1
      have : k = 0 ∨ k = 1 := by omega
      have hdlt := (Nat.mem_properDivisors.mp hd).2
      rcases this with rfl | rfl <;> simp at hk <;> omega
    have hk2 : ¬ 2 ∣ k := fun h2 => (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (hk ▸ dvd_mul_of_dvd_right h2 d))
    have hk3 : ¬ 3 ∣ k := fun h3k => h3 (hk ▸ dvd_mul_of_dvd_right h3k d)
    have hk5 : 5 ≤ k := by
      by_contra hlt5
      interval_cases k <;> simp_all
    calc 5 * d ≤ k * d := Nat.mul_le_mul_right d hk5
      _ = a := by rw [mul_comm, ← hk]
  by_cases hdC : C < d
  · have hlo : C ≤ d - 1 := by omega
    have hhi : d - 1 ≤ s - C := by omega
    obtain ⟨t, ht, hsum⟩ := hcov (d - 1) hlo hhi
    have htsub : t ⊆ a.properDivisors.filter (· < d) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨ht hx, ?_⟩
      have hxle : x ≤ ∑ y ∈ t, y := Finset.single_le_sum (f := fun y : ℕ => y) (fun _ _ => Nat.zero_le _) hx
      omega
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) htsub
    omega
  · have hu_sub : u.properDivisors ⊆ a.properDivisors := by
      intro x hx
      obtain ⟨hxu, hxlt⟩ := Nat.mem_properDivisors.mp hx
      exact Nat.mem_properDivisors.mpr ⟨hxu.trans hua, lt_of_lt_of_le hxlt (Nat.le_of_dvd ha_pos hua)⟩
    have hsub : u.properDivisors.filter (· < d) ⊆ a.properDivisors.filter (· < d) :=
      Finset.filter_subset_filter _ hu_sub
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    have hgu := hgap_u d (by omega)
    omega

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
      have hsumE : ∑ x ∈ E, x = d + ∑ x ∈ E', x := by
        have := Finset.add_sum_erase E (fun x : ℕ => x) hdE
        change d + ∑ x ∈ E', x = ∑ x ∈ E, x at this
        omega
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
    change q * G + 2 * C ≤ (∑ x ∈ D, x) + 1 at hbound1
    change q * w ≤ q * G + q * ∑ x ∈ D.filter (· < w), x at hgw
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
    change n + 2 * C ≤ (q + 1) * (∑ x ∈ D, x) + 1 at hbound2
    have : (q + 1) * (∑ x ∈ D, x) = (∑ x ∈ D, x) + q * ∑ x ∈ D, x := by ring
    omega
  have hcov2 := subsetSumIntervalInsert hn_not hcov1 hstep_n
  have hunion : insert n (D ∪ M) = (n * q).properDivisors := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Nat.mem_properDivisors, D, M]
    constructor
    · rintro (hx | ⟨hd, hlt⟩ | ⟨y, ⟨hy, hylt⟩, rfl⟩)
      · subst x; exact ⟨dvd_mul_right n q, by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn⟩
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
        rcases eq_or_lt_of_le (Nat.le_of_dvd hn hxn) with hx | hxlt
        · exact Or.inl hx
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

lemma properDivisors_sum_mul_prime_ge {a q : ℕ} (hq : q.Prime) :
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

theorem cover_mul_smooth {u m C : ℕ} {bad : List ℕ} (hc : CoreCert u C bad)
    (hu_odd : Odd u) (hu3 : ¬ 3 ∣ u) (hu_sqf : Squarefree u)
    (hm : 0 < m) (hprimes : ∀ q, q.Prime → q ∣ m → 5 ≤ q ∧ q ≤ 227) :
    3 * (u * m) ≤ 5 * (∑ d ∈ (u * m).properDivisors, d) ∧
    Covered (u * m).properDivisors C ((∑ d ∈ (u * m).properDivisors, d) - C) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      simpa using ⟨hc.s_ge, hc.covered⟩
    · set q := m.minFac
      have hq : q.Prime := Nat.minFac_prime hm1
      have hqm : q ∣ m := Nat.minFac_dvd m
      set k := m / q
      have hqk_eq : q * k = m := Nat.mul_div_cancel' hqm
      have hk : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hkz, mul_zero] at hqk_eq
        exact hm.ne' hqk_eq.symm
      have hk_lt : k < m := by
        have := hq.one_lt
        rw [← hqk_eq]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right this hk
      have ⟨hq5, hq227⟩ := hprimes q hq hqm
      have hprimes_k : ∀ p, p.Prime → p ∣ k → 5 ≤ p ∧ p ≤ 227 :=
        fun p hp hpk => hprimes p hp (hqk_eq ▸ dvd_mul_of_dvd_right hpk q)
      obtain ⟨hs_a, hcov_a⟩ := ih k hk_lt hk hprimes_k
      set a := u * k
      have ha_pos : 0 < a := Nat.mul_pos (by have := hc.u_ge; omega) hk
      have ha_ge : 3000000 ≤ a := le_trans hc.u_ge (Nat.le_mul_of_pos_right u hk)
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
        gapUpTo_four hc.u_ge hc.C_le (dvd_mul_right u k) ha_pos ha_odd ha3 hc.gap4_small hs_a hcov_a
      have haq_eq : u * m = a * q := by rw [← hqk_eq]; ring
      rw [haq_eq]
      have hs_aq : 3 * (a * q) ≤ 5 * ∑ d ∈ (a * q).properDivisors, d := by
        have hge := properDivisors_sum_mul_prime_ge (a := a) hq
        calc 3 * (a * q) = q * (3 * a) := by ring
          _ ≤ q * (5 * ∑ d ∈ a.properDivisors, d) := Nat.mul_le_mul_left q hs_a
          _ = 5 * (q * ∑ d ∈ a.properDivisors, d) := by ring
          _ ≤ 5 * ∑ d ∈ (a * q).properDivisors, d := Nat.mul_le_mul_left 5 hge
      refine ⟨hs_aq, ?_⟩
      by_cases hqa : q ∣ a
      · apply cover_raise_existing_prime ha_pos hq hqa hgap hcov_a
        have hu_dvd_a : u ∣ a := dvd_mul_right u k
        have hord_dvd : ordCompl[q] u ∣ ordCompl[q] a :=
          Nat.ordCompl_dvd_ordCompl_of_dvd hu_dvd_a q
        have hord_pos : 0 < ordCompl[q] a :=
          Nat.pos_of_ne_zero (Nat.ordCompl_pos q ha_pos.ne').ne'
        have hself_le : ordCompl[q] a ≤ ∑ d ∈ (ordCompl[q] a).divisors, d :=
          Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
            (Nat.mem_divisors_self _ hord_pos.ne')
        have hord_u_ge : 3000000 ≤ q * ordCompl[q] u := by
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
          calc 3000000 ≤ u := this
            _ = q ^ u.factorization q * ordCompl[q] u := hproj
            _ ≤ q * ordCompl[q] u := Nat.mul_le_mul_right _ hle_q
        have hord_le : ordCompl[q] u ≤ ordCompl[q] a := Nat.le_of_dvd hord_pos hord_dvd
        have hC := hc.C_le
        nlinarith
      · apply cover_mul_fresh_prime ha_pos hq hqa hgap hcov_a
        · have hC := hc.C_le; omega
        · have hC := hc.C_le; nlinarith



lemma smooth_prefix_divisor {r M : ℕ} (hr : 0 < r) (hM : 1 ≤ M)
    (hprimes : ∀ p, p.Prime → p ∣ r → p ≤ 227) :
    ∃ r', r' ∣ r ∧ r' ≤ M ∧ (r' = r ∨ M < 227 * r') := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr1 : r = 1
    · subst hr1; exact ⟨1, dvd_refl 1, hM, Or.inl rfl⟩
    · set p := r.minFac
      have hp : p.Prime := Nat.minFac_prime hr1
      have hpr : p ∣ r := Nat.minFac_dvd r
      set k := r / p
      have hpk : p * k = r := Nat.mul_div_cancel' hpr
      have hk : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hkz, mul_zero] at hpk
        exact hr.ne' hpk.symm
      have hk_lt : k < r := by
        rw [← hpk]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
      have hp227 : p ≤ 227 := hprimes p hp hpr
      obtain ⟨r', hr'k, hr'le, hor⟩ :=
        ih k hk_lt hk (fun q hq hqk => hprimes q hq (hpk ▸ dvd_mul_of_dvd_right hqk p))
      rcases hor with rfl | hgt
      · by_cases hfit : r ≤ M
        · exact ⟨r, dvd_refl r, hfit, Or.inl rfl⟩
        · refine ⟨k, hpk ▸ dvd_mul_left k p, hr'le, Or.inr ?_⟩
          calc M < r := by omega
            _ = p * k := hpk.symm
            _ ≤ 227 * k := Nat.mul_le_mul_right k hp227
      · exact ⟨r', hpk ▸ dvd_mul_of_dvd_right hr'k p, hr'le, Or.inr hgt⟩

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
  have htot : ∑ d ∈ n.divisors, d = ∑ d ∈ n.properDivisors, d + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  omega

theorem pseudoperfect_of_excess_ge_C {n w u r q e C : ℕ}
    (hn_eq : n = w * q ^ e) (hw_eq : w = u * r)
    (hq : q.Prime) (hqw : ¬ q ∣ w) (hq41 : 41 ≤ q) (he : 1 ≤ e)
    (hu : 3000000 ≤ u) (hr : 0 < r) (hC : C ≤ 82)
    (hwin_mul : ∀ M r', 0 < r' → r' ≤ M → M ≤ u * r' → ∃ d, d ∣ u ∧ M ≤ d * r' ∧ d * r' ≤ 5 * M)
    (hprimes_r : ∀ p, p.Prime → p ∣ r → p ≤ 227)
    (h2sig : 2 ∣ ∑ d ∈ w.divisors, d)
    (hs_ge : 3 * w ≤ 5 * (∑ d ∈ w.properDivisors, d))
    (hcov : Covered w.properDivisors C ((∑ d ∈ w.properDivisors, d) - C))
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE_ge : C ≤ ∑ d ∈ n.divisors, d - 2 * n) :
    n.Pseudoperfect := by
  have hw_pos : 0 < w := by rw [hw_eq]; exact Nat.mul_pos (by omega) hr
  have hw_ge : 3000000 ≤ w := by rw [hw_eq]; exact le_trans hu (Nat.le_mul_of_pos_right u hr)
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
  have hsw_eq : sw = s + w := Nat.sum_divisors_eq_sum_properDivisors_add_self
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
  have hsig_n : ∑ d ∈ n.divisors, d = sw * sigma 1 (q ^ e) := by
    dsimp only [sw]
    rw [← sigma_one_apply, ← sigma_one_apply, hn_eq,
      isMultiplicative_sigma.map_mul_of_coprime hcop_wq]
  have hsig_m : ∑ d ∈ m.divisors, d = sw * sigma 1 (q ^ (e - 1)) := by
    dsimp only [sw]
    rw [← sigma_one_apply, ← sigma_one_apply]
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
    have hmt : ∑ d ∈ m.divisors, d = ∑ d ∈ m.properDivisors, d + m :=
      Nat.sum_divisors_eq_sum_properDivisors_add_self
    omega
  have hm_even : 2 ∣ ∑ d ∈ m.divisors, d := by
    rw [hsig_m]
    exact dvd_mul_of_dvd_left h2sig _
  have hm_gap : 2 ≤ 2 * m - ∑ d ∈ m.divisors, d := by
    obtain ⟨k, hk⟩ := hm_even
    omega
  set E := ∑ d ∈ n.divisors, d - 2 * n
  have hE_ub : E + 2 * q ≤ sw := by
    have hab : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    have h2n : 2 * n = q * (2 * m) := by rw [← hm_mul]; ring
    have hq2 : 2 * q + q * ∑ d ∈ m.divisors, d ≤ q * (2 * m) := by
      have h1 : q * (2 + ∑ d ∈ m.divisors, d) ≤ q * (2 * m) := Nat.mul_le_mul_left q (by omega)
      linarith only [h1]
    dsimp only [E]
    rw [hsig_split, h2n] at hab ⊢
    omega
  have hDq : D * q < 2 * w := by
    have hab : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    rw [hsig_n, hn_eq] at hab
    have hqp1 := sigma_prime_pow_mul_pred_add_one hq e
    have hmul : 2 * w * q ^ e * (q - 1) < sw * (sigma 1 (q ^ e) * (q - 1)) := by
      have h1 : 2 * (w * q ^ e) * (q - 1) < sw * sigma 1 (q ^ e) * (q - 1) :=
        Nat.mul_lt_mul_of_pos_right hab (by have := hq.two_le; omega)
      linarith only [h1]
    have hlt2 : 2 * w * (q - 1) * q ^ e < sw * q * q ^ e := by
      calc 2 * w * (q - 1) * q ^ e = 2 * w * q ^ e * (q - 1) := by ring
        _ < sw * (sigma 1 (q ^ e) * (q - 1)) := hmul
        _ ≤ sw * q ^ (e + 1) := Nat.mul_le_mul_left sw (by omega)
        _ = sw * q * q ^ e := by rw [pow_succ]; ring
    have hlt3 : 2 * w * (q - 1) < sw * q := (Nat.mul_lt_mul_right hqe_pos).mp hlt2
    have hq1 : 1 ≤ q := hq.one_lt.le
    dsimp only [D]
    zify [hq1, hw_def.le] at hlt3 ⊢
    nlinarith only [hlt3]
  by_cases h1 : E ≤ s - C
  · obtain ⟨t, ht, hsum⟩ := hcov E hE_ge h1
    exact pseudoperfect_of_excess_subset ha (ht.trans hw_sub) hsum
  by_cases h2 : w + C ≤ E
  · have hlo : C ≤ E - w := by omega
    have hhi : E - w ≤ s - C := by omega
    obtain ⟨t, ht, hsum⟩ := hcov (E - w) hlo hhi
    have hw_not_t : w ∉ t := fun hm => lt_irrefl w (Nat.mem_properDivisors.mp (ht hm)).2
    refine pseudoperfect_of_excess_subset ha
      (Finset.insert_subset hw_pdiv (ht.trans hw_sub)) ?_
    rw [Finset.sum_insert hw_not_t, hsum]
    omega
  by_cases h3a : s - 2 * C + 1 < q
  · have h4q : 2 * w < 4 * q := by omega
    have hD2 : D = 2 := by
      have : D < 4 := by nlinarith only [hDq, h4q]
      obtain ⟨k, hk⟩ := hD_even
      omega
    have hE_small : E < 4 * C := by omega
    omega
  by_cases h3b : D + 2 * C ≤ q
  · have hq_not : q ∉ w.properDivisors := fun hm => hqw (Nat.mem_properDivisors.mp hm).1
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
  · have h41D : 41 * D < 2 * w := by nlinarith only [hDq, hq41]
    have h2q_le_w : 2 * q ≤ w := by omega
    obtain ⟨r', hr'r, hr'le, hor⟩ := smooth_prefix_divisor hr (by omega : 1 ≤ 2 * q) hprimes_r
    have hr'pos : 0 < r' := Nat.pos_of_dvd_of_pos hr'r hr
    have h2q_le_ur' : 2 * q ≤ u * r' := by
      rcases hor with rfl | hgt
      · rwa [← hw_eq]
      · calc 2 * q ≤ 227 * r' := by omega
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
        dsimp only [x]
        rw [mul_comm q v]
        exact mul_dvd_mul hv_dvd hq_dvd
      · have hx_lt_w : x < w := by
          have hv_pos : 0 < v := by
            by_contra hv0
            have hvz : v = 0 := Nat.eq_zero_of_not_pos hv0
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


def LIMIT : ℕ := 10 ^ 21

def checkE2Range (w s D p10_min E q : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * q * q ≥ LIMIT then true
    else if D * q ≥ 2 * w then true
    else
      let Ac := 2 * w - D * q
      let rhs := s + E * (q - 1)
      if rhs % (Ac * q * q) == 0 then false
      else checkE2Range w s D p10_min E (q + 1) fuel

def checkLeaf (w s p9 p10_min E : ℕ) : Bool :=
  if s ≥ 2 * w then true
  else if s * p10_min ≤ 2 * w * (p10_min - 1) then true
  else
    let D := 2 * w - s
    let e1Bad :=
      s > E && (s - E) % D == 0 &&
        let q := (s - E) / D
        q > p9 && w * q < LIMIT
    if e1Bad then false
    else if w * p10_min * p10_min ≥ LIMIT then true
    else
      let num := 2 * w * p10_min * p10_min - s
      let den := D * p10_min * p10_min + E
      let lo := max p10_min ((num + den - 1) / den)
      checkE2Range w s D p10_min E lo 10

def forbOk (forb : List ℕ) (sp : ℕ) : Bool :=
  forb.all (fun q => sp % q != 0)

def remNumProd (ps : List ℕ) (p10_min : ℕ) : ℕ :=
  ps.foldl (fun acc p => acc * p) p10_min

def remDenProd (ps : List ℕ) (p10_min : ℕ) : ℕ :=
  ps.foldl (fun acc p => acc * (p - 1)) (p10_min - 1)

def dfsExpLoop (p remNum remDen : ℕ)
    (forb : List ℕ) (w s : ℕ)
    (recurse : ℕ → ℕ → Bool) (pw sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * pw * remNum ≥ LIMIT then true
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
        dfsExpLoop p remNum remDen forb w s recurse (pw * p) (sp * p + 1) fuel

def dfsCheck (p9 p10_min E : ℕ) (forb : List ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], w, s => checkLeaf w s p9 p10_min E
  | p :: rest, w, s =>
    let remNum := remNumProd rest p10_min
    let remDen := remDenProd rest p10_min
    dfsExpLoop p remNum remDen forb w s
      (fun nw ns => dfsCheck p9 p10_min E forb rest nw ns) p (p + 1) 20

def checkPrefixE (P9 : List ℕ) (p10_min E : ℕ) : Bool :=
  let forb := P9.filter (fun q => E % q != 0)
  let p9 := P9.getLastD 0
  dfsCheck p9 p10_min E forb P9 1 1

lemma sigma_prime_pow_one {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simp [Finset.sum_range_succ] at h
  omega

lemma sigma_prime_pow_succ {p k : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ (k + 1)) = sigma 1 (p ^ k) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  congr 1

lemma checkE2Range_sound : ∀ {fuel w s D p10_min E q_cur q e : ℕ},
    checkE2Range w s D p10_min E q_cur fuel = true →
    2 ≤ e → q_cur ≤ q →
    w * q ^ e < LIMIT →
    D * q < 2 * w →
    (2 * w - D * q) * q ^ e = s + E * (q - 1) →
    False
  | 0, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _ => by simp [checkE2Range] at hchk
  | fuel + 1, w, s, D, p10_min, E, q_cur, q, e, hchk, he, hle, hlim, hDq, heq => by
    unfold checkE2Range at hchk
    by_cases h1 : w * q_cur * q_cur ≥ LIMIT
    · have hq2 : q_cur * q_cur ≤ q ^ e := by
        by_cases hq0 : q = 0
        · subst hq0; have : q_cur = 0 := by omega
          subst this; simp
        · calc q_cur * q_cur ≤ q * q := Nat.mul_le_mul hle hle
            _ = q ^ 2 := (sq q).symm
            _ ≤ q ^ e := Nat.pow_le_pow_right (by omega) he
      have hle_lim : w * q_cur * q_cur ≤ w * q ^ e := by
        calc w * q_cur * q_cur = w * (q_cur * q_cur) := by ring
          _ ≤ w * q ^ e := Nat.mul_le_mul_left w hq2
      linarith only [h1, hlim, hle_lim]
    · rw [if_neg h1] at hchk
      by_cases h2 : D * q_cur ≥ 2 * w
      · have : D * q_cur ≤ D * q := Nat.mul_le_mul_left D hle
        omega
      · rw [if_neg h2] at hchk
        by_cases h3 : (s + E * (q_cur - 1)) % ((2 * w - D * q_cur) * q_cur * q_cur) == 0
        · simp [h3] at hchk
        · rw [if_neg h3] at hchk
          by_cases hqq : q = q_cur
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
          · exact checkE2Range_sound hchk he (by omega) hlim hDq heq

lemma checkLeaf_sound {n w p9 p10_min q e E : ℕ}
    (hchk : checkLeaf w (sigma 1 w) p9 p10_min E = true)
    (hn_eq : n = w * q ^ e) (hn_lim : n < LIMIT)
    (_hw_pos : 0 < w) (hq : q.Prime) (hqw : ¬ q ∣ w) (he : 1 ≤ e)
    (hp9q : p9 < q) (hp10q : p10_min ≤ q) (hp10_ge2 : 2 ≤ p10_min) (hE_pos : 0 < E)
    (hw_def : sigma 1 w < 2 * w)
    (hsig_n : sigma 1 n = 2 * n + E) : False := by
  set s := sigma 1 w
  have hcop : Nat.Coprime w (q ^ e) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
  have hsn : sigma 1 n = s * sigma 1 (q ^ e) := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
  have hq1_lt : 2 * w * (q - 1) < s * q := by
    have h1 : 2 * w * q ^ e < s * sigma 1 (q ^ e) := by rw [← hsn, hsig_n, hn_eq]; linarith
    have hqp := sigma_prime_pow_mul_pred_add_one hq e
    have h2 : 2 * w * (q - 1) * q ^ e < s * q * q ^ e := by
      calc 2 * w * (q - 1) * q ^ e = (2 * w * q ^ e) * (q - 1) := by ring
        _ < (s * sigma 1 (q ^ e)) * (q - 1) := Nat.mul_lt_mul_of_pos_right h1 (by have := hq.two_le; omega)
        _ = s * (sigma 1 (q ^ e) * (q - 1)) := by ring
        _ ≤ s * q ^ (e + 1) := Nat.mul_le_mul_left s (by omega)
        _ = s * q * q ^ e := by rw [pow_succ]; ring
    exact (Nat.mul_lt_mul_right hqe_pos).mp h2
  have hp10_gt : 2 * w * (p10_min - 1) < s * p10_min := by
    have hstep : q * (p10_min - 1) ≤ (q - 1) * p10_min := by
      zify [show 1 ≤ p10_min by omega, show 1 ≤ q by omega]
      nlinarith
    have h1 : 2 * w * (p10_min - 1) * q < s * p10_min * q := by
      calc 2 * w * (p10_min - 1) * q = 2 * w * (q * (p10_min - 1)) := by ring
        _ ≤ 2 * w * ((q - 1) * p10_min) := Nat.mul_le_mul_left (2 * w) hstep
        _ = (2 * w * (q - 1)) * p10_min := by ring
        _ < (s * q) * p10_min := Nat.mul_lt_mul_of_pos_right hq1_lt (by omega)
        _ = s * p10_min * q := by ring
    exact (Nat.mul_lt_mul_right hq.pos).mp h1
  unfold checkLeaf at hchk
  rw [if_neg (by omega), if_neg (by omega)] at hchk
  set D := 2 * w - s
  have hD_pos : 0 < D := by omega
  have hDq : D * q < 2 * w := by
    dsimp only [D]
    zify [show 1 ≤ q by omega, hw_def.le] at hq1_lt ⊢
    nlinarith only [hq1_lt]
  by_cases he1 : e = 1
  · subst he1
    have hsq1 : sigma 1 (q ^ 1) = q + 1 := by
      rw [pow_one, sigma_prime_pow_one hq]
    rw [hsn, hsq1, hn_eq, pow_one] at hsig_n
    have hDq_eq : D * q + E = s := by
      dsimp only [D]
      zify [hw_def.le] at hsig_n ⊢
      nlinarith only [hsig_n]
    have hsE : E < s := by nlinarith only [hDq_eq, hD_pos, hq.pos]
    have hsE_eq : s - E = q * D := Nat.sub_eq_of_eq_add (by linarith only [hDq_eq])
    have hdiv_eq : (s - E) / D = q := by
      rw [hsE_eq, Nat.mul_div_cancel _ hD_pos]
    have hmod_eq : (s - E) % D = 0 := by
      rw [hsE_eq, Nat.mul_mod_left]
    have hwq : w * q < LIMIT := by simpa [hn_eq] using hn_lim
    have he1Bad : (decide (s > E) && ((s - E) % D == 0) &&
        (decide ((s - E) / D > p9) && decide (w * ((s - E) / D) < LIMIT))) = true := by
      simp [hsE, hmod_eq, hdiv_eq, hp9q, hwq]
    simp [he1Bad] at hchk
  · have he2 : 2 ≤ e := by omega
    have hlim2 : w * p10_min * p10_min < LIMIT := by
      have h1 : p10_min * p10_min ≤ q ^ e := by
        calc p10_min * p10_min ≤ q * q := Nat.mul_le_mul hp10q hp10q
          _ = q ^ 2 := (sq q).symm
          _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos he2
      have h2 : w * p10_min * p10_min ≤ n := by
        rw [hn_eq]
        calc w * p10_min * p10_min = w * (p10_min * p10_min) := by ring
          _ ≤ w * q ^ e := Nat.mul_le_mul_left w h1
      omega
    by_cases hb1 : (decide (s > E) && ((s - E) % D == 0) &&
        (decide ((s - E) / D > p9) && decide (w * ((s - E) / D) < LIMIT))) = true
    · simp [hb1] at hchk
    · rw [if_neg hb1, if_neg (by omega)] at hchk
      have hqp := sigma_prime_pow_mul_pred_add_one hq e
      have hmul_eq : s * (sigma 1 (q ^ e) * (q - 1)) = (2 * w * q ^ e + E) * (q - 1) := by
        rw [← mul_assoc, ← hsn, hsig_n, hn_eq]; ring
      have hkey : (2 * w - D * q) * q ^ e = s + E * (q - 1) := by
        have hq1 : 1 ≤ q := hq.one_lt.le
        have hDql : D * q ≤ 2 * w := hDq.le
        have h1 : s * q ^ (e + 1) = (2 * w * q ^ e + E) * (q - 1) + s := by
          have : s * (sigma 1 (q ^ e) * (q - 1) + 1) = s * q ^ (e + 1) :=
            congrArg (s * ·) hqp
          linarith only [this, hmul_eq]
        rw [pow_succ] at h1
        dsimp only [D] at hDql ⊢
        zify [hq1, hw_def.le, hDql] at h1 ⊢
        nlinarith only [h1]
      have hlo_le : max p10_min
          ((2 * w * p10_min * p10_min - s + (D * p10_min * p10_min + E) - 1) /
            (D * p10_min * p10_min + E)) ≤ q := by
        apply max_le hp10q
        set num := 2 * w * p10_min * p10_min - s
        set den := D * p10_min * p10_min + E
        have hden_pos : 0 < den := by positivity
        have hbound : num ≤ den * q := by
          have hp2_le : p10_min * p10_min ≤ q ^ e := by
            calc p10_min * p10_min ≤ q * q := Nat.mul_le_mul hp10q hp10q
              _ = q ^ 2 := (sq q).symm
              _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos he2
          have h1 : (2 * w - D * q) * (p10_min * p10_min) ≤ s + E * (q - 1) := by
            rw [← hkey]
            exact Nat.mul_le_mul_left _ hp2_le
          have h2 : E * (q - 1) ≤ E * q := Nat.mul_le_mul_left E (Nat.sub_le q 1)
          have hDql : D * q ≤ 2 * w := hDq.le
          have hs_le : s ≤ 2 * w * p10_min * p10_min := by
            have : 1 ≤ p10_min * p10_min := by nlinarith only [hp10_ge2]
            nlinarith only [hw_def, this]
          dsimp only [num, den]
          zify [hDql, hs_le] at h1 h2 ⊢
          nlinarith only [h1, h2]
        have hdiv : (num + den - 1) / den ≤ q := by
          have hq1d : (q + 1) * den = den * q + den := by ring
          have : num + den - 1 < (q + 1) * den := by omega
          have := (Nat.div_lt_iff_lt_mul hden_pos).mpr this
          omega
        exact hdiv
      exact checkE2Range_sound hchk he2 hlo_le (hn_eq ▸ hn_lim) hDq hkey

lemma remNumProd_eq (ps : List ℕ) (p10_min : ℕ) :
    remNumProd ps p10_min = p10_min * ps.prod := by
  unfold remNumProd
  induction ps generalizing p10_min with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.prod_cons]
    rw [ih]
    ring

lemma remDenProd_eq (ps : List ℕ) (p10_min : ℕ) :
    remDenProd ps p10_min = (p10_min - 1) * (ps.map (· - 1)).prod := by
  unfold remDenProd
  have hfold : ∀ (init : ℕ) (l : List ℕ),
      l.foldl (fun acc x => acc * (x - 1)) init = init * (l.map (· - 1)).prod := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons a as ihl =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ihl]; ring
  exact hfold (p10_min - 1) ps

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

lemma dfsExpLoop_sound : ∀ {fuel k pw sp p remNum remDen : ℕ}
    {forb : List ℕ} {w s m : ℕ}
    {recurse : ℕ → ℕ → Bool},
    dfsExpLoop p remNum remDen forb w s recurse pw sp fuel = true →
    p.Prime →
    k ≤ m → pw = p ^ k → sp = sigma 1 (p ^ k) →
    w * p ^ m * remNum < LIMIT →
    forbOk forb (sigma 1 (p ^ m)) = true →
    s * sigma 1 (p ^ m) < 2 * (w * p ^ m) →
    2 * (w * p ^ m) * remDen < (s * sigma 1 (p ^ m)) * remNum →
    (recurse (w * p ^ m) (s * sigma 1 (p ^ m)) = true → False) →
    False
  | 0, _, _, _, _, _, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _ => by
      simp [dfsExpLoop] at hchk
  | fuel + 1, k, pw, sp, p, remNum, remDen,
      forb, w, s, m, recurse, hchk, hp, hkm, hpw, hsp, hlim, hforb, hdef, hab, hrec => by
    unfold dfsExpLoop at hchk
    have hpw_le : pw ≤ p ^ m := by
      rw [hpw]
      exact Nat.pow_le_pow_right hp.pos hkm
    have hlim_cur : w * pw * remNum < LIMIT := by
      have : w * pw * remNum ≤ w * p ^ m * remNum :=
        Nat.mul_le_mul_right remNum (Nat.mul_le_mul_left w hpw_le)
      omega
    rw [if_neg (by omega)] at hchk
    by_cases hkeq : k = m
    · subst hkeq
      rw [hpw, hsp, hforb] at hchk
      simp only [ite_true] at hchk
      have hcond : (decide (s * sigma 1 (p ^ k) < 2 * (w * p ^ k)) &&
          decide (s * sigma 1 (p ^ k) * remNum > 2 * (w * p ^ k) * remDen)) = true := by
        simp [hdef, hab]
      rw [if_pos hcond] at hchk
      cases hrv : recurse (w * p ^ k) (s * sigma 1 (p ^ k)) with
      | false => simp [hrv] at hchk
      | true => exact hrec hrv
    · have hklt : k + 1 ≤ m := by omega
      have hnext : dfsExpLoop p remNum remDen forb w s recurse
          (pw * p) (sp * p + 1) fuel = true := by
        split_ifs at hchk <;> simp_all
      have hpw' : pw * p = p ^ (k + 1) := by rw [hpw, pow_succ]
      have hsp' : sp * p + 1 = sigma 1 (p ^ (k + 1)) := by
        rw [hsp, ← sigma_prime_pow_succ hp]
      exact dfsExpLoop_sound hnext hp hklt hpw' hsp' hlim hforb hdef hab hrec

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

lemma list_prod_le_map_pow {f : ℕ → ℕ} : ∀ {l : List ℕ},
    (∀ r ∈ l, 1 ≤ f r) → l.prod ≤ (l.map (fun r => r ^ f r)).prod
  | [], _ => by simp
  | r :: rs, h => by
    simp only [List.map_cons, List.prod_cons]
    have hr : 1 ≤ f r := h r (by simp)
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) r)
      (list_prod_le_map_pow (fun x hx => h x (by simp [hx])))

lemma dfsCheck_sound : ∀ {rest : List ℕ} {w n p9 p10_min q e E : ℕ} {forb : List ℕ}
    {f : ℕ → ℕ},
    dfsCheck p9 p10_min E forb rest w (sigma 1 w) = true →
    rest.Pairwise (· < ·) →
    (∀ p ∈ rest, p.Prime) →
    q.Prime → p9 < q → p10_min ≤ q → 2 ≤ p10_min → 1 ≤ e → 0 < E →
    (∀ p ∈ rest, p < q) →
    0 < w → (∀ p ∈ rest, ¬ p ∣ w) → ¬ q ∣ w →
    n = w * (rest.map (fun p => p ^ f p)).prod * q ^ e →
    n < LIMIT →
    (∀ p ∈ rest, 1 ≤ f p) →
    (∀ p ∈ rest, ∀ r ∈ forb, ¬ r ∣ sigma 1 (p ^ f p)) →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    sigma 1 n = 2 * n + E →
    False
  | [], w, n, p9, p10_min, q, e, E, forb, f, hchk, _, _, hq, hp9q, hp10q, hp10_ge2, he, hE,
      _, hw_pos, _, hqw, hn_eq, hn_lim, _, _, hprim, hsig_n => by
    unfold dfsCheck at hchk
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
    exact checkLeaf_sound hchk hn_eq hn_lim hw_pos hq hqw he hp9q hp10q hp10_ge2 hE hw_def hsig_n
  | p :: rest', w, n, p9, p10_min, q, e, E, forb, f, hchk, hpw, hpr, hq, hp9q, hp10q, hp10_ge2,
      he, hE, hltq, hw_pos, hndw, hqw, hn_eq, hn_lim, hexp, hforb_spec, hprim, hsig_n => by
    unfold dfsCheck at hchk
    have hp : p.Prime := hpr p (by simp)
    have hfp_pos : 1 ≤ f p := hexp p (by simp)
    have hpw0 : p = p ^ 1 := (pow_one p).symm
    have hsp0 : p + 1 = sigma 1 (p ^ 1) := by rw [pow_one, sigma_prime_pow_one hp]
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
    have hremNum_le : remNumProd rest' p10_min ≤ tail := by
      rw [remNumProd_eq]
      have h1 : p10_min ≤ q ^ e := le_trans hp10q (Nat.le_self_pow (by omega) q)
      have h2 : rest'.prod ≤ (rest'.map (fun r => r ^ f r)).prod :=
        list_prod_le_map_pow (fun r hr => hexp r (by simp [hr]))
      calc p10_min * rest'.prod
          ≤ q ^ e * (rest'.map (fun r => r ^ f r)).prod := Nat.mul_le_mul h1 h2
        _ = tail := by ring
    have hlim_cur : w * p ^ f p * remNumProd rest' p10_min < LIMIT := by
      have hle_t : nw * remNumProd rest' p10_min ≤ nw * tail := Nat.mul_le_mul_left nw hremNum_le
      dsimp only [nw] at hle_t
      rw [hn_split] at hn_lim
      dsimp only [nw] at hn_lim
      omega
    have hforb_cur : forbOk forb (sigma 1 (p ^ f p)) = true := by
      rw [forbOk, List.all_eq_true]
      intro r hr
      simp only [bne_iff_ne, ne_eq]
      intro hmod
      exact hforb_spec p (by simp) r hr (Nat.dvd_of_mod_eq_zero hmod)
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
      · rintro (hrq | hr)
        · subst r; exact ⟨hq, dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _⟩
        · have hrp := hpr_rest' r hr
          have hrf : 1 ≤ f r := hexp r (by simp [hr])
          have hmem : r ^ f r ∈ rest'.map (fun x => x ^ f x) := List.mem_map.mpr ⟨r, hr, rfl⟩
          exact ⟨hrp, dvd_mul_of_dvd_left ((dvd_pow_self r (by omega)).trans (List.dvd_prod hmem)) _⟩
    have hnd_qrest : (q :: rest').Nodup := by
      rw [List.nodup_cons]
      exact ⟨fun h => lt_irrefl q (hltq q (by simp [h])), hpw_rest'.imp Nat.ne_of_lt⟩
    have hprod_pf : ∏ r ∈ tail.primeFactors, r = q * rest'.prod := by
      rw [hpf_tail, List.prod_toFinset _ hnd_qrest]; simp [List.prod_cons]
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
    have hsig_tail_lt := sigma_mul_prod_pred_lt tail htail_ge2
    rw [hprod_pf, hpred_pf] at hsig_tail_lt
    have hab_cur : 2 * (w * p ^ f p) * remDenProd rest' p10_min <
        (sigma 1 w * sigma 1 (p ^ f p)) * remNumProd rest' p10_min := by
      rw [← hsig_nw, remDenProd_eq, remNumProd_eq]
      have hsn_eq : sigma 1 nw * sigma 1 tail = 2 * (nw * tail) + E := by
        rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_nw_tail, ← hn_split, hsig_n]
      have hlt_main : 2 * nw * tail < sigma 1 nw * sigma 1 tail := by linarith only [hsn_eq, hE]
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
      have hq_mono : q * (p10_min - 1) ≤ (q - 1) * p10_min := by
        zify [show 1 ≤ p10_min by omega, show 1 ≤ q by omega]
        nlinarith
      have h3 : 2 * nw * ((p10_min - 1) * (rest'.map (· - 1)).prod) * q <
          sigma 1 nw * (p10_min * rest'.prod) * q := by
        calc 2 * nw * ((p10_min - 1) * (rest'.map (· - 1)).prod) * q
            = 2 * nw * (q * (p10_min - 1)) * (rest'.map (· - 1)).prod := by ring
          _ ≤ 2 * nw * ((q - 1) * p10_min) * (rest'.map (· - 1)).prod :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hq_mono)
          _ = (2 * nw * ((q - 1) * (rest'.map (· - 1)).prod)) * p10_min := by ring
          _ < (sigma 1 nw * (q * rest'.prod)) * p10_min :=
              Nat.mul_lt_mul_of_pos_right h2 (by omega)
          _ = sigma 1 nw * (p10_min * rest'.prod) * q := by ring
      exact (Nat.mul_lt_mul_right hq.pos).mp h3
    apply dfsExpLoop_sound hchk hp hfp_pos hpw0 hsp0 hlim_cur hforb_cur hnw_def hab_cur
    intro hrec
    rw [← hsig_nw] at hrec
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
    exact dfsCheck_sound hrec hpw_rest' hpr_rest' hq hp9q hp10q hp10_ge2 he hE
      (fun r hr => hltq r (by simp [hr])) hnw_pos hnd_nw hq_nw
      (by rw [hn_split]; dsimp only [nw, tail]; ring) hn_lim
      (fun r hr => hexp r (by simp [hr]))
      (fun r hr => hforb_spec r (by simp [hr]))
      hprim hsig_n

lemma getLastD_mem_of_cons : ∀ (a d : ℕ) (t : List ℕ), (a :: t).getLastD d ∈ a :: t
  | a, _, [] => by simp [List.getLastD]
  | a, _, b :: t => by
    have ih := getLastD_mem_of_cons b b t
    simp only [List.getLastD]
    exact List.mem_cons_of_mem a ih

lemma getLastD_mem_of_ne_nil {l : List ℕ} {d : ℕ} (h : l ≠ []) : l.getLastD d ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact getLastD_mem_of_cons a d t

lemma prod_map_eq_finset_prod_of_nodup {l : List ℕ} {g : ℕ → ℕ} (hnd : l.Nodup) :
    (l.map g).prod = ∏ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hna), ih hnd']

theorem checkPrefixE_sound {n p10_min q E : ℕ} {P9 : List ℕ}
    (hchk : checkPrefixE P9 p10_min E = true)
    (hn_lim : n < LIMIT) (hn0 : n ≠ 0) (hP9_ne : P9 ≠ [])
    (hsort : n.primeFactors.sort (· ≤ ·) = P9 ++ [q])
    (hp10q : p10_min ≤ q) (hp10_ge2 : 2 ≤ p10_min) (hE_pos : 0 < E)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E) :
    False := by
  have hsort_pw_le : (n.primeFactors.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hsort_nd : (n.primeFactors.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hsort_pw : (n.primeFactors.sort (· ≤ ·)).Pairwise (· < ·) := by
    have h1 := hsort_pw_le.and hsort_nd
    exact h1.imp (fun {x y} h => lt_of_le_of_ne h.1 h.2)
  rw [hsort] at hsort_pw hsort_nd
  have hmem_pf : ∀ x, x ∈ P9 ++ [q] ↔ x ∈ n.primeFactors := by
    intro x
    rw [← hsort, Finset.mem_sort]
  have hpw_P9 : P9.Pairwise (· < ·) := (List.pairwise_append.mp hsort_pw).1
  have hP9_lt_q : ∀ p ∈ P9, p < q := fun p hp => (List.pairwise_append.mp hsort_pw).2.2 p hp q (by simp)
  have hpr_all : ∀ x ∈ P9 ++ [q], x.Prime := fun x hx =>
    Nat.prime_of_mem_primeFactors ((hmem_pf x).mp hx)
  have hpr_P9 : ∀ p ∈ P9, p.Prime := fun p hp => hpr_all p (by simp [hp])
  have hq : q.Prime := hpr_all q (by simp)
  have hp9_lt_q : P9.getLastD 0 < q := hP9_lt_q _ (getLastD_mem_of_ne_nil hP9_ne)
  have hq_exp : 1 ≤ n.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((hmem_pf q).mp (by simp)))
  have hnd1 : ∀ p ∈ P9, ¬ p ∣ 1 := fun p hp hdiv => (hpr_P9 p hp).ne_one (Nat.dvd_one.mp hdiv)
  have hnq1 : ¬ q ∣ 1 := fun hdiv => hq.ne_one (Nat.dvd_one.mp hdiv)
  have hpf_eq : n.primeFactors = (P9 ++ [q]).toFinset := by
    ext x
    rw [List.mem_toFinset, hmem_pf x]
  have hn_eq : n = 1 * (P9.map (fun p => p ^ n.factorization p)).prod * q ^ n.factorization q := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq,
      ← prod_map_eq_finset_prod_of_nodup hsort_nd] at hprod
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton] at hprod
    rw [one_mul]
    exact hprod.symm
  have hexp : ∀ p ∈ P9, 1 ≤ n.factorization p := by
    intro p hp
    have hpfp : p ∈ n.primeFactors := (hmem_pf p).mp (by simp [hp])
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpfp)
  have hforb : ∀ p ∈ P9, ∀ r ∈ P9.filter (fun q => E % q != 0),
      ¬ r ∣ sigma 1 (p ^ n.factorization p) := by
    intro p hp r hr
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hr
    have hrn : r ∣ n := Nat.dvd_of_mem_primeFactors ((hmem_pf r).mp (by simp [hr.1]))
    have hrE : ¬ r ∣ E := fun hd => hr.2 (Nat.mod_eq_zero_of_dvd hd)
    exact not_dvd_sigma_pp_of_excess hn0 hsig_n (hpr_P9 p hp) hrn hrE
  simp only [checkPrefixE] at hchk
  have hsig1 : (1 : ℕ) = sigma 1 1 := by decide
  rw [hsig1] at hchk
  exact dfsCheck_sound hchk hpw_P9 hpr_P9 hq hp9_lt_q hp10q hp10_ge2 hq_exp hE_pos hP9_lt_q
    (by decide) hnd1 hnq1 hn_eq hn_lim hexp hforb hprim hsig_n


-- Glue section combining M1, M2, M3, M4 into the main theorem.
-- Assumes all definitions/lemmas from M1..M4 are in scope in namespace OddWeird10No11.

def core1 : List ℕ := [5, 7, 13, 17, 19, 23]
def core2 : List ℕ := [5, 7, 13, 17, 19, 29]
def core3 : List ℕ := [5, 7, 13, 17, 19, 31]
def core4 : List ℕ := [5, 7, 13, 17, 23, 29]
def core5 : List ℕ := [5, 7, 13, 19, 23, 29]

def badForPrefix (P9 : List ℕ) : List ℕ :=
  let c := P9.take 6
  if c == core1 then [2, 10, 34]
  else if c == core2 then [2, 10]
  else if c == core3 then [2, 10, 34, 46]
  else if c == core4 then [2, 10, 62]
  else [2, 10, 22, 46]

def prefixMetaOk (P9 : List ℕ) (p10_min : ℕ) : Bool :=
  decide (P9.length = 9) &&
  decide (41 ≤ p10_min) &&
  decide (112435426285 ≤ P9.prod) &&
  P9.all (fun p => decide (5 ≤ p && p ≤ 227)) &&
  (let c := P9.take 6
   c == core1 || c == core2 || c == core3 || c == core4 || c == core5)

def checkPrefEntry (x : List ℕ × ℕ) : Bool :=
  prefixMetaOk x.1 x.2 && (badForPrefix x.1).all (fun E => checkPrefixE x.1 x.2 E)

theorem validPrefixes9_drop252 : validPrefixes9.drop 252 = [] := by decide

theorem validPrefixes9_chk0 : ((validPrefixes9.drop 0).take 42).all checkPrefEntry = true := by decide
theorem validPrefixes9_chk1 : ((validPrefixes9.drop 42).take 42).all checkPrefEntry = true := by decide
theorem validPrefixes9_chk2 : ((validPrefixes9.drop 84).take 42).all checkPrefEntry = true := by decide
theorem validPrefixes9_chk3 : ((validPrefixes9.drop 126).take 42).all checkPrefEntry = true := by decide
theorem validPrefixes9_chk4 : ((validPrefixes9.drop 168).take 42).all checkPrefEntry = true := by decide
theorem validPrefixes9_chk5 : ((validPrefixes9.drop 210).take 42).all checkPrefEntry = true := by decide

lemma mem_take_drop_of_getElem {α : Type*} {L : List α} {k m i : ℕ}
    (hi : i < L.length) (hlo : k ≤ i) (hhi : i < k + m) :
    L[i] ∈ (L.drop k).take m := by
  have h1 : i - k < ((L.drop k).take m).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have h2 : ((L.drop k).take m)[i - k]'h1 = L[i]'hi := by
    simp [List.getElem_take, List.getElem_drop, show k + (i - k) = i by omega]
  rw [← h2]
  exact List.getElem_mem h1

theorem validPrefixes9_allOk {x : List ℕ × ℕ} (hx : x ∈ validPrefixes9) :
    checkPrefEntry x = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hlen : validPrefixes9.length ≤ 252 := List.drop_eq_nil_iff.mp validPrefixes9_drop252
  by_cases h0 : i < 42
  · exact (List.all_eq_true.mp validPrefixes9_chk0) _ (mem_take_drop_of_getElem hi (by omega) (by omega))
  by_cases h1 : i < 84
  · exact (List.all_eq_true.mp validPrefixes9_chk1) _ (mem_take_drop_of_getElem hi (by omega) (by omega))
  by_cases h2 : i < 126
  · exact (List.all_eq_true.mp validPrefixes9_chk2) _ (mem_take_drop_of_getElem hi (by omega) (by omega))
  by_cases h3 : i < 168
  · exact (List.all_eq_true.mp validPrefixes9_chk3) _ (mem_take_drop_of_getElem hi (by omega) (by omega))
  by_cases h4 : i < 210
  · exact (List.all_eq_true.mp validPrefixes9_chk4) _ (mem_take_drop_of_getElem hi (by omega) (by omega))
  · exact (List.all_eq_true.mp validPrefixes9_chk5) _ (mem_take_drop_of_getElem hi (by omega) (by omega))

lemma sigma_prime_pow_even_of_odd_exp {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    2 ∣ sigma 1 (p ^ (2 * k + 1)) := by
  induction k with
  | zero =>
    rw [mul_zero, zero_add, pow_one, sigma_prime_pow_one hp]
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

lemma two_dvd_sigma_of_odd_exp {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hp_odd : Odd p)
    (hodd_exp : ¬ 2 ∣ m.factorization p) : 2 ∣ ∑ d ∈ m.divisors, d := by
  have hk : m.factorization p = 2 * (m.factorization p / 2) + 1 := by omega
  have h2p : 2 ∣ sigma 1 (p ^ m.factorization p) :=
    hk ▸ sigma_prime_pow_even_of_odd_exp hp hp_odd
  have hcop : Nat.Coprime (p ^ m.factorization p) (ordCompl[p] m) :=
    (Nat.coprime_ordCompl hp hm0).pow_left _
  have hsm : sigma 1 m = sigma 1 (p ^ m.factorization p) * sigma 1 (ordCompl[p] m) := by
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [← sigma_one_apply, hsm]
  exact dvd_mul_of_dvd_left h2p _

lemma four_dvd_sigma_of_two_odd_exps {n p1 p2 : ℕ} (hn0 : n ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2)
    (ho1 : Odd p1) (ho2 : Odd p2)
    (he1 : ¬ 2 ∣ n.factorization p1) (he2 : ¬ 2 ∣ n.factorization p2) :
    4 ∣ ∑ d ∈ n.divisors, d := by
  set a1 := n.factorization p1
  set a2 := n.factorization p2
  have h2p1 : 2 ∣ sigma 1 (p1 ^ a1) := by
    have hk : a1 = 2 * (a1 / 2) + 1 := by omega
    exact hk ▸ sigma_prime_pow_even_of_odd_exp hp1 ho1
  have h2p2 : 2 ∣ sigma 1 (p2 ^ a2) := by
    have hk : a2 = 2 * (a2 / 2) + 1 := by omega
    exact hk ▸ sigma_prime_pow_even_of_odd_exp hp2 ho2
  have hcop12 : Nat.Coprime (p1 ^ a1) (p2 ^ a2) :=
    ((Nat.coprime_primes hp1 hp2).mpr hne).pow _ _
  have hdvd12 : p1 ^ a1 * p2 ^ a2 ∣ n :=
    hcop12.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n p1) (Nat.ordProj_dvd n p2)
  set rem := n / (p1 ^ a1 * p2 ^ a2)
  have hmul : p1 ^ a1 * p2 ^ a2 * rem = n :=
    Nat.mul_div_cancel' hdvd12
  have hcop_rem : Nat.Coprime (p1 ^ a1 * p2 ^ a2) rem := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.pow_left
      apply hp1.coprime_iff_not_dvd.mpr
      intro hdiv
      have hpow : p1 ^ (a1 + 1) ∣ n := by
        rw [pow_succ, ← hmul]
        calc p1 ^ a1 * p1 ∣ p1 ^ a1 * rem := mul_dvd_mul_left _ hdiv
          _ ∣ (p1 ^ a1 * p2 ^ a2) * rem := mul_dvd_mul_right (dvd_mul_right _ _) _
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp1 hn0).mp hpow
      omega
    · apply Nat.Coprime.pow_left
      apply hp2.coprime_iff_not_dvd.mpr
      intro hdiv
      have hpow : p2 ^ (a2 + 1) ∣ n := by
        rw [pow_succ, ← hmul]
        calc p2 ^ a2 * p2 ∣ p2 ^ a2 * rem := mul_dvd_mul_left _ hdiv
          _ ∣ (p1 ^ a1 * p2 ^ a2) * rem := mul_dvd_mul_right (dvd_mul_left _ _) _
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp2 hn0).mp hpow
      omega
  have hsn : sigma 1 n = sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 rem := by
    conv_lhs => rw [← hmul]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_rem,
      isMultiplicative_sigma.map_mul_of_coprime hcop12]
  rw [← sigma_one_apply, hsn]
  exact (mul_dvd_mul h2p1 h2p2).trans (dvd_mul_right _ _)

lemma core_squarefree {ps : List ℕ} (hpw : ps.Pairwise (· ≠ ·)) (hpr : ∀ p ∈ ps, p.Prime) :
    Squarefree ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : p.Prime := hpr p (by simp)
    have hcop : Nat.Coprime p ps.prod :=
      coprime_list_prod_right (fun q hq =>
        (Nat.coprime_primes hp (hpr q (by simp [hq]))).mpr ((List.pairwise_cons.mp hpw).1 q hq))
    rw [List.prod_cons]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih (List.pairwise_cons.mp hpw).2
      (fun q hq => hpr q (by simp [hq]))⟩

lemma list_prod_dvd_of_prime_dvd {w : ℕ} : ∀ {l : List ℕ},
    l.Pairwise (· ≠ ·) → (∀ p ∈ l, p.Prime) → (∀ p ∈ l, p ∣ w) → l.prod ∣ w
  | [], _, _, _ => one_dvd w
  | p :: ps, hpw, hpr, hdvd => by
    have hp : p.Prime := hpr p (by simp)
    have hcop : Nat.Coprime p ps.prod :=
      coprime_list_prod_right (fun q hq =>
        (Nat.coprime_primes hp (hpr q (by simp [hq]))).mpr ((List.pairwise_cons.mp hpw).1 q hq))
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (by simp))
      (list_prod_dvd_of_prime_dvd (List.pairwise_cons.mp hpw).2
        (fun q hq => hpr q (by simp [hq])) (fun q hq => hdvd q (by simp [hq])))

theorem finish_with_core {n w u C q e p10_min : ℕ} {P9 bad : List ℕ}
    (hc : CoreCert u C bad)
    (hu_dvd_w : u ∣ w) (hu_odd : Odd u) (hu3 : ¬ 3 ∣ u) (hu_sqf : Squarefree u)
    (hn_eq : n = w * q ^ e) (hn_lim : n < LIMIT) (hn0 : n ≠ 0)
    (hq : q.Prime) (hqw : ¬ q ∣ w) (hq41 : 41 ≤ q) (he : 1 ≤ e)
    (hw_pos : 0 < w) (hprimes_w : ∀ p, p.Prime → p ∣ w → 5 ≤ p ∧ p ≤ 227)
    (h2sig_w : 2 ∣ ∑ d ∈ w.divisors, d)
    (hE_mod4 : (∑ d ∈ n.divisors, d - 2 * n) % 4 = 2)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hP9_ne : P9 ≠ []) (hsort : n.primeFactors.sort (· ≤ ·) = P9 ++ [q])
    (hp10q : p10_min ≤ q) (hp10_ge2 : 2 ≤ p10_min)
    (hbad_chk : ∀ E ∈ bad, checkPrefixE P9 p10_min E = true) :
    n.Pseudoperfect := by
  set r := w / u
  have hw_eq : w = u * r := (Nat.mul_div_cancel' hu_dvd_w).symm
  have hr_pos : 0 < r := by
    by_contra hr0
    have hrz : r = 0 := Nat.eq_zero_of_not_pos hr0
    rw [hrz, mul_zero] at hw_eq
    omega
  have hprimes_r : ∀ p, p.Prime → p ∣ r → 5 ≤ p ∧ p ≤ 227 :=
    fun p hp hpr => hprimes_w p hp (hw_eq ▸ dvd_mul_of_dvd_right hpr u)
  obtain ⟨hs_w, hcov_w⟩ := cover_mul_smooth hc hu_odd hu3 hu_sqf hr_pos hprimes_r
  rw [← hw_eq] at hs_w hcov_w
  set E := ∑ d ∈ n.divisors, d - 2 * n
  by_cases hEC : C ≤ E
  · exact pseudoperfect_of_excess_ge_C hn_eq hw_eq hq hqw hq41 he hc.u_ge hr_pos hc.C_le
      hc.window (fun p hp hpr => (hprimes_r p hp hpr).2) h2sig_w hs_w hcov_w ha hprim hEC
  · by_cases hEbad : E ∈ bad
    · exfalso
      have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
      have hsig_eq : sigma 1 n = 2 * n + E := by
        rw [sigma_one_apply]
        dsimp only [E]
        omega
      exact checkPrefixE_sound (hbad_chk E hEbad) hn_lim hn0 hP9_ne hsort hp10q hp10_ge2
        (by dsimp only [E]; omega) hprim hsig_eq
    · obtain ⟨t, ht, hsum⟩ := hc.small_cov E (by omega) hE_mod4 hEbad
      have hu_lt_n : u < n := by
        have hqe_gt1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
        have hw_lt_n : w < n := by
          rw [hn_eq]; simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hqe_gt1 hw_pos
        exact lt_of_le_of_lt (Nat.le_of_dvd hw_pos hu_dvd_w) hw_lt_n
      have hu_dvd_n : u ∣ n := hu_dvd_w.trans (hn_eq ▸ dvd_mul_right w (q ^ e))
      have hu_sub_n : u.properDivisors ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨hd1, hd2⟩ := Nat.mem_properDivisors.mp hd
        exact Nat.mem_properDivisors.mpr ⟨hd1.trans hu_dvd_n, hd2.trans hu_lt_n⟩
      exact pseudoperfect_of_excess_subset ha (ht.trans hu_sub_n) hsum

theorem odd_weird_ten_no11 :
    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      ¬ 3 ∣ n → n.primeFactors.card = 10 → ¬ 11 ∣ n → n.Pseudoperfect := by
  intro n hn ho ha hprim h3 hcard h11
  have hn0 : n ≠ 0 := by rintro rfl; simp at ho
  obtain ⟨P9, p10_min, q, hmem, hq, hp10q, hsort⟩ := classify_support_ten ho ha h3 hcard h11
  have hall_ok := validPrefixes9_allOk hmem
  simp only [checkPrefEntry, Bool.and_eq_true] at hall_ok
  have hmeta := hall_ok.1
  have hbad_all : ∀ E ∈ badForPrefix P9, checkPrefixE P9 p10_min E = true :=
    List.all_eq_true.mp hall_ok.2
  simp only [prefixMetaOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, List.all_eq_true] at hmeta
  rcases hmeta with ⟨⟨⟨⟨hP9_len, hp10_41⟩, hP9_prod_ge⟩, hP9_range⟩, hcore_cases⟩
  have hP9_ne : P9 ≠ [] := by intro h; rw [h] at hP9_len; simp at hP9_len
  have hq41 : 41 ≤ q := le_trans hp10_41 hp10q
  have hp10_ge2 : 2 ≤ p10_min := by omega
  have hsort_pw_le : (n.primeFactors.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hsort_nd : (n.primeFactors.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hsort_pw : (n.primeFactors.sort (· ≤ ·)).Pairwise (· < ·) :=
    (hsort_pw_le.and hsort_nd).imp (fun {x y} h => lt_of_le_of_ne h.1 h.2)
  rw [hsort] at hsort_pw hsort_nd
  have hmem_pf : ∀ x, x ∈ P9 ++ [q] ↔ x ∈ n.primeFactors := by
    intro x; rw [← hsort, Finset.mem_sort]
  have hP9_nd : P9.Nodup := (List.nodup_append.mp hsort_nd).1
  have hP9_pw : P9.Pairwise (· < ·) := (List.pairwise_append.mp hsort_pw).1
  have hP9_lt_q : ∀ p ∈ P9, p < q :=
    fun p hp => (List.pairwise_append.mp hsort_pw).2.2 p hp q (by simp)
  have hP9_pr : ∀ p ∈ P9, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactors ((hmem_pf p).mp (by simp [hp]))
  have hq_not_P9 : q ∉ P9 := fun h => lt_irrefl q (hP9_lt_q q h)
  set e := n.factorization q
  set w := ordCompl[q] n
  have he : 1 ≤ e :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((hmem_pf q).mp (by simp)))
  have hn_eq : n = w * q ^ e := by
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self n q).symm
  have hqw : ¬ q ∣ w := Nat.not_dvd_ordCompl hq hn0
  have hw_pos : 0 < w := Nat.pos_of_ne_zero (Nat.ordCompl_pos q hn0).ne'
  have hw0 : w ≠ 0 := hw_pos.ne'
  have hcop_wq : Nat.Coprime w (q ^ e) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right e
  have hpf_w : w.primeFactors = P9.toFinset := by
    ext x
    simp only [Nat.mem_primeFactors, ne_eq, hw0, not_false_eq_true, and_true, List.mem_toFinset]
    constructor
    · rintro ⟨hx, hxw⟩
      have hxn : x ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hx, hxw.trans (hn_eq ▸ dvd_mul_right w (q ^ e)), hn0⟩
      have hxmem := (hmem_pf x).mpr hxn
      simp only [List.mem_append, List.mem_singleton] at hxmem
      rcases hxmem with h1 | rfl
      · exact h1
      · exact absurd hxw hqw
    · intro hxP9
      have hx := hP9_pr x hxP9
      have hxn : x ∣ n := Nat.dvd_of_mem_primeFactors ((hmem_pf x).mp (by simp [hxP9]))
      rw [hn_eq] at hxn
      have hcop_xq : Nat.Coprime x (q ^ e) :=
        ((Nat.coprime_primes hx hq).mpr (Nat.ne_of_lt (hP9_lt_q x hxP9))).pow_right e
      exact ⟨hx, hcop_xq.dvd_of_dvd_mul_right hxn⟩
  have hw_fact : ∀ p ∈ P9, w.factorization p = n.factorization p := by
    intro p hp
    have hp_ne_q : p ≠ q := Nat.ne_of_lt (hP9_lt_q p hp)
    rw [hn_eq, Nat.factorization_mul hw0 (pow_ne_zero e hq.ne_zero), Finsupp.add_apply,
      hq.factorization_pow, Finsupp.single_eq_of_ne hp_ne_q, add_zero]
  have hprimes_w : ∀ p, p.Prime → p ∣ w → 5 ≤ p ∧ p ≤ 227 := by
    intro p hp hpw
    have hpP9 : p ∈ P9 := List.mem_toFinset.mp (hpf_w ▸ Nat.mem_primeFactors.mpr ⟨hp, hpw, hw0⟩)
    exact hP9_range p hpP9
  have hP9_dvd_w : ∀ p ∈ P9, p ∣ w := fun p hp =>
    Nat.dvd_of_mem_primeFactors (hpf_w.symm ▸ List.mem_toFinset.mpr hp)
  have hodd_of_mem : ∀ p ∈ P9 ++ [q], Odd p := by
    intro p hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors ((hmem_pf p).mp hp)
    have hpp := Nat.prime_of_mem_primeFactors ((hmem_pf p).mp hp)
    rcases hpp.eq_two_or_odd with rfl | hodd
    · exact absurd (even_iff_two_dvd.mpr hpd) (Nat.not_even_iff_odd.mpr ho)
    · exact Nat.odd_iff.mpr hodd
  -- At least one prime in P9 has odd exponent (in fact exponent 1), giving 2 | sigma(w)
  have hex_odd_P9 : ∃ p1 ∈ P9, ¬ 2 ∣ n.factorization p1 := by
    by_contra hall
    push Not at hall
    have hall2 : ∀ p ∈ P9, 2 ≤ n.factorization p := by
      intro p hp
      have hpos : 1 ≤ n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((hmem_pf p).mp (by simp [hp])))
      obtain ⟨k, hk⟩ := hall p hp
      omega
    have hle : P9.prod ^ 2 ≤ w := by
      have hprod_w : w = ∏ p ∈ P9.toFinset, p ^ w.factorization p := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hw0]
        rw [Finsupp.prod, Nat.support_factorization, hpf_w]
      have hP9_eq : P9.prod = ∏ p ∈ P9.toFinset, p := by
        rw [List.prod_toFinset _ hP9_nd]; simp
      rw [hprod_w, hP9_eq, ← Finset.prod_pow]
      apply Finset.prod_le_prod'
      intro p hp
      have hpP9 : p ∈ P9 := List.mem_toFinset.mp hp
      rw [hw_fact p hpP9]
      exact Nat.pow_le_pow_right (hP9_pr p hpP9).pos (hall2 p hpP9)
    have hwn : w ≤ n := Nat.le_of_dvd (by omega) (hn_eq ▸ dvd_mul_right w (q ^ e))
    have hbig : 10 ^ 21 < 112435426285 ^ 2 := by decide
    have hsq : 112435426285 ^ 2 ≤ P9.prod ^ 2 := Nat.pow_le_pow_left hP9_prod_ge 2
    omega
  obtain ⟨p1, hp1_mem, hp1_odd_exp⟩ := hex_odd_P9
  have h2sig_w : 2 ∣ ∑ d ∈ w.divisors, d :=
    two_dvd_sigma_of_odd_exp hw0 (hP9_pr p1 hp1_mem) (hodd_of_mem p1 (by simp [hp1_mem]))
      (by rw [hw_fact p1 hp1_mem]; exact hp1_odd_exp)
  -- At least two distinct primes in P9 ++ [q] have odd exponents, giving 4 | sigma(n) and E % 4 = 2
  have hex_second_odd : ∃ p2 ∈ P9 ++ [q], p2 ≠ p1 ∧ ¬ 2 ∣ n.factorization p2 := by
    by_contra hall
    push Not at hall
    have hq_ge2 : 2 ≤ n.factorization q := by
      have h2q := hall q (by simp) (Nat.ne_of_gt (hP9_lt_q p1 hp1_mem))
      obtain ⟨k, hk⟩ := h2q
      have : 1 ≤ n.factorization q := he
      omega
    have hother_ge2 : ∀ p ∈ P9, p ≠ p1 → 2 ≤ n.factorization p := by
      intro p hp hne
      have h2p := hall p (by simp [hp]) hne
      obtain ⟨k, hk⟩ := h2p
      have hpos : 1 ≤ n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((hmem_pf p).mp (by simp [hp])))
      omega
    have hp1_pos : 1 ≤ n.factorization p1 :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((hmem_pf p1).mp (by simp [hp1_mem])))
    have hle_n : P9.prod ^ 2 ≤ n := by
      have hprod_n : n = (∏ p ∈ P9.toFinset, p ^ n.factorization p) * q ^ n.factorization q := by
        conv_lhs => rw [hn_eq]
        congr 1
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hw0]
        rw [Finsupp.prod, Nat.support_factorization, hpf_w]
        apply Finset.prod_congr rfl
        intro p hp
        rw [hw_fact p (List.mem_toFinset.mp hp)]
      have hP9_eq : P9.prod ^ 2 = (∏ p ∈ P9.toFinset.erase p1, p ^ 2) * p1 ^ 2 := by
        have h1 : P9.prod = ∏ p ∈ P9.toFinset, p := by rw [List.prod_toFinset _ hP9_nd]; simp
        rw [h1, ← Finset.prod_pow, ← Finset.prod_erase_mul _ _ (List.mem_toFinset.mpr hp1_mem)]
      have hsplit_w : ∏ p ∈ P9.toFinset, p ^ n.factorization p =
          (∏ p ∈ P9.toFinset.erase p1, p ^ n.factorization p) * p1 ^ n.factorization p1 :=
        (Finset.prod_erase_mul _ _ (List.mem_toFinset.mpr hp1_mem)).symm
      rw [hprod_n, hsplit_w, hP9_eq, mul_assoc]
      apply Nat.mul_le_mul
      · apply Finset.prod_le_prod'
        intro p hp
        have hp_ne : p ≠ p1 := (Finset.mem_erase.mp hp).1
        have hpP9 : p ∈ P9 := List.mem_toFinset.mp (Finset.mem_erase.mp hp).2
        exact Nat.pow_le_pow_right (hP9_pr p hpP9).pos (hother_ge2 p hpP9 hp_ne)
      · have hp1_lt_q : p1 < q := hP9_lt_q p1 hp1_mem
        have hp1_le : p1 ≤ p1 ^ n.factorization p1 := Nat.le_self_pow (by omega) p1
        have hq2_le : q ^ 2 ≤ q ^ n.factorization q := Nat.pow_le_pow_right hq.pos hq_ge2
        calc p1 ^ 2 = p1 * p1 := sq p1
          _ ≤ p1 * q ^ 2 := Nat.mul_le_mul_left p1 (by nlinarith only [hp1_lt_q])
          _ ≤ p1 ^ n.factorization p1 * q ^ n.factorization q := Nat.mul_le_mul hp1_le hq2_le
    have hbig : 10 ^ 21 < 112435426285 ^ 2 := by decide
    have hsq : 112435426285 ^ 2 ≤ P9.prod ^ 2 := Nat.pow_le_pow_left hP9_prod_ge 2
    omega
  obtain ⟨p2, hp2_mem, hp2_ne, hp2_odd_exp⟩ := hex_second_odd
  have h4sig_n : 4 ∣ ∑ d ∈ n.divisors, d :=
    four_dvd_sigma_of_two_odd_exps hn0
      (hP9_pr p1 hp1_mem) (Nat.prime_of_mem_primeFactors ((hmem_pf p2).mp hp2_mem))
      hp2_ne.symm (hodd_of_mem p1 (by simp [hp1_mem])) (hodd_of_mem p2 hp2_mem)
      hp1_odd_exp hp2_odd_exp
  have hE_mod4 : (∑ d ∈ n.divisors, d - 2 * n) % 4 = 2 := by
    have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
    obtain ⟨k, hk⟩ := h4sig_n
    obtain ⟨m, rfl⟩ := ho
    omega
  -- Dispatch on the 5 core 6-prefixes
  have htake_dvd : ∀ c : List ℕ, P9.take 6 = c → c.Pairwise (· ≠ ·) → (∀ p ∈ c, p.Prime) → c.prod ∣ w := by
    intro c hc hcpw hcpr
    apply list_prod_dvd_of_prime_dvd hcpw hcpr
    intro p hp
    exact hP9_dvd_w p (List.mem_of_mem_take (hc ▸ hp))
  rcases hcore_cases with (((hc1 | hc2) | hc3) | hc4) | hc5
  · have hbad : badForPrefix P9 = [2, 10, 34] := by simp [badForPrefix, hc1]
    exact finish_with_core core1_cert (htake_dvd core1 hc1 (by decide) (by decide))
      (by decide) (by decide) (core_squarefree (by decide) (by decide))
      hn_eq hn hn0 hq hqw hq41 he hw_pos hprimes_w h2sig_w hE_mod4 ha hprim
      hP9_ne hsort hp10q hp10_ge2 (hbad ▸ hbad_all)
  · have hbad : badForPrefix P9 = [2, 10] := by simp [badForPrefix, hc2, core1, core2]
    exact finish_with_core core2_cert (htake_dvd core2 hc2 (by decide) (by decide))
      (by decide) (by decide) (core_squarefree (by decide) (by decide))
      hn_eq hn hn0 hq hqw hq41 he hw_pos hprimes_w h2sig_w hE_mod4 ha hprim
      hP9_ne hsort hp10q hp10_ge2 (hbad ▸ hbad_all)
  · have hbad : badForPrefix P9 = [2, 10, 34, 46] := by simp [badForPrefix, hc3, core1, core2, core3]
    exact finish_with_core core3_cert (htake_dvd core3 hc3 (by decide) (by decide))
      (by decide) (by decide) (core_squarefree (by decide) (by decide))
      hn_eq hn hn0 hq hqw hq41 he hw_pos hprimes_w h2sig_w hE_mod4 ha hprim
      hP9_ne hsort hp10q hp10_ge2 (hbad ▸ hbad_all)
  · have hbad : badForPrefix P9 = [2, 10, 62] := by simp [badForPrefix, hc4, core1, core2, core3, core4]
    exact finish_with_core core4_cert (htake_dvd core4 hc4 (by decide) (by decide))
      (by decide) (by decide) (core_squarefree (by decide) (by decide))
      hn_eq hn hn0 hq hqw hq41 he hw_pos hprimes_w h2sig_w hE_mod4 ha hprim
      hP9_ne hsort hp10q hp10_ge2 (hbad ▸ hbad_all)
  · have hbad : badForPrefix P9 = [2, 10, 22, 46] := by simp [badForPrefix, hc5, core1, core2, core3, core4, core5]
    exact finish_with_core core5_cert (htake_dvd core5 hc5 (by decide) (by decide))
      (by decide) (by decide) (core_squarefree (by decide) (by decide))
      hn_eq hn hn0 hq hqw hq41 he hw_pos hprimes_w h2sig_w hE_mod4 ha hprim
      hP9_ne hsort hp10q hp10_ge2 (hbad ▸ hbad_all)


end OddWeird10No11

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OddWeird10No11.odd_weird_ten_no11

